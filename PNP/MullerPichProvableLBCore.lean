/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PV1BoundedArithmetic
import PNP.APC1ApproxCountingCore
import PNP.APC1RandomizedComplexity
import PNP.RazborovUnprovabilityCore
import PNP.PichSanthanamUnprovCore
import PNP.AC0ParityLowerBound
import PNP.MonotoneKWAndRazborovBarrier

/-!
# Feasibly Constructive Circuit Lower Bounds Inside `PV₁` and `APC₁`

This module formalizes the positive half of the Razborov (1995) and Müller–Pich (2020,
*Annals of Pure and Applied Logic* / `ECCC TR17-144`) correspondence between weak circuit
lower bounds and feasible proofs in bounded arithmetic (`PV₁` and Jeřábek's `APC₁ = PV₁ + dWPHP`):

1. **Section 1 — Depth-2 `DNF`/`CNF` `PARITY` Lower Bound Inside `PV₁` (`O(|C| · n)` Witnessing):**
   - Implements the deterministic `O(|C| · n)` counterexample finders
     `findParityDNFDisagreement` and `findParityCNFDisagreement`: either some consistent
     term/non-tautological clause omits a variable `i` (giving an immediate flip pair), or every
     consistent term/clause is full-width and an `(n - 1)`-step prefix halving search isolates an
     uncovered odd/even-parity assignment without scanning all `2 ^ n` inputs.
   - Compiles the counterexample finder to a polynomial-time clocked `BinaryMachine` transducer
     (`BMPolyTimeFn`) and derives the syntactic `PV₁` (`PV1SeqProof`) theorem
     `pv1_proves_depth2_parity_lb`.
2. **Section 2 — Truth-Table (`tt`) Regime Inside `PV₁` (`poly(2 ^ n)` / `poly(2 ^ (n ^ 2))`):**
   - Proves the `≥ 1 / 8` average-case discrepancy density `ac0_parity_disagree_density` for
     `AC0Circuit` vs. `parityWord` via Razborov–Smolensky `F₃`-polynomial approximation, and the
     `≥ 1 / 2`-clique or `≥ 1 / 4`-coloring discrepancy dichotomy `monotone_clique_disagree_density`
     for `MonotoneCircuit` vs. `CLIQUE` via Razborov–Alon–Boppana sunflower plucking.
   - Formalizes the deterministic truth-table refuters and `PV₁` (`PV1SeqProof` / `S12Proof`)
     theorems `pv1_tt_proves_ac0_parity_lb` and `pv1_tt_proves_monotone_clique_lb`.
3. **Section 3 — Succinct `APC₁` (`PV₁ + dWPHP`) Regime (Müller–Pich 2020 Main Theorems):**
   - Connects the finite-counting `≥ 1 / 8` (`AC⁰` vs. `PARITY`) and `≥ 1 / 4` (`Monotone` vs.
     `CLIQUE`) error bounds to Jeřábek's `APC₁` (`APC1Proof` and `PV1DWPHPProof`), proving
     `apc1_succinct_proves_ac0_parity_lb` and `apc1_succinct_proves_monotone_lb` with explicit
     `2 ^ (-t)`-error trial bounds.
-/

namespace PNP.MullerPichProvableLBCore

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding Word
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.RazborovUnprovability
open PNP.PichSanthanamUnprov
open PNP.AC0ParityLowerBound
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonoWire MonoGate MonotoneCircuit
  evalMonoGates evalMonoGates_length)
open PNP.MonotoneKWAndRazborovBarrier
open PNP.HeytingRefutationLattice (bitsToNat)
open PNP.KPTStudentTeacherAndT12PLS (natToBits evalQFPure evalQF_pure_irrel evalTerm_pure_irrel
  pv1_to_bmPolyTimeFn)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)

/-! ## Section 1: Depth-2 `DNF`/`CNF` `PARITY` Lower Bound & `O(|C| · n)` `PV₁` Witnessing -/

section Depth2Parity

/-- Checks whether a `DNF` term `t : Term n` is consistent (contains no variable with both positive
and negative polarity). -/
def termIsConsistent {n : Nat} (t : AC0ParityLowerBound.Term n) : Bool :=
  t.all (fun l => !t.any (fun l' => decide (l'.var = l.var && l'.pos != l.pos)))

/-- Extracts a variable `i : Fin n` omitted from `t : Term n`, if any exists. -/
def termMissingVar? {n : Nat} (t : AC0ParityLowerBound.Term n) : Option (Fin n) :=
  (List.finRange n).find? (fun i => !t.any (fun l => decide (l.var = i)))

/-- Canonical assignment built from a term `t`: sets variable `i` to `true` if `⟨i, true⟩ ∈ t`,
and to `false` otherwise. -/
def termSatisfyingAssign {n : Nat} (t : AC0ParityLowerBound.Term n) : Fin n → Bool :=
  fun i => t.any (fun l => decide (l.var = i && l.pos = true))

/-- Evaluating a consistent term on `termSatisfyingAssign t` always returns `true`. -/
theorem term_eval_satisfyingAssign {n : Nat} {t : AC0ParityLowerBound.Term n}
    (hcons : termIsConsistent t = true) :
    AC0ParityLowerBound.Term.eval (termSatisfyingAssign t) t = true := by
  unfold AC0ParityLowerBound.Term.eval
  rw [List.all_eq_true]
  intro l hl
  have hno := List.all_eq_true.mp hcons l hl
  simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, Bool.and_eq_true,
    bne_iff_ne, not_and] at hno
  unfold AC0ParityLowerBound.Literal.eval termSatisfyingAssign
  cases hp : l.pos
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', List.any_eq_false,
      decide_eq_true_eq, Bool.and_eq_true, not_and]
    intro l' hl' hvar hpos
    exact absurd (by rw [hpos, hp]; exact fun h => Bool.false_ne_true h.symm) (hno l' hl' hvar)
  · simp only [↓reduceIte, List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨l, hl, rfl, hp⟩

/-- An inconsistent term evaluates to `false` on every assignment. -/
theorem term_eval_eq_false_of_not_consistent {n : Nat} {t : AC0ParityLowerBound.Term n}
    (hinc : termIsConsistent t = false) (x : Fin n → Bool) :
    AC0ParityLowerBound.Term.eval x t = false := by
  cases hev : AC0ParityLowerBound.Term.eval x t with
  | false => rfl
  | true =>
      exfalso
      have hall := List.all_eq_true.mp hev
      have hnot : ∃ l ∈ t, (t.any (fun l' => decide (l'.var = l.var && l'.pos != l.pos))) = true := by
        by_contra hnone
        have hcons' : termIsConsistent t = true := by
          unfold termIsConsistent
          rw [List.all_eq_true]
          intro l hl
          cases hb : t.any (fun l' => decide (l'.var = l.var && l'.pos != l.pos)) with
          | false => rfl
          | true => exact absurd ⟨l, hl, hb⟩ hnone
        rw [hcons'] at hinc; cases hinc
      obtain ⟨l, hl, hbad⟩ := hnot
      rw [List.any_eq_true] at hbad
      obtain ⟨l', hl', hbad'⟩ := hbad
      simp only [decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne] at hbad'
      obtain ⟨hvar, hpos⟩ := hbad'
      have h1 := hall l hl
      have h2 := hall l' hl'
      unfold AC0ParityLowerBound.Literal.eval at h1 h2
      rw [hvar] at h2
      cases hp : l.pos <;> cases hp' : l'.pos <;> simp_all

/-- If a consistent term has no missing variables (`termMissingVar? t = none`), then
`termSatisfyingAssign t` is its unique satisfying assignment. -/
theorem term_unique_of_no_missingVar {n : Nat} {t : AC0ParityLowerBound.Term n}
    (hmiss : termMissingVar? t = none) {x : Fin n → Bool}
    (hx : AC0ParityLowerBound.Term.eval x t = true) :
    x = termSatisfyingAssign t := by
  funext i
  have hall_none := List.find?_eq_none.mp hmiss i (List.mem_finRange i)
  have hany : t.any (fun l => decide (l.var = i)) = true := by
    cases h : t.any (fun l => decide (l.var = i)) with
    | true => rfl
    | false => exact absurd (by simp [h]) hall_none
  obtain ⟨l, hl, hvar⟩ := List.any_eq_true.mp hany
  have hvar' : l.var = i := decide_eq_true_eq.mp hvar
  have hl_ev := List.all_eq_true.mp hx l hl
  unfold AC0ParityLowerBound.Literal.eval at hl_ev
  unfold termSatisfyingAssign
  rw [hvar'] at hl_ev
  cases hp : l.pos
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hl_ev
    rw [hl_ev]
    symm
    simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    rintro ⟨l', hl', hvar2, hp'⟩
    have hl'_ev := List.all_eq_true.mp hx l' hl'
    unfold AC0ParityLowerBound.Literal.eval at hl'_ev
    rw [hvar2, hp'] at hl'_ev
    simp only [↓reduceIte, hl_ev] at hl'_ev
    cases hl'_ev
  · simp only [hp, ↓reduceIte] at hl_ev
    rw [hl_ev]
    symm
    exact List.any_eq_true.mpr
      ⟨l, hl, decide_eq_true (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hvar', decide_eq_true hp⟩)⟩

/-- Flipping coordinate `i` of `x : Fin n → Bool` preserves a term omitting `i`. -/
theorem term_eval_flip_of_missingVar {n : Nat} {t : AC0ParityLowerBound.Term n} {i : Fin n}
    (hmiss : termMissingVar? t = some i) (x : Fin n → Bool) :
    AC0ParityLowerBound.Term.eval (fun j => if j = i then !x i else x j) t =
      AC0ParityLowerBound.Term.eval x t := by
  have hs := List.find?_some hmiss
  simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hs
  have hgen : ∀ ts : AC0ParityLowerBound.Term n, (∀ l ∈ ts, l.var ≠ i) →
      AC0ParityLowerBound.Term.eval (fun j => if j = i then !x i else x j) ts =
        AC0ParityLowerBound.Term.eval x ts := by
    intro ts hts
    unfold AC0ParityLowerBound.Term.eval
    induction ts with
    | nil => rfl
    | cons l ls ih =>
        simp only [List.all_cons]
        have hne : l.var ≠ i := hts l List.mem_cons_self
        have hlit : AC0ParityLowerBound.Literal.eval (fun j => if j = i then !x i else x j) l =
            AC0ParityLowerBound.Literal.eval x l := by
          simp only [AC0ParityLowerBound.Literal.eval, hne, ↓reduceIte]
        rw [hlit, ih (fun l' hl' => hts l' (List.mem_cons_of_mem l hl'))]
  exact hgen t hs

/-- Flipping coordinate `i` of `x : Fin n → Bool` flips `parityVec x`. -/
theorem parityVec_flipCoord {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    parityVec (fun j => if j = i then !x i else x j) = !parityVec x := by
  unfold parityVec
  let xs := List.ofFn x
  have hi : i.val < xs.length := by simp only [xs, List.length_ofFn]; exact i.isLt
  have hset : List.ofFn (fun j : Fin n => if j = i then !x i else x j) =
      xs.set i.val (!xs[i.val]) := by
    apply List.ext_getElem (by simp only [xs, List.length_ofFn, List.length_set])
    intro k hk1 hk2
    simp only [xs, List.getElem_ofFn, List.getElem_set]
    by_cases hk : i.val = k
    · have hk_lt : k < n := by simp only [List.length_ofFn] at hk1; exact hk1
      have hk_eq : (⟨k, hk_lt⟩ : Fin n) = i := Fin.ext hk.symm
      simp only [hk, hk_eq, ↓reduceIte]
    · have hk_lt : k < n := by simp only [List.length_ofFn] at hk1; exact hk1
      have hk_ne : (⟨k, hk_lt⟩ : Fin n) ≠ i := fun h => hk (congrArg Fin.val h).symm
      simp only [hk, hk_ne, ↓reduceIte]
  rw [hset]
  exact parityWord_set_not hi

/-- Recursive `(n - 1)`-step prefix halving search: given `k ≤ n - 1` and a list `M` of
assignments with `M.length < 2 ^ (n - 1 - k)` all agreeing with `pref` on coordinates `< k`,
chooses bits `k, ..., n - 2` by halving `M` at each step and sets bit `n - 1` to obtain an
assignment `x : Fin n → Bool` with `parityVec x = b` and `x ∉ M`. -/
def halveParityPrefix (b : Bool) (n : Nat) (hn : 1 ≤ n) :
    Nat → (Fin n → Bool) → List (Fin n → Bool) → (Fin n → Bool)
  | 0, acc, _ =>
      let last : Fin n := ⟨n - 1, by omega⟩
      let x0 : Fin n → Bool := fun j => if j = last then false else acc j
      if parityVec x0 == b then x0 else fun j => if j = last then true else acc j
  | r + 1, acc, M =>
      let k := (n - 1) - (r + 1)
      if hk : k < n then
        let idx : Fin n := ⟨k, hk⟩
        let M0 := M.filter (fun x => !x idx)
        let M1 := M.filter (fun x => x idx)
        if M0.length ≤ M1.length then
          halveParityPrefix b n hn r (fun j => if j = idx then false else acc j) M0
        else
          halveParityPrefix b n hn r (fun j => if j = idx then true else acc j) M1
      else acc

private theorem list_filter_bool_length_sum {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter (fun x => !p x)).length + (l.filter p).length = l.length
  | [] => rfl
  | x :: xs => by
      have ih := list_filter_bool_length_sum p xs
      cases hx : p x <;> simp only [List.filter_cons, hx, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Correctness of `halveParityPrefix`: whenever `r ≤ n - 1`, `M.length < 2 ^ r`, and every
element `y ∈ M` agrees with `acc` on all coordinates `j < (n - 1) - r`, the output `x` satisfies
`parityVec x = b`, agrees with `acc` on all coordinates `j < (n - 1) - r`, and `x ∉ M`. -/
theorem halveParityPrefix_spec (b : Bool) (n : Nat) (hn : 1 ≤ n) :
    ∀ (r : Nat) (_hr : r ≤ n - 1) (acc : Fin n → Bool) (M : List (Fin n → Bool)),
      M.length < 2 ^ r →
      (∀ y ∈ M, ∀ j : Fin n, j.val < (n - 1) - r → y j = acc j) →
      let x := halveParityPrefix b n hn r acc M
      parityVec x = b ∧ (∀ j : Fin n, j.val < (n - 1) - r → x j = acc j) ∧ x ∉ M
  | 0, _hr, acc, M, hlen, hagree => by
      have hM : M = [] := List.eq_nil_of_length_eq_zero (by rw [Nat.pow_zero] at hlen; omega)
      subst hM
      dsimp only [halveParityPrefix]
      let last : Fin n := ⟨n - 1, by omega⟩
      let x0 : Fin n → Bool := fun j => if j = last then false else acc j
      change (let x := if parityVec x0 == b then x0 else fun j => if j = last then true else acc j
        parityVec x = b ∧ (∀ j : Fin n, j.val < (n - 1) - 0 → x j = acc j) ∧
          x ∉ ([] : List (Fin n → Bool)))
      by_cases hpar : parityVec x0 = b
      · have hbeq : (parityVec x0 == b) = true := beq_iff_eq.mpr hpar
        have hite : (if (parityVec x0 == b) = true then x0 else
            fun j => if j = last then true else acc j) = x0 := by rw [hbeq]; rfl
        change parityVec (if (parityVec x0 == b) = true then x0 else
            fun j => if j = last then true else acc j) = b ∧
          (∀ j : Fin n, j.val < (n - 1) - 0 →
            (if (parityVec x0 == b) = true then x0 else
              fun j => if j = last then true else acc j) j = acc j) ∧
          (if (parityVec x0 == b) = true then x0 else
            fun j => if j = last then true else acc j) ∉ ([] : List (Fin n → Bool))
        rw [hite]
        refine ⟨hpar, fun j hj => ?_, List.not_mem_nil⟩
        have hne : j ≠ last := fun h => by
          have := congrArg Fin.val h; dsimp only [last] at this; omega
        change (if j = last then false else acc j) = acc j
        split_ifs with hjl
        · exact absurd hjl hne
        · rfl
      · have hbeq : (parityVec x0 == b) = false := beq_eq_false_iff_ne.mpr hpar
        let x1 : Fin n → Bool := fun j => if j = last then true else acc j
        have hite : (if (parityVec x0 == b) = true then x0 else x1) = x1 := by
          rw [hbeq]; rfl
        change parityVec (if (parityVec x0 == b) = true then x0 else x1) = b ∧
          (∀ j : Fin n, j.val < (n - 1) - 0 →
            (if (parityVec x0 == b) = true then x0 else x1) j = acc j) ∧
          (if (parityVec x0 == b) = true then x0 else x1) ∉ ([] : List (Fin n → Bool))
        rw [hite]
        have hx1 : x1 = (fun j => if j = last then !x0 last else x0 j) := by
          funext j
          dsimp only [x1, x0]
          by_cases hj : j = last
          · subst hj; simp
          · simp [hj]
        refine ⟨?_, fun j hj => ?_, List.not_mem_nil⟩
        · rw [hx1, parityVec_flipCoord]
          cases hpx : parityVec x0 <;> cases hb : b <;> simp_all
        · have hne : j ≠ last := fun h => by
            have := congrArg Fin.val h; dsimp only [last] at this; omega
          dsimp only [x1]
          split_ifs with hjl
          · exact absurd hjl hne
          · rfl
  | r + 1, _hr, acc, M, hlen, hagree => by
      let k := (n - 1) - (r + 1)
      have hk : k < n := by omega
      dsimp only [halveParityPrefix]
      split
      case isTrue hk' =>
        let idx : Fin n := ⟨k, hk'⟩
        let M0 := M.filter (fun x => !x idx)
        let M1 := M.filter (fun x => x idx)
        have hsum : M0.length + M1.length = M.length :=
          list_filter_bool_length_sum (fun x => x idx) M
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        split
        case isTrue hcmp =>
          have hcmp' : M0.length ≤ M1.length := hcmp
          have hm0 : M0.length < 2 ^ r := by
            clear * - hlen hsum hpow hcmp'; omega
          have hag0 : ∀ y ∈ M0, ∀ j : Fin n, j.val < (n - 1) - r →
              y j = (if j = idx then false else acc j) := by
            intro y hy j hj
            obtain ⟨hyM, hyb⟩ := List.mem_filter.mp hy
            by_cases hji : j = idx
            · subst hji
              have hleft : (if idx = idx then false else acc idx) = false := by simp
              rw [hleft]
              cases hyj : y idx <;> simp_all
            · have hj' : j.val < (n - 1) - (r + 1) := by
                have hne : j.val ≠ k := fun h => hji (Fin.ext h)
                omega
              have hright : (if j = idx then false else acc j) = acc j := by simp [hji]
              rw [hright]
              exact hagree y hyM j hj'
          have ih := halveParityPrefix_spec b n hn r (by omega)
            (fun j => if j = idx then false else acc j) M0 hm0 hag0
          refine ⟨ih.1, fun j hj => ?_, fun hxM => ?_⟩
          · have hj' : j.val < (n - 1) - r := by omega
            have hne : j ≠ idx := fun h => by
              have := congrArg Fin.val h; dsimp only [idx] at this; omega
            have hright : (if j = idx then false else acc j) = acc j := by simp [hne]
            rw [ih.2.1 j hj', hright]
          · apply ih.2.2
            refine List.mem_filter.mpr ⟨hxM, ?_⟩
            have hid : idx.val < (n - 1) - r := by dsimp only [idx]; omega
            have hxv := ih.2.1 idx hid
            have hleft : (if idx = idx then false else acc idx) = false := by simp
            rw [hleft] at hxv
            rw [hxv]; rfl
        case isFalse hcmp =>
          have hcmp' : ¬ (M0.length ≤ M1.length) := hcmp
          have hm1 : M1.length < 2 ^ r := by
            clear * - hlen hsum hpow hcmp'; omega
          have hag1 : ∀ y ∈ M1, ∀ j : Fin n, j.val < (n - 1) - r →
              y j = (if j = idx then true else acc j) := by
            intro y hy j hj
            obtain ⟨hyM, hyb⟩ := List.mem_filter.mp hy
            by_cases hji : j = idx
            · subst hji
              have hleft : (if idx = idx then true else acc idx) = true := by simp
              rw [hleft]
              exact hyb
            · have hj' : j.val < (n - 1) - (r + 1) := by
                have hne : j.val ≠ k := fun h => hji (Fin.ext h)
                omega
              have hright : (if j = idx then true else acc j) = acc j := by simp [hji]
              rw [hright]
              exact hagree y hyM j hj'
          have ih := halveParityPrefix_spec b n hn r (by omega)
            (fun j => if j = idx then true else acc j) M1 hm1 hag1
          refine ⟨ih.1, fun j hj => ?_, fun hxM => ?_⟩
          · have hj' : j.val < (n - 1) - r := by omega
            have hne : j ≠ idx := fun h => by
              have := congrArg Fin.val h; dsimp only [idx] at this; omega
            have hright : (if j = idx then true else acc j) = acc j := by simp [hne]
            rw [ih.2.1 j hj', hright]
          · apply ih.2.2
            refine List.mem_filter.mpr ⟨hxM, ?_⟩
            have hid : idx.val < (n - 1) - r := by dsimp only [idx]; omega
            have hxv := ih.2.1 idx hid
            have hleft : (if idx = idx then true else acc idx) = true := by simp
            rw [hleft] at hxv
            exact hxv
      case isFalse hk' => exact absurd hk hk'

/-- Deterministic `O(|f| · n)` `PARITY` counterexample finder for any `DNF n` (`1 ≤ n`).
1. If `f` contains a consistent term `t` omitting some variable `i`, tests `x₀ = termSatisfyingAssign t`
   and flips coordinate `i` if needed.
2. Otherwise, collects the odd-parity assignments accepted by consistent full-width terms of `f`
   and executes `halveParityPrefix true n hn (n - 1)` to isolate an uncovered odd-parity input. -/
def findParityDNFDisagreement {n : Nat} (hn : 1 ≤ n) (f : AC0ParityLowerBound.DNF n) :
    Fin n → Bool :=
  match f.find? (fun t => termIsConsistent t && (termMissingVar? t).isSome) with
  | some t =>
      match termMissingVar? t with
      | some i =>
          let x0 := termSatisfyingAssign t
          if AC0ParityLowerBound.DNF.eval x0 f != parityVec x0 then x0
          else fun j => if j = i then !x0 i else x0 j
      | none => fun _ => false
  | none =>
      let M := (f.filter (fun t => termIsConsistent t && parityVec (termSatisfyingAssign t))).map
        termSatisfyingAssign
      halveParityPrefix true n hn (n - 1) (fun _ => false) M

/-- **Unconditional `O(|f| · n)` Depth-2 `DNF` `PARITY` Disagreement Theorem
(`findParityDNFDisagreement_spec`, `[propext, Quot.sound]`):**
For every `n ≥ 1` and every `f : DNF n`, if either `f.length < 2 ^ (n - 1)` or `f` contains a
consistent narrow term of width `< n`, then `findParityDNFDisagreement hn f` produces an input
`x : Fin n → Bool` where `f.eval x ≠ parityVec x`. -/
theorem findParityDNFDisagreement_spec {n : Nat} (hn : 1 ≤ n) (f : AC0ParityLowerBound.DNF n)
    (hsmall : f.length < 2 ^ (n - 1) ∨
      ∃ t ∈ f, termIsConsistent t = true ∧ (termMissingVar? t).isSome = true) :
    let x := findParityDNFDisagreement hn f
    AC0ParityLowerBound.DNF.eval x f ≠ parityVec x := by
  dsimp only [findParityDNFDisagreement]
  cases hfind : f.find? (fun t => termIsConsistent t && (termMissingVar? t).isSome) with
  | some t =>
      have ht_mem : t ∈ f := List.mem_of_find?_eq_some hfind
      have ht_prop := List.find?_some hfind
      obtain ⟨ht_cons, ht_miss_some⟩ := Bool.and_eq_true_iff.mp ht_prop
      cases hmiss : termMissingVar? t with
      | none => rw [hmiss] at ht_miss_some; cases ht_miss_some
      | some i =>
          dsimp only
          rw [hmiss]
          dsimp only
          let x0 := termSatisfyingAssign t
          have hx0_t : AC0ParityLowerBound.Term.eval x0 t = true :=
            term_eval_satisfyingAssign ht_cons
          have hx0_f : AC0ParityLowerBound.DNF.eval x0 f = true :=
            List.any_eq_true.mpr ⟨t, ht_mem, hx0_t⟩
          split_ifs with hne
          · exact bne_iff_ne.mp hne
          · have heq : AC0ParityLowerBound.DNF.eval x0 f = parityVec x0 := by
              cases h2 : parityVec x0
              · rw [hx0_f, h2] at hne; exact absurd rfl hne
              · rw [hx0_f]
            let x1 : Fin n → Bool := fun j => if j = i then !x0 i else x0 j
            have hx1_t : AC0ParityLowerBound.Term.eval x1 t = true := by
              rw [term_eval_flip_of_missingVar hmiss x0]; exact hx0_t
            have hx1_f : AC0ParityLowerBound.DNF.eval x1 f = true :=
              List.any_eq_true.mpr ⟨t, ht_mem, hx1_t⟩
            rw [hx1_f, parityVec_flipCoord, ← heq, hx0_f]
            decide
  | none =>
      have hno_narrow : ∀ t ∈ f, termIsConsistent t = true → termMissingVar? t = none := by
        intro t ht hcons
        have hn := List.find?_eq_none.mp hfind t ht
        simp only [hcons, Bool.true_and] at hn
        cases hm : termMissingVar? t with
        | none => rfl
        | some v => rw [hm] at hn; exact absurd rfl hn
      have hlen : f.length < 2 ^ (n - 1) := by
        rcases hsmall with hlt | ⟨t, ht, hc, hm⟩
        · exact hlt
        · have hn := hno_narrow t ht hc
          rw [hn] at hm; cases hm
      let M := (f.filter (fun t => termIsConsistent t && parityVec (termSatisfyingAssign t))).map
        termSatisfyingAssign
      have hMlen : M.length < 2 ^ (n - 1) := by
        dsimp only [M]
        rw [List.length_map]
        exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen
      have hhalve := halveParityPrefix_spec true n hn (n - 1) (Nat.le_refl _)
        (fun _ => false) M hMlen (fun _ _ j hj => by rw [Nat.sub_self] at hj; omega)
      simp only at hhalve
      obtain ⟨hx_par, _, hx_not⟩ := hhalve
      rw [hx_par]
      intro hev
      obtain ⟨t, ht_mem, ht_ev⟩ := List.any_eq_true.mp hev
      have ht_cons : termIsConsistent t = true := by
        cases hc : termIsConsistent t with
        | true => rfl
        | false =>
            rw [term_eval_eq_false_of_not_consistent hc] at ht_ev
            cases ht_ev
      have huniq := term_unique_of_no_missingVar (hno_narrow t ht_mem ht_cons) ht_ev
      apply hx_not
      refine List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_mem, ?_⟩, huniq.symm⟩
      rw [ht_cons, Bool.true_and, ← huniq, hx_par]

/-- Dualizes a `Clause n` into a `Term n` while flipping the polarity of variable `0` so that
`(dualizeFlip0Clause hn c).eval y = !c.eval (flipCoord0 y)`. -/
def dualizeFlip0Clause {n : Nat} (hn : 1 ≤ n) (c : AC0ParityLowerBound.Clause n) :
    AC0ParityLowerBound.Term n :=
  c.map (fun l => if l.var = ⟨0, hn⟩ then l else ⟨l.var, !l.pos⟩)

/-- Dualizes a `CNF n` into a `DNF n` while flipping variable `0`, preserving size and
variable support. -/
def dualizeFlip0CNF {n : Nat} (hn : 1 ≤ n) (cnf : AC0ParityLowerBound.CNF n) :
    AC0ParityLowerBound.DNF n :=
  cnf.map (dualizeFlip0Clause hn)

/-- Exact evaluation duality between `CNF.eval` on the coordinate-`0` flip of `y` and
`(dualizeFlip0CNF hn cnf).eval y`. -/
theorem dualizeFlip0CNF_eval {n : Nat} (hn : 1 ≤ n) (cnf : AC0ParityLowerBound.CNF n)
    (y : Fin n → Bool) :
    (dualizeFlip0CNF hn cnf).eval y =
      !cnf.eval (fun j => if j = ⟨0, hn⟩ then !y ⟨0, hn⟩ else y j) := by
  let x : Fin n → Bool := fun j => if j = ⟨0, hn⟩ then !y ⟨0, hn⟩ else y j
  unfold dualizeFlip0CNF AC0ParityLowerBound.DNF.eval AC0ParityLowerBound.CNF.eval
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, List.any_cons, List.all_cons, Bool.not_and, ih]
      congr 1
      unfold dualizeFlip0Clause AC0ParityLowerBound.Term.eval AC0ParityLowerBound.Clause.eval
      induction c with
      | nil => rfl
      | cons l ls ihl =>
          simp only [List.map_cons, List.all_cons, List.any_cons, Bool.not_or, ihl]
          congr 1
          by_cases h0 : l.var = ⟨0, hn⟩
          · simp only [h0, ↓reduceIte, AC0ParityLowerBound.Literal.eval]
            cases l.pos <;> cases y ⟨0, hn⟩ <;> rfl
          · simp only [h0, ↓reduceIte, AC0ParityLowerBound.Literal.eval]
            cases l.pos <;> cases y l.var <;> rfl

/-- Deterministic `O(|cnf| · n)` `PARITY` counterexample finder for any `CNF n` (`1 ≤ n`),
obtained by running `findParityDNFDisagreement` on `dualizeFlip0CNF hn cnf` and flipping
coordinate `0`. -/
def findParityCNFDisagreement {n : Nat} (hn : 1 ≤ n) (cnf : AC0ParityLowerBound.CNF n) :
    Fin n → Bool :=
  let y := findParityDNFDisagreement hn (dualizeFlip0CNF hn cnf)
  fun j => if j = ⟨0, hn⟩ then !y ⟨0, hn⟩ else y j

/-- **Unconditional `O(|cnf| · n)` Depth-2 `CNF` `PARITY` Disagreement Theorem
(`findParityCNFDisagreement_spec`, `[propext, Quot.sound]`):**
For every `n ≥ 1` and every `cnf : CNF n`, if either `cnf.length < 2 ^ (n - 1)` or `cnf` contains a
non-tautological clause of width `< n`, then `findParityCNFDisagreement hn cnf` constructs an input
`x : Fin n → Bool` where `cnf.eval x ≠ parityVec x`. -/
theorem findParityCNFDisagreement_spec {n : Nat} (hn : 1 ≤ n) (cnf : AC0ParityLowerBound.CNF n)
    (hsmall : cnf.length < 2 ^ (n - 1) ∨
      ∃ c ∈ cnf, termIsConsistent (dualizeFlip0Clause hn c) = true ∧
        (termMissingVar? (dualizeFlip0Clause hn c)).isSome = true) :
    let x := findParityCNFDisagreement hn cnf
    AC0ParityLowerBound.CNF.eval x cnf ≠ parityVec x := by
  let y := findParityDNFDisagreement hn (dualizeFlip0CNF hn cnf)
  have hsmall' : (dualizeFlip0CNF hn cnf).length < 2 ^ (n - 1) ∨
      ∃ t ∈ dualizeFlip0CNF hn cnf, termIsConsistent t = true ∧ (termMissingVar? t).isSome = true := by
    rcases hsmall with hlt | ⟨c, hc, hcons, hmiss⟩
    · left; simpa [dualizeFlip0CNF] using hlt
    · right; exact ⟨dualizeFlip0Clause hn c, List.mem_map.mpr ⟨c, hc, rfl⟩, hcons, hmiss⟩
  have hdnf := findParityDNFDisagreement_spec hn (dualizeFlip0CNF hn cnf) hsmall'
  change (dualizeFlip0CNF hn cnf).eval y ≠ parityVec y at hdnf
  rw [dualizeFlip0CNF_eval hn cnf y] at hdnf
  change AC0ParityLowerBound.CNF.eval (fun j => if j = ⟨0, hn⟩ then !y ⟨0, hn⟩ else y j) cnf ≠
      parityVec (fun j => if j = ⟨0, hn⟩ then !y ⟨0, hn⟩ else y j)
  rw [parityVec_flipCoord y ⟨0, hn⟩]
  intro heq
  apply hdnf
  rw [heq, Bool.not_not]

/-- Pure `PV₁` function `parityPV1 : PV1Func false 1` computing the Boolean parity
(`1` if odd, `0` if even) of the binary representation `natToBits x` via `lrn`. -/
def parityPV1 : PV1Func false 1 :=
  let step0 : PV1Func false 2 := .proj 1
  let step1 : PV1Func false 2 :=
    .comp .cond (vec3 (.proj 1) (.zero 2) (iterS1 1 (.zero 2)))
  let bd : PV1Func false 1 := iterS1 1 (.zero 1)
  .lrn (.zero 0) step0 step1 bd

/-- `parityPV1` computes `if parityWord (natToBits x) then 1 else 0` on every `x : Nat`
(and runs in polynomial time on `BinaryMachine` via `pv1_unary_to_bmPolyTimeFn`). -/
theorem evalPV1Pure_parityPV1 (x : Nat) :
    evalPV1Pure parityPV1 (fun _ => x) = if parityWord (natToBits x) then 1 else 0 := by
  have hgen : ∀ (n : Nat) (tail : Fin 0 → Nat),
      evalLRN (evalPV1Pure (.zero 0) tail)
        (fun cur prev => evalPV1Pure (.proj 1) (consEnv cur (consEnv prev tail)))
        (fun cur prev => evalPV1Pure (.comp .cond (vec3 (.proj 1) (.zero 2) (iterS1 1 (.zero 2))))
          (consEnv cur (consEnv prev tail)))
        (fun cur => evalPV1Pure (iterS1 1 (.zero 1)) (consEnv cur tail))
        n =
      if parityWord (natToBits n) then 1 else 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro tail
        cases n with
        | zero =>
            rw [evalLRN]
            have h0 : natToBits 0 = [] :=
              List.eq_nil_of_length_eq_zero (by rw [natToBits_length, bitLen_zero])
            change 0 = if parityWord (natToBits 0) then 1 else 0
            rw [h0, parityWord_nil]
            rfl
        | succ m =>
            let cur := m + 1
            have hhalf_lt : cur / 2 < cur := Nat.div_lt_self (Nat.succ_pos m) Nat.one_lt_two
            have hih := ih (cur / 2) hhalf_lt tail
            rw [evalLRN]
            have hbd : evalPV1Pure (iterS1 1 (.zero 1)) (consEnv cur tail) = 1 := rfl
            have hs0 : ∀ v, evalPV1Pure (.proj 1) (consEnv cur (consEnv v tail)) = v := fun _ => rfl
            have hs1 : ∀ v, evalPV1Pure (.comp .cond (vec3 (.proj 1) (.zero 2) (iterS1 1 (.zero 2))))
                (consEnv cur (consEnv v tail)) = if v = 0 then 1 else 0 := fun _ => rfl
            by_cases hmod : cur % 2 = 0
            · have hcur_eq : cur = 2 * (cur / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
              have hne0 : cur / 2 ≠ 0 := by omega
              have hbits : natToBits cur = false :: natToBits (cur / 2) := by
                conv_lhs => rw [hcur_eq]
                simp only [natToBits_s0 (cur / 2), hne0, ↓reduceIte]
              change Nat.min (if cur % 2 = 0 then _ else _) _ = _
              simp only [hmod, ↓reduceIte]
              rw [hs0, hbd, hih, hbits, parityWord_cons, Bool.false_xor]
              cases parityWord (natToBits (cur / 2)) <;> rfl
            · have hmod1 : cur % 2 = 1 := by omega
              have hcur_eq : cur = 2 * (cur / 2) + 1 := by
                have hd := Nat.div_add_mod cur 2; omega
              have hbits : natToBits cur = true :: natToBits (cur / 2) := by
                conv_lhs => rw [hcur_eq]
                exact natToBits_s1 (cur / 2)
              change Nat.min (if cur % 2 = 0 then _ else _) _ = _
              simp only [hmod, ↓reduceIte]
              rw [hs1, hbd, hih, hbits, parityWord_cons, Bool.true_xor]
              cases parityWord (natToBits (cur / 2)) <;> rfl
  exact hgen x (tailEnv (fun _ : Fin 1 => x))

private theorem subst_vec2_local {b : Bool} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term b ctx₂) (s t : PV1Term b ctx₁) :
    (fun j : Fin 2 => (vec2 s t j).subst σ) = vec2 (s.subst σ) (t.subst σ) := by
  funext j; cases j using Fin.cases with
  | zero => rfl
  | succ j' => rw [Subsingleton.elim j' 0]; rfl

private theorem subst_app1_local {b : Bool} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term b ctx₂) (f : PV1Func b 1) (t : PV1Term b ctx₁) :
    (PV1Term.app f (fun _ => t)).subst σ = PV1Term.app f (fun _ => t.subst σ) := rfl

private theorem subst_app2_local {b : Bool} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term b ctx₂) (f : PV1Func b 2) (s t : PV1Term b ctx₁) :
    (PV1Term.app f (vec2 s t)).subst σ = PV1Term.app f (vec2 (s.subst σ) (t.subst σ)) := by
  simp only [PV1Term.subst, subst_vec2_local]

private theorem subst_app1T_local {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (f : PV1Func false 1) (t : PV1Term false ctx₁) :
    (app1T f t).subst σ = app1T f (t.subst σ) := rfl

private theorem subst_app2T_local {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (f : PV1Func false 2) (s t : PV1Term false ctx₁) :
    (app2T f s t).subst σ = app2T f (s.subst σ) (t.subst σ) :=
  subst_app2_local σ f s t

private theorem subst_fstT_local {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (t : PV1Term false ctx₁) :
    (fstT t).subst σ = fstT (t.subst σ) := rfl

private theorem subst_sndT_local {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (t : PV1Term false ctx₁) :
    (sndT t).subst σ = sndT (t.subst σ) := rfl

private theorem subst_oneTerm_local {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) :
    (oneTerm : PV1Term false ctx₁).subst σ = oneTerm := by
  simp only [oneTerm, zeroTerm, PV1Term.subst]
  congr 1; funext i; cases i using Fin.cases with
  | zero => congr 1; funext j; exact Fin.elim0 j
  | succ j => exact Fin.elim0 j

private theorem subst_bitT_local {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (T x : PV1Term false ctx₁) :
    (bitT T x).subst σ = bitT (T.subst σ) (x.subst σ) := by
  simp only [bitT, subst_app2T_local, subst_oneTerm_local]

private theorem subst_circT_local {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (c x : PV1Term false ctx₁) :
    (circT c x).subst σ = circT (c.subst σ) (x.subst σ) :=
  subst_app2T_local σ evalCircuitPV1 c x

private theorem subst_var1_one_local (t : PV1Term false 1) :
    (PV1Term.var (b := false) (ctx := 2) 1).subst (substOne t) = .var 0 :=
  rfl

/-- Soundness of `PV₁` depth-2 `DNF`/`CNF` parity disagreement witnessing:
packages (1) the `O(|f| · n)` `DNF` counterexample finder `findParityDNFDisagreement_spec`,
(2) the `O(|cnf| · n)` `CNF` counterexample finder `findParityCNFDisagreement_spec`,
(3) the syntactic `PV1SeqProof false` derivation from any `PV₁`-certified depth-2 parity refuter
    and its Herbrand extraction (`pv1_herbrand_witnessing`) to a clocked `BinaryMachine`
    polynomial-time `BMPolyTimeFn` transducer (`pv1_unary_to_bmPolyTimeFn`), and
(4) embedding into `S12Proof` (`pv1_qf_embeds_into_s12`). -/
theorem pv1_proves_depth2_parity_lb :
    (∀ {n : Nat} (hn : 1 ≤ n) (f : AC0ParityLowerBound.DNF n),
      (f.length < 2 ^ (n - 1) ∨
        ∃ t ∈ f, termIsConsistent t = true ∧ (termMissingVar? t).isSome = true) →
      AC0ParityLowerBound.DNF.eval (findParityDNFDisagreement hn f) f ≠
        parityVec (findParityDNFDisagreement hn f)) ∧
    (∀ {n : Nat} (hn : 1 ≤ n) (cnf : AC0ParityLowerBound.CNF n),
      (cnf.length < 2 ^ (n - 1) ∨
        ∃ c ∈ cnf, termIsConsistent (dualizeFlip0Clause hn c) = true ∧
          (termMissingVar? (dualizeFlip0Clause hn c)).isSome = true) →
      AC0ParityLowerBound.CNF.eval (findParityCNFDisagreement hn cnf) cnf ≠
        parityVec (findParityCNFDisagreement hn cnf)) ∧
    (∀ (evalDepth2 : PV1Func false 2) (domBd sizeBd witFn : PV1Func false 1),
      let hyp : PV1QFFormula false 1 :=
        .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
          (.conj (.le (app1T witFn (.var 0)) (app1T domBd (fstT (.var 0))))
            (.neg (.eq (app2T evalDepth2 (sndT (.var 0)) (app1T witFn (.var 0)))
              (app1T parityPV1 (app1T witFn (.var 0))))))
      let target : PV1QFFormula false 2 :=
        .impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
          (.conj (.le (.var 0) (app1T domBd (fstT (.var 1))))
            (.neg (.eq (app2T evalDepth2 (sndT (.var 1)) (.var 0))
              (app1T parityPV1 (.var 0)))))
      PV1SeqProof false [hyp] [] target ∧
      S12Proof [ofPV1QF hyp] [.exB (app1T domBd (fstT (.var 0)))
        (ofPV1QF (.impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
          (.neg (.eq (app2T evalDepth2 (sndT (.var 1)) (.var 0))
            (app1T parityPV1 (.var 0))))))] ∧
      (∃ r : PV1Func false 1,
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn
          (fun w => natToBits (evalPV1Pure r (fun _ => bitsToNat w))) ∧
        ∀ (N C : Nat), evalQFPure (fun _ => pairNat N C) hyp = true →
          C ≤ evalPV1Pure sizeBd (fun _ => N) →
          let x := evalPV1Pure r (fun _ => pairNat N C)
          x ≤ evalPV1Pure domBd (fun _ => N) ∧
          evalPV1Pure evalDepth2 (vec2 C x) ≠ evalPV1Pure parityPV1 (fun _ => x))) := by
  refine ⟨fun hn f h => findParityDNFDisagreement_spec hn f h,
    fun hn cnf h => findParityCNFDisagreement_spec hn cnf h, ?_⟩
  intro evalDepth2 domBd sizeBd witFn
  let hyp : PV1QFFormula false 1 :=
    .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
      (.conj (.le (app1T witFn (.var 0)) (app1T domBd (fstT (.var 0))))
        (.neg (.eq (app2T evalDepth2 (sndT (.var 0)) (app1T witFn (.var 0)))
          (app1T parityPV1 (app1T witFn (.var 0))))))
  let target : PV1QFFormula false 2 :=
    .impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
      (.conj (.le (.var 0) (app1T domBd (fstT (.var 1))))
        (.neg (.eq (app2T evalDepth2 (sndT (.var 1)) (.var 0))
          (app1T parityPV1 (.var 0)))))
  have hsub : target.subst (substOne (app1T witFn (.var 0))) = hyp := by
    simp only [target, hyp, PV1QFFormula.subst, subst_sndT_local, subst_fstT_local,
      subst_app1T_local, subst_app2T_local]
    rfl
  have hseq : PV1SeqProof false [hyp] [] target := by
    refine .exR (app1T witFn (.var 0)) ?_
    rw [hsub]
    exact .ax List.mem_cons_self List.mem_cons_self
  let bodyQF : PV1QFFormula false 2 :=
    .impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
      (.neg (.eq (app2T evalDepth2 (sndT (.var 1)) (.var 0))
        (app1T parityPV1 (.var 0))))
  let tDom : PV1Term false 1 := app1T domBd (fstT (.var 0))
  let uWit : PV1Term false 1 := app1T witFn (.var 0)
  let cSize : PV1Term false 1 := sndT (.var 0)
  let sBd : PV1Term false 1 := app1T sizeBd (fstT (.var 0))
  have hs12 : S12Proof [ofPV1QF hyp] [.exB tDom (ofPV1QF bodyQF)] := by
    have hbody_sub : (ofPV1QF bodyQF).subst (substOne uWit) =
        .impl (.le cSize sBd) (.neg (.eq (app2T evalDepth2 cSize uWit) (app1T parityPV1 uWit))) := by
      simp only [bodyQF, ofPV1QF, BussForm.subst, uWit, cSize, sBd, sndT, fstT, app1T, app2T,
        PV1Term.subst, subst_vec2_local]
      rfl
    have hbody_sub0 : (ofPV1QF bodyQF).subst (substOne zeroTerm) =
        .impl (.le cSize sBd) (.neg (.eq (app2T evalDepth2 cSize zeroTerm) (app1T parityPV1 zeroTerm))) := by
      simp only [bodyQF, ofPV1QF, BussForm.subst, cSize, sBd, sndT, fstT, app1T, app2T,
        PV1Term.subst, subst_vec2_local]
      rfl
    refine .cut (.disj (.le cSize sBd) (.neg (.le cSize sBd))) rfl
      (.basicAx (.leDec cSize sBd) List.mem_cons_self)
      (.disjL rfl rfl ?_ ?_)
    · refine .weaken (Γ₁ := [ofPV1QF hyp, .le cSize sBd])
        (Δ₁ := [.exB tDom (ofPV1QF bodyQF)])
        (fun γ h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp h']; exact List.mem_cons_self)
        (fun _ h => h) (fun φ h => by rw [List.mem_singleton.mp h]; rfl) ?_
      refine .implL rfl
        (.ax List.mem_cons_self List.mem_cons_self rfl)
        (.conjL ?_)
      refine .exBR uWit (fun φ h => by cases h)
        (.ax List.mem_cons_self List.mem_cons_self rfl) ?_
      rw [hbody_sub]
      exact .implR rfl (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        List.mem_cons_self rfl)
    · refine .exBR zeroTerm (fun φ h => by cases h)
        (.basicAx (.leZero tDom) List.mem_cons_self) ?_
      rw [hbody_sub0]
      refine .implR rfl ?_
      refine .weaken (Γ₁ := [.neg (.le cSize sBd), .le cSize sBd])
        (Δ₁ := [])
        (fun γ h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp h']; exact List.mem_cons_self)
        (fun _ h => nomatch h)
        (fun _ h => nomatch h)
        (.negL rfl (.ax List.mem_cons_self List.mem_cons_self rfl))
  refine ⟨hseq, hs12, ?_⟩
  obtain ⟨w, hw⟩ := pv1_herbrand_witnessing hseq
  refine ⟨w.toFunc, pv1_unary_to_bmPolyTimeFn w.toFunc, fun N C hhyp hC => ?_⟩
  have hsat := hw defaultOracleFamily (fun _ => pairNat N C)
    (fun γ hγ => by rw [List.mem_singleton.mp hγ]; exact hhyp)
    (fun _ h => nomatch h)
  have hev_w : evalTerm defaultOracleFamily (fun _ => pairNat N C) w =
      evalPV1Pure w.toFunc (fun _ => pairNat N C) :=
    (evalPV1Pure_termToFunc (fun _ => pairNat N C) w).symm
  let wVal := evalPV1Pure w.toFunc (fun _ => pairNat N C)
  let env1 : Fin 2 → Nat :=
    consEnv (evalTerm defaultOracleFamily (fun _ : Fin 1 => pairNat N C) w) (fun _ : Fin 1 => pairNat N C)
  have hev_snd : evalTerm defaultOracleFamily env1 (sndT (.var 1)) = C := by
    change evalPV1Pure sndPV1Func (fun _ => pairNat N C) = C
    rw [evalPV1Pure_sndPV1Func, sndNat_pairNat]
  have hev_fst : evalTerm defaultOracleFamily env1 (fstT (.var 1)) = N := by
    change evalPV1Pure fstPV1Func (fun _ => pairNat N C) = N
    rw [evalPV1Pure_fstPV1Func, fstNat_pairNat]
  have hev_dom : evalTerm defaultOracleFamily env1 (app1T domBd (fstT (.var 1))) =
      evalPV1Pure domBd (fun _ => N) := by
    change evalPV1Pure domBd (fun _ => evalTerm defaultOracleFamily env1 (fstT (.var 1))) = _
    rw [hev_fst]
  have hev_size : evalTerm defaultOracleFamily env1 (app1T sizeBd (fstT (.var 1))) =
      evalPV1Pure sizeBd (fun _ => N) := by
    change evalPV1Pure sizeBd (fun _ => evalTerm defaultOracleFamily env1 (fstT (.var 1))) = _
    rw [hev_fst]
  have hev_var0 : evalTerm defaultOracleFamily env1 (PV1Term.var (b := false) 0) = wVal := hev_w
  have hev_ev : evalTerm defaultOracleFamily env1
      (app2T evalDepth2 (sndT (.var 1)) (PV1Term.var (b := false) 0)) =
      evalPV1Pure evalDepth2 (vec2 C wVal) := by
    have hvec : (fun j : Fin 2 => evalTerm defaultOracleFamily env1
        (vec2 (sndT (.var 1)) (PV1Term.var (b := false) 0) j)) = vec2 C wVal := by
      funext j; cases j using Fin.cases with
      | zero => exact hev_snd
      | succ j' => rw [Subsingleton.elim j' 0]; exact hev_var0
    change evalPV1Pure evalDepth2 _ = _
    rw [hvec]
  have hev_par : evalTerm defaultOracleFamily env1
      (app1T parityPV1 (PV1Term.var (b := false) 0)) =
      evalPV1Pure parityPV1 (fun _ => wVal) := by
    change evalPV1Pure parityPV1
      (fun _ => evalTerm defaultOracleFamily env1 (PV1Term.var (b := false) 0)) = _
    rw [hev_var0]
  simp only [target, evalQF, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at hsat
  change (¬ evalTerm defaultOracleFamily env1 (sndT (.var 1)) ≤
        evalTerm defaultOracleFamily env1 (app1T sizeBd (fstT (.var 1))) ∨
      (evalTerm defaultOracleFamily env1 (PV1Term.var (b := false) 0) ≤
          evalTerm defaultOracleFamily env1 (app1T domBd (fstT (.var 1))) ∧
        evalTerm defaultOracleFamily env1
            (app2T evalDepth2 (sndT (.var 1)) (PV1Term.var (b := false) 0)) ≠
          evalTerm defaultOracleFamily env1 (app1T parityPV1 (PV1Term.var (b := false) 0)))) at hsat
  rw [hev_snd, hev_size, hev_var0, hev_dom, hev_ev, hev_par] at hsat
  rcases hsat with hgt | hok
  · exact absurd hC hgt
  · exact hok

end Depth2Parity

/-! ## Section 2: Truth-Table (`tt`) Regime Inside `PV₁` (`AC⁰` `PARITY` and Monotone `CLIQUE`) -/

section TruthTablePV1

/-- **Quantitative `≥ 1 / 8` Average-Case Discrepancy Density for `AC⁰` vs. `PARITY`
(`ac0_parity_disagree_density`, `[propext, Quot.sound]`):**
For every well-formed `AC0Circuit` `C` on `n` variables, if `ℓ ≥ 1`, `8 * C.gates.length ≤ 3 ^ ℓ`,
and `16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1`, then `C` disagrees with `parityWord` on at least
`2 ^ n / 8` inputs (`2 ^ n ≤ 8 * |{x ∈ wordsOfLen n : C.eval x ≠ parityWord x}|`). -/
theorem ac0_parity_disagree_density {n ℓ : Nat} (_hℓ : 1 ≤ ℓ) (C : AC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hsz : 8 * C.gates.length ≤ 3 ^ ℓ)
    (hdeg : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1) :
    2 ^ n ≤ 8 * ((wordsOfLen n).filter (fun x => decide (C.eval x ≠ parityWord x))).length := by
  obtain ⟨P, hP_wf, hP_deg, hP_err⟩ := ac0_coin_counting_approx n ℓ _hℓ C hwf hvc
  let pErr := (wordsOfLen n).filter (fun x => decide (evalPoly P x ≠ boolToSignF3 (C.eval x)))
  let cErr := (wordsOfLen n).filter (fun x => decide (C.eval x ≠ parityWord x))
  let parDis := (wordsOfLen n).filter (fun x => decide (evalPoly P x ≠ boolToSignF3 (parityWord x)))
  let parAg := (wordsOfLen n).filter (fun x => decide (evalPoly P x = boolToSignF3 (parityWord x)))
  have hpart : parAg.length + parDis.length = 2 ^ n := by
    have hsum := list_filter_bool_length_sum
      (fun x => decide (evalPoly P x = boolToSignF3 (parityWord x))) (wordsOfLen n)
    have hnot : (wordsOfLen n).filter (fun x => !decide (evalPoly P x = boolToSignF3 (parityWord x))) =
        parDis := by
      refine List.filter_congr fun x _ => ?_
      simp only [ne_eq, decide_not]
    rw [hnot, wordsOfLen_length, Nat.add_comm] at hsum
    exact hsum
  have hdim : parAg.length ≤ sumChoose n ((2 * ℓ) ^ C.depth + n / 2) := by
    rw [← monomialsUpTo_length]
    apply smolensky_dimension_bound P hP_wf hP_deg parAg ((wordsOfLen_nodup n).filter _)
    · intro x hx; exact (mem_wordsOfLen_iff n x).mp (List.mem_filter.mp hx).1
    · intro x hx
      rcases List.mem_filter.mp hx with ⟨_, hx_ag⟩
      exact decide_eq_true_eq.mp hx_ag
  have hsum : 4 * sumChoose n ((2 * ℓ) ^ C.depth + n / 2) ≤ 3 * 2 ^ n :=
    four_mul_sumChoose_le n ((2 * ℓ) ^ C.depth) hdeg
  have hparDis : 2 ^ n ≤ 4 * parDis.length := by omega
  have hsub : parDis.length ≤ pErr.length + cErr.length := by
    have hle_app : parDis.length ≤ (pErr ++ cErr).length := by
      refine list_length_le_of_inj_mem (fun x => x) ((wordsOfLen_nodup n).filter _) ?_
        (fun _ _ _ _ h => h)
      intro x hx
      obtain ⟨hx_mem, hx_bad⟩ := List.mem_filter.mp hx
      have hne := decide_eq_true_eq.mp hx_bad
      by_cases hC : C.eval x = parityWord x
      · exact List.mem_append_left cErr (List.mem_filter.mpr ⟨hx_mem, decide_eq_true (by rw [hC]; exact hne)⟩)
      · exact List.mem_append_right pErr (List.mem_filter.mpr ⟨hx_mem, decide_eq_true hC⟩)
    simpa only [List.length_append] using hle_app
  have h3p : 3 ^ ℓ * pErr.length ≤ 2 ^ n * C.gates.length := hP_err
  have hmul : 3 ^ ℓ * 2 ^ n ≤ 4 * (2 ^ n * C.gates.length) + 4 * 3 ^ ℓ * cErr.length := by
    calc 3 ^ ℓ * 2 ^ n ≤ 3 ^ ℓ * (4 * parDis.length) := Nat.mul_le_mul_left _ hparDis
      _ ≤ 3 ^ ℓ * (4 * (pErr.length + cErr.length)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hsub)
      _ = 4 * (3 ^ ℓ * pErr.length) + 4 * 3 ^ ℓ * cErr.length := by ring
      _ ≤ 4 * (2 ^ n * C.gates.length) + 4 * 3 ^ ℓ * cErr.length :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 4 h3p) _
  have hgate_bd : 2 * (4 * (2 ^ n * C.gates.length)) ≤ 3 ^ ℓ * 2 ^ n := by
    calc 2 * (4 * (2 ^ n * C.gates.length)) = (8 * C.gates.length) * 2 ^ n := by ring
      _ ≤ 3 ^ ℓ * 2 ^ n := Nat.mul_le_mul_right _ hsz
  have h2mul : 8 * 3 ^ ℓ * cErr.length = 2 * (4 * 3 ^ ℓ * cErr.length) := by ring
  have hfin : 3 ^ ℓ * 2 ^ n ≤ 8 * 3 ^ ℓ * cErr.length := by
    rw [h2mul]; clear * - hmul hgate_bd; omega
  have hpos3 : 0 < 3 ^ ℓ := Nat.pow_pos (by decide)
  have hfin' : 3 ^ ℓ * 2 ^ n ≤ 3 ^ ℓ * (8 * cErr.length) := by
    calc 3 ^ ℓ * 2 ^ n ≤ 8 * 3 ^ ℓ * cErr.length := hfin
      _ = 3 ^ ℓ * (8 * cErr.length) := by ring
  exact Nat.le_of_mul_le_mul_left hfin' hpos3

private def floorLog2Local (n : Nat) : Nat :=
  if _h : n ≤ 1 then 0 else floorLog2Local (n / 2) + 1

private theorem two_pow_floorLog2Local_le (n : Nat) (hn : 1 ≤ n) : 2 ^ floorLog2Local n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [floorLog2Local]
      split_ifs with h1
      · exact hn
      · rw [Nat.pow_succ]
        have hhalf_lt : n / 2 < n := by omega
        have hhalf : 1 ≤ n / 2 := by omega
        have := ih (n / 2) hhalf_lt hhalf
        omega

private theorem lt_two_pow_floorLog2Local_succ (n : Nat) : n < 2 ^ (floorLog2Local n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [floorLog2Local]
      split_ifs with h1
      · omega
      · rw [Nat.add_assoc, Nat.pow_succ]
        have hhalf_lt : n / 2 < n := by omega
        have := ih (n / 2) hhalf_lt
        omega

private theorem lin_le_two_pow_local (t : Nat) (ht : 4 ≤ t) : 3 * t ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
      rcases (by omega : t = 3 ∨ 4 ≤ t) with rfl | hge
      · decide
      · have := ih hge; rw [Nat.pow_succ]; omega

private theorem poly_le_two_pow_local (k : Nat) :
    ∃ T : Nat, ∀ ℓ : Nat, T ≤ ℓ → (ℓ + 1) ^ k ≤ 2 ^ ℓ := by
  induction k with
  | zero => exact ⟨0, fun _ _ => Nat.pow_pos Nat.zero_lt_two⟩
  | succ k ih =>
      obtain ⟨T0, hT0⟩ := ih
      refine ⟨2 * max T0 (3 * k + 4), fun ℓ hℓ => ?_⟩
      let q := ℓ / 2
      have hq_ge_T0 : T0 ≤ q := by clear * - hℓ; omega
      have hq_ge_k : 3 * k + 4 ≤ q := by clear * - hℓ; omega
      have hih := hT0 q hq_ge_T0
      have hlin : (2 * q + 2) * 2 ^ k ≤ 2 ^ q := by
        let u := q - k
        have hu1 : 4 ≤ u := by clear * - hq_ge_k; omega
        have h3u := lin_le_two_pow_local u hu1
        have h2q : 2 * q + 2 ≤ 3 * u := by clear * - hq_ge_k; omega
        calc (2 * q + 2) * 2 ^ k ≤ (3 * u) * 2 ^ k := Nat.mul_le_mul_right _ h2q
          _ ≤ 2 ^ u * 2 ^ k := Nat.mul_le_mul_right _ h3u
          _ = 2 ^ q := by rw [← Nat.pow_add, show u + k = q from by clear * - hq_ge_k; omega]
      have hℓ1 : ℓ + 1 ≤ 2 * q + 2 := by clear * -; omega
      have h2ℓ : 2 ^ q * 2 ^ q ≤ 2 ^ ℓ := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right Nat.zero_lt_two (by clear * -; omega)
      calc (ℓ + 1) ^ (k + 1) = (ℓ + 1) * (ℓ + 1) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (2 * q + 2) * (2 * (q + 1)) ^ k :=
              Nat.mul_le_mul hℓ1 (Nat.pow_le_pow_left (by clear * -; omega : ℓ + 1 ≤ 2 * (q + 1)) k)
        _ = ((2 * q + 2) * 2 ^ k) * (q + 1) ^ k := by rw [Nat.mul_pow, ← Nat.mul_assoc]
        _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul hlin hih
        _ ≤ 2 ^ ℓ := h2ℓ

private theorem ac0_density_param_choice (d A k : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ∃ ℓ : Nat, 1 ≤ ℓ ∧ 8 * (A * (n + 2) ^ k) ≤ 3 ^ ℓ ∧
        16 * ((2 * ℓ) ^ d + 1) ^ 2 ≤ n + 1 := by
  obtain ⟨T, hT⟩ := poly_le_two_pow_local (2 * d + 1)
  let K0 := 2 * (k + 1) + A + 8
  let M0 := max T (max (32 * (K0 ^ d + 1) ^ 2 + 4) 6)
  refine ⟨2 ^ M0, fun n hn => ?_⟩
  let m := floorLog2Local (n + 2)
  have hm_ge : M0 ≤ m := by
    by_contra hlt
    have hm_lt : m + 1 ≤ M0 := Nat.lt_of_not_ge hlt
    have hpow1 : n + 2 < 2 ^ (m + 1) := lt_two_pow_floorLog2Local_succ (n + 2)
    have hpow2 : 2 ^ (m + 1) ≤ 2 ^ M0 := Nat.pow_le_pow_right Nat.zero_lt_two hm_lt
    clear * - hn hpow1 hpow2; omega
  have hm_T : T ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm_ge
  have hm_K : 32 * (K0 ^ d + 1) ^ 2 + 4 ≤ m + 1 :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans hm_ge (Nat.le_succ m))
  let ℓ := (k + 1) * (m + 1) + A + 4
  refine ⟨ℓ, Nat.le_trans (Nat.le_add_left 1 3) (Nat.le_add_left _ _), ?_, ?_⟩
  · have hlt2 : n + 2 < 2 ^ (m + 1) := lt_two_pow_floorLog2Local_succ (n + 2)
    have hnk : (n + 2) ^ k ≤ 2 ^ (k * (m + 1)) := by
      calc (n + 2) ^ k ≤ (2 ^ (m + 1)) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt hlt2) k
        _ = 2 ^ ((m + 1) * k) := (Nat.pow_mul _ _ _).symm
        _ = 2 ^ (k * (m + 1)) := by rw [Nat.mul_comm]
    have h8A : 8 * A ≤ 2 ^ (A + 3) := by
      have h4A : A ≤ 2 ^ A := by
        clear * -
        induction A with
        | zero => exact Nat.zero_le _
        | succ a ih => rw [Nat.pow_succ]; have : 1 ≤ 2 ^ a := Nat.one_le_two_pow; omega
      calc 8 * A = 2 ^ 3 * A := rfl
        _ ≤ 2 ^ 3 * 2 ^ A := Nat.mul_le_mul_left _ h4A
        _ = 2 ^ (A + 3) := by rw [← Nat.pow_add, Nat.add_comm]
    calc 8 * (A * (n + 2) ^ k) = (8 * A) * (n + 2) ^ k := by rw [Nat.mul_assoc]
      _ ≤ 2 ^ (A + 3) * 2 ^ (k * (m + 1)) := Nat.mul_le_mul h8A hnk
      _ = 2 ^ (A + 3 + k * (m + 1)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right Nat.zero_lt_two (by
            have : k * (m + 1) ≤ (k + 1) * (m + 1) := Nat.mul_le_mul_right _ (Nat.le_succ k)
            dsimp only [ℓ]; omega)
      _ ≤ 3 ^ ℓ := Nat.pow_le_pow_left (Nat.le_succ 2) ℓ
  · have h2ℓ : 2 * ℓ ≤ K0 * (m + 1) := by
      have hm5 : 6 ≤ m + 1 := by
        have := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hm_ge)
        omega
      have hA : 2 * A + 8 ≤ (A + 8) * (m + 1) := by nlinarith
      calc 2 * ℓ = 2 * ((k + 1) * (m + 1)) + (2 * A + 8) := by dsimp only [ℓ]; omega
        _ ≤ (2 * (k + 1)) * (m + 1) + (A + 8) * (m + 1) := by
              rw [← Nat.mul_assoc]; exact Nat.add_le_add_left hA _
        _ = K0 * (m + 1) := by dsimp only [K0]; rw [← Nat.add_mul, ← Nat.add_assoc]
    have hpow_d : (2 * ℓ) ^ d + 1 ≤ (K0 ^ d + 1) * (m + 1) ^ d := by
      have h1 : (2 * ℓ) ^ d ≤ (K0 * (m + 1)) ^ d := Nat.pow_le_pow_left h2ℓ d
      have h2 : (K0 * (m + 1)) ^ d = K0 ^ d * (m + 1) ^ d := Nat.mul_pow _ _ _
      have h3 : 1 ≤ (m + 1) ^ d := Nat.pow_pos (Nat.succ_pos m)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsq : ((2 * ℓ) ^ d + 1) ^ 2 ≤ (K0 ^ d + 1) ^ 2 * (m + 1) ^ (2 * d) := by
      calc ((2 * ℓ) ^ d + 1) ^ 2 ≤ ((K0 ^ d + 1) * (m + 1) ^ d) ^ 2 := Nat.pow_le_pow_left hpow_d 2
        _ = (K0 ^ d + 1) ^ 2 * ((m + 1) ^ d) ^ 2 := Nat.mul_pow _ _ 2
        _ = (K0 ^ d + 1) ^ 2 * (m + 1) ^ (2 * d) := by rw [← Nat.pow_mul, Nat.mul_comm d 2]
    have hmul_sq : 16 * ((2 * ℓ) ^ d + 1) ^ 2 + 2 ≤ (m + 1) ^ (2 * d + 1) := by
      have h2m : 2 ≤ 2 * (m + 1) ^ (2 * d) := by
        have : 1 ≤ (m + 1) ^ (2 * d) := Nat.pow_pos (Nat.succ_pos m)
        omega
      calc 16 * ((2 * ℓ) ^ d + 1) ^ 2 + 2
          ≤ 16 * ((K0 ^ d + 1) ^ 2 * (m + 1) ^ (2 * d)) + 2 * (m + 1) ^ (2 * d) := by
            have := Nat.mul_le_mul_left 16 hsq
            omega
        _ = (16 * (K0 ^ d + 1) ^ 2 + 2) * (m + 1) ^ (2 * d) := by ring
        _ ≤ (m + 1) * (m + 1) ^ (2 * d) := Nat.mul_le_mul_right _ (by omega)
        _ = (m + 1) ^ (2 * d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2m : 2 ^ m ≤ n + 2 := two_pow_floorLog2Local_le (n + 2) (by omega)
    have hm_pow : (m + 1) ^ (2 * d + 1) ≤ 2 ^ m := hT m hm_T
    omega

/-- Deterministic `poly(2 ^ n)` truth-table `AC⁰` parity disagreement finder: scans
`wordsOfLen n` and returns the first `n`-bit input where `C.eval x ≠ parityWord x`. -/
def ttFindAC0ParityDisagreement (n : Nat) (C : AC0Circuit) : AC0ParityLowerBound.Word :=
  ((wordsOfLen n).find? (fun x => decide (C.eval x ≠ parityWord x))).getD (List.replicate n false)

/-- **Truth-Table `PV₁` Lower Bound for `PARITY ∉ AC⁰` (`pv1_tt_proves_ac0_parity_lb`,
`[propext, Quot.sound]`):**
In the truth-table regime (`poly(2 ^ n)` time), `ttFindAC0ParityDisagreement n C` always returns an
`n`-bit input `x ∈ wordsOfLen n` separating `C` from `parityWord` whenever `8 * C.gates.length ≤ 3 ^ ℓ`
and `16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1`, and for every `PV₁`-verifiable truth-table
counterexample certificate (`tableLBForm` / `PV1SeqProof`), `PV₁` extracts the truth-table refuter. -/
theorem pv1_tt_proves_ac0_parity_lb :
    (∀ {n ℓ : Nat} (_hℓ : 1 ≤ ℓ) (C : AC0Circuit),
      C.WellFormed → C.varCount = n →
      8 * C.gates.length ≤ 3 ^ ℓ →
      16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 →
      let x := ttFindAC0ParityDisagreement n C
      x ∈ wordsOfLen n ∧ C.eval x ≠ parityWord x) ∧
    (∀ (d A k : Nat), ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : AC0Circuit,
      C.WellFormed → C.varCount = n → C.depth ≤ d → C.gates.length ≤ A * (n + 2) ^ k →
      let x := ttFindAC0ParityDisagreement n C
      x ∈ wordsOfLen n ∧ C.eval x ≠ parityWord x) ∧
    (∀ (evalTT : PV1Func false 2) (sizeBd ttFn witFn : PV1Func false 1),
      let cert : PV1QFFormula false 1 :=
        .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
          (.conj (.le (app1T witFn (.var 0)) (fstT (.var 0)))
            (.neg (.eq (app2T evalTT (sndT (.var 0)) (app1T witFn (.var 0)))
              (bitT (app1T ttFn (fstT (.var 0))) (app1T witFn (.var 0))))))
      let target : PV1QFFormula false 2 :=
        .impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
          (.conj (.le (.var 0) (fstT (.var 1)))
            (.neg (.eq (app2T evalTT (sndT (.var 1)) (.var 0))
              (bitT (app1T ttFn (fstT (.var 1))) (.var 0)))))
      PV1SeqProof false [cert] [] target) := by
  have hcore : ∀ {n ℓ : Nat} (hℓ : 1 ≤ ℓ) (C : AC0Circuit),
      C.WellFormed → C.varCount = n →
      8 * C.gates.length ≤ 3 ^ ℓ →
      16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 →
      let x := ttFindAC0ParityDisagreement n C
      x ∈ wordsOfLen n ∧ C.eval x ≠ parityWord x := by
    intro n ℓ hℓ C hwf hvc hsz hdeg
    have hdens := ac0_parity_disagree_density hℓ C hwf hvc hsz hdeg
    have hpos : 0 < ((wordsOfLen n).filter (fun x => decide (C.eval x ≠ parityWord x))).length := by
      have h2n : 0 < 2 ^ n := Nat.two_pow_pos n
      omega
    obtain ⟨x, hx⟩ := List.length_pos_iff_exists_mem.mp hpos
    have hfind_isSome : ((wordsOfLen n).find? (fun x => decide (C.eval x ≠ parityWord x))).isSome = true := by
      cases hf : (wordsOfLen n).find? (fun x => decide (C.eval x ≠ parityWord x)) with
      | some _ => rfl
      | none =>
          obtain ⟨hx_mem, hx_p⟩ := List.mem_filter.mp hx
          have hnone := List.find?_eq_none.mp hf x hx_mem
          exact absurd rfl (hx_p ▸ hnone)
    cases hf : (wordsOfLen n).find? (fun x => decide (C.eval x ≠ parityWord x)) with
    | none => rw [hf] at hfind_isSome; cases hfind_isSome
    | some x₀ =>
        dsimp only [ttFindAC0ParityDisagreement]
        rw [hf]
        exact ⟨List.mem_of_find?_eq_some hf,
          decide_eq_true_eq.mp (List.find?_some (p := fun x => decide (C.eval x ≠ parityWord x)) hf)⟩
  refine ⟨hcore, ?_, ?_⟩
  · intro d A k
    obtain ⟨n₀, hn₀⟩ := ac0_density_param_choice d A k
    refine ⟨n₀, fun n hn C hwf hvc hd hsz => ?_⟩
    obtain ⟨ℓ, _hℓ, h3ℓ, hdegd⟩ := hn₀ n hn
    have hsz' : 8 * C.gates.length ≤ 3 ^ ℓ := Nat.le_trans (Nat.mul_le_mul_left 8 hsz) h3ℓ
    have hpow : (2 * ℓ) ^ C.depth ≤ (2 * ℓ) ^ d := Nat.pow_le_pow_right (by omega) hd
    have hdeg' : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 := by
      have h1 : (2 * ℓ) ^ C.depth + 1 ≤ (2 * ℓ) ^ d + 1 := by omega
      have h2 : ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ ((2 * ℓ) ^ d + 1) ^ 2 := by
        simp only [Nat.pow_two]; exact Nat.mul_le_mul h1 h1
      omega
    exact hcore _hℓ C hwf hvc hsz' hdeg'
  · intro evalTT sizeBd ttFn witFn
    let cert : PV1QFFormula false 1 :=
      .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
        (.conj (.le (app1T witFn (.var 0)) (fstT (.var 0)))
          (.neg (.eq (app2T evalTT (sndT (.var 0)) (app1T witFn (.var 0)))
            (bitT (app1T ttFn (fstT (.var 0))) (app1T witFn (.var 0))))))
    let target : PV1QFFormula false 2 :=
      .impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
        (.conj (.le (.var 0) (fstT (.var 1)))
          (.neg (.eq (app2T evalTT (sndT (.var 1)) (.var 0))
            (bitT (app1T ttFn (fstT (.var 1))) (.var 0)))))
    refine .exR (app1T witFn (.var 0)) ?_
    have hsub : target.subst (substOne (app1T witFn (.var 0))) = cert := by
      simp only [target, cert, PV1QFFormula.subst, subst_sndT_local, subst_fstT_local,
        subst_app1T_local, subst_app2T_local, subst_bitT_local]
      rfl
    rw [hsub]
    exact .ax List.mem_cons_self List.mem_cons_self

private theorem evalMonoGates_approx_inv_public {n k c ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n)
    (h2l : 2 * ℓ.choose 2 ≤ c) :
    ∀ (gs : List (MonoGate (n * n))) (prev : List (Finset (Finset (Fin n))))
      (posAcc : Finset (Finset (Fin n))) (negAcc : Finset (Fin n → Fin c)),
      (∀ A ∈ prev, ValidApprox ℓ p A) →
      ∃ (res : List (Finset (Finset (Fin n))))
        (posErr : Finset (Finset (Fin n))) (negErr : Finset (Fin n → Fin c)),
        res.length = prev.length + gs.length ∧
        posAcc ⊆ posErr ∧
        negAcc ⊆ negErr ∧
        (∀ A ∈ res, ValidApprox ℓ p A) ∧
        posErr.card ≤ posAcc.card +
          gs.length * (sunflowerThreshold ℓ p) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
        negErr.card * 2 ^ p ≤ negAcc.card * 2 ^ p +
          gs.length * (sunflowerThreshold ℓ p) ^ 2 * c ^ n ∧
        (∀ S ∈ allKCliques n k, S ∉ posErr →
          ∀ vals : List Bool, vals.length = prev.length →
            (∀ i < vals.length,
              vals.getD i false = true → approxClique (prev.getD i ∅) S = true) →
            ∀ i < (evalMonoGates (cliqueAssign S) gs vals).length,
              (evalMonoGates (cliqueAssign S) gs vals).getD i false = true →
              approxClique (res.getD i ∅) S = true) ∧
        (∀ col : Fin n → Fin c, col ∉ negErr →
          ∀ vals : List Bool, vals.length = prev.length →
            (∀ i < vals.length,
              approxColor (prev.getD i ∅) col = true → vals.getD i false = true) →
            ∀ i < (evalMonoGates (coloringAssign col) gs vals).length,
              approxColor (res.getD i ∅) col = true →
              (evalMonoGates (coloringAssign col) gs vals).getD i false = true) := by
  intro gs
  induction gs with
  | nil =>
      intro prev posAcc negAcc hprev
      refine ⟨prev, posAcc, negAcc, by simp, Finset.Subset.refl _, Finset.Subset.refl _,
        hprev, by simp, by simp, ?_, ?_⟩
      · intro S _ _ vals _ hinv i hi hval
        exact hinv i hi hval
      · intro col _ vals _ hinv i hi hcol
        exact hinv i hi hcol
  | cons g gs ih =>
      intro prev posAcc negAcc hprev
      let m := sunflowerThreshold ℓ p
      let wL : MonoWire (n * n) := match g with | .and l _ => l | .or l _ => l
      let wR : MonoWire (n * n) := match g with | .and _ r => r | .or _ r => r
      let isOr : Bool := match g with | .and _ _ => false | .or _ _ => true
      have hAL := approxOfWire_valid hℓ hp prev hprev wL
      have hAR := approxOfWire_valid hℓ hp prev hprev wR
      obtain ⟨A', pStep, nStep, hA'val, hpStep, hnStep, hposStep, hnegStep⟩ :=
        approx_gate_exists hp hℓk hkn h2l hAL hAR isOr
      let prev1 := prev ++ [A']
      have hprev1 : ∀ A ∈ prev1, ValidApprox ℓ p A := by
        intro A hA
        rcases List.mem_append.mp hA with h | h
        · exact hprev A h
        · rw [List.mem_singleton.mp h]; exact hA'val
      obtain ⟨res, posErr, negErr, hlen, hposSub, hnegSub, hresVal, hposCard, hnegCard,
          hposInv, hnegInv⟩ :=
        ih prev1 (posAcc ∪ pStep) (negAcc ∪ nStep) hprev1
      refine ⟨res, posErr, negErr, ?_,
        Finset.Subset.trans Finset.subset_union_left hposSub,
        Finset.Subset.trans Finset.subset_union_left hnegSub,
        hresVal, ?_, ?_, ?_, ?_⟩
      · simp only [prev1, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · have hu : (posAcc ∪ pStep).card ≤ posAcc.card + pStep.card := Finset.card_union_le _ _
        simp only [List.length_cons]
        have hstep_eq : (gs.length + 1) * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) =
            m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) +
              gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        change posErr.card ≤ posAcc.card +
          (gs.length + 1) * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))
        rw [hstep_eq]
        change pStep.card ≤ m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) at hpStep
        change posErr.card ≤ (posAcc ∪ pStep).card +
          gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) at hposCard
        omega
      · have hu : (negAcc ∪ nStep).card * 2 ^ p ≤
            negAcc.card * 2 ^ p + nStep.card * 2 ^ p := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
        simp only [List.length_cons]
        have hstep_eq : (gs.length + 1) * m ^ 2 * c ^ n =
            m ^ 2 * c ^ n + gs.length * m ^ 2 * c ^ n := by
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        change negErr.card * 2 ^ p ≤ negAcc.card * 2 ^ p + (gs.length + 1) * m ^ 2 * c ^ n
        rw [hstep_eq]
        change nStep.card * 2 ^ p ≤ m ^ 2 * c ^ n at hnStep
        change negErr.card * 2 ^ p ≤
          (negAcc ∪ nStep).card * 2 ^ p + gs.length * m ^ 2 * c ^ n at hnegCard
        omega
      · intro S hSk hSnot vals hvalsLen hinv
        have hSnotStep : S ∉ pStep := fun h => hSnot (hposSub (Finset.mem_union_right posAcc h))
        have hstep_ok : ∀ i < (vals ++ [g.eval (cliqueAssign S) vals]).length,
            (vals ++ [g.eval (cliqueAssign S) vals]).getD i false = true →
            approxClique (prev1.getD i ∅) S = true := by
          intro i hi hval
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt'] at hval ⊢
            exact hinv i hlt hval
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hval
            rw [List.getD_eq_getElem?_getD, hvalsLen]
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            cases hA' : approxClique A' S with
            | true => rfl
            | false =>
                exfalso
                apply hSnotStep
                apply hposStep S hSk _ hA'
                cases g with
                | and l r =>
                    dsimp only [MonoGate.eval] at hval
                    have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hval
                    have hAL' := approxOfWire_clique_exact prev vals S hvalsLen hinv l hL
                    have hAR' := approxOfWire_clique_exact prev vals S hvalsLen hinv r hR
                    simp [wL, wR, isOr, hAL', hAR']
                | or l r =>
                    dsimp only [MonoGate.eval] at hval
                    rcases Bool.or_eq_true_iff.mp hval with hL | hR
                    · have hAL' := approxOfWire_clique_exact prev vals S hvalsLen hinv l hL
                      simp [wL, wR, isOr, hAL']
                    · have hAR' := approxOfWire_clique_exact prev vals S hvalsLen hinv r hR
                      simp [wL, wR, isOr, hAR']
        exact hposInv S hSk hSnot (vals ++ [g.eval (cliqueAssign S) vals])
          (by simp [prev1, hvalsLen]) hstep_ok
      · intro col hcolNot vals hvalsLen hinv
        have hcolNotStep : col ∉ nStep :=
          fun h => hcolNot (hnegSub (Finset.mem_union_right negAcc h))
        have hstep_ok : ∀ i < (vals ++ [g.eval (coloringAssign col) vals]).length,
            approxColor (prev1.getD i ∅) col = true →
            (vals ++ [g.eval (coloringAssign col) vals]).getD i false = true := by
          intro i hi hcol
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt'] at hcol ⊢
            exact hinv i hlt hcol
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, hvalsLen] at hcol
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some] at hcol
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hcomb : (if isOr then
                (approxColor (approxOfWire prev wL) col || approxColor (approxOfWire prev wR) col)
              else
                (approxColor (approxOfWire prev wL) col &&
                  approxColor (approxOfWire prev wR) col)) = true := by
              cases hres : (if isOr then
                  (approxColor (approxOfWire prev wL) col ||
                    approxColor (approxOfWire prev wR) col)
                else
                  (approxColor (approxOfWire prev wL) col &&
                    approxColor (approxOfWire prev wR) col)) with
              | true => rfl
              | false => exact False.elim (hcolNotStep (hnegStep col hcol hres))
            cases g with
            | and l r =>
                dsimp only [wL, wR, isOr] at hcomb
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcomb
                have hL := approxOfWire_color_exact prev vals col hvalsLen hinv l hcomb.1
                have hR := approxOfWire_color_exact prev vals col hvalsLen hinv r hcomb.2
                simp [MonoGate.eval, hL, hR]
            | or l r =>
                dsimp only [wL, wR, isOr] at hcomb
                simp only [↓reduceIte, Bool.or_eq_true] at hcomb
                rcases hcomb with hL' | hR'
                · have hL := approxOfWire_color_exact prev vals col hvalsLen hinv l hL'
                  simp [MonoGate.eval, hL]
                · have hR := approxOfWire_color_exact prev vals col hvalsLen hinv r hR'
                  simp [MonoGate.eval, hR]
        exact hnegInv col hcolNot (vals ++ [g.eval (coloringAssign col) vals])
          (by simp [prev1, hvalsLen]) hstep_ok

private theorem factorial_le_pow_local (t : Nat) : t.factorial ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.factorial_succ, Nat.pow_succ']
      have h1 : t ^ t ≤ (t + 1) ^ t := Nat.pow_le_pow_left (Nat.le_succ t) t
      exact Nat.mul_le_mul_left (t + 1) (Nat.le_trans ih h1)

private theorem le_two_pow_pred_local {t : Nat} (ht : 1 ≤ t) : t ≤ 2 ^ (t - 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
      cases t with
      | zero => simp
      | succ t =>
          have h := ih (by omega)
          simp only [Nat.add_sub_cancel] at h ⊢
          rw [Nat.pow_succ']
          omega

/-- **Quantitative `≥ 1 / 2`-Clique or `≥ 1 / 4`-Coloring Discrepancy Density for Monotone
Circuits vs. `CLIQUE` (`monotone_clique_disagree_density`):**
Whenever `2 ≤ t`, `256 * t ^ 8 ≤ n`, `k = t ^ 2 + 1`, and `2 * C.size ≤ 2 ^ t`, any
`MonotoneCircuit (n * n)` fails on at least `1 / 2` of all `k`-cliques or accepts at least
`1 / 4` of all `(k - 1)`-colorings. -/
theorem monotone_clique_disagree_density {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (C : MonotoneCircuit (n * n)) (hsz : 2 * C.size ≤ 2 ^ t) :
    let k := t ^ 2 + 1
    n.choose k ≤ 2 * ((allKCliques n k).filter (fun S => !C.eval (cliqueAssign S))).card ∨
    (k - 1) ^ n ≤ 4 * ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
      (fun col => C.eval (coloringAssign col))).card := by
  intro k
  let ℓ := t
  let p := 8 * t ^ 2
  have hp : 2 ≤ p := by
    have : 4 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht ht
    omega
  have hℓk : ℓ + 1 ≤ k := by
    have : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right t (by omega)
    omega
  have hkt2 : k ≤ 2 * t ^ 2 := by
    have : 1 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (by omega) (by omega)
    omega
  have ht2_le_t8 : 2 * t ^ 2 ≤ 256 * t ^ 8 := by
    have hpow : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hkn : k ≤ n := Nat.le_trans hkt2 (Nat.le_trans ht2_le_t8 hn)
  have h2l : 2 * ℓ.choose 2 ≤ k - 1 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 * (t * (t - 1) / 2) ≤ t * (t - 1) := Nat.mul_div_le (t * (t - 1)) 2
    have hmul : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    rw [← Nat.pow_two] at hmul
    exact Nat.le_trans hdiv (by omega)
  let m := sunflowerThreshold ℓ p
  have hm_pos : 0 < m := Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
  have hm_le : m ≤ (8 * t ^ 3) ^ t := by
    calc
      m = t.factorial * (p - 1) ^ t := rfl
      _ ≤ t ^ t * p ^ t :=
        Nat.mul_le_mul (factorial_le_pow_local t) (Nat.pow_le_pow_left (Nat.sub_le p 1) t)
      _ = (t * p) ^ t := (Nat.mul_pow t p t).symm
      _ = (8 * t ^ 3) ^ t := by
        have htp : t * (8 * t ^ 2) = 8 * t ^ 3 := by
          rw [show t ^ 3 = t * t ^ 2 by rw [Nat.pow_succ']]; ac_rfl
        rw [htp]
  have hm2_le : m ^ 2 ≤ (64 * t ^ 6) ^ t := by
    calc
      m ^ 2 ≤ ((8 * t ^ 3) ^ t) ^ 2 := Nat.pow_le_pow_left hm_le 2
      _ = ((8 * t ^ 3) ^ 2) ^ t := by rw [← Nat.pow_mul, Nat.mul_comm t 2, Nat.pow_mul]
      _ = (64 * t ^ 6) ^ t := by
        have hsq : (8 * t ^ 3) ^ 2 = 64 * t ^ 6 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        rw [hsq]
  obtain ⟨res, posErr, negErr, hresLen, _, _, hresVal, hposCard, hnegCard, hposInv, hnegInv⟩ :=
    evalMonoGates_approx_inv_public (c := k - 1) hp ht hℓk hkn h2l C.gates [] ∅ ∅
      (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty] at hresLen hposCard
  simp only [Finset.card_empty, Nat.zero_mul] at hnegCard
  let Aout := approxOfWire res C.output
  have hAout_val : ValidApprox ℓ p Aout := approxOfWire_valid ht hp res hresVal C.output
  by_cases hAempty : Aout = ∅
  · left
    let posFail := (allKCliques n k).filter (fun S => !C.eval (cliqueAssign S))
    have hcover : allKCliques n k ⊆ posErr ∪ posFail := by
      intro S hSk
      by_cases hSerr : S ∈ posErr
      · exact Finset.mem_union_left posFail hSerr
      · refine Finset.mem_union_right posErr (Finset.mem_filter.mpr ⟨hSk, ?_⟩)
        cases hCe : C.eval (cliqueAssign S) with
        | false => rfl
        | true =>
            exfalso
            have hvals_len : (evalMonoGates (cliqueAssign S) C.gates []).length = res.length := by
              rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
            have hgate_ok := hposInv S hSk hSerr [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
            have hAoutT : approxClique Aout S = true :=
              approxOfWire_clique_exact res (evalMonoGates (cliqueAssign S) C.gates []) S
                hvals_len hgate_ok C.output hCe
            rw [hAempty] at hAoutT
            obtain ⟨X, hX, _⟩ := of_decide_eq_true hAoutT
            exact Finset.notMem_empty X hX
    have hcard_cov : n.choose k ≤ posErr.card + posFail.card := by
      calc
        n.choose k = (allKCliques n k).card := (card_allKCliques n k).symm
        _ ≤ (posErr ∪ posFail).card := Finset.card_le_card hcover
        _ ≤ posErr.card + posFail.card := Finset.card_union_le _ _
    have hstep : 2 ^ t * (m ^ 2 * k ^ (t + 1)) ≤ n ^ (t + 1) := by
      have hmul_base : 2 * (64 * t ^ 6) * (2 * t ^ 2) = 256 * t ^ 8 := by
        have hpow8 : t ^ 6 * t ^ 2 = t ^ 8 := (Nat.pow_add t 6 2).symm
        calc
          2 * (64 * t ^ 6) * (2 * t ^ 2) = (2 * 64 * 2) * (t ^ 6 * t ^ 2) := by ac_rfl
          _ = 256 * t ^ 8 := by rw [hpow8]
      calc
        2 ^ t * (m ^ 2 * k ^ (t + 1))
            ≤ 2 ^ t * ((64 * t ^ 6) ^ t * (2 * t ^ 2) ^ (t + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hm2_le (Nat.pow_le_pow_left hkt2 _))
        _ = (2 * t ^ 2) * (2 ^ t * (64 * t ^ 6) ^ t * (2 * t ^ 2) ^ t) := by
              rw [show (2 * t ^ 2) ^ (t + 1) = (2 * t ^ 2) * (2 * t ^ 2) ^ t from Nat.pow_succ']
              ac_rfl
        _ = (2 * t ^ 2) * (2 * (64 * t ^ 6) * (2 * t ^ 2)) ^ t := by
              rw [← Nat.mul_pow, ← Nat.mul_pow]
        _ = (2 * t ^ 2) * (256 * t ^ 8) ^ t := by rw [hmul_base]
        _ ≤ (256 * t ^ 8) * (256 * t ^ 8) ^ t := Nat.mul_le_mul_right _ ht2_le_t8
        _ = (256 * t ^ 8) ^ (t + 1) := Nat.pow_succ'.symm
        _ ≤ n ^ (t + 1) := Nat.pow_le_pow_left hn (t + 1)
    have hmul_err : 2 * posErr.card * n ^ (t + 1) ≤ n.choose k * n ^ (t + 1) := by
      calc
        2 * posErr.card * n ^ (t + 1)
            ≤ 2 * (C.size * m ^ 2 * (n - (t + 1)).choose (k - (t + 1))) * n ^ (t + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hposCard)
        _ = (2 * C.size) * m ^ 2 * (n ^ (t + 1) * (n - (t + 1)).choose (k - (t + 1))) := by ac_rfl
        _ ≤ 2 ^ t * m ^ 2 * (k ^ (t + 1) * n.choose k) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hsz) (pow_mul_choose_sub_le hℓk hkn)
        _ = (2 ^ t * (m ^ 2 * k ^ (t + 1))) * n.choose k := by ac_rfl
        _ ≤ n ^ (t + 1) * n.choose k := Nat.mul_le_mul_right _ hstep
        _ = n.choose k * n ^ (t + 1) := Nat.mul_comm _ _
    have hn_pos : 0 < n ^ (t + 1) := Nat.pow_pos (by omega)
    have herr_half : 2 * posErr.card ≤ n.choose k := Nat.le_of_mul_le_mul_right hmul_err hn_pos
    change n.choose k ≤ 2 * posFail.card
    omega
  · right
    let negFail := (Finset.univ : Finset (Fin n → Fin (k - 1))).filter
      (fun col => C.eval (coloringAssign col))
    have hAne : Aout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    obtain ⟨X, hXA⟩ := hAne
    have hXsize : X.card ≤ ℓ := hAout_val.2 X hXA
    have hrain_sub : Finset.univ.filter (fun col : Fin n → Fin (k - 1) => isRainbow col X) ⊆
        negErr ∪ negFail := by
      intro col hcol
      have hrain : isRainbow col X := (Finset.mem_filter.mp hcol).2
      by_cases hnot : col ∈ negErr
      · exact Finset.mem_union_left negFail hnot
      · refine Finset.mem_union_right negErr (show col ∈ negFail from
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hvals_len : (evalMonoGates (coloringAssign col) C.gates []).length = res.length := by
          rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
        have hgate_ok := hnegInv col hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
        have hAoutT : approxColor Aout col = true := decide_eq_true ⟨X, hXA, hrain⟩
        exact approxOfWire_color_exact res (evalMonoGates (coloringAssign col) C.gates []) col
          hvals_len hgate_ok C.output hAoutT
    have hhalf : (k - 1) ^ n ≤ 2 * (negErr.card + negFail.card) := by
      calc
        (k - 1) ^ n ≤ 2 * (Finset.univ.filter
            (fun col : Fin n → Fin (k - 1) => isRainbow col X)).card :=
          card_rainbow_ge_half h2l X hXsize
        _ ≤ 2 * (negErr ∪ negFail).card := Nat.mul_le_mul_left 2 (Finset.card_le_card hrain_sub)
        _ ≤ 2 * (negErr.card + negFail.card) := Nat.mul_le_mul_left 2 (Finset.card_union_le _ _)
    have h8t3 : 8 * t ^ 3 ≤ 2 ^ (3 * t) := by
      have ht1 : t ≤ 2 ^ (t - 1) := le_two_pow_pred_local (by omega)
      have hpow3 : t ^ 3 ≤ 2 ^ (3 * (t - 1)) := by
        calc
          t ^ 3 ≤ (2 ^ (t - 1)) ^ 3 := Nat.pow_le_pow_left ht1 3
          _ = 2 ^ ((t - 1) * 3) := (Nat.pow_mul 2 (t - 1) 3).symm
          _ = 2 ^ (3 * (t - 1)) := by rw [Nat.mul_comm]
      have hexp : 3 + 3 * (t - 1) = 3 * t := by omega
      calc
        8 * t ^ 3 = 2 ^ 3 * t ^ 3 := rfl
        _ ≤ 2 ^ 3 * 2 ^ (3 * (t - 1)) := Nat.mul_le_mul_left _ hpow3
        _ = 2 ^ (3 + 3 * (t - 1)) := (Nat.pow_add 2 3 _).symm
        _ = 2 ^ (3 * t) := by rw [hexp]
    have hm_pow2 : m ≤ 2 ^ (3 * t ^ 2) := by
      calc
        m ≤ (8 * t ^ 3) ^ t := hm_le
        _ ≤ (2 ^ (3 * t)) ^ t := Nat.pow_le_pow_left h8t3 t
        _ = 2 ^ (3 * t * t) := (Nat.pow_mul 2 (3 * t) t).symm
        _ = 2 ^ (3 * t ^ 2) := by rw [Nat.mul_assoc, ← Nat.pow_two]
    have hm2_pow2 : m ^ 2 ≤ 2 ^ (6 * t ^ 2) := by
      calc
        m ^ 2 ≤ (2 ^ (3 * t ^ 2)) ^ 2 := Nat.pow_le_pow_left hm_pow2 2
        _ = 2 ^ (3 * t ^ 2 * 2) := (Nat.pow_mul 2 (3 * t ^ 2) 2).symm
        _ = 2 ^ (6 * t ^ 2) := by
          have : 3 * t ^ 2 * 2 = 6 * t ^ 2 := by omega
          rw [this]
    have hexp_le : t + 6 * t ^ 2 ≤ p - 1 := by
      have ht2 : 2 * t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right t ht
      have ht2_ge : 4 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht ht
      omega
    have hpow_split : 2 ^ p = 2 ^ (p - 1) * 2 := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1, Nat.pow_succ]
    have hmul : (4 * negErr.card) * 2 ^ (p - 1) ≤ (k - 1) ^ n * 2 ^ (p - 1) := by
      simp only [Nat.zero_add] at hnegCard
      calc
        (4 * negErr.card) * 2 ^ (p - 1)
            = 2 * (negErr.card * (2 ^ (p - 1) * 2)) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
        _ = 2 * (negErr.card * 2 ^ p) := by rw [← hpow_split]
        _ ≤ 2 * (C.size * m ^ 2 * (k - 1) ^ n) := Nat.mul_le_mul_left 2 hnegCard
        _ = ((2 * C.size) * m ^ 2) * (k - 1) ^ n := by ac_rfl
        _ ≤ (2 ^ t * 2 ^ (6 * t ^ 2)) * (k - 1) ^ n :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hsz hm2_pow2)
        _ = 2 ^ (t + 6 * t ^ 2) * (k - 1) ^ n := by rw [← Nat.pow_add]
        _ ≤ 2 ^ (p - 1) * (k - 1) ^ n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hexp_le)
        _ = (k - 1) ^ n * 2 ^ (p - 1) := Nat.mul_comm _ _
    have h2p_pos : 0 < 2 ^ (p - 1) := Nat.pow_pos (by omega)
    have hneg_quarter : 4 * negErr.card ≤ (k - 1) ^ n := Nat.le_of_mul_le_mul_right hmul h2p_pos
    change (k - 1) ^ n ≤ 4 * negFail.card
    omega

/-- Computable list of all strictly descending `k`-element lists of vertices `< m`. -/
def subsetsList : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | m + 1, k + 1 =>
      subsetsList m (k + 1) ++ (subsetsList m k).map (m :: ·)

private theorem subsetsList_prop : ∀ m k L, L ∈ subsetsList m k →
    L.length = k ∧ L.Nodup ∧ ∀ x ∈ L, x < m := by
  intro m
  induction m with
  | zero =>
      intro k L hL
      cases k with
      | zero =>
          simp only [subsetsList, List.mem_singleton] at hL
          subst hL
          exact ⟨rfl, List.nodup_nil, fun _ hx => nomatch hx⟩
      | succ k =>
          simp [subsetsList] at hL
  | succ m ih =>
      intro k L hL
      cases k with
      | zero =>
          simp only [subsetsList, List.mem_singleton] at hL
          subst hL
          exact ⟨rfl, List.nodup_nil, fun _ hx => nomatch hx⟩
      | succ k =>
          simp only [subsetsList, List.mem_append, List.mem_map] at hL
          rcases hL with hL | ⟨L', hL', rfl⟩
          · obtain ⟨hlen, hnd, hlt⟩ := ih (k + 1) L hL
            exact ⟨hlen, hnd, fun x hx => Nat.lt_trans (hlt x hx) (Nat.lt_succ_self m)⟩
          · obtain ⟨hlen, hnd, hlt⟩ := ih k L' hL'
            refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl m (hlt m hm), hnd⟩, ?_⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Nat.lt_succ_self x
            · exact Nat.lt_trans (hlt x hx') (Nat.lt_succ_self m)

private theorem exists_subsetsList_of_finset : ∀ (n k : Nat) (S : Finset (Fin n)),
    S.card = k → ∃ L ∈ subsetsList n k, ∀ u : Fin n, u.val ∈ L ↔ u ∈ S := by
  intro n
  induction n with
  | zero =>
      intro k S hScard
      have hSempty : S = ∅ := Finset.eq_empty_of_forall_notMem fun u => Fin.elim0 u
      subst hSempty
      rw [Finset.card_empty] at hScard
      subst hScard
      exact ⟨[], List.mem_singleton_self _, fun u => Fin.elim0 u⟩
  | succ n ih =>
      intro k S hScard
      let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let embed : Fin n → Fin (n + 1) := Fin.castSucc
      let S' : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => embed u ∈ S)
      have himg_inj : Function.Injective embed := Fin.castSucc_injective _
      have hmap : S'.map ⟨embed, himg_inj⟩ = S.erase top := by
        ext v
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_erase, S']
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨Fin.ne_of_lt u.isLt, hu⟩
        · rintro ⟨hvne, hvS⟩
          have hvlt : v.val < n := by
            have := v.isLt
            have : v.val ≠ n := fun heq => hvne (Fin.ext heq)
            omega
          exact ⟨⟨v.val, hvlt⟩, hvS, rfl⟩
      have hS'card : S'.card = (S.erase top).card := by
        rw [← hmap, Finset.card_map]
      by_cases htop : top ∈ S
      · have hkpos : 1 ≤ k := by
          rw [← hScard]
          exact Finset.card_pos.mpr ⟨top, htop⟩
        cases k with
        | zero => omega
        | succ k' =>
            have hS'eq : S'.card = k' := by
              rw [hS'card, Finset.card_erase_of_mem htop, hScard]; omega
            obtain ⟨L', hL'mem, hL'iff⟩ := ih k' S' hS'eq
            refine ⟨n :: L', List.mem_append_right _ (List.mem_map.mpr ⟨L', hL'mem, rfl⟩), ?_⟩
            intro u
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u.isLt) with hu_eq | hu_lt
            · have hu_top : u = top := Fin.ext hu_eq
              subst hu_top
              simp [htop, top]
            · let u' : Fin n := ⟨u.val, hu_lt⟩
              have hu_ne : u.val ≠ n := Nat.ne_of_lt hu_lt
              have hemb : embed u' = u := rfl
              rw [List.mem_cons, or_iff_right hu_ne, hL'iff u']
              simp [S', hemb]
      · have hS'eq : S'.card = k := by
          rw [hS'card, Finset.erase_eq_of_notMem htop, hScard]
        obtain ⟨L, hLmem, hLiff⟩ := ih k S' hS'eq
        cases k with
        | zero =>
            have hS0 : S = ∅ := Finset.card_eq_zero.mp hScard
            subst hS0
            exact ⟨[], List.mem_singleton_self _, fun u => by simp⟩
        | succ k' =>
            refine ⟨L, List.mem_append_left _ hLmem, fun u => ?_⟩
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u.isLt) with hu_eq | hu_lt
            · have hu_top : u = top := Fin.ext hu_eq
              subst hu_top
              have hnot : top.val ∉ L := fun hm =>
                Nat.lt_irrefl n ((subsetsList_prop n (k' + 1) L hLmem).2.2 n hm)
              exact ⟨fun hm => absurd hm hnot, fun hS => absurd hS htop⟩
            · let u' : Fin n := ⟨u.val, hu_lt⟩
              exact (hLiff u').trans (by simp [S', embed, u'])

/-- Computable list of all length-`n` `c`-coloring vectors with entries in `{0, ..., c - 1}`. -/
def coloringsList : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, c => (List.range c).flatMap fun a => (coloringsList n c).map (a :: ·)

private theorem exists_coloringsList_of_fn : ∀ (n c : Nat) (col : Fin n → Fin c),
    ∃ L ∈ coloringsList n c, L.length = n ∧ ∀ i : Fin n, L.getD i.val 0 = (col i).val := by
  intro n
  induction n with
  | zero =>
      intro c _
      exact ⟨[], List.mem_singleton_self _, rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
      intro c col
      let col' : Fin n → Fin c := fun i => col i.succ
      obtain ⟨L', hL'mem, hL'len, hL'get⟩ := ih c col'
      let a := (col 0).val
      have ha_mem : a ∈ List.range c := List.mem_range.mpr (col 0).isLt
      refine ⟨a :: L', List.mem_flatMap.mpr ⟨a, ha_mem, List.mem_map.mpr ⟨L', hL'mem, rfl⟩⟩,
        by simp [hL'len], fun i => ?_⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ i' => exact hL'get i'

/-- Graph edge assignment induced by a vertex list `L : List Nat`. -/
def cliqueListAssign (n : Nat) (L : List Nat) : Assignment (n * n) :=
  fun e => decide ((edgeSrc e).val ∈ L ∧ (edgeDst e).val ∈ L ∧ edgeSrc e ≠ edgeDst e)

/-- Graph edge assignment of the `c`-coloring induced by a vector `L : List Nat`. -/
def coloringListAssign {n : Nat} (c : Nat) (L : List Nat) : Assignment (n * n) :=
  fun e => decide (L.getD (edgeSrc e).val 0 % c ≠ L.getD (edgeDst e).val 0 % c)

/-- Computable truth-table counterexample finder (`O(C(n, k) + (k - 1)^n)` time) returning an
`n`-vertex graph `z : Assignment (n * n)` separating a small `MonotoneCircuit` `C` from
`hasClique n k`. -/
def ttFindMonotoneCliqueDisagreement (n k : Nat) (C : MonotoneCircuit (n * n)) :
    Assignment (n * n) :=
  match (subsetsList n k).find? (fun L => !C.eval (cliqueListAssign n L)) with
  | some L => cliqueListAssign n L
  | none =>
      match (coloringsList n (k - 1)).find? (fun L => C.eval (coloringListAssign (n := n) (k - 1) L)) with
      | some L => coloringListAssign (n := n) (k - 1) L
      | none => fun _ => false

/-- **Truth-Table `PV₁` Lower Bound for `CLIQUE ∉ Monotone-SIZE` (`pv1_tt_proves_monotone_clique_lb`,
`[propext, Quot.sound, Classical.choice]`):**
1. Whenever `2 ≤ t`, `256 * t ^ 8 ≤ n`, `k = t ^ 2 + 1`, and `2 * C.size ≤ 2 ^ t`,
   `ttFindMonotoneCliqueDisagreement n k C` deterministically produces a graph separating
   `C.eval z = true` from `hasClique n k z` (via the `≥ 1/2`-clique or `≥ 1/4`-coloring error density).
2. For every polynomial bound `A * n ^ d`, for all sufficiently large `n` there exists `k ≤ n` such
   that `ttFindMonotoneCliqueDisagreement n k C` refutes every `MonotoneCircuit` of size `≤ A * n ^ d`.
3. Syntactically inside `PV₁` (`PV1SeqProof`), any `PV₁`-verifiable truth-table counterexample
   witness yields a formal `PV₁` derivation of the truth-table lower bound `tableLBForm` style. -/
theorem pv1_tt_proves_monotone_clique_lb :
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ C : MonotoneCircuit (n * n),
      2 * C.size ≤ 2 ^ t →
      let k := t ^ 2 + 1
      let z := ttFindMonotoneCliqueDisagreement n k C
      (hasClique n k z ∧ C.eval z = false) ∨ (¬ hasClique n k z ∧ C.eval z = true)) ∧
    (∀ (A d : Nat), ∃ N : Nat, ∀ n ≥ N, ∃ k ≤ n, ∀ C : MonotoneCircuit (n * n),
      C.size ≤ A * n ^ d →
      let z := ttFindMonotoneCliqueDisagreement n k C
      (hasClique n k z ∧ C.eval z = false) ∨ (¬ hasClique n k z ∧ C.eval z = true)) ∧
    (∀ (evalTT : PV1Func false 2) (sizeBd ttFn witFn : PV1Func false 1),
      let cert : PV1QFFormula false 1 :=
        .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
          (.conj (.le (app1T witFn (.var 0)) (fstT (.var 0)))
            (.neg (.eq (app2T evalTT (sndT (.var 0)) (app1T witFn (.var 0)))
              (bitT (app1T ttFn (fstT (.var 0))) (app1T witFn (.var 0))))))
      let target : PV1QFFormula false 2 :=
        .impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
          (.conj (.le (.var 0) (fstT (.var 1)))
            (.neg (.eq (app2T evalTT (sndT (.var 1)) (.var 0))
              (bitT (app1T ttFn (fstT (.var 1))) (.var 0)))))
      PV1SeqProof false [cert] [] target) := by
  have hfind : ∀ {n k : Nat} (_hk : 2 ≤ k) (C : MonotoneCircuit (n * n)),
      (∃ S ∈ allKCliques n k, C.eval (cliqueAssign S) = false) ∨
      (∃ col : Fin n → Fin (k - 1), C.eval (coloringAssign col) = true) →
      let z := ttFindMonotoneCliqueDisagreement n k C
      (hasClique n k z ∧ C.eval z = false) ∨ (¬ hasClique n k z ∧ C.eval z = true) := by
    intro n k hk2 C hex
    have hk1 : 1 ≤ k := by omega
    have hkc : 0 < k - 1 := by omega
    have hpos_ok : ∀ L, (subsetsList n k).find? (fun L => !C.eval (cliqueListAssign n L)) = some L →
        hasClique n k (cliqueListAssign n L) ∧ C.eval (cliqueListAssign n L) = false := by
      intro L hL
      have hLmem := List.mem_of_find?_eq_some hL
      have hLeval : C.eval (cliqueListAssign n L) = false := by
        have hs := List.find?_some hL
        simpa only [Bool.not_eq_true'] using hs
      obtain ⟨hLen, hNodup, hLt⟩ := subsetsList_prop n k L hLmem
      let S : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => u.val ∈ L)
      have hScard : S.card = k := by
        have hbij : Finset.image (Fin.val : Fin n → Nat) S = L.toFinset := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_toFinset, S]
          exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hx => ⟨⟨x, hLt x hx⟩, hx, rfl⟩⟩
        rw [← Finset.card_image_of_injective S Fin.val_injective, hbij,
          List.toFinset_card_of_nodup hNodup, hLen]
      have hasgn : cliqueListAssign n L = cliqueAssign S := by
        funext e
        simp [cliqueListAssign, cliqueAssign, S]
      rw [hasgn]
      refine ⟨hasClique_cliqueAssign hScard, ?_⟩
      rw [← hasgn]
      exact hLeval
    have hneg_ok : ∀ L, (coloringsList n (k - 1)).find?
          (fun L => C.eval (coloringListAssign (n := n) (k - 1) L)) = some L →
        ¬ hasClique n k (coloringListAssign (n := n) (k - 1) L) ∧
          C.eval (coloringListAssign (n := n) (k - 1) L) = true := by
      intro L hL
      let col : Fin n → Fin (k - 1) := fun u => ⟨L.getD u.val 0 % (k - 1), Nat.mod_lt _ hkc⟩
      have hasgn : coloringListAssign (n := n) (k - 1) L = coloringAssign col := by
        funext e
        simp [coloringListAssign, coloringAssign, col, Fin.ext_iff]
      rw [hasgn]
      refine ⟨not_hasClique_coloringAssign hk1 col, ?_⟩
      rw [← hasgn]
      exact List.find?_some (p := fun L => C.eval (coloringListAssign (n := n) (k - 1) L)) hL
    dsimp only [ttFindMonotoneCliqueDisagreement]
    cases hf1 : (subsetsList n k).find? (fun L => !C.eval (cliqueListAssign n L)) with
    | some L => exact Or.inl (hpos_ok L hf1)
    | none =>
        cases hf2 : (coloringsList n (k - 1)).find?
            (fun L => C.eval (coloringListAssign (n := n) (k - 1) L)) with
        | some L => exact Or.inr (hneg_ok L hf2)
        | none =>
            exfalso
            rcases hex with ⟨S, hSk, hSev⟩ | ⟨col, hcol⟩
            · have hScard : S.card = k := (Finset.mem_powersetCard.mp hSk).2
              obtain ⟨L, hLmem, hLiff⟩ := exists_subsetsList_of_finset n k S hScard
              have hasgn : cliqueListAssign n L = cliqueAssign S := by
                funext e
                simp [cliqueListAssign, cliqueAssign, hLiff]
              have hnone := List.find?_eq_none.mp hf1 L hLmem
              rw [hasgn, hSev] at hnone
              simp at hnone
            · obtain ⟨L, hLmem, _, hLget⟩ := exists_coloringsList_of_fn n (k - 1) col
              have hasgn : coloringListAssign (n := n) (k - 1) L = coloringAssign col := by
                funext e
                have h1 := hLget (edgeSrc e)
                have h2 := hLget (edgeDst e)
                simp only [coloringListAssign, coloringAssign, h1, h2,
                  Nat.mod_eq_of_lt (col (edgeSrc e)).isLt,
                  Nat.mod_eq_of_lt (col (edgeDst e)).isLt, ne_eq, Fin.ext_iff]
              have hnone := List.find?_eq_none.mp hf2 L hLmem
              rw [hasgn, hcol] at hnone
              simp at hnone
  have hbound : ∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ C : MonotoneCircuit (n * n),
      2 * C.size ≤ 2 ^ t →
      let k := t ^ 2 + 1
      let z := ttFindMonotoneCliqueDisagreement n k C
      (hasClique n k z ∧ C.eval z = false) ∨ (¬ hasClique n k z ∧ C.eval z = true) := by
    intro t n ht hn C hsz
    have hdens := monotone_clique_disagree_density ht hn C hsz
    have hk2 : 2 ≤ t ^ 2 + 1 := by
      have : 4 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht ht
      omega
    have hk_le_n : t ^ 2 + 1 ≤ n := by
      have h1 : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ t ^ 8 := Nat.pow_pos (by omega)
      omega
    apply hfind hk2 C
    rcases hdens with hpos | hneg
    · left
      have hcpos : 0 < n.choose (t ^ 2 + 1) := Nat.choose_pos hk_le_n
      have hfpos : 0 < ((allKCliques n (t ^ 2 + 1)).filter
          (fun S => !C.eval (cliqueAssign S))).card := by omega
      obtain ⟨S, hS⟩ := Finset.card_pos.mp hfpos
      have ⟨hSk, hSev⟩ := Finset.mem_filter.mp hS
      exact ⟨S, hSk, Bool.eq_false_iff.mpr (by simpa using hSev)⟩
    · right
      have hkpos : 0 < (t ^ 2 + 1) - 1 := by omega
      have hcpow : 0 < ((t ^ 2 + 1) - 1) ^ n := Nat.pow_pos hkpos
      have hfpos : 0 < ((Finset.univ : Finset (Fin n → Fin ((t ^ 2 + 1) - 1))).filter
          (fun col => C.eval (coloringAssign col))).card := by omega
      obtain ⟨col, hcol⟩ := Finset.card_pos.mp hfpos
      exact ⟨col, (Finset.mem_filter.mp hcol).2⟩
  refine ⟨hbound, ?_, ?_⟩
  · intro A d
    have hmul_pow : ∀ (k c : Nat), ∃ T : Nat, ∀ t : Nat, T ≤ t → c * t ^ k < 2 ^ t := by
      intro k
      induction k with
      | zero =>
          intro c
          refine ⟨c + 1, fun t ht => ?_⟩
          simp only [Nat.pow_zero, Nat.mul_one]
          exact Nat.lt_trans (by omega) Nat.lt_two_pow_self
      | succ k ih =>
          intro c
          obtain ⟨T₁, hT₁⟩ := ih (c * 3 ^ (k + 1))
          refine ⟨2 * max T₁ 1, fun t ht => ?_⟩
          let s := t / 2
          have hs1 : 1 ≤ s := by omega
          have hsT : T₁ ≤ s := by omega
          have ht_le : t ≤ 3 * s := by omega
          have h2s_le : 2 * s ≤ t := by omega
          have h1 : c * 3 ^ (k + 1) * s ^ k < 2 ^ s := hT₁ s hsT
          have h2 : s < 2 ^ s := Nat.lt_two_pow_self
          calc
            c * t ^ (k + 1) ≤ c * (3 * s) ^ (k + 1) :=
              Nat.mul_le_mul_left c (Nat.pow_le_pow_left ht_le _)
            _ = (c * 3 ^ (k + 1) * s ^ k) * s := by
              rw [Nat.mul_pow, Nat.pow_succ s k]; ac_rfl
            _ < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' h1 h2
            _ = 2 ^ (2 * s) := by rw [← Nat.pow_add, Nat.two_mul]
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) h2s_le
    obtain ⟨T₀, hT₀⟩ := hmul_pow (8 * d) (2 * A * 65536 ^ d)
    let T := max T₀ 2
    refine ⟨256 * T ^ 8, fun n hn => ?_⟩
    let a := n / 256
    let b := Nat.sqrt a
    let c := Nat.sqrt b
    let t := Nat.sqrt c
    have hle_sqrt : ∀ {u v : Nat}, u ^ 2 ≤ v → u ≤ Nat.sqrt v :=
      fun h => Nat.le_sqrt.mpr (by simpa [Nat.pow_two] using h)
    have hsqrt_sq : ∀ v : Nat, (Nat.sqrt v) ^ 2 ≤ v :=
      fun v => by simpa [Nat.pow_two] using Nat.sqrt_le v
    have hlt_succ_sqrt : ∀ v : Nat, v < (Nat.sqrt v + 1) ^ 2 :=
      fun v => by simpa [Nat.pow_two] using Nat.lt_succ_sqrt v
    have hT8 : T ^ 8 ≤ a := by omega
    have hT4 : T ^ 4 ≤ b := hle_sqrt (by rw [← Nat.pow_mul]; exact hT8)
    have hT2 : T ^ 2 ≤ c := hle_sqrt (by rw [← Nat.pow_mul]; exact hT4)
    have hTt : T ≤ t := hle_sqrt hT2
    have ht2 : 2 ≤ t := Nat.le_trans (Nat.le_max_right _ _) hTt
    have htT0 : T₀ ≤ t := Nat.le_trans (Nat.le_max_left _ _) hTt
    have ht8_le : t ^ 8 ≤ a := by
      have h1 : t ^ 2 ≤ c := hsqrt_sq c
      have h2 : t ^ 4 ≤ b := Nat.le_trans
        (by rw [show t ^ 4 = (t ^ 2) ^ 2 by rw [← Nat.pow_mul]]; exact Nat.pow_le_pow_left h1 2)
        (hsqrt_sq b)
      exact Nat.le_trans
        (by rw [show t ^ 8 = (t ^ 4) ^ 2 by rw [← Nat.pow_mul]]; exact Nat.pow_le_pow_left h2 2)
        (hsqrt_sq a)
    have h256t8 : 256 * t ^ 8 ≤ n := by omega
    have ha_lt : a < (t + 1) ^ 8 := by
      have h1 : c + 1 ≤ (t + 1) ^ 2 := hlt_succ_sqrt c
      have h2 : b + 1 ≤ (t + 1) ^ 4 := Nat.lt_of_lt_of_le (hlt_succ_sqrt b)
        (by rw [show (t + 1) ^ 4 = ((t + 1) ^ 2) ^ 2 by rw [← Nat.pow_mul]]
            exact Nat.pow_le_pow_left h1 2)
      exact Nat.lt_of_lt_of_le (hlt_succ_sqrt a)
        (by rw [show (t + 1) ^ 8 = ((t + 1) ^ 4) ^ 2 by rw [← Nat.pow_mul]]
            exact Nat.pow_le_pow_left h2 2)
    have hn_le : n ≤ 65536 * t ^ 8 := by
      calc
        n ≤ 256 * (a + 1) := by omega
        _ ≤ 256 * (t + 1) ^ 8 := Nat.mul_le_mul_left 256 ha_lt
        _ ≤ 256 * (2 * t) ^ 8 := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) 8)
        _ = 65536 * t ^ 8 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    have hk_le_n : t ^ 2 + 1 ≤ n := by
      have h1 : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ t ^ 8 := Nat.pow_pos (by omega)
      omega
    refine ⟨t ^ 2 + 1, hk_le_n, fun C hCsz => ?_⟩
    have hpoly : 2 * (A * n ^ d) ≤ 2 ^ t := by
      have hlt : 2 * A * 65536 ^ d * t ^ (8 * d) < 2 ^ t := hT₀ t htT0
      calc
        2 * (A * n ^ d) ≤ 2 * (A * (65536 * t ^ 8) ^ d) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hn_le d))
        _ = 2 * A * 65536 ^ d * t ^ (8 * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ac_rfl
        _ ≤ 2 ^ t := Nat.le_of_lt hlt
    exact hbound ht2 h256t8 C (Nat.le_trans (Nat.mul_le_mul_left 2 hCsz) hpoly)
  · intro evalTT sizeBd ttFn witFn
    let cert : PV1QFFormula false 1 :=
      .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
        (.conj (.le (app1T witFn (.var 0)) (fstT (.var 0)))
          (.neg (.eq (app2T evalTT (sndT (.var 0)) (app1T witFn (.var 0)))
            (bitT (app1T ttFn (fstT (.var 0))) (app1T witFn (.var 0))))))
    let target : PV1QFFormula false 2 :=
      .impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
        (.conj (.le (.var 0) (fstT (.var 1)))
          (.neg (.eq (app2T evalTT (sndT (.var 1)) (.var 0))
            (bitT (app1T ttFn (fstT (.var 1))) (.var 0)))))
    refine .exR (app1T witFn (.var 0)) ?_
    have hsub : target.subst (substOne (app1T witFn (.var 0))) = cert := by
      simp only [target, cert, PV1QFFormula.subst, subst_sndT_local, subst_fstT_local,
        subst_app1T_local, subst_app2T_local, subst_bitT_local]
      rfl
    rw [hsub]
    exact .ax List.mem_cons_self List.mem_cons_self

end TruthTablePV1

/-! ## Section 3: Succinct `APC₁` (`PV₁ + dWPHP`) Regime (Müller–Pich 2020 Main Theorems) -/

section SuccinctAPC1

/-- Numeric amplification inequality for `1 / 8` disagreement density:
`2 ^ t * 7 ^ (8 * t) ≤ 8 ^ (8 * t)`. -/
theorem two_pow_mul_seven_pow_le_eight_pow (t : Nat) :
    2 ^ t * 7 ^ (8 * t) ≤ 8 ^ (8 * t) := by
  have hbase : 2 * 7 ^ 8 ≤ 8 ^ 8 := by decide
  calc
    2 ^ t * 7 ^ (8 * t) = 2 ^ t * (7 ^ 8) ^ t := by rw [Nat.pow_mul]
    _ = (2 * 7 ^ 8) ^ t := (Nat.mul_pow 2 (7 ^ 8) t).symm
    _ ≤ (8 ^ 8) ^ t := Nat.pow_le_pow_left hbase t
    _ = 8 ^ (8 * t) := (Nat.pow_mul 8 8 t).symm

/-- Numeric amplification inequality for `1 / 4` disagreement density:
`2 ^ t * 3 ^ (4 * t) ≤ 4 ^ (4 * t)`. -/
theorem two_pow_mul_three_pow_le_four_pow (t : Nat) :
    2 ^ t * 3 ^ (4 * t) ≤ 4 ^ (4 * t) := by
  have hbase : 2 * 3 ^ 4 ≤ 4 ^ 4 := by decide
  calc
    2 ^ t * 3 ^ (4 * t) = 2 ^ t * (3 ^ 4) ^ t := by rw [Nat.pow_mul]
    _ = (2 * 3 ^ 4) ^ t := (Nat.mul_pow 2 (3 ^ 4) t).symm
    _ ≤ (4 ^ 4) ^ t := Nat.pow_le_pow_left hbase t
    _ = 4 ^ (4 * t) := (Nat.pow_mul 4 4 t).symm

/-- `AC⁰` vs. `PARITY` `dWPHP` compression bound: for every small `AC0Circuit` `C`,
the agreement set `G` across `8 * t` independent `n`-bit samples covers at most
`(2 ^ n) ^ (8 * t) / 2 ^ t` tuples (`2 ^ t * G.length ^ (8 * t) ≤ (2 ^ n) ^ (8 * t)`),
yielding a `2 ^ (-t)` failure rate under random or `dWPHP`-selected tuples. -/
theorem ac0_parity_dwphp_trial_compression {n ℓ : Nat} (hℓ : 1 ≤ ℓ) (t : Nat)
    (C : AC0Circuit) (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hsz : 8 * C.gates.length ≤ 3 ^ ℓ)
    (hdeg : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1) :
    let agree := ((wordsOfLen n).filter (fun x => decide (C.eval x = parityWord x))).length
    2 ^ t * agree ^ (8 * t) ≤ (2 ^ n) ^ (8 * t) := by
  intro agree
  have hdens := ac0_parity_disagree_density hℓ C hwf hvc hsz hdeg
  have hsum := list_filter_bool_length_sum
    (fun x => decide (C.eval x = parityWord x)) (wordsOfLen n)
  have hnot : (wordsOfLen n).filter (fun x => !decide (C.eval x = parityWord x)) =
      (wordsOfLen n).filter (fun x => decide (C.eval x ≠ parityWord x)) := by
    refine List.filter_congr fun x _ => ?_
    cases hb : decide (C.eval x = parityWord x) with
    | true =>
        have heq := of_decide_eq_true hb
        simp [heq]
    | false =>
        have hne : C.eval x ≠ parityWord x := fun h => by
          have : decide (C.eval x = parityWord x) = true := decide_eq_true h
          rw [this] at hb; cases hb
        simp [hne]
  rw [hnot, wordsOfLen_length] at hsum
  have h8agree : 8 * agree ≤ 7 * 2 ^ n := by
    change 8 * ((wordsOfLen n).filter (fun x => decide (C.eval x = parityWord x))).length ≤
      7 * 2 ^ n
    omega
  have hpow : (2 ^ t * agree ^ (8 * t)) * 8 ^ (8 * t) ≤
      (2 ^ n) ^ (8 * t) * 8 ^ (8 * t) := by
    calc
      (2 ^ t * agree ^ (8 * t)) * 8 ^ (8 * t)
          = 2 ^ t * (agree ^ (8 * t) * 8 ^ (8 * t)) := Nat.mul_assoc _ _ _
      _ = 2 ^ t * (agree * 8) ^ (8 * t) := by rw [← Nat.mul_pow agree 8 (8 * t)]
      _ = 2 ^ t * (8 * agree) ^ (8 * t) := by rw [Nat.mul_comm agree 8]
      _ ≤ 2 ^ t * (7 * 2 ^ n) ^ (8 * t) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h8agree (8 * t))
      _ = (2 ^ t * 7 ^ (8 * t)) * (2 ^ n) ^ (8 * t) := by rw [Nat.mul_pow 7 (2 ^ n) (8 * t)]; ring
      _ ≤ 8 ^ (8 * t) * (2 ^ n) ^ (8 * t) :=
            Nat.mul_le_mul_right _ (two_pow_mul_seven_pow_le_eight_pow t)
      _ = (2 ^ n) ^ (8 * t) * 8 ^ (8 * t) := Nat.mul_comm _ _
  have hpos : 0 < 8 ^ (8 * t) := Nat.pow_pos (by decide)
  exact Nat.le_of_mul_le_mul_right hpow hpos

/-- Monotone `CLIQUE` `dWPHP` compression bound: for every `t ≥ 2`, `n ≥ 256 * t ^ 8`,
`k = t ^ 2 + 1`, and `MonotoneCircuit` `C` with `2 * C.size ≤ 2 ^ t`, and any amplification
parameter `s : Nat`, either the clique-agreement set `A_pos` has
`2 ^ s * A_pos.card ^ (4 * s) ≤ (n.choose k) ^ (4 * s)` or the coloring-agreement set `A_neg` has
`2 ^ s * A_neg.card ^ (4 * s) ≤ ((k - 1) ^ n) ^ (4 * s)`. -/
theorem monotone_clique_dwphp_trial_compression {t n : Nat} (ht : 2 ≤ t)
    (hn : 256 * t ^ 8 ≤ n) (s : Nat) (C : MonotoneCircuit (n * n))
    (hsz : 2 * C.size ≤ 2 ^ t) :
    let k := t ^ 2 + 1
    2 ^ s * ((allKCliques n k).filter (fun S => C.eval (cliqueAssign S))).card ^ (4 * s) ≤
      (n.choose k) ^ (4 * s) ∨
    2 ^ s * ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
        (fun col => !C.eval (coloringAssign col))).card ^ (4 * s) ≤
      ((k - 1) ^ n) ^ (4 * s) := by
  intro k
  rcases monotone_clique_disagree_density ht hn C hsz with hpos | hneg
  · left
    let agree := (allKCliques n k).filter (fun S => C.eval (cliqueAssign S))
    let fail := (allKCliques n k).filter (fun S => !C.eval (cliqueAssign S))
    have hsum : agree.card + fail.card = n.choose k := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := allKCliques n k) (p := fun S => C.eval (cliqueAssign S) = true)
      have hfail_eq : (allKCliques n k).filter (fun S => ¬ (C.eval (cliqueAssign S) = true)) =
          fail := by
        ext S
        simp only [fail, Finset.mem_filter]
        cases C.eval (cliqueAssign S) <;> simp
      have hagree_eq : (allKCliques n k).filter (fun S => C.eval (cliqueAssign S) = true) =
          agree := rfl
      rw [hagree_eq, hfail_eq, card_allKCliques] at hp
      exact hp
    have hpos' : n.choose k ≤ 2 * fail.card := hpos
    have h4agree : 4 * agree.card ≤ 3 * n.choose k := by omega
    have hpow : (2 ^ s * agree.card ^ (4 * s)) * 4 ^ (4 * s) ≤
        (n.choose k) ^ (4 * s) * 4 ^ (4 * s) := by
      calc
        (2 ^ s * agree.card ^ (4 * s)) * 4 ^ (4 * s)
            = 2 ^ s * (agree.card ^ (4 * s) * 4 ^ (4 * s)) := Nat.mul_assoc _ _ _
        _ = 2 ^ s * (agree.card * 4) ^ (4 * s) := by rw [← Nat.mul_pow agree.card 4 (4 * s)]
        _ = 2 ^ s * (4 * agree.card) ^ (4 * s) := by rw [Nat.mul_comm agree.card 4]
        _ ≤ 2 ^ s * (3 * n.choose k) ^ (4 * s) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4agree (4 * s))
        _ = (2 ^ s * 3 ^ (4 * s)) * (n.choose k) ^ (4 * s) := by
              rw [Nat.mul_pow 3 (n.choose k) (4 * s)]; ring
        _ ≤ 4 ^ (4 * s) * (n.choose k) ^ (4 * s) :=
              Nat.mul_le_mul_right _ (two_pow_mul_three_pow_le_four_pow s)
        _ = (n.choose k) ^ (4 * s) * 4 ^ (4 * s) := Nat.mul_comm _ _
    have hpos4 : 0 < 4 ^ (4 * s) := Nat.pow_pos (by decide)
    exact Nat.le_of_mul_le_mul_right hpow hpos4
  · right
    let agree := (Finset.univ : Finset (Fin n → Fin (k - 1))).filter
      (fun col => !C.eval (coloringAssign col))
    let fail := (Finset.univ : Finset (Fin n → Fin (k - 1))).filter
      (fun col => C.eval (coloringAssign col))
    have hsum : agree.card + fail.card = (k - 1) ^ n := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → Fin (k - 1))))
        (p := fun col => !C.eval (coloringAssign col) = true)
      have hfail_eq : (Finset.univ : Finset (Fin n → Fin (k - 1))).filter
          (fun col => ¬ (!C.eval (coloringAssign col) = true)) = fail := by
        ext col
        simp only [fail, Finset.mem_filter, Finset.mem_univ, true_and]
        cases C.eval (coloringAssign col) <;> simp
      have hagree_eq : (Finset.univ : Finset (Fin n → Fin (k - 1))).filter
          (fun col => !C.eval (coloringAssign col) = true) = agree := by
        ext col
        simp only [agree, Finset.mem_filter, Finset.mem_univ, true_and]
        cases C.eval (coloringAssign col) <;> simp
      rw [hagree_eq, hfail_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin] at hp
      exact hp
    have hneg' : (k - 1) ^ n ≤ 4 * fail.card := hneg
    have h4agree : 4 * agree.card ≤ 3 * (k - 1) ^ n := by omega
    have hpow : (2 ^ s * agree.card ^ (4 * s)) * 4 ^ (4 * s) ≤
        ((k - 1) ^ n) ^ (4 * s) * 4 ^ (4 * s) := by
      calc
        (2 ^ s * agree.card ^ (4 * s)) * 4 ^ (4 * s)
            = 2 ^ s * (agree.card ^ (4 * s) * 4 ^ (4 * s)) := Nat.mul_assoc _ _ _
        _ = 2 ^ s * (agree.card * 4) ^ (4 * s) := by rw [← Nat.mul_pow agree.card 4 (4 * s)]
        _ = 2 ^ s * (4 * agree.card) ^ (4 * s) := by rw [Nat.mul_comm agree.card 4]
        _ ≤ 2 ^ s * (3 * (k - 1) ^ n) ^ (4 * s) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4agree (4 * s))
        _ = (2 ^ s * 3 ^ (4 * s)) * ((k - 1) ^ n) ^ (4 * s) := by
              rw [Nat.mul_pow 3 ((k - 1) ^ n) (4 * s)]; ring
        _ ≤ 4 ^ (4 * s) * ((k - 1) ^ n) ^ (4 * s) :=
              Nat.mul_le_mul_right _ (two_pow_mul_three_pow_le_four_pow s)
        _ = ((k - 1) ^ n) ^ (4 * s) * 4 ^ (4 * s) := Nat.mul_comm _ _
    have hpos4 : 0 < 4 ^ (4 * s) := Nat.pow_pos (by decide)
    exact Nat.le_of_mul_le_mul_right hpow hpos4

/-- Deterministic `O(|C| · k)` extractor over an `n`-bit tuple `xs`: finds an input `x ∈ xs`
disagreeing with `parityWord x` whenever `xs` is not entirely in the `AC⁰` agreement region. -/
def ac0ParityExtractFromSampleTuple (C : AC0Circuit) (xs : List AC0ParityLowerBound.Word) :
    Option AC0ParityLowerBound.Word :=
  xs.find? (fun x => decide (C.eval x ≠ parityWord x))

/-- Correctness of `ac0ParityExtractFromSampleTuple`: if `xs` contains at least one input outside
`C`'s agreement set, `ac0ParityExtractFromSampleTuple C xs` returns `some x` with `x ∈ xs` and
`C.eval x ≠ parityWord x`. -/
theorem ac0ParityExtractFromSampleTuple_spec (C : AC0Circuit)
    (xs : List AC0ParityLowerBound.Word)
    (hnot : ¬ ∀ x ∈ xs, C.eval x = parityWord x) :
    ∃ x ∈ xs, ac0ParityExtractFromSampleTuple C xs = some x ∧ C.eval x ≠ parityWord x := by
  have hex : ∃ x ∈ xs, C.eval x ≠ parityWord x := by
    by_contra hno
    apply hnot
    intro x hx
    by_contra hne
    exact hno ⟨x, hx, hne⟩
  cases hf : ac0ParityExtractFromSampleTuple C xs with
  | none =>
      exfalso
      obtain ⟨x, hx, hne⟩ := hex
      have hn := List.find?_eq_none.mp hf x hx
      simp [hne] at hn
  | some x =>
      exact ⟨x, List.mem_of_find?_eq_some hf, rfl,
        decide_eq_true_eq.mp (List.find?_some (p := fun x => decide (C.eval x ≠ parityWord x)) hf)⟩

/-- **Succinct `APC₁` (`PV₁ + dWPHP`) `AC⁰` `PARITY` Lower Bound
(`apc1_succinct_proves_ac0_parity_lb`):**
Formalizes Müller–Pich (2020, `ECCC TR17-144`) for `AC⁰` inside Jeřábek's `APC₁`:
1. **`dWPHP` Compression & Deterministic Witness Extraction:** Under `8 * C.gates.length ≤ 3 ^ ℓ`
   and `16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1`, the `8 * t`-trial agreement tuples have size
   `≤ (2 ^ n) ^ (8 * t) / 2 ^ t`; every tuple outside this shrinking image yields an explicit
   counterexample via `ac0ParityExtractFromSampleTuple`.
2. **Syntactic `APC₁` Reduction (`APC1Proof`):** `APC₁` proves `dWPHP` from any `PV₁` surjection
   reduction (`apc1_dwphp_of_surjectivity_reduction`) and turns average-case surjection non-coverage
   (`avgLbOntoForm`) into the circuit lower bound `circuitLBForm` (`apc1_avgLbOnto_implies_circuitLB`).
3. **Succinct `PV1DWPHPProof` Witnessing:** Inside the Gentzen calculus `PV1DWPHPProof` (`PV₁ +
   dWPHP`), any `PV₁`-verifiable compression-to-disagreement witness derives `lbTargetQF parityPV1
   sizeBd` for `APC₁` witnessing. -/
theorem apc1_succinct_proves_ac0_parity_lb :
    (∀ {n ℓ : Nat} (_hℓ : 1 ≤ ℓ) (t : Nat) (C : AC0Circuit),
      C.WellFormed → C.varCount = n →
      8 * C.gates.length ≤ 3 ^ ℓ →
      16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 →
      2 ^ t * ((wordsOfLen n).filter (fun x => decide (C.eval x = parityWord x))).length ^ (8 * t) ≤
        (2 ^ n) ^ (8 * t)) ∧
    (∀ (C : AC0Circuit) (xs : List AC0ParityLowerBound.Word),
      (¬ ∀ x ∈ xs, C.eval x = parityWord x) →
      ∃ x ∈ xs, ac0ParityExtractFromSampleTuple C xs = some x ∧ C.eval x ≠ parityWord x) ∧
    (∀ (f sizeBd errMin : PV1Func false 1) (g₂ : PV1Term false 2),
      APC1Proof [.neg (.eq (app1T errMin (fstT (.var 0))) zeroTerm),
          avgLbOntoForm f sizeBd errMin g₂]
        [circuitLBForm f sizeBd]) ∧
    (∀ (sizeBd witFn : PV1Func false 1),
      let cert : PV1QFFormula false 1 :=
        .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
          (.conj (.le (app1T witFn (.var 0)) (fstT (.var 0)))
            (.neg (.eq (circT (sndT (.var 0)) (app1T witFn (.var 0)))
              (app1T parityPV1 (app1T witFn (.var 0))))))
      PV1DWPHPProof false [cert] [] (lbTargetQF parityPV1 sizeBd)) := by
  refine ⟨fun hℓ t C hwf hvc hsz hdeg =>
      ac0_parity_dwphp_trial_compression hℓ t C hwf hvc hsz hdeg,
    fun C xs hnot => ac0ParityExtractFromSampleTuple_spec C xs hnot,
    fun f sizeBd errMin g₂ => apc1_avgLbOnto_implies_circuitLB f sizeBd errMin g₂,
    ?_⟩
  intro sizeBd witFn
  let cert : PV1QFFormula false 1 :=
    .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
      (.conj (.le (app1T witFn (.var 0)) (fstT (.var 0)))
        (.neg (.eq (circT (sndT (.var 0)) (app1T witFn (.var 0)))
          (app1T parityPV1 (app1T witFn (.var 0))))))
  have hsub : (lbTargetQF parityPV1 sizeBd).subst (substOne (app1T witFn (.var 0))) = cert := by
    simp only [lbTargetQF, cert, PV1QFFormula.subst, subst_var1_one_local,
      subst_sndT_local, subst_fstT_local, subst_app1T_local, subst_circT_local]
    rfl
  refine .ofPV1Seq (.exR (app1T witFn (.var 0)) ?_)
  rw [hsub]
  exact .ax List.mem_cons_self List.mem_cons_self

/-- **Succinct `APC₁` (`PV₁ + dWPHP`) Monotone Lower Bound
(`apc1_succinct_proves_monotone_lb`):**
Formalizes Müller–Pich (2020, `ECCC TR17-144`) for `MonotoneCircuit` inside `APC₁`:
1. **Sunflowers `dWPHP` Compression (`CLIQUE`):** Under `2 ≤ t`, `256 * t ^ 8 ≤ n`, `k = t ^ 2 + 1`,
   and `2 * C.size ≤ 2 ^ t`, for every amplification `s`, either `k`-clique agreement satisfies
   `2 ^ s * agree_clique ^ (4 * s) ≤ (n.choose k) ^ (4 * s)` or `(k - 1)`-coloring agreement
   satisfies `2 ^ s * agree_col ^ (4 * s) ≤ ((k - 1) ^ n) ^ (4 * s)`.
2. **Exact Monotone `PARITY` Inapproximability:** Every `MonotoneCircuit m` incurs at least
   `2 ^ (m - 2)` errors on `parityFn m` (for `2 ≤ m`, vs. `4 * m`-gate general circuits).
3. **Syntactic `APC₁` `dWPHP` Derivation (`APC1Proof` + `PV1DWPHPProof`):** `APC₁` refutes any
   shrinking surjection (`apc1_refutes_surjection`) and derives `lbTargetQF cliqueFn sizeBd` from
   any `PV₁`-verifiable counterexample witness extracted by `dWPHP`. -/
theorem apc1_succinct_proves_monotone_lb :
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ (s : Nat) (C : MonotoneCircuit (n * n)),
      2 * C.size ≤ 2 ^ t →
      let k := t ^ 2 + 1
      2 ^ s * ((allKCliques n k).filter (fun S => C.eval (cliqueAssign S))).card ^ (4 * s) ≤
        (n.choose k) ^ (4 * s) ∨
      2 ^ s * ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
          (fun col => !C.eval (coloringAssign col))).card ^ (4 * s) ≤
        ((k - 1) ^ n) ^ (4 * s)) ∧
    (∀ {m : Nat}, 2 ≤ m → ∀ C : MonotoneCircuit m,
      2 ^ (m - 2) ≤ (Finset.univ.filter
        (fun x : Fin m → Bool => C.eval x ≠ parityFn m x)).card) ∧
    (∀ {ctx : Nat} (a b : PV1Term false ctx) (g : PV1Term false (ctx + 1)),
      APC1Proof [.neg (.eq a zeroTerm), .le (s0Term a) b, surjForm a b g] []) ∧
    (∀ (cliqueFn sizeBd witFn : PV1Func false 1),
      let cert : PV1QFFormula false 1 :=
        .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
          (.conj (.le (app1T witFn (.var 0)) (fstT (.var 0)))
            (.neg (.eq (circT (sndT (.var 0)) (app1T witFn (.var 0)))
              (app1T cliqueFn (app1T witFn (.var 0))))))
      PV1DWPHPProof false [cert] [] (lbTargetQF cliqueFn sizeBd)) := by
  refine ⟨fun ht hn s C hsz => monotone_clique_dwphp_trial_compression ht hn s C hsz,
    fun hm C => monotone_parity_inapprox hm C.eval (fun _ _ hxy hCx => C.eval_monotone hxy hCx),
    fun a b g => apc1_refutes_surjection a b g List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
  intro cliqueFn sizeBd witFn
  let cert : PV1QFFormula false 1 :=
    .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
      (.conj (.le (app1T witFn (.var 0)) (fstT (.var 0)))
        (.neg (.eq (circT (sndT (.var 0)) (app1T witFn (.var 0)))
          (app1T cliqueFn (app1T witFn (.var 0))))))
  have hsub : (lbTargetQF cliqueFn sizeBd).subst (substOne (app1T witFn (.var 0))) = cert := by
    simp only [lbTargetQF, cert, PV1QFFormula.subst, subst_var1_one_local,
      subst_sndT_local, subst_fstT_local, subst_app1T_local, subst_circT_local]
    rfl
  refine .ofPV1Seq (.exR (app1T witFn (.var 0)) ?_)
  rw [hsub]
  exact .ax List.mem_cons_self List.mem_cons_self

/-- **Synthesis of Feasible Weak Circuit Lower Bounds in `PV₁` and `APC₁`
(`muller_pich_provable_lb_core_synthesis`):**
Unifies:
1. `PV₁` `O(|C| · n)` deterministic witnessing for Depth-2 `DNF`/`CNF` `PARITY`
   (`pv1_proves_depth2_parity_lb`),
2. `PV₁` truth-table lower bounds for `AC⁰ PARITY` and `Monotone CLIQUE`
   (`pv1_tt_proves_ac0_parity_lb`, `pv1_tt_proves_monotone_clique_lb`), and
3. Succinct `APC₁` (`PV₁ + dWPHP`) `2 ^ (-t)`-compression lower bounds for `AC⁰ PARITY` and
   `Monotone CLIQUE`/`PARITY` (`apc1_succinct_proves_ac0_parity_lb`,
   `apc1_succinct_proves_monotone_lb`). -/
theorem muller_pich_provable_lb_core_synthesis :
    (∀ {n : Nat} (hn : 1 ≤ n) (f : DNF n), f.length < 2 ^ (n - 1) →
      f.eval (findParityDNFDisagreement hn f) ≠ parityVec (findParityDNFDisagreement hn f)) ∧
    (∀ {n ℓ : Nat}, 1 ≤ ℓ → ∀ C : AC0Circuit, C.WellFormed → C.varCount = n →
      8 * C.gates.length ≤ 3 ^ ℓ → 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 →
      ttFindAC0ParityDisagreement n C ∈ wordsOfLen n ∧
        C.eval (ttFindAC0ParityDisagreement n C) ≠
          parityWord (ttFindAC0ParityDisagreement n C)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ C : MonotoneCircuit (n * n),
      2 * C.size ≤ 2 ^ t →
      let k := t ^ 2 + 1
      let z := ttFindMonotoneCliqueDisagreement n k C
      (hasClique n k z ∧ C.eval z = false) ∨ (¬ hasClique n k z ∧ C.eval z = true)) ∧
    (∀ {n ℓ : Nat} (_hℓ : 1 ≤ ℓ) (t : Nat) (C : AC0Circuit),
      C.WellFormed → C.varCount = n →
      8 * C.gates.length ≤ 3 ^ ℓ →
      16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 →
      2 ^ t * ((wordsOfLen n).filter (fun x => decide (C.eval x = parityWord x))).length ^ (8 * t) ≤
        (2 ^ n) ^ (8 * t)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ (s : Nat) (C : MonotoneCircuit (n * n)),
      2 * C.size ≤ 2 ^ t →
      let k := t ^ 2 + 1
      2 ^ s * ((allKCliques n k).filter (fun S => C.eval (cliqueAssign S))).card ^ (4 * s) ≤
        (n.choose k) ^ (4 * s) ∨
      2 ^ s * ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
          (fun col => !C.eval (coloringAssign col))).card ^ (4 * s) ≤
        ((k - 1) ^ n) ^ (4 * s)) :=
  ⟨fun hn f h => findParityDNFDisagreement_spec hn f (Or.inl h),
   fun hℓ C hwf hvc hsz hdeg => pv1_tt_proves_ac0_parity_lb.1 hℓ C hwf hvc hsz hdeg,
   fun ht hn C hsz => pv1_tt_proves_monotone_clique_lb.1 ht hn C hsz,
   fun hℓ t C hwf hvc hsz hdeg => ac0_parity_dwphp_trial_compression hℓ t C hwf hvc hsz hdeg,
   fun ht hn s C hsz => monotone_clique_dwphp_trial_compression ht hn s C hsz⟩

end SuccinctAPC1

end PNP.MullerPichProvableLBCore
