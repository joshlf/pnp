/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlmagorBHT20UnaryLinearFormsCore

/-!
# Deterministic One-Counter Net Universality Problems

This module formalizes Section 5 (`Lemmas 23, 24, 25, 27` and `Theorems 26, 28`) of:

- Shaull Almagor, Udi Boker, Piotr Hofman, and Patrick Totzke,
  *"Parametrized Universality Problems for One-Counter Nets"*,
  *31st International Conference on Concurrency Theory (CONCUR 2020)*,
  LIPIcs Vol. 171, Article 47 (`doi:10.4230/LIPIcs.CONCUR.2020.47`, full version `arXiv:2005.03435v2`).

## Main Components

1. **Balanced-Tree Integer Summation and Min-Plus Matrix Powering (`Lemmas 23, 24`):**
   - Logarithmic-depth pairwise reduction `balancedSum` computing exact integer sums in
     `O(log n)` parallel rounds (`balancedSum_eq_sum`, `lem23_balanced_sum_nonneg_iff`).
   - Exact min-plus semiring matrix multiplication `minPlusMul`, iterated power `minPlusPow`, and
     repeated squaring `minPlusPowSq` (`minPlusPowSq_eq_minPlusPow`), establishing exact diagonal
     characterizations of `CondNNSimpleCycles` and `CondAllCyclesZero` over `1 <= k <= |Q|`
     (`lem24_minPlus_nnSimpleCycles_iff`, `lem24_minPlus_allCyclesZero_iff`).
   - Explicit `1`-state refutation showing that restricting `k` to `0 < k < |Q|` misses Hamiltonian
     simple cycles of length `|Q|` (`lem24_published_strict_lt_Q_refutation`).
2. **Deterministic One-Counter Nets and Step-Bounded Coverability Reductions (`Lemma 24`):**
   - Complete deterministic one-counter nets (`IsDeterministicOCN`), unique deterministic runs
     (`detRun`, `detRun_spec`), weight inversion (`invertOCN`), and step-bounded product nets
     `stepBoundedOCN A k` (`A x k`).
   - Exact equivalences reducing `CondAllShortAccepting` and `CondAllShortBAccepting` to DFA
     finality plus counter coverability in `invertOCN (stepBoundedOCN A |Q|)` and
     `stepBoundedOCN A |Q|` (`lem24_shortAccepting_coverability_iff`,
     `lem24_shortBAccepting_coverability_iff`).
3. **Three-Problem Structural Characterizations (`Lemma 25`, `Theorem 26`):**
   - Exact characterizations of universality (`lem25_docn_universality_char`), initial-value
     universality with explicit threshold `c0 = |Q| * ||delta||` (`lem25_docn_init_univ_char`), and
     bounded universality with repaired ceiling `b' = c0 + |Q| * ||delta||`
     (`lem25_docn_bounded_univ_char`), plus a `1`-state refutation of the published `b' = |Q| * ||delta||`
     ceiling when `c0 > |Q| * ||delta||` (`lem25_published_bprime_refutation`).
   - Unified algorithmic decision characterization (`thm26_docn_decision_char`).
4. **Singleton-Alphabet DOCN Lasso Structure (`Lemma 27`, `Theorem 28`):**
   - Explicit lasso decomposition `stem ++ cycle` of length `<= |Q|` for any unary complete DOCN
     (`unary_docn_lasso_decomp`).
   - Exact prefix-sum and single-cycle characterizations for all five conditions
     (`lem27_unary_docn_lasso_conditions`) and all three universality problems
     (`thm28_unary_docn_char`).
-/

set_option autoImplicit false

namespace PNP.AlmagorBHT20DetOCNCore

open PNP.Almagor24CounterNetDimensionCore
open PNP.AlmagorBHT20ParamOCNCore hiding ite_eq_left ite_eq_right
open PNP.AlmagorBHT20UnaryLinearFormsCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Balanced-Tree Addition and Min-Plus Matrix Powering (Lemmas 23, 24) -/

/-- Single parallel reduction round summing consecutive pairs of integers, halving list length. -/
def pairSumStep : List Int -> List Int
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: pairSumStep rest

/-- `pairSumStep` preserves the exact sum of all elements. -/
theorem pairSumStep_sum (xs : List Int) : (pairSumStep xs).sum = xs.sum := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    simp only [pairSumStep, List.sum_cons, pairSumStep_sum rest]
    omega

/-- `pairSumStep` halves the length (ceiling division): `2 * (pairSumStep xs).length <= xs.length + 1`. -/
theorem pairSumStep_length_le (xs : List Int) :
    2 * (pairSumStep xs).length <= xs.length + 1 := by
  match xs with
  | [] => simp [pairSumStep]
  | [_] => simp [pairSumStep]
  | _ :: _ :: rest =>
    have ih := pairSumStep_length_le rest
    simp only [pairSumStep, List.length_cons]
    omega

/-- Iterated `r`-round parallel tree reduction of an integer list. -/
def balancedSumRounds : Nat -> List Int -> List Int
  | 0, xs => xs
  | r + 1, xs => balancedSumRounds r (pairSumStep xs)

/-- `balancedSumRounds` preserves total sum across any number of rounds. -/
theorem balancedSumRounds_sum (r : Nat) (xs : List Int) :
    (balancedSumRounds r xs).sum = xs.sum := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih =>
    simp only [balancedSumRounds, ih, pairSumStep_sum]

/-- After `r` rounds, list length satisfies `(balancedSumRounds r xs).length <= 1` whenever
`xs.length <= 2 ^ r`. -/
theorem balancedSumRounds_length_le_one (r : Nat) :
    forall xs : List Int, xs.length <= 2 ^ r -> (balancedSumRounds r xs).length <= 1 := by
  induction r with
  | zero =>
    intro xs hle
    simpa [balancedSumRounds] using hle
  | succ r ih =>
    intro xs hle
    simp only [balancedSumRounds]
    apply ih
    have hstep := pairSumStep_length_le xs
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- Balanced binary-tree summation returning the unique reduced sum after `r` rounds. -/
def balancedSum (r : Nat) (xs : List Int) : Int :=
  match balancedSumRounds r xs with
  | [] => 0
  | x :: _ => x

/-- **Lemma 23 (Balanced-Tree Binary Summation, Almagor-Boker-Hofman-Totzke 2020):**
For any `r` with `xs.length <= 2 ^ r` (hence `r = O(log |xs|)` parallel rounds of binary addition),
`balancedSum r xs` equals `xs.sum`, and `0 <= balancedSum r xs <-> 0 <= xs.sum`. -/
theorem lem23_balanced_sum_nonneg_iff (r : Nat) (xs : List Int) (hle : xs.length <= 2 ^ r) :
    balancedSum r xs = xs.sum /\ (0 <= balancedSum r xs <-> 0 <= xs.sum) := by
  have hsum := balancedSumRounds_sum r xs
  have hlen := balancedSumRounds_length_le_one r xs hle
  have heq : balancedSum r xs = xs.sum := by
    simp only [balancedSum]
    cases hred : balancedSumRounds r xs with
    | nil => rw [hred] at hsum; simpa using hsum
    | cons x rest =>
      rw [hred] at hsum hlen
      cases rest with
      | nil => simp only [List.sum_cons, List.sum_nil, Int.add_zero] at hsum; exact hsum
      | cons _ _ => simp at hlen
  exact And.intro heq (by rw [heq])

/-- Min-plus semiring addition over `Option Int` (`none` represents `+infinity`). -/
def optAdd (a b : Option Int) : Option Int :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

/-- Min-plus semiring minimum over `Option Int` (`none` represents `+infinity`). -/
def optMin (a b : Option Int) : Option Int :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

/-- `optMin` over a finite list of `Option Int` entries. -/
def optMinList : List (Option Int) -> Option Int
  | [] => none
  | x :: rest => optMin x (optMinList rest)

/-- If `some x` appears in `xs`, then `optMinList xs` is not `none`. -/
private theorem optMinList_ne_none_of_mem_some {xs : List (Option Int)} {x : Int}
    (hmem : Membership.mem xs (some x)) : Exists fun z => optMinList xs = some z := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    cases List.mem_cons.mp hmem with
    | inl hEq =>
      subst hEq
      simp only [optMinList]
      cases optMinList rest with
      | none => exact Exists.intro x rfl
      | some w => exact Exists.intro (min x w) rfl
    | inr htail =>
      cases ih htail with | intro w hw =>
        simp only [optMinList, hw]
        cases a with
        | none => exact Exists.intro w rfl
        | some v => exact Exists.intro (min v w) rfl

/-- Exact specification of `optMinList xs = some z`: `some z` occurs in `xs` and every `some y` in
`xs` satisfies `z <= y`. -/
private theorem optMinList_eq_some_iff (xs : List (Option Int)) (z : Int) :
    optMinList xs = some z <->
      Membership.mem xs (some z) /\ forall y, Membership.mem xs (some y) -> z <= y := by
  induction xs generalizing z with
  | nil =>
    simp [optMinList]
  | cons a rest ih =>
    simp only [optMinList, List.mem_cons]
    cases a with
    | none =>
      simp only [optMin, ih]
      constructor
      . intro h
        refine And.intro (Or.inr h.1) (fun y hy => ?_)
        cases hy with
        | inl hEq => cases hEq
        | inr hm => exact h.2 y hm
      . intro h
        refine And.intro ?_ (fun y hy => h.2 y (Or.inr hy))
        cases h.1 with
        | inl hEq => cases hEq
        | inr hm => exact hm
    | some x =>
      cases hrest : optMinList rest with
      | none =>
        have hnone : forall y, Not (Membership.mem rest (some y)) := by
          intro y hy
          cases optMinList_ne_none_of_mem_some hy with | intro w hw =>
            rw [hrest] at hw; cases hw
        simp only [optMin, Option.some.injEq]
        constructor
        . intro hEq
          subst hEq
          refine And.intro (Or.inl rfl) (fun y hy => ?_)
          cases hy with
          | inl h => cases h; exact Int.le_refl _
          | inr hm => exact absurd hm (hnone y)
        . intro h
          cases h.1 with
          | inl hEq => cases hEq; rfl
          | inr hm => exact absurd hm (hnone z)
      | some w =>
        have hspecW := (ih w).mp hrest
        simp only [optMin, Option.some.injEq]
        constructor
        . intro hEq
          subst hEq
          refine And.intro ?_ (fun y hy => ?_)
          . by_cases hle : x <= w
            . left; have hmin : min x w = x := by omega
              rw [hmin]
            . right; have hmin : min x w = w := by omega
              rw [hmin]; exact hspecW.1
          . cases hy with
            | inl h => cases h; omega
            | inr hm => have := hspecW.2 y hm; omega
        . intro h
          have hzx : z <= x := h.2 x (Or.inl rfl)
          have hzw : z <= w := h.2 w (Or.inr hspecW.1)
          cases h.1 with
          | inl hEq => cases hEq; omega
          | inr hm => have hwz := hspecW.2 z hm; omega

/-- Min-plus matrix multiplication over state list `states`. -/
def minPlusMul {Q : Type} (states : List Q) (A B : Q -> Q -> Option Int) : Q -> Q -> Option Int :=
  fun p q => optMinList (states.map (fun r => optAdd (A p r) (B r q)))

/-- Min-plus identity matrix (`0` on the diagonal, `none` off-diagonal). -/
def minPlusId {Q : Type} [DecidableEq Q] : Q -> Q -> Option Int :=
  fun p q => if p = q then some 0 else none

/-- One-step min-plus adjacency matrix of `A` from a finite edge list `edges`. -/
def minPlusAdj {alpha Q : Type} [DecidableEq Q] (edges : List (OCNEdge alpha Q)) :
    Q -> Q -> Option Int :=
  fun p q => optMinList ((edges.filter (fun e => decide (e.src = p /\ e.dst = q))).map (fun e => some e.eff))

/-- Direct iterated min-plus matrix power `M^k`. -/
def minPlusPow {Q : Type} [DecidableEq Q] (states : List Q) (M : Q -> Q -> Option Int) :
    Nat -> Q -> Q -> Option Int
  | 0 => minPlusId
  | k + 1 => minPlusMul states M (minPlusPow states M k)

/-- Repeated-squaring min-plus matrix power `M^k` (computes `M^k` in `O(log k)` multiplications). -/
def minPlusPowSq {Q : Type} [DecidableEq Q] (states : List Q) (M : Q -> Q -> Option Int) :
    Nat -> Q -> Q -> Option Int
  | 0 => minPlusId
  | k + 1 =>
    let half := minPlusPowSq states M ((k + 1) / 2)
    let sq := minPlusMul states half half
    if (k + 1) % 2 = 0 then sq else minPlusMul states M sq

/-- Exact elementwise characterization of `minPlusMul states A B p q = some z`. -/
private theorem minPlusMul_eq_some_iff {Q : Type} {states : List Q}
    (hStates : forall q, Membership.mem states q)
    (A B : Q -> Q -> Option Int) (p q : Q) (z : Int) :
    minPlusMul states A B p q = some z <->
      (Exists fun r => Exists fun x => Exists fun y =>
        A p r = some x /\ B r q = some y /\ x + y = z) /\
      (forall r x y, A p r = some x -> B r q = some y -> z <= x + y) := by
  simp only [minPlusMul, optMinList_eq_some_iff, List.mem_map]
  constructor
  . intro h
    refine And.intro ?_ ?_
    . cases h.1 with | intro r hr =>
        cases ha : A p r with
        | none => rw [ha] at hr; simp [optAdd] at hr
        | some x =>
          cases hb : B r q with
          | none => rw [ha, hb] at hr; simp [optAdd] at hr
          | some y =>
            rw [ha, hb] at hr
            simp only [optAdd, Option.some.injEq] at hr
            exact Exists.intro r (Exists.intro x (Exists.intro y (And.intro ha (And.intro hb hr.2))))
    . intro r x y ha hb
      exact h.2 (x + y) (Exists.intro r (And.intro (hStates r) (by rw [ha, hb]; rfl)))
  . intro h
    refine And.intro ?_ ?_
    . cases h.1 with | intro r h1 => cases h1 with | intro x h2 => cases h2 with | intro y h3 =>
        exact Exists.intro r (And.intro (hStates r) (by rw [h3.1, h3.2.1]; simp [optAdd, h3.2.2]))
    . intro v hv
      cases hv with | intro r hr =>
        cases ha : A p r with
        | none => rw [ha] at hr; simp [optAdd] at hr
        | some x =>
          cases hb : B r q with
          | none => rw [ha, hb] at hr; simp [optAdd] at hr
          | some y =>
            rw [ha, hb] at hr
            simp only [optAdd, Option.some.injEq] at hr
            rw [<- hr.2]
            exact h.2 r x y ha hb

/-- Associativity of `minPlusMul` (assuming `states` covers all `Q`). -/
theorem minPlusMul_assoc {Q : Type} {states : List Q}
    (hStates : forall q, Membership.mem states q)
    (A B C : Q -> Q -> Option Int) :
    minPlusMul states (minPlusMul states A B) C = minPlusMul states A (minPlusMul states B C) := by
  funext p q
  have hL : forall z : Int,
      minPlusMul states (minPlusMul states A B) C p q = some z <->
        (Exists fun r1 => Exists fun r2 => Exists fun x => Exists fun y => Exists fun w =>
          A p r1 = some x /\ B r1 r2 = some y /\ C r2 q = some w /\ x + y + w = z) /\
        (forall r1 r2 x y w,
          A p r1 = some x -> B r1 r2 = some y -> C r2 q = some w -> z <= x + y + w) := by
    intro z
    rw [minPlusMul_eq_some_iff hStates]
    constructor
    . intro h
      refine And.intro ?_ ?_
      . cases h.1 with | intro r2 h1 => cases h1 with | intro xy h2 => cases h2 with | intro w h3 =>
          have hxy := (minPlusMul_eq_some_iff hStates A B p r2 xy).mp h3.1
          cases hxy.1 with | intro r1 hr1 => cases hr1 with | intro x hx => cases hx with | intro y hy =>
            exact Exists.intro r1 (Exists.intro r2 (Exists.intro x (Exists.intro y (Exists.intro w
              (And.intro hy.1 (And.intro hy.2.1 (And.intro h3.2.1 (by omega))))))))
      . intro r1 r2 x y w ha hb hc
        have hmem : Membership.mem (states.map (fun r => optAdd (A p r) (B r r2))) (some (x + y)) :=
          List.mem_map.mpr (Exists.intro r1 (And.intro (hStates r1) (by rw [ha, hb]; rfl)))
        cases optMinList_ne_none_of_mem_some hmem with | intro xy hxy =>
          have hxySpec := (minPlusMul_eq_some_iff hStates A B p r2 xy).mp hxy
          have hle1 := hxySpec.2 r1 x y ha hb
          have hle2 := h.2 r2 xy w hxy hc
          omega
    . intro h
      cases h.1 with | intro r1 h1 => cases h1 with | intro r2 h2 =>
        cases h2 with | intro x h3 => cases h3 with | intro y h4 => cases h4 with | intro w h5 =>
          have hxy : minPlusMul states A B p r2 = some (x + y) := by
            rw [minPlusMul_eq_some_iff hStates]
            refine And.intro (Exists.intro r1 (Exists.intro x (Exists.intro y
              (And.intro h5.1 (And.intro h5.2.1 rfl))))) ?_
            intro r' x' y' ha' hb'
            have hle := h.2 r' r2 x' y' w ha' hb' h5.2.2.1
            omega
          refine And.intro (Exists.intro r2 (Exists.intro (x + y) (Exists.intro w
            (And.intro hxy (And.intro h5.2.2.1 h5.2.2.2))))) ?_
          intro r2' xy' w' hab' hc'
          cases ((minPlusMul_eq_some_iff hStates A B p r2' xy').mp hab').1 with
          | intro r1' hr1' => cases hr1' with | intro x' hx' => cases hx' with | intro y' hy' =>
            have hle := h.2 r1' r2' x' y' w' hy'.1 hy'.2.1 hc'
            omega
  have hR : forall z : Int,
      minPlusMul states A (minPlusMul states B C) p q = some z <->
        (Exists fun r1 => Exists fun r2 => Exists fun x => Exists fun y => Exists fun w =>
          A p r1 = some x /\ B r1 r2 = some y /\ C r2 q = some w /\ x + y + w = z) /\
        (forall r1 r2 x y w,
          A p r1 = some x -> B r1 r2 = some y -> C r2 q = some w -> z <= x + y + w) := by
    intro z
    rw [minPlusMul_eq_some_iff hStates]
    constructor
    . intro h
      refine And.intro ?_ ?_
      . cases h.1 with | intro r1 h1 => cases h1 with | intro x h2 => cases h2 with | intro yw h3 =>
          have hyw := (minPlusMul_eq_some_iff hStates B C r1 q yw).mp h3.2.1
          cases hyw.1 with | intro r2 hr2 => cases hr2 with | intro y hy => cases hy with | intro w hw =>
            exact Exists.intro r1 (Exists.intro r2 (Exists.intro x (Exists.intro y (Exists.intro w
              (And.intro h3.1 (And.intro hw.1 (And.intro hw.2.1 (by omega))))))))
      . intro r1 r2 x y w ha hb hc
        have hmem : Membership.mem (states.map (fun r => optAdd (B r1 r) (C r q))) (some (y + w)) :=
          List.mem_map.mpr (Exists.intro r2 (And.intro (hStates r2) (by rw [hb, hc]; rfl)))
        cases optMinList_ne_none_of_mem_some hmem with | intro yw hyw =>
          have hywSpec := (minPlusMul_eq_some_iff hStates B C r1 q yw).mp hyw
          have hle1 := hywSpec.2 r2 y w hb hc
          have hle2 := h.2 r1 x yw ha hyw
          omega
    . intro h
      cases h.1 with | intro r1 h1 => cases h1 with | intro r2 h2 =>
        cases h2 with | intro x h3 => cases h3 with | intro y h4 => cases h4 with | intro w h5 =>
          have hyw : minPlusMul states B C r1 q = some (y + w) := by
            rw [minPlusMul_eq_some_iff hStates]
            refine And.intro (Exists.intro r2 (Exists.intro y (Exists.intro w
              (And.intro h5.2.1 (And.intro h5.2.2.1 rfl))))) ?_
            intro r' y' w' hb' hc'
            have hle := h.2 r1 r' x y' w' h5.1 hb' hc'
            omega
          refine And.intro (Exists.intro r1 (Exists.intro x (Exists.intro (y + w)
            (And.intro h5.1 (And.intro hyw (by omega)))))) ?_
          intro r1' x' yw' ha' hbc'
          cases ((minPlusMul_eq_some_iff hStates B C r1' q yw').mp hbc').1 with
          | intro r2' hr2' => cases hr2' with | intro y' hy' => cases hy' with | intro w' hw' =>
            have hle := h.2 r1' r2' x' y' w' ha' hw'.1 hw'.2.1
            omega
  cases h1 : minPlusMul states (minPlusMul states A B) C p q with
  | some z => exact ((hR z).mpr ((hL z).mp h1)).symm
  | none =>
    cases h2 : minPlusMul states A (minPlusMul states B C) p q with
    | none => rfl
    | some z =>
      have h3 := (hL z).mpr ((hR z).mp h2)
      rw [h1] at h3; cases h3

/-- Left identity law for `minPlusId` under `minPlusMul`. -/
private theorem minPlusMul_id_left {Q : Type} [DecidableEq Q] {states : List Q}
    (hStates : forall q, Membership.mem states q) (M : Q -> Q -> Option Int) :
    minPlusMul states minPlusId M = M := by
  funext p q
  cases hM : M p q with
  | none =>
    simp only [minPlusMul]
    have hall : forall r, optAdd (minPlusId p r) (M r q) = none := by
      intro r
      by_cases hpr : p = r
      . subst hpr; simp [minPlusId, hM, optAdd]
      . simp [minPlusId, hpr, optAdd]
    have hnone : forall xs : List Q, optMinList (xs.map (fun r => optAdd (minPlusId p r) (M r q))) = none := by
      intro xs
      induction xs with
      | nil => rfl
      | cons r rs ihr => simp [optMinList, hall r, optMin, ihr]
    exact hnone states
  | some z =>
    rw [minPlusMul, optMinList_eq_some_iff]
    refine And.intro (List.mem_map.mpr (Exists.intro p (And.intro (hStates p)
      (by simp [minPlusId, hM, optAdd])))) ?_
    intro y hy
    cases List.mem_map.mp hy with | intro r hr =>
      by_cases hpr : p = r
      . subst hpr; simp [minPlusId, hM, optAdd] at hr; omega
      . simp [minPlusId, hpr, optAdd] at hr

/-- Power addition law `M^(a + b) = M^a * M^b` in the min-plus semiring. -/
theorem minPlusPow_add {Q : Type} [DecidableEq Q] {states : List Q}
    (hStates : forall q, Membership.mem states q) (M : Q -> Q -> Option Int) (a b : Nat) :
    minPlusPow states M (a + b) = minPlusMul states (minPlusPow states M a) (minPlusPow states M b) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, minPlusPow, minPlusMul_id_left hStates]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1, minPlusPow, ih, minPlusPow, minPlusMul_assoc hStates]

/-- Repeated squaring `minPlusPowSq` computes the exact same matrix as `minPlusPow` in `O(log k)`
matrix multiplications. -/
theorem minPlusPowSq_eq_minPlusPow {Q : Type} [DecidableEq Q] {states : List Q}
    (hStates : forall q, Membership.mem states q) (M : Q -> Q -> Option Int) :
    forall k : Nat, minPlusPowSq states M k = minPlusPow states M k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [minPlusPowSq, minPlusPow]
    | succ k' =>
      have hlt : (k' + 1) / 2 < k' + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
      simp only [minPlusPowSq, ih ((k' + 1) / 2) hlt]
      rw [<- minPlusPow_add hStates]
      by_cases heven : (k' + 1) % 2 = 0
      . rw [ite_eq_left heven]
        have hsum : (k' + 1) / 2 + (k' + 1) / 2 = k' + 1 := by omega
        rw [hsum]
      . rw [ite_eq_right heven]
        have hsum : (k' + 1) / 2 + (k' + 1) / 2 + 1 = k' + 1 := by omega
        rw [<- minPlusPow]
        exact congrArg (minPlusPow states M) hsum

/-- Every valid length-`k` path guarantees a finite entry in `minPlusPow`. -/
private theorem minPlusPow_ne_none_of_validPath {alpha Q : Type} [Finite alpha] [Finite Q] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {edges : List (OCNEdge alpha Q)} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hStates : forall q, Membership.mem states q) :
    forall (k : Nat) {a b : Q} {pi : List (OCNEdge alpha Q)},
      ValidPath A a pi b -> pi.length = k ->
      Exists fun z => minPlusPow states (minPlusAdj edges) k a b = some z := by
  intro k
  induction k with
  | zero =>
    intro a b pi hv hlen
    cases pi with
    | nil => cases hv; exact Exists.intro 0 (by simp [minPlusPow, minPlusId])
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro a b pi hv hlen
    cases pi with
    | nil => simp at hlen
    | cons e rest =>
      cases hv with
      | @cons _ r0 _ _ _ hs hd he hrest =>
        cases ih hrest (by simp at hlen; exact hlen) with | intro y hy =>
          have hmemE : Membership.mem ((edges.filter (fun u => decide (u.src = a /\ u.dst = r0))).map
              (fun u => some u.eff)) (some e.eff) :=
            List.mem_map.mpr (Exists.intro e (And.intro
              (List.mem_filter.mpr (And.intro ((hEdges e).mpr he)
                (decide_eq_true (And.intro hs hd)))) rfl))
          cases optMinList_ne_none_of_mem_some hmemE with | intro x hx =>
            have hxAdj : minPlusAdj edges a r0 = some x := hx
            have hmemP : Membership.mem (states.map (fun r => optAdd (minPlusAdj edges a r)
                (minPlusPow states (minPlusAdj edges) k r b))) (some (x + y)) :=
              List.mem_map.mpr (Exists.intro r0 (And.intro (hStates r0) (by rw [hxAdj, hy]; rfl)))
            exact optMinList_ne_none_of_mem_some hmemP

/-- Exact path-semantics specification of `minPlusPow states (minPlusAdj edges) k p q`:
it equals `some z` iff `z` is the minimum `pathEffect` among all valid length-`k` paths from `p` to `q`. -/
theorem minPlusPow_spec {alpha Q : Type} [Finite alpha] [Finite Q] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {edges : List (OCNEdge alpha Q)} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hStates : forall q, Membership.mem states q) :
    forall (k : Nat) (p q : Q) (z : Int),
      minPlusPow states (minPlusAdj edges) k p q = some z <->
        (Exists fun pi => ValidPath A p pi q /\ pi.length = k /\ pathEffect pi = z) /\
        (forall pi, ValidPath A p pi q -> pi.length = k -> z <= pathEffect pi) := by
  have hstep1 : forall p r x,
      minPlusAdj edges p r = some x <->
        (Exists fun e => HasEdge A e /\ e.src = p /\ e.dst = r /\ e.eff = x) /\
        (forall e, HasEdge A e -> e.src = p -> e.dst = r -> x <= e.eff) := by
    intro p r x
    simp only [minPlusAdj, optMinList_eq_some_iff, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    . intro h
      refine And.intro ?_ ?_
      . cases h.1 with | intro e he =>
          simp only [Option.some.injEq] at he
          exact Exists.intro e (And.intro ((hEdges e).mp he.1.1)
            (And.intro he.1.2.1 (And.intro he.1.2.2 he.2)))
      . intro e he hs hd
        exact h.2 e.eff (Exists.intro e (And.intro (And.intro ((hEdges e).mpr he) (And.intro hs hd)) rfl))
    . intro h
      refine And.intro ?_ ?_
      . cases h.1 with | intro e he =>
          exact Exists.intro e (And.intro (And.intro ((hEdges e).mpr he.1)
            (And.intro he.2.1 he.2.2.1)) (congrArg some he.2.2.2))
      . intro y hy
        cases hy with | intro e he =>
          simp only [Option.some.injEq] at he
          rw [<- he.2]
          exact h.2 e ((hEdges e).mp he.1.1) he.1.2.1 he.1.2.2
  intro k
  induction k with
  | zero =>
    intro p q z
    simp only [minPlusPow, minPlusId]
    by_cases hpq : p = q
    . subst hpq
      rw [ite_eq_left rfl, Option.some.injEq]
      constructor
      . intro hz; subst hz
        refine And.intro (Exists.intro [] (And.intro (ValidPath.nil p) (And.intro rfl rfl))) ?_
        intro pi _ hlen
        cases pi with
        | nil => exact Int.le_refl 0
        | cons _ _ => simp at hlen
      . intro h
        have hle := h.2 [] (ValidPath.nil p) rfl
        cases h.1 with | intro pi hpi =>
          cases pi with
          | nil => simp [pathEffect] at hpi; omega
          | cons _ _ => simp at hpi
    . rw [ite_eq_right hpq]
      constructor
      . intro h; cases h
      . intro h
        cases h.1 with | intro pi hpi =>
          cases pi with
          | nil => cases hpi.1; exact absurd rfl hpq
          | cons _ _ => simp at hpi
  | succ k ih =>
    intro p q z
    simp only [minPlusPow]
    rw [minPlusMul_eq_some_iff hStates]
    constructor
    . intro h
      refine And.intro ?_ ?_
      . cases h.1 with | intro r hr => cases hr with | intro x hx => cases hx with | intro y hy =>
          cases ((hstep1 p r x).mp hy.1).1 with | intro e he =>
            cases ((ih r q y).mp hy.2.1).1 with | intro rest hrest =>
              exact Exists.intro (e :: rest)
                (And.intro (ValidPath.cons he.2.1 he.2.2.1 he.1 hrest.1)
                  (And.intro (by simp [hrest.2.1]) (by simp [pathEffect, he.2.2.2, hrest.2.2, hy.2.2])))
      . intro pi hv hlen
        cases pi with
        | nil => simp at hlen
        | cons e rest =>
          cases hv with
          | @cons _ r0 _ _ _ hs hd he hrest =>
            have hmemE : Membership.mem ((edges.filter (fun u => decide (u.src = p /\ u.dst = r0))).map
                (fun u => some u.eff)) (some e.eff) :=
              List.mem_map.mpr (Exists.intro e (And.intro
                (List.mem_filter.mpr (And.intro ((hEdges e).mpr he)
                  (decide_eq_true (And.intro hs hd)))) rfl))
            cases optMinList_ne_none_of_mem_some hmemE with | intro x hx =>
              cases minPlusPow_ne_none_of_validPath hEdges hStates k hrest (by simp at hlen; exact hlen) with
              | intro y hy =>
                have hxLe := ((hstep1 p r0 x).mp hx).2 e he hs hd
                have hyLe := ((ih r0 q y).mp hy).2 rest hrest (by simp at hlen; exact hlen)
                have hzLe := h.2 r0 x y hx hy
                simp only [pathEffect]; omega
    . intro h
      cases h.1 with | intro pi hpi =>
        cases pi with
        | nil => simp at hpi
        | cons e rest =>
          cases hpi.1 with
          | @cons _ r0 _ _ _ hs hd he hrest =>
            have h1Eq : minPlusAdj edges p r0 = some e.eff := by
              rw [hstep1]
              refine And.intro (Exists.intro e (And.intro he (And.intro hs (And.intro hd rfl)))) ?_
              intro e' he' hs' hd'
              have hle := h.2 (e' :: rest) (ValidPath.cons hs' hd' he' hrest) (by simpa using hpi.2.1)
              have heq := hpi.2.2
              simp only [pathEffect] at hle heq; omega
            have h2Eq : minPlusPow states (minPlusAdj edges) k r0 q = some (pathEffect rest) := by
              rw [ih]
              refine And.intro (Exists.intro rest (And.intro hrest (And.intro (by simpa using hpi.2.1) rfl))) ?_
              intro rest' hrest' hlen'
              have hle := h.2 (e :: rest') (ValidPath.cons hs hd he hrest') (by simp [hlen'])
              have heq := hpi.2.2
              simp only [pathEffect] at hle heq; omega
            refine And.intro (Exists.intro r0 (Exists.intro e.eff (Exists.intro (pathEffect rest)
              (And.intro h1Eq (And.intro h2Eq hpi.2.2))))) ?_
            intro r' x' y' hx' hy'
            cases ((hstep1 p r' x').mp hx').1 with | intro e' he' =>
              cases ((ih r' q y').mp hy').1 with | intro rest' hrest' =>
                have hle := h.2 (e' :: rest')
                  (ValidPath.cons he'.2.1 he'.2.2.1 he'.1 hrest'.1) (by simp [hrest'.2.1])
                simp only [pathEffect, he'.2.2.2, hrest'.2.2] at hle; omega

/-- Reachability of state `q` from `s0` in the underlying graph of `A`. -/
def IsReachableFrom {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 q : Q) : Prop :=
  Exists fun pi => ValidPath A s0 pi q

/-- Condition `(A)` (`CondAutUniversal`): the underlying finite automaton of `A` from `s0` is
universal (`forall w, UnderlyingNFALang A s0 w`). -/
def CondAutUniversal {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) : Prop :=
  forall w : List alpha, UnderlyingNFALang A s0 w

/-- Condition `(B)` (`CondAllShortAccepting`): every word `w` of length `<= |Q|` is in
`LangFrom A s0 c0`. -/
def CondAllShortAccepting {alpha Q : Type} [Finite alpha] [Fintype Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 : Nat) : Prop :=
  forall w : List alpha, w.length <= Fintype.card Q -> LangFrom A s0 c0 w

/-- Condition `(C)` (`CondAllShortBAccepting`): every word `w` of length `<= |Q|` is in
`BoundedLangFrom A s0 c0 b`. -/
def CondAllShortBAccepting {alpha Q : Type} [Finite alpha] [Fintype Q]
    (A : CounterNet alpha Q 1) (s0 : Q) (c0 b : Nat) : Prop :=
  forall w : List alpha, w.length <= Fintype.card Q -> BoundedLangFrom A s0 c0 b w

/-- Condition `(D)` (`CondNNSimpleCycles`): every simple cycle on a state reachable from `s0` has
non-negative effect. -/
def CondNNSimpleCycles {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) : Prop :=
  forall (q : Q) (cyc : List (OCNEdge alpha Q)),
    IsReachableFrom A s0 q -> IsSimpleCycle A q cyc -> 0 <= pathEffect cyc

/-- Condition `(E)` (`CondAllCyclesZero`): every simple cycle on a state reachable from `s0` has
zero effect. -/
def CondAllCyclesZero {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (s0 : Q) : Prop :=
  forall (q : Q) (cyc : List (OCNEdge alpha Q)),
    IsReachableFrom A s0 q -> IsSimpleCycle A q cyc -> pathEffect cyc = 0

/-- Every cycle on a reachable state has non-negative effect iff `CondNNSimpleCycles A s0` holds. -/
theorem allCycles_nonneg_of_condNNSimpleCycles {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {s0 : Q} (hnn : CondNNSimpleCycles A s0) :
    forall (n : Nat) {q : Q} {gamma : List (OCNEdge alpha Q)},
      gamma.length = n -> IsReachableFrom A s0 q -> ValidPath A q gamma q -> 0 <= pathEffect gamma := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q gamma hlen hreach hv
    cases gamma with
    | nil => exact Int.le_refl 0
    | cons e rest =>
      cases exists_simple_cycle_in_cycle (e :: rest).length rfl hv (Nat.zero_lt_succ _) with
      | intro x hx => cases hx with | intro pre hpre => cases hpre with | intro cyc hcyc =>
        cases hcyc with | intro suf hsuf =>
          have hxReach : IsReachableFrom A s0 x := by
            cases hreach with | intro p0 hp0 =>
              exact Exists.intro (p0 ++ pre) (validPath_append hp0 hsuf.2.1)
          have hcycNN : 0 <= pathEffect cyc := hnn x cyc hxReach hsuf.2.2.1
          have hlt : (pre ++ suf).length < n := by
            have h1 : (e :: rest).length = pre.length + cyc.length + suf.length := by
              rw [hsuf.1, List.length_append, List.length_append]
            have hpos := hsuf.2.2.1.2.1
            simp only [List.length_append]; omega
          have hremNN : 0 <= pathEffect (pre ++ suf) :=
            ih (pre ++ suf).length hlt rfl hreach (validPath_append hsuf.2.1 hsuf.2.2.2)
          have heq : pathEffect (e :: rest) = pathEffect (pre ++ suf) + pathEffect cyc := by
            rw [hsuf.1, pathEffect_append, pathEffect_append, pathEffect_append]; omega
          omega

/-- **Lemma 24 (Min-Plus Matrix Power Characterization of `CondNNSimpleCycles`):**
`CondNNSimpleCycles A s0` holds iff for every reachable state `q` and every `1 <= k <= |Q|`, the
diagonal entry `minPlusPow states (minPlusAdj edges) k q q` (equivalently `minPlusPowSq`) is
non-negative whenever finite. -/
theorem lem24_minPlus_nnSimpleCycles_iff {alpha Q : Type} [Finite alpha] [Fintype Q] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {edges : List (OCNEdge alpha Q)} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hStates : forall q, Membership.mem states q) (s0 : Q) :
    CondNNSimpleCycles A s0 <->
      forall (q : Q) (k : Nat), IsReachableFrom A s0 q -> 1 <= k -> k <= Fintype.card Q ->
        forall z : Int, minPlusPow states (minPlusAdj edges) k q q = some z -> 0 <= z := by
  constructor
  . intro hnn q k hreach _ _ z hz
    cases ((minPlusPow_spec hEdges hStates k q q z).mp hz).1 with | intro pi hpi =>
      rw [<- hpi.2.2]
      exact allCycles_nonneg_of_condNNSimpleCycles hnn pi.length rfl hreach hpi.1
  . intro hdiag q cyc hreach hsimp
    have hlenPos : 1 <= cyc.length := hsimp.2.1
    have hlenLe : cyc.length <= Fintype.card Q := isSimpleCycle_length_le hsimp
    cases hz : minPlusPow states (minPlusAdj edges) cyc.length q q with
    | some z =>
      have hspec := (minPlusPow_spec hEdges hStates cyc.length q q z).mp hz
      have hzNN := hdiag q cyc.length hreach hlenPos hlenLe z hz
      have hle := hspec.2 cyc hsimp.1 rfl
      omega
    | none =>
      exfalso
      cases minPlusPow_ne_none_of_validPath hEdges hStates cyc.length hsimp.1 rfl with
      | intro z hzeq => rw [hz] at hzeq; cases hzeq

/-- Weight-inverted one-counter net negating every transition effect. -/
def invertOCN {alpha Q : Type} [Finite alpha] [Finite Q] [DecidableEq alpha] [DecidableEq Q]
    (A : CounterNet alpha Q 1) : CounterNet alpha Q 1 where
  init := A.init
  final := A.final
  trans := A.trans.image (fun t => (t.1, t.2.1, eff1 (-(t.2.2.1 (Fin.mk 0 Nat.zero_lt_one))), t.2.2.2))

/-- Negates the counter effect of an edge. -/
def invertEdge {alpha Q : Type} (e : OCNEdge alpha Q) : OCNEdge alpha Q :=
  { src := e.src, sym := e.sym, eff := -e.eff, dst := e.dst }

/-- Exact edge characterization of `invertOCN A`. -/
theorem hasEdge_invertOCN_iff {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q] (A : CounterNet alpha Q 1) (e : OCNEdge alpha Q) :
    HasEdge (invertOCN A) e <-> HasEdge A (invertEdge e) := by
  cases e with | mk es esym eeff ed =>
    simp only [HasEdge, invertOCN, invertEdge, Finset.mem_image]
    constructor
    . intro h
      cases h with | intro t ht =>
        cases t with | mk t1 tr => cases tr with | mk t2 tr2 => cases tr2 with | mk t3 t4 =>
          simp only [Prod.mk.injEq] at ht
          have hs := ht.2.1; have hsym := ht.2.2.1
          have heff := ht.2.2.2.1; have hd := ht.2.2.2.2
          subst hs; subst hsym; subst hd
          have ht3 : t3 = eff1 (-eeff) := by
            funext j
            have h0 : j = Fin.mk 0 Nat.zero_lt_one := Fin.ext (by omega)
            subst h0
            have hv := congrFun heff (Fin.mk 0 Nat.zero_lt_one)
            simp only [eff1] at hv
            simp only [eff1]
            omega
          rw [<- ht3]; exact ht.1
    . intro h
      refine Exists.intro (es, esym, eff1 (-eeff), ed) (And.intro h ?_)
      simp only [eff1, Int.neg_neg]

/-- Lifting a path into `invertOCN A` preserves validity, word, length, and negates `pathEffect`. -/
theorem validPath_invertOCN_iff {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q] {A : CounterNet alpha Q 1} {p q : Q}
    {pi : List (OCNEdge alpha Q)} :
    ValidPath (invertOCN A) p (pi.map invertEdge) q <-> ValidPath A p pi q := by
  induction pi generalizing p with
  | nil =>
    constructor <;> (intro h; cases h; exact ValidPath.nil _)
  | cons e rest ih =>
    constructor
    . intro h
      cases h with
      | cons hs hd he hrest =>
        have he' : HasEdge A e := by
          have h1 := (hasEdge_invertOCN_iff A (invertEdge e)).mp he
          have hinv : invertEdge (invertEdge e) = e := by cases e; simp [invertEdge]
          rw [hinv] at h1; exact h1
        exact ValidPath.cons hs hd he' (ih.mp hrest)
    . intro h
      cases h with
      | cons hs hd he hrest =>
        have he' : HasEdge (invertOCN A) (invertEdge e) := by
          rw [hasEdge_invertOCN_iff]
          have hinv : invertEdge (invertEdge e) = e := by cases e; simp [invertEdge]
          rw [hinv]; exact he
        exact ValidPath.cons hs hd he' (ih.mpr hrest)

/-- Negating every edge negates `pathEffect`. -/
theorem pathEffect_map_invertEdge {alpha Q : Type} (pi : List (OCNEdge alpha Q)) :
    pathEffect (pi.map invertEdge) = -pathEffect pi := by
  induction pi with
  | nil => rfl
  | cons e rest ih => simp only [List.map_cons, pathEffect, invertEdge, ih]; omega

/-- Negating every edge preserves `pathVerts`. -/
private theorem pathVerts_map_invertEdge {alpha Q : Type} (p : Q) (pi : List (OCNEdge alpha Q)) :
    pathVerts p (pi.map invertEdge) = pathVerts p pi := by
  induction pi generalizing p with
  | nil => rfl
  | cons e rest ih => simp only [List.map_cons, pathVerts, invertEdge, ih]

/-- Applying `invertEdge` twice is the identity on edge lists. -/
private theorem map_invertEdge_invertEdge {alpha Q : Type} (pi : List (OCNEdge alpha Q)) :
    (pi.map invertEdge).map invertEdge = pi := by
  induction pi with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, ih]
    cases e; simp [invertEdge]

/-- **Lemma 24 (Exact Characterization of `CondAllCyclesZero` via `invertOCN`):**
All reachable simple cycles in `A` have zero effect iff both `A` and `invertOCN A` satisfy
`CondNNSimpleCycles`. -/
theorem lem24_allCyclesZero_iff_both_nn {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq alpha] [DecidableEq Q] (A : CounterNet alpha Q 1) (s0 : Q) :
    CondAllCyclesZero A s0 <-> CondNNSimpleCycles A s0 /\ CondNNSimpleCycles (invertOCN A) s0 := by
  have hreachIff : forall q, IsReachableFrom (invertOCN A) s0 q <-> IsReachableFrom A s0 q := by
    intro q
    constructor
    . intro h
      cases h with | intro pi hpi =>
        have h1 : ValidPath (invertOCN A) s0 ((pi.map invertEdge).map invertEdge) q := by
          rw [map_invertEdge_invertEdge]; exact hpi
        exact Exists.intro (pi.map invertEdge) (validPath_invertOCN_iff.mp h1)
    . intro h
      cases h with | intro pi hpi =>
        exact Exists.intro (pi.map invertEdge) (validPath_invertOCN_iff.mpr hpi)
  constructor
  . intro hz
    refine And.intro (fun q cyc hr hs => by have := hz q cyc hr hs; omega) ?_
    intro q cyc hr hs
    have hinv : ValidPath A q (cyc.map invertEdge) q := by
      have h1 : ValidPath (invertOCN A) q ((cyc.map invertEdge).map invertEdge) q := by
        rw [map_invertEdge_invertEdge]; exact hs.1
      exact validPath_invertOCN_iff.mp h1
    have hsimpA : IsSimpleCycle A q (cyc.map invertEdge) := by
      refine And.intro hinv (And.intro (by simp [hs.2.1]) ?_)
      rw [pathVerts_map_invertEdge]; exact hs.2.2
    have h0 := hz q (cyc.map invertEdge) ((hreachIff q).mp hr) hsimpA
    rw [pathEffect_map_invertEdge] at h0; omega
  . intro h q cyc hr hs
    have hnn := h.1 q cyc hr hs
    have hsimpI : IsSimpleCycle (invertOCN A) q (cyc.map invertEdge) := by
      refine And.intro (validPath_invertOCN_iff.mpr hs.1) (And.intro (by simp [hs.2.1]) ?_)
      rw [pathVerts_map_invertEdge]; exact hs.2.2
    have hnp := h.2 q (cyc.map invertEdge) ((hreachIff q).mpr hr) hsimpI
    rw [pathEffect_map_invertEdge] at hnp
    omega

/-- Concrete `1`-state negative-loop OCN refuting the published strict upper bound `0 < k < |Q|`
in the matrix-power cycle check of Lemma 24. -/
private def refStrictLtQOCN : CounterNet Unit (Fin 1) 1 where
  init := {Fin.mk 0 (by decide)}
  final := {Fin.mk 0 (by decide)}
  trans := {(Fin.mk 0 (by decide), (), eff1 (-1), Fin.mk 0 (by decide))}

/-- **Lemma 24 Published `0 < k < |Q|` Matrix-Power Refutation (`|Q| = 1`):**
In `refStrictLtQOCN` (`|Q| = 1`, single self-loop `0 -> 0 (-1)`), every diagonal matrix entry for
`0 < k < |Q|` is vacuously non-negative, yet `CondNNSimpleCycles` fails at the length-`|Q|` simple
cycle `k = 1`. -/
theorem lem24_published_strict_lt_Q_refutation :
    let q0 : Fin 1 := Fin.mk 0 (by decide)
    let e0 : OCNEdge Unit (Fin 1) := { src := q0, sym := (), eff := -1, dst := q0 }
    Fintype.card (Fin 1) = 1 /\
    (forall k : Nat, 0 < k -> k < Fintype.card (Fin 1) ->
      forall z : Int, minPlusPow [q0] (minPlusAdj [e0]) k q0 q0 = some z -> 0 <= z) /\
    Not (CondNNSimpleCycles refStrictLtQOCN q0) /\
    minPlusPow [q0] (minPlusAdj [e0]) 1 q0 q0 = some (-1) := by
  let q0 : Fin 1 := Fin.mk 0 (by decide)
  let e0 : OCNEdge Unit (Fin 1) := { src := q0, sym := (), eff := -1, dst := q0 }
  have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  have hvac : forall k : Nat, 0 < k -> k < Fintype.card (Fin 1) ->
      forall z : Int, minPlusPow [q0] (minPlusAdj [e0]) k q0 q0 = some z -> 0 <= z := by
    intro k hpos hlt; rw [hcard] at hlt; omega
  have hnotNN : Not (CondNNSimpleCycles refStrictLtQOCN q0) := by
    intro hnn
    have he0 : HasEdge refStrictLtQOCN e0 := by simp [HasEdge, refStrictLtQOCN, e0, q0]
    have hsimp : IsSimpleCycle refStrictLtQOCN q0 [e0] :=
      And.intro (ValidPath.cons rfl rfl he0 (ValidPath.nil q0))
        (And.intro (by decide) (by simp [pathVerts]))
    have h0 := hnn q0 [e0] (Exists.intro [] (ValidPath.nil q0)) hsimp
    simp [pathEffect, e0] at h0
  have hm1 : minPlusPow [q0] (minPlusAdj [e0]) 1 q0 q0 = some (-1) := by decide
  exact And.intro hcard (And.intro hvac (And.intro hnotNN hm1))

/-! ## Section 2: Deterministic OCNs and Step-Bounded Coverability Reductions (Lemma 24) -/

/-- Complete deterministic one-counter net (DOCN): for every state `q` and input symbol `a`, there
is a unique outgoing transition `(q, a, e, q')`. -/
def IsDeterministicOCN {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) : Prop :=
  (forall (q : Q) (a : alpha), Exists fun e : OCNEdge alpha Q => HasEdge A e /\ e.src = q /\ e.sym = a) /\
  (forall (e1 e2 : OCNEdge alpha Q),
    HasEdge A e1 -> HasEdge A e2 -> e1.src = e2.src -> e1.sym = e2.sym -> e1 = e2)

/-- Uniqueness of valid paths matching a fixed word `w` from a given start state in a DOCN. -/
theorem det_validPath_unique {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} (hdet : IsDeterministicOCN A) :
    forall {p q1 q2 : Q} {pi1 pi2 : List (OCNEdge alpha Q)},
      ValidPath A p pi1 q1 -> ValidPath A p pi2 q2 -> pathWord pi1 = pathWord pi2 ->
      pi1 = pi2 /\ q1 = q2 := by
  intro p q1 q2 pi1 pi2 hv1
  induction hv1 generalizing q2 pi2 with
  | nil p0 =>
    intro hv2 hw
    cases hv2 with
    | nil _ => exact And.intro rfl rfl
    | cons _ _ _ _ => simp [pathWord] at hw
  | @cons p0 r1 q1 e1 rest1 hs1 hd1 he1 hrest1 ih =>
    intro hv2 hw
    cases hv2 with
    | nil _ => simp [pathWord] at hw
    | @cons _ r2 q2 e2 rest2 hs2 hd2 he2 hrest2 =>
      simp only [pathWord, List.map_cons, List.cons.injEq] at hw
      have heEq : e1 = e2 := hdet.2 e1 e2 he1 he2 (by rw [hs1, hs2]) hw.1
      subst heEq
      have hrEq : r1 = r2 := by rw [<- hd1, hd2]
      subst hrEq
      have hih := ih hrest2 hw.2
      exact And.intro (congrArg (List.cons e1) hih.1) hih.2

/-- Existence of a unique valid run on every word `w` from `s0` in a complete DOCN. -/
theorem det_exists_unique_path {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} (hdet : IsDeterministicOCN A) :
    forall (p : Q) (w : List alpha),
      Exists fun q => Exists fun pi =>
        ValidPath A p pi q /\ pathWord pi = w := by
  intro p w
  induction w generalizing p with
  | nil => exact Exists.intro p (Exists.intro [] (And.intro (ValidPath.nil p) rfl))
  | cons a rest ih =>
    cases hdet.1 p a with | intro e he =>
      cases ih e.dst with | intro q hq => cases hq with | intro pi hpi =>
        exact Exists.intro q (Exists.intro (e :: pi)
          (And.intro (ValidPath.cons he.2.1 rfl he.1 hpi.1)
            (by simp only [pathWord, List.map_cons, he.2.2]; exact congrArg (List.cons a) hpi.2)))

/-- Step-bounded product OCN `A x k` over state space `Prod Q (Fin (k + 1))` from Lemma 24,
tracking path lengths `0..k`. -/
def stepBoundedOCN {alpha Q : Type} [Finite alpha] [Fintype Q] [DecidableEq alpha] [DecidableEq Q]
    (A : CounterNet alpha Q 1) (k : Nat) : CounterNet alpha (Prod Q (Fin (k + 1))) 1 where
  init := A.init.image (fun q => (q, Fin.mk 0 (Nat.zero_lt_succ k)))
  final := Finset.univ.filter (fun qi => Membership.mem A.final qi.1)
  trans :=
    (Finset.product A.trans (Finset.univ : Finset (Fin k))).image (fun ti =>
      ((ti.1.1, Fin.mk ti.2.val (Nat.lt_succ_of_lt ti.2.isLt)),
       ti.1.2.1, ti.1.2.2.1,
       (ti.1.2.2.2, Fin.mk (ti.2.val + 1) (Nat.succ_lt_succ ti.2.isLt))))

/-- Exact edge characterization of `stepBoundedOCN A k`. -/
theorem hasEdge_stepBoundedOCN_iff {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq alpha] [DecidableEq Q] (A : CounterNet alpha Q 1) (k : Nat)
    (e : OCNEdge alpha (Prod Q (Fin (k + 1)))) :
    HasEdge (stepBoundedOCN A k) e <->
      HasEdge A { src := e.src.1, sym := e.sym, eff := e.eff, dst := e.dst.1 } /\
      e.dst.2.val = e.src.2.val + 1 := by
  cases e with | mk es esym eeff ed =>
    cases es with | mk s1 s2 =>
      cases ed with | mk d1 d2 =>
        simp only [HasEdge, stepBoundedOCN, Finset.mem_image]
        constructor
        . intro h
          cases h with | intro ti hti =>
            cases ti with | mk t idx =>
              cases t with | mk t1 tr => cases tr with | mk t2 tr2 => cases tr2 with | mk t3 t4 =>
                have hmemT : Membership.mem A.trans (t1, t2, t3, t4) := (Finset.mem_product.mp hti.1).1
                simp only [Prod.mk.injEq] at hti
                have hs1 := hti.2.1.1; have hs2 := hti.2.1.2
                have hsym := hti.2.2.1; have heff := hti.2.2.2.1
                have hd1 := hti.2.2.2.2.1; have hd2 := hti.2.2.2.2.2
                subst hs1; subst hs2; subst hsym; subst heff; subst hd1; subst hd2
                exact And.intro hmemT rfl
        . intro h
          have hlt : s2.val < k := by have := d2.isLt; omega
          refine Exists.intro ((s1, esym, eff1 eeff, d1), Fin.mk s2.val hlt)
            (And.intro (Finset.mem_product.mpr (And.intro h.1 (Finset.mem_univ _))) ?_)
          simp [Fin.ext_iff, h.2]

/-- Lifts a valid path `pi` of length `<= k` in `A` into `stepBoundedOCN A k`. -/
private def liftStepPath {alpha Q : Type} (k : Nat) :
    forall (i : Nat) (pi : List (OCNEdge alpha Q)), i + pi.length <= k ->
      List (OCNEdge alpha (Prod Q (Fin (k + 1))))
  | _, [], _ => []
  | i, e :: rest, hle =>
    { src := (e.src, Fin.mk i (by simp at hle; omega)),
      sym := e.sym, eff := e.eff,
      dst := (e.dst, Fin.mk (i + 1) (by simp at hle; omega)) } ::
    liftStepPath k (i + 1) rest (by simp at hle; omega)

private theorem liftStepPath_spec {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq alpha] [DecidableEq Q] {A : CounterNet alpha Q 1} {k : Nat} :
    forall {p q : Q} {pi : List (OCNEdge alpha Q)}, ValidPath A p pi q ->
      forall (i : Nat) (hle : i + pi.length <= k),
      ValidPath (stepBoundedOCN A k) (p, Fin.mk i (by omega)) (liftStepPath k i pi hle)
        (q, Fin.mk (i + pi.length) (by omega)) /\
      pathEffect (liftStepPath k i pi hle) = pathEffect pi /\
      minPrefixEffect (liftStepPath k i pi hle) = minPrefixEffect pi /\
      maxPrefixEffect (liftStepPath k i pi hle) = maxPrefixEffect pi := by
  intro p q pi hv
  induction hv with
  | nil p0 =>
    intro i hle
    exact And.intro (ValidPath.nil _) (And.intro rfl (And.intro rfl rfl))
  | @cons p0 r0 q0 e rest hs hd he hrest ih =>
    intro i hle
    have hih := ih (i + 1) (by simp at hle; omega)
    have hEdge : HasEdge (stepBoundedOCN A k)
        { src := (e.src, Fin.mk i (by simp at hle; omega)),
          sym := e.sym, eff := e.eff,
          dst := (e.dst, Fin.mk (i + 1) (by simp at hle; omega)) } := by
      rw [hasEdge_stepBoundedOCN_iff]
      exact And.intro he rfl
    have hEnd : (Fin.mk (i + 1 + rest.length) (by simp at hle; omega) : Fin (k + 1)) =
        Fin.mk (i + (e :: rest).length) (by omega) :=
      Fin.ext (by simp; omega)
    simp only [liftStepPath, pathEffect, minPrefixEffect, maxPrefixEffect]
    refine And.intro (by
      rw [<- hEnd]
      exact ValidPath.cons (by simp [hs]) (by simp [hd]) hEdge hih.1)
      (And.intro (by rw [hih.2.1]) (And.intro (by rw [hih.2.2.1]) (by rw [hih.2.2.2])))

/-- Projects a path in `stepBoundedOCN A k` back to `A`. -/
private def projStepEdge {alpha Q : Type} {k : Nat}
    (e : OCNEdge alpha (Prod Q (Fin (k + 1)))) : OCNEdge alpha Q :=
  { src := e.src.1, sym := e.sym, eff := e.eff, dst := e.dst.1 }

private theorem projStepPath_spec {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq alpha] [DecidableEq Q] {A : CounterNet alpha Q 1} {k : Nat}
    {piS : List (OCNEdge alpha (Prod Q (Fin (k + 1))))}
    {ps qs : Prod Q (Fin (k + 1))} (hv : ValidPath (stepBoundedOCN A k) ps piS qs) :
    ValidPath A ps.1 (piS.map projStepEdge) qs.1 /\
    qs.2.val = ps.2.val + piS.length /\
    (piS.map projStepEdge).length = piS.length /\
    pathEffect (piS.map projStepEdge) = pathEffect piS /\
    minPrefixEffect (piS.map projStepEdge) = minPrefixEffect piS /\
    maxPrefixEffect (piS.map projStepEdge) = maxPrefixEffect piS := by
  induction hv with
  | nil _ =>
    exact And.intro (ValidPath.nil _)
      (And.intro (by simp) (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
  | @cons p0 r0 q0 e rest hs hd he hrest ih =>
    have hhe := (hasEdge_stepBoundedOCN_iff A k e).mp he
    have hs1 : (projStepEdge e).src = p0.1 := congrArg Prod.fst hs
    have hd1 : (projStepEdge e).dst = r0.1 := congrArg Prod.fst hd
    have hstep : r0.2.val = p0.2.val + 1 := by
      have h1 := congrArg (fun x : Prod Q (Fin (k + 1)) => x.2.val) hs
      have h2 := congrArg (fun x : Prod Q (Fin (k + 1)) => x.2.val) hd
      have h3 := hhe.2
      omega
    simp only [List.map_cons, List.length_cons, pathEffect, minPrefixEffect, maxPrefixEffect]
    exact And.intro (ValidPath.cons hs1 hd1 hhe.1 ih.1)
      (And.intro (by omega) (And.intro (by rw [ih.2.2.1])
        (And.intro (by rw [ih.2.2.2.1]; rfl) (And.intro (by rw [ih.2.2.2.2.1]; rfl)
          (by rw [ih.2.2.2.2.2]; rfl)))))

/-- Helper: every path `pi` has a prefix `pi.take i` attaining `minPrefixEffect pi` and a prefix
`pi.take j` attaining `maxPrefixEffect pi`. -/
private theorem exists_take_eq_min_and_max {alpha Q : Type} (pi : List (OCNEdge alpha Q)) :
    (Exists fun i => i <= pi.length /\ pathEffect (pi.take i) = minPrefixEffect pi) /\
    (Exists fun j => j <= pi.length /\ pathEffect (pi.take j) = maxPrefixEffect pi) := by
  induction pi with
  | nil =>
    exact And.intro (Exists.intro 0 (And.intro (Nat.le_refl 0) rfl))
      (Exists.intro 0 (And.intro (Nat.le_refl 0) rfl))
  | cons e rest ih =>
    refine And.intro ?_ ?_
    . cases ih.1 with | intro i hi =>
        simp only [minPrefixEffect]
        by_cases hle : 0 <= e.eff + minPrefixEffect rest
        . exact Exists.intro 0 (And.intro (Nat.zero_le _) (by simp [pathEffect]; omega))
        . refine Exists.intro (i + 1) (And.intro (by simp; omega) ?_)
          simp only [List.take_succ_cons, pathEffect, hi.2]; omega
    . cases ih.2 with | intro j hj =>
        simp only [maxPrefixEffect]
        by_cases hle : e.eff + maxPrefixEffect rest <= 0
        . exact Exists.intro 0 (And.intro (Nat.zero_le _) (by simp [pathEffect]; omega))
        . refine Exists.intro (j + 1) (And.intro (by simp; omega) ?_)
          simp only [List.take_succ_cons, pathEffect, hj.2]; omega

/-- **Lemma 24 (Step-Bounded Coverability Reduction for `CondAllShortAccepting`):**
In a complete DOCN `A` with `B = |Q| * ||delta||`, `CondAllShortAccepting A s0 c0` holds iff:
(1) every state reachable in `<= |Q|` steps is final, AND
(2) in `B_inv := invertOCN (stepBoundedOCN A |Q|)`, starting from `((s0, 0), B)` no executable run
covers counter `>= B + c0 + 1`. -/
theorem lem24_shortAccepting_coverability_iff {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq alpha] [DecidableEq Q]
    {A : CounterNet alpha Q 1} (hdet : IsDeterministicOCN A) (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let B := nQ * maxAbsEffect A
    let Binv := invertOCN (stepBoundedOCN A nQ)
    let start : Prod Q (Fin (nQ + 1)) := (s0, Fin.mk 0 (Nat.zero_lt_succ nQ))
    CondAllShortAccepting A s0 c0 <->
      (forall (q : Q) (pi : List (OCNEdge alpha Q)),
        ValidPath A s0 pi q -> pi.length <= nQ -> Membership.mem A.final q) /\
      Not (Exists fun qs => Exists fun piB =>
        ValidPath Binv start piB qs /\
        ExecutableFrom B piB /\
        (B + c0 + 1 : Int) <= (B : Int) + pathEffect piB) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let B := nQ * M
  let Binv := invertOCN (stepBoundedOCN A nQ)
  let start : Prod Q (Fin (nQ + 1)) := (s0, Fin.mk 0 (Nat.zero_lt_succ nQ))
  constructor
  . intro hshort
    refine And.intro ?_ ?_
    . intro q pi hv hlen
      have hlang := hshort (pathWord pi) (by rw [pathWord_length]; exact hlen)
      rw [langFrom_iff_path] at hlang
      cases hlang with | intro qf hqf => cases hqf with | intro pi' hpi' =>
        have hEq := det_validPath_unique hdet hv hpi'.1 hpi'.2.2.1.symm
        rw [hEq.2]; exact hpi'.2.1
    . intro hcov
      cases hcov with | intro qs hqs => cases hqs with | intro piB hpiB =>
        have hvS : ValidPath (stepBoundedOCN A nQ) start (piB.map invertEdge) qs :=
          validPath_invertOCN_iff.mp (by rw [map_invertEdge_invertEdge]; exact hpiB.1)
        have hproj := projStepPath_spec hvS
        have hlenLe : ((piB.map invertEdge).map projStepEdge).length <= nQ := by
          have h1 := qs.2.isLt
          have h2 := hproj.2.1
          have h3 := hproj.2.2.1
          simp only [start, List.length_map] at h2 h3
          simp only [List.length_map]
          omega
        have hlang := hshort (pathWord ((piB.map invertEdge).map projStepEdge))
          (by rw [pathWord_length]; exact hlenLe)
        rw [langFrom_iff_path] at hlang
        cases hlang with | intro qf hqf => cases hqf with | intro pi' hpi' =>
          have hEq := det_validPath_unique hdet hproj.1 hpi'.1 hpi'.2.2.1.symm
          have hex : ExecutableFrom c0 ((piB.map invertEdge).map projStepEdge) := by
            rw [hEq.1]; exact hpi'.2.2.2
          have hleEff : minPrefixEffect ((piB.map invertEdge).map projStepEdge) <=
              pathEffect ((piB.map invertEdge).map projStepEdge) := minPrefixEffect_le_pathEffect _
          have heffInv : pathEffect ((piB.map invertEdge).map projStepEdge) = -pathEffect piB := by
            rw [hproj.2.2.2.1, pathEffect_map_invertEdge]
          simp only [ExecutableFrom] at hex
          have hcovE := hpiB.2.2
          omega
  . intro h w hw
    cases det_exists_unique_path hdet s0 w with | intro qf hqf => cases hqf with | intro pi hpi =>
      have hlenLe : pi.length <= nQ := by rw [<- pathWord_length, hpi.2]; exact hw
      have hfin : Membership.mem A.final qf := h.1 qf pi hpi.1 hlenLe
      have hex : ExecutableFrom c0 pi := by
        apply Classical.byContradiction
        intro hnotEx
        simp only [ExecutableFrom] at hnotEx
        cases (exists_take_eq_min_and_max pi).1 with | intro i hi =>
          have hsplit := validPath_append_iff.mp (by rw [List.take_append_drop i pi]; exact hpi.1)
          cases hsplit with | intro r hr =>
            have hpreLen : (pi.take i).length <= nQ := by
              rw [List.length_take]; omega
            have hlift := liftStepPath_spec (k := nQ) hr.1 0 (by omega)
            let piS := liftStepPath nQ 0 (pi.take i) (by omega)
            let piB := piS.map invertEdge
            have hvB : ValidPath Binv start piB (r, Fin.mk (0 + (pi.take i).length) (by omega)) :=
              validPath_invertOCN_iff.mpr hlift.1
            have hexB : ExecutableFrom B piB := by
              have hpreBd := validPath_effect_bounds hr.1
              have hminB : minPrefixEffect piB = -maxPrefixEffect (pi.take i) := by
                have haux : forall xs : List (OCNEdge alpha (Prod Q (Fin (nQ + 1)))),
                    minPrefixEffect (xs.map invertEdge) = -maxPrefixEffect xs := by
                  intro xs
                  induction xs with
                  | nil => rfl
                  | cons e rest ihx =>
                    simp only [List.map_cons, minPrefixEffect, maxPrefixEffect, invertEdge, ihx]; omega
                rw [haux piS, hlift.2.2.2]
              have hmul : (pi.take i).length * M <= B := Nat.mul_le_mul_right M hpreLen
              have hmaxLe : maxPrefixEffect (pi.take i) <= (((pi.take i).length * M : Nat) : Int) := hpreBd.2.1
              simp only [ExecutableFrom, hminB]; omega
            have heffB : pathEffect piB = -pathEffect (pi.take i) := by
              rw [pathEffect_map_invertEdge, hlift.2.1]
            apply h.2
            exact Exists.intro (r, Fin.mk (0 + (pi.take i).length) (by omega)) (Exists.intro piB
              (And.intro hvB (And.intro hexB (by omega))))
      rw [langFrom_iff_path]
      exact Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hfin (And.intro hpi.2 hex))))

/-- **Lemma 24 (Step-Bounded Coverability Reduction for `CondAllShortBAccepting`):**
In a complete DOCN `A` with `B = |Q| * ||delta||`, `CondAllShortBAccepting A s0 c0 b` holds iff
`CondAllShortAccepting A s0 c0`, `c0 <= b`, and in `stepBoundedOCN A |Q|` starting from `((s0, 0), B)`
no executable run covers counter `>= B + (b - c0) + 1`. -/
theorem lem24_shortBAccepting_coverability_iff {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq alpha] [DecidableEq Q]
    {A : CounterNet alpha Q 1} (hdet : IsDeterministicOCN A) (s0 : Q) (c0 b : Nat) :
    let nQ := Fintype.card Q
    let B := nQ * maxAbsEffect A
    let Bpos := stepBoundedOCN A nQ
    let start : Prod Q (Fin (nQ + 1)) := (s0, Fin.mk 0 (Nat.zero_lt_succ nQ))
    CondAllShortBAccepting A s0 c0 b <->
      CondAllShortAccepting A s0 c0 /\
      c0 <= b /\
      Not (Exists fun qs => Exists fun piS =>
        ValidPath Bpos start piS qs /\
        ExecutableFrom B piS /\
        (B + (b - c0) + 1 : Int) <= (B : Int) + pathEffect piS) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let B := nQ * M
  let Bpos := stepBoundedOCN A nQ
  let start : Prod Q (Fin (nQ + 1)) := (s0, Fin.mk 0 (Nat.zero_lt_succ nQ))
  constructor
  . intro hshortB
    have hshort : CondAllShortAccepting A s0 c0 := by
      intro w hw
      have hbw := hshortB w hw
      rw [boundedLangFrom_iff_path] at hbw
      rw [langFrom_iff_path]
      cases hbw with | intro qf hqf => cases hqf with | intro pi hpi =>
        exact Exists.intro qf (Exists.intro pi
          (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 hpi.2.2.2.1))))
    have hc0le : c0 <= b := by
      have hnil := hshortB [] (Nat.zero_le _)
      rw [boundedLangFrom_iff_path] at hnil
      cases hnil with | intro qf hqf => cases hqf with | intro pi hpi =>
        have hlen : pi.length = 0 := by
          have := congrArg List.length hpi.2.2.1; simpa [pathWord_length] using this
        cases pi with
        | nil => have h2 := hpi.2.2.2.2; simp [maxPrefixEffect] at h2; omega
        | cons _ _ => simp at hlen
    refine And.intro hshort (And.intro hc0le ?_)
    intro hcov
    cases hcov with | intro qs hqs => cases hqs with | intro piS hpiS =>
      have hproj := projStepPath_spec hpiS.1
      have hlenLe : (piS.map projStepEdge).length <= nQ := by
        have h1 := qs.2.isLt; have h2 := hproj.2.1; have h3 := hproj.2.2.1
        dsimp only [start] at h2; omega
      have hbw := hshortB (pathWord (piS.map projStepEdge)) (by rw [pathWord_length]; exact hlenLe)
      rw [boundedLangFrom_iff_path] at hbw
      cases hbw with | intro qf hqf => cases hqf with | intro pi' hpi' =>
        have hEq := det_validPath_unique hdet hproj.1 hpi'.1 hpi'.2.2.1.symm
        have hmaxBd : (c0 : Int) + maxPrefixEffect (piS.map projStepEdge) <= (b : Int) := by
          rw [hEq.1]; exact hpi'.2.2.2.2
        have hleMax := pathEffect_le_maxPrefixEffect (piS.map projStepEdge)
        have heffEq := hproj.2.2.2.1
        have hcovE := hpiS.2.2
        omega
  . intro h w hw
    have hlang := h.1 w hw
    rw [langFrom_iff_path] at hlang
    rw [boundedLangFrom_iff_path]
    cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
      have hlenLe : pi.length <= nQ := by rw [<- pathWord_length, hpi.2.2.1]; exact hw
      have hmaxLe : (c0 : Int) + maxPrefixEffect pi <= (b : Int) := by
        apply Classical.byContradiction
        intro hgt
        cases (exists_take_eq_min_and_max pi).2 with | intro j hj =>
          have hsplit := validPath_append_iff.mp (by rw [List.take_append_drop j pi]; exact hpi.1)
          cases hsplit with | intro r hr =>
            have hpreLen : (pi.take j).length <= nQ := by rw [List.length_take]; omega
            have hlift := liftStepPath_spec (k := nQ) hr.1 0 (by omega)
            let piS := liftStepPath nQ 0 (pi.take j) (by omega)
            have hexS : ExecutableFrom B piS := by
              have hpreBd := validPath_effect_bounds hr.1
              have hmul : (pi.take j).length * M <= B := Nat.mul_le_mul_right M hpreLen
              have hminGe : -(((pi.take j).length * M : Nat) : Int) <= minPrefixEffect (pi.take j) := hpreBd.1
              simp only [ExecutableFrom, piS, hlift.2.2.1]; omega
            apply h.2.2
            have hc0le := h.2.1
            exact Exists.intro (r, Fin.mk (0 + (pi.take j).length) (by omega)) (Exists.intro piS
              (And.intro hlift.1 (And.intro hexS (by rw [hlift.2.1]; omega))))
      exact Exists.intro qf (Exists.intro pi
        (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 (And.intro hpi.2.2.2 hmaxLe)))))

/-! ## Section 3: Three-Problem Structural Characterizations (Lemma 25 and Theorem 26) -/

/-- Under `CondNNSimpleCycles A s0`, every valid path from `s0` shortens to a simple path of length
`< |Q|` with effect `<= pathEffect pi`. -/
private theorem exists_simple_path_le_effect {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} {s0 : Q} (hnn : CondNNSimpleCycles A s0) :
    forall (n : Nat) {q : Q} {pi : List (OCNEdge alpha Q)},
      pi.length = n -> ValidPath A s0 pi q ->
      Exists fun tau => ValidPath A s0 tau q /\ tau.length < Fintype.card Q /\
        pathEffect tau <= pathEffect pi := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q pi hlen hv
    by_cases hlt : pi.length < Fintype.card Q
    . exact Exists.intro pi (And.intro hv (And.intro hlt (Int.le_refl _)))
    . cases exists_simple_cycle_of_len_ge hv (by omega) with | intro x hx =>
        cases hx with | intro pre hpre => cases hpre with | intro cyc hcyc =>
          cases hcyc with | intro suf hsuf =>
            have hcycNN : 0 <= pathEffect cyc :=
              hnn x cyc (Exists.intro pre hsuf.2.1) hsuf.2.2.1
            have hshort : (pre ++ suf).length < n := by
              have h1 : pi.length = pre.length + cyc.length + suf.length := by
                rw [hsuf.1, List.length_append, List.length_append]
              have hpos := hsuf.2.2.1.2.1
              simp only [List.length_append]; omega
            cases ih (pre ++ suf).length hshort rfl (validPath_append hsuf.2.1 hsuf.2.2.2) with
            | intro tau htau =>
              refine Exists.intro tau (And.intro htau.1 (And.intro htau.2.1 ?_))
              have heq : pathEffect pi = pathEffect (pre ++ suf) + pathEffect cyc := by
                rw [hsuf.1, pathEffect_append, pathEffect_append, pathEffect_append]; omega
              omega

/-- Under `CondAllCyclesZero A s0`, every valid path from `s0` shortens to a simple path of length
`< |Q|` with the exact same `pathEffect`. -/
private theorem exists_simple_path_eq_effect {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} {s0 : Q} (hz : CondAllCyclesZero A s0) :
    forall (n : Nat) {q : Q} {pi : List (OCNEdge alpha Q)},
      pi.length = n -> ValidPath A s0 pi q ->
      Exists fun tau => ValidPath A s0 tau q /\ tau.length < Fintype.card Q /\
        pathEffect tau = pathEffect pi := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q pi hlen hv
    by_cases hlt : pi.length < Fintype.card Q
    . exact Exists.intro pi (And.intro hv (And.intro hlt rfl))
    . cases exists_simple_cycle_of_len_ge hv (by omega) with | intro x hx =>
        cases hx with | intro pre hpre => cases hpre with | intro cyc hcyc =>
          cases hcyc with | intro suf hsuf =>
            have hcyc0 : pathEffect cyc = 0 :=
              hz x cyc (Exists.intro pre hsuf.2.1) hsuf.2.2.1
            have hshort : (pre ++ suf).length < n := by
              have h1 : pi.length = pre.length + cyc.length + suf.length := by
                rw [hsuf.1, List.length_append, List.length_append]
              have hpos := hsuf.2.2.1.2.1
              simp only [List.length_append]; omega
            cases ih (pre ++ suf).length hshort rfl (validPath_append hsuf.2.1 hsuf.2.2.2) with
            | intro tau htau =>
              refine Exists.intro tau (And.intro htau.1 (And.intro htau.2.1 ?_))
              have heq : pathEffect pi = pathEffect (pre ++ suf) + pathEffect cyc := by
                rw [hsuf.1, pathEffect_append, pathEffect_append, pathEffect_append]; omega
              omega

/-- **Lemma 25(1) (DOCN Universality Characterization, Almagor-Boker-Hofman-Totzke 2020):**
For a complete DOCN `A`, `IsUniversalFrom A s0 c0` holds iff `CondNNSimpleCycles A s0` and
`CondAllShortAccepting A s0 c0` (equivalently for words of length `< |Q|`). -/
theorem lem25_docn_universality_char {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} (hdet : IsDeterministicOCN A) (s0 : Q) (c0 : Nat) :
    IsUniversalFrom A s0 c0 <->
      CondNNSimpleCycles A s0 /\ CondAllShortAccepting A s0 c0 := by
  let M := maxAbsEffect A
  constructor
  . intro huniv
    refine And.intro ?_ (fun w _ => huniv w)
    intro q cyc hreach hsimp
    apply Classical.byContradiction
    intro hneg
    cases hreach with | intro pre hpre =>
      let k : Nat := c0 + pre.length * M + 1
      let pi := pre ++ repeatPath k cyc
      have hvPi : ValidPath A s0 pi q := validPath_append hpre (validPath_repeatPath hsimp.1 k)
      have hlang := huniv (pathWord pi)
      rw [langFrom_iff_path] at hlang
      cases hlang with | intro qf hqf => cases hqf with | intro pi' hpi' =>
        have hEq := det_validPath_unique hdet hvPi hpi'.1 hpi'.2.2.1.symm
        have hex : ExecutableFrom c0 pi := by rw [hEq.1]; exact hpi'.2.2.2
        have hpreBd := validPath_effect_bounds hpre
        have hle := minPrefixEffect_le_pathEffect pi
        have hmul : (k : Int) * pathEffect cyc <= -(k : Int) := by
          have h1 : (k : Int) * pathEffect cyc <= (k : Int) * (-1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
          omega
        simp only [ExecutableFrom, pi, pathEffect_append, repeatPath_effect] at hex hle
        have hpreUp : pathEffect pre <= ((pre.length * M : Nat) : Int) := hpreBd.2.2.2
        have hkDef : (k : Int) = (c0 : Int) + ((pre.length * M : Nat) : Int) + 1 := by
          simp only [k]; omega
        omega
  . intro h
    have haux : forall (n : Nat) (w : List alpha), w.length = n -> LangFrom A s0 c0 w := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro w hlen
        by_cases hshort : w.length <= Fintype.card Q
        . exact h.2 w hshort
        . cases det_exists_unique_path hdet s0 w with | intro qf hqf => cases hqf with | intro pi hpi =>
            have hpiLen : pi.length = w.length := by rw [<- pathWord_length, hpi.2]
            cases exists_simple_cycle_of_len_ge hpi.1 (by omega) with | intro x hx =>
              cases hx with | intro pre hpre => cases hpre with | intro cyc hcyc =>
                cases hcyc with | intro suf hsuf =>
                  have hcycNN : 0 <= pathEffect cyc :=
                    h.1 x cyc (Exists.intro pre hsuf.2.1) hsuf.2.2.1
                  have hlt : (pre ++ suf).length < n := by
                    have h1 : pi.length = pre.length + cyc.length + suf.length := by
                      rw [hsuf.1, List.length_append, List.length_append]
                    have hpos := hsuf.2.2.1.2.1
                    simp only [List.length_append]; omega
                  have hshortLang := ih (pathWord (pre ++ suf)).length
                    (by rw [pathWord_length]; exact hlt) (pathWord (pre ++ suf)) rfl
                  rw [langFrom_iff_path] at hshortLang
                  cases hshortLang with | intro qf' hqf' => cases hqf' with | intro pi' hpi' =>
                    have hEq := det_validPath_unique hdet (validPath_append hsuf.2.1 hsuf.2.2.2)
                      hpi'.1 hpi'.2.2.1.symm
                    have hfin : Membership.mem A.final qf := by rw [hEq.2]; exact hpi'.2.1
                    have hexShort : ExecutableFrom c0 (pre ++ suf) := by
                      rw [hEq.1]; exact hpi'.2.2.2
                    -- Every strict prefix of `pi` is shorter than `n`, hence executable by `ih`.
                    have hstrictExec : forall i : Nat, i < pi.length ->
                        0 <= (c0 : Int) + pathEffect (pi.take i) := by
                      intro i hilt
                      have hwi := ih (pathWord (pi.take i)).length
                        (by rw [pathWord_length, List.length_take]; omega) (pathWord (pi.take i)) rfl
                      rw [langFrom_iff_path] at hwi
                      cases hwi with | intro q1 hq1 => cases hq1 with | intro p1 hp1 =>
                        have hsp := validPath_append_iff.mp (by rw [List.take_append_drop i pi]; exact hpi.1)
                        cases hsp with | intro r1 hr1 =>
                          have hEq1 := det_validPath_unique hdet hr1.1 hp1.1 hp1.2.2.1.symm
                          have hex1 : ExecutableFrom c0 (pi.take i) := by rw [hEq1.1]; exact hp1.2.2.2
                          have hle1 := minPrefixEffect_le_pathEffect (pi.take i)
                          simp only [ExecutableFrom] at hex1; omega
                    have hexFull : ExecutableFrom c0 pi := by
                      cases (exists_take_eq_min_and_max pi).1 with | intro i hi =>
                        simp only [ExecutableFrom, <- hi.2]
                        by_cases hilt : i < pi.length
                        . exact hstrictExec i hilt
                        . have hieq : i = pi.length := by omega
                          rw [hieq, List.take_length]
                          have hleS := minPrefixEffect_le_pathEffect (pre ++ suf)
                          simp only [ExecutableFrom] at hexShort
                          have heq : pathEffect pi = pathEffect (pre ++ suf) + pathEffect cyc := by
                            rw [hsuf.1, pathEffect_append, pathEffect_append, pathEffect_append]; omega
                          omega
                    rw [langFrom_iff_path]
                    exact Exists.intro qf (Exists.intro pi
                      (And.intro hpi.1 (And.intro hfin (And.intro hpi.2 hexFull))))
    intro w; exact haux w.length w rfl

/-- **Lemma 25(2) (DOCN Initial-Value Universality Characterization, Almagor-Boker-Hofman-Totzke 2020):**
For a complete DOCN `A`, `IsInitialValUniversal A s0` holds iff `CondNNSimpleCycles A s0` and
`CondAutUniversal A s0`, with explicit universal initial counter `c0 = |Q| * ||delta||`. -/
theorem lem25_docn_init_univ_char {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} (hdet : IsDeterministicOCN A) (s0 : Q) :
    IsInitialValUniversal A s0 <->
      CondNNSimpleCycles A s0 /\ CondAutUniversal A s0 := by
  constructor
  . intro hiv
    cases hiv with | intro c0 hc0 =>
      have hnn := ((lem25_docn_universality_char hdet s0 c0).mp hc0).1
      refine And.intro hnn (fun w => ?_)
      have hlang := hc0 w
      rw [langFrom_iff_path] at hlang
      cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
        exact Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.1 hpi.2.2.1)))
  . intro h
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    refine Exists.intro (nQ * M) (fun w => ?_)
    cases h.2 w with | intro qf hqf => cases hqf with | intro pi hpi =>
      have hex : ExecutableFrom (nQ * M) pi := by
        cases (exists_take_eq_min_and_max pi).1 with | intro i hi =>
          have hsp := validPath_append_iff.mp (by rw [List.take_append_drop i pi]; exact hpi.1)
          cases hsp with | intro r hr =>
            cases exists_simple_path_le_effect h.1 (pi.take i).length rfl hr.1 with | intro tau htau =>
              have htauBd := validPath_effect_bounds htau.1
              have hmul : tau.length * M <= nQ * M := Nat.mul_le_mul_right M (by omega)
              have hlow : -((tau.length * M : Nat) : Int) <= pathEffect tau := htauBd.2.2.1
              simp only [ExecutableFrom, <- hi.2]; omega
      rw [langFrom_iff_path]
      exact Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2 hex))))

/-- Repaired DOCN bounded-universality counter ceiling `c0 + |Q| * ||delta||` for Lemma 25(3). -/
def docnBoundedCeiling {alpha Q : Type} [Finite alpha] [Fintype Q]
    (A : CounterNet alpha Q 1) (c0 : Nat) : Nat :=
  c0 + Fintype.card Q * maxAbsEffect A

/-- **Lemma 25(3) (DOCN Bounded Universality Characterization -- repaired ceiling `c0 + |Q| * ||delta||`):**
For a complete DOCN `A`, `IsBoundedUniversal A s0 c0` holds iff `CondAllCyclesZero A s0` and
`CondAllShortBAccepting A s0 c0 (docnBoundedCeiling A c0)` (equivalently `CondAllShortAccepting A s0 c0`). -/
theorem lem25_docn_bounded_univ_char {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} (hdet : IsDeterministicOCN A) (s0 : Q) (c0 : Nat) :
    IsBoundedUniversal A s0 c0 <->
      CondAllCyclesZero A s0 /\ CondAllShortBAccepting A s0 c0 (docnBoundedCeiling A c0) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  constructor
  . intro hbu
    cases hbu with | intro b hb =>
      have huniv : IsUniversalFrom A s0 c0 := by
        intro w
        have hbw := hb w
        rw [boundedLangFrom_iff_path] at hbw
        rw [langFrom_iff_path]
        cases hbw with | intro qf hqf => cases hqf with | intro pi hpi =>
          exact Exists.intro qf (Exists.intro pi
            (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 hpi.2.2.2.1))))
      have hnn : CondNNSimpleCycles A s0 := ((lem25_docn_universality_char hdet s0 c0).mp huniv).1
      have hzero : CondAllCyclesZero A s0 := by
        intro q cyc hreach hsimp
        have hge := hnn q cyc hreach hsimp
        apply Classical.byContradiction
        intro hne
        have hpos : 1 <= pathEffect cyc := by omega
        cases hreach with | intro pre hpre =>
          let k : Nat := b + pre.length * M + 1
          let pi := pre ++ repeatPath k cyc
          have hvPi : ValidPath A s0 pi q := validPath_append hpre (validPath_repeatPath hsimp.1 k)
          have hbw := hb (pathWord pi)
          rw [boundedLangFrom_iff_path] at hbw
          cases hbw with | intro qf hqf => cases hqf with | intro pi' hpi' =>
            have hEq := det_validPath_unique hdet hvPi hpi'.1 hpi'.2.2.1.symm
            have hmax : (c0 : Int) + maxPrefixEffect pi <= (b : Int) := by rw [hEq.1]; exact hpi'.2.2.2.2
            have hle := pathEffect_le_maxPrefixEffect pi
            have hpreBd := validPath_effect_bounds hpre
            have hpreLow : -((pre.length * M : Nat) : Int) <= pathEffect pre := hpreBd.2.2.1
            have hmul : (k : Int) <= (k : Int) * pathEffect cyc := by
              have h1 : (k : Int) * 1 <= (k : Int) * pathEffect cyc :=
                Int.mul_le_mul_of_nonneg_left hpos (Int.natCast_nonneg k)
              omega
            simp only [pi, pathEffect_append, repeatPath_effect] at hle hmax
            have hkDef : (k : Int) = (b : Int) + ((pre.length * M : Nat) : Int) + 1 := by
              simp only [k]; omega
            omega
      refine And.intro hzero (fun w hw => ?_)
      have hlang := huniv w
      rw [langFrom_iff_path] at hlang
      rw [boundedLangFrom_iff_path]
      cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
        have hlen : pi.length <= nQ := by rw [<- pathWord_length, hpi.2.2.1]; exact hw
        have hbd := validPath_effect_bounds hpi.1
        have hmaxLe : (c0 : Int) + maxPrefixEffect pi <= (docnBoundedCeiling A c0 : Int) := by
          have h1 : maxPrefixEffect pi <= ((pi.length * M : Nat) : Int) := hbd.2.1
          have h2 : pi.length * M <= nQ * M := Nat.mul_le_mul_right M hlen
          simp only [docnBoundedCeiling]; dsimp only [nQ, M] at h1 h2; omega
        exact Exists.intro qf (Exists.intro pi
          (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 (And.intro hpi.2.2.2 hmaxLe)))))
  . intro h
    have hnn : CondNNSimpleCycles A s0 := fun q cyc hr hs => by have := h.1 q cyc hr hs; omega
    have hshort : CondAllShortAccepting A s0 c0 := by
      intro w hw
      have hbw := h.2 w hw
      rw [boundedLangFrom_iff_path] at hbw
      rw [langFrom_iff_path]
      cases hbw with | intro qf hqf => cases hqf with | intro pi hpi =>
        exact Exists.intro qf (Exists.intro pi
          (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 hpi.2.2.2.1))))
    have huniv : IsUniversalFrom A s0 c0 :=
      (lem25_docn_universality_char hdet s0 c0).mpr (And.intro hnn hshort)
    refine Exists.intro (docnBoundedCeiling A c0) (fun w => ?_)
    have hlang := huniv w
    rw [langFrom_iff_path] at hlang
    rw [boundedLangFrom_iff_path]
    cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
      have hmaxLe : (c0 : Int) + maxPrefixEffect pi <= (docnBoundedCeiling A c0 : Int) := by
        cases (exists_take_eq_min_and_max pi).2 with | intro j hj =>
          have hsp := validPath_append_iff.mp (by rw [List.take_append_drop j pi]; exact hpi.1)
          cases hsp with | intro r hr =>
            cases exists_simple_path_eq_effect h.1 (pi.take j).length rfl hr.1 with | intro tau htau =>
              have htauBd := validPath_effect_bounds htau.1
              have hmul : tau.length * M <= nQ * M := Nat.mul_le_mul_right M (by omega)
              have hup : pathEffect tau <= ((tau.length * M : Nat) : Int) := htauBd.2.2.2
              simp only [docnBoundedCeiling, <- hj.2, <- htau.2.2]
              dsimp only [nQ, M] at hmul hup; omega
      exact Exists.intro qf (Exists.intro pi
        (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 (And.intro hpi.2.2.2 hmaxLe)))))

/-- Concrete `1`-state zero-weight DOCN refuting the published `b' = |Q| * ||delta||` ceiling in
Lemma 25(3) when `c_0 > |Q| * ||delta||`. -/
private def refBPrimeOCN : CounterNet Unit (Fin 1) 1 where
  init := {Fin.mk 0 (by decide)}
  final := {Fin.mk 0 (by decide)}
  trans := {(Fin.mk 0 (by decide), (), eff1 0, Fin.mk 0 (by decide))}

/-- **Lemma 25(3) Published `b' = |Q| * ||delta||` Refutation Witness (`|Q| = 1, ||delta|| = 0, c_0 = 1`):**
In `refBPrimeOCN`, the net is deterministic and bounded-universal from `(0, 1)` (with `b = 1`),
yet `b' = |Q| * ||delta|| = 0 < 1` fails even on the empty word `[]`, whereas the repaired ceiling
`docnBoundedCeiling refBPrimeOCN 1 = 1` succeeds. -/
theorem lem25_published_bprime_refutation :
    let q0 : Fin 1 := Fin.mk 0 (by decide)
    IsDeterministicOCN refBPrimeOCN /\
    Fintype.card (Fin 1) * maxAbsEffect refBPrimeOCN = 0 /\
    IsBoundedUniversal refBPrimeOCN q0 1 /\
    Not (CondAllShortBAccepting refBPrimeOCN q0 1 (Fintype.card (Fin 1) * maxAbsEffect refBPrimeOCN)) /\
    CondAllShortBAccepting refBPrimeOCN q0 1 (docnBoundedCeiling refBPrimeOCN 1) := by
  let q0 : Fin 1 := Fin.mk 0 (by decide)
  let e0 : OCNEdge Unit (Fin 1) := { src := q0, sym := (), eff := 0, dst := q0 }
  have he0 : HasEdge refBPrimeOCN e0 := by simp [HasEdge, refBPrimeOCN, e0, q0]
  have hdet : IsDeterministicOCN refBPrimeOCN := by
    refine And.intro ?_ ?_
    . intro q a; cases a; have hq : q = q0 := Fin.ext (by omega); subst hq
      exact Exists.intro e0 (And.intro he0 (And.intro rfl rfl))
    . intro e1 e2 h1 h2 _ _
      cases e1 with | mk s1 a1 f1 d1 => cases e2 with | mk s2 a2 f2 d2 =>
        cases a1; cases a2
        simp only [HasEdge, refBPrimeOCN, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
        have hf1 := eff1_inj h1.2.2.1; have hf2 := eff1_inj h2.2.2.1
        rw [h1.1, h2.1, hf1, hf2, h1.2.2.2, h2.2.2.2]
  have hM : maxAbsEffect refBPrimeOCN = 0 := by simp only [maxAbsEffect, refBPrimeOCN]; decide
  have hb0 : Fintype.card (Fin 1) * maxAbsEffect refBPrimeOCN = 0 := by rw [Fintype.card_fin, hM]
  have hbu : IsBoundedUniversal refBPrimeOCN q0 1 := by
    refine Exists.intro 1 (fun w => ?_)
    rw [boundedLangFrom_iff_path]
    refine Exists.intro q0 (Exists.intro (repeatPath w.length [e0])
      (And.intro (validPath_repeatPath (ValidPath.cons rfl rfl he0 (ValidPath.nil q0)) w.length)
        (And.intro (by simp [refBPrimeOCN, q0]) (And.intro ?_ ?_))))
    . rw [pathWord_unary, repeatPath_length, List.length_singleton, Nat.mul_one]
      induction w with
      | nil => rfl
      | cons u rest ih =>
        cases u
        simp only [List.length_cons, unaryWord, List.replicate_succ]
        exact congrArg (List.cons ()) ih
    . cases hw : w.length with
      | zero => simp [repeatPath, BoundedExecutable, ExecutableFrom, minPrefixEffect, maxPrefixEffect]
      | succ k =>
        have hzb := repeatPath_zero_bounds (gamma := [e0]) rfl (k + 1) (Nat.succ_pos k)
        simp only [BoundedExecutable, ExecutableFrom, hzb.1, hzb.2]
        decide
  have hnot0 : Not (CondAllShortBAccepting refBPrimeOCN q0 1 (Fintype.card (Fin 1) * maxAbsEffect refBPrimeOCN)) := by
    rw [hb0]
    intro h
    have hnil := h [] (Nat.zero_le _)
    rw [boundedLangFrom_iff_path] at hnil
    cases hnil with | intro qf hqf => cases hqf with | intro pi hpi =>
      have hlen : pi.length = 0 := by
        have := congrArg List.length hpi.2.2.1; simpa [pathWord_length] using this
      cases pi with
      | nil => have h2 := hpi.2.2.2.2; simp [maxPrefixEffect] at h2
      | cons _ _ => simp at hlen
  have hrep := ((lem25_docn_bounded_univ_char hdet q0 1).mp hbu).2
  exact And.intro hdet (And.intro hb0 (And.intro hbu (And.intro hnot0 hrep)))

/-- **Theorem 26 (Unified Algorithmic Reduction for DOCN Universality Problems):**
Combining Lemmas 24 and 25, all three universality problems of a complete DOCN reduce to
finite-graph DFA finality, min-plus matrix powering over `1 <= k <= |Q|` (on `A` and `invertOCN A`),
and step-bounded counter coverability over `stepBoundedOCN A |Q|`. -/
theorem thm26_docn_decision_char {alpha Q : Type} [Finite alpha] [Fintype Q]
    [DecidableEq alpha] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {edges : List (OCNEdge alpha Q)} {states : List Q}
    (hdet : IsDeterministicOCN A)
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hStates : forall q, Membership.mem states q) (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let B := nQ * maxAbsEffect A
    let start : Prod Q (Fin (nQ + 1)) := (s0, Fin.mk 0 (Nat.zero_lt_succ nQ))
    let nnDiag := forall (q : Q) (k : Nat), IsReachableFrom A s0 q -> 1 <= k -> k <= nQ ->
      forall z : Int, minPlusPowSq states (minPlusAdj edges) k q q = some z -> 0 <= z
    let invDiag := forall (q : Q) (k : Nat), IsReachableFrom (invertOCN A) s0 q -> 1 <= k -> k <= nQ ->
      forall z : Int, minPlusPowSq states (minPlusAdj (edges.map invertEdge)) k q q = some z -> 0 <= z
    let shortFinal := forall (q : Q) (pi : List (OCNEdge alpha Q)),
      ValidPath A s0 pi q -> pi.length <= nQ -> Membership.mem A.final q
    let noNegCov := Not (Exists fun qs => Exists fun piB =>
      ValidPath (invertOCN (stepBoundedOCN A nQ)) start piB qs /\
      ExecutableFrom B piB /\ (B + c0 + 1 : Int) <= (B : Int) + pathEffect piB)
    (IsUniversalFrom A s0 c0 <-> nnDiag /\ shortFinal /\ noNegCov) /\
    (IsInitialValUniversal A s0 <-> nnDiag /\ CondAutUniversal A s0) /\
    (IsBoundedUniversal A s0 c0 <-> nnDiag /\ invDiag /\ shortFinal /\ noNegCov) := by
  have hInvEdges : forall e, Membership.mem (edges.map invertEdge) e <-> HasEdge (invertOCN A) e := by
    intro e
    rw [hasEdge_invertOCN_iff]
    constructor
    . intro h
      cases List.mem_map.mp h with | intro e0 he0 =>
        have hinv : invertEdge e = e0 := by rw [<- he0.2]; cases e0; simp [invertEdge]
        rw [hinv]; exact (hEdges e0).mp he0.1
    . intro h
      refine List.mem_map.mpr (Exists.intro (invertEdge e) (And.intro ((hEdges _).mpr h) ?_))
      cases e; simp [invertEdge]
  have hnnIff : CondNNSimpleCycles A s0 <->
      forall (q : Q) (k : Nat), IsReachableFrom A s0 q -> 1 <= k -> k <= Fintype.card Q ->
        forall z : Int, minPlusPowSq states (minPlusAdj edges) k q q = some z -> 0 <= z := by
    rw [lem24_minPlus_nnSimpleCycles_iff hEdges hStates s0]
    constructor
    . intro h q k hr h1 h2 z hz; rw [minPlusPowSq_eq_minPlusPow hStates] at hz; exact h q k hr h1 h2 z hz
    . intro h q k hr h1 h2 z hz; rw [<- minPlusPowSq_eq_minPlusPow hStates] at hz; exact h q k hr h1 h2 z hz
  have hinvIff : CondNNSimpleCycles (invertOCN A) s0 <->
      forall (q : Q) (k : Nat), IsReachableFrom (invertOCN A) s0 q -> 1 <= k -> k <= Fintype.card Q ->
        forall z : Int, minPlusPowSq states (minPlusAdj (edges.map invertEdge)) k q q = some z -> 0 <= z := by
    rw [lem24_minPlus_nnSimpleCycles_iff hInvEdges hStates s0]
    constructor
    . intro h q k hr h1 h2 z hz; rw [minPlusPowSq_eq_minPlusPow hStates] at hz; exact h q k hr h1 h2 z hz
    . intro h q k hr h1 h2 z hz; rw [<- minPlusPowSq_eq_minPlusPow hStates] at hz; exact h q k hr h1 h2 z hz
  have hshortIff := lem24_shortAccepting_coverability_iff hdet s0 c0
  dsimp only at hshortIff
  refine And.intro ?_ (And.intro ?_ ?_)
  . rw [lem25_docn_universality_char hdet s0 c0, hnnIff, hshortIff]
  . rw [lem25_docn_init_univ_char hdet s0, hnnIff]
  . rw [lem25_docn_bounded_univ_char hdet s0 c0, lem24_allCyclesZero_iff_both_nn A s0, hnnIff, hinvIff]
    have hshortBIff : CondAllShortBAccepting A s0 c0 (docnBoundedCeiling A c0) <->
        CondAllShortAccepting A s0 c0 := by
      constructor
      . intro hb w hw
        have hbw := hb w hw
        rw [boundedLangFrom_iff_path] at hbw
        rw [langFrom_iff_path]
        cases hbw with | intro qf hqf => cases hqf with | intro pi hpi =>
          exact Exists.intro qf (Exists.intro pi
            (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 hpi.2.2.2.1))))
      . intro ha w hw
        have hlang := ha w hw
        rw [langFrom_iff_path] at hlang
        rw [boundedLangFrom_iff_path]
        cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
          have hlen : pi.length <= Fintype.card Q := by rw [<- pathWord_length, hpi.2.2.1]; exact hw
          have hbd := validPath_effect_bounds hpi.1
          have hmul : pi.length * maxAbsEffect A <= Fintype.card Q * maxAbsEffect A :=
            Nat.mul_le_mul_right _ hlen
          have hmaxLe : (c0 : Int) + maxPrefixEffect pi <= (docnBoundedCeiling A c0 : Int) := by
            simp only [docnBoundedCeiling]; have := hbd.2.1; omega
          exact Exists.intro qf (Exists.intro pi
            (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 (And.intro hpi.2.2.2 hmaxLe)))))
    rw [hshortBIff, hshortIff]
    tauto

/-! ## Section 4: Singleton-Alphabet DOCN Lasso Structure (Lemma 27 and Theorem 28) -/

-- The unique valid length-`n` run from `p` in a unary complete DOCN.
private noncomputable def unaryDetPath {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} (hdet : IsDeterministicOCN A) (p : Q) (n : Nat) :
    List (OCNEdge Unit Q) :=
  Classical.choose (Classical.choose_spec (det_exists_unique_path hdet p (unaryWord n)))

-- The endpoint state reached after `n` steps from `p` in a unary complete DOCN.
private noncomputable def unaryDetState {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} (hdet : IsDeterministicOCN A) (p : Q) (n : Nat) : Q :=
  Classical.choose (det_exists_unique_path hdet p (unaryWord n))

private theorem unaryDetPath_spec {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} (hdet : IsDeterministicOCN A) (p : Q) (n : Nat) :
    ValidPath A p (unaryDetPath hdet p n) (unaryDetState hdet p n) /\
    (unaryDetPath hdet p n).length = n := by
  have h := Classical.choose_spec (Classical.choose_spec (det_exists_unique_path hdet p (unaryWord n)))
  refine And.intro h.1 ?_
  have hw := congrArg List.length h.2
  rw [pathWord_length, unaryWord_length] at hw
  exact hw

/-- Exact uniqueness of `unaryDetPath`: any valid path of length `n` from `p` equals
`unaryDetPath hdet p n`. -/
private theorem unaryDetPath_unique {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} (hdet : IsDeterministicOCN A) {p q : Q}
    {pi : List (OCNEdge Unit Q)} (hv : ValidPath A p pi q) :
    pi = unaryDetPath hdet p pi.length /\ q = unaryDetState hdet p pi.length := by
  have hspec := unaryDetPath_spec hdet p pi.length
  apply det_validPath_unique hdet hv hspec.1
  rw [pathWord_unary, pathWord_unary, hspec.2]

/-- **Singleton-Alphabet DOCN Lasso Decomposition:**
Every unary complete DOCN from `s0` decomposes into a simple stem `stem` (`s0 -> r`) followed by a
unique simple cycle `cycle` (`r -> r`) with `stem.length + cycle.length <= |Q|` and
`1 <= cycle.length`, such that every reachable state lies on `stem ++ cycle`, every reachable simple
cycle is a rotation of `cycle` (having the exact same `pathEffect`), and every length-`n` run is
uniquely determined as a prefix of `stem` or `stem ++ repeatPath q cycle ++ cycle.take rem`. -/
theorem unary_docn_lasso_decomp {Q : Type} [Fintype Q]
    {A : CounterNet Unit Q 1} (hdet : IsDeterministicOCN A) (s0 : Q) :
    Exists fun r : Q => Exists fun stem : List (OCNEdge Unit Q) => Exists fun cyc : List (OCNEdge Unit Q) =>
      ValidPath A s0 stem r /\
      IsSimpleCycle A r cyc /\
      stem.length + cyc.length <= Fintype.card Q /\
      (forall q : Q, IsReachableFrom A s0 q <-> Membership.mem (pathVerts s0 (stem ++ cyc)) q) /\
      (forall (q : Q) (gamma : List (OCNEdge Unit Q)),
        IsReachableFrom A s0 q -> IsSimpleCycle A q gamma -> pathEffect gamma = pathEffect cyc) /\
      (forall n : Nat,
        (n < stem.length ->
          Exists fun q => ValidPath A s0 (stem.take n) q /\ (stem.take n).length = n) /\
        (stem.length <= n ->
          let q := (n - stem.length) / cyc.length
          let rem := (n - stem.length) % cyc.length
          Exists fun dst =>
            ValidPath A s0 (stem ++ repeatPath q cyc ++ cyc.take rem) dst /\
            (stem ++ repeatPath q cyc ++ cyc.take rem).length = n)) := by
  let nQ := Fintype.card Q
  have hspecQ := unaryDetPath_spec hdet s0 nQ
  cases exists_simple_cycle_of_len_ge hspecQ.1 (by omega) with | intro r hr =>
    cases hr with | intro stem hstem => cases hstem with | intro cyc hcyc =>
      cases hcyc with | intro suf hsuf =>
        have hlenSum : stem.length + cyc.length <= nQ := by
          have h1 : (unaryDetPath hdet s0 nQ).length = stem.length + cyc.length + suf.length := by
            rw [hsuf.1, List.length_append, List.length_append]
          omega
        have hvStem : ValidPath A s0 stem r := hsuf.2.1
        have hsimpCyc : IsSimpleCycle A r cyc := hsuf.2.2.1
        have hcycPos : 0 < cyc.length := hsimpCyc.2.1
        -- Every length-`n` run has exact lasso form
        have hrunForm : forall n : Nat,
            (n < stem.length ->
              Exists fun q => ValidPath A s0 (stem.take n) q /\ (stem.take n).length = n) /\
            (stem.length <= n ->
              let q := (n - stem.length) / cyc.length
              let rem := (n - stem.length) % cyc.length
              Exists fun dst =>
                ValidPath A s0 (stem ++ repeatPath q cyc ++ cyc.take rem) dst /\
                (stem ++ repeatPath q cyc ++ cyc.take rem).length = n) := by
          intro n
          refine And.intro ?_ ?_
          . intro hlt
            cases validPath_append_iff.mp (by rw [List.take_append_drop n stem]; exact hvStem) with
            | intro q hq =>
              exact Exists.intro q (And.intro hq.1 (by rw [List.length_take]; omega))
          . intro hge
            let q := (n - stem.length) / cyc.length
            let rem := (n - stem.length) % cyc.length
            have hremLt : rem < cyc.length := Nat.mod_lt _ hcycPos
            cases validPath_append_iff.mp (by rw [List.take_append_drop rem cyc]; exact hsimpCyc.1) with
            | intro dst hdst =>
              refine Exists.intro dst (And.intro
                (validPath_append (validPath_append hvStem (validPath_repeatPath hsimpCyc.1 q)) hdst.1) ?_)
              simp only [List.length_append, repeatPath_length, List.length_take]
              have hdiv : cyc.length * q + rem = n - stem.length := Nat.div_add_mod (n - stem.length) cyc.length
              rw [Nat.mul_comm] at hdiv
              dsimp only [q, rem] at hdiv hremLt
              omega
        -- Helper: every `ValidPath A s0 pi dst` hits only vertices in `pathVerts s0 (stem ++ cyc)`.
        have hmemTake : forall {a b : Q} {xs : List (OCNEdge Unit Q)} (k : Nat),
            ValidPath A a xs b ->
            forall v, Membership.mem (pathVerts a (xs.take k)) v -> Membership.mem (pathVerts a xs) v := by
          intro a b xs k hv v hvmem
          cases validPath_append_iff.mp (by rw [List.take_append_drop k xs]; exact hv) with
          | intro mid hmid =>
            rw [<- List.take_append_drop k xs]
            have h1 : forall {u w : Q} {p1 p2 : List (OCNEdge Unit Q)},
                ValidPath A u p1 w -> Membership.mem (pathVerts u p1) v ->
                Membership.mem (pathVerts u (p1 ++ p2)) v := by
              intro u w p1 p2 hp1
              induction hp1 with
              | nil u0 =>
                intro hm; simp only [pathVerts, List.mem_singleton] at hm; subst hm
                cases p2 <;> simp [pathVerts]
              | @cons u0 r0 w0 e rest _ hd _ _ ihr =>
                subst hd
                intro hm
                simp only [pathVerts, List.mem_cons] at hm
                simp only [List.cons_append, pathVerts, List.mem_cons]
                cases hm with
                | inl heq => exact Or.inl heq
                | inr htail => exact Or.inr (ihr htail)
            exact h1 hmid.1 hvmem
        have hreachIff : forall q : Q, IsReachableFrom A s0 q <->
            Membership.mem (pathVerts s0 (stem ++ cyc)) q := by
          intro q
          constructor
          . intro hreach
            cases hreach with | intro pi hpi =>
              have hlast : forall {a b : Q} {xs : List (OCNEdge Unit Q)},
                  ValidPath A a xs b -> Membership.mem (pathVerts a xs) b := by
                intro a b xs hxs
                induction hxs with
                | nil _ => simp [pathVerts]
                | @cons _ _ _ _ _ _ hd _ _ ihl => subst hd; simp only [pathVerts, List.mem_cons]; exact Or.inr ihl
              by_cases hlt : pi.length < stem.length
              . cases (hrunForm pi.length).1 hlt with | intro d hd =>
                  have hEq := det_validPath_unique hdet hpi hd.1 (by rw [pathWord_unary, pathWord_unary, hd.2])
                  rw [hEq.2]
                  have hmemS : Membership.mem (pathVerts s0 stem) d :=
                    hmemTake pi.length hvStem d (hlast hd.1)
                  have hlift : forall {u w : Q} {p1 p2 : List (OCNEdge Unit Q)},
                      ValidPath A u p1 w -> Membership.mem (pathVerts u p1) d ->
                      Membership.mem (pathVerts u (p1 ++ p2)) d := by
                    intro u w p1 p2 hp1
                    induction hp1 with
                    | nil u0 =>
                      intro hm
                      simp only [pathVerts, List.mem_singleton] at hm
                      subst hm; cases p2 <;> simp [pathVerts]
                    | @cons _ _ _ _ _ _ hd1 _ _ ihr =>
                      subst hd1; intro hm
                      simp only [pathVerts, List.mem_cons] at hm; simp only [List.cons_append, pathVerts, List.mem_cons]
                      cases hm with | inl he => exact Or.inl he | inr ht => exact Or.inr (ihr ht)
                  exact hlift hvStem hmemS
              . cases (hrunForm pi.length).2 (by omega) with | intro dst hdst =>
                  have hEq := det_validPath_unique hdet hpi hdst.1 (by rw [pathWord_unary, pathWord_unary, hdst.2])
                  rw [hEq.2]
                  let rem := (pi.length - stem.length) % cyc.length
                  cases validPath_append_iff.mp hdst.1 with | intro m hm =>
                    have hmEq : m = r := by
                      cases validPath_append_iff.mp hm.1 with | intro m1 hm1 =>
                        have h1 : m1 = r := (det_validPath_unique hdet hm1.1 hvStem rfl).2
                        rw [h1] at hm1
                        exact (det_validPath_unique hdet hm1.2 (validPath_repeatPath hsimpCyc.1 _) rfl).2
                    rw [hmEq] at hm
                    have hmemC : Membership.mem (pathVerts r cyc) dst :=
                      hmemTake rem hsimpCyc.1 dst (hlast hm.2)
                    rw [pathVerts_append hvStem, List.mem_append]
                    exact Or.inr hmemC
          . intro hmem
            cases validPath_split_of_mem_pathVerts (validPath_append hvStem hsimpCyc.1) hmem with
            | intro p1 hp1 => cases hp1 with | intro _ hp2 => exact Exists.intro p1 hp2.2.1
        -- Every reachable simple cycle has the same effect as `cyc` (it is a rotation of `cyc`)
        have hcycUnique : forall (q : Q) (gamma : List (OCNEdge Unit Q)),
            IsReachableFrom A s0 q -> IsSimpleCycle A q gamma -> pathEffect gamma = pathEffect cyc := by
          intro q gamma hreach hsimpG
          cases hreach with | intro pre hpre =>
            -- Run `pre ++ repeatPath (stem.length + 1) gamma` lands inside the cycle `cyc`,
            -- so `gamma` is a period of the unary deterministic orbit from `q`.
            have hgamPos : 0 < gamma.length := hsimpG.2.1
            have hlongGe : stem.length <= (pre ++ repeatPath (stem.length + 1) gamma).length := by
              simp only [List.length_append, repeatPath_length]
              have h1 : stem.length + 1 <= (stem.length + 1) * gamma.length :=
                Nat.le_mul_of_pos_right _ hgamPos
              omega
            let n0 := (pre ++ repeatPath (stem.length + 1) gamma).length
            have hv0 : ValidPath A s0 (pre ++ repeatPath (stem.length + 1) gamma) q :=
              validPath_append hpre (validPath_repeatPath hsimpG.1 (stem.length + 1))
            cases (hrunForm n0).2 hlongGe with | intro dst0 hdst0 =>
              have hEq0 := det_validPath_unique hdet hv0 hdst0.1
                (by rw [pathWord_unary, pathWord_unary, hdst0.2])
              let q0 := (n0 - stem.length) / cyc.length
              let rem0 := (n0 - stem.length) % cyc.length
              have hremLt : rem0 < cyc.length := Nat.mod_lt _ hcycPos
              have hvCycSplit := validPath_append_iff.mp (by rw [List.take_append_drop rem0 cyc]; exact hsimpCyc.1)
              cases hvCycSplit with | intro rmid hrmid =>
                have hrEq : rmid = q := by
                  have h1 : ValidPath A s0 (stem ++ repeatPath q0 cyc ++ cyc.take rem0) rmid :=
                    validPath_append (validPath_append hvStem (validPath_repeatPath hsimpCyc.1 q0)) hrmid.1
                  have h2 := (det_validPath_unique hdet h1 hdst0.1 rfl).2
                  rw [h2, <- hEq0.2]
                subst hrEq
                let rotCyc := cyc.drop rem0 ++ cyc.take rem0
                have hvRot : ValidPath A rmid rotCyc rmid := validPath_append hrmid.2 hrmid.1
                have hrotLen : rotCyc.length = cyc.length := by
                  simp only [rotCyc, List.length_append, List.length_drop, List.length_take]; omega
                have hrotEff : pathEffect rotCyc = pathEffect cyc := by
                  have h1 : pathEffect cyc = pathEffect (cyc.take rem0) + pathEffect (cyc.drop rem0) := by
                    rw [<- pathEffect_append, List.take_append_drop]
                  simp only [rotCyc, pathEffect_append]; omega
                -- Show `gamma.length = cyc.length` by nodup on `gamma` and `rotCyc`!
                have hlenEq : gamma.length = cyc.length := by
                  have hle1 : cyc.length <= gamma.length := by
                    apply Classical.byContradiction
                    intro hgt
                    have hlt : gamma.length < cyc.length := by omega
                    have hrotSimple : IsSimpleCycle A rmid rotCyc :=
                      isSimpleCycle_rotate (by rw [List.take_append_drop]; exact hsimpCyc) hrmid.1 hrmid.2
                    have h1 : rotCyc = rotCyc.take gamma.length ++ rotCyc.drop gamma.length :=
                      (List.take_append_drop _ _).symm
                    cases validPath_append_iff.mp (by rw [<- h1]; exact hvRot) with | intro mid hmid =>
                      have htkLen : (rotCyc.take gamma.length).length = gamma.length := by
                        rw [List.length_take, hrotLen]; omega
                      have hEqT := det_validPath_unique hdet hsimpG.1 hmid.1
                        (by rw [pathWord_unary, pathWord_unary, htkLen])
                      have hnd := hrotSimple.2.2
                      have hdl : (pathVerts rmid rotCyc).dropLast =
                          (pathVerts rmid (rotCyc.take gamma.length)).dropLast ++
                          (pathVerts mid (rotCyc.drop gamma.length)).dropLast := by
                        conv => lhs; rw [h1, pathVerts_append hmid.1]
                        have hne : Not (pathVerts mid (rotCyc.drop gamma.length) = []) := by
                          cases rotCyc.drop gamma.length <;> simp [pathVerts]
                        exact List.dropLast_append_of_ne_nil hne
                      rw [hdl, List.nodup_append] at hnd
                      have hmemL : Membership.mem (pathVerts rmid (rotCyc.take gamma.length)).dropLast rmid := by
                        cases ht : rotCyc.take gamma.length with
                        | nil => rw [ht] at htkLen; simp at htkLen; omega
                        | cons e rs =>
                          simp only [pathVerts]
                          have hne : Not (pathVerts e.dst rs = []) := by cases rs <;> simp [pathVerts]
                          rw [List.dropLast_cons_of_ne_nil hne]
                          exact List.mem_cons_self
                      have hmemR : Membership.mem (pathVerts mid (rotCyc.drop gamma.length)).dropLast rmid := by
                        rw [<- hEqT.2]
                        cases hd : rotCyc.drop gamma.length with
                        | nil =>
                          have hdl0 := congrArg List.length hd
                          simp only [List.length_drop, hrotLen, List.length_nil] at hdl0
                          omega
                        | cons e rs =>
                          simp only [pathVerts]
                          have hne : Not (pathVerts e.dst rs = []) := by cases rs <;> simp [pathVerts]
                          rw [List.dropLast_cons_of_ne_nil hne]
                          exact List.mem_cons_self
                      exact hnd.2.2 rmid hmemL rmid hmemR rfl
                  have hle2 : gamma.length <= cyc.length := by
                    apply Classical.byContradiction
                    intro hgt
                    have hlt : cyc.length < gamma.length := by omega
                    have h1 : gamma = gamma.take cyc.length ++ gamma.drop cyc.length :=
                      (List.take_append_drop _ _).symm
                    cases validPath_append_iff.mp (by rw [<- h1]; exact hsimpG.1) with | intro mid hmid =>
                      have htkLen : (gamma.take cyc.length).length = rotCyc.length := by
                        rw [List.length_take, hrotLen]; omega
                      have hEqT := det_validPath_unique hdet hvRot hmid.1
                        (by rw [pathWord_unary, pathWord_unary, htkLen])
                      have hnd := hsimpG.2.2
                      have hdl : (pathVerts rmid gamma).dropLast =
                          (pathVerts rmid (gamma.take cyc.length)).dropLast ++
                          (pathVerts mid (gamma.drop cyc.length)).dropLast := by
                        conv => lhs; rw [h1, pathVerts_append hmid.1]
                        have hne : Not (pathVerts mid (gamma.drop cyc.length) = []) := by
                          cases gamma.drop cyc.length <;> simp [pathVerts]
                        exact List.dropLast_append_of_ne_nil hne
                      rw [hdl, List.nodup_append] at hnd
                      have hmemL : Membership.mem (pathVerts rmid (gamma.take cyc.length)).dropLast rmid := by
                        cases ht : gamma.take cyc.length with
                        | nil => rw [ht] at htkLen; simp [hrotLen] at htkLen; omega
                        | cons e rs =>
                          simp only [pathVerts]
                          have hne : Not (pathVerts e.dst rs = []) := by cases rs <;> simp [pathVerts]
                          rw [List.dropLast_cons_of_ne_nil hne]
                          exact List.mem_cons_self
                      have hmemR : Membership.mem (pathVerts mid (gamma.drop cyc.length)).dropLast rmid := by
                        rw [<- hEqT.2]
                        cases hd : gamma.drop cyc.length with
                        | nil =>
                          have hdl0 := congrArg List.length hd
                          simp only [List.length_drop, List.length_nil] at hdl0
                          omega
                        | cons e rs =>
                          simp only [pathVerts]
                          have hne : Not (pathVerts e.dst rs = []) := by cases rs <;> simp [pathVerts]
                          rw [List.dropLast_cons_of_ne_nil hne]
                          exact List.mem_cons_self
                      exact hnd.2.2 rmid hmemL rmid hmemR rfl
                  omega
                have hgamEqRot : gamma = rotCyc :=
                  (det_validPath_unique hdet hsimpG.1 hvRot
                    (by rw [pathWord_unary, pathWord_unary, hrotLen, hlenEq])).1
                rw [hgamEqRot, hrotEff]
        exact Exists.intro r (Exists.intro stem (Exists.intro cyc
          (And.intro hvStem (And.intro hsimpCyc (And.intro hlenSum
            (And.intro hreachIff (And.intro hcycUnique hrunForm)))))))

/-- **Lemma 27 (Singleton-Alphabet DOCN Lasso Conditions, Almagor-Boker-Hofman-Totzke 2020):**
Given the lasso decomposition `stem ++ cyc` (`stem.length + cyc.length <= |Q|`) of a unary complete
DOCN `A` from `s0`:
1. `CondAutUniversal A s0` holds iff every vertex in `pathVerts s0 (stem ++ cyc)` is final.
2. `CondNNSimpleCycles A s0` holds iff `0 <= pathEffect cyc` (a single integer sum).
3. `CondAllCyclesZero A s0` holds iff `pathEffect cyc = 0`.
4. `CondNNSimpleCycles A s0 /\ CondAllShortAccepting A s0 c0` holds iff every lasso vertex is final,
   `0 <= pathEffect cyc`, and `ExecutableFrom c0 (stem ++ cyc)`. -/
theorem lem27_unary_docn_lasso_conditions {Q : Type} [Fintype Q]
    {A : CounterNet Unit Q 1} (hdet : IsDeterministicOCN A) {s0 r : Q}
    {stem cyc : List (OCNEdge Unit Q)}
    (hvStem : ValidPath A s0 stem r)
    (hsimpCyc : IsSimpleCycle A r cyc)
    (hreachIff : forall q : Q, IsReachableFrom A s0 q <-> Membership.mem (pathVerts s0 (stem ++ cyc)) q)
    (hcycUnique : forall (q : Q) (gamma : List (OCNEdge Unit Q)),
      IsReachableFrom A s0 q -> IsSimpleCycle A q gamma -> pathEffect gamma = pathEffect cyc)
    (c0 : Nat) :
    (CondAutUniversal A s0 <->
      forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
    (CondNNSimpleCycles A s0 <-> 0 <= pathEffect cyc) /\
    (CondAllCyclesZero A s0 <-> pathEffect cyc = 0) /\
    ((CondNNSimpleCycles A s0 /\ CondAllShortAccepting A s0 c0) <->
      (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
      0 <= pathEffect cyc /\
      ExecutableFrom c0 (stem ++ cyc)) := by
  have hAut : CondAutUniversal A s0 <->
      forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q := by
    constructor
    . intro haut q hq
      cases (hreachIff q).mpr hq with | intro pi hpi =>
        cases haut (pathWord pi) with | intro qf hqf => cases hqf with | intro pi' hpi' =>
          have hEq := det_validPath_unique hdet hpi hpi'.1 hpi'.2.2.symm
          rw [hEq.2]; exact hpi'.2.1
    . intro hall w
      cases det_exists_unique_path hdet s0 w with | intro qf hqf => cases hqf with | intro pi hpi =>
        have hfin := hall qf ((hreachIff qf).mp (Exists.intro pi hpi.1))
        exact Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hfin hpi.2)))
  have hNN : CondNNSimpleCycles A s0 <-> 0 <= pathEffect cyc := by
    constructor
    . intro hnn; exact hnn r cyc (Exists.intro stem hvStem) hsimpCyc
    . intro hge q gamma hr hs; rw [hcycUnique q gamma hr hs]; exact hge
  have hZero : CondAllCyclesZero A s0 <-> pathEffect cyc = 0 := by
    constructor
    . intro hz; exact hz r cyc (Exists.intro stem hvStem) hsimpCyc
    . intro h0 q gamma hr hs; rw [hcycUnique q gamma hr hs]; exact h0
  have hComb : (CondNNSimpleCycles A s0 /\ CondAllShortAccepting A s0 c0) <->
      (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
      0 <= pathEffect cyc /\
      ExecutableFrom c0 (stem ++ cyc) := by
    rw [<- lem25_docn_universality_char hdet s0 c0]
    constructor
    . intro huniv
      have hboth := (lem25_docn_universality_char hdet s0 c0).mp huniv
      have hnn0 := hNN.mp hboth.1
      have haut0 : CondAutUniversal A s0 := by
        intro w
        have hlang := huniv w
        rw [langFrom_iff_path] at hlang
        cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
          exact Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.1 hpi.2.2.1)))
      have hexLasso : ExecutableFrom c0 (stem ++ cyc) := by
        have hlang := huniv (pathWord (stem ++ cyc))
        rw [langFrom_iff_path] at hlang
        cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
          have hEq := det_validPath_unique hdet (validPath_append hvStem hsimpCyc.1) hpi.1 hpi.2.2.1.symm
          rw [hEq.1]; exact hpi.2.2.2
      exact And.intro (hAut.mp haut0) (And.intro hnn0 hexLasso)
    . intro h
      have hcycPos : 0 < cyc.length := hsimpCyc.2.1
      intro w
      have hwEq : w = unaryWord w.length := by
        induction w with
        | nil => rfl
        | cons u rest ih =>
          cases u; simp only [List.length_cons, unaryWord, List.replicate_succ]
          exact congrArg (List.cons ()) ih
      rw [hwEq, langFrom_iff_path]
      by_cases hlt : w.length < stem.length
      . cases validPath_append_iff.mp (by rw [List.take_append_drop w.length stem]; exact hvStem) with
        | intro q hq =>
          have hlenTake : (stem.take w.length).length = w.length := by rw [List.length_take]; omega
          have hfin : Membership.mem A.final q := h.1 q ((hreachIff q).mp (Exists.intro (stem.take w.length) hq.1))
          have hex : ExecutableFrom c0 (stem.take w.length) := by
            have h1 : stem ++ cyc = stem.take w.length ++ (stem.drop w.length ++ cyc) := by
              rw [<- List.append_assoc, List.take_append_drop]
            have hexL := h.2.2
            rw [h1, executableFrom_append] at hexL
            exact hexL.1
          exact Exists.intro q (Exists.intro (stem.take w.length)
            (And.intro hq.1 (And.intro hfin (And.intro (by rw [pathWord_unary, hlenTake]) hex))))
      . let q := (w.length - stem.length) / cyc.length
        let rem := (w.length - stem.length) % cyc.length
        have hremLt : rem < cyc.length := Nat.mod_lt _ hcycPos
        cases validPath_append_iff.mp (by rw [List.take_append_drop rem cyc]; exact hsimpCyc.1) with
        | intro dst hdst =>
          let pi := stem ++ repeatPath q cyc ++ cyc.take rem
          have hvPi : ValidPath A s0 pi dst :=
            validPath_append (validPath_append hvStem (validPath_repeatPath hsimpCyc.1 q)) hdst.1
          have hlenPi : pi.length = w.length := by
            simp only [pi, List.length_append, repeatPath_length, List.length_take]
            have hdiv : cyc.length * q + rem = w.length - stem.length :=
              Nat.div_add_mod (w.length - stem.length) cyc.length
            rw [Nat.mul_comm] at hdiv; omega
          have hfin : Membership.mem A.final dst := h.1 dst ((hreachIff dst).mp (Exists.intro pi hvPi))
          have hexPi : ExecutableFrom c0 pi := by
            have hexL := h.2.2
            simp only [ExecutableFrom, minPrefixEffect_append] at hexL
            have hrepMin : minPrefixEffect cyc <= minPrefixEffect (repeatPath q cyc) := by
              cases q with
              | zero => exact minPrefixEffect_nonpos cyc
              | succ q' =>
                rw [repeatPath_minPrefixEffect_nonneg h.2.1 (q' + 1) (Nat.succ_pos _)]
            have hrepEff : 0 <= pathEffect (repeatPath q cyc) := by
              rw [repeatPath_effect]
              exact Int.mul_nonneg (Int.natCast_nonneg q) h.2.1
            have hremMin : minPrefixEffect cyc <= minPrefixEffect (cyc.take rem) := by
              have h1 : cyc = cyc.take rem ++ cyc.drop rem := (List.take_append_drop rem cyc).symm
              conv => lhs; rw [h1, minPrefixEffect_append]
              exact Int.min_le_left _ _
            simp only [ExecutableFrom, pi, minPrefixEffect_append, pathEffect_append]
            omega
          exact Exists.intro dst (Exists.intro pi
            (And.intro hvPi (And.intro hfin (And.intro (by rw [pathWord_unary, hlenPi]) hexPi))))
  exact And.intro hAut (And.intro hNN (And.intro hZero hComb))

/-- **Theorem 28 (Singleton-Alphabet DOCN Three-Problem Lasso Characterization, Almagor-Boker-Hofman-Totzke 2020):**
For any singleton-alphabet complete DOCN `A` from `s0`, there exists a lasso `stem ++ cyc` of total
length `<= |Q|` (so all prefix sums and cycle sums can be evaluated via `balancedSum` in `O(log |Q|)`
parallel rounds, placing all three problems in `L` for unary encoding and `NC^2` for binary encoding)
such that:
1. `IsUniversalFrom A s0 c0` iff all lasso vertices are final, `0 <= pathEffect cyc`, and
   `ExecutableFrom c0 (stem ++ cyc)`.
2. `IsInitialValUniversal A s0` iff all lasso vertices are final and `0 <= pathEffect cyc`.
3. `IsBoundedUniversal A s0 c0` iff all lasso vertices are final, `pathEffect cyc = 0`, and
   `ExecutableFrom c0 (stem ++ cyc)`. -/
theorem thm28_unary_docn_char {Q : Type} [Fintype Q]
    {A : CounterNet Unit Q 1} (hdet : IsDeterministicOCN A) (s0 : Q) (c0 : Nat) :
    Exists fun r : Q => Exists fun stem : List (OCNEdge Unit Q) => Exists fun cyc : List (OCNEdge Unit Q) =>
      ValidPath A s0 stem r /\
      IsSimpleCycle A r cyc /\
      stem.length + cyc.length <= Fintype.card Q /\
      (IsUniversalFrom A s0 c0 <->
        (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
        0 <= pathEffect cyc /\
        ExecutableFrom c0 (stem ++ cyc)) /\
      (IsInitialValUniversal A s0 <->
        (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
        0 <= pathEffect cyc) /\
      (IsBoundedUniversal A s0 c0 <->
        (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
        pathEffect cyc = 0 /\
        ExecutableFrom c0 (stem ++ cyc)) := by
  cases unary_docn_lasso_decomp hdet s0 with | intro r hr =>
    cases hr with | intro stem hstem => cases hstem with | intro cyc hcyc =>
      have hconds := lem27_unary_docn_lasso_conditions hdet hcyc.1 hcyc.2.1
        hcyc.2.2.2.1 hcyc.2.2.2.2.1 c0
      have hU : IsUniversalFrom A s0 c0 <->
          (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
          0 <= pathEffect cyc /\ ExecutableFrom c0 (stem ++ cyc) := by
        rw [lem25_docn_universality_char hdet s0 c0]; exact hconds.2.2.2
      have hIV : IsInitialValUniversal A s0 <->
          (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
          0 <= pathEffect cyc := by
        rw [lem25_docn_init_univ_char hdet s0, hconds.1, hconds.2.1]
        tauto
      have hBU : IsBoundedUniversal A s0 c0 <->
          (forall q, Membership.mem (pathVerts s0 (stem ++ cyc)) q -> Membership.mem A.final q) /\
          pathEffect cyc = 0 /\ ExecutableFrom c0 (stem ++ cyc) := by
        rw [lem25_docn_bounded_univ_char hdet s0 c0, hconds.2.2.1]
        constructor
        . intro h
          have hnn : CondNNSimpleCycles A s0 := hconds.2.1.mpr (by omega)
          have hshort : CondAllShortAccepting A s0 c0 := by
            intro w hw
            have hbw := h.2 w hw
            rw [boundedLangFrom_iff_path] at hbw; rw [langFrom_iff_path]
            cases hbw with | intro qf hqf => cases hqf with | intro pi hpi =>
              exact Exists.intro qf (Exists.intro pi
                (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 hpi.2.2.2.1))))
          have h3 := hconds.2.2.2.mp (And.intro hnn hshort)
          exact And.intro h3.1 (And.intro h.1 h3.2.2)
        . intro h
          have hU2 := hconds.2.2.2.mpr (And.intro h.1 (And.intro (by omega) h.2.2))
          refine And.intro h.2.1 (fun w hw => ?_)
          have hlang := hU2.2 w hw
          rw [langFrom_iff_path] at hlang; rw [boundedLangFrom_iff_path]
          cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
            have hlen : pi.length <= Fintype.card Q := by rw [<- pathWord_length, hpi.2.2.1]; exact hw
            have hbd := validPath_effect_bounds hpi.1
            have hmul : pi.length * maxAbsEffect A <= Fintype.card Q * maxAbsEffect A :=
              Nat.mul_le_mul_right _ hlen
            have hmaxLe : (c0 : Int) + maxPrefixEffect pi <= (docnBoundedCeiling A c0 : Int) := by
              simp only [docnBoundedCeiling]; have := hbd.2.1; omega
            exact Exists.intro qf (Exists.intro pi
              (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 (And.intro hpi.2.2.2 hmaxLe)))))
      exact Exists.intro r (Exists.intro stem (Exists.intro cyc
        (And.intro hcyc.1 (And.intro hcyc.2.1 (And.intro hcyc.2.2.1
          (And.intro hU (And.intro hIV hBU)))))))

end PNP.AlmagorBHT20DetOCNCore
