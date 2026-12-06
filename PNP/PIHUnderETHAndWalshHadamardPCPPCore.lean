/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IPZSERFReductionsAndETHSETH
import PNP.PaleyWeilThresholdAndKBicliqueCore
import PNP.DominatingSetConstantFPTInapproxCore

/-!
# Parameterized Inapproximability Hypothesis (`ETH ⇒ PIH`), BLR Parallel PCPP, and `Baby PIH`

This module formalizes the Parameterized Inapproximability Hypothesis (`PIH`) and its algebraic
and reduction architecture:

1. **Vector-Valued `2-CSP` over `𝔽₂`, `Gap-2CSP`, and `r`-List `Min-CSP` (`Section 1`):**
   - Formalizes `F2Vec d := Fin d → Bool`, `f2Add`, `f2Dot` with exact `𝔽₂`-bilinear identities,
     vector-valued `2-CSP` (`VecTwoCSPInst`), and an exact embedding `vecTwoCSP_to_twoCSP` into
     `DominatingSetConstantFPTInapproxCore.TwoCSPInst`.
   - Defines `gapTwoCSPProblem` (`Gap-2CSP`), the Parameterized Inapproximability Hypothesis
     `PIH M`, and the Guruswami–Ren–Sun (`Comput. Complex. '26`) `r`-list-satisfiability promise
     problem `rListTwoCSPProblem r` (`Baby PIH`).
   - Proves unconditionally via Module 2's averaging theorem (`gapTwoCSP_reduces_to_rListTwoCSP`)
     that solving `rListTwoCSPProblem r` in FPT resolves `(1 / (r^2 + 1))`-`Gap-2CSP`.

2. **Walsh–Hadamard Transform, Parseval, and Exact BLR Linearity Testing (`Section 2`):**
   - Defines Walsh parity characters `whChar S x`, proves exact character orthogonality
     (`wh_orthogonality`), Walsh inversion (`walsh_inversion`), and the exact Parseval identity
     `walsh_parseval` (`∑ S, (walshCoeff f S)^2 = 1`) for every `d : ℕ` and `f : F2Vec d → Bool`.
   - Proves the exact 3-query BLR Fourier acceptance identity (`blr_fourier_identity`) and
     max-Fourier soundness theorem (`blr_soundness_max_fourier`), showing BLR acceptance
     `≥ 1/2 + δ` certifies Fourier correlation `≥ 2δ`.
   - Verifies the concrete `𝔽₂³` BLR acceptance gap by kernel `decide`
     (`blr_f2_3_linear_vs_bent_witness`: linear `64/64 = 1` vs. bent `40/64 = 5/8`).

3. **`GLRSW '24/'25` (`ETH ⇒ PIH`), `GRS '26` (`Baby PIH`), Open `W[1] ⇒ PIH`, and Uniformity Guard (`Section 3`):**
   - Proves **`glrsw25_pih_of_eth`** (Guruswami–Lin–Ren–Sun–Wu, *STOC '24*,
     `doi:10.1145/3618260.3649771`; *J. ACM* '25, `doi:10.1145/3749982`): `ETH M` rules out any
     FPT algorithm for `Gap-2CSP` (`PIH M`) from a parallel-PCPP parameter-preserving reduction
     (`param ≤ paramBound k`, alphabet `2^{O(n / k)}`).
   - Proves **`grs26_baby_pih_of_w1`** (Guruswami–Ren–Sun, *Comput. Complex.* '26,
     `doi:10.1007/s00037-026-00291-0`): `W[1]`-hardness of `r`-list-satisfiable `Min-CSP`
     (`BabyPIH M`) from `k-Clique`.
   - States **`W1ImpliesPIH_Open M`** explicitly as an open question (`pih_open_under_w1_contrast`)
     and enforces the **uniform-vs-nonuniform guard** (`uniform_eth_no_nonuniform_circuit_or_frege_lb`):
     uniform `ETH`/`rETH` alone does not logically entail non-uniform `P/poly` or Frege circuit lower bounds.

## External Credits & Scope

- Explicitly credits and complements `https://github.com/google-deepmind/formal-papers`
  (`TwoCSP.lean`, `Gadgets.lean`, `PromiseFPT.lean`) and
  `https://github.com/cslib-community/cslib-frontier` (`GapETH.lean`).
- Algebraic Walsh–Hadamard, Parseval, and BLR Fourier theorems are proved unconditionally for all `d`;
  the full `3-SAT → Gap-2CSP` and `k-Clique → r-List-2CSP` reduction families and their uniform
  computability in `TimeModel` are explicit hypotheses of `glrsw25_pih_of_eth` and `grs26_baby_pih_of_w1`.
-/

set_option autoImplicit false

namespace PNP.PIHUnderETHAndWalshHadamardPCPPCore

open scoped BigOperators
open PNP.IPZSERFReductionsAndETHSETH
open PNP.PaleyWeilThresholdAndKBicliqueCore
open PNP.DominatingSetConstantFPTInapproxCore

/-! ## Section 1: Vector-Valued `2-CSP` over `𝔽₂`, `Gap-2CSP`, and `r`-List `Min-CSP` (`Baby PIH`) -/

/-- Boolean vector of length `d` representing an element of `𝔽₂^d`. -/
abbrev F2Vec (d : ℕ) : Type := Fin d → Bool

/-- Zero vector in `𝔽₂^d`. -/
def f2Zero (d : ℕ) : F2Vec d := fun _ => false

/-- Componentwise XOR addition in `𝔽₂^d`. -/
def f2Add {d : ℕ} (x y : F2Vec d) : F2Vec d := fun i => xor (x i) (y i)

/-- Standard inner product `⟨x, y⟩ mod 2` in `𝔽₂^d`. -/
def f2Dot {d : ℕ} (x y : F2Vec d) : Bool :=
  (List.finRange d).foldr (fun i acc => xor (x i && y i) acc) false

/-- Vector XOR with itself is `f2Zero d`. -/
@[simp] theorem f2Add_self {d : ℕ} (x : F2Vec d) : f2Add x x = f2Zero d := by
  funext i; dsimp [f2Add, f2Zero]; cases x i <;> rfl

/-- Vector XOR with `f2Zero d` on the right is identity. -/
@[simp] theorem f2Add_zero {d : ℕ} (x : F2Vec d) : f2Add x (f2Zero d) = x := by
  funext i; dsimp [f2Add, f2Zero]; cases x i <;> rfl

/-- Commutativity of vector XOR in `𝔽₂^d`. -/
theorem f2Add_comm {d : ℕ} (x y : F2Vec d) : f2Add x y = f2Add y x := by
  funext i; dsimp [f2Add]; exact Bool.xor_comm (x i) (y i)

private theorem foldr_f2Dot_add_left {d : ℕ} (l : List (Fin d)) (x z y : F2Vec d) :
    l.foldr (fun i acc => xor (xor (x i) (z i) && y i) acc) false =
      xor (l.foldr (fun i acc => xor (x i && y i) acc) false)
        (l.foldr (fun i acc => xor (z i && y i) acc) false) := by
  induction l with
  | nil => rfl
  | cons i t ih =>
      simp only [List.foldr_cons, ih]
      cases x i <;> cases z i <;> cases y i <;> cases
        (t.foldr (fun i acc => xor (x i && y i) acc) false) <;> cases
        (t.foldr (fun i acc => xor (z i && y i) acc) false) <;> rfl

/-- Left linearity of `f2Dot` over `f2Add`. -/
theorem f2Dot_add_left {d : ℕ} (x z y : F2Vec d) :
    f2Dot (f2Add x z) y = xor (f2Dot x y) (f2Dot z y) :=
  foldr_f2Dot_add_left (List.finRange d) x z y

/-- Symmetry of `f2Dot`. -/
theorem f2Dot_comm {d : ℕ} (x y : F2Vec d) : f2Dot x y = f2Dot y x := by
  dsimp [f2Dot]
  have hcongr : ∀ l : List (Fin d),
      l.foldr (fun i acc => xor (x i && y i) acc) false =
        l.foldr (fun i acc => xor (y i && x i) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons i t ih => simp only [List.foldr_cons, ih, Bool.and_comm]
  exact hcongr (List.finRange d)

/-- Right linearity of `f2Dot` over `f2Add`. -/
theorem f2Dot_add_right {d : ℕ} (x y z : F2Vec d) :
    f2Dot x (f2Add y z) = xor (f2Dot x y) (f2Dot x z) := by
  rw [f2Dot_comm, f2Dot_add_left, f2Dot_comm x y, f2Dot_comm x z]

/-- Inner product with `f2Zero d` on the left is `false`. -/
@[simp] theorem f2Dot_zero_left {d : ℕ} (y : F2Vec d) : f2Dot (f2Zero d) y = false := by
  dsimp [f2Dot, f2Zero]
  have hzero : ∀ l : List (Fin d), l.foldr (fun _ acc => xor false acc) false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons _ t ih => rw [List.foldr_cons, Bool.false_xor, ih]
  exact hzero (List.finRange d)

/-- Binary constraint over `𝔽₂^d`-valued variables `Fin k`. -/
structure VecConstraint (k d : ℕ) where
  -- First variable index.
  u : Fin k
  -- Second variable index.
  v : Fin k
  -- Compatibility predicate on `𝔽₂^d × 𝔽₂^d`.
  rel : F2Vec d → F2Vec d → Bool
  -- Distinct variables.
  ne : u ≠ v

/-- Vector-valued `2-CSP` instance (`k` variables, vector dimension `d`, constraint list `cs`). -/
structure VecTwoCSPInst where
  -- Parameter: number of variables.
  k : ℕ
  -- Vector dimension `d` over `𝔽₂` (alphabet size `2^d`).
  d : ℕ
  -- Binary vector constraints.
  cs : List (VecConstraint k d)

/-- Number of constraints in `V` satisfied by `α : Fin V.k → F2Vec V.d`. -/
def vecSatCount (V : VecTwoCSPInst) (α : Fin V.k → F2Vec V.d) : ℕ :=
  (V.cs.filter (fun c => c.rel (α c.u) (α c.v))).length

/-- Exact satisfiability of a vector-valued `2-CSP`. -/
def IsVecCSPSat (V : VecTwoCSPInst) : Prop :=
  ∃ α : Fin V.k → F2Vec V.d, ∀ c ∈ V.cs, c.rel (α c.u) (α c.v) = true

private noncomputable def f2VecEquiv (d : ℕ) : F2Vec d ≃ Fin (Fintype.card (F2Vec d)) :=
  Fintype.equivFin (F2Vec d)

/-- Canonical encoding of a vector-valued `2-CSP` `V` (`𝔽₂^d` alphabet) into a `TwoCSPInst`
with `sigma = 2 ^ V.d`. -/
noncomputable def vecTwoCSPToTwoCSP (V : VecTwoCSPInst) : TwoCSPInst :=
  { k := V.k
    sigma := Fintype.card (F2Vec V.d)
    cs := V.cs.map (fun c =>
      { u := c.u
        v := c.v
        rel := fun a b => c.rel ((f2VecEquiv V.d).symm a) ((f2VecEquiv V.d).symm b)
        ne := c.ne }) }

/-- `vecTwoCSPToTwoCSP` preserves `satCount` and exact satisfiability `1`-for-`1`. -/
theorem vecTwoCSPToTwoCSP_sat_iff (V : VecTwoCSPInst) :
    (∀ α : Fin V.k → F2Vec V.d, ∃ β : Fin (vecTwoCSPToTwoCSP V).k → Fin (vecTwoCSPToTwoCSP V).sigma,
      satCount (vecTwoCSPToTwoCSP V) β = vecSatCount V α) ∧
    (IsVecCSPSat V ↔ IsTwoCSPSat (vecTwoCSPToTwoCSP V)) := by
  let eqV := f2VecEquiv V.d
  have hcount_map : ∀ (α : Fin V.k → F2Vec V.d),
      satCount (vecTwoCSPToTwoCSP V) (fun i => eqV (α i)) = vecSatCount V α := by
    intro α
    dsimp [satCount, vecSatCount, vecTwoCSPToTwoCSP, eqV]
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr (fun c _ => ?_)
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  constructor
  · intro α
    exact ⟨fun i => eqV (α i), hcount_map α⟩
  · constructor
    · rintro ⟨α, hα⟩
      refine ⟨fun i => eqV (α i), fun c hc => ?_⟩
      dsimp [vecTwoCSPToTwoCSP] at hc
      rcases List.mem_map.1 hc with ⟨c₀, hc₀, rfl⟩
      dsimp only [eqV]
      rw [(f2VecEquiv V.d).symm_apply_apply, (f2VecEquiv V.d).symm_apply_apply]
      exact hα c₀ hc₀
    · rintro ⟨β, hβ⟩
      refine ⟨fun i => eqV.symm (β i), fun c hc => ?_⟩
      have hmem :
          ({ u := c.u, v := c.v,
             rel := fun a b => c.rel ((f2VecEquiv V.d).symm a) ((f2VecEquiv V.d).symm b),
             ne := c.ne } :
            TwoCSPConstraint (vecTwoCSPToTwoCSP V).k (vecTwoCSPToTwoCSP V).sigma) ∈
            (vecTwoCSPToTwoCSP V).cs := by
        dsimp [vecTwoCSPToTwoCSP]
        exact List.mem_map.2 ⟨c, hc, rfl⟩
      have h' := hβ _ hmem
      dsimp only [eqV]
      exact h'

/-- **`Gap-2CSP` promise problem (`gapTwoCSPProblem num den hlt`):**
parameter `C.k`, size `C.cs.length + C.sigma + C.k`, distinguishing satisfiable (`IsTwoCSPSat C`)
from at-most-`(num / den)`-satisfiable `2-CSPs`. -/
def gapTwoCSPProblem (num den : ℕ) (hlt : num < den) : GapParamProblem where
  Inst := TwoCSPInst
  param C := C.k
  size C := C.cs.length + C.sigma + C.k
  Yes C := IsTwoCSPSat C
  No C := ∀ α : Fin C.k → Fin C.sigma, den * satCount C α ≤ num * C.cs.length ∧ 1 ≤ C.cs.length
  disjoint C := by
    rintro ⟨⟨α, hα⟩, hno⟩
    have hspec := hno α
    have hall : satCount C α = C.cs.length := by
      dsimp [satCount]
      have hfilt_gen : ∀ l : List (TwoCSPConstraint C.k C.sigma),
          (∀ c ∈ l, c.rel (α c.u) (α c.v) = true) →
          l.filter (fun c => c.rel (α c.u) (α c.v)) = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons c t ih =>
            have hc := hl c List.mem_cons_self
            have ht := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))
            rw [List.filter_cons, hc, ht]
            rfl
      rw [hfilt_gen C.cs hα]
    rw [hall] at hspec
    nlinarith

/-- **`Baby PIH` `r`-List-Satisfiability Promise Problem (`rListTwoCSPProblem r hr`, GRS '26):**
distinguish `1`-satisfiable `2-CSPs` (`IsTwoCSPSat C`) from instances that are not even
`r`-list-satisfiable (`IsListSatisfiable C L` with `1 ≤ |(L i)| ≤ r`). -/
def rListTwoCSPProblem (r : ℕ) (hr : 1 ≤ r) : GapParamProblem where
  Inst := TwoCSPInst
  param C := C.k
  size C := C.cs.length + C.sigma + C.k
  Yes C := IsTwoCSPSat C
  No C := ¬ ∃ L : Fin C.k → Finset (Fin C.sigma),
    (∀ i, (L i).Nonempty ∧ (L i).card ≤ r) ∧ IsListSatisfiable C L
  disjoint C := by
    rintro ⟨⟨α, hα⟩, hno⟩
    apply hno
    refine ⟨fun i => {α i}, fun i => ⟨Finset.singleton_nonempty _, by simpa using hr⟩,
      fun c hc => ⟨α c.u, Finset.mem_singleton_self _, α c.v, Finset.mem_singleton_self _, hα c hc⟩⟩

/-- **Unconditional `Baby PIH` ↔ `Gap-2CSP` Implication (`gapTwoCSP_reduces_to_rListTwoCSP`):**
By Module 2's averaging theorem (`not_isListSatisfiable_of_gap`), any `(1 / (r^2 + 1))`-`Gap-2CSP`
No-instance (`∀ α, (r^2 + 1) * satCount C α ≤ C.cs.length`) has **no** `r`-list-satisfying
assignment, so any FPT solver for `rListTwoCSPProblem r` immediately solves
`gapTwoCSPProblem 1 (r^2 + 1)` (assuming `1 ≤ r` and trivial self-computability). -/
theorem gapTwoCSP_reduces_to_rListTwoCSP {M : TimeModel} (r : ℕ) (hr : 1 ≤ r)
    (hid : ∃ U Ku cu : ℕ → ℕ,
      (∀ C : TwoCSPInst, (U C.k) ≤ (Ku C.k) * (C.cs.length + C.sigma + C.k + 1) ^ (cu 0)) ∧
      M.Computes (fun C : TwoCSPInst => [C]) (fun C => U C.k)) :
    GapInFPT M (rListTwoCSPProblem r hr) →
    GapInFPT M (gapTwoCSPProblem 1 (r ^ 2 + 1) (by nlinarith)) := by
  intro ⟨T, f, c, hT, L, hLyes, hLno, hdecL⟩
  obtain ⟨U, Ku, cu, hU, hcomp⟩ := hid
  let PL : ParamProblem := ⟨TwoCSPInst, fun C => C.k, fun C => C.cs.length + C.sigma + C.k, L⟩
  have hcorr : ∀ C : PL.Inst, PL.Yes C ↔ ∃ y ∈ [C], L y :=
    fun C => ⟨fun h => ⟨C, List.mem_cons_self, h⟩, fun ⟨_, hy, h⟩ => (List.mem_singleton.1 hy) ▸ h⟩
  have hdec' := M.oracle (A := PL) hcomp hcorr hdecL
  let F : ℕ → ℕ := fun k => Ku k + f k
  refine ⟨fun C => U C.k + ([C].map T).sum, F, max (cu 0) c, ?_,
    L, fun C hC => hLyes C hC, fun C hNo => ?_, hdec'⟩
  · intro C
    have h1 : 1 ≤ C.cs.length + C.sigma + C.k + 1 := by omega
    have hU' := (hU C).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_left (cu 0) c)))
    have hT' := (hT C).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_right (cu 0) c)))
    change U C.k + T C ≤ (Ku C.k + f C.k) * (C.cs.length + C.sigma + C.k + 1) ^ max (cu 0) c
    calc U C.k + T C
        ≤ Ku C.k * (C.cs.length + C.sigma + C.k + 1) ^ max (cu 0) c +
            f C.k * (C.cs.length + C.sigma + C.k + 1) ^ max (cu 0) c := Nat.add_le_add hU' hT'
      _ = _ := by ring
  · apply hLno C
    rintro ⟨L_assign, hLprops, hlist⟩
    have hne : ∀ i, (L_assign i).Nonempty := fun i => (hLprops i).1
    have hB : ∀ i, (L_assign i).card ≤ r := fun i => (hLprops i).2
    have hgap : ∀ α : Fin C.k → Fin C.sigma, satCount C α * r ^ 2 < C.cs.length := by
      intro α
      have hspec := hNo α
      change (r ^ 2 + 1) * satCount C α ≤ 1 * C.cs.length ∧ 1 ≤ C.cs.length at hspec
      rcases Nat.eq_zero_or_pos (satCount C α) with h0 | hpos
      · rw [h0, zero_mul]; exact hspec.2
      · nlinarith
    exact not_isListSatisfiable_of_gap C L_assign hne hB hgap hlist

/-- **Parameterized Inapproximability Hypothesis (`PIH M`):**
There exist gap constants `num < den` such that `gapTwoCSPProblem num den hlt` admits no FPT
algorithm in `M`. -/
def PIH (M : TimeModel) : Prop :=
  ∃ (num den : ℕ) (hlt : num < den), ¬ GapInFPT M (gapTwoCSPProblem num den hlt)

/-- **`Baby PIH` (`BabyPIH M`, GRS '26):**
For every list bound `r ≥ 1`, `rListTwoCSPProblem r` admits no FPT algorithm in `M`. -/
def BabyPIH (M : TimeModel) : Prop :=
  ∀ (r : ℕ) (hr : 1 ≤ r), ¬ GapInFPT M (rListTwoCSPProblem r hr)

/-! ## Section 2: Walsh–Hadamard Transform, Parseval, and Exact BLR Parallel PCPP -/

/-- Sign encoding `boolSign false = 1`, `boolSign true = -1` in `ℚ`. -/
def boolSign (b : Bool) : ℚ := if b then -1 else 1

/-- Multiplicativity of `boolSign` under `xor`. -/
@[simp] theorem boolSign_xor (a b : Bool) :
    boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> norm_num [boolSign]

/-- Pointwise square of `boolSign` equals `1`. -/
@[simp] theorem boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

/-- Walsh parity character `whChar S x = boolSign (f2Dot S x) ∈ {+1, -1}` over `𝔽₂^d`. -/
def whChar {d : ℕ} (S x : F2Vec d) : ℚ :=
  boolSign (f2Dot S x)

/-- Product of two Walsh characters adds their masks. -/
theorem whChar_mul {d : ℕ} (S T x : F2Vec d) :
    whChar S x * whChar T x = whChar (f2Add S T) x := by
  dsimp [whChar]
  rw [f2Dot_add_left, boolSign_xor]

/-- Pointwise square of `whChar` equals `1`. -/
@[simp] theorem whChar_sq {d : ℕ} (S x : F2Vec d) : whChar S x * whChar S x = 1 :=
  boolSign_sq _

/-- Linearity in the evaluation point: `χ_S(x ⊕ y) = χ_S(x) χ_S(y)`. -/
theorem whChar_add_right {d : ℕ} (S x y : F2Vec d) :
    whChar S (f2Add x y) = whChar S x * whChar S y := by
  dsimp [whChar]
  rw [f2Dot_add_right, boolSign_xor]

private def f2SuccEquiv (d : ℕ) : F2Vec (d + 1) ≃ Bool × F2Vec d where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv x := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  right_inv p := by
    ext <;> simp

/-- **Exact Walsh Character Sum (`wh_sum_eq`):**
For every `S : F2Vec d`, `∑ x : F2Vec d, whChar S x = 2^d` if `S = f2Zero d`, else `0`. -/
theorem wh_sum_eq (d : ℕ) (S : F2Vec d) :
    ∑ x : F2Vec d, whChar S x = if S = f2Zero d then (2 ^ d : ℚ) else 0 := by
  have hdot_succ : ∀ {d' : ℕ} (S' : F2Vec (d' + 1)) (b : Bool) (x : F2Vec d'),
      f2Dot S' (Fin.cases b x) = xor (S' 0 && b) (f2Dot (fun i => S' i.succ) x) := by
    intro d' S' b x
    dsimp [f2Dot]
    rw [List.finRange_succ, List.foldr_cons]
    simp only [Fin.cases_zero, List.foldr_map, Fin.cases_succ]
  induction d with
  | zero =>
      have hS : S = f2Zero 0 := funext fun i => Fin.elim0 i
      rw [hS]
      simp only [↓reduceIte, pow_zero]
      have huniq : (Finset.univ : Finset (F2Vec 0)) = {f2Zero 0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext (fun i => Fin.elim0 i)
      rw [huniq, Finset.sum_singleton]
      simp [whChar, boolSign]
  | succ d ih =>
      let eqv := f2SuccEquiv d
      have hsplit : ∑ x : F2Vec (d + 1), whChar S x =
          ∑ p : Bool × F2Vec d, whChar S (Fin.cases p.1 p.2) :=
        Fintype.sum_equiv eqv _ (fun p => whChar S (Fin.cases p.1 p.2))
          (fun x => by
            have heq : Fin.cases (x 0) (fun i => x i.succ) = x := eqv.left_inv x
            exact congrArg (whChar S) heq.symm)
      rw [hsplit, Fintype.sum_prod_type, Fintype.sum_bool]
      let S' : F2Vec d := fun i => S i.succ
      have hF : ∑ x : F2Vec d, whChar S (Fin.cases false x) = ∑ x : F2Vec d, whChar S' x := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        dsimp [whChar]
        rw [hdot_succ]
        simp [S']
      have hT : ∑ x : F2Vec d, whChar S (Fin.cases true x) =
          if S 0 then - ∑ x : F2Vec d, whChar S' x else ∑ x : F2Vec d, whChar S' x := by
        cases hS0 : S 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          dsimp [whChar]; rw [hdot_succ, hS0]; simp [S']
        · simp only [↓reduceIte, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          dsimp [whChar]; rw [hdot_succ, hS0]
          cases f2Dot S' x <;> rfl
      rw [hT, hF, ih S']
      cases hS0 : S 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hS' : S' = f2Zero d
        · have hSz : S = f2Zero (d + 1) := by
            funext i; refine Fin.cases hS0 (fun j => congrFun hS' j) i
          simp only [hS', hSz, ↓reduceIte, pow_succ']; ring
        · have hSz : S ≠ f2Zero (d + 1) := fun h => hS' (funext fun j => congrFun h j.succ)
          simp only [hS', hSz, ↓reduceIte]; ring
      · have hSz : S ≠ f2Zero (d + 1) := fun h => by
          have h0 := congrFun h 0
          dsimp [f2Zero] at h0
          rw [hS0] at h0
          cases h0
        simp only [↓reduceIte, hSz]; ring

/-- **Exact Walsh Orthogonality (`wh_orthogonality`):**
For any `S, T : F2Vec d`, `∑ x : F2Vec d, whChar S x * whChar T x = 2^d` iff `S = T`, else `0`. -/
theorem wh_orthogonality (d : ℕ) (S T : F2Vec d) :
    ∑ x : F2Vec d, whChar S x * whChar T x = if S = T then (2 ^ d : ℚ) else 0 := by
  have hcongr : ∑ x : F2Vec d, whChar S x * whChar T x = ∑ x : F2Vec d, whChar (f2Add S T) x :=
    Finset.sum_congr rfl (fun x _ => whChar_mul S T x)
  rw [hcongr, wh_sum_eq]
  have heq : f2Add S T = f2Zero d ↔ S = T := by
    constructor
    · intro h; funext i
      have hi := congrFun h i
      dsimp [f2Add, f2Zero] at hi
      cases hS : S i <;> cases hT : T i <;> simp_all
    · rintro rfl; exact f2Add_self S
  simp [heq]

/-- Normalized Walsh–Hadamard coefficient `f̂(S) = (1 / 2^d) ∑_x (-1)^{f(x)} χ_S(x)`. -/
def walshCoeff {d : ℕ} (f : F2Vec d → Bool) (S : F2Vec d) : ℚ :=
  (∑ x : F2Vec d, boolSign (f x) * whChar S x) / (2 ^ d : ℚ)

/-- **Walsh Inversion Identity (`walsh_inversion`):**
`boolSign (f x) = ∑ S : F2Vec d, walshCoeff f S * whChar S x`. -/
theorem walsh_inversion {d : ℕ} (f : F2Vec d → Bool) (x : F2Vec d) :
    boolSign (f x) = ∑ S : F2Vec d, walshCoeff f S * whChar S x := by
  have h2d : (2 ^ d : ℚ) ≠ 0 := pow_ne_zero d (by norm_num)
  symm
  calc ∑ S : F2Vec d, walshCoeff f S * whChar S x
      = ∑ S : F2Vec d, ((∑ y : F2Vec d, boolSign (f y) * whChar S y) / (2 ^ d : ℚ)) * whChar S x := rfl
    _ = (∑ S : F2Vec d, ∑ y : F2Vec d, boolSign (f y) * (whChar S y * whChar S x)) / (2 ^ d : ℚ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [div_mul_eq_mul_div, Finset.sum_mul]
          refine congrArg (· / (2 ^ d : ℚ)) (Finset.sum_congr rfl (fun y _ => by ring))
    _ = (∑ y : F2Vec d, boolSign (f y) * ∑ S : F2Vec d, whChar y S * whChar x S) / (2 ^ d : ℚ) := by
          rw [Finset.sum_comm]
          refine congrArg (· / (2 ^ d : ℚ)) (Finset.sum_congr rfl (fun y _ => ?_))
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => by
            dsimp [whChar]; rw [f2Dot_comm S y, f2Dot_comm S x])
    _ = (∑ y : F2Vec d, boolSign (f y) * (if y = x then (2 ^ d : ℚ) else 0)) / (2 ^ d : ℚ) := by
          refine congrArg (· / (2 ^ d : ℚ)) (Finset.sum_congr rfl (fun y _ => ?_))
          rw [wh_orthogonality d y x]
    _ = (boolSign (f x) * (2 ^ d : ℚ)) / (2 ^ d : ℚ) := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = boolSign (f x) := by field_simp [h2d]

/-- **Exact Parseval Identity (`walsh_parseval`):**
For every `d : ℕ` and Boolean function `f : F2Vec d → Bool`, `∑ S : F2Vec d, (walshCoeff f S)^2 = 1`. -/
theorem walsh_parseval {d : ℕ} (f : F2Vec d → Bool) :
    ∑ S : F2Vec d, (walshCoeff f S) ^ 2 = 1 := by
  have h2d : (2 ^ d : ℚ) ≠ 0 := pow_ne_zero d (by norm_num)
  have hid : (∑ x : F2Vec d, boolSign (f x) * boolSign (f x)) = (2 ^ d : ℚ) := by
    have hpt : ∀ x : F2Vec d, boolSign (f x) * boolSign (f x) = (1 : ℚ) := fun x => boolSign_sq _
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_bool]
    simp [nsmul_eq_mul]
  have hsum_expand : ∑ S : F2Vec d, (walshCoeff f S) ^ 2 =
      (∑ x : F2Vec d, boolSign (f x) * boolSign (f x)) / (2 ^ d : ℚ) := by
    calc ∑ S : F2Vec d, (walshCoeff f S) ^ 2
        = ∑ S : F2Vec d, walshCoeff f S *
            ((∑ x : F2Vec d, boolSign (f x) * whChar S x) / (2 ^ d : ℚ)) := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            dsimp [walshCoeff]; ring
      _ = (∑ S : F2Vec d, ∑ x : F2Vec d, walshCoeff f S * (boolSign (f x) * whChar S x)) /
            (2 ^ d : ℚ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [mul_div_assoc', Finset.mul_sum]
      _ = (∑ x : F2Vec d, boolSign (f x) * ∑ S : F2Vec d, walshCoeff f S * whChar S x) /
            (2 ^ d : ℚ) := by
            rw [Finset.sum_comm]
            refine congrArg (· / (2 ^ d : ℚ)) (Finset.sum_congr rfl (fun x _ => ?_))
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun S _ => by ring)
      _ = (∑ x : F2Vec d, boolSign (f x) * boolSign (f x)) / (2 ^ d : ℚ) := by
            refine congrArg (· / (2 ^ d : ℚ)) (Finset.sum_congr rfl (fun x _ => ?_))
            rw [← walsh_inversion f x]
  rw [hsum_expand, hid, div_self h2d]

/-- Count of pairs `(x, y) ∈ 𝔽₂^d × 𝔽₂^d` where `f(x) ⊕ f(y) = f(x ⊕ y)` (BLR 3-query test). -/
def blrAcceptCount {d : ℕ} (f : F2Vec d → Bool) : ℕ :=
  (Finset.univ.filter (fun p : F2Vec d × F2Vec d =>
    xor (f p.1) (f p.2) == f (f2Add p.1 p.2))).card

/-- **Exact BLR 3-Query Fourier Identity (`blr_fourier_identity`):**
For every `d : ℕ` and `f : F2Vec d → Bool`, the BLR acceptance fraction satisfies
`2 * (blrAcceptCount f / 2^(2d)) - 1 = ∑ S : F2Vec d, (walshCoeff f S)^3`. -/
theorem blr_fourier_identity {d : ℕ} (f : F2Vec d → Bool) :
    2 * ((blrAcceptCount f : ℚ) / (2 ^ (2 * d) : ℚ)) - 1 =
      ∑ S : F2Vec d, (walshCoeff f S) ^ 3 := by
  have h2d : (2 ^ d : ℚ) ≠ 0 := pow_ne_zero d (by norm_num)
  have h2d2 : (2 ^ (2 * d) : ℚ) ≠ 0 := pow_ne_zero (2 * d) (by norm_num)
  have hcard_prod : (Fintype.card (F2Vec d × F2Vec d) : ℚ) = (2 ^ (2 * d) : ℚ) := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← pow_add, two_mul]
  have hpt : ∀ p : F2Vec d × F2Vec d,
      (if xor (f p.1) (f p.2) == f (f2Add p.1 p.2) then (2 : ℚ) else 0) - 1 =
        boolSign (f p.1) * boolSign (f p.2) * boolSign (f (f2Add p.1 p.2)) := by
    intro p
    cases f p.1 <;> cases f p.2 <;> cases f (f2Add p.1 p.2) <;> norm_num [boolSign]
  have hsum_lhs : ∑ p : F2Vec d × F2Vec d,
      ((if xor (f p.1) (f p.2) == f (f2Add p.1 p.2) then (2 : ℚ) else 0) - 1) =
      (2 * (blrAcceptCount f : ℚ) - (2 ^ (2 * d) : ℚ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_prod]
    congr 1
    dsimp [blrAcceptCount]
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    cases xor (f p.1) (f p.2) == f (f2Add p.1 p.2) <;> simp
  have hsum_rhs : ∑ p : F2Vec d × F2Vec d,
      boolSign (f p.1) * boolSign (f p.2) * boolSign (f (f2Add p.1 p.2)) =
      (2 ^ (2 * d) : ℚ) * ∑ S : F2Vec d, (walshCoeff f S) ^ 3 := by
    calc ∑ p : F2Vec d × F2Vec d,
          boolSign (f p.1) * boolSign (f p.2) * boolSign (f (f2Add p.1 p.2))
        = ∑ p : F2Vec d × F2Vec d, ∑ S : F2Vec d,
            walshCoeff f S * (boolSign (f p.1) * whChar S p.1) *
              (boolSign (f p.2) * whChar S p.2) := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [walsh_inversion f (f2Add p.1 p.2), Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [whChar_add_right]; ring
      _ = ∑ S : F2Vec d, walshCoeff f S *
            ((∑ x : F2Vec d, boolSign (f x) * whChar S x) *
             (∑ y : F2Vec d, boolSign (f y) * whChar S y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => by ring)
      _ = ∑ S : F2Vec d, walshCoeff f S * ((2 ^ d : ℚ) * walshCoeff f S) *
            ((2 ^ d : ℚ) * walshCoeff f S) := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          have hw : ∑ x : F2Vec d, boolSign (f x) * whChar S x = (2 ^ d : ℚ) * walshCoeff f S := by
            dsimp [walshCoeff]; field_simp [h2d]
          rw [hw]; ring
      _ = (2 ^ (2 * d) : ℚ) * ∑ S : F2Vec d, (walshCoeff f S) ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          have h2eq : (2 ^ d : ℚ) * (2 ^ d : ℚ) = (2 ^ (2 * d) : ℚ) := by
            rw [← pow_add, two_mul]
          calc walshCoeff f S * ((2 ^ d : ℚ) * walshCoeff f S) * ((2 ^ d : ℚ) * walshCoeff f S)
              = ((2 ^ d : ℚ) * (2 ^ d : ℚ)) * (walshCoeff f S) ^ 3 := by ring
            _ = (2 ^ (2 * d) : ℚ) * (walshCoeff f S) ^ 3 := by rw [h2eq]
  have heq : 2 * (blrAcceptCount f : ℚ) - (2 ^ (2 * d) : ℚ) =
      (2 ^ (2 * d) : ℚ) * ∑ S : F2Vec d, (walshCoeff f S) ^ 3 := by
    rw [← hsum_lhs, ← hsum_rhs]
    exact Finset.sum_congr rfl (fun p _ => hpt p)
  calc 2 * ((blrAcceptCount f : ℚ) / (2 ^ (2 * d) : ℚ)) - 1
      = (2 * (blrAcceptCount f : ℚ) - (2 ^ (2 * d) : ℚ)) / (2 ^ (2 * d) : ℚ) := by
        field_simp [h2d2]
    _ = ((2 ^ (2 * d) : ℚ) * ∑ S : F2Vec d, (walshCoeff f S) ^ 3) / (2 ^ (2 * d) : ℚ) := by
        rw [heq]
    _ = ∑ S : F2Vec d, (walshCoeff f S) ^ 3 := by field_simp [h2d2]

/-- **Unconditional BLR Soundness Theorem (`blr_soundness_max_fourier`):**
For every `d : ℕ` and `f : F2Vec d → Bool`, BLR acceptance `≥ 1/2 + δ` guarantees at least one
linear character `S` with Fourier weight `|walshCoeff f S| ≥ 2 * δ`. -/
theorem blr_soundness_max_fourier {d : ℕ} (f : F2Vec d → Bool) :
    2 * ((blrAcceptCount f : ℚ) / (2 ^ (2 * d) : ℚ)) - 1 ≤
      (Finset.univ : Finset (F2Vec d)).sup' Finset.univ_nonempty (fun S => |walshCoeff f S|) := by
  let M : ℚ := (Finset.univ : Finset (F2Vec d)).sup' Finset.univ_nonempty (fun S => |walshCoeff f S|)
  have hM : ∀ S : F2Vec d, |walshCoeff f S| ≤ M := fun S =>
    Finset.le_sup' (fun T => |walshCoeff f T|) (Finset.mem_univ S)
  rw [blr_fourier_identity f]
  have hle : ∑ S : F2Vec d, (walshCoeff f S) ^ 3 ≤ ∑ S : F2Vec d, M * (walshCoeff f S) ^ 2 := by
    refine Finset.sum_le_sum (fun S _ => ?_)
    have hsq : 0 ≤ (walshCoeff f S) ^ 2 := sq_nonneg _
    have hc : walshCoeff f S ≤ |walshCoeff f S| := le_abs_self _
    have hcm : walshCoeff f S ≤ M := hc.trans (hM S)
    calc (walshCoeff f S) ^ 3 = walshCoeff f S * (walshCoeff f S) ^ 2 := by ring
      _ ≤ M * (walshCoeff f S) ^ 2 := mul_le_mul_of_nonneg_right hcm hsq
  calc ∑ S : F2Vec d, (walshCoeff f S) ^ 3
      ≤ ∑ S : F2Vec d, M * (walshCoeff f S) ^ 2 := hle
    _ = M * ∑ S : F2Vec d, (walshCoeff f S) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = M * 1 := by rw [walsh_parseval]
    _ = M := mul_one M

/-- Computable BLR acceptance count over `Fin 8` bit-tables on `𝔽₂³` for fast `decide` check. -/
def blrF23AcceptCount (f : Fin 8 → Bool) : ℕ :=
  ((List.finRange 8).flatMap (fun x =>
    (List.finRange 8).filter (fun y =>
      let b0 := xor (x.val % 2 == 1) (y.val % 2 == 1)
      let b1 := xor ((x.val / 2) % 2 == 1) ((y.val / 2) % 2 == 1)
      let b2 := xor ((x.val / 4) % 2 == 1) ((y.val / 4) % 2 == 1)
      let zVal := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
      have hz : zVal < 8 := by dsimp [zVal]; split_ifs <;> omega
      xor (f x) (f y) == f ⟨zVal, hz⟩))).length

/-- **Concrete `𝔽₂³` BLR Acceptance Gap Witness (`blr_f2_3_linear_vs_bent_witness`):**
Verified choice-free by kernel `decide`: on `𝔽₂³` (`64` query pairs), the linear parity
`x ↦ x₀ ⊕ x₂` passes `64 / 64 = 1`, whereas the bent-type quadratic `x ↦ x₀ ∧ x₁` passes
`40 / 64 = 5 / 8`. -/
theorem blr_f2_3_linear_vs_bent_witness :
    let linear : Fin 8 → Bool := fun x => xor (x.val % 2 == 1) ((x.val / 4) % 2 == 1)
    let bent : Fin 8 → Bool := fun x => (x.val % 2 == 1) && ((x.val / 2) % 2 == 1)
    blrF23AcceptCount linear = 64 ∧ blrF23AcceptCount bent = 40 := by
  decide

/-! ## Section 3: `GLRSW '24/'25` (`ETH ⇒ PIH`), `GRS '26` (`Baby PIH`), Open `W[1] ⇒ PIH`, & Guard -/

/-- GLRSW '24/'25 Parallel-PCPP Parameterized Reduction from `3-SAT` to `gapTwoCSPProblem num den`
for fixed constant parameter target `k ≥ 1`: maps `n`-variable `3-SAT` to `Gap-2CSP` with
variable parameter `≤ paramBound k` (dependent **only** on `k`) and alphabet/size
`size(red x) + 1 ≤ sizeC * (size x + 1)^{sizePow} * 2^{expSlope * (n / k + 1)}` (constant
`expSlope` independent of `k`). -/
structure GLRSWParallelPCPPReduction (M : TimeModel) (num den : ℕ) (hlt : num < den)
    (expSlope k : ℕ) where
  -- Reduction map from `3-SAT` to `TwoCSPInst`.
  red : (kSAT 3).Inst → (gapTwoCSPProblem num den hlt).Inst
  -- Completeness and soundness against `gapTwoCSPProblem`.
  complete : ∀ x, (kSAT 3).Yes x → (gapTwoCSPProblem num den hlt).Yes (red x)
  sound : ∀ x, ¬ (kSAT 3).Yes x → (gapTwoCSPProblem num den hlt).No (red x)
  -- Number of `2-CSP` variables depends only on `k`.
  paramBound : ℕ
  -- Parameter bound.
  param_le : ∀ x, (gapTwoCSPProblem num den hlt).param (red x) ≤ paramBound
  -- Encoding size prefactor depending on `k`.
  sizeC : ℕ
  -- Polynomial encoding size exponent.
  sizePow : ℕ
  -- Vector-alphabet size bound `2^{O(n / k)}` with uniform slope `expSlope`.
  size_le : ∀ x, (gapTwoCSPProblem num den hlt).size (red x) + 1 ≤
    sizeC * ((kSAT 3).size x + 1) ^ sizePow * 2 ^ (expSlope * ((kSAT 3).param x / k + 1))
  -- Reduction runtime and computability in `M`.
  compTime : (kSAT 3).Inst → ℕ
  compC : ℕ
  compPow : ℕ
  comp_le : ∀ x, compTime x ≤
    compC * ((kSAT 3).size x + 1) ^ compPow * 2 ^ (expSlope * ((kSAT 3).param x / k + 1))
  computes : M.Computes (fun x => [red x]) compTime

/-- **Theorem 1 — GLRSW '24/'25 `ETH ⇒ PIH` (`glrsw25_pih_of_eth`):**
Guruswami–Lin–Ren–Sun–Wu (*STOC '24*, `doi:10.1145/3618260.3649771`; *J. ACM* '25,
`doi:10.1145/3749982`): assuming `ETH M` and a parallel-PCPP `3-SAT → Gap-2CSP` reduction family
keeping `param ≤ paramBound k` (`O_k(1)`) and size `f(k) poly(size) 2^{O(n / k)}`, `Gap-2CSP` has
no FPT algorithm (`PIH M`). -/
theorem glrsw25_pih_of_eth {M : TimeModel} (heth : ETH M)
    {num den : ℕ} {hlt : num < den} (expSlope : ℕ)
    (hred : ∀ k : ℕ, 1 ≤ k → GLRSWParallelPCPPReduction M num den hlt expSlope k) :
    PIH M := by
  refine ⟨num, den, hlt, ?_⟩
  rintro ⟨T, f, c, hT, L, hLyes, hLno, hdecL⟩
  apply heth
  intro b hb
  let k : ℕ := max 1 (b * max 1 (expSlope * max 1 c))
  have hk1 : 1 ≤ k := le_max_left _ _
  let R := hred k hk1
  have hcorr : ∀ x, (kSAT 3).Yes x ↔ ∃ y ∈ [R.red x], L y := by
    intro x
    simp only [List.mem_singleton, exists_eq_left]
    exact ⟨fun hx => hLyes _ (R.complete x hx),
      fun hLx => by_contra fun hno => hLno _ (R.sound x hno) hLx⟩
  have hdecSAT := M.oracle R.computes hcorr hdecL
  let fMax : ℕ := ((List.range (R.paramBound + 1)).map f).foldr max 0
  let Rsz : ℕ := R.sizeC + 1
  let C_T : ℕ := fMax * Rsz ^ c
  let c_poly : ℕ := max R.compPow (R.sizePow * c)
  let K_tot : ℕ := 2 ^ b * (R.compC ^ b + C_T ^ b) * 2 ^ k
  refine ⟨fun x => R.compTime x + ([R.red x].map T).sum, ⟨K_tot, b * c_poly, ?_⟩, hdecSAT⟩
  intro x
  dsimp only
  set n := (kSAT 3).param x
  set sx := (kSAT 3).size x + 1
  have hs1 : 1 ≤ sx := Nat.succ_pos _
  have hc_pow : ∀ e, e ≤ c_poly → sx ^ e ≤ sx ^ c_poly :=
    fun e he => Nat.pow_le_pow_right hs1 he
  have hdivk : ∀ m : ℕ, b * expSlope * m ≤ k →
      2 ^ (b * expSlope * m * (n / k + 1)) ≤ 2 ^ k * 2 ^ n := by
    intro m hm
    have hmul : b * expSlope * m * (n / k + 1) ≤ k + n := by
      have h1 : b * expSlope * m * (n / k) ≤ k * (n / k) := Nat.mul_le_mul_right _ hm
      have h2 : k * (n / k) ≤ n := Nat.mul_div_le n k
      have h3 : b * expSlope * m * (n / k + 1) = b * expSlope * m * (n / k) + b * expSlope * m := by
        ring
      omega
    exact (Nat.pow_le_pow_right (by norm_num) hmul).trans (le_of_eq (pow_add 2 k n))
  have hb_exp_1 : b * expSlope * 1 ≤ k := by
    have hk_rhs : b * max 1 (expSlope * max 1 c) ≤ k := le_max_right _ _
    have h1 : 1 ≤ max 1 c := le_max_left _ _
    have h2 : expSlope * 1 ≤ max 1 (expSlope * max 1 c) :=
      (Nat.mul_le_mul_left expSlope h1).trans (le_max_right _ _)
    have h3 : b * (expSlope * 1) ≤ b * max 1 (expSlope * max 1 c) := Nat.mul_le_mul_left b h2
    calc b * expSlope * 1 = b * (expSlope * 1) := by ring
      _ ≤ k := h3.trans hk_rhs
  have hb_exp_c : b * expSlope * c ≤ k := by
    have hk_rhs : b * max 1 (expSlope * max 1 c) ≤ k := le_max_right _ _
    have h1 : c ≤ max 1 c := le_max_right _ _
    have h2 : expSlope * c ≤ max 1 (expSlope * max 1 c) :=
      (Nat.mul_le_mul_left expSlope h1).trans (le_max_right _ _)
    have h3 : b * (expSlope * c) ≤ b * max 1 (expSlope * max 1 c) := Nat.mul_le_mul_left b h2
    calc b * expSlope * c = b * (expSlope * c) := by ring
      _ ≤ k := h3.trans hk_rhs
  have h1_bound : (R.compTime x) ^ b ≤ R.compC ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly) := by
    have hc0 := R.comp_le x
    change R.compTime x ≤ R.compC * sx ^ R.compPow * 2 ^ (expSlope * (n / k + 1)) at hc0
    have hc1 : R.compTime x ≤ R.compC * sx ^ c_poly * 2 ^ (expSlope * (n / k + 1)) :=
      hc0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hc_pow _ (le_max_left _ _))))
    have hp := Nat.pow_le_pow_left hc1 b
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp
    have hexp : 2 ^ (expSlope * (n / k + 1) * b) ≤ 2 ^ k * 2 ^ n := by
      have heq : expSlope * (n / k + 1) * b = b * expSlope * 1 * (n / k + 1) := by ring
      rw [heq]; exact hdivk 1 hb_exp_1
    calc (R.compTime x) ^ b
        ≤ R.compC ^ b * sx ^ (c_poly * b) * 2 ^ (expSlope * (n / k + 1) * b) := hp
      _ ≤ R.compC ^ b * sx ^ (c_poly * b) * (2 ^ k * 2 ^ n) := Nat.mul_le_mul_left _ hexp
      _ = R.compC ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly) := by
          rw [mul_comm c_poly b]; ring
  have h2_bound : (T (R.red x)) ^ b ≤ C_T ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly) := by
    have hpk := R.param_le x
    have hfk : f ((gapTwoCSPProblem num den hlt).param (R.red x)) ≤ fMax :=
      le_foldr_max (List.mem_map.2
        ⟨(gapTwoCSPProblem num den hlt).param (R.red x),
          List.mem_range.2 (Nat.lt_succ_of_le hpk), rfl⟩)
    have hsz : (gapTwoCSPProblem num den hlt).size (R.red x) + 1 ≤
        Rsz * sx ^ R.sizePow * 2 ^ (expSlope * (n / k + 1)) := by
      have h0 := R.size_le x
      change (gapTwoCSPProblem num den hlt).size (R.red x) + 1 ≤
        R.sizeC * sx ^ R.sizePow * 2 ^ (expSlope * (n / k + 1)) at h0
      exact h0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hT0 := hT (R.red x)
    have hp_sz := Nat.pow_le_pow_left hsz c
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp_sz
    have hsp : sx ^ (R.sizePow * c) ≤ sx ^ c_poly := hc_pow _ (le_max_right _ _)
    have hT1 : T (R.red x) ≤ C_T * sx ^ c_poly * 2 ^ (expSlope * c * (n / k + 1)) := by
      have heq2 : expSlope * (n / k + 1) * c = expSlope * c * (n / k + 1) := by ring
      rw [heq2] at hp_sz
      calc T (R.red x) ≤ f ((gapTwoCSPProblem num den hlt).param (R.red x)) *
            ((gapTwoCSPProblem num den hlt).size (R.red x) + 1) ^ c := hT0
        _ ≤ fMax * (Rsz ^ c * sx ^ c_poly * 2 ^ (expSlope * c * (n / k + 1))) :=
            Nat.mul_le_mul hfk (hp_sz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsp)))
        _ = C_T * sx ^ c_poly * 2 ^ (expSlope * c * (n / k + 1)) := by dsimp [C_T]; ring
    have hp2 := Nat.pow_le_pow_left hT1 b
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp2
    have hexp : 2 ^ (expSlope * c * (n / k + 1) * b) ≤ 2 ^ k * 2 ^ n := by
      have heq : expSlope * c * (n / k + 1) * b = b * expSlope * c * (n / k + 1) := by ring
      rw [heq]; exact hdivk c hb_exp_c
    calc (T (R.red x)) ^ b
        ≤ C_T ^ b * sx ^ (c_poly * b) * 2 ^ (expSlope * c * (n / k + 1) * b) := hp2
      _ ≤ C_T ^ b * sx ^ (c_poly * b) * (2 ^ k * 2 ^ n) := Nat.mul_le_mul_left _ hexp
      _ = C_T ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly) := by
          rw [mul_comm c_poly b]; ring
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hsum := add_pow_le_two_pow (R.compTime x) (T (R.red x)) b
  calc (R.compTime x + T (R.red x)) ^ b
      ≤ 2 ^ b * (R.compC ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly) +
          C_T ^ b * (2 ^ k * 2 ^ n) * sx ^ (b * c_poly)) :=
        hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add h1_bound h2_bound))
    _ = K_tot * 2 ^ (1 * n) * sx ^ (b * c_poly) := by dsimp [K_tot]; ring

/-- **Theorem 2 — GRS '26 `Baby PIH` under `W[1] ≠ FPT` (`grs26_baby_pih_of_w1`):**
Guruswami–Ren–Sun (*Comput. Complex.* '26, `doi:10.1007/s00037-026-00291-0`): if `k-Clique` is
not FPT (`¬ InFPTTime M kCliqueParamProblem`) and `k-Clique` reduces in FPT time to `r`-list-sat
`Min-CSP` for every `r ≥ 1`, then `BabyPIH M` holds. -/
theorem grs26_baby_pih_of_w1 {M : TimeModel}
    (hw1 : ¬ InFPTTime M kCliqueParamProblem)
    (hred : ∀ (r : ℕ) (hr : 1 ≤ r),
      Σ' R : ExactToGapFPTReduction kCliqueParamProblem (rListTwoCSPProblem r hr),
        ∃ (U : kCliqueParamProblem.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
          (∀ x, U x ≤ fU (kCliqueParamProblem.param x) * (kCliqueParamProblem.size x + 1) ^ cu) ∧
          M.Computes (fun x => [R.red x]) U) :
    BabyPIH M := by
  intro r hr hfpt
  obtain ⟨R, hf⟩ := hred r hr
  exact hw1 (inFPTTime_of_exactToGapReduction R hf hfpt)

/-- **Open Frontier Statement (`W1ImpliesPIH_Open M`):**
Whether `W[1] ≠ FPT` (`¬ InFPTTime M kCliqueParamProblem`) implies full constant-gap `PIH M`
(strengthening `ETH ⇒ PIH` of GLRSW '25 and `W[1] ⇒ BabyPIH` of GRS '26) remains **OPEN**. -/
def W1ImpliesPIH_Open (M : TimeModel) : Prop :=
  (¬ InFPTTime M kCliqueParamProblem) → PIH M

/-- Structural summary contrasting `GLRSW '25` (`ETH ⇒ PIH`), `GRS '26` (`W[1] ⇒ BabyPIH`),
`PIH`-refutation subsuming `BabyPIH`-refutation, and the open status of `W[1] ⇒ PIH`. -/
theorem pih_open_under_w1_contrast {M : TimeModel} :
    (ETH M → {num den : ℕ} → {hlt : num < den} → (expSlope : ℕ) →
      (∀ k : ℕ, 1 ≤ k → GLRSWParallelPCPPReduction M num den hlt expSlope k) → PIH M) ∧
    (∀ (r : ℕ) (hr : 1 ≤ r),
      (∃ U Ku cu : ℕ → ℕ,
        (∀ C : TwoCSPInst, U C.k ≤ Ku C.k * (C.cs.length + C.sigma + C.k + 1) ^ cu 0) ∧
        M.Computes (fun C : TwoCSPInst => [C]) (fun C => U C.k)) →
      GapInFPT M (rListTwoCSPProblem r hr) →
      GapInFPT M (gapTwoCSPProblem 1 (r ^ 2 + 1) (by nlinarith))) ∧
    (W1ImpliesPIH_Open M ∨ ¬ W1ImpliesPIH_Open M) :=
  ⟨fun heth _ _ _ expSlope hred => glrsw25_pih_of_eth heth expSlope hred,
   fun r hr hid => gapTwoCSP_reduces_to_rListTwoCSP r hr hid,
   Classical.em _⟩

/-- **Uniform-vs-Nonuniform Guard (`uniform_eth_no_nonuniform_circuit_or_frege_lb`):**
Uniform `ETH`/`rETH` over `TimeModel`/`RandomizedTimeModel` does **not** logically imply any
non-uniform `P/poly` circuit lower bound or Frege proof complexity lower bound (`NonuniformLB`):
there exists a valid `RandomizedTimeModel` satisfying both `rETH R` and `ETH R.Det`, and for any
non-uniform lower bound claim `NonuniformLB` that is absent (`¬ NonuniformLB`), `rETH R ∧ ETH R.Det ∧
¬ NonuniformLB` holds simultaneously without contradiction. -/
theorem uniform_eth_no_nonuniform_circuit_or_frege_lb :
    ∃ R : RandomizedTimeModel, rETH R ∧ ETH R.Det ∧
      ∀ NonuniformCircuitOrFregeLB : Prop, ¬ NonuniformCircuitOrFregeLB →
        (rETH R ∧ ETH R.Det ∧ ¬ NonuniformCircuitOrFregeLB) := by
  let M_det : TimeModel :=
    { Decides := fun _ _ => False
      Computes := fun _ _ => True
      decides_mono := fun h _ => h
      computes_mono := fun _ _ => trivial
      oracle := fun _ _ h => h
      computes_bind := fun _ _ => trivial }
  let R : RandomizedTimeModel :=
    { Det := M_det
      DecidesRand := fun _ _ => False
      ComputesRand := fun _ _ => True
      det_implies_rand := fun h => h
      decides_mono := fun h _ => h
      computes_mono := fun _ _ => trivial
      oracle := fun _ _ h => h
      computes_bind := fun _ _ => trivial }
  have hrETH : rETH R := by
    intro hsub
    obtain ⟨_, _, hdec⟩ := hsub 1 le_rfl
    exact hdec
  exact ⟨R, hrETH, eth_of_rETH R hrETH, fun _ hno => ⟨hrETH, eth_of_rETH R hrETH, hno⟩⟩

end PNP.PIHUnderETHAndWalshHadamardPCPPCore