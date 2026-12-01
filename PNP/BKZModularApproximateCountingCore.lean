/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularBoundedArithCore
import PNP.APC1ApproxCountingCore
import PNP.APC1RandomizedComplexity
import PNP.CompositeModulusPolynomialCore

/-!
# BKZ Modular Approximate Counting, `V⁰(p) + sWPHP`, Valiant–Vazirani Isolation, and Pointwise Smolensky

This module formalizes the bounded-arithmetic and finite-combinatorial foundations of
Buss–Kołodziejczyk–Zdanowski (*Collapsing Modular Counting in Bounded Arithmetic and Constant
Depth Propositional Proofs*, *Trans. AMS* 367(11):7517–7563, 2015), building directly on
`PNP.ModularBoundedArithCore` (`V⁰[p]`, `SigmaB0ModPForm`, `AC0ModPCircuit`, `MultilinearPoly`),
`PNP.APC1ApproxCountingCore` (Jeřábek's `APC₁`, `dWPHP`, `CountLeBy`, `ApproxCard`), and
`PNP.APC1RandomizedComplexity` (finite-probability amplification and advice extraction):

1. **Section 1 — BKZ Two-Sorted Modular Bounded Arithmetic (`V⁰(p) + sWPHP` / `BKZArithProof`):**
   - Defines `modP_res p r x bound φ` for arbitrary residue classes `r < p` inside
     `SigmaB0ModPForm p`, together with exact semantics (`satSigmaB0ModP_modP_res`).
   - Defines the two-sorted surjective weak pigeonhole formula `bkzSWPHPForm p x y a b φ`
     asserting that no `Σ^B_0[p]`-definable functional graph from `[0, a)` to `[0, b)` is
     surjective whenever `a < b`.
   - Defines the Gentzen sequent calculus `BKZArithProof p Γ Δ` extending `V0ModPProof p` with the
     `sWPHP` schema for `SigmaB0ModPForm p`, embeds `V0ModPProof p → BKZArithProof p`
     (`v0ModP_to_bkzArith`), and proves standard-model soundness (`bkzArith_sound`) and consistency
     (`bkzArith_consistent`).
2. **Section 2 — Modular Approximate Counting & `sWPHP` Consistency Bridge:**
   - Connects `Σ^B_0[p]`-definable finite sets (`modPFinset`) to Jeřábek's `CountLeBy`,
     `ApproxLe`, and `ApproxCard` relations from `PNP.APC1ApproxCounting`.
   - Proves surjection-certified approximate-counting existence (`bkz_modP_approxCard_exists`),
     `sWPHP` refutation of overcounting certificates (`bkz_sWPHP_refutes_overcount`), and
     amplification of modular approximate-counting stretch via `iterStretch` / `prodStretch`
     (`bkz_sWPHP_stretch_amplification`).
3. **Section 3 — Exact `𝔽_p` Linear Hashing & Valiant–Vazirani Isolation over `ZMod p`:**
   - Proves exact finite-combinatorial uniformity of inner products `⟨u, v⟩` over `ZMod p` for every
     nonzero `v : Fin M → ZMod p` (`card_inner_eq_residue`), one-sided exact error `p^{-r}` for
     `r`-row random `OR`-hashing (`bkz_or_hash_zero_false_pos`, `bkz_or_hash_exact_false_neg`),
     and exact pairwise independence of affine hashes `h(x) = A x + b` over `ZMod p`
     (`card_affine_hash_single`, `card_affine_hash_pair`).
   - Proves the **Valiant–Vazirani Unique-Witness Isolation Theorem over `𝔽_p`**
     (`bkz_vv_isolation_modP`): for every prime `p`, every nonempty `S ⊆ (Fin m → ZMod p)`, and
     every `k` with `p ^ (k - 1) < 2 * S.card` and `2 * S.card ≤ p ^ k`, at least a `1 / (4 * p)`
     fraction of affine hashes isolate a unique element of `S` (`4 * p * |unique| ≥ |Ω|`),
     together with exact `k`-existence (`bkz_vv_exists_good_dim`) and `t`-trial error amplification
     (`bkz_vv_isolation_amplified`).
4. **Section 4 — Pointwise Randomized Razborov–Smolensky Polynomials for `AC⁰[p]` Circuits:**
   - Constructs an explicit finite tree-shaped seed space `CircuitSeed p r C` and randomized
     `{0, 1}`-valued multilinear polynomial `randCircuitPoly p r C ω : MultilinearPoly (ZMod p) n`
     of degree `≤ (r * (p - 1)) ^ C.depth`.
   - Proves the **Pointwise Smolensky Error Theorem (`bkz_pointwise_smolensky_prob`)**: for *every*
     fixed input `x : Fin n → Bool`, the fraction of seeds `ω` on which `randCircuitPoly` differs
     from `C.eval x` is at most `C.size / p ^ r`.
   - Derives simultaneous family approximation (`bkz_family_pointwise_smolensky`), exact
     deterministic seed existence on any finite domain `X` with `C.size * X.card < p ^ r`
     (`bkz_exact_seed_on_finite_domain`), and majority-boosted `BPP`-style evaluation via
     `PNP.APC1RandomizedComplexity.manyBad_exponential_bound` (`bkz_circuit_majority_boost`).

## Scope Notes

- All finite probability bounds are proved as exact integer inequalities over `Finset.card` and
  `Fintype.card` without real-number rounding or external axioms.
- `BKZArithProof p` is a genuine syntactic sequent calculus extending `V0ModPProof p` with the
  `sWPHP` schema; its soundness theorem uses `Finset.card` (and hence `Classical.choice` via
  Mathlib's `Finset`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKZModularApproximateCountingCore

open scoped BigOperators
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.CompositeModulusPolynomialCore

/-! ## Section 1: BKZ Bounded-Arithmetic Language (`V⁰(p) + sWPHP`) & Soundness -/

/-- Exact arithmetic-term shift helper: returns `t + k` built from `NumTerm.add` and `numConst`. -/
def numAddConst (t : NumTerm) (k : Nat) : NumTerm :=
  .add t (numConst k)

/-- Semantic evaluation of `numAddConst t k`. -/
@[simp] theorem numAddConst_eval (ρ : Nat → Nat) (σ : Nat → Word) (t : NumTerm) (k : Nat) :
    (numAddConst t k).eval ρ σ = t.eval ρ σ + k := by
  dsimp only [numAddConst, NumTerm.eval, NumTerm.evalLen]
  rw [numConst_evalLen]

/-- Two-sorted `Σ^B_0[p]` formula `modP_res p r x bound φ` asserting
`#{x < bound | φ(x)} ≡ r (mod p)`, encoded via `modP_zero` over a padded domain of size
`bound + (p - r % p)` where the extra `(p - r % p)` tail positions are unconditionally true. -/
def modP_res (p r x : Nat) (bound : NumTerm) (φ : SigmaB0ModPForm p) : SigmaB0ModPForm p :=
  let pad := (p - r % p) % p
  .modP_zero x (numAddConst bound pad)
    (.or (.and (.lt (.var x) bound) φ) (.le bound (.var x)))

/-- Exact standard-model semantics of `modP_res p r x bound φ`: for `0 < p` and `x` not occurring
in `bound`, `modP_res` holds iff `#{i < bound | φ(i)} % p = r % p`. -/
theorem satSigmaB0ModP_modP_res {p : Nat} (hp : 0 < p) (r x : Nat) (bound : NumTerm)
    (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word)
    (hx : ∀ v, bound.eval (updateEnv ρ x v) σ = bound.eval ρ σ) :
    satSigmaB0ModP ρ σ (modP_res p r x bound φ) =
      decide (((List.range (bound.eval ρ σ)).countP fun i =>
        satSigmaB0ModP (updateEnv ρ x i) σ φ) % p = r % p) := by
  dsimp only [modP_res, satSigmaB0ModP]
  rw [numAddConst_eval]
  set B := bound.eval ρ σ
  set pad := (p - r % p) % p
  have hsplit : (List.range (B + pad)).countP
      (fun i =>
        (decide (i < bound.eval (updateEnv ρ x i) σ) &&
          satSigmaB0ModP (updateEnv ρ x i) σ φ) ||
        decide (bound.eval (updateEnv ρ x i) σ ≤ i)) =
      ((List.range B).countP fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) + pad := by
    have hrange : List.range (B + pad) = List.range B ++ (List.range pad).map (· + B) := by
      rw [List.range_add]
      congr 1
      apply List.map_congr_left
      intro j _
      omega
    rw [hrange, List.countP_append]
    have hleft : (List.range B).countP
        (fun i =>
          (decide (i < bound.eval (updateEnv ρ x i) σ) &&
            satSigmaB0ModP (updateEnv ρ x i) σ φ) ||
          decide (bound.eval (updateEnv ρ x i) σ ≤ i)) =
        (List.range B).countP (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) := by
      apply List.countP_congr
      intro i hi
      have hiB : i < B := List.mem_range.mp hi
      rw [hx i]
      have h1 : decide (i < B) = true := decide_eq_true hiB
      have h2 : decide (B ≤ i) = false := decide_eq_false (Nat.not_le_of_lt hiB)
      simp [h1, h2]
    have hright : ((List.range pad).map (· + B)).countP
        (fun i =>
          (decide (i < bound.eval (updateEnv ρ x i) σ) &&
            satSigmaB0ModP (updateEnv ρ x i) σ φ) ||
          decide (bound.eval (updateEnv ρ x i) σ ≤ i)) = pad := by
      rw [List.countP_map]
      have hall : ∀ j ∈ List.range pad,
          ((fun i =>
            (decide (i < bound.eval (updateEnv ρ x i) σ) &&
              satSigmaB0ModP (updateEnv ρ x i) σ φ) ||
            decide (bound.eval (updateEnv ρ x i) σ ≤ i)) ∘ (· + B)) j = true := by
        intro j _
        dsimp only [Function.comp_apply]
        rw [hx (j + B)]
        have hge : B ≤ j + B := Nat.le_add_left B j
        simp [decide_eq_true hge]
      rw [List.countP_eq_length.mpr hall, List.length_range]
    rw [hleft, hright]
  have heval_eq : (List.range (B + pad)).countP
      (fun i =>
        (decide ((NumTerm.var x).eval (updateEnv ρ x i) σ <
            bound.eval (updateEnv ρ x i) σ) &&
          satSigmaB0ModP (updateEnv ρ x i) σ φ) ||
        decide (bound.eval (updateEnv ρ x i) σ ≤
            (NumTerm.var x).eval (updateEnv ρ x i) σ)) =
      ((List.range B).countP fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) + pad := by
    have hvar : ∀ i, (NumTerm.var x).eval (updateEnv ρ x i) σ = i := by
      intro i; dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]; simp
    simpa only [hvar] using hsplit
  have hdec : decide (((List.range (B + pad)).countP
      (fun i =>
        (decide ((NumTerm.var x).eval (updateEnv ρ x i) σ <
            bound.eval (updateEnv ρ x i) σ) &&
          satSigmaB0ModP (updateEnv ρ x i) σ φ) ||
        decide (bound.eval (updateEnv ρ x i) σ ≤
            (NumTerm.var x).eval (updateEnv ρ x i) σ))) % p = 0) =
      decide ((((List.range B).countP fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) + pad) % p = 0) :=
    congrArg (fun m => decide (m % p = 0)) heval_eq
  refine Eq.trans hdec ?_
  set c := (List.range B).countP fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hrlt : r % p < p := Nat.mod_lt r hp
  have hclt : c % p < p := Nat.mod_lt c hp
  have hpad : (r % p + pad) % p = 0 := by
    dsimp only [pad]
    by_cases h0 : r % p = 0
    · simp [h0]
    · have hlt : p - r % p < p := Nat.sub_lt hp (Nat.pos_of_ne_zero h0)
      rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' (Nat.le_of_lt hrlt), Nat.mod_self]
  constructor
  · intro h
    have h1 : (c % p + pad) % p = 0 := by
      have hmod : (c % p + pad) % p = (c + pad) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod]
      exact h
    by_cases h0 : r % p = 0
    · have hp0 : pad = 0 := by dsimp only [pad]; simp [h0]
      rw [hp0, Nat.add_zero, Nat.mod_eq_of_lt hclt] at h1
      omega
    · have hlt : p - r % p < p := Nat.sub_lt hp (Nat.pos_of_ne_zero h0)
      have hpeq : pad = p - r % p := Nat.mod_eq_of_lt hlt
      rw [hpeq] at h1
      have hbound : c % p + (p - r % p) < 2 * p := by omega
      have hpos : 0 < c % p + (p - r % p) := by omega
      have hdvd : p ∣ (c % p + (p - r % p)) := Nat.dvd_of_mod_eq_zero h1
      obtain ⟨k, hk⟩ := hdvd
      have hk1 : k = 1 := by
        cases k with
        | zero => simp at hk; omega
        | succ k' =>
            cases k' with
            | zero => rfl
            | succ k'' =>
                have hge : 2 * p ≤ p * (k'' + 1 + 1) := by
                  rw [Nat.mul_comm 2 p]
                  exact Nat.mul_le_mul_left p (by omega : 2 ≤ k'' + 1 + 1)
                omega
      rw [hk1, Nat.mul_one] at hk
      omega
  · intro h
    have hmod : (c + pad) % p = (r % p + pad) % p := by
      calc (c + pad) % p = (c % p + pad % p) % p := Nat.add_mod c pad p
        _ = (r % p + pad % p) % p := by rw [h]
        _ = ((r % p) % p + pad % p) % p := by rw [Nat.mod_mod r p]
        _ = (r % p + pad) % p := (Nat.add_mod (r % p) pad p).symm
    rw [hmod]
    exact hpad

/-- Functional-graph condition in `SigmaB0ModPForm p`: for every `x < a`, there are no two
distinct `y₁, y₂ < b` both related to `x` by `φ(x, y)`. -/
def bkzGraphFunctionalForm (p x y₁ y₂ : Nat) (a b : NumTerm) (φ : SigmaB0ModPForm p) :
    SigmaB0ModPForm p :=
  .bAll x a (.bAll y₁ b (.bAll y₂ b
    (SigmaB0ModPForm.imp
      (.and (φ.substNum y₁ (.var y₁)) (φ.substNum y₁ (.var y₂)))
      (.eq (.var y₁) (.var y₂)))))

/-- Surjectivity condition in `SigmaB0ModPForm p`: every `y < b` has some `x < a` such that
`φ(x, y)` holds. -/
def bkzGraphSurjectiveForm (p x y : Nat) (a b : NumTerm) (φ : SigmaB0ModPForm p) :
    SigmaB0ModPForm p :=
  .bAll y b (.bEx x a φ)

/-- **Two-Sorted Surjective Weak Pigeonhole Formula (`bkzSWPHPForm`):**
given distinct number variables `x, y, y₂` (with `y₂` fresh for `a, b, φ` and `x, y` fresh for
`a, b`), asserts that if `a < b` and `φ(x, y)` is single-valued on `[0, a) × [0, b)`, then
`φ` is not surjective onto `[0, b)` (i.e. `∃ y < b, ∀ x < a, ¬ φ(x, y)`). -/
def bkzSWPHPForm (p x y y₂ : Nat) (a b : NumTerm) (φ : SigmaB0ModPForm p) : SigmaB0ModPForm p :=
  SigmaB0ModPForm.imp
    (.and (.lt a b) (bkzGraphFunctionalForm p x y y₂ a b φ))
    (.bEx y b (.bAll x a (.neg φ)))

/-- Side-condition predicate ensuring that the bound variables `x, y, y₂` of `bkzSWPHPForm` are
pairwise distinct and do not capture free variables of `a, b` (or `y₂` in `φ`). -/
structure BKZSWPHPFresh (x y y₂ : Nat) (a b : NumTerm) {p : Nat} (φ : SigmaB0ModPForm p) : Prop where
  hxy : x ≠ y
  hxy₂ : x ≠ y₂
  hyy₂ : y ≠ y₂
  ha_x : ∀ ρ σ v, a.eval (updateEnv ρ x v) σ = a.eval ρ σ
  ha_y : ∀ ρ σ v, a.eval (updateEnv ρ y v) σ = a.eval ρ σ
  ha_y₂ : ∀ ρ σ v, a.eval (updateEnv ρ y₂ v) σ = a.eval ρ σ
  hb_x : ∀ ρ σ v, b.eval (updateEnv ρ x v) σ = b.eval ρ σ
  hb_y : ∀ ρ σ v, b.eval (updateEnv ρ y v) σ = b.eval ρ σ
  hb_y₂ : ∀ ρ σ v, b.eval (updateEnv ρ y₂ v) σ = b.eval ρ σ
  hφ_y₂ : ∀ ρ σ v, satSigmaB0ModP (updateEnv ρ y₂ v) σ φ = satSigmaB0ModP ρ σ φ

/-- Helper: updating environment twice at distinct variables commutes. -/
private theorem updateEnv_comm (ρ : Nat → Nat) {u v : Nat} (huv : u ≠ v) (a b : Nat) :
    updateEnv (updateEnv ρ u a) v b = updateEnv (updateEnv ρ v b) u a := by
  funext z
  dsimp only [updateEnv]
  by_cases hzv : z = v
  · subst hzv
    simp [huv.symm]
  · by_cases hzu : z = u
    · subst hzu; simp [huv]
    · simp [hzv, hzu]

/-- **Standard-Model Soundness of `bkzSWPHPForm` (`satSigmaB0ModP_bkzSWPHPForm`):**
under `BKZSWPHPFresh`, the `sWPHP` formula for any `Σ^B_0[p]`-definable relation `φ(x, y)` is true
in every two-sorted standard-model environment `(ρ, σ)` by finite pigeonhole cardinality. -/
theorem satSigmaB0ModP_bkzSWPHPForm {p x y y₂ : Nat} {a b : NumTerm} {φ : SigmaB0ModPForm p}
    (hf : BKZSWPHPFresh x y y₂ a b φ) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0ModP ρ σ (bkzSWPHPForm p x y y₂ a b φ) = true := by
  classical
  dsimp only [bkzSWPHPForm, SigmaB0ModPForm.imp, satSigmaB0ModP]
  by_cases hlt : a.eval ρ σ < b.eval ρ σ
  · by_cases hfun : satSigmaB0ModP ρ σ (bkzGraphFunctionalForm p x y y₂ a b φ) = true
    · suffices hex : ∃ j < b.eval ρ σ, ∀ i < a.eval ρ σ,
          satSigmaB0ModP (updateEnv (updateEnv ρ y j) x i) σ φ = false by
        obtain ⟨j, hj, hall⟩ := hex
        simp only [Bool.or_eq_true]
        right
        rw [List.any_eq_true]
        refine ⟨j, List.mem_range.mpr hj, ?_⟩
        rw [List.all_eq_true]
        intro i hi
        rw [hf.ha_y] at hi
        have hi' : i < a.eval ρ σ := List.mem_range.mp hi
        simp [hall i hi']
      -- Extract single-valuedness from `hfun`
      have huniq : ∀ i < a.eval ρ σ, ∀ j₁ < b.eval ρ σ, ∀ j₂ < b.eval ρ σ,
          satSigmaB0ModP (updateEnv (updateEnv ρ x i) y j₁) σ φ = true →
          satSigmaB0ModP (updateEnv (updateEnv ρ x i) y j₂) σ φ = true → j₁ = j₂ := by
        intro i hi j₁ hj₁ j₂ hj₂ h1 h2
        dsimp only [bkzGraphFunctionalForm, satSigmaB0ModP] at hfun
        rw [List.all_eq_true] at hfun
        have hx1 := hfun i (List.mem_range.mpr hi)
        rw [List.all_eq_true] at hx1
        have hy1 := hx1 j₁ (List.mem_range.mpr (by rw [hf.hb_x]; exact hj₁))
        rw [List.all_eq_true] at hy1
        have hy2 := hy1 j₂ (List.mem_range.mpr (by rw [hf.hb_y, hf.hb_x]; exact hj₂))
        dsimp only [SigmaB0ModPForm.imp, satSigmaB0ModP] at hy2
        have hs1 : satSigmaB0ModP
            (updateEnv (updateEnv (updateEnv ρ x i) y j₁) y₂ j₂) σ
            (φ.substNum y (.var y)) = true := by
          rw [satSigmaB0ModP_substNum]
          have hv : (NumTerm.var y).eval
              (updateEnv (updateEnv (updateEnv ρ x i) y j₁) y₂ j₂) σ = j₁ := by
            dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
            simp [hf.hyy₂]
          rw [hv, updateEnv_comm _ hf.hyy₂, updateEnv_self_override, updateEnv_comm _ hf.hyy₂.symm,
            hf.hφ_y₂]
          exact h1
        have hs2 : satSigmaB0ModP
            (updateEnv (updateEnv (updateEnv ρ x i) y j₁) y₂ j₂) σ
            (φ.substNum y (.var y₂)) = true := by
          rw [satSigmaB0ModP_substNum]
          have hv : (NumTerm.var y₂).eval
              (updateEnv (updateEnv (updateEnv ρ x i) y j₁) y₂ j₂) σ = j₂ := by
            dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]; simp
          rw [hv, updateEnv_comm _ hf.hyy₂, updateEnv_self_override, updateEnv_comm _ hf.hyy₂.symm,
            hf.hφ_y₂]
          exact h2
        have hneq : (NumTerm.var y).eval
            (updateEnv (updateEnv (updateEnv ρ x i) y j₁) y₂ j₂) σ = j₁ := by
          dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
          simp [hf.hyy₂]
        have hneq2 : (NumTerm.var y₂).eval
            (updateEnv (updateEnv (updateEnv ρ x i) y j₁) y₂ j₂) σ = j₂ := by
          dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]; simp
        rw [hs1, hs2, hneq, hneq2] at hy2
        simpa using hy2
      -- Suppose every `j < b` is hit by some `i < a`; derive contradiction via `Finset.card`.
      by_contra hno
      push Not at hno
      have hcov : ∀ j : Fin (b.eval ρ σ), ∃ i : Fin (a.eval ρ σ),
          satSigmaB0ModP (updateEnv (updateEnv ρ x i.val) y j.val) σ φ = true := by
        intro j
        obtain ⟨i, hi, hne⟩ := hno j.val j.isLt
        have htrue : satSigmaB0ModP (updateEnv (updateEnv ρ y j.val) x i) σ φ = true :=
          Bool.eq_true_of_not_eq_false hne
        rw [updateEnv_comm ρ hf.hxy.symm] at htrue
        exact ⟨⟨i, hi⟩, htrue⟩
      choose g hg using hcov
      have hinj : Function.Injective g := by
        intro j₁ j₂ heq
        have h1 := hg j₁
        have h2 := hg j₂
        rw [heq] at h1
        exact Fin.ext (huniq (g j₂).val (g j₂).isLt j₁.val j₁.isLt j₂.val j₂.isLt h1 h2)
      have hcard := Fintype.card_le_of_injective g hinj
      simp only [Fintype.card_fin] at hcard
      omega
    · have hfalse : satSigmaB0ModP ρ σ (bkzGraphFunctionalForm p x y y₂ a b φ) = false :=
        Bool.eq_false_iff.mpr hfun
      simp [hfalse]
  · have hfalse : decide (a.eval ρ σ < b.eval ρ σ) = false := decide_eq_false hlt
    simp [hfalse]
where
  updateEnv_self_override (ρ : Nat → Nat) (v a b : Nat) :
      updateEnv (updateEnv ρ v a) v b = updateEnv ρ v b := by
    funext z
    dsimp only [updateEnv]
    split_ifs <;> rfl

/-- **BKZ Modular Bounded-Arithmetic Sequent Calculus (`BKZArithProof p Γ Δ`):**
extends `V0ModPProof p` (two-sorted `V⁰(p)` with `Σ^B_0[p]`-`IND` and `MOD_p` counting axioms)
with the surjective weak pigeonhole axiom schema `sWPHP(Σ^B_0[p])` (`bkzSWPHPForm`). -/
inductive BKZArithProof (p : Nat) :
    List (SigmaB0ModPForm p) → List (SigmaB0ModPForm p) → Type where
  | ofV0ModP {Γ Δ} : V0ModPProof p Γ Δ → BKZArithProof p Γ Δ
  | sWPHP (x y y₂ : Nat) (a b : NumTerm) (φ : SigmaB0ModPForm p)
      (hf : BKZSWPHPFresh x y y₂ a b φ) :
      BKZArithProof p [] [bkzSWPHPForm p x y y₂ a b φ]
  | weakL {Γ Δ} (φ : SigmaB0ModPForm p) : BKZArithProof p Γ Δ → BKZArithProof p (φ :: Γ) Δ
  | weakR {Γ Δ} (φ : SigmaB0ModPForm p) : BKZArithProof p Γ Δ → BKZArithProof p Γ (φ :: Δ)
  | contrL {Γ Δ} (φ : SigmaB0ModPForm p) :
      BKZArithProof p (φ :: φ :: Γ) Δ → BKZArithProof p (φ :: Γ) Δ
  | contrR {Γ Δ} (φ : SigmaB0ModPForm p) :
      BKZArithProof p Γ (φ :: φ :: Δ) → BKZArithProof p Γ (φ :: Δ)
  | exchL {Γ₁ Γ₂ Δ} (φ ψ : SigmaB0ModPForm p) :
      BKZArithProof p (Γ₁ ++ φ :: ψ :: Γ₂) Δ → BKZArithProof p (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {Γ Δ₁ Δ₂} (φ ψ : SigmaB0ModPForm p) :
      BKZArithProof p Γ (Δ₁ ++ φ :: ψ :: Δ₂) → BKZArithProof p Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | cut {Γ Δ} (φ : SigmaB0ModPForm p) :
      BKZArithProof p Γ (φ :: Δ) → BKZArithProof p (φ :: Γ) Δ → BKZArithProof p Γ Δ

/-- Faithful syntactic embedding `V⁰(p) ⊆ V⁰(p) + sWPHP`. -/
def v0ModP_to_bkzArith {p : Nat} {Γ Δ : List (SigmaB0ModPForm p)}
    (π : V0ModPProof p Γ Δ) : BKZArithProof p Γ Δ :=
  .ofV0ModP π

/-- **Soundness of `BKZArithProof p` (`bkzArith_sound`):** every sequent derivable in
`V⁰(p) + sWPHP(Σ^B_0[p])` holds in every two-sorted standard-model assignment `(ρ, σ)` for `p ≥ 2`
(in fact for all `p ≥ 1`). -/
theorem bkzArith_sound {p : Nat} (_hp : 0 < p) {Γ Δ : List (SigmaB0ModPForm p)}
    (π : BKZArithProof p Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word),
      (∀ γ ∈ Γ, satSigmaB0ModP ρ σ γ = true) →
      ∃ δ ∈ Δ, satSigmaB0ModP ρ σ δ = true := by
  induction π with
  | ofV0ModP pr =>
      intro ρ σ hΓ
      exact v0ModP_sound pr ρ σ hΓ
  | sWPHP x y y₂ a b φ hf =>
      intro ρ σ _
      exact ⟨bkzSWPHPForm p x y y₂ a b φ, List.mem_singleton.mpr rfl,
        satSigmaB0ModP_bkzSWPHPForm hf ρ σ⟩
  | weakL φ _ ih =>
      intro ρ σ hΓ
      exact ih ρ σ fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
  | weakR φ _ ih =>
      intro ρ σ hΓ
      obtain ⟨δ, hδ, ht⟩ := ih ρ σ hΓ
      exact ⟨δ, List.mem_cons_of_mem _ hδ, ht⟩
  | contrL φ _ ih =>
      intro ρ σ hΓ
      refine ih ρ σ fun γ hγ => ?_
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · exact hΓ _ List.mem_cons_self
      · exact hΓ γ hγ'
  | contrR φ _ ih =>
      intro ρ σ hΓ
      obtain ⟨δ, hδ, ht⟩ := ih ρ σ hΓ
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · exact ⟨_, List.mem_cons_self, ht⟩
      · exact ⟨δ, hδ', ht⟩
  | exchL φ ψ _ ih =>
      intro ρ σ hΓ
      refine ih ρ σ fun γ hγ => hΓ γ ?_
      simp only [List.mem_append, List.mem_cons] at hγ ⊢
      rcases hγ with h1 | rfl | rfl | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr h2))
  | exchR φ ψ _ ih =>
      intro ρ σ hΓ
      obtain ⟨δ, hδ, ht⟩ := ih ρ σ hΓ
      refine ⟨δ, ?_, ht⟩
      simp only [List.mem_append, List.mem_cons] at hδ ⊢
      rcases hδ with h1 | rfl | rfl | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr h2))
  | cut φ _ _ ih1 ih2 =>
      intro ρ σ hΓ
      obtain ⟨δ, hδ, ht⟩ := ih1 ρ σ hΓ
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · refine ih2 ρ σ fun γ hγ => ?_
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · exact ht
        · exact hΓ γ hγ'
      · exact ⟨δ, hδ', ht⟩

/-- **Consistency of `V⁰(p) + sWPHP` (`bkzArith_consistent`):** the empty sequent `⊢` is not
derivable in `BKZArithProof p` for any `p ≥ 1`. -/
theorem bkzArith_consistent {p : Nat} (hp : 0 < p) :
    IsEmpty (BKZArithProof p [] []) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨δ, hδ, _⟩ := bkzArith_sound hp π (fun _ => 0) (fun _ => []) (fun _ h => by cases h)
  cases hδ

/-! ## Section 2: Modular Approximate Counting & Jeřábek `dWPHP` Bridge -/

/-- The finite subset of `[0, N)` defined by a `Σ^B_0[p]` formula `φ(x)` under `(ρ, σ)`. -/
def modPFinset {p : Nat} (x N : Nat) (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word) :
    Finset Nat :=
  (Finset.range N).filter fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ = true

/-- Membership characterization for `modPFinset`. -/
theorem mem_modPFinset {p : Nat} (x N : Nat) (φ : SigmaB0ModPForm p) (ρ : Nat → Nat)
    (σ : Nat → Word) {i : Nat} :
    i ∈ modPFinset x N φ ρ σ ↔ i < N ∧ satSigmaB0ModP (updateEnv ρ x i) σ φ = true := by
  simp [modPFinset]

/-- Cardinality of `modPFinset` equals the `List.range` count used in `satSigmaB0ModP`. -/
theorem card_modPFinset_eq_countP {p : Nat} (x N : Nat) (φ : SigmaB0ModPForm p)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (modPFinset x N φ ρ σ).card =
      (List.range N).countP (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) := by
  induction N with
  | zero => simp [modPFinset]
  | succ N ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton]
      dsimp only [modPFinset] at ih ⊢
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : satSigmaB0ModP (updateEnv ρ x N) σ φ = true
      · have hnot : N ∉ (Finset.range N).filter
            (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ = true) := by
          simp
        simp [h, Finset.card_insert_of_notMem hnot, ih]
      · have hf : satSigmaB0ModP (updateEnv ρ x N) σ φ = false := Bool.eq_false_iff.mpr h
        simp [hf, ih]

/-- **Approximate Counting Existence for `Σ^B_0[p]` Sets (`bkz_modP_approxCard_exists`):**
every `Σ^B_0[p]`-definable set `X = modPFinset x N φ ρ σ` admits a Jeřábek `ApproxCard` surjection
certificate at every positive error denominator `m > 0` whose reported approximate count `s`
satisfies `s * (m - 1) ≤ |X| * m` and `|X| * m ≤ s * (m + 1)`. -/
theorem bkz_modP_approxCard_exists {p : Nat} (x N m : Nat) (hm : 0 < m)
    (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∃ s : Nat, ApproxCard (modPFinset x N φ ρ σ) s m ∧
      s * (m - 1) ≤ (modPFinset x N φ ρ σ).card * m ∧
      (modPFinset x N φ ρ σ).card * m ≤ s * (m + 1) := by
  obtain ⟨s, happrox⟩ := approx_counting_existence_and_consistency.1 (modPFinset x N φ ρ σ) m hm
  have hbounds := approx_counting_existence_and_consistency.2.1 (modPFinset x N φ ρ σ) s m hm happrox
  exact ⟨s, happrox, hbounds.1, hbounds.2⟩

/-- **`sWPHP` / `dWPHP` Refutation of Overcounting Certificates for `Σ^B_0[p]` Sets
(`bkz_sWPHP_refutes_overcount`):** if `X = modPFinset x N φ ρ σ` is certified to have size `≤ a`
and simultaneously certified to have size `≥ b` with `a < b`, then the exact surjection
composition violates `dWPHP` and is impossible. -/
theorem bkz_sWPHP_refutes_overcount {p : Nat} (x N a b : Nat) (hab : a < b)
    (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word) :
    ¬ (CountLe (modPFinset x N φ ρ σ) (Finset.range a) 1 0 ∧
       CountLe (Finset.range b) (modPFinset x N φ ρ σ) 1 0) := by
  rintro ⟨h1, h2⟩
  have h1' := (countLe_iff (X := modPFinset x N φ ρ σ) (Y := Finset.range a) (v := 1) (e := 0)).mp h1
  have h2' := (countLe_iff (X := Finset.range b) (Y := modPFinset x N φ ρ σ) (v := 1) (e := 0)).mp h2
  simp only [Finset.card_range, Nat.mul_one, Nat.add_zero] at h1' h2'
  omega

/-- **Stretch Amplification for Modular Approximate Counting (`bkz_sWPHP_stretch_amplification`):**
combining Jeřábek's `iterStretch` and `prodStretch` with `dWPHP`, any `dWPHP` witness for a
`2^m`-stretch (resp. `1 + 1/k`-stretch) map transfers constructively to a `2`-stretch (resp.
weak-stretch) witness, powering `sWPHP`-based error reduction in BKZ. -/
theorem bkz_sWPHP_stretch_amplification :
    (∀ (m a : Nat) (f : Nat → Nat),
      (∃ y, DWPHPWitness (iterStretch f a m) a (2 ^ m * a) y) →
      ∃ y, DWPHPWitness f a (2 * a) y) ∧
    (∀ (k a b : Nat) (f : Nat → Nat), 1 ≤ k → (k + 1) * a ≤ k * b →
      (∃ y, DWPHPWitness (prodStretch f a b k) (a ^ k) (2 * a ^ k) y) →
      ∃ y, DWPHPWitness f a b y) := by
  refine ⟨fun m a f h => dwphp_of_iterStretch_witness h, fun k a b f hk hstretch ⟨y, hy⟩ => ?_⟩
  by_contra hno
  have honto : MapsOnto f a b := by
    by_contra hnot
    exact hno (witness_of_not_mapsOnto hnot)
  exact not_mapsOnto_of_witness hy (mapsOnto_prodStretch_double hk hstretch honto)

/-! ## Section 3: Exact `𝔽_p` Linear Hashing & Valiant–Vazirani Isolation over `ZMod p` -/

section FpHashingAndIsolation

variable {p : Nat} [Fact p.Prime]

/-- Exact finite-combinatorial uniformity of inner products over `ZMod p`: for any nonzero vector
`v : Fin M → ZMod p` (`v j₀ ≠ 0`) and any target residue `r : ZMod p`, exactly a `1 / p` fraction
of vectors `u : Fin M → ZMod p` satisfy `∑ j, u j * v j = r`. -/
theorem card_inner_eq_residue {M : Nat} (v : Fin M → ZMod p) (j₀ : Fin M) (hj₀ : v j₀ ≠ 0)
    (r : ZMod p) :
    p * (Finset.univ.filter fun u : Fin M → ZMod p => ∑ j : Fin M, u j * v j = r).card =
      Fintype.card (Fin M → ZMod p) := by
  classical
  have hsub_sum : ∀ g : Fin M → ZMod p,
      (∑ k : { j : Fin M // j ≠ j₀ }, g k.1) = ∑ j ∈ Finset.univ.erase j₀, g j := by
    intro g
    refine Finset.sum_bij (fun k _ => k.1)
      (fun k _ => Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  let e : { u : Fin M → ZMod p // ∑ j : Fin M, u j * v j = r } ≃
      ({ j : Fin M // j ≠ j₀ } → ZMod p) :=
    { toFun := fun u j => u.1 j.1
      invFun := fun f =>
        ⟨fun j => if h : j = j₀ then
            (r - ∑ k : { j : Fin M // j ≠ j₀ }, f k * v k.1) * (v j₀)⁻¹
          else f ⟨j, h⟩, by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          simp only [↓reduceDIte]
          have hmul : (r - ∑ k : { j : Fin M // j ≠ j₀ }, f k * v k.1) * (v j₀)⁻¹ * v j₀ =
              r - ∑ k : { j : Fin M // j ≠ j₀ }, f k * v k.1 := by
            rw [mul_assoc, inv_mul_cancel₀ hj₀, mul_one]
          rw [hmul]
          have herase : (∑ j ∈ Finset.univ.erase j₀,
              (if h : j = j₀ then
                (r - ∑ k : { j : Fin M // j ≠ j₀ }, f k * v k.1) * (v j₀)⁻¹
              else f ⟨j, h⟩) * v j) =
              ∑ k : { j : Fin M // j ≠ j₀ }, f k * v k.1 := by
            rw [← hsub_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [k.2]
          rw [herase, sub_add_cancel]⟩
      left_inv := fun u => by
        ext j
        by_cases hj : j = j₀
        · subst j
          simp only [↓reduceDIte]
          have hu := u.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← hsub_sum (fun k => u.1 k * v k)] at hu
          have hsub : u.1 j₀ * v j₀ = r - ∑ k : { j : Fin M // j ≠ j₀ }, u.1 k.1 * v k.1 :=
            eq_sub_of_add_eq hu
          rw [← hsub, mul_assoc, mul_inv_cancel₀ hj₀, mul_one]
        · simp [hj]
      right_inv := fun f => by
        ext k
        simp [k.2] }
  have hcard_filt :
      (Finset.univ.filter fun u : Fin M → ZMod p => ∑ j : Fin M, u j * v j = r).card =
      Fintype.card { u : Fin M → ZMod p // ∑ j : Fin M, u j * v j = r } :=
    (Fintype.card_subtype _).symm
  rw [hcard_filt, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, ZMod.card p,
    Fintype.card_fin]
  have hcard_ne : Fintype.card { j : Fin M // j ≠ j₀ } = M - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [hcard_ne]
  have hM : 1 ≤ M := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt)
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hM]

/-- Exact `r`-row linear-combination hashing over `ZMod p`: for any nonzero vector `v` and any
target vector `c : Fin r → ZMod p`, exactly a `p^{-r}` fraction of matrices `A` satisfy `A v = c`. -/
theorem card_matrix_mulVec_eq {r M : Nat} (v : Fin M → ZMod p) (j₀ : Fin M) (hj₀ : v j₀ ≠ 0)
    (c : Fin r → ZMod p) :
    p ^ r * (Finset.univ.filter fun A : Fin r → Fin M → ZMod p =>
        ∀ t : Fin r, ∑ j : Fin M, A t j * v j = c t).card =
      Fintype.card (Fin r → Fin M → ZMod p) := by
  classical
  let e : { A : Fin r → Fin M → ZMod p // ∀ t : Fin r, ∑ j : Fin M, A t j * v j = c t } ≃
      ((t : Fin r) → { u : Fin M → ZMod p // ∑ j : Fin M, u j * v j = c t }) :=
    { toFun := fun A t => ⟨A.1 t, A.2 t⟩
      invFun := fun f => ⟨fun t => (f t).1, fun t => (f t).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_filt : (Finset.univ.filter fun A : Fin r → Fin M → ZMod p =>
      ∀ t : Fin r, ∑ j : Fin M, A t j * v j = c t).card =
      Fintype.card { A : Fin r → Fin M → ZMod p //
        ∀ t : Fin r, ∑ j : Fin M, A t j * v j = c t } :=
    (Fintype.card_subtype _).symm
  rw [hcard_filt, Fintype.card_congr e, Fintype.card_pi]
  have hprod : p ^ r * ∏ t : Fin r,
      Fintype.card { u : Fin M → ZMod p // ∑ j : Fin M, u j * v j = c t } =
      ∏ t : Fin r, (p * Fintype.card { u : Fin M → ZMod p // ∑ j : Fin M, u j * v j = c t }) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  have hterm : ∀ t : Fin r,
      p * Fintype.card { u : Fin M → ZMod p // ∑ j : Fin M, u j * v j = c t } =
        Fintype.card (Fin M → ZMod p) := fun t => by
    rw [Fintype.card_subtype]
    exact card_inner_eq_residue v j₀ hj₀ (c t)
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun]

/-- `r`-row randomized `OR`-to-`MOD_p` hash evaluator on a Boolean vector `v : Fin M → Bool`:
returns `true` iff at least one of the `r` random `ZMod p`-linear combinations is nonzero. -/
def bkzOrHashEval {r M : Nat} (A : Fin r → Fin M → ZMod p) (v : Fin M → Bool) : Bool :=
  (List.finRange r).any fun t =>
    decide ((∑ j : Fin M, A t j * MultilinearPoly.boolToRing (R := ZMod p) (v j)) ≠ 0)

/-- **One-Sided Zero-False-Positive Guarantee (`bkz_or_hash_zero_false_pos`):**
if `OR(v) = false` (all entries are `false`), then `bkzOrHashEval A v = false` for *every* matrix
`A`. -/
theorem bkz_or_hash_zero_false_pos {r M : Nat} (A : Fin r → Fin M → ZMod p)
    (v : Fin M → Bool) (hv : ∀ j, v j = false) :
    bkzOrHashEval (p := p) A v = false := by
  dsimp only [bkzOrHashEval]
  rw [List.any_eq_false]
  intro t _
  have hsum : (∑ j : Fin M, A t j * MultilinearPoly.boolToRing (R := ZMod p) (v j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hv j, MultilinearPoly.boolToRing]
  simp [hsum]

/-- **Exact False-Negative Count for `OR`-to-`MOD_p` Hashing (`bkz_or_hash_exact_false_neg`):**
if `OR(v) = true` (`∃ j₀, v j₀ = true`), then `bkzOrHashEval A v = false` on *exactly* a
`p^{-r}` fraction of all `r × M` matrices `A` over `ZMod p`. -/
theorem bkz_or_hash_exact_false_neg {r M : Nat} (v : Fin M → Bool) (j₀ : Fin M)
    (hj₀ : v j₀ = true) :
    p ^ r * (Finset.univ.filter fun A : Fin r → Fin M → ZMod p =>
        bkzOrHashEval (p := p) A v = false).card =
      Fintype.card (Fin r → Fin M → ZMod p) := by
  classical
  have hfilt : (Finset.univ.filter fun A : Fin r → Fin M → ZMod p =>
      bkzOrHashEval (p := p) A v = false) =
      Finset.univ.filter fun A : Fin r → Fin M → ZMod p =>
        ∀ t : Fin r, ∑ j : Fin M, A t j * MultilinearPoly.boolToRing (R := ZMod p) (v j) = 0 := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bkzOrHashEval, List.any_eq_false,
      List.mem_finRange, true_implies, decide_eq_true_eq, not_not]
  rw [hfilt]
  have hvj : MultilinearPoly.boolToRing (R := ZMod p) (v j₀) ≠ 0 := by
    simp [hj₀, MultilinearPoly.boolToRing]
  exact card_matrix_mulVec_eq (fun j => MultilinearPoly.boolToRing (R := ZMod p) (v j)) j₀ hvj
    (fun _ => 0)

/-- Finite space of affine linear hash functions `h(x) = A x + b` from `(Fin m → ZMod p)` to
`(Fin k → ZMod p)`. -/
abbrev AffineHashSpace (p m k : Nat) := (Fin k → Fin m → ZMod p) × (Fin k → ZMod p)

/-- Evaluate an affine hash `(A, b) : AffineHashSpace p m k` at `x : Fin m → ZMod p`. -/
def affineHashEval {m k : Nat} (h : AffineHashSpace p m k) (x : Fin m → ZMod p) :
    Fin k → ZMod p :=
  fun t => (∑ j : Fin m, h.1 t j * x j) + h.2 t

/-- **Single-Point Uniformity of Affine Hashing (`card_affine_hash_single`):**
for any point `x` and target `c`, exactly a `p^{-k}` fraction of affine hashes map `x` to `c`. -/
theorem card_affine_hash_single {m k : Nat} (x : Fin m → ZMod p) (c : Fin k → ZMod p) :
    p ^ k * (Finset.univ.filter fun h : AffineHashSpace p m k =>
        affineHashEval h x = c).card =
      Fintype.card (AffineHashSpace p m k) := by
  classical
  let e : { h : AffineHashSpace p m k // affineHashEval h x = c } ≃
      (Fin k → Fin m → ZMod p) :=
    { toFun := fun h => h.1.1
      invFun := fun A =>
        ⟨(A, fun t => c t - ∑ j : Fin m, A t j * x j), by
          ext t; simp [affineHashEval]⟩
      left_inv := fun h => by
        apply Subtype.ext
        rcases h with ⟨⟨A, b⟩, hab⟩
        apply Prod.ext
        · rfl
        · ext t
          have ht := congrFun hab t
          dsimp only [affineHashEval] at ht
          exact (eq_sub_of_add_eq' ht).symm
      right_inv := fun _ => rfl }
  have hcard : (Finset.univ.filter fun h : AffineHashSpace p m k =>
      affineHashEval h x = c).card =
      Fintype.card { h : AffineHashSpace p m k // affineHashEval h x = c } :=
    (Fintype.card_subtype _).symm
  rw [hcard, Fintype.card_congr e, Fintype.card_prod]
  have hb : Fintype.card (Fin k → ZMod p) = p ^ k := by
    rw [Fintype.card_fun, ZMod.card p, Fintype.card_fin]
  rw [hb, mul_comm]

/-- **Exact Pairwise Independence of Affine Hashing (`card_affine_hash_pair`):**
for any two distinct points `x ≠ y` in `Fin m → ZMod p` and any targets `c₁, c₂`, exactly a
`p^{-2k}` fraction of affine hashes satisfy both `h(x) = c₁` and `h(y) = c₂`. -/
theorem card_affine_hash_pair {m k : Nat} {x y : Fin m → ZMod p} (hne : x ≠ y)
    (c₁ c₂ : Fin k → ZMod p) :
    p ^ (2 * k) * (Finset.univ.filter fun h : AffineHashSpace p m k =>
        affineHashEval h x = c₁ ∧ affineHashEval h y = c₂).card =
      Fintype.card (AffineHashSpace p m k) := by
  classical
  have hex : ∃ j₀ : Fin m, x j₀ - y j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext j
    exact sub_eq_zero.mp (hall j)
  obtain ⟨j₀, hj₀⟩ := hex
  let e : { h : AffineHashSpace p m k //
        affineHashEval h x = c₁ ∧ affineHashEval h y = c₂ } ≃
      { A : Fin k → Fin m → ZMod p //
        ∀ t : Fin k, ∑ j : Fin m, A t j * (x j - y j) = c₁ t - c₂ t } :=
    { toFun := fun h => ⟨h.1.1, fun t => by
        have h1 := congrFun h.2.1 t
        have h2 := congrFun h.2.2 t
        dsimp only [affineHashEval] at h1 h2
        have hsub : ((∑ j : Fin m, h.1.1 t j * x j) + h.1.2 t) -
            ((∑ j : Fin m, h.1.1 t j * y j) + h.1.2 t) = c₁ t - c₂ t := by rw [h1, h2]
        have hsum : ∑ j : Fin m, h.1.1 t j * (x j - y j) =
            (∑ j : Fin m, h.1.1 t j * x j) - ∑ j : Fin m, h.1.1 t j * y j := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hsum]
        simpa using hsub⟩
      invFun := fun A =>
        ⟨(A.1, fun t => c₂ t - ∑ j : Fin m, A.1 t j * y j), ⟨by
          ext t
          dsimp only [affineHashEval]
          have hA := A.2 t
          have hsum : ∑ j : Fin m, A.1 t j * (x j - y j) =
              (∑ j : Fin m, A.1 t j * x j) - ∑ j : Fin m, A.1 t j * y j := by
            simp only [mul_sub, Finset.sum_sub_distrib]
          rw [hsum] at hA
          linear_combination hA, by
          ext t; simp [affineHashEval]⟩⟩
      left_inv := fun h => by
        apply Subtype.ext
        rcases h with ⟨⟨A, b⟩, h1, h2⟩
        apply Prod.ext
        · rfl
        · ext t
          have ht := congrFun h2 t
          dsimp only [affineHashEval] at ht
          exact (eq_sub_of_add_eq' ht).symm
      right_inv := fun _ => rfl }
  have hcard : (Finset.univ.filter fun h : AffineHashSpace p m k =>
      affineHashEval h x = c₁ ∧ affineHashEval h y = c₂).card =
      Fintype.card { h : AffineHashSpace p m k //
        affineHashEval h x = c₁ ∧ affineHashEval h y = c₂ } :=
    (Fintype.card_subtype _).symm
  rw [hcard, Fintype.card_congr e]
  have hmat := card_matrix_mulVec_eq (p := p) (fun j => x j - y j) j₀ hj₀ (fun t => c₁ t - c₂ t)
  rw [Fintype.card_subtype]
  have h2k : p ^ (2 * k) = p ^ k * p ^ k := by rw [two_mul, pow_add]
  have hprod : Fintype.card (AffineHashSpace p m k) =
      p ^ k * Fintype.card (Fin k → Fin m → ZMod p) := by
    have h2 : Fintype.card (Fin k → ZMod p) = p ^ k := by
      rw [Fintype.card_fun, ZMod.card p, Fintype.card_fin]
    rw [Fintype.card_prod, h2, mul_comm]
  rw [h2k, mul_assoc, hmat, hprod]

/-- Elementary Bonferroni inequality in `ℕ`: for every `c : ℕ`, `c ≤ [c = 1] + c * (c - 1)`. -/
private theorem nat_bonferroni_unique (c : Nat) :
    c ≤ (if c = 1 then 1 else 0) + c * (c - 1) := by
  cases c with
  | zero => simp
  | succ c' =>
      cases c' with
      | zero => simp
      | succ c'' =>
          have h2 : 1 ≤ c'' + 1 := Nat.succ_le_succ (Nat.zero_le c'')
          have h3 : c'' + 2 ≤ (c'' + 2) * (c'' + 1) := Nat.le_mul_of_pos_right _ h2
          simp only [Nat.add_eq_left, Nat.add_sub_cancel]
          exact Nat.le_trans h3 (Nat.le_add_left _ _)

/-- **Exact Bonferroni Unique-Witness Lower Bound (`bkz_vv_bonferroni_bound`):**
for any subset `S : Finset (Fin m → ZMod p)` and dimension `k`, the number of affine hashes
`h : AffineHashSpace p m k` isolating a unique element of `S` (`|{x ∈ S | h(x) = 0}| = 1`)
satisfies `p ^ (2 * k) * |unique| + S.card * (S.card - 1) * |Ω| ≥ S.card * p ^ k * |Ω|`. -/
theorem bkz_vv_bonferroni_bound {m k : Nat} (S : Finset (Fin m → ZMod p)) :
    S.card * p ^ k * Fintype.card (AffineHashSpace p m k) ≤
      p ^ (2 * k) * (Finset.univ.filter fun h : AffineHashSpace p m k =>
        (S.filter fun x => affineHashEval h x = 0).card = 1).card +
      S.card * (S.card - 1) * Fintype.card (AffineHashSpace p m k) := by
  classical
  let hit : AffineHashSpace p m k → Finset (Fin m → ZMod p) :=
    fun h => S.filter fun x => affineHashEval h x = 0
  have hsum1 : p ^ k * ∑ h : AffineHashSpace p m k, (hit h).card =
      S.card * Fintype.card (AffineHashSpace p m k) := by
    have hswap : ∑ h : AffineHashSpace p m k, (hit h).card =
        ∑ x ∈ S, (Finset.univ.filter fun h : AffineHashSpace p m k =>
          affineHashEval h x = 0).card := by
      simp only [hit, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ x ∈ S, p ^ k * (Finset.univ.filter fun h : AffineHashSpace p m k =>
            affineHashEval h x = 0).card
          = ∑ _x ∈ S, Fintype.card (AffineHashSpace p m k) :=
            Finset.sum_congr rfl fun x _ => card_affine_hash_single x 0
      _ = S.card * Fintype.card (AffineHashSpace p m k) := by
            rw [Finset.sum_const, smul_eq_mul]
  have hsum2 : p ^ (2 * k) * ∑ h : AffineHashSpace p m k, (hit h).card * ((hit h).card - 1) =
      S.card * (S.card - 1) * Fintype.card (AffineHashSpace p m k) := by
    have hpair_card : ∀ h : AffineHashSpace p m k,
        (hit h).card * ((hit h).card - 1) =
          (S.offDiag.filter fun q => affineHashEval h q.1 = 0 ∧ affineHashEval h q.2 = 0).card := by
      intro h
      have hoff : (hit h).offDiag =
          S.offDiag.filter fun q => affineHashEval h q.1 = 0 ∧ affineHashEval h q.2 = 0 := by
        ext ⟨x, y⟩
        simp only [Finset.mem_offDiag, Finset.mem_filter, hit]
        tauto
      rw [← hoff, Finset.offDiag_card]
      cases (hit h).card with
      | zero => simp
      | succ c =>
          have hsq : (c + 1) * (c + 1) - (c + 1) = (c + 1) * c := by
            rw [Nat.mul_succ, Nat.add_sub_cancel]
          simpa using hsq.symm
    have hswap : ∑ h : AffineHashSpace p m k, (hit h).card * ((hit h).card - 1) =
        ∑ q ∈ S.offDiag, (Finset.univ.filter fun h : AffineHashSpace p m k =>
          affineHashEval h q.1 = 0 ∧ affineHashEval h q.2 = 0).card := by
      simp only [hpair_card, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ q ∈ S.offDiag, p ^ (2 * k) * (Finset.univ.filter fun h : AffineHashSpace p m k =>
            affineHashEval h q.1 = 0 ∧ affineHashEval h q.2 = 0).card
          = ∑ _q ∈ S.offDiag, Fintype.card (AffineHashSpace p m k) :=
            Finset.sum_congr rfl fun q hq =>
              card_affine_hash_pair (Finset.mem_offDiag.mp hq).2.2 0 0
      _ = S.offDiag.card * Fintype.card (AffineHashSpace p m k) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = S.card * (S.card - 1) * Fintype.card (AffineHashSpace p m k) := by
            rw [Finset.offDiag_card]
            cases S.card with
            | zero => simp
            | succ c =>
                have hsq : (c + 1) * (c + 1) - (c + 1) = (c + 1) * c := by
                  rw [Nat.mul_succ, Nat.add_sub_cancel]
                simp [hsq]
  have hpoint : ∑ h : AffineHashSpace p m k, (hit h).card ≤
      (Finset.univ.filter fun h : AffineHashSpace p m k => (hit h).card = 1).card +
      ∑ h : AffineHashSpace p m k, (hit h).card * ((hit h).card - 1) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun h _ => nat_bonferroni_unique (hit h).card
  have h2k : p ^ (2 * k) = p ^ k * p ^ k := by rw [two_mul, pow_add]
  have hmul := Nat.mul_le_mul_left (p ^ (2 * k)) hpoint
  rw [Nat.mul_add, hsum2] at hmul
  have hlhs : p ^ (2 * k) * ∑ h : AffineHashSpace p m k, (hit h).card =
      S.card * p ^ k * Fintype.card (AffineHashSpace p m k) := by
    rw [h2k, mul_assoc, hsum1]
    ring
  simpa only [hlhs] using hmul

/-- **Valiant–Vazirani Unique-Witness Isolation over `ZMod p` (`bkz_vv_isolation_modP`):**
for any prime `p`, nonempty set `S ⊆ (Fin m → ZMod p)`, and hash dimension `k ≥ 1` bracketed by
`p ^ (k - 1) < 2 * S.card ≤ p ^ k`, at least a `1 / (4 * p)` fraction of affine hashes isolate a
unique element of `S`. -/
theorem bkz_vv_isolation_modP {m k : Nat} (hk : 1 ≤ k) (S : Finset (Fin m → ZMod p))
    (hlo : p ^ (k - 1) < 2 * S.card) (hhi : 2 * S.card ≤ p ^ k) :
    Fintype.card (AffineHashSpace p m k) ≤
      4 * p * (Finset.univ.filter fun h : AffineHashSpace p m k =>
        (S.filter fun x => affineHashEval h x = 0).card = 1).card := by
  have hbon := bkz_vv_bonferroni_bound (p := p) (k := k) S
  set U := (Finset.univ.filter fun h : AffineHashSpace p m k =>
      (S.filter fun x => affineHashEval h x = 0).card = 1).card
  set Ω := Fintype.card (AffineHashSpace p m k)
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
  have hpk_eq : p * p ^ (k - 1) = p ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hS_pos : 1 ≤ S.card := by
    have : 0 < p ^ (k - 1) := pow_pos hp_pos (k - 1)
    omega
  have hdiff : S.card * (p ^ k - S.card) ≤ p ^ (2 * k) * U / Ω ∨
      S.card * (p ^ k - S.card) * Ω ≤ p ^ (2 * k) * U := by
    right
    have h1 : S.card * (S.card - 1) ≤ S.card * S.card :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : S.card * (p ^ k - S.card) * Ω + S.card * S.card * Ω = S.card * p ^ k * Ω := by
      have : S.card * (p ^ k - S.card) + S.card * S.card = S.card * p ^ k := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : S.card ≤ p ^ k)]
      rw [← Nat.add_mul, this]
    have h3 : S.card * (S.card - 1) * Ω ≤ S.card * S.card * Ω :=
      Nat.mul_le_mul_right Ω h1
    omega
  have hstep : S.card * (p ^ k - S.card) * Ω ≤ p ^ (2 * k) * U := by
    rcases hdiff with _ | h
    · have h1 : S.card * (S.card - 1) * Ω ≤ S.card * S.card * Ω :=
        Nat.mul_le_mul_right Ω (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have h2 : S.card * (p ^ k - S.card) * Ω + S.card * S.card * Ω = S.card * p ^ k * Ω := by
        have : S.card * (p ^ k - S.card) + S.card * S.card = S.card * p ^ k := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : S.card ≤ p ^ k)]
        rw [← Nat.add_mul, this]
      omega
    · exact h
  have hlow4 : p ^ (2 * k) ≤ 4 * p * (S.card * (p ^ k - S.card)) := by
    have h1 : p ^ k ≤ 2 * (p ^ k - S.card) := by omega
    have h2 : p ^ k ≤ 2 * p * S.card := by
      rw [← hpk_eq]
      have : p ^ (k - 1) ≤ 2 * S.card := Nat.le_of_lt hlo
      calc p * p ^ (k - 1) ≤ p * (2 * S.card) := Nat.mul_le_mul_left p this
        _ = 2 * p * S.card := by ring
    have h3 := Nat.mul_le_mul h2 h1
    have h2k : p ^ (2 * k) = p ^ k * p ^ k := by rw [two_mul, pow_add]
    rw [h2k]
    calc p ^ k * p ^ k ≤ (2 * p * S.card) * (2 * (p ^ k - S.card)) := h3
      _ = 4 * p * (S.card * (p ^ k - S.card)) := by ring
  have hfinal : p ^ (2 * k) * Ω ≤ p ^ (2 * k) * (4 * p * U) := by
    calc p ^ (2 * k) * Ω
          ≤ 4 * p * (S.card * (p ^ k - S.card)) * Ω := Nat.mul_le_mul_right Ω hlow4
      _ = 4 * p * (S.card * (p ^ k - S.card) * Ω) := by ring
      _ ≤ 4 * p * (p ^ (2 * k) * U) := Nat.mul_le_mul_left (4 * p) hstep
      _ = p ^ (2 * k) * (4 * p * U) := by ring
  exact Nat.le_of_mul_le_mul_left hfinal (pow_pos hp_pos (2 * k))

/-- Existence of a valid Valiant–Vazirani hash dimension `k ∈ [1, m + 1]` for every nonempty
subset `S ⊆ (Fin m → ZMod p)`. -/
theorem bkz_vv_exists_good_dim {m : Nat} (S : Finset (Fin m → ZMod p)) (hne : S.Nonempty) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ m + 1 ∧ p ^ (k - 1) < 2 * S.card ∧ 2 * S.card ≤ p ^ k := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hne
  have hSmax : S.card ≤ p ^ m := by
    have hle := Finset.card_le_univ S
    simpa [Fintype.card_fun, ZMod.card p, Fintype.card_fin] using hle
  have hbound : 2 * S.card ≤ p ^ (m + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul hp2 hSmax
  suffices h : ∀ B : Nat, 2 * S.card ≤ p ^ (B + 1) →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ B + 1 ∧ p ^ (k - 1) < 2 * S.card ∧ 2 * S.card ≤ p ^ k by
    exact h m hbound
  intro B
  induction B with
  | zero =>
      intro h1
      refine ⟨1, Nat.le_refl 1, Nat.le_refl 1, ?_, by simpa using h1⟩
      simp; omega
  | succ B ih =>
      intro hle
      by_cases hprev : 2 * S.card ≤ p ^ (B + 1)
      · obtain ⟨k, hk1, hkB, hlo, hhi⟩ := ih hprev
        exact ⟨k, hk1, Nat.le_trans hkB (Nat.le_succ _), hlo, hhi⟩
      · refine ⟨B + 2, by omega, Nat.le_refl _, ?_, hle⟩
        simpa using Nat.lt_of_not_ge hprev

/-- **`t`-Trial Amplified Valiant–Vazirani Isolation (`bkz_vv_isolation_amplified`):**
sampling `t` independent affine hashes at a bracketed dimension `k` fails to isolate a unique
witness on at most a `(1 - 1 / (4 * p))^t` fraction of tuples:
`(4 * p) ^ t * |all-fail| ≤ (4 * p - 1) ^ t * |Ω| ^ t`. -/
theorem bkz_vv_isolation_amplified {m k : Nat} (hk : 1 ≤ k) (S : Finset (Fin m → ZMod p))
    (hlo : p ^ (k - 1) < 2 * S.card) (hhi : 2 * S.card ≤ p ^ k) (t : Nat) :
    (4 * p) ^ t * (Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
        ∀ i : Fin t, (S.filter fun x => affineHashEval (hs i) x = 0).card ≠ 1).card ≤
      (4 * p - 1) ^ t * (Fintype.card (AffineHashSpace p m k)) ^ t := by
  classical
  let badSingle : Finset (AffineHashSpace p m k) :=
    Finset.univ.filter fun h => (S.filter fun x => affineHashEval h x = 0).card ≠ 1
  let goodSingle : Finset (AffineHashSpace p m k) :=
    Finset.univ.filter fun h => (S.filter fun x => affineHashEval h x = 0).card = 1
  have hpart : badSingle.card + goodSingle.card = Fintype.card (AffineHashSpace p m k) := by
    have hdisj : Disjoint badSingle goodSingle :=
      Finset.disjoint_filter.mpr fun _ _ hne heq => hne heq
    have hunion : badSingle ∪ goodSingle = Finset.univ := by
      ext h
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, badSingle, goodSingle,
        Finset.mem_filter, true_and]
      exact ne_or_eq _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hgood := bkz_vv_isolation_modP (p := p) hk S hlo hhi
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hbad_single : 4 * p * badSingle.card ≤ (4 * p - 1) * Fintype.card (AffineHashSpace p m k) := by
    have hmul : 4 * p * badSingle.card + 4 * p * goodSingle.card =
        4 * p * Fintype.card (AffineHashSpace p m k) := by
      rw [← Nat.mul_add, hpart]
    have hsub : (4 * p - 1) * Fintype.card (AffineHashSpace p m k) +
        Fintype.card (AffineHashSpace p m k) = 4 * p * Fintype.card (AffineHashSpace p m k) := by
      have h1 : 1 ≤ 4 * p := by omega
      calc (4 * p - 1) * Fintype.card (AffineHashSpace p m k) +
            Fintype.card (AffineHashSpace p m k)
          = (4 * p - 1 + 1) * Fintype.card (AffineHashSpace p m k) := by
            rw [Nat.add_mul, Nat.one_mul]
        _ = 4 * p * Fintype.card (AffineHashSpace p m k) := by rw [Nat.sub_add_cancel h1]
    have hle : 4 * p * badSingle.card + Fintype.card (AffineHashSpace p m k) ≤
        (4 * p - 1) * Fintype.card (AffineHashSpace p m k) +
          Fintype.card (AffineHashSpace p m k) := by
      rw [hsub, ← hmul]
      exact Nat.add_le_add_left hgood _
    exact Nat.le_of_add_le_add_right hle
  have hcard_tuple : (Finset.univ.filter fun hs : Fin t → AffineHashSpace p m k =>
      ∀ i : Fin t, (S.filter fun x => affineHashEval (hs i) x = 0).card ≠ 1).card =
      badSingle.card ^ t := by
    let e : { hs : Fin t → AffineHashSpace p m k //
          ∀ i : Fin t, (S.filter fun x => affineHashEval (hs i) x = 0).card ≠ 1 } ≃
        (Fin t → { h : AffineHashSpace p m k // h ∈ badSingle }) :=
      { toFun := fun hs i => ⟨hs.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2 i⟩⟩
        invFun := fun f => ⟨fun i => (f i).1, fun i => (Finset.mem_filter.mp (f i).2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
  rw [hcard_tuple, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left hbad_single t

end FpHashingAndIsolation

/-! ## Section 4: Pointwise Randomized Razborov–Smolensky Polynomials for `AC⁰[p]` Circuits -/

section PointwiseSmolensky

variable {p : Nat} [Fact p.Prime]

mutual
  /-- Tree-shaped finite random-seed type `CircuitSeed p r C` storing one independent
  `r × cs.length` matrix over `ZMod p` for every `bigOr` and `bigAnd` node of `C`. -/
  def CircuitSeed (p r : Nat) {n : Nat} : AC0ModPCircuit p n → Type
    | .var _ | .const _ => Unit
    | .neg c => CircuitSeed p r c
    | .bigOr cs => (Fin r → Fin cs.length → ZMod p) × CircuitSeedList p r cs
    | .bigAnd cs => (Fin r → Fin cs.length → ZMod p) × CircuitSeedList p r cs
    | .modPGate _ cs => CircuitSeedList p r cs

  /-- Product seed type for a list of child circuits. -/
  def CircuitSeedList (p r : Nat) {n : Nat} : List (AC0ModPCircuit p n) → Type
    | [] => Unit
    | c :: cs => CircuitSeed p r c × CircuitSeedList p r cs
end

mutual
  /-- Canonical `Fintype` instance for `CircuitSeed p r C`. -/
  @[instance_reducible]
  noncomputable def fintypeCircuitSeed (r : Nat) {n : Nat} :
      (C : AC0ModPCircuit p n) → Fintype (CircuitSeed p r C)
    | .var _ | .const _ => inferInstanceAs (Fintype Unit)
    | .neg c => fintypeCircuitSeed r c
    | .bigOr cs =>
        letI := fintypeCircuitSeedList r cs
        inferInstanceAs (Fintype ((Fin r → Fin cs.length → ZMod p) × CircuitSeedList p r cs))
    | .bigAnd cs =>
        letI := fintypeCircuitSeedList r cs
        inferInstanceAs (Fintype ((Fin r → Fin cs.length → ZMod p) × CircuitSeedList p r cs))
    | .modPGate _ cs => fintypeCircuitSeedList r cs

  /-- Canonical `Fintype` instance for `CircuitSeedList p r cs`. -/
  @[instance_reducible]
  noncomputable def fintypeCircuitSeedList (r : Nat) {n : Nat} :
      (cs : List (AC0ModPCircuit p n)) → Fintype (CircuitSeedList p r cs)
    | [] => inferInstanceAs (Fintype Unit)
    | c :: cs =>
        letI := fintypeCircuitSeed r c
        letI := fintypeCircuitSeedList r cs
        inferInstanceAs (Fintype (CircuitSeed p r c × CircuitSeedList p r cs))
end

noncomputable instance {r n : Nat} {C : AC0ModPCircuit p n} : Fintype (CircuitSeed p r C) :=
  fintypeCircuitSeed (p := p) r C

noncomputable instance {r n : Nat} {cs : List (AC0ModPCircuit p n)} :
    Fintype (CircuitSeedList p r cs) :=
  fintypeCircuitSeedList (p := p) r cs

mutual
  /-- Canonical `DecidableEq` instance for `CircuitSeed p r C`. -/
  @[instance_reducible]
  def decEqCircuitSeed (r : Nat) {n : Nat} :
      (C : AC0ModPCircuit p n) → DecidableEq (CircuitSeed p r C)
    | .var _ | .const _ => inferInstanceAs (DecidableEq Unit)
    | .neg c => decEqCircuitSeed r c
    | .bigOr cs =>
        letI := decEqCircuitSeedList r cs
        inferInstanceAs (DecidableEq ((Fin r → Fin cs.length → ZMod p) × CircuitSeedList p r cs))
    | .bigAnd cs =>
        letI := decEqCircuitSeedList r cs
        inferInstanceAs (DecidableEq ((Fin r → Fin cs.length → ZMod p) × CircuitSeedList p r cs))
    | .modPGate _ cs => decEqCircuitSeedList r cs

  /-- Canonical `DecidableEq` instance for `CircuitSeedList p r cs`. -/
  @[instance_reducible]
  def decEqCircuitSeedList (r : Nat) {n : Nat} :
      (cs : List (AC0ModPCircuit p n)) → DecidableEq (CircuitSeedList p r cs)
    | [] => inferInstanceAs (DecidableEq Unit)
    | c :: cs =>
        letI := decEqCircuitSeed r c
        letI := decEqCircuitSeedList r cs
        inferInstanceAs (DecidableEq (CircuitSeed p r c × CircuitSeedList p r cs))
end

instance {r n : Nat} {C : AC0ModPCircuit p n} : DecidableEq (CircuitSeed p r C) :=
  decEqCircuitSeed (p := p) r C

instance {r n : Nat} {cs : List (AC0ModPCircuit p n)} : DecidableEq (CircuitSeedList p r cs) :=
  decEqCircuitSeedList (p := p) r cs

mutual
  /-- Canonical zero/default seed witnessing `Inhabited (CircuitSeed p r C)`. -/
  def defaultCircuitSeed (r : Nat) {n : Nat} : (C : AC0ModPCircuit p n) → CircuitSeed p r C
    | .var _ | .const _ => ()
    | .neg c => defaultCircuitSeed r c
    | .bigOr cs => (fun _ _ => 0, defaultCircuitSeedList r cs)
    | .bigAnd cs => (fun _ _ => 0, defaultCircuitSeedList r cs)
    | .modPGate _ cs => defaultCircuitSeedList r cs

  /-- Canonical zero/default seed witnessing `Inhabited (CircuitSeedList p r cs)`. -/
  def defaultCircuitSeedList (r : Nat) {n : Nat} :
      (cs : List (AC0ModPCircuit p n)) → CircuitSeedList p r cs
    | [] => ()
    | c :: cs => (defaultCircuitSeed r c, defaultCircuitSeedList r cs)
end

instance {r n : Nat} {C : AC0ModPCircuit p n} : Inhabited (CircuitSeed p r C) :=
  ⟨defaultCircuitSeed (p := p) r C⟩

instance {r n : Nat} {cs : List (AC0ModPCircuit p n)} : Inhabited (CircuitSeedList p r cs) :=
  ⟨defaultCircuitSeedList (p := p) r cs⟩

mutual
  /-- Constructive randomized multilinear polynomial `randCircuitPoly r C ω` over `ZMod p` for
  any `AC0ModPCircuit p n` and concrete seed `ω : CircuitSeed p r C`. -/
  def randCircuitPoly (r : Nat) {n : Nat} :
      (C : AC0ModPCircuit p n) → CircuitSeed p r C → MultilinearPoly (ZMod p) n
    | .var i, _ => MultilinearPoly.var i
    | .const b, _ => MultilinearPoly.const (MultilinearPoly.boolToRing b)
    | .neg c, ω => MultilinearPoly.compl (randCircuitPoly r c ω)
    | .bigOr cs, (A, ωs) =>
        let Ps := randCircuitPolyList r cs ωs
        smolenskyOrPoly (p := p) Ps (fun t j => if h : j.val < cs.length then A t ⟨j.val, h⟩ else 0)
    | .bigAnd cs, (A, ωs) =>
        let Ps := (randCircuitPolyList r cs ωs).map MultilinearPoly.compl
        MultilinearPoly.compl (smolenskyOrPoly (p := p) Ps
          (fun t j => if h : j.val < cs.length then A t ⟨j.val, h⟩ else 0))
    | .modPGate r₀ cs, ωs =>
        modPGatePoly (p := p) r₀ (randCircuitPolyList r cs ωs)

  /-- List counterpart producing one polynomial per child circuit. -/
  def randCircuitPolyList (r : Nat) {n : Nat} :
      (cs : List (AC0ModPCircuit p n)) → CircuitSeedList p r cs → List (MultilinearPoly (ZMod p) n)
    | [], _ => []
    | c :: cs, (ω, ωs) => randCircuitPoly r c ω :: randCircuitPolyList r cs ωs
end

/-- Length invariant: `(randCircuitPolyList r cs ωs).length = cs.length`. -/
theorem randCircuitPolyList_length (r : Nat) {n : Nat} :
    ∀ (cs : List (AC0ModPCircuit p n)) (ωs : CircuitSeedList p r cs),
      (randCircuitPolyList (p := p) r cs ωs).length = cs.length
  | [], _ => rfl
  | c :: cs, (ω, ωs) => by
      dsimp only [randCircuitPolyList, List.length_cons]
      rw [randCircuitPolyList_length r cs ωs]

/-- Indexed lookup into `randCircuitPolyList r cs ωs` at child index `j : Fin cs.length`. -/
def randCircuitPolyAt (r : Nat) {n : Nat} (cs : List (AC0ModPCircuit p n))
    (ωs : CircuitSeedList p r cs) (j : Fin cs.length) : MultilinearPoly (ZMod p) n :=
  (randCircuitPolyList (p := p) r cs ωs).get
    ⟨j.val, (randCircuitPolyList_length (p := p) r cs ωs).symm ▸ j.isLt⟩

/-- Helper: `smolenskyOrPoly` has degree `≤ r * (p - 1) * D`. -/
private theorem smolenskyOrPoly_degLe_pub {n r D : Nat} (Ps : List (MultilinearPoly (ZMod p) n))
    (hdeg : ∀ P ∈ Ps, P.degLe D) (A : Fin r → Fin Ps.length → ZMod p) :
    (smolenskyOrPoly (p := p) Ps A).degLe (r * (p - 1) * D) := by
  dsimp only [smolenskyOrPoly]
  refine MultilinearPoly.degLe_compl ?_
  have hprod := MultilinearPoly.degLe_prod01List (D := (p - 1) * D)
    ((List.finRange r).map fun t =>
      let lin := MultilinearPoly.sumFin (Finset.univ : Finset (Fin Ps.length))
        (fun j => MultilinearPoly.smul (A t j) (Ps[j.val]'j.isLt))
      MultilinearPoly.compl (MultilinearPoly.pow01 lin (p - 1))) (by
        intro Q hQ
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hQ
        refine MultilinearPoly.degLe_compl (MultilinearPoly.degLe_pow01 ?_ (p - 1))
        exact MultilinearPoly.degLe_sumFin _ _ fun j _ =>
          MultilinearPoly.degLe_smul _ (hdeg _ (List.getElem_mem j.isLt)))
  have hlen : ((List.finRange r).map (fun t =>
      let lin := MultilinearPoly.sumFin (Finset.univ : Finset (Fin Ps.length))
        (fun j => MultilinearPoly.smul (A t j) (Ps[j.val]'j.isLt))
      MultilinearPoly.compl (MultilinearPoly.pow01 lin (p - 1)))).length * ((p - 1) * D) =
      r * (p - 1) * D := by
    simp [Nat.mul_assoc]
  rwa [hlen] at hprod

/-- Helper: exact evaluation of `smolenskyOrPoly` on Boolean inputs. -/
private theorem smolenskyOrPoly_eval_pub {n r : Nat} (Ps : List (MultilinearPoly (ZMod p) n))
    (A : Fin r → Fin Ps.length → ZMod p) (x : Fin n → Bool) :
    MultilinearPoly.eval (smolenskyOrPoly (p := p) Ps A) (MultilinearPoly.boolVecToRing x) =
      if ∀ t : Fin r, (∑ j : Fin Ps.length,
          A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
      then 0 else 1 := by
  dsimp only [smolenskyOrPoly]
  rw [MultilinearPoly.eval_compl,
    MultilinearPoly.eval_prod01List _ (MultilinearPoly.boolVecToRing_idempotent x), List.map_map]
  have hferm : ∀ a : ZMod p, a ^ (p - 1) = if a = 0 then 0 else 1 := fun a => by
    by_cases ha : a = 0
    · subst ha
      have hp1 : 1 ≤ p - 1 := Nat.le_sub_of_add_le (Fact.out : p.Prime).two_le
      simp [zero_pow (by omega : p - 1 ≠ 0)]
    · simp [ha, ZMod.pow_card_sub_one_eq_one ha]
  have hterm : ∀ t : Fin r,
      MultilinearPoly.eval (MultilinearPoly.compl (MultilinearPoly.pow01
        (MultilinearPoly.sumFin Finset.univ fun j =>
          MultilinearPoly.smul (A t j) (Ps[j.val]'j.isLt)) (p - 1)))
        (MultilinearPoly.boolVecToRing x) =
      if (∑ j : Fin Ps.length,
        A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
      then 1 else 0 := by
    intro t
    rw [MultilinearPoly.eval_compl,
      MultilinearPoly.eval_pow01 _ _ (MultilinearPoly.boolVecToRing_idempotent x),
      MultilinearPoly.eval_sumFin]
    simp only [MultilinearPoly.eval_smul]
    rw [hferm]
    split_ifs <;> ring
  have hmap : List.map ((fun P => MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x)) ∘
      fun t : Fin r =>
        MultilinearPoly.compl (MultilinearPoly.pow01
          (MultilinearPoly.sumFin Finset.univ fun j =>
            MultilinearPoly.smul (A t j) (Ps[j.val]'j.isLt)) (p - 1))) (List.finRange r) =
      (List.finRange r).map fun t =>
        if (∑ j : Fin Ps.length,
          A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
        then (1 : ZMod p) else 0 :=
    List.map_congr_left fun t _ => hterm t
  rw [hmap]
  by_cases hall : ∀ t : Fin r, (∑ j : Fin Ps.length,
      A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
  · have hprod1 : ((List.finRange r).map fun t =>
        if (∑ j : Fin Ps.length,
          A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
        then (1 : ZMod p) else 0).prod = 1 :=
      List.prod_eq_one fun a ha => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha; simp [hall t]
    rw [hprod1]
    simp [hall]
  · push Not at hall
    obtain ⟨t₀, ht₀⟩ := hall
    have hprod0 : ((List.finRange r).map fun t =>
        if (∑ j : Fin Ps.length,
          A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
        then (1 : ZMod p) else 0).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨t₀, List.mem_finRange t₀, by simp [ht₀]⟩)
    rw [hprod0]
    have hnot : ¬ ∀ t : Fin r, (∑ j : Fin Ps.length,
        A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0 :=
      fun h => ht₀ (h t₀)
    simp [hnot]

/-- **Degree & Boolean-Valuedness of `randCircuitPoly` (`randCircuitPoly_degLe_and_bool`):**
for every `r ≥ 1`, every circuit `C : AC0ModPCircuit p n`, and every seed `ω : CircuitSeed p r C`,
`randCircuitPoly r C ω` has degree `≤ (r * (p - 1)) ^ C.depth` and is `{0, 1}`-valued on all
Boolean inputs. -/
theorem randCircuitPoly_degLe_and_bool {r n : Nat} (hr : 1 ≤ r) :
    ∀ (C : AC0ModPCircuit p n) (ω : CircuitSeed p r C),
      (randCircuitPoly (p := p) r C ω).degLe ((r * (p - 1)) ^ C.depth) ∧
      (randCircuitPoly (p := p) r C ω).isBoolValued := by
  have hbase_pos : 1 ≤ r * (p - 1) :=
    Nat.mul_pos hr (Nat.le_sub_of_add_le (Fact.out : p.Prime).two_le)
  have haux : ∀ (m : Nat) (C : AC0ModPCircuit p n), C.size ≤ m → ∀ ω : CircuitSeed p r C,
      (randCircuitPoly (p := p) r C ω).degLe ((r * (p - 1)) ^ C.depth) ∧
      (randCircuitPoly (p := p) r C ω).isBoolValued := by
    intro m
    induction m with
    | zero => intro C hsz; exact False.elim (Nat.not_lt_of_ge hsz C.size_pos)
    | succ m ih =>
        have hlist : ∀ (cs : List (AC0ModPCircuit p n)),
            AC0ModPCircuit.size.listSumSize cs ≤ m → ∀ ωs : CircuitSeedList p r cs,
              (∀ P ∈ randCircuitPolyList (p := p) r cs ωs,
                P.degLe ((r * (p - 1)) ^ AC0ModPCircuit.depth.listMaxDepth cs)) ∧
              (∀ P ∈ randCircuitPolyList (p := p) r cs ωs, P.isBoolValued) := by
          intro cs
          induction cs with
          | nil => intro _ _; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
          | cons c cs ihc =>
              intro hsum ωs
              rcases ωs with ⟨ω, ωs⟩
              dsimp only [AC0ModPCircuit.size.listSumSize] at hsum
              have hc := ih c (by omega) ω
              have hcs := ihc (by omega) ωs
              refine ⟨fun P hP => ?_, fun P hP => ?_⟩
              · dsimp only [randCircuitPolyList] at hP
                dsimp only [AC0ModPCircuit.depth.listMaxDepth]
                rcases List.mem_cons.mp hP with rfl | hP'
                · exact MultilinearPoly.degLe_mono hc.1
                    (Nat.pow_le_pow_right hbase_pos (Nat.le_max_left _ _))
                · exact MultilinearPoly.degLe_mono (hcs.1 P hP')
                    (Nat.pow_le_pow_right hbase_pos (Nat.le_max_right _ _))
              · dsimp only [randCircuitPolyList] at hP
                rcases List.mem_cons.mp hP with rfl | hP'
                · exact hc.2
                · exact hcs.2 P hP'
        intro C hsz ω
        cases C with
        | var i =>
            refine ⟨by simpa [randCircuitPoly, AC0ModPCircuit.depth] using
              MultilinearPoly.degLe_var (R := ZMod p) i, fun x => ?_⟩
            simp only [randCircuitPoly, MultilinearPoly.eval_var, MultilinearPoly.boolVecToRing,
              MultilinearPoly.boolToRing]
            cases x i <;> simp
        | const b =>
            refine ⟨MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const _) (Nat.zero_le _),
              fun x => by cases b <;> simp [randCircuitPoly, MultilinearPoly.boolToRing]⟩
        | neg c =>
            dsimp only [AC0ModPCircuit.size, AC0ModPCircuit.depth] at hsz ⊢
            have hc := ih c (by omega) ω
            refine ⟨MultilinearPoly.degLe_compl hc.1, fun x => ?_⟩
            dsimp only [randCircuitPoly]
            rw [MultilinearPoly.eval_compl]
            rcases hc.2 x with h0 | h1
            · right; rw [h0]; ring
            · left; rw [h1]; ring
        | bigOr cs =>
            rcases ω with ⟨A, ωs⟩
            dsimp only [AC0ModPCircuit.size, AC0ModPCircuit.depth] at hsz ⊢
            have hcs := hlist cs (by omega) ωs
            have hpow : r * (p - 1) * (r * (p - 1)) ^ AC0ModPCircuit.depth.listMaxDepth cs =
                (r * (p - 1)) ^ (1 + AC0ModPCircuit.depth.listMaxDepth cs) := by
              rw [Nat.add_comm, pow_succ']
            refine ⟨hpow ▸ smolenskyOrPoly_degLe_pub (p := p) _ hcs.1 _, fun x => ?_⟩
            dsimp only [randCircuitPoly]
            rw [smolenskyOrPoly_eval_pub]
            split_ifs <;> simp
        | bigAnd cs =>
            rcases ω with ⟨A, ωs⟩
            dsimp only [AC0ModPCircuit.size, AC0ModPCircuit.depth] at hsz ⊢
            have hcs := hlist cs (by omega) ωs
            have hcomp_deg : ∀ P ∈ (randCircuitPolyList (p := p) r cs ωs).map MultilinearPoly.compl,
                P.degLe ((r * (p - 1)) ^ AC0ModPCircuit.depth.listMaxDepth cs) := by
              intro P hP
              obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
              exact MultilinearPoly.degLe_compl (hcs.1 Q hQ)
            have hpow : r * (p - 1) * (r * (p - 1)) ^ AC0ModPCircuit.depth.listMaxDepth cs =
                (r * (p - 1)) ^ (1 + AC0ModPCircuit.depth.listMaxDepth cs) := by
              rw [Nat.add_comm, pow_succ']
            refine ⟨MultilinearPoly.degLe_compl (hpow ▸ smolenskyOrPoly_degLe_pub (p := p) _ hcomp_deg _),
              fun x => ?_⟩
            dsimp only [randCircuitPoly]
            rw [MultilinearPoly.eval_compl, smolenskyOrPoly_eval_pub]
            split_ifs <;> simp
        | modPGate r₀ cs =>
            dsimp only [AC0ModPCircuit.size, AC0ModPCircuit.depth] at hsz ⊢
            have hcs := hlist cs (by omega) ω
            have hm := modPGate_exact_poly (p := p) r₀ (randCircuitPolyList (p := p) r cs ω) hcs.1
            have hdeg_le : (p - 1) * (r * (p - 1)) ^ AC0ModPCircuit.depth.listMaxDepth cs ≤
                (r * (p - 1)) ^ (1 + AC0ModPCircuit.depth.listMaxDepth cs) := by
              rw [Nat.add_comm, pow_succ']
              exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hr)
            exact ⟨MultilinearPoly.degLe_mono hm.1 hdeg_le, hm.2.1⟩
  intro C ω
  exact haux C.size C (Nat.le_refl _) ω

/-- Helper: cardinality of a filtered product `(A, B)` when `B` errs or `(A, B)` errs on good `B`. -/
private theorem card_prod_union_bound {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [DecidablePred (fun z : α × β => P z.1 z.2)]
    [∀ b, DecidablePred (fun a : α => P a b)]
    (BadB : β → Prop) [DecidablePred BadB]
    (K : Nat) (hgood : ∀ b : β, ¬ BadB b →
      K * (Finset.univ.filter fun a : α => P a b).card ≤ Fintype.card α) :
    K * (Finset.univ.filter fun z : α × β => P z.1 z.2).card ≤
      Fintype.card α * (K * (Finset.univ.filter BadB).card + Fintype.card β) := by
  have hsum : (Finset.univ.filter fun z : α × β => P z.1 z.2).card =
      ∑ b : β, (Finset.univ.filter fun a : α => P a b).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
  rw [hsum, Finset.mul_sum]
  have hterm : ∀ b : β, K * (Finset.univ.filter fun a : α => P a b).card ≤
      (if BadB b then K * Fintype.card α else Fintype.card α) := by
    intro b
    by_cases hb : BadB b
    · simp only [hb, ↓reduceIte]
      exact Nat.mul_le_mul_left K (Finset.card_le_univ _)
    · simp only [hb, ↓reduceIte]
      exact hgood b hb
  calc ∑ b : β, K * (Finset.univ.filter fun a : α => P a b).card
        ≤ ∑ b : β, (if BadB b then K * Fintype.card α else Fintype.card α) :=
          Finset.sum_le_sum fun b _ => hterm b
    _ ≤ ∑ b : β, ((if BadB b then K * Fintype.card α else 0) + Fintype.card α) :=
          Finset.sum_le_sum fun b _ => by split_ifs <;> omega
    _ = (∑ b : β, if BadB b then K * Fintype.card α else 0) + ∑ _b : β, Fintype.card α :=
          Finset.sum_add_distrib
    _ = (Finset.univ.filter BadB).card * (K * Fintype.card α) +
          Fintype.card β * Fintype.card α := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.sum_const,
            Finset.card_univ, smul_eq_mul]
    _ = Fintype.card α * (K * (Finset.univ.filter BadB).card + Fintype.card β) := by ring

/-- **Pointwise Randomized Razborov–Smolensky Error Theorem (`bkz_pointwise_smolensky_prob`):**
for every prime `p`, error parameter `r ≥ 1`, `AC0ModPCircuit p n` `C`, and *every* fixed input
`x : Fin n → Bool`, the number of seeds `ω : CircuitSeed p r C` on which `randCircuitPoly r C ω`
disagrees with `C.eval x` satisfies:
`p ^ r * #{ω | eval (randCircuitPoly r C ω) x ≠ C.eval x} ≤ C.size * |CircuitSeed p r C|`. -/
theorem bkz_pointwise_smolensky_prob {r n : Nat} (_hr : 1 ≤ r)
    (C : AC0ModPCircuit p n) (x : Fin n → Bool) :
    p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
      MultilinearPoly.eval (randCircuitPoly (p := p) r C ω) (MultilinearPoly.boolVecToRing x) ≠
        MultilinearPoly.boolToRing (C.eval x)).card ≤
      C.size * Fintype.card (CircuitSeed p r C) := by
  classical
  have haux : ∀ (m : Nat) (C : AC0ModPCircuit p n), C.size ≤ m →
      p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
        MultilinearPoly.eval (randCircuitPoly (p := p) r C ω) (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing (C.eval x)).card ≤
        C.size * Fintype.card (CircuitSeed p r C) := by
    intro m
    induction m with
    | zero => intro C hsz; exact False.elim (Nat.not_lt_of_ge hsz C.size_pos)
    | succ m ih =>
        have hlist : ∀ (cs : List (AC0ModPCircuit p n)),
            AC0ModPCircuit.size.listSumSize cs ≤ m →
            p ^ r * (Finset.univ.filter fun ωs : CircuitSeedList p r cs =>
              ∃ j : Fin cs.length,
                MultilinearPoly.eval (randCircuitPolyAt (p := p) r cs ωs j)
                  (MultilinearPoly.boolVecToRing x) ≠
                  MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)).card ≤
              AC0ModPCircuit.size.listSumSize cs * Fintype.card (CircuitSeedList p r cs) := by
          intro cs
          induction cs with
          | nil =>
              intro _
              have hemp : (Finset.univ.filter fun ωs : CircuitSeedList p r ([] : List (AC0ModPCircuit p n)) =>
                  ∃ j : Fin ([] : List (AC0ModPCircuit p n)).length,
                    MultilinearPoly.eval (randCircuitPolyAt (p := p) r [] ωs j)
                      (MultilinearPoly.boolVecToRing x) ≠
                      MultilinearPoly.boolToRing ((([] : List (AC0ModPCircuit p n)).get j).eval x)) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun _ _ ⟨j, _⟩ => Fin.elim0 j
              simpa only [List.get_eq_getElem] using (by rw [hemp, Finset.card_empty]; simp :
                p ^ r * (Finset.univ.filter fun ωs : CircuitSeedList p r ([] : List (AC0ModPCircuit p n)) =>
                  ∃ j : Fin ([] : List (AC0ModPCircuit p n)).length,
                    MultilinearPoly.eval (randCircuitPolyAt (p := p) r [] ωs j)
                      (MultilinearPoly.boolVecToRing x) ≠
                      MultilinearPoly.boolToRing ((([] : List (AC0ModPCircuit p n)).get j).eval x)).card ≤
                AC0ModPCircuit.size.listSumSize [] * Fintype.card (CircuitSeedList p r []))
          | cons c cs ihc =>
              intro hsum
              dsimp only [AC0ModPCircuit.size.listSumSize] at hsum ⊢
              have hc := ih c (by omega)
              have hcs := ihc (by omega)
              let Bad1 : Finset (CircuitSeed p r c) :=
                Finset.univ.filter fun ω =>
                  MultilinearPoly.eval (randCircuitPoly (p := p) r c ω) (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing (c.eval x)
              let Bad2 : Finset (CircuitSeedList p r cs) :=
                Finset.univ.filter fun ωs =>
                  ∃ j : Fin cs.length,
                    MultilinearPoly.eval (randCircuitPolyAt (p := p) r cs ωs j)
                      (MultilinearPoly.boolVecToRing x) ≠
                      MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)
              have hsub : (Finset.univ.filter fun z : CircuitSeed p r c × CircuitSeedList p r cs =>
                  ∃ j : Fin (c :: cs).length,
                    MultilinearPoly.eval (randCircuitPolyAt (p := p) r (c :: cs) z j)
                      (MultilinearPoly.boolVecToRing x) ≠
                      MultilinearPoly.boolToRing (((c :: cs).get j).eval x)) ⊆
                  (Bad1 ×ˢ (Finset.univ : Finset (CircuitSeedList p r cs))) ∪
                  ((Finset.univ : Finset (CircuitSeed p r c)) ×ˢ Bad2) := by
                intro ⟨ω, ωs⟩ hz
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  Finset.mem_product, Bad1, Bad2] at hz ⊢
                obtain ⟨⟨k, hk⟩, hne⟩ := hz
                cases k with
                | zero => left; simpa [randCircuitPolyAt, randCircuitPolyList] using hne
                | succ k =>
                    right
                    exact ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩,
                      by simpa [randCircuitPolyAt, randCircuitPolyList] using hne⟩
              have hcard := Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
              simp only [Finset.card_product, Finset.card_univ, List.get_eq_getElem] at hcard
              change p ^ r * (Finset.univ.filter fun z : CircuitSeed p r c × CircuitSeedList p r cs => _).card ≤ _
              have hprod_card : Fintype.card (CircuitSeedList p r (c :: cs)) =
                  Fintype.card (CircuitSeed p r c) * Fintype.card (CircuitSeedList p r cs) :=
                Fintype.card_prod _ _
              rw [hprod_card]
              calc p ^ r * _
                    ≤ p ^ r * (Bad1.card * Fintype.card (CircuitSeedList p r cs) +
                        Fintype.card (CircuitSeed p r c) * Bad2.card) :=
                      Nat.mul_le_mul_left _ hcard
                _ = (p ^ r * Bad1.card) * Fintype.card (CircuitSeedList p r cs) +
                      Fintype.card (CircuitSeed p r c) * (p ^ r * Bad2.card) := by ring
                _ ≤ (c.size * Fintype.card (CircuitSeed p r c)) * Fintype.card (CircuitSeedList p r cs) +
                      Fintype.card (CircuitSeed p r c) *
                        (AC0ModPCircuit.size.listSumSize cs * Fintype.card (CircuitSeedList p r cs)) :=
                      Nat.add_le_add (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_left _ hcs)
                _ = (c.size + AC0ModPCircuit.size.listSumSize cs) *
                      (Fintype.card (CircuitSeed p r c) * Fintype.card (CircuitSeedList p r cs)) := by ring
        intro C hsz
        cases C with
        | var i =>
            have hemp : (Finset.univ.filter fun ω : CircuitSeed p r (.var i) =>
                MultilinearPoly.eval (randCircuitPoly (p := p) r (.var i) ω)
                  (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((AC0ModPCircuit.var (p := p) i).eval x)) = ∅ := by
              ext ω; simp [randCircuitPoly, AC0ModPCircuit.eval, MultilinearPoly.boolVecToRing]
            rw [hemp, Finset.card_empty]; simp
        | const b =>
            have hemp : (Finset.univ.filter fun ω : CircuitSeed p r (.const b) =>
                MultilinearPoly.eval (randCircuitPoly (p := p) r (.const b) ω)
                  (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((AC0ModPCircuit.const (p := p) (n := n) b).eval x)) = ∅ := by
              ext ω; simp [randCircuitPoly, AC0ModPCircuit.eval]
            rw [hemp, Finset.card_empty]; simp
        | neg c =>
            dsimp only [AC0ModPCircuit.size, CircuitSeed] at hsz ⊢
            have hc := ih c (by omega)
            have hsub : (Finset.univ.filter fun ω : CircuitSeed p r c =>
                MultilinearPoly.eval (randCircuitPoly (p := p) r (.neg c) ω)
                  (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((AC0ModPCircuit.neg c).eval x)) ⊆
                Finset.univ.filter fun ω : CircuitSeed p r c =>
                  MultilinearPoly.eval (randCircuitPoly (p := p) r c ω)
                    (MultilinearPoly.boolVecToRing x) ≠
                  MultilinearPoly.boolToRing (c.eval x) := by
              intro ω hω
              rw [Finset.mem_filter] at hω ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              have hne := hω.2
              dsimp only [randCircuitPoly, AC0ModPCircuit.eval] at hne
              rw [MultilinearPoly.eval_compl] at hne
              intro heq; apply hne; rw [heq]
              cases c.eval x <;> simp [MultilinearPoly.boolToRing]
            have hle := Nat.mul_le_mul_left (p ^ r) (Finset.card_le_card hsub)
            calc p ^ r * _ ≤ c.size * Fintype.card (CircuitSeed p r c) := Nat.le_trans hle hc
              _ ≤ (1 + c.size) * Fintype.card (CircuitSeed p r c) :=
                    Nat.mul_le_mul_right _ (by omega)
        | modPGate r₀ cs =>
            dsimp only [AC0ModPCircuit.size, CircuitSeed] at hsz ⊢
            have hcs := hlist cs (by omega)
            have hsub : (Finset.univ.filter fun ωs : CircuitSeedList p r cs =>
                MultilinearPoly.eval (randCircuitPoly (p := p) r (.modPGate r₀ cs) ωs)
                  (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((AC0ModPCircuit.modPGate r₀ cs).eval x)) ⊆
                Finset.univ.filter fun ωs : CircuitSeedList p r cs =>
                  ∃ j : Fin cs.length,
                    MultilinearPoly.eval (randCircuitPolyAt (p := p) r cs ωs j)
                      (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x) := by
              intro ωs hωs
              rw [Finset.mem_filter] at hωs ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              have hne := hωs.2
              dsimp only [randCircuitPoly] at hne
              by_contra hno
              simp only [not_exists, not_not] at hno
              apply hne
              let Ps := randCircuitPolyList (p := p) r cs ωs
              let bs := cs.map (fun c => c.eval x)
              have hlen : bs.length = Ps.length := by
                simp [bs, Ps, randCircuitPolyList_length]
              have hdeg : ∀ P ∈ Ps, P.degLe n := fun _ _ S hS =>
                False.elim (Nat.not_lt_of_ge (by simpa [Fintype.card_fin] using Finset.card_le_univ S) hS)
              have hmeval := (modPGate_exact_poly (p := p) r₀ Ps hdeg).2.2 x bs hlen (fun j => by
                have hm := hno ⟨j.val, (randCircuitPolyList_length (p := p) r cs ωs) ▸ j.isLt⟩
                simpa [bs, Ps, randCircuitPolyAt] using hm)
              rw [hmeval]
              dsimp only [AC0ModPCircuit.eval]
              rw [AC0ModPCircuit.evalListCount_eq]
              have hcnt : bs.countP id = cs.countP (fun c => c.eval x) := by
                simp [bs, List.countP_map]
              rw [hcnt]
            have hle := Nat.mul_le_mul_left (p ^ r) (Finset.card_le_card hsub)
            calc p ^ r * _ ≤ AC0ModPCircuit.size.listSumSize cs * Fintype.card (CircuitSeedList p r cs) :=
                  Nat.le_trans hle hcs
              _ ≤ (1 + AC0ModPCircuit.size.listSumSize cs) * Fintype.card (CircuitSeedList p r cs) :=
                  Nat.mul_le_mul_right _ (by omega)
        | bigOr cs =>
            dsimp only [AC0ModPCircuit.size] at hsz ⊢
            have hcs := hlist cs (by omega)
            let BadB : CircuitSeedList p r cs → Prop := fun ωs =>
              ∃ j : Fin cs.length,
                MultilinearPoly.eval (randCircuitPolyAt (p := p) r cs ωs j)
                  (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)
            have hgood : ∀ ωs : CircuitSeedList p r cs, ¬ BadB ωs →
                p ^ r * (Finset.univ.filter fun A : Fin r → Fin cs.length → ZMod p =>
                  MultilinearPoly.eval (randCircuitPoly (p := p) r (.bigOr cs) (A, ωs))
                    (MultilinearPoly.boolVecToRing x) ≠
                  MultilinearPoly.boolToRing ((AC0ModPCircuit.bigOr cs).eval x)).card ≤
                Fintype.card (Fin r → Fin cs.length → ZMod p) := by
              intro ωs hok
              simp only [BadB, not_exists, not_not] at hok
              let v : Fin cs.length → Bool := fun j => (cs[j.val]'j.isLt).eval x
              have hev : ∀ A : Fin r → Fin cs.length → ZMod p,
                  MultilinearPoly.eval (randCircuitPoly (p := p) r (.bigOr cs) (A, ωs))
                    (MultilinearPoly.boolVecToRing x) =
                  if ∀ t : Fin r, (∑ j : Fin cs.length,
                      A t j * MultilinearPoly.boolToRing (R := ZMod p) (v j)) = 0
                  then 0 else 1 := by
                intro A
                dsimp only [randCircuitPoly]
                rw [smolenskyOrPoly_eval_pub]
                let Ps := randCircuitPolyList (p := p) r cs ωs
                have hlen_p : Ps.length = cs.length := randCircuitPolyList_length (p := p) r cs ωs
                have hsum : ∀ t : Fin r,
                    (∑ j : Fin Ps.length,
                      (if h : j.val < cs.length then A t ⟨j.val, h⟩ else 0) *
                        MultilinearPoly.eval (Ps[j.val]'j.isLt)
                          (MultilinearPoly.boolVecToRing x)) =
                    ∑ j : Fin cs.length, A t j * MultilinearPoly.boolToRing (R := ZMod p) (v j) := by
                  intro t
                  refine Finset.sum_equiv (Fin.castOrderIso hlen_p).toEquiv (by simp) fun j _ => ?_
                  have hlt : j.val < cs.length := hlen_p ▸ j.isLt
                  have hj := hok ⟨j.val, hlt⟩
                  simp only [hlt, ↓reduceDIte]
                  have hget : Ps[j.val]'j.isLt =
                      randCircuitPolyAt (p := p) r cs ωs ⟨j.val, hlt⟩ := by
                    dsimp only [randCircuitPolyAt, Ps]
                    exact List.get_eq_getElem.symm
                  rw [hget, hj]
                  rfl
                dsimp only [Ps] at hsum
                simp only [hsum]
              by_cases hor : (AC0ModPCircuit.bigOr cs).eval x = true
              · dsimp only [AC0ModPCircuit.eval] at hor
                rw [AC0ModPCircuit.evalListAny_eq, List.any_eq_true] at hor
                obtain ⟨c, hc, hct⟩ := hor
                obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
                have hfilt : (Finset.univ.filter fun A : Fin r → Fin cs.length → ZMod p =>
                    MultilinearPoly.eval (randCircuitPoly (p := p) r (.bigOr cs) (A, ωs))
                      (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing ((AC0ModPCircuit.bigOr cs).eval x)) =
                    Finset.univ.filter fun A : Fin r → Fin cs.length → ZMod p =>
                      ∀ t : Fin r, ∑ j : Fin cs.length,
                        A t j * MultilinearPoly.boolToRing (R := ZMod p) (v j) = 0 := by
                  ext A
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev]
                  have hor' : (AC0ModPCircuit.bigOr cs).eval x = true := by
                    dsimp only [AC0ModPCircuit.eval]
                    rw [AC0ModPCircuit.evalListAny_eq, List.any_eq_true]
                    exact ⟨cs[k]'hk, List.getElem_mem hk, hct⟩
                  rw [hor']
                  simp only [MultilinearPoly.boolToRing, ↓reduceIte]
                  split_ifs with h
                  · simp [h]
                  · simp [h]
                rw [hfilt]
                have hv0 : MultilinearPoly.boolToRing (R := ZMod p) (v ⟨k, hk⟩) ≠ 0 := by
                  simp [v, hct, MultilinearPoly.boolToRing]
                exact Nat.le_of_eq (card_matrix_mulVec_eq (p := p)
                  (fun j => MultilinearPoly.boolToRing (R := ZMod p) (v j)) ⟨k, hk⟩ hv0 (fun _ => 0))
              · have horf : (AC0ModPCircuit.bigOr cs).eval x = false := Bool.eq_false_iff.mpr hor
                have hallf : ∀ j : Fin cs.length, v j = false := by
                  intro j
                  dsimp only [AC0ModPCircuit.eval] at horf
                  rw [AC0ModPCircuit.evalListAny_eq, List.any_eq_false] at horf
                  exact Bool.eq_false_iff.mpr (horf _ (List.getElem_mem j.isLt))
                have hemp : (Finset.univ.filter fun A : Fin r → Fin cs.length → ZMod p =>
                    MultilinearPoly.eval (randCircuitPoly (p := p) r (.bigOr cs) (A, ωs))
                      (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing ((AC0ModPCircuit.bigOr cs).eval x)) = ∅ := by
                  ext A
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                    iff_false, not_not, hev, horf, MultilinearPoly.boolToRing, Bool.false_eq_true,
                    ↓reduceIte]
                  simp [hallf]
                rw [hemp, Finset.card_empty]; simp
            have hbound := card_prod_union_bound
              (P := fun (A : Fin r → Fin cs.length → ZMod p) (ωs : CircuitSeedList p r cs) =>
                MultilinearPoly.eval (randCircuitPoly (p := p) r (.bigOr cs) (A, ωs))
                  (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((AC0ModPCircuit.bigOr cs).eval x))
              BadB (p ^ r) hgood
            have hprod_card : Fintype.card (CircuitSeed p r (.bigOr cs)) =
                Fintype.card (Fin r → Fin cs.length → ZMod p) * Fintype.card (CircuitSeedList p r cs) :=
              Fintype.card_prod _ _
            rw [hprod_card]
            calc p ^ r * _
                  ≤ Fintype.card (Fin r → Fin cs.length → ZMod p) *
                      (p ^ r * (Finset.univ.filter BadB).card + Fintype.card (CircuitSeedList p r cs)) :=
                    hbound
              _ ≤ Fintype.card (Fin r → Fin cs.length → ZMod p) *
                      (AC0ModPCircuit.size.listSumSize cs * Fintype.card (CircuitSeedList p r cs) +
                        Fintype.card (CircuitSeedList p r cs)) :=
                    Nat.mul_le_mul_left _ (Nat.add_le_add_right hcs _)
              _ = (1 + AC0ModPCircuit.size.listSumSize cs) *
                      (Fintype.card (Fin r → Fin cs.length → ZMod p) * Fintype.card (CircuitSeedList p r cs)) := by
                    ring
        | bigAnd cs =>
            dsimp only [AC0ModPCircuit.size] at hsz ⊢
            have hcs := hlist cs (by omega)
            let BadB : CircuitSeedList p r cs → Prop := fun ωs =>
              ∃ j : Fin cs.length,
                MultilinearPoly.eval (randCircuitPolyAt (p := p) r cs ωs j)
                  (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)
            have hgood : ∀ ωs : CircuitSeedList p r cs, ¬ BadB ωs →
                p ^ r * (Finset.univ.filter fun A : Fin r → Fin cs.length → ZMod p =>
                  MultilinearPoly.eval (randCircuitPoly (p := p) r (.bigAnd cs) (A, ωs))
                    (MultilinearPoly.boolVecToRing x) ≠
                  MultilinearPoly.boolToRing ((AC0ModPCircuit.bigAnd cs).eval x)).card ≤
                Fintype.card (Fin r → Fin cs.length → ZMod p) := by
              intro ωs hok
              simp only [BadB, not_exists, not_not] at hok
              let w : Fin cs.length → Bool := fun j => !((cs[j.val]'j.isLt).eval x)
              have hev : ∀ A : Fin r → Fin cs.length → ZMod p,
                  MultilinearPoly.eval (randCircuitPoly (p := p) r (.bigAnd cs) (A, ωs))
                    (MultilinearPoly.boolVecToRing x) =
                  if ∀ t : Fin r, (∑ j : Fin cs.length,
                      A t j * MultilinearPoly.boolToRing (R := ZMod p) (w j)) = 0
                  then 1 else 0 := by
                intro A
                dsimp only [randCircuitPoly]
                rw [MultilinearPoly.eval_compl, smolenskyOrPoly_eval_pub]
                let Ps := randCircuitPolyList (p := p) r cs ωs
                let Ps' := Ps.map MultilinearPoly.compl
                have hlen_m : Ps'.length = cs.length := by
                  dsimp only [Ps', Ps]
                  rw [List.length_map, randCircuitPolyList_length]
                have hsum : ∀ t : Fin r,
                    (∑ j : Fin Ps'.length,
                      (if h : j.val < cs.length then A t ⟨j.val, h⟩ else 0) *
                        MultilinearPoly.eval (Ps'[j.val]'j.isLt)
                          (MultilinearPoly.boolVecToRing x)) =
                    ∑ j : Fin cs.length, A t j * MultilinearPoly.boolToRing (R := ZMod p) (w j) := by
                  intro t
                  refine Finset.sum_equiv (Fin.castOrderIso hlen_m).toEquiv (by simp) fun j _ => ?_
                  have hlt : j.val < cs.length := hlen_m ▸ j.isLt
                  have hj := hok ⟨j.val, hlt⟩
                  simp only [hlt, ↓reduceDIte]
                  dsimp only [Ps']
                  rw [List.getElem_map, MultilinearPoly.eval_compl]
                  have hget : Ps[j.val]'(
                      (randCircuitPolyList_length (p := p) r cs ωs).symm ▸ hlt) =
                      randCircuitPolyAt (p := p) r cs ωs ⟨j.val, hlt⟩ := by
                    dsimp only [randCircuitPolyAt, Ps]
                    rfl
                  rw [hget, hj]
                  have hcast : (Fin.castOrderIso hlen_m).toEquiv j = ⟨j.val, hlt⟩ := rfl
                  rw [hcast]
                  dsimp only [w]
                  cases (cs[j.val]'hlt).eval x <;> simp [MultilinearPoly.boolToRing]
                dsimp only [Ps', Ps] at hsum
                simp only [hsum]
                split_ifs <;> ring
              by_cases hand : (AC0ModPCircuit.bigAnd cs).eval x = true
              · have hallt : ∀ j : Fin cs.length, w j = false := by
                  intro j
                  dsimp only [AC0ModPCircuit.eval] at hand
                  rw [AC0ModPCircuit.evalListAll_eq, List.all_eq_true] at hand
                  simp [w, hand _ (List.getElem_mem j.isLt)]
                have hemp : (Finset.univ.filter fun A : Fin r → Fin cs.length → ZMod p =>
                    MultilinearPoly.eval (randCircuitPoly (p := p) r (.bigAnd cs) (A, ωs))
                      (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing ((AC0ModPCircuit.bigAnd cs).eval x)) = ∅ := by
                  ext A
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                    iff_false, not_not, hev, hand, MultilinearPoly.boolToRing, ↓reduceIte]
                  simp [hallt]
                rw [hemp, Finset.card_empty]; simp
              · have handf : (AC0ModPCircuit.bigAnd cs).eval x = false := Bool.eq_false_iff.mpr hand
                dsimp only [AC0ModPCircuit.eval] at handf
                rw [AC0ModPCircuit.evalListAll_eq, List.all_eq_false] at handf
                obtain ⟨c, hc, hcf⟩ := handf
                obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
                have hcf' : (cs[k]'hk).eval x = false := Bool.eq_false_iff.mpr hcf
                have hfilt : (Finset.univ.filter fun A : Fin r → Fin cs.length → ZMod p =>
                    MultilinearPoly.eval (randCircuitPoly (p := p) r (.bigAnd cs) (A, ωs))
                      (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing ((AC0ModPCircuit.bigAnd cs).eval x)) =
                    Finset.univ.filter fun A : Fin r → Fin cs.length → ZMod p =>
                      ∀ t : Fin r, ∑ j : Fin cs.length,
                        A t j * MultilinearPoly.boolToRing (R := ZMod p) (w j) = 0 := by
                  ext A
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev]
                  have hf2 : (AC0ModPCircuit.bigAnd cs).eval x = false := Bool.eq_false_iff.mpr hand
                  rw [hf2]
                  simp only [MultilinearPoly.boolToRing, Bool.false_eq_true, ↓reduceIte]
                  split_ifs with h
                  · simp [h]
                  · simp [h]
                rw [hfilt]
                have hw0 : MultilinearPoly.boolToRing (R := ZMod p) (w ⟨k, hk⟩) ≠ 0 := by
                  simp [w, hcf', MultilinearPoly.boolToRing]
                exact Nat.le_of_eq (card_matrix_mulVec_eq (p := p)
                  (fun j => MultilinearPoly.boolToRing (R := ZMod p) (w j)) ⟨k, hk⟩ hw0 (fun _ => 0))
            have hbound := card_prod_union_bound
              (P := fun (A : Fin r → Fin cs.length → ZMod p) (ωs : CircuitSeedList p r cs) =>
                MultilinearPoly.eval (randCircuitPoly (p := p) r (.bigAnd cs) (A, ωs))
                  (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((AC0ModPCircuit.bigAnd cs).eval x))
              BadB (p ^ r) hgood
            have hprod_card : Fintype.card (CircuitSeed p r (.bigAnd cs)) =
                Fintype.card (Fin r → Fin cs.length → ZMod p) * Fintype.card (CircuitSeedList p r cs) :=
              Fintype.card_prod _ _
            rw [hprod_card]
            calc p ^ r * _
                  ≤ Fintype.card (Fin r → Fin cs.length → ZMod p) *
                      (p ^ r * (Finset.univ.filter BadB).card + Fintype.card (CircuitSeedList p r cs)) :=
                    hbound
              _ ≤ Fintype.card (Fin r → Fin cs.length → ZMod p) *
                      (AC0ModPCircuit.size.listSumSize cs * Fintype.card (CircuitSeedList p r cs) +
                        Fintype.card (CircuitSeedList p r cs)) :=
                    Nat.mul_le_mul_left _ (Nat.add_le_add_right hcs _)
              _ = (1 + AC0ModPCircuit.size.listSumSize cs) *
                      (Fintype.card (Fin r → Fin cs.length → ZMod p) * Fintype.card (CircuitSeedList p r cs)) := by
                    ring
  exact haux C.size C (Nat.le_refl _)

/-- **Simultaneous Family Pointwise Smolensky Bound (`bkz_family_pointwise_smolensky`):**
given any finite list `Cs` of `AC0ModPCircuit p n` circuits and any fixed input `x : Fin n → Bool`,
over the product seed space `CircuitSeedList p r Cs`, the fraction of seeds erring on *at least one*
circuit `C ∈ Cs` at `x` is at most `(∑ C ∈ Cs, C.size) / p ^ r`. -/
theorem bkz_family_pointwise_smolensky {r n : Nat} (hr : 1 ≤ r)
    (Cs : List (AC0ModPCircuit p n)) (x : Fin n → Bool) :
    p ^ r * (Finset.univ.filter fun ωs : CircuitSeedList p r Cs =>
      ∃ j : Fin Cs.length,
        MultilinearPoly.eval (randCircuitPolyAt (p := p) r Cs ωs j)
          (MultilinearPoly.boolVecToRing x) ≠
        MultilinearPoly.boolToRing ((Cs[j.val]'j.isLt).eval x)).card ≤
      AC0ModPCircuit.size.listSumSize Cs * Fintype.card (CircuitSeedList p r Cs) := by
  classical
  induction Cs with
  | nil =>
      have hemp : (Finset.univ.filter fun ωs : CircuitSeedList p r ([] : List (AC0ModPCircuit p n)) =>
          ∃ j : Fin ([] : List (AC0ModPCircuit p n)).length,
            MultilinearPoly.eval (randCircuitPolyAt (p := p) r [] ωs j)
              (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing ((([] : List (AC0ModPCircuit p n)).get j).eval x)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ ⟨j, _⟩ => Fin.elim0 j
      simpa only [List.get_eq_getElem] using (by rw [hemp, Finset.card_empty]; simp :
        p ^ r * (Finset.univ.filter fun ωs : CircuitSeedList p r ([] : List (AC0ModPCircuit p n)) =>
          ∃ j : Fin ([] : List (AC0ModPCircuit p n)).length,
            MultilinearPoly.eval (randCircuitPolyAt (p := p) r [] ωs j)
              (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing ((([] : List (AC0ModPCircuit p n)).get j).eval x)).card ≤
        AC0ModPCircuit.size.listSumSize [] * Fintype.card (CircuitSeedList p r []))
  | cons c cs ih =>
      dsimp only [AC0ModPCircuit.size.listSumSize]
      have hc := bkz_pointwise_smolensky_prob (p := p) hr c x
      let Bad1 : Finset (CircuitSeed p r c) :=
        Finset.univ.filter fun ω =>
          MultilinearPoly.eval (randCircuitPoly (p := p) r c ω) (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing (c.eval x)
      let Bad2 : Finset (CircuitSeedList p r cs) :=
        Finset.univ.filter fun ωs =>
          ∃ j : Fin cs.length,
            MultilinearPoly.eval (randCircuitPolyAt (p := p) r cs ωs j)
              (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)
      have hsub : (Finset.univ.filter fun z : CircuitSeed p r c × CircuitSeedList p r cs =>
          ∃ j : Fin (c :: cs).length,
            MultilinearPoly.eval (randCircuitPolyAt (p := p) r (c :: cs) z j)
              (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing (((c :: cs).get j).eval x)) ⊆
          (Bad1 ×ˢ (Finset.univ : Finset (CircuitSeedList p r cs))) ∪
          ((Finset.univ : Finset (CircuitSeed p r c)) ×ˢ Bad2) := by
        intro ⟨ω, ωs⟩ hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, Bad1, Bad2] at hz ⊢
        obtain ⟨⟨k, hk⟩, hne⟩ := hz
        cases k with
        | zero => left; simpa [randCircuitPolyAt, randCircuitPolyList] using hne
        | succ k =>
            right
            exact ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩,
              by simpa [randCircuitPolyAt, randCircuitPolyList] using hne⟩
      have hcard := Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      simp only [Finset.card_product, Finset.card_univ, List.get_eq_getElem] at hcard
      have hprod_card : Fintype.card (CircuitSeedList p r (c :: cs)) =
          Fintype.card (CircuitSeed p r c) * Fintype.card (CircuitSeedList p r cs) :=
        Fintype.card_prod _ _
      rw [hprod_card]
      calc p ^ r * _
            ≤ p ^ r * (Bad1.card * Fintype.card (CircuitSeedList p r cs) +
                Fintype.card (CircuitSeed p r c) * Bad2.card) :=
              Nat.mul_le_mul_left _ hcard
        _ = (p ^ r * Bad1.card) * Fintype.card (CircuitSeedList p r cs) +
              Fintype.card (CircuitSeed p r c) * (p ^ r * Bad2.card) := by ring
        _ ≤ (c.size * Fintype.card (CircuitSeed p r c)) * Fintype.card (CircuitSeedList p r cs) +
              Fintype.card (CircuitSeed p r c) *
                (AC0ModPCircuit.size.listSumSize cs * Fintype.card (CircuitSeedList p r cs)) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_left _ ih)
        _ = (c.size + AC0ModPCircuit.size.listSumSize cs) *
              (Fintype.card (CircuitSeed p r c) * Fintype.card (CircuitSeedList p r cs)) := by ring

/-- **Exact Deterministic Seed Existence on Any Finite Domain (`bkz_exact_seed_on_finite_domain`):**
for any circuit family `Cs` and finite input set `X : Finset (Fin n → Bool)`, whenever
`(∑ C ∈ Cs, C.size) * X.card < p ^ r`, there exists a *single* deterministic seed `ωs` such that
every `randCircuitPoly` in the family agrees *exactly* with its circuit on *every* `x ∈ X`. -/
theorem bkz_exact_seed_on_finite_domain {r n : Nat} (hr : 1 ≤ r)
    (Cs : List (AC0ModPCircuit p n)) (X : Finset (Fin n → Bool))
    (hpr : AC0ModPCircuit.size.listSumSize Cs * X.card < p ^ r) :
    ∃ ωs : CircuitSeedList p r Cs,
      ∀ x ∈ X, ∀ j : Fin Cs.length,
        MultilinearPoly.eval (randCircuitPolyAt (p := p) r Cs ωs j)
          (MultilinearPoly.boolVecToRing x) =
        MultilinearPoly.boolToRing ((Cs[j.val]'j.isLt).eval x) := by
  classical
  let Bad : Finset (CircuitSeedList p r Cs) :=
    Finset.univ.filter fun ωs =>
      ∃ x ∈ X, ∃ j : Fin Cs.length,
        MultilinearPoly.eval (randCircuitPolyAt (p := p) r Cs ωs j)
          (MultilinearPoly.boolVecToRing x) ≠
        MultilinearPoly.boolToRing ((Cs[j.val]'j.isLt).eval x)
  have hsub : Bad ⊆ X.biUnion (fun x =>
      Finset.univ.filter fun ωs : CircuitSeedList p r Cs =>
        ∃ j : Fin Cs.length,
          MultilinearPoly.eval (randCircuitPolyAt (p := p) r Cs ωs j)
            (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing ((Cs[j.val]'j.isLt).eval x)) := by
    intro ωs hωs
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hωs ⊢
    obtain ⟨x, hx, j, hne⟩ := hωs
    exact ⟨x, hx, j, hne⟩
  have hbad_card : p ^ r * Bad.card ≤
      X.card * AC0ModPCircuit.size.listSumSize Cs * Fintype.card (CircuitSeedList p r Cs) := by
    calc p ^ r * Bad.card
          ≤ p ^ r * ∑ x ∈ X, (Finset.univ.filter fun ωs : CircuitSeedList p r Cs =>
              ∃ j : Fin Cs.length,
                MultilinearPoly.eval (randCircuitPolyAt (p := p) r Cs ωs j)
                  (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((Cs[j.val]'j.isLt).eval x)).card :=
            Nat.mul_le_mul_left _ (Nat.le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le)
      _ = ∑ x ∈ X, p ^ r * (Finset.univ.filter fun ωs : CircuitSeedList p r Cs =>
              ∃ j : Fin Cs.length,
                MultilinearPoly.eval (randCircuitPolyAt (p := p) r Cs ωs j)
                  (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((Cs[j.val]'j.isLt).eval x)).card :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ _x ∈ X, AC0ModPCircuit.size.listSumSize Cs * Fintype.card (CircuitSeedList p r Cs) :=
            Finset.sum_le_sum fun x _ => bkz_family_pointwise_smolensky (p := p) hr Cs x
      _ = X.card * AC0ModPCircuit.size.listSumSize Cs * Fintype.card (CircuitSeedList p r Cs) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
  have hΩ_pos : 0 < Fintype.card (CircuitSeedList p r Cs) :=
    Fintype.card_pos_iff.mpr ⟨default⟩
  have hlt : Bad.card < Fintype.card (CircuitSeedList p r Cs) := by
    have hmul : p ^ r * Bad.card < p ^ r * Fintype.card (CircuitSeedList p r Cs) := by
      calc p ^ r * Bad.card
            ≤ X.card * AC0ModPCircuit.size.listSumSize Cs * Fintype.card (CircuitSeedList p r Cs) :=
              hbad_card
        _ = (AC0ModPCircuit.size.listSumSize Cs * X.card) * Fintype.card (CircuitSeedList p r Cs) := by
              ring
        _ < p ^ r * Fintype.card (CircuitSeedList p r Cs) :=
              Nat.mul_lt_mul_of_pos_right hpr hΩ_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hne : (Finset.univ \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub2 : Finset.univ ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hge := Finset.card_le_card hsub2
    rw [Finset.card_univ] at hge
    omega
  obtain ⟨ωs, hωs⟩ := hne
  have hnotbad : ωs ∉ Bad := (Finset.mem_sdiff.mp hωs).2
  refine ⟨ωs, fun x hx j => ?_⟩
  by_contra hne'
  exact hnotbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, j, hne'⟩)

/-- Boolean evaluator of `randCircuitPoly r C ω` on input `x`, returning `true` iff the polynomial
evaluates to `1` over `ZMod p`. -/
def randCircuitEval (r : Nat) {n : Nat} (C : AC0ModPCircuit p n) (x : Fin n → Bool)
    (ω : CircuitSeed p r C) : Bool :=
  decide (MultilinearPoly.eval (randCircuitPoly (p := p) r C ω) (MultilinearPoly.boolVecToRing x) = 1)

/-- **Majority-Boosted `BPP`-Style `AC⁰[p]` Polynomial Approximation (`bkz_circuit_majority_boost`):**
whenever `3 * C.size ≤ p ^ r`, evaluating `randCircuitEval r C` achieves `InAPC1_BPP` error `≤ 1/3`,
so `APC1RandomizedComplexity.apc1_bpp_error_amplification` boosts error exponentially to
`2^{-t}` over `12 * t` independent random seeds. -/
theorem bkz_circuit_majority_boost {r n : Nat} (hr : 1 ≤ r) (C : AC0ModPCircuit p n)
    (h3 : 3 * C.size ≤ p ^ r) (t : Nat) :
    InAPC1_BPP (randCircuitEval (p := p) r C) C.eval ∧
    ∀ x : Fin n → Bool,
      2 ^ t * (errSet (amplify (12 * t) (randCircuitEval (p := p) r C)) C.eval x).card ≤
        Fintype.card (Fin (12 * t) → CircuitSeed p r C) := by
  have hbpp : InAPC1_BPP (randCircuitEval (p := p) r C) C.eval := by
    rw [InAPC1_BPP, inAPC1_prBPP_iff_err]
    intro x _
    have hpt := bkz_pointwise_smolensky_prob (p := p) hr C x
    have hsub : errSet (randCircuitEval (p := p) r C) C.eval x ⊆
        Finset.univ.filter fun ω : CircuitSeed p r C =>
          MultilinearPoly.eval (randCircuitPoly (p := p) r C ω) (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing (C.eval x) := by
      intro ω hω
      rw [errSet, Finset.mem_filter] at hω
      have hne : randCircuitEval (p := p) r C x ω ≠ C.eval x := hω.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro heq
      apply hne
      dsimp only [randCircuitEval]
      rw [heq]
      cases C.eval x <;> simp [MultilinearPoly.boolToRing]
    have hcard := Finset.card_le_card hsub
    have hmul : p ^ r * (3 * (errSet (randCircuitEval (p := p) r C) C.eval x).card) ≤
        p ^ r * Fintype.card (CircuitSeed p r C) := by
      calc p ^ r * (3 * (errSet (randCircuitEval (p := p) r C) C.eval x).card)
            = 3 * (p ^ r * (errSet (randCircuitEval (p := p) r C) C.eval x).card) := by ring
        _ ≤ 3 * (p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
              MultilinearPoly.eval (randCircuitPoly (p := p) r C ω)
                (MultilinearPoly.boolVecToRing x) ≠
              MultilinearPoly.boolToRing (C.eval x)).card) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hcard)
        _ ≤ 3 * (C.size * Fintype.card (CircuitSeed p r C)) := Nat.mul_le_mul_left 3 hpt
        _ = (3 * C.size) * Fintype.card (CircuitSeed p r C) := by ring
        _ ≤ p ^ r * Fintype.card (CircuitSeed p r C) := Nat.mul_le_mul_right _ h3
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (Fact.out : p.Prime).pos r)
  refine ⟨hbpp, fun x => ?_⟩
  exact (apc1_bpp_error_amplification (randCircuitEval (p := p) r C) (fun _ => True)
    C.eval hbpp t x trivial).1

end PointwiseSmolensky

end PNP.BKZModularApproximateCountingCore
