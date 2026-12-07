/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SS11IdealMatchingCore
import PNP.SS11SpanningProcedureCore

/-!
# Flagship Theorems: Almost Optimal Rank Bound, Black-Box Depth-3 PIT, and Sharpness
(`SS11PolynomialTimePITAndSharpnessTheorem`)

This module establishes the three flagship theorems for Nitin Saxena and C. Seshadhri,
*"An Almost Optimal Rank Bound for Depth-3 Identities"*, *SIAM Journal on Computing*,
Vol. 40, Issue 1, pp. 200–224 (2011), `doi:10.1137/090770679` (*CCC '09*, pp. 137–148,
`doi:10.1109/ccc.2009.20`), over an arbitrary field `𝔽`:

1. **Flagship Theorem 1 (`ss11_depth3_almost_optimal_rank_bound` &
   `ss11_exponentially_improves_ds07_in_k_and_logd`):**
   - For every field `𝔽`, `k ≥ 2`, `d ≥ 1`, and every simple minimal zero `ΣΠΣ(k, d)` circuit `C`,
     `circuitRank C ≤ (k - 2) * (k * (k - 1) / 2) * (Nat.log 2 d + 2) ≤ k ^ 3 * (Nat.log 2 d + 1)`.
   - For `k = 3`, `circuitRank C ≤ Nat.log 2 d + 2` (exact sharp upper bound).
   - Explicitly separates Saxena–Seshadhri's `k ^ 3 * (Nat.log 2 d + 1)` bound from Dvir–Shpilka's
     `2 ^ (k ^ 2) * (Nat.log 2 d + 1) ^ (k - 2)` bound in both `k` and `log d`.
2. **Flagship Theorem 2 (`ss11_blackbox_quasipoly_depth3_pit`):**
   - Constructs the explicit rank-preserving polynomial projection
     `φ(t, y)_j = ∑_{r < m} t ^ ((r + 1) * j) * y_r` with `m = k ^ 3 * (Nat.log 2 d + 1) + 1`.
   - Proves via an elementary echelon/trailing-degree slope argument that this map preserves linear
     independence of every family of at most `m` vectors over `FractionRing (Polynomial 𝔽)`.
   - Combines the rank bound with deterministic grid non-vanishing to prove that for any finite
     subsets `S_t, S_y ⊆ 𝔽` with `d * m * n < S_t.card` and `d < S_y.card`, the explicit black-box
     hitting set `ss11HittingSet` of cardinality at most `S_t.card * S_y.card ^ m`
     (i.e. `(d * m * n + 1) * (d + 1) ^ (k ^ 3 * (Nat.log 2 d + 1) + 1)`) hits every nonzero
     `ΣΠΣ(k, d)` circuit `C` over `𝔽`.
   - *Honest exponent note:* With `rank ≤ O(k³ log d)`, rank-preserving projection yields
     quasipolynomial black-box hitting sets of size `(n · d) · (d + 1)^{O(k³ log d)}` for constant
     `k` (exponentially tighter in both `k` and `log d` than Dvir–Shpilka's
     `(d + 1)^{2^{O(k²)} (log d)^{k-2}}`). Removing the final `log d` factor from the hitting-set
     exponent to obtain `d^{O(k²)}` uses the separate Chinese-remaindering hitting-set construction
     of Saxena and Seshadhri (2012, *SIAM J. Comput.* 41(5):1285–1298, `doi:10.1137/10848232`).
3. **Flagship Theorem 3 (`ss11_rank_omega_log_d_lower_bound` & Kernel-Checked Witnesses):**
   - Constructs for every `r ≥ 2` the `𝔽₂` additive-polynomial `ΣΠΣ(3, 2 ^ (r - 2))` circuit
     `G(x₀) + G(x₁) + G(x₀ + x₁) = 0` where `G(u) = ∏_{v ∈ V} (u + v)` over
     `V = span(x₂, ..., x_{r-1})`.
   - Proves unconditionally that this circuit is zero, simple, minimal, and has exact rank
     `r = Nat.log 2 (2 ^ (r - 2)) + 2`, matching `ss11_rank_bound_k3_sharp` to the exact additive
     constant.
   - Includes concrete kernel-checked `decide`/`ring` witnesses for `r = 3`, `r = 4`, and `k = 2`
     ideal matchings over `ℚ` and `ZMod 2`.
-/

set_option autoImplicit false

namespace PNP.SS11

open scoped BigOperators
open MvPolynomial

/-! ## Section 1: Flagship Theorem 1 and Quantitative Separation Over Dvir–Shpilka (2007) -/

section FlagshipRankBound

/-- The cubic Saxena–Seshadhri (2011) rank bound `k ^ 3 * (Nat.log 2 d + 1)`. -/
def ss11RankBound (k d : Nat) : Nat :=
  k ^ 3 * (Nat.log 2 d + 1)

/-- The Dvir–Shpilka (2007) benchmark rank bound `2 ^ (k ^ 2) * (Nat.log 2 d + 1) ^ (k - 2)`. -/
def ds07RankBound (k d : Nat) : Nat :=
  2 ^ (k ^ 2) * (Nat.log 2 d + 1) ^ (k - 2)

/-- **Flagship Theorem 1 (Saxena & Seshadhri 2011 Almost Optimal Rank Bound):** For every field
`𝔽`, `n, k, d : Nat` (`k ≥ 2`), and every simple minimal zero `ΣΠΣ(k, d)` circuit `C`:
1. `circuitRank C ≤ (k - 2) * (k * (k - 1) / 2) * (Nat.log 2 d + 2)`;
2. `circuitRank C ≤ ss11RankBound k d = k ^ 3 * (Nat.log 2 d + 1)`. -/
theorem ss11_depth3_almost_optimal_rank_bound {𝔽 : Type*} [Field 𝔽] {n k d : Nat}
    (C : SPSCircuit 𝔽 n k d) (hk : 2 ≤ k) (hzero : IsZero C) (hsimp : IsSimple C)
    (hmin : IsMinimal C) :
    circuitRank C ≤ (k - 2) * (k * (k - 1) / 2) * (Nat.log 2 d + 2) ∧
    circuitRank C ≤ ss11RankBound k d :=
  ⟨ss11_rank_bound_exact C hk hzero hsimp hmin,
   ss11_rank_bound_cubic C hk hzero hsimp hmin⟩

/-- Helper: `k ^ 3 < 2 ^ (k ^ 2)` for every `k ≥ 2`. -/
theorem cube_lt_two_pow_sq {k : Nat} (hk : 2 ≤ k) : k ^ 3 < 2 ^ (k ^ 2) := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : k ^ 3 < (2 ^ k) ^ 3 := Nat.pow_lt_pow_left h1 (by omega)
  have hpow : (2 ^ k) ^ 3 = 2 ^ (3 * k) := by rw [← Nat.pow_mul, mul_comm]
  rw [hpow] at h3
  by_cases hk2 : k = 2
  · subst hk2; decide
  · have hle : 3 * k ≤ k ^ 2 := by
      calc
        3 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        _ = k ^ 2 := by ring
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by omega) hle)

/-- **Quantitative Separation Over Dvir–Shpilka (2007):**
1. For every fixed `k ≥ 4`, `ss11RankBound k d` grows strictly slower than `(Nat.log 2 d) ^ (k - 2)`
   for all sufficiently large `d`;
2. For every `k ≥ 4` and `d ≥ 1`, `ss11RankBound k d < ds07RankBound k d`;
3. For every constant `c`, `c * k ^ 3 < 2 ^ (k ^ 2)` for all sufficiently large `k`. -/
theorem ss11_exponentially_improves_ds07_in_k_and_logd :
    (∀ k : Nat, 4 ≤ k → ∃ D : Nat, ∀ d : Nat, D ≤ d →
      ss11RankBound k d < (Nat.log 2 d) ^ (k - 2)) ∧
    (∀ k d : Nat, 4 ≤ k → 1 ≤ d → ss11RankBound k d < ds07RankBound k d) ∧
    (∀ c : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → c * k ^ 3 < 2 ^ (k ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    let L₀ := 2 * k ^ 3 + 2
    refine ⟨2 ^ L₀, fun d hd => ?_⟩
    have hL : L₀ ≤ Nat.log 2 d := by
      have h1 : Nat.log 2 (2 ^ L₀) = L₀ := Nat.log_pow (by omega) L₀
      rw [← h1]
      exact Nat.log_mono_right hd
    have hL_ge : 2 * k ^ 3 + 2 ≤ Nat.log 2 d := hL
    have hk2 : 2 ≤ k - 2 := by omega
    have hsq : (Nat.log 2 d) ^ 2 ≤ (Nat.log 2 d) ^ (k - 2) :=
      Nat.pow_le_pow_right (by omega) hk2
    have hstep : ss11RankBound k d < (Nat.log 2 d) ^ 2 := by
      unfold ss11RankBound
      have h1 : Nat.log 2 d + 1 ≤ 2 * Nat.log 2 d := by omega
      have h2 : k ^ 3 * (Nat.log 2 d + 1) ≤ k ^ 3 * (2 * Nat.log 2 d) :=
        Nat.mul_le_mul_left _ h1
      have h3 : k ^ 3 * (2 * Nat.log 2 d) = (2 * k ^ 3) * Nat.log 2 d := by ring
      have h4 : (2 * k ^ 3) * Nat.log 2 d < Nat.log 2 d * Nat.log 2 d :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h5 : Nat.log 2 d * Nat.log 2 d = (Nat.log 2 d) ^ 2 := by ring
      omega
    exact lt_of_lt_of_le hstep hsq
  · intro k d hk _
    unfold ss11RankBound ds07RankBound
    have h1 : k ^ 3 < 2 ^ (k ^ 2) := cube_lt_two_pow_sq (by omega)
    have h2 : Nat.log 2 d + 1 ≤ (Nat.log 2 d + 1) ^ (k - 2) :=
      Nat.le_self_pow (by omega) (Nat.log 2 d + 1)
    have hpos : 0 < Nat.log 2 d + 1 := Nat.succ_pos _
    calc
      k ^ 3 * (Nat.log 2 d + 1)
          < 2 ^ (k ^ 2) * (Nat.log 2 d + 1) := Nat.mul_lt_mul_of_pos_right h1 hpos
      _ ≤ 2 ^ (k ^ 2) * (Nat.log 2 d + 1) ^ (k - 2) := Nat.mul_le_mul_left _ h2
  · intro c
    refine ⟨c + 4, fun k hk => ?_⟩
    have hck : c * k ^ 3 < k ^ 4 := by
      have hck1 : c * k ^ 3 < k * k ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      have hk4 : k * k ^ 3 = k ^ 4 := by ring
      rwa [hk4] at hck1
    have hk4_lt : k ^ 4 < 2 ^ (k ^ 2) := by
      have hlt : k < 2 ^ k := Nat.lt_two_pow_self
      have h4 : k ^ 4 < (2 ^ k) ^ 4 := Nat.pow_lt_pow_left hlt (by omega)
      have hp : (2 ^ k) ^ 4 = 2 ^ (4 * k) := by rw [← Nat.pow_mul, mul_comm]
      rw [hp] at h4
      have h4k : 4 * k ≤ k ^ 2 := by
        calc
          4 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
          _ = k ^ 2 := by ring
      exact lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by omega) h4k)
    exact lt_trans hck hk4_lt

end FlagshipRankBound

/-! ## Section 2: Flagship Theorem 2 — Black-Box Quasipolynomial Depth-3 PIT -/

section BlackBoxPIT

variable {𝔽 : Type*} [Field 𝔽]

/-- Elementary Gaussian echelonization: any subspace `U : Submodule 𝔽 (Fin n → 𝔽)` of dimension `r`
admits a basis `u : Fin r → (Fin n → 𝔽)` with pairwise distinct leading nonzero coordinates
`piv : Fin r → Fin n` (`u a (piv a) = 1` and `∀ j < piv a, u a j = 0`). -/
theorem exists_echelon_basis_of_submodule {n r : Nat} (U : Submodule 𝔽 (Fin n → 𝔽))
    (hU : Module.finrank 𝔽 U = r) :
    ∃ (u : Fin r → (Fin n → 𝔽)) (piv : Fin r → Fin n),
      (∀ a : Fin r, u a ∈ U) ∧
      Function.Injective piv ∧
      (∀ a : Fin r, u a (piv a) = 1 ∧ ∀ j : Fin n, j < piv a → u a j = 0) ∧
      Submodule.span 𝔽 (Set.range u) = U := by
  classical
  induction r generalizing U with
  | zero =>
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hU
    refine ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
    rw [hbot]
    simp
  | succ m ih =>
    have hU_ne : U ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at hU
      omega
    have hex_nz : ∃ v ∈ U, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hU_ne
      rw [Submodule.eq_bot_iff]
      exact hall
    -- Find minimum coordinate `p₀ : Fin n` that is nonzero for some vector in `U`
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => ∃ v ∈ U, v j ≠ 0)
    have hS_ne : S.Nonempty := by
      obtain ⟨v, hvU, hvnz⟩ := hex_nz
      have hexj : ∃ j : Fin n, v j ≠ 0 := by
        by_contra h
        push Not at h
        exact hvnz (funext h)
      obtain ⟨j, hj⟩ := hexj
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, v, hvU, hj⟩⟩
    let p₀ : Fin n := S.min' hS_ne
    have hp₀_mem : p₀ ∈ S := Finset.min'_mem S hS_ne
    obtain ⟨v₀, hv₀U, hv₀p₀⟩ := (Finset.mem_filter.mp hp₀_mem).2
    have hU_lt : ∀ v ∈ U, ∀ j : Fin n, j < p₀ → v j = 0 := by
      intro v hvU j hj
      by_contra hne
      have hle := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, v, hvU, hne⟩)
      exact not_lt_of_ge hle hj
    let u₀ : Fin n → 𝔽 := (v₀ p₀)⁻¹ • v₀
    have hu₀U : u₀ ∈ U := U.smul_mem _ hv₀U
    have hu₀_p₀ : u₀ p₀ = 1 := by
      simp only [u₀, Pi.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hv₀p₀
    have hu₀_lt : ∀ j : Fin n, j < p₀ → u₀ j = 0 := fun j hj => hU_lt u₀ hu₀U j hj
    -- Define the codimension-1 kernel `U' = {v ∈ U | v p₀ = 0}`
    let evalP₀ : U →ₗ[𝔽] 𝔽 :=
      { toFun := fun v => (v : Fin n → 𝔽) p₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heval_surj : Function.Surjective evalP₀ := by
      intro c
      refine ⟨⟨c • u₀, U.smul_mem c hu₀U⟩, ?_⟩
      simp [evalP₀, hu₀_p₀]
    let U' : Submodule 𝔽 (Fin n → 𝔽) := (LinearMap.ker evalP₀).map U.subtype
    have hU'_le : U' ≤ U := by
      rintro v ⟨⟨w, hw⟩, _, rfl⟩
      exact hw
    have hU'_mem : ∀ v : Fin n → 𝔽, v ∈ U' ↔ v ∈ U ∧ v p₀ = 0 := by
      intro v
      constructor
      · rintro ⟨⟨w, hw⟩, hker, rfl⟩
        exact ⟨hw, hker⟩
      · rintro ⟨hvU, hvp₀⟩
        exact ⟨⟨v, hvU⟩, hvp₀, rfl⟩
    have hU'_dim : Module.finrank 𝔽 U' = m := by
      have hker_dim : Module.finrank 𝔽 (LinearMap.ker evalP₀) = m := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evalP₀
        have hrg : LinearMap.range evalP₀ = ⊤ := LinearMap.range_eq_top.mpr heval_surj
        rw [hrg, finrank_top, Module.finrank_self, hU] at hrn
        omega
      have hU'_eq : U' = LinearMap.range (U.subtype.comp (LinearMap.ker evalP₀).subtype) := by
        ext v
        simp only [U', Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
          Submodule.coe_subtype, Subtype.exists]
        constructor
        · rintro ⟨w, hw, hker, rfl⟩
          exact ⟨w, hw, hker, rfl⟩
        · rintro ⟨w, hw, hker, rfl⟩
          exact ⟨w, hw, hker, rfl⟩
      have hmap_eq : Module.finrank 𝔽 U' = Module.finrank 𝔽 (LinearMap.ker evalP₀) := by
        rw [hU'_eq]
        exact LinearEquiv.finrank_eq (LinearEquiv.ofInjective
          (U.subtype.comp (LinearMap.ker evalP₀).subtype)
          ((Submodule.injective_subtype U).comp (Submodule.injective_subtype _))).symm
      rw [hmap_eq, hker_dim]
    obtain ⟨u', piv', hu'U', hpiv'_inj, hu'_spec, hu'_span⟩ := ih U' hU'_dim
    let u : Fin (m + 1) → (Fin n → 𝔽) := Fin.cons u₀ u'
    let piv : Fin (m + 1) → Fin n := Fin.cons p₀ piv'
    have hpiv'_gt : ∀ a : Fin m, p₀ < piv' a := by
      intro a
      have haU' := hu'U' a
      have haU := (hU'_mem _).mp haU'
      have hne1 : u' a (piv' a) ≠ 0 := by rw [(hu'_spec a).1]; exact one_ne_zero
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hne1 (heq ▸ haU.2)
      · exact hne1 (hU_lt (u' a) haU.1 (piv' a) hlt)
    refine ⟨u, piv, ?_, ?_, ?_, ?_⟩
    · intro a
      refine Fin.cases hu₀U (fun b => hU'_le (hu'U' b)) a
    · intro a b
      refine Fin.cases (motive := fun a => piv a = piv b → a = b) ?_ (fun a' => ?_) a
      · refine Fin.cases (motive := fun b => piv 0 = piv b → (0 : Fin (m + 1)) = b)
          (fun _ => rfl) (fun b' h => absurd h (ne_of_lt (hpiv'_gt b'))) b
      · refine Fin.cases (motive := fun b => piv a'.succ = piv b → a'.succ = b)
          (fun h => absurd h (ne_of_gt (hpiv'_gt a')))
          (fun b' h => congrArg Fin.succ (hpiv'_inj h)) b
    · intro a
      refine Fin.cases ⟨hu₀_p₀, hu₀_lt⟩ (fun b => hu'_spec b) a
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact Fin.cases hu₀U (fun b => hU'_le (hu'U' b)) a
      · intro v hvU
        let w := v - v p₀ • u₀
        have hwU' : w ∈ U' := by
          rw [hU'_mem]
          refine ⟨U.sub_mem hvU (U.smul_mem _ hu₀U), ?_⟩
          simp [w, hu₀_p₀]
        have hw_span : w ∈ Submodule.span 𝔽 (Set.range u) := by
          rw [← hu'_span] at hwU'
          have hsub : Set.range u' ⊆ Set.range u := by
            rintro _ ⟨b, rfl⟩
            exact ⟨b.succ, rfl⟩
          exact Submodule.span_mono hsub hwU'
        have hu₀_span : u₀ ∈ Submodule.span 𝔽 (Set.range u) :=
          Submodule.subset_span ⟨0, rfl⟩
        have hv_eq : v = w + v p₀ • u₀ := by simp [w]
        rw [hv_eq]
        exact Submodule.add_mem _ hw_span (Submodule.smul_mem _ _ hu₀_span)

/-- The rank-preserving polynomial linear map sending `v : Fin n → 𝔽` to the vector in
`Fin m → Polynomial 𝔽` whose `s`-th entry is `∑ j : Fin n, C (v j) * X ^ ((s + 1) * j)`. -/
noncomputable def rankPresPolyVec (m n : Nat) (v : Fin n → 𝔽) : Fin m → Polynomial 𝔽 :=
  fun s => ∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ ((s.1 + 1) * j.1)

/-- The `𝔽`-linear map underlying `rankPresPolyVec`, lifted to `K := FractionRing (Polynomial 𝔽)`. -/
noncomputable def rankPresFracMap (𝔽 : Type*) [Field 𝔽] (m n : Nat) :
    (Fin n → 𝔽) →ₗ[𝔽] (Fin m → FractionRing (Polynomial 𝔽)) where
  toFun v s := algebraMap (Polynomial 𝔽) (FractionRing (Polynomial 𝔽)) (rankPresPolyVec m n v s)
  map_add' u v := by
    funext s
    simp only [rankPresPolyVec, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext s
    simp only [rankPresPolyVec, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum,
      RingHom.id_apply, Algebra.smul_def, map_sum]
    rfl

/-- Trailing-degree characterization of `rankPresPolyVec` on an echelon vector `u` with pivot `p`:
its `s`-th entry has coefficient `0` for all degrees `< (s + 1) * p` and coefficient `1` at degree
`(s + 1) * p`. -/
private theorem coeff_rankPresPolyVec_echelon {m n : Nat} {u : Fin n → 𝔽} {p : Fin n}
    (hp1 : u p = 1) (hplt : ∀ j : Fin n, j < p → u j = 0) (s : Fin m) :
    (rankPresPolyVec m n u s).coeff ((s.1 + 1) * p.1) = 1 ∧
    ∀ d : Nat, d < (s.1 + 1) * p.1 → (rankPresPolyVec m n u s).coeff d = 0 := by
  constructor
  · unfold rankPresPolyVec
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single p]
    · simp [hp1]
    · intro j _ hjp
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne : (s.1 + 1) * p.1 ≠ (s.1 + 1) * j.1 := by
        intro heq
        have hj : p.1 = j.1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s.1) heq
        exact hjp (Fin.ext hj.symm)
      simp [hne]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · intro d hd
    unfold rankPresPolyVec
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j < p
    · rw [hplt j hj]
      simp
    · have hle : p.1 ≤ j.1 := not_lt.mp hj
      have hne : d ≠ (s.1 + 1) * j.1 := by
        have : (s.1 + 1) * p.1 ≤ (s.1 + 1) * j.1 := Nat.mul_le_mul_left (s.1 + 1) hle
        omega
      simp [hne]

/-- Trailing-degree characterization of `q * rankPresPolyVec m n u s` for a polynomial
`q : Polynomial 𝔽` and an echelon vector `u` with pivot `p`. -/
private theorem coeff_mul_rankPresPolyVec_echelon {m n : Nat} {u : Fin n → 𝔽} {p : Fin n}
    (hp1 : u p = 1) (hplt : ∀ j : Fin n, j < p → u j = 0) (s : Fin m)
    (q : Polynomial 𝔽) :
    let e := q.natTrailingDegree + (s.1 + 1) * p.1
    (q * rankPresPolyVec m n u s).coeff e = q.trailingCoeff ∧
    ∀ d : Nat, d < e → (q * rankPresPolyVec m n u s).coeff d = 0 := by
  have hspec := coeff_rankPresPolyVec_echelon hp1 hplt s
  constructor
  · rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (q.natTrailingDegree, (s.1 + 1) * p.1)]
    · rw [hspec.1, mul_one, Polynomial.trailingCoeff]
    · intro xy hxy hne
      rw [Finset.mem_antidiagonal] at hxy
      by_cases h1 : xy.1 < q.natTrailingDegree
      · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h1, zero_mul]
      · by_cases h2 : xy.2 < (s.1 + 1) * p.1
        · rw [hspec.2 xy.2 h2, mul_zero]
        · exfalso
          apply hne
          ext <;> dsimp <;> omega
    · intro hmem
      exfalso
      exact hmem (Finset.mem_antidiagonal.mpr rfl)
  · intro d hd
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy => ?_
    rw [Finset.mem_antidiagonal] at hxy
    by_cases h1 : xy.1 < q.natTrailingDegree
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h1, zero_mul]
    · have h2 : xy.2 < (s.1 + 1) * p.1 := by omega
      rw [hspec.2 xy.2 h2, mul_zero]

/-- **Rank-Preserving Linear-Independence Theorem (Echelon / Trailing-Degree Slope Proof):**
For ANY subspace `U : Submodule 𝔽 (Fin n → 𝔽)` with `r = Module.finrank 𝔽 U ≤ m` and ANY echelon
basis `u : Fin r → (Fin n → 𝔽)` of `U`, the images `rankPresPolyVec m n (u a)` are linearly
independent over `Polynomial 𝔽` (hence over `FractionRing (Polynomial 𝔽)`). -/
theorem rankPresPolyVec_linearIndependent {m n r : Nat} (hrm : r ≤ m)
    {u : Fin r → (Fin n → 𝔽)} {piv : Fin r → Fin n}
    (hpiv_inj : Function.Injective piv)
    (hu : ∀ a : Fin r, u a (piv a) = 1 ∧ ∀ j : Fin n, j < piv a → u a j = 0) :
    ∀ q : Fin r → Polynomial 𝔽,
      (∀ s : Fin m, ∑ a : Fin r, q a * rankPresPolyVec m n (u a) s = 0) →
      ∀ a : Fin r, q a = 0 := by
  classical
  intro q hzero
  by_contra hnot
  push Not at hnot
  let A : Finset (Fin r) := Finset.univ.filter (fun a => q a ≠ 0)
  have hAne : A.Nonempty := by
    obtain ⟨a, ha⟩ := hnot
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  let f : Fin r → Nat → Nat := fun a t => (q a).natTrailingDegree + t * (piv a).1
  -- For every `t ∈ {1, ..., r}`, the minimizer set `L t ⊆ A` of `f · t` has at least two elements
  have hmin_two : ∀ (s : Fin r),
      let t := s.1 + 1
      let minVal := (A.image (fun a => f a t)).min' (hAne.image _)
      let L := A.filter (fun a => f a t = minVal)
      2 ≤ L.card := by
    intro s
    dsimp only
    let t := s.1 + 1
    let minVal := (A.image (fun a => f a t)).min' (hAne.image _)
    let L := A.filter (fun a => f a t = minVal)
    have hLne : L.Nonempty := by
      have hmem := Finset.min'_mem (A.image (fun a => f a t)) (hAne.image _)
      obtain ⟨a, haA, hfa⟩ := Finset.mem_image.mp hmem
      exact ⟨a, Finset.mem_filter.mpr ⟨haA, hfa⟩⟩
    by_contra hlt2
    change ¬ 2 ≤ L.card at hlt2
    have hL1 : L.card = 1 := by
      have hpos := Finset.card_pos.mpr hLne
      omega
    obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hL1
    have ha₀L : a₀ ∈ L := ha₀_eq ▸ Finset.mem_singleton_self a₀
    have ha₀A : a₀ ∈ A := (Finset.mem_filter.mp ha₀L).1
    have hqa₀ : q a₀ ≠ 0 := (Finset.mem_filter.mp ha₀A).2
    have hfa₀ : f a₀ t = minVal := (Finset.mem_filter.mp ha₀L).2
    let s_m : Fin m := ⟨s.1, Nat.lt_of_lt_of_le s.2 hrm⟩
    have hcoeff0 : (∑ a : Fin r, q a * rankPresPolyVec m n (u a) s_m).coeff minVal = 0 := by
      rw [hzero s_m, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hcoeff0
    have hsingle : (∑ a : Fin r, (q a * rankPresPolyVec m n (u a) s_m).coeff minVal) =
        (q a₀).trailingCoeff := by
      rw [Finset.sum_eq_single a₀]
      · have hspec := coeff_mul_rankPresPolyVec_echelon (hu a₀).1 (hu a₀).2 s_m (q a₀)
        have hsm : (q a₀).natTrailingDegree + (s_m.1 + 1) * (piv a₀).1 = minVal := hfa₀
        rw [← hsm]
        exact hspec.1
      · intro a _ ha_ne
        by_cases hqa : q a = 0
        · simp [hqa]
        · have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hqa⟩
          have hle : minVal ≤ f a t :=
            Finset.min'_le (A.image (fun b => f b t)) (f a t) (Finset.mem_image_of_mem _ haA)
          have hne_min : f a t ≠ minVal := by
            intro heq
            have haL : a ∈ L := Finset.mem_filter.mpr ⟨haA, heq⟩
            rw [ha₀_eq, Finset.mem_singleton] at haL
            exact ha_ne haL
          have hlt : minVal < f a t := lt_of_le_of_ne hle (Ne.symm hne_min)
          have hspec := coeff_mul_rankPresPolyVec_echelon (hu a).1 (hu a).2 s_m (q a)
          exact hspec.2 minVal hlt
      · intro hna; exact absurd (Finset.mem_univ a₀) hna
    rw [hsingle] at hcoeff0
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hqa₀ hcoeff0
  -- For each `s : Fin r`, let `pMin s` be the minimum `piv` among `L (s.1 + 1)`
  let L_of : Fin r → Finset (Fin r) := fun s =>
    let t := s.1 + 1
    let minVal := (A.image (fun a => f a t)).min' (hAne.image _)
    A.filter (fun a => f a t = minVal)
  have hL_ne : ∀ s : Fin r, (L_of s).Nonempty := fun s =>
    Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hmin_two s))
  let pMin : Fin r → Nat := fun s =>
    ((L_of s).image (fun a => (piv a).1)).min' ((hL_ne s).image _)
  let pMax : Fin r → Nat := fun s =>
    ((L_of s).image (fun a => (piv a).1)).max' ((hL_ne s).image _)
  have hpMin_lt_pMax : ∀ s : Fin r, pMin s < pMax s := by
    intro s
    have hcard_img : 2 ≤ ((L_of s).image (fun a => (piv a).1)).card := by
      rw [Finset.card_image_of_injective _ (fun a b hab => hpiv_inj (Fin.ext hab))]
      exact hmin_two s
    have hle : pMin s ≤ pMax s :=
      Finset.min'_le _ _ (Finset.max'_mem _ _)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hsub : (L_of s).image (fun a => (piv a).1) ⊆ {pMin s} := by
      intro x hx
      rw [Finset.mem_singleton]
      have h1 : pMin s ≤ x := Finset.min'_le _ x hx
      have h2 : x ≤ pMax s := Finset.le_max' _ x hx
      omega
    have hle1 : ((L_of s).image (fun a => (piv a).1)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  have hpMax_le_pMin_prev : ∀ (s₁ s₂ : Fin r), s₁.1 < s₂.1 → pMax s₂ ≤ pMin s₁ := by
    intro s₁ s₂ hlt
    have hmem2 := Finset.max'_mem ((L_of s₂).image (fun a => (piv a).1)) ((hL_ne s₂).image _)
    obtain ⟨b, hbL2, hbp⟩ := Finset.mem_image.mp hmem2
    have hmem1 := Finset.min'_mem ((L_of s₁).image (fun a => (piv a).1)) ((hL_ne s₁).image _)
    obtain ⟨a, haL1, hap⟩ := Finset.mem_image.mp hmem1
    dsimp only [pMax, pMin]
    rw [← hbp, ← hap]
    have haA : a ∈ A := (Finset.mem_filter.mp haL1).1
    have hbA : b ∈ A := (Finset.mem_filter.mp hbL2).1
    have h1 : f a (s₁.1 + 1) ≤ f b (s₁.1 + 1) := by
      have hfa := (Finset.mem_filter.mp haL1).2
      rw [hfa]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hbA)
    have h2 : f b (s₂.1 + 1) ≤ f a (s₂.1 + 1) := by
      have hfb := (Finset.mem_filter.mp hbL2).2
      rw [hfb]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ haA)
    simp only [f] at h1 h2
    -- `d_a + t₁ p_a ≤ d_b + t₁ p_b` and `d_b + t₂ p_b ≤ d_a + t₂ p_a` with `t₁ < t₂` ⇒ `p_b ≤ p_a`
    have hmul : (s₂.1 - s₁.1) * (piv b).1 ≤ (s₂.1 - s₁.1) * (piv a).1 := by
      have ht : s₂.1 + 1 = (s₁.1 + 1) + (s₂.1 - s₁.1) := by omega
      rw [ht, Nat.add_mul, Nat.add_mul] at h2
      linarith [h1, h2]
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  -- Count elements of `A` with `(piv a).1 ≤ pMin s`; drops by ≥ 1 at every step `s = 0, ..., r - 1`
  let countLe : Nat → Nat := fun x => (A.filter (fun a => (piv a).1 ≤ x)).card
  have hcount_bound : ∀ (k : Nat) (hk : k < r), countLe (pMin ⟨k, hk⟩) + (k + 1) ≤ A.card := by
    intro k
    induction k with
    | zero =>
      intro h0
      have hmemMax := Finset.max'_mem ((L_of ⟨0, h0⟩).image (fun a => (piv a).1))
        ((hL_ne ⟨0, h0⟩).image _)
      obtain ⟨b, hbL, hbp⟩ := Finset.mem_image.mp hmemMax
      have hbA : b ∈ A := (Finset.mem_filter.mp hbL).1
      have hlt : pMin ⟨0, h0⟩ < (piv b).1 := hbp ▸ hpMin_lt_pMax ⟨0, h0⟩
      have hb_not : b ∉ A.filter (fun a => (piv a).1 ≤ pMin ⟨0, h0⟩) := by
        simp only [Finset.mem_filter, not_and, not_le]
        intro _; exact hlt
      have hss : A.filter (fun a => (piv a).1 ≤ pMin ⟨0, h0⟩) ⊂ A :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => hb_not (heq.symm ▸ hbA)⟩
      have hlt_card := Finset.card_lt_card hss
      dsimp only [countLe]
      omega
    | succ k ih =>
      intro hk
      have hk0 : k < r := Nat.lt_of_succ_lt hk
      have hprev := ih hk0
      have hlt_p : pMin ⟨k + 1, hk⟩ < pMin ⟨k, hk0⟩ :=
        lt_of_lt_of_le (hpMin_lt_pMax ⟨k + 1, hk⟩)
          (hpMax_le_pMin_prev ⟨k, hk0⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k))
      have hmemMin := Finset.min'_mem ((L_of ⟨k, hk0⟩).image (fun a => (piv a).1))
        ((hL_ne ⟨k, hk0⟩).image _)
      obtain ⟨a₀, ha₀L, ha₀p⟩ := Finset.mem_image.mp hmemMin
      have ha₀A : a₀ ∈ A := (Finset.mem_filter.mp ha₀L).1
      have hss : A.filter (fun a => (piv a).1 ≤ pMin ⟨k + 1, hk⟩) ⊂
          A.filter (fun a => (piv a).1 ≤ pMin ⟨k, hk0⟩) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro a ha
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨ha.1, le_of_lt (lt_of_le_of_lt ha.2 hlt_p)⟩
        · intro heq
          have ha₀p' : (piv a₀).1 = pMin ⟨k, hk0⟩ := ha₀p
          have ha₀_in : a₀ ∈ A.filter (fun a => (piv a).1 ≤ pMin ⟨k, hk0⟩) :=
            Finset.mem_filter.mpr ⟨ha₀A, le_of_eq ha₀p'⟩
          rw [← heq, Finset.mem_filter] at ha₀_in
          have hle_next : (piv a₀).1 ≤ pMin ⟨k + 1, hk⟩ := ha₀_in.2
          omega
      have hlt_card := Finset.card_lt_card hss
      dsimp only [countLe] at hprev ⊢
      omega
  have hr_pos : 0 < r := Fin.pos hAne.choose
  have hlast := hcount_bound (r - 1) (by omega)
  have hA_le : A.card ≤ r := by
    calc
      A.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ A
      _ = r := Fintype.card_fin r
  have hcount_pos : 1 ≤ countLe (pMin ⟨r - 1, by omega⟩) := by
    have hmem := Finset.min'_mem ((L_of ⟨r - 1, by omega⟩).image (fun a => (piv a).1))
      ((hL_ne ⟨r - 1, by omega⟩).image _)
    obtain ⟨a, haL, hap⟩ := Finset.mem_image.mp hmem
    have haA : a ∈ A := (Finset.mem_filter.mp haL).1
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, le_of_eq hap⟩⟩
  omega

/-- Lifting `rankPresPolyVec_linearIndependent` to `K := FractionRing (Polynomial 𝔽)`: for every
subspace `U : Submodule 𝔽 (Fin n → 𝔽)` with `Module.finrank 𝔽 U ≤ m`, the `K`-span of
`rankPresFracMap 𝔽 m n '' U` has `K`-dimension equal to `Module.finrank 𝔽 U` (in particular,
`rankPresFracMap` maps any `𝔽`-basis of `U` to a `K`-linearly independent family). -/
theorem rankPresFracMap_preserves_linIndep {m n r : Nat} (hrm : r ≤ m)
    (U : Submodule 𝔽 (Fin n → 𝔽)) (hU : Module.finrank 𝔽 U = r) :
    ∃ u : Fin r → (Fin n → 𝔽),
      (∀ a : Fin r, u a ∈ U) ∧
      Submodule.span 𝔽 (Set.range u) = U ∧
      LinearIndependent (FractionRing (Polynomial 𝔽))
        (fun a : Fin r => rankPresFracMap 𝔽 m n (u a)) := by
  classical
  obtain ⟨u, piv, huU, hpiv_inj, hu_spec, hspan⟩ := exists_echelon_basis_of_submodule U hU
  refine ⟨u, huU, hspan, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Clear denominators of `g : Fin r → FractionRing (Polynomial 𝔽)` via a common nonzero `D : Polynomial 𝔽`
  let K := FractionRing (Polynomial 𝔽)
  have hex_rep : ∀ a : Fin r, ∃ (num den : Polynomial 𝔽), den ≠ 0 ∧
      algebraMap (Polynomial 𝔽) K den * g a = algebraMap (Polynomial 𝔽) K num := by
    intro a
    obtain ⟨⟨num, den⟩, hrep⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial 𝔽)) (g a)
    refine ⟨num, den.1, nonZeroDivisors.ne_zero den.2, ?_⟩
    simpa [mul_comm] using hrep
  let den : Fin r → Polynomial 𝔽 := fun a => (hex_rep a).choose_spec.choose
  let num : Fin r → Polynomial 𝔽 := fun a => (hex_rep a).choose
  have hden_ne : ∀ a : Fin r, den a ≠ 0 := fun a => (hex_rep a).choose_spec.choose_spec.1
  have hrep : ∀ a : Fin r, algebraMap (Polynomial 𝔽) K (den a) * g a =
      algebraMap (Polynomial 𝔽) K (num a) := fun a => (hex_rep a).choose_spec.choose_spec.2
  let D : Polynomial 𝔽 := ∏ b : Fin r, den b
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun b _ => hden_ne b)
  let q : Fin r → Polynomial 𝔽 := fun a => (∏ b ∈ Finset.univ.erase a, den b) * num a
  have hDq : ∀ a : Fin r, algebraMap (Polynomial 𝔽) K D * g a =
      algebraMap (Polynomial 𝔽) K (q a) := by
    intro a
    have hD_eq : D = (∏ b ∈ Finset.univ.erase a, den b) * den a := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ a)).symm
    rw [hD_eq, map_mul, mul_assoc, hrep a, ← map_mul]
  have hq_zero : ∀ s : Fin m, ∑ a : Fin r, q a * rankPresPolyVec m n (u a) s = 0 := by
    intro s
    apply IsFractionRing.injective (Polynomial 𝔽) K
    rw [map_zero, map_sum]
    have hterm : ∀ a : Fin r,
        algebraMap (Polynomial 𝔽) K (q a * rankPresPolyVec m n (u a) s) =
          algebraMap (Polynomial 𝔽) K D * (g a * rankPresFracMap 𝔽 m n (u a) s) := by
      intro a
      rw [map_mul, ← hDq a, mul_assoc]
      rfl
    rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum]
    have hgs : ∑ a : Fin r, g a * rankPresFracMap 𝔽 m n (u a) s = 0 := by
      have h1 := congrFun hg s
      simpa [Finset.sum_apply] using h1
    rw [hgs, mul_zero]
  have hq0 := rankPresPolyVec_linearIndependent hrm hpiv_inj hu_spec q hq_zero
  intro a
  have h1 : algebraMap (Polynomial 𝔽) K D * g a = 0 := by
    rw [hDq a, hq0 a, map_zero]
  have hDK : algebraMap (Polynomial 𝔽) K D ≠ 0 := by
    intro h0
    exact hD_ne (IsFractionRing.injective (Polynomial 𝔽) K (by simpa using h0))
  exact (mul_eq_zero.mp h1).resolve_left hDK

/-- Lift a `ProdGate 𝔽 n d` through `rankPresFracMap 𝔽 m n` to a `ProdGate K m d` over
`K := FractionRing (Polynomial 𝔽)`. -/
noncomputable def liftGateToFrac (m : Nat) {n d : Nat} (T : ProdGate 𝔽 n d) (hm : 1 ≤ m) :
    ProdGate (FractionRing (Polynomial 𝔽)) m d where
  coeff := algebraMap (Polynomial 𝔽) (FractionRing (Polynomial 𝔽)) (Polynomial.C T.coeff)
  factors := T.factors.map (rankPresFracMap 𝔽 m n)
  factors_len_le := by simpa using T.factors_len_le
  factors_ne_zero := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have hvnz : v ≠ 0 := T.factors_ne_zero v hv
    have hdim1 : Module.finrank 𝔽 (Submodule.span 𝔽 {v}) = 1 := finrank_span_singleton hvnz
    obtain ⟨u, hu, hspan, hlin⟩ :=
      rankPresFracMap_preserves_linIndep hm (Submodule.span 𝔽 {v}) hdim1
    have hu0_mem : u 0 ∈ Submodule.span 𝔽 {v} := hu 0
    rw [Submodule.mem_span_singleton] at hu0_mem
    obtain ⟨c, hc⟩ := hu0_mem
    intro h0
    have hu0_zero : rankPresFracMap 𝔽 m n (u 0) = 0 := by
      rw [← hc, map_smul, h0, smul_zero]
    exact hlin.ne_zero 0 hu0_zero

/-- Lift a `ΣΠΣ(k, d)` circuit `C` over `𝔽` in `n` variables to a `ΣΠΣ(k, d)` circuit over
`K := FractionRing (Polynomial 𝔽)` in `m` variables via `rankPresFracMap 𝔽 m n`. -/
noncomputable def liftCircuitToFrac (m : Nat) {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hm : 1 ≤ m) : SPSCircuit (FractionRing (Polynomial 𝔽)) m k d :=
  fun i => liftGateToFrac m (C i) hm

/-- The algebra homomorphism `MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin m) K` induced by
`rankPresFracMap 𝔽 m n`. -/
noncomputable def rankPresAlgRingHom (𝔽 : Type*) [Field 𝔽] (m n : Nat) :
    MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin m) (FractionRing (Polynomial 𝔽)) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((algebraMap (Polynomial 𝔽) (FractionRing (Polynomial 𝔽))).comp Polynomial.C))
    (fun i => linForm (rankPresFracMap 𝔽 m n (Pi.single i 1)))

/-- `rankPresAlgRingHom` maps `linForm v` directly to `linForm (rankPresFracMap 𝔽 m n v)`. -/
theorem rankPresAlgRingHom_linForm (m n : Nat) (v : Fin n → 𝔽) :
    rankPresAlgRingHom 𝔽 m n (linForm v) = linForm (rankPresFracMap 𝔽 m n v) := by
  classical
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : 𝔽) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : rankPresAlgRingHom 𝔽 m n (linForm v) =
      ∑ i : Fin n, MvPolynomial.C (algebraMap (Polynomial 𝔽) (FractionRing (Polynomial 𝔽))
        (Polynomial.C (v i))) * linForm (rankPresFracMap 𝔽 m n (Pi.single i 1)) := by
    simp [linForm, rankPresAlgRingHom]
  rw [h1]
  have h2 : ∀ i : Fin n,
      MvPolynomial.C (algebraMap (Polynomial 𝔽) (FractionRing (Polynomial 𝔽))
        (Polynomial.C (v i))) * linForm (rankPresFracMap 𝔽 m n (Pi.single i 1)) =
      linForm (rankPresFracMap 𝔽 m n (v i • Pi.single i 1)) := by
    intro i
    rw [← linForm_smul, map_smul]
    congr 1
    funext s
    simp only [Pi.smul_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply 𝔽 (Polynomial 𝔽) (FractionRing (Polynomial 𝔽))]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← linForm_sum, ← map_sum, ← hv]

/-- `rankPresAlgRingHom` maps `evalGate (C i)` to `evalGate (liftCircuitToFrac m C hm i)`. -/
theorem rankPresAlgRingHom_evalGate (m : Nat) {n d : Nat} (T : ProdGate 𝔽 n d) (hm : 1 ≤ m) :
    rankPresAlgRingHom 𝔽 m n (evalGate T) = evalGate (liftGateToFrac m T hm) := by
  simp only [evalGate, liftGateToFrac, map_mul]
  congr 1
  · simp [rankPresAlgRingHom]
  · generalize T.factors = L
    induction L with
    | nil => simp
    | cons v rest ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih, rankPresAlgRingHom_linForm]

/-- `rankPresAlgRingHom` maps `evalPoly C` to `evalPoly (liftCircuitToFrac m C hm)`. -/
theorem rankPresAlgRingHom_evalPoly (m : Nat) {n k d : Nat} (C : SPSCircuit 𝔽 n k d) (hm : 1 ≤ m) :
    rankPresAlgRingHom 𝔽 m n (evalPoly C) = evalPoly (liftCircuitToFrac m C hm) := by
  simp only [evalPoly, map_sum, liftCircuitToFrac]
  exact Finset.sum_congr rfl fun i _ => rankPresAlgRingHom_evalGate m (C i) hm

/-- **Injectivity on Small-Rank Subalgebras:** If `U : Submodule 𝔽 (Fin n → 𝔽)` has
`Module.finrank 𝔽 U ≤ m`, then `rankPresAlgRingHom 𝔽 m n` is injective on `subalgebraOfSubspace U`. -/
theorem rankPresAlgRingHom_injective_on_subalgebra {m n : Nat}
    (U : Submodule 𝔽 (Fin n → 𝔽)) (hU : Module.finrank 𝔽 U ≤ m)
    {p : MvPolynomial (Fin n) 𝔽} (hp : p ∈ subalgebraOfSubspace U)
    (h0 : rankPresAlgRingHom 𝔽 m n p = 0) : p = 0 := by
  classical
  let K := FractionRing (Polynomial 𝔽)
  obtain ⟨u, huU, hspan, hlin⟩ :=
    rankPresFracMap_preserves_linIndep hU U rfl
  let r := Module.finrank 𝔽 U
  let L_𝔽 : (Fin r → 𝔽) →ₗ[𝔽] (Fin n → 𝔽) :=
    { toFun := fun c => ∑ a : Fin r, c a • u a
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun α c => by simp [Finset.smul_sum, smul_smul] }
  have hsub_le : subalgebraOfSubspace U ≤ (linAlgHom L_𝔽).range := by
    rw [subalgebraOfSubspace, Algebra.adjoin_le_iff]
    rintro _ ⟨v, hvU, rfl⟩
    have hvU' : v ∈ Submodule.span 𝔽 (Set.range u) := hspan.symm ▸ hvU
    rw [Submodule.mem_span_range_iff_exists_fun] at hvU'
    obtain ⟨c, hc⟩ := hvU'
    refine ⟨linForm c, ?_⟩
    change linAlgHom L_𝔽 (linForm c) = linForm v
    rw [linAlgHom_linForm]
    exact congrArg linForm hc
  obtain ⟨q, rfl⟩ := hsub_le hp
  -- Show `(rankPresAlgRingHom 𝔽 m n) (linAlgHom L_𝔽 q) = linAlgHom L_K (MvPolynomial.map ι q)`
  let ι : 𝔽 →+* K := (algebraMap (Polynomial 𝔽) K).comp Polynomial.C
  have hι_inj : Function.Injective ι :=
    (IsFractionRing.injective (Polynomial 𝔽) K).comp Polynomial.C_injective
  let L_K : (Fin r → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun c => ∑ a : Fin r, c a • rankPresFracMap 𝔽 m n (u a)
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun α c => by simp [Finset.smul_sum, smul_smul] }
  have hL_K_inj : Function.Injective L_K := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    funext a
    exact (Fintype.linearIndependent_iff.mp hlin c hc) a
  have hcomm : (rankPresAlgRingHom 𝔽 m n).comp (linAlgHom L_𝔽).toRingHom =
      (linAlgHom L_K).toRingHom.comp (MvPolynomial.map ι) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, linAlgHom,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, rankPresAlgRingHom,
        MvPolynomial.eval₂Hom_C]
      rfl
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, linAlgHom_X,
        MvPolynomial.map_X, rankPresAlgRingHom_linForm]
      congr 1
      have h1 : L_𝔽 (Pi.single a 1) = u a := by
        simp [L_𝔽, Pi.single_apply]
      have h2 : L_K (Pi.single a 1) = rankPresFracMap 𝔽 m n (u a) := by
        simp [L_K, Pi.single_apply]
      rw [h1, h2]
  have hmap0 : linAlgHom L_K (MvPolynomial.map ι q) = 0 := by
    have h1 := RingHom.congr_fun hcomm q
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    rw [← h1]
    exact h0
  have hqK0 : MvPolynomial.map ι q = 0 :=
    linAlgHom_injective hL_K_inj (by simpa using hmap0)
  have hq0 : q = 0 := MvPolynomial.map_injective ι hι_inj (by simpa using hqK0)
  rw [hq0, map_zero]

/-- **Rank-Preserving Non-Vanishing Theorem:** Let `m := ss11RankBound k d + 1` (`k ≥ 2`).
For EVERY nonzero `ΣΠΣ(k, d)` circuit `C` over `𝔽` in `n` variables, the lifted circuit
`liftCircuitToFrac m C _` over `K := FractionRing (Polynomial 𝔽)` in `m` variables is **nonzero**! -/
theorem ss11_rank_preserving_projection_nonzero {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hk : 2 ≤ k) (hnz : evalPoly C ≠ 0) :
    evalPoly (liftCircuitToFrac (ss11RankBound k d + 1) C (Nat.succ_pos _)) ≠ 0 := by
  classical
  let m := ss11RankBound k d + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  let K := FractionRing (Polynomial 𝔽)
  -- Step 1: Pass to a nonempty subset `S₀ ⊆ Finset.univ` with `∑ i ∈ S₀, evalGate (C i) = evalPoly C`
  -- having NO nonempty subset summing to `0`.
  intro hlift0
  have hex_S₀ : ∃ S₀ : Finset (Fin k), S₀.Nonempty ∧
      (∑ i ∈ S₀, evalGate (C i) = evalPoly C) ∧
      (∀ J ⊆ S₀, J.Nonempty → ∑ i ∈ J, evalGate (C i) ≠ 0) := by
    have hrec : ∀ (c : Nat) (S : Finset (Fin k)), S.card = c →
        (∑ i ∈ S, evalGate (C i) = evalPoly C) →
        ∃ S₀ ⊆ S, S₀.Nonempty ∧ (∑ i ∈ S₀, evalGate (C i) = evalPoly C) ∧
          (∀ J ⊆ S₀, J.Nonempty → ∑ i ∈ J, evalGate (C i) ≠ 0) := by
      intro c
      induction c using Nat.strong_induction_on with
      | _ c ih =>
        intro S hSc hSeq
        have hSne : S.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          rw [h, Finset.sum_empty] at hSeq
          exact hnz hSeq.symm
        by_cases hgood : ∀ J ⊆ S, J.Nonempty → ∑ i ∈ J, evalGate (C i) ≠ 0
        · exact ⟨S, Finset.Subset.refl S, hSne, hSeq, hgood⟩
        · push Not at hgood
          obtain ⟨J, hJS, hJne, hJ0⟩ := hgood
          let S' := S \ J
          have hS'sum : ∑ i ∈ S', evalGate (C i) = evalPoly C := by
            have hadd := Finset.sum_sdiff hJS (f := fun i => evalGate (C i))
            rw [hJ0, add_zero] at hadd
            exact hadd.trans hSeq
          have hS'lt : S'.card < c := by
            rw [← hSc]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
            intro heq
            obtain ⟨j, hj⟩ := hJne
            have hjS : j ∈ S := hJS hj
            rw [← heq] at hjS
            exact (Finset.mem_sdiff.mp hjS).2 hj
          obtain ⟨S₀, hS₀S', hS₀ne, hS₀eq, hS₀good⟩ := ih S'.card hS'lt S' rfl hS'sum
          exact ⟨S₀, hS₀S'.trans Finset.sdiff_subset, hS₀ne, hS₀eq, hS₀good⟩
    obtain ⟨S₀, _, h1, h2, h3⟩ := hrec k Finset.univ (Fintype.card_fin k) rfl
    exact ⟨S₀, h1, h2, h3⟩
  obtain ⟨S₀, hS₀ne, hS₀eq, hS₀nozero⟩ := hex_S₀
  have hS₀_lift0 : ∑ i ∈ S₀, evalGate (liftCircuitToFrac m C hm i) = 0 := by
    have h1 := congrArg (rankPresAlgRingHom 𝔽 m n) hS₀eq
    rw [map_sum, rankPresAlgRingHom_evalPoly m C hm, hlift0] at h1
    have hterm : ∀ i ∈ S₀,
        rankPresAlgRingHom 𝔽 m n (evalGate (C i)) = evalGate (liftCircuitToFrac m C hm i) :=
      fun i _ => rankPresAlgRingHom_evalGate m (C i) hm
    rwa [Finset.sum_congr rfl hterm] at h1
  -- Extract a minimal nonempty zero subset `J ⊆ S₀` of the lifted circuit!
  obtain ⟨J, hJS₀, hJne, hJ0, hJmin⟩ :=
    exists_minimal_zero_subset S₀ (fun i => evalGate (liftCircuitToFrac m C hm i)) hS₀ne hS₀_lift0
  have hJ_nz_orig : ∑ i ∈ J, evalGate (C i) ≠ 0 := hS₀nozero J hJS₀ hJne
  have hJ_coeff_ne : ∀ i ∈ J, (C i).coeff ≠ 0 := by
    intro i hi
    have hne := hS₀nozero {i} (Finset.singleton_subset_iff.mpr (hJS₀ hi)) (Finset.singleton_nonempty i)
    rw [Finset.sum_singleton] at hne
    exact mt (evalGate_eq_zero_iff (C i)).mpr hne
  have hJ_card_ge2 : 2 ≤ J.card := by
    by_contra hlt2
    have h1 : J.card = 1 := by
      have hpos := Finset.card_pos.mpr hJne
      omega
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton] at hJ0
    have hc0 : (liftCircuitToFrac m C hm i₀).coeff = 0 := (evalGate_eq_zero_iff _).mp hJ0
    have hc_orig : (C i₀).coeff = 0 := by
      apply Polynomial.C_injective
      exact IsFractionRing.injective (Polynomial 𝔽) K (by simpa [liftCircuitToFrac, liftGateToFrac] using hc0)
    exact hJ_coeff_ne i₀ (Finset.mem_singleton_self i₀) hc_orig
  -- Cancel exact common collinear factors across `J` in `𝔽`!
  obtain ⟨j₀, hj₀⟩ := hJne
  let exactRes := removeSharedAux (⊥ : Submodule 𝔽 (Fin n → 𝔽)) J
    (C j₀).factors (fun j => (C j).factors)
  let T0 := exactRes.1
  let H := exactRes.2
  have hexSpec := removeSharedAux_spec (⊥ : Submodule 𝔽 (Fin n → 𝔽)) J
    (C j₀).factors (fun j => (C j).factors)
  let c0 : Fin k → 𝔽 := fun j =>
    if hj : j ∈ J then (C j).coeff * (hexSpec.2.2.1 j hj).choose else 1
  have hc0_ne : ∀ j ∈ J, c0 j ≠ 0 := by
    intro j hj
    simp only [c0, hj, ↓reduceDIte]
    exact mul_ne_zero (hJ_coeff_ne j hj) (hexSpec.2.2.1 j hj).choose_spec.1
  have hH_fac : ∀ j ∈ J, evalGate (C j) =
      (H.map linForm).prod * (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod) := by
    intro j hj
    have heq := (hexSpec.2.2.1 j hj).choose_spec.2
    have heq_poly : ((C j).factors.map linForm).prod =
        MvPolynomial.C (hexSpec.2.2.1 j hj).choose * (H.map linForm).prod *
          ((T0 j).map linForm).prod := by
      apply evalModSpan_bot_injective
      simpa [map_mul, evalModSpan_C] using heq
    rw [evalGate, heq_poly]
    simp only [c0, hj, ↓reduceDIte, map_mul]
    ring
  -- Build the reduced simple minimal zero circuit `D_K : SPSCircuit K m J.card d`
  let eJ : Fin J.card ≃ {i : Fin k // i ∈ J} := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let D_orig : SPSCircuit 𝔽 n J.card d := fun idx =>
    let j := (eJ idx).1
    { coeff := c0 j
      factors := T0 j
      factors_len_le := by
        have hlen : (T0 j).length ≤ (C j).factors.length := by
          -- Count via induction? Even simpler: `removeSharedAux` never increases length!
          have hsub_len : ∀ (ref : List (Fin n → 𝔽)) (L : Fin k → List (Fin n → 𝔽)),
              ((removeSharedAux (⊥ : Submodule 𝔽 (Fin n → 𝔽)) J ref L).1 j).length ≤ (L j).length := by
            intro ref
            induction ref with
            | nil => intro L; exact le_refl _
            | cons u rest ih =>
              intro L
              unfold removeSharedAux
              split_ifs
              · exact (ih _).trans (length_removeOneMatch_le ⊥ u (L j))
              · exact ih L
          exact hsub_len (C j₀).factors (fun i => (C i).factors)
        exact hlen.trans (C j).factors_len_le
      factors_ne_zero := fun v hv => (C j).factors_ne_zero v (hexSpec.1 j v hv) }
  let D_K : SPSCircuit K m J.card d := liftCircuitToFrac m D_orig hm
  have hH_lift_ne : rankPresAlgRingHom 𝔽 m n (H.map linForm).prod ≠ 0 := by
    have hH_nz : ∀ h ∈ H, h ≠ 0 := fun h hh => (C j₀).factors_ne_zero h (hexSpec.2.1 h hh)
    have hprod : rankPresAlgRingHom 𝔽 m n (H.map linForm).prod =
        ((H.map (rankPresFracMap 𝔽 m n)).map linForm).prod := by
      generalize H = L
      induction L with
      | nil => simp
      | cons v rest ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, rankPresAlgRingHom_linForm, ih]
    rw [hprod]
    refine prod_linForm_ne_zero _ fun w hw => ?_
    rw [List.mem_map] at hw
    obtain ⟨h, hhH, rfl⟩ := hw
    have hdim1 : Module.finrank 𝔽 (Submodule.span 𝔽 {h}) = 1 := finrank_span_singleton (hH_nz h hhH)
    obtain ⟨u, hu, _, hlin⟩ := rankPresFracMap_preserves_linIndep hm (Submodule.span 𝔽 {h}) hdim1
    have hu0 := hu 0
    rw [Submodule.mem_span_singleton] at hu0
    obtain ⟨c, hc⟩ := hu0
    intro h0
    exact hlin.ne_zero 0 (by rw [← hc, map_smul, h0, smul_zero])
  have hDK_gate : ∀ idx : Fin J.card,
      evalGate (liftCircuitToFrac m C hm (eJ idx).1) =
        rankPresAlgRingHom 𝔽 m n (H.map linForm).prod * evalGate (D_K idx) := by
    intro idx
    change evalGate (liftGateToFrac m (C (eJ idx).1) hm) = _
    rw [← rankPresAlgRingHom_evalGate m (C (eJ idx).1) hm, hH_fac (eJ idx).1 (eJ idx).2, map_mul]
    congr 1
    exact rankPresAlgRingHom_evalGate m (D_orig idx) hm
  have hDK_zero : IsZero D_K := by
    apply mul_left_cancel₀ hH_lift_ne
    rw [mul_zero, evalPoly, Finset.mul_sum]
    have hsum_eq : ∑ idx : Fin J.card, rankPresAlgRingHom 𝔽 m n (H.map linForm).prod * evalGate (D_K idx) =
        ∑ i ∈ J, evalGate (liftCircuitToFrac m C hm i) := by
      rw [Finset.sum_congr rfl fun idx _ => (hDK_gate idx).symm]
      rw [← Finset.sum_attach J]
      exact Fintype.sum_equiv eJ _ _ (fun _ => rfl)
    rw [hsum_eq, hJ0]
  have hDK_min : IsMinimal D_K := by
    intro N hNne hNuniv hN0
    let NJ : Finset (Fin k) := N.image (fun idx => (eJ idx).1)
    have hNJ_sub : NJ ⊂ J := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro i hi
        obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hi
        exact (eJ idx).2
      · intro heq
        apply hNuniv
        ext idx
        simp only [Finset.mem_univ, iff_true]
        have hmem : (eJ idx).1 ∈ NJ := by rw [heq]; exact (eJ idx).2
        obtain ⟨idx', hidx'N, hidx_eq⟩ := Finset.mem_image.mp hmem
        have : idx' = idx := eJ.injective (Subtype.ext hidx_eq)
        exact this ▸ hidx'N
    have hNJ_ne : NJ.Nonempty := hNne.image _
    have hNJ0 : ∑ i ∈ NJ, evalGate (liftCircuitToFrac m C hm i) = 0 := by
      have hinj : Function.Injective (fun idx : Fin J.card => (eJ idx).1) :=
        fun a b hab => eJ.injective (Subtype.ext hab)
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      rw [Finset.sum_congr rfl fun idx _ => hDK_gate idx, ← Finset.mul_sum, hN0, mul_zero]
    exact hJmin NJ hNJ_sub hNJ_ne hNJ0
  have hDK_simp : IsSimple D_K := by
    intro w hwnz hall
    have hd0 := hall (eJ.symm ⟨j₀, hj₀⟩)
    have hc_j0 : (D_K (eJ.symm ⟨j₀, hj₀⟩)).coeff ≠ 0 := by
      intro hc0_eq
      apply hc0_ne j₀ hj₀
      simp only [D_K, liftCircuitToFrac, liftGateToFrac, D_orig, Equiv.apply_symm_apply] at hc0_eq
      exact Polynomial.C_injective (by
        rw [map_zero]
        exact IsFractionRing.injective (Polynomial 𝔽) K (by rw [map_zero]; exact hc0_eq))
    rw [linForm_dvd_evalGate_iff hwnz hc_j0] at hd0
    obtain ⟨fw, hfw, α, hα, hαw⟩ := hd0
    simp only [D_K, liftCircuitToFrac, liftGateToFrac, D_orig, Equiv.apply_symm_apply,
      List.mem_map] at hfw
    obtain ⟨v₀, hv₀, rfl⟩ := hfw
    have hv₀_nz : v₀ ≠ 0 := (C j₀).factors_ne_zero v₀ (hexSpec.1 j₀ v₀ hv₀)
    obtain ⟨j₁, hj₁, hmult0⟩ := removeShared_no_common_factor (⊥ : Submodule 𝔽 (Fin n → 𝔽))
      hj₀ (fun i => (C i).factors) v₀
    have hd1 := hall (eJ.symm ⟨j₁, hj₁⟩)
    have hc_j1 : (D_K (eJ.symm ⟨j₁, hj₁⟩)).coeff ≠ 0 := by
      intro hc1_eq
      apply hc0_ne j₁ hj₁
      simp only [D_K, liftCircuitToFrac, liftGateToFrac, D_orig, Equiv.apply_symm_apply] at hc1_eq
      exact Polynomial.C_injective (by
        rw [map_zero]
        exact IsFractionRing.injective (Polynomial 𝔽) K (by rw [map_zero]; exact hc1_eq))
    rw [linForm_dvd_evalGate_iff hwnz hc_j1] at hd1
    obtain ⟨fw₁, hfw₁, β, hβ, hβw⟩ := hd1
    simp only [D_K, liftCircuitToFrac, liftGateToFrac, D_orig, Equiv.apply_symm_apply,
      List.mem_map] at hfw₁
    obtain ⟨v₁, hv₁, rfl⟩ := hfw₁
    have hv₁_nz : v₁ ≠ 0 := (C j₁).factors_ne_zero v₁ (hexSpec.1 j₁ v₁ hv₁)
    -- `rankPresFracMap v₀` and `rankPresFracMap v₁` are collinear over `K`; since `m ≥ 2`,
    -- `v₀` and `v₁` must be collinear over `𝔽`.
    have hm2 : 2 ≤ m := by
      have : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
      unfold m ss11RankBound
      have hpos : 1 ≤ Nat.log 2 d + 1 := Nat.succ_pos _
      have : 8 ≤ k ^ 3 * (Nat.log 2 d + 1) := by
        calc
          8 = 2 ^ 3 * 1 := by norm_num
          _ ≤ k ^ 3 * (Nat.log 2 d + 1) := Nat.mul_le_mul this hpos
      omega
    have hcol : MatchMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) v₁ v₀ := by
      by_contra hnotcol
      have hdim2 : Module.finrank 𝔽 (Submodule.span 𝔽 ({v₀, v₁} : Set (Fin n → 𝔽))) = 2 := by
        have hli : LinearIndependent 𝔽 ![v₀, v₁] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hcomb : g 0 • v₀ + g 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hg
          have hg1 : g 1 = 0 := by
            by_contra h1
            apply hnotcol
            refine ⟨-(g 1)⁻¹ * g 0, ?_, ?_⟩
            · intro h0
              have hg0 : g 0 = 0 := by
                rcases mul_eq_zero.mp h0 with h | h
                · exact absurd (neg_eq_zero.mp h) (inv_ne_zero h1)
                · exact h
              rw [hg0, zero_smul, zero_add] at hcomb
              exact hv₁_nz ((smul_eq_zero.mp hcomb).resolve_left h1)
            · have hv1_eq : v₁ = (-(g 1)⁻¹ * g 0) • v₀ := by
                have h2 : g 1 • v₁ = -(g 0 • v₀) := eq_neg_of_add_eq_zero_right hcomb
                calc
                  v₁ = (g 1)⁻¹ • (g 1 • v₁) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
                  _ = (g 1)⁻¹ • (-(g 0 • v₀)) := by rw [h2]
                  _ = (-(g 1)⁻¹ * g 0) • v₀ := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
              rw [hv1_eq, sub_self]
              exact Submodule.zero_mem ⊥
          have hg0 : g 0 = 0 := by
            rw [hg1, zero_smul, add_zero] at hcomb
            exact (smul_eq_zero.mp hcomb).resolve_right hv₀_nz
          intro i
          fin_cases i
          · exact hg0
          · exact hg1
        have hrg : Set.range ![v₀, v₁] = ({v₀, v₁} : Set (Fin n → 𝔽)) := by
          ext x
          simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
        rw [← hrg, finrank_span_eq_card hli, Fintype.card_fin]
      obtain ⟨u, huU, hspan, hlin⟩ :=
        rankPresFracMap_preserves_linIndep hm2 (Submodule.span 𝔽 ({v₀, v₁} : Set (Fin n → 𝔽))) hdim2
      -- Both `rankPresFracMap v₀` and `rankPresFracMap v₁` are nonzero multiples of `w`, contradicting `rank = 2`!
      have hv0_span : v₀ ∈ Submodule.span 𝔽 (Set.range u) := by
        rw [hspan]; exact Submodule.subset_span (Set.mem_insert v₀ {v₁})
      have hv1_span : v₁ ∈ Submodule.span 𝔽 (Set.range u) := by
        rw [hspan]; exact Submodule.subset_span (Set.mem_insert_of_mem v₀ (Set.mem_singleton v₁))
      rw [Submodule.mem_span_range_iff_exists_fun] at hv0_span hv1_span
      obtain ⟨c₀, hc₀⟩ := hv0_span
      obtain ⟨c₁, hc₁⟩ := hv1_span
      let ι : 𝔽 →+* K := (algebraMap (Polynomial 𝔽) K).comp Polynomial.C
      have hι_inj : Function.Injective ι :=
        (IsFractionRing.injective (Polynomial 𝔽) K).comp Polynomial.C_injective
      have hdep : ∑ a : Fin 2, (β * ι (c₀ a) - α * ι (c₁ a)) • rankPresFracMap 𝔽 m n (u a) = 0 := by
        have h0_img : rankPresFracMap 𝔽 m n v₀ = ∑ a : Fin 2, ι (c₀ a) • rankPresFracMap 𝔽 m n (u a) := by
          rw [← hc₀, map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul]
          funext s
          simp only [ι, RingHom.comp_apply, Pi.smul_apply, Algebra.smul_def]
          rfl
        have h1_img : rankPresFracMap 𝔽 m n v₁ = ∑ a : Fin 2, ι (c₁ a) • rankPresFracMap 𝔽 m n (u a) := by
          rw [← hc₁, map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul]
          funext s
          simp only [ι, RingHom.comp_apply, Pi.smul_apply, Algebra.smul_def]
          rfl
        have hlin_rel : β • rankPresFracMap 𝔽 m n v₀ - α • rankPresFracMap 𝔽 m n v₁ = 0 := by
          rw [← hαw, ← hβw, smul_smul, smul_smul, mul_comm β α, sub_self]
        rw [h0_img, h1_img, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hlin_rel
        simpa [sub_smul, smul_smul] using hlin_rel
      have hcoeff_zero := Fintype.linearIndependent_iff.mp hlin _ hdep
      have hdet : ∀ a : Fin 2, β * ι (c₀ a) = α * ι (c₁ a) := fun a => sub_eq_zero.mp (hcoeff_zero a)
      -- Wait: `c₀` and `c₁` are `𝔽`-vectors with `β • ι(c₀) = α • ι(c₁)` in `K^2`; since `v₀ ≠ 0`, some `c₀ a ≠ 0`!
      have hex_a : ∃ a : Fin 2, c₀ a ≠ 0 := by
        by_contra h
        push Not at h
        have : v₀ = 0 := by rw [← hc₀]; simp [h]
        exact hv₀_nz this
      obtain ⟨a₀, ha₀⟩ := hex_a
      have hca₁ : c₁ a₀ ≠ 0 := by
        intro h0
        have h1 := hdet a₀
        rw [h0, map_zero, mul_zero] at h1
        have hι_ne : ι (c₀ a₀) ≠ 0 := fun hι0 => ha₀ (hι_inj (by rw [map_zero]; exact hι0))
        exact hβ ((mul_eq_zero.mp h1).resolve_right hι_ne)
      -- Then for both `a : Fin 2`, `c₁ a = (c₁ a₀ * (c₀ a₀)⁻¹) * c₀ a`!
      have hprop : ∀ a : Fin 2, c₁ a = (c₁ a₀ * (c₀ a₀)⁻¹) * c₀ a := by
        intro a
        apply hι_inj
        have h1 := hdet a
        have h2 := hdet a₀
        have hι0 : ι (c₀ a₀) ≠ 0 := fun h0 => ha₀ (hι_inj (by rw [map_zero]; exact h0))
        have hmul : α * ι (c₀ a₀) * ι (c₁ a) = α * ι (c₀ a₀) * (ι (c₁ a₀) * (ι (c₀ a₀))⁻¹ * ι (c₀ a)) := by
          calc
            α * ι (c₀ a₀) * ι (c₁ a) = ι (c₀ a₀) * (α * ι (c₁ a)) := by ring
            _ = ι (c₀ a₀) * (β * ι (c₀ a)) := by rw [← h1]
            _ = (β * ι (c₀ a₀)) * ι (c₀ a) := by ring
            _ = (α * ι (c₁ a₀)) * ι (c₀ a) := by rw [h2]
            _ = α * ι (c₁ a₀) * (ι (c₀ a₀) * (ι (c₀ a₀))⁻¹) * ι (c₀ a) := by
                rw [mul_inv_cancel₀ hι0, mul_one]
            _ = α * ι (c₀ a₀) * (ι (c₁ a₀) * (ι (c₀ a₀))⁻¹ * ι (c₀ a)) := by ring
        have hnz_fac : α * ι (c₀ a₀) ≠ 0 := mul_ne_zero hα hι0
        have hres := mul_left_cancel₀ hnz_fac hmul
        simpa only [map_mul, map_inv₀] using hres
      apply hnotcol
      refine ⟨c₁ a₀ * (c₀ a₀)⁻¹, mul_ne_zero hca₁ (inv_ne_zero ha₀), ?_⟩
      have hv1_eq : v₁ = (c₁ a₀ * (c₀ a₀)⁻¹) • v₀ := by
        rw [← hc₁, ← hc₀, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hprop a, smul_smul]
      rw [hv1_eq, sub_self]
      exact Submodule.zero_mem ⊥
    have hpos : 0 < multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (T0 j₁) v₀ :=
      (multMod_pos_iff ⊥ (T0 j₁) v₀).mpr ⟨v₁, hv₁, hcol⟩
    dsimp only [T0, exactRes] at hpos
    omega
  -- Apply Flagship Theorem 1 to `D_K` over `K`: `circuitRank D_K ≤ J.card ^ 3 * (log 2 d + 1) < m`!
  have hDK_rank : circuitRank D_K ≤ m - 1 := by
    have h1 := ss11_rank_bound_cubic D_K hJ_card_ge2 hDK_zero hDK_simp hDK_min
    have hJ_le_k : J.card ≤ k := by
      calc
        J.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ J
        _ = k := Fintype.card_fin k
    have hpow : J.card ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hJ_le_k 3
    have h2 : J.card ^ 3 * (Nat.log 2 d + 1) ≤ k ^ 3 * (Nat.log 2 d + 1) :=
      Nat.mul_le_mul_right _ hpow
    have hm1 : m - 1 = k ^ 3 * (Nat.log 2 d + 1) := by simp [m, ss11RankBound]
    omega
  -- Deduce `circuitRank D_orig < m`, so `rankPresAlgRingHom` is injective on
  -- `subalgebraOfSubspace (circuitSpan D_orig)`.
  have hD_orig_rank_le : circuitRank D_orig ≤ m - 1 := by
    by_contra hgt
    unfold circuitRank at hgt
    have hm_le : m ≤ Module.finrank 𝔽 (circuitSpan D_orig) := by omega
    -- Extract an `m`-dimensional submodule `U ≤ circuitSpan D_orig` from an echelon basis of `circuitSpan D_orig`
    let b := Module.finBasis 𝔽 (circuitSpan D_orig)
    let emb : Fin m → Fin (Module.finrank 𝔽 (circuitSpan D_orig)) :=
      fun a => ⟨a.1, Nat.lt_of_lt_of_le a.2 hm_le⟩
    have hemb_inj : Function.Injective emb := fun a b h =>
      Fin.ext (by simpa [emb] using congrArg Fin.val h)
    let vecs : Fin m → (Fin n → 𝔽) := fun a => (b (emb a) : Fin n → 𝔽)
    have hvecs_li : LinearIndependent 𝔽 vecs := by
      have hli1 : LinearIndependent 𝔽 (fun a : Fin m => b (emb a)) :=
        b.linearIndependent.comp emb hemb_inj
      exact hli1.map' (circuitSpan D_orig).subtype (Submodule.ker_subtype _)
    let U : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 (Set.range vecs)
    have hUle : U ≤ circuitSpan D_orig := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (b (emb a)).2
    have hUdim : Module.finrank 𝔽 U = m := by
      rw [finrank_span_eq_card hvecs_li, Fintype.card_fin]
    obtain ⟨u, huU, _, hlin⟩ := rankPresFracMap_preserves_linIndep (le_refl m) U hUdim
    -- Every `rankPresFracMap (u a)` lies in `circuitSpan D_K`!
    have h_in_span : ∀ a : Fin m, rankPresFracMap 𝔽 m n (u a) ∈ circuitSpan D_K := by
      intro a
      have hu_span : u a ∈ circuitSpan D_orig := hUle (huU a)
      rw [circuitSpan] at hu_span
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_span
      · rintro v ⟨idx, hv⟩
        exact Submodule.subset_span ⟨idx, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [map_smul]
        have hsmul : c • rankPresFracMap 𝔽 m n x =
            (algebraMap (Polynomial 𝔽) K (Polynomial.C c)) • rankPresFracMap 𝔽 m n x := by
          funext s
          simp only [Pi.smul_apply, Algebra.smul_def]
          rfl
        rw [hsmul]
        exact Submodule.smul_mem _ _ hx
    have hspan_le : Submodule.span K (Set.range (fun a : Fin m => rankPresFracMap 𝔽 m n (u a))) ≤
        circuitSpan D_K := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact h_in_span a
    have hm_le_DK : m ≤ circuitRank D_K := by
      have h1 := Submodule.finrank_mono hspan_le
      rw [finrank_span_eq_card hlin, Fintype.card_fin] at h1
      exact h1
    omega
  have hD_orig_mem : evalPoly D_orig ∈ subalgebraOfSubspace (circuitSpan D_orig) := by
    rw [evalPoly]
    refine Subalgebra.sum_mem _ fun idx _ => evalGate_mem_subalgebraOfSubspace fun v hv => ?_
    exact Submodule.subset_span ⟨idx, hv⟩
  have hD_orig_zero : evalPoly D_orig = 0 := by
    apply rankPresAlgRingHom_injective_on_subalgebra (circuitSpan D_orig)
      (Nat.le_trans hD_orig_rank_le (Nat.sub_le m 1)) hD_orig_mem
    rw [rankPresAlgRingHom_evalPoly m D_orig hm]
    exact hDK_zero
  -- Hence `∑ i ∈ J, evalGate (C i) = (H.map linForm).prod * evalPoly D_orig = 0`, contradiction!
  apply hJ_nz_orig
  calc
    ∑ i ∈ J, evalGate (C i)
        = ∑ idx : Fin J.card, evalGate (C (eJ idx).1) := by
          rw [← Finset.sum_attach J]
          exact (Fintype.sum_equiv eJ _ _ (fun _ => rfl)).symm
    _ = ∑ idx : Fin J.card, (H.map linForm).prod * evalGate (D_orig idx) :=
          Finset.sum_congr rfl fun idx _ => hH_fac (eJ idx).1 (eJ idx).2
    _ = (H.map linForm).prod * evalPoly D_orig := (Finset.mul_sum ..).symm
    _ = 0 := by rw [hD_orig_zero, mul_zero]

/-- Deterministic multivariate grid non-vanishing over an integral domain `R`: if a nonzero
polynomial `p : MvPolynomial (Fin m) R` has degree in each variable `i` at most `d`, and
`S : Finset R` satisfies `d < S.card`, then there exists `y : Fin m → R` with `∀ i, y i ∈ S`
such that `MvPolynomial.eval y p ≠ 0`. -/
theorem mvPolynomial_grid_nonvanishing {R : Type*} [CommRing R] [IsDomain R] :
    ∀ {m d : Nat} (p : MvPolynomial (Fin m) R) (S : Finset R),
      p ≠ 0 → (∀ i : Fin m, p.degreeOf i ≤ d) → d < S.card →
      ∃ y : Fin m → R, (∀ i : Fin m, y i ∈ S) ∧ MvPolynomial.eval y p ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro d p S hp _ _
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    intro h0
    apply hp
    have heq : p = MvPolynomial.C (p.coeff 0) := by
      ext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      simp [MvPolynomial.coeff_C]
    rw [heq, MvPolynomial.eval_C] at h0
    rw [heq, h0, map_zero]
  | succ m ih =>
    intro d p S hp hdeg hS
    -- View `p` as a univariate polynomial in variable `0` with coefficients in `MvPolynomial (Fin m) R`
    let e := MvPolynomial.finSuccEquiv R m
    let q : Polynomial (MvPolynomial (Fin m) R) := e p
    have hq_ne : q ≠ 0 := by
      intro h0
      exact hp (e.injective (by simpa [q] using h0))
    have hq_deg : q.natDegree ≤ d := by
      have h1 : q.natDegree = p.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv p
      rw [h1]
      exact hdeg 0
    -- Leading coefficient `c_top : MvPolynomial (Fin m) R` is nonzero and has variable degrees ≤ d
    let cTop : MvPolynomial (Fin m) R := q.leadingCoeff
    have hcTop_ne : cTop ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hcTop_deg : ∀ j : Fin m, cTop.degreeOf j ≤ d := by
      intro j
      have h1 : (q.coeff q.natDegree).degreeOf j ≤ p.degreeOf j.succ := by
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun s hs => ?_
        have hmem : s ∈ (q.coeff q.natDegree).support := hs
        have hcoeff_ne : (q.coeff q.natDegree).coeff s ≠ 0 :=
          MvPolynomial.mem_support_iff.mp hmem
        have hcoeff_eq : (q.coeff q.natDegree).coeff s =
            p.coeff (Finsupp.cons q.natDegree s) :=
          MvPolynomial.finSuccEquiv_coeff_coeff s p q.natDegree
        rw [hcoeff_eq] at hcoeff_ne
        have hsupp : Finsupp.cons q.natDegree s ∈ p.support :=
          MvPolynomial.mem_support_iff.mpr hcoeff_ne
        have hle := Finset.le_sup (f := fun t : Fin (m + 1) →₀ Nat => t j.succ) hsupp
        simpa [MvPolynomial.degreeOf_eq_sup] using hle
      exact h1.trans (hdeg j.succ)
    obtain ⟨yRest, hyRestS, hyRest_ne⟩ := ih cTop S hcTop_ne hcTop_deg hS
    -- Evaluate coefficients of `q` at `yRest` to obtain a nonzero univariate polynomial in `Polynomial R`
    let qEval : Polynomial R := q.map (MvPolynomial.eval yRest)
    have hqEval_ne : qEval ≠ 0 := by
      intro h0
      have hc0 : qEval.coeff q.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map] at hc0
      exact hyRest_ne hc0
    have hqEval_deg : qEval.natDegree ≤ d := Polynomial.natDegree_map_le.trans hq_deg
    -- Since `qEval` has at most `d < S.card` roots, some `y₀ ∈ S` satisfies `qEval.eval y₀ ≠ 0`
    have hex_y0 : ∃ y₀ ∈ S, qEval.eval y₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : S.val ⊆ qEval.roots := by
        intro r hr
        exact (Polynomial.mem_roots hqEval_ne).mpr (hall r hr)
      have hcard_le : S.card ≤ qEval.roots.card := by
        have hnd : S.val.Nodup := S.nodup
        exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub)
      have hroots_le : qEval.roots.card ≤ qEval.natDegree := Polynomial.card_roots' qEval
      omega
    obtain ⟨y₀, hy₀S, hy₀_ne⟩ := hex_y0
    refine ⟨Fin.cons y₀ yRest, fun i => Fin.cases hy₀S hyRestS i, ?_⟩
    have heval : MvPolynomial.eval (Fin.cons y₀ yRest) p = qEval.eval y₀ := by
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' yRest y₀ p
      simpa [qEval, q, e] using h1
    rwa [heval]

/-- The explicit black-box evaluation point `φ(t, y) : Fin n → 𝔽` of Saxena–Seshadhri /
Karnin–Shpilka rank-preserving projection. -/
def ss11EvalPoint (m n : Nat) (t : 𝔽) (y : Fin m → 𝔽) : Fin n → 𝔽 :=
  fun j => ∑ r : Fin m, t ^ ((r.1 + 1) * j.1) * y r

open Classical in
/-- The explicit black-box hitting set `ss11HittingSet m n S_t S_y : Finset (Fin n → 𝔽)` formed by
all images `ss11EvalPoint m n t y` for `(t, y) ∈ S_t × S_y ^ m`. -/
noncomputable def ss11HittingSet (m n : Nat) (S_t S_y : Finset 𝔽) : Finset (Fin n → 𝔽) :=
  (S_t ×ˢ (Fintype.piFinset fun _ : Fin m => S_y)).image (fun p => ss11EvalPoint m n p.1 p.2)

open Classical in
/-- Explicit cardinality bound on `ss11HittingSet`: at most `S_t.card * S_y.card ^ m`. -/
theorem ss11HittingSet_card_le (m n : Nat) (S_t S_y : Finset 𝔽) :
    (ss11HittingSet m n S_t S_y).card ≤ S_t.card * S_y.card ^ m := by
  unfold ss11HittingSet
  calc
    ((S_t ×ˢ (Fintype.piFinset fun _ : Fin m => S_y)).image (fun p => ss11EvalPoint m n p.1 p.2)).card
        ≤ (S_t ×ˢ (Fintype.piFinset fun _ : Fin m => S_y)).card := Finset.card_image_le
    _ = S_t.card * (Fintype.piFinset fun _ : Fin m => S_y).card := Finset.card_product _ _
    _ = S_t.card * ∏ _r : Fin m, S_y.card := by rw [Fintype.card_piFinset]
    _ = S_t.card * S_y.card ^ m := by simp

open Classical in
/-- **Flagship Theorem 2 (Black-Box Quasipolynomial Depth-3 PIT Over Any Field `𝔽`):**
Let `m := ss11RankBound k d + 1 = k ^ 3 * (Nat.log 2 d + 1) + 1` (`k ≥ 2`). For EVERY finite
subsets `S_t, S_y : Finset 𝔽` with `d * m * n < S_t.card` and `d < S_y.card`, the explicit
black-box hitting set `ss11HittingSet m n S_t S_y` (of cardinality at most
`S_t.card * S_y.card ^ m`) hits EVERY nonzero `ΣΠΣ(k, d)` circuit `C` over `𝔽`! -/
theorem ss11_blackbox_quasipoly_depth3_pit {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hk : 2 ≤ k) (hnz : evalPoly C ≠ 0) (S_t S_y : Finset 𝔽)
    (hSt : d * (ss11RankBound k d + 1) * n < S_t.card) (hSy : d < S_y.card) :
    ∃ x ∈ ss11HittingSet (ss11RankBound k d + 1) n S_t S_y,
      MvPolynomial.eval x (evalPoly C) ≠ 0 := by
  let m := ss11RankBound k d + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  -- Build the `Polynomial 𝔽`-valued polynomial `P_poly : MvPolynomial (Fin m) (Polynomial 𝔽)`
  let φ_poly : MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin m) (Polynomial 𝔽) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
      (fun j => ∑ r : Fin m, MvPolynomial.C (Polynomial.X ^ ((r.1 + 1) * j.1)) * MvPolynomial.X r)
  let P_poly : MvPolynomial (Fin m) (Polynomial 𝔽) := φ_poly (evalPoly C)
  -- Step 1: `P_poly ≠ 0` because mapping `Polynomial 𝔽 → K` gives `evalPoly (liftCircuitToFrac m C hm) ≠ 0`
  have hmap_eq : MvPolynomial.map (algebraMap (Polynomial 𝔽) (FractionRing (Polynomial 𝔽))) P_poly =
      evalPoly (liftCircuitToFrac m C hm) := by
    rw [← rankPresAlgRingHom_evalPoly m C hm]
    have hcomp : (MvPolynomial.map (algebraMap (Polynomial 𝔽) (FractionRing (Polynomial 𝔽)))).comp φ_poly =
        rankPresAlgRingHom 𝔽 m n := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [φ_poly, rankPresAlgRingHom]
      · intro j
        simp only [RingHom.comp_apply, φ_poly, MvPolynomial.eval₂Hom_X', map_sum, map_mul,
          MvPolynomial.map_C, MvPolynomial.map_X, rankPresAlgRingHom, linForm]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 2
        simp [rankPresFracMap, rankPresPolyVec, Pi.single_apply]
    exact RingHom.congr_fun hcomp (evalPoly C)
  have hP_ne : P_poly ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.map (algebraMap (Polynomial 𝔽) (FractionRing (Polynomial 𝔽)))) h0
    rw [hmap_eq, map_zero] at h1
    exact ss11_rank_preserving_projection_nonzero C hk hnz h1
  -- Step 2: Every variable `y_r` has `degreeOf r P_poly ≤ d`
  have hφ_linForm : ∀ v : Fin n → 𝔽,
      φ_poly (linForm v) = ∑ r : Fin m, MvPolynomial.C (rankPresPolyVec m n v r) * MvPolynomial.X r := by
    intro v
    simp only [linForm, map_sum, map_mul, φ_poly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      MvPolynomial.eval₂Hom_X', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [rankPresPolyVec, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← map_mul]
  have hP_deg : ∀ r : Fin m, P_poly.degreeOf r ≤ d := by
    intro r
    have hgate_deg : ∀ i : Fin k, (φ_poly (evalGate (C i))).degreeOf r ≤ d := by
      intro i
      have hprod_deg : ∀ L : List (Fin n → 𝔽), (φ_poly (L.map linForm).prod).degreeOf r ≤ L.length := by
        intro L
        induction L with
        | nil => simp
        | cons v rest ih =>
          simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons]
          have h1 := MvPolynomial.degreeOf_mul_le r (φ_poly (linForm v)) (φ_poly (rest.map linForm).prod)
          have hlin_deg : (φ_poly (linForm v)).degreeOf r ≤ 1 := by
            rw [hφ_linForm v]
            refine (MvPolynomial.degreeOf_sum_le r _ _).trans ?_
            refine Finset.sup_le fun s _ => ?_
            refine (MvPolynomial.degreeOf_mul_le r _ _).trans ?_
            simp only [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X]
            split_ifs <;> omega
          omega
      rw [evalGate, map_mul]
      refine (MvPolynomial.degreeOf_mul_le r _ _).trans ?_
      simp only [φ_poly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.degreeOf_C, zero_add]
      exact (hprod_deg (C i).factors).trans (C i).factors_len_le
    simp only [P_poly, evalPoly, map_sum]
    exact (MvPolynomial.degreeOf_sum_le r _ _).trans (Finset.sup_le fun i _ => hgate_deg i)
  -- Step 3: Apply deterministic grid non-vanishing to `P_poly` over `S_y.image Polynomial.C`
  let S_yP : Finset (Polynomial 𝔽) := S_y.image Polynomial.C
  have hS_yP_card : S_yP.card = S_y.card := Finset.card_image_of_injective S_y Polynomial.C_injective
  obtain ⟨yP, hyP_mem, hyP_ne⟩ :=
    mvPolynomial_grid_nonvanishing P_poly S_yP hP_ne hP_deg (hS_yP_card.symm ▸ hSy)
  have hex_y : ∀ r : Fin m, ∃ a ∈ S_y, Polynomial.C a = yP r := fun r =>
    Finset.mem_image.mp (hyP_mem r)
  let y : Fin m → 𝔽 := fun r => (hex_y r).choose
  have hyS : ∀ r : Fin m, y r ∈ S_y := fun r => (hex_y r).choose_spec.1
  have hyEq : ∀ r : Fin m, Polynomial.C (y r) = yP r := fun r => (hex_y r).choose_spec.2
  let Q : Polynomial 𝔽 := MvPolynomial.eval (fun r => Polynomial.C (y r)) P_poly
  have hQ_ne : Q ≠ 0 := by
    have hfun : (fun r => Polynomial.C (y r)) = yP := funext hyEq
    simpa [Q, hfun] using hyP_ne
  -- Step 4: Bound `Q.natDegree ≤ d * m * n`
  have hQ_deg : Q.natDegree ≤ d * m * n := by
    have hlin_deg : ∀ v : Fin n → 𝔽,
        (MvPolynomial.eval (fun r => Polynomial.C (y r)) (φ_poly (linForm v))).natDegree ≤ m * n := by
      intro v
      rw [hφ_linForm v, map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_C, add_zero]
      unfold rankPresPolyVec
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_X_pow_le _).trans ?_
      have hr : r.1 + 1 ≤ m := r.2
      have hj : j.1 ≤ n := le_of_lt j.2
      exact Nat.mul_le_mul hr hj
    have hprod_deg : ∀ L : List (Fin n → 𝔽),
        (MvPolynomial.eval (fun r => Polynomial.C (y r)) (φ_poly (L.map linForm).prod)).natDegree ≤
          L.length * (m * n) := by
      intro L
      induction L with
      | nil => simp
      | cons v rest ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons]
        refine (Polynomial.natDegree_mul_le).trans ?_
        have hv := hlin_deg v
        have hmul : (rest.length + 1) * (m * n) = m * n + rest.length * (m * n) := by ring
        omega
    simp only [Q, P_poly, evalPoly, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    rw [evalGate, map_mul, map_mul]
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp only [φ_poly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval_C,
      Polynomial.natDegree_C, zero_add]
    have h1 := hprod_deg (C i).factors
    have h2 : (C i).factors.length * (m * n) ≤ d * (m * n) :=
      Nat.mul_le_mul_right _ (C i).factors_len_le
    have h3 : d * (m * n) = d * m * n := by ring
    exact h1.trans (h2.trans (le_of_eq h3))
  -- Step 5: Find `t₀ ∈ S_t` with `Q.eval t₀ ≠ 0`
  have hex_t0 : ∃ t₀ ∈ S_t, Q.eval t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : S_t.val ⊆ Q.roots := fun r hr => (Polynomial.mem_roots hQ_ne).mpr (hall r hr)
    have hcard_le : S_t.card ≤ Q.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset S_t.nodup).mpr hsub)
    have hroots_le : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    have hQ_deg' : Q.natDegree ≤ d * (ss11RankBound k d + 1) * n := hQ_deg
    omega
  obtain ⟨t₀, ht₀S, ht₀_ne⟩ := hex_t0
  -- Step 6: Show `Q.eval t₀ = MvPolynomial.eval (ss11EvalPoint m n t₀ y) (evalPoly C)`
  have heval_eq : Q.eval t₀ = MvPolynomial.eval (ss11EvalPoint m n t₀ y) (evalPoly C) := by
    have hcomp : (Polynomial.evalRingHom t₀).comp
        ((MvPolynomial.eval (fun r => Polynomial.C (y r))).comp φ_poly) =
        MvPolynomial.eval (ss11EvalPoint m n t₀ y) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ_poly]
      · intro j
        simp only [RingHom.comp_apply, φ_poly, MvPolynomial.eval₂Hom_X', map_sum, map_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.coe_evalRingHom,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ss11EvalPoint]
    exact RingHom.congr_fun hcomp (evalPoly C)
  refine ⟨ss11EvalPoint m n t₀ y, ?_, ?_⟩
  · unfold ss11HittingSet
    exact Finset.mem_image.mpr ⟨(t₀, y), Finset.mem_product.mpr ⟨ht₀S, Fintype.mem_piFinset.mpr hyS⟩, rfl⟩
  · rwa [← heval_eq]

end BlackBoxPIT

/-! ## Section 3: Flagship Theorem 3 — `Ω(log d)` Tightness Over `ZMod 2` & Concrete Witnesses -/

section SharpnessAndWitnesses

-- Primality fact for `2`, enabling the Mathlib `Field (ZMod 2)` instance.
scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The `𝔽₂` subspace `V_t` spanned by the coordinates `2, ..., t + 1` inside `Fin r → ZMod 2`,
represented explicitly as the list of all `2 ^ t` vectors supported on `{2, ..., t + 1}`. -/
def f2SubspaceList (r : Nat) : Nat → List (Fin r → ZMod 2)
  | 0 => [0]
  | t + 1 =>
    let prev := f2SubspaceList r t
    if h : t + 2 < r then
      prev ++ prev.map (fun v => v + Pi.single ⟨t + 2, h⟩ 1)
    else
      prev

/-- Length of `f2SubspaceList r t` equals `2 ^ t` whenever `t + 2 ≤ r`. -/
theorem f2SubspaceList_length (r t : Nat) (ht : t + 2 ≤ r) :
    (f2SubspaceList r t).length = 2 ^ t := by
  induction t with
  | zero => simp [f2SubspaceList]
  | succ t ih =>
    have hlt : t + 2 < r := by omega
    simp only [f2SubspaceList, hlt, ↓reduceDIte, List.length_append, List.length_map,
      ih (by omega), Nat.pow_succ]
    omega

/-- Every vector in `f2SubspaceList r t` has zero entries at coordinates `0` and `1` (for `r ≥ 2`). -/
theorem f2SubspaceList_zero_01 (r t : Nat) (hr : 2 ≤ r) :
    ∀ v ∈ f2SubspaceList r t, v ⟨0, by omega⟩ = 0 ∧ v ⟨1, by omega⟩ = 0 := by
  induction t with
  | zero =>
    intro v hv
    simp only [f2SubspaceList, List.mem_singleton] at hv
    subst hv
    simp
  | succ t ih =>
    intro v hv
    unfold f2SubspaceList at hv
    split_ifs at hv with hlt
    · rw [List.mem_append] at hv
      rcases hv with h1 | h2
      · exact ih v h1
      · rw [List.mem_map] at h2
        obtain ⟨w, hw, rfl⟩ := h2
        obtain ⟨hw0, hw1⟩ := ih w hw
        have hne0 : (⟨0, by omega⟩ : Fin r) ≠ ⟨t + 2, hlt⟩ := by intro h; simp [Fin.ext_iff] at h
        have hne1 : (⟨1, by omega⟩ : Fin r) ≠ ⟨t + 2, hlt⟩ := by intro h; simp [Fin.ext_iff] at h
        simp [hne0, hne1, hw0, hw1]
    · exact ih v hv

/-- Every standard basis vector `Pi.single ⟨j, _⟩ 1` for `2 ≤ j < t + 2` belongs to
`f2SubspaceList r t`. -/
theorem f2SubspaceList_mem_single (r t : Nat) (ht : t + 2 ≤ r) :
    (0 : Fin r → ZMod 2) ∈ f2SubspaceList r t ∧
    ∀ (j : Fin r), 2 ≤ j.1 → j.1 < t + 2 → Pi.single j (1 : ZMod 2) ∈ f2SubspaceList r t := by
  induction t with
  | zero =>
    refine ⟨by simp [f2SubspaceList], fun j h1 h2 => by omega⟩
  | succ t ih =>
    obtain ⟨h0, hprev⟩ := ih (by omega)
    have hlt : t + 2 < r := by omega
    refine ⟨?_, ?_⟩
    · unfold f2SubspaceList
      simp only [hlt, ↓reduceDIte]
      exact List.mem_append_left _ h0
    · intro j hj2 hjlt
      unfold f2SubspaceList
      simp only [hlt, ↓reduceDIte]
      by_cases hjeq : j.1 = t + 2
      · apply List.mem_append_right
        refine List.mem_map.mpr ⟨0, h0, ?_⟩
        have hfin : j = ⟨t + 2, hlt⟩ := Fin.ext hjeq
        rw [hfin, zero_add]
      · exact List.mem_append_left _ (hprev j hj2 (by omega))

/-- The additive polynomial `G_t(u) = ∏_{v ∈ f2SubspaceList r t} linForm (u + v)` over `ZMod 2`. -/
noncomputable def f2AddPoly (r t : Nat) (u : Fin r → ZMod 2) : MvPolynomial (Fin r) (ZMod 2) :=
  ((f2SubspaceList r t).map (fun v => linForm (u + v))).prod

/-- In characteristic `2`, `(A + B) ^ 2 = A ^ 2 + B ^ 2` for multivariate polynomials over `ZMod 2`. -/
private theorem zmod2_add_sq {r : Nat} (A B : MvPolynomial (Fin r) (ZMod 2)) :
    (A + B) * (A + B) = A * A + B * B := by
  have h2 : (2 : MvPolynomial (Fin r) (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    simpa [map_ofNat] using congrArg (MvPolynomial.C (σ := Fin r)) this
  calc
    (A + B) * (A + B) = A * A + B * B + 2 * (A * B) := by ring
    _ = A * A + B * B := by rw [h2, zero_mul, add_zero]

/-- **Fundamental Theorem of Additive Polynomials over `𝔽₂`:** For every `r, t : Nat` and
`u₁, u₂ : Fin r → ZMod 2`, `f2AddPoly r t (u₁ + u₂) = f2AddPoly r t u₁ + f2AddPoly r t u₂`. -/
theorem f2AddPoly_add (r t : Nat) (u₁ u₂ : Fin r → ZMod 2) :
    f2AddPoly r t (u₁ + u₂) = f2AddPoly r t u₁ + f2AddPoly r t u₂ := by
  induction t generalizing u₁ u₂ with
  | zero =>
    simp [f2AddPoly, f2SubspaceList, linForm_add]
  | succ t ih =>
    unfold f2AddPoly f2SubspaceList
    split_ifs with hlt
    · simp only [List.map_append, List.prod_append, List.map_map]
      let e : Fin r → ZMod 2 := Pi.single (⟨t + 2, hlt⟩ : Fin r) (1 : ZMod 2)
      have hmap : ∀ u : Fin r → ZMod 2,
          (List.map ((fun v => linForm (u + v)) ∘ fun v => v + e) (f2SubspaceList r t)).prod =
            f2AddPoly r t (u + e) := by
        intro u
        unfold f2AddPoly
        congr 1
        refine List.map_congr_left fun v _ => ?_
        simp [add_comm, add_left_comm]
      rw [hmap (u₁ + u₂), hmap u₁, hmap u₂]
      change f2AddPoly r t (u₁ + u₂) * f2AddPoly r t (u₁ + u₂ + e) =
        f2AddPoly r t u₁ * f2AddPoly r t (u₁ + e) + f2AddPoly r t u₂ * f2AddPoly r t (u₂ + e)
      rw [ih u₁ u₂, ih (u₁ + u₂) e, ih u₁ u₂, ih u₁ e, ih u₂ e]
      have hsq := zmod2_add_sq (f2AddPoly r t u₁) (f2AddPoly r t u₂)
      calc
        (f2AddPoly r t u₁ + f2AddPoly r t u₂) *
            (f2AddPoly r t u₁ + f2AddPoly r t u₂ + f2AddPoly r t e)
            = (f2AddPoly r t u₁ + f2AddPoly r t u₂) * (f2AddPoly r t u₁ + f2AddPoly r t u₂) +
              (f2AddPoly r t u₁ + f2AddPoly r t u₂) * f2AddPoly r t e := by ring
        _ = f2AddPoly r t u₁ * f2AddPoly r t u₁ + f2AddPoly r t u₂ * f2AddPoly r t u₂ +
              (f2AddPoly r t u₁ + f2AddPoly r t u₂) * f2AddPoly r t e := by rw [hsq]
        _ = f2AddPoly r t u₁ * (f2AddPoly r t u₁ + f2AddPoly r t e) +
              f2AddPoly r t u₂ * (f2AddPoly r t u₂ + f2AddPoly r t e) := by ring
    · exact ih u₁ u₂

/-- Construct the explicit `ΣΠΣ(3, 2 ^ (r - 2))` circuit over `ZMod 2` realizing
`G(x₀) + G(x₁) + G(x₀ + x₁) = 0` of exact rank `r`. -/
def f2LowerBoundCircuit (r : Nat) (hr : 2 ≤ r) : SPSCircuit (ZMod 2) r 3 (2 ^ (r - 2)) :=
  let e0 : Fin r → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin r → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
  let mkGate (u : Fin r → ZMod 2) (hu : u ⟨0, by omega⟩ ≠ 0 ∨ u ⟨1, by omega⟩ ≠ 0) :
      ProdGate (ZMod 2) r (2 ^ (r - 2)) :=
    { coeff := 1
      factors := (f2SubspaceList r (r - 2)).map (fun v => u + v)
      factors_len_le := by
        rw [List.length_map, f2SubspaceList_length r (r - 2) (by omega)]
      factors_ne_zero := by
        intro w hw h0
        rw [List.mem_map] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        obtain ⟨hv0, hv1⟩ := f2SubspaceList_zero_01 r (r - 2) hr v hv
        rcases hu with h | h
        · have := congrFun h0 ⟨0, by omega⟩
          simp [hv0] at this
          exact h this
        · have := congrFun h0 ⟨1, by omega⟩
          simp [hv1] at this
          exact h this }
  fun i =>
    match i with
    | ⟨0, _⟩ => mkGate e0 (Or.inl (by simp [e0]))
    | ⟨1, _⟩ => mkGate e1 (Or.inr (by simp [e1]))
    | ⟨2, _⟩ => mkGate (e0 + e1) (Or.inl (by
        simp [e0, e1]))

/-- **Flagship Theorem 3 (`Ω(log d)` Tightness Over `ZMod 2`):** For EVERY `r ≥ 2`, the explicit
`3`-gate circuit `f2LowerBoundCircuit r hr` over `ZMod 2` of degree `d = 2 ^ (r - 2)` is zero,
simple, minimal, and has exact rank `r = Nat.log 2 (2 ^ (r - 2)) + 2`, matching
`ss11_rank_bound_k3_sharp` with equality! -/
theorem ss11_rank_omega_log_d_lower_bound (r : Nat) (hr : 2 ≤ r) :
    let C := f2LowerBoundCircuit r hr
    IsZero C ∧ IsSimple C ∧ IsMinimal C ∧
    circuitRank C = r ∧ circuitRank C = Nat.log 2 (2 ^ (r - 2)) + 2 := by
  let C := f2LowerBoundCircuit r hr
  let e0 : Fin r → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin r → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
  have hne01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have hg0 : evalGate (C 0) = f2AddPoly r (r - 2) e0 := by
    simp [C, f2LowerBoundCircuit, evalGate, f2AddPoly, List.map_map, Function.comp_def, e0]
  have hg1 : evalGate (C 1) = f2AddPoly r (r - 2) e1 := by
    simp [C, f2LowerBoundCircuit, evalGate, f2AddPoly, List.map_map, Function.comp_def, e1]
  have hg2 : evalGate (C 2) = f2AddPoly r (r - 2) (e0 + e1) := by
    simp [C, f2LowerBoundCircuit, evalGate, f2AddPoly, List.map_map, Function.comp_def, e0, e1]
  have hzero : IsZero C := by
    rw [IsZero, evalPoly, Fin.sum_univ_three, hg0, hg1, hg2, ← f2AddPoly_add]
    have h2 : ∀ P : MvPolynomial (Fin r) (ZMod 2), P + P = 0 := by
      intro P
      have hc2 : (2 : MvPolynomial (Fin r) (ZMod 2)) = 0 := by
        have : (2 : ZMod 2) = 0 := by decide
        simpa [map_ofNat] using congrArg (MvPolynomial.C (σ := Fin r)) this
      calc
        P + P = 2 * P := by ring
        _ = 0 := by rw [hc2, zero_mul]
    exact h2 _
  have hsimp : IsSimple C := by
    intro v hvnz hall
    have hd0 := (linForm_dvd_evalGate_iff hvnz (by simp [C, f2LowerBoundCircuit])).mp (hall 0)
    have hd1 := (linForm_dvd_evalGate_iff hvnz (by simp [C, f2LowerBoundCircuit])).mp (hall 1)
    obtain ⟨w₀, hw₀, c₀, hc₀, hcw₀⟩ := hd0
    obtain ⟨w₁, hw₁, c₁, hc₁, hcw₁⟩ := hd1
    have hz2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    have hc0_eq : c₀ = 1 := hz2 c₀ hc₀
    have hc1_eq : c₁ = 1 := hz2 c₁ hc₁
    rw [hc0_eq, one_smul] at hcw₀
    rw [hc1_eq, one_smul] at hcw₁
    simp only [C, f2LowerBoundCircuit, List.mem_map] at hw₀ hw₁
    obtain ⟨u₀, hu₀, rfl⟩ := hw₀
    obtain ⟨u₁, hu₁, rfl⟩ := hw₁
    have heq0 : (e0 + u₀) ⟨0, by omega⟩ = (e1 + u₁) ⟨0, by omega⟩ :=
      congrFun (hcw₀.symm.trans hcw₁) ⟨0, by omega⟩
    have hu0_0 := (f2SubspaceList_zero_01 r (r - 2) hr u₀ hu₀).1
    have hu1_0 := (f2SubspaceList_zero_01 r (r - 2) hr u₁ hu₁).1
    simp [e0, e1, hu0_0, hu1_0] at heq0
  have hgate_ne : ∀ i : Fin 3, evalGate (C i) ≠ 0 := by
    intro i
    rw [ne_eq, evalGate_eq_zero_iff]
    fin_cases i <;> simp [C, f2LowerBoundCircuit]
  have hmin : IsMinimal C := by
    intro S hSne hSuniv hS0
    have hcard : S.card = 1 ∨ S.card = 2 := by
      have hpos := Finset.card_pos.mpr hSne
      have hlt : S.card < 3 := by
        have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSuniv⟩
        simpa using Finset.card_lt_card hss
      omega
    rcases hcard with h1 | h2
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton] at hS0
      exact hgate_ne i hS0
    · -- Complement `Finset.univ \ S` has size 1; its single gate equals `-∑_{i ∈ S} = 0`, contradiction!
      have hcomp_card : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcomp_card
      have hadd := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => evalGate (C i))
      rw [hj, Finset.sum_singleton, hS0, add_zero] at hadd
      exact hgate_ne j (hadd.trans hzero)
  have hrank : circuitRank C = r := by
    have htop : circuitSpan C = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_sum : v = ∑ j : Fin r, v j • Pi.single j (1 : ZMod 2) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_sum]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      obtain ⟨h0mem, hsing⟩ := f2SubspaceList_mem_single r (r - 2) (by omega)
      have he0_mem : e0 ∈ circuitSpan C := by
        refine Submodule.subset_span ⟨0, ?_⟩
        simp only [C, f2LowerBoundCircuit, List.mem_map]
        exact ⟨0, h0mem, by simp [e0]⟩
      have he1_mem : e1 ∈ circuitSpan C := by
        refine Submodule.subset_span ⟨1, ?_⟩
        simp only [C, f2LowerBoundCircuit, List.mem_map]
        exact ⟨0, h0mem, by simp [e1]⟩
      by_cases hj0 : j.1 = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0
        rwa [this]
      · by_cases hj1 : j.1 = 1
        · have : j = ⟨1, by omega⟩ := Fin.ext hj1
          rwa [this]
        · have hge2 : 2 ≤ j.1 := by omega
          have hlt : j.1 < (r - 2) + 2 := by omega
          have hmem_e0j : e0 + Pi.single j (1 : ZMod 2) ∈ circuitSpan C := by
            refine Submodule.subset_span ⟨0, ?_⟩
            simp only [C, f2LowerBoundCircuit, List.mem_map]
            exact ⟨Pi.single j 1, hsing j hge2 hlt, rfl⟩
          have hsub : (e0 + Pi.single j 1) - e0 = Pi.single j (1 : ZMod 2) := by abel
          exact hsub ▸ Submodule.sub_mem _ hmem_e0j he0_mem
    rw [circuitRank, htop, finrank_top, Module.finrank_fin_fun]
  have hlog : Nat.log 2 (2 ^ (r - 2)) + 2 = r := by
    rw [Nat.log_pow (by omega)]
    omega
  exact ⟨hzero, hsimp, hmin, hrank, hrank.trans hlog.symm⟩

/-- **Kernel-Checked Witness 1 (`r = 3`, `d = 2`, `𝔽₂`):**
Concrete 3-variable additive-polynomial identity `x(x+z) + y(y+z) + (x+y)(x+y+z) = 0` over `ZMod 2`
evaluated exhaustively across all `8` inputs by `decide`, together with exact rank `3`. -/
theorem witness_f2_r3_identity :
    (∀ x y z : ZMod 2, x * (x + z) + y * (y + z) + (x + y) * (x + y + z) = 0) ∧
    circuitRank (f2LowerBoundCircuit 3 (by omega)) = 3 :=
  ⟨by decide, (ss11_rank_omega_log_d_lower_bound 3 (by omega)).2.2.2.1⟩

/-- **Kernel-Checked Witness 2 (`r = 4`, `d = 4`, `𝔽₂`):**
Concrete 4-variable additive-polynomial identity over `ZMod 2` (`G(x₀) + G(x₁) + G(x₀ + x₁) = 0`
with `V = span(x₂, x₃)`) verified exhaustively over all `16` points by `decide`, together with
exact rank `4`. -/
theorem witness_f2_r4_identity :
    (∀ x y z w : ZMod 2,
      x * (x + z) * (x + w) * (x + z + w) +
      y * (y + z) * (y + w) * (y + z + w) +
      (x + y) * (x + y + z) * (x + y + w) * (x + y + z + w) = 0) ∧
    circuitRank (f2LowerBoundCircuit 4 (by omega)) = 4 :=
  ⟨by decide, (ss11_rank_omega_log_d_lower_bound 4 (by omega)).2.2.2.1⟩

/-- **Kernel-Checked Witness 3 (`k = 2` Ideal Matching over `ℚ`):**
Modulo `W = span(e₀)`, the linear forms `e₁ + 2 e₀` and `3 e₁ - e₀` in `ℚ²` satisfy `MatchMod W`
(with scalar `1 / 3 ≠ 0`), verified directly by `norm_num`. -/
theorem witness_k2_ideal_matching_rat :
    let e0 : Fin 2 → ℚ := ![1, 0]
    let e1 : Fin 2 → ℚ := ![0, 1]
    MatchMod (Submodule.span ℚ {e0}) (e1 + (2 : ℚ) • e0) ((3 : ℚ) • e1 - e0) := by
  refine ⟨(1 : ℚ) / 3, by norm_num, ?_⟩
  rw [Submodule.mem_span_singleton]
  refine ⟨(7 : ℚ) / 3, ?_⟩
  funext i
  fin_cases i <;> norm_num

/-- **Kernel-Checked Witness 4 (`k = 2` Ideal Matching over `ZMod 2`):**
Modulo `W = span(e₀)`, the linear forms `e₁` and `e₁ + e₀` in `(ZMod 2)²` satisfy `MatchMod W`. -/
theorem witness_k2_ideal_matching_zmod2 :
    let e0 : Fin 2 → ZMod 2 := ![1, 0]
    let e1 : Fin 2 → ZMod 2 := ![0, 1]
    MatchMod (Submodule.span (ZMod 2) {e0}) e1 (e1 + e0) := by
  refine ⟨1, by decide, ?_⟩
  rw [Submodule.mem_span_singleton]
  refine ⟨1, ?_⟩
  funext i
  fin_cases i <;> decide

end SharpnessAndWitnesses

end PNP.SS11
