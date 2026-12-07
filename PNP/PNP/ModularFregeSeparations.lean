/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularFregeParisWilkie
import PNP.ModularFregeRefutations
import PNP.ModularBoundedArithSeparations
import PNP.FregeTreeAndLogDepthEquiv

/-!
# Modular Constant-Depth Frege (`AC⁰[p]`-Frege), Complete Paris–Wilkie Translation,
# and Distinct-Prime `p ≠ q` Smolensky Incomparability

Completes the polynomial-size Paris–Wilkie propositional translation `V⁰[p] → AC⁰[p]`-Frege
for every modulus `p ≥ 2` and establishes unconditional distinct-prime `p ≠ q` modular
incomparability via Smolensky's `AlgebraicClosure (ZMod p)` circuit lower bound and feasible
interpolation, crediting `cslib-frontier` (`Logics/Propositional/ParitySystem/Tseitin.lean`,
`Logics/Propositional/Frege.lean`) and `open-goat/pequalnp-proofs`
(`Defs/ProofComplexityLin.lean`). Propositional `DAGRes ⊊_p AC⁰-Frege ⊊_p AC⁰[2]-Frege`
separations and the Master Hierarchy Theorem live in `PNP.ModularFregeHierarchy`.

## Main Components

1. **Section 0 — Complete Paris–Wilkie Translation (`V⁰[p] → AC⁰[p]`-Frege):**
   - Compiles the remaining modular counting axioms (`compileModPZeroExt`,
     `compileModPZeroPeriod`), bounded induction (`compileIndLoop`), bounded quantifiers
     (`compileBQuant`), and arithmetic atoms (`compileBasicArith`) into
     `compileV0ModPProof`, yielding `v0ModP_translates_to_ac0ModPFrege`,
     `pwModP_sound_from_frege`, and `ac0ModP_lower_bound_implies_v0ModP_unprovable`.

2. **Section 1 — Distinct-Prime `p ≠ q` Smolensky Barrier, Interpolation, & `V⁰[p]` Reflection:**
   - Encodes split modular counting CNFs, derives `smolensky_ac0ModP_circuit_eval_barrier`
     and `ac0ModP_interpolant_exp_lower_bound` against `AC⁰[q]` polynomial refutations, and
     links propositional barriers back to `v0ModP_modQ_reflection_and_incomparability` and
     `modP_modQ_pairwise_incomparability`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ModularFregeSeparations

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BussFregePHP
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeTranslation
open PNP.ModularFregeParisWilkie
open PNP.ModularFregeRefutations
open PNP.FregeTreeAndLogDepth

/-! ## Section 0: Complete Paris–Wilkie Translation (`V⁰[p] → AC⁰[p]`-Frege) -/

/-- Transport an `AC0ModPFregeDerivation` across a sequent equality. -/
def castDeriv {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {S₁ S₂ : AC0ModPSequent p n} (h : S₁ = S₂)
    (D : AC0ModPFregeDerivation p hp cnf d S₁) : AC0ModPFregeDerivation p hp cnf d S₂ :=
  h ▸ D

/-- `castDeriv` preserves `symbolSize`. -/
@[simp] theorem castDeriv_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {S₁ S₂ : AC0ModPSequent p n} (h : S₁ = S₂)
    (D : AC0ModPFregeDerivation p hp cnf d S₁) :
    (castDeriv h D).symbolSize = D.symbolSize := by
  subst h; rfl

/-- Updating a natural-number environment at `x` returns the new value at `x`. -/
@[simp] theorem updateEnv_self (ρ : Nat → Nat) (x v : Nat) : updateEnv ρ x v x = v := by
  simp [updateEnv]

/-- Updating a natural-number environment at `x` preserves all `y ≠ x`. -/
@[simp] theorem updateEnv_other (ρ : Nat → Nat) {x y : Nat} (v : Nat) (h : y ≠ x) :
    updateEnv ρ x v y = ρ y := by
  simp [updateEnv, h]

/-- Each element of a list has `AC0ModPCircuit.size` bounded by `listSumSize`. -/
theorem listSumSize_mem_le {p n : Nat} {c : AC0ModPFormula p n} :
    ∀ {cs : List (AC0ModPFormula p n)}, c ∈ cs → c.size ≤ AC0ModPCircuit.size.listSumSize cs
  | [], h => by cases h
  | x :: xs, h => by
      simp only [AC0ModPCircuit.size.listSumSize]
      rcases List.mem_cons.mp h with rfl | hx
      · omega
      · have := listSumSize_mem_le hx; omega

/-- Every formula in a sequent has depth at most the sequent's depth. -/
theorem mem_depth_le_seq {p n : Nat} {S : AC0ModPSequent p n} {φ : AC0ModPFormula p n}
    (h : φ ∈ S.lhs ∨ φ ∈ S.rhs) : φ.depth ≤ S.depth := by
  have hl : ∀ {xs : List (AC0ModPFormula p n)}, φ ∈ xs →
      φ.depth ≤ AC0ModPCircuit.depth.listMaxDepth xs := by
    intro xs hxs
    induction xs with
    | nil => cases hxs
    | cons a as ih =>
        simp only [AC0ModPCircuit.depth.listMaxDepth]
        rcases List.mem_cons.mp hxs with rfl | has
        · exact Nat.le_max_left ..
        · exact Nat.le_trans (ih has) (Nat.le_max_right ..)
  rcases S with ⟨Γ, Δ⟩
  simp only [AC0ModPSequent.depth] at h ⊢
  rcases h with h | h
  · exact Nat.le_trans (hl h) (Nat.le_max_left ..)
  · exact Nat.le_trans (hl h) (Nat.le_max_right ..)

/-- Monomial power helper `S^k ≤ S^5` for `1 ≤ S` and `k ≤ 5`. -/
theorem pow_le_pow5_pw {S k : Nat} (hS : 1 ≤ S) (hk : k ≤ 5) : S ^ k ≤ S ^ 5 :=
  Nat.pow_le_pow_right hS hk

/-- Every `NumTerm` has positive polynomial size exponent `1 ≤ t.polyExp`. -/
theorem numTerm_polyExp_pos : ∀ t : NumTerm, 1 ≤ t.polyExp
  | .zero => by rw [NumTerm.polyExp.eq_2]
  | .one => by rw [NumTerm.polyExp.eq_3]
  | .var _ => by rw [NumTerm.polyExp.eq_1]
  | .len _ => by rw [NumTerm.polyExp.eq_4]
  | .add t₁ _ => by
      have h1 := numTerm_polyExp_pos t₁
      rw [NumTerm.polyExp.eq_5]
      omega
  | .mul t₁ t₂ => by
      have h1 := numTerm_polyExp_pos t₁
      have h2 := numTerm_polyExp_pos t₂
      rw [NumTerm.polyExp.eq_6]
      omega

/-- Every `V0ModPProof` has positive environment multiplier `1 ≤ v0EnvMult d`. -/
theorem v0EnvMult_pos {p : Nat} : ∀ {Γ Δ : List (SigmaB0ModPForm p)} (d : V0ModPProof p Γ Δ),
    1 ≤ v0EnvMult d := by
  intro Γ Δ d
  induction d with
  | cut _ d₁ _ ih₁ _ => exact Nat.le_trans ih₁ (Nat.le_max_left ..)
  | andR _ _ d₁ _ ih₁ _ => exact Nat.le_trans ih₁ (Nat.le_max_left ..)
  | orL _ _ d₁ _ ih₁ _ => exact Nat.le_trans ih₁ (Nat.le_max_left ..)
  | bAllR _ b _ _ d ih => exact Nat.mul_pos (numTerm_polyExp_pos b) ih
  | bExL _ b _ _ d ih => exact Nat.mul_pos (numTerm_polyExp_pos b) ih
  | ind _ _ _ _ d₀ _ ih₀ _ => exact Nat.le_trans ih₀ (Nat.le_max_left ..)
  | _ =>
      all_goals
        first
        | exact Nat.le_refl 1
        | assumption

private theorem add_le_mul_of_three_le {x y : Nat} (hx : 3 ≤ x) (hy : 3 ≤ y) : x + y ≤ x * y := by
  have h1 : 2 * x ≤ x * y := by
    rw [Nat.mul_comm 2 x]
    exact Nat.mul_le_mul_left x (by omega)
  have h2 : 2 * y ≤ x * y := Nat.mul_le_mul_right y (by omega)
  omega

private theorem bq_exp_le {b e : Nat} (hb : 1 ≤ b) : b + e + 2 + 1 ≤ b * (e + 3) + 6 := by
  have h1 : e ≤ b * e := Nat.le_mul_of_pos_left e hb
  rw [Nat.mul_add]
  omega

private theorem mul_le_c_sq {a b c₁ c₂ c S : Nat}
    (ha : a ≤ c₁ * S) (hb : b ≤ c₂ * S) (hc : c₁ * c₂ ≤ c) : a * b ≤ c * S * S := by
  have h1 := Nat.mul_le_mul ha hb
  have h2 : c₁ * S * (c₂ * S) = c₁ * c₂ * S * S := by ring
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right S (Nat.mul_le_mul_right S hc))

private theorem modPZeroExt_poly_bound {S M ext swap : Nat}
    (hS : 3 ≤ S) (hM : M ≤ 200 * S + 1000)
    (hext : ext ≤ 5 * S * (S + 12) + S * (2 * M + 160 * S * (3 * S + 12)) + (3 * S + 12))
    (hswap : swap ≤ ext + (4 * S + 3)) : swap ≤ 5000 * S ^ 4 := by
  have hS1 : S ≤ S * S := Nat.le_mul_of_pos_right S (by omega)
  have hS2 : S * S ≤ S * S * S := Nat.le_mul_of_pos_right _ (by omega)
  have hS3 : S * S * S ≤ S ^ 4 := by
    have h := Nat.le_mul_of_pos_right (S * S * S) (show 0 < S by omega)
    rwa [show S * S * S * S = S ^ 4 by ring] at h
  have h9 : 9 ≤ S * S := Nat.mul_le_mul hS hS
  have h12 : S + 12 ≤ 5 * S := by omega
  have h312 : 3 * S + 12 ≤ 7 * S := by omega
  have hA : 5 * S * (S + 12) ≤ 25 * (S * S) := by
    have := Nat.mul_le_mul_left (5 * S) h12
    rwa [show 5 * S * (5 * S) = 25 * (S * S) by ring] at this
  have hB1 : 2 * M ≤ 650 * (S * S) := by omega
  have hB2 : 160 * S * (3 * S + 12) ≤ 1120 * (S * S) := by
    have := Nat.mul_le_mul_left (160 * S) h312
    rwa [show 160 * S * (7 * S) = 1120 * (S * S) by ring] at this
  have hB : S * (2 * M + 160 * S * (3 * S + 12)) ≤ 1770 * (S * S * S) := by
    have := Nat.mul_le_mul_left S (Nat.add_le_add hB1 hB2)
    rwa [show S * (650 * (S * S) + 1120 * (S * S)) = 1770 * (S * S * S) by ring] at this
  have hS2_4 : S * S ≤ S ^ 4 := Nat.le_trans hS2 hS3
  omega

private theorem list_depth_single {α : Type*} {f : α → Nat} {a : α} {d : Nat}
    (ha : f a ≤ d) : ∀ z ∈ [a], f z ≤ d := by
  intro z hz; rw [List.mem_singleton.mp hz]; exact ha

private theorem list_depth_pair {α : Type*} {f : α → Nat} {a b : α} {d : Nat}
    (ha : f a ≤ d) (hb : f b ≤ d) : ∀ z ∈ [a, b], f z ≤ d := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ha
  · rw [List.mem_singleton.mp hz]; exact hb

private theorem list_depth_triple {α : Type*} {f : α → Nat} {a b c : α} {d : Nat}
    (ha : f a ≤ d) (hb : f b ≤ d) (hc : f c ≤ d) : ∀ z ∈ [a, b, c], f z ≤ d := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ha
  · exact list_depth_pair hb hc z hz

/-- Environment update at `x` bounded by `B ^ (E_env * k)` when `v ≤ B ^ (E_env * k)`. -/
theorem updateEnv_pow_le {B E_env k v : Nat} (hB : 1 ≤ B) (hk : 1 ≤ k) (ρ : Nat → Nat)
    (hρ : ∀ y, ρ y ≤ B ^ E_env) (x : Nat) (hv : v ≤ B ^ (E_env * k)) :
    ∀ y, updateEnv ρ x v y ≤ B ^ (E_env * k) := by
  intro y
  by_cases hy : y = x
  · subst hy; rw [updateEnv_self]; exact hv
  · rw [updateEnv_other ρ v hy]
    exact Nat.le_trans (hρ y) (nat_pow_mono hB (Nat.le_mul_of_pos_right E_env hk))

/-- Shared polynomial size bound for structural rules in `compileV0ModPProof`. -/
def pwCompileStruct {p : Nat} (hp : 0 < p) {n B E_env M d₁ : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (hM : 1 ≤ M) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    {Γ₁ Δ₁ Γ₂ Δ₂ : List (SigmaB0ModPForm p)} (e_sub : Nat)
    (D : AC0ModPFregeDerivation p hp ([] : CNF n) d₁ (pwModPSequent hp n ρ Γ₁ Δ₁))
    (hD : D.symbolSize ≤ (p + B) ^ (E_env * M * e_sub))
    (hL : ∀ φ ∈ (pwModPSequent hp n ρ Γ₁ Δ₁).lhs, φ ∈ (pwModPSequent hp n ρ Γ₂ Δ₂).lhs)
    (hR : ∀ ψ ∈ (pwModPSequent hp n ρ Γ₁ Δ₁).rhs, ψ ∈ (pwModPSequent hp n ρ Γ₂ Δ₂).rhs) :
    { D' : AC0ModPFregeDerivation p hp ([] : CNF n) (max (seqMaxQDepth Γ₂ Δ₂) d₁)
        (pwModPSequent hp n ρ Γ₂ Δ₂) //
      D'.symbolSize ≤ (p + B) ^ (E_env * M * (max e_sub (seqSizeBound Γ₂ Δ₂) + 2)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  have hd_s : (pwModPSequent hp n ρ Γ₂ Δ₂).depth ≤ max (seqMaxQDepth Γ₂ Δ₂) d₁ :=
    Nat.le_trans (pwModPSequent_depth_le hp n ρ Γ₂ Δ₂) (Nat.le_max_left ..)
  have D_w := pwStructWrap hp D hL hR (Nat.max_le.mpr ⟨Nat.le_max_right .., hd_s⟩)
  refine ⟨D_w.1, ?_⟩
  let e_m := max e_sub (seqSizeBound Γ₂ Δ₂)
  have h1 : D.symbolSize ≤ K ^ (E_env * M * e_m) :=
    Nat.le_trans hD (nat_pow_mono (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left ..)))
  have h2 : (pwModPSequent hp n ρ Γ₂ Δ₂).size ≤ K ^ (E_env * M * e_m) :=
    Nat.le_trans (pwModPSequent_size_le_pow hp hB hE ρ hρ Γ₂ Δ₂) (nat_pow_mono (by omega)
      (Nat.mul_le_mul (Nat.le_mul_of_pos_right E_env hM) (Nat.le_max_right ..)))
  have h3 : 2 * K ^ (E_env * M * e_m) ≤ K ^ (E_env * M * (e_m + 2)) :=
    const_mul_pow_le hK3 (Nat.mul_pos hE hM) (by decide : 2 ≤ 3 ^ 2) (Nat.le_refl _)
  have hw := D_w.2
  change D_w.1.symbolSize ≤ K ^ (E_env * M * (e_m + 2))
  omega

/-- Shared size bound helper for unary propositional rules in `compileV0ModPProof`. -/
theorem pwUnarySizeBound {p : Nat} {n B E_env M e_sub : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (hM : 1 ≤ M) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (Γ Δ : List (SigmaB0ModPForm p)) (hp : 0 < p) (s_sub s_out : Nat)
    (h_sub : s_sub ≤ (p + B) ^ (E_env * M * e_sub))
    (h_out : s_out ≤ s_sub + (pwModPSequent hp n ρ Γ Δ).size) :
    s_out ≤ (p + B) ^ (E_env * M * (max e_sub (seqSizeBound Γ Δ) + 2)) := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let e_m := max e_sub (seqSizeBound Γ Δ)
  have h1 : s_sub ≤ K ^ (E_env * M * e_m) :=
    Nat.le_trans h_sub (nat_pow_mono (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left ..)))
  have h2 : (pwModPSequent hp n ρ Γ Δ).size ≤ K ^ (E_env * M * e_m) :=
    Nat.le_trans (pwModPSequent_size_le_pow hp hB hE ρ hρ Γ Δ) (nat_pow_mono (by omega)
      (Nat.mul_le_mul (Nat.le_mul_of_pos_right E_env hM) (Nat.le_max_right ..)))
  have h3 : 2 * K ^ (E_env * M * e_m) ≤ K ^ (E_env * M * (e_m + 2)) :=
    const_mul_pow_le hK3 (Nat.mul_pos hE hM) (by decide : 2 ≤ 3 ^ 2) (Nat.le_refl _)
  exact Nat.le_trans h_out (Nat.le_trans (Nat.add_le_add h1 h2) (by rw [← Nat.two_mul]; exact h3))

/-- Shared size bound helper for binary propositional rules (`andR`, `orL`) in `compileV0ModPProof`. -/
theorem pwBinaryPairSizeBound {p : Nat} {n B E_env M₁ M₂ e₁ e₂ : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (hM₁ : 1 ≤ M₁) (_hM₂ : 1 ≤ M₂)
    (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (Γ Δ : List (SigmaB0ModPForm p)) (hp : 0 < p) (s₁ s₂ s_out : Nat)
    (h₁ : s₁ ≤ (p + B) ^ (E_env * M₁ * e₁)) (h₂ : s₂ ≤ (p + B) ^ (E_env * M₂ * e₂))
    (h_out : s_out ≤ 2 * max s₁ s₂ + (pwModPSequent hp n ρ Γ Δ).size + 1) :
    s_out ≤ (p + B) ^ (E_env * max M₁ M₂ * (max e₁ e₂ + seqSizeBound Γ Δ + 3)) := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let M_top := max M₁ M₂
  have hM_top : 1 ≤ M_top := Nat.le_trans hM₁ (Nat.le_max_left ..)
  let e_sum := max e₁ e₂ + seqSizeBound Γ Δ
  have hs1 : s₁ ≤ K ^ (E_env * M_top * e_sum) := Nat.le_trans h₁
    (nat_pow_mono (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul_left E_env (Nat.le_max_left ..)) (by dsimp only [e_sum]; omega)))
  have hs2 : s₂ ≤ K ^ (E_env * M_top * e_sum) := Nat.le_trans h₂
    (nat_pow_mono (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul_left E_env (Nat.le_max_right ..)) (by dsimp only [e_sum]; omega)))
  have hss : (pwModPSequent hp n ρ Γ Δ).size ≤ K ^ (E_env * M_top * e_sum) :=
    Nat.le_trans (pwModPSequent_size_le_pow hp hB hE ρ hρ Γ Δ)
      (nat_pow_mono (by omega)
        (Nat.mul_le_mul (by simpa using Nat.mul_le_mul_left E_env hM_top)
          (by dsimp only [e_sum]; omega)))
  have hpos : 1 ≤ K ^ (E_env * M_top * e_sum) := Nat.pow_pos (by omega)
  exact Nat.le_trans (by omega : s_out ≤ 4 * K ^ (E_env * M_top * e_sum))
    (const_mul_pow_le hK3 (Nat.mul_pos hE hM_top) (by decide : 4 ≤ 3 ^ 3) (Nat.le_refl _))

/-- Transport any derivation whose explicit bounds equal `(d_out, M_out, e_out)`. -/
def pwDerivCast {p : Nat} {hp : 0 < p} {n B E_env d₁ d_out M₁ M_out e₁ e_out : Nat}
    {S : AC0ModPSequent p n}
    (hd : d₁ = d_out) (hM : M₁ = M_out) (he : e₁ = e_out)
    (res : { D : AC0ModPFregeDerivation p hp ([] : CNF n) d₁ S //
      D.symbolSize ≤ (p + B) ^ (E_env * M₁ * e₁) }) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) d_out S //
      D.symbolSize ≤ (p + B) ^ (E_env * M_out * e_out) } :=
  ⟨hd ▸ res.1, by subst hd hM he; exact res.2⟩

private theorem modPZeroExt_M_arith (S a : Nat)
    (h : a ≤ (4 * S + 3) + 50 * (3 * S + 12)) : a ≤ 200 * S + 1000 :=
  Nat.le_trans h (by linarith)

/-- Compile `V0ModPProof.modPZeroExt`: bounded equivalence on `[0, t)` transfers
`MOD_p == 0` congruence across `φ` and `ψ`. -/
def compileModPZeroExt {p : Nat} (hp : 0 < p) {n B E_env d : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (x : Nat) (t : NumTerm) (φ ψ : SigmaB0ModPForm p)
    (hd : max (3 + max φ.qdepth ψ.qdepth) (1 + ψ.qdepth) ≤ d) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) d
        (pwModPSequent hp n ρ [SigmaB0ModPForm.bAll x t (φ.iff ψ), SigmaB0ModPForm.modP_zero x t φ]
          [SigmaB0ModPForm.modP_zero x t ψ]) //
      D.symbolSize ≤
        (p + B) ^ (E_env * (4 * (t.polyExp * (max φ.sizeExp ψ.sizeExp + 2) + 6) + 20)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let N := NumTerm.evalLen ρ (singleLen n) t
  let f : Nat → AC0ModPFormula p n := fun i => pwTranslateModP hp n (updateEnv ρ x i) φ
  let g : Nat → AC0ModPFormula p n := fun i => pwTranslateModP hp n (updateEnv ρ x i) ψ
  let fs : List (AC0ModPFormula p n) := (List.range N).map f
  let gs : List (AC0ModPFormula p n) := (List.range N).map g
  let h : Nat → AC0ModPFormula p n := fun i => (f i).iff (g i)
  let hs : List (AC0ModPFormula p n) := (List.range N).map h
  let H : AC0ModPFormula p n := AC0ModPCircuit.bigAnd hs
  let r0 : Fin p := ⟨0, hp⟩
  let pairs : List (AC0ModPFormula p n × AC0ModPFormula p n) :=
    (List.range N).map fun i => (f i, g i)
  have hN_le : N ≤ B ^ (E_env * t.polyExp) := numTerm_evalLen_le_pow hB hE ρ hρ t
  let E_fg := t.polyExp * (max φ.sizeExp ψ.sizeExp + 1)
  have hf_K : ∀ i ∈ List.range N, (f i).size ≤ K ^ (E_env * E_fg) := by
    intro i hi
    have hup := updateEnv_pow_le (by omega) (numTerm_polyExp_pos t) ρ hρ x
      (Nat.le_trans (Nat.le_of_lt (List.mem_range.mp hi)) hN_le)
    have hsz := pwTranslateModP_size_le_pow_env hp hB (Nat.mul_pos hE (numTerm_polyExp_pos t))
      (updateEnv ρ x i) hup φ
    have h1 : B ^ (E_env * t.polyExp * φ.sizeExp) ≤ B ^ (E_env * E_fg) := by
      apply nat_pow_mono (by omega); rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left E_env
        (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_max_left ..) (Nat.le_succ _)))
    exact Nat.le_trans (Nat.le_trans hsz h1) (Nat.pow_le_pow_left (Nat.le_add_left B p) _)
  have hg_K : ∀ i ∈ List.range N, (g i).size ≤ K ^ (E_env * E_fg) := by
    intro i hi
    have hup := updateEnv_pow_le (by omega) (numTerm_polyExp_pos t) ρ hρ x
      (Nat.le_trans (Nat.le_of_lt (List.mem_range.mp hi)) hN_le)
    have hsz := pwTranslateModP_size_le_pow_env hp hB (Nat.mul_pos hE (numTerm_polyExp_pos t))
      (updateEnv ρ x i) hup ψ
    have h1 : B ^ (E_env * t.polyExp * ψ.sizeExp) ≤ B ^ (E_env * E_fg) := by
      apply nat_pow_mono (by omega); rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left E_env
        (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_max_right ..) (Nat.le_succ _)))
    exact Nat.le_trans (Nat.le_trans hsz h1) (Nat.pow_le_pow_left (Nat.le_add_left B p) _)
  let S := K ^ (E_env * (E_fg + t.polyExp + 2))
  have hS_pos : 1 ≤ S := Nat.pow_pos (by omega)
  have hN_K : N ≤ K ^ (E_env * t.polyExp) :=
    Nat.le_trans hN_le (Nat.pow_le_pow_left (Nat.le_add_left B p) _)
  have hh_K : ∀ i ∈ List.range N, (h i).size ≤ 4 * K ^ (E_env * E_fg) + 5 := by
    intro i hi; have := hf_K i hi; have := hg_K i hi; dsimp only [h]; rw [iff_size]; omega
  have hEfg_pos : 1 ≤ E_env * E_fg :=
    Nat.mul_pos hE (Nat.mul_pos (numTerm_polyExp_pos t) (Nat.succ_pos _))
  have hpow_ge3 : 3 ≤ K ^ (E_env * E_fg) :=
    Nat.le_trans hK3 (Nat.le_self_pow (Nat.ne_of_gt hEfg_pos) K)
  have hS_ge3 : 3 ≤ S :=
    Nat.le_trans hK3 (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos hE (Nat.succ_pos _))) K)
  have hH_le : H.size ≤ S := by
    have hls := AC0ModPCircuit.listSumSize_le (4 * K ^ (E_env * E_fg) + 5) hs (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz; exact hh_K i hi)
    have hlen : hs.length = N := by dsimp only [hs]; rw [List.length_map, List.length_range]
    rw [hlen] at hls
    have h6 : 4 * K ^ (E_env * E_fg) + 5 ≤ 6 * K ^ (E_env * E_fg) := by omega
    have h4 : N * (4 * K ^ (E_env * E_fg) + 5) + 1 ≤
        K ^ (E_env * t.polyExp) * (6 * K ^ (E_env * E_fg)) + 1 := by
      have := Nat.mul_le_mul hN_K h6; omega
    have hpow_m : K ^ (E_env * t.polyExp) * K ^ (E_env * E_fg) =
        K ^ (E_env * (E_fg + t.polyExp)) := by
      rw [← Nat.pow_add, Nat.add_comm (E_env * t.polyExp), ← Nat.mul_add]
    have hpos2 : 1 ≤ K ^ (E_env * (E_fg + t.polyExp)) := Nat.pow_pos (by omega)
    have h_m : K ^ (E_env * t.polyExp) * (6 * K ^ (E_env * E_fg)) + 1 =
        6 * K ^ (E_env * (E_fg + t.polyExp)) + 1 := by
      rw [← hpow_m]; ring
    have h9s : 9 * K ^ (E_env * (E_fg + t.polyExp)) ≤ S :=
      const_mul_pow_le hK3 hE (by decide : 9 ≤ 3 ^ 2) (Nat.le_refl _)
    change 1 + AC0ModPCircuit.size.listSumSize hs ≤ S; omega
  have hd_f : ∀ i, (f i).depth ≤ max φ.qdepth ψ.qdepth := fun i =>
    Nat.le_trans (pwTranslateModP_depth_le hp n φ _) (Nat.le_max_left ..)
  have hd_g : ∀ i, (g i).depth ≤ max φ.qdepth ψ.qdepth := fun i =>
    Nat.le_trans (pwTranslateModP_depth_le hp n ψ _) (Nat.le_max_right ..)
  have hH_depth : H.depth ≤ 3 + max φ.qdepth ψ.qdepth := by
    have hmem : ∀ z ∈ hs, z.depth ≤ 2 + max φ.qdepth ψ.qdepth := by
      intro z hz; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      dsimp only [h]
      exact Nat.le_trans (iff_depth_add2_le (f i) (g i) (hd_f i) (hd_g i)) (by omega)
    have hmd := AC0ModPCircuit.listMaxDepth_le (2 + max φ.qdepth ψ.qdepth) hs hmem
    change 1 + AC0ModPCircuit.depth.listMaxDepth hs ≤ 3 + max φ.qdepth ψ.qdepth; omega
  have hd_H : H.depth ≤ d := Nat.le_trans hH_depth (Nat.le_trans (Nat.le_max_left ..) hd)
  have h_mp1 : pairs.map Prod.fst = fs := by dsimp only [pairs, fs]; rw [List.map_map]; rfl
  have h_mp2 : pairs.map Prod.snd = gs := by dsimp only [pairs, gs]; rw [List.map_map]; rfl
  have hpairs_depth : 1 + max (AC0ModPCircuit.depth.listMaxDepth (pairs.map Prod.fst))
      (AC0ModPCircuit.depth.listMaxDepth (pairs.map Prod.snd)) ≤ d := by
    rw [h_mp1, h_mp2]
    have hm1 := AC0ModPCircuit.listMaxDepth_le φ.qdepth fs (fun z hz => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; exact pwTranslateModP_depth_le hp n φ _)
    have hm2 := AC0ModPCircuit.listMaxDepth_le ψ.qdepth gs (fun z hz => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; exact pwTranslateModP_depth_le hp n ψ _)
    omega
  let M := 200 * S + 1000
  have h_branch : ∀ q ∈ pairs,
      { D : AC0ModPFregeDerivation p hp ([] : CNF n) d { lhs := q.1 :: [H], rhs := [q.2] } //
        D.symbolSize ≤ M } ×
      { D : AC0ModPFregeDerivation p hp ([] : CNF n) d { lhs := q.2 :: [H], rhs := [q.1] } //
        D.symbolSize ≤ M } := by
    intro q hq
    obtain ⟨k, hk, hqk⟩ := findMappedNatPair (fun i => (f i, g i)) (List.range N) q hq
    have hk_lt : k < N := List.mem_range.mp hk
    have hfk_d : (f k).depth ≤ d := by have := hd_f k; omega
    have hgk_d : (g k).depth ≤ d := by have := hd_g k; omega
    have hhk_d : (h k).depth ≤ d := by
      dsimp only [h]; have := iff_depth_add2_le (f k) (g k) (hd_f k) (hd_g k); omega
    let D_ax0 := AC0ModPFregeDerivation.axDeriv hp ([] : CNF n) (h k)
    let D_and0 := andLDeriv (k := k) (fs := hs) (Γ := []) (Δ := [h k])
      (by rw [List.length_map, List.length_range]; exact hk_lt)
      (castDeriv (by
        dsimp only [hs]
        rw [getD_map_range (fun i => h i) (AC0ModPCircuit.const true) N k hk_lt]) D_ax0)
    let D_ex : AC0ModPFregeDerivation p hp ([] : CNF n) d (AC0ModPSequent.mk [H] [h k]) :=
      D_and0.weakenDepth (Nat.max_le.mpr ⟨hhk_d,
        seq_depth_le_of_all (fun z hz => by rw [List.mem_singleton.mp hz]; exact hd_H)
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hhk_d)⟩)
    have h_eqp := iffDerivToEquivPair hp ([] : CNF n) d [H]
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact hd_H)
      (f k) (g k) hfk_d hgk_d hhk_d D_ex
    have hh_k_sz : (h k).size ≤ S := by
      have h6 : 4 * K ^ (E_env * E_fg) + 5 ≤ 6 * K ^ (E_env * E_fg) := by omega
      have h9 := const_mul_pow_le hK3 hE (by decide : 6 ≤ 3 ^ 2) (Nat.le_refl (K ^ (E_env * E_fg)))
      exact Nat.le_trans (hh_K k hk) (Nat.le_trans h6 (Nat.le_trans h9
        (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by omega)))))
    have hex_sz : D_ex.symbolSize ≤ 4 * S + 3 := by
      have h_eq_d : D_ex.symbolSize = D_ax0.symbolSize + (AC0ModPSequent.mk [H] [h k]).size := by
        dsimp only [D_ex, D_and0]
        rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, andLDeriv_symbolSize, castDeriv_symbolSize]
      have hax_sz : D_ax0.symbolSize = 2 * (h k).size + 2 :=
        AC0ModPFregeDerivation.axDeriv_symbolSize hp ([] : CNF n) (h k)
      have hs_sz : (AC0ModPSequent.mk [H] [h k]).size = H.size + (h k).size + 1 := rfl
      rw [h_eq_d, hax_sz, hs_sz]
      have h1 := Nat.add_le_add (Nat.mul_le_mul_left 2 hh_k_sz) (Nat.add_le_add hH_le hh_k_sz)
      omega
    have h_K_S : K ^ (E_env * E_fg) ≤ S :=
      nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by omega))
    have hsz_f : (f k).size ≤ S := Nat.le_trans (hf_K k hk) h_K_S
    have hsz_g : (g k).size ≤ S := Nat.le_trans (hg_K k hk) h_K_S
    have h2H : AC0ModPCircuit.size.listSumSize [H] = H.size := by simp [AC0ModPCircuit.size.listSumSize]
    have h_eqp_bd : ∀ a, a ≤ D_ex.symbolSize + 50 * ((f k).size + (g k).size + H.size + 12) → a ≤ M := by
      intro a ha
      have hfgH : (f k).size + (g k).size + H.size ≤ 3 * S := by
        calc (f k).size + (g k).size + H.size
            ≤ S + S + S := Nat.add_le_add (Nat.add_le_add hsz_f hsz_g) hH_le
          _ = 3 * S := by ring
      have h2 : (f k).size + (g k).size + H.size + 12 ≤ 3 * S + 12 := Nat.add_le_add_right hfgH 12
      have h3 := Nat.mul_le_mul_left 50 h2
      have h4 := Nat.add_le_add hex_sz h3
      exact modPZeroExt_M_arith S a (Nat.le_trans ha h4)
    have h1b : h_eqp.1.1.symbolSize ≤ D_ex.symbolSize + 50 * ((f k).size + (g k).size + H.size + 12) := by
      rw [← h2H]; exact h_eqp.1.2
    have h2b : h_eqp.2.1.symbolSize ≤ D_ex.symbolSize + 50 * ((f k).size + (g k).size + H.size + 12) := by
      rw [← h2H]; exact h_eqp.2.2
    exact ⟨⟨castDeriv (by rw [← hqk]) h_eqp.1.1, by rw [castDeriv_symbolSize]; exact h_eqp_bd _ h1b⟩,
           ⟨castDeriv (by rw [← hqk]) h_eqp.2.1, by rw [castDeriv_symbolSize]; exact h_eqp_bd _ h2b⟩⟩
  have h_ext := modPGateExtDeriv hp ([] : CNF n) d [H]
    (fun z hz => by rw [List.mem_singleton.mp hz]; exact hd_H) r0 pairs M hpairs_depth h_branch
  have h_swap := pwStructWrap hp h_ext.1
    (S₂ := AC0ModPSequent.mk [H, AC0ModPCircuit.modPGate r0 fs] [AC0ModPCircuit.modPGate r0 gs])
    (d₂ := d)
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact List.mem_cons_of_mem _ (by rw [h_mp1]; exact List.mem_singleton.mpr rfl)
      · exact List.mem_cons_self)
    (fun z hz => by rw [List.mem_singleton.mp hz, h_mp2]; exact List.mem_singleton.mpr rfl)
    (Nat.max_le.mpr ⟨Nat.le_refl d,
      seq_depth_le_of_all
        (fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hd_H
          · exact modPGate_depth_le_of_all r0 fs (fun u hu => by
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact pwTranslateModP_depth_le hp n φ _) (by omega))
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact modPGate_depth_le_of_all r0 gs (fun u hu => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact pwTranslateModP_depth_le hp n ψ _) (by omega))⟩)
  refine ⟨castDeriv (by
    dsimp only [pwModPSequent]
    simp only [List.map_cons, List.map_nil, pwTranslateModP.eq_9, pwTranslateModP.eq_11]
    have hiff : List.map (fun i => pwTranslateModP hp n (updateEnv ρ x i) (φ.iff ψ)) (List.range N) = hs := by
      apply List.map_congr_left; intro i _
      dsimp only [h, f, g, SigmaB0ModPForm.iff, SigmaB0ModPForm.imp]
      rw [pwTranslateModP.eq_7, pwTranslateModP.eq_8, pwTranslateModP.eq_8,
          pwTranslateModP.eq_6, pwTranslateModP.eq_6]
      rfl
    rw [hiff]) h_swap.1, ?_⟩
  rw [castDeriv_symbolSize]
  have h_len_p : pairs.length = N := by dsimp only [pairs]; rw [List.length_map, List.length_range]
  have hsum_fg : AC0ModPCircuit.size.listSumSize (pairs.map Prod.fst) +
      AC0ModPCircuit.size.listSumSize (pairs.map Prod.snd) ≤ 2 * S := by
    rw [h_mp1, h_mp2]
    have hl1 := AC0ModPCircuit.listSumSize_le (K ^ (E_env * E_fg)) fs (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz; exact hf_K i hi)
    have hl2 := AC0ModPCircuit.listSumSize_le (K ^ (E_env * E_fg)) gs (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz; exact hg_K i hi)
    have hlen1 : fs.length = N := by dsimp only [fs]; rw [List.length_map, List.length_range]
    have hlen2 : gs.length = N := by dsimp only [gs]; rw [List.length_map, List.length_range]
    have hprod : N * K ^ (E_env * E_fg) ≤ S := by
      have hp1 := Nat.mul_le_mul_right (K ^ (E_env * E_fg)) hN_K
      have hpow : K ^ (E_env * t.polyExp) * K ^ (E_env * E_fg) = K ^ (E_env * (E_fg + t.polyExp)) := by
        rw [← Nat.pow_add, Nat.add_comm (E_env * t.polyExp), ← Nat.mul_add]
      exact Nat.le_trans hp1 (Nat.le_trans (Nat.le_of_eq hpow)
        (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by omega))))
    rw [hlen1] at hl1; rw [hlen2] at hl2; omega
  have hH_S : AC0ModPCircuit.size.listSumSize [H] ≤ S := by
    simp only [AC0ModPCircuit.size.listSumSize, Nat.add_zero]; exact hH_le
  have hp_S : p ≤ S := Nat.le_trans (Nat.le_add_right p B)
    (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos hE (Nat.succ_pos _))) K)
  have hN_S : N ≤ S :=
    Nat.le_trans hN_K (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by omega)))
  have h_eb : h_ext.1.symbolSize ≤
      5 * p * (AC0ModPCircuit.size.listSumSize [H] + 12) +
        N * (2 * M + 160 * p *
          (AC0ModPCircuit.size.listSumSize (pairs.map Prod.fst) +
            AC0ModPCircuit.size.listSumSize (pairs.map Prod.snd) +
            AC0ModPCircuit.size.listSumSize [H] + 12)) +
        (AC0ModPCircuit.size.listSumSize (pairs.map Prod.fst) +
          AC0ModPCircuit.size.listSumSize (pairs.map Prod.snd) +
          AC0ModPCircuit.size.listSumSize [H] + 12) := by
    calc h_ext.1.symbolSize ≤ _ := h_ext.2
      _ = _ := by rw [h_len_p]
  have h_eb2 : h_ext.1.symbolSize ≤
      5 * S * (S + 12) + S * (2 * M + 160 * S * (3 * S + 12)) + (3 * S + 12) := by
    have h_fgS : AC0ModPCircuit.size.listSumSize (pairs.map Prod.fst) +
        AC0ModPCircuit.size.listSumSize (pairs.map Prod.snd) +
        AC0ModPCircuit.size.listSumSize [H] + 12 ≤ 3 * S + 12 := by omega
    refine Nat.le_trans h_eb ?_
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left 5 hp_S) (Nat.add_le_add_right hH_S 12)
      · exact Nat.mul_le_mul hN_S (Nat.add_le_add (Nat.le_refl _)
          (Nat.mul_le_mul (Nat.mul_le_mul_left 160 hp_S) h_fgS))
    · exact h_fgS
  have h_fin_sz : (AC0ModPSequent.mk [H, AC0ModPCircuit.modPGate r0 fs]
      [AC0ModPCircuit.modPGate r0 gs]).size ≤ 4 * S + 3 := by
    dsimp only [AC0ModPSequent.size]
    rw [listSumSize_cons_pw, listSumSize_cons_pw, listSumSize_nil_pw, listSumSize_cons_pw, listSumSize_nil_pw]
    have h1 : (AC0ModPCircuit.modPGate r0 fs).size = 1 + AC0ModPCircuit.size.listSumSize fs := rfl
    have h2 : (AC0ModPCircuit.modPGate r0 gs).size = 1 + AC0ModPCircuit.size.listSumSize gs := rfl
    rw [h_mp1, h_mp2] at hsum_fg; omega
  have hS1 := pow_le_pow4_pw hS_pos
  have hS2 : S * S ≤ S ^ 4 := by
    have h2 : S * S = S ^ 2 := by ring
    rw [h2]; exact Nat.pow_le_pow_right hS_pos (by decide : 2 ≤ 4)
  have hS3 : S * S * S ≤ S ^ 4 := by
    have h3 : S * S * S = S ^ 3 := by ring
    rw [h3]; exact Nat.pow_le_pow_right hS_pos (by decide : 3 ≤ 4)
  have hw := h_swap.2
  have h_swap_le : h_swap.1.symbolSize ≤ h_ext.1.symbolSize + (4 * S + 3) := by
    rw [hw]; exact Nat.add_le_add_left h_fin_sz _
  have h_bound : h_swap.1.symbolSize ≤ 5000 * S ^ 4 :=
    modPZeroExt_poly_bound hS_ge3 (by dsimp only [M]; exact Nat.le_refl _) h_eb2 h_swap_le
  have h_pow_final : 5000 * S ^ 4 ≤ K ^ (E_env * (4 * (E_fg + t.polyExp + 2) + 20)) := by
    have h1 := const_mul_pow_self_le (base := E_fg + t.polyExp + 2) (m := 4) (k := 20)
      hK3 hE (by decide : 5000 ≤ 3 ^ 20)
    simpa [S] using h1
  have htp_prod : E_fg + t.polyExp + 2 ≤ t.polyExp * (max φ.sizeExp ψ.sizeExp + 2) + 2 := by
    dsimp only [E_fg]
    calc t.polyExp * (max φ.sizeExp ψ.sizeExp + 1) + t.polyExp + 2
        = t.polyExp * (max φ.sizeExp ψ.sizeExp + 2) + 2 := by ring
      _ ≤ t.polyExp * (max φ.sizeExp ψ.sizeExp + 2) + 2 := Nat.le_refl _
  exact Nat.le_trans h_bound (Nat.le_trans h_pow_final
    (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by omega))))

private def modPPeriod_tailTrueDeriv {p : Nat} (hp : 0 < p) {n d N S : Nat}
    (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm p) (ht : t.maxVar < x)
    (ρ : Nat → Nat) (hN : NumTerm.evalLen ρ (singleLen n) t = N)
    (hd : φ.qdepth + 3 ≤ d)
    (H : AC0ModPFormula p n)
    (hH_def : H = AC0ModPCircuit.bigAnd ((List.range (N + p)).map fun i =>
      pwTranslateModP hp n (updateEnv ρ x i) ((SigmaB0ModPForm.le t (NumTerm.var x)).imp φ)))
    (hd_H : H.depth ≤ d) (hH_S : H.size ≤ 8 * S)
    (hf_S : ∀ i, i < N + p → (pwTranslateModP hp n (updateEnv ρ x i) φ).size ≤ S)
    (hd_f_all : ∀ i, (pwTranslateModP hp n (updateEnv ρ x i) φ).depth ≤ d) :
    ∀ y ∈ (List.range p).map fun j => pwTranslateModP hp n (updateEnv ρ x (N + j)) φ,
      { D : AC0ModPFregeDerivation p hp ([] : CNF n) d { lhs := [H], rhs := [y] } //
        D.symbolSize ≤ 250 * S } := by
  intro y hy
  let f : Nat → AC0ModPFormula p n := fun i => pwTranslateModP hp n (updateEnv ρ x i) φ
  let h : Nat → AC0ModPFormula p n :=
    fun i => pwTranslateModP hp n (updateEnv ρ x i) ((SigmaB0ModPForm.le t (NumTerm.var x)).imp φ)
  let hs : List (AC0ModPFormula p n) := (List.range (N + p)).map h
  have hH_eq_def : H = AC0ModPCircuit.bigAnd hs := hH_def
  obtain ⟨j, hj, hy_eq⟩ := findMappedNatIdx (fun j => f (N + j)) (List.range p) y hy
  have hj_lt : j < p := List.mem_range.mp hj
  have hidx_lt : N + j < N + p := Nat.add_lt_add_left hj_lt N
  have ht_ev_up : NumTerm.evalLen (updateEnv ρ x (N + j)) (singleLen n) t = N := by
    rw [numTerm_evalLen_congr (updateEnv ρ x (N + j)) ρ (singleLen n) t
      (fun w hw => updateEnv_other ρ (N + j) (by omega)), hN]
  have hle_true : decide (NumTerm.evalLen (updateEnv ρ x (N + j)) (singleLen n) t ≤
      NumTerm.evalLen (updateEnv ρ x (N + j)) (singleLen n) (NumTerm.var x)) = true := by
    rw [ht_ev_up, NumTerm.evalLen.eq_1, updateEnv_self]; exact decide_eq_true (Nat.le_add_right N j)
  have hh_eq : h (N + j) =
      AC0ModPCircuit.bigOr [AC0ModPCircuit.neg (AC0ModPCircuit.const true), f (N + j)] := by
    dsimp only [h, SigmaB0ModPForm.imp]
    rw [pwTranslateModP.eq_8, pwTranslateModP.eq_6, pwTranslateModP.eq_2, hle_true]
  have hh_d : (h (N + j)).depth ≤ d := by
    rw [hh_eq]
    simp only [AC0ModPCircuit.depth.eq_4, AC0ModPCircuit.depth.listMaxDepth,
        AC0ModPCircuit.depth.eq_3, AC0ModPCircuit.depth.eq_2]
    have := pwTranslateModP_depth_le hp n φ (updateEnv ρ x (N + j))
    dsimp only [f]; omega
  let D_ax0 := AC0ModPFregeDerivation.axDeriv hp ([] : CNF n) (h (N + j))
  let D_and0 := andLDeriv (k := N + j) (fs := hs) (Γ := []) (Δ := [h (N + j)])
    (by rw [List.length_map, List.length_range]; exact hidx_lt)
    (castDeriv (by
      dsimp only [hs]
      rw [getD_map_range (fun i => h i) (AC0ModPCircuit.const true) (N + p) (N + j) hidx_lt]) D_ax0)
  have h_and_seq : AC0ModPSequent.mk [AC0ModPCircuit.bigAnd hs] [h (N + j)] =
      AC0ModPSequent.mk [H] [h (N + j)] := by rw [← hH_eq_def]
  have hd_bigH : (AC0ModPCircuit.bigAnd hs).depth ≤ d := hH_eq_def ▸ hd_H
  let D_ax : AC0ModPFregeDerivation p hp ([] : CNF n) d (AC0ModPSequent.mk [H] [h (N + j)]) :=
    (castDeriv h_and_seq D_and0).weakenDepth (Nat.max_le.mpr ⟨hh_d,
      seq_depth_le_of_all (list_depth_single hd_bigH) (list_depth_single hh_d)⟩)
  let D_neg0 := negLDeriv
    ((AC0ModPFregeDerivation.constTrueRDeriv hp ([] : CNF n)).weakenDepth (Nat.zero_le d))
  have hd_nt : (AC0ModPCircuit.neg (AC0ModPCircuit.const (p := p) (n := n) true)).depth ≤ d := by
    rw [AC0ModPCircuit.depth.eq_3, AC0ModPCircuit.depth.eq_2]; exact Nat.zero_le d
  let D_neg := pwStructWrap (d₂ := d)
    (S₂ := AC0ModPSequent.mk [AC0ModPCircuit.neg (AC0ModPCircuit.const true), H] [f (N + j)]) hp D_neg0
    (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_self)
    (fun z hz => by cases hz)
    (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d,
      seq_depth_le_of_all (list_depth_single hd_nt) (fun z hz => by cases hz)⟩,
      seq_depth_le_of_all (list_depth_pair hd_nt hd_H) (list_depth_single (hd_f_all (N + j)))⟩)
  let D_axf := AC0ModPFregeDerivation.axDeriv hp ([] : CNF n) (f (N + j))
  let D_self := pwStructWrap (d₂ := d)
    (S₂ := AC0ModPSequent.mk [f (N + j), H] [f (N + j)]) hp D_axf
    (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_self)
    (fun z hz => hz)
    (Nat.max_le.mpr ⟨hd_f_all (N + j), seq_depth_le_of_all
      (list_depth_pair (hd_f_all (N + j)) hd_H) (list_depth_single (hd_f_all (N + j)))⟩)
  have h_or := pwOrLPair hp D_neg.1 D_self.1
  have hd_or : (AC0ModPSequent.mk [h (N + j), H] [f (N + j)]).depth ≤ d :=
    seq_depth_le_of_all (list_depth_pair hh_d hd_H) (list_depth_single (hd_f_all (N + j)))
  let h_or' := (castDeriv (by rw [← hh_eq]) h_or.1).weakenDepth (Nat.max_le.mpr ⟨Nat.le_refl d, hd_or⟩)
  have h_ax_w := pwStructWrap (d₂ := d)
    (S₂ := AC0ModPSequent.mk [H] [h (N + j), f (N + j)]) hp D_ax (fun z hz => hz)
    (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_self)
    (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_all
      (list_depth_single hd_H) (list_depth_pair hh_d (hd_f_all (N + j)))⟩)
  have h_cut := pwCutWrap hp h_ax_w.1 h_or' (seq_depth_le_of_all
    (list_depth_single hd_H) (list_depth_single (hd_f_all (N + j))))
  refine ⟨castDeriv (by rw [hy_eq]) h_cut.1, ?_⟩
  rw [castDeriv_symbolSize]
  have hS_pos : 1 ≤ S := by
    have hH1 : 1 ≤ H.size := by rw [hH_eq_def]; change 1 ≤ 1 + AC0ModPCircuit.size.listSumSize hs; omega
    omega
  have hsz_f : (f (N + j)).size ≤ S := hf_S (N + j) hidx_lt
  have hsz_h : (h (N + j)).size ≤ S + 4 := by
    rw [hh_eq]; change 1 + ((1 + 1) + ((f (N + j)).size + 0)) ≤ S + 4; omega
  have hsz_ax : D_ax.symbolSize ≤ H.size + 3 * (h (N + j)).size + 3 := by
    have h_eq : D_ax.symbolSize = D_ax0.symbolSize + (H.size + (h (N + j)).size + 1) := by
      dsimp only [D_ax, D_and0]
      rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, castDeriv_symbolSize, andLDeriv_symbolSize,
          castDeriv_symbolSize]
      rw [← hH_eq_def]; rfl
    have hax0 : D_ax0.symbolSize = 2 * (h (N + j)).size + 2 :=
      AC0ModPFregeDerivation.axDeriv_symbolSize hp ([] : CNF n) (h (N + j))
    omega
  have hsz_neg : D_neg.1.symbolSize ≤ S + H.size + 10 := by
    have h_eq : D_neg.1.symbolSize = D_neg0.symbolSize +
        (AC0ModPSequent.mk [AC0ModPCircuit.neg (AC0ModPCircuit.const true), H] [f (N + j)]).size := D_neg.2
    have hn0 : D_neg0.symbolSize = 6 := by
      dsimp only [D_neg0]
      rw [negLDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, constTrueRDeriv_symbolSize]
      simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, AC0ModPCircuit.size.eq_3,
        AC0ModPCircuit.size.eq_2]
    have hs0 : (AC0ModPSequent.mk [AC0ModPCircuit.neg (AC0ModPCircuit.const true), H] [f (N + j)]).size =
        2 + H.size + (f (N + j)).size + 1 := by
      simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, AC0ModPCircuit.size.eq_3,
        AC0ModPCircuit.size.eq_2]; omega
    omega
  have hsz_self : D_self.1.symbolSize ≤ 4 * S + H.size + 4 := by
    have h_eq : D_self.1.symbolSize = D_axf.symbolSize +
        (AC0ModPSequent.mk [f (N + j), H] [f (N + j)]).size := D_self.2
    have haxf : D_axf.symbolSize = 2 * (f (N + j)).size + 2 := AC0ModPFregeDerivation.axDeriv_symbolSize ..
    have hs0 : (AC0ModPSequent.mk [f (N + j), H] [f (N + j)]).size =
        (f (N + j)).size + H.size + (f (N + j)).size + 1 := by
      simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw]; omega
    omega
  have h_or_le : h_or'.symbolSize ≤ 12 * S + 4 * H.size + 40 := by
    dsimp only [h_or']
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, castDeriv_symbolSize]
    have h1 := h_or.2
    have hneg_val : D_neg.val.symbolSize ≤ S + H.size + 10 := hsz_neg
    have hself_val : D_self.val.symbolSize ≤ 4 * S + H.size + 4 := hsz_self
    have hs0 : (AC0ModPSequent.mk [AC0ModPCircuit.bigOr
        [AC0ModPCircuit.neg (AC0ModPCircuit.const true), f (N + j)], H] [f (N + j)]).size =
        (AC0ModPCircuit.bigOr [AC0ModPCircuit.neg (AC0ModPCircuit.const true), f (N + j)]).size +
          H.size + (f (N + j)).size + 1 := by
      simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw]; omega
    have hbs : (AC0ModPCircuit.bigOr
        [AC0ModPCircuit.neg (AC0ModPCircuit.const true), f (N + j)]).size ≤ S + 4 := by
      change 1 + ((1 + 1) + ((f (N + j)).size + 0)) ≤ _; omega
    omega
  have h_axw_le : h_ax_w.1.symbolSize ≤ D_ax.symbolSize + H.size + (h (N + j)).size + (f (N + j)).size + 2 := by
    have h1 := h_ax_w.2
    have hs0 : (AC0ModPSequent.mk [H] [h (N + j), f (N + j)]).size =
        H.size + (h (N + j)).size + (f (N + j)).size + 1 := by
      simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw]; omega
    omega
  have h_cut_le := h_cut.2
  have h_cs : (AC0ModPSequent.mk [H] [f (N + j)]).size = H.size + (f (N + j)).size + 1 := by
    simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw]; omega
  omega

private def modPPeriod_iffDeriv {p : Nat} (hp : 0 < p) {n d N S : Nat}
    (hS_pos : 1 ≤ S) (hS3 : 3 ≤ S) (hS9 : 9 ≤ S * S)
    (H : AC0ModPFormula p n) (fs tail : List (AC0ModPFormula p n))
    (hd_H : H.depth ≤ d) (hH_S : H.size ≤ 8 * S)
    (hd_fs : (AC0ModPCircuit.modPGate ⟨0, hp⟩ fs).depth ≤ d)
    (hd_all : (AC0ModPCircuit.modPGate ⟨0, hp⟩ (fs ++ tail)).depth ≤ d)
    (hd_tail : (AC0ModPCircuit.modPGate ⟨0, hp⟩ tail).depth ≤ d)
    (hd_tail_len : (AC0ModPCircuit.modPGate ⟨tail.length % p, Nat.mod_lt _ hp⟩ tail).depth ≤ d)
    (hf_sum_fs : AC0ModPCircuit.size.listSumSize fs ≤ S)
    (hf_sum_tail : AC0ModPCircuit.size.listSumSize tail ≤ S)
    (h_len_fs : fs.length = N) (hlen_tail : tail.length = p)
    (hp_S : p ≤ S) (hp3_N_S : 320 * p * p * p * (N + 1) ≤ S)
    (h_iff_d : (AC0ModPSequent.mk [H]
      [AC0ModPFormula.iff (AC0ModPCircuit.modPGate ⟨0, hp⟩ (fs ++ tail))
        (AC0ModPCircuit.modPGate ⟨0, hp⟩ fs)]).depth ≤ d)
    (tailTrueDeriv : ∀ y ∈ tail,
      { D : AC0ModPFregeDerivation p hp ([] : CNF n) d { lhs := [H], rhs := [y] } //
        D.symbolSize ≤ 250 * S }) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) d
        (AC0ModPSequent.mk [H]
          [AC0ModPFormula.iff (AC0ModPCircuit.modPGate ⟨0, hp⟩ (fs ++ tail))
            (AC0ModPCircuit.modPGate ⟨0, hp⟩ fs)]) //
      D.symbolSize ≤ 5000 * (S * S) } := by
  let r0 : Fin p := ⟨0, hp⟩
  have h_mod_eq : AC0ModPCircuit.modPGate (p := p) (n := n) ⟨0, hp⟩ tail =
      AC0ModPCircuit.modPGate ⟨tail.length % p, Nat.mod_lt _ hp⟩ tail := by
    congr 1; ext; simp [hlen_tail]
  have h_cancel_raw := modPCancelZeroTailDeriv hp ([] : CNF n) r0 fs tail
  have hd_lr : 1 + max (AC0ModPCircuit.depth.listMaxDepth fs) (AC0ModPCircuit.depth.listMaxDepth tail) ≤ d := by
    rw [AC0ModPCircuit.depth.eq_6] at hd_fs hd_tail; omega
  let D_cancel := pwStructWrap (d₂ := d)
    (S₂ := AC0ModPSequent.mk [AC0ModPCircuit.modPGate r0 (fs ++ tail), AC0ModPCircuit.modPGate ⟨0, hp⟩ tail]
      [AC0ModPCircuit.modPGate r0 fs]) hp h_cancel_raw.1
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · rw [List.mem_singleton.mp hz]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun z hz => hz)
    (Nat.max_le.mpr ⟨hd_lr, seq_depth_le_of_all (list_depth_pair hd_all hd_tail) (list_depth_single hd_fs)⟩)
  let M_branch := 250 * S
  have h_all_true_tail := modPAllTrueDeriv hp ([] : CNF n) d [H]
    (list_depth_single hd_H) M_branch tail
    (by rw [AC0ModPCircuit.depth.eq_6] at hd_tail; exact hd_tail)
    tailTrueDeriv
  let mkBranch (A B : AC0ModPFormula p n) (hA : A.depth ≤ d) (hB : B.depth ≤ d)
      (D_step : AC0ModPFregeDerivation p hp ([] : CNF n) d
        (AC0ModPSequent.mk [AC0ModPCircuit.modPGate ⟨tail.length % p, Nat.mod_lt _ hp⟩ tail, A, H] [B])) :
      { D : AC0ModPFregeDerivation p hp ([] : CNF n) d (AC0ModPSequent.mk [A, H] [B]) //
        D.symbolSize ≤ h_all_true_tail.1.symbolSize + D_step.symbolSize +
          (AC0ModPSequent.mk [A, H] [AC0ModPCircuit.modPGate ⟨tail.length % p, Nat.mod_lt _ hp⟩ tail, B]).size +
          (AC0ModPSequent.mk [A, H] [B]).size } :=
    have h_all := pwStructWrap (d₂ := d)
      (S₂ := AC0ModPSequent.mk [A, H] [AC0ModPCircuit.modPGate ⟨tail.length % p, Nat.mod_lt _ hp⟩ tail, B])
      hp h_all_true_tail.1
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_self)
      (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_all
        (list_depth_pair hA hd_H) (list_depth_pair hd_tail_len hB)⟩)
    have h_cut := pwCutWrap hp h_all.1 D_step (seq_depth_le_of_all (list_depth_pair hA hd_H) (list_depth_single hB))
    ⟨h_cut.1, by have hc := h_cut.2; have ha := h_all.2; omega⟩
  have h_cancel_w := pwStructWrap (d₂ := d)
    (S₂ := AC0ModPSequent.mk [AC0ModPCircuit.modPGate ⟨tail.length % p, Nat.mod_lt _ hp⟩ tail,
        AC0ModPCircuit.modPGate r0 (fs ++ tail), H] [AC0ModPCircuit.modPGate r0 fs]) hp D_cancel.1
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.mp hz, h_mod_eq]; exact List.mem_cons_self)
    (fun z hz => hz)
    (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_all
      (list_depth_triple hd_tail_len hd_all hd_H) (list_depth_single hd_fs)⟩)
  have h_fwd := mkBranch (AC0ModPCircuit.modPGate r0 (fs ++ tail)) (AC0ModPCircuit.modPGate r0 fs)
    hd_all hd_fs h_cancel_w.1
  have h_merge_raw := modPAppendMergeDeriv hp ([] : CNF n) r0 r0 fs tail
  have hr0_sum : r0 + r0 = r0 := by ext; simp [r0, Fin.val_add]
  have h_merge_d := pwStructWrap (d₂ := d)
    (S₂ := AC0ModPSequent.mk [AC0ModPCircuit.modPGate ⟨tail.length % p, Nat.mod_lt _ hp⟩ tail,
        AC0ModPCircuit.modPGate r0 fs, H] [AC0ModPCircuit.modPGate r0 (fs ++ tail)]) hp h_merge_raw.1
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.mp hz, h_mod_eq]; exact List.mem_cons_self)
    (fun z hz => by rw [List.mem_singleton.mp hz, hr0_sum]; exact List.mem_singleton.mpr rfl)
    (Nat.max_le.mpr ⟨hd_lr, seq_depth_le_of_all
      (list_depth_triple hd_tail_len hd_fs hd_H) (list_depth_single hd_all)⟩)
  have h_bwd := mkBranch (AC0ModPCircuit.modPGate r0 fs) (AC0ModPCircuit.modPGate r0 (fs ++ tail))
    hd_fs hd_all h_merge_d.1
  have h_iff := iffIntroDeriv hp ([] : CNF n) d
    (AC0ModPCircuit.modPGate r0 (fs ++ tail)) (AC0ModPCircuit.modPGate r0 fs) [H] []
    h_fwd.1 h_bwd.1
  refine ⟨h_iff.1.weakenDepth (Nat.max_le.mpr ⟨Nat.le_refl d, h_iff_d⟩), ?_⟩
  rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
  have h_sum_all : AC0ModPCircuit.size.listSumSize (fs ++ tail) ≤ 2 * S := by
    rw [listSumSize_append]; omega
  have hp2_N_S : 160 * p * p * (N + 1) ≤ S := by
    have hle : 160 * p * p * (N + 1) ≤ 320 * p * p * p * (N + 1) := by
      have h1 : (160 * (p * p)) * 1 * (N + 1) ≤ (320 * (p * p)) * p * (N + 1) :=
        Nat.mul_le_mul_right (N + 1) (Nat.mul_le_mul (Nat.mul_le_mul_right (p * p) (by decide : 160 ≤ 320)) hp)
      rwa [show (160 * (p * p)) * 1 * (N + 1) = 160 * p * p * (N + 1) by ring,
           show (320 * (p * p)) * p * (N + 1) = 320 * p * p * p * (N + 1) by ring] at h1
    exact Nat.le_trans hle hp3_N_S
  let S2 := S * S
  have hS_S2 : S ≤ S2 := Nat.le_mul_of_pos_right S hS_pos
  have h_all_t_le : h_all_true_tail.1.symbolSize ≤ 950 * S2 := by
    have h2 : AC0ModPCircuit.size.listSumSize [H] = H.size := by simp [AC0ModPCircuit.size.listSumSize]
    have h1 : h_all_true_tail.1.symbolSize ≤
        (p + 1) * (M_branch + 12 * (AC0ModPCircuit.size.listSumSize tail + H.size + 12)) := by
      calc h_all_true_tail.1.symbolSize ≤ _ := h_all_true_tail.2
        _ = _ := by rw [hlen_tail, h2]
    have hm := mul_le_c_sq (by omega : p + 1 ≤ 2 * S)
      (by dsimp only [M_branch]; omega : M_branch + 12 * (AC0ModPCircuit.size.listSumSize tail + H.size + 12) ≤ 450 * S)
      (by decide : 2 * 450 ≤ 950)
    rw [Nat.mul_assoc 950 S S] at hm; exact Nat.le_trans h1 hm
  have h_canc_le : h_cancel_raw.1.symbolSize ≤ 6 * S2 := by
    have h1 : h_cancel_raw.1.symbolSize ≤ 320 * p * p * p * (N + 1) *
        (AC0ModPCircuit.size.listSumSize fs + AC0ModPCircuit.size.listSumSize tail + 12) := by
      calc h_cancel_raw.1.symbolSize ≤ _ := h_cancel_raw.2
        _ = _ := by rw [h_len_fs]
    have hm := mul_le_c_sq (by omega : 320 * p * p * p * (N + 1) ≤ 1 * S)
      (by omega : AC0ModPCircuit.size.listSumSize fs + AC0ModPCircuit.size.listSumSize tail + 12 ≤ 6 * S)
      (by decide : 1 * 6 ≤ 6)
    rw [Nat.mul_assoc 6 S S] at hm; exact Nat.le_trans h1 hm
  have h_merg_le : h_merge_raw.1.symbolSize ≤ 12 * S2 := by
    have h1 : h_merge_raw.1.symbolSize ≤ 160 * p * p * (N + 1) *
        (AC0ModPCircuit.size.listSumSize fs + AC0ModPCircuit.size.listSumSize tail + 8) +
        (2 * (AC0ModPCircuit.size.listSumSize fs + AC0ModPCircuit.size.listSumSize tail) + 16) := by
      calc h_merge_raw.1.symbolSize ≤ _ := h_merge_raw.2
        _ = _ := by rw [h_len_fs]
    have hm := mul_le_c_sq (by omega : 160 * p * p * (N + 1) ≤ 1 * S)
      (by omega : AC0ModPCircuit.size.listSumSize fs + AC0ModPCircuit.size.listSumSize tail + 8 ≤ 5 * S)
      (by decide : 1 * 5 ≤ 5)
    rw [Nat.mul_assoc 5 S S] at hm; omega
  have h_g_tail : (AC0ModPCircuit.modPGate ⟨tail.length % p, Nat.mod_lt _ hp⟩ tail).size ≤ S + 1 := by
    change 1 + AC0ModPCircuit.size.listSumSize tail ≤ S + 1; omega
  have h_g0_tail : (AC0ModPCircuit.modPGate (⟨0, hp⟩ : Fin p) tail).size ≤ S + 1 := by
    change 1 + AC0ModPCircuit.size.listSumSize tail ≤ S + 1; omega
  have h_g_all : (AC0ModPCircuit.modPGate r0 (fs ++ tail)).size ≤ 2 * S + 1 := by
    change 1 + AC0ModPCircuit.size.listSumSize (fs ++ tail) ≤ 2 * S + 1; omega
  have h_g_fs : (AC0ModPCircuit.modPGate r0 fs).size ≤ S + 1 := by
    change 1 + AC0ModPCircuit.size.listSumSize fs ≤ S + 1; omega
  have h_fwd_le : h_fwd.1.symbolSize ≤ 1100 * S2 := by
    have hc1 := D_cancel.2; have hcw := h_cancel_w.2; have hf1 := h_fwd.2
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hc1 hcw hf1; omega
  have h_bwd_le : h_bwd.1.symbolSize ≤ 1100 * S2 := by
    have hmd := h_merge_d.2; have hb1 := h_bwd.2
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hmd hb1; omega
  have hi2 := h_iff.2
  have his : (AC0ModPFormula.iff (AC0ModPCircuit.modPGate r0 (fs ++ tail))
      (AC0ModPCircuit.modPGate r0 fs)).size ≤ 6 * S + 9 := by
    rw [iff_size]; omega
  have h_seq_le : (AC0ModPSequent.mk [H]
      [AC0ModPFormula.iff (AC0ModPCircuit.modPGate r0 (fs ++ tail))
        (AC0ModPCircuit.modPGate r0 fs)]).size ≤ 14 * S + 10 := by
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]; omega
  omega

/-- Compile `V0ModPProof.modPZeroPeriod`: when `φ` holds on `[t, t + p)`, adding `p`
periodic instances cancels modulo `p`, preserving `MOD_p == 0`. -/
def compileModPZeroPeriod {p : Nat} (hp : 0 < p) {n B E_env d : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm p) (ht : t.maxVar < x)
    (hd : φ.qdepth + 3 ≤ d) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) d
        (pwModPSequent hp n ρ
          [SigmaB0ModPForm.bAll x (t.add (numConst p))
            ((SigmaB0ModPForm.le t (NumTerm.var x)).imp φ)]
          [(SigmaB0ModPForm.modP_zero x (t.add (numConst p)) φ).iff
            (SigmaB0ModPForm.modP_zero x t φ)]) //
      D.symbolSize ≤ (p + B) ^ (E_env * (5 * ((t.polyExp + 1) * (φ.sizeExp + 2) + 8) + 24)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let N := NumTerm.evalLen ρ (singleLen n) t
  let f : Nat → AC0ModPFormula p n := fun i => pwTranslateModP hp n (updateEnv ρ x i) φ
  let fs : List (AC0ModPFormula p n) := (List.range N).map f
  let tail : List (AC0ModPFormula p n) := (List.range p).map fun j => f (N + j)
  let h : Nat → AC0ModPFormula p n :=
    fun i => pwTranslateModP hp n (updateEnv ρ x i) ((SigmaB0ModPForm.le t (NumTerm.var x)).imp φ)
  let hs : List (AC0ModPFormula p n) := (List.range (N + p)).map h
  let H : AC0ModPFormula p n := AC0ModPCircuit.bigAnd hs
  let r0 : Fin p := ⟨0, hp⟩
  have ht_ev : NumTerm.evalLen ρ (singleLen n) (t.add (numConst p)) = N + p := by
    rw [NumTerm.evalLen.eq_5, numConst_evalLen]
  have hf_add : (List.range (N + p)).map f = fs ++ tail := by
    rw [list_range_add_pw N, List.map_append, List.map_map]; rfl
  have hN_le : N ≤ B ^ (E_env * t.polyExp) := numTerm_evalLen_le_pow hB hE ρ hρ t
  have hp_K : p ≤ K := Nat.le_add_right p B
  let e_f := (t.polyExp + 1) * φ.sizeExp
  let S_f := K ^ (E_env * e_f)
  let e_base := (t.polyExp + 1) * (φ.sizeExp + 2) + 8
  have he_base_pos : 1 ≤ e_base := by dsimp only [e_base]; exact Nat.add_pos_right _ (by decide)
  let S := K ^ (E_env * e_base)
  have hS_pos : 1 ≤ S := Nat.pow_pos (by omega)
  have hS3 : 3 ≤ S := Nat.le_trans hK3 (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos hE he_base_pos)) K)
  have hS9 : 9 ≤ S * S := Nat.mul_le_mul hS3 hS3
  have hSf_pos : 1 ≤ S_f := Nat.pow_pos (by omega)
  have hN_K : N ≤ K ^ (E_env * t.polyExp) :=
    Nat.le_trans hN_le (Nat.pow_le_pow_left (Nat.le_add_left B p) _)
  have hp_Ke : p ≤ K ^ E_env := Nat.le_trans hp_K (Nat.le_self_pow (Nat.ne_of_gt hE) K)
  have hp_S : p ≤ S :=
    Nat.le_trans hp_K (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos hE he_base_pos)) K)
  have hNp_K : N + p ≤ 2 * K ^ (E_env * (t.polyExp + 1)) := by
    have h1 : N ≤ K ^ (E_env * (t.polyExp + 1)) :=
      Nat.le_trans hN_K (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (Nat.le_succ _)))
    have h2 : p ≤ K ^ (E_env * (t.polyExp + 1)) :=
      Nat.le_trans hp_K (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos hE (Nat.succ_pos _))) K)
    omega
  have hNp_S : N + p ≤ S :=
    Nat.le_trans hNp_K (Nat.le_trans (const_mul_pow_le hK3 hE (by decide : 2 ≤ 3 ^ 1)
      (Nat.le_refl (K ^ (E_env * (t.polyExp + 1)))))
      (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by
        dsimp only [e_base]
        have hmul := Nat.le_mul_of_pos_right (t.polyExp + 1) (by omega : 0 < φ.sizeExp + 2)
        omega))))
  have hf_Sf : ∀ i, i < N + p → (f i).size ≤ S_f := by
    intro i hi
    have ht_pos := numTerm_polyExp_pos t
    have hK_pow : K ^ (E_env * t.polyExp) + K ^ E_env ≤ K ^ (E_env * (t.polyExp + 1)) := by
      have hpow : K ^ (E_env * t.polyExp) * K ^ E_env = K ^ (E_env * (t.polyExp + 1)) := by
        rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
      have ha : 3 ≤ K ^ (E_env * t.polyExp) :=
        Nat.le_trans hK3 (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos hE ht_pos)) K)
      have hb : 3 ≤ K ^ E_env :=
        Nat.le_trans hK3 (Nat.le_self_pow (Nat.ne_of_gt hE) K)
      exact hpow ▸ add_le_mul_of_three_le ha hb
    have hi_le : i ≤ K ^ (E_env * (t.polyExp + 1)) := by omega
    have hρ_K : ∀ y, ρ y ≤ K ^ E_env :=
      fun y => Nat.le_trans (hρ y) (Nat.pow_le_pow_left (Nat.le_add_left B p) _)
    have hup := updateEnv_pow_le (by omega : 1 ≤ K) (by omega : 1 ≤ t.polyExp + 1) ρ hρ_K x hi_le
    dsimp only [S_f]
    rw [← Nat.mul_assoc]
    exact pwTranslateModP_size_le_pow_env hp (by omega : n + 2 ≤ K)
      (Nat.mul_pos hE (by omega : 1 ≤ t.polyExp + 1)) (updateEnv ρ x i) hup φ
  have hSf_S : S_f ≤ S :=
    nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by
      dsimp only [e_f, e_base]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)) (Nat.le_add_right _ 8)))
  have hf_S : ∀ i, i < N + p → (f i).size ≤ S := fun i hi => Nat.le_trans (hf_Sf i hi) hSf_S
  have hNp_Sf_S : (N + p) * S_f ≤ S := by
    have h1 : (N + p) * S_f ≤ (2 * K ^ (E_env * (t.polyExp + 1))) * K ^ (E_env * e_f) :=
      Nat.mul_le_mul_right S_f hNp_K
    have h2 : 2 * K ^ (E_env * (t.polyExp + 1)) * K ^ (E_env * e_f) =
        2 * K ^ (E_env * ((t.polyExp + 1) + e_f)) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_add]
    have h3 : 2 * K ^ (E_env * ((t.polyExp + 1) + e_f)) ≤ S :=
      Nat.le_trans (const_mul_pow_le hK3 hE (by decide : 2 ≤ 3 ^ 1)
        (Nat.le_refl (K ^ (E_env * ((t.polyExp + 1) + e_f)))))
        (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by
          dsimp only [e_f, e_base]; rw [Nat.mul_add]
          have h12 : t.polyExp + 1 ≤ (t.polyExp + 1) * 2 := Nat.le_mul_of_pos_right _ (by decide)
          omega)))
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) h3)
  have hf_sum_fs : AC0ModPCircuit.size.listSumSize fs ≤ S := by
    have hl := AC0ModPCircuit.listSumSize_le S_f fs (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      exact hf_Sf i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.le_add_right _ _)))
    have hlen : fs.length = N := by dsimp only [fs]; rw [List.length_map, List.length_range]
    rw [hlen] at hl
    exact Nat.le_trans hl (Nat.le_trans (Nat.mul_le_mul_right S_f (Nat.le_add_right N p)) hNp_Sf_S)
  have hf_sum_tail : AC0ModPCircuit.size.listSumSize tail ≤ S := by
    have hl := AC0ModPCircuit.listSumSize_le S_f tail (fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      exact hf_Sf (N + j) (Nat.add_lt_add_left (List.mem_range.mp hj) N))
    have hlen : tail.length = p := by dsimp only [tail]; rw [List.length_map, List.length_range]
    rw [hlen] at hl
    exact Nat.le_trans hl (Nat.le_trans (Nat.mul_le_mul_right S_f (Nat.le_add_left p N)) hNp_Sf_S)
  have hH_S : H.size ≤ 8 * S := by
    have h_mem : ∀ z ∈ hs, z.size ≤ 2 * S_f + 4 := by
      intro z hz; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      dsimp only [h, SigmaB0ModPForm.imp]
      rw [pwTranslateModP.eq_8, pwTranslateModP.eq_6, pwTranslateModP.eq_2]
      have hf_i := hf_Sf i (List.mem_range.mp hi)
      change 1 + ((1 + 1) + ((f i).size + 0)) ≤ 2 * S_f + 4; omega
    have hls := AC0ModPCircuit.listSumSize_le (2 * S_f + 4) hs h_mem
    have hlen : hs.length = N + p := by dsimp only [hs]; rw [List.length_map, List.length_range]
    rw [hlen] at hls
    have hH_eq : H.size = 1 + AC0ModPCircuit.size.listSumSize hs := rfl
    have h24 : 2 * S_f + 4 ≤ 6 * S_f := by omega
    have hmul := Nat.mul_le_mul_left (N + p) h24
    rw [show (N + p) * (6 * S_f) = 6 * ((N + p) * S_f) by ring] at hmul
    omega
  have hd_H : H.depth ≤ d := by
    have h_mem : ∀ z ∈ hs, z.depth ≤ φ.qdepth + 2 := by
      intro z hz; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      dsimp only [h, SigmaB0ModPForm.imp]
      rw [pwTranslateModP.eq_8, pwTranslateModP.eq_6, pwTranslateModP.eq_2]
      simp only [AC0ModPCircuit.depth.eq_4, AC0ModPCircuit.depth.listMaxDepth,
          AC0ModPCircuit.depth.eq_3, AC0ModPCircuit.depth.eq_2]
      have hd_f := pwTranslateModP_depth_le hp n φ (updateEnv ρ x i)
      omega
    have hmd := AC0ModPCircuit.listMaxDepth_le (φ.qdepth + 2) hs h_mem
    change 1 + AC0ModPCircuit.depth.listMaxDepth hs ≤ d; omega
  have hd_f_all : ∀ i, (f i).depth ≤ d := fun i =>
    Nat.le_trans (pwTranslateModP_depth_le hp n φ _) (by omega)
  let tailTrueDeriv :=
    modPPeriod_tailTrueDeriv hp x t φ ht ρ rfl hd H rfl hd_H hH_S hf_S hd_f_all
  have hd_fs : (AC0ModPCircuit.modPGate r0 fs).depth ≤ d :=
    modPGate_depth_le_of_all r0 fs (fun u hu => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact pwTranslateModP_depth_le hp n φ _) (by omega)
  have hd_all : (AC0ModPCircuit.modPGate r0 (fs ++ tail)).depth ≤ d :=
    modPGate_depth_le_of_all r0 (fs ++ tail) (fun u hu => by
      rw [← hf_add] at hu; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact pwTranslateModP_depth_le hp n φ _) (by omega)
  have hd_tail_list : ∀ u ∈ tail, u.depth ≤ φ.qdepth := fun u hu => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact pwTranslateModP_depth_le hp n φ _
  have hd_tail : (AC0ModPCircuit.modPGate r0 tail).depth ≤ d :=
    modPGate_depth_le_of_all r0 tail hd_tail_list (by omega)
  have hd_tail_len : (AC0ModPCircuit.modPGate ⟨tail.length % p, Nat.mod_lt _ hp⟩ tail).depth ≤ d :=
    modPGate_depth_le_of_all _ tail hd_tail_list (by omega)
  have hlen_tail : tail.length = p := by dsimp only [tail]; rw [List.length_map, List.length_range]
  have h_len_fs : fs.length = N := by dsimp only [fs]; rw [List.length_map, List.length_range]
  have h_iff_d : (AC0ModPSequent.mk [H]
      [AC0ModPFormula.iff (AC0ModPCircuit.modPGate r0 (fs ++ tail))
        (AC0ModPCircuit.modPGate r0 fs)]).depth ≤ d := by
    have ha := modPGate_depth_le_of_all r0 (fs ++ tail) (fun u hu => by
      rw [← hf_add] at hu; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact pwTranslateModP_depth_le hp n φ _)
      (Nat.le_refl _)
    have hb := modPGate_depth_le_of_all r0 fs (fun u hu => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact pwTranslateModP_depth_le hp n φ _) (Nat.le_refl _)
    have hi := iff_depth_add2_le _ _ ha hb
    exact seq_depth_le_of_all (list_depth_single hd_H) (list_depth_single (by omega))
  have hp3_N_S : 320 * p * p * p * (N + 1) ≤ S := by
    have hp3 : p * p * p ≤ K ^ (E_env * 3) := by
      have h1 : p ≤ K ^ E_env := hp_Ke
      have h2 : p * p * p ≤ K ^ E_env * K ^ E_env * K ^ E_env :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
      have hpow : K ^ E_env * K ^ E_env * K ^ E_env = K ^ (E_env * 3) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      exact hpow ▸ h2
    have hN1 : N + 1 ≤ 2 * K ^ (E_env * t.polyExp) := by
      have hpos := Nat.pow_pos (a := K) (n := E_env * t.polyExp) (by omega)
      omega
    have hmul : 320 * p * p * p * (N + 1) ≤ 640 * K ^ (E_env * (t.polyExp + 3)) := by
      have hpow : K ^ (E_env * 3) * K ^ (E_env * t.polyExp) = K ^ (E_env * (t.polyExp + 3)) := by
        rw [← Nat.pow_add]; congr 1; rw [← Nat.mul_add, Nat.add_comm 3]
      calc 320 * p * p * p * (N + 1)
          ≤ 320 * K ^ (E_env * 3) * (2 * K ^ (E_env * t.polyExp)) := by
            have h0 : 320 * p * p * p = 320 * (p * p * p) := by ring
            rw [h0]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 320 hp3) hN1
        _ = 640 * (K ^ (E_env * 3) * K ^ (E_env * t.polyExp)) := by ring
        _ = 640 * K ^ (E_env * (t.polyExp + 3)) := by rw [hpow]
    have h_eb : 640 * K ^ (E_env * (t.polyExp + 3)) ≤ S :=
      Nat.le_trans (const_mul_pow_le hK3 hE (by decide : 640 ≤ 3 ^ 6)
        (Nat.le_refl (K ^ (E_env * (t.polyExp + 3)))))
        (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by
          dsimp only [e_base]
          have ht_pos := numTerm_polyExp_pos t
          have hmul2 : (t.polyExp + 1) * 2 ≤ (t.polyExp + 1) * (φ.sizeExp + 2) :=
            Nat.mul_le_mul_left _ (by omega)
          omega)))
    exact Nat.le_trans hmul h_eb
  have h_core := modPPeriod_iffDeriv hp hS_pos hS3 hS9 H fs tail hd_H hH_S hd_fs hd_all
    hd_tail hd_tail_len hf_sum_fs hf_sum_tail h_len_fs hlen_tail hp_S hp3_N_S h_iff_d tailTrueDeriv
  refine ⟨castDeriv (by
    dsimp only [pwModPSequent]
    simp only [List.map_cons, List.map_nil]
    congr 1
    · congr 1; rw [pwTranslateModP.eq_9, ht_ev]
    · congr 1
      dsimp only [SigmaB0ModPForm.iff, SigmaB0ModPForm.imp, AC0ModPFormula.iff, AC0ModPFormula.imp]
      rw [pwTranslateModP.eq_7, pwTranslateModP.eq_8, pwTranslateModP.eq_8,
          pwTranslateModP.eq_6, pwTranslateModP.eq_6, pwTranslateModP.eq_11, pwTranslateModP.eq_11,
          ht_ev, hf_add]) h_core.1, ?_⟩
  rw [castDeriv_symbolSize]
  have hS2_S5 : S * S ≤ S ^ 5 := by
    have h1 : S ^ 2 ≤ S ^ 5 := Nat.pow_le_pow_right hS_pos (by decide : 2 ≤ 5)
    rwa [Nat.pow_two] at h1
  have h_fin := const_mul_pow_self_le (base := e_base) (m := 5) (k := 24)
    hK3 hE (by decide : 5000 ≤ 3 ^ 24)
  have h_bound : h_core.1.symbolSize ≤ 5000 * S ^ 5 :=
    Nat.le_trans h_core.2 (by
      rw [show 5000 * S ^ 5 = 5000 * S ^ 5 from rfl]
      exact Nat.mul_le_mul_left 5000 hS2_S5)
  simpa [S] using Nat.le_trans h_bound h_fin

/-- Iterate `compileV0ModPProof`'s induction step from `0` up to `m ≤ t.evalLen ρ`,
producing a derivation of `Γ ⇒ φ[x := m] :: Δ`. -/
def compileIndLoop {p : Nat} (hp : 0 < p) {n B E_env d : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm p)
    (Γ Δ : List (SigmaB0ModPForm p))
    (hfresh : (∀ γ ∈ Γ, γ.maxVar < x) ∧ ∀ δ ∈ Δ, δ.maxVar < x)
    (M e₀ e_step : Nat) (hM : 1 ≤ M) (hk_le : NumTerm.evalLen ρ (singleLen n) t ≤ B ^ (E_env * t.polyExp))
    (hd₀ : seqMaxQDepth Γ (SigmaB0ModPForm.substNum x t φ :: Δ) ≤ d)
    (hd_φ : φ.qdepth ≤ d)
    (hbase : { D : AC0ModPFregeDerivation p hp ([] : CNF n) d
        (pwModPSequent hp n ρ Γ (SigmaB0ModPForm.substNum x NumTerm.zero φ :: Δ)) //
      D.symbolSize ≤ (p + B) ^ (E_env * M * e₀) })
    (hstep : ∀ (i : Nat), i < NumTerm.evalLen ρ (singleLen n) t →
      { D : AC0ModPFregeDerivation p hp ([] : CNF n) d
          (pwModPSequent hp n (updateEnv ρ x i) (φ :: Γ)
            (SigmaB0ModPForm.substNum x ((NumTerm.var x).add NumTerm.one) φ :: Δ)) //
        D.symbolSize ≤ (p + B) ^ (E_env * M * e_step) })
    (m : Nat) (hm : m ≤ NumTerm.evalLen ρ (singleLen n) t) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) d
        { lhs := Γ.map (pwTranslateModP hp n ρ),
          rhs := pwTranslateModP hp n (updateEnv ρ x m) φ :: Δ.map (pwTranslateModP hp n ρ) } //
      D.symbolSize ≤ (p + B) ^ (E_env * M * e₀) +
        m * (p + B) ^ (E_env * M * (max e_step (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 3) + 2)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let e_max := max e_step (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 3)
  have hEM_pos : 1 ≤ E_env * M := Nat.mul_pos hE hM
  induction m with
  | zero =>
      have h_eq : pwModPSequent hp n ρ Γ (SigmaB0ModPForm.substNum x NumTerm.zero φ :: Δ) =
          { lhs := Γ.map (pwTranslateModP hp n ρ),
            rhs := pwTranslateModP hp n (updateEnv ρ x 0) φ :: Δ.map (pwTranslateModP hp n ρ) } := by
        dsimp only [pwModPSequent]
        simp only [List.map_cons, pwTranslateModP_substNum, NumTerm.evalLen.eq_2]
      refine ⟨castDeriv h_eq hbase.1, ?_⟩
      rw [castDeriv_symbolSize, Nat.zero_mul, Nat.add_zero]
      exact hbase.2
  | succ m ih =>
      have hm_lt : m < NumTerm.evalLen ρ (singleLen n) t := by omega
      have D_prev := ih (Nat.le_of_lt hm_lt)
      have D_st := hstep m hm_lt
      let ρm := updateEnv ρ x m
      have hΓ_eq : Γ.map (pwTranslateModP hp n ρm) = Γ.map (pwTranslateModP hp n ρ) := by
        apply List.map_congr_left; intro γ hγ
        exact pwTranslateModP_congr_env hp n γ _ _ (fun w hw => updateEnv_other ρ m (by have := hfresh.1 γ hγ; omega))
      have hΔ_eq : Δ.map (pwTranslateModP hp n ρm) = Δ.map (pwTranslateModP hp n ρ) := by
        apply List.map_congr_left; intro δ hδ
        exact pwTranslateModP_congr_env hp n δ _ _ (fun w hw => updateEnv_other ρ m (by have := hfresh.2 δ hδ; omega))
      have hφ_succ : pwTranslateModP hp n ρm (φ.substNum x ((NumTerm.var x).add NumTerm.one)) =
          pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ := by
        rw [pwTranslateModP_substNum]
        apply pwTranslateModP_congr_env hp n φ
        intro w _
        have h_eval : NumTerm.evalLen ρm (singleLen n) ((NumTerm.var x).add NumTerm.one) = m + 1 := by
          rw [NumTerm.evalLen.eq_5, NumTerm.evalLen.eq_1, NumTerm.evalLen.eq_3]; simp [ρm]
        rw [h_eval]
        by_cases hwx : w = x
        · subst hwx; simp
        · simp [ρm, hwx]
      let D_st_cast : AC0ModPFregeDerivation p hp ([] : CNF n) d
          { lhs := pwTranslateModP hp n ρm φ :: Γ.map (pwTranslateModP hp n ρ),
            rhs := pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ :: Δ.map (pwTranslateModP hp n ρ) } :=
        castDeriv (by
          dsimp only [pwModPSequent]
          change AC0ModPSequent.mk (pwTranslateModP hp n ρm φ :: Γ.map (pwTranslateModP hp n ρm))
            (pwTranslateModP hp n ρm (φ.substNum x ((NumTerm.var x).add NumTerm.one)) ::
              Δ.map (pwTranslateModP hp n ρm)) = _
          rw [hΓ_eq, hΔ_eq, hφ_succ]) D_st.1
      have hd_seq_pw : (pwModPSequent hp n ρ Γ (SigmaB0ModPForm.substNum x t φ :: Δ)).depth ≤ d :=
        Nat.le_trans (pwModPSequent_depth_le hp n ρ Γ _) hd₀
      have hd_cut_seq : (AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
          (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ :: Δ.map (pwTranslateModP hp n ρ))).depth ≤ d :=
        seq_depth_le_of_all
          (fun z hz => Nat.le_trans (mem_depth_le_seq (S := pwModPSequent hp n ρ Γ
            (SigmaB0ModPForm.substNum x t φ :: Δ)) (Or.inl hz)) hd_seq_pw)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Nat.le_trans (pwTranslateModP_depth_le hp n φ _) hd_φ
            · exact Nat.le_trans (mem_depth_le_seq (S := pwModPSequent hp n ρ Γ
                (SigmaB0ModPForm.substNum x t φ :: Δ)) (Or.inr (List.mem_cons_of_mem _ hz))) hd_seq_pw)
      have D_prev_w := pwStructWrap (d₂ := d)
        (S₂ := AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
          (pwTranslateModP hp n ρm φ :: pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ ::
            Δ.map (pwTranslateModP hp n ρ)))
        hp D_prev.1 (fun z hz => hz)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz'))
        (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_all
          (fun z hz => Nat.le_trans (mem_depth_le_seq (S := pwModPSequent hp n ρ Γ
            (SigmaB0ModPForm.substNum x t φ :: Δ)) (Or.inl hz)) hd_seq_pw)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · exact Nat.le_trans (pwTranslateModP_depth_le hp n φ ρm) hd_φ
            · rcases List.mem_cons.mp hz1 with rfl | hz2
              · exact Nat.le_trans (pwTranslateModP_depth_le hp n φ _) hd_φ
              · exact Nat.le_trans (mem_depth_le_seq (S := pwModPSequent hp n ρ Γ
                  (SigmaB0ModPForm.substNum x t φ :: Δ)) (Or.inr (List.mem_cons_of_mem _ hz2))) hd_seq_pw)⟩)
      have h_cut := pwCutWrap hp D_prev_w.1 D_st_cast hd_cut_seq
      refine ⟨h_cut.1, ?_⟩
      have hφ_m_sz : (pwTranslateModP hp n ρm φ).size ≤ K ^ (E_env * M * (φ.sizeExp * t.polyExp)) := by
        have hup := updateEnv_pow_le (by omega) (numTerm_polyExp_pos t) ρ hρ x
          (Nat.le_trans (Nat.le_of_lt hm_lt) hk_le)
        have h1 := pwTranslateModP_size_le_pow_env hp hB (Nat.mul_pos hE (numTerm_polyExp_pos t)) ρm hup φ
        have h2 : E_env * t.polyExp * φ.sizeExp ≤ E_env * M * (φ.sizeExp * t.polyExp) := by
          calc E_env * t.polyExp * φ.sizeExp = E_env * 1 * (φ.sizeExp * t.polyExp) := by ring
            _ ≤ E_env * M * (φ.sizeExp * t.polyExp) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left E_env hM)
        exact Nat.le_trans h1 (Nat.le_trans (nat_pow_mono (by omega) h2)
          (Nat.pow_le_pow_left (Nat.le_add_left B p) _))
      have hφ_s_sz : (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ).size ≤
          K ^ (E_env * M * (φ.sizeExp * t.polyExp)) := by
        have hup := updateEnv_pow_le (by omega) (numTerm_polyExp_pos t) ρ hρ x (Nat.le_trans hm hk_le)
        have h1 := pwTranslateModP_size_le_pow_env hp hB (Nat.mul_pos hE (numTerm_polyExp_pos t)) _ hup φ
        have h2 : E_env * t.polyExp * φ.sizeExp ≤ E_env * M * (φ.sizeExp * t.polyExp) := by
          calc E_env * t.polyExp * φ.sizeExp = E_env * 1 * (φ.sizeExp * t.polyExp) := by ring
            _ ≤ E_env * M * (φ.sizeExp * t.polyExp) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left E_env hM)
        exact Nat.le_trans h1 (Nat.le_trans (nat_pow_mono (by omega) h2)
          (Nat.pow_le_pow_left (Nat.le_add_left B p) _))
      have h_gd_sz : (pwModPSequent hp n ρ Γ Δ).size ≤ K ^ (E_env * M * seqSizeBound Γ Δ) :=
        Nat.le_trans (pwModPSequent_size_le_pow hp hB hE ρ hρ Γ Δ)
          (nat_pow_mono (by omega) (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right E_env hM)))
      have h_cut_seq_sz : AC0ModPSequent.size (AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
          (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ :: Δ.map (pwTranslateModP hp n ρ))) ≤
          K ^ (E_env * M * (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 1)) := by
        have h1 : AC0ModPSequent.size (AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
            (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ :: Δ.map (pwTranslateModP hp n ρ))) ≤
            (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ).size + (pwModPSequent hp n ρ Γ Δ).size := by
          dsimp only [pwModPSequent, AC0ModPSequent.size]; rw [listSumSize_cons_pw]; omega
        have h_sum := add_pow_env_le hK3 hEM_pos (e₁ := φ.sizeExp * t.polyExp) (e₂ := seqSizeBound Γ Δ)
        have h_up : K ^ (E_env * M * (max (φ.sizeExp * t.polyExp) (seqSizeBound Γ Δ) + 1)) ≤
            K ^ (E_env * M * (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 1)) :=
          nat_pow_mono (by omega) (Nat.mul_le_mul_left _ (by omega))
        exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hφ_s_sz h_gd_sz) (Nat.le_trans h_sum h_up))
      have h_prev_w_sz : D_prev_w.1.symbolSize ≤ D_prev.1.symbolSize +
          3 * K ^ (E_env * M * (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 1)) := by
        have hw : D_prev_w.1.symbolSize = D_prev.1.symbolSize +
            AC0ModPSequent.size (AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
              (pwTranslateModP hp n ρm φ ::
                (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ :: Δ.map (pwTranslateModP hp n ρ)))) := D_prev_w.2
        have h_s1 : AC0ModPSequent.size (AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
            (pwTranslateModP hp n ρm φ ::
              (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ :: Δ.map (pwTranslateModP hp n ρ)))) ≤
            (pwTranslateModP hp n ρm φ).size + (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ).size +
            (pwModPSequent hp n ρ Γ Δ).size := by
          dsimp only [pwModPSequent, AC0ModPSequent.size]; rw [listSumSize_cons_pw, listSumSize_cons_pw]; omega
        have hp1 := nat_pow_mono (by omega : 1 ≤ K) (Nat.mul_le_mul_left (E_env * M)
          (by omega : φ.sizeExp * t.polyExp ≤ φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 1))
        have hp2 := nat_pow_mono (by omega : 1 ≤ K) (Nat.mul_le_mul_left (E_env * M)
          (by omega : seqSizeBound Γ Δ ≤ φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 1))
        calc D_prev_w.1.symbolSize
            = D_prev.1.symbolSize + AC0ModPSequent.size (AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
                (pwTranslateModP hp n ρm φ ::
                  (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ :: Δ.map (pwTranslateModP hp n ρ)))) := hw
          _ ≤ D_prev.1.symbolSize + ((pwTranslateModP hp n ρm φ).size +
                (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ).size + (pwModPSequent hp n ρ Γ Δ).size) :=
              Nat.add_le_add_left h_s1 _
          _ ≤ D_prev.1.symbolSize + (K ^ (E_env * M * (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 1)) +
                K ^ (E_env * M * (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 1)) +
                K ^ (E_env * M * (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 1))) :=
              Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.le_trans hφ_m_sz hp1)
                (Nat.le_trans hφ_s_sz hp1)) (Nat.le_trans h_gd_sz hp2)) _
          _ = D_prev.1.symbolSize + 3 * K ^ (E_env * M * (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 1)) := by
              ring
      have h_step_bd : D_st_cast.symbolSize ≤ K ^ (E_env * M * e_max) := by
        dsimp only [D_st_cast]
        rw [castDeriv_symbolSize]
        exact Nat.le_trans D_st.2 (nat_pow_mono (by omega)
          (Nat.mul_le_mul_left _ (by dsimp only [e_max]; omega)))
      have hp1 : K ^ (E_env * M * (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 1)) ≤ K ^ (E_env * M * e_max) :=
        nat_pow_mono (by omega) (Nat.mul_le_mul_left _ (by dsimp only [e_max]; omega))
      have h_mul : 5 * K ^ (E_env * M * e_max) ≤ K ^ (E_env * M * (e_max + 2)) :=
        const_mul_pow_le hK3 hEM_pos (by decide : 5 ≤ 3 ^ 2) (Nat.le_refl _)
      have h_step_sum : D_prev_w.1.symbolSize + D_st_cast.symbolSize +
          (AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
            (pwTranslateModP hp n (updateEnv ρ x (m + 1)) φ :: Δ.map (pwTranslateModP hp n ρ))).size ≤
          D_prev.1.symbolSize + (p + B) ^ (E_env * M * (e_max + 2)) := by
        dsimp only [K] at h_prev_w_sz h_step_bd h_cut_seq_sz hp1 h_mul
        omega
      have h_c2 := h_cut.2; have h_ih := D_prev.2
      calc h_cut.1.symbolSize
          ≤ D_prev_w.1.symbolSize + D_st_cast.symbolSize + _ := h_c2
        _ ≤ D_prev.1.symbolSize + (p + B) ^ (E_env * M * (e_max + 2)) := h_step_sum
        _ ≤ ((p + B) ^ (E_env * M * e₀) + m * (p + B) ^ (E_env * M * (e_max + 2))) +
              1 * (p + B) ^ (E_env * M * (e_max + 2)) := by
            rw [Nat.one_mul]; exact Nat.add_le_add_right h_ih _
        _ = (p + B) ^ (E_env * M * e₀) + (m + 1) * (p + B) ^ (E_env * M * (e_max + 2)) := by
            rw [Nat.add_assoc, ← Nat.add_mul]

/-- Shared multi-branch bounded quantifier compiler for both `bAllR` (`isAll = true`) and `bExL`. -/
def compileBQuant {p : Nat} (hp : 0 < p) {n B E_env d : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (isAll : Bool) (x : Nat) (b : NumTerm) (φ : SigmaB0ModPForm p)
    (Γ Δ : List (SigmaB0ModPForm p))
    (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x) ∧ ∀ δ ∈ Δ, δ.maxVar < x)
    (M_sub e_sub : Nat) (hM : 1 ≤ M_sub)
    (hd_seq : seqMaxQDepth (if isAll then Γ else SigmaB0ModPForm.bEx x b φ :: Γ)
      (if isAll then SigmaB0ModPForm.bAll x b φ :: Δ else Δ) ≤ d)
    (hsub : ∀ (i : Nat), i < NumTerm.evalLen ρ (singleLen n) b →
      { D : AC0ModPFregeDerivation p hp ([] : CNF n) d
          (pwModPSequent hp n (updateEnv ρ x i)
            (if isAll then SigmaB0ModPForm.lt (NumTerm.var x) b :: Γ
             else SigmaB0ModPForm.lt (NumTerm.var x) b :: φ :: Γ)
            (if isAll then φ :: Δ else Δ)) //
        D.symbolSize ≤ (p + B) ^ (E_env * (b.polyExp * M_sub) * e_sub) }) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) d
        (pwModPSequent hp n ρ
          (if isAll then Γ else SigmaB0ModPForm.bEx x b φ :: Γ)
          (if isAll then SigmaB0ModPForm.bAll x b φ :: Δ else Δ)) //
      D.symbolSize ≤ (p + B) ^ (E_env * (b.polyExp * M_sub) *
        (b.polyExp * (max e_sub (seqSizeBound
          (if isAll then Γ else SigmaB0ModPForm.bEx x b φ :: Γ)
          (if isAll then SigmaB0ModPForm.bAll x b φ :: Δ else Δ)) + 3) + 6)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let M_top := b.polyExp * M_sub
  have hM_top : 1 ≤ M_top := Nat.mul_pos (numTerm_polyExp_pos b) hM
  let N := NumTerm.evalLen ρ (singleLen n) b
  let fs : List (AC0ModPFormula p n) :=
    (List.range N).map fun i => pwTranslateModP hp n (updateEnv ρ x i) φ
  let Γ_t := Γ.map (pwTranslateModP hp n ρ)
  let Δ_t := Δ.map (pwTranslateModP hp n ρ)
  let Γ_q := if isAll then Γ else SigmaB0ModPForm.bEx x b φ :: Γ
  let Δ_q := if isAll then SigmaB0ModPForm.bAll x b φ :: Δ else Δ
  let e_max := max e_sub (seqSizeBound Γ_q Δ_q)
  have hlt_true_fn : ∀ i, i < N →
      pwTranslateModP hp n (updateEnv ρ x i) (SigmaB0ModPForm.lt (NumTerm.var x) b) =
        AC0ModPCircuit.const true := by
    intro i hi_lt
    rw [pwTranslateModP.eq_3]
    have hb_eq : NumTerm.evalLen (updateEnv ρ x i) (singleLen n) b = N :=
      numTerm_evalLen_congr _ _ _ b (fun w hw => updateEnv_other ρ i (by omega))
    rw [hb_eq, NumTerm.evalLen.eq_1, updateEnv_self]
    simp [hi_lt]
  have hΓ_eq_fn : ∀ i, Γ.map (pwTranslateModP hp n (updateEnv ρ x i)) = Γ_t := fun i =>
    List.map_congr_left (fun γ hγ => pwTranslateModP_congr_env hp n γ _ _
      (fun w hw => updateEnv_other ρ i (by have := hfresh.2.1 γ hγ; omega)))
  have hΔ_eq_fn : ∀ i, Δ.map (pwTranslateModP hp n (updateEnv ρ x i)) = Δ_t := fun i =>
    List.map_congr_left (fun δ hδ => pwTranslateModP_congr_env hp n δ _ _
      (fun w hw => updateEnv_other ρ i (by have := hfresh.2.2 δ hδ; omega)))
  have hN_K : fs.length ≤ K ^ (E_env * M_top * b.polyExp) := by
    have hl : fs.length = N := by dsimp only [fs]; rw [List.length_map, List.length_range]
    rw [hl]
    exact Nat.le_trans (numTerm_evalLen_le_pow hB hE ρ hρ b)
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_add_left B p) _)
        (nat_pow_mono (by omega) (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right E_env hM_top))))
  have hseq_sz : (pwModPSequent hp n ρ Γ_q Δ_q).size ≤ K ^ (E_env * M_top * e_max) := by
    have h1 := pwModPSequent_size_le_pow hp hB hE ρ hρ Γ_q Δ_q
    have h2 : E_env * seqSizeBound Γ_q Δ_q ≤ E_env * M_top * e_max := by
      calc E_env * seqSizeBound Γ_q Δ_q = E_env * 1 * seqSizeBound Γ_q Δ_q := by ring
        _ ≤ E_env * M_top * e_max :=
            Nat.mul_le_mul (Nat.mul_le_mul_left E_env hM_top) (by dsimp only [e_max]; omega)
    exact Nat.le_trans h1 (nat_pow_mono (by omega) h2)
  have hd_q : (pwModPSequent hp n ρ Γ_q Δ_q).depth ≤ d :=
    Nat.le_trans (pwModPSequent_depth_le hp n ρ Γ_q Δ_q) hd_seq
  let mkSeq : AC0ModPFormula p n → AC0ModPSequent p n :=
    fun α => cond isAll ⟨Γ_t, α :: Δ_t⟩ ⟨α :: Γ_t, Δ_t⟩
  have h_br : ∀ (ψ : AC0ModPFormula p n), ψ ∈ fs →
      { D : AC0ModPFregeDerivation p hp ([] : CNF n) d (mkSeq ψ) //
        D.symbolSize ≤ K ^ (E_env * M_top * (e_max + 2)) } := by
    intro ψ hψ
    obtain ⟨i, hi, hi_eq⟩ := findMappedNatIdx (fun i => pwTranslateModP hp n (updateEnv ρ x i) φ)
      (List.range N) ψ hψ
    have hi_lt : i < N := List.mem_range.mp hi
    let D_sub_cast : AC0ModPFregeDerivation p hp ([] : CNF n) d
        (AC0ModPSequent.mk (AC0ModPCircuit.const true :: (mkSeq ψ).lhs) (mkSeq ψ).rhs) :=
      castDeriv (by
        cases isAll <;>
          (dsimp only [pwModPSequent, mkSeq, Γ_t, Δ_t, cond]
           simp only [ite_true, ite_false, eq_self, Bool.false_eq_true]
           rw [List.map_cons, List.map_cons, hlt_true_fn i hi_lt, hΓ_eq_fn i, hΔ_eq_fn i, hi_eq]))
        (hsub i hi_lt).1
    have hd_ψ : ψ.depth ≤ d := by
      rw [← hi_eq]
      have h1 := pwTranslateModP_depth_le hp n φ (updateEnv ρ x i)
      cases isAll <;>
        (simp only [ite_true, ite_false, eq_self, Bool.false_eq_true] at hd_seq
         dsimp only [seqMaxQDepth, listMaxQDepth, SigmaB0ModPForm.qdepth] at hd_seq; omega)
    have hd_s : (mkSeq ψ).depth ≤ d := by
      cases isAll
      · refine seq_depth_le_of_all
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hd_ψ
            · exact (mem_depth_le_seq (S := pwModPSequent hp n ρ Γ_q Δ_q)
                (Or.inl (by
                  dsimp only [Γ_q]; simp only [ite_true, ite_false, eq_self, Bool.false_eq_true]
                  exact List.mem_cons_of_mem _ hz))).trans hd_q)
          (fun z hz => (mem_depth_le_seq (S := pwModPSequent hp n ρ Γ_q Δ_q) (Or.inr hz)).trans hd_q)
      · refine seq_depth_le_of_all
          (fun z hz => (mem_depth_le_seq (S := pwModPSequent hp n ρ Γ_q Δ_q) (Or.inl hz)).trans hd_q)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hd_ψ
            · exact (mem_depth_le_seq (S := pwModPSequent hp n ρ Γ_q Δ_q)
                (Or.inr (by
                  dsimp only [Δ_q]; simp only [ite_true, ite_false, eq_self, Bool.false_eq_true]
                  exact List.mem_cons_of_mem _ hz))).trans hd_q)
    have hd_ct : (AC0ModPSequent.mk (mkSeq ψ).lhs (AC0ModPCircuit.const true :: (mkSeq ψ).rhs)).depth ≤ d :=
      seq_depth_le_of_all
        (fun z hz => (mem_depth_le_seq (S := mkSeq ψ) (Or.inl hz)).trans hd_s)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · rw [AC0ModPCircuit.depth.eq_2]; exact Nat.zero_le d
          · exact (mem_depth_le_seq (S := mkSeq ψ) (Or.inr hz)).trans hd_s)
    let D_ct_raw := emitFromConstTrue hp ([] : CNF n) (mkSeq ψ).lhs
      (AC0ModPCircuit.const true :: (mkSeq ψ).rhs) List.mem_cons_self
    let D_ct := D_ct_raw.1.weakenDepth hd_ct
    have h_cut := pwCutWrap hp D_ct D_sub_cast hd_s
    refine ⟨h_cut.1, ?_⟩
    have h_seq_sz : (mkSeq ψ).size ≤ K ^ (E_env * M_top * e_max) := by
      have h1 : (mkSeq ψ).size ≤ (pwModPSequent hp n ρ Γ_q Δ_q).size := by
        have hψ_le := listSumSize_mem_le hψ
        cases isAll <;>
          (dsimp only [mkSeq, pwModPSequent, AC0ModPSequent.size, Γ_q, Δ_q, Γ_t, Δ_t, cond]
           simp only [ite_true, ite_false, eq_self, Bool.false_eq_true])
        · rw [List.map_cons, pwTranslateModP.eq_10, listSumSize_cons_pw, listSumSize_cons_pw]
          change (ψ.size + _) + _ + 1 ≤ ((1 + AC0ModPCircuit.size.listSumSize fs) + _) + _ + 1
          omega
        · rw [List.map_cons, pwTranslateModP.eq_9, listSumSize_cons_pw, listSumSize_cons_pw]
          change _ + (ψ.size + _) + 1 ≤ _ + ((1 + AC0ModPCircuit.size.listSumSize fs) + _) + 1
          omega
      exact Nat.le_trans h1 hseq_sz
    have h_ct_sz : D_ct.symbolSize ≤ (mkSeq ψ).size + 5 := by
      dsimp only [D_ct]; rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
      have hseq_ct : (AC0ModPSequent.mk (mkSeq ψ).lhs (AC0ModPCircuit.const true :: (mkSeq ψ).rhs)).size =
          (mkSeq ψ).size + 1 := by
        dsimp only [AC0ModPSequent.size]; rw [listSumSize_cons_pw, AC0ModPCircuit.size.eq_2]; omega
      exact Nat.le_trans D_ct_raw.2 (by omega)
    have h_sub_sz : D_sub_cast.symbolSize ≤ K ^ (E_env * M_top * e_max) := by
      dsimp only [D_sub_cast]; rw [castDeriv_symbolSize]
      dsimp only [K, M_top]
      exact Nat.le_trans (hsub i hi_lt).2 (nat_pow_mono (by omega)
        (Nat.mul_le_mul_left _ (by dsimp only [e_max]; omega)))
    have h_c2 : h_cut.1.symbolSize ≤ D_ct.symbolSize + D_sub_cast.symbolSize + (mkSeq ψ).size := h_cut.2
    have h_pos_k : 1 ≤ K ^ (E_env * M_top * e_max) := Nat.pow_pos (by omega)
    exact Nat.le_trans (by omega : h_cut.1.symbolSize ≤ 9 * K ^ (E_env * M_top * e_max))
      (const_mul_pow_le hK3 (Nat.mul_pos hE hM_top) (by decide : 9 ≤ 3 ^ 2) (Nat.le_refl _))
  let bigGate := cond isAll (AC0ModPCircuit.bigAnd fs) (AC0ModPCircuit.bigOr fs)
  have h_eq_s : mkSeq bigGate = pwModPSequent hp n ρ Γ_q Δ_q := by
    cases isAll <;>
      (dsimp only [mkSeq, bigGate, pwModPSequent, Γ_q, Δ_q, Γ_t, Δ_t, fs, N, cond]
       simp only [ite_true, ite_false, eq_self, Bool.false_eq_true])
    · rw [List.map_cons, pwTranslateModP.eq_10]
    · rw [List.map_cons, pwTranslateModP.eq_9]
  have h_big : { D : AC0ModPFregeDerivation p hp ([] : CNF n) d (mkSeq bigGate) //
      D.symbolSize ≤ fs.length * K ^ (E_env * M_top * (e_max + 2)) + (mkSeq bigGate).size + 1 } := by
    cases isAll with
    | true =>
        have h_and := andRDeriv hp ([] : CNF n) d fs Γ_t Δ_t (K ^ (E_env * M_top * (e_max + 2))) h_br
        have h_d : (AC0ModPSequent.mk Γ_t (AC0ModPCircuit.bigAnd fs :: Δ_t)).depth ≤ d :=
          (by dsimp only [mkSeq, bigGate, cond] at h_eq_s; exact h_eq_s) ▸ hd_q
        refine ⟨h_and.1.weakenDepth (Nat.max_le.mpr ⟨Nat.le_refl d, h_d⟩), ?_⟩
        rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]; exact h_and.2
    | false =>
        have h_or := orLDeriv hp ([] : CNF n) d fs Γ_t Δ_t (K ^ (E_env * M_top * (e_max + 2))) h_br
        have h_d : (AC0ModPSequent.mk (AC0ModPCircuit.bigOr fs :: Γ_t) Δ_t).depth ≤ d :=
          (by dsimp only [mkSeq, bigGate, cond] at h_eq_s; exact h_eq_s) ▸ hd_q
        refine ⟨h_or.1.weakenDepth (Nat.max_le.mpr ⟨Nat.le_refl d, h_d⟩), ?_⟩
        rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]; exact h_or.2
  refine ⟨castDeriv h_eq_s h_big.1, ?_⟩
  rw [castDeriv_symbolSize]
  have h_prod : fs.length * K ^ (E_env * M_top * (e_max + 2)) ≤
      K ^ (E_env * M_top * (b.polyExp + e_max + 2)) := by
    have hm := Nat.mul_le_mul_right (K ^ (E_env * M_top * (e_max + 2))) hN_K
    have hp : K ^ (E_env * M_top * b.polyExp) * K ^ (E_env * M_top * (e_max + 2)) =
        K ^ (E_env * M_top * (b.polyExp + e_max + 2)) := by
      rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_assoc]
    exact hp ▸ hm
  have h_b2 : h_big.1.symbolSize ≤ fs.length * K ^ (E_env * M_top * (e_max + 2)) +
      (pwModPSequent hp n ρ Γ_q Δ_q).size + 1 := h_eq_s ▸ h_big.2
  have h_pos1 : 1 ≤ K ^ (E_env * M_top * (b.polyExp + e_max + 2)) := Nat.pow_pos (by omega)
  have h_le2 : K ^ (E_env * M_top * e_max) ≤ K ^ (E_env * M_top * (b.polyExp + e_max + 2)) :=
    nat_pow_mono (by omega) (Nat.mul_le_mul_left _ (by omega))
  have h_fin := const_mul_pow_le hK3 (Nat.mul_pos hE hM_top) (by decide : 3 ≤ 3 ^ 1)
    (Nat.le_refl (K ^ (E_env * M_top * (b.polyExp + e_max + 2))))
  have h_exp_le : b.polyExp + e_max + 2 + 1 ≤ b.polyExp * (e_max + 3) + 6 :=
    bq_exp_le (numTerm_polyExp_pos b)
  exact Nat.le_trans (by omega : h_big.1.symbolSize ≤ 3 * K ^ (E_env * M_top * (b.polyExp + e_max + 2)))
    (Nat.le_trans h_fin (nat_pow_mono (by omega) (Nat.mul_le_mul_left (E_env * M_top) h_exp_le)))

/-- Any semantically valid sequent of arithmetic atoms (`eq`, `le`, `lt`) compiles
constructively (choice-free) to an `AC⁰[p]`-Frege derivation under `pwTranslateModP`. -/
def compileBasicArith {p : Nat} (hp : 0 < p) {n B E_env d : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (Γ Δ : List (SigmaB0ModPForm p))
    (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isArithAtom = true)
    (hvalid : ∀ (ρ L : Nat → Nat),
      (∀ γ ∈ Γ, satModPArithAtom ρ L γ = true) → ∃ δ ∈ Δ, satModPArithAtom ρ L δ = true)
    (hd : seqMaxQDepth Γ Δ ≤ d) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) d (pwModPSequent hp n ρ Γ Δ) //
      D.symbolSize ≤ (p + B) ^ (E_env * 1 * (seqSizeBound Γ Δ + 4)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  have hd_pw : (pwModPSequent hp n ρ Γ Δ).depth ≤ d := Nat.le_trans (pwModPSequent_depth_le hp n ρ Γ Δ) hd
  have hsz_pw : (pwModPSequent hp n ρ Γ Δ).size ≤ K ^ (E_env * seqSizeBound Γ Δ) :=
    pwModPSequent_size_le_pow hp hB hE ρ hρ Γ Δ
  have h_pow4 : 5 * K ^ (E_env * seqSizeBound Γ Δ) ≤ K ^ (E_env * 1 * (seqSizeBound Γ Δ + 4)) := by
    rw [Nat.mul_one]; exact const_mul_pow_le hK3 hE (by decide : 5 ≤ 3 ^ 4) (Nat.le_refl _)
  have hpos := Nat.pow_pos (a := K) (n := E_env * seqSizeBound Γ Δ) (by omega)
  match hfind_f : Γ.find? (fun γ => !satModPArithAtom ρ (singleLen n) γ) with
  | some γ =>
      have hγ := List.mem_of_find?_eq_some hfind_f
      have hγ_f : satModPArithAtom ρ (singleLen n) γ = false := by
        have hb := List.find?_some hfind_f
        cases hsat : satModPArithAtom ρ (singleLen n) γ
        · rfl
        · rw [hsat] at hb; cases hb
      have ha := hatoms γ (List.mem_append_left _ hγ)
      have hcf : pwTranslateModP hp n ρ γ = AC0ModPCircuit.const false := by
        rw [pwTranslateModP_of_isArithAtom hp n ρ γ ha, hγ_f]
      have D0 := emitFromConstFalse hp ([] : CNF n)
        (pwModPSequent hp n ρ Γ Δ).lhs (pwModPSequent hp n ρ Γ Δ).rhs
        (by rw [← hcf]; exact List.mem_map_of_mem hγ)
      refine ⟨D0.1.weakenDepth hd_pw, ?_⟩
      rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
      have h_le : D0.1.symbolSize ≤ (pwModPSequent hp n ρ Γ Δ).size + 4 := D0.2
      dsimp only [K] at hsz_pw h_pow4 hpos
      exact Nat.le_trans h_le (Nat.le_trans (by omega : (pwModPSequent hp n ρ Γ Δ).size + 4 ≤
        5 * (p + B) ^ (E_env * seqSizeBound Γ Δ)) h_pow4)
  | none =>
      have hΓ_true : ∀ γ ∈ Γ, satModPArithAtom ρ (singleLen n) γ = true := fun γ hγ => by
        have hn := List.find?_eq_none.mp hfind_f γ hγ
        cases hb : satModPArithAtom ρ (singleLen n) γ <;> simp_all
      have h_ex_δ := hvalid ρ (singleLen n) hΓ_true
      obtain ⟨δ, hδ, hδ_t⟩ := findTrueArithAtom ρ (singleLen n) Δ h_ex_δ
      have ha := hatoms δ (List.mem_append_right _ hδ)
      have hct : pwTranslateModP hp n ρ δ = AC0ModPCircuit.const true := by
        rw [pwTranslateModP_of_isArithAtom hp n ρ δ ha, hδ_t]
      have D0 := emitFromConstTrue hp ([] : CNF n)
        (pwModPSequent hp n ρ Γ Δ).lhs (pwModPSequent hp n ρ Γ Δ).rhs
        (by rw [← hct]; exact List.mem_map_of_mem hδ)
      refine ⟨D0.1.weakenDepth hd_pw, ?_⟩
      rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
      have h_le : D0.1.symbolSize ≤ (pwModPSequent hp n ρ Γ Δ).size + 4 := D0.2
      dsimp only [K] at hsz_pw h_pow4 hpos
      exact Nat.le_trans h_le (Nat.le_trans (by omega : (pwModPSequent hp n ρ Γ Δ).size + 4 ≤
        5 * (p + B) ^ (E_env * seqSizeBound Γ Δ)) h_pow4)

private def compileBasicArithRhs1 {p : Nat} (hp : 0 < p) {n B E_env d : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (a b : NumTerm) (hd : seqMaxQDepth ([] : List (SigmaB0ModPForm p)) [SigmaB0ModPForm.eq a b] ≤ d)
    (heq : ∀ ρ' L : Nat → Nat, NumTerm.evalLen ρ' L a = NumTerm.evalLen ρ' L b) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) d
        (pwModPSequent hp n ρ [] [SigmaB0ModPForm.eq a b]) //
      D.symbolSize ≤ (p + B) ^ (E_env * 1 * (seqSizeBound ([] : List (SigmaB0ModPForm p))
        [SigmaB0ModPForm.eq a b] + 4)) } :=
  compileBasicArith hp hB hE ρ hρ [] [SigmaB0ModPForm.eq a b]
    (fun φ hφ => by rw [List.nil_append, List.mem_singleton] at hφ; subst hφ; rfl)
    (fun ρ' L _ => ⟨_, List.mem_singleton.mpr rfl, by
      dsimp only [satModPArithAtom]; exact decide_eq_true (heq ρ' L)⟩) hd

private theorem mem_contr_map {α β : Type*} (f : α → β) {x : α} {xs : List α} {z : β}
    (hz : z ∈ (x :: x :: xs).map f) : z ∈ (x :: xs).map f := by
  simp only [List.mem_map, List.mem_cons] at hz ⊢
  rcases hz with ⟨w, rfl | rfl | hw, rfl⟩
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨w, Or.inr hw, rfl⟩

private theorem mem_exch_map {α β : Type*} (f : α → β) {xs ys : List α} {a b : α} {z : β}
    (hz : z ∈ (xs ++ b :: a :: ys).map f) : z ∈ (xs ++ a :: b :: ys).map f := by
  simp only [List.mem_map, List.mem_append, List.mem_cons] at hz ⊢
  rcases hz with ⟨w, hw | rfl | rfl | hw, rfl⟩
  · exact ⟨w, Or.inl hw, rfl⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨w, Or.inr (Or.inr (Or.inr hw)), rfl⟩

private def pwStep_ax {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (φ : SigmaB0ModPForm p) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound (V0ModPProof.ax φ))
        (pwModPSequent hp n ρ [φ] [φ]) //
      D.symbolSize ≤ (p + B) ^ (E_env * v0EnvMult (V0ModPProof.ax φ) * v0SizeExp (V0ModPProof.ax φ)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  have hsz_s := pwModPSequent_size_le_pow hp hB hE ρ hρ [φ] [φ]
  have hd_φ : (pwTranslateModP hp n ρ φ).depth ≤ v0DepthBound (V0ModPProof.ax φ) := by
    have := pwTranslateModP_depth_le hp n φ ρ
    rw [v0DepthBound.eq_1]; dsimp only [seqMaxQDepth, listMaxQDepth]; omega
  let D0 := AC0ModPFregeDerivation.axDeriv hp ([] : CNF n) (pwTranslateModP hp n ρ φ)
  have hseq_eq : AC0ModPSequent.mk [pwTranslateModP hp n ρ φ] [pwTranslateModP hp n ρ φ] =
      pwModPSequent hp n ρ [φ] [φ] := by dsimp only [pwModPSequent]; simp
  refine ⟨castDeriv hseq_eq (D0.weakenDepth hd_φ), ?_⟩
  dsimp only [D0]
  rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize,
      AC0ModPFregeDerivation.axDeriv_symbolSize, v0EnvMult.eq_1, v0SizeExp.eq_1]
  have hφ_sz : (pwTranslateModP hp n ρ φ).size ≤ K ^ (E_env * seqSizeBound [φ] [φ]) := by
    have h1 : (pwTranslateModP hp n ρ φ).size ≤ (pwModPSequent hp n ρ [φ] [φ]).size := by
      dsimp only [pwModPSequent, AC0ModPSequent.size]
      simp only [List.map_singleton, listSumSize_cons_pw, listSumSize_nil_pw]; omega
    exact Nat.le_trans h1 hsz_s
  have hpos := Nat.pow_pos (a := K) (n := E_env * seqSizeBound [φ] [φ]) (by omega)
  have h2 : 4 * K ^ (E_env * seqSizeBound [φ] [φ]) ≤
      K ^ (E_env * 1 * (seqSizeBound [φ] [φ] + 4)) := by
    rw [Nat.mul_one]; exact const_mul_pow_le hK3 hE (by decide : 4 ≤ 3 ^ 4) (Nat.le_refl _)
  dsimp only [K] at hφ_sz hpos h2
  omega

private def pwStep_cut {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    {Γ Δ : List (SigmaB0ModPForm p)} (φ : SigmaB0ModPForm p)
    {d₁ : V0ModPProof p Γ (φ :: Δ)} {d₂ : V0ModPProof p (φ :: Γ) Δ}
    (h1 : { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound d₁)
        (pwModPSequent hp n ρ Γ (φ :: Δ)) //
      D.symbolSize ≤ (p + B) ^ (E_env * v0EnvMult d₁ * v0SizeExp d₁) })
    (h2 : { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound d₂)
        (pwModPSequent hp n ρ (φ :: Γ) Δ) //
      D.symbolSize ≤ (p + B) ^ (E_env * v0EnvMult d₂ * v0SizeExp d₂) }) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound (V0ModPProof.cut φ d₁ d₂))
        (pwModPSequent hp n ρ Γ Δ) //
      D.symbolSize ≤ (p + B) ^ (E_env * v0EnvMult (V0ModPProof.cut φ d₁ d₂) *
        v0SizeExp (V0ModPProof.cut φ d₁ d₂)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  have hd1 : v0DepthBound d₁ ≤ v0DepthBound (V0ModPProof.cut φ d₁ d₂) := by
    rw [v0DepthBound.eq_8]; exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hd2 : v0DepthBound d₂ ≤ v0DepthBound (V0ModPProof.cut φ d₁ d₂) := by
    rw [v0DepthBound.eq_8]; exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have hd_s : (AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ)) (Δ.map (pwTranslateModP hp n ρ))).depth ≤
      v0DepthBound (V0ModPProof.cut φ d₁ d₂) := by
    rw [v0DepthBound.eq_8]
    exact Nat.le_trans (pwModPSequent_depth_le hp n ρ Γ Δ) (Nat.le_max_left ..)
  have heq1 : pwModPSequent hp n ρ Γ (φ :: Δ) =
      AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
        (pwTranslateModP hp n ρ φ :: Δ.map (pwTranslateModP hp n ρ)) := by
    dsimp only [pwModPSequent]; simp only [List.map_cons]
  have heq2 : pwModPSequent hp n ρ (φ :: Γ) Δ =
      AC0ModPSequent.mk (pwTranslateModP hp n ρ φ :: Γ.map (pwTranslateModP hp n ρ))
        (Δ.map (pwTranslateModP hp n ρ)) := by
    dsimp only [pwModPSequent]; simp only [List.map_cons]
  let D1w := castDeriv heq1 (h1.1.weakenDepth hd1)
  let D2w := castDeriv heq2 (h2.1.weakenDepth hd2)
  have D_c := pwCutWrap hp D1w D2w hd_s
  refine ⟨D_c.1, ?_⟩
  rw [v0EnvMult.eq_8, v0SizeExp.eq_8]
  have h1w : D1w.symbolSize = h1.1.symbolSize := by
    dsimp only [D1w]; rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize]
  have h2w : D2w.symbolSize = h2.1.symbolSize := by
    dsimp only [D2w]; rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize]
  have hc : D_c.1.symbolSize ≤ h1.1.symbolSize + h2.1.symbolSize + (pwModPSequent hp n ρ Γ Δ).size := by
    calc D_c.1.symbolSize ≤ D1w.symbolSize + D2w.symbolSize +
          (AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ)) (Δ.map (pwTranslateModP hp n ρ))).size := D_c.2
      _ = h1.1.symbolSize + h2.1.symbolSize + (pwModPSequent hp n ρ Γ Δ).size := by
          rw [h1w, h2w]; rfl
  let M_top := max (v0EnvMult d₁) (v0EnvMult d₂)
  have hM_top : 1 ≤ M_top := Nat.le_trans (v0EnvMult_pos d₁) (Nat.le_max_left ..)
  let e_sum := max (v0SizeExp d₁) (v0SizeExp d₂) + seqSizeBound Γ Δ
  have hs1 : h1.1.symbolSize ≤ K ^ (E_env * M_top * e_sum) := Nat.le_trans h1.2
    (nat_pow_mono (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul_left E_env (Nat.le_max_left ..)) (by dsimp only [e_sum]; omega)))
  have hs2 : h2.1.symbolSize ≤ K ^ (E_env * M_top * e_sum) := Nat.le_trans h2.2
    (nat_pow_mono (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul_left E_env (Nat.le_max_right ..)) (by dsimp only [e_sum]; omega)))
  have hss : (pwModPSequent hp n ρ Γ Δ).size ≤ K ^ (E_env * M_top * e_sum) :=
    Nat.le_trans (pwModPSequent_size_le_pow hp hB hE ρ hρ Γ Δ)
      (nat_pow_mono (by omega) (Nat.mul_le_mul (by simpa using Nat.mul_le_mul_left E_env hM_top)
        (by dsimp only [e_sum]; omega)))
  have h3 := const_mul_pow_le hK3 (Nat.mul_pos hE hM_top) (by decide : 3 ≤ 3 ^ 3)
    (Nat.le_refl (K ^ (E_env * M_top * e_sum)))
  have h_fin : h1.1.symbolSize + h2.1.symbolSize + (pwModPSequent hp n ρ Γ Δ).size ≤
      (p + B) ^ (E_env * max (v0EnvMult d₁) (v0EnvMult d₂) *
        (max (v0SizeExp d₁) (v0SizeExp d₂) + seqSizeBound Γ Δ + 3)) := by
    calc h1.1.symbolSize + h2.1.symbolSize + (pwModPSequent hp n ρ Γ Δ).size
        ≤ K ^ (E_env * M_top * e_sum) + K ^ (E_env * M_top * e_sum) +
            K ^ (E_env * M_top * e_sum) := Nat.add_le_add (Nat.add_le_add hs1 hs2) hss
      _ = 3 * K ^ (E_env * M_top * e_sum) := by ring
      _ ≤ K ^ (E_env * M_top * (e_sum + 3)) := h3
  exact Nat.le_trans hc h_fin

private def pwStep_const {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (isFalse : Bool) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n)
        (if isFalse then v0DepthBound (V0ModPProof.constFalseL (p := p))
         else v0DepthBound (V0ModPProof.constTrueR (p := p)))
        (pwModPSequent hp n ρ
          (if isFalse then [SigmaB0ModPForm.const false] else [])
          (if isFalse then [] else [SigmaB0ModPForm.const true])) //
      D.symbolSize ≤ (p + B) ^ (E_env *
        (if isFalse then v0EnvMult (V0ModPProof.constFalseL (p := p))
         else v0EnvMult (V0ModPProof.constTrueR (p := p))) *
        (if isFalse then v0SizeExp (V0ModPProof.constFalseL (p := p))
         else v0SizeExp (V0ModPProof.constTrueR (p := p)))) } := by
  have hK3 : 3 ≤ p + B := by omega
  have h34 : 3 ≤ 3 ^ 4 := by decide
  cases isFalse with
  | true =>
      refine ⟨castDeriv (by dsimp only [pwModPSequent]; simp [pwTranslateModP.eq_5])
        ((AC0ModPFregeDerivation.constFalseLDeriv hp ([] : CNF n)).weakenDepth (Nat.zero_le _)), ?_⟩
      rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, constFalseLDeriv_symbolSize,
          v0EnvMult.eq_9, v0SizeExp.eq_9]
      have hexp : 4 ≤ E_env * 1 * (seqSizeBound [@SigmaB0ModPForm.const p false] [] + 4) := by
        rw [Nat.mul_one]; exact Nat.le_trans (Nat.le_add_left 4 _) (Nat.le_mul_of_pos_left _ hE)
      exact Nat.le_trans h34
        (Nat.le_trans (nat_le_pow_of_le_three_pow hK3 (Nat.le_refl _)) (nat_pow_mono (by omega) hexp))
  | false =>
      refine ⟨castDeriv (by dsimp only [pwModPSequent]; simp [pwTranslateModP.eq_5])
        ((AC0ModPFregeDerivation.constTrueRDeriv hp ([] : CNF n)).weakenDepth (Nat.zero_le _)), ?_⟩
      rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, constTrueRDeriv_symbolSize,
          v0EnvMult.eq_10, v0SizeExp.eq_10]
      have hexp : 4 ≤ E_env * 1 * (seqSizeBound [] [@SigmaB0ModPForm.const p true] + 4) := by
        rw [Nat.mul_one]; exact Nat.le_trans (Nat.le_add_left 4 _) (Nat.le_mul_of_pos_left _ hE)
      exact Nat.le_trans h34
        (Nat.le_trans (nat_le_pow_of_le_three_pow hK3 (Nat.le_refl _)) (nat_pow_mono (by omega) hexp))

private def pwStep_neg {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (isLeft : Bool) {Γ Δ : List (SigmaB0ModPForm p)} (φ : SigmaB0ModPForm p)
    {M₁ e₁ d_sub : Nat} (hM₁ : 1 ≤ M₁)
    (h_ih : { D : AC0ModPFregeDerivation p hp ([] : CNF n) d_sub
        (pwModPSequent hp n ρ (cond isLeft Γ (φ :: Γ)) (cond isLeft (φ :: Δ) Δ)) //
      D.symbolSize ≤ (p + B) ^ (E_env * M₁ * e₁) }) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n)
        (max (seqMaxQDepth (cond isLeft (φ.neg :: Γ) Γ) (cond isLeft Δ (φ.neg :: Δ))) d_sub)
        (pwModPSequent hp n ρ (cond isLeft (φ.neg :: Γ) Γ) (cond isLeft Δ (φ.neg :: Δ))) //
      D.symbolSize ≤ (p + B) ^ (E_env * M₁ * (max e₁ (seqSizeBound
        (cond isLeft (φ.neg :: Γ) Γ) (cond isLeft Δ (φ.neg :: Δ))) + 2)) } := by
  let Γ_out := cond isLeft (φ.neg :: Γ) Γ
  let Δ_out := cond isLeft Δ (φ.neg :: Δ)
  have hd_s : (pwModPSequent hp n ρ Γ_out Δ_out).depth ≤ max (seqMaxQDepth Γ_out Δ_out) d_sub :=
    Nat.le_trans (pwModPSequent_depth_le ..) (Nat.le_max_left ..)
  cases isLeft with
  | true =>
      dsimp only [cond, Γ_out, Δ_out] at hd_s ⊢
      have heq_in : pwModPSequent hp n ρ Γ (φ :: Δ) =
          AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
            (pwTranslateModP hp n ρ φ :: Δ.map (pwTranslateModP hp n ρ)) := by
        dsimp only [pwModPSequent]; rw [List.map_cons]
      let D_n := negLDeriv (castDeriv heq_in h_ih.1)
      have hns := negLDeriv_symbolSize (castDeriv heq_in h_ih.1)
      have heq_out : AC0ModPSequent.mk ((pwTranslateModP hp n ρ φ).neg :: Γ.map (pwTranslateModP hp n ρ))
            (Δ.map (pwTranslateModP hp n ρ)) = pwModPSequent hp n ρ (φ.neg :: Γ) Δ := by
        dsimp only [pwModPSequent]; rw [List.map_cons, pwTranslateModP.eq_6]
      refine ⟨castDeriv heq_out (D_n.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., heq_out ▸ hd_s⟩)), ?_⟩
      rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, hns, castDeriv_symbolSize, heq_out]
      exact pwUnarySizeBound hB hE hM₁ ρ hρ (φ.neg :: Γ) Δ hp _ _ h_ih.2 (Nat.le_refl _)
  | false =>
      dsimp only [cond, Γ_out, Δ_out] at hd_s ⊢
      have heq_in : pwModPSequent hp n ρ (φ :: Γ) Δ =
          AC0ModPSequent.mk (pwTranslateModP hp n ρ φ :: Γ.map (pwTranslateModP hp n ρ))
            (Δ.map (pwTranslateModP hp n ρ)) := by
        dsimp only [pwModPSequent]; rw [List.map_cons]
      let D_n := negRDeriv (castDeriv heq_in h_ih.1)
      have hns := negRDeriv_symbolSize (castDeriv heq_in h_ih.1)
      have heq_out : AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
            ((pwTranslateModP hp n ρ φ).neg :: Δ.map (pwTranslateModP hp n ρ)) =
          pwModPSequent hp n ρ Γ (φ.neg :: Δ) := by
        dsimp only [pwModPSequent]; rw [List.map_cons, pwTranslateModP.eq_6]
      refine ⟨castDeriv heq_out (D_n.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., heq_out ▸ hd_s⟩)), ?_⟩
      rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, hns, castDeriv_symbolSize, heq_out]
      exact pwUnarySizeBound hB hE hM₁ ρ hρ Γ (φ.neg :: Δ) hp _ _ h_ih.2 (Nat.le_refl _)

private def pwStep_proj {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (isAndL isSnd : Bool) {Γ Δ : List (SigmaB0ModPForm p)} (φ ψ : SigmaB0ModPForm p)
    {M₁ e₁ d_sub : Nat} (hM₁ : 1 ≤ M₁)
    (h_ih : { D : AC0ModPFregeDerivation p hp ([] : CNF n) d_sub
        (pwModPSequent hp n ρ (cond isAndL (cond isSnd ψ φ :: Γ) Γ)
          (cond isAndL Δ (cond isSnd ψ φ :: Δ))) //
      D.symbolSize ≤ (p + B) ^ (E_env * M₁ * e₁) }) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n)
        (max (seqMaxQDepth (cond isAndL (φ.and ψ :: Γ) Γ) (cond isAndL Δ (φ.or ψ :: Δ))) d_sub)
        (pwModPSequent hp n ρ (cond isAndL (φ.and ψ :: Γ) Γ) (cond isAndL Δ (φ.or ψ :: Δ))) //
      D.symbolSize ≤ (p + B) ^ (E_env * M₁ * (max e₁ (seqSizeBound
        (cond isAndL (φ.and ψ :: Γ) Γ) (cond isAndL Δ (φ.or ψ :: Δ))) + 2)) } := by
  let k := cond isSnd 1 0
  let fs := [pwTranslateModP hp n ρ φ, pwTranslateModP hp n ρ ψ]
  have hk_lt : k < fs.length := by cases isSnd <;> simp [k, fs]
  cases isAndL with
  | true =>
      have hd_s : (pwModPSequent hp n ρ (φ.and ψ :: Γ) Δ).depth ≤
          max (seqMaxQDepth (φ.and ψ :: Γ) Δ) d_sub :=
        Nat.le_trans (pwModPSequent_depth_le ..) (Nat.le_max_left ..)
      have heq_in : pwModPSequent hp n ρ (cond isSnd ψ φ :: Γ) Δ =
          AC0ModPSequent.mk ((fs.getD k (AC0ModPCircuit.const true)) :: Γ.map (pwTranslateModP hp n ρ))
            (Δ.map (pwTranslateModP hp n ρ)) := by
        cases isSnd <;> simp [k, fs, pwModPSequent]
      let D_a := andLDeriv (k := k) (fs := fs) hk_lt (castDeriv heq_in h_ih.1)
      have has := andLDeriv_symbolSize (k := k) (fs := fs) hk_lt (castDeriv heq_in h_ih.1)
      have heq_out : AC0ModPSequent.mk (AC0ModPCircuit.bigAnd fs :: Γ.map (pwTranslateModP hp n ρ))
            (Δ.map (pwTranslateModP hp n ρ)) = pwModPSequent hp n ρ (φ.and ψ :: Γ) Δ := by
        dsimp only [pwModPSequent, fs]; rw [List.map_cons, pwTranslateModP.eq_7]
      refine ⟨castDeriv heq_out (D_a.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., heq_out ▸ hd_s⟩)), ?_⟩
      rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, has, castDeriv_symbolSize, heq_out]
      exact pwUnarySizeBound hB hE hM₁ ρ hρ (φ.and ψ :: Γ) Δ hp _ _ h_ih.2 (Nat.le_refl _)
  | false =>
      have hd_s : (pwModPSequent hp n ρ Γ (φ.or ψ :: Δ)).depth ≤
          max (seqMaxQDepth Γ (φ.or ψ :: Δ)) d_sub :=
        Nat.le_trans (pwModPSequent_depth_le ..) (Nat.le_max_left ..)
      have heq_in : pwModPSequent hp n ρ Γ (cond isSnd ψ φ :: Δ) =
          AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
            ((fs.getD k (AC0ModPCircuit.const false)) :: Δ.map (pwTranslateModP hp n ρ)) := by
        cases isSnd <;> simp [k, fs, pwModPSequent]
      let D_o := orRDeriv (k := k) (fs := fs) hk_lt (castDeriv heq_in h_ih.1)
      have hos := orRDeriv_symbolSize (k := k) (fs := fs) hk_lt (castDeriv heq_in h_ih.1)
      have heq_out : AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
            (AC0ModPCircuit.bigOr fs :: Δ.map (pwTranslateModP hp n ρ)) = pwModPSequent hp n ρ Γ (φ.or ψ :: Δ) := by
        dsimp only [pwModPSequent, fs]; rw [List.map_cons, pwTranslateModP.eq_8]
      refine ⟨castDeriv heq_out (D_o.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_right .., heq_out ▸ hd_s⟩)), ?_⟩
      rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, hos, castDeriv_symbolSize, heq_out]
      exact pwUnarySizeBound hB hE hM₁ ρ hρ Γ (φ.or ψ :: Δ) hp _ _ h_ih.2 (Nat.le_refl _)

private def pwStep_pair {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (isAndR : Bool) {Γ Δ : List (SigmaB0ModPForm p)} (φ ψ : SigmaB0ModPForm p)
    {M₁ M₂ e₁ e₂ d₁ d₂ : Nat} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (h1 : { D : AC0ModPFregeDerivation p hp ([] : CNF n) d₁
        (pwModPSequent hp n ρ (cond isAndR Γ (φ :: Γ)) (cond isAndR (φ :: Δ) Δ)) //
      D.symbolSize ≤ (p + B) ^ (E_env * M₁ * e₁) })
    (h2 : { D : AC0ModPFregeDerivation p hp ([] : CNF n) d₂
        (pwModPSequent hp n ρ (cond isAndR Γ (ψ :: Γ)) (cond isAndR (ψ :: Δ) Δ)) //
      D.symbolSize ≤ (p + B) ^ (E_env * M₂ * e₂) }) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n)
        (max (seqMaxQDepth (cond isAndR Γ (φ.or ψ :: Γ)) (cond isAndR (φ.and ψ :: Δ) Δ)) (max d₁ d₂))
        (pwModPSequent hp n ρ (cond isAndR Γ (φ.or ψ :: Γ)) (cond isAndR (φ.and ψ :: Δ) Δ)) //
      D.symbolSize ≤ (p + B) ^ (E_env * max M₁ M₂ * (max e₁ e₂ + seqSizeBound
        (cond isAndR Γ (φ.or ψ :: Γ)) (cond isAndR (φ.and ψ :: Δ) Δ) + 3)) } := by
  let Γ_out := cond isAndR Γ (φ.or ψ :: Γ)
  let Δ_out := cond isAndR (φ.and ψ :: Δ) Δ
  have hds : (pwModPSequent hp n ρ Γ_out Δ_out).depth ≤ max (seqMaxQDepth Γ_out Δ_out) (max d₁ d₂) :=
    Nat.le_trans (pwModPSequent_depth_le ..) (Nat.le_max_left ..)
  let D_pair : { D : AC0ModPFregeDerivation p hp ([] : CNF n)
      (max (seqMaxQDepth Γ_out Δ_out) (max d₁ d₂)) (pwModPSequent hp n ρ Γ_out Δ_out) //
      D.symbolSize ≤ 2 * max h1.1.symbolSize h2.1.symbolSize + (pwModPSequent hp n ρ Γ_out Δ_out).size + 1 } := by
    cases isAndR with
    | true =>
        dsimp only [cond, Γ_out, Δ_out] at h1 h2 hds ⊢
        let D1w := castDeriv (by dsimp only [pwModPSequent]) (h1.1.weakenDepth (Nat.le_max_left d₁ d₂))
        let D2w := castDeriv (by dsimp only [pwModPSequent]) (h2.1.weakenDepth (Nat.le_max_right d₁ d₂))
        have D_a := pwAndRPair hp D1w D2w
        have heq_out : AC0ModPSequent.mk (Γ.map (pwTranslateModP hp n ρ))
              (AC0ModPCircuit.bigAnd [pwTranslateModP hp n ρ φ, pwTranslateModP hp n ρ ψ] ::
                Δ.map (pwTranslateModP hp n ρ)) = pwModPSequent hp n ρ Γ (φ.and ψ :: Δ) := by
          dsimp only [pwModPSequent]; rw [List.map_cons, pwTranslateModP.eq_7]
        refine ⟨castDeriv heq_out (D_a.1.weakenDepth (Nat.max_le.mpr
          ⟨Nat.le_max_right .., heq_out ▸ hds⟩)), ?_⟩
        rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize]
        have h1w : D1w.symbolSize = h1.1.symbolSize := by
          dsimp only [D1w]; exact (castDeriv_symbolSize _ _).trans (AC0ModPFregeDerivation.weakenDepth_symbolSize _ _)
        have h2w : D2w.symbolSize = h2.1.symbolSize := by
          dsimp only [D2w]; exact (castDeriv_symbolSize _ _).trans (AC0ModPFregeDerivation.weakenDepth_symbolSize _ _)
        calc D_a.1.symbolSize ≤ 2 * max D1w.symbolSize D2w.symbolSize + _ + 1 := D_a.2
          _ = _ := by rw [h1w, h2w, heq_out]
    | false =>
        dsimp only [cond, Γ_out, Δ_out] at h1 h2 hds ⊢
        let D1w := castDeriv (by dsimp only [pwModPSequent]) (h1.1.weakenDepth (Nat.le_max_left d₁ d₂))
        let D2w := castDeriv (by dsimp only [pwModPSequent]) (h2.1.weakenDepth (Nat.le_max_right d₁ d₂))
        have D_o := pwOrLPair hp D1w D2w
        have heq_out : AC0ModPSequent.mk (AC0ModPCircuit.bigOr
              [pwTranslateModP hp n ρ φ, pwTranslateModP hp n ρ ψ] :: Γ.map (pwTranslateModP hp n ρ))
            (Δ.map (pwTranslateModP hp n ρ)) = pwModPSequent hp n ρ (φ.or ψ :: Γ) Δ := by
          dsimp only [pwModPSequent]; rw [List.map_cons, pwTranslateModP.eq_8]
        refine ⟨castDeriv heq_out (D_o.1.weakenDepth (Nat.max_le.mpr
          ⟨Nat.le_max_right .., heq_out ▸ hds⟩)), ?_⟩
        rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize]
        have h1w : D1w.symbolSize = h1.1.symbolSize := by
          dsimp only [D1w]; exact (castDeriv_symbolSize _ _).trans (AC0ModPFregeDerivation.weakenDepth_symbolSize _ _)
        have h2w : D2w.symbolSize = h2.1.symbolSize := by
          dsimp only [D2w]; exact (castDeriv_symbolSize _ _).trans (AC0ModPFregeDerivation.weakenDepth_symbolSize _ _)
        calc D_o.1.symbolSize ≤ 2 * max D1w.symbolSize D2w.symbolSize + _ + 1 := D_o.2
          _ = _ := by rw [h1w, h2w, heq_out]
  refine ⟨D_pair.1, ?_⟩
  exact pwBinaryPairSizeBound hB hE hM₁ hM₂ ρ hρ Γ_out Δ_out hp _ _ _ h1.2 h2.2 D_pair.2

private def pwStep_bQuantElimFalse {p : Nat} (hp : 0 < p) {n B E_env d_top M e_sub : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (hM : 1 ≤ M) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (s b : NumTerm) (Γ₀ Δ₀ : List (SigmaB0ModPForm p))
    (hmem : AC0ModPCircuit.const (p := p) (n := n) false ∈
      (pwModPSequent hp n ρ (SigmaB0ModPForm.lt s b :: Γ₀) Δ₀).lhs)
    (hd_s : (pwModPSequent hp n ρ (SigmaB0ModPForm.lt s b :: Γ₀) Δ₀).depth ≤ d_top) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) d_top
        (pwModPSequent hp n ρ (SigmaB0ModPForm.lt s b :: Γ₀) Δ₀) //
      D.symbolSize ≤ (p + B) ^ (E_env * M * (max e_sub (seqSizeBound (SigmaB0ModPForm.lt s b :: Γ₀) Δ₀) + 4)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let e_m := max e_sub (seqSizeBound (SigmaB0ModPForm.lt s b :: Γ₀) Δ₀)
  have hsz_s := pwModPSequent_size_le_pow hp hB hE ρ hρ (SigmaB0ModPForm.lt s b :: Γ₀) Δ₀
  have D0 := emitFromConstFalse hp ([] : CNF n)
    (pwModPSequent hp n ρ (SigmaB0ModPForm.lt s b :: Γ₀) Δ₀).lhs
    (pwModPSequent hp n ρ (SigmaB0ModPForm.lt s b :: Γ₀) Δ₀).rhs hmem
  refine ⟨D0.1.weakenDepth (by simpa [AC0ModPSequent.depth] using hd_s), ?_⟩
  have h1 : D0.1.symbolSize ≤ (pwModPSequent hp n ρ (SigmaB0ModPForm.lt s b :: Γ₀) Δ₀).size + 4 := D0.2
  have h2 : (pwModPSequent hp n ρ (SigmaB0ModPForm.lt s b :: Γ₀) Δ₀).size ≤ K ^ (E_env * M * e_m) :=
    Nat.le_trans hsz_s (nat_pow_mono (by omega)
      (Nat.mul_le_mul (by simpa using Nat.mul_le_mul_left E_env hM) (Nat.le_max_right ..)))
  have hpos := Nat.pow_pos (a := K) (n := E_env * M * e_m) (by omega)
  have h5 := const_mul_pow_le hK3 (Nat.mul_pos hE hM) (by decide : 5 ≤ 3 ^ 4)
    (Nat.le_refl (K ^ (E_env * M * e_m)))
  dsimp only [K] at h2 hpos h5
  exact Nat.le_trans (by omega : D0.1.symbolSize ≤ 5 * (p + B) ^ (E_env * M * e_m)) h5

private def pwStep_bQuantInst {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (isAllL : Bool) {Γ Δ : List (SigmaB0ModPForm p)} (x : Nat) (b s : NumTerm) (φ : SigmaB0ModPForm p)
    {d_sub M₁ e₁ : Nat} (hM₁ : 1 ≤ M₁)
    (h_ih : { D : AC0ModPFregeDerivation p hp ([] : CNF n) d_sub
        (pwModPSequent hp n ρ (cond isAllL (φ.substNum x s :: Γ) Γ)
          (cond isAllL Δ (φ.substNum x s :: Δ))) //
      D.symbolSize ≤ (p + B) ^ (E_env * M₁ * e₁) }) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n)
        (max (seqMaxQDepth
          (cond isAllL (SigmaB0ModPForm.lt s b :: SigmaB0ModPForm.bAll x b φ :: Γ) (SigmaB0ModPForm.lt s b :: Γ))
          (cond isAllL Δ (SigmaB0ModPForm.bEx x b φ :: Δ))) d_sub)
        (pwModPSequent hp n ρ
          (cond isAllL (SigmaB0ModPForm.lt s b :: SigmaB0ModPForm.bAll x b φ :: Γ) (SigmaB0ModPForm.lt s b :: Γ))
          (cond isAllL Δ (SigmaB0ModPForm.bEx x b φ :: Δ))) //
      D.symbolSize ≤ (p + B) ^ (E_env * M₁ * (max e₁ (seqSizeBound
        (cond isAllL (SigmaB0ModPForm.lt s b :: SigmaB0ModPForm.bAll x b φ :: Γ) (SigmaB0ModPForm.lt s b :: Γ))
        (cond isAllL Δ (SigmaB0ModPForm.bEx x b φ :: Δ))) + 4)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let N := NumTerm.evalLen ρ (singleLen n) b
  let sv := NumTerm.evalLen ρ (singleLen n) s
  let Γ_out := cond isAllL (SigmaB0ModPForm.lt s b :: SigmaB0ModPForm.bAll x b φ :: Γ)
    (SigmaB0ModPForm.lt s b :: Γ)
  let Δ_out := cond isAllL Δ (SigmaB0ModPForm.bEx x b φ :: Δ)
  let d_top := max (seqMaxQDepth Γ_out Δ_out) d_sub
  have hd_s : (pwModPSequent hp n ρ Γ_out Δ_out).depth ≤ d_top :=
    Nat.le_trans (pwModPSequent_depth_le ..) (Nat.le_max_left ..)
  have hsz_s := pwModPSequent_size_le_pow hp hB hE ρ hρ Γ_out Δ_out
  let e_m := max e₁ (seqSizeBound Γ_out Δ_out)
  by_cases hlt : sv < N
  · let fs := (List.range N).map fun i => pwTranslateModP hp n (updateEnv ρ x i) φ
    have hd_d : d_sub ≤ d_top := Nat.le_max_right ..
    let Γ_t := List.map (pwTranslateModP hp n ρ) Γ
    let Δ_t := List.map (pwTranslateModP hp n ρ) Δ
    let opGate := cond isAllL (AC0ModPCircuit.bigAnd fs) (AC0ModPCircuit.bigOr fs)
    let subSeq : AC0ModPSequent p n := cond isAllL ⟨opGate :: Γ_t, Δ_t⟩ ⟨Γ_t, opGate :: Δ_t⟩
    have h_op : { D : AC0ModPFregeDerivation p hp ([] : CNF n) (max d_sub subSeq.depth) subSeq //
        D.symbolSize = h_ih.1.symbolSize + subSeq.size } := by
      cases isAllL with
      | true =>
          dsimp only [cond, subSeq, opGate, Γ_t, Δ_t] at h_ih ⊢
          have h_sub_eq : pwTranslateModP hp n ρ (φ.substNum x s) = fs.getD sv (AC0ModPCircuit.const true) := by
            rw [pwTranslateModP_substNum]
            exact (getD_map_range (fun i => pwTranslateModP hp n (updateEnv ρ x i) φ)
              (AC0ModPCircuit.const true) N sv hlt).symm
          let D_op := andLDeriv (k := sv) (fs := fs)
            (by rw [List.length_map, List.length_range]; exact hlt)
            (castDeriv (by dsimp only [pwModPSequent]; rw [List.map_cons, h_sub_eq]) h_ih.1)
          have has := andLDeriv_symbolSize (k := sv) (fs := fs)
            (by rw [List.length_map, List.length_range]; exact hlt)
            (castDeriv (by dsimp only [pwModPSequent]; rw [List.map_cons, h_sub_eq]) h_ih.1)
          exact ⟨D_op, has.trans (by rw [castDeriv_symbolSize])⟩
      | false =>
          dsimp only [cond, subSeq, opGate, Γ_t, Δ_t] at h_ih ⊢
          have h_sub_eq : pwTranslateModP hp n ρ (φ.substNum x s) = fs.getD sv (AC0ModPCircuit.const false) := by
            rw [pwTranslateModP_substNum]
            exact (getD_map_range (fun i => pwTranslateModP hp n (updateEnv ρ x i) φ)
              (AC0ModPCircuit.const false) N sv hlt).symm
          let D_op := orRDeriv (k := sv) (fs := fs)
            (by rw [List.length_map, List.length_range]; exact hlt)
            (castDeriv (by dsimp only [pwModPSequent]; rw [List.map_cons, h_sub_eq]) h_ih.1)
          have hos := orRDeriv_symbolSize (k := sv) (fs := fs)
            (by rw [List.length_map, List.length_range]; exact hlt)
            (castDeriv (by dsimp only [pwModPSequent]; rw [List.map_cons, h_sub_eq]) h_ih.1)
          exact ⟨D_op, hos.trans (by rw [castDeriv_symbolSize])⟩
    have heq_out : AC0ModPSequent.mk (pwTranslateModP hp n ρ (SigmaB0ModPForm.lt s b) :: subSeq.lhs) subSeq.rhs =
        pwModPSequent hp n ρ Γ_out Δ_out := by
      cases isAllL
      · dsimp only [cond, subSeq, opGate, Γ_t, Δ_t, pwModPSequent, Γ_out, Δ_out, fs, N]
        rw [List.map_cons, List.map_cons, pwTranslateModP.eq_10]
      · dsimp only [cond, subSeq, opGate, Γ_t, Δ_t, pwModPSequent, Γ_out, Δ_out, fs, N]
        rw [List.map_cons, List.map_cons, pwTranslateModP.eq_9]
    have h_sub_d : subSeq.depth ≤ d_top := by
      have h_sub_le : subSeq.depth ≤ (pwModPSequent hp n ρ Γ_out Δ_out).depth := by
        rw [← heq_out]; dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]; omega
      exact h_sub_le.trans hd_s
    have D_w := pwStructWrap (d₂ := d_top) (S₂ := pwModPSequent hp n ρ Γ_out Δ_out) hp
      (h_op.1.weakenDepth (Nat.max_le.mpr ⟨hd_d, h_sub_d⟩))
      (fun z hz => by rw [← heq_out]; exact List.mem_cons_of_mem _ hz)
      (fun z hz => by rw [← heq_out]; exact hz) (Nat.max_le.mpr ⟨Nat.le_refl _, hd_s⟩)
    refine ⟨D_w.1, ?_⟩
    have hw : D_w.1.symbolSize = h_ih.1.symbolSize + subSeq.size + (pwModPSequent hp n ρ Γ_out Δ_out).size :=
      D_w.2.trans (by rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, h_op.2])
    have h_sub_sz : subSeq.size ≤ (pwModPSequent hp n ρ Γ_out Δ_out).size := by
      rw [← heq_out]; dsimp only [AC0ModPSequent.size, listSumSize_cons_pw]; omega
    have h1 : h_ih.1.symbolSize ≤ K ^ (E_env * M₁ * e_m) :=
      Nat.le_trans h_ih.2 (nat_pow_mono (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left ..)))
    have h2 : (pwModPSequent hp n ρ Γ_out Δ_out).size ≤ K ^ (E_env * M₁ * e_m) :=
      Nat.le_trans hsz_s (nat_pow_mono (by omega)
        (Nat.mul_le_mul (by simpa using Nat.mul_le_mul_left E_env hM₁) (Nat.le_max_right ..)))
    have h3 := const_mul_pow_le hK3 (Nat.mul_pos hE hM₁) (by decide : 3 ≤ 3 ^ 4)
      (Nat.le_refl (K ^ (E_env * M₁ * e_m)))
    dsimp only [K] at h1 h2 h3
    exact Nat.le_trans (by omega : D_w.1.symbolSize ≤ 3 * (p + B) ^ (E_env * M₁ * e_m)) h3
  · have hlt_f : pwTranslateModP hp n ρ (SigmaB0ModPForm.lt s b) = AC0ModPCircuit.const false := by
      rw [pwTranslateModP.eq_3]; simp [sv, N, hlt]
    cases isAllL with
    | true =>
        dsimp only [cond, Γ_out, Δ_out, d_top] at hd_s ⊢
        have hmem : AC0ModPCircuit.const (p := p) (n := n) false ∈
            (pwModPSequent hp n ρ (SigmaB0ModPForm.lt s b :: SigmaB0ModPForm.bAll x b φ :: Γ) Δ).lhs := by
          dsimp only [pwModPSequent]; rw [List.map_cons, hlt_f]; exact List.mem_cons_self
        exact pwStep_bQuantElimFalse hp hB hE hM₁ ρ hρ s b
          (SigmaB0ModPForm.bAll x b φ :: Γ) Δ hmem hd_s
    | false =>
        dsimp only [cond, Γ_out, Δ_out, d_top] at hd_s ⊢
        have hmem : AC0ModPCircuit.const (p := p) (n := n) false ∈
            (pwModPSequent hp n ρ (SigmaB0ModPForm.lt s b :: Γ) (SigmaB0ModPForm.bEx x b φ :: Δ)).lhs := by
          dsimp only [pwModPSequent]; rw [List.map_cons, hlt_f]; exact List.mem_cons_self
        exact pwStep_bQuantElimFalse hp hB hE hM₁ ρ hρ s b Γ
          (SigmaB0ModPForm.bEx x b φ :: Δ) hmem hd_s

private def pwStep_basicLtSucc {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (t₁ t₂ : NumTerm) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound (V0ModPProof.basicLtSucc (p := p) t₁ t₂))
        (pwModPSequent hp n ρ [] [(SigmaB0ModPForm.lt t₁ (t₂.add NumTerm.one)).iff (SigmaB0ModPForm.le t₁ t₂)]) //
      D.symbolSize ≤ (p + B) ^ (E_env * v0EnvMult (V0ModPProof.basicLtSucc (p := p) t₁ t₂) *
        v0SizeExp (V0ModPProof.basicLtSucc (p := p) t₁ t₂)) } := by
  let K := p + B; have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let b₁ := decide (NumTerm.evalLen ρ (singleLen n) t₁ < NumTerm.evalLen ρ (singleLen n) t₂ + 1)
  let b₂ := decide (NumTerm.evalLen ρ (singleLen n) t₁ ≤ NumTerm.evalLen ρ (singleLen n) t₂)
  let Δ : List (SigmaB0ModPForm p) := [(SigmaB0ModPForm.lt t₁ (t₂.add NumTerm.one)).iff (SigmaB0ModPForm.le t₁ t₂)]
  have hd0 : 2 ≤ v0DepthBound (V0ModPProof.basicLtSucc (p := p) t₁ t₂) := by rw [v0DepthBound.eq_28]; omega
  have D0 := pwConstIffSelf hp (n := n) hd0 b₁ b₂ (by simp only [b₁, b₂, decide_eq_decide, Nat.lt_succ_iff])
  have hseq1 : AC0ModPSequent.mk [] [AC0ModPFormula.iff (p := p) (n := n) (.const b₁) (.const b₂)] =
      pwModPSequent hp n ρ [] Δ := by
    simp only [pwModPSequent, Δ, List.map_nil, List.map_singleton, SigmaB0ModPForm.iff, SigmaB0ModPForm.imp,
      AC0ModPFormula.iff, AC0ModPFormula.imp, pwTranslateModP.eq_7, pwTranslateModP.eq_8, pwTranslateModP.eq_6,
      pwTranslateModP.eq_3, pwTranslateModP.eq_2, NumTerm.evalLen.eq_5, NumTerm.evalLen.eq_3, b₁, b₂]
  let hcast1 := castDeriv hseq1 D0.1
  refine ⟨hcast1, ?_⟩
  rw [show hcast1.symbolSize = D0.1.symbolSize from castDeriv_symbolSize _ D0.1,
    v0EnvMult.eq_28, v0SizeExp.eq_28, Nat.mul_one]
  have hpos := Nat.pow_pos (a := K) (n := E_env * seqSizeBound [] Δ) (by omega)
  have h2 := const_mul_pow_le hK3 hE (e := seqSizeBound [] Δ) (by decide : 500 ≤ 3 ^ 8) (Nat.le_refl _)
  exact Nat.le_trans (Nat.le_trans D0.2 (Nat.le_mul_of_pos_right 500 hpos)) h2

private def pwStep_basicLeIff {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (t₁ t₂ : NumTerm) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound (V0ModPProof.basicLeIff (p := p) t₁ t₂))
        (pwModPSequent hp n ρ [] [(SigmaB0ModPForm.le t₁ t₂).iff
          ((SigmaB0ModPForm.lt t₁ t₂).or (SigmaB0ModPForm.eq t₁ t₂))]) //
      D.symbolSize ≤ (p + B) ^ (E_env * v0EnvMult (V0ModPProof.basicLeIff (p := p) t₁ t₂) *
        v0SizeExp (V0ModPProof.basicLeIff (p := p) t₁ t₂)) } := by
  let K := p + B; have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let v1 := NumTerm.evalLen ρ (singleLen n) t₁; let v2 := NumTerm.evalLen ρ (singleLen n) t₂
  let b₁ := decide (v1 ≤ v2); let b₂ := decide (v1 < v2); let b₃ := decide (v1 = v2)
  let Δ : List (SigmaB0ModPForm p) :=
    [(SigmaB0ModPForm.le t₁ t₂).iff ((SigmaB0ModPForm.lt t₁ t₂).or (SigmaB0ModPForm.eq t₁ t₂))]
  have heq : b₁ = (b₂ || b₃) := by
    dsimp only [b₁, b₂, b₃]
    by_cases h : v1 ≤ v2
    · rcases Nat.lt_or_eq_of_le h with hlt | heq'
      · simp [h, hlt, Nat.ne_of_lt hlt]
      · simp [h, heq', Nat.lt_irrefl]
    · have h1 : ¬ (v1 < v2) := by omega
      have h2 : ¬ (v1 = v2) := by omega
      simp [h, h1, h2]
  have hd0 : 3 ≤ v0DepthBound (V0ModPProof.basicLeIff (p := p) t₁ t₂) := by rw [v0DepthBound.eq_29]; omega
  have D0 := pwConstOrIff hp (n := n) hd0 b₁ b₂ b₃ heq
  have hseq2 : AC0ModPSequent.mk []
      [AC0ModPFormula.iff (p := p) (n := n) (.const b₁) (.bigOr [.const b₂, .const b₃])] =
      pwModPSequent hp n ρ [] Δ := by
    simp only [pwModPSequent, Δ, List.map_nil, List.map_singleton, SigmaB0ModPForm.iff, SigmaB0ModPForm.imp,
      AC0ModPFormula.iff, AC0ModPFormula.imp, pwTranslateModP.eq_7, pwTranslateModP.eq_8, pwTranslateModP.eq_6,
      pwTranslateModP.eq_2, pwTranslateModP.eq_3, pwTranslateModP.eq_1, v1, v2, b₁, b₂, b₃]
  let hcast2 := castDeriv hseq2 D0.1
  refine ⟨hcast2, ?_⟩
  rw [show hcast2.symbolSize = D0.1.symbolSize from castDeriv_symbolSize _ D0.1,
    v0EnvMult.eq_29, v0SizeExp.eq_29, Nat.mul_one]
  have hpos := Nat.pow_pos (a := K) (n := E_env * seqSizeBound [] Δ) (by omega)
  have h2 := const_mul_pow_le hK3 hE (e := seqSizeBound [] Δ) (by decide : 900 ≤ 3 ^ 8) (Nat.le_refl _)
  exact Nat.le_trans (Nat.le_trans D0.2 (Nat.le_mul_of_pos_right 900 hpos)) h2

private def pwStep_basicMemLtLen {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (t : NumTerm) (X : Nat) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound (V0ModPProof.basicMemLtLen (p := p) t X))
        (pwModPSequent hp n ρ [SigmaB0ModPForm.mem t X] [SigmaB0ModPForm.lt t (NumTerm.len X)]) //
      D.symbolSize ≤ (p + B) ^ (E_env * v0EnvMult (V0ModPProof.basicMemLtLen (p := p) t X) *
        v0SizeExp (V0ModPProof.basicMemLtLen (p := p) t X)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let Γ : List (SigmaB0ModPForm p) := [SigmaB0ModPForm.mem t X]
  let Δ : List (SigmaB0ModPForm p) := [SigmaB0ModPForm.lt t (NumTerm.len X)]
  have hd_pw := pwModPSequent_depth_le hp n ρ Γ Δ
  have hsz_pw := pwModPSequent_size_le_pow hp hB hE ρ hρ Γ Δ
  have hpos := Nat.pow_pos (a := K) (n := E_env * seqSizeBound Γ Δ) (by omega)
  have h_pow4 := const_mul_pow_le hK3 hE (by decide : 5 ≤ 3 ^ 4) (Nat.le_refl (K ^ (E_env * seqSizeBound Γ Δ)))
  let D_base : { D : AC0ModPFregeDerivation p hp ([] : CNF n) (seqMaxQDepth Γ Δ)
      (pwModPSequent hp n ρ Γ Δ) // D.symbolSize ≤ (pwModPSequent hp n ρ Γ Δ).size + 4 } := by
    by_cases hcond : X = 0 ∧ NumTerm.evalLen ρ (singleLen n) t < n
    · have hct : pwTranslateModP hp n ρ (SigmaB0ModPForm.lt t (NumTerm.len X)) = AC0ModPCircuit.const true := by
        rw [pwTranslateModP.eq_3, NumTerm.evalLen.eq_4, hcond.1]; simp [singleLen, hcond.2]
      have D0 := emitFromConstTrue hp ([] : CNF n) (pwModPSequent hp n ρ Γ Δ).lhs (pwModPSequent hp n ρ Γ Δ).rhs
        (by dsimp only [pwModPSequent, Δ]; simp only [List.map_singleton, hct]; exact List.mem_singleton.mpr rfl)
      exact ⟨D0.1.weakenDepth hd_pw, Nat.le_trans (le_of_eq (AC0ModPFregeDerivation.weakenDepth_symbolSize _ _)) D0.2⟩
    · have hcf : pwTranslateModP hp n ρ (SigmaB0ModPForm.mem t X) = AC0ModPCircuit.const false := by
        rw [pwTranslateModP.eq_4]
        by_cases hX : X = 0
        · have hlt : ¬ (NumTerm.evalLen ρ (singleLen n) t < n) := fun h => hcond ⟨hX, h⟩
          simp [hX, hlt]
        · simp [hX]
      have D0 := emitFromConstFalse hp ([] : CNF n) (pwModPSequent hp n ρ Γ Δ).lhs (pwModPSequent hp n ρ Γ Δ).rhs
        (by dsimp only [pwModPSequent, Γ]; simp only [List.map_singleton, hcf]; exact List.mem_singleton.mpr rfl)
      exact ⟨D0.1.weakenDepth hd_pw, Nat.le_trans (le_of_eq (AC0ModPFregeDerivation.weakenDepth_symbolSize _ _)) D0.2⟩
  refine ⟨D_base.1.weakenDepth (by rw [v0DepthBound.eq_33]), ?_⟩
  rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, v0EnvMult.eq_33, v0SizeExp.eq_33, Nat.mul_one]
  dsimp only [K] at hsz_pw h_pow4 hpos
  exact Nat.le_trans D_base.2 (Nat.le_trans (by omega) h_pow4)

private def pwStep_congCore {p : Nat} (hp : 0 < p) {n B E_env d_top : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (t₁ t₂ : NumTerm) (φ₁ φ₂ : SigmaB0ModPForm p)
    (hd_s : (pwModPSequent hp n ρ [SigmaB0ModPForm.eq t₁ t₂, φ₁] [φ₂]).depth ≤ d_top)
    (hf_d : (pwTranslateModP hp n ρ φ₂).depth ≤ d_top)
    (h_congr : NumTerm.evalLen ρ (singleLen n) t₁ = NumTerm.evalLen ρ (singleLen n) t₂ →
      pwTranslateModP hp n ρ φ₁ = pwTranslateModP hp n ρ φ₂) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) d_top
        (pwModPSequent hp n ρ [SigmaB0ModPForm.eq t₁ t₂, φ₁] [φ₂]) //
      D.symbolSize ≤ (p + B) ^ (E_env * (seqSizeBound [SigmaB0ModPForm.eq t₁ t₂, φ₁] [φ₂] + 4)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let Γ := [SigmaB0ModPForm.eq t₁ t₂, φ₁]
  let Δ := [φ₂]
  have hsz_s := pwModPSequent_size_le_pow hp hB hE ρ hρ Γ Δ
  have hpos := Nat.pow_pos (a := K) (n := E_env * seqSizeBound Γ Δ) (by omega)
  have h_3 := const_mul_pow_le hK3 hE (by decide : 5 ≤ 3 ^ 4) (Nat.le_refl (K ^ (E_env * seqSizeBound Γ Δ)))
  by_cases heq : NumTerm.evalLen ρ (singleLen n) t₁ = NumTerm.evalLen ρ (singleLen n) t₂
  · have hm_eq := h_congr heq
    let f0 := pwTranslateModP hp n ρ φ₂
    let D_ax := AC0ModPFregeDerivation.axDeriv hp ([] : CNF n) f0
    have D_w := pwStructWrap (d₂ := d_top) (S₂ := pwModPSequent hp n ρ Γ Δ) hp
      (D_ax.weakenDepth hf_d)
      (fun z hz => by
        rw [List.mem_singleton.mp hz]; dsimp only [f0, Γ]; rw [← hm_eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact List.mem_singleton.mpr rfl)
      (Nat.max_le.mpr ⟨Nat.le_refl _, hd_s⟩)
    refine ⟨D_w.1, ?_⟩
    have hw : D_w.1.symbolSize = 2 * f0.size + 2 + (pwModPSequent hp n ρ Γ Δ).size :=
      D_w.2.trans (by rw [AC0ModPFregeDerivation.weakenDepth_symbolSize,
        AC0ModPFregeDerivation.axDeriv_symbolSize])
    have hf0_sz : f0.size ≤ (pwModPSequent hp n ρ Γ Δ).size := by
      dsimp only [f0, pwModPSequent, AC0ModPSequent.size, Γ, Δ]
      simp only [List.map_cons, List.map_nil, listSumSize_cons_pw, listSumSize_nil_pw]; omega
    dsimp only [K] at hsz_s h_3 hpos
    exact Nat.le_trans (by omega : D_w.1.symbolSize ≤ 5 * (p + B) ^ (E_env * seqSizeBound Γ Δ)) h_3
  · have hcf : pwTranslateModP hp n ρ (SigmaB0ModPForm.eq t₁ t₂) = AC0ModPCircuit.const false := by
      rw [pwTranslateModP.eq_1]; simp [heq]
    have D0 := emitFromConstFalse hp ([] : CNF n) (pwModPSequent hp n ρ Γ Δ).lhs (pwModPSequent hp n ρ Γ Δ).rhs
      (by dsimp only [pwModPSequent, Γ]; simp only [List.map_cons, hcf]; exact List.mem_cons_self)
    refine ⟨D0.1.weakenDepth hd_s, ?_⟩
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
    have h1 : D0.1.symbolSize ≤ (pwModPSequent hp n ρ Γ Δ).size + 4 := D0.2
    dsimp only [K] at hsz_s h_3 hpos
    exact Nat.le_trans h1 (Nat.le_trans (by omega) h_3)

private def pwStep_indFinish {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat)
    {Γ Δ : List (SigmaB0ModPForm p)} (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm p)
    (hfresh : (∀ γ ∈ Γ, γ.maxVar < x) ∧ ∀ δ ∈ Δ, δ.maxVar < x)
    (d₀ : V0ModPProof p Γ (φ.substNum x NumTerm.zero :: Δ))
    (d_step : V0ModPProof p (φ :: Γ) (φ.substNum x (NumTerm.var x |>.add NumTerm.one) :: Δ))
    (hk_le : NumTerm.evalLen ρ (singleLen n) t ≤ B ^ (E_env * t.polyExp))
    (D_loop : { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound (V0ModPProof.ind x t φ hfresh d₀ d_step))
        { lhs := Γ.map (pwTranslateModP hp n ρ),
          rhs := pwTranslateModP hp n (updateEnv ρ x (NumTerm.evalLen ρ (singleLen n) t)) φ ::
            Δ.map (pwTranslateModP hp n ρ) } //
      D.symbolSize ≤ (p + B) ^ (E_env * max (v0EnvMult d₀) (t.polyExp * v0EnvMult d_step) * (v0SizeExp d₀)) +
        NumTerm.evalLen ρ (singleLen n) t *
          (p + B) ^ (E_env * max (v0EnvMult d₀) (t.polyExp * v0EnvMult d_step) *
            (max (v0SizeExp d_step) (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 3) + 2)) }) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound (V0ModPProof.ind x t φ hfresh d₀ d_step))
        (pwModPSequent hp n ρ Γ (φ.substNum x t :: Δ)) //
      D.symbolSize ≤ (p + B) ^ (E_env * v0EnvMult (V0ModPProof.ind x t φ hfresh d₀ d_step) *
        v0SizeExp (V0ModPProof.ind x t φ hfresh d₀ d_step)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  let k := NumTerm.evalLen ρ (singleLen n) t
  let M_top := max (v0EnvMult d₀) (t.polyExp * v0EnvMult d_step)
  have hM_top : 1 ≤ M_top := Nat.le_trans (v0EnvMult_pos d₀) (Nat.le_max_left ..)
  refine ⟨castDeriv (by
    dsimp only [pwModPSequent]; simp only [List.map_cons, pwTranslateModP_substNum]) D_loop.1, ?_⟩
  rw [castDeriv_symbolSize, v0EnvMult.eq_36, v0SizeExp.eq_36]
  have hk_e : k ≤ K ^ (E_env * M_top * t.polyExp) :=
    Nat.le_trans hk_le (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_add_left B p) _)
      (nat_pow_mono (by omega) (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right E_env hM_top))))
  let e_step_max := max (v0SizeExp d_step) (φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 3)
  have h_prod : k * K ^ (E_env * M_top * (e_step_max + 2)) ≤
      K ^ (E_env * M_top * (t.polyExp + (e_step_max + 2))) := by
    have h1 := Nat.mul_le_mul_right (K ^ (E_env * M_top * (e_step_max + 2))) hk_e
    have hp : K ^ (E_env * M_top * t.polyExp) * K ^ (E_env * M_top * (e_step_max + 2)) =
        K ^ (E_env * M_top * (t.polyExp + (e_step_max + 2))) := by
      rw [← Nat.pow_add, ← Nat.mul_add]
    exact hp ▸ h1
  let U := max (v0SizeExp d_step) (φ.sizeExp + seqSizeBound Γ (SigmaB0ModPForm.substNum x t φ :: Δ) + 4)
  have h_exp_le : t.polyExp + (e_step_max + 2) ≤ t.polyExp * (U + 3) + 2 := by
    have htp_pos : 1 ≤ t.polyExp := numTerm_polyExp_pos t
    have h_seq_le : seqSizeBound Γ Δ ≤ seqSizeBound Γ (SigmaB0ModPForm.substNum x t φ :: Δ) := by
      dsimp only [seqSizeBound, seqMaxSizeExp, listMaxSizeExp, List.length_cons]
      have h1 : listMaxSizeExp Δ ≤
          max (SigmaB0ModPForm.substNum x t φ).sizeExp (listMaxSizeExp Δ) := Nat.le_max_right ..
      omega
    have h_a : v0SizeExp d_step ≤ t.polyExp * U :=
      Nat.le_trans (Nat.le_max_left ..) (Nat.le_mul_of_pos_left _ htp_pos)
    have h_b : φ.sizeExp * t.polyExp + seqSizeBound Γ Δ + 3 ≤ t.polyExp * U := by
      have h1 : φ.sizeExp + seqSizeBound Γ Δ + 4 ≤ U :=
        Nat.le_trans (by omega : φ.sizeExp + seqSizeBound Γ Δ + 4 ≤
          φ.sizeExp + seqSizeBound Γ (SigmaB0ModPForm.substNum x t φ :: Δ) + 4) (Nat.le_max_right ..)
      have h2 : t.polyExp * (φ.sizeExp + seqSizeBound Γ Δ + 4) ≤ t.polyExp * U :=
        Nat.mul_le_mul_left t.polyExp h1
      have h3 : seqSizeBound Γ Δ ≤ t.polyExp * seqSizeBound Γ Δ :=
        Nat.le_mul_of_pos_left _ htp_pos
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm t.polyExp φ.sizeExp] at h2
      omega
    have h_sm : e_step_max ≤ t.polyExp * U := Nat.max_le.mpr ⟨h_a, h_b⟩
    rw [Nat.mul_add]
    omega
  let e_fin := max (v0SizeExp d₀) (t.polyExp * (U + 3) + 2)
  have h_b0 : K ^ (E_env * M_top * v0SizeExp d₀) ≤ K ^ (E_env * M_top * e_fin) :=
    nat_pow_mono (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left ..))
  have h_bs : k * K ^ (E_env * M_top * (e_step_max + 2)) ≤ K ^ (E_env * M_top * e_fin) :=
    Nat.le_trans h_prod (nat_pow_mono (by omega)
      (Nat.mul_le_mul_left (E_env * M_top) (Nat.le_trans h_exp_le (Nat.le_max_right ..))))
  have h_two := const_mul_pow_le hK3 (Nat.mul_pos hE hM_top) (by decide : 2 ≤ 3 ^ 3)
    (Nat.le_refl (K ^ (E_env * M_top * e_fin)))
  exact Nat.le_trans D_loop.2 (Nat.le_trans (by omega : K ^ (E_env * M_top * v0SizeExp d₀) +
    k * K ^ (E_env * M_top * (e_step_max + 2)) ≤ 2 * K ^ (E_env * M_top * e_fin)) h_two)

private def pwStep_modPZeroEmpty {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (x : Nat) (φ : SigmaB0ModPForm p) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound (V0ModPProof.modPZeroEmpty x φ))
        (pwModPSequent hp n ρ [] [SigmaB0ModPForm.modP_zero x NumTerm.zero φ]) //
      D.symbolSize ≤ (p + B) ^ (E_env * v0EnvMult (V0ModPProof.modPZeroEmpty x φ) *
        v0SizeExp (V0ModPProof.modPZeroEmpty x φ)) } := by
  have hK3 : 3 ≤ p + B := by omega
  let D0 := AC0ModPFregeDerivation.ofStep hp ([] : CNF n) (.modPEmptyTrue (p := p) (n := n))
    (by simp [AC0ModPFregeStep.isValid])
  refine ⟨castDeriv (by
    dsimp only [pwModPSequent]
    simp only [List.map_nil, List.map_singleton, pwTranslateModP.eq_11, NumTerm.evalLen.eq_2]
    rfl) (D0.weakenDepth (by
      rw [v0DepthBound.eq_37]
      dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
      change max 0 (max 1 0) ≤ _; omega)), ?_⟩
  rw [castDeriv_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize, v0EnvMult.eq_37, v0SizeExp.eq_37]
  have hsz : D0.symbolSize = 3 := rfl
  rw [hsz]
  have hexp : 8 ≤ E_env * 1 * (seqSizeBound [] [SigmaB0ModPForm.modP_zero x NumTerm.zero φ] + 8) := by
    rw [Nat.mul_one]
    exact Nat.le_trans (Nat.le_add_left 8 _) (Nat.le_mul_of_pos_left _ hE)
  exact Nat.le_trans (by decide : 3 ≤ 3 ^ 8)
    (Nat.le_trans (nat_le_pow_of_le_three_pow hK3 (Nat.le_refl _)) (nat_pow_mono (by omega) hexp))

/-- **Complete Paris–Wilkie Compiler `compileV0ModPProof`:** compiles every `V0ModPProof p Γ Δ`
proof tree into a bounded-depth `AC⁰[p]`-Frege derivation of `pwModPSequent hp n ρ Γ Δ`,
with polynomial size `(p + B) ^ (E_env * v0EnvMult π * v0SizeExp π)` and depth `≤ v0DepthBound π`. -/
def compileV0ModPProof {p : Nat} (hp : 0 < p) {n B : Nat} (hB : n + 2 ≤ B)
    {Γ Δ : List (SigmaB0ModPForm p)} (π : V0ModPProof p Γ Δ)
    {E_env : Nat} (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env) :
    { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound π) (pwModPSequent hp n ρ Γ Δ) //
      D.symbolSize ≤ (p + B) ^ (E_env * v0EnvMult π * v0SizeExp π) } := by
  match π with
  | .ax φ => exact pwStep_ax hp hB hE ρ hρ φ
  | .weakL φ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_2 ..).symm (v0EnvMult.eq_2 ..).symm (v0SizeExp.eq_2 ..).symm
        (pwCompileStruct hp hB hE (v0EnvMult_pos d) ρ hρ (v0SizeExp d) h_ih.1 h_ih.2
          (fun z hz => List.mem_cons_of_mem _ hz) (fun z hz => hz))
  | .weakR φ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_3 ..).symm (v0EnvMult.eq_3 ..).symm (v0SizeExp.eq_3 ..).symm
        (pwCompileStruct hp hB hE (v0EnvMult_pos d) ρ hρ (v0SizeExp d) h_ih.1 h_ih.2
          (fun z hz => hz) (fun z hz => List.mem_cons_of_mem _ hz))
  | .contrL φ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_4 ..).symm (v0EnvMult.eq_4 ..).symm (v0SizeExp.eq_4 ..).symm
        (pwCompileStruct hp hB hE (v0EnvMult_pos d) ρ hρ (v0SizeExp d) h_ih.1 h_ih.2
          (fun _ hz => mem_contr_map _ hz) (fun z hz => hz))
  | .contrR φ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_5 ..).symm (v0EnvMult.eq_5 ..).symm (v0SizeExp.eq_5 ..).symm
        (pwCompileStruct hp hB hE (v0EnvMult_pos d) ρ hρ (v0SizeExp d) h_ih.1 h_ih.2
          (fun z hz => hz) (fun _ hz => mem_contr_map _ hz))
  | @V0ModPProof.exchL _ Γ₁ Γ₂ Δ φ ψ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_6 ..).symm (v0EnvMult.eq_6 ..).symm (v0SizeExp.eq_6 ..).symm
        (pwCompileStruct hp hB hE (v0EnvMult_pos d) ρ hρ (v0SizeExp d) h_ih.1 h_ih.2
          (fun _ hz => mem_exch_map _ hz) (fun z hz => hz))
  | @V0ModPProof.exchR _ Γ Δ₁ Δ₂ φ ψ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_7 ..).symm (v0EnvMult.eq_7 ..).symm (v0SizeExp.eq_7 ..).symm
        (pwCompileStruct hp hB hE (v0EnvMult_pos d) ρ hρ (v0SizeExp d) h_ih.1 h_ih.2
          (fun z hz => hz) (fun _ hz => mem_exch_map _ hz))
  | @V0ModPProof.cut _ Γ Δ φ d₁ d₂ =>
      exact pwStep_cut hp hB hE ρ hρ φ
        (compileV0ModPProof hp hB d₁ hE ρ hρ) (compileV0ModPProof hp hB d₂ hE ρ hρ)
  | .constFalseL => exact pwStep_const hp hB hE ρ true
  | .constTrueR => exact pwStep_const hp hB hE ρ false
  | @V0ModPProof.negL _ Γ Δ φ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_11 ..).symm (v0EnvMult.eq_11 ..).symm (v0SizeExp.eq_11 ..).symm
        (pwStep_neg hp hB hE ρ hρ true φ (v0EnvMult_pos d) h_ih)
  | @V0ModPProof.negR _ Γ Δ φ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_12 ..).symm (v0EnvMult.eq_12 ..).symm (v0SizeExp.eq_12 ..).symm
        (pwStep_neg hp hB hE ρ hρ false φ (v0EnvMult_pos d) h_ih)
  | @V0ModPProof.andL₁ _ Γ Δ φ ψ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_13 ..).symm (v0EnvMult.eq_13 ..).symm (v0SizeExp.eq_13 ..).symm
        (pwStep_proj hp hB hE ρ hρ true false φ ψ (v0EnvMult_pos d) h_ih)
  | @V0ModPProof.andL₂ _ Γ Δ φ ψ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_14 ..).symm (v0EnvMult.eq_14 ..).symm (v0SizeExp.eq_14 ..).symm
        (pwStep_proj hp hB hE ρ hρ true true φ ψ (v0EnvMult_pos d) h_ih)
  | @V0ModPProof.andR _ Γ Δ φ ψ d₁ d₂ =>
      have h1 := compileV0ModPProof hp hB d₁ hE ρ hρ
      have h2 := compileV0ModPProof hp hB d₂ hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_15 ..).symm (v0EnvMult.eq_15 ..).symm (v0SizeExp.eq_15 ..).symm
        (pwStep_pair hp hB hE ρ hρ true φ ψ (v0EnvMult_pos d₁) (v0EnvMult_pos d₂) h1 h2)
  | @V0ModPProof.orL _ Γ Δ φ ψ d₁ d₂ =>
      have h1 := compileV0ModPProof hp hB d₁ hE ρ hρ
      have h2 := compileV0ModPProof hp hB d₂ hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_16 ..).symm (v0EnvMult.eq_16 ..).symm (v0SizeExp.eq_16 ..).symm
        (pwStep_pair hp hB hE ρ hρ false φ ψ (v0EnvMult_pos d₁) (v0EnvMult_pos d₂) h1 h2)
  | @V0ModPProof.orR₁ _ Γ Δ φ ψ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_17 ..).symm (v0EnvMult.eq_17 ..).symm (v0SizeExp.eq_17 ..).symm
        (pwStep_proj hp hB hE ρ hρ false false φ ψ (v0EnvMult_pos d) h_ih)
  | @V0ModPProof.orR₂ _ Γ Δ φ ψ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_18 ..).symm (v0EnvMult.eq_18 ..).symm (v0SizeExp.eq_18 ..).symm
        (pwStep_proj hp hB hE ρ hρ false true φ ψ (v0EnvMult_pos d) h_ih)
  | @V0ModPProof.bAllL _ Γ Δ x b s φ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_19 ..).symm (v0EnvMult.eq_19 ..).symm (v0SizeExp.eq_19 ..).symm
        (pwStep_bQuantInst hp hB hE ρ hρ true x b s φ (v0EnvMult_pos d) h_ih)
  | @V0ModPProof.bAllR _ Γ Δ x b φ hfresh d =>
      have hres := compileBQuant hp hB hE ρ hρ true x b φ Γ Δ hfresh (v0EnvMult d) (v0SizeExp d) (v0EnvMult_pos d)
        (d := v0DepthBound (V0ModPProof.bAllR x b φ hfresh d))
        (by rw [v0DepthBound.eq_20]; exact Nat.le_max_left ..) (fun i hi => by
          have h_sub := compileV0ModPProof hp hB d (Nat.mul_pos hE (numTerm_polyExp_pos b)) (updateEnv ρ x i)
            (updateEnv_pow_le (by omega) (numTerm_polyExp_pos b) ρ hρ x
              (Nat.le_trans (Nat.le_of_lt hi) (numTerm_evalLen_le_pow hB hE ρ hρ b)))
          refine ⟨h_sub.1.weakenDepth (by rw [v0DepthBound.eq_20]; exact Nat.le_max_right ..), ?_⟩
          rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, ← Nat.mul_assoc]; exact h_sub.2)
      exact pwDerivCast rfl (v0EnvMult.eq_20 ..).symm (v0SizeExp.eq_20 ..).symm hres
  | @V0ModPProof.bExL _ Γ Δ x b φ hfresh d =>
      have hres := compileBQuant hp hB hE ρ hρ false x b φ Γ Δ hfresh (v0EnvMult d) (v0SizeExp d) (v0EnvMult_pos d)
        (d := v0DepthBound (V0ModPProof.bExL x b φ hfresh d))
        (by rw [v0DepthBound.eq_21]; exact Nat.le_max_left ..) (fun i hi => by
          have h_sub := compileV0ModPProof hp hB d (Nat.mul_pos hE (numTerm_polyExp_pos b)) (updateEnv ρ x i)
            (updateEnv_pow_le (by omega) (numTerm_polyExp_pos b) ρ hρ x
              (Nat.le_trans (Nat.le_of_lt hi) (numTerm_evalLen_le_pow hB hE ρ hρ b)))
          refine ⟨h_sub.1.weakenDepth (by rw [v0DepthBound.eq_21]; exact Nat.le_max_right ..), ?_⟩
          rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, ← Nat.mul_assoc]; exact h_sub.2)
      exact pwDerivCast rfl (v0EnvMult.eq_21 ..).symm (v0SizeExp.eq_21 ..).symm hres
  | @V0ModPProof.bExR _ Γ Δ x b s φ d =>
      have h_ih := compileV0ModPProof hp hB d hE ρ hρ
      exact pwDerivCast (v0DepthBound.eq_22 ..).symm (v0EnvMult.eq_22 ..).symm (v0SizeExp.eq_22 ..).symm
        (pwStep_bQuantInst hp hB hE ρ hρ false x b s φ (v0EnvMult_pos d) h_ih)
  | .basicAddZero t =>
      exact pwDerivCast (v0DepthBound.eq_23 t).symm (v0EnvMult.eq_23 t).symm (v0SizeExp.eq_23 t).symm
        (compileBasicArithRhs1 hp hB hE ρ hρ (t.add NumTerm.zero) t (Nat.le_refl _) fun ρ' L => by
          rw [NumTerm.evalLen.eq_5, NumTerm.evalLen.eq_2, Nat.add_zero])
  | .basicAddSucc t₁ t₂ =>
      exact pwDerivCast (v0DepthBound.eq_24 t₁ t₂).symm (v0EnvMult.eq_24 t₁ t₂).symm (v0SizeExp.eq_24 t₁ t₂).symm
        (compileBasicArithRhs1 hp hB hE ρ hρ (t₁.add (t₂.add NumTerm.one)) ((t₁.add t₂).add NumTerm.one)
          (Nat.le_refl _) fun ρ' L => by
            simp only [NumTerm.evalLen.eq_5, NumTerm.evalLen.eq_3, Nat.add_assoc])
  | .basicMulZero t =>
      exact pwDerivCast (v0DepthBound.eq_25 t).symm (v0EnvMult.eq_25 t).symm (v0SizeExp.eq_25 t).symm
        (compileBasicArithRhs1 hp hB hE ρ hρ (t.mul NumTerm.zero) NumTerm.zero (Nat.le_refl _) fun ρ' L => by
          rw [NumTerm.evalLen.eq_6, NumTerm.evalLen.eq_2, Nat.mul_zero])
  | .basicMulSucc t₁ t₂ =>
      exact pwDerivCast (v0DepthBound.eq_26 t₁ t₂).symm (v0EnvMult.eq_26 t₁ t₂).symm (v0SizeExp.eq_26 t₁ t₂).symm
        (compileBasicArithRhs1 hp hB hE ρ hρ (t₁.mul (t₂.add NumTerm.one)) ((t₁.mul t₂).add t₁)
          (Nat.le_refl _) fun ρ' L => by
            simp only [NumTerm.evalLen.eq_6, NumTerm.evalLen.eq_5, NumTerm.evalLen.eq_3,
              Nat.mul_add, Nat.mul_one])
  | .basicLtZero t =>
      exact pwDerivCast (v0DepthBound.eq_27 t).symm (v0EnvMult.eq_27 t).symm (v0SizeExp.eq_27 t).symm
        (compileBasicArith hp hB hE ρ hρ [SigmaB0ModPForm.lt t NumTerm.zero] []
          (fun φ hφ => by rw [List.append_nil, List.mem_singleton] at hφ; subst hφ; rfl)
          (fun ρ' L hΓ => by
            have := hΓ _ List.mem_cons_self
            dsimp only [satModPArithAtom] at this
            rw [NumTerm.evalLen.eq_2, decide_eq_true_eq] at this; exact absurd this (Nat.not_lt_zero _))
          (Nat.le_refl _))
  | .basicLtSucc t₁ t₂ => exact pwStep_basicLtSucc hp hB hE ρ t₁ t₂
  | .basicLeIff t₁ t₂ => exact pwStep_basicLeIff hp hB hE ρ t₁ t₂
  | .basicEqRefl t =>
      exact pwDerivCast (v0DepthBound.eq_30 t).symm (v0EnvMult.eq_30 t).symm (v0SizeExp.eq_30 t).symm
        (compileBasicArithRhs1 hp hB hE ρ hρ t t (Nat.le_refl _) fun _ _ => rfl)
  | .basicEqSymm t₁ t₂ =>
      exact pwDerivCast (v0DepthBound.eq_31 t₁ t₂).symm (v0EnvMult.eq_31 t₁ t₂).symm (v0SizeExp.eq_31 t₁ t₂).symm
        (compileBasicArith hp hB hE ρ hρ [SigmaB0ModPForm.eq t₁ t₂] [SigmaB0ModPForm.eq t₂ t₁]
          (fun φ hφ => by
            rw [List.mem_append, List.mem_singleton, List.mem_singleton] at hφ
            rcases hφ with rfl | rfl <;> rfl)
          (fun ρ' L hΓ => ⟨_, List.mem_singleton.mpr rfl, by
            have := hΓ _ List.mem_cons_self
            dsimp only [satModPArithAtom] at this ⊢
            rw [decide_eq_true_eq] at this ⊢; exact this.symm⟩)
          (Nat.le_refl _))
  | .basicEqTrans t₁ t₂ t₃ =>
      exact pwDerivCast (v0DepthBound.eq_32 t₁ t₂ t₃).symm (v0EnvMult.eq_32 t₁ t₂ t₃).symm
        (v0SizeExp.eq_32 t₁ t₂ t₃).symm
        (compileBasicArith hp hB hE ρ hρ
          [SigmaB0ModPForm.eq t₁ t₂, SigmaB0ModPForm.eq t₂ t₃] [SigmaB0ModPForm.eq t₁ t₃]
          (fun φ hφ => by
            simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hφ
            rcases hφ with (rfl | rfl) | rfl <;> rfl)
          (fun ρ' L hΓ => ⟨_, List.mem_singleton.mpr rfl, by
            have h1 := hΓ _ List.mem_cons_self
            have h2 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [satModPArithAtom] at h1 h2 ⊢
            rw [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2⟩) (Nat.le_refl _))
  | .basicMemLtLen t X => exact pwStep_basicMemLtLen hp hB hE ρ hρ t X
  | .basicMemCong t₁ t₂ X =>
      let Γ₁ : List (SigmaB0ModPForm p) := [SigmaB0ModPForm.eq t₁ t₂, SigmaB0ModPForm.mem t₁ X]
      let Δ₁ : List (SigmaB0ModPForm p) := [SigmaB0ModPForm.mem t₂ X]
      have hres := pwStep_congCore hp hB hE ρ hρ t₁ t₂ (SigmaB0ModPForm.mem t₁ X) (SigmaB0ModPForm.mem t₂ X)
        (pwModPSequent_depth_le hp n ρ Γ₁ Δ₁)
        (Nat.le_trans (pwTranslateModP_depth_le hp n (SigmaB0ModPForm.mem t₂ X) ρ) (Nat.zero_le _))
        (fun heq => by rw [pwTranslateModP.eq_4, pwTranslateModP.eq_4, heq])
      exact pwDerivCast (v0DepthBound.eq_34 ..).symm (v0EnvMult.eq_34 ..).symm (v0SizeExp.eq_34 ..).symm
        ⟨hres.1, Nat.le_trans hres.2 (by rw [Nat.mul_one])⟩
  | @V0ModPProof.basicArith _ Γ' Δ' hatoms hvalid =>
      exact pwDerivCast (v0DepthBound.eq_35 ..).symm (v0EnvMult.eq_35 ..).symm (v0SizeExp.eq_35 ..).symm
        (compileBasicArith hp hB hE ρ hρ Γ' Δ' hatoms hvalid (Nat.le_refl _))
  | @V0ModPProof.ind _ Γ Δ x t φ hfresh d₀ d_step =>
      have hk_le := numTerm_evalLen_le_pow hB hE ρ hρ t
      let M_top := max (v0EnvMult d₀) (t.polyExp * v0EnvMult d_step)
      have hM_top : 1 ≤ M_top := Nat.le_trans (v0EnvMult_pos d₀) (Nat.le_max_left ..)
      have hd_φ : φ.qdepth ≤ v0DepthBound (V0ModPProof.ind x t φ hfresh d₀ d_step) := by
        have hq : φ.qdepth = (SigmaB0ModPForm.substNum x t φ).qdepth := (qdepth_substNum x t φ).symm
        have hle : (SigmaB0ModPForm.substNum x t φ).qdepth ≤
            seqMaxQDepth Γ (SigmaB0ModPForm.substNum x t φ :: Δ) := by
          dsimp only [seqMaxQDepth, listMaxQDepth]; omega
        rw [v0DepthBound.eq_36]; omega
      let D_loop := compileIndLoop hp hB hE ρ hρ x t φ Γ Δ hfresh M_top
        (v0SizeExp d₀) (v0SizeExp d_step) hM_top hk_le
        (by rw [v0DepthBound.eq_36]; exact Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_max_left ..)) hd_φ
        (by
          have h0 := compileV0ModPProof hp hB d₀ hE ρ hρ
          refine ⟨h0.1.weakenDepth (by
            rw [v0DepthBound.eq_36]; exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)), ?_⟩
          rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
          exact Nat.le_trans h0.2 (nat_pow_mono (by omega)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left E_env (Nat.le_max_left ..)))))
        (fun i hi => by
          have h_up := updateEnv_pow_le (by omega) (numTerm_polyExp_pos t) ρ hρ x
            (Nat.le_trans (Nat.le_of_lt hi) hk_le)
          have hs := compileV0ModPProof hp hB d_step (Nat.mul_pos hE (numTerm_polyExp_pos t))
            (updateEnv ρ x i) h_up
          refine ⟨hs.1.weakenDepth (by
            rw [v0DepthBound.eq_36]; exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)), ?_⟩
          rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
          have hmul : E_env * t.polyExp * v0EnvMult d_step * v0SizeExp d_step ≤
              E_env * M_top * v0SizeExp d_step := by
            rw [Nat.mul_assoc E_env t.polyExp (v0EnvMult d_step)]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left E_env (Nat.le_max_right ..))
          exact Nat.le_trans hs.2 (nat_pow_mono (by omega) hmul))
        (NumTerm.evalLen ρ (singleLen n) t) (Nat.le_refl _)
      exact pwStep_indFinish hp hB hE ρ x t φ hfresh d₀ d_step hk_le D_loop
  | .modPZeroEmpty x φ => exact pwStep_modPZeroEmpty hp hB hE ρ x φ
  | .modPZeroStepFalse x t φ =>
      have hres := compileModPZeroStepFalse hp hB hE ρ hρ x t φ (Nat.le_refl _)
      exact pwDerivCast (by rw [v0DepthBound.eq_38, Nat.add_comm]) (v0EnvMult.eq_38 x t φ).symm
        (v0SizeExp.eq_38 x t φ).symm ⟨hres.1, Nat.le_trans hres.2 (by rw [Nat.mul_one])⟩
  | .modPZeroCong x t₁ t₂ φ =>
      let Γ₁ : List (SigmaB0ModPForm p) := [SigmaB0ModPForm.eq t₁ t₂, SigmaB0ModPForm.modP_zero x t₁ φ]
      let Δ₁ : List (SigmaB0ModPForm p) := [SigmaB0ModPForm.modP_zero x t₂ φ]
      have hq : (SigmaB0ModPForm.modP_zero x t₂ φ).qdepth ≤ seqMaxQDepth Γ₁ Δ₁ := by
        simp only [seqMaxQDepth, listMaxQDepth, Γ₁, Δ₁]
        exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hres := pwStep_congCore hp hB hE ρ hρ t₁ t₂
        (SigmaB0ModPForm.modP_zero x t₁ φ) (SigmaB0ModPForm.modP_zero x t₂ φ)
        (Nat.le_trans (pwModPSequent_depth_le hp n ρ Γ₁ Δ₁) (Nat.le_add_right (seqMaxQDepth Γ₁ Δ₁) 3))
        (Nat.le_trans (Nat.le_trans (pwTranslateModP_depth_le hp n (SigmaB0ModPForm.modP_zero x t₂ φ) ρ) hq)
          (Nat.le_add_right (seqMaxQDepth Γ₁ Δ₁) 3))
        (fun heq => by rw [pwTranslateModP.eq_11, pwTranslateModP.eq_11, heq])
      exact pwDerivCast (v0DepthBound.eq_39 ..).symm (v0EnvMult.eq_39 ..).symm (v0SizeExp.eq_39 ..).symm
        ⟨hres.1, Nat.le_trans hres.2 (by rw [Nat.mul_one])⟩
  | .modPZeroExt x t φ ψ =>
      have hres := compileModPZeroExt hp hB hE ρ hρ x t φ ψ (Nat.le_refl _)
      exact pwDerivCast (v0DepthBound.eq_40 x t φ ψ).symm (v0EnvMult.eq_40 x t φ ψ).symm
        (v0SizeExp.eq_40 x t φ ψ).symm ⟨hres.1, Nat.le_trans hres.2 (by rw [Nat.mul_one])⟩
  | .modPZeroPeriod x t φ ht =>
      have hres := compileModPZeroPeriod hp hB hE ρ hρ x t φ ht (Nat.le_refl _)
      exact pwDerivCast (v0DepthBound.eq_41 x t φ ht).symm (v0EnvMult.eq_41 x t φ ht).symm
        (v0SizeExp.eq_41 x t φ ht).symm ⟨hres.1, Nat.le_trans hres.2 (by rw [Nat.mul_one])⟩

/-- Empty-word specialization: translating an empty `V0ModPProof p [] [φ]` gives a bounded-depth
polynomial-size `AC⁰[p]`-Frege derivation of `⟦φ⟧_n`. -/
def v0ModP_translates_to_ac0ModPFrege {p : Nat} (hp : 0 < p)
    {φ : SigmaB0ModPForm p} (π : V0ModPProof p [] [φ]) :
    ∀ n : Nat,
      { D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound π)
          { lhs := [], rhs := [pwTranslateModP hp n (fun _ => 0) φ] } //
        D.symbolSize ≤ (p + n + 2) ^ (v0EnvMult π * v0SizeExp π) } := fun n => by
  have hres := compileV0ModPProof hp (n := n) (B := n + 2) (Nat.le_refl _) π (E_env := 1)
    (Nat.le_refl 1) (fun _ => 0) (fun _ => Nat.zero_le _)
  refine ⟨castDeriv (by dsimp only [pwModPSequent]; simp) hres.1, ?_⟩
  rw [castDeriv_symbolSize]
  exact Nat.le_trans hres.2 (le_of_eq (by rw [← Nat.add_assoc p n 2, Nat.one_mul]))

/-- Soundness of `pwTranslateModP` via the compiled `AC⁰[p]`-Frege derivation:
if `V0ModPProof p [] [φ]`, then `pwTranslateModP hp n (fun _ => 0) φ` evaluates to `true`
under every word assignment `a : Fin n → Bool`. -/
theorem pwModP_sound_from_frege {p : Nat} (hp : 0 < p) {φ : SigmaB0ModPForm p}
    (π : V0ModPProof p [] [φ]) (n : Nat) (a : Fin n → Bool) :
    (pwTranslateModP hp n (fun _ => 0) φ).eval a = true := by
  have hD := v0ModP_translates_to_ac0ModPFrege hp π n
  have hs := ac0ModPFrege_sound hD.1 a (by simp [CNF.eval])
  dsimp only [AC0ModPSequent.eval] at hs
  simpa using hs

/-- Lower-bound contrapositive: if for every depth `d` and exponent `k`, some `n` lacks an
`AC⁰[p]`-Frege derivation of `⟦φ⟧_n` of size `≤ (p + n + 2)^k`, then `V0ModPProof p [] [φ]` is empty. -/
theorem ac0ModP_lower_bound_implies_v0ModP_unprovable {p : Nat} (hp : 0 < p)
    {φ : SigmaB0ModPForm p}
    (hlb : ∀ d k : Nat, ∃ n : Nat,
      ∀ D : AC0ModPFregeDerivation p hp ([] : CNF n) d
          { lhs := [], rhs := [pwTranslateModP hp n (fun _ => 0) φ] },
        (p + n + 2) ^ k < D.symbolSize) :
    IsEmpty (V0ModPProof p [] [φ]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨n, hn⟩ := hlb (v0DepthBound π) (v0EnvMult π * v0SizeExp π)
  have hD := v0ModP_translates_to_ac0ModPFrege hp π n
  exact Nat.not_le_of_lt (hn hD.1) hD.2

/-! ## Section 1: Distinct-Prime `p ≠ q` Smolensky Barriers & Modular Pairwise Incomparability -/

/-- Canonical depth-`1` size-`(n + 1)` `AC⁰[q]` formula computing `MOD_q(x) = [hw(x) ≡ 0 (mod q)]`. -/
def modQGateFormula (q n : Nat) (hq : 0 < q) : AC0ModPFormula q n :=
  AC0ModPCircuit.modPGate ⟨0, hq⟩ ((List.finRange n).map AC0ModPCircuit.var)

/-- `modQGateFormula q n hq` has circuit depth `1`. -/
theorem modQGateFormula_depth (q n : Nat) (hq : 0 < q) :
    (modQGateFormula q n hq).depth = 1 := by
  dsimp only [modQGateFormula, AC0ModPCircuit.depth]
  have hzero : AC0ModPCircuit.depth.listMaxDepth ((List.finRange n).map (AC0ModPCircuit.var (p := q))) = 0 := by
    induction List.finRange n with
    | nil => rfl
    | cons _ _ ih => simp [AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, ih]
  rw [hzero]

/-- `modQGateFormula q n hq` has circuit size `n + 1`. -/
theorem modQGateFormula_size (q n : Nat) (hq : 0 < q) :
    (modQGateFormula q n hq).size = n + 1 := by
  dsimp only [modQGateFormula, AC0ModPCircuit.size]
  have hsum : AC0ModPCircuit.size.listSumSize ((List.finRange n).map (AC0ModPCircuit.var (p := q))) = n := by
    calc AC0ModPCircuit.size.listSumSize ((List.finRange n).map (AC0ModPCircuit.var (p := q)))
        = ((List.finRange n).map (AC0ModPCircuit.var (p := q))).length := by
            induction List.finRange n with
            | nil => rfl
            | cons _ _ ih => simp [AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, ih, Nat.add_comm]
      _ = n := by rw [List.length_map, List.length_finRange]
  rw [hsum, Nat.add_comm]

/-- `modQGateFormula q n hq` computes `modQFin q n` on every Boolean assignment `x : Fin n → Bool`. -/
theorem ac0ModQ_formula_computes_modQFin (q n : Nat) (hq : 0 < q) (x : Fin n → Bool) :
    (modQGateFormula q n hq).eval x = modQFin q n x := by
  dsimp only [modQGateFormula, AC0ModPCircuit.eval, modQFin]
  rw [AC0ModPCircuit.evalListCount_eq]
  have hcnt : ((List.finRange n).map (AC0ModPCircuit.var (p := q))).countP (fun c => c.eval x) =
      hammingWeight x := by
    rw [List.countP_map]
    have hcomp : ((fun c : AC0ModPCircuit q n => c.eval x) ∘ AC0ModPCircuit.var) = x :=
      funext fun _ => rfl
    rw [hcomp, List.countP_eq_length_filter]
    have hnd : ((List.finRange n).filter (fun i => x i)).Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    dsimp only [hammingWeight]
    congr 1
    ext i
    simp [List.mem_filter, List.mem_finRange]
  rw [hcnt]

/-- **Smolensky `AC⁰[p]` Circuit-Evaluation Barrier (`p ≠ q`):**
no constant-depth, polynomial-size `AC⁰[p]` circuit family computes `modQFin q`. -/
theorem smolensky_ac0ModP_circuit_eval_barrier {p q : Nat} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (d k : Nat)
    (C : (n : Nat) → AC0ModPCircuit p n)
    (hdepth : ∀ n, (C n).depth ≤ d)
    (hsize : ∀ n, (C n).size ≤ (n + 2) ^ k) :
    ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x :=
  modQ_not_in_ac0ModP hq hne d k C hdepth hsize

/-- **Smolensky Exponential Interpolant Lower Bound (`p ≠ q`):**
any depth-`d` `AC⁰[p]` circuit/interpolant computing `modQFin q (n + q)` requires size `> p^r / (4q)`
whenever `4 * (2 * (r * (p - 1))^d + 1)^2 < n`. -/
theorem ac0ModP_interpolant_exp_lower_bound {p q n d r S : Nat} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (hr : 1 ≤ r)
    (hn : 4 * (2 * (r * (p - 1)) ^ d + 1) ^ 2 < n)
    (C : AC0ModPCircuit p (n + q)) (hdepth : C.depth ≤ d) (hsize : C.size ≤ S)
    (hcomp : ∀ z : Fin (n + q) → Bool, C.eval z = modQFin q (n + q) z) :
    p ^ r < 4 * q * S :=
  modQ_ac0ModP_exp_lower_bound hq hne hr hn C hdepth hsize hcomp

/-- Explicit polynomial-size (`O(q^4 · (q·m+1)^4)`) depth-`d` (`1 ≤ d`) `AC⁰[q]`-Frege refutations
of both cyclic `MOD_q` Tseitin and cyclic `MOD_q` partition contradictions (`q ≥ 2`). -/
def ac0ModQFrege_poly_refutes_modQ {q m d : Nat} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    { π : AC0ModPFregeRefutation (p := q) (by omega)
        (modPTseitinCNF (by omega) (cyclicModPHypergraph q m (by omega))
          (cyclicModPCharge q m (by omega))) d //
      π.symbolSize ≤ (q * m + 1) * (2 ^ (q + 1) * (32 * (q + 4) ^ 2)) +
        6000 * q ^ 3 * (q * (q * m + 1) + (q * m + 1) * q + (q * m + 1) + q + 12) ^ 4 } ×
    { π : AC0ModPFregeRefutation (p := q) (by omega)
        (modPPartitionCNF (cycleModPPartitionSpec q m (by omega))) d //
      π.symbolSize ≤ (q * m + 1) * (500 * q * q * (q + 12) ^ 3) +
        6000 * q ^ 3 * (q * (q * m + 1) + (q * m + 1) * q + (q * m + 1) + q + 12) ^ 4 } :=
  ⟨cyclicModPTseitin_ac0ModPFrege_poly_refutation hq hd,
   cycleModPPartition_ac0ModPFrege_poly_refutation hq hd⟩

/-- **`V⁰[p]` vs. `MOD_q` Bounded-Arithmetic Reflection & Incomparability (`p ≠ q` Distinct Primes):**
bundles (1) `AC⁰[p]`-Frege polynomial lower bound implies `V⁰[p]` unprovability via Paris–Wilkie,
(2) Smolensky `AC⁰[p]` barrier against `MOD_q`, (3) `V⁰[p]` unprovability of `MOD_q` comprehension,
(4) direct `V⁰[q]` witnessing of `MOD_q`, and (5) explicit polynomial `AC⁰[q]`-Frege refutations
of cyclic `MOD_q` Tseitin and Partition contradictions. -/
theorem v0ModP_modQ_reflection_and_incomparability (p q : Nat) [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) :
    (∀ (φ : SigmaB0ModPForm p),
      (∀ d k : Nat, ∃ n : Nat,
        ∀ D : AC0ModPFregeDerivation p (Fact.out : p.Prime).pos ([] : CNF n) d
            { lhs := [], rhs := [pwTranslateModP (Fact.out : p.Prime).pos n (fun _ => 0) φ] },
          (p + n + 2) ^ k < D.symbolSize) →
      IsEmpty (V0ModPProof p [] [φ])) ∧
    (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
    IsEmpty (V0ModPSigmaB1Proof p [] []
      [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
    (∀ w : Word,
      let y := (modQPrefixStrDef q).eval (fun _ => 0) (singleStr w)
      y.length = q * w.length ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm q) = true) ∧
    (∀ m d : Nat, 1 ≤ d →
      Nonempty (AC0ModPFregeRefutation (p := q) hq.pos
        (modPTseitinCNF hq.pos (cyclicModPHypergraph q m hq.pos)
          (cyclicModPCharge q m hq.pos)) d) ∧
      Nonempty (AC0ModPFregeRefutation (p := q) hq.pos
        (modPPartitionCNF (cycleModPPartitionSpec q m hq.pos)) d)) :=
  ⟨fun _ hlb => ac0ModP_lower_bound_implies_v0ModP_unprovable (Fact.out : p.Prime).pos hlb,
   fun d k C hd hs => modQ_not_in_ac0ModP hq hne d k C hd hs,
   v0_modp_cannot_prove_modq_comprehension p q hq hne,
   v0_modq_witnesses_modq_prefix hq.two_le,
   fun _ _ hd =>
     ⟨⟨(cyclicModPTseitin_ac0ModPFrege_poly_refutation hq.two_le hd).1⟩,
      ⟨(cycleModPPartition_ac0ModPFrege_poly_refutation hq.two_le hd).1⟩⟩⟩

/-- **Prime-Modular `AC⁰[p]` vs. `AC⁰[q]` Pairwise Incomparability (`p ≠ q` Distinct Primes):**
every prime `q` computes `MOD_q` in depth `1`, witnesses `MOD_q` in `V⁰[q]`, and refutes cyclic
`MOD_q` Tseitin and Partition contradictions in polynomial size inside `AC⁰[q]`-Frege, whereas
constant-depth polynomial-size `AC⁰[p]` circuits cannot evaluate `MOD_q` and `V⁰[p]` cannot prove
`MOD_q` comprehension — and symmetrically with `p` and `q` swapped. -/
theorem modP_modQ_pairwise_incomparability (p q : Nat) [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) :
    (∀ n x, (modQGateFormula q n hq.pos).eval x = modQFin q n x) ∧
    (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
    IsEmpty (V0ModPSigmaB1Proof p [] []
      [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
    (∀ m d : Nat, 1 ≤ d →
      Nonempty (AC0ModPFregeRefutation (p := q) hq.pos
        (modPTseitinCNF hq.pos (cyclicModPHypergraph q m hq.pos)
          (cyclicModPCharge q m hq.pos)) d)) ∧
    (∀ n x, (modQGateFormula p n (Fact.out : p.Prime).pos).eval x = modQFin p n x) ∧
    (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit q n),
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin p n x) ∧
    IsEmpty (V0ModPSigmaB1Proof q [] []
      [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP q (isModQPrefixForm p))]) ∧
    (∀ m d : Nat, 1 ≤ d →
      Nonempty (AC0ModPFregeRefutation (p := p) (Fact.out : p.Prime).pos
        (modPTseitinCNF (Fact.out : p.Prime).pos (cyclicModPHypergraph p m (Fact.out : p.Prime).pos)
          (cyclicModPCharge p m (Fact.out : p.Prime).pos)) d)) := by
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨fun n x => ac0ModQ_formula_computes_modQFin q n hq.pos x,
    fun d k C hd hs => modQ_not_in_ac0ModP hq hne d k C hd hs,
    v0_modp_cannot_prove_modq_comprehension p q hq hne,
    fun _ _ hd => ⟨(cyclicModPTseitin_ac0ModPFrege_poly_refutation hq.two_le hd).1⟩,
    fun n x => ac0ModQ_formula_computes_modQFin p n (Fact.out : p.Prime).pos x,
    fun d k C hd hs => modQ_not_in_ac0ModP (Fact.out : p.Prime) hne.symm d k C hd hs,
    v0_modp_cannot_prove_modq_comprehension q p Fact.out hne.symm,
    fun _ _ hd => ⟨(cyclicModPTseitin_ac0ModPFrege_poly_refutation (Fact.out : p.Prime).two_le hd).1⟩⟩

end PNP.ModularFregeSeparations
