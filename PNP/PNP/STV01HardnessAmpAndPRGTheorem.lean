/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.STV01ReedSolomonListDecodingCore
import PNP.STV01ReedMullerLocalListDecCore
import PNP.HardnessVsRandomnessNW
import PNP.BFNWLowDegreeExtensionCore
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring

/-!
# STV01 Hardness Amplification Without the XOR Lemma and Optimal PRG Derandomization

This module formalizes Theorems 1–3 of
Madhu Sudan, Luca Trevisan, and Salil Vadhan, *Pseudorandom Generators without the XOR Lemma*
(Journal of Computer and System Sciences 62(2):236–266, 2001; preliminary STOC 1999):
composing Reed–Muller local list decoding with Hadamard / Goldreich–Levin local list decoding
to amplify worst-case Boolean circuit hardness directly to `(1/2 + ε)`-average-case hardness
for `B2Circuit`s—completely bypassing Yao's XOR Lemma—and plugging directly into the
Nisan–Wigderson PRG (`PNP.HardnessVsRandomnessNW`) to obtain `O(log s)`-seed PRGs and
promise-`BPP` circuit derandomization from worst-case exponential circuit lower bounds.

## Main results

1. **Hadamard code and Goldreich–Levin local list decoding (`Section 1`):**
   - Formalizes `hadamardBit`, pairwise-independent subspace sampling (`glVec`, `glBit`), and
     the Goldreich–Levin majority decoder (`glDecodeBit`, `glDecodeVec`).
   - Proves exact finite-sum Chebyshev concentration (`goldreich_levin_bit_chebyshev`) and
     pigeonhole advice existence (`goldreich_levin_exists_fixed_advice`): any Boolean predictor
     having `1/2 + 1/invEps` agreement with `hadamardBit (enc z) w` yields a single fixed advice
     `(rs, σ)` recovering `enc z` on at least `1 / (4 * invEps * 2^t)` of `z` with
     `2^t = O(k * invEps^2)`.
2. **Subcube low-degree extension, Reed–Muller ∘ Hadamard encoding, and quotient fixing (`Section 2`):**
   - Generalizes `BFNWLowDegreeExtensionCore.lde` to `ldeH`: an `m`-variate polynomial of total
     degree `≤ m * (2^r - 1)` over `ZMod p` extending `f : (Fin (m * r) → Bool) → Bool` over
     the subcube `{0, ..., 2^r - 1}^m` (recovering multilinear `lde` at `r = 1` and enabling
     `m = O(1)` with `O(log s)` input length for `O(log s)`-seed PRGs).
   - Defines `stv01Enc` and proves `quotient_fixing_exists`: fixing one constant quotient vector
     `q_vec` removes modular wrap-around bias when `4 * m * p * invEps ≤ 2^b`.
3. **Straight-line `B2Circuit` synthesis (`Section 3`):**
   - Compiles arbitrary straight-line field programs (`FProg p`) over `ZMod p` directly into
     well-formed `PNP.NearMaxCircuitAndLinearBounds.B2Circuit`s with exact semantic preservation
     and explicit polynomial gate count (`compileFProg_spec`), instantiating Gauss–Jordan kernel
     solving, Hensel lifting, Lagrange self-correction, majority voting, and Goldreich–Levin
     into a genuine `B2Circuit` computing `f` everywhere on `{0,1}^{m * r}`.
4. **STV01 Worst-Case to Average-Case Amplification and Optimal PRG Derandomization (`Section 4`):**
   - Proves `stv01_worst_to_avg_hardness_amp`: worst-case `B2Circuit` hardness `> S` of `f`
     implies `PNP.HardnessVsRandomnessNW.IsAvgCaseHardB2 (m * b + b_p) S' invEps (stv01Enc ... f)`
     with explicit polynomial overhead, bypassing Yao's XOR Lemma.
   - Proves `stv01_exists_valid_prime` via Bertrand's postulate and plugs directly into
     `PNP.HardnessVsRandomnessNW` (`stv01_worst_case_lb_implies_prg`,
     `stv01_worst_case_lb_derandomizes_bpp`, and `stv01_exp_circuit_lb_implies_prg` with
     explicit `O(log s)` seed length via greedy `(ℓ, a)`-designs).
-/

set_option autoImplicit false

namespace PNP.STV01HardnessAmpAndPRGTheorem

open Finset
open PNP.STV01ReedSolomonListDecodingCore
open PNP.STV01ReedMullerLocalListDecCore
open PNP.NearMaxCircuitAndLinearBounds
open PNP.HardnessVsRandomnessNW

/-! ## Section 1: Hadamard Code and Goldreich–Levin Local List Decoding -/

section GoldreichLevin

/-- Hadamard inner product modulo `2` on `k`-bit Boolean vectors. -/
def hadamardBit {k : ℕ} (a w : Fin k → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin k => a i && w i).card % 2 = 1)

/-- Coordinatewise XOR of two `k`-bit Boolean vectors. -/
def xorVec {k : ℕ} (u v : Fin k → Bool) : Fin k → Bool :=
  fun i => xor (u i) (v i)

/-- Standard basis vector `e_i` with `true` at coordinate `i` and `false` elsewhere. -/
def basisVec {k : ℕ} (i : Fin k) : Fin k → Bool :=
  fun j => decide (j = i)

/-- `xorVec` is involutive: `xorVec (xorVec u v) v = u`. -/
@[simp] theorem xorVec_cancel_right {k : ℕ} (u v : Fin k → Bool) :
    xorVec (xorVec u v) v = u := by
  funext i; simp only [xorVec]; cases u i <;> cases v i <;> rfl

/-- `xorVec` is symmetric. -/
theorem xorVec_comm {k : ℕ} (u v : Fin k → Bool) : xorVec u v = xorVec v u := by
  funext i; simp only [xorVec]; cases u i <;> cases v i <;> rfl

/-- `xorVec` is associative. -/
theorem xorVec_assoc {k : ℕ} (u v w : Fin k → Bool) :
    xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  funext i; simp only [xorVec]; cases u i <;> cases v i <;> cases w i <;> rfl

/-- `xorVec` cancels on the left: `xorVec u (xorVec u v) = v`. -/
@[simp] theorem xorVec_cancel_left {k : ℕ} (u v : Fin k → Bool) :
    xorVec u (xorVec u v) = v := by
  funext i; simp only [xorVec]; cases u i <;> cases v i <;> rfl

/-- Helper: `decide ((n + 1) % 2 = 1) = !(decide (n % 2 = 1))`. -/
private theorem decide_succ_mod_two (n : ℕ) :
    decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h0 | h1
  · simp [Nat.add_mod, h0]
  · simp [Nat.add_mod, h1]

/-- Helper: parity of a `Finset` filter for XOR of two predicates. -/
private theorem card_filter_xor_mod_two {α : Type*} [DecidableEq α] (S : Finset α)
    (p q : α → Bool) :
    (S.filter fun x => xor (p x) (q x)).card % 2 =
      ((S.filter fun x => p x).card + (S.filter fun x => q x).card) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hnot_x : a ∉ s.filter fun x => xor (p x) (q x) := by simp [ha]
      have hnot_p : a ∉ s.filter fun x => p x := by simp [ha]
      have hnot_q : a ∉ s.filter fun x => q x := by simp [ha]
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
      cases hp : p a <;> cases hq : q a <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
          ↓reduceIte, Bool.false_eq_true, Finset.card_insert_of_notMem hnot_x,
          Finset.card_insert_of_notMem hnot_p, Finset.card_insert_of_notMem hnot_q] <;> omega

/-- `hadamardBit` is linear in its second argument: `⟨a, w₁ ⊕ w₂⟩ = ⟨a, w₁⟩ ⊕ ⟨a, w₂⟩`. -/
theorem hadamardBit_xor_right {k : ℕ} (a w₁ w₂ : Fin k → Bool) :
    hadamardBit a (xorVec w₁ w₂) = xor (hadamardBit a w₁) (hadamardBit a w₂) := by
  dsimp only [hadamardBit]
  have heq : (Finset.univ.filter fun i : Fin k => a i && xorVec w₁ w₂ i) =
      Finset.univ.filter fun i : Fin k => xor (a i && w₁ i) (a i && w₂ i) := by
    refine Finset.filter_congr fun i _ => ?_
    dsimp only [xorVec]
    cases a i <;> cases w₁ i <;> cases w₂ i <;> rfl
  rw [heq, card_filter_xor_mod_two]
  set c1 := (Finset.univ.filter fun i : Fin k => a i && w₁ i).card
  set c2 := (Finset.univ.filter fun i : Fin k => a i && w₂ i).card
  have hcases : (c1 % 2 = 0 ∨ c1 % 2 = 1) ∧ (c2 % 2 = 0 ∨ c2 % 2 = 1) := by omega
  rcases hcases with ⟨hc1 | hc1, hc2 | hc2⟩ <;> simp [hc1, hc2, Nat.add_mod]

/-- Evaluating `hadamardBit a` on the `i`-th basis vector recovers `a i`. -/
@[simp] theorem hadamardBit_basis {k : ℕ} (a : Fin k → Bool) (i : Fin k) :
    hadamardBit a (basisVec i) = a i := by
  dsimp only [hadamardBit]
  cases ha : a i with
  | false =>
      have hemp : (Finset.univ.filter fun j : Fin k => a j && basisVec i j) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, basisVec, Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨hj, rfl⟩; rw [ha] at hj; cases hj
      rw [hemp]; rfl
  | true =>
      have hsing : (Finset.univ.filter fun j : Fin k => a j && basisVec i j) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          basisVec, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨ha, rfl⟩
      rw [hsing, Finset.card_singleton]; rfl

/-- Nonempty subsets of `Fin t` used as pairwise-independent linear combinations in Goldreich–Levin. -/
abbrev NonemptySub (t : ℕ) := { S : Finset (Fin t) // S.Nonempty }

/-- Cardinality of `NonemptySub t` is `2 ^ t - 1`. -/
theorem card_nonemptySub (t : ℕ) : Fintype.card (NonemptySub t) = 2 ^ t - 1 := by
  have h1 : Fintype.card (NonemptySub t) = ((Finset.univ : Finset (Finset (Fin t))).erase ∅).card := by
    rw [Fintype.card_subtype]
    congr 1; ext S; simp [Finset.nonempty_iff_ne_empty]
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- Subspace combination vector `⊕_{u ∈ I} rs u` for a nonempty subset `I : NonemptySub t`. -/
def glVec {t k : ℕ} (rs : Fin t → Fin k → Bool) (I : NonemptySub t) : Fin k → Bool :=
  fun j => decide ((I.val.filter fun u : Fin t => rs u j).card % 2 = 1)

/-- Subspace combination advice bit `⊕_{u ∈ I} σ u` for a nonempty subset `I : NonemptySub t`. -/
def glBit {t : ℕ} (σ : Fin t → Bool) (I : NonemptySub t) : Bool :=
  decide ((I.val.filter fun u : Fin t => σ u).card % 2 = 1)

/-- Helper: flipping coordinate `u₀` in `rs` by `Δ` shifts `glVec rs I` by `Δ` if `u₀ ∈ I` and
leaves `glVec rs I` unchanged if `u₀ ∉ I`. -/
private theorem glVec_update_xor {t k : ℕ} (rs : Fin t → Fin k → Bool) (u₀ : Fin t)
    (Δ : Fin k → Bool) (I : NonemptySub t) :
    glVec (Function.update rs u₀ (xorVec (rs u₀) Δ)) I =
      if u₀ ∈ I.val then xorVec (glVec rs I) Δ else glVec rs I := by
  funext j
  by_cases hu : u₀ ∈ I.val
  · simp only [hu, ↓reduceIte, glVec, xorVec]
    have hsplit : (I.val.filter fun u => Function.update rs u₀ (xorVec (rs u₀) Δ) u j) =
        if xor (rs u₀ j) (Δ j) then insert u₀ ((I.val.erase u₀).filter fun u => rs u j)
        else (I.val.erase u₀).filter fun u => rs u j := by
      ext u
      by_cases h : u = u₀
      · subst u
        cases hx : xor (rs u₀ j) (Δ j) <;>
          simp [hu, xorVec, hx]
      · cases hx : xor (rs u₀ j) (Δ j) <;> simp [h]
    have hbase : (I.val.filter fun u => rs u j) =
        if rs u₀ j then insert u₀ ((I.val.erase u₀).filter fun u => rs u j)
        else (I.val.erase u₀).filter fun u => rs u j := by
      ext u
      by_cases h : u = u₀
      · subst u
        cases hr : rs u₀ j <;> simp [hu, hr]
      · cases hr : rs u₀ j <;> simp [h]
    have hnotmem : u₀ ∉ (I.val.erase u₀).filter fun u => rs u j := by simp
    rw [hsplit, hbase]
    cases hr : rs u₀ j <;> cases hd : Δ j <;>
      simp [Finset.card_insert_of_notMem hnotmem, decide_succ_mod_two]
  · simp only [hu, ↓reduceIte, glVec]
    have hfilt : (I.val.filter fun u => Function.update rs u₀ (xorVec (rs u₀) Δ) u j) =
        (I.val.filter fun u => rs u j) := by
      refine Finset.filter_congr fun u hmem => ?_
      have hne : u ≠ u₀ := fun h => hu (h ▸ hmem)
      simp [hne]
    rw [hfilt]

/-- Linearity of `glBit` with respect to `hadamardBit`: if `σ u = hadamardBit a (rs u)` for all
`u`, then `glBit σ I = hadamardBit a (glVec rs I)` for every nonempty `I`. -/
theorem glBit_eq_hadamardBit {t k : ℕ} (a : Fin k → Bool) (rs : Fin t → Fin k → Bool)
    (I : NonemptySub t) :
    glBit (fun u => hadamardBit a (rs u)) I = hadamardBit a (glVec rs I) := by
  have hgen : ∀ S : Finset (Fin t),
      decide ((S.filter fun u => hadamardBit a (rs u)).card % 2 = 1) =
        hadamardBit a (fun j => decide ((S.filter fun u => rs u j).card % 2 = 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.filter_empty, Finset.card_empty]
        change false = hadamardBit a (fun _ => false)
        simp [hadamardBit]
    | insert u s hu ih =>
        have hlhs : decide (((insert u s).filter fun v => hadamardBit a (rs v)).card % 2 = 1) =
            xor (hadamardBit a (rs u))
              (decide ((s.filter fun v => hadamardBit a (rs v)).card % 2 = 1)) := by
          have hnot : u ∉ s.filter fun v => hadamardBit a (rs v) := by simp [hu]
          rw [Finset.filter_insert]
          cases hru : hadamardBit a (rs u) <;>
            simp [Finset.card_insert_of_notMem hnot, decide_succ_mod_two]
        have hrhs : (fun j => decide (((insert u s).filter fun v => rs v j).card % 2 = 1)) =
            xorVec (rs u) (fun j => decide ((s.filter fun v => rs v j).card % 2 = 1)) := by
          funext j
          have hnot : u ∉ s.filter fun v => rs v j := by simp [hu]
          rw [Finset.filter_insert]
          cases hru : rs u j <;>
            simp [xorVec, hru, Finset.card_insert_of_notMem hnot, decide_succ_mod_two]
        rw [hlhs, ih, hrhs, hadamardBit_xor_right]
  exact hgen I.val

/-- Exact uniformity of `glVec rs I` shifted by `e`: for any nonempty `I`, `e`, and subset `A`,
the number of `rs : Fin t → Fin k → Bool` with `xorVec (glVec rs I) e ∈ A` equals
`(2 ^ k) ^ (t - 1) * A.card`. -/
theorem card_glVec_mem {t k : ℕ} (_ht : 1 ≤ t) (I : NonemptySub t)
    (e : Fin k → Bool) (A : Finset (Fin k → Bool)) :
    (Finset.univ.filter fun rs : Fin t → Fin k → Bool => xorVec (glVec rs I) e ∈ A).card =
      (2 ^ k) ^ (t - 1) * A.card := by
  obtain ⟨u₀, hu₀⟩ := I.property
  -- Bijection `(Fin t → Fin k → Bool) ≃ (Fin k → Bool) × ({ u : Fin t // u ≠ u₀ } → Fin k → Bool)`
  -- sending `rs` to `(xorVec (glVec rs I) e, fun u => rs u.val)`.
  let Rrest := { u : Fin t // u ≠ u₀ } → Fin k → Bool
  let toPair : (Fin t → Fin k → Bool) → (Fin k → Bool) × Rrest :=
    fun rs => (xorVec (glVec rs I) e, fun u => rs u.val)
  let ofPair : (Fin k → Bool) × Rrest → (Fin t → Fin k → Bool) := fun p =>
    let base : Fin t → Fin k → Bool := fun u => if h : u = u₀ then fun _ => false else p.2 ⟨u, h⟩
    let Δ := xorVec (xorVec (glVec base I) e) p.1
    Function.update base u₀ (xorVec (base u₀) Δ)
  have hbij : Function.Bijective toPair := by
    refine ⟨?_, ?_⟩
    · intro rs₁ rs₂ h
      have h1 : xorVec (glVec rs₁ I) e = xorVec (glVec rs₂ I) e := (Prod.mk.inj h).1
      have h2 : ∀ u : Fin t, u ≠ u₀ → rs₁ u = rs₂ u := fun u hu => congrFun (Prod.mk.inj h).2 ⟨u, hu⟩
      have hgl : glVec rs₁ I = glVec rs₂ I := by
        have := congrArg (fun v => xorVec v e) h1
        simpa using this
      funext u
      by_cases hu : u = u₀
      · subst u
        have hupd : rs₂ = Function.update rs₁ u₀ (xorVec (rs₁ u₀) (xorVec (rs₁ u₀) (rs₂ u₀))) := by
          funext v
          by_cases hv : v = u₀
          · subst v; simp [xorVec_cancel_left]
          · simp [hv, h2 v hv]
        have hgl2 := glVec_update_xor rs₁ u₀ (xorVec (rs₁ u₀) (rs₂ u₀)) I
        rw [← hupd] at hgl2
        simp only [hu₀, ↓reduceIte] at hgl2
        have hΔ0 : xorVec (rs₁ u₀) (rs₂ u₀) = fun _ => false := by
          funext j
          have hj := congrFun (hgl.trans hgl2) j
          simp only [xorVec] at hj ⊢
          cases glVec rs₁ I j <;> cases h1j : rs₁ u₀ j <;> cases h2j : rs₂ u₀ j <;>
            simp [h1j, h2j] at hj ⊢
        funext j
        have hj := congrFun hΔ0 j
        simp only [xorVec] at hj
        cases h1j : rs₁ u₀ j <;> cases h2j : rs₂ u₀ j <;> simp [h1j, h2j] at hj ⊢
      · exact h2 u hu
    · intro p
      refine ⟨ofPair p, ?_⟩
      refine Prod.ext ?_ ?_
      · dsimp only [toPair, ofPair]
        rw [glVec_update_xor]
        simp only [hu₀, ↓reduceIte]
        funext j; simp only [xorVec]
        cases glVec (fun u => if h : u = u₀ then fun _ => false else p.2 ⟨u, h⟩) I j <;>
          cases e j <;> cases p.1 j <;> rfl
      · funext u j
        dsimp only [toPair, ofPair]
        simp [u.property]
  let eqv := Equiv.ofBijective toPair hbij
  have hcard_rest : Fintype.card Rrest = (2 ^ k) ^ (t - 1) := by
    have hsub : Fintype.card { u : Fin t // u ≠ u₀ } = t - 1 := by
      have : Fintype.card { u : Fin t // u ≠ u₀ } = ((Finset.univ : Finset (Fin t)).erase u₀).card := by
        rw [Fintype.card_subtype]; congr 1; ext u; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp only [Rrest]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hsub]
  calc (Finset.univ.filter fun rs : Fin t → Fin k → Bool => xorVec (glVec rs I) e ∈ A).card
      = ∑ rs : Fin t → Fin k → Bool, if (eqv rs).1 ∈ A then 1 else 0 := by
        rw [Finset.card_filter]; rfl
    _ = ∑ p : (Fin k → Bool) × Rrest, if p.1 ∈ A then 1 else 0 :=
        Fintype.sum_equiv eqv _ _ fun _ => rfl
    _ = ∑ _r : Rrest, ∑ v : Fin k → Bool, if v ∈ A then 1 else 0 := by
        rw [Fintype.sum_prod_type_right]
    _ = (2 ^ k) ^ (t - 1) * A.card := by
        simp [Finset.sum_ite_mem, hcard_rest]

/-- Exact pairwise independence of `glVec rs I₁` and `glVec rs I₂` for distinct nonempty subsets
`I₁ ≠ I₂`: the number of `rs` with both shifted vectors in `A` equals `(2 ^ k) ^ (t - 2) * A.card ^ 2`. -/
theorem card_glVec_pair_mem {t k : ℕ} {I₁ I₂ : NonemptySub t} (hne : I₁ ≠ I₂)
    (e : Fin k → Bool) (A : Finset (Fin k → Bool)) :
    (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
      xorVec (glVec rs I₁) e ∈ A ∧ xorVec (glVec rs I₂) e ∈ A).card =
      (2 ^ k) ^ (t - 2) * A.card ^ 2 := by
  -- Find two distinct indices `u₁, u₂` such that `u₁ ∈ I₁, u₁ ∉ I₂` and `u₂ ∈ I₂` (or vice versa).
  have hsym : ∀ (J₁ J₂ : NonemptySub t),
      (∃ u₁ ∈ J₁.val, u₁ ∉ J₂.val) →
      (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
        xorVec (glVec rs J₁) e ∈ A ∧ xorVec (glVec rs J₂) e ∈ A).card =
        (2 ^ k) ^ (t - 2) * A.card ^ 2 := by
    intro J₁ J₂ ⟨u₁, hu₁_in, hu₁_out⟩
    obtain ⟨u₂, hu₂_in⟩ := J₂.property
    have hu_ne : u₁ ≠ u₂ := fun h => hu₁_out (h ▸ hu₂_in)
    let Rrest := { u : Fin t // u ≠ u₁ ∧ u ≠ u₂ } → Fin k → Bool
    let toTriple : (Fin t → Fin k → Bool) → (Fin k → Bool) × (Fin k → Bool) × Rrest :=
      fun rs => (xorVec (glVec rs J₁) e, xorVec (glVec rs J₂) e, fun u => rs u.val)
    let ofTriple : (Fin k → Bool) × (Fin k → Bool) × Rrest → (Fin t → Fin k → Bool) := fun p =>
      let base : Fin t → Fin k → Bool := fun u =>
        if h : u ≠ u₁ ∧ u ≠ u₂ then p.2.2 ⟨u, h⟩ else fun _ => false
      let Δ₂ := xorVec (xorVec (glVec base J₂) e) p.2.1
      let mid := Function.update base u₂ (xorVec (base u₂) Δ₂)
      let Δ₁ := xorVec (xorVec (glVec mid J₁) e) p.1
      Function.update mid u₁ (xorVec (mid u₁) Δ₁)
    have hbij : Function.Bijective toTriple := by
      refine ⟨?_, ?_⟩
      · intro rs₁ rs₂ h
        have hJ1 : glVec rs₁ J₁ = glVec rs₂ J₁ := by
          have := congrArg (fun v => xorVec v e) (Prod.mk.inj h).1; simpa using this
        have hJ2 : glVec rs₁ J₂ = glVec rs₂ J₂ := by
          have := congrArg (fun v => xorVec v e) (Prod.mk.inj (Prod.mk.inj h).2).1; simpa using this
        have hrest : ∀ u : Fin t, u ≠ u₁ → u ≠ u₂ → rs₁ u = rs₂ u :=
          fun u h1 h2 => congrFun (Prod.mk.inj (Prod.mk.inj h).2).2 ⟨u, h1, h2⟩
        -- First show `rs₁ u₂ = rs₂ u₂` using `J₂` (which does not contain `u₁`).
        let mid := Function.update rs₁ u₁ (rs₂ u₁)
        have hmid_J2 : glVec mid J₂ = glVec rs₁ J₂ := by
          have h1 : mid = Function.update rs₁ u₁ (xorVec (rs₁ u₁) (xorVec (rs₁ u₁) (rs₂ u₁))) := by
            funext v; by_cases hv : v = u₁
            · subst v; simp [mid, xorVec_cancel_left]
            · simp [mid, hv]
          rw [h1, glVec_update_xor]
          simp only [hu₁_out, ↓reduceIte]
        have hupd2 : rs₂ = Function.update mid u₂ (xorVec (mid u₂) (xorVec (mid u₂) (rs₂ u₂))) := by
          funext v
          by_cases hv2 : v = u₂
          · subst v; simp [xorVec_cancel_left]
          · by_cases hv1 : v = u₁
            · subst v; simp [mid, hv2]
            · simp [mid, hv1, hv2, hrest v hv1 hv2]
        have hgl2 := glVec_update_xor mid u₂ (xorVec (mid u₂) (rs₂ u₂)) J₂
        rw [← hupd2] at hgl2
        simp only [hu₂_in, ↓reduceIte, hmid_J2] at hgl2
        have hu2_eq : rs₁ u₂ = rs₂ u₂ := by
          have hm : mid u₂ = rs₁ u₂ := by simp [mid, hu_ne.symm]
          rw [hm] at hgl2
          funext j
          have hj := congrFun (hJ2.trans hgl2) j
          simp only [xorVec] at hj
          cases glVec rs₁ J₂ j <;> cases h1j : rs₁ u₂ j <;> cases h2j : rs₂ u₂ j <;>
            simp [h1j, h2j] at hj ⊢
        -- Now show `rs₁ u₁ = rs₂ u₁` using `J₁` (which contains `u₁`).
        have hupd1 : rs₂ = Function.update rs₁ u₁ (xorVec (rs₁ u₁) (xorVec (rs₁ u₁) (rs₂ u₁))) := by
          funext v
          by_cases hv1 : v = u₁
          · subst v; simp [xorVec_cancel_left]
          · by_cases hv2 : v = u₂
            · subst v; simp [hv1, hu2_eq]
            · simp [hv1, hrest v hv1 hv2]
        have hgl1 := glVec_update_xor rs₁ u₁ (xorVec (rs₁ u₁) (rs₂ u₁)) J₁
        rw [← hupd1] at hgl1
        simp only [hu₁_in, ↓reduceIte] at hgl1
        have hu1_eq : rs₁ u₁ = rs₂ u₁ := by
          funext j
          have hj := congrFun (hJ1.trans hgl1) j
          simp only [xorVec] at hj
          cases glVec rs₁ J₁ j <;> cases h1j : rs₁ u₁ j <;> cases h2j : rs₂ u₁ j <;>
            simp [h1j, h2j] at hj ⊢
        funext v
        by_cases hv1 : v = u₁
        · subst v; exact hu1_eq
        · by_cases hv2 : v = u₂
          · subst v; exact hu2_eq
          · exact hrest v hv1 hv2
      · intro p
        refine ⟨ofTriple p, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only [toTriple, ofTriple]
          rw [glVec_update_xor]; simp only [hu₁_in, ↓reduceIte]
          funext j; simp only [xorVec]
          set base : Fin t → Fin k → Bool := fun u =>
            if h : u ≠ u₁ ∧ u ≠ u₂ then p.2.2 ⟨u, h⟩ else fun _ => false
          set mid := Function.update base u₂ (xorVec (base u₂) (xorVec (xorVec (glVec base J₂) e) p.2.1))
          cases glVec mid J₁ j <;> cases e j <;> cases p.1 j <;> rfl
        · dsimp only [toTriple, ofTriple]
          rw [glVec_update_xor]; simp only [hu₁_out, ↓reduceIte]
          rw [glVec_update_xor]; simp only [hu₂_in, ↓reduceIte]
          funext j; simp only [xorVec]
          set base : Fin t → Fin k → Bool := fun u =>
            if h : u ≠ u₁ ∧ u ≠ u₂ then p.2.2 ⟨u, h⟩ else fun _ => false
          cases glVec base J₂ j <;> cases e j <;> cases p.2.1 j <;> rfl
        · funext u j
          dsimp only [toTriple, ofTriple]
          simp [u.property.1, u.property.2]
    let eqv := Equiv.ofBijective toTriple hbij
    have hcard_rest : Fintype.card Rrest = (2 ^ k) ^ (t - 2) := by
      have hsub : Fintype.card { u : Fin t // u ≠ u₁ ∧ u ≠ u₂ } = t - 2 := by
        have : Fintype.card { u : Fin t // u ≠ u₁ ∧ u ≠ u₂ } =
            (((Finset.univ : Finset (Fin t)).erase u₁).erase u₂).card := by
          rw [Fintype.card_subtype]; congr 1; ext u; simp [and_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu_ne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      dsimp only [Rrest]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hsub]
    calc (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
            xorVec (glVec rs J₁) e ∈ A ∧ xorVec (glVec rs J₂) e ∈ A).card
        = ∑ rs : Fin t → Fin k → Bool, if (eqv rs).1 ∈ A ∧ (eqv rs).2.1 ∈ A then 1 else 0 := by
          rw [Finset.card_filter]; rfl
      _ = ∑ p : (Fin k → Bool) × (Fin k → Bool) × Rrest,
            if p.1 ∈ A ∧ p.2.1 ∈ A then 1 else 0 :=
          Fintype.sum_equiv eqv _ _ fun _ => rfl
      _ = ∑ v₁ : Fin k → Bool, ∑ v₂ : Fin k → Bool, ∑ _r : Rrest,
            if v₁ ∈ A ∧ v₂ ∈ A then 1 else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v₁ _ => Fintype.sum_prod_type _
      _ = (2 ^ k) ^ (t - 2) * A.card ^ 2 := by
          have h1 : ∀ v₁ v₂ : Fin k → Bool,
              (∑ _r : Rrest, if v₁ ∈ A ∧ v₂ ∈ A then 1 else 0) =
                if v₁ ∈ A ∧ v₂ ∈ A then (2 ^ k) ^ (t - 2) else 0 := by
            intro v₁ v₂
            by_cases h : v₁ ∈ A ∧ v₂ ∈ A <;> simp [h, hcard_rest]
          simp_rw [h1]
          have h2 : ∀ v₁ : Fin k → Bool,
              (∑ v₂ : Fin k → Bool, if v₁ ∈ A ∧ v₂ ∈ A then (2 ^ k) ^ (t - 2) else 0) =
                if v₁ ∈ A then A.card * (2 ^ k) ^ (t - 2) else 0 := by
            intro v₁
            by_cases h : v₁ ∈ A
            · simp [h, Finset.sum_ite_mem]
            · simp [h]
          simp_rw [h2]
          simp [Finset.sum_ite_mem, sq]; ring
  by_cases hsub1 : I₁.val ⊆ I₂.val
  · have hnot : ¬ I₂.val ⊆ I₁.val := fun hsub2 => hne (Subtype.ext (Finset.Subset.antisymm hsub1 hsub2))
    obtain ⟨u, hu2, hu1⟩ := Finset.not_subset.mp hnot
    have hswap : (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
          xorVec (glVec rs I₁) e ∈ A ∧ xorVec (glVec rs I₂) e ∈ A) =
        (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
          xorVec (glVec rs I₂) e ∈ A ∧ xorVec (glVec rs I₁) e ∈ A) := by
      ext rs; simp [and_comm]
    rw [hswap]
    exact hsym I₂ I₁ ⟨u, hu2, hu1⟩
  · obtain ⟨u, hu1, hu2⟩ := Finset.not_subset.mp hsub1
    exact hsym I₁ I₂ ⟨u, hu1, hu2⟩

/-- Goldreich–Levin majority decoder for the `i`-th bit of `a : Fin k → Bool`. -/
def glDecodeBit {t k : ℕ} (h : (Fin k → Bool) → Bool)
    (rs : Fin t → Fin k → Bool) (σ : Fin t → Bool) (i : Fin k) : Bool :=
  decide (2 ^ t - 1 <
    2 * (Finset.univ.filter fun I : NonemptySub t =>
      xor (h (xorVec (glVec rs I) (basisVec i))) (glBit σ I) = true).card)

/-- Goldreich–Levin full-vector decoder returning `Fin k → Bool`. -/
def glDecodeVec {t k : ℕ} (h : (Fin k → Bool) → Bool)
    (rs : Fin t → Fin k → Bool) (σ : Fin t → Bool) : Fin k → Bool :=
  fun i => glDecodeBit h rs σ i

/-- **Goldreich–Levin Single-Bit Chebyshev Concentration (`goldreich_levin_bit_chebyshev`):**
If `h : (Fin k → Bool) → Bool` agrees with `hadamardBit a` on at least `(1/2 + 1 / invGam)` of
`{0,1}^k`, then conditioned on `σ = fun u => hadamardBit a (rs u)`, the number of `rs` for
which `glDecodeBit h rs σ i ≠ a i` satisfies
`4 * (2^t - 1) * |Bad_rs| ≤ invGam ^ 2 * (2 ^ k) ^ t`. -/
theorem goldreich_levin_bit_chebyshev {t k invGam : ℕ} (ht : 2 ≤ t)
    (a : Fin k → Bool) (h : (Fin k → Bool) → Bool)
    (hadv : invGam * 2 ^ k + 2 * 2 ^ k ≤
      2 * invGam * (Finset.univ.filter fun w : Fin k → Bool => h w = hadamardBit a w).card)
    (i : Fin k) :
    4 * (2 ^ t - 1) * (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
      glDecodeBit h rs (fun u => hadamardBit a (rs u)) i ≠ a i).card ≤
      invGam ^ 2 * (2 ^ k) ^ t := by
  set A := Finset.univ.filter fun w : Fin k → Bool => h w = hadamardBit a w
  set M := 2 ^ t - 1
  set Q := 2 ^ k
  have hQ_pos : 0 < Q := Nat.pow_pos (by omega)
  have hM_pos : 0 < M := by
    have : 4 ≤ 2 ^ t := calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
    omega
  -- For each `rs`, let `hits rs` be the number of `I : NonemptySub t` where the `I`-th vote equals `a i`.
  let hits : (Fin t → Fin k → Bool) → ℕ := fun rs =>
    (Finset.univ.filter fun I : NonemptySub t => xorVec (glVec rs I) (basisVec i) ∈ A).card
  -- Notice `xor (h (glVec rs I ⊕ e_i)) (glBit σ I) = a i ↔ (glVec rs I ⊕ e_i) ∈ A`!
  have hbad_sub : (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
        glDecodeBit h rs (fun u => hadamardBit a (rs u)) i ≠ a i) ⊆
      (Finset.univ.filter fun rs : Fin t → Fin k → Bool => 2 * hits rs ≤ M) := by
    intro rs hrs
    rw [Finset.mem_filter] at hrs ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hgt
    push Not at hgt
    apply hrs.2
    have hvote : ∀ I : NonemptySub t,
        (xor (h (xorVec (glVec rs I) (basisVec i)))
          (glBit (fun u => hadamardBit a (rs u)) I) = a i) ↔
        xorVec (glVec rs I) (basisVec i) ∈ A := by
      intro I
      rw [glBit_eq_hadamardBit]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hadamardBit_xor_right,
        hadamardBit_basis]
      cases h (xorVec (glVec rs I) (basisVec i)) <;> cases hadamardBit a (glVec rs I) <;>
        cases a i <;> decide
    dsimp only [glDecodeBit]
    cases hai : a i with
    | true =>
        have hcnt : (Finset.univ.filter fun I : NonemptySub t =>
            xor (h (xorVec (glVec rs I) (basisVec i)))
              (glBit (fun u => hadamardBit a (rs u)) I) = true).card = hits rs := by
          dsimp only [hits]
          congr 1; ext I
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [hai] using hvote I
        rw [hcnt]; exact decide_eq_true hgt
    | false =>
        have hcnt : (Finset.univ.filter fun I : NonemptySub t =>
            xor (h (xorVec (glVec rs I) (basisVec i)))
              (glBit (fun u => hadamardBit a (rs u)) I) = false).card = hits rs := by
          dsimp only [hits]
          congr 1; ext I
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [hai] using hvote I
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (NonemptySub t)))
          (fun I => xor (h (xorVec (glVec rs I) (basisVec i)))
            (glBit (fun u => hadamardBit a (rs u)) I) = true)
        have hcompl : (Finset.univ.filter fun I : NonemptySub t =>
              ¬ xor (h (xorVec (glVec rs I) (basisVec i)))
                (glBit (fun u => hadamardBit a (rs u)) I) = true) =
            (Finset.univ.filter fun I : NonemptySub t =>
              xor (h (xorVec (glVec rs I) (basisVec i)))
                (glBit (fun u => hadamardBit a (rs u)) I) = false) := by
          ext I; simp
        rw [hcompl, hcnt, Finset.card_univ, card_nonemptySub] at hsplit
        exact decide_eq_false (by omega)
  -- First and second moments of `hits` via uniformity and pairwise independence.
  have hsum1 : ∑ rs : Fin t → Fin k → Bool, hits rs = M * Q ^ (t - 1) * A.card := by
    calc ∑ rs : Fin t → Fin k → Bool, hits rs
        = ∑ rs : Fin t → Fin k → Bool, ∑ I : NonemptySub t,
            if xorVec (glVec rs I) (basisVec i) ∈ A then 1 else 0 :=
          Finset.sum_congr rfl fun rs _ => Finset.card_filter _ _
      _ = ∑ I : NonemptySub t, ∑ rs : Fin t → Fin k → Bool,
            if xorVec (glVec rs I) (basisVec i) ∈ A then 1 else 0 := Finset.sum_comm
      _ = ∑ _I : NonemptySub t, Q ^ (t - 1) * A.card := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.card_filter]
          exact card_glVec_mem (by omega) I (basisVec i) A
      _ = M * Q ^ (t - 1) * A.card := by
          rw [Finset.sum_const, Finset.card_univ, card_nonemptySub, smul_eq_mul, Nat.mul_assoc]
  have hsum2 : ∑ rs : Fin t → Fin k → Bool, (hits rs) ^ 2 =
      M * Q ^ (t - 1) * A.card + M * (M - 1) * Q ^ (t - 2) * A.card ^ 2 := by
    have hsq : ∀ rs, (hits rs) ^ 2 = ∑ I₁ : NonemptySub t, ∑ I₂ : NonemptySub t,
        if xorVec (glVec rs I₁) (basisVec i) ∈ A ∧ xorVec (glVec rs I₂) (basisVec i) ∈ A
        then 1 else 0 := by
      intro rs
      dsimp only [hits]
      rw [sq, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I₂ _ => ?_
      by_cases h1 : xorVec (glVec rs I₁) (basisVec i) ∈ A <;>
        by_cases h2 : xorVec (glVec rs I₂) (basisVec i) ∈ A <;> simp [h1, h2]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap : ∀ I₁ : NonemptySub t,
        (∑ rs : Fin t → Fin k → Bool, ∑ I₂ : NonemptySub t,
          if xorVec (glVec rs I₁) (basisVec i) ∈ A ∧ xorVec (glVec rs I₂) (basisVec i) ∈ A
          then 1 else 0) =
        ∑ I₂ : NonemptySub t, ∑ rs : Fin t → Fin k → Bool,
          if xorVec (glVec rs I₁) (basisVec i) ∈ A ∧ xorVec (glVec rs I₂) (basisVec i) ∈ A
          then 1 else 0 := fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hpair : ∀ I₁ I₂ : NonemptySub t,
        (∑ rs : Fin t → Fin k → Bool,
          if xorVec (glVec rs I₁) (basisVec i) ∈ A ∧ xorVec (glVec rs I₂) (basisVec i) ∈ A
          then 1 else 0) =
        if I₁ = I₂ then Q ^ (t - 1) * A.card else Q ^ (t - 2) * A.card ^ 2 := by
      intro I₁ I₂
      rw [← Finset.card_filter]
      by_cases hEq : I₁ = I₂
      · subst hEq; simp only [↓reduceIte, and_self]
        exact card_glVec_mem (by omega) I₁ (basisVec i) A
      · simp only [hEq, ↓reduceIte]
        exact card_glVec_pair_mem hEq (basisVec i) A
    simp_rw [hpair]
    have hinner : ∀ I₁ : NonemptySub t,
        (∑ I₂ : NonemptySub t, if I₁ = I₂ then Q ^ (t - 1) * A.card else Q ^ (t - 2) * A.card ^ 2) =
        Q ^ (t - 1) * A.card + (M - 1) * (Q ^ (t - 2) * A.card ^ 2) := by
      intro I₁
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have h1 : (Finset.univ.filter fun I₂ : NonemptySub t => I₁ = I₂).card = 1 := by
        have : (Finset.univ.filter fun I₂ : NonemptySub t => I₁ = I₂) = {I₁} := by
          ext I₂; simp [eq_comm]
        rw [this, Finset.card_singleton]
      have h2 : (Finset.univ.filter fun I₂ : NonemptySub t => ¬ I₁ = I₂).card = M - 1 := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (NonemptySub t)))
          (fun I₂ => I₁ = I₂)
        rw [h1, Finset.card_univ, card_nonemptySub] at this; omega
      rw [h1, h2]; simp [smul_eq_mul]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, card_nonemptySub, smul_eq_mul, Nat.mul_add]
    ring
  -- Chebyshev variance bound in `ℤ` over `B = {rs : 2 * hits rs ≤ M}`.
  set B := Finset.univ.filter fun rs : Fin t → Fin k → Bool => 2 * hits rs ≤ M
  have hQ_split1 : Q * Q ^ (t - 1) = Q ^ t := by
    have : t = (t - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ, mul_comm]
  have hQ_split2 : Q ^ 2 * Q ^ (t - 2) = Q ^ t := by
    have : t = (t - 2) + 2 := by omega
    conv_rhs => rw [this, pow_add, mul_comm]
  have hcard_rs : Fintype.card (Fin t → Fin k → Bool) = Q ^ t := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  have hvar_eq : ∑ rs : Fin t → Fin k → Bool, ((Q : ℤ) * (hits rs : ℤ) - (M : ℤ) * (A.card : ℤ)) ^ 2 =
      (M : ℤ) * (Q : ℤ) ^ t * (A.card : ℤ) * ((Q : ℤ) - (A.card : ℤ)) := by
    have hsum1Z : (Q : ℤ) * ∑ rs : Fin t → Fin k → Bool, (hits rs : ℤ) =
        (M : ℤ) * (Q : ℤ) ^ t * (A.card : ℤ) := by
      have h1 : Q * ∑ rs : Fin t → Fin k → Bool, hits rs = M * Q ^ t * A.card := by
        rw [hsum1]; calc Q * (M * Q ^ (t - 1) * A.card) = M * (Q * Q ^ (t - 1)) * A.card := by ring
          _ = M * Q ^ t * A.card := by rw [hQ_split1]
      exact_mod_cast h1
    have hsum2Z : (Q : ℤ) ^ 2 * ∑ rs : Fin t → Fin k → Bool, (hits rs : ℤ) ^ 2 =
        (M : ℤ) * (Q : ℤ) ^ t * (Q : ℤ) * (A.card : ℤ) +
        (M : ℤ) * ((M : ℤ) - 1) * (Q : ℤ) ^ t * (A.card : ℤ) ^ 2 := by
      have h2 : Q ^ 2 * ∑ rs : Fin t → Fin k → Bool, (hits rs) ^ 2 =
          M * Q ^ t * Q * A.card + M * (M - 1) * Q ^ t * A.card ^ 2 := by
        rw [hsum2, Nat.mul_add]
        congr 1
        · calc Q ^ 2 * (M * Q ^ (t - 1) * A.card) = M * (Q * Q ^ (t - 1)) * Q * A.card := by ring
            _ = M * Q ^ t * Q * A.card := by rw [hQ_split1]
        · calc Q ^ 2 * (M * (M - 1) * Q ^ (t - 2) * A.card ^ 2) =
              M * (M - 1) * (Q ^ 2 * Q ^ (t - 2)) * A.card ^ 2 := by ring
            _ = M * (M - 1) * Q ^ t * A.card ^ 2 := by rw [hQ_split2]
      have hcast : ((Q ^ 2 * ∑ rs : Fin t → Fin k → Bool, (hits rs) ^ 2 : ℕ) : ℤ) =
          ((M * Q ^ t * Q * A.card + M * (M - 1) * Q ^ t * A.card ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast h2
      push_cast [Nat.cast_sub (by omega : 1 ≤ M)] at hcast
      exact hcast
    have hexp : ∑ rs : Fin t → Fin k → Bool, ((Q : ℤ) * (hits rs : ℤ) - (M : ℤ) * (A.card : ℤ)) ^ 2 =
        (Q : ℤ) ^ 2 * ∑ rs : Fin t → Fin k → Bool, (hits rs : ℤ) ^ 2 -
        2 * (M : ℤ) * (A.card : ℤ) * ((Q : ℤ) * ∑ rs : Fin t → Fin k → Bool, (hits rs : ℤ)) +
        (Q : ℤ) ^ t * (M : ℤ) ^ 2 * (A.card : ℤ) ^ 2 := by
      have hterm : ∀ rs : Fin t → Fin k → Bool,
          ((Q : ℤ) * (hits rs : ℤ) - (M : ℤ) * (A.card : ℤ)) ^ 2 =
          (Q : ℤ) ^ 2 * (hits rs : ℤ) ^ 2 -
          (2 * (M : ℤ) * (A.card : ℤ) * (Q : ℤ)) * (hits rs : ℤ) +
          (M : ℤ) ^ 2 * (A.card : ℤ) ^ 2 := fun _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, hcard_rs, nsmul_eq_mul]
      push_cast; ring
    rw [hexp, hsum2Z, hsum1Z]; ring
  -- Notice `4 * A * (Q - A) ≤ Q^2` ALWAYS (since `(Q - 2A)^2 ≥ 0`)!
  have hvar_ub : 4 * ∑ rs : Fin t → Fin k → Bool,
      ((Q : ℤ) * (hits rs : ℤ) - (M : ℤ) * (A.card : ℤ)) ^ 2 ≤
      (M : ℤ) * (Q : ℤ) ^ t * (Q : ℤ) ^ 2 := by
    rw [hvar_eq]
    have hsq : 4 * (A.card : ℤ) * ((Q : ℤ) - (A.card : ℤ)) ≤ (Q : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((Q : ℤ) - 2 * (A.card : ℤ))]
    have hnn : (0 : ℤ) ≤ (M : ℤ) * (Q : ℤ) ^ t := by positivity
    nlinarith
  -- For every `rs ∈ B`, `2 * hits rs ≤ M` and `invGam * (2 * A - Q) ≥ 2 * Q` gives
  -- `invGam * (M * A - Q * hits rs) ≥ M * Q`.
  have hvar_lb : (B.card : ℤ) * ((M : ℤ) * (Q : ℤ)) ^ 2 ≤
      (invGam : ℤ) ^ 2 * ∑ rs : Fin t → Fin k → Bool,
        ((Q : ℤ) * (hits rs : ℤ) - (M : ℤ) * (A.card : ℤ)) ^ 2 := by
    have hadvZ : (invGam : ℤ) * (Q : ℤ) + 2 * (Q : ℤ) ≤ 2 * (invGam : ℤ) * (A.card : ℤ) := by
      exact_mod_cast hadv
    have hsub_sum : ∑ rs ∈ B, ((M : ℤ) * (Q : ℤ)) ^ 2 ≤
        ∑ rs ∈ B, ((invGam : ℤ) * ((M : ℤ) * (A.card : ℤ) - (Q : ℤ) * (hits rs : ℤ))) ^ 2 := by
      refine Finset.sum_le_sum fun rs hrs => ?_
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hrs
      have hle : 2 * (hits rs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hrs
      have hgap : 2 * (M : ℤ) * (Q : ℤ) ≤
          2 * (invGam : ℤ) * ((M : ℤ) * (A.card : ℤ) - (Q : ℤ) * (hits rs : ℤ)) := by
        have h1 : 2 * (invGam : ℤ) * (Q : ℤ) * (hits rs : ℤ) ≤ (invGam : ℤ) * (Q : ℤ) * (M : ℤ) := by
          have : (0 : ℤ) ≤ (invGam : ℤ) * (Q : ℤ) := by positivity
          nlinarith
        have h2 : (M : ℤ) * ((invGam : ℤ) * (Q : ℤ) + 2 * (Q : ℤ)) ≤
            (M : ℤ) * (2 * (invGam : ℤ) * (A.card : ℤ)) := by
          have : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg _
          nlinarith
        linarith
      have hgap2 : (M : ℤ) * (Q : ℤ) ≤
          (invGam : ℤ) * ((M : ℤ) * (A.card : ℤ) - (Q : ℤ) * (hits rs : ℤ)) := by linarith
      have hmq_nn : (0 : ℤ) ≤ (M : ℤ) * (Q : ℤ) := by positivity
      nlinarith
    have hmono : ∑ rs ∈ B, ((invGam : ℤ) * ((M : ℤ) * (A.card : ℤ) - (Q : ℤ) * (hits rs : ℤ))) ^ 2 ≤
        ∑ rs : Fin t → Fin k → Bool,
          ((invGam : ℤ) * ((M : ℤ) * (A.card : ℤ) - (Q : ℤ) * (hits rs : ℤ))) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hpull : ∑ rs : Fin t → Fin k → Bool,
          ((invGam : ℤ) * ((M : ℤ) * (A.card : ℤ) - (Q : ℤ) * (hits rs : ℤ))) ^ 2 =
        (invGam : ℤ) ^ 2 * ∑ rs : Fin t → Fin k → Bool,
          ((Q : ℤ) * (hits rs : ℤ) - (M : ℤ) * (A.card : ℤ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [← hpull]
    simpa [Finset.sum_const, nsmul_eq_mul] using le_trans hsub_sum hmono
  have hcomb : 4 * (B.card : ℤ) * (M : ℤ) ^ 2 * (Q : ℤ) ^ 2 ≤
      (invGam : ℤ) ^ 2 * (M : ℤ) * (Q : ℤ) ^ t * (Q : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ (invGam : ℤ) ^ 2 := sq_nonneg _
    nlinarith
  have hMQ_pos : (0 : ℤ) < (M : ℤ) * (Q : ℤ) ^ 2 := by positivity
  have hfinalZ : 4 * (M : ℤ) * (B.card : ℤ) ≤ (invGam : ℤ) ^ 2 * (Q : ℤ) ^ t := by
    have h1 : (4 * (M : ℤ) * (B.card : ℤ)) * ((M : ℤ) * (Q : ℤ) ^ 2) ≤
        ((invGam : ℤ) ^ 2 * (Q : ℤ) ^ t) * ((M : ℤ) * (Q : ℤ) ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_right h1 hMQ_pos
  have hfinalN : 4 * M * B.card ≤ invGam ^ 2 * Q ^ t := by exact_mod_cast hfinalZ
  exact le_trans (Nat.mul_le_mul_left (4 * M) (Finset.card_le_card hbad_sub)) hfinalN

/-- **Goldreich–Levin Fixed-Advice Recovery Lemma (`goldreich_levin_exists_fixed_advice`):**
If `R : α → (Fin k → Bool) → Bool` agrees with `(z, w) ↦ hadamardBit (enc z) w` on at least
`1/2 + 1 / invEps` of `α × {0,1}^k`, then for `t` with `2 ≤ t` and
`2 * k * (2 * invEps) ^ 2 ≤ 4 * (2 ^ t - 1)`, there exists a SINGLE fixed advice pair
`(rs, σ)` such that `z ↦ glDecodeVec (R z) rs σ` equals `enc z` on at least a
`1 / (4 * invEps * 2 ^ t)` fraction of `α`! -/
theorem goldreich_levin_exists_fixed_advice {α : Type*} [Fintype α] [DecidableEq α]
    {k t invEps : ℕ} (ht : 2 ≤ t)
    (ht_bound : 2 * k * (2 * invEps) ^ 2 ≤ 4 * (2 ^ t - 1))
    (enc : α → Fin k → Bool) (R : α → (Fin k → Bool) → Bool)
    (hadv : invEps * (Fintype.card α * 2 ^ k) + 2 * (Fintype.card α * 2 ^ k) ≤
      2 * invEps * (Finset.univ.filter fun zw : α × (Fin k → Bool) =>
        R zw.1 zw.2 = hadamardBit (enc zw.1) zw.2).card) :
    ∃ (rs : Fin t → Fin k → Bool) (σ : Fin t → Bool),
      Fintype.card α ≤ 4 * invEps * 2 ^ t *
        (Finset.univ.filter fun z : α => glDecodeVec (R z) rs σ = enc z).card := by
  classical
  set N := Fintype.card α
  set Q := 2 ^ k
  -- Step 1: Markov over `z ∈ α` shows `≥ N / (2 * invEps)` points `z` have `1/2 + 1/(2*invEps)` bias.
  let ag : α → ℕ := fun z =>
    (Finset.univ.filter fun w : Fin k → Bool => R z w = hadamardBit (enc z) w).card
  set GoodZ := Finset.univ.filter fun z : α =>
    (2 * invEps) * Q + 2 * Q ≤ 2 * (2 * invEps) * ag z
  have hsum_ag : ∑ z : α, ag z =
      (Finset.univ.filter fun zw : α × (Fin k → Bool) =>
        R zw.1 zw.2 = hadamardBit (enc zw.1) zw.2).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [ag]
    rw [Finset.card_filter]
  have hGoodZ_lb : N ≤ 2 * invEps * GoodZ.card := by
    have hsplit : ∑ z : α, 4 * invEps * ag z =
        (∑ z ∈ GoodZ, 4 * invEps * ag z) +
        (∑ z ∈ Finset.univ.filter (fun z : α => z ∉ GoodZ), 4 * invEps * ag z) := by
      have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α))
        (p := fun z => z ∈ GoodZ) (f := fun z => 4 * invEps * ag z)
      rw [← h]
      congr 1; congr 1; ext z; simp
    have hgood_ub : ∑ z ∈ GoodZ, 4 * invEps * ag z ≤ GoodZ.card * (4 * invEps * Q) := by
      calc _ ≤ ∑ _z ∈ GoodZ, (4 * invEps * Q) := by
            refine Finset.sum_le_sum fun z _ => Nat.mul_le_mul_left _ ?_
            have : ag z ≤ Fintype.card (Fin k → Bool) := Finset.card_le_univ _
            simpa [Q, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
        _ = GoodZ.card * (4 * invEps * Q) := by simp
    have hbad_ub : ∑ z ∈ Finset.univ.filter (fun z : α => z ∉ GoodZ), 4 * invEps * ag z ≤
        (N - GoodZ.card) * (2 * invEps * Q + 2 * Q) := by
      have hcard_bad : (Finset.univ.filter fun z : α => z ∉ GoodZ).card = N - GoodZ.card := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
          (fun z => z ∈ GoodZ)
        have h1 : (Finset.univ.filter fun z : α => z ∈ GoodZ) = GoodZ := by ext z; simp
        rw [h1, Finset.card_univ] at h
        omega
      calc _ ≤ ∑ _z ∈ Finset.univ.filter (fun z : α => z ∉ GoodZ), (2 * invEps * Q + 2 * Q) := by
            refine Finset.sum_le_sum fun z hz => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodZ, not_le] at hz
            nlinarith
        _ = (N - GoodZ.card) * (2 * invEps * Q + 2 * Q) := by simp [hcard_bad]
    have htotal_lb : 2 * invEps * N * Q + 4 * N * Q ≤ ∑ z : α, 4 * invEps * ag z := by
      rw [← Finset.mul_sum, hsum_ag]
      have h2 := Nat.mul_le_mul_left 2 hadv
      nlinarith
    have hle_tot : 2 * invEps * N * Q + 4 * N * Q ≤
        GoodZ.card * (4 * invEps * Q) + (N - GoodZ.card) * (2 * invEps * Q + 2 * Q) :=
      le_trans htotal_lb (by rw [hsplit]; exact Nat.add_le_add hgood_ub hbad_ub)
    have hG_le_N : GoodZ.card ≤ N := Finset.card_le_univ GoodZ
    have hQ_pos : 0 < Q := Nat.pow_pos (by omega)
    have hmul : N * (2 * Q) ≤ (2 * invEps * GoodZ.card) * (2 * Q) := by
      zify [hG_le_N] at hle_tot ⊢
      nlinarith
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  -- Step 2: For every `z ∈ GoodZ`, at least half of all `rs` decode `enc z` under true `σ`.
  have hgood_rs : ∀ z ∈ GoodZ,
      Q ^ t ≤ 2 * (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
        glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) = enc z).card := by
    intro z hz
    have hz_adv : (2 * invEps) * Q + 2 * Q ≤ 2 * (2 * invEps) * ag z :=
      (Finset.mem_filter.mp hz).2
    have hbad_union : (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
          glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) ≠ enc z) ⊆
        (Finset.univ : Finset (Fin k)).biUnion fun i =>
          Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
            glDecodeBit (R z) rs (fun u => hadamardBit (enc z) (rs u)) i ≠ enc z i := by
      intro rs hrs
      rw [Finset.mem_filter] at hrs
      have hex : ∃ i : Fin k, glDecodeBit (R z) rs (fun u => hadamardBit (enc z) (rs u)) i ≠ enc z i := by
        by_contra hall; push Not at hall; exact hrs.2 (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ rs, hi⟩⟩
    have hbad_le : 2 * (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
          glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) ≠ enc z).card ≤ Q ^ t := by
      have hM_pos : 0 < 4 * (2 ^ t - 1) := by
        have : 4 ≤ 2 ^ t := calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
        omega
      have hmul : 4 * (2 ^ t - 1) * (2 * (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
            glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) ≠ enc z).card) ≤
          4 * (2 ^ t - 1) * Q ^ t := by
        calc _ = 2 * (4 * (2 ^ t - 1) * (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
                  glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) ≠ enc z).card) := by ring
          _ ≤ 2 * (4 * (2 ^ t - 1) * ∑ i : Fin k, (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
                  glDecodeBit (R z) rs (fun u => hadamardBit (enc z) (rs u)) i ≠ enc z i).card) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
                (le_trans (Finset.card_le_card hbad_union) Finset.card_biUnion_le))
          _ = 2 * ∑ i : Fin k, 4 * (2 ^ t - 1) * (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
                  glDecodeBit (R z) rs (fun u => hadamardBit (enc z) (rs u)) i ≠ enc z i).card := by
              rw [Finset.mul_sum]
          _ ≤ 2 * ∑ _i : Fin k, (2 * invEps) ^ 2 * Q ^ t :=
              Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i _ =>
                goldreich_levin_bit_chebyshev ht (enc z) (R z) hz_adv i)
          _ = 2 * k * (2 * invEps) ^ 2 * Q ^ t := by simp; ring
          _ ≤ 4 * (2 ^ t - 1) * Q ^ t := Nat.mul_le_mul_right _ ht_bound
      exact Nat.le_of_mul_le_mul_left hmul hM_pos
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t → Fin k → Bool)))
      (fun rs => glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) = enc z)
    have hcard_rs : (Finset.univ : Finset (Fin t → Fin k → Bool)).card = Q ^ t := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_fin]
    have hneq_eq : (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
          ¬ glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) = enc z) =
        (Finset.univ.filter fun rs : Fin t → Fin k → Bool =>
          glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) ≠ enc z) := by
      ext rs; rfl
    rw [hcard_rs, hneq_eq] at hsplit
    omega
  -- Step 3: Double-count `(rs, σ, z)` where `glDecodeVec (R z) rs σ = enc z` and apply pigeonhole.
  let goodCount : (Fin t → Fin k → Bool) × (Fin t → Bool) → ℕ := fun adv =>
    (Finset.univ.filter fun z : α => glDecodeVec (R z) adv.1 adv.2 = enc z).card
  have hsum_adv : 2 * ∑ adv : (Fin t → Fin k → Bool) × (Fin t → Bool), goodCount adv ≥
      GoodZ.card * Q ^ t := by
    have hrew : ∑ adv : (Fin t → Fin k → Bool) × (Fin t → Bool), goodCount adv =
        ∑ z : α, ∑ rs : Fin t → Fin k → Bool, ∑ σ : Fin t → Bool,
          if glDecodeVec (R z) rs σ = enc z then 1 else 0 := by
      calc ∑ adv : (Fin t → Fin k → Bool) × (Fin t → Bool), goodCount adv
          = ∑ adv : (Fin t → Fin k → Bool) × (Fin t → Bool), ∑ z : α,
              if glDecodeVec (R z) adv.1 adv.2 = enc z then 1 else 0 :=
            Finset.sum_congr rfl fun adv _ => Finset.card_filter _ _
        _ = ∑ z : α, ∑ adv : (Fin t → Fin k → Bool) × (Fin t → Bool),
              if glDecodeVec (R z) adv.1 adv.2 = enc z then 1 else 0 := Finset.sum_comm
        _ = ∑ z : α, ∑ rs : Fin t → Fin k → Bool, ∑ σ : Fin t → Bool,
              if glDecodeVec (R z) rs σ = enc z then 1 else 0 :=
            Finset.sum_congr rfl fun z _ => Fintype.sum_prod_type _
    rw [hrew]
    have hge_sub : ∑ z ∈ GoodZ, ∑ rs : Fin t → Fin k → Bool, ∑ σ : Fin t → Bool,
          (if glDecodeVec (R z) rs σ = enc z then 1 else 0) ≤
        ∑ z : α, ∑ rs : Fin t → Fin k → Bool, ∑ σ : Fin t → Bool,
          (if glDecodeVec (R z) rs σ = enc z then 1 else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hinner : ∀ z ∈ GoodZ, Q ^ t ≤ 2 * ∑ rs : Fin t → Fin k → Bool, ∑ σ : Fin t → Bool,
        if glDecodeVec (R z) rs σ = enc z then 1 else 0 := by
      intro z hz
      have hterm : ∀ rs : Fin t → Fin k → Bool,
          (if glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) = enc z then 1 else 0) ≤
          ∑ σ : Fin t → Bool, if glDecodeVec (R z) rs σ = enc z then 1 else 0 := fun rs =>
        Finset.single_le_sum (f := fun σ => if glDecodeVec (R z) rs σ = enc z then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      calc Q ^ t ≤ 2 * (Finset.univ.filter fun rs =>
              glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) = enc z).card := hgood_rs z hz
        _ = 2 * ∑ rs : Fin t → Fin k → Bool,
              if glDecodeVec (R z) rs (fun u => hadamardBit (enc z) (rs u)) = enc z then 1 else 0 := by
            rw [Finset.card_filter]
        _ ≤ 2 * ∑ rs : Fin t → Fin k → Bool, ∑ σ : Fin t → Bool,
              if glDecodeVec (R z) rs σ = enc z then 1 else 0 :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun rs _ => hterm rs)
    calc GoodZ.card * Q ^ t = ∑ _z ∈ GoodZ, Q ^ t := by simp
      _ ≤ ∑ z ∈ GoodZ, 2 * ∑ rs : Fin t → Fin k → Bool, ∑ σ : Fin t → Bool,
            if glDecodeVec (R z) rs σ = enc z then 1 else 0 := Finset.sum_le_sum hinner
      _ = 2 * ∑ z ∈ GoodZ, ∑ rs : Fin t → Fin k → Bool, ∑ σ : Fin t → Bool,
            if glDecodeVec (R z) rs σ = enc z then 1 else 0 := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ z : α, ∑ rs : Fin t → Fin k → Bool, ∑ σ : Fin t → Bool,
            if glDecodeVec (R z) rs σ = enc z then 1 else 0 := Nat.mul_le_mul_left 2 hge_sub
  -- Pigeonhole over `(rs, σ)` (`Q^t * 2^t` choices).
  by_contra hnone
  push Not at hnone
  have hcard_adv : Fintype.card ((Fin t → Fin k → Bool) × (Fin t → Bool)) = Q ^ t * 2 ^ t := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  have hcard_adv_pos : 0 < Q ^ t * 2 ^ t :=
    Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hlt : ∑ adv : (Fin t → Fin k → Bool) × (Fin t → Bool), 4 * invEps * 2 ^ t * goodCount adv <
      (Q ^ t * 2 ^ t) * N := by
    calc _ < ∑ _adv : (Fin t → Fin k → Bool) × (Fin t → Bool), N :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun adv _ => hnone adv.1 adv.2)
      _ = (Q ^ t * 2 ^ t) * N := by simp [hcard_adv]
  rw [← Finset.mul_sum] at hlt
  have hge : (Q ^ t * 2 ^ t) * N ≤
      4 * invEps * 2 ^ t * ∑ adv : (Fin t → Fin k → Bool) × (Fin t → Bool), goodCount adv := by
    calc (Q ^ t * 2 ^ t) * N ≤ (Q ^ t * 2 ^ t) * (2 * invEps * GoodZ.card) :=
          Nat.mul_le_mul_left _ hGoodZ_lb
      _ = 2 * invEps * 2 ^ t * (GoodZ.card * Q ^ t) := by ring
      _ ≤ 2 * invEps * 2 ^ t * (2 * ∑ adv, goodCount adv) := Nat.mul_le_mul_left _ hsum_adv
      _ = 4 * invEps * 2 ^ t * ∑ adv, goodCount adv := by ring
  omega

end GoldreichLevin

/-! ## Section 2: `stv01Enc` Boolean Encoding and Quotient-Fixing Reduction -/

section SubcubeLDEAndEncoding

/-- Split a flat input vector `u : Fin (m * b + b_p) → Bool` into `m` coordinate blocks of `b` bits
and a `b_p`-bit Hadamard query vector `w`. -/
def splitEncInput {m b b_p : ℕ} (u : Fin (m * b + b_p) → Bool) :
    (Fin m → Fin b → Bool) × (Fin b_p → Bool) :=
  (fun i j => u ⟨i.val * b + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hj : j.val < b := j.isLt
    nlinarith⟩,
   fun k => u ⟨m * b + k.val, by omega⟩)

/-- Join `m` coordinate blocks of `b` bits and a `b_p`-bit Hadamard query vector into a flat
`Fin (m * b + b_p) → Bool` input. -/
def joinEncInput {m b b_p : ℕ} (coords : Fin m → Fin b → Bool) (w : Fin b_p → Bool) :
    Fin (m * b + b_p) → Bool :=
  fun idx =>
    if h : idx.val < m * b then
      if hb : b = 0 then false
      else
        have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
        coords ⟨idx.val / b, (Nat.div_lt_iff_lt_mul hb_pos).mpr h⟩
          ⟨idx.val % b, Nat.mod_lt _ hb_pos⟩
    else
      w ⟨idx.val - m * b, by omega⟩

/-- `splitEncInput` and `joinEncInput` form an equivalence when `1 ≤ b`. -/
def encInputEquiv {m b b_p : ℕ} (hb : 1 ≤ b) :
    (Fin (m * b + b_p) → Bool) ≃ (Fin m → Fin b → Bool) × (Fin b_p → Bool) where
  toFun := splitEncInput
  invFun p := joinEncInput p.1 p.2
  left_inv u := by
    funext idx
    dsimp only [joinEncInput, splitEncInput]
    by_cases h : idx.val < m * b
    · have hb0 : b ≠ 0 := by omega
      simp only [h, hb0, ↓reduceDIte]
      congr 1; apply Fin.ext
      change idx.val / b * b + idx.val % b = idx.val
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val b
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext
      change m * b + (idx.val - m * b) = idx.val
      omega
  right_inv p := by
    have hb0 : b ≠ 0 := by omega
    refine Prod.ext ?_ ?_
    · funext i j
      dsimp only [splitEncInput, joinEncInput]
      have hlt : i.val * b + j.val < m * b := by
        have hi : i.val + 1 ≤ m := i.isLt
        have hj : j.val < b := j.isLt
        nlinarith
      simp only [hlt, hb0, ↓reduceDIte]
      have hdiv : (i.val * b + j.val) / b = i.val := by
        rw [Nat.mul_comm i.val b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (i.val * b + j.val) % b = j.val := by
        rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have h1 : (⟨(i.val * b + j.val) / b, (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩ : Fin m) = i :=
        Fin.ext hdiv
      have h2 : (⟨(i.val * b + j.val) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = j :=
        Fin.ext hmod
      rw [h1, h2]
    · funext k
      dsimp only [splitEncInput, joinEncInput]
      have hnot : ¬ m * b + k.val < m * b := by omega
      simp only [hnot, ↓reduceDIte]
      have hk : (⟨m * b + k.val - m * b, by omega⟩ : Fin b_p) = k := Fin.ext (by simp)
      rw [hk]

/-- **STV01 Reed–Muller ∘ Hadamard Boolean Encoding (`stv01Enc`):**
Encodes `f : (Fin (m * r) → Bool) → Bool` into a Boolean function on `m * b + b_p` bits by
decoding `m` field coordinates in `ZMod p`, evaluating the subcube low-degree extension
`ldeH f`, and taking the Hadamard inner product of the `b_p`-bit field value with `w`. -/
noncomputable def stv01Enc (p m r b b_p : ℕ) [Fact p.Prime]
    (f : (Fin (m * r) → Bool) → Bool) (u : Fin (m * b + b_p) → Bool) : Bool :=
  let (coords, w) := splitEncInput u
  let z : Fin m → ZMod p := fun i => ((bitsToNat (coords i) : ℕ) : ZMod p)
  let v : ZMod p := MvPolynomial.eval z (ldeH (p := p) f)
  hadamardBit (natToBits b_p v.val) w

/-- **Quotient-Fixing Reduction (`quotient_fixing_exists`):**
If `R` agrees with `stv01Enc p m r b b_p f` on at least `1/2 + 1 / invEps` of `{0,1}^{m*b + b_p}`
and `4 * m * p * invEps ≤ 2 ^ b`, then there exists a fixed quotient vector `q_vec : Fin m → Fin (2 ^ b / p)`
such that specializing `R` to `(q_vec, z, w)` agrees with `hadamardBit (natToBits b_p (eval z (ldeH f)).val) w`
on at least `1/2 + 1 / (2 * invEps)` of UNIFORM `(ZMod p)^m × {0,1}^{b_p}`! -/
theorem quotient_fixing_exists {p m r b b_p invEps : ℕ} [Fact p.Prime]
    (hb : 1 ≤ b) (hinvEps : 1 ≤ invEps)
    (hwrap : 4 * m * p * invEps ≤ 2 ^ b)
    (f : (Fin (m * r) → Bool) → Bool)
    (R : (Fin (m * b + b_p) → Bool) → Bool)
    (hadv : invEps * 2 ^ (m * b + b_p) + 2 * 2 ^ (m * b + b_p) ≤
      2 * invEps * (Finset.univ.filter fun u : Fin (m * b + b_p) → Bool =>
        R u = stv01Enc p m r b b_p f u).card) :
    ∃ q_vec : Fin m → Fin (2 ^ b / p),
      (2 * invEps) * (p ^ m * 2 ^ b_p) + 2 * (p ^ m * 2 ^ b_p) ≤
        2 * (2 * invEps) * (Finset.univ.filter fun zw : (Fin m → ZMod p) × (Fin b_p → Bool) =>
          R (joinEncInput (fun i => natToBits b ((q_vec i).val * p + (zw.1 i).val)) zw.2) =
            hadamardBit (natToBits b_p (MvPolynomial.eval zw.1 (ldeH (p := p) f)).val) zw.2).card := by
  classical
  set Q := 2 ^ b / p
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  -- If `m = 0`, `Fin 0 → _` is a subsingleton and the result is immediate!
  by_cases hm0 : m = 0
  · subst hm0
    let q0 : Fin 0 → Fin Q := fun i => Fin.elim0 i
    refine ⟨q0, ?_⟩
    have hcard_eq : (Finset.univ.filter fun zw : (Fin 0 → ZMod p) × (Fin b_p → Bool) =>
          R (joinEncInput (fun i => natToBits b ((q0 i).val * p + (zw.1 i).val)) zw.2) =
            hadamardBit (natToBits b_p (MvPolynomial.eval zw.1 (ldeH (p := p) f)).val) zw.2).card =
        (Finset.univ.filter fun u : Fin (0 * b + b_p) → Bool =>
          R u = stv01Enc p 0 r b b_p f u).card := by
      let eq0 : ((Fin 0 → ZMod p) × (Fin b_p → Bool)) ≃ (Fin (0 * b + b_p) → Bool) :=
        { toFun := fun zw => joinEncInput (fun i => Fin.elim0 i) zw.2
          invFun := fun u => (fun i => Fin.elim0 i, (splitEncInput u).2)
          left_inv := fun ⟨z, w⟩ => by
            dsimp only
            have h : (splitEncInput (joinEncInput (m := 0) (b := b) (b_p := b_p)
                (fun i => Fin.elim0 i) w)).2 = w := by
              simpa [encInputEquiv] using
                congrArg Prod.snd ((encInputEquiv (m := 0) (b_p := b_p) hb).right_inv
                  (fun i => Fin.elim0 i, w))
            exact Prod.ext (funext fun i => Fin.elim0 i) h
          right_inv := fun u => by
            have h := (encInputEquiv (m := 0) (b_p := b_p) hb).left_inv u
            have h0 : (splitEncInput (m := 0) (b := b) (b_p := b_p) u).1 = fun i => Fin.elim0 i :=
              funext fun i => Fin.elim0 i
            simpa [encInputEquiv, h0] using h }
      rw [Finset.card_filter, Finset.card_filter]
      refine Fintype.sum_equiv eq0 _ _ fun zw => ?_
      have h1 : (fun i : Fin 0 => natToBits b ((q0 i).val * p + (zw.1 i).val)) =
          fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      have h2 : stv01Enc p 0 r b b_p f (eq0 zw) =
          hadamardBit (natToBits b_p (MvPolynomial.eval zw.1 (ldeH (p := p) f)).val) zw.2 := by
        dsimp only [stv01Enc, eq0, Equiv.coe_fn_mk]
        have hs2 : splitEncInput (joinEncInput (m := 0) (b := b) (b_p := b_p)
            (fun i : Fin 0 => Fin.elim0 i) zw.2) = (fun i => Fin.elim0 i, zw.2) := by
          simpa [encInputEquiv] using
            (encInputEquiv (m := 0) (b_p := b_p) hb).right_inv (fun i => Fin.elim0 i, zw.2)
        rw [hs2]
        have hz : (fun i : Fin 0 => ((bitsToNat (b := b) (Fin.elim0 i) : ℕ) : ZMod p)) = zw.1 :=
          funext fun i => Fin.elim0 i
        simp only [hz]
      rw [h1, h2]; rfl
    rw [hcard_eq]
    simp only [pow_zero, zero_mul, zero_add, one_mul] at hadv ⊢
    nlinarith
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hQ_pos : 0 < Q := by
    have hp_le : p ≤ 2 ^ b := by
      have h1 : p ≤ 4 * m * p * invEps := by
        calc p = 1 * p * 1 := by ring
          _ ≤ (4 * m) * p * invEps := Nat.mul_le_mul (Nat.mul_le_mul_right p (by omega)) hinvEps
      exact le_trans h1 hwrap
    exact Nat.div_pos hp_le hp_pos
  -- Partition `Fin m → Fin b → Bool` into `Clean` (`∀ i, bitsToNat (coords i) < Q * p`) and `Tail`.
  set Clean := (Finset.univ : Finset (Fin m → Fin b → Bool)).filter fun coords =>
    ∀ i : Fin m, bitsToNat (coords i) < Q * p
  set Tail := (Finset.univ : Finset (Fin m → Fin b → Bool)).filter fun coords =>
    ¬ ∀ i : Fin m, bitsToNat (coords i) < Q * p
  -- Bound `Tail.card * 2 ^ b ≤ m * p * (2 ^ b) ^ m` (each coordinate has `< p` tail values).
  have hTail_le : Tail.card * 2 ^ b ≤ m * p * (2 ^ b) ^ m := by
    have hsub : Tail ⊆ (Finset.univ : Finset (Fin m)).biUnion fun i =>
        (Finset.univ : Finset (Fin m → Fin b → Bool)).filter fun coords =>
          Q * p ≤ bitsToNat (coords i) := by
      intro coords hc
      simp only [Tail, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hc
      obtain ⟨i, hi⟩ := hc
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hcoord_bad : ∀ i : Fin m,
        ((Finset.univ : Finset (Fin m → Fin b → Bool)).filter fun coords =>
          Q * p ≤ bitsToNat (coords i)).card * 2 ^ b ≤ p * (2 ^ b) ^ m := by
      intro i
      -- Product decomposition into coordinate `i` and remaining `m - 1` coordinates.
      let Bad1 := (Finset.univ : Finset (Fin b → Bool)).filter fun v => Q * p ≤ bitsToNat v
      have hBad1_le : Bad1.card ≤ p := by
        have hinj : Bad1.image bitsToNat ⊆ Finset.Ico (Q * p) (Q * p + p) := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨v, hv, rfl⟩ := hx
          rw [Finset.mem_Ico]
          refine ⟨(Finset.mem_filter.mp hv).2, ?_⟩
          have hlt := bitsToNat_lt v
          have hrem : 2 ^ b < (Q + 1) * p := by
            have := Nat.lt_div_mul_add (a := 2 ^ b) (b := p) hp_pos
            dsimp only [Q]; linarith
          nlinarith
        have hbi_inj : Set.InjOn bitsToNat (Bad1 : Set (Fin b → Bool)) := fun v₁ _ v₂ _ h => by
          have := congrArg (natToBits b) h
          rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this
        calc Bad1.card = (Bad1.image bitsToNat).card := (Finset.card_image_of_injOn hbi_inj).symm
          _ ≤ (Finset.Ico (Q * p) (Q * p + p)).card := Finset.card_le_card hinj
          _ = p := by simp
      let eqv := Equiv.piSplitAt i (fun _ : Fin m => Fin b → Bool)
      have hcard_eq : ((Finset.univ : Finset (Fin m → Fin b → Bool)).filter fun coords =>
            Q * p ≤ bitsToNat (coords i)).card =
          Bad1.card * (2 ^ b) ^ (m - 1) := by
        have hrest : Fintype.card ({ j : Fin m // j ≠ i } → Fin b → Bool) = (2 ^ b) ^ (m - 1) := by
          have hsub : Fintype.card { j : Fin m // j ≠ i } = m - 1 := by
            have : Fintype.card { j : Fin m // j ≠ i } = ((Finset.univ : Finset (Fin m)).erase i).card := by
              rw [Fintype.card_subtype]; congr 1; ext j; simp
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hsub]
        calc _ = ∑ coords : Fin m → Fin b → Bool, if (eqv coords).1 ∈ Bad1 then 1 else 0 := by
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun coords _ => by simp [eqv, Bad1]
          _ = ∑ pr : (Fin b → Bool) × ({ j : Fin m // j ≠ i } → Fin b → Bool),
                if pr.1 ∈ Bad1 then 1 else 0 := Fintype.sum_equiv eqv _ _ fun _ => rfl
          _ = ∑ v : Fin b → Bool, ∑ _r : { j : Fin m // j ≠ i } → Fin b → Bool,
                if v ∈ Bad1 then 1 else 0 := Fintype.sum_prod_type _
          _ = Bad1.card * (2 ^ b) ^ (m - 1) := by
              have h1 : ∀ v : Fin b → Bool,
                  (∑ _r : { j : Fin m // j ≠ i } → Fin b → Bool, if v ∈ Bad1 then 1 else 0) =
                    if v ∈ Bad1 then (2 ^ b) ^ (m - 1) else 0 := by
                intro v; by_cases hv : v ∈ Bad1 <;> simp [hv, hrest]
              simp_rw [h1]; simp [Finset.sum_ite_mem]
      rw [hcard_eq]
      have hpow : (2 ^ b) ^ (m - 1) * 2 ^ b = (2 ^ b) ^ m := by
        have : m = (m - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
      calc Bad1.card * (2 ^ b) ^ (m - 1) * 2 ^ b = Bad1.card * ((2 ^ b) ^ (m - 1) * 2 ^ b) := by ring
        _ = Bad1.card * (2 ^ b) ^ m := by rw [hpow]
        _ ≤ p * (2 ^ b) ^ m := Nat.mul_le_mul_right _ hBad1_le
    calc Tail.card * 2 ^ b
        ≤ ((Finset.univ : Finset (Fin m)).biUnion fun i =>
            (Finset.univ : Finset (Fin m → Fin b → Bool)).filter fun coords =>
              Q * p ≤ bitsToNat (coords i)).card * 2 ^ b :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ i : Fin m, ((Finset.univ : Finset (Fin m → Fin b → Bool)).filter fun coords =>
            Q * p ≤ bitsToNat (coords i)).card) * 2 ^ b :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ i : Fin m, ((Finset.univ : Finset (Fin m → Fin b → Bool)).filter fun coords =>
            Q * p ≤ bitsToNat (coords i)).card * 2 ^ b := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : Fin m, p * (2 ^ b) ^ m := Finset.sum_le_sum fun i _ => hcoord_bad i
      _ = m * p * (2 ^ b) ^ m := by simp [Nat.mul_assoc]
  -- Exact bijection between `(Fin m → Fin Q) × (Fin m → ZMod p)` and `Clean`.
  let mapClean : (Fin m → Fin Q) × (Fin m → ZMod p) → (Fin m → Fin b → Bool) :=
    fun qz i => natToBits b ((qz.1 i).val * p + (qz.2 i).val)
  have hmapClean_mem : ∀ qz, mapClean qz ∈ Clean := by
    intro ⟨q_vec, z⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    have hlt_Qp : (q_vec i).val * p + (z i).val < Q * p := by
      have hq : (q_vec i).val + 1 ≤ Q := (q_vec i).isLt
      have hz : (z i).val < p := (z i).val_lt
      nlinarith
    have hQp_le : Q * p ≤ 2 ^ b := Nat.div_mul_le_self (2 ^ b) p
    rw [bitsToNat_natToBits_of_lt (lt_of_lt_of_le hlt_Qp hQp_le)]
    exact hlt_Qp
  have hmapClean_inj : Function.Injective mapClean := by
    intro ⟨q₁, z₁⟩ ⟨q₂, z₂⟩ h
    have hcoord : ∀ i : Fin m, (q₁ i).val * p + (z₁ i).val = (q₂ i).val * p + (z₂ i).val := by
      intro i
      have hi := congrArg bitsToNat (congrFun h i)
      have hQp : Q * p ≤ 2 ^ b := Nat.div_mul_le_self (2 ^ b) p
      have hlt1 : (q₁ i).val * p + (z₁ i).val < 2 ^ b := by
        have hq : (q₁ i).val + 1 ≤ Q := (q₁ i).isLt; have hz := (z₁ i).val_lt
        have h1 : (q₁ i).val * p + (z₁ i).val < Q * p := by nlinarith
        exact lt_of_lt_of_le h1 hQp
      have hlt2 : (q₂ i).val * p + (z₂ i).val < 2 ^ b := by
        have hq : (q₂ i).val + 1 ≤ Q := (q₂ i).isLt; have hz := (z₂ i).val_lt
        have h1 : (q₂ i).val * p + (z₂ i).val < Q * p := by nlinarith
        exact lt_of_lt_of_le h1 hQp
      simpa [mapClean, bitsToNat_natToBits_of_lt hlt1, bitsToNat_natToBits_of_lt hlt2] using hi
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => ?_)
    · have hc := hcoord i
      have hz1 := (z₁ i).val_lt; have hz2 := (z₂ i).val_lt
      have hdiv := congrArg (· / p) hc
      rw [Nat.mul_comm (q₁ i).val p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hz1, add_zero,
        Nat.mul_comm (q₂ i).val p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hz2, add_zero] at hdiv
      exact hdiv
    · have hc := hcoord i
      have hz1 := (z₁ i).val_lt; have hz2 := (z₂ i).val_lt
      have hmod := congrArg (· % p) hc
      rw [Nat.mul_comm (q₁ i).val p, Nat.mul_add_mod, Nat.mod_eq_of_lt hz1,
        Nat.mul_comm (q₂ i).val p, Nat.mul_add_mod, Nat.mod_eq_of_lt hz2] at hmod
      exact (ZMod.val_injective p) hmod
  have hmapClean_surj : ∀ coords ∈ Clean, ∃ qz, mapClean qz = coords := by
    intro coords hc
    have hlt_all := (Finset.mem_filter.mp hc).2
    refine ⟨(fun i => ⟨bitsToNat (coords i) / p, (Nat.div_lt_iff_lt_mul hp_pos).mpr (hlt_all i)⟩,
      fun i => ((bitsToNat (coords i) % p : ℕ) : ZMod p)), ?_⟩
    funext i
    dsimp only [mapClean]
    have hval_mod : (((bitsToNat (coords i) % p : ℕ) : ZMod p)).val = bitsToNat (coords i) % p := by
      rw [ZMod.val_natCast, Nat.mod_mod]
    rw [hval_mod, Nat.mul_comm, Nat.div_add_mod, natToBits_bitsToNat]
  -- Count agreements on `Clean × {0,1}^{b_p}` via `encInputEquiv`.
  let goodQ : (Fin m → Fin Q) → ℕ := fun q_vec =>
    (Finset.univ.filter fun zw : (Fin m → ZMod p) × (Fin b_p → Bool) =>
      R (joinEncInput (fun i => natToBits b ((q_vec i).val * p + (zw.1 i).val)) zw.2) =
        hadamardBit (natToBits b_p (MvPolynomial.eval zw.1 (ldeH (p := p) f)).val) zw.2).card
  have htotal_eq : (Finset.univ.filter fun u : Fin (m * b + b_p) → Bool =>
        R u = stv01Enc p m r b b_p f u).card ≤
      (∑ q_vec : Fin m → Fin Q, goodQ q_vec) + Tail.card * 2 ^ b_p := by
    have hsplit_u : (Finset.univ.filter fun u : Fin (m * b + b_p) → Bool =>
          R u = stv01Enc p m r b b_p f u).card =
        ∑ cw : (Fin m → Fin b → Bool) × (Fin b_p → Bool),
          if R (joinEncInput cw.1 cw.2) = stv01Enc p m r b b_p f (joinEncInput cw.1 cw.2) then 1 else 0 := by
      rw [Finset.card_filter]
      refine Fintype.sum_equiv (encInputEquiv hb) _ _ fun u => ?_
      have hback : joinEncInput (encInputEquiv hb u).1 (encInputEquiv hb u).2 = u :=
        (encInputEquiv hb).left_inv u
      rw [hback]
    rw [hsplit_u, Fintype.sum_prod_type]
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m → Fin b → Bool)))
      (p := fun coords => ∀ i : Fin m, bitsToNat (coords i) < Q * p)
      (f := fun coords => ∑ w : Fin b_p → Bool,
        if R (joinEncInput coords w) = stv01Enc p m r b b_p f (joinEncInput coords w) then 1 else 0)
    rw [← hpart]
    refine Nat.add_le_add ?_ ?_
    · -- Clean part equals `∑ q_vec, goodQ q_vec`.
      have hsum_clean : (∑ coords ∈ Clean, ∑ w : Fin b_p → Bool,
            if R (joinEncInput coords w) = stv01Enc p m r b b_p f (joinEncInput coords w) then 1 else 0) =
          ∑ q_vec : Fin m → Fin Q, goodQ q_vec := by
        have hbij_clean : Clean = Finset.univ.image mapClean := by
          ext coords
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨hmapClean_surj coords, fun ⟨qz, hqz⟩ => hqz ▸ hmapClean_mem qz⟩
        rw [hbij_clean, Finset.sum_image (fun _ _ _ _ h => hmapClean_inj h), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q_vec _ => ?_
        dsimp only [goodQ]
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
        have henc : stv01Enc p m r b b_p f (joinEncInput (mapClean (q_vec, z)) w) =
            hadamardBit (natToBits b_p (MvPolynomial.eval z (ldeH (p := p) f)).val) w := by
          dsimp only [stv01Enc]
          have hs : splitEncInput (joinEncInput (mapClean (q_vec, z)) w) = (mapClean (q_vec, z), w) :=
            (encInputEquiv hb).right_inv (mapClean (q_vec, z), w)
          rw [hs]
          have hz_eq : (fun i : Fin m => ((bitsToNat (mapClean (q_vec, z) i) : ℕ) : ZMod p)) = z := by
            funext i
            dsimp only [mapClean]
            have hQp : Q * p ≤ 2 ^ b := Nat.div_mul_le_self (2 ^ b) p
            have hlt_b : (q_vec i).val * p + (z i).val < 2 ^ b := by
              have hq : (q_vec i).val + 1 ≤ Q := (q_vec i).isLt; have hz := (z i).val_lt
              have h1 : (q_vec i).val * p + (z i).val < Q * p := by nlinarith
              exact lt_of_lt_of_le h1 hQp
            rw [bitsToNat_natToBits_of_lt hlt_b]
            simp
          rw [hz_eq]
        rw [henc]
      exact le_of_eq hsum_clean
    · -- Tail part is bounded by `Tail.card * 2 ^ b_p`.
      calc ∑ coords ∈ Tail, ∑ w : Fin b_p → Bool,
              (if R (joinEncInput coords w) = stv01Enc p m r b b_p f (joinEncInput coords w) then 1 else 0)
          ≤ ∑ _coords ∈ Tail, 2 ^ b_p := by
            refine Finset.sum_le_sum fun coords _ => ?_
            calc _ ≤ ∑ _w : Fin b_p → Bool, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
              _ = 2 ^ b_p := by simp [Fintype.card_bool, Fintype.card_fin]
        _ = Tail.card * 2 ^ b_p := by simp
  -- Pigeonhole over `q_vec : Fin m → Fin Q`.
  by_contra hnone
  push Not at hnone
  have hcard_q : Fintype.card (Fin m → Fin Q) = Q ^ m := by simp [Fintype.card_fin]
  have hsum_lt : 4 * invEps * ∑ q_vec : Fin m → Fin Q, goodQ q_vec <
      Q ^ m * ((2 * invEps) * (p ^ m * 2 ^ b_p) + 2 * (p ^ m * 2 ^ b_p)) := by
    rw [Finset.mul_sum]
    have hne : (Finset.univ : Finset (Fin m → Fin Q)).Nonempty :=
      ⟨fun _ => ⟨0, hQ_pos⟩, Finset.mem_univ _⟩
    calc _ < ∑ _q : Fin m → Fin Q, ((2 * invEps) * (p ^ m * 2 ^ b_p) + 2 * (p ^ m * 2 ^ b_p)) :=
          Finset.sum_lt_sum_of_nonempty hne fun q _ => by
            have hq := hnone q
            change 4 * invEps * _ < _
            have hrew : 4 * invEps = 2 * (2 * invEps) := by ring
            rw [hrew]; exact hq
      _ = Q ^ m * ((2 * invEps) * (p ^ m * 2 ^ b_p) + 2 * (p ^ m * 2 ^ b_p)) := by
          simp [hcard_q]
  -- Compare `(Q * p) ^ m ≤ (2 ^ b) ^ m` and `4 * invEps * Tail.card * 2 ^ b_p ≤ (2 ^ b) ^ m * 2 ^ b_p`.
  have hQp_pow : Q ^ m * p ^ m ≤ (2 ^ b) ^ m := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self (2 ^ b) p) m
  have hTail_small : 4 * invEps * Tail.card ≤ (2 ^ b) ^ m := by
    have h1 : 4 * invEps * Tail.card * 2 ^ b ≤ (2 ^ b) ^ m * 2 ^ b := by
      calc 4 * invEps * Tail.card * 2 ^ b = 4 * invEps * (Tail.card * 2 ^ b) := by ring
        _ ≤ 4 * invEps * (m * p * (2 ^ b) ^ m) := Nat.mul_le_mul_left _ hTail_le
        _ = (2 ^ b) ^ m * (4 * m * p * invEps) := by ring
        _ ≤ (2 ^ b) ^ m * 2 ^ b := Nat.mul_le_mul_left _ hwrap
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
  have hpow_split : 2 ^ (m * b + b_p) = (2 ^ b) ^ m * 2 ^ b_p := by
    rw [pow_add, mul_comm m b, pow_mul]
  rw [hpow_split] at hadv
  have hmul2 : 2 * invEps * ((2 ^ b) ^ m * 2 ^ b_p) + 4 * ((2 ^ b) ^ m * 2 ^ b_p) ≤
      4 * invEps * ((∑ q_vec : Fin m → Fin Q, goodQ q_vec) + Tail.card * 2 ^ b_p) := by
    calc _ = 2 * (invEps * ((2 ^ b) ^ m * 2 ^ b_p) + 2 * ((2 ^ b) ^ m * 2 ^ b_p)) := by ring
      _ ≤ 2 * (2 * invEps * (Finset.univ.filter fun u : Fin (m * b + b_p) → Bool =>
            R u = stv01Enc p m r b b_p f u).card) := Nat.mul_le_mul_left 2 hadv
      _ = 4 * invEps * (Finset.univ.filter fun u : Fin (m * b + b_p) → Bool =>
            R u = stv01Enc p m r b b_p f u).card := by ring
      _ ≤ 4 * invEps * ((∑ q_vec : Fin m → Fin Q, goodQ q_vec) + Tail.card * 2 ^ b_p) :=
          Nat.mul_le_mul_left _ htotal_eq
  have hub1 : Q ^ m * ((2 * invEps) * (p ^ m * 2 ^ b_p) + 2 * (p ^ m * 2 ^ b_p)) ≤
      (2 * invEps + 2) * ((2 ^ b) ^ m * 2 ^ b_p) := by
    calc _ = (2 * invEps + 2) * ((Q ^ m * p ^ m) * 2 ^ b_p) := by ring
      _ ≤ (2 * invEps + 2) * ((2 ^ b) ^ m * 2 ^ b_p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQp_pow)
  have hub2 : 4 * invEps * (Tail.card * 2 ^ b_p) ≤ (2 ^ b) ^ m * 2 ^ b_p := by
    calc 4 * invEps * (Tail.card * 2 ^ b_p) = (4 * invEps * Tail.card) * 2 ^ b_p := by ring
      _ ≤ (2 ^ b) ^ m * 2 ^ b_p := Nat.mul_le_mul_right _ hTail_small
  nlinarith

end SubcubeLDEAndEncoding

/-! ## Section 3: Straight-Line `B2Circuit` Synthesis and Field-Program Compiler -/

section CircuitSynthesis

/-- Monotonicity of `B2Out.valid` under enlarging the wire bound. -/
theorem b2Out_valid_mono_stv {o : B2Out} {k₁ k₂ : ℕ} (h : o.valid k₁ = true) (hle : k₁ ≤ k₂) :
    o.valid k₂ = true := by
  cases o with
  | const _ => rfl
  | wire idx _ =>
      simp only [B2Out.valid, decide_eq_true_eq] at h ⊢
      omega

/-- Evaluating a `B2Out` is stable when additional `B2Gate`s are appended after it. -/
theorem b2Out_eval_append_stable {o : B2Out} {vals : PNP.OracleCircuit.Word}
    (ext : List B2Gate) (ho : o.valid vals.length = true) :
    o.eval (evalB2Gates ext vals) = o.eval vals := by
  cases o with
  | const _ => rfl
  | wire idx neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at ho
      simp only [B2Out.eval, evalB2Gates_prefix ext vals ho]

/-- Helper: validity of `translateB2Gate 0 oL oR op`. -/
private theorem translateB2Gate_valid {bound : ℕ} (hb : 1 ≤ bound) {oL oR : B2Out}
    (hL : oL.valid bound = true) (hR : oR.valid bound = true) (op : B2Op) :
    (translateB2Gate 0 oL oR op).lhs < bound ∧ (translateB2Gate 0 oL oR op).rhs < bound := by
  cases oL <;> cases oR <;>
    simp only [translateB2Gate, B2Out.valid, decide_eq_true_eq] at hL hR ⊢ <;>
    exact ⟨by omega, by omega⟩

/-- Helper: semantics of `translateB2Gate 0 oL oR op`. -/
private theorem translateB2Gate_eval (oL oR : B2Out) (op : B2Op)
    (vals : PNP.OracleCircuit.Word) :
    let g := translateB2Gate 0 oL oR op
    g.op.eval (PNP.OracleCircuit.lookup vals g.lhs) (PNP.OracleCircuit.lookup vals g.rhs) =
      op.eval (oL.eval vals) (oR.eval vals) := by
  cases oL with
  | const cL =>
      cases oR with
      | const cR => simp [translateB2Gate, B2Out.eval]
      | wire iR nR => cases nR <;> simp [translateB2Gate, B2Out.eval]
  | wire iL nL =>
      cases oR with
      | const cR => cases nL <;> simp [translateB2Gate, B2Out.eval]
      | wire iR nR => cases nL <;> cases nR <;> simp [translateB2Gate, B2Out.eval]

/-- Emit a 3-gate `B2` multiplexer `ITE(oSel, oT, oF)` on arbitrary valid `B2Out` wires. -/
def emitMuxOut (n : ℕ) (oSel oT oF : B2Out) (gs : List B2Gate) : B2Out × List B2Gate :=
  let g1 := translateB2Gate 0 oSel oT B2Op.andOp
  let g2 := translateB2Gate 0 (oSel.applyNeg true) oF B2Op.andOp
  let idx1 := n + gs.length
  let idx2 := idx1 + 1
  let g3 : B2Gate := ⟨B2Op.orOp, idx1, idx2⟩
  (.wire (idx2 + 1) false, gs ++ [g1, g2, g3])

/-- Exact specification of `emitMuxOut` (adds 3 gates, computes `if oSel then oT else oF`). -/
theorem emitMuxOut_spec {n : ℕ} (hn : 1 ≤ n) {oSel oT oF : B2Out} {gs : List B2Gate}
    (hgs : B2GatesWF n gs) (hSel : oSel.valid (n + gs.length) = true)
    (hT : oT.valid (n + gs.length) = true) (hF : oF.valid (n + gs.length) = true) :
    let res := emitMuxOut n oSel oT oF gs
    res.2.length = gs.length + 3 ∧
    B2GatesWF n res.2 ∧
    res.1.valid (n + res.2.length) = true ∧
    (∃ ext, res.2 = gs ++ ext) ∧
    ∀ z : PNP.OracleCircuit.Word,
      res.1.eval (evalB2Gates res.2 (padInput n z)) =
        if oSel.eval (evalB2Gates gs (padInput n z)) then
          oT.eval (evalB2Gates gs (padInput n z))
        else
          oF.eval (evalB2Gates gs (padInput n z)) := by
  dsimp only [emitMuxOut]
  have hSelNeg : (oSel.applyNeg true).valid (n + gs.length) = true := by
    cases oSel <;> exact hSel
  have hg1 := translateB2Gate_valid (by omega) hSel hT B2Op.andOp
  have hg2 := translateB2Gate_valid (by omega) hSelNeg hF B2Op.andOp
  have hwf : B2GatesWF n (gs ++ [translateB2Gate 0 oSel oT B2Op.andOp,
      translateB2Gate 0 (oSel.applyNeg true) oF B2Op.andOp,
      ⟨B2Op.orOp, n + gs.length, n + gs.length + 1⟩]) := by
    intro i hi
    by_cases hilt : i < gs.length
    · rw [List.getElem_append_left hilt]; exact hgs i hilt
    · rw [List.getElem_append_right (Nat.le_of_not_lt hilt)]
      have hidx : i - gs.length = 0 ∨ i - gs.length = 1 ∨ i - gs.length = 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
      rcases hidx with h | h | h <;>
        simp only [h, List.getElem_cons_zero, List.getElem_cons_succ]
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
  refine ⟨by simp, hwf, decide_eq_true (by simp; omega), ⟨_, rfl⟩, fun z => ?_⟩
  let vals := evalB2Gates gs (padInput n z)
  have hvals_len : vals.length = n + gs.length := by
    dsimp only [vals]; rw [evalB2Gates_length, padInput_length]
  let g1 := translateB2Gate 0 oSel oT B2Op.andOp
  let g2 := translateB2Gate 0 (oSel.applyNeg true) oF B2Op.andOp
  have hand_ev : ∀ a b : Bool, B2Op.andOp.eval a b = (a && b) := by
    intro a b; cases a <;> cases b <;> rfl
  let v1 := g1.op.eval (PNP.OracleCircuit.lookup vals g1.lhs) (PNP.OracleCircuit.lookup vals g1.rhs)
  have hv1 : v1 = (oSel.eval vals && oT.eval vals) := by
    have ht := translateB2Gate_eval oSel oT B2Op.andOp vals
    rw [hand_ev] at ht; exact ht
  let vals1 := vals ++ [v1]
  have hvals1_len : vals1.length = n + gs.length + 1 := by simp [vals1, hvals_len]
  have hv2 : g2.op.eval (PNP.OracleCircuit.lookup vals1 g2.lhs)
      (PNP.OracleCircuit.lookup vals1 g2.rhs) = (!(oSel.eval vals) && oF.eval vals) := by
    have ht := translateB2Gate_eval (oSel.applyNeg true) oF B2Op.andOp vals1
    rw [hand_ev] at ht
    have hsel1 : (oSel.applyNeg true).eval vals1 = !(oSel.eval vals) := by
      have hstab := b2Out_eval_append_stable (o := oSel.applyNeg true) [g1] (hvals_len.symm ▸ hSelNeg)
      have hneg : (oSel.applyNeg true).eval vals = !(oSel.eval vals) := by
        cases oSel <;> simp [B2Out.applyNeg, B2Out.eval]
      simpa [vals1, evalB2Gates, v1, hneg] using hstab
    have hF1 : oF.eval vals1 = oF.eval vals := by
      simpa [vals1, evalB2Gates, v1] using
        b2Out_eval_append_stable (o := oF) [g1] (hvals_len.symm ▸ hF)
    rw [hsel1, hF1] at ht; exact ht
  rw [evalB2Gates_append]
  dsimp only [evalB2Gates]
  change xor (PNP.OracleCircuit.lookup
    ((vals1 ++ [g2.op.eval (PNP.OracleCircuit.lookup vals1 g2.lhs)
        (PNP.OracleCircuit.lookup vals1 g2.rhs)]) ++
      [B2Op.orOp.eval
        (PNP.OracleCircuit.lookup
          (vals1 ++ [g2.op.eval (PNP.OracleCircuit.lookup vals1 g2.lhs)
            (PNP.OracleCircuit.lookup vals1 g2.rhs)]) (n + gs.length))
        (PNP.OracleCircuit.lookup
          (vals1 ++ [g2.op.eval (PNP.OracleCircuit.lookup vals1 g2.lhs)
            (PNP.OracleCircuit.lookup vals1 g2.rhs)]) (n + gs.length + 1))])
    (n + gs.length + 1 + 1)) false = if oSel.eval vals then oT.eval vals else oF.eval vals
  rw [lookup_append_singleton_eq (by simp [hvals1_len]),
    lookup_append_left_lt (by omega : n + gs.length < vals1.length),
    lookup_append_singleton_eq hvals_len, lookup_append_singleton_eq hvals1_len,
    hv2, hv1, Bool.xor_false]
  cases oSel.eval vals <;> cases oT.eval vals <;> cases oF.eval vals <;> rfl

/-- Synthesize a truth-table `B2` mux tree computing any Boolean function `f` on arbitrary valid
wires `ws : List B2Out`, adding at most `3 * 2 ^ ws.length` gates. -/
def emitTTOut (n : ℕ) : (ws : List B2Out) → ((Fin ws.length → Bool) → Bool) →
    List B2Gate → B2Out × List B2Gate
  | [], f, gs => (.const (f Fin.elim0), gs)
  | w :: ws, f, gs =>
      let fF : (Fin ws.length → Bool) → Bool := fun v => f (Fin.cases false v)
      let fT : (Fin ws.length → Bool) → Bool := fun v => f (Fin.cases true v)
      let rF := emitTTOut n ws fF gs
      let rT := emitTTOut n ws fT rF.2
      emitMuxOut n w rT.1 rF.1 rT.2

/-- Exact specification of `emitTTOut` (adds at most `3 * (2 ^ ws.length - 1)` gates). -/
theorem emitTTOut_spec {n : ℕ} (hn : 1 ≤ n) :
    ∀ (ws : List B2Out) (f : (Fin ws.length → Bool) → Bool) (gs : List B2Gate),
      B2GatesWF n gs → (∀ w ∈ ws, w.valid (n + gs.length) = true) →
      let res := emitTTOut n ws f gs
      res.2.length ≤ gs.length + 3 * (2 ^ ws.length - 1) ∧
      B2GatesWF n res.2 ∧
      res.1.valid (n + res.2.length) = true ∧
      (∃ ext, res.2 = gs ++ ext) ∧
      ∀ z : PNP.OracleCircuit.Word,
        res.1.eval (evalB2Gates res.2 (padInput n z)) =
          f (fun i => (ws.get i).eval (evalB2Gates gs (padInput n z))) := by
  intro ws
  induction ws with
  | nil =>
      intro f gs hgs _
      refine ⟨by simp [emitTTOut], hgs, rfl, ⟨[], by simp [emitTTOut]⟩, fun z => ?_⟩
      simp only [emitTTOut, B2Out.eval]
      congr 1; funext i; exact Fin.elim0 i
  | cons w ws ih =>
      intro f gs hgs hws
      have hw : w.valid (n + gs.length) = true := hws w List.mem_cons_self
      have hws' : ∀ u ∈ ws, u.valid (n + gs.length) = true :=
        fun u hu => hws u (List.mem_cons_of_mem w hu)
      let fF : (Fin ws.length → Bool) → Bool := fun v => f (Fin.cases false v)
      let fT : (Fin ws.length → Bool) → Bool := fun v => f (Fin.cases true v)
      set rF := emitTTOut n ws fF gs
      obtain ⟨hF_len, hF_wf, hF_val, ⟨extF, hF_ext⟩, hF_ev⟩ := ih fF gs hgs hws'
      have hws_F : ∀ u ∈ ws, u.valid (n + rF.2.length) = true := fun u hu =>
        b2Out_valid_mono_stv (hws' u hu) (by rw [hF_ext, List.length_append]; omega)
      set rT := emitTTOut n ws fT rF.2
      obtain ⟨hT_len, hT_wf, hT_val, ⟨extT, hT_ext⟩, hT_ev⟩ := ih fT rF.2 hF_wf hws_F
      have hlen_le_T : gs.length ≤ rT.2.length := by
        rw [hT_ext, hF_ext, List.length_append, List.length_append]; omega
      have hlen_F_T : rF.2.length ≤ rT.2.length := by
        rw [hT_ext, List.length_append]; omega
      have hw_T : w.valid (n + rT.2.length) = true := b2Out_valid_mono_stv hw (by omega)
      have hF_val_T : rF.1.valid (n + rT.2.length) = true :=
        b2Out_valid_mono_stv hF_val (Nat.add_le_add_left hlen_F_T n)
      obtain ⟨hM_len, hM_wf, hM_val, ⟨extM, hM_ext⟩, hM_ev⟩ :=
        emitMuxOut_spec hn hT_wf hw_T hT_val hF_val_T
      refine ⟨?_, hM_wf, hM_val, ⟨extF ++ extT ++ extM, ?_⟩, fun z => ?_⟩
      · change (emitMuxOut n w rT.1 rF.1 rT.2).2.length ≤ gs.length + 3 * (2 ^ (ws.length + 1) - 1)
        have h4 : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by omega)
        have hT_l : rT.2.length ≤ rF.2.length + 3 * (2 ^ ws.length - 1) := hT_len
        have hF_l : rF.2.length ≤ gs.length + 3 * (2 ^ ws.length - 1) := hF_len
        rw [hM_len, pow_succ]
        omega
      · change (emitMuxOut n w rT.1 rF.1 rT.2).2 = gs ++ (extF ++ extT ++ extM)
        rw [hM_ext, hT_ext, hF_ext, List.append_assoc, List.append_assoc, List.append_assoc]
      · change (emitMuxOut n w rT.1 rF.1 rT.2).1.eval
            (evalB2Gates (emitMuxOut n w rT.1 rF.1 rT.2).2 (padInput n z)) = _
        rw [hM_ev z]
        have hvals0_len : (evalB2Gates gs (padInput n z)).length = n + gs.length := by
          rw [evalB2Gates_length, padInput_length]
        have hvalsF_len : (evalB2Gates rF.2 (padInput n z)).length = n + rF.2.length := by
          rw [evalB2Gates_length, padInput_length]
        have hw_stab : w.eval (evalB2Gates rT.2 (padInput n z)) =
            w.eval (evalB2Gates gs (padInput n z)) := by
          rw [hT_ext, hF_ext, List.append_assoc, evalB2Gates_append]
          exact b2Out_eval_append_stable (extF ++ extT) (hvals0_len.symm ▸ hw)
        have hF_stab : rF.1.eval (evalB2Gates rT.2 (padInput n z)) =
            rF.1.eval (evalB2Gates rF.2 (padInput n z)) := by
          rw [hT_ext, evalB2Gates_append]
          exact b2Out_eval_append_stable extT (hvalsF_len.symm ▸ hF_val)
        have hws_stab : (fun i : Fin ws.length => (ws.get i).eval (evalB2Gates rF.2 (padInput n z))) =
            fun i : Fin ws.length => (ws.get i).eval (evalB2Gates gs (padInput n z)) := by
          funext i
          rw [hF_ext, evalB2Gates_append]
          exact b2Out_eval_append_stable extF (hvals0_len.symm ▸ hws' (ws.get i) (List.get_mem ws i))
        rw [hw_stab, hF_stab, hT_ev z, hF_ev z, hws_stab]
        have harg : ∀ b : Bool,
            Fin.cases b (fun i : Fin ws.length => (ws.get i).eval (evalB2Gates gs (padInput n z))) =
            fun i : Fin (w :: ws).length =>
              if i.val = 0 then b
              else ((w :: ws).get i).eval (evalB2Gates gs (padInput n z)) := by
          intro b; funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        cases hwb : w.eval (evalB2Gates gs (padInput n z)) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, fF]
            congr 1; funext i
            refine Fin.cases ?_ ?_ i
            · simpa using hwb.symm
            · intro j; rfl
        | true =>
            simp only [↓reduceIte, fT]
            congr 1; funext i
            refine Fin.cases ?_ ?_ i
            · simpa using hwb.symm
            · intro j; rfl

/-- DP step for majority circuit: given `dp` where `dp[c]` computes "at least `c` prior bits are true",
updates `dp` after incorporating one more wire `w` using `M` `emitMuxOut` calls. -/
def emitMajStep (n : ℕ) (w : B2Out) (dp : List B2Out) (gs : List B2Gate) :
    List B2Out × List B2Gate :=
  let rec go : (prev : B2Out) → List B2Out → List B2Gate → List B2Out × List B2Gate
    | _, [], g => ([], g)
    | prev, cur :: rest, g =>
        let r1 := emitMuxOut n w prev cur g
        let r2 := go cur rest r1.2
        (r1.1 :: r2.1, r2.2)
  match dp with
  | [] => ([], gs)
  | d0 :: ds =>
      let res := go d0 ds gs
      (d0 :: res.1, res.2)

/-- Specification of `emitMajStep.go`: advances the threshold DP by one wire `w`. -/
private theorem emitMajStep_go_spec {n : ℕ} (hn : 1 ≤ n) (w : B2Out) :
    ∀ (prev : B2Out) (rest : List B2Out) (gs : List B2Gate),
      B2GatesWF n gs →
      w.valid (n + gs.length) = true →
      prev.valid (n + gs.length) = true →
      (∀ u ∈ rest, u.valid (n + gs.length) = true) →
      let res := emitMajStep.go n w prev rest gs
      res.1.length = rest.length ∧
      res.2.length = gs.length + 3 * rest.length ∧
      B2GatesWF n res.2 ∧
      (∀ u ∈ res.1, u.valid (n + res.2.length) = true) ∧
      (∃ ext, res.2 = gs ++ ext) ∧
      ∀ (z : PNP.OracleCircuit.Word) (c : ℕ) (hc : c < res.1.length),
        (res.1[c]'hc).eval (evalB2Gates res.2 (padInput n z)) =
          if w.eval (evalB2Gates gs (padInput n z)) then
            (if c = 0 then prev else rest.getD (c - 1) (.const false)).eval
              (evalB2Gates gs (padInput n z))
          else
            (rest.getD c (.const false)).eval (evalB2Gates gs (padInput n z)) := by
  intro prev rest
  induction rest generalizing prev with
  | nil =>
      intro gs hgs _ _ _
      exact ⟨rfl, by simp [emitMajStep.go], hgs, (fun _ h => by cases h),
        ⟨[], by simp [emitMajStep.go]⟩, fun _ _ hc => absurd hc (Nat.not_lt_zero _)⟩
  | cons cur rest ih =>
      intro gs hgs hw hprev hrest
      have hcur : cur.valid (n + gs.length) = true := hrest cur List.mem_cons_self
      have hrest' : ∀ u ∈ rest, u.valid (n + gs.length) = true :=
        fun u hu => hrest u (List.mem_cons_of_mem cur hu)
      set r1 := emitMuxOut n w prev cur gs
      obtain ⟨h1_len, h1_wf, h1_val, ⟨ext1, h1_ext⟩, h1_ev⟩ :=
        emitMuxOut_spec hn hgs hw hprev hcur
      have hmono : gs.length ≤ r1.2.length := by rw [h1_ext, List.length_append]; omega
      set r2 := emitMajStep.go n w cur rest r1.2
      obtain ⟨h2_len, h2_glen, h2_wf, h2_val, ⟨ext2, h2_ext⟩, h2_ev⟩ :=
        ih cur r1.2 h1_wf (b2Out_valid_mono_stv hw (by omega))
          (b2Out_valid_mono_stv hcur (by omega))
          (fun u hu => b2Out_valid_mono_stv (hrest' u hu) (by omega))
      have h2l : r2.1.length = rest.length := h2_len
      refine ⟨?_, ?_, h2_wf, ?_, ⟨ext1 ++ ext2, ?_⟩, ?_⟩
      · change (r1.1 :: r2.1).length = (cur :: rest).length
        simp only [List.length_cons, h2l]
      · change r2.2.length = gs.length + 3 * (cur :: rest).length
        rw [h2_glen, h1_len, List.length_cons]; omega
      · intro u hu
        change u ∈ r1.1 :: r2.1 at hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · change r1.1.valid (n + r2.2.length) = true
          have h2le : r1.2.length ≤ r2.2.length := by rw [h2_ext, List.length_append]; omega
          exact b2Out_valid_mono_stv h1_val (Nat.add_le_add_left h2le n)
        · exact h2_val u hu'
      · change r2.2 = gs ++ (ext1 ++ ext2)
        rw [h2_ext, h1_ext, List.append_assoc]
      · intro z c hc
        have hvals0_len : (evalB2Gates gs (padInput n z)).length = n + gs.length := by
          rw [evalB2Gates_length, padInput_length]
        have hvals1_len : (evalB2Gates r1.2 (padInput n z)).length = n + r1.2.length := by
          rw [evalB2Gates_length, padInput_length]
        let L := r1.1 :: r2.1
        cases c with
        | zero =>
            dsimp only [emitMajStep.go] at hc ⊢
            change (L[0]'hc).eval (evalB2Gates r2.2 (padInput n z)) = _
            have hL0 : L[0]'hc = r1.1 := rfl
            rw [hL0, h2_ext, evalB2Gates_append,
              b2Out_eval_append_stable ext2 (hvals1_len.symm ▸ h1_val)]
            simpa using h1_ev z
        | succ c' =>
            dsimp only [emitMajStep.go] at hc ⊢
            change (L[c' + 1]'hc).eval (evalB2Gates r2.2 (padInput n z)) = _
            have hc' : c' < r2.1.length := by simpa [L] using hc
            have hLs : L[c' + 1]'hc = r2.1[c']'hc' := rfl
            rw [hLs, h2_ev z c' hc']
            have hw_s : w.eval (evalB2Gates r1.2 (padInput n z)) = w.eval (evalB2Gates gs (padInput n z)) := by
              rw [h1_ext, evalB2Gates_append]
              exact b2Out_eval_append_stable ext1 (hvals0_len.symm ▸ hw)
            have hcur_s : cur.eval (evalB2Gates r1.2 (padInput n z)) = cur.eval (evalB2Gates gs (padInput n z)) := by
              rw [h1_ext, evalB2Gates_append]
              exact b2Out_eval_append_stable ext1 (hvals0_len.symm ▸ hcur)
            rw [hw_s]
            cases w.eval (evalB2Gates gs (padInput n z)) with
            | true =>
                simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
                cases c' with
                | zero => simpa using hcur_s
                | succ c'' =>
                    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
                      List.getD_cons_succ]
                    have hc'' : c'' < rest.length := by omega
                    rw [List.getD_eq_getElem _ _ hc'', h1_ext, evalB2Gates_append,
                      b2Out_eval_append_stable ext1 (hvals0_len.symm ▸ hrest' _ (List.getElem_mem hc''))]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, List.getD_cons_succ]
                have hc'' : c' < rest.length := by omega
                rw [List.getD_eq_getElem _ _ hc'', h1_ext, evalB2Gates_append,
                  b2Out_eval_append_stable ext1 (hvals0_len.symm ▸ hrest' _ (List.getElem_mem hc''))]

/-- Majority-vote `B2` circuit on a list of wires `ws`: returns `true` iff
`ws.length < 2 * (count of true wires in ws)`, adding at most `3 * ws.length ^ 2` gates. -/
def emitMajOut (n : ℕ) (ws : List B2Out) (gs : List B2Gate) : B2Out × List B2Gate :=
  let initDP : List B2Out := .const true :: List.replicate ws.length (.const false)
  let rec foldW : List B2Out → List B2Out → List B2Gate → List B2Out × List B2Gate
    | [], dp, g => (dp, g)
    | w :: rest, dp, g =>
        let r := emitMajStep n w dp g
        foldW rest r.1 r.2
  let final := foldW ws initDP gs
  (final.1.getD (ws.length / 2 + 1) (.const false), final.2)

/-- Exact specification of `emitMajOut`. -/
theorem emitMajOut_spec {n : ℕ} (hn : 1 ≤ n) (ws : List B2Out) (gs : List B2Gate)
    (hgs : B2GatesWF n gs) (hws : ∀ w ∈ ws, w.valid (n + gs.length) = true) :
    let res := emitMajOut n ws gs
    res.2.length ≤ gs.length + 3 * ws.length ^ 2 ∧
    B2GatesWF n res.2 ∧
    res.1.valid (n + res.2.length) = true ∧
    (∃ ext, res.2 = gs ++ ext) ∧
    ∀ z : PNP.OracleCircuit.Word,
      res.1.eval (evalB2Gates res.2 (padInput n z)) =
        decide (ws.length < 2 * (ws.filter fun w => w.eval (evalB2Gates gs (padInput n z))).length) := by
  have hfold : ∀ (rem : List B2Out) (M : ℕ) (dp : List B2Out) (g0 : List B2Gate)
      (prevTrue : PNP.OracleCircuit.Word → ℕ),
      dp.length = M + 1 →
      B2GatesWF n g0 →
      (∀ w ∈ rem, w.valid (n + g0.length) = true) →
      (∀ u ∈ dp, u.valid (n + g0.length) = true) →
      (∀ (z : PNP.OracleCircuit.Word) (c : ℕ) (hc : c < dp.length),
        (dp[c]'hc).eval (evalB2Gates g0 (padInput n z)) = decide (c ≤ prevTrue z)) →
      let res := emitMajOut.foldW n rem dp g0
      res.1.length = M + 1 ∧
      res.2.length = g0.length + 3 * M * rem.length ∧
      B2GatesWF n res.2 ∧
      (∀ u ∈ res.1, u.valid (n + res.2.length) = true) ∧
      (∃ ext, res.2 = g0 ++ ext) ∧
      ∀ (z : PNP.OracleCircuit.Word) (c : ℕ) (hc : c < res.1.length),
        (res.1[c]'hc).eval (evalB2Gates res.2 (padInput n z)) =
          decide (c ≤ prevTrue z + (rem.filter fun w => w.eval (evalB2Gates g0 (padInput n z))).length) := by
    intro rem
    induction rem with
    | nil =>
        intro M dp g0 prevTrue hdp hg0 _ hdp_v hdp_ev
        refine ⟨hdp, by simp [emitMajOut.foldW], hg0, hdp_v, ⟨[], by simp [emitMajOut.foldW]⟩,
          fun z c hc => by
            dsimp only [emitMajOut.foldW] at hc ⊢
            simpa using hdp_ev z c hc⟩
    | cons w rest ih =>
        intro M dp g0 prevTrue hdp hg0 hrem hdp_v hdp_ev
        cases dp with
        | nil => simp at hdp
        | cons d0 ds =>
            have hds_len : ds.length = M := by simpa using hdp
            have hw : w.valid (n + g0.length) = true := hrem w List.mem_cons_self
            have hrest : ∀ u ∈ rest, u.valid (n + g0.length) = true :=
              fun u hu => hrem u (List.mem_cons_of_mem w hu)
            have hd0 : d0.valid (n + g0.length) = true := hdp_v d0 List.mem_cons_self
            have hds : ∀ u ∈ ds, u.valid (n + g0.length) = true :=
              fun u hu => hdp_v u (List.mem_cons_of_mem d0 hu)
            obtain ⟨hs_len, hs_glen, hs_wf, hs_val, ⟨extS, hs_ext⟩, hs_ev⟩ :=
              emitMajStep_go_spec hn w d0 ds g0 hg0 hw hd0 hds
            let r := emitMajStep n w (d0 :: ds) g0
            have hr_len : r.1.length = M + 1 := by simp [r, emitMajStep, hs_len, hds_len]
            have hr_glen : r.2.length = g0.length + 3 * M := by simp [r, emitMajStep, hs_glen, hds_len]
            have hr_ext : r.2 = g0 ++ extS := hs_ext
            have hmono : g0.length ≤ r.2.length := by rw [hr_ext, List.length_append]; omega
            have hr_val : ∀ u ∈ r.1, u.valid (n + r.2.length) = true := by
              intro u hu
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact b2Out_valid_mono_stv hd0 (by omega)
              · exact hs_val u hu'
            have hr_ev : ∀ (z : PNP.OracleCircuit.Word) (c : ℕ) (hc : c < r.1.length),
                (r.1[c]'hc).eval (evalB2Gates r.2 (padInput n z)) =
                  decide (c ≤ prevTrue z + if w.eval (evalB2Gates g0 (padInput n z)) then 1 else 0) := by
              intro z c hc
              have hvals0_len : (evalB2Gates g0 (padInput n z)).length = n + g0.length := by
                rw [evalB2Gates_length, padInput_length]
              cases c with
              | zero =>
                  dsimp only [r, emitMajStep] at hc ⊢
                  rw [List.getElem_cons_zero, hs_ext, evalB2Gates_append,
                    b2Out_eval_append_stable extS (hvals0_len.symm ▸ hd0)]
                  have h0 := hdp_ev z 0 (by omega)
                  simpa using h0
              | succ c' =>
                  dsimp only [r, emitMajStep] at hc ⊢
                  have hc' : c' < (emitMajStep.go n w d0 ds g0).1.length := by simpa using hc
                  rw [List.getElem_cons_succ, hs_ev z c' hc']
                  cases hwb : w.eval (evalB2Gates g0 (padInput n z)) with
                  | true =>
                      simp only [↓reduceIte]
                      cases c' with
                      | zero =>
                          have h0 := hdp_ev z 0 (by omega)
                          simp only [List.getElem_cons_zero, Nat.zero_le, decide_true] at h0
                          simp [h0]
                      | succ c'' =>
                          have hc'' : c'' < ds.length := by omega
                          have hprev := hdp_ev z (c'' + 1) (by omega)
                          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                            Nat.add_sub_cancel, List.getD_eq_getElem _ _ hc'']
                          simp only [List.getElem_cons_succ] at hprev
                          rw [hprev]; simp
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
                      have hc'_ds : c' < ds.length := by omega
                      have hcur := hdp_ev z (c' + 1) (by omega)
                      rw [List.getD_eq_getElem _ _ hc'_ds]
                      simpa using hcur
            obtain ⟨hf_len, hf_glen, hf_wf, hf_val, ⟨extF, hf_ext⟩, hf_ev⟩ :=
              ih M r.1 r.2 (fun z => prevTrue z + if w.eval (evalB2Gates g0 (padInput n z)) then 1 else 0)
                hr_len hs_wf
                (fun u hu => b2Out_valid_mono_stv (hrest u hu) (by omega))
                hr_val hr_ev
            refine ⟨hf_len, ?_, hf_wf, hf_val, ⟨extS ++ extF, ?_⟩, fun z c hc => ?_⟩
            · dsimp only [emitMajOut.foldW]
              rw [hf_glen, hr_glen]; simp only [List.length_cons]; ring
            · dsimp only [emitMajOut.foldW]
              rw [hf_ext, hr_ext, List.append_assoc]
            · dsimp only [emitMajOut.foldW]
              rw [hf_ev z c hc]
              have hvals0_len : (evalB2Gates g0 (padInput n z)).length = n + g0.length := by
                rw [evalB2Gates_length, padInput_length]
              have hfilt : (rest.filter fun u => u.eval (evalB2Gates r.2 (padInput n z))) =
                  (rest.filter fun u => u.eval (evalB2Gates g0 (padInput n z))) := by
                refine List.filter_congr fun u hu => ?_
                rw [hr_ext, evalB2Gates_append, b2Out_eval_append_stable extS (hvals0_len.symm ▸ hrest u hu)]
              rw [hfilt, List.filter_cons]
              cases w.eval (evalB2Gates g0 (padInput n z)) <;> simp [Nat.add_assoc, Nat.add_comm]
  let initDP : List B2Out := .const true :: List.replicate ws.length (.const false)
  have hinit_len : initDP.length = ws.length + 1 := by simp [initDP]
  have hinit_val : ∀ u ∈ initDP, u.valid (n + gs.length) = true := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · rfl
    · rw [List.mem_replicate] at hu'; rw [hu'.2]; rfl
  have hinit_ev : ∀ (z : PNP.OracleCircuit.Word) (c : ℕ) (hc : c < initDP.length),
      (initDP[c]'hc).eval (evalB2Gates gs (padInput n z)) = decide (c ≤ 0) := by
    intro z c hc
    cases c with
    | zero => rfl
    | succ c' =>
        simp only [initDP, List.getElem_cons_succ, List.getElem_replicate, B2Out.eval]
        exact (decide_eq_false (by omega)).symm
  obtain ⟨hf_len, hf_glen, hf_wf, hf_val, ⟨extF, hf_ext⟩, hf_ev⟩ :=
    hfold ws ws.length initDP gs (fun _ => 0) hinit_len hgs hws hinit_val hinit_ev
  refine ⟨?_, hf_wf, ?_, ⟨extF, hf_ext⟩, fun z => ?_⟩
  · dsimp only [emitMajOut]
    rw [hf_glen, sq, mul_assoc]
  · dsimp only [emitMajOut]
    set res := emitMajOut.foldW n ws initDP gs
    by_cases hlt : ws.length / 2 + 1 < res.1.length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact hf_val _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; rfl
  · dsimp only [emitMajOut]
    set res := emitMajOut.foldW n ws initDP gs
    by_cases hw0 : ws.length = 0
    · have hnil : ws = [] := List.eq_nil_of_length_eq_zero hw0
      subst hnil
      simp [res, emitMajOut.foldW, initDP, B2Out.eval]
    · have hlt : ws.length / 2 + 1 < res.1.length := by omega
      rw [List.getD_eq_getElem _ _ hlt, hf_ev z (ws.length / 2 + 1) hlt, zero_add]
      have hiff : ws.length / 2 + 1 ≤ (ws.filter fun w => w.eval (evalB2Gates gs (padInput n z))).length ↔
          ws.length < 2 * (ws.filter fun w => w.eval (evalB2Gates gs (padInput n z))).length := by
        omega
      simp only [hiff]

/-- Upper bound on `B2Gate`s emitted per `FGate` at bit-width `b_p`. -/
def fgateCompileCost (b_p : ℕ) : ℕ :=
  3 * (b_p + 1) * 2 ^ (2 * b_p) + 3 * b_p

/-- Compile a `b_p`-bit vector of Boolean functions on `ws` into `Fin b_p → B2Out`. -/
def emitTTVec (n b_p : ℕ) (ws : List B2Out) (f : Fin b_p → (Fin ws.length → Bool) → Bool)
    (gs : List B2Gate) : (Fin b_p → B2Out) × List B2Gate :=
  let rec go : (k : ℕ) → k ≤ b_p → List B2Gate → (Fin k → B2Out) × List B2Gate
    | 0, _, g => (Fin.elim0, g)
    | k + 1, hk, g =>
        let rPrev := go k (Nat.le_of_succ_le hk) g
        let rCur := emitTTOut n ws (f ⟨k, hk⟩) rPrev.2
        (fun i => if h : i.val < k then rPrev.1 ⟨i.val, h⟩ else rCur.1, rCur.2)
  go b_p (le_refl b_p) gs

/-- Specification of `emitTTVec`. -/
theorem emitTTVec_spec {n b_p : ℕ} (hn : 1 ≤ n) (ws : List B2Out)
    (f : Fin b_p → (Fin ws.length → Bool) → Bool) (gs : List B2Gate)
    (hgs : B2GatesWF n gs) (hws : ∀ w ∈ ws, w.valid (n + gs.length) = true) :
    let res := emitTTVec n b_p ws f gs
    res.2.length ≤ gs.length + b_p * (3 * 2 ^ ws.length) ∧
    B2GatesWF n res.2 ∧
    (∀ j : Fin b_p, (res.1 j).valid (n + res.2.length) = true) ∧
    (∃ ext, res.2 = gs ++ ext) ∧
    ∀ (z : PNP.OracleCircuit.Word) (j : Fin b_p),
      (res.1 j).eval (evalB2Gates res.2 (padInput n z)) =
        f j (fun i => (ws.get i).eval (evalB2Gates gs (padInput n z))) := by
  have hgo : ∀ (k : ℕ) (hk : k ≤ b_p),
      let res := emitTTVec.go n b_p ws f k hk gs
      res.2.length ≤ gs.length + k * (3 * 2 ^ ws.length) ∧
      B2GatesWF n res.2 ∧
      (∀ j : Fin k, (res.1 j).valid (n + res.2.length) = true) ∧
      (∃ ext, res.2 = gs ++ ext) ∧
      ∀ (z : PNP.OracleCircuit.Word) (j : Fin k),
        (res.1 j).eval (evalB2Gates res.2 (padInput n z)) =
          f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
            (fun i => (ws.get i).eval (evalB2Gates gs (padInput n z))) := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact ⟨by simp [emitTTVec.go], hgs, fun j => Fin.elim0 j, ⟨[], by simp [emitTTVec.go]⟩,
          fun _ j => Fin.elim0 j⟩
    | succ k ih =>
        intro hk
        set rP := emitTTVec.go n b_p ws f k (Nat.le_of_succ_le hk) gs
        obtain ⟨hP_len, hP_wf, hP_val, ⟨extP, hP_ext⟩, hP_ev⟩ := ih (Nat.le_of_succ_le hk)
        have hmonoP : gs.length ≤ rP.2.length := by rw [hP_ext, List.length_append]; omega
        have hwsP : ∀ w ∈ ws, w.valid (n + rP.2.length) = true :=
          fun w hw => b2Out_valid_mono_stv (hws w hw) (by omega)
        set rC := emitTTOut n ws (f ⟨k, hk⟩) rP.2
        obtain ⟨hC_len, hC_wf, hC_val, ⟨extC, hC_ext⟩, hC_ev⟩ :=
          emitTTOut_spec hn ws (f ⟨k, hk⟩) rP.2 hP_wf hwsP
        refine ⟨?_, hC_wf, ?_, ⟨extP ++ extC, ?_⟩, fun z j => ?_⟩
        · change rC.2.length ≤ gs.length + (k + 1) * (3 * 2 ^ ws.length)
          have hC_l : rC.2.length ≤ rP.2.length + 3 * (2 ^ ws.length - 1) := hC_len
          have hP_l : rP.2.length ≤ gs.length + k * (3 * 2 ^ ws.length) := hP_len
          have hstep : 3 * (2 ^ ws.length - 1) ≤ 3 * 2 ^ ws.length :=
            Nat.mul_le_mul_left 3 (Nat.sub_le _ _)
          have : (k + 1) * (3 * 2 ^ ws.length) = k * (3 * 2 ^ ws.length) + 3 * 2 ^ ws.length := by ring
          omega
        · intro j
          change (if h : j.val < k then rP.1 ⟨j.val, h⟩ else rC.1).valid (n + rC.2.length) = true
          by_cases hj : j.val < k
          · simp only [hj, ↓reduceDIte]
            have hCle : rP.2.length ≤ rC.2.length := by rw [hC_ext, List.length_append]; omega
            exact b2Out_valid_mono_stv (hP_val ⟨j.val, hj⟩) (Nat.add_le_add_left hCle n)
          · simp only [hj, ↓reduceDIte]; exact hC_val
        · change rC.2 = gs ++ (extP ++ extC)
          rw [hC_ext, hP_ext, List.append_assoc]
        · change (if h : j.val < k then rP.1 ⟨j.val, h⟩ else rC.1).eval (evalB2Gates rC.2 (padInput n z)) = _
          have hvals0_len : (evalB2Gates gs (padInput n z)).length = n + gs.length := by
            rw [evalB2Gates_length, padInput_length]
          have hvalsP_len : (evalB2Gates rP.2 (padInput n z)).length = n + rP.2.length := by
            rw [evalB2Gates_length, padInput_length]
          by_cases hj : j.val < k
          · simp only [hj, ↓reduceDIte]
            rw [hC_ext, evalB2Gates_append,
              b2Out_eval_append_stable extC (hvalsP_len.symm ▸ hP_val ⟨j.val, hj⟩)]
            exact hP_ev z ⟨j.val, hj⟩
          · simp only [hj, ↓reduceDIte]
            have hjk : j.val = k := by omega
            rw [hC_ev z]
            have hws_stab : (fun i : Fin ws.length => (ws.get i).eval (evalB2Gates rP.2 (padInput n z))) =
                fun i : Fin ws.length => (ws.get i).eval (evalB2Gates gs (padInput n z)) := by
              funext i
              rw [hP_ext, evalB2Gates_append]
              exact b2Out_eval_append_stable extP (hvals0_len.symm ▸ hws _ (List.get_mem ws i))
            rw [hws_stab]
            congr 1; exact Fin.ext hjk.symm
  exact hgo b_p (le_refl b_p)

/-- Emit a `b_p`-bit register mux selecting `regT` if `oSel = true` else `regF`. -/
def emitMuxVec (n b_p : ℕ) (oSel : B2Out) (regT regF : Fin b_p → B2Out) (gs : List B2Gate) :
    (Fin b_p → B2Out) × List B2Gate :=
  let rec go : (k : ℕ) → k ≤ b_p → List B2Gate → (Fin k → B2Out) × List B2Gate
    | 0, _, g => (Fin.elim0, g)
    | k + 1, hk, g =>
        let rPrev := go k (Nat.le_of_succ_le hk) g
        let rCur := emitMuxOut n oSel (regT ⟨k, hk⟩) (regF ⟨k, hk⟩) rPrev.2
        (fun i => if h : i.val < k then rPrev.1 ⟨i.val, h⟩ else rCur.1, rCur.2)
  go b_p (le_refl b_p) gs

/-- Specification of `emitMuxVec`. -/
theorem emitMuxVec_spec {n b_p : ℕ} (hn : 1 ≤ n) (oSel : B2Out) (regT regF : Fin b_p → B2Out)
    (gs : List B2Gate) (hgs : B2GatesWF n gs) (hSel : oSel.valid (n + gs.length) = true)
    (hT : ∀ j, (regT j).valid (n + gs.length) = true)
    (hF : ∀ j, (regF j).valid (n + gs.length) = true) :
    let res := emitMuxVec n b_p oSel regT regF gs
    res.2.length = gs.length + 3 * b_p ∧
    B2GatesWF n res.2 ∧
    (∀ j : Fin b_p, (res.1 j).valid (n + res.2.length) = true) ∧
    (∃ ext, res.2 = gs ++ ext) ∧
    ∀ (z : PNP.OracleCircuit.Word) (j : Fin b_p),
      (res.1 j).eval (evalB2Gates res.2 (padInput n z)) =
        if oSel.eval (evalB2Gates gs (padInput n z)) then
          (regT j).eval (evalB2Gates gs (padInput n z))
        else (regF j).eval (evalB2Gates gs (padInput n z)) := by
  have hgo : ∀ (k : ℕ) (hk : k ≤ b_p),
      let res := emitMuxVec.go n b_p oSel regT regF k hk gs
      res.2.length = gs.length + 3 * k ∧
      B2GatesWF n res.2 ∧
      (∀ j : Fin k, (res.1 j).valid (n + res.2.length) = true) ∧
      (∃ ext, res.2 = gs ++ ext) ∧
      ∀ (z : PNP.OracleCircuit.Word) (j : Fin k),
        (res.1 j).eval (evalB2Gates res.2 (padInput n z)) =
          if oSel.eval (evalB2Gates gs (padInput n z)) then
            (regT ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).eval (evalB2Gates gs (padInput n z))
          else (regF ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).eval (evalB2Gates gs (padInput n z)) := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact ⟨by simp [emitMuxVec.go], hgs, fun j => Fin.elim0 j, ⟨[], by simp [emitMuxVec.go]⟩,
          fun _ j => Fin.elim0 j⟩
    | succ k ih =>
        intro hk
        set rP := emitMuxVec.go n b_p oSel regT regF k (Nat.le_of_succ_le hk) gs
        obtain ⟨hP_len, hP_wf, hP_val, ⟨extP, hP_ext⟩, hP_ev⟩ := ih (Nat.le_of_succ_le hk)
        have hmono : gs.length ≤ rP.2.length := by rw [hP_ext, List.length_append]; omega
        set rC := emitMuxOut n oSel (regT ⟨k, hk⟩) (regF ⟨k, hk⟩) rP.2
        obtain ⟨hC_len, hC_wf, hC_val, ⟨extC, hC_ext⟩, hC_ev⟩ :=
          emitMuxOut_spec hn hP_wf (b2Out_valid_mono_stv hSel (by omega))
            (b2Out_valid_mono_stv (hT ⟨k, hk⟩) (by omega))
            (b2Out_valid_mono_stv (hF ⟨k, hk⟩) (by omega))
        refine ⟨?_, hC_wf, ?_, ⟨extP ++ extC, ?_⟩, fun z j => ?_⟩
        · change rC.2.length = gs.length + 3 * (k + 1)
          rw [hC_len, hP_len]; omega
        · intro j
          change (if h : j.val < k then rP.1 ⟨j.val, h⟩ else rC.1).valid (n + rC.2.length) = true
          by_cases hj : j.val < k
          · simp only [hj, ↓reduceDIte]
            exact b2Out_valid_mono_stv (hP_val ⟨j.val, hj⟩) (by rw [hC_ext, List.length_append]; omega)
          · simp only [hj, ↓reduceDIte]; exact hC_val
        · change rC.2 = gs ++ (extP ++ extC)
          rw [hC_ext, hP_ext, List.append_assoc]
        · change (if h : j.val < k then rP.1 ⟨j.val, h⟩ else rC.1).eval (evalB2Gates rC.2 (padInput n z)) = _
          have hvals0_len : (evalB2Gates gs (padInput n z)).length = n + gs.length := by
            rw [evalB2Gates_length, padInput_length]
          have hvalsP_len : (evalB2Gates rP.2 (padInput n z)).length = n + rP.2.length := by
            rw [evalB2Gates_length, padInput_length]
          by_cases hj : j.val < k
          · simp only [hj, ↓reduceDIte]
            rw [hC_ext, evalB2Gates_append,
              b2Out_eval_append_stable extC (hvalsP_len.symm ▸ hP_val ⟨j.val, hj⟩)]
            exact hP_ev z ⟨j.val, hj⟩
          · simp only [hj, ↓reduceDIte]
            have hjk : j.val = k := by omega
            rw [hC_ev z, hP_ext, evalB2Gates_append,
              b2Out_eval_append_stable extP (hvals0_len.symm ▸ hSel),
              b2Out_eval_append_stable extP (hvals0_len.symm ▸ hT ⟨k, hk⟩),
              b2Out_eval_append_stable extP (hvals0_len.symm ▸ hF ⟨k, hk⟩)]
            have hidx : (⟨k, hk⟩ : Fin b_p) = ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := Fin.ext hjk.symm
            rw [hidx]
  exact hgo b_p (le_refl b_p)

/-- Compile a single `FGate p` over `b_p`-bit `ZMod p` registers into `B2Gate`s. -/
def compileFGate {p : ℕ} [Fact p.Prime] (n b_p : ℕ) (regs : List (Fin b_p → B2Out))
    (fg : FGate p) (gs : List B2Gate) : (Fin b_p → B2Out) × List B2Gate :=
  let zeroReg : Fin b_p → B2Out := fun _ => .const false
  match fg with
  | .const c => (fun j => .const (natToBits b_p c.val j), gs)
  | .unary f a =>
      let rA := regs.getD a zeroReg
      let ws : List B2Out := (List.finRange b_p).map rA
      emitTTVec n b_p ws (fun j v =>
        let xv : ZMod p := ((bitsToNat (fun i : Fin b_p => v ⟨i.val, by simp [ws]⟩) : ℕ) : ZMod p)
        natToBits b_p (f xv).val j) gs
  | .binary f a b =>
      let rA := regs.getD a zeroReg
      let rB := regs.getD b zeroReg
      let ws : List B2Out := (List.finRange b_p).map rA ++ (List.finRange b_p).map rB
      emitTTVec n b_p ws (fun j v =>
        let xv : ZMod p := ((bitsToNat (fun i : Fin b_p => v ⟨i.val, by simp [ws]; omega⟩) : ℕ) : ZMod p)
        let yv : ZMod p := ((bitsToNat (fun i : Fin b_p => v ⟨b_p + i.val, by simp [ws]⟩) : ℕ) : ZMod p)
        natToBits b_p (f xv yv).val j) gs
  | .iteZero cond a b =>
      let rC := regs.getD cond zeroReg
      let rA := regs.getD a zeroReg
      let rB := regs.getD b zeroReg
      let ws : List B2Out := (List.finRange b_p).map rC
      let rZ := emitTTOut n ws (fun v =>
        let cv : ZMod p := ((bitsToNat (fun i : Fin b_p => v ⟨i.val, by simp [ws]⟩) : ℕ) : ZMod p)
        decide (cv = 0)) gs
      emitMuxVec n b_p rZ.1 rA rB rZ.2

/-- Compile a sequence of `FGate p`s into `B2Gate`s, appending each output register to `regs`. -/
def compileFGates {p : ℕ} [Fact p.Prime] (n b_p : ℕ) :
    List (FGate p) → List (Fin b_p → B2Out) → List B2Gate →
    List (Fin b_p → B2Out) × List B2Gate
  | [], regs, gs => (regs, gs)
  | fg :: fgs, regs, gs =>
      let r := compileFGate n b_p regs fg gs
      compileFGates n b_p fgs (regs ++ [r.1]) r.2

/-- Exact specification of `compileFGate`: adds at most `fgateCompileCost b_p` gates and
preserves `b_p`-bit `ZMod p` encoding of `evalFGate`. -/
theorem compileFGate_spec {p : ℕ} [Fact p.Prime] {n b_p : ℕ} (hn : 1 ≤ n) (hbp : p ≤ 2 ^ b_p)
    (regs : List (Fin b_p → B2Out)) (fg : FGate p) (gs : List B2Gate)
    (hgs : B2GatesWF n gs)
    (hregs_val : ∀ r ∈ regs, ∀ j : Fin b_p, (r j).valid (n + gs.length) = true)
    (vals : List (ZMod p)) (_hlen : vals.length = regs.length)
    (hfg : fg.valid regs.length) :
    let res := compileFGate n b_p regs fg gs
    res.2.length ≤ gs.length + fgateCompileCost b_p ∧
    B2GatesWF n res.2 ∧
    (∀ j : Fin b_p, (res.1 j).valid (n + res.2.length) = true) ∧
    (∃ ext, res.2 = gs ++ ext) ∧
    ∀ z : PNP.OracleCircuit.Word,
      (∀ (i : ℕ) (hi : i < regs.length) (j : Fin b_p),
        ((regs[i]'hi) j).eval (evalB2Gates gs (padInput n z)) =
          natToBits b_p (vals.getD i 0).val j) →
      ∀ j : Fin b_p,
        (res.1 j).eval (evalB2Gates res.2 (padInput n z)) =
          natToBits b_p (evalFGate vals fg).val j := by
  have hreg_valid : ∀ (idx : ℕ) (hi : idx < regs.length) (j : Fin b_p),
      (regs.getD idx (fun _ => .const false) j).valid (n + gs.length) = true := by
    intro idx hi j
    rw [List.getD_eq_getElem _ _ hi]
    exact hregs_val _ (List.getElem_mem hi) j
  have hdecode : ∀ (idx : ℕ) (hi : idx < regs.length) (z : PNP.OracleCircuit.Word),
      (∀ (i : ℕ) (hi : i < regs.length) (j : Fin b_p),
        ((regs[i]'hi) j).eval (evalB2Gates gs (padInput n z)) =
          natToBits b_p (vals.getD i 0).val j) →
      ((bitsToNat (fun j : Fin b_p =>
          (regs.getD idx (fun _ => .const false) j).eval (evalB2Gates gs (padInput n z))) : ℕ) : ZMod p) =
        vals.getD idx 0 := by
    intro idx hi z hmatch
    have hbits : (fun j : Fin b_p =>
        (regs.getD idx (fun _ => .const false) j).eval (evalB2Gates gs (padInput n z))) =
        natToBits b_p (vals.getD idx 0).val := by
      funext j; rw [List.getD_eq_getElem _ _ hi]; exact hmatch idx hi j
    rw [hbits, bitsToNat_natToBits_of_lt (lt_of_lt_of_le (vals.getD idx 0).val_lt hbp),
      ZMod.natCast_zmod_val]
  cases fg with
  | const c =>
      refine ⟨by simp [compileFGate, fgateCompileCost], hgs, fun _ => rfl,
        ⟨[], by simp [compileFGate]⟩, fun _ _ _ => rfl⟩
  | unary f a =>
      have ha : a < regs.length := hfg
      let rA := regs.getD a (fun _ => .const false)
      let ws : List B2Out := (List.finRange b_p).map rA
      have hws_len : ws.length = b_p := by simp [ws]
      have hws_val : ∀ w ∈ ws, w.valid (n + gs.length) = true := by
        intro w hw; rw [List.mem_map] at hw; obtain ⟨j, _, rfl⟩ := hw; exact hreg_valid a ha j
      obtain ⟨h_len, h_wf, h_val, h_ext, h_ev⟩ := emitTTVec_spec hn ws
        (fun j v => natToBits b_p (f ((bitsToNat (fun i : Fin b_p => v ⟨i.val, by simp [ws]⟩) : ℕ) : ZMod p)).val j)
        gs hgs hws_val
      refine ⟨?_, h_wf, h_val, h_ext, fun z hmatch j => ?_⟩
      · dsimp only [compileFGate, fgateCompileCost]
        have hpow : 2 ^ b_p ≤ 2 ^ (2 * b_p) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : b_p * (3 * 2 ^ ws.length) ≤ 3 * (b_p + 1) * 2 ^ (2 * b_p) + 3 * b_p := by
          rw [hws_len]
          have : b_p * (3 * 2 ^ b_p) = 3 * b_p * 2 ^ b_p := by ring
          nlinarith
        exact le_trans h_len (Nat.add_le_add_left h1 _)
      · dsimp only [compileFGate, evalFGate]
        rw [h_ev z j]
        have hvec : (fun i : Fin b_p => (ws.get ⟨i.val, by simp [ws]⟩).eval (evalB2Gates gs (padInput n z))) =
            fun i : Fin b_p => (rA i).eval (evalB2Gates gs (padInput n z)) := by
          funext i; simp [ws]
        rw [hvec, hdecode a ha z hmatch]
  | binary f a b =>
      obtain ⟨ha, hb⟩ := hfg
      let rA := regs.getD a (fun _ => .const false)
      let rB := regs.getD b (fun _ => .const false)
      let ws : List B2Out := (List.finRange b_p).map rA ++ (List.finRange b_p).map rB
      have hws_len : ws.length = 2 * b_p := by simp [ws]; omega
      have hws_val : ∀ w ∈ ws, w.valid (n + gs.length) = true := by
        intro w hw; rw [List.mem_append] at hw
        rcases hw with hw | hw <;> rw [List.mem_map] at hw <;> obtain ⟨j, _, rfl⟩ := hw
        · exact hreg_valid a ha j
        · exact hreg_valid b hb j
      obtain ⟨h_len, h_wf, h_val, h_ext, h_ev⟩ := emitTTVec_spec hn ws
        (fun j v =>
          let xv : ZMod p := ((bitsToNat (fun i : Fin b_p => v ⟨i.val, by simp [ws]; omega⟩) : ℕ) : ZMod p)
          let yv : ZMod p := ((bitsToNat (fun i : Fin b_p => v ⟨b_p + i.val, by simp [ws]⟩) : ℕ) : ZMod p)
          natToBits b_p (f xv yv).val j)
        gs hgs hws_val
      refine ⟨?_, h_wf, h_val, h_ext, fun z hmatch j => ?_⟩
      · dsimp only [compileFGate, fgateCompileCost]
        have h1 : b_p * (3 * 2 ^ ws.length) ≤ 3 * (b_p + 1) * 2 ^ (2 * b_p) + 3 * b_p := by
          rw [hws_len]
          have hmul : b_p * (3 * 2 ^ (2 * b_p)) ≤ 3 * (b_p + 1) * 2 ^ (2 * b_p) := by
            rw [show b_p * (3 * 2 ^ (2 * b_p)) = 3 * b_p * 2 ^ (2 * b_p) by ring]
            exact Nat.mul_le_mul_right _ (by omega)
          omega
        exact le_trans h_len (Nat.add_le_add_left h1 _)
      · dsimp only [compileFGate, evalFGate]
        rw [h_ev z j]
        have hvA : (fun i : Fin b_p => (ws.get ⟨i.val, by simp [ws]; omega⟩).eval (evalB2Gates gs (padInput n z))) =
            fun i : Fin b_p => (rA i).eval (evalB2Gates gs (padInput n z)) := by
          funext i
          have hget : ws.get ⟨i.val, by simp [ws]; omega⟩ = rA i := by
            simp only [ws, List.get_eq_getElem]
            rw [List.getElem_append_left (by simp)]
            simp
          rw [hget]
        have hvB : (fun i : Fin b_p => (ws.get ⟨b_p + i.val, by simp [ws]⟩).eval (evalB2Gates gs (padInput n z))) =
            fun i : Fin b_p => (rB i).eval (evalB2Gates gs (padInput n z)) := by
          funext i
          have hget : ws.get ⟨b_p + i.val, by simp [ws]⟩ = rB i := by
            simp only [ws, List.get_eq_getElem]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [hget]
        rw [hvA, hvB, hdecode a ha z hmatch, hdecode b hb z hmatch]
  | iteZero cond a b =>
      obtain ⟨hc, ha, hb⟩ := hfg
      let rC := regs.getD cond (fun _ => .const false)
      let rA := regs.getD a (fun _ => .const false)
      let rB := regs.getD b (fun _ => .const false)
      let ws : List B2Out := (List.finRange b_p).map rC
      have hws_len : ws.length = b_p := by simp [ws]
      have hws_val : ∀ w ∈ ws, w.valid (n + gs.length) = true := by
        intro w hw; rw [List.mem_map] at hw; obtain ⟨j, _, rfl⟩ := hw; exact hreg_valid cond hc j
      set rZ := emitTTOut n ws
        (fun v => decide (((bitsToNat (fun i : Fin b_p => v ⟨i.val, by simp [ws]⟩) : ℕ) : ZMod p) = 0)) gs
      obtain ⟨hZ_len, hZ_wf, hZ_val, ⟨extZ, hZ_ext⟩, hZ_ev⟩ := emitTTOut_spec hn ws
        (fun v => decide (((bitsToNat (fun i : Fin b_p => v ⟨i.val, by simp [ws]⟩) : ℕ) : ZMod p) = 0))
        gs hgs hws_val
      have hmonoZ : gs.length ≤ rZ.2.length := by rw [hZ_ext, List.length_append]; omega
      set rM := emitMuxVec n b_p rZ.1 rA rB rZ.2
      obtain ⟨hM_len, hM_wf, hM_val, ⟨extM, hM_ext⟩, hM_ev⟩ := emitMuxVec_spec hn rZ.1 rA rB rZ.2
        hZ_wf hZ_val (fun j => b2Out_valid_mono_stv (hreg_valid a ha j) (by omega))
        (fun j => b2Out_valid_mono_stv (hreg_valid b hb j) (by omega))
      refine ⟨?_, hM_wf, hM_val, ⟨extZ ++ extM, ?_⟩, fun z hmatch j => ?_⟩
      · change rM.2.length ≤ gs.length + fgateCompileCost b_p
        dsimp only [fgateCompileCost]
        have hM_l : rM.2.length = rZ.2.length + 3 * b_p := hM_len
        have hZ_l : rZ.2.length ≤ gs.length + 3 * (2 ^ ws.length - 1) := hZ_len
        have hpow : 2 ^ b_p ≤ 2 ^ (2 * b_p) := Nat.pow_le_pow_right (by omega) (by omega)
        have hstep : 3 * (2 ^ ws.length - 1) ≤ 3 * 2 ^ ws.length :=
          Nat.mul_le_mul_left 3 (Nat.sub_le _ _)
        have h1 : 3 * 2 ^ ws.length + 3 * b_p ≤ 3 * (b_p + 1) * 2 ^ (2 * b_p) + 3 * b_p := by
          rw [hws_len]; nlinarith
        omega
      · change rM.2 = gs ++ (extZ ++ extM)
        rw [hM_ext, hZ_ext, List.append_assoc]
      · change (rM.1 j).eval (evalB2Gates rM.2 (padInput n z)) = _
        dsimp only [evalFGate]
        rw [hM_ev z j, hZ_ev z]
        have hvals0_len : (evalB2Gates gs (padInput n z)).length = n + gs.length := by
          rw [evalB2Gates_length, padInput_length]
        have hvec : (fun i : Fin b_p => (ws.get ⟨i.val, by simp [ws]⟩).eval (evalB2Gates gs (padInput n z))) =
            fun i : Fin b_p => (rC i).eval (evalB2Gates gs (padInput n z)) := by
          funext i; simp [ws]
        rw [hvec, hdecode cond hc z hmatch]
        have hrA_s : (rA j).eval (evalB2Gates rZ.2 (padInput n z)) =
            natToBits b_p (vals.getD a 0).val j := by
          rw [hZ_ext, evalB2Gates_append, b2Out_eval_append_stable extZ (hvals0_len.symm ▸ hreg_valid a ha j)]
          dsimp only [rA]; rw [List.getD_eq_getElem _ _ ha]; exact hmatch a ha j
        have hrB_s : (rB j).eval (evalB2Gates rZ.2 (padInput n z)) =
            natToBits b_p (vals.getD b 0).val j := by
          rw [hZ_ext, evalB2Gates_append, b2Out_eval_append_stable extZ (hvals0_len.symm ▸ hreg_valid b hb j)]
          dsimp only [rB]; rw [List.getD_eq_getElem _ _ hb]; exact hmatch b hb j
        rw [hrA_s, hrB_s]
        simp only [decide_eq_true_eq]
        split_ifs <;> rfl

/-- **Master Field-Program Compiler Theorem (`compileFGates_spec`):**
Any well-formed `List (FGate p)` compiles to `≤ fgs.length * fgateCompileCost b_p` `B2Gate`s
preserving exact `b_p`-bit encodings of every intermediate wire value in `evalFGates`. -/
theorem compileFGates_spec {p : ℕ} [Fact p.Prime] {n b_p : ℕ} (hn : 1 ≤ n) (hbp : p ≤ 2 ^ b_p) :
    ∀ (fgs : List (FGate p)) (regs : List (Fin b_p → B2Out)) (gs : List B2Gate)
      (vals : List (ZMod p)),
      B2GatesWF n gs →
      (∀ r ∈ regs, ∀ j : Fin b_p, (r j).valid (n + gs.length) = true) →
      vals.length = regs.length →
      FGatesWF regs.length fgs →
      let res := compileFGates n b_p fgs regs gs
      res.1.length = regs.length + fgs.length ∧
      res.2.length ≤ gs.length + fgs.length * fgateCompileCost b_p ∧
      B2GatesWF n res.2 ∧
      (∀ r ∈ res.1, ∀ j : Fin b_p, (r j).valid (n + res.2.length) = true) ∧
      (∃ ext, res.2 = gs ++ ext) ∧
      ∀ z : PNP.OracleCircuit.Word,
        (∀ (i : ℕ) (hi : i < regs.length) (j : Fin b_p),
          ((regs[i]'hi) j).eval (evalB2Gates gs (padInput n z)) =
            natToBits b_p (vals.getD i 0).val j) →
        ∀ (i : ℕ) (hi : i < res.1.length) (j : Fin b_p),
          ((res.1[i]'hi) j).eval (evalB2Gates res.2 (padInput n z)) =
            natToBits b_p ((evalFGates fgs vals).getD i 0).val j := by
  intro fgs
  induction fgs with
  | nil =>
      intro regs gs vals hgs hregs hlen _
      exact ⟨by simp [compileFGates], by simp [compileFGates], hgs, hregs,
        ⟨[], by simp [compileFGates]⟩, fun z hm i hi j => hm i hi j⟩
  | cons fg fgs ih =>
      intro regs gs vals hgs hregs hlen hwf
      have hfg_v : fg.valid regs.length := by simpa using hwf 0 (Nat.zero_lt_succ _)
      obtain ⟨h1_len, h1_wf, h1_val, ⟨ext1, h1_ext⟩, h1_ev⟩ :=
        compileFGate_spec hn hbp regs fg gs hgs hregs vals hlen hfg_v
      let r1 := compileFGate n b_p regs fg gs
      have hmono1 : gs.length ≤ r1.2.length := by dsimp only [r1]; rw [h1_ext, List.length_append]; omega
      have hregs1 : ∀ r ∈ regs ++ [r1.1], ∀ j : Fin b_p, (r j).valid (n + r1.2.length) = true := by
        intro r hr j
        rw [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact b2Out_valid_mono_stv (hregs r hr j) (by omega)
        · exact h1_val j
      have hwf_tail : FGatesWF (regs ++ [r1.1]).length fgs := by
        intro i hi
        have h := hwf (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at h ⊢
        have heq : regs.length + (i + 1) = regs.length + 1 + i := by omega
        rw [← heq]; exact h
      obtain ⟨h2_rlen, h2_glen, h2_wf, h2_rval, ⟨ext2, h2_ext⟩, h2_ev⟩ :=
        ih (regs ++ [r1.1]) r1.2 (vals ++ [evalFGate vals fg]) h1_wf hregs1
          (by simp [hlen]) hwf_tail
      refine ⟨?_, ?_, h2_wf, h2_rval, ⟨ext1 ++ ext2, ?_⟩, fun z hmatch i hi j => ?_⟩
      · dsimp only [compileFGates]; rw [h2_rlen]; simp; omega
      · change (compileFGates n b_p fgs (regs ++ [r1.1]) r1.2).2.length ≤
            gs.length + (fgs.length + 1) * fgateCompileCost b_p
        have h1_l : r1.2.length ≤ gs.length + fgateCompileCost b_p := h1_len
        have : (fgs.length + 1) * fgateCompileCost b_p =
            fgateCompileCost b_p + fgs.length * fgateCompileCost b_p := by ring
        omega
      · dsimp only [compileFGates]; rw [h2_ext, h1_ext, List.append_assoc]
      · dsimp only [compileFGates, evalFGates]
        refine h2_ev z ?_ i hi j
        intro idx hidx j'
        have hvals0_len : (evalB2Gates gs (padInput n z)).length = n + gs.length := by
          rw [evalB2Gates_length, padInput_length]
        by_cases hlt : idx < regs.length
        · rw [List.getElem_append_left hlt, h1_ext, evalB2Gates_append,
            b2Out_eval_append_stable ext1 (hvals0_len.symm ▸ hregs _ (List.getElem_mem hlt) j'),
            hmatch idx hlt j']
          have hltv : idx < vals.length := hlen.symm ▸ hlt
          have hltv1 : idx < (vals ++ [evalFGate vals fg]).length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [List.getD_eq_getElem _ _ hltv1, List.getElem_append_left hltv,
            List.getD_eq_getElem _ _ hltv]
        · have heq : idx = regs.length := by
            rw [List.length_append, List.length_singleton] at hidx; omega
          subst heq
          let regs1 := regs ++ [r1.1]
          have hget : regs1[regs.length]'hidx = r1.1 := by simp [regs1]
          change ((regs1[regs.length]'hidx) j').eval _ = _
          rw [hget, h1_ev z hmatch j']
          have he : (vals ++ [evalFGate vals fg]).getD regs.length 0 = evalFGate vals fg := by
            rw [← hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
            simp
          rw [he]

/-! ### Part 3B: Full STV01 Query, Goldreich–Levin, and Local-Decoder `B2Circuit` Reconstruction -/

/-- Helper: `bitsToNat` agrees on two equal-length Boolean vectors with equal coordinates. -/
private theorem bitsToNat_congr_len {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (v₁ : Fin k₁ → Bool) (v₂ : Fin k₂ → Bool)
    (h : ∀ (i : ℕ) (hi₁ : i < k₁) (hi₂ : i < k₂), v₁ ⟨i, hi₁⟩ = v₂ ⟨i, hi₂⟩) :
    bitsToNat v₁ = bitsToNat v₂ := by
  subst hk
  dsimp only [bitsToNat]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i.val i.isLt i.isLt]

/-- Input wire list for the `j`-th `r`-bit coordinate block of `Fin (m * r) → Bool`. -/
def blockWires (r : ℕ) (j : ℕ) : List B2Out :=
  (List.finRange r).map fun u => B2Out.wire (j * r + u.val) false

/-- `blockWires r j` has exact length `r`. -/
@[simp] theorem blockWires_length (r j : ℕ) : (blockWires r j).length = r := by
  simp [blockWires]

/-- Validity of all wires in `blockWires r j` when `j < m` and `m * r ≤ bound`. -/
theorem blockWires_valid {m r j bound : ℕ} (hj : j < m) (hbound : m * r ≤ bound) :
    ∀ w ∈ blockWires r j, w.valid bound = true := by
  intro w hw
  rw [blockWires, List.mem_map] at hw
  obtain ⟨u, _, rfl⟩ := hw
  simp only [B2Out.valid, decide_eq_true_eq]
  have h1 : j * r + u.val < m * r := by
    have hj' : j + 1 ≤ m := hj
    have hu : u.val < r := u.isLt
    nlinarith
  omega

/-- Evaluating `blockWires r j` on `evalB2Gates gs (padInput (m * r) (finVecToWord x))`
recovers the `j`-th `r`-bit block of `x`. -/
theorem blockWires_eval {m r : ℕ} (j : Fin m) (gs : List B2Gate) (x : Fin (m * r) → Bool)
    (i : ℕ) (hi : i < (blockWires r j.val).length) :
    let bw := blockWires r j.val
    (bw[i]'hi).eval (evalB2Gates gs (padInput (m * r) (finVecToWord x))) =
      x ⟨j.val * r + i, by
        rw [blockWires_length] at hi; have hj : j.val + 1 ≤ m := j.isLt; nlinarith⟩ := by
  have hi' : i < r := by simpa [blockWires_length] using hi
  have hlt_mr : j.val * r + i < m * r := by have hj : j.val + 1 ≤ m := j.isLt; nlinarith
  let bw := blockWires r j.val
  have hget : bw[i]'hi = B2Out.wire (j.val * r + i) false := by simp [bw, blockWires]
  change (bw[i]'hi).eval _ = _
  rw [hget]; simp only [B2Out.eval, Bool.xor_false]
  rw [evalB2Gates_prefix gs (padInput (m * r) (finVecToWord x)) (by rw [padInput_length]; exact hlt_mr),
    lookup_padInput _ hlt_mr]
  exact lookup_finVecToWord x ⟨j.val * r + i, hlt_mr⟩

/-- Emit `m` coordinate blocks of `b` wires each, where coordinate `j` computes
`natToBits b ((q_vec j).val * p + (coordFn j (packCubePoint p m r x j)).val)`. -/
def emitQueryCoords (m r p b : ℕ) (q_vec : Fin m → Fin (2 ^ b / p))
    (coordFn : Fin m → ZMod p → ZMod p) (gs : List B2Gate) :
    (Fin m → Fin b → B2Out) × List B2Gate :=
  let rec go : (k : ℕ) → k ≤ m → List B2Gate → (Fin k → Fin b → B2Out) × List B2Gate
    | 0, _, g => (Fin.elim0, g)
    | k + 1, hk, g =>
        let rPrev := go k (Nat.le_of_succ_le hk) g
        let j : Fin m := ⟨k, hk⟩
        let ws := blockWires r k
        let rCur := emitTTVec (m * r) b ws (fun bit bits =>
          natToBits b ((q_vec j).val * p + (coordFn j ((bitsToNat bits : ℕ) : ZMod p)).val) bit)
          rPrev.2
        (fun i => if h : i.val < k then rPrev.1 ⟨i.val, h⟩ else rCur.1, rCur.2)
  go m (le_refl m) gs

/-- Specification of `emitQueryCoords`. -/
theorem emitQueryCoords_spec {m r p b : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (q_vec : Fin m → Fin (2 ^ b / p)) (coordFn : Fin m → ZMod p → ZMod p)
    (gs : List B2Gate) (hgs : B2GatesWF (m * r) gs) :
    let res := emitQueryCoords m r p b q_vec coordFn gs
    res.2.length ≤ gs.length + m * (b * (3 * 2 ^ r)) ∧
    B2GatesWF (m * r) res.2 ∧
    (∀ (j : Fin m) (bit : Fin b), (res.1 j bit).valid (m * r + res.2.length) = true) ∧
    (∃ ext, res.2 = gs ++ ext) ∧
    ∀ (x : Fin (m * r) → Bool) (j : Fin m) (bit : Fin b),
      (res.1 j bit).eval (evalB2Gates res.2 (padInput (m * r) (finVecToWord x))) =
        natToBits b ((q_vec j).val * p + (coordFn j (packCubePoint p m r x j)).val) bit := by
  have hmr : 1 ≤ m * r := Nat.mul_pos hm hr
  have hgo : ∀ (k : ℕ) (hk : k ≤ m) (g : List B2Gate), B2GatesWF (m * r) g →
      let res := emitQueryCoords.go m r p b q_vec coordFn k hk g
      res.2.length ≤ g.length + k * (b * (3 * 2 ^ r)) ∧
      B2GatesWF (m * r) res.2 ∧
      (∀ (j : Fin k) (bit : Fin b), (res.1 j bit).valid (m * r + res.2.length) = true) ∧
      (∃ ext, res.2 = g ++ ext) ∧
      ∀ (x : Fin (m * r) → Bool) (j : Fin k) (bit : Fin b),
        (res.1 j bit).eval (evalB2Gates res.2 (padInput (m * r) (finVecToWord x))) =
          natToBits b
            ((q_vec ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val * p +
              (coordFn ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
                (packCubePoint p m r x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).val) bit := by
    intro k
    induction k with
    | zero =>
        intro hk g hg
        exact ⟨by simp [emitQueryCoords.go], hg, fun j => Fin.elim0 j,
          ⟨[], by simp [emitQueryCoords.go]⟩, fun _ j => Fin.elim0 j⟩
    | succ k ih =>
        intro hk g hg
        obtain ⟨hp_len, hp_wf, hp_val, ⟨ext1, hp_ext⟩, hp_ev⟩ := ih (Nat.le_of_succ_le hk) g hg
        let rPrev := emitQueryCoords.go m r p b q_vec coordFn k (Nat.le_of_succ_le hk) g
        let jCur : Fin m := ⟨k, hk⟩
        let ws := blockWires r k
        let fCur : Fin b → (Fin ws.length → Bool) → Bool := fun bit bits =>
          natToBits b ((q_vec jCur).val * p + (coordFn jCur ((bitsToNat bits : ℕ) : ZMod p)).val) bit
        have hws_val : ∀ w ∈ ws, w.valid (m * r + rPrev.2.length) = true :=
          blockWires_valid hk (Nat.le_add_right _ _)
        obtain ⟨hc_len, hc_wf, hc_val, ⟨ext2, hc_ext⟩, hc_ev⟩ :=
          emitTTVec_spec hmr ws fCur rPrev.2 hp_wf hws_val
        let rCur := emitTTVec (m * r) b ws fCur rPrev.2
        have hws_len : ws.length = r := blockWires_length r k
        have hmono : rPrev.2.length ≤ rCur.2.length := by
          dsimp only [rCur]; rw [hc_ext, List.length_append]; omega
        refine ⟨?_, hc_wf, fun j bit => ?_, ⟨ext1 ++ ext2, ?_⟩, fun x j bit => ?_⟩
        · change rCur.2.length ≤ g.length + (k + 1) * (b * (3 * 2 ^ r))
          have hp' : rPrev.2.length ≤ g.length + k * (b * (3 * 2 ^ r)) := hp_len
          have h1 : rCur.2.length ≤ rPrev.2.length + b * (3 * 2 ^ r) := by
            simpa [rCur, hws_len] using hc_len
          have h2 : (k + 1) * (b * (3 * 2 ^ r)) = k * (b * (3 * 2 ^ r)) + b * (3 * 2 ^ r) := by ring
          omega
        · dsimp only [emitQueryCoords.go]
          split_ifs with hlt
          · exact b2Out_valid_mono_stv (hp_val ⟨j.val, hlt⟩ bit) (Nat.add_le_add_left hmono (m * r))
          · exact hc_val bit
        · dsimp only [emitQueryCoords.go]; rw [hc_ext, hp_ext, List.append_assoc]
        · dsimp only [emitQueryCoords.go]
          split_ifs with hlt
          · have hvals_len : (evalB2Gates rPrev.2 (padInput (m * r) (finVecToWord x))).length =
                m * r + rPrev.2.length := by rw [evalB2Gates_length, padInput_length]
            rw [hc_ext, evalB2Gates_append,
              b2Out_eval_append_stable ext2 (hvals_len.symm ▸ hp_val ⟨j.val, hlt⟩ bit)]
            exact hp_ev x ⟨j.val, hlt⟩ bit
          · have hjk : j.val = k := by omega
            have hfin : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m) = jCur := Fin.ext hjk
            rw [hfin, hc_ev (finVecToWord x) bit]
            dsimp only [fCur]
            have hbits : bitsToNat (fun u : Fin ws.length =>
                (ws.get u).eval (evalB2Gates rPrev.2 (padInput (m * r) (finVecToWord x)))) =
                bitsToNat (fun u : Fin r => x ⟨jCur.val * r + u.val, by
                  have hj' : jCur.val + 1 ≤ m := jCur.isLt; have hu := u.isLt; nlinarith⟩) := by
              refine bitsToNat_congr_len hws_len _ _ fun i hi₁ hi₂ => ?_
              simpa [List.get_eq_getElem] using blockWires_eval jCur rPrev.2 x i hi₁
            rw [hbits]; rfl
  exact hgo m (le_refl m) gs hgs

/-- Emit `subs.length` copies of `C` via `composeB2Circuit`, one per Goldreich–Levin subset
`I ∈ subs`, collecting their negated output wires. -/
def emitGLVotes (n m b b_p t_gl : ℕ) (coordWires : Fin (m * b) → B2Out) (C : B2Circuit)
    (rs : Fin t_gl → Fin b_p → Bool) (σ : Fin t_gl → Bool) (j : Fin b_p) :
    List (NonemptySub t_gl) → List B2Gate → List B2Out × List B2Gate
  | [], gs => ([], gs)
  | I :: rest, gs =>
      let inOuts : Fin (m * b + b_p) → B2Out := fun idx =>
        if h : idx.val < m * b then coordWires ⟨idx.val, h⟩
        else .const (xorVec (glVec rs I) (basisVec j) ⟨idx.val - m * b, by omega⟩)
      let C' := composeB2Circuit n (m * b + b_p) gs inOuts C (glBit σ I)
      let rRest := emitGLVotes n m b b_p t_gl coordWires C rs σ j rest C'.gates
      (C'.out :: rRest.1, rRest.2)

/-- Specification of `emitGLVotes`. -/
theorem emitGLVotes_spec {n m b b_p t_gl : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (coordWires : Fin (m * b) → B2Out) {C : B2Circuit} (hCwf : C.WellFormed)
    (hCvc : C.varCount = m * b + b_p) (rs : Fin t_gl → Fin b_p → Bool) (σ : Fin t_gl → Bool)
    (j : Fin b_p) (subs : List (NonemptySub t_gl)) :
    ∀ (gs : List B2Gate), B2GatesWF n gs →
      (∀ idx : Fin (m * b), (coordWires idx).valid (n + gs.length) = true) →
      let res := emitGLVotes n m b b_p t_gl coordWires C rs σ j subs gs
      res.1.length = subs.length ∧
      res.2.length = gs.length + subs.length * C.size ∧
      B2GatesWF n res.2 ∧
      (∀ w ∈ res.1, w.valid (n + res.2.length) = true) ∧
      (∃ ext, res.2 = gs ++ ext) ∧
      ∀ (z : PNP.OracleCircuit.Word) (coords : Fin m → Fin b → Bool),
        (∀ (i : Fin m) (bit : Fin b),
          (coordWires ⟨i.val * b + bit.val, by
            have hi : i.val + 1 ≤ m := i.isLt; have hbt := bit.isLt; nlinarith⟩).eval
              (evalB2Gates gs (padInput n z)) = coords i bit) →
        ∀ (k : ℕ) (hk : k < res.1.length) (hk' : k < subs.length),
          (res.1[k]'hk).eval (evalB2Gates res.2 (padInput n z)) =
            xor (evalB2Fin C (joinEncInput coords (xorVec (glVec rs (subs[k]'hk')) (basisVec j))))
              (glBit σ (subs[k]'hk')) := by
  induction subs with
  | nil =>
      intro gs hgs _
      exact ⟨rfl, by simp [emitGLVotes], hgs, (fun _ h => by cases h),
        ⟨[], by simp [emitGLVotes]⟩, fun _ _ _ _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | cons I rest ih =>
      intro gs hgs hcw
      let inOuts : Fin (m * b + b_p) → B2Out := fun idx =>
        if h : idx.val < m * b then coordWires ⟨idx.val, h⟩
        else .const (xorVec (glVec rs I) (basisVec j) ⟨idx.val - m * b, by omega⟩)
      have hin : ∀ idx : Fin (m * b + b_p), (inOuts idx).valid (n + gs.length) = true := by
        intro idx; dsimp only [inOuts]
        by_cases h : idx.val < m * b
        · simp only [h, ↓reduceDIte]; exact hcw ⟨idx.val, h⟩
        · simp only [h, ↓reduceDIte]; rfl
      obtain ⟨hC'_wf, hC'_vc, hC'_sz, hC'_ev⟩ :=
        composeB2Circuit_spec hn hgs hin hCwf hCvc (glBit σ I)
      let C' := composeB2Circuit n (m * b + b_p) gs inOuts C (glBit σ I)
      obtain ⟨dGs, hdGs⟩ : ∃ dGs, C'.gates = gs ++ dGs := ⟨_, rfl⟩
      have hC'_glen : C'.gates.length = gs.length + C.size := hC'_sz
      have hC'_gwf : B2GatesWF n C'.gates := fun i hi => by
        have h := hC'_wf.2 ⟨i, hi⟩; rwa [hC'_vc] at h
      have hC'_out : C'.out.valid (n + C'.gates.length) = true := by
        have h := hC'_wf.1; rwa [hC'_vc] at h
      have hcw' : ∀ idx : Fin (m * b), (coordWires idx).valid (n + C'.gates.length) = true :=
        fun idx => b2Out_valid_mono_stv (hcw idx) (by omega)
      obtain ⟨hr_len, hr_glen, hr_wf, hr_val, ⟨extR, hr_ext⟩, hr_ev⟩ := ih C'.gates hC'_gwf hcw'
      have hmonoR : C'.gates.length ≤ (emitGLVotes n m b b_p t_gl coordWires C rs σ j rest C'.gates).2.length := by
        rw [hr_ext, List.length_append]; omega
      refine ⟨by dsimp only [emitGLVotes]; rw [List.length_cons, hr_len]; rfl,
        ?_, hr_wf, ?_, ⟨dGs ++ extR, ?_⟩, ?_⟩
      · dsimp only [emitGLVotes]; rw [hr_glen, hC'_glen]; simp only [List.length_cons]; ring
      · intro w hw
        dsimp only [emitGLVotes] at hw ⊢
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact b2Out_valid_mono_stv hC'_out (Nat.add_le_add_left hmonoR n)
        · exact hr_val w hw'
      · dsimp only [emitGLVotes]; rw [hr_ext, hdGs, List.append_assoc]
      · intro z coords hcoords k hk hk'
        have hvals0_len : (evalB2Gates gs (padInput n z)).length = n + gs.length := by
          rw [evalB2Gates_length, padInput_length]
        have hvals1_len : (evalB2Gates C'.gates (padInput n z)).length = n + C'.gates.length := by
          rw [evalB2Gates_length, padInput_length]
        cases k with
        | zero =>
            dsimp only [emitGLVotes] at hk ⊢
            rw [List.getElem_cons_zero, List.getElem_cons_zero, hr_ext, evalB2Gates_append,
              b2Out_eval_append_stable extR (hvals1_len.symm ▸ hC'_out)]
            have hev_out : C'.out.eval (evalB2Gates C'.gates (padInput n z)) = C'.eval z := by
              dsimp only [B2Circuit.eval]; rw [hC'_vc]
            rw [hev_out, hC'_ev z]; dsimp only [evalB2Fin]
            congr 1; congr 1; congr 1; funext idx
            dsimp only [inOuts, joinEncInput]
            by_cases hlt : idx.val < m * b
            · have hb0 : b ≠ 0 := by omega
              simp only [hlt, hb0, ↓reduceDIte]
              have hdiv_lt : idx.val / b < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
              have hmod_lt : idx.val % b < b := Nat.mod_lt _ (by omega)
              have hmul_add : (idx.val / b) * b + idx.val % b = idx.val := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val b
              have hfin : (⟨idx.val, hlt⟩ : Fin (m * b)) =
                  ⟨(idx.val / b) * b + idx.val % b, by omega⟩ := Fin.ext hmul_add.symm
              rw [hfin]; exact hcoords ⟨idx.val / b, hdiv_lt⟩ ⟨idx.val % b, hmod_lt⟩
            · simp only [hlt, ↓reduceDIte, B2Out.eval]
        | succ k' =>
            dsimp only [emitGLVotes] at hk ⊢
            rw [List.getElem_cons_succ, List.getElem_cons_succ]
            refine hr_ev z coords (fun i bit => ?_) k' (Nat.lt_of_succ_lt_succ hk)
              (Nat.lt_of_succ_lt_succ hk')
            rw [hdGs, evalB2Gates_append, b2Out_eval_append_stable dGs (hvals0_len.symm ▸ hcw _)]
            exact hcoords i bit

/-- Helper: filtering a list of outputs whose evaluations match `g` on a nodup exhaustive list
`subs` has length equal to `(Finset.univ.filter (fun x => g x = true)).card`. -/
private theorem list_filter_eval_eq_finset_card {α : Type*} [Fintype α] [DecidableEq α]
    (subs : List α) (hnd : subs.Nodup) (hmem : ∀ x : α, x ∈ subs)
    (ws : List B2Out) (hlen : ws.length = subs.length)
    (f : B2Out → Bool) (g : α → Bool)
    (hmatch : ∀ (k : ℕ) (hk : k < ws.length) (hk' : k < subs.length),
      f (ws[k]'hk) = g (subs[k]'hk')) :
    (ws.filter f).length = (Finset.univ.filter fun x : α => g x = true).card := by
  have hsub_len : ∀ (s : List α) (w : List B2Out), w.length = s.length →
      (∀ (k : ℕ) (hk : k < w.length) (hk' : k < s.length), f (w[k]'hk) = g (s[k]'hk')) →
      (w.filter f).length = (s.filter g).length := by
    intro s
    induction s with
    | nil =>
        intro w hw _
        cases w with
        | nil => rfl
        | cons _ _ => simp at hw
    | cons a rest ih =>
        intro w hw hm
        cases w with
        | nil => simp at hw
        | cons w0 ws' =>
            have h0 := hm 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            simp only [List.getElem_cons_zero] at h0
            have htail := ih ws' (by simpa using hw)
              (fun k hk hk' => by simpa using hm (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hk'))
            simp only [List.filter_cons, h0]
            cases g a <;> simp [htail]
  rw [hsub_len subs ws hlen hmatch]
  have hto : (subs.filter g).toFinset = Finset.univ.filter fun x : α => g x = true := by
    ext x; simp [hmem x]
  rw [← hto, List.toFinset_card_of_nodup (hnd.filter g)]

/-- Emit one Goldreich–Levin decoded bit `j : Fin b_p` from `m * b` coordinate wires. -/
noncomputable def emitGLBit (n m b b_p t_gl : ℕ) (coordWires : Fin (m * b) → B2Out)
    (C : B2Circuit) (rs : Fin t_gl → Fin b_p → Bool) (σ : Fin t_gl → Bool) (j : Fin b_p)
    (gs : List B2Gate) : B2Out × List B2Gate :=
  let subs : List (NonemptySub t_gl) := (Finset.univ : Finset (NonemptySub t_gl)).toList
  let rV := emitGLVotes n m b b_p t_gl coordWires C rs σ j subs gs
  emitMajOut n rV.1 rV.2

/-- Specification of `emitGLBit`. -/
theorem emitGLBit_spec {n m b b_p t_gl : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (coordWires : Fin (m * b) → B2Out) {C : B2Circuit} (hCwf : C.WellFormed)
    (hCvc : C.varCount = m * b + b_p) (rs : Fin t_gl → Fin b_p → Bool) (σ : Fin t_gl → Bool)
    (j : Fin b_p) (gs : List B2Gate) (hgs : B2GatesWF n gs)
    (hcw : ∀ idx : Fin (m * b), (coordWires idx).valid (n + gs.length) = true) :
    let res := emitGLBit n m b b_p t_gl coordWires C rs σ j gs
    res.2.length ≤ gs.length + (2 ^ t_gl - 1) * C.size + 3 * (2 ^ t_gl - 1) ^ 2 ∧
    B2GatesWF n res.2 ∧
    res.1.valid (n + res.2.length) = true ∧
    (∃ ext, res.2 = gs ++ ext) ∧
    ∀ (z : PNP.OracleCircuit.Word) (coords : Fin m → Fin b → Bool),
      (∀ (i : Fin m) (bit : Fin b),
        (coordWires ⟨i.val * b + bit.val, by
          have hi : i.val + 1 ≤ m := i.isLt; have hbt := bit.isLt; nlinarith⟩).eval
            (evalB2Gates gs (padInput n z)) = coords i bit) →
      res.1.eval (evalB2Gates res.2 (padInput n z)) =
        glDecodeBit (fun w => evalB2Fin C (joinEncInput coords w)) rs σ j := by
  let subs : List (NonemptySub t_gl) := (Finset.univ : Finset (NonemptySub t_gl)).toList
  have hsubs_len : subs.length = 2 ^ t_gl - 1 := by
    rw [Finset.length_toList, Finset.card_univ, card_nonemptySub]
  obtain ⟨hv_len, hv_glen, hv_wf, hv_val, ⟨extV, hv_ext⟩, hv_ev⟩ :=
    emitGLVotes_spec hn hb coordWires hCwf hCvc rs σ j subs gs hgs hcw
  let rV := emitGLVotes n m b b_p t_gl coordWires C rs σ j subs gs
  obtain ⟨hm_glen, hm_wf, hm_val, ⟨extM, hm_ext⟩, hm_ev⟩ :=
    emitMajOut_spec hn rV.1 rV.2 hv_wf hv_val
  refine ⟨?_, hm_wf, hm_val, ⟨extV ++ extM, ?_⟩, fun z coords hcoords => ?_⟩
  · change (emitMajOut n rV.1 rV.2).2.length ≤
      gs.length + (2 ^ t_gl - 1) * C.size + 3 * (2 ^ t_gl - 1) ^ 2
    have h1 : (emitMajOut n rV.1 rV.2).2.length ≤ rV.2.length + 3 * (2 ^ t_gl - 1) ^ 2 := by
      rw [← hsubs_len, ← hv_len]; exact hm_glen
    have h2 : rV.2.length = gs.length + (2 ^ t_gl - 1) * C.size := by
      rw [← hsubs_len]; exact hv_glen
    omega
  · dsimp only [emitGLBit]; rw [hm_ext, hv_ext, List.append_assoc]
  · dsimp only [emitGLBit]
    rw [hm_ev z, hv_len, hsubs_len]
    dsimp only [glDecodeBit]
    have hcard := list_filter_eval_eq_finset_card subs (Finset.nodup_toList _)
      (fun x => Finset.mem_toList.mpr (Finset.mem_univ x)) rV.1 hv_len
      (fun w => w.eval (evalB2Gates rV.2 (padInput n z)))
      (fun I => xor (evalB2Fin C (joinEncInput coords (xorVec (glVec rs I) (basisVec j)))) (glBit σ I))
      (fun k hk hk' => hv_ev z coords hcoords k hk hk')
    rw [hcard]

/-- Emit a canonical `b_p`-bit register encoding `((bitsToNat (glDecodeVec ...) : ℕ) : ZMod p)`
for a single STV01 query coordinate block `coordWires`. -/
noncomputable def emitGLOracleReg (n m p b b_p t_gl : ℕ) (coordWires : Fin (m * b) → B2Out)
    (C : B2Circuit) (rs : Fin t_gl → Fin b_p → Bool) (σ : Fin t_gl → Bool) (gs : List B2Gate) :
    (Fin b_p → B2Out) × List B2Gate :=
  let rec go : (k : ℕ) → k ≤ b_p → List B2Gate → (Fin k → B2Out) × List B2Gate
    | 0, _, g => (Fin.elim0, g)
    | k + 1, hk, g =>
        let rPrev := go k (Nat.le_of_succ_le hk) g
        let rCur := emitGLBit n m b b_p t_gl coordWires C rs σ ⟨k, hk⟩ rPrev.2
        (fun i => if h : i.val < k then rPrev.1 ⟨i.val, h⟩ else rCur.1, rCur.2)
  let rRaw := go b_p (le_refl b_p) gs
  emitTTVec n b_p (List.ofFn rRaw.1)
    (fun bit bits => natToBits b_p (bitsToNat bits % p) bit) rRaw.2

/-- Gate-count cost of one Goldreich–Levin oracle query + canonical `mod p` register reduction. -/
def glOracleRegCost (b_p t_gl Csize : ℕ) : ℕ :=
  b_p * ((2 ^ t_gl - 1) * Csize + 3 * (2 ^ t_gl - 1) ^ 2) + b_p * (3 * 2 ^ b_p)

/-- Specification of `emitGLOracleReg`. -/
theorem emitGLOracleReg_spec {n m p b b_p t_gl : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hb : 1 ≤ b)
    (coordWires : Fin (m * b) → B2Out) {C : B2Circuit} (hCwf : C.WellFormed)
    (hCvc : C.varCount = m * b + b_p) (rs : Fin t_gl → Fin b_p → Bool) (σ : Fin t_gl → Bool)
    (gs : List B2Gate) (hgs : B2GatesWF n gs)
    (hcw : ∀ idx : Fin (m * b), (coordWires idx).valid (n + gs.length) = true) :
    let res := emitGLOracleReg n m p b b_p t_gl coordWires C rs σ gs
    res.2.length ≤ gs.length + glOracleRegCost b_p t_gl C.size ∧
    B2GatesWF n res.2 ∧
    (∀ bit : Fin b_p, (res.1 bit).valid (n + res.2.length) = true) ∧
    (∃ ext, res.2 = gs ++ ext) ∧
    ∀ (z : PNP.OracleCircuit.Word) (coords : Fin m → Fin b → Bool),
      (∀ (i : Fin m) (bit : Fin b),
        (coordWires ⟨i.val * b + bit.val, by
          have hi : i.val + 1 ≤ m := i.isLt; have hbt := bit.isLt; nlinarith⟩).eval
            (evalB2Gates gs (padInput n z)) = coords i bit) →
      ∀ bit : Fin b_p,
        (res.1 bit).eval (evalB2Gates res.2 (padInput n z)) =
          natToBits b_p
            (((bitsToNat (glDecodeVec (fun w => evalB2Fin C (joinEncInput coords w)) rs σ) : ℕ) :
              ZMod p)).val bit := by
  have hgo : ∀ (k : ℕ) (hk : k ≤ b_p) (g : List B2Gate), B2GatesWF n g →
      (∀ idx : Fin (m * b), (coordWires idx).valid (n + g.length) = true) →
      let res := emitGLOracleReg.go n m b b_p t_gl coordWires C rs σ k hk g
      res.2.length ≤ g.length + k * ((2 ^ t_gl - 1) * C.size + 3 * (2 ^ t_gl - 1) ^ 2) ∧
      B2GatesWF n res.2 ∧ (∀ i : Fin k, (res.1 i).valid (n + res.2.length) = true) ∧
      (∃ ext, res.2 = g ++ ext) ∧
      ∀ (z : PNP.OracleCircuit.Word) (coords : Fin m → Fin b → Bool),
        (∀ (i : Fin m) (bit : Fin b),
          (coordWires ⟨i.val * b + bit.val, by
            have hi : i.val + 1 ≤ m := i.isLt; have hbt := bit.isLt; nlinarith⟩).eval
              (evalB2Gates g (padInput n z)) = coords i bit) →
        ∀ i : Fin k, (res.1 i).eval (evalB2Gates res.2 (padInput n z)) =
          glDecodeVec (fun w => evalB2Fin C (joinEncInput coords w)) rs σ
            ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
    intro k
    induction k with
    | zero =>
        intro hk g hg _
        exact ⟨by simp [emitGLOracleReg.go], hg, fun i => Fin.elim0 i,
          ⟨[], by simp [emitGLOracleReg.go]⟩, fun _ _ _ i => Fin.elim0 i⟩
    | succ k ih =>
        intro hk g hg hcw0
        obtain ⟨hp_len, hp_wf, hp_val, ⟨ext1, hp_ext⟩, hp_ev⟩ :=
          ih (Nat.le_of_succ_le hk) g hg hcw0
        let rPrev := emitGLOracleReg.go n m b b_p t_gl coordWires C rs σ k (Nat.le_of_succ_le hk) g
        have hmono1 : g.length ≤ rPrev.2.length := by rw [hp_ext, List.length_append]; omega
        have hcw1 : ∀ idx : Fin (m * b), (coordWires idx).valid (n + rPrev.2.length) = true :=
          fun idx => b2Out_valid_mono_stv (hcw0 idx) (by omega)
        obtain ⟨hc_len, hc_wf, hc_val, ⟨ext2, hc_ext⟩, hc_ev⟩ :=
          emitGLBit_spec hn hb coordWires hCwf hCvc rs σ ⟨k, hk⟩ rPrev.2 hp_wf hcw1
        let rCur := emitGLBit n m b b_p t_gl coordWires C rs σ ⟨k, hk⟩ rPrev.2
        have hmono2 : rPrev.2.length ≤ rCur.2.length := by
          dsimp only [rCur]; rw [hc_ext, List.length_append]; omega
        refine ⟨?_, hc_wf, fun i => ?_, ⟨ext1 ++ ext2, ?_⟩, fun z coords hcoords i => ?_⟩
        · change rCur.2.length ≤ g.length + (k + 1) * ((2 ^ t_gl - 1) * C.size + 3 * (2 ^ t_gl - 1) ^ 2)
          have h1 : rPrev.2.length ≤ g.length + k * ((2 ^ t_gl - 1) * C.size + 3 * (2 ^ t_gl - 1) ^ 2) := hp_len
          have h2 : rCur.2.length ≤ rPrev.2.length + (2 ^ t_gl - 1) * C.size + 3 * (2 ^ t_gl - 1) ^ 2 := hc_len
          have hmul : (k + 1) * ((2 ^ t_gl - 1) * C.size + 3 * (2 ^ t_gl - 1) ^ 2) =
              k * ((2 ^ t_gl - 1) * C.size + 3 * (2 ^ t_gl - 1) ^ 2) +
              ((2 ^ t_gl - 1) * C.size + 3 * (2 ^ t_gl - 1) ^ 2) := by ring
          omega
        · dsimp only [emitGLOracleReg.go]
          split_ifs with hlt
          · exact b2Out_valid_mono_stv (hp_val ⟨i.val, hlt⟩) (by exact Nat.add_le_add_left hmono2 n)
          · exact hc_val
        · dsimp only [emitGLOracleReg.go]; rw [hc_ext, hp_ext, List.append_assoc]
        · dsimp only [emitGLOracleReg.go]
          have hvals0_len : (evalB2Gates g (padInput n z)).length = n + g.length := by
            rw [evalB2Gates_length, padInput_length]
          have hvals1_len : (evalB2Gates rPrev.2 (padInput n z)).length = n + rPrev.2.length := by
            rw [evalB2Gates_length, padInput_length]
          by_cases hlt : i.val < k
          · simp only [hlt, ↓reduceDIte]
            rw [hc_ext, evalB2Gates_append,
              b2Out_eval_append_stable ext2 (hvals1_len.symm ▸ hp_val ⟨i.val, hlt⟩)]
            exact hp_ev z coords hcoords ⟨i.val, hlt⟩
          · simp only [hlt, ↓reduceDIte]
            have hfin : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin b_p) = ⟨k, hk⟩ :=
              Fin.ext (by change i.val = k; have := i.isLt; omega)
            rw [hfin]
            refine hc_ev z coords (fun ii bit => ?_)
            rw [hp_ext, evalB2Gates_append,
              b2Out_eval_append_stable ext1 (hvals0_len.symm ▸ hcw0 _)]
            exact hcoords ii bit
  obtain ⟨hr_len, hr_wf, hr_val, ⟨ext1, hr_ext⟩, hr_ev⟩ := hgo b_p (le_refl b_p) gs hgs hcw
  let rRaw := emitGLOracleReg.go n m b b_p t_gl coordWires C rs σ b_p (le_refl b_p) gs
  let rawL := List.ofFn rRaw.1
  have hofFn_val : ∀ w ∈ rawL, w.valid (n + rRaw.2.length) = true := by
    intro w hw; rw [List.mem_ofFn] at hw; obtain ⟨i, rfl⟩ := hw; exact hr_val i
  obtain ⟨ht_len, ht_wf, ht_val, ⟨ext2, ht_ext⟩, ht_ev⟩ :=
    emitTTVec_spec hn rawL (fun bit bits => natToBits b_p (bitsToNat bits % p) bit)
      rRaw.2 hr_wf hofFn_val
  refine ⟨?_, ht_wf, ht_val, ⟨ext1 ++ ext2, ?_⟩, fun z coords hcoords bit => ?_⟩
  · change (emitTTVec n b_p rawL (fun bit bits => natToBits b_p (bitsToNat bits % p) bit)
        rRaw.2).2.length ≤ gs.length + glOracleRegCost b_p t_gl C.size
    dsimp only [glOracleRegCost]
    have hrl : rawL.length = b_p := List.length_ofFn
    have ht' : (emitTTVec n b_p rawL (fun bit bits => natToBits b_p (bitsToNat bits % p) bit)
        rRaw.2).2.length ≤ rRaw.2.length + b_p * (3 * 2 ^ b_p) := by
      simpa [hrl] using ht_len
    have hr' : rRaw.2.length ≤ gs.length + b_p * ((2 ^ t_gl - 1) * C.size + 3 * (2 ^ t_gl - 1) ^ 2) := hr_len
    omega
  · dsimp only [emitGLOracleReg]; rw [ht_ext, hr_ext, List.append_assoc]
  · dsimp only [emitGLOracleReg]
    rw [ht_ev z bit, ZMod.val_natCast]
    have hbits : bitsToNat (fun u : Fin rawL.length =>
        (rawL.get u).eval (evalB2Gates rRaw.2 (padInput n z))) =
        bitsToNat (glDecodeVec (fun w => evalB2Fin C (joinEncInput coords w)) rs σ) := by
      refine bitsToNat_congr_len (List.length_ofFn) _ _ fun i hi₁ hi₂ => ?_
      dsimp only [rawL]; rw [List.get_eq_getElem, List.getElem_ofFn]; exact hr_ev z coords hcoords ⟨i, hi₂⟩
    rw [hbits]

/-- Emit all `K = k * ((d + 1) * p)` Goldreich–Levin-decoded oracle response registers for the
STV01 local list decoder. -/
noncomputable def emitAllQueryRegs (m r p d b b_p t_gl k : ℕ) [Fact p.Prime]
    (q_vec : Fin m → Fin (2 ^ b / p)) (x₀ : Fin m → ZMod p) (s : ZMod p)
    (ys : Fin k → Fin m → ZMod p) (C : B2Circuit)
    (rs : Fin t_gl → Fin b_p → Bool) (σ : Fin t_gl → Bool) :
    List (Fin (k * ((d + 1) * p))) → List B2Gate → List (Fin b_p → B2Out) × List B2Gate
  | [], gs => ([], gs)
  | q :: rest, gs =>
      let iui := finProdFinEquiv.symm q
      let uidx := finProdFinEquiv.symm iui.2
      let rCoords := emitQueryCoords m r p b q_vec
        (fun j xj => stv01QueryCoord p d (x₀ j) s (ys iui.1 j) uidx.1 uidx.2 xj) gs
      let coordWires : Fin (m * b) → B2Out := fun idx =>
        if hb : b = 0 then .const false
        else
          have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
          rCoords.1 ⟨idx.val / b, (Nat.div_lt_iff_lt_mul hb_pos).mpr idx.isLt⟩
            ⟨idx.val % b, Nat.mod_lt _ hb_pos⟩
      let rReg := emitGLOracleReg (m * r) m p b b_p t_gl coordWires C rs σ rCoords.2
      let rRest := emitAllQueryRegs m r p d b b_p t_gl k q_vec x₀ s ys C rs σ rest rReg.2
      (rReg.1 :: rRest.1, rRest.2)

/-- Gate-count cost of one full STV01 query (coordinate arithmetic + GL decoding + `mod p`). -/
def stv01SingleQueryCost (m r b b_p t_gl Csize : ℕ) : ℕ :=
  m * (b * (3 * 2 ^ r)) + glOracleRegCost b_p t_gl Csize

/-- Specification of `emitAllQueryRegs`. -/
theorem emitAllQueryRegs_spec {m r p d b b_p t_gl k : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (q_vec : Fin m → Fin (2 ^ b / p)) (x₀ : Fin m → ZMod p) (s : ZMod p)
    (ys : Fin k → Fin m → ZMod p) {C : B2Circuit} (hCwf : C.WellFormed)
    (hCvc : C.varCount = m * b + b_p) (rs : Fin t_gl → Fin b_p → Bool) (σ : Fin t_gl → Bool)
    (qs : List (Fin (k * ((d + 1) * p)))) :
    ∀ (gs : List B2Gate), B2GatesWF (m * r) gs →
      let res := emitAllQueryRegs m r p d b b_p t_gl k q_vec x₀ s ys C rs σ qs gs
      let r_gl : (Fin m → ZMod p) → ZMod p := fun z =>
        ((bitsToNat (glDecodeVec (fun w => evalB2Fin C
          (joinEncInput (fun j => natToBits b ((q_vec j).val * p + (z j).val)) w)) rs σ) : ℕ) : ZMod p)
      res.1.length = qs.length ∧
      res.2.length ≤ gs.length + qs.length * stv01SingleQueryCost m r b b_p t_gl C.size ∧
      B2GatesWF (m * r) res.2 ∧
      (∀ reg ∈ res.1, ∀ bit : Fin b_p, (reg bit).valid (m * r + res.2.length) = true) ∧
      (∃ ext, res.2 = gs ++ ext) ∧
      ∀ (x : Fin (m * r) → Bool) (idx : ℕ) (hidx : idx < res.1.length) (hidx' : idx < qs.length)
          (bit : Fin b_p),
        let q := qs[idx]'hidx'
        let iui := finProdFinEquiv.symm q
        let uidx := finProdFinEquiv.symm iui.2
        ((res.1[idx]'hidx) bit).eval (evalB2Gates res.2 (padInput (m * r) (finVecToWord x))) =
          natToBits b_p
            (r_gl (stv01QueryPoint p m d x₀ s ys (packCubePoint p m r x) iui.1 uidx.1 uidx.2)).val bit := by
  have hmr : 1 ≤ m * r := Nat.mul_pos hm hr
  induction qs with
  | nil =>
      intro gs hgs
      exact ⟨rfl, by simp [emitAllQueryRegs], hgs, (fun _ h => by cases h),
        ⟨[], by simp [emitAllQueryRegs]⟩, fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons q rest ih =>
      intro gs hgs
      let iui := finProdFinEquiv.symm q
      let uidx := finProdFinEquiv.symm iui.2
      let coordFn := fun j xj => stv01QueryCoord p d (x₀ j) s (ys iui.1 j) uidx.1 uidx.2 xj
      obtain ⟨hc_len, hc_wf, hc_val, ⟨extC, hc_ext⟩, hc_ev⟩ :=
        emitQueryCoords_spec hm hr q_vec coordFn gs hgs
      let rCoords := emitQueryCoords m r p b q_vec coordFn gs
      let coordWires : Fin (m * b) → B2Out := fun idx =>
        if hb0 : b = 0 then .const false
        else
          have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
          rCoords.1 ⟨idx.val / b, (Nat.div_lt_iff_lt_mul hb_pos).mpr idx.isLt⟩
            ⟨idx.val % b, Nat.mod_lt _ hb_pos⟩
      have hcw_val : ∀ idx : Fin (m * b), (coordWires idx).valid (m * r + rCoords.2.length) = true := by
        intro idx; dsimp only [coordWires]; have hb0 : b ≠ 0 := by omega
        simp only [hb0, ↓reduceDIte]; exact hc_val _ _
      obtain ⟨hg_len, hg_wf, hg_val, ⟨extG, hg_ext⟩, hg_ev⟩ :=
        emitGLOracleReg_spec (p := p) hmr hb coordWires hCwf hCvc rs σ rCoords.2 hc_wf hcw_val
      let rReg := emitGLOracleReg (m * r) m p b b_p t_gl coordWires C rs σ rCoords.2
      obtain ⟨hr_len, hr_glen, hr_wf, hr_val, ⟨extR, hr_ext⟩, hr_ev⟩ := ih rReg.2 hg_wf
      let rRest := emitAllQueryRegs m r p d b b_p t_gl k q_vec x₀ s ys C rs σ rest rReg.2
      have hmonoR : rReg.2.length ≤ rRest.2.length := by
        dsimp only [rRest]; rw [hr_ext, List.length_append]; omega
      refine ⟨by dsimp only [emitAllQueryRegs]; rw [List.length_cons, hr_len]; rfl,
        ?_, hr_wf, ?_, ⟨extC ++ extG ++ extR, ?_⟩, ?_⟩
      · change rRest.2.length ≤ gs.length + (q :: rest).length * stv01SingleQueryCost m r b b_p t_gl C.size
        dsimp only [stv01SingleQueryCost]
        have h1 : rCoords.2.length ≤ gs.length + m * (b * (3 * 2 ^ r)) := hc_len
        have h2 : rReg.2.length ≤ rCoords.2.length + glOracleRegCost b_p t_gl C.size := hg_len
        have h3 : rRest.2.length ≤ rReg.2.length +
            rest.length * (m * (b * (3 * 2 ^ r)) + glOracleRegCost b_p t_gl C.size) := hr_glen
        have hmul : (q :: rest).length * (m * (b * (3 * 2 ^ r)) + glOracleRegCost b_p t_gl C.size) =
            (m * (b * (3 * 2 ^ r)) + glOracleRegCost b_p t_gl C.size) +
            rest.length * (m * (b * (3 * 2 ^ r)) + glOracleRegCost b_p t_gl C.size) := by
          simp only [List.length_cons]; ring
        omega
      · intro reg hreg bit
        dsimp only [emitAllQueryRegs] at hreg ⊢
        rcases List.mem_cons.mp hreg with rfl | hreg'
        · exact b2Out_valid_mono_stv (hg_val bit) (Nat.add_le_add_left hmonoR (m * r))
        · exact hr_val reg hreg' bit
      · dsimp only [emitAllQueryRegs]
        rw [hr_ext, hg_ext, hc_ext]; simp [List.append_assoc]
      · intro x idx hidx hidx' bit
        cases idx with
        | zero =>
            dsimp only [emitAllQueryRegs] at hidx ⊢
            rw [List.getElem_cons_zero, List.getElem_cons_zero]
            have hvals_len : (evalB2Gates rReg.2 (padInput (m * r) (finVecToWord x))).length =
                m * r + rReg.2.length := by rw [evalB2Gates_length, padInput_length]
            rw [hr_ext, evalB2Gates_append,
              b2Out_eval_append_stable extR (hvals_len.symm ▸ hg_val bit)]
            refine hg_ev (finVecToWord x)
              (fun j => natToBits b ((q_vec j).val * p +
                (stv01QueryPoint p m d x₀ s ys (packCubePoint p m r x) iui.1 uidx.1 uidx.2 j).val))
              (fun j bit' => ?_) bit
            dsimp only [coordWires]
            have hb0 : b ≠ 0 := by omega
            simp only [hb0, ↓reduceDIte]
            have hdiv : (j.val * b + bit'.val) / b = j.val := by
              rw [Nat.mul_comm j.val b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt bit'.isLt, add_zero]
            have hmod : (j.val * b + bit'.val) % b = bit'.val := by
              rw [Nat.mul_comm j.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt bit'.isLt]
            have hf1 : (⟨(j.val * b + bit'.val) / b,
                (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
                  have hj : j.val + 1 ≤ m := j.isLt; have hbt := bit'.isLt; nlinarith)⟩ : Fin m) = j :=
              Fin.ext hdiv
            have hf2 : (⟨(j.val * b + bit'.val) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = bit' :=
              Fin.ext hmod
            rw [hf1, hf2]; exact hc_ev x j bit'
        | succ idx' =>
            dsimp only [emitAllQueryRegs] at hidx ⊢
            rw [List.getElem_cons_succ, List.getElem_cons_succ]
            exact hr_ev x idx' (Nat.lt_of_succ_lt_succ hidx) (Nat.lt_of_succ_lt_succ hidx') bit

/-- Explicit `B2Circuit` size bound for reconstructing `f : (Fin (m * r) → Bool) → Bool` from
a `(m * b + b_p)`-input `B2Circuit` `C` of size `Csize` via Goldreich–Levin and STV01 local
list decoding. -/
def stv01ReconstructionBound (m r p d D k b b_p t_gl Csize : ℕ) : ℕ :=
  k * ((d + 1) * p) * stv01SingleQueryCost m r b b_p t_gl Csize +
  stv01DecoderFGateBound p d D k * fgateCompileCost b_p +
  3 * 2 ^ b_p

/-- `stv01ReconstructionBound` is monotone in the predictor size `Csize`. -/
theorem stv01ReconstructionBound_mono {m r p d D k b b_p t_gl S₁ S₂ : ℕ} (h : S₁ ≤ S₂) :
    stv01ReconstructionBound m r p d D k b b_p t_gl S₁ ≤
      stv01ReconstructionBound m r p d D k b b_p t_gl S₂ := by
  dsimp only [stv01ReconstructionBound, stv01SingleQueryCost, glOracleRegCost]
  have h1 : (2 ^ t_gl - 1) * S₁ ≤ (2 ^ t_gl - 1) * S₂ := Nat.mul_le_mul_left _ h
  have h2 : b_p * ((2 ^ t_gl - 1) * S₁ + 3 * (2 ^ t_gl - 1) ^ 2) ≤
      b_p * ((2 ^ t_gl - 1) * S₂ + 3 * (2 ^ t_gl - 1) ^ 2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 _)
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right h2 _) _)) _) _

/-- **Full STV01 `B2Circuit` Reconstruction Theorem (`stv01_circuit_reconstruction`):**
Given a well-formed `(m * b + b_p)`-input `B2Circuit` `C` and fixed advice `(q_vec, rs, σ, x₀, s, a, ys)`
whose composed Goldreich–Levin + STV01 local list decoder agrees with `boolToZMod p (f x)` at
every `x : Fin (m * r) → Bool`, there exists a well-formed `(m * r)`-input `B2Circuit` `C_f` of
size `≤ stv01ReconstructionBound m r p d D k b b_p t_gl C.size` computing `f x` EXACTLY on
every `x : Fin (m * r) → Bool`! -/
theorem stv01_circuit_reconstruction {m r p d D k b b_p t_gl : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 1 ≤ b) (hbp : p ≤ 2 ^ b_p)
    (hd : 1 ≤ d) (hlt : p < (weightedExpsList d D).length) (hk : k < p)
    (q_vec : Fin m → Fin (2 ^ b / p)) (x₀ : Fin m → ZMod p) (s a : ZMod p)
    (ys : Fin k → Fin m → ZMod p) {C : B2Circuit} (hCwf : C.WellFormed)
    (hCvc : C.varCount = m * b + b_p) (rs : Fin t_gl → Fin b_p → Bool) (σ : Fin t_gl → Bool)
    (f : (Fin (m * r) → Bool) → Bool)
    (hdec : ∀ x : Fin (m * r) → Bool,
      let r_gl : (Fin m → ZMod p) → ZMod p := fun z =>
        ((bitsToNat (glDecodeVec (fun w => evalB2Fin C
          (joinEncInput (fun j => natToBits b ((q_vec j).val * p + (z j).val)) w)) rs σ) : ℕ) : ZMod p)
      stv01LocalDecoder hlt r_gl x₀ s a ys (packCubePoint p m r x) =
        PNP.BFNWLowDegreeExtensionCore.boolToZMod p (f x)) :
    ∃ C_f : B2Circuit,
      C_f.WellFormed ∧ C_f.varCount = m * r ∧
      C_f.size ≤ stv01ReconstructionBound m r p d D k b b_p t_gl C.size ∧
      ∀ x : Fin (m * r) → Bool, evalB2Fin C_f x = f x := by
  have hmr : 1 ≤ m * r := Nat.mul_pos hm hr
  let K := k * ((d + 1) * p)
  let fqs := List.finRange K
  let r_gl : (Fin m → ZMod p) → ZMod p := fun z =>
    ((bitsToNat (glDecodeVec (fun w => evalB2Fin C
      (joinEncInput (fun j => natToBits b ((q_vec j).val * p + (z j).val)) w)) rs σ) : ℕ) : ZMod p)
  have hwf0 : B2GatesWF (m * r) [] := fun _ hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨hq_rlen, hq_glen, hq_wf, hq_rval, _, hq_ev⟩ :=
    emitAllQueryRegs_spec hm hr hb q_vec x₀ s ys hCwf hCvc rs σ fqs [] hwf0
  let rQ := emitAllQueryRegs m r p d b b_p t_gl k q_vec x₀ s ys C rs σ fqs []
  have hq_rlen' : rQ.1.length = K := by simpa [rQ, fqs, List.length_finRange] using hq_rlen
  obtain ⟨fgs, outW, hfgs_len, hfgs_wf, houtW_lt, hfgs_ev⟩ := fvc_stv01LocalDecoder hd hlt hk s a
  have hwf_rQ : FGatesWF rQ.1.length fgs := by rwa [hq_rlen']
  let valsOf : (Fin (m * r) → Bool) → List (ZMod p) := fun x =>
    fqs.map fun q : Fin K =>
      let iui := finProdFinEquiv.symm q
      let uidx := finProdFinEquiv.symm iui.2
      r_gl (stv01QueryPoint p m d x₀ s ys (packCubePoint p m r x) iui.1 uidx.1 uidx.2)
  have hvals_len : ∀ x, (valsOf x).length = rQ.1.length := fun x => by
    simp [valsOf, fqs, hq_rlen']
  obtain ⟨hc_rlen, hc_glen, hc_wf, hc_rval, _, _⟩ :=
    compileFGates_spec hmr hbp fgs rQ.1 rQ.2 (valsOf (fun _ => false)) hq_wf hq_rval
      (hvals_len _) hwf_rQ
  let rC := compileFGates (m * r) b_p fgs rQ.1 rQ.2
  have hout_idx : outW () < rC.1.length := by rw [hc_rlen, hq_rlen']; exact houtW_lt ()
  let outReg : Fin b_p → B2Out := rC.1[outW ()]'hout_idx
  let outL := List.ofFn outReg
  have houtReg_val : ∀ w ∈ outL, w.valid (m * r + rC.2.length) = true := by
    intro w hw; rw [List.mem_ofFn] at hw; obtain ⟨j, rfl⟩ := hw
    exact hc_rval outReg (List.getElem_mem hout_idx) j
  obtain ⟨ht_len, ht_wf, ht_val, _, ht_ev⟩ :=
    emitTTOut_spec hmr outL (fun bits => decide (bitsToNat bits ≠ 0)) rC.2 hc_wf houtReg_val
  let rFinal := emitTTOut (m * r) outL (fun bits => decide (bitsToNat bits ≠ 0)) rC.2
  refine ⟨⟨m * r, rFinal.2, rFinal.1⟩, B2Circuit.wellFormed_of_forall ht_val ht_wf, rfl, ?_, fun x => ?_⟩
  · change rFinal.2.length ≤ stv01ReconstructionBound m r p d D k b b_p t_gl C.size
    dsimp only [stv01ReconstructionBound]
    have h1 : rQ.2.length ≤ k * ((d + 1) * p) * stv01SingleQueryCost m r b b_p t_gl C.size := by
      simpa [rQ, fqs, K, List.length_finRange] using hq_glen
    have h2 : rC.2.length ≤ rQ.2.length + fgs.length * fgateCompileCost b_p := hc_glen
    have h3 : fgs.length * fgateCompileCost b_p ≤
        stv01DecoderFGateBound p d D k * fgateCompileCost b_p :=
      Nat.mul_le_mul_right _ hfgs_len
    have h4 : rFinal.2.length ≤ rC.2.length + 3 * 2 ^ b_p := by
      have h4' : rFinal.2.length ≤ rC.2.length + 3 * (2 ^ b_p - 1) := by
        simpa [rFinal, outL, List.length_ofFn] using ht_len
      omega
    omega
  · dsimp only [evalB2Fin, B2Circuit.eval]
    rw [ht_ev (finVecToWord x)]
    obtain ⟨_, _, _, _, _, hc_ev_x⟩ :=
      compileFGates_spec hmr hbp fgs rQ.1 rQ.2 (valsOf x) hq_wf hq_rval (hvals_len x) hwf_rQ
    have hmatch_x : ∀ (i : ℕ) (hi : i < rQ.1.length) (j : Fin b_p),
        ((rQ.1[i]'hi) j).eval (evalB2Gates rQ.2 (padInput (m * r) (finVecToWord x))) =
          natToBits b_p ((valsOf x).getD i 0).val j := by
      intro i hi j
      have hiK : i < fqs.length := by rw [List.length_finRange, ← hq_rlen']; exact hi
      have hq_x := hq_ev x i hi hiK j
      have hget_fin : fqs[i]'hiK = ⟨i, by rw [← hq_rlen']; exact hi⟩ := by simp [fqs]
      have hlt_v : i < (valsOf x).length := by rw [hvals_len x]; exact hi
      have hget_val : (valsOf x).getD i 0 =
          let q : Fin K := ⟨i, by rw [← hq_rlen']; exact hi⟩
          let iui := finProdFinEquiv.symm q
          let uidx := finProdFinEquiv.symm iui.2
          r_gl (stv01QueryPoint p m d x₀ s ys (packCubePoint p m r x) iui.1 uidx.1 uidx.2) := by
        rw [List.getD_eq_getElem _ _ hlt_v]; simp [valsOf, fqs]
      rw [hget_val]; simpa [rQ, hget_fin, r_gl, ZMod.val_natCast] using hq_x
    have hout_bits : ∀ j : Fin b_p,
        (outReg j).eval (evalB2Gates rC.2 (padInput (m * r) (finVecToWord x))) =
          natToBits b_p (PNP.BFNWLowDegreeExtensionCore.boolToZMod p (f x)).val j := by
      intro j
      have h1 := hc_ev_x (finVecToWord x) hmatch_x (outW ()) hout_idx j
      have h2 := hfgs_ev (fun q =>
        let iui := finProdFinEquiv.symm q
        let uidx := finProdFinEquiv.symm iui.2
        r_gl (stv01QueryPoint p m d x₀ s ys (packCubePoint p m r x) iui.1 uidx.1 uidx.2)) ()
      have h3 : stv01DecoderEval d D k hlt s a (fun q =>
            let iui := finProdFinEquiv.symm q
            let uidx := finProdFinEquiv.symm iui.2
            r_gl (stv01QueryPoint p m d x₀ s ys (packCubePoint p m r x) iui.1 uidx.1 uidx.2)) =
          PNP.BFNWLowDegreeExtensionCore.boolToZMod p (f x) :=
        (stv01LocalDecoder_eq_eval hlt r_gl x₀ s a ys (packCubePoint p m r x)).symm.trans (hdec x)
      change ((rC.1[outW ()]'hout_idx) j).eval (evalB2Gates rC.2 (padInput (m * r) (finVecToWord x))) = _
      rw [h1]
      change natToBits b_p ((evalFGates fgs ((List.finRange K).map _)).getD (outW ()) 0).val j = _
      rw [h2]; dsimp only; rw [h3]
    have hbits_eq : bitsToNat (fun u : Fin outL.length =>
        (outL.get u).eval (evalB2Gates rC.2 (padInput (m * r) (finVecToWord x)))) =
        (PNP.BFNWLowDegreeExtensionCore.boolToZMod p (f x)).val := by
      have hcongr : bitsToNat (fun u : Fin outL.length =>
          (outL.get u).eval (evalB2Gates rC.2 (padInput (m * r) (finVecToWord x)))) =
          bitsToNat (natToBits b_p (PNP.BFNWLowDegreeExtensionCore.boolToZMod p (f x)).val) := by
        refine bitsToNat_congr_len List.length_ofFn _ _ fun i hi₁ hi₂ => ?_
        dsimp only [outL]; rw [List.get_eq_getElem, List.getElem_ofFn]; exact hout_bits ⟨i, hi₂⟩
      rw [hcongr, bitsToNat_natToBits_of_lt (lt_of_lt_of_le (ZMod.val_lt _) hbp)]
    rw [hbits_eq]
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    cases hfx : f x with
    | false => simp [PNP.BFNWLowDegreeExtensionCore.boolToZMod]
    | true =>
        simp only [PNP.BFNWLowDegreeExtensionCore.boolToZMod, ↓reduceIte, decide_eq_true_eq]
        have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        omega

end CircuitSynthesis

/-! ## Section 4: STV01 Worst-Case-to-Average-Case Amplification and Optimal PRGs -/

section MainSTV01Theorems

/-- Worst-case `B2Circuit` hardness: no well-formed `n`-input `B2Circuit` of size `≤ S`
computes `f : (Fin n → Bool) → Bool` on all inputs. -/
def IsWorstCaseHardB2 (n S : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.size ≤ S →
    ∃ x : Fin n → Bool, evalB2Fin C x ≠ f x

/-- Exact bridge between `HardnessVsRandomnessNW.agreeCount` and `Finset.univ.filter`. -/
theorem agreeCount_eq_card_filter (ℓ : ℕ) (g f : (Fin ℓ → Bool) → Bool) :
    agreeCount ℓ g f = (Finset.univ.filter fun u : Fin ℓ → Bool => g u = f u).card := by
  dsimp only [agreeCount]
  have hto : ((allFinVecs ℓ).filter fun u => g u == f u).toFinset =
      Finset.univ.filter fun u : Fin ℓ → Bool => g u = f u := by
    ext u; simp [mem_allFinVecs]
  rw [← hto, List.toFinset_card_of_nodup ((allFinVecs_nodup ℓ).filter _)]

/-- **STV01 Worst-Case to Average-Case Hardness Amplification Without the XOR Lemma
(`stv01_worst_to_avg_hardness_amp`):**
Composing quotient fixing, Goldreich–Levin Hadamard local list decoding, STV01 Reed–Muller
local list decoding on the packed subcube, and `B2Circuit` synthesis amplifies worst-case
hardness of `f` on `m * r` bits directly into `(1/2 + 1/invEps)`-average-case hardness of
`stv01Enc p m r b b_p f` on `m * b + b_p` bits! -/
theorem stv01_worst_to_avg_hardness_amp {p m r b b_p t_gl invEps S_avg : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 1 ≤ b) (hbp : p ≤ 2 ^ b_p) (hp_r : 2 ^ r ≤ p)
    (hinvEps : 1 ≤ invEps) (ht_gl : 2 ≤ t_gl)
    (hwrap : 4 * m * p * invEps ≤ 2 ^ b)
    (hgl_t : 2 * b_p * (2 * (2 * invEps)) ^ 2 ≤ 4 * (2 ^ t_gl - 1))
    (hd_lt : m * (2 ^ r - 1) + 1 < p) (hk : 2 * (m * r + 1) < p)
    (hD_thr : 2 * (4 * (2 * invEps) * 2 ^ t_gl) * (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) / (m * (2 ^ r - 1)) < p)
    (hfield : 8 * (m * (2 ^ r - 1) + 1) *
      (4 * (4 * (2 * invEps) * 2 ^ t_gl) * (p - 1) + p * Nat.sqrt (2 * (m * (2 ^ r - 1)) * p)) ≤
      p * (p - 1))
    {f : (Fin (m * r) → Bool) → Bool}
    (hHard : IsWorstCaseHardB2 (m * r)
      (stv01ReconstructionBound m r p (m * (2 ^ r - 1)) (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p))
        (2 * (m * r + 1)) b b_p t_gl S_avg) f) :
    IsAvgCaseHardB2 (m * b + b_p) S_avg invEps (stv01Enc p m r b b_p f) := by
  intro C hCwf hCvc hCsz hadv
  rw [agreeCount_eq_card_filter] at hadv
  -- 1. Quotient fixing eliminates modular wrap-around bias.
  obtain ⟨q_vec, hq_adv⟩ := quotient_fixing_exists hb hinvEps hwrap f (evalB2Fin C) hadv
  -- 2. Goldreich–Levin Hadamard local list decoding yields a fixed `(rs, σ)`.
  have hcard_z : Fintype.card (Fin m → ZMod p) = p ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨rs, σ, hgl_dens⟩ := goldreich_levin_exists_fixed_advice (α := Fin m → ZMod p)
    ht_gl hgl_t (fun z => natToBits b_p (MvPolynomial.eval z (ldeH (p := p) f)).val)
    (fun z w => evalB2Fin C (joinEncInput (fun i => natToBits b ((q_vec i).val * p + (z i).val)) w))
    (by simpa [hcard_z] using hq_adv)
  rw [hcard_z] at hgl_dens
  -- 3. Convert decoded `b_p`-bit vectors into `ZMod p` oracle `r_gl` preserving all agreements.
  let r_gl : (Fin m → ZMod p) → ZMod p := fun z =>
    ((bitsToNat (glDecodeVec (fun w => evalB2Fin C
      (joinEncInput (fun j => natToBits b ((q_vec j).val * p + (z j).val)) w)) rs σ) : ℕ) : ZMod p)
  have hsub_ag : (Finset.univ.filter fun z : Fin m → ZMod p =>
        glDecodeVec (fun w => evalB2Fin C
          (joinEncInput (fun i => natToBits b ((q_vec i).val * p + (z i).val)) w)) rs σ =
        natToBits b_p (MvPolynomial.eval z (ldeH (p := p) f)).val) ⊆
      (Finset.univ.filter fun z : Fin m → ZMod p =>
        r_gl z = MvPolynomial.eval z (ldeH (p := p) f)) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ z, ?_⟩
    dsimp only [r_gl]
    rw [hz.2, bitsToNat_natToBits_of_lt (lt_of_lt_of_le (ZMod.val_lt _) hbp), ZMod.natCast_zmod_val]
  have hdens : p ^ m ≤ 4 * (2 * invEps) * 2 ^ t_gl *
      (Finset.univ.filter fun z : Fin m → ZMod p => r_gl z = MvPolynomial.eval z (ldeH (p := p) f)).card :=
    le_trans hgl_dens (Nat.mul_le_mul_left _ (Finset.card_le_card hsub_ag))
  have hA_pos : 0 < (Finset.univ.filter fun z : Fin m → ZMod p =>
      r_gl z = MvPolynomial.eval z (ldeH (p := p) f)).card := by
    by_contra h0; push Not at h0
    have hcz : (Finset.univ.filter fun z : Fin m → ZMod p =>
        r_gl z = MvPolynomial.eval z (ldeH (p := p) f)).card = 0 := by omega
    rw [hcz, mul_zero] at hdens
    exact absurd hdens (not_le.mpr (Nat.pow_pos (Fact.out : Nat.Prime p).pos))
  -- 4. STV01 Reed–Muller local list decoding recovers `ldeH f` everywhere on the subcube image `T`.
  have hd_pos : 1 ≤ m * (2 ^ r - 1) := by
    have h2r : 2 ≤ 2 ^ r := calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    exact Nat.mul_pos hm (by omega)
  let T : Finset (Fin m → ZMod p) := Finset.univ.image (packCubePoint p m r)
  have hT_card : T.card ≤ 2 ^ (m * r) := by
    calc T.card ≤ (Finset.univ : Finset (Fin (m * r) → Bool)).card := Finset.card_image_le
      _ = 2 ^ (m * r) := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨x₀, s, ys, _, hall⟩ := stv01_local_list_decode_subset_everywhere hd_pos hd_lt r_gl
    (ldeH (p := p) f) (totalDegree_ldeH_le f) hA_pos hdens hD_thr hLp hfield T hT_card
  have hlt : p < (weightedExpsList (m * (2 ^ r - 1)) (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p))).length := by
    rw [length_weightedExpsList]; exact card_weightedExps_sqrt_gt hd_pos
  have hdec : ∀ x : Fin (m * r) → Bool,
      stv01LocalDecoder hlt r_gl x₀ s (MvPolynomial.eval x₀ (ldeH (p := p) f)) ys
        (packCubePoint p m r x) = PNP.BFNWLowDegreeExtensionCore.boolToZMod p (f x) := fun x => by
    rw [hall (packCubePoint p m r x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)]
    exact eval_ldeH_packCubePoint hr hp_r f x
  -- 5. Synthesize a genuine `B2Circuit` `C_f` computing `f` everywhere, contradicting `hHard`.
  obtain ⟨C_f, hCf_wf, hCf_vc, hCf_sz, hCf_ev⟩ :=
    stv01_circuit_reconstruction hm hr hb hbp hd_pos hlt hk q_vec x₀ s
      (MvPolynomial.eval x₀ (ldeH (p := p) f)) ys hCwf hCvc rs σ f hdec
  obtain ⟨x, hx⟩ := hHard C_f hCf_wf hCf_vc (le_trans hCf_sz (stv01ReconstructionBound_mono hCsz))
  exact hx (hCf_ev x)

/-- **Bertrand Prime Construction (`stv01_exists_valid_prime`):**
For any `(m, r, invEps, t_gl)` with `1 ≤ m, r, invEps`, Bertrand's postulate yields a prime
`p` of explicit polynomial size `≤ 2 * max (2^r) (max (2*(m*r+1)+1) (512*(d+1)^3*(E+1)^2))`
satisfying all finite-field hypotheses of `stv01_worst_to_avg_hardness_amp`. -/
theorem stv01_exists_valid_prime (m r invEps t_gl : ℕ) :
    let d := m * (2 ^ r - 1)
    let k := 2 * (m * r + 1)
    let E := 4 * (2 * invEps) * 2 ^ t_gl
    let B := max (2 ^ r) (max (k + 1) (512 * (d + 1) ^ 3 * (E + 1) ^ 2))
    ∃ p : ℕ, Nat.Prime p ∧ B < p ∧ p ≤ 2 * B ∧
      2 ^ r ≤ p ∧ d + 1 < p ∧ k < p ∧
      2 * E * (Nat.sqrt (2 * d * p) + 1) ≤ p ∧
      Nat.sqrt (2 * d * p) / d < p ∧
      8 * (d + 1) * (4 * E * (p - 1) + p * Nat.sqrt (2 * d * p)) ≤ p * (p - 1) := by
  dsimp only
  set d := m * (2 ^ r - 1)
  set k := 2 * (m * r + 1)
  set E := 4 * (2 * invEps) * 2 ^ t_gl
  set B := max (2 ^ r) (max (k + 1) (512 * (d + 1) ^ 3 * (E + 1) ^ 2))
  have hB_pos : B ≠ 0 := by
    have h512 : 512 ≤ 512 * (d + 1) ^ 3 * (E + 1) ^ 2 := by
      nlinarith [Nat.one_le_pow 3 (d + 1) (by omega), Nat.one_le_pow 2 (E + 1) (by omega)]
    have : 512 ≤ B := le_trans h512 (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  obtain ⟨p, hp, hBp, hp2B⟩ := Nat.exists_prime_lt_and_le_two_mul B hB_pos
  have h2r : 2 ^ r ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hBp)
  have hk_lt : k < p :=
    Nat.lt_of_succ_lt (lt_of_le_of_lt (le_trans (le_max_left (k + 1) _) (le_max_right _ _)) hBp)
  have hcore : 512 * (d + 1) ^ 3 * (E + 1) ^ 2 < p :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hBp
  have hd3 : d + 1 ≤ (d + 1) ^ 3 := Nat.le_self_pow (by omega) (d + 1)
  have hE2 : E + 1 ≤ (E + 1) ^ 2 := Nat.le_self_pow (by omega) (E + 1)
  have hE2_pos : 1 ≤ (E + 1) ^ 2 := Nat.one_le_pow 2 (E + 1) (by omega)
  have hd_lt : d + 1 < p := by nlinarith
  set D := Nat.sqrt (2 * d * p)
  have hD_sq : D * D ≤ 2 * d * p := Nat.sqrt_le (2 * d * p)
  have hD_thr : 2 * E * (D + 1) ≤ p := by
    by_cases hD0 : D = 0
    · rw [hD0]; nlinarith [Nat.one_le_pow 3 (d + 1) (by omega)]
    · have h1 : (2 * E * (D + 1)) ^ 2 ≤ 32 * d * E ^ 2 * p := by
        have hD1 : D + 1 ≤ 2 * D := by omega
        calc (2 * E * (D + 1)) ^ 2 ≤ (2 * E * (2 * D)) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
          _ = 16 * E ^ 2 * (D * D) := by ring
          _ ≤ 16 * E ^ 2 * (2 * d * p) := Nat.mul_le_mul_left _ hD_sq
          _ = 32 * d * E ^ 2 * p := by ring
      have h2 : 32 * d * E ^ 2 < p := by
        have hEsq : E ^ 2 ≤ (E + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h32 : 32 * d * E ^ 2 ≤ 512 * (d + 1) ^ 3 * (E + 1) ^ 2 := by nlinarith
        omega
      nlinarith
  have hLp : D / d < p := by
    have hD_lt_p : D < p := by
      have : 2 * d < p := by nlinarith
      nlinarith
    exact lt_of_le_of_lt (Nat.div_le_self D d) hD_lt_p
  have hfield : 8 * (d + 1) * (4 * E * (p - 1) + p * D) ≤ p * (p - 1) := by
    have hhalf1 : 64 * (d + 1) * E ≤ p := by
      have : 64 * (d + 1) * E ≤ 512 * (d + 1) ^ 3 * (E + 1) ^ 2 := by nlinarith
      omega
    have hhalf2 : 16 * (d + 1) * D ≤ p - 1 := by
      have hsq : (16 * (d + 1) * D) ^ 2 < p ^ 2 := by
        have h1 : (16 * (d + 1) * D) ^ 2 ≤ 512 * (d + 1) ^ 3 * p := by
          calc (16 * (d + 1) * D) ^ 2 = 256 * (d + 1) ^ 2 * (D * D) := by ring
            _ ≤ 256 * (d + 1) ^ 2 * (2 * d * p) := Nat.mul_le_mul_left _ hD_sq
            _ ≤ 256 * (d + 1) ^ 2 * (2 * (d + 1) * p) := by
                refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right p (by omega))
            _ = 512 * (d + 1) ^ 3 * p := by ring
        have h2 : 512 * (d + 1) ^ 3 < p := by
          have : 1 ≤ (E + 1) ^ 2 := Nat.one_le_pow 2 (E + 1) (by omega)
          nlinarith
        nlinarith [hp.pos]
      have hlt : 16 * (d + 1) * D < p := by nlinarith
      omega
    have h1 : 64 * (d + 1) * E * (p - 1) ≤ p * (p - 1) := Nat.mul_le_mul_right _ hhalf1
    have h2 : 16 * (d + 1) * p * D ≤ p * (p - 1) := by
      calc 16 * (d + 1) * p * D = p * (16 * (d + 1) * D) := by ring
        _ ≤ p * (p - 1) := Nat.mul_le_mul_left p hhalf2
    linarith
  exact ⟨p, hp, hBp, hp2B, h2r, hd_lt, hk_lt, hD_thr, hLp, hfield⟩

/-- **STV01 Worst-Case Circuit Lower Bounds Imply NW PRGs (`stv01_worst_case_lb_implies_prg`):**
Plugs `stv01_worst_to_avg_hardness_amp` directly into `HardnessVsRandomnessNW.nw_average_case_hardness_implies_prg`. -/
theorem stv01_worst_case_lb_implies_prg {p m r b b_p t_gl m_out d_seed a s invEps : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 1 ≤ b) (hbp : p ≤ 2 ^ b_p) (hp_r : 2 ^ r ≤ p)
    (hm_out : 1 ≤ m_out) (hinvEps : 1 ≤ invEps) (ht_gl : 2 ≤ t_gl)
    {S_des : Fin m_out → Finset (Fin d_seed)} (hDes : IsNWDesign m_out d_seed (m * b + b_p) a S_des)
    (hwrap : 4 * m * p * (invEps * m_out) ≤ 2 ^ b)
    (hgl_t : 2 * b_p * (2 * (2 * (invEps * m_out))) ^ 2 ≤ 4 * (2 ^ t_gl - 1))
    (hd_lt : m * (2 ^ r - 1) + 1 < p) (hk : 2 * (m * r + 1) < p)
    (hD_thr : 2 * (4 * (2 * (invEps * m_out)) * 2 ^ t_gl) *
      (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) / (m * (2 ^ r - 1)) < p)
    (hfield : 8 * (m * (2 ^ r - 1) + 1) *
      (4 * (4 * (2 * (invEps * m_out)) * 2 ^ t_gl) * (p - 1) +
        p * Nat.sqrt (2 * (m * (2 ^ r - 1)) * p)) ≤ p * (p - 1))
    {f : (Fin (m * r) → Bool) → Bool}
    (hHard : IsWorstCaseHardB2 (m * r)
      (stv01ReconstructionBound m r p (m * (2 ^ r - 1)) (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p))
        (2 * (m * r + 1)) b b_p t_gl (s + 3 * m_out * 2 ^ a)) f) :
    FoolsB2Circuits d_seed m_out (nwGen S_des (stv01Enc p m r b b_p f)) s invEps :=
  nw_average_case_hardness_implies_prg hm_out hDes
    (stv01_worst_to_avg_hardness_amp hm hr hb hbp hp_r (Nat.mul_pos hinvEps hm_out) ht_gl
      hwrap hgl_t hd_lt hk hD_thr hLp hfield hHard)

/-- **STV01 Worst-Case Circuit Lower Bounds Derandomize Promise-`BPP` Circuits
(`stv01_worst_case_lb_derandomizes_bpp`):**
Directly composes `stv01_worst_case_lb_implies_prg` (at `invEps = 6`) with
`HardnessVsRandomnessNW.prg_derandomizes_circuit_bpp`. -/
theorem stv01_worst_case_lb_derandomizes_bpp {n p m r b b_p t_gl m_out d_seed a s : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 1 ≤ b) (hbp : p ≤ 2 ^ b_p) (hp_r : 2 ^ r ≤ p)
    (hm_out : 1 ≤ m_out) (ht_gl : 2 ≤ t_gl)
    {S_des : Fin m_out → Finset (Fin d_seed)} (hDes : IsNWDesign m_out d_seed (m * b + b_p) a S_des)
    (hwrap : 4 * m * p * (6 * m_out) ≤ 2 ^ b)
    (hgl_t : 2 * b_p * (2 * (2 * (6 * m_out))) ^ 2 ≤ 4 * (2 ^ t_gl - 1))
    (hd_lt : m * (2 ^ r - 1) + 1 < p) (hk : 2 * (m * r + 1) < p)
    (hD_thr : 2 * (4 * (2 * (6 * m_out)) * 2 ^ t_gl) *
      (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) / (m * (2 ^ r - 1)) < p)
    (hfield : 8 * (m * (2 ^ r - 1) + 1) *
      (4 * (4 * (2 * (6 * m_out)) * 2 ^ t_gl) * (p - 1) +
        p * Nat.sqrt (2 * (m * (2 ^ r - 1)) * p)) ≤ p * (p - 1))
    {f : (Fin (m * r) → Bool) → Bool}
    (hHard : IsWorstCaseHardB2 (m * r)
      (stv01ReconstructionBound m r p (m * (2 ^ r - 1)) (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p))
        (2 * (m * r + 1)) b b_p t_gl (s + 3 * m_out * 2 ^ a)) f)
    {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m_out C prom L) :
    ∀ x : Fin n → Bool, prom x →
      derandBPP n d_seed m_out (nwGen S_des (stv01Enc p m r b b_p f)) C x = L x :=
  prg_derandomizes_circuit_bpp
    (stv01_worst_case_lb_implies_prg hm hr hb hbp hp_r hm_out (by omega) ht_gl hDes
      hwrap hgl_t hd_lt hk hD_thr hLp hfield hHard) hCsz hBPP

/-- Elementary binomial lower bound: `(K + 1) * r ≤ d → K ^ r ≤ Nat.choose d r`. -/
theorem choose_ge_pow_of_mul_le {K r d : ℕ} (h : (K + 1) * r ≤ d) : K ^ r ≤ Nat.choose d r := by
  have hdesc : ∀ t : ℕ, t ≤ r → K ^ t * Nat.factorial t ≤ d.descFactorial t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
        intro ht
        rw [Nat.descFactorial_succ, Nat.factorial_succ, pow_succ]
        have hdt : K * (t + 1) ≤ d - t := by
          have h1 : K * (t + 1) + t ≤ d := by nlinarith
          omega
        calc K ^ t * K * ((t + 1) * t.factorial) = (K * (t + 1)) * (K ^ t * t.factorial) := by ring
          _ ≤ (d - t) * d.descFactorial t := Nat.mul_le_mul hdt (ih (by omega))
  have hmul := hdesc r (le_refl r)
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial r)] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos r)

/-- **Linear-Seed Nisan–Wigderson Design Construction (`exists_linear_seed_nwDesign`):**
Whenever `ℓ ≤ C * (a + 1)` and `m_out < 2 ^ (a + 1)`, `greedy_nwDesign_exists_of_mul_lt`
constructs an `(ℓ, a)`-design `S : Fin m_out → Finset (Fin d_seed)` with seed length
`d_seed = (2 * 4 ^ C + 1) * (a + 1) ≤ (2 * 4 ^ C + 1) * ℓ` (`O(ℓ) = O(log m_out)`). -/
theorem exists_linear_seed_nwDesign {m_out ℓ a C : ℕ} (ha_le : a + 1 ≤ ℓ)
    (hC_le : ℓ ≤ C * (a + 1)) (hm_lt : m_out < 2 ^ (a + 1)) :
    let d_seed := (2 * 4 ^ C + 1) * (a + 1)
    d_seed ≤ (2 * 4 ^ C + 1) * ℓ ∧ ∃ S : Fin m_out → Finset (Fin d_seed),
      IsNWDesign m_out d_seed ℓ a S := by
  set r := a + 1
  set K := 2 * 4 ^ C
  set d := (K + 1) * r
  refine ⟨Nat.mul_le_mul_left _ ha_le, greedy_nwDesign_exists_of_mul_lt ?_⟩
  have hchoose_le : Nat.choose ℓ r ≤ 2 ^ ℓ := by
    have hsum := Nat.sum_range_choose ℓ
    have hmem : r ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) (le_of_eq hsum)
  have hpow_le : m_out * Nat.choose ℓ r ^ 2 < K ^ r := by
    have hsq : Nat.choose ℓ r ^ 2 ≤ (4 ^ C) ^ r := by
      calc Nat.choose ℓ r ^ 2 ≤ (2 ^ ℓ) ^ 2 := Nat.pow_le_pow_left hchoose_le 2
        _ = 4 ^ ℓ := by rw [← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num
        _ ≤ 4 ^ (C * r) := Nat.pow_le_pow_right (by omega) hC_le
        _ = (4 ^ C) ^ r := by rw [pow_mul]
    calc m_out * Nat.choose ℓ r ^ 2 ≤ m_out * (4 ^ C) ^ r := Nat.mul_le_mul_left _ hsq
      _ < 2 ^ r * (4 ^ C) ^ r :=
          Nat.mul_lt_mul_of_pos_right hm_lt (Nat.pow_pos (Nat.pow_pos (by omega : 0 < 4)))
      _ = K ^ r := by rw [← mul_pow]
  have hchoose_d : K ^ r ≤ Nat.choose d r := choose_ge_pow_of_mul_le (le_refl d)
  have hlt_r : m_out * Nat.choose ℓ r ^ 2 < Nat.choose d r := lt_of_lt_of_le hpow_le hchoose_d
  have hℓd : ℓ ≤ d := by
    have h4 : C ≤ 4 ^ C := le_of_lt (Nat.lt_pow_self (a := 4) (n := C) (by omega))
    have hCK : C ≤ K + 1 := by dsimp only [K]; omega
    exact le_trans hC_le (Nat.mul_le_mul_right r hCK)
  have hident : Nat.choose d ℓ * Nat.choose ℓ r = Nat.choose d r * Nat.choose (d - r) (ℓ - r) :=
    Nat.choose_mul (n := d) (k := ℓ) (s := r) ha_le
  have hpos_sub : 0 < Nat.choose (d - r) (ℓ - r) := Nat.choose_pos (by omega)
  have hpos_r : 0 < Nat.choose ℓ r := Nat.choose_pos ha_le
  have hmul : m_out * (Nat.choose ℓ r * Nat.choose (d - r) (ℓ - r)) * Nat.choose ℓ r <
      Nat.choose d ℓ * Nat.choose ℓ r := by
    calc m_out * (Nat.choose ℓ r * Nat.choose (d - r) (ℓ - r)) * Nat.choose ℓ r
        = m_out * Nat.choose ℓ r ^ 2 * Nat.choose (d - r) (ℓ - r) := by ring
      _ < Nat.choose d r * Nat.choose (d - r) (ℓ - r) := Nat.mul_lt_mul_of_pos_right hlt_r hpos_sub
      _ = Nat.choose d ℓ * Nat.choose ℓ r := hident.symm
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **STV01 Linear-Seed Optimal PRG Theorem (`stv01_exp_circuit_lb_implies_prg`):**
Combining `exists_linear_seed_nwDesign` with `stv01_worst_case_lb_implies_prg`, any function
`f : (Fin (m * r) → Bool) → Bool` meeting the worst-case circuit lower bound yields a PRG
`G : (Fin d_seed → Bool) → (Fin m_out → Bool)` with seed length `d_seed ≤ (2 * 4^C + 1) * (m * b + b_p)`
fooling all size-`s` `B2Circuit`s to within error `< 1 / invEps`! -/
theorem stv01_exp_circuit_lb_implies_prg {p m r b b_p t_gl m_out a C s invEps : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 1 ≤ b) (hbp : p ≤ 2 ^ b_p) (hp_r : 2 ^ r ≤ p)
    (hm_out : 1 ≤ m_out) (hinvEps : 1 ≤ invEps) (ht_gl : 2 ≤ t_gl)
    (ha_le : a + 1 ≤ m * b + b_p) (hC_le : m * b + b_p ≤ C * (a + 1)) (hm_lt : m_out < 2 ^ (a + 1))
    (hwrap : 4 * m * p * (invEps * m_out) ≤ 2 ^ b)
    (hgl_t : 2 * b_p * (2 * (2 * (invEps * m_out))) ^ 2 ≤ 4 * (2 ^ t_gl - 1))
    (hd_lt : m * (2 ^ r - 1) + 1 < p) (hk : 2 * (m * r + 1) < p)
    (hD_thr : 2 * (4 * (2 * (invEps * m_out)) * 2 ^ t_gl) *
      (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) + 1) ≤ p)
    (hLp : Nat.sqrt (2 * (m * (2 ^ r - 1)) * p) / (m * (2 ^ r - 1)) < p)
    (hfield : 8 * (m * (2 ^ r - 1) + 1) *
      (4 * (4 * (2 * (invEps * m_out)) * 2 ^ t_gl) * (p - 1) +
        p * Nat.sqrt (2 * (m * (2 ^ r - 1)) * p)) ≤ p * (p - 1))
    {f : (Fin (m * r) → Bool) → Bool}
    (hHard : IsWorstCaseHardB2 (m * r)
      (stv01ReconstructionBound m r p (m * (2 ^ r - 1)) (Nat.sqrt (2 * (m * (2 ^ r - 1)) * p))
        (2 * (m * r + 1)) b b_p t_gl (s + 3 * m_out * 2 ^ a)) f) :
    let d_seed := (2 * 4 ^ C + 1) * (a + 1)
    d_seed ≤ (2 * 4 ^ C + 1) * (m * b + b_p) ∧
    ∃ G : (Fin d_seed → Bool) → (Fin m_out → Bool), FoolsB2Circuits d_seed m_out G s invEps := by
  obtain ⟨hd_le, S_des, hDes⟩ := exists_linear_seed_nwDesign ha_le hC_le hm_lt
  exact ⟨hd_le, nwGen S_des (stv01Enc p m r b b_p f),
    stv01_worst_case_lb_implies_prg hm hr hb hbp hp_r hm_out hinvEps ht_gl hDes
      hwrap hgl_t hd_lt hk hD_thr hLp hfield hHard⟩

end MainSTV01Theorems

end PNP.STV01HardnessAmpAndPRGTheorem
