/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedDepthFregeAndInterpolation
import PNP.DisjunctiveCuttingPlanesCore
import PNP.TC0FregeSimulations

/-!
# Fixed-Divisor Cutting Planes (`CP_q`), Unary `CP*`, Threshold Extension `CPLE⁺`, & `PTK`

This module lays the constructive, `Classical.choice`-free foundation (`[propext, Quot.sound]`) for
the Buss & Clote (1996) theory of Cutting Planes subsystems:

1. **Exact Ceiling-Division Algebra, Bit-Length, & Unary-Weight Bounds (`Section 1`):**
   - Establishes the universal order characterization `ceilDiv_le_iff`
     (`ceilDiv b d ≤ k ↔ b ≤ d * k`), monotonicity, exact divisibility cancellation, and the
     composition identity `ceilDiv (ceilDiv b d₁) d₂ = ceilDiv b (d₁ * d₂)` (`ceilDiv_iter`),
     together with inequality-level iterated division (`cplineq_div_iter`).
   - Proves transparent bounds on binary bit-length (`lineqBitSize`) and unary weight
     (`cplineqUnaryWeight`), and proves exact polynomial equivalence between the two repository
     unary-weight Cutting Planes packagings (`unaryCPWeightSystem` and `unaryCuttingPlanesSystem`)
     as well as `bitCuttingPlanesSystem ≤_p unaryCPWeightSystem`.

2. **Fixed-Divisor Cutting Planes Subsystems `CP_q` (`Section 2`):**
   - Defines `CPFixedDivStep q n` and `CPFixedDivProof q cnf` where the Chvátal–Gomory rounding rule
     `.divFixed i` is restricted exclusively to dividing by the fixed integer modulus `q ≥ 2`
     (in particular binary-division Cutting Planes `CP_2`).
   - Proves choice-free semantic soundness (`cpFixedDiv_sound`), packages line-count, binary
     bit-size, and unary-weight proof systems (`cpFixedDivLineSystem`, `cpFixedDivBitSystem`,
     `cpFixedDivUnarySystem`, and `cp2LineSystem`/`cp2BitSystem`/`cp2UnarySystem`), and proves
     the direct simulation `CP_q ≤_p CP` across all three metrics.

3. **Exact Power-of-`q` Division Derived Rule & Box-Adjustment Gadgets (`Section 3`):**
   - Constructs `divPowSteps q idx k`, proving that dividing by `q ^ k` takes **exact `k` steps**
     of `CP_q` (`cpFixedDiv_div_pow`), with explicit bit-size and unary-weight bounds.
   - Constructs choice-free `CP_q` gadgets deriving `0 ≥ -1`, arbitrary RHS weakening, and
     per-variable Boolean-box coefficient adjustment (`boxAdjustAllSteps`), preparing the core
     primitive for Buss–Clote fixed-divisor equivalence.

4. **Cutting Planes with Limited Threshold Extension (`CPLE⁺`) & Threshold Logic (`PTK`) (`Section 4`):**
   - Formalizes `CPThresholdExtDef` and `CPLEPlusProof`, extending Cutting Planes with fresh Boolean
     variables defined by linear threshold indicators `y ↔ (∑ a_i x_i ≥ b)` (subsuming Tseitin
     Boolean gates `¬`, `∧`, `∨`, `→` at slack `M = 2`), proves choice-free soundness
     (`cplePlus_sound`), and proves `CP ≤_p CPLE⁺` and `CP_q ≤_p CPLE⁺`.
   - Packages unbounded-depth Propositional Threshold Logic (`PTKRefutation`, `ptkSystem`), proves
     choice-free soundness (`ptk_sound`), and embeds `TC⁰`-Frege (`tc0PKFregeSystem d ≤_p ptkSystem`).

## References

- Samuel R. Buss and Peter Clote, *Cutting planes, connectivity, and threshold logic*,
  Archive for Mathematical Logic **35**(1):33–62, 1996 (`doi:10.1007/bf01845704`).
- William Cook, Collette R. Coullard, and György Turán, *On the complexity of cutting-plane proofs*,
  Discrete Applied Mathematics **18**(1):25–38, 1987.
- Pavel Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone computations*,
  Journal of Symbolic Logic **62**(3):981–998, 1997.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CuttingPlanesFixedDivisorCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.StabbingPlanes
open PNP.DisjunctiveCuttingPlanes
open PNP.TC0Frege
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Exact `ceilDiv` Algebra, Bit-Length, & Unary-Weight Bounds -/

/-- Exact Galois characterization of `ceilDiv`: for `d > 0`, `ceilDiv b d ≤ k ↔ b ≤ d * k`. -/
theorem ceilDiv_le_iff {b k : Int} {d : Nat} (hd : 0 < d) :
    ceilDiv b d ≤ k ↔ b ≤ (d : Int) * k := by
  constructor
  · intro h
    dsimp only [ceilDiv] at h
    have hd0 : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
    have hdiv := Int.mul_ediv_add_emod (-b) (d : Int)
    have hmod_nn : 0 ≤ (-b) % (d : Int) := Int.emod_nonneg (-b) (Int.ne_of_gt hd0)
    have hstep : -k ≤ (-b) / (d : Int) := by omega
    have hmul : (d : Int) * (-k) ≤ (d : Int) * ((-b) / (d : Int)) :=
      Int.mul_le_mul_of_nonneg_left hstep (Int.le_of_lt hd0)
    have hneg : (d : Int) * (-k) = -((d : Int) * k) := Int.mul_neg (d : Int) k
    rw [hneg] at hmul
    omega
  · exact ceilDiv_le_of_le_mul hd

/-- Strict lower-bound characterization of `ceilDiv`: `k ≤ ceilDiv b d ↔ d * (k - 1) < b`. -/
theorem le_ceilDiv_iff {b k : Int} {d : Nat} (hd : 0 < d) :
    k ≤ ceilDiv b d ↔ (d : Int) * (k - 1) < b := by
  have hiff := ceilDiv_le_iff (b := b) (k := k - 1) hd
  constructor
  · intro h
    by_contra hnot
    have hle : b ≤ (d : Int) * (k - 1) := Int.not_lt.mp hnot
    have hc := hiff.mpr hle
    omega
  · intro h
    by_contra hnot
    have hle : ceilDiv b d ≤ k - 1 := by omega
    have hb := hiff.mp hle
    omega

/-- Exact uniqueness characterization of `ceilDiv b d`: `k = ceilDiv b d` iff
`d * (k - 1) < b ≤ d * k`. -/
theorem eq_ceilDiv_iff {b k : Int} {d : Nat} (hd : 0 < d) :
    k = ceilDiv b d ↔ (d : Int) * (k - 1) < b ∧ b ≤ (d : Int) * k := by
  constructor
  · rintro rfl
    exact ⟨(le_ceilDiv_iff hd).mp (Int.le_refl _), (ceilDiv_le_iff hd).mp (Int.le_refl _)⟩
  · rintro ⟨h1, h2⟩
    have ha := (le_ceilDiv_iff hd).mpr h1
    have hb := (ceilDiv_le_iff hd).mpr h2
    omega

/-- Monotonicity of `ceilDiv` in the numerator `b`. -/
theorem ceilDiv_mono {b₁ b₂ : Int} {d : Nat} (hd : 0 < d) (h : b₁ ≤ b₂) :
    ceilDiv b₁ d ≤ ceilDiv b₂ d :=
  (ceilDiv_le_iff hd).mpr (Int.le_trans h ((ceilDiv_le_iff hd).mp (Int.le_refl _)))

/-- Exact cancellation `ceilDiv (d * k) d = k` for `d > 0`. -/
theorem ceilDiv_mul_left (k : Int) {d : Nat} (hd : 0 < d) :
    ceilDiv ((d : Int) * k) d = k := by
  symm
  rw [eq_ceilDiv_iff hd]
  have hd0 : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hexp : (d : Int) * (k - 1) = (d : Int) * k - (d : Int) := by
    rw [Int.mul_sub, Int.mul_one]
  exact ⟨by omega, Int.le_refl _⟩

/-- Division by `1` leaves any integer unchanged: `ceilDiv b 1 = b`. -/
@[simp] theorem ceilDiv_one (b : Int) : ceilDiv b 1 = b := by
  simpa only [Nat.cast_one, Int.one_mul] using ceilDiv_mul_left b Nat.one_pos

/-- Adding an exact multiple of `d` commutes with `ceilDiv`:
`ceilDiv (d * q + r) d = q + ceilDiv r d`. -/
theorem ceilDiv_mul_add_left (q r : Int) {d : Nat} (hd : 0 < d) :
    ceilDiv ((d : Int) * q + r) d = q + ceilDiv r d := by
  symm
  rw [eq_ceilDiv_iff hd]
  have ⟨h1, h2⟩ := (eq_ceilDiv_iff (b := r) (k := ceilDiv r d) hd).mp rfl
  have hexp1 : (d : Int) * (q + ceilDiv r d - 1) =
      (d : Int) * q + (d : Int) * (ceilDiv r d - 1) := by
    have : q + ceilDiv r d - 1 = q + (ceilDiv r d - 1) := by omega
    rw [this, Int.mul_add]
  have hexp2 : (d : Int) * (q + ceilDiv r d) = (d : Int) * q + (d : Int) * ceilDiv r d :=
    Int.mul_add _ _ _
  omega

/-- **Iterated Ceiling-Division Identity (`ceilDiv_iter`):**
For all positive `d₁, d₂ > 0`, `ceilDiv (ceilDiv b d₁) d₂ = ceilDiv b (d₁ * d₂)`. -/
theorem ceilDiv_iter (b : Int) {d₁ d₂ : Nat} (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    ceilDiv (ceilDiv b d₁) d₂ = ceilDiv b (d₁ * d₂) := by
  have h12 : 0 < d₁ * d₂ := Nat.mul_pos h₁ h₂
  have hle1 : ceilDiv (ceilDiv b d₁) d₂ ≤ ceilDiv b (d₁ * d₂) := by
    rw [ceilDiv_le_iff h₂, ceilDiv_le_iff h₁, ← Int.mul_assoc]
    have hcast : ((d₁ * d₂ : Nat) : Int) = (d₁ : Int) * (d₂ : Int) := Int.natCast_mul d₁ d₂
    rw [← hcast]
    exact (ceilDiv_le_iff h12).mp (Int.le_refl _)
  have hle2 : ceilDiv b (d₁ * d₂) ≤ ceilDiv (ceilDiv b d₁) d₂ := by
    rw [ceilDiv_le_iff h12]
    have hcast : ((d₁ * d₂ : Nat) : Int) = (d₁ : Int) * (d₂ : Int) := Int.natCast_mul d₁ d₂
    rw [hcast, Int.mul_assoc]
    exact (ceilDiv_le_iff h₁).mp ((ceilDiv_le_iff h₂).mp (Int.le_refl _))
  omega

/-- Iterated ceiling division by `q` and `q ^ k` equals ceiling division by `q ^ (k + 1)`. -/
theorem ceilDiv_pow_succ (b : Int) {q : Nat} (hq : 0 < q) (k : Nat) :
    ceilDiv (ceilDiv b q) (q ^ k) = ceilDiv b (q ^ (k + 1)) := by
  rw [ceilDiv_iter b hq (Nat.pow_pos hq), Nat.pow_succ']

/-- Iterated ceiling division by `q ^ k` then `q` equals ceiling division by `q ^ (k + 1)`. -/
theorem ceilDiv_pow_succ_right (b : Int) {q : Nat} (hq : 0 < q) (k : Nat) :
    ceilDiv (ceilDiv b (q ^ k)) q = ceilDiv b (q ^ (k + 1)) := by
  rw [ceilDiv_iter b (Nat.pow_pos hq) hq, Nat.pow_succ]

/-- Absolute value bound for `ceilDiv`: `(ceilDiv b d).natAbs ≤ b.natAbs` for `d ≥ 1`. -/
theorem ceilDiv_natAbs_le (b : Int) {d : Nat} (hd : 0 < d) :
    (ceilDiv b d).natAbs ≤ b.natAbs := by
  have hd1 : (1 : Int) ≤ (d : Int) := Int.ofNat_le.mpr hd
  have hupper : ceilDiv b d ≤ (b.natAbs : Int) := by
    rw [ceilDiv_le_iff hd]
    have hb : b ≤ (b.natAbs : Int) := Int.le_natAbs
    have hm : (b.natAbs : Int) ≤ (d : Int) * (b.natAbs : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hd1 (Int.natCast_nonneg b.natAbs)
      simpa only [Int.one_mul] using this
    exact Int.le_trans hb hm
  have hlower : -(b.natAbs : Int) ≤ ceilDiv b d := by
    have hneg_le : -((d : Int) * (b.natAbs : Int)) ≤ b := by
      have hb : -(b.natAbs : Int) ≤ b := by omega
      have hm : (b.natAbs : Int) ≤ (d : Int) * (b.natAbs : Int) := by
        have := Int.mul_le_mul_of_nonneg_right hd1 (Int.natCast_nonneg b.natAbs)
        simpa only [Int.one_mul] using this
      omega
    have heq : -((d : Int) * (b.natAbs : Int)) = (d : Int) * (-(b.natAbs : Int)) :=
      (Int.mul_neg _ _).symm
    rw [heq] at hneg_le
    have := ceilDiv_mono hd hneg_le
    rwa [ceilDiv_mul_left (-(b.natAbs : Int)) hd] at this
  omega

/-- Exact integer division commutes with iterated division when `d₁ * d₂` divides `c`. -/
theorem int_ediv_iter_of_dvd {c : Int} {d₁ d₂ : Nat} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hdiv : c % ((d₁ * d₂ : Nat) : Int) = 0) :
    (c / (d₁ : Int)) / (d₂ : Int) = c / ((d₁ * d₂ : Nat) : Int) := by
  have hcast : ((d₁ * d₂ : Nat) : Int) = (d₁ : Int) * (d₂ : Int) := Int.natCast_mul d₁ d₂
  have h1ne : (d₁ : Int) ≠ 0 := by omega
  have h2ne : (d₂ : Int) ≠ 0 := by omega
  have hed := Int.mul_ediv_add_emod c ((d₁ * d₂ : Nat) : Int)
  rw [hdiv, Int.add_zero] at hed
  set q := c / ((d₁ * d₂ : Nat) : Int)
  have hc : c = (d₁ : Int) * ((d₂ : Int) * q) := by
    rw [← Int.mul_assoc, ← hcast]; exact hed.symm
  rw [hc, Int.mul_ediv_cancel_left _ h1ne, Int.mul_ediv_cancel_left _ h2ne]

/-- Exact divisibility of `c` by `d₁ * d₂` implies divisibility by `d₁` and divisibility of
`c / d₁` by `d₂`. -/
theorem int_emod_split_of_mul {c : Int} {d₁ d₂ : Nat} (h₁ : 0 < d₁)
    (hdiv : c % ((d₁ * d₂ : Nat) : Int) = 0) :
    c % (d₁ : Int) = 0 ∧ (c / (d₁ : Int)) % (d₂ : Int) = 0 := by
  have hcast : ((d₁ * d₂ : Nat) : Int) = (d₁ : Int) * (d₂ : Int) := Int.natCast_mul d₁ d₂
  have h1ne : (d₁ : Int) ≠ 0 := by omega
  have hed := Int.mul_ediv_add_emod c ((d₁ * d₂ : Nat) : Int)
  rw [hdiv, Int.add_zero] at hed
  set q := c / ((d₁ * d₂ : Nat) : Int)
  have hc : c = (d₁ : Int) * ((d₂ : Int) * q) := by
    rw [← Int.mul_assoc, ← hcast]; exact hed.symm
  refine ⟨?_, ?_⟩
  · rw [hc, Int.mul_emod_right]
  · rw [hc, Int.mul_ediv_cancel_left _ h1ne, Int.mul_emod_right]

/-- Dividing a `CPLineq` by `1` is the identity. -/
theorem cplineq_div_one {n : Nat} (l : CPLineq n) : l.div 1 = l := by
  apply cplineq_ext
  · intro v; dsimp only [CPLineq.div]; exact Int.ediv_one _
  · dsimp only [CPLineq.div]; exact ceilDiv_one _

/-- Iterated `CPLineq.div` equals single `CPLineq.div (d₁ * d₂)` when `d₁ * d₂` divides all
coefficients. -/
theorem cplineq_div_iter {n : Nat} (l : CPLineq n) {d₁ d₂ : Nat} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hdiv : ∀ v : Fin n, l.coeffs v % ((d₁ * d₂ : Nat) : Int) = 0) :
    (l.div d₁).div d₂ = l.div (d₁ * d₂) := by
  apply cplineq_ext
  · intro v
    dsimp only [CPLineq.div]
    exact int_ediv_iter_of_dvd h₁ h₂ (hdiv v)
  · dsimp only [CPLineq.div]
    exact ceilDiv_iter l.rhs h₁ h₂

/-! ### Bit-Length and Unary-Weight Arithmetic Lemmas -/

/-- Every `natBitLen k` is at least `1`. -/
theorem natBitLen_pos (k : Nat) : 1 ≤ natBitLen k := by
  dsimp only [natBitLen]; split_ifs <;> omega

/-- `natBitLen` is monotone on `Nat`. -/
theorem natBitLen_mono {a b : Nat} (h : a ≤ b) : natBitLen a ≤ natBitLen b := by
  dsimp only [natBitLen]
  split_ifs with ha hb hb
  · exact Nat.le_refl 1
  · omega
  · omega
  · exact Nat.succ_le_succ (Nat.log_mono_right h)

/-- `natBitLen k ≤ k + 1` for every `k : Nat`. -/
theorem natBitLen_le_succ (k : Nat) : natBitLen k ≤ k + 1 := by
  dsimp only [natBitLen]
  split_ifs with hk
  · omega
  · have hlt := Nat.log_lt_self 2 (show k ≠ 0 from hk)
    omega

/-- `natBitLen (a + b) ≤ natBitLen a + natBitLen b`. -/
theorem natBitLen_add_le (a b : Nat) : natBitLen (a + b) ≤ natBitLen a + natBitLen b := by
  have hm : a + b ≤ 2 * max a b := by omega
  rcases Nat.eq_zero_or_pos (max a b) with h0 | hpos
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; decide
  · have hle : natBitLen (a + b) ≤ natBitLen (2 * max a b) := natBitLen_mono hm
    have h2 : natBitLen (2 * max a b) = natBitLen (max a b) + 1 := by
      dsimp only [natBitLen]
      have hne1 : 2 * max a b ≠ 0 := by omega
      have hne2 : max a b ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      rw [Nat.mul_comm 2 (max a b), Nat.log_mul_base (by decide : 1 < 2) hne2]
    have hmax : natBitLen (max a b) ≤ max (natBitLen a) (natBitLen b) := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; exact le_max_right _ _
      · rw [max_eq_left hba]; exact le_max_left _ _
    have hpa := natBitLen_pos a
    have hpb := natBitLen_pos b
    omega

/-- `natBitLen (a * b) ≤ natBitLen a + natBitLen b`. -/
theorem natBitLen_mul_le (a b : Nat) : natBitLen (a * b) ≤ natBitLen a + natBitLen b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have := natBitLen_pos b; simp only [Nat.zero_mul]; dsimp only [natBitLen]; simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have := natBitLen_pos a; simp only [Nat.mul_zero]; dsimp only [natBitLen]; simp
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have hmul : a * b < 2 ^ ((Nat.log 2 a + 1) + (Nat.log 2 b + 1)) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul'' h1 h2
  have hlog : Nat.log 2 (a * b) < (Nat.log 2 a + 1) + (Nat.log 2 b + 1) :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.ne_of_gt (Nat.mul_pos ha hb))).mpr hmul
  dsimp only [natBitLen]
  have hab : a * b ≠ 0 := Nat.ne_of_gt (Nat.mul_pos ha hb)
  have ha0 : a ≠ 0 := Nat.ne_of_gt ha
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  simp only [hab, ha0, hb0, ↓reduceIte]
  omega

/-- `natBitLen (q ^ k) ≤ k * natBitLen q + 1`. -/
theorem natBitLen_pow_le (q k : Nat) : natBitLen (q ^ k) ≤ k * natBitLen q + 1 := by
  induction k with
  | zero => simp [natBitLen]
  | succ k ih =>
      rw [Nat.pow_succ]
      have h := natBitLen_mul_le (q ^ k) q
      rw [Nat.succ_mul]
      omega

/-- `Nat.log2 k ≤ Nat.log 2 k` (exact equality on `Nat`). -/
theorem log2_le_natBitLen (k : Nat) : Nat.log2 (k + 1) + 1 ≤ natBitLen k + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · have hlt : k + 1 < 2 ^ (Nat.log 2 k + 2) := by
      have h1 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
      have h2 : 2 ^ (Nat.log 2 k + 1) ≥ 2 := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ Nat.log 2 k + 1 by omega)
        simpa using this
      rw [Nat.pow_succ]; omega
    have hlog : Nat.log2 (k + 1) < Nat.log 2 k + 2 := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt
    dsimp only [natBitLen]
    have hne : k ≠ 0 := Nat.ne_of_gt hk
    simp only [hne, ↓reduceIte]; omega

private theorem foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (a b : Nat),
      xs.foldl (fun acc x => acc + f x) (a + b) = a + xs.foldl (fun acc x => acc + f x) b
  | [], _, _ => rfl
  | x :: xs, a, b => by
      simp only [List.foldl_cons, Nat.add_assoc]
      exact foldl_add_shift f xs a (b + f x)

private theorem foldl_add_mono {α : Type} {f g : α → Nat} (hfg : ∀ x, f x ≤ g x) :
    ∀ (xs : List α) {i₁ i₂ : Nat}, i₁ ≤ i₂ →
      xs.foldl (fun acc x => acc + f x) i₁ ≤ xs.foldl (fun acc x => acc + g x) i₂
  | [], _, _, hi => hi
  | x :: xs, _, _, hi =>
      foldl_add_mono hfg xs (Nat.add_le_add hi (hfg x))

private theorem foldl_add_add {α : Type} (f g : α → Nat) :
    ∀ (xs : List α) (i₁ i₂ : Nat),
      xs.foldl (fun acc x => acc + (f x + g x)) (i₁ + i₂) =
        xs.foldl (fun acc x => acc + f x) i₁ + xs.foldl (fun acc x => acc + g x) i₂
  | [], _, _ => rfl
  | x :: xs, i₁, i₂ => by
      simp only [List.foldl_cons]
      have heq : i₁ + i₂ + (f x + g x) = (i₁ + f x) + (i₂ + g x) := by omega
      rw [heq]
      exact foldl_add_add f g xs (i₁ + f x) (i₂ + g x)

private theorem foldl_add_const {α : Type} (c : Nat) :
    ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc _ => acc + c) init = init + xs.length * c
  | [], init => by simp
  | _ :: xs, init => by
      simp only [List.foldl_cons, List.length_cons, foldl_add_const c xs]
      rw [Nat.succ_mul]; omega

/-- `lineqBitSize l` is always at least `n + 1`. -/
theorem lineqBitSize_ge_succ {n : Nat} (l : CPLineq n) : n + 1 ≤ lineqBitSize l := by
  dsimp only [lineqBitSize]
  have h1 := foldl_add_mono (f := fun _ : Fin n => 1)
    (g := fun v : Fin n => natBitLen (l.coeffs v).natAbs)
    (fun v => natBitLen_pos _) (List.finRange n) (natBitLen_pos l.rhs.natAbs)
  rw [foldl_add_const, List.length_finRange, Nat.mul_one] at h1
  omega

/-- `lineqBitSize l ≤ cplineqUnaryWeight l + n` for every `CPLineq n`. -/
theorem lineqBitSize_le_unaryWeight {n : Nat} (l : CPLineq n) :
    lineqBitSize l ≤ cplineqUnaryWeight l + n := by
  dsimp only [lineqBitSize, cplineqUnaryWeight]
  have h1 : (List.finRange n).foldl (fun acc v => acc + natBitLen (l.coeffs v).natAbs)
      (natBitLen l.rhs.natAbs) ≤
      (List.finRange n).foldl (fun acc v => acc + ((l.coeffs v).natAbs + 1))
        (l.rhs.natAbs + 1) :=
    foldl_add_mono (fun v => natBitLen_le_succ _) (List.finRange n) (natBitLen_le_succ _)
  have h2 : (List.finRange n).foldl (fun acc v => acc + ((l.coeffs v).natAbs + 1))
      ((l.rhs.natAbs + 1) + 0) =
      (List.finRange n).foldl (fun acc v => acc + (l.coeffs v).natAbs) (l.rhs.natAbs + 1) +
      (List.finRange n).foldl (fun acc _ => acc + 1) 0 :=
    foldl_add_add (fun v => (l.coeffs v).natAbs) (fun _ => 1) (List.finRange n)
      (l.rhs.natAbs + 1) 0
  rw [Nat.add_zero, foldl_add_const, List.length_finRange, Nat.zero_add, Nat.mul_one] at h2
  omega

/-- `lineqBitSize (l₁.add l₂) ≤ lineqBitSize l₁ + lineqBitSize l₂`. -/
theorem lineqBitSize_add_le {n : Nat} (l₁ l₂ : CPLineq n) :
    lineqBitSize (l₁.add l₂) ≤ lineqBitSize l₁ + lineqBitSize l₂ := by
  dsimp only [lineqBitSize, CPLineq.add]
  have hr : natBitLen (l₁.rhs + l₂.rhs).natAbs ≤
      natBitLen l₁.rhs.natAbs + natBitLen l₂.rhs.natAbs :=
    Nat.le_trans (natBitLen_mono (Int.natAbs_add_le _ _)) (natBitLen_add_le _ _)
  have hstep := foldl_add_mono
    (f := fun v : Fin n => natBitLen (l₁.coeffs v + l₂.coeffs v).natAbs)
    (g := fun v : Fin n => natBitLen (l₁.coeffs v).natAbs + natBitLen (l₂.coeffs v).natAbs)
    (fun v => Nat.le_trans (natBitLen_mono (Int.natAbs_add_le _ _)) (natBitLen_add_le _ _))
    (List.finRange n) hr
  rw [foldl_add_add] at hstep
  exact hstep

/-- `lineqBitSize (l.scale k) ≤ lineqBitSize l + (n + 1) * natBitLen k`. -/
theorem lineqBitSize_scale_le {n : Nat} (k : Nat) (l : CPLineq n) :
    lineqBitSize (l.scale k) ≤ lineqBitSize l + (n + 1) * natBitLen k := by
  dsimp only [lineqBitSize, CPLineq.scale]
  have hmul : ∀ c : Int, natBitLen ((k : Int) * c).natAbs ≤ natBitLen c.natAbs + natBitLen k := by
    intro c
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    exact natBitLen_mul_le c.natAbs k
  have hstep := foldl_add_mono
    (f := fun v : Fin n => natBitLen ((k : Int) * l.coeffs v).natAbs)
    (g := fun v : Fin n => natBitLen (l.coeffs v).natAbs + natBitLen k)
    (fun v => hmul (l.coeffs v))
    (List.finRange n) (hmul l.rhs)
  rw [foldl_add_add, foldl_add_const, List.length_finRange] at hstep
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `lineqBitSize (l.div d) ≤ lineqBitSize l` for every `d ≥ 1`. -/
theorem lineqBitSize_div_le {n : Nat} {d : Nat} (hd : 0 < d) (l : CPLineq n) :
    lineqBitSize (l.div d) ≤ lineqBitSize l := by
  dsimp only [lineqBitSize, CPLineq.div]
  have hcoeff : ∀ c : Int, (c / (d : Int)).natAbs ≤ c.natAbs := by
    intro c
    have hd1 : (1 : Int) ≤ (d : Int) := Int.ofNat_le.mpr hd
    have hdiv := Int.mul_ediv_add_emod c (d : Int)
    have hmod_nn : 0 ≤ c % (d : Int) := Int.emod_nonneg c (by omega)
    have hmod_lt : c % (d : Int) < (d : Int) := Int.emod_lt_of_pos c (by omega)
    have hpos : c / (d : Int) ≤ (c.natAbs : Int) := by
      have hc : c ≤ (c.natAbs : Int) := Int.le_natAbs
      have hm : (c.natAbs : Int) ≤ (d : Int) * (c.natAbs : Int) := by
        have := Int.mul_le_mul_of_nonneg_right hd1 (Int.natCast_nonneg c.natAbs)
        simpa only [Int.one_mul] using this
      by_contra hlt
      have hge : (c.natAbs : Int) + 1 ≤ c / (d : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hge (show (0 : Int) ≤ d by omega)
      rw [Int.mul_add, Int.mul_one] at hmul
      omega
    have hneg : -(c.natAbs : Int) ≤ c / (d : Int) := by
      have hc : -(c.natAbs : Int) ≤ c := by omega
      have hm : (c.natAbs : Int) ≤ (d : Int) * (c.natAbs : Int) := by
        have := Int.mul_le_mul_of_nonneg_right hd1 (Int.natCast_nonneg c.natAbs)
        simpa only [Int.one_mul] using this
      by_contra hlt
      have hle : c / (d : Int) ≤ -(c.natAbs : Int) - 1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hle (show (0 : Int) ≤ d by omega)
      have hexp : (d : Int) * (-(c.natAbs : Int) - 1) = -((d : Int) * (c.natAbs : Int)) - (d : Int) := by
        rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
      rw [hexp] at hmul
      omega
    omega
  exact foldl_add_mono
    (fun v => natBitLen_mono (hcoeff (l.coeffs v)))
    (List.finRange n) (natBitLen_mono (ceilDiv_natAbs_le l.rhs hd))

/-- `cplineqUnaryWeight (l₁.add l₂) ≤ cplineqUnaryWeight l₁ + cplineqUnaryWeight l₂`. -/
theorem cplineqUnaryWeight_add_le {n : Nat} (l₁ l₂ : CPLineq n) :
    cplineqUnaryWeight (l₁.add l₂) ≤ cplineqUnaryWeight l₁ + cplineqUnaryWeight l₂ := by
  dsimp only [cplineqUnaryWeight, CPLineq.add]
  have hr : (l₁.rhs + l₂.rhs).natAbs + 1 ≤ (l₁.rhs.natAbs + 1) + (l₂.rhs.natAbs + 1) := by
    have := Int.natAbs_add_le l₁.rhs l₂.rhs; omega
  have hstep := foldl_add_mono
    (f := fun v : Fin n => (l₁.coeffs v + l₂.coeffs v).natAbs)
    (g := fun v : Fin n => (l₁.coeffs v).natAbs + (l₂.coeffs v).natAbs)
    (fun v => Int.natAbs_add_le _ _)
    (List.finRange n) hr
  rw [foldl_add_add] at hstep
  exact hstep

/-- `cplineqUnaryWeight (l.scale k) ≤ (k + 1) * cplineqUnaryWeight l`. -/
theorem cplineqUnaryWeight_scale_le {n : Nat} (k : Nat) (l : CPLineq n) :
    cplineqUnaryWeight (l.scale k) ≤ (k + 1) * cplineqUnaryWeight l := by
  dsimp only [cplineqUnaryWeight, CPLineq.scale]
  suffices h : ∀ (vs : List (Fin n)) (init : Nat),
      vs.foldl (fun acc v => acc + ((k : Int) * l.coeffs v).natAbs) (k * init + 1) ≤
        (k + 1) * vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) (init + 1) by
    have hr : ((k : Int) * l.rhs).natAbs + 1 = k * l.rhs.natAbs + 1 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [hr]
    exact h (List.finRange n) l.rhs.natAbs
  intro vs init
  induction vs generalizing init with
  | nil => simp [Nat.mul_add, Nat.add_mul]; omega
  | cons v vs ih =>
      simp only [List.foldl_cons]
      have hv : ((k : Int) * l.coeffs v).natAbs = k * (l.coeffs v).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [hv]
      have h1 : k * init + 1 + k * (l.coeffs v).natAbs = k * (init + (l.coeffs v).natAbs) + 1 := by
        rw [Nat.mul_add]; omega
      have h2 : init + 1 + (l.coeffs v).natAbs = (init + (l.coeffs v).natAbs) + 1 := by omega
      rw [h1, h2]
      exact ih (init + (l.coeffs v).natAbs)

/-- `cplineqUnaryWeight (l.div d) ≤ cplineqUnaryWeight l` for every `d ≥ 1`. -/
theorem cplineqUnaryWeight_div_le {n : Nat} {d : Nat} (hd : 0 < d) (l : CPLineq n) :
    cplineqUnaryWeight (l.div d) ≤ cplineqUnaryWeight l := by
  dsimp only [cplineqUnaryWeight, CPLineq.div]
  have hcoeff : ∀ c : Int, (c / (d : Int)).natAbs ≤ c.natAbs := by
    intro c
    have hd1 : (1 : Int) ≤ (d : Int) := Int.ofNat_le.mpr hd
    have hdiv := Int.mul_ediv_add_emod c (d : Int)
    have hmod_nn : 0 ≤ c % (d : Int) := Int.emod_nonneg c (by omega)
    have hmod_lt : c % (d : Int) < (d : Int) := Int.emod_lt_of_pos c (by omega)
    have hpos : c / (d : Int) ≤ (c.natAbs : Int) := by
      have hc : c ≤ (c.natAbs : Int) := Int.le_natAbs
      have hm : (c.natAbs : Int) ≤ (d : Int) * (c.natAbs : Int) := by
        have := Int.mul_le_mul_of_nonneg_right hd1 (Int.natCast_nonneg c.natAbs)
        simpa only [Int.one_mul] using this
      by_contra hlt
      have hge : (c.natAbs : Int) + 1 ≤ c / (d : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hge (show (0 : Int) ≤ d by omega)
      rw [Int.mul_add, Int.mul_one] at hmul; omega
    have hneg : -(c.natAbs : Int) ≤ c / (d : Int) := by
      have hc : -(c.natAbs : Int) ≤ c := by omega
      have hm : (c.natAbs : Int) ≤ (d : Int) * (c.natAbs : Int) := by
        have := Int.mul_le_mul_of_nonneg_right hd1 (Int.natCast_nonneg c.natAbs)
        simpa only [Int.one_mul] using this
      by_contra hlt
      have hle : c / (d : Int) ≤ -(c.natAbs : Int) - 1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hle (show (0 : Int) ≤ d by omega)
      have hexp : (d : Int) * (-(c.natAbs : Int) - 1) = -((d : Int) * (c.natAbs : Int)) - (d : Int) := by
        rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
      rw [hexp] at hmul; omega
    omega
  exact foldl_add_mono (fun v => hcoeff (l.coeffs v)) (List.finRange n)
    (Nat.succ_le_succ (ceilDiv_natAbs_le l.rhs hd))

/-- Bit-size Cutting Planes polynomially simulates unary-weight Cutting Planes (`CP_bit ≤_p CP*`). -/
theorem bitCP_p_simulates_unaryCPWeight :
    PSimulates bitCuttingPlanesSystem unaryCPWeightSystem := by
  refine ⟨4, 2, fun {n cnf} π => ⟨π, ?_⟩⟩
  show cpProofBitSize π ≤ 4 * (cpProofUnaryWeightSize π + cnfSize cnf + n + 2) ^ 2
  have hstep : ∀ (prev : List (CPLineq n)) (s : CPStep n),
      cpStepBitSize prev s ≤ cpStepUnarySize prev s + 3 * n + 3 := by
    intro prev s
    cases s with
    | axiomNonneg v =>
        dsimp only [cpStepBitSize, cpStepUnarySize]
        have := lineqBitSize_le_unaryWeight (spBoxNonneg v); omega
    | axiomUpper v =>
        dsimp only [cpStepBitSize, cpStepUnarySize]
        have := lineqBitSize_le_unaryWeight (spBoxUpper v); omega
    | axiomClause c =>
        dsimp only [cpStepBitSize, cpStepUnarySize]
        have := lineqBitSize_le_unaryWeight (clauseToCPLineq c); omega
    | add i j =>
        dsimp only [cpStepBitSize, cpStepUnarySize]
        have h1 := lineqBitSize_le_unaryWeight (prev.getD i (.zero n))
        have h2 := lineqBitSize_le_unaryWeight (prev.getD j (.zero n))
        have h3 := lineqBitSize_le_unaryWeight ((prev.getD i (.zero n)).add (prev.getD j (.zero n)))
        omega
    | scale k i =>
        dsimp only [cpStepBitSize, cpStepUnarySize]
        have h1 := lineqBitSize_le_unaryWeight (prev.getD i (.zero n))
        have h2 := lineqBitSize_le_unaryWeight ((prev.getD i (.zero n)).scale k)
        have hlog : Nat.log2 (k + 1) ≤ k + 1 := by
          have := log2_le_natBitLen k
          have := natBitLen_le_succ k; omega
        omega
    | div d i =>
        dsimp only [cpStepBitSize, cpStepUnarySize]
        have h1 := lineqBitSize_le_unaryWeight (prev.getD i (.zero n))
        have h2 := lineqBitSize_le_unaryWeight ((prev.getD i (.zero n)).div d)
        have hlog : Nat.log2 (d + 1) ≤ d + 1 := by
          have := log2_le_natBitLen d
          have := natBitLen_le_succ d; omega
        omega
  have haux : ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      cpStepsBitSizeAux prev ss ≤ cpStepsUnarySizeAux prev ss + ss.length * (3 * n + 3) := by
    intro prev ss
    induction ss generalizing prev with
    | nil => simp [cpStepsBitSizeAux, cpStepsUnarySizeAux]
    | cons s ss ih =>
        simp only [cpStepsBitSizeAux, cpStepsUnarySizeAux, List.length_cons]
        have h1 := hstep prev s
        have h2 := ih (prev ++ [s.ineq prev])
        rw [Nat.succ_mul]; omega
  have hlen : ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      ss.length ≤ cpStepsUnarySizeAux prev ss := by
    intro prev ss
    induction ss generalizing prev with
    | nil => exact Nat.le_refl 0
    | cons s ss ih =>
        simp only [cpStepsUnarySizeAux, List.length_cons]
        have hp : 1 ≤ cpStepUnarySize prev s := by cases s <;> dsimp only [cpStepUnarySize] <;> omega
        have := ih (prev ++ [s.ineq prev]); omega
  have h1 := haux [] π.steps
  have h2 := hlen [] π.steps
  dsimp only [cpProofBitSize, cpProofUnaryWeightSize]
  set Z := cpStepsUnarySizeAux [] π.steps + cnfSize cnf + n + 2
  have hmul : π.steps.length * (3 * n + 3) ≤ 3 * (Z ^ 2) := by
    have ha : π.steps.length ≤ Z := by dsimp only [Z]; omega
    have hb : 3 * n + 3 ≤ 3 * Z := by dsimp only [Z]; omega
    calc π.steps.length * (3 * n + 3) ≤ Z * (3 * Z) := Nat.mul_le_mul ha hb
      _ = 3 * (Z * Z) := by rw [Nat.mul_left_comm]
      _ = 3 * (Z ^ 2) := by rw [Nat.pow_two]
  have hZ1 : cpStepsUnarySizeAux [] π.steps ≤ Z ^ 2 := by
    have : 1 ≤ Z := by dsimp only [Z]; omega
    calc cpStepsUnarySizeAux [] π.steps ≤ Z := by dsimp only [Z]; omega
      _ = Z * 1 := (Nat.mul_one Z).symm
      _ ≤ Z * Z := Nat.mul_le_mul_left Z this
      _ = Z ^ 2 := (Nat.pow_two Z).symm
  omega

private theorem lineqLits_length_eq_sum_natAbs {n : Nat} (l : CPLineq n) :
    (lineqLits l).length = (List.finRange n).foldl (fun acc v => acc + (l.coeffs v).natAbs) 0 := by
  dsimp only [lineqLits]
  suffices h : ∀ (vs : List (Fin n)) (init : Nat),
      init + (vs.flatMap (fun v => coeffLits v (l.coeffs v))).length =
        vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) init by
    simpa only [Nat.zero_add] using h (List.finRange n) 0
  intro vs init
  induction vs generalizing init with
  | nil => simp
  | cons v vs ih =>
      simp only [List.flatMap_cons, List.length_append, List.foldl_cons]
      have hcl : (coeffLits v (l.coeffs v)).length = (l.coeffs v).natAbs := by
        dsimp only [coeffLits]; split_ifs <;> simp [List.length_replicate] <;> omega
      rw [hcl, ← Nat.add_assoc]
      exact ih (init + (l.coeffs v).natAbs)

private theorem lineqShift_le_lineqLits_len {n : Nat} (l : CPLineq n) :
    lineqShift l ≤ (lineqLits l).length := by
  dsimp only [lineqShift, lineqLits]
  suffices h : ∀ (vs : List (Fin n)),
      shiftSum l.coeffs vs ≤ (vs.flatMap (fun v => coeffLits v (l.coeffs v))).length from
    h (List.finRange n)
  intro vs
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons v vs ih =>
      simp only [shiftSum, List.flatMap_cons, List.length_append]
      have h1 : coeffShift (l.coeffs v) ≤ (coeffLits v (l.coeffs v)).length := by
        dsimp only [coeffShift, coeffLits]; split_ifs <;> simp [List.length_replicate]
      exact Nat.add_le_add h1 ih

/-- Exact comparison between `cplineqUnaryWeight l` and `(lineqLits l).length + lineqThresh l + 1`. -/
theorem lineqLits_thresh_le_two_unaryWeight {n : Nat} (l : CPLineq n) :
    (lineqLits l).length + lineqThresh l + 1 ≤ 2 * cplineqUnaryWeight l := by
  have hlen := lineqLits_length_eq_sum_natAbs l
  have hshift := lineqShift_le_lineqLits_len l
  have hw : cplineqUnaryWeight l = (l.rhs.natAbs + 1) + (lineqLits l).length := by
    dsimp only [cplineqUnaryWeight]
    rw [hlen]
    simpa only [Nat.add_zero] using
      foldl_add_shift (fun v : Fin n => (l.coeffs v).natAbs) (List.finRange n) (l.rhs.natAbs + 1) 0
  have hth : lineqThresh l ≤ l.rhs.natAbs + lineqShift l := by
    dsimp only [lineqThresh]
    have : l.rhs + (lineqShift l : Int) ≤ (l.rhs.natAbs : Int) + (lineqShift l : Int) := by
      have := Int.le_natAbs (a := l.rhs); omega
    omega
  omega

/-- Reverse comparison: `cplineqUnaryWeight l` is bounded by `lineqLits`, `lineqThresh`, and `rhs`. -/
theorem unaryWeight_le_lits_rhs {n : Nat} (l : CPLineq n) :
    cplineqUnaryWeight l = (lineqLits l).length + l.rhs.natAbs + 1 := by
  have hlen := lineqLits_length_eq_sum_natAbs l
  dsimp only [cplineqUnaryWeight]
  rw [hlen]
  have h := foldl_add_shift (fun v : Fin n => (l.coeffs v).natAbs) (List.finRange n) (l.rhs.natAbs + 1) 0
  rw [Nat.add_zero] at h
  omega

private theorem cpRun_foldl_unary_le {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      (cpRun prev ss).foldl (fun acc l => acc + (lineqLits l).length + lineqThresh l + 1) 0 ≤
        prev.foldl (fun acc l => acc + (lineqLits l).length + lineqThresh l + 1) 0 +
        2 * cpStepsUnarySizeAux prev ss
  | prev, [] => by simp [cpRun, cpStepsUnarySizeAux]
  | prev, s :: ss => by
      simp only [cpRun, cpStepsUnarySizeAux]
      have ih := cpRun_foldl_unary_le (prev ++ [s.ineq prev]) ss
      have happ : (prev ++ [s.ineq prev]).foldl
          (fun acc l => acc + (lineqLits l).length + lineqThresh l + 1) 0 =
          prev.foldl (fun acc l => acc + (lineqLits l).length + lineqThresh l + 1) 0 +
          ((lineqLits (s.ineq prev)).length + lineqThresh (s.ineq prev) + 1) := by
        rw [List.foldl_append]; simp [List.foldl_cons]; omega
      rw [happ] at ih
      have hineq : cplineqUnaryWeight (s.ineq prev) ≤ cpStepUnarySize prev s := by
        cases s with
        | axiomNonneg v =>
            dsimp only [CPStep.ineq, cpStepUnarySize]
            have heq : (⟨fun w => if w == v then (1 : Int) else 0, 0⟩ : CPLineq n) = spBoxNonneg v := rfl
            rw [heq]; omega
        | axiomUpper v =>
            dsimp only [CPStep.ineq, cpStepUnarySize]
            have heq : (⟨fun w => if w == v then (-1 : Int) else 0, -1⟩ : CPLineq n) = spBoxUpper v := rfl
            rw [heq]; omega
        | axiomClause c => dsimp only [CPStep.ineq, cpStepUnarySize]; omega
        | add i j => dsimp only [CPStep.ineq, cpStepUnarySize]; omega
        | scale k i => dsimp only [CPStep.ineq, cpStepUnarySize]; omega
        | div d i => dsimp only [CPStep.ineq, cpStepUnarySize]; omega
      have h2 := lineqLits_thresh_le_two_unaryWeight (s.ineq prev)
      omega

private theorem cpSteps_param_foldl_le {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (init : Nat),
      ss.foldl (fun acc s => acc + cpStepParam s + 1) init ≤
        init + 2 * cpStepsUnarySizeAux prev ss
  | _, [], init => by simp [cpStepsUnarySizeAux]
  | prev, s :: ss, init => by
      simp only [List.foldl_cons, cpStepsUnarySizeAux]
      have ih := cpSteps_param_foldl_le (prev ++ [s.ineq prev]) ss (init + cpStepParam s + 1)
      have hs : cpStepParam s + 1 ≤ 2 * cpStepUnarySize prev s := by
        cases s <;> dsimp only [cpStepParam, cpStepUnarySize] <;> omega
      omega

/-- **`unaryCuttingPlanesSystem` (`TC0FregeSimulations`) polynomially simulates `unaryCPWeightSystem`
(`DisjunctiveCuttingPlanesCore`) with linear factor `4`.** -/
theorem unaryCP_p_simulates_unaryCPWeight :
    PSimulates unaryCuttingPlanesSystem unaryCPWeightSystem := by
  refine ⟨4, 1, fun {n cnf} π => ⟨π, ?_⟩⟩
  show cpUnarySize π ≤ 4 * (cpProofUnaryWeightSize π + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one]
  dsimp only [cpUnarySize, cpProofUnaryWeightSize]
  have h1 := cpRun_foldl_unary_le [] π.steps
  simp only [List.foldl_nil, Nat.zero_add] at h1
  have h2 := cpSteps_param_foldl_le [] π.steps 0
  omega

/-- Constant-depth `TC⁰`-Frege (`d ≥ 1`) polynomially simulates `unaryCPWeightSystem`. -/
theorem tc0_frege_p_simulates_unaryCPWeight {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) unaryCPWeightSystem :=
  PSimulates.trans (tc0_frege_p_simulates_cp hd) unaryCP_p_simulates_unaryCPWeight

/-! ## Section 2: Fixed-Divisor Cutting Planes Subsystems (`CP_q`) -/

/-- A single inference step in Fixed-Divisor Cutting Planes `CP_q` over `n` Boolean variables.
The Chvátal–Gomory division rule `.divFixed i` is restricted exclusively to dividing by the
fixed modulus `q` (`q ≥ 2`). -/
inductive CPFixedDivStep (q n : Nat) where
  | axiomNonneg (v : Fin n)
  | axiomUpper (v : Fin n)
  | axiomClause (c : Clause n)
  | add (i j : Nat)
  | scale (k : Nat) (i : Nat)
  | divFixed (i : Nat)
  deriving DecidableEq, Repr

/-- Map a `CPFixedDivStep q n` directly into a standard `CPStep n` (replacing `.divFixed i`
by `.div q i`). -/
def CPFixedDivStep.toCPStep {q n : Nat} : CPFixedDivStep q n → CPStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomClause c => .axiomClause c
  | .add i j => .add i j
  | .scale k i => .scale k i
  | .divFixed i => .div q i

/-- Compute the `CPLineq n` derived by a `CPFixedDivStep q n` given previously derived lines `prev`. -/
def CPFixedDivStep.ineq {q n : Nat} (prev : List (CPLineq n)) : CPFixedDivStep q n → CPLineq n
  | .axiomNonneg v => ⟨fun w => if w == v then 1 else 0, 0⟩
  | .axiomUpper v => ⟨fun w => if w == v then -1 else 0, -1⟩
  | .axiomClause c => clauseToCPLineq c
  | .add i j => (prev.getD i (.zero n)).add (prev.getD j (.zero n))
  | .scale k i => (prev.getD i (.zero n)).scale k
  | .divFixed i => (prev.getD i (.zero n)).div q

/-- `CPFixedDivStep.ineq` agrees identically with `(s.toCPStep).ineq`. -/
@[simp] theorem CPFixedDivStep.toCPStep_ineq {q n : Nat} (prev : List (CPLineq n))
    (s : CPFixedDivStep q n) :
    s.toCPStep.ineq prev = s.ineq prev := by
  cases s <;> rfl

/-- Local validity checker for a `CPFixedDivStep q n` against `cnf` and `prev` (enforcing `2 ≤ q`
and exact divisibility of all variable coefficients by `q` on `.divFixed`). -/
def CPFixedDivStep.isValid {q n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) :
    CPFixedDivStep q n → Bool
  | .axiomNonneg _ => true
  | .axiomUpper _ => true
  | .axiomClause c => decide (c ∈ cnf)
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .scale _ i => decide (i < prev.length)
  | .divFixed i =>
      decide (i < prev.length) && decide (2 ≤ q) &&
      (List.finRange n).all (fun v => (prev.getD i (.zero n)).coeffs v % (q : Int) == 0)

/-- Any valid `CPFixedDivStep q n` maps via `toCPStep` to a valid `CPStep n`. -/
theorem CPFixedDivStep.toCPStep_isValid {q n : Nat} {cnf : CNF n} {prev : List (CPLineq n)}
    {s : CPFixedDivStep q n} (hv : s.isValid cnf prev = true) :
    s.toCPStep.isValid cnf prev = true := by
  cases s with
  | axiomNonneg _ => rfl
  | axiomUpper _ => rfl
  | axiomClause _ => exact hv
  | add _ _ => exact hv
  | scale _ _ => exact hv
  | divFixed i =>
      simp only [CPFixedDivStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [CPFixedDivStep.toCPStep, CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hv.1.1, by omega⟩, hv.2⟩

/-- Execute a sequence of `CPFixedDivStep q n`, accumulating all derived inequalities. -/
def cpFixedDivRun (q : Nat) {n : Nat} (prev : List (CPLineq n)) :
    List (CPFixedDivStep q n) → List (CPLineq n)
  | [] => prev
  | s :: ss => cpFixedDivRun q (prev ++ [s.ineq prev]) ss

/-- Check sequential validity of a list of `CPFixedDivStep q n` against `cnf` and `prev`. -/
def cpFixedDivStepsValid (q : Nat) {n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) :
    List (CPFixedDivStep q n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && cpFixedDivStepsValid q cnf (prev ++ [s.ineq prev]) ss

/-- Length of `cpFixedDivRun q prev ss` equals `prev.length + ss.length`. -/
theorem cpFixedDivRun_length (q : Nat) {n : Nat} (prev : List (CPLineq n))
    (ss : List (CPFixedDivStep q n)) :
    (cpFixedDivRun q prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [cpFixedDivRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- `cpFixedDivRun` distributes over list append. -/
theorem cpFixedDivRun_append (q : Nat) {n : Nat} (prev : List (CPLineq n))
    (s₁ s₂ : List (CPFixedDivStep q n)) :
    cpFixedDivRun q prev (s₁ ++ s₂) = cpFixedDivRun q (cpFixedDivRun q prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, cpFixedDivRun, ih]

/-- `cpFixedDivStepsValid` splits across list append. -/
theorem cpFixedDivStepsValid_append (q : Nat) {n : Nat} (cnf : CNF n)
    (prev : List (CPLineq n)) (s₁ s₂ : List (CPFixedDivStep q n)) :
    cpFixedDivStepsValid q cnf prev (s₁ ++ s₂) =
      (cpFixedDivStepsValid q cnf prev s₁ &&
        cpFixedDivStepsValid q cnf (cpFixedDivRun q prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.cons_append, cpFixedDivStepsValid, cpFixedDivRun, ih, Bool.and_assoc]

/-- Earlier derived inequalities (`i < prev.length`) are preserved unchanged by `cpFixedDivRun`. -/
theorem cpFixedDivRun_prefix_getD (q : Nat) {n : Nat} (prev : List (CPLineq n))
    (ss : List (CPFixedDivStep q n)) {i : Nat} (hi : i < prev.length) :
    (cpFixedDivRun q prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.ineq prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [cpFixedDivRun, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Running mapped `toCPStep` produces the exact same inequality trace as `cpFixedDivRun`. -/
theorem cpRun_map_toCPStep (q : Nat) {n : Nat} (prev : List (CPLineq n))
    (ss : List (CPFixedDivStep q n)) :
    cpRun prev (ss.map CPFixedDivStep.toCPStep) = cpFixedDivRun q prev ss := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, cpRun, cpFixedDivRun, CPFixedDivStep.toCPStep_ineq, ih]

/-- Mapping valid `CPFixedDivStep q n` sequences via `toCPStep` preserves `cpStepsValid`. -/
theorem cpStepsValid_map_toCPStep (q : Nat) {n : Nat} (cnf : CNF n)
    (prev : List (CPLineq n)) (ss : List (CPFixedDivStep q n))
    (hv : cpFixedDivStepsValid q cnf prev ss = true) :
    cpStepsValid cnf prev (ss.map CPFixedDivStep.toCPStep) = true := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [cpFixedDivStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, cpStepsValid, Bool.and_eq_true, CPFixedDivStep.toCPStep_ineq]
      exact ⟨s.toCPStep_isValid hv.1, ih _ hv.2⟩

/-- A Fixed-Divisor Cutting Planes (`CP_q`) refutation of `cnf` (for fixed integer `q ≥ 2`),
deriving a syntactic contradiction `0 ≥ rhs` (`rhs ≥ 1`). -/
structure CPFixedDivProof (q : Nat) {n : Nat} (cnf : CNF n) where
  q_ge_two : 2 ≤ q
  steps : List (CPFixedDivStep q n)
  valid : cpFixedDivStepsValid q cnf [] steps = true
  nonempty : steps ≠ []
  last_contra : ((cpFixedDivRun q [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

/-- Number of lines in a `CPFixedDivProof q cnf`. -/
def CPFixedDivProof.size {q n : Nat} {cnf : CNF n} (π : CPFixedDivProof q cnf) : Nat :=
  π.steps.length

/-- Direct step-for-step embedding of any `CPFixedDivProof q cnf` into a standard `CPProof cnf`
with identical proof length and identical derived trace. -/
def cpFixedDiv_to_cp {q n : Nat} {cnf : CNF n} (π : CPFixedDivProof q cnf) : CPProof cnf where
  steps := π.steps.map CPFixedDivStep.toCPStep
  valid := cpStepsValid_map_toCPStep q cnf [] π.steps π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_contra := by
    rw [cpRun_map_toCPStep, List.length_map]
    exact π.last_contra

/-- Exact length preservation of `cpFixedDiv_to_cp`. -/
@[simp] theorem cpFixedDiv_to_cp_size {q n : Nat} {cnf : CNF n} (π : CPFixedDivProof q cnf) :
    (cpFixedDiv_to_cp π).size = π.size :=
  List.length_map _

/-- **Choice-Free Semantic Soundness of `CP_q` (`[propext, Quot.sound]`):**
Every CNF admitting a `CPFixedDivProof q cnf` is unsatisfiable. -/
theorem cpFixedDiv_sound {q n : Nat} {cnf : CNF n} (π : CPFixedDivProof q cnf) :
    cnf.Unsatisfiable :=
  cuttingPlanes_sound (cpFixedDiv_to_cp π)

/-- Word-level soundness of `CP_q`: any `CPFixedDivProof q cnf` certifies
`unSatWord (encodeFormula cnf.toFormula) = true`. -/
theorem cpFixedDiv_sound_unSatWord {q n : Nat} {cnf : CNF n} (π : CPFixedDivProof q cnf) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (cpFixedDiv_sound π)

/-! ### Bit-Size and Unary-Weight Packagings for `CP_q` and `CP_2` -/

/-- Binary bit-length cost of a single `CPFixedDivStep q n` against derived trace `prev`. -/
def cpFixedDivStepBitSize {q n : Nat} (prev : List (CPLineq n)) : CPFixedDivStep q n → Nat
  | .axiomNonneg v => 1 + lineqBitSize (spBoxNonneg v)
  | .axiomUpper v => 1 + lineqBitSize (spBoxUpper v)
  | .axiomClause c => 1 + lineqBitSize (clauseToCPLineq c)
  | .add i j =>
      1 + lineqBitSize (prev.getD i (.zero n)) + lineqBitSize (prev.getD j (.zero n)) +
        lineqBitSize ((prev.getD i (.zero n)).add (prev.getD j (.zero n)))
  | .scale k i =>
      1 + Nat.log2 (k + 1) + 1 + lineqBitSize (prev.getD i (.zero n)) +
        lineqBitSize ((prev.getD i (.zero n)).scale k)
  | .divFixed i =>
      1 + Nat.log2 (q + 1) + 1 + lineqBitSize (prev.getD i (.zero n)) +
        lineqBitSize ((prev.getD i (.zero n)).div q)

/-- Unary-weight cost of a single `CPFixedDivStep q n` against derived trace `prev`. -/
def cpFixedDivStepUnarySize {q n : Nat} (prev : List (CPLineq n)) : CPFixedDivStep q n → Nat
  | .axiomNonneg v => 1 + cplineqUnaryWeight (spBoxNonneg v)
  | .axiomUpper v => 1 + cplineqUnaryWeight (spBoxUpper v)
  | .axiomClause c => 1 + cplineqUnaryWeight (clauseToCPLineq c)
  | .add i j =>
      1 + cplineqUnaryWeight (prev.getD i (.zero n)) + cplineqUnaryWeight (prev.getD j (.zero n)) +
        cplineqUnaryWeight ((prev.getD i (.zero n)).add (prev.getD j (.zero n)))
  | .scale k i =>
      1 + k + cplineqUnaryWeight (prev.getD i (.zero n)) +
        cplineqUnaryWeight ((prev.getD i (.zero n)).scale k)
  | .divFixed i =>
      1 + q + cplineqUnaryWeight (prev.getD i (.zero n)) +
        cplineqUnaryWeight ((prev.getD i (.zero n)).div q)

/-- Accumulate `cpFixedDivStepBitSize` over a sequence of `CPFixedDivStep q n`. -/
def cpFixedDivStepsBitSizeAux (q : Nat) {n : Nat} :
    List (CPLineq n) → List (CPFixedDivStep q n) → Nat
  | _, [] => 0
  | prev, s :: ss =>
      cpFixedDivStepBitSize prev s + cpFixedDivStepsBitSizeAux q (prev ++ [s.ineq prev]) ss

/-- Accumulate `cpFixedDivStepUnarySize` over a sequence of `CPFixedDivStep q n`. -/
def cpFixedDivStepsUnarySizeAux (q : Nat) {n : Nat} :
    List (CPLineq n) → List (CPFixedDivStep q n) → Nat
  | _, [] => 0
  | prev, s :: ss =>
      cpFixedDivStepUnarySize prev s + cpFixedDivStepsUnarySizeAux q (prev ++ [s.ineq prev]) ss

/-- `cpFixedDivStepsBitSizeAux` splits additively across list append. -/
theorem cpFixedDivStepsBitSizeAux_append (q : Nat) {n : Nat} (prev : List (CPLineq n))
    (s₁ s₂ : List (CPFixedDivStep q n)) :
    cpFixedDivStepsBitSizeAux q prev (s₁ ++ s₂) =
      cpFixedDivStepsBitSizeAux q prev s₁ +
      cpFixedDivStepsBitSizeAux q (cpFixedDivRun q prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp [cpFixedDivStepsBitSizeAux, cpFixedDivRun]
  | cons s ss ih =>
      simp only [List.cons_append, cpFixedDivStepsBitSizeAux, cpFixedDivRun, ih, Nat.add_assoc]

/-- `cpFixedDivStepsUnarySizeAux` splits additively across list append. -/
theorem cpFixedDivStepsUnarySizeAux_append (q : Nat) {n : Nat} (prev : List (CPLineq n))
    (s₁ s₂ : List (CPFixedDivStep q n)) :
    cpFixedDivStepsUnarySizeAux q prev (s₁ ++ s₂) =
      cpFixedDivStepsUnarySizeAux q prev s₁ +
      cpFixedDivStepsUnarySizeAux q (cpFixedDivRun q prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp [cpFixedDivStepsUnarySizeAux, cpFixedDivRun]
  | cons s ss ih =>
      simp only [List.cons_append, cpFixedDivStepsUnarySizeAux, cpFixedDivRun, ih, Nat.add_assoc]

/-- Total binary bit size of a `CPFixedDivProof q cnf`. -/
def cpFixedDivBitSize {q n : Nat} {cnf : CNF n} (π : CPFixedDivProof q cnf) : Nat :=
  cpFixedDivStepsBitSizeAux q [] π.steps

/-- Total unary weight size of a `CPFixedDivProof q cnf`. -/
def cpFixedDivUnarySize {q n : Nat} {cnf : CNF n} (π : CPFixedDivProof q cnf) : Nat :=
  cpFixedDivStepsUnarySizeAux q [] π.steps

/-- Exact bit-size preservation under `cpFixedDiv_to_cp`. -/
theorem cpFixedDiv_to_cp_bitSize {q n : Nat} {cnf : CNF n} (π : CPFixedDivProof q cnf) :
    cpProofBitSize (cpFixedDiv_to_cp π) = cpFixedDivBitSize π := by
  dsimp only [cpProofBitSize, cpFixedDivBitSize, cpFixedDiv_to_cp]
  suffices h : ∀ (prev : List (CPLineq n)) (ss : List (CPFixedDivStep q n)),
      cpStepsBitSizeAux prev (ss.map CPFixedDivStep.toCPStep) =
        cpFixedDivStepsBitSizeAux q prev ss from h [] π.steps
  intro prev ss
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, cpStepsBitSizeAux, cpFixedDivStepsBitSizeAux,
        CPFixedDivStep.toCPStep_ineq, ih]
      cases s <;> rfl

/-- Exact unary-weight preservation under `cpFixedDiv_to_cp`. -/
theorem cpFixedDiv_to_cp_unarySize {q n : Nat} {cnf : CNF n} (π : CPFixedDivProof q cnf) :
    cpProofUnaryWeightSize (cpFixedDiv_to_cp π) = cpFixedDivUnarySize π := by
  dsimp only [cpProofUnaryWeightSize, cpFixedDivUnarySize, cpFixedDiv_to_cp]
  suffices h : ∀ (prev : List (CPLineq n)) (ss : List (CPFixedDivStep q n)),
      cpStepsUnarySizeAux prev (ss.map CPFixedDivStep.toCPStep) =
        cpFixedDivStepsUnarySizeAux q prev ss from h [] π.steps
  intro prev ss
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, cpStepsUnarySizeAux, cpFixedDivStepsUnarySizeAux,
        CPFixedDivStep.toCPStep_ineq, ih]
      cases s <;> rfl

/-- Line-count Fixed-Divisor Cutting Planes `CP_q` packaged as a `CNFProofSystem`. -/
def cpFixedDivLineSystem (q : Nat) : CNFProofSystem where
  Proof := fun cnf => CPFixedDivProof q cnf
  size := fun π => π.size
  sound := fun π => cpFixedDiv_sound π

/-- Binary bit-size Fixed-Divisor Cutting Planes `CP_q` packaged as a `CNFProofSystem`. -/
def cpFixedDivBitSystem (q : Nat) : CNFProofSystem where
  Proof := fun cnf => CPFixedDivProof q cnf
  size := fun π => cpFixedDivBitSize π
  sound := fun π => cpFixedDiv_sound π

/-- Unary-weight Fixed-Divisor Cutting Planes `CP*_q` packaged as a `CNFProofSystem`. -/
def cpFixedDivUnarySystem (q : Nat) : CNFProofSystem where
  Proof := fun cnf => CPFixedDivProof q cnf
  size := fun π => cpFixedDivUnarySize π
  sound := fun π => cpFixedDiv_sound π

/-- Binary-division Cutting Planes `CP_2` (line-count metric). -/
abbrev cp2LineSystem : CNFProofSystem := cpFixedDivLineSystem 2

/-- Binary-division Cutting Planes `CP_2` (binary bit-size metric). -/
abbrev cp2BitSystem : CNFProofSystem := cpFixedDivBitSystem 2

/-- Binary-division unary-weight Cutting Planes `CP*_2` (unary-weight metric). -/
abbrev cp2UnarySystem : CNFProofSystem := cpFixedDivUnarySystem 2

/-- **Trivial Inclusion `CP_q ≤_p CP` (Line-Count):** full Cutting Planes `p`-simulates
`cpFixedDivLineSystem q` with factor `1` and zero overhead. -/
theorem cpLine_p_simulates_cpFixedDivLine (q : Nat) :
    PSimulates cuttingPlanesSystem (cpFixedDivLineSystem q) := by
  refine ⟨1, 1, fun {n cnf} (π : CPFixedDivProof q cnf) => ⟨cpFixedDiv_to_cp π, ?_⟩⟩
  dsimp only [cuttingPlanesSystem, cpFixedDivLineSystem]
  rw [cpFixedDiv_to_cp_size, Nat.one_mul, Nat.pow_one]; omega

/-- **Trivial Inclusion `CP_q ≤_p CP` (Binary Bit-Size):** full bit-size Cutting Planes `p`-simulates
`cpFixedDivBitSystem q` with factor `1` and zero overhead. -/
theorem cpBit_p_simulates_cpFixedDivBit (q : Nat) :
    PSimulates bitCuttingPlanesSystem (cpFixedDivBitSystem q) := by
  refine ⟨1, 1, fun {n cnf} (π : CPFixedDivProof q cnf) => ⟨cpFixedDiv_to_cp π, ?_⟩⟩
  dsimp only [bitCuttingPlanesSystem, cpFixedDivBitSystem]
  rw [cpFixedDiv_to_cp_bitSize, Nat.one_mul, Nat.pow_one]; omega

/-- **Trivial Inclusion `CP*_q ≤_p CP*` (Unary-Weight):** full unary-weight Cutting Planes
`p`-simulates `cpFixedDivUnarySystem q` with factor `1` and zero overhead. -/
theorem cpUnary_p_simulates_cpFixedDivUnary (q : Nat) :
    PSimulates unaryCPWeightSystem (cpFixedDivUnarySystem q) := by
  refine ⟨1, 1, fun {n cnf} (π : CPFixedDivProof q cnf) => ⟨cpFixedDiv_to_cp π, ?_⟩⟩
  dsimp only [unaryCPWeightSystem, cpFixedDivUnarySystem]
  rw [cpFixedDiv_to_cp_unarySize, Nat.one_mul, Nat.pow_one]; omega

/-! ## Section 3: Exact Power-of-`q` Division Derived Rule (`cpFixedDiv_div_pow`) & Box Gadgets -/

private theorem list_getD_append_right_eq {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Exact `k`-step `CP_q` derivation dividing line `idx` by `q ^ k`: step `0` divides `idx`,
and each subsequent step divides the immediately preceding derived line at index `base + j`. -/
def divPowSteps (q n : Nat) (base idx : Nat) : Nat → List (CPFixedDivStep q n)
  | 0 => []
  | 1 => [.divFixed idx]
  | k + 2 => divPowSteps q n base idx (k + 1) ++ [.divFixed (base + k)]

/-- Length of `divPowSteps q n base idx k` is identically `k`. -/
@[simp] theorem divPowSteps_length (q n base idx : Nat) :
    ∀ k : Nat, (divPowSteps q n base idx k).length = k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      simp only [divPowSteps, List.length_append, List.length_singleton,
        divPowSteps_length q n base idx (k + 1)]

/-- **Exact Power-of-`q` Division Derived Rule (`cpFixedDiv_div_pow`):**
Given `q ≥ 2`, a valid prefix `prev`, and a line `idx < prev.length` whose coefficients are all
divisible by `q ^ k` (`k ≥ 1`), appending the `k`-step sequence `divPowSteps q n prev.length idx k`
is valid in `CP_q`, derives exact `(prev.getD idx (.zero n)).div (q ^ k)` at index
`prev.length + k - 1`, and incurs bit-size `≤ k * (Nat.log2 (q + 1) + 2 + 2 * lineqBitSize l)`
and unary-weight `≤ k * (1 + q + 2 * cplineqUnaryWeight l)`. -/
theorem cpFixedDiv_div_pow {q n : Nat} (hq : 2 ≤ q) (cnf : CNF n) (prev : List (CPLineq n))
    {idx : Nat} (hidx : idx < prev.length) :
    ∀ k : Nat, 1 ≤ k →
      (∀ v : Fin n, (prev.getD idx (.zero n)).coeffs v % ((q ^ k : Nat) : Int) = 0) →
      let ss := divPowSteps q n prev.length idx k
      let l := prev.getD idx (.zero n)
      cpFixedDivStepsValid q cnf prev ss = true ∧
      (cpFixedDivRun q prev ss).getD (prev.length + k - 1) (.zero n) = l.div (q ^ k) ∧
      cpFixedDivStepsBitSizeAux q prev ss ≤
        k * (Nat.log2 (q + 1) + 2 + 2 * lineqBitSize l) ∧
      cpFixedDivStepsUnarySizeAux q prev ss ≤
        k * (1 + q + 2 * cplineqUnaryWeight l) := by
  intro k hk hdiv
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          dsimp only [divPowSteps]
          have hq_pos : 0 < q := by omega
          have hq1 : q ^ (0 + 1) = q := Nat.pow_one q
          have hdiv1 : ∀ v : Fin n, (prev.getD idx (.zero n)).coeffs v % (q : Int) = 0 := by
            intro v; rw [← hq1]; exact hdiv v
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [cpFixedDivStepsValid, CPFixedDivStep.isValid, Bool.and_true,
              Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
            exact ⟨⟨hidx, hq⟩, fun v _ => hdiv1 v⟩
          · rw [hq1]
            simp only [cpFixedDivRun, Nat.zero_add, Nat.add_sub_cancel,
              list_getD_append_right_eq, CPFixedDivStep.ineq]
          · simp only [cpFixedDivStepsBitSizeAux, cpFixedDivStepBitSize, Nat.add_zero,
              Nat.zero_add, Nat.one_mul]
            have hdb := lineqBitSize_div_le hq_pos (prev.getD idx (.zero n))
            omega
          · simp only [cpFixedDivStepsUnarySizeAux, cpFixedDivStepUnarySize, Nat.add_zero,
              Nat.zero_add, Nat.one_mul]
            have hdu := cplineqUnaryWeight_div_le hq_pos (prev.getD idx (.zero n))
            omega
      | succ m =>
          have hq_pos : 0 < q := by omega
          have hdiv_split : ∀ v : Fin n,
              (prev.getD idx (.zero n)).coeffs v % ((q ^ (m + 1) : Nat) : Int) = 0 ∧
              ((prev.getD idx (.zero n)).div (q ^ (m + 1))).coeffs v % (q : Int) = 0 := by
            intro v
            have hv := hdiv v
            rw [Nat.pow_succ] at hv
            exact int_emod_split_of_mul (Nat.pow_pos hq_pos) hv
          obtain ⟨hval_prev, hlast_prev, hbit_prev, hun_prev⟩ :=
            ih (Nat.succ_pos m) (fun v => (hdiv_split v).1)
          set ss1 := divPowSteps q n prev.length idx (m + 1)
          set run1 := cpFixedDivRun q prev ss1
          have hrun1_len : run1.length = prev.length + (m + 1) := by
            dsimp only [run1, ss1]
            rw [cpFixedDivRun_length, divPowSteps_length]
          have hidx_step : prev.length + m < run1.length := by omega
          have hget_last : run1.getD (prev.length + m) (.zero n) =
              (prev.getD idx (.zero n)).div (q ^ (m + 1)) := by
            have hidx_eq : prev.length + m = prev.length + (m + 1) - 1 := by omega
            rw [hidx_eq]; exact hlast_prev
          have hstep_val : (CPFixedDivStep.divFixed (q := q) (prev.length + m)).isValid cnf run1 =
              true := by
            simp only [CPFixedDivStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq]
            refine ⟨⟨hidx_step, hq⟩, fun v _ => ?_⟩
            rw [hget_last]
            exact (hdiv_split v).2
          have hdiv_next : (run1.getD (prev.length + m) (.zero n)).div q =
              (prev.getD idx (.zero n)).div (q ^ (m + 2)) := by
            rw [hget_last, cplineq_div_iter _ (Nat.pow_pos hq_pos) hq_pos
              (fun v => by rw [← Nat.pow_succ]; exact hdiv v), ← Nat.pow_succ]
          dsimp only [divPowSteps]
          change cpFixedDivStepsValid q cnf prev (ss1 ++ [.divFixed (prev.length + m)]) = true ∧
            (cpFixedDivRun q prev (ss1 ++ [.divFixed (prev.length + m)])).getD
              (prev.length + (m + 2) - 1) (.zero n) =
              (prev.getD idx (.zero n)).div (q ^ (m + 2)) ∧
            cpFixedDivStepsBitSizeAux q prev (ss1 ++ [.divFixed (prev.length + m)]) ≤
              (m + 2) * (Nat.log2 (q + 1) + 2 + 2 * lineqBitSize (prev.getD idx (.zero n))) ∧
            cpFixedDivStepsUnarySizeAux q prev (ss1 ++ [.divFixed (prev.length + m)]) ≤
              (m + 2) * (1 + q + 2 * cplineqUnaryWeight (prev.getD idx (.zero n)))
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [cpFixedDivStepsValid_append, hval_prev, Bool.true_and]
            simp only [cpFixedDivStepsValid, Bool.and_true]
            exact hstep_val
          · rw [cpFixedDivRun_append]
            dsimp only [cpFixedDivRun]
            have hidx_eq : prev.length + (m + 2) - 1 = run1.length := by omega
            rw [hidx_eq, list_getD_append_right_eq]
            dsimp only [CPFixedDivStep.ineq]
            exact hdiv_next
          · rw [cpFixedDivStepsBitSizeAux_append]
            have hrun_eq : cpFixedDivRun q prev ss1 = run1 := rfl
            rw [hrun_eq]
            simp only [cpFixedDivStepsBitSizeAux, Nat.add_zero, cpFixedDivStepBitSize]
            have hb1 : lineqBitSize (run1.getD (prev.length + m) (.zero n)) ≤
                lineqBitSize (prev.getD idx (.zero n)) := by
              rw [hget_last]; exact lineqBitSize_div_le (Nat.pow_pos hq_pos) _
            have hb2 : lineqBitSize ((run1.getD (prev.length + m) (.zero n)).div q) ≤
                lineqBitSize (prev.getD idx (.zero n)) := by
              rw [hdiv_next]; exact lineqBitSize_div_le (Nat.pow_pos hq_pos) _
            have hsucc_mul : (m + 2) * (Nat.log2 (q + 1) + 2 + 2 * lineqBitSize (prev.getD idx (.zero n))) =
                (m + 1) * (Nat.log2 (q + 1) + 2 + 2 * lineqBitSize (prev.getD idx (.zero n))) +
                (Nat.log2 (q + 1) + 2 + 2 * lineqBitSize (prev.getD idx (.zero n))) :=
              Nat.succ_mul (m + 1) _
            omega
          · rw [cpFixedDivStepsUnarySizeAux_append]
            have hrun_eq : cpFixedDivRun q prev ss1 = run1 := rfl
            rw [hrun_eq]
            simp only [cpFixedDivStepsUnarySizeAux, Nat.add_zero, cpFixedDivStepUnarySize]
            have hu1 : cplineqUnaryWeight (run1.getD (prev.length + m) (.zero n)) ≤
                cplineqUnaryWeight (prev.getD idx (.zero n)) := by
              rw [hget_last]; exact cplineqUnaryWeight_div_le (Nat.pow_pos hq_pos) _
            have hu2 : cplineqUnaryWeight ((run1.getD (prev.length + m) (.zero n)).div q) ≤
                cplineqUnaryWeight (prev.getD idx (.zero n)) := by
              rw [hdiv_next]; exact cplineqUnaryWeight_div_le (Nat.pow_pos hq_pos) _
            have hsucc_mul : (m + 2) * (1 + q + 2 * cplineqUnaryWeight (prev.getD idx (.zero n))) =
                (m + 1) * (1 + q + 2 * cplineqUnaryWeight (prev.getD idx (.zero n))) +
                (1 + q + 2 * cplineqUnaryWeight (prev.getD idx (.zero n))) :=
              Nat.succ_mul (m + 1) _
            omega

/-- Canonical `0 ≥ -1` inequality over `n` Boolean variables. -/
def zeroGeNegOneIneq (n : Nat) : CPLineq n := ⟨fun _ => 0, -1⟩

/-- Exact 3-step `CP_q` derivation of `0 ≥ -1` from `x_{v₀} ≥ 0` and `-x_{v₀} ≥ -1`. -/
def zeroGeNegOneSteps (q n base : Nat) (v₀ : Fin n) : List (CPFixedDivStep q n) :=
  [.axiomNonneg v₀, .axiomUpper v₀, .add base (base + 1)]

/-- Validity and derived inequality specification of `zeroGeNegOneSteps`. -/
theorem cpFixedDiv_zeroGeNegOne {q n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) (v₀ : Fin n) :
    let ss := zeroGeNegOneSteps q n prev.length v₀
    ss.length = 3 ∧
    cpFixedDivStepsValid q cnf prev ss = true ∧
    (cpFixedDivRun q prev ss).getD (prev.length + 2) (.zero n) = zeroGeNegOneIneq n := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [zeroGeNegOneSteps, cpFixedDivStepsValid, CPFixedDivStep.isValid,
      List.length_append, List.length_singleton, Bool.true_and, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  · simp only [zeroGeNegOneSteps, cpFixedDivRun]
    set p1 := prev ++ [spBoxNonneg v₀]
    set p2 := p1 ++ [spBoxUpper v₀]
    have hidx : prev.length + 2 = p2.length := by
      simp only [p2, p1, List.length_append, List.length_singleton]
    change (p2 ++ [(CPFixedDivStep.add (q := q) prev.length (prev.length + 1)).ineq p2]).getD
      (prev.length + 2) (.zero n) = zeroGeNegOneIneq n
    rw [hidx, list_getD_append_right_eq]
    dsimp only [CPFixedDivStep.ineq]
    have h0 : p2.getD prev.length (.zero n) = spBoxNonneg v₀ := by
      have hlt : prev.length < p1.length := by simp [p1]
      dsimp only [p2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [← List.getD_eq_getElem?_getD]
      exact list_getD_append_right_eq prev (spBoxNonneg v₀) (.zero n)
    have h1 : p2.getD (prev.length + 1) (.zero n) = spBoxUpper v₀ := by
      have hlen : prev.length + 1 = p1.length := by simp [p1]
      dsimp only [p2]
      rw [hlen]
      exact list_getD_append_right_eq p1 (spBoxUpper v₀) (.zero n)
    rw [h0, h1]
    apply cplineq_ext
    · intro w
      dsimp only [CPLineq.add, spBoxNonneg, spBoxUpper, zeroGeNegOneIneq]
      cases (w == v₀) <;> rfl
    · rfl

/-- Two-step RHS weakening gadget in `CP_q`: given line `idx` (`∑ a_v x_v ≥ b`) and `idxNeg1`
(`0 ≥ -1`), derives `∑ a_v x_v ≥ b - δ` in 2 steps. -/
def weakenRhsSteps (q n base idx idxNeg1 δ : Nat) : List (CPFixedDivStep q n) :=
  [.scale δ idxNeg1, .add idx base]

/-- Validity and derived inequality specification of `weakenRhsSteps`. -/
theorem cpFixedDiv_weakenRhs {q n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    {idx idxNeg1 : Nat} (hidx : idx < prev.length) (hneg1 : idxNeg1 < prev.length)
    (hneg1_eq : prev.getD idxNeg1 (.zero n) = zeroGeNegOneIneq n) (δ : Nat) :
    let ss := weakenRhsSteps q n prev.length idx idxNeg1 δ
    ss.length = 2 ∧
    cpFixedDivStepsValid q cnf prev ss = true ∧
    (cpFixedDivRun q prev ss).getD (prev.length + 1) (.zero n) =
      ⟨(prev.getD idx (.zero n)).coeffs, (prev.getD idx (.zero n)).rhs - (δ : Int)⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [weakenRhsSteps, cpFixedDivStepsValid, CPFixedDivStep.isValid,
      List.length_append, List.length_singleton, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp only [weakenRhsSteps, cpFixedDivRun]
    have hlen : prev.length + 1 =
        (prev ++ [(CPFixedDivStep.scale (q := q) δ idxNeg1).ineq prev]).length := by simp
    rw [hlen, list_getD_append_right_eq]
    dsimp only [CPFixedDivStep.ineq]
    have h0 : (prev ++ [(prev.getD idxNeg1 (.zero n)).scale δ]).getD idx (.zero n) =
        prev.getD idx (.zero n) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
    have h1 : (prev ++ [(prev.getD idxNeg1 (.zero n)).scale δ]).getD prev.length (.zero n) =
        (zeroGeNegOneIneq n).scale δ := by
      rw [list_getD_append_right_eq, hneg1_eq]
    rw [h0, h1]
    apply cplineq_ext
    · intro w; dsimp only [CPLineq.add, CPLineq.scale, zeroGeNegOneIneq]; omega
    · dsimp only [CPLineq.add, CPLineq.scale, zeroGeNegOneIneq]; omega

/-- Three-step per-variable Boolean box adjustment in `CP_q`: adds `δ · x_v ≥ 0` (when `isPos = true`)
or `δ · (-x_v) ≥ -δ` (when `isPos = false`) to line `accIdx`. -/
def boxAdjustVarSteps (q n base accIdx : Nat) (v : Fin n) (isPos : Bool) (δ : Nat) :
    List (CPFixedDivStep q n) :=
  [if isPos then .axiomNonneg v else .axiomUpper v, .scale δ base, .add accIdx (base + 1)]

/-- Exact inequality delta produced by adding `δ` times `x_v ≥ 0` (if `isPos`) or `-x_v ≥ -1`
(if `!isPos`). -/
def boxDeltaIneq {n : Nat} (v : Fin n) (isPos : Bool) (δ : Nat) : CPLineq n :=
  if isPos then (spBoxNonneg v).scale δ else (spBoxUpper v).scale δ

/-- Validity and exact output of `boxAdjustVarSteps`. -/
theorem cpFixedDiv_boxAdjustVar {q n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    {accIdx : Nat} (hacc : accIdx < prev.length) (v : Fin n) (isPos : Bool) (δ : Nat) :
    let ss := boxAdjustVarSteps q n prev.length accIdx v isPos δ
    ss.length = 3 ∧
    cpFixedDivStepsValid q cnf prev ss = true ∧
    (cpFixedDivRun q prev ss).getD (prev.length + 2) (.zero n) =
      (prev.getD accIdx (.zero n)).add (boxDeltaIneq v isPos δ) := by
  refine ⟨rfl, ?_, ?_⟩
  · cases isPos <;>
    · simp only [boxAdjustVarSteps, cpFixedDivStepsValid, CPFixedDivStep.isValid,
        List.length_append, List.length_singleton, Bool.true_and, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true]
      exact ⟨by omega, by omega, by omega⟩
  · cases isPos
    · simp only [boxAdjustVarSteps, cpFixedDivRun, boxDeltaIneq, Bool.false_eq_true, ↓reduceIte]
      set p1 := prev ++ [spBoxUpper v]
      set p2 := p1 ++ [(p1.getD prev.length (.zero n)).scale δ]
      have hlen : prev.length + 2 = p2.length := by
        simp only [p2, p1, List.length_append, List.length_singleton]
      change (p2 ++ [(CPFixedDivStep.add (q := q) accIdx (prev.length + 1)).ineq p2]).getD
        (prev.length + 2) (.zero n) = (prev.getD accIdx (.zero n)).add ((spBoxUpper v).scale δ)
      rw [hlen, list_getD_append_right_eq]
      dsimp only [CPFixedDivStep.ineq]
      have h0 : p2.getD accIdx (.zero n) = prev.getD accIdx (.zero n) := by
        have hlt1 : accIdx < p1.length := by simp [p1]; omega
        dsimp only [p2]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1]
        dsimp only [p1]
        simp only [List.getElem?_append_left hacc]
      have h1 : p2.getD (prev.length + 1) (.zero n) = (spBoxUpper v).scale δ := by
        have hl : prev.length + 1 = p1.length := by simp [p1]
        dsimp only [p2]
        rw [hl, list_getD_append_right_eq]
        dsimp only [p1]
        rw [list_getD_append_right_eq]
      exact congrArg₂ CPLineq.add h0 h1
    · simp only [boxAdjustVarSteps, cpFixedDivRun, boxDeltaIneq, ↓reduceIte]
      set p1 := prev ++ [spBoxNonneg v]
      set p2 := p1 ++ [(p1.getD prev.length (.zero n)).scale δ]
      have hlen : prev.length + 2 = p2.length := by
        simp only [p2, p1, List.length_append, List.length_singleton]
      change (p2 ++ [(CPFixedDivStep.add (q := q) accIdx (prev.length + 1)).ineq p2]).getD
        (prev.length + 2) (.zero n) = (prev.getD accIdx (.zero n)).add ((spBoxNonneg v).scale δ)
      rw [hlen, list_getD_append_right_eq]
      dsimp only [CPFixedDivStep.ineq]
      have h0 : p2.getD accIdx (.zero n) = prev.getD accIdx (.zero n) := by
        have hlt1 : accIdx < p1.length := by simp [p1]; omega
        dsimp only [p2]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1]
        dsimp only [p1]
        simp only [List.getElem?_append_left hacc]
      have h1 : p2.getD (prev.length + 1) (.zero n) = (spBoxNonneg v).scale δ := by
        have hl : prev.length + 1 = p1.length := by simp [p1]
        dsimp only [p2]
        rw [hl, list_getD_append_right_eq]
        dsimp only [p1]
        rw [list_getD_append_right_eq]
      exact congrArg₂ CPLineq.add h0 h1

/-- Iterated Boolean-box adjustment across a list of variables `vs`, adding `δ v * x_v ≥ 0` when
`isPos v = true` and `δ v * (-x_v) ≥ -δ v` when `isPos v = false`. -/
def boxAdjustListSteps (q n : Nat) (isPos : Fin n → Bool) (δ : Fin n → Nat) :
    Nat → Nat → List (Fin n) → List (CPFixedDivStep q n)
  | _, _, [] => []
  | base, accIdx, v :: vs =>
      boxAdjustVarSteps q n base accIdx v (isPos v) (δ v) ++
      boxAdjustListSteps q n isPos δ (base + 3) (base + 2) vs

/-- Length of `boxAdjustListSteps` is exactly `3 * vs.length`. -/
@[simp] theorem boxAdjustListSteps_length (q n : Nat) (isPos : Fin n → Bool) (δ : Fin n → Nat) :
    ∀ (base accIdx : Nat) (vs : List (Fin n)),
      (boxAdjustListSteps q n isPos δ base accIdx vs).length = 3 * vs.length
  | _, _, [] => rfl
  | base, accIdx, v :: vs => by
      simp only [boxAdjustListSteps, List.length_append, boxAdjustVarSteps, List.length_cons,
        List.length_nil, boxAdjustListSteps_length q n isPos δ (base + 3) (base + 2) vs]
      omega

/-- Target inequality obtained by folding `boxDeltaIneq v (isPos v) (δ v)` over `vs`. -/
def boxAdjustFold {n : Nat} (isPos : Fin n → Bool) (δ : Fin n → Nat) :
    CPLineq n → List (Fin n) → CPLineq n
  | acc, [] => acc
  | acc, v :: vs => boxAdjustFold isPos δ (acc.add (boxDeltaIneq v (isPos v) (δ v))) vs

/-- Exact coefficient and RHS formula for `boxAdjustFold` over a duplicate-free variable list. -/
theorem boxAdjustFold_spec {n : Nat} (isPos : Fin n → Bool) (δ : Fin n → Nat) :
    ∀ (vs : List (Fin n)) (_hnd : vs.Nodup) (acc : CPLineq n),
      (∀ w : Fin n, (boxAdjustFold isPos δ acc vs).coeffs w =
        acc.coeffs w + (if w ∈ vs then (if isPos w then (δ w : Int) else -(δ w : Int)) else 0)) ∧
      (boxAdjustFold isPos δ acc vs).rhs =
        acc.rhs - intSum vs (fun v => if isPos v then 0 else (δ v : Int))
  | [], _, acc => by
      refine ⟨fun w => by simp [boxAdjustFold], ?_⟩
      simp [boxAdjustFold, intSum_nil]
  | v :: vs, hnd, acc => by
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨hc, hr⟩ := boxAdjustFold_spec isPos δ vs hnd' (acc.add (boxDeltaIneq v (isPos v) (δ v)))
      dsimp only [boxAdjustFold]
      refine ⟨fun w => ?_, ?_⟩
      · rw [hc w]
        dsimp only [CPLineq.add, boxDeltaIneq, CPLineq.scale, spBoxNonneg, spBoxUpper]
        by_cases hwv : w = v
        · subst hwv
          have hmem : w ∈ w :: vs := List.mem_cons_self
          have hbeq : (w == w) = true := decide_eq_true rfl
          cases isPos w <;> simp only [hmem, hnot, hbeq, ↓reduceIte, Bool.false_eq_true] <;> omega
        · have hmem : (w ∈ v :: vs) ↔ (w ∈ vs) := by
            simp only [List.mem_cons, hwv, false_or]
          have hbeq : (w == v) = false := decide_eq_false hwv
          by_cases hws : w ∈ vs
          · have hwv' : w ∈ v :: vs := List.mem_cons_of_mem _ hws
            cases isPos v <;> simp only [hws, hwv', hbeq, ↓reduceIte, Bool.false_eq_true] <;> omega
          · have hwv' : w ∉ v :: vs := fun h => hws (hmem.mp h)
            cases isPos v <;> simp only [hws, hwv', hbeq, ↓reduceIte, Bool.false_eq_true] <;> omega
      · rw [hr, intSum_cons]
        dsimp only [CPLineq.add, boxDeltaIneq, CPLineq.scale, spBoxNonneg, spBoxUpper]
        cases isPos v <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Validity and exact final inequality of `boxAdjustListSteps` over any `vs : List (Fin n)`. -/
theorem cpFixedDiv_boxAdjustList {q n : Nat} (cnf : CNF n) (isPos : Fin n → Bool)
    (δ : Fin n → Nat) :
    ∀ (vs : List (Fin n)) (prev : List (CPLineq n)) (accIdx : Nat),
      accIdx < prev.length →
      let ss := boxAdjustListSteps q n isPos δ prev.length accIdx vs
      let outIdx := if vs = [] then accIdx else prev.length + 3 * vs.length - 1
      cpFixedDivStepsValid q cnf prev ss = true ∧
      outIdx < (cpFixedDivRun q prev ss).length ∧
      (cpFixedDivRun q prev ss).getD outIdx (.zero n) =
        boxAdjustFold isPos δ (prev.getD accIdx (.zero n)) vs := by
  intro vs
  induction vs with
  | nil =>
      intro prev accIdx hacc
      exact ⟨rfl, hacc, rfl⟩
  | cons v vs ih =>
      intro prev accIdx hacc
      obtain ⟨_, hval1, hlast1⟩ := cpFixedDiv_boxAdjustVar (q := q) cnf prev hacc v (isPos v) (δ v)
      set ss1 := boxAdjustVarSteps q n prev.length accIdx v (isPos v) (δ v)
      set run1 := cpFixedDivRun q prev ss1
      have hrun1_len : run1.length = prev.length + 3 := by
        dsimp only [run1, ss1]
        rw [cpFixedDivRun_length]; rfl
      have hacc1 : prev.length + 2 < run1.length := by omega
      have hrec := ih run1 (prev.length + 2) hacc1
      rw [hrun1_len] at hrec
      obtain ⟨hval2, hlt2, hlast2⟩ := hrec
      dsimp only [boxAdjustListSteps, boxAdjustFold]
      rw [cpFixedDivStepsValid_append, cpFixedDivRun_append]
      have hss1_eq : cpFixedDivRun q prev ss1 = run1 := rfl
      rw [hss1_eq]
      have hval : (cpFixedDivStepsValid q cnf prev ss1 &&
          cpFixedDivStepsValid q cnf run1 (boxAdjustListSteps q n isPos δ (prev.length + 3)
            (prev.length + 2) vs)) = true := by
        rw [hval1, hval2]; rfl
      refine ⟨hval, ?_, ?_⟩
      · rw [cpFixedDivRun_length, hrun1_len, boxAdjustListSteps_length]
        simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons]
        omega
      · cases vs with
        | nil =>
            simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons, List.length_nil]
            have hidx_eq : prev.length + 3 * 1 - 1 = prev.length + 2 := by omega
            rw [hidx_eq]
            dsimp only [boxAdjustListSteps, cpFixedDivRun]
            exact hlast1
        | cons v₂ vs₂ =>
            simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons] at hlast2 ⊢
            have hidx_eq : prev.length + 3 * (vs₂.length + 1 + 1) - 1 =
                prev.length + 3 + 3 * (vs₂.length + 1) - 1 := by omega
            rw [hidx_eq, hlast2, hlast1]

/-! ## Section 4: Cutting Planes with Limited Threshold Extension (`CPLE⁺`) & `PTK` -/

/-- A single threshold-indicator extension definition introducing fresh variable `m` over prior
variables `Fin m`: defines `x_m ↔ (∑_{i < m} a_i x_i ≥ rhs)` with strict slack `slack > |lhs - rhs|`,
yielding the two linear inequalities `slack · x_m - ∑ a_i x_i ≥ 1 - rhs` and
`-slack · x_m + ∑ a_i x_i ≥ rhs - slack`. -/
structure CPThresholdExtDef (m : Nat) where
  ineq : CPLineq m
  slack : Nat
  slack_ge : cplineqUnaryWeight ineq + 1 ≤ slack

/-- Evaluate the Boolean value assigned to the fresh extension variable defined by `d`. -/
def CPThresholdExtDef.evalBit {m : Nat} (d : CPThresholdExtDef m) (a : Assignment m) : Bool :=
  d.ineq.eval a

/-- Lift an inequality from `Fin m` to `Fin (m + 1)` (setting coefficient `0` on the new variable
`Fin.last m`). -/
def liftCPLineq {m : Nat} (l : CPLineq m) : CPLineq (m + 1) where
  coeffs := fun v => if hv : v.val < m then l.coeffs ⟨v.val, hv⟩ else 0
  rhs := l.rhs

/-- First defining inequality of threshold extension `d`: `slack · x_m - ∑ a_i x_i ≥ 1 - rhs`,
enforcing `(∑ a_i x_i ≥ rhs) → x_m = 1`. -/
def CPThresholdExtDef.upperIneq {m : Nat} (d : CPThresholdExtDef m) : CPLineq (m + 1) where
  coeffs := fun v => if hv : v.val < m then -d.ineq.coeffs ⟨v.val, hv⟩ else (d.slack : Int)
  rhs := 1 - d.ineq.rhs

/-- Second defining inequality of threshold extension `d`: `-slack · x_m + ∑ a_i x_i ≥ rhs - slack`,
enforcing `x_m = 1 → (∑ a_i x_i ≥ rhs)`. -/
def CPThresholdExtDef.lowerIneq {m : Nat} (d : CPThresholdExtDef m) : CPLineq (m + 1) where
  coeffs := fun v => if hv : v.val < m then d.ineq.coeffs ⟨v.val, hv⟩ else -(d.slack : Int)
  rhs := d.ineq.rhs - (d.slack : Int)

/-- Extend an assignment `a : Assignment m` by one fresh Boolean value `b` at coordinate `m`. -/
def extendAssign {m : Nat} (a : Assignment m) (b : Bool) : Assignment (m + 1) :=
  fun v => if hv : v.val < m then a ⟨v.val, hv⟩ else b

private theorem intSum_finRange_succ {m : Nat} (f : Fin (m + 1) → Int) :
    intSum (List.finRange (m + 1)) f =
      f ⟨m, Nat.lt_succ_self m⟩ + intSum (List.finRange m) (fun i => f i.castSucc) := by
  induction m with
  | zero =>
      simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, intSum_cons, intSum_nil,
        Int.add_zero]
      rfl
  | succ k ih =>
      rw [List.finRange_succ, intSum_cons]
      have hmap : intSum ((List.finRange (k + 1)).map Fin.succ) f =
          intSum (List.finRange (k + 1)) (fun i => f i.succ) := intSum_map _ _ _
      rw [hmap, ih (fun i => f i.succ)]
      rw [List.finRange_succ, intSum_cons, intSum_map]
      have hcast0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
      have hlast : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) =
          (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ := rfl
      have hcongr : intSum (List.finRange k) (fun i => f i.castSucc.succ) =
          intSum (List.finRange k) (fun i => f i.succ.castSucc) :=
        intSum_congr fun i _ => rfl
      rw [hcast0, hlast, hcongr]
      omega

private theorem cplineq_lhs_abs_le_unaryWeight {m : Nat} (l : CPLineq m) (a : Assignment m) :
    (l.lhs a).natAbs + l.rhs.natAbs + 1 ≤ cplineqUnaryWeight l := by
  have hsum : (l.lhs a).natAbs ≤
      (List.finRange m).foldl (fun acc v => acc + (l.coeffs v).natAbs) 0 := by
    dsimp only [CPLineq.lhs]
    suffices h : ∀ (vs : List (Fin m)) (init : Nat),
        init + (intSum vs (fun i => if a i then l.coeffs i else 0)).natAbs ≤
          vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) init by
      simpa only [Nat.zero_add] using h (List.finRange m) 0
    intro vs init
    induction vs generalizing init with
    | nil => simp [intSum_nil]
    | cons v vs ih =>
        simp only [intSum_cons, List.foldl_cons]
        have htri := Int.natAbs_add_le (if a v then l.coeffs v else 0)
          (intSum vs (fun i => if a i then l.coeffs i else 0))
        have hv : (if a v then l.coeffs v else 0).natAbs ≤ (l.coeffs v).natAbs := by
          cases a v <;> simp
        have hrec := ih (init + (l.coeffs v).natAbs)
        omega
  have hw : cplineqUnaryWeight l = (l.rhs.natAbs + 1) +
      (List.finRange m).foldl (fun acc v => acc + (l.coeffs v).natAbs) 0 := by
    dsimp only [cplineqUnaryWeight]
    simpa only [Nat.add_zero] using
      foldl_add_shift (fun v : Fin m => (l.coeffs v).natAbs) (List.finRange m) (l.rhs.natAbs + 1) 0
  omega

/-- **Soundness of a Threshold-Indicator Extension (`cpThresholdExtDef_sound`):**
Extending `a : Assignment m` with `b := d.evalBit a` satisfies both `d.upperIneq` and `d.lowerIneq`,
and preserves the evaluation of every lifted inequality. -/
theorem cpThresholdExtDef_sound {m : Nat} (d : CPThresholdExtDef m) (a : Assignment m) :
    let a' := extendAssign a (d.evalBit a)
    d.upperIneq.eval a' = true ∧
    d.lowerIneq.eval a' = true ∧
    ∀ l : CPLineq m, (liftCPLineq l).eval a' = l.eval a := by
  intro a'
  have hlhs_lift : ∀ l : CPLineq m, (liftCPLineq l).lhs a' = l.lhs a := by
    intro l
    dsimp only [CPLineq.lhs]
    rw [intSum_finRange_succ]
    have hlast : (if a' ⟨m, Nat.lt_succ_self m⟩ then (liftCPLineq l).coeffs ⟨m, Nat.lt_succ_self m⟩ else 0) = 0 := by
      dsimp only [liftCPLineq]
      have hlt : ¬ (m < m) := Nat.lt_irrefl m
      cases a' ⟨m, Nat.lt_succ_self m⟩ <;> simp [hlt]
    rw [hlast, Int.zero_add]
    refine intSum_congr fun i _ => ?_
    dsimp only [a', extendAssign, liftCPLineq]
    simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
  have hlhs_upper : d.upperIneq.lhs a' =
      (if d.evalBit a then (d.slack : Int) else 0) - d.ineq.lhs a := by
    have hsplit : d.upperIneq.lhs a' =
        (if a' ⟨m, Nat.lt_succ_self m⟩ then d.upperIneq.coeffs ⟨m, Nat.lt_succ_self m⟩ else 0) +
        intSum (List.finRange m)
          (fun i => if a' i.castSucc then d.upperIneq.coeffs i.castSucc else 0) :=
      intSum_finRange_succ _
    have hlast : (if a' ⟨m, Nat.lt_succ_self m⟩ then d.upperIneq.coeffs ⟨m, Nat.lt_succ_self m⟩ else 0) =
        if d.evalBit a then (d.slack : Int) else 0 := by
      dsimp only [a', extendAssign, CPThresholdExtDef.upperIneq]
      have hlt : ¬ (m < m) := Nat.lt_irrefl m
      simp only [hlt, ↓reduceDIte]
    have hrest : intSum (List.finRange m)
        (fun i => if a' i.castSucc then d.upperIneq.coeffs i.castSucc else 0) =
        -d.ineq.lhs a := by
      dsimp only [CPLineq.lhs]
      rw [← intSum_neg]
      refine intSum_congr fun i _ => ?_
      dsimp only [a', extendAssign, CPThresholdExtDef.upperIneq]
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
      cases a i <;> rfl
    rw [hsplit, hlast, hrest]; omega
  have hlhs_lower : d.lowerIneq.lhs a' =
      (if d.evalBit a then -(d.slack : Int) else 0) + d.ineq.lhs a := by
    have hsplit : d.lowerIneq.lhs a' =
        (if a' ⟨m, Nat.lt_succ_self m⟩ then d.lowerIneq.coeffs ⟨m, Nat.lt_succ_self m⟩ else 0) +
        intSum (List.finRange m)
          (fun i => if a' i.castSucc then d.lowerIneq.coeffs i.castSucc else 0) :=
      intSum_finRange_succ _
    have hlast : (if a' ⟨m, Nat.lt_succ_self m⟩ then d.lowerIneq.coeffs ⟨m, Nat.lt_succ_self m⟩ else 0) =
        if d.evalBit a then -(d.slack : Int) else 0 := by
      dsimp only [a', extendAssign, CPThresholdExtDef.lowerIneq]
      have hlt : ¬ (m < m) := Nat.lt_irrefl m
      simp only [hlt, ↓reduceDIte]
    have hrest : intSum (List.finRange m)
        (fun i => if a' i.castSucc then d.lowerIneq.coeffs i.castSucc else 0) =
        d.ineq.lhs a := by
      dsimp only [CPLineq.lhs]
      refine intSum_congr fun i _ => ?_
      dsimp only [a', extendAssign, CPThresholdExtDef.lowerIneq]
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
    rw [hsplit, hlast, hrest]
  have hbound := cplineq_lhs_abs_le_unaryWeight d.ineq a
  have hslack := d.slack_ge
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [CPLineq.eval_eq_true_iff, hlhs_upper]
    dsimp only [CPThresholdExtDef.upperIneq]
    cases hbit : d.evalBit a with
    | true =>
        simp only [↓reduceIte]
        have h1 : d.ineq.lhs a ≤ (d.ineq.lhs a).natAbs := Int.le_natAbs
        have h2 : -(d.ineq.rhs.natAbs : Int) ≤ d.ineq.rhs := by omega
        omega
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot : ¬ (d.ineq.rhs ≤ d.ineq.lhs a) := by
          intro hle
          have hev : d.evalBit a = true := (CPLineq.eval_eq_true_iff d.ineq a).mpr hle
          rw [hbit] at hev; cases hev
        omega
  · rw [CPLineq.eval_eq_true_iff, hlhs_lower]
    dsimp only [CPThresholdExtDef.lowerIneq]
    cases hbit : d.evalBit a with
    | true =>
        simp only [↓reduceIte]
        have hle := (CPLineq.eval_eq_true_iff d.ineq a).mp hbit
        omega
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : -((d.ineq.lhs a).natAbs : Int) ≤ d.ineq.lhs a := by omega
        have h2 : d.ineq.rhs ≤ (d.ineq.rhs.natAbs : Int) := Int.le_natAbs
        omega
  · dsimp only [CPLineq.eval]
    rw [hlhs_lift l]; rfl

/-- A telescope of `e` sequential threshold-indicator extensions starting at `n` variables,
yielding `n + e` total variables and `2 * e` extension-defining linear inequalities. -/
inductive CPExtTelescope (n : Nat) : Nat → Type where
  | nil : CPExtTelescope n 0
  | snoc {e : Nat} (prev : CPExtTelescope n e) (d : CPThresholdExtDef (n + e)) :
      CPExtTelescope n (e + 1)

/-- Lift a `CPLineq n` across `e` fresh extension variables to `CPLineq (n + e)`. -/
def liftCPLineqN {n : Nat} : ∀ (e : Nat), CPLineq n → CPLineq (n + e)
  | 0, l => l
  | e + 1, l => liftCPLineq (liftCPLineqN e l)

/-- Collect all `2 * e` lifted defining inequalities of a `CPExtTelescope n e` in `Fin (n + e)`. -/
def CPExtTelescope.axioms {n : Nat} : ∀ {e : Nat}, CPExtTelescope n e → List (CPLineq (n + e))
  | 0, .nil => []
  | _ + 1, .snoc prev d => prev.axioms.map liftCPLineq ++ [d.upperIneq, d.lowerIneq]

/-- Extend an assignment `a : Assignment n` sequentially through a `CPExtTelescope n e`. -/
def CPExtTelescope.extendAssign {n : Nat} :
    ∀ {e : Nat}, CPExtTelescope n e → Assignment n → Assignment (n + e)
  | 0, .nil, a => a
  | _ + 1, .snoc prev d, a =>
      let aPrev := prev.extendAssign a
      PNP.CuttingPlanesFixedDivisorCore.extendAssign aPrev (d.evalBit aPrev)

/-- Every defining inequality in `tel.axioms` and every lifted inequality satisfies exact
preservation under `tel.extendAssign a`. -/
theorem CPExtTelescope.sound {n : Nat} :
    ∀ {e : Nat} (tel : CPExtTelescope n e) (a : Assignment n),
      (∀ l ∈ tel.axioms, l.eval (tel.extendAssign a) = true) ∧
      (∀ l : CPLineq n, (liftCPLineqN e l).eval (tel.extendAssign a) = l.eval a)
  | 0, .nil, _ => ⟨(fun _ h => nomatch h), fun _ => rfl⟩
  | _ + 1, .snoc prev d, a => by
      obtain ⟨hax, hlift⟩ := prev.sound a
      obtain ⟨hu, hl, hstep⟩ := cpThresholdExtDef_sound d (prev.extendAssign a)
      have hext : (prev.snoc d).extendAssign a =
          PNP.CuttingPlanesFixedDivisorCore.extendAssign
            (prev.extendAssign a) (d.evalBit (prev.extendAssign a)) := rfl
      refine ⟨fun l hmem => ?_, fun l => ?_⟩
      · simp only [CPExtTelescope.axioms, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rw [hext]
        rcases hmem with ⟨l₀, hl₀, rfl⟩ | rfl | rfl
        · rw [hstep l₀]; exact hax l₀ hl₀
        · exact hu
        · exact hl
      · dsimp only [liftCPLineqN]
        rw [hext, hstep (liftCPLineqN _ l), hlift l]

/-- Step of Cutting Planes with Limited Threshold Extension (`CPLE⁺`) over `n` base variables and
`e` extension variables. -/
inductive CPLEPlusStep (n e : Nat) where
  | axiomNonneg (v : Fin (n + e))
  | axiomUpper (v : Fin (n + e))
  | axiomClause (c : Clause n)
  | axiomExt (l : CPLineq (n + e))
  | add (i j : Nat)
  | scale (k : Nat) (i : Nat)
  | div (d : Nat) (i : Nat)

/-- Derived inequality of a `CPLEPlusStep n e`. -/
def CPLEPlusStep.ineq {n e : Nat} (prev : List (CPLineq (n + e))) :
    CPLEPlusStep n e → CPLineq (n + e)
  | .axiomNonneg v => spBoxNonneg v
  | .axiomUpper v => spBoxUpper v
  | .axiomClause c => liftCPLineqN e (clauseToCPLineq c)
  | .axiomExt l => l
  | .add i j => (prev.getD i (.zero (n + e))).add (prev.getD j (.zero (n + e)))
  | .scale k i => (prev.getD i (.zero (n + e))).scale k
  | .div d i => (prev.getD i (.zero (n + e))).div d

/-- Decidable check that `l` belongs to a list of `CPLineq`s via `cplineqBeq`. -/
def ineqMemBool {m : Nat} (l : CPLineq m) (ls : List (CPLineq m)) : Bool :=
  ls.any (fun l' => cplineqBeq l l')

/-- Validity checker for a single `CPLEPlusStep n e`. -/
def CPLEPlusStep.isValid {n e : Nat} (cnf : CNF n) (extAx : List (CPLineq (n + e)))
    (prev : List (CPLineq (n + e))) : CPLEPlusStep n e → Bool
  | .axiomNonneg _ => true
  | .axiomUpper _ => true
  | .axiomClause c => decide (c ∈ cnf)
  | .axiomExt l => ineqMemBool l extAx
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .scale _ i => decide (i < prev.length)
  | .div d i =>
      decide (i < prev.length) && decide (0 < d) &&
      (List.finRange (n + e)).all (fun v => (prev.getD i (.zero (n + e))).coeffs v % (d : Int) == 0)

/-- Execute a list of `CPLEPlusStep n e`. -/
def cplePlusRun {n e : Nat} (prev : List (CPLineq (n + e))) :
    List (CPLEPlusStep n e) → List (CPLineq (n + e))
  | [] => prev
  | s :: ss => cplePlusRun (prev ++ [s.ineq prev]) ss

/-- Sequential validity checker for `CPLEPlusStep n e`. -/
def cplePlusStepsValid {n e : Nat} (cnf : CNF n) (extAx : List (CPLineq (n + e)))
    (prev : List (CPLineq (n + e))) : List (CPLEPlusStep n e) → Bool
  | [] => true
  | s :: ss =>
      s.isValid cnf extAx prev && cplePlusStepsValid cnf extAx (prev ++ [s.ineq prev]) ss

/-- A Cutting Planes with Limited Threshold Extension (`CPLE⁺`) refutation of `cnf`. -/
structure CPLEPlusProof {n : Nat} (cnf : CNF n) where
  numExt : Nat
  telescope : CPExtTelescope n numExt
  steps : List (CPLEPlusStep n numExt)
  valid : cplePlusStepsValid cnf telescope.axioms [] steps = true
  nonempty : steps ≠ []
  last_contra :
    ((cplePlusRun [] steps).getD (steps.length - 1) (.zero (n + numExt))).isContradiction = true

/-- Line-count size of a `CPLEPlusProof` (`numExt + steps.length`). -/
def CPLEPlusProof.size {n : Nat} {cnf : CNF n} (π : CPLEPlusProof cnf) : Nat :=
  π.numExt + π.steps.length

private theorem cplePlusRun_length {n e : Nat} (prev : List (CPLineq (n + e)))
    (ss : List (CPLEPlusStep n e)) :
    (cplePlusRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [cplePlusRun, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem cplePlusStep_sound {n e : Nat} {cnf : CNF n} {tel : CPExtTelescope n e}
    {prev : List (CPLineq (n + e))} {s : CPLEPlusStep n e}
    (hv : s.isValid cnf tel.axioms prev = true) {a : Assignment n} (ha : cnf.eval a = true)
    (hprev : ∀ i < prev.length, (prev.getD i (.zero (n + e))).eval (tel.extendAssign a) = true) :
    (s.ineq prev).eval (tel.extendAssign a) = true := by
  obtain ⟨hax, hlift⟩ := tel.sound a
  cases s with
  | axiomNonneg v => exact spBoxNonneg_eval v _
  | axiomUpper v => exact spBoxUpper_eval v _
  | axiomClause c =>
      dsimp only [CPLEPlusStep.ineq]
      rw [hlift (clauseToCPLineq c)]
      exact clauseToCPLineq_sound c a ((CNF.eval_eq_true_iff cnf a).mp ha c (of_decide_eq_true hv))
  | axiomExt l =>
      dsimp only [CPLEPlusStep.isValid, ineqMemBool] at hv
      obtain ⟨l', hl'mem, hbeq⟩ := List.any_eq_true.mp hv
      have heq : l = l' := cplineqBeq_eq hbeq
      rw [heq]; exact hax l' hl'mem
  | add i j =>
      simp only [CPLEPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact CPLineq.add_sound (hprev i hv.1) (hprev j hv.2)
  | scale k i =>
      exact CPLineq.scale_sound k (hprev i (of_decide_eq_true hv))
  | div d i =>
      simp only [CPLEPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hv
      exact CPLineq.div_sound hv.1.2 hv.2 (hprev i hv.1.1)

/-- **Choice-Free Semantic Soundness of `CPLE⁺` (`[propext, Quot.sound]`):**
Every CNF admitting a `CPLEPlusProof` is unsatisfiable. -/
theorem cplePlus_sound {n : Nat} {cnf : CNF n} (π : CPLEPlusProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hinv : ∀ (ss : List (CPLEPlusStep n π.numExt)) (prev : List (CPLineq (n + π.numExt))),
          cplePlusStepsValid cnf π.telescope.axioms prev ss = true →
          (∀ i < prev.length, (prev.getD i (.zero _)).eval (π.telescope.extendAssign a) = true) →
          ∀ i < (cplePlusRun prev ss).length,
            ((cplePlusRun prev ss).getD i (.zero _)).eval (π.telescope.extendAssign a) = true := by
        intro ss
        induction ss with
        | nil => intro prev _ hprev i hi; exact hprev i hi
        | cons s ss ih =>
            intro prev hval hprev i hi
            simp only [cplePlusStepsValid, Bool.and_eq_true] at hval
            apply ih (prev ++ [s.ineq prev]) hval.2 _ i hi
            intro k hk
            rw [List.length_append, List.length_singleton] at hk
            by_cases hlt : k < prev.length
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              exact hprev k hlt
            · have heq : k = prev.length := by omega
              subst heq
              rw [list_getD_append_right_eq]
              exact cplePlusStep_sound hval.1 ha hprev
      have hall := hinv π.steps [] π.valid (fun _ h => nomatch h)
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (cplePlusRun [] π.steps).length := by
        rw [cplePlusRun_length, List.length_nil, Nat.zero_add]; omega
      have hev := hall (π.steps.length - 1) hlt
      have hcontra := CPLineq.isContradiction_unsat π.last_contra (π.telescope.extendAssign a)
      rw [hev] at hcontra; cases hcontra

/-- Line-count `CPLE⁺` packaged as a `CNFProofSystem`. -/
def cplePlusLineSystem : CNFProofSystem where
  Proof := fun cnf => CPLEPlusProof cnf
  size := fun π => π.size
  sound := fun π => cplePlus_sound π

/-- Direct zero-extension embedding of any `CPStep n` into `CPLEPlusStep n 0`. -/
def cpStepToCPLEPlus {n : Nat} : CPStep n → CPLEPlusStep n 0
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomClause c => .axiomClause c
  | .add i j => .add i j
  | .scale k i => .scale k i
  | .div d i => .div d i

/-- **`CPLE⁺` polynomially simulates `CP` (`CP ≤_p CPLE⁺`) with zero overhead.** -/
theorem cplePlus_p_simulates_cp : PSimulates cplePlusLineSystem cuttingPlanesSystem := by
  refine ⟨1, 1, fun {n cnf} (π : CPProof cnf) => ?_⟩
  have hrun : ∀ (prev : List (CPLineq (n + 0))) (ss : List (CPStep n)),
      cplePlusRun (e := 0) prev (ss.map cpStepToCPLEPlus) = cpRun prev ss := by
    intro prev ss
    induction ss generalizing prev with
    | nil => rfl
    | cons s ss ih =>
        simp only [List.map_cons, cplePlusRun, cpRun]
        have hineq : (cpStepToCPLEPlus s).ineq prev = s.ineq prev := by
          cases s <;> rfl
        rw [hineq, ih]
  have hval : ∀ (prev : List (CPLineq (n + 0))) (ss : List (CPStep n)),
      cpStepsValid cnf prev ss = true →
      cplePlusStepsValid (e := 0) cnf [] prev (ss.map cpStepToCPLEPlus) = true := by
    intro prev ss
    induction ss generalizing prev with
    | nil => intro _; rfl
    | cons s ss ih =>
        intro hv
        simp only [cpStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, cplePlusStepsValid, Bool.and_eq_true]
        have hineq : (cpStepToCPLEPlus s).ineq prev = s.ineq prev := by cases s <;> rfl
        have hsv : (cpStepToCPLEPlus s).isValid cnf [] prev = true := by
          cases s <;> exact hv.1
        rw [hineq]
        exact ⟨hsv, ih _ hv.2⟩
  refine ⟨⟨0, .nil, π.steps.map cpStepToCPLEPlus, hval [] π.steps π.valid,
    fun h => π.nonempty (List.map_eq_nil_iff.mp h), ?_⟩, ?_⟩
  · rw [hrun, List.length_map]; exact π.last_contra
  · dsimp only [cplePlusLineSystem, cuttingPlanesSystem, CPLEPlusProof.size, CPProof.size]
    rw [List.length_map, Nat.one_mul, Nat.pow_one]; omega

/-- **`CPLE⁺` polynomially simulates `CP_q` for every `q ≥ 2`.** -/
theorem cplePlus_p_simulates_cpFixedDiv (q : Nat) :
    PSimulates cplePlusLineSystem (cpFixedDivLineSystem q) :=
  PSimulates.trans cplePlus_p_simulates_cp (cpLine_p_simulates_cpFixedDivLine q)

/-- Tseitin NOT extension `y ↔ ¬x_v` realized as a `CPThresholdExtDef m` (`-x_v ≥ 0`, slack `3`). -/
def extDefNot {m : Nat} (v : Fin m) : CPThresholdExtDef m where
  ineq := ⟨fun w => if w == v then -1 else 0, 0⟩
  slack := 3
  slack_ge := by
    dsimp only [cplineqUnaryWeight]
    have hsum : ∀ (vs : List (Fin m)) (init : Nat), vs.Nodup →
        vs.foldl (fun acc w => acc + (if w == v then (-1 : Int) else 0).natAbs) init ≤ init + 1 := by
      intro vs init hnd
      induction vs generalizing init with
      | nil => simp
      | cons u us ih =>
          obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.foldl_cons]
          by_cases huv : u = v
          · subst huv
            have hbeq : (u == u) = true := decide_eq_true rfl
            simp only [hbeq, ↓reduceIte]
            have hzero : ∀ (ws : List (Fin m)) (j : Nat), u ∉ ws →
                ws.foldl (fun acc w => acc + (if w == u then (-1 : Int) else 0).natAbs) j = j := by
              intro ws j hu
              induction ws generalizing j with
              | nil => rfl
              | cons z zs ihz =>
                  simp only [List.foldl_cons]
                  have hne : z ≠ u := fun heq => hu (heq ▸ List.mem_cons_self)
                  have hbf : (z == u) = false := decide_eq_false hne
                  simp only [hbf, ↓reduceIte, Bool.false_eq_true]
                  exact ihz j (fun h => hu (List.mem_cons_of_mem _ h))
            rw [hzero us _ hnot]; rfl
          · have hbf : (u == v) = false := decide_eq_false huv
            simp only [hbf, ↓reduceIte, Bool.false_eq_true]
            exact ih init hnd'
    have h1 := hsum (List.finRange m) 1 (List.nodup_finRange m)
    exact Nat.succ_le_succ h1

/-- Tseitin AND extension `y ↔ (x_u ∧ x_v)` realized as a `CPThresholdExtDef m`
(`x_u + x_v ≥ 2`, slack `6`). -/
def extDefAnd {m : Nat} (u v : Fin m) : CPThresholdExtDef m where
  ineq := ⟨fun w => (if w == u then 1 else 0) + (if w == v then 1 else 0), 2⟩
  slack := 6
  slack_ge := by
    dsimp only [cplineqUnaryWeight]
    have hbound : (List.finRange m).foldl (fun acc w =>
        acc + ((if w == u then (1 : Int) else 0) + (if w == v then 1 else 0)).natAbs) 3 ≤ 5 := by
      have hsplit : (List.finRange m).foldl (fun acc w =>
          acc + ((if w == u then (1 : Int) else 0) + (if w == v then 1 else 0)).natAbs) 3 ≤
          (List.finRange m).foldl (fun acc w =>
            acc + ((if w == u then (1 : Int) else 0).natAbs +
              (if w == v then (1 : Int) else 0).natAbs)) (3 + 0) :=
        foldl_add_mono (fun w => Int.natAbs_add_le _ _) (List.finRange m) (Nat.le_refl 3)
      rw [foldl_add_add] at hsplit
      have hsingle : ∀ (x : Fin m) (vs : List (Fin m)) (init : Nat), vs.Nodup →
          vs.foldl (fun acc w => acc + (if w == x then (1 : Int) else 0).natAbs) init ≤ init + 1 := by
        intro x vs init hnd
        induction vs generalizing init with
        | nil => simp
        | cons z zs ih =>
            obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
            simp only [List.foldl_cons]
            by_cases hzx : z = x
            · subst hzx
              have hbt : (z == z) = true := decide_eq_true rfl
              simp only [hbt, ↓reduceIte]
              have hzero : ∀ (ws : List (Fin m)) (j : Nat), z ∉ ws →
                  ws.foldl (fun acc w => acc + (if w == z then (1 : Int) else 0).natAbs) j = j := by
                intro ws j hz
                induction ws generalizing j with
                | nil => rfl
                | cons y ys ihy =>
                    simp only [List.foldl_cons]
                    have hne : y ≠ z := fun h => hz (h ▸ List.mem_cons_self)
                    have hbf : (y == z) = false := decide_eq_false hne
                    simp only [hbf, ↓reduceIte, Bool.false_eq_true]
                    exact ihy j (fun h => hz (List.mem_cons_of_mem _ h))
              rw [hzero zs _ hnot]; rfl
            · have hbf : (z == x) = false := decide_eq_false hzx
              simp only [hbf, ↓reduceIte, Bool.false_eq_true]
              exact ih init hnd'
      have hu := hsingle u (List.finRange m) 3 (List.nodup_finRange m)
      have hv := hsingle v (List.finRange m) 0 (List.nodup_finRange m)
      omega
    exact Nat.succ_le_succ hbound

/-- Tseitin OR extension `y ↔ (x_u ∨ x_v)` realized as a `CPThresholdExtDef m`
(`x_u + x_v ≥ 1`, slack `5`). -/
def extDefOr {m : Nat} (u v : Fin m) : CPThresholdExtDef m where
  ineq := ⟨fun w => (if w == u then 1 else 0) + (if w == v then 1 else 0), 1⟩
  slack := 5
  slack_ge := by
    have h := (extDefAnd u v).slack_ge
    dsimp only [extDefAnd, cplineqUnaryWeight] at h ⊢
    have h3 : (2 : Int).natAbs + 1 = 1 + 2 := rfl
    have h2 : (1 : Int).natAbs + 1 = 2 := rfl
    rw [h3] at h
    rw [h2]
    have hsh := foldl_add_shift
      (fun w : Fin m => ((if w == u then (1 : Int) else 0) + (if w == v then 1 else 0)).natAbs)
      (List.finRange m) 1 2
    rw [hsh] at h
    omega

/-- Unbounded-depth Propositional Threshold Logic (`PTK`) refutation of `cnf`: a Gentzen `PKT`
threshold-sequent refutation at arbitrary finite alternation depth `depth : Nat`. -/
structure PTKRefutation {n : Nat} (cnf : CNF n) where
  depth : Nat
  ref : PKTRefutation cnf depth

/-- Symbol size of a `PTKRefutation`. -/
def PTKRefutation.symbolSize {n : Nat} {cnf : CNF n} (π : PTKRefutation cnf) : Nat :=
  π.ref.symbolSize

/-- **Choice-Free Soundness of Propositional Threshold Logic `PTK` (`[propext, Quot.sound]`):**
Every CNF admitting a `PTKRefutation` is unsatisfiable. -/
theorem ptk_sound {n : Nat} {cnf : CNF n} (π : PTKRefutation cnf) : cnf.Unsatisfiable :=
  pkt_refutation_sound π.ref

/-- Propositional Threshold Logic (`PTK`) packaged as a `CNFProofSystem`. -/
def ptkSystem : CNFProofSystem where
  Proof := fun cnf => PTKRefutation cnf
  size := fun π => π.symbolSize
  sound := fun π => ptk_sound π

/-- `PTK` polynomially simulates depth-`d` `TC⁰`-Frege for every `d` with zero overhead. -/
theorem ptk_p_simulates_tc0_frege (d : Nat) : PSimulates ptkSystem (tc0PKFregeSystem d) := by
  refine ⟨1, 1, fun π => ⟨⟨d, π⟩, ?_⟩⟩
  show π.symbolSize ≤ 1 * (π.symbolSize + _ + _ + 2) ^ 1
  rw [Nat.one_mul, Nat.pow_one]; omega

/-- `PTK` polynomially simulates unary-weight Cutting Planes `CP*` (`CP* ≤_p TC⁰-Frege_1 ≤_p PTK`). -/
theorem ptk_p_simulates_unaryCPWeight : PSimulates ptkSystem unaryCPWeightSystem :=
  PSimulates.trans (ptk_p_simulates_tc0_frege 1) (tc0_frege_p_simulates_unaryCPWeight (Nat.le_refl 1))

end PNP.CuttingPlanesFixedDivisorCore
