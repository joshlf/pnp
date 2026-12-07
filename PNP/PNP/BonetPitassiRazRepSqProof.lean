/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/

import PNP.BonetPitassiRazModExpAdd

/-!
# Repeated-Squaring Frege Verification and Diffie–Hellman Formula Unsatisfiability

This choice-free module proves polynomial-size DAG Frege derivations of repeated-squaring
modular exponentiation and Diffie–Hellman key-agreement consistency for the Bonet–Pitassi–Raz
(2000) and Krajíček–Pudlák (1998) feasible-interpolation barrier:

1. **Compositional Polynomial Proof-Size Ceilings (`Section 1`, choice-free):**
   Establishes `IsPolyBound` (`∃ C d, ∀ k, f k ≤ C * (k + 2) ^ d`) across the carry-save,
   CRT, and binary modular exponentiation hierarchy (`bpr_modExpConst_poly_bounds`).
2. **Polynomial-Size Frege Proofs of Repeated Squaring and Power-of-Power Commutativity
   (`Section 2`, choice-free `[propext, Quot.sound]`):**
   Formalizes MSB-first repeated-squaring verification `repSqSteps` and proves in `poly(k)`
   pure DAG Frege size (`frege_repSq_modExpConst` and `frege_proves_modPow_comm`) that Alice's
   and Bob's repeated-squaring transcripts for `X = g^a mod m`, `Y = g^b mod m`,
   `K_A = Y^a mod m`, and `K_B = X^b mod m` force `K_A = K_B`.
-/

namespace PNP.BonetPitassiRazRepSqProof
open PNP.FregeTreeAndDepth
open PNP.BonetPitassiRazModExpCore
open PNP.BonetPitassiRazCRTModExp
open PNP.BonetPitassiRazModExpProof
open PNP.BonetPitassiRazNumberTheoryCRT
open PNP.BonetPitassiRazModExpCRT
open PNP.BonetPitassiRazSmallPrimes
open PNP.BonetPitassiRazCRTPow
open PNP.BonetPitassiRazCRTRecon
open PNP.BonetPitassiRazModExpLaws
open PNP.BonetPitassiRazModExpAdd

/-! ## Section 1: Compositional Polynomial Proof-Size Ceilings (`IsPolyBound`) -/

/-- Uniform polynomial growth predicate `∃ C d, ∀ k, f k ≤ C * (k + 2) ^ d`. -/
def IsPolyBound (f : Nat → Nat) : Prop :=
  ∃ C d : Nat, ∀ k : Nat, f k ≤ C * (k + 2) ^ d

/-- Constant functions satisfy `IsPolyBound`. -/
theorem isPolyBound_const (c : Nat) : IsPolyBound (fun _ => c) :=
  ⟨c, 0, fun _ => by rw [Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl c⟩

/-- The identity function `fun k => k` satisfies `IsPolyBound`. -/
theorem isPolyBound_id : IsPolyBound (fun k => k) :=
  ⟨1, 1, fun k => by rw [Nat.pow_one, Nat.one_mul]; exact Nat.le_add_right k 2⟩

/-- Pointwise dominance preserves `IsPolyBound`. -/
theorem isPolyBound_mono {f g : Nat → Nat} (hg : IsPolyBound g) (hle : ∀ k, f k ≤ g k) :
    IsPolyBound f :=
  let ⟨C, d, h⟩ := hg
  ⟨C, d, fun k => Nat.le_trans (hle k) (h k)⟩

/-- Pointwise addition preserves `IsPolyBound`. -/
theorem isPolyBound_add {f g : Nat → Nat} (hf : IsPolyBound f) (hg : IsPolyBound g) :
    IsPolyBound (fun k => f k + g k) := by
  rcases hf with ⟨C₁, d₁, h₁⟩
  rcases hg with ⟨C₂, d₂, h₂⟩
  refine ⟨C₁ + C₂, d₁ + d₂, fun k => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_trans (h₁ k) (Nat.mul_le_mul_left C₁
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d₁ d₂))))
    (Nat.le_trans (h₂ k) (Nat.mul_le_mul_left C₂
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left d₂ d₁))))

/-- Pointwise multiplication preserves `IsPolyBound`. -/
theorem isPolyBound_mul {f g : Nat → Nat} (hf : IsPolyBound f) (hg : IsPolyBound g) :
    IsPolyBound (fun k => f k * g k) := by
  rcases hf with ⟨C₁, d₁, h₁⟩
  rcases hg with ⟨C₂, d₂, h₂⟩
  refine ⟨C₁ * C₂, d₁ + d₂, fun k => ?_⟩
  calc f k * g k ≤ (C₁ * (k + 2) ^ d₁) * (C₂ * (k + 2) ^ d₂) := Nat.mul_le_mul (h₁ k) (h₂ k)
    _ = (C₁ * C₂) * ((k + 2) ^ d₁ * (k + 2) ^ d₂) := by
        rw [Nat.mul_assoc C₁, ← Nat.mul_assoc ((k + 2) ^ d₁),
            Nat.mul_comm ((k + 2) ^ d₁) C₂, Nat.mul_assoc C₂, ← Nat.mul_assoc C₁]
    _ = (C₁ * C₂) * (k + 2) ^ (d₁ + d₂) := by rw [← Nat.pow_add]

/-- Raising an `IsPolyBound` function to a constant power `n` preserves `IsPolyBound`. -/
theorem isPolyBound_pow {f : Nat → Nat} (hf : IsPolyBound f) :
    ∀ n : Nat, IsPolyBound (fun k => (f k) ^ n)
  | 0 => isPolyBound_const 1
  | n + 1 => by
      have ih := isPolyBound_pow hf n
      exact isPolyBound_mono (isPolyBound_mul ih hf)
        (fun k => by rw [Nat.pow_succ]; exact Nat.le_refl _)

/-- `bprB` satisfies `IsPolyBound`. -/
theorem isPolyBound_bprB : IsPolyBound bprB := by
  unfold bprB
  exact isPolyBound_add
    (isPolyBound_add (isPolyBound_mul (isPolyBound_const 2) (isPolyBound_pow isPolyBound_id 2))
      (isPolyBound_mul (isPolyBound_const 2) isPolyBound_id))
    (isPolyBound_const 8)

/-- `bprPMax` satisfies `IsPolyBound`. -/
theorem isPolyBound_bprPMax : IsPolyBound bprPMax := by
  unfold bprPMax smallPrimesBound
  exact isPolyBound_mul
    (isPolyBound_mul (isPolyBound_const 2) (isPolyBound_add isPolyBound_bprB (isPolyBound_const 1)))
    (isPolyBound_add isPolyBound_bprB (isPolyBound_const 5))

/-- `bprKp` satisfies `IsPolyBound`. -/
theorem isPolyBound_bprKp : IsPolyBound bprKp := by
  unfold bprKp
  exact isPolyBound_add isPolyBound_bprB (isPolyBound_const 6)

/-- `bprKP` satisfies `IsPolyBound`. -/
theorem isPolyBound_bprKP : IsPolyBound bprKP := by
  unfold bprKP
  exact isPolyBound_add isPolyBound_bprB isPolyBound_bprKp

/-- `bprK` satisfies `IsPolyBound`. -/
theorem isPolyBound_bprK : IsPolyBound bprK := by
  unfold bprK
  exact isPolyBound_add (isPolyBound_mul (isPolyBound_const 2) isPolyBound_bprKp) (isPolyBound_const 2)

/-- `bprKe` satisfies `IsPolyBound`. -/
theorem isPolyBound_bprKe : IsPolyBound bprKe := by
  unfold bprKe
  exact isPolyBound_add
    (isPolyBound_add isPolyBound_bprKp (isPolyBound_mul (isPolyBound_const 2) isPolyBound_id))
    (isPolyBound_const 4)

/-- `bprKM` satisfies `IsPolyBound`. -/
theorem isPolyBound_bprKM : IsPolyBound bprKM := by
  unfold bprKM
  exact isPolyBound_add
    (isPolyBound_add (isPolyBound_add isPolyBound_bprKp isPolyBound_bprKP) isPolyBound_bprB)
    (isPolyBound_const 4)

/-- `bprW` satisfies `IsPolyBound`. -/
theorem isPolyBound_bprW : IsPolyBound bprW := by
  unfold bprW
  exact isPolyBound_mul (isPolyBound_const 16)
    (isPolyBound_add
      (isPolyBound_add (isPolyBound_add isPolyBound_bprKM isPolyBound_bprK) isPolyBound_bprKe)
      (isPolyBound_const 4))

/-- `bprScale ∘ w` satisfies `IsPolyBound`. -/
theorem isPolyBound_bprScale {w : Nat → Nat} (hw : IsPolyBound w) :
    IsPolyBound (fun k => bprScale (w k)) := by
  unfold bprScale
  exact isPolyBound_pow (isPolyBound_add hw (isPolyBound_const 16)) 200

/-- `ruleCost` preserves `IsPolyBound`. -/
theorem isPolyBound_ruleCost {m : Nat → Nat} (hm : IsPolyBound m) :
    IsPolyBound (fun k => ruleCost (m k)) := by
  dsimp only [ruleCost]
  exact isPolyBound_mul (isPolyBound_const (2 * 10 ^ 10)) (isPolyBound_add hm (isPolyBound_const 1))

/-- `addSz` preserves `IsPolyBound`. -/
theorem isPolyBound_addSz {w m : Nat → Nat} (hw : IsPolyBound w) (hm : IsPolyBound m) :
    IsPolyBound (fun k => addSz (w k) (m k)) := by
  dsimp only [addSz]
  exact isPolyBound_mul
    (isPolyBound_mul (isPolyBound_const 16) (isPolyBound_add hw (isPolyBound_const 2)))
    (isPolyBound_add hm (isPolyBound_const 2))

/-- `mulSz` preserves `IsPolyBound`. -/
theorem isPolyBound_mulSz {w m : Nat → Nat} (hw : IsPolyBound w) (hm : IsPolyBound m) :
    IsPolyBound (fun k => mulSz (w k) (m k)) := by
  dsimp only [mulSz]
  exact isPolyBound_mul
    (isPolyBound_mul (isPolyBound_const (4 * (26 * 256 ^ 2)))
      (isPolyBound_pow (isPolyBound_add hw (isPolyBound_const 1)) 17))
    (isPolyBound_add hm (isPolyBound_const 2))

/-- `ruleCost7` preserves `IsPolyBound`. -/
theorem isPolyBound_ruleCost7 {m : Nat → Nat} (hm : IsPolyBound m) :
    IsPolyBound (fun k => ruleCost7 (m k)) := by
  dsimp only [ruleCost7]
  exact isPolyBound_mul (isPolyBound_const (2 * 10 ^ 12)) (isPolyBound_add hm (isPolyBound_const 1))

/-- `csaCarryBound` preserves `IsPolyBound`. -/
theorem isPolyBound_csaCarryBound {w m : Nat → Nat} (hw : IsPolyBound w) (hm : IsPolyBound m) :
    IsPolyBound (fun k => csaCarryBound (w k) (m k)) := by
  dsimp only [csaCarryBound]
  have h1 := isPolyBound_add (isPolyBound_mul (isPolyBound_const 32) hm) (isPolyBound_const 40)
  have h2 := isPolyBound_add (isPolyBound_mul hw h1) (isPolyBound_mul (isPolyBound_const 80) hm)
  exact isPolyBound_add (isPolyBound_mul (isPolyBound_add hw (isPolyBound_const 1))
    (isPolyBound_add h2 (isPolyBound_const 160))) (isPolyBound_const 20)

/-- `vecStep` preserves `IsPolyBound`. -/
theorem isPolyBound_vecStep {w m : Nat → Nat} (hw : IsPolyBound w) (hm : IsPolyBound m) :
    IsPolyBound (fun k => vecStep (w k) (m k)) := by
  dsimp only [vecStep]
  exact isPolyBound_mul (isPolyBound_mul (isPolyBound_const 200) (isPolyBound_add hw (isPolyBound_const 4)))
    (isPolyBound_ruleCost7 (isPolyBound_mul (isPolyBound_const 12) (isPolyBound_csaCarryBound hw hm)))

/-- `sumBound` preserves `IsPolyBound`. -/
theorem isPolyBound_sumBound {w l m : Nat → Nat}
    (hw : IsPolyBound w) (hl : IsPolyBound l) (hm : IsPolyBound m) :
    IsPolyBound (fun k => sumBound (w k) (l k) (m k)) := by
  dsimp only [sumBound]
  have hK := isPolyBound_mul (isPolyBound_mul (isPolyBound_const (256 ^ 4))
    (isPolyBound_pow (isPolyBound_add hl (isPolyBound_const 2)) 16)) (isPolyBound_add hm (isPolyBound_const 2))
  exact isPolyBound_addSz hw (isPolyBound_addSz hw (isPolyBound_add (isPolyBound_mul (isPolyBound_const 10) hK)
    (isPolyBound_const 15)))

/-- `sumStep` preserves `IsPolyBound`. -/
theorem isPolyBound_sumStep {w l m : Nat → Nat}
    (hw : IsPolyBound w) (hl : IsPolyBound l) (hm : IsPolyBound m) :
    IsPolyBound (fun k => sumStep (w k) (l k) (m k)) := by
  dsimp only [sumStep]
  have hK := isPolyBound_mul (isPolyBound_mul (isPolyBound_const (256 ^ 4))
    (isPolyBound_pow (isPolyBound_add hl (isPolyBound_const 2)) 16)) (isPolyBound_add hm (isPolyBound_const 2))
  exact isPolyBound_mul (isPolyBound_mul (isPolyBound_add hl (isPolyBound_const 4))
    (isPolyBound_mul (isPolyBound_const 5) (isPolyBound_pow (isPolyBound_add hw (isPolyBound_const 30)) 2)))
    (isPolyBound_vecStep hw (isPolyBound_addSz hw (isPolyBound_addSz hw
      (isPolyBound_add (isPolyBound_mul (isPolyBound_const 10) hK) (isPolyBound_const 15)))))

/-- `sumMoveCost` preserves `IsPolyBound`. -/
theorem isPolyBound_sumMoveCost {w l m : Nat → Nat}
    (hw : IsPolyBound w) (hl : IsPolyBound l) (hm : IsPolyBound m) :
    IsPolyBound (fun k => sumMoveCost (w k) (l k) (m k)) := by
  dsimp only [sumMoveCost]
  exact isPolyBound_mul (isPolyBound_add (isPolyBound_mul (isPolyBound_const 8) hw) (isPolyBound_const 128))
    (isPolyBound_add (isPolyBound_sumStep hw hl hm)
      (isPolyBound_vecStep hw (isPolyBound_addSz hw (isPolyBound_sumBound hw hl hm))))

/-- `mulStep` preserves `IsPolyBound`. -/
theorem isPolyBound_mulStep {w m : Nat → Nat} (hw : IsPolyBound w) (hm : IsPolyBound m) :
    IsPolyBound (fun k => mulStep (w k) (m k)) := by
  dsimp only [mulStep]
  have hM2 := isPolyBound_addSz hw (isPolyBound_addSz hw
    (isPolyBound_add (isPolyBound_mul (isPolyBound_const 2) hm) (isPolyBound_const 2)))
  exact isPolyBound_mul (isPolyBound_mul (isPolyBound_const 100)
    (isPolyBound_pow (isPolyBound_add hw (isPolyBound_const 16)) 5))
    (isPolyBound_add (isPolyBound_sumMoveCost hw hw hM2)
      (isPolyBound_vecStep hw (isPolyBound_addSz hw (isPolyBound_addSz hw (isPolyBound_sumBound hw hw hM2)))))

/-- `ringStep` preserves `IsPolyBound`. -/
theorem isPolyBound_ringStep {w m : Nat → Nat} (hw : IsPolyBound w) (hm : IsPolyBound m) :
    IsPolyBound (fun k => ringStep (w k) (m k)) := by
  dsimp only [ringStep]
  have hM1 := isPolyBound_mulSz hw (isPolyBound_addSz hw hm)
  have hB := isPolyBound_sumBound hw hw
    (isPolyBound_mulSz hw (isPolyBound_addSz hw (isPolyBound_sumBound hw hw hM1)))
  exact isPolyBound_mul
    (isPolyBound_mul (isPolyBound_const 1000)
      (isPolyBound_pow (isPolyBound_add hw (isPolyBound_const 16)) 8))
    (isPolyBound_add
      (isPolyBound_add (isPolyBound_mulStep hw hB) (isPolyBound_sumMoveCost hw hw hB))
      (isPolyBound_vecStep hw (isPolyBound_addSz hw (isPolyBound_addSz hw hB))))

/-- `barSz` preserves `IsPolyBound`. -/
theorem isPolyBound_barSz {w m : Nat → Nat} (hw : IsPolyBound w) (hm : IsPolyBound m) :
    IsPolyBound (fun k => barSz (w k) (m k)) := by
  dsimp only [barSz]
  exact isPolyBound_mulSz hw (isPolyBound_mulSz hw (isPolyBound_mulSz hw
    (isPolyBound_addSz hw (isPolyBound_addSz hw hm))))

/-- `barSzN` for any fixed iteration count `n` preserves `IsPolyBound`. -/
theorem isPolyBound_barSzN {w m : Nat → Nat} (hw : IsPolyBound w) (hm : IsPolyBound m) :
    ∀ n : Nat, IsPolyBound (fun k => barSzN (w k) n (m k))
  | 0 => hm
  | n + 1 => isPolyBound_barSz hw (isPolyBound_barSzN hw hm n)

/-- `barStep` preserves `IsPolyBound`. -/
theorem isPolyBound_barStep {w m : Nat → Nat} (hw : IsPolyBound w) (hm : IsPolyBound m) :
    IsPolyBound (fun k => barStep (w k) (m k)) := by
  dsimp only [barStep]; have hb := isPolyBound_barSz hw hm
  exact isPolyBound_mul (isPolyBound_pow (isPolyBound_add hw (isPolyBound_const 16)) 12)
    (isPolyBound_add (isPolyBound_ringStep hw hb)
      (isPolyBound_mul (isPolyBound_const (10 ^ 12)) (isPolyBound_add (isPolyBound_pow hb 2) (isPolyBound_const 1))))

/-- `prodModPrimeSz` preserves `IsPolyBound`. -/
theorem isPolyBound_prodModPrimeSz {w l p m : Nat → Nat}
    (hw : IsPolyBound w) (hl : IsPolyBound l) (hp : IsPolyBound p) (hm : IsPolyBound m) :
    IsPolyBound (fun k => prodModPrimeSz (w k) (l k) (p k) (m k)) := by
  dsimp only [prodModPrimeSz]
  have hMr := isPolyBound_addSz hw (isPolyBound_mulSz hw (isPolyBound_mulSz hw hm))
  have hMsum := isPolyBound_sumBound hw hl (isPolyBound_mul hp (isPolyBound_addSz hw hMr))
  have hMpow := isPolyBound_mul hp (isPolyBound_addSz hw (isPolyBound_addSz hw
    (isPolyBound_mulSz hw (isPolyBound_mulSz hw hMsum))))
  have hMz := isPolyBound_mul (isPolyBound_add hl (isPolyBound_const 1)) (isPolyBound_addSz hw hMr)
  exact isPolyBound_add (isPolyBound_mul (isPolyBound_const 4)
    (isPolyBound_add (isPolyBound_add hMpow hMz) (isPolyBound_const 1))) (isPolyBound_const 4)

/-- `prodPrimeBase` preserves `IsPolyBound`. -/
theorem isPolyBound_prodPrimeBase {w l p m : Nat → Nat}
    (hw : IsPolyBound w) (hl : IsPolyBound l) (hp : IsPolyBound p) (hm : IsPolyBound m) :
    IsPolyBound (fun k => prodPrimeBase (w k) (l k) (p k) (m k)) := by
  dsimp only [prodPrimeBase]; have hMp := isPolyBound_prodModPrimeSz hw hl hp hm
  exact isPolyBound_add (isPolyBound_sumStep hw (isPolyBound_add hl (isPolyBound_const 1))
      (isPolyBound_mul hp (isPolyBound_addSz hw (isPolyBound_addSz hw
        (isPolyBound_mulSz hw (isPolyBound_mulSz hw hm))))))
    (isPolyBound_barStep hw (isPolyBound_barSz hw
      (isPolyBound_mulSz hw (isPolyBound_mulSz hw (isPolyBound_addSz hw (isPolyBound_addSz hw hMp))))))

/-- `prodPrimeUnit` preserves `IsPolyBound`. -/
theorem isPolyBound_prodPrimeUnit {w l p m : Nat → Nat}
    (hw : IsPolyBound w) (hl : IsPolyBound l) (hp : IsPolyBound p) (hm : IsPolyBound m) :
    IsPolyBound (fun k => prodPrimeUnit (w k) (l k) (p k) (m k)) := by
  dsimp only [prodPrimeUnit]
  exact isPolyBound_mul (isPolyBound_mul (isPolyBound_pow (isPolyBound_add hp (isPolyBound_const 2)) 4)
    (isPolyBound_pow (isPolyBound_add hl (isPolyBound_const 2)) 2)) (isPolyBound_prodPrimeBase hw hl hp hm)

/-- `prodConsUnit` preserves `IsPolyBound`. -/
theorem isPolyBound_prodConsUnit {w l p m s : Nat → Nat}
    (hw : IsPolyBound w) (hl : IsPolyBound l) (hp : IsPolyBound p)
    (hm : IsPolyBound m) (hs : IsPolyBound s) :
    IsPolyBound (fun k => prodConsUnit (w k) (l k) (p k) (m k) (s k)) := by
  dsimp only [prodConsUnit, prodConsBase]; have hMp := isPolyBound_prodModPrimeSz hw hl hp hm
  exact isPolyBound_mul (isPolyBound_mul (isPolyBound_pow (isPolyBound_add hp (isPolyBound_const 2)) 6)
      (isPolyBound_pow (isPolyBound_add hl (isPolyBound_const 2)) 2))
    (isPolyBound_add (isPolyBound_add hs (isPolyBound_prodPrimeBase hw hl hp hm))
      (isPolyBound_barStep hw (isPolyBound_barSz hw (isPolyBound_barSz hw
        (isPolyBound_barSz hw (isPolyBound_addSz hw (isPolyBound_addSz hw hMp)))))))

/-- `crtReconSz` preserves `IsPolyBound`. -/
theorem isPolyBound_crtReconSz {w l m : Nat → Nat}
    (hw : IsPolyBound w) (hl : IsPolyBound l) (hm : IsPolyBound m) :
    IsPolyBound (fun k => crtReconSz (w k) (l k) (m k)) := by
  dsimp only [crtReconSz, crtSumSz]
  exact isPolyBound_addSz hw (isPolyBound_mulSz hw (isPolyBound_mulSz hw
    (isPolyBound_sumBound hw hl (isPolyBound_mulSz hw hm))))

/-- `crtReconBase` preserves `IsPolyBound`. -/
theorem isPolyBound_crtReconBase {w l m s : Nat → Nat}
    (hw : IsPolyBound w) (hl : IsPolyBound l) (hm : IsPolyBound m) (hs : IsPolyBound s) :
    IsPolyBound (fun k => crtReconBase (w k) (l k) (m k) (s k)) := by
  dsimp only [crtReconBase]
  have hM2 := isPolyBound_addSz hw (isPolyBound_mulSz hw (isPolyBound_mulSz hw
    (isPolyBound_addSz hw (isPolyBound_sumBound hw hl (isPolyBound_mulSz hw hm)))))
  have hB2 := isPolyBound_sumBound hw hl hM2
  exact isPolyBound_add (isPolyBound_add hs (isPolyBound_sumMoveCost hw hl hM2))
    (isPolyBound_barStep hw (isPolyBound_barSz hw (isPolyBound_barSz hw
      (isPolyBound_barSz hw (isPolyBound_addSz hw (isPolyBound_addSz hw hB2))))))

/-- `intProdSz` preserves `IsPolyBound`. -/
theorem isPolyBound_intProdSz {m : Nat → Nat} (hm : IsPolyBound m) :
    IsPolyBound (fun k => intProdSz k (m k)) := by
  unfold intProdSz; dsimp only [intProdResSz]
  exact isPolyBound_crtReconSz isPolyBound_bprW isPolyBound_bprB
    (isPolyBound_prodModPrimeSz isPolyBound_bprW
      (isPolyBound_mul (isPolyBound_const 2) isPolyBound_id) isPolyBound_bprPMax hm)

/-- `intProdUnit` preserves `IsPolyBound`. -/
theorem isPolyBound_intProdUnit {m s : Nat → Nat} (hm : IsPolyBound m) (hs : IsPolyBound s) :
    IsPolyBound (fun k => intProdUnit k (m k) (s k)) := by
  dsimp only [intProdUnit, intProdResSz]
  have h2k := isPolyBound_mul (isPolyBound_const 2) isPolyBound_id
  have hMres := isPolyBound_prodModPrimeSz isPolyBound_bprW h2k isPolyBound_bprPMax hm
  exact isPolyBound_add (isPolyBound_add (isPolyBound_add hs
        (isPolyBound_prodConsUnit isPolyBound_bprW h2k isPolyBound_bprPMax hm hs))
      (isPolyBound_crtReconBase isPolyBound_bprW isPolyBound_bprB hMres
        (isPolyBound_mul (isPolyBound_pow (isPolyBound_add isPolyBound_bprW (isPolyBound_const 16)) 45)
          (isPolyBound_prodPrimeUnit isPolyBound_bprW h2k isPolyBound_bprPMax hm))))
    (isPolyBound_barStep isPolyBound_bprW (isPolyBound_barSzN isPolyBound_bprW (isPolyBound_intProdSz hm) 14))

/-- `modProdSz` preserves `IsPolyBound`. -/
theorem isPolyBound_modProdSz {m : Nat → Nat} (hm : IsPolyBound m) :
    IsPolyBound (fun k => modProdSz k (m k)) := by
  unfold modProdSz
  exact isPolyBound_addSz isPolyBound_bprW
    (isPolyBound_mulSz isPolyBound_bprW (isPolyBound_mulSz isPolyBound_bprW (isPolyBound_intProdSz hm)))

/-- `modProdUnit` preserves `IsPolyBound`. -/
theorem isPolyBound_modProdUnit {m s : Nat → Nat} (hm : IsPolyBound m) (hs : IsPolyBound s) :
    IsPolyBound (fun k => modProdUnit k (m k) (s k)) := by
  dsimp only [modProdUnit]
  exact isPolyBound_add (isPolyBound_mul (isPolyBound_pow (isPolyBound_bprScale isPolyBound_bprW) 8)
      (isPolyBound_intProdUnit hm hs))
    (isPolyBound_barStep isPolyBound_bprW (isPolyBound_barSzN isPolyBound_bprW (isPolyBound_intProdSz hm) 12))

/-- `modExpSz` preserves `IsPolyBound`. -/
theorem isPolyBound_modExpSz {m : Nat → Nat} (hm : IsPolyBound m) :
    IsPolyBound (fun k => modExpSz k (m k)) := by
  unfold modExpSz; exact isPolyBound_modProdSz (isPolyBound_addSz isPolyBound_bprW hm)

/-- `modExpUnit` preserves `IsPolyBound`. -/
theorem isPolyBound_modExpUnit {m : Nat → Nat} (hm : IsPolyBound m) :
    IsPolyBound (fun k => modExpUnit k (m k)) := by
  dsimp only [modExpUnit]; have ha := isPolyBound_addSz isPolyBound_bprW hm
  exact isPolyBound_modProdUnit ha (isPolyBound_ruleCost7 ha)

/-- `modExpAddModSz` preserves `IsPolyBound`. -/
theorem isPolyBound_modExpAddModSz {m : Nat → Nat} (hm : IsPolyBound m) :
    IsPolyBound (fun k => modExpAddModSz k (m k)) := by
  unfold modExpAddModSz
  exact isPolyBound_barSzN isPolyBound_bprW
    (isPolyBound_intProdSz (isPolyBound_addSz isPolyBound_bprW (isPolyBound_addSz isPolyBound_bprW hm))) 8

/-- `modExpAddUnit` preserves `IsPolyBound`. -/
theorem isPolyBound_modExpAddUnit {m s : Nat → Nat} (hm : IsPolyBound m) (hs : IsPolyBound s) :
    IsPolyBound (fun k => modExpAddUnit k (m k) (s k)) := by
  dsimp only [modExpAddUnit]; have hM2 := isPolyBound_addSz isPolyBound_bprW (isPolyBound_addSz isPolyBound_bprW hm)
  exact isPolyBound_add (isPolyBound_add
      (isPolyBound_barStep isPolyBound_bprW (isPolyBound_barSzN isPolyBound_bprW (isPolyBound_intProdSz hM2) 14))
      (isPolyBound_modProdUnit hM2 (isPolyBound_ruleCost7 hM2))) hs

/-- **Master Polynomial Ceilings (`bpr_modExpConst_poly_bounds`):** For any polynomially bounded
input formula-size ceiling `M` and `ZeroAbove` proof-size ceiling `S₀`, the working width `bprW k`,
modular exponentiation formula-size bound `modExpSz k (M k)`, witness bound `modExpAddModSz k (M k)`,
and all Law 1–5 Frege proof-size bounds grow at most polynomially in `k`. -/
theorem bpr_modExpConst_poly_bounds {M S₀ : Nat → Nat}
    (hM : IsPolyBound M) (hS : IsPolyBound S₀) :
    IsPolyBound bprW ∧
    IsPolyBound (fun k => modExpSz k (M k)) ∧
    IsPolyBound (fun k => modExpAddModSz k (M k)) ∧
    IsPolyBound (fun k => bprScale (bprW k) ^ 12 * (modExpUnit k (M k) + S₀ k)) ∧
    IsPolyBound (fun k => bprScale (bprW k) ^ 13 * modExpAddUnit k (M k) (S₀ k)) :=
  ⟨isPolyBound_bprW,
   isPolyBound_modExpSz hM,
   isPolyBound_modExpAddModSz hM,
   isPolyBound_mul (isPolyBound_pow (isPolyBound_bprScale isPolyBound_bprW) 12)
     (isPolyBound_add (isPolyBound_modExpUnit hM) hS),
   isPolyBound_mul (isPolyBound_pow (isPolyBound_bprScale isPolyBound_bprW) 13)
     (isPolyBound_modExpAddUnit hM hS)⟩


/-! ## Section 2: Repeated-Squaring Witness Verification & Power-of-Power Commutativity -/

private theorem za_of_fveceq {W M K S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (heq : FVecEq Γ A B S₁) (hzB : ZeroAbove Γ B K S₂) :
    ZeroAbove Γ A K (S₁ + S₂ + ruleCost M) := fun j hj =>
  fderives_iff_trans hΓ (hA j) (hB j) hM (heq j) (hzB j hj)

/-- Zero-padded `W`-bit propositional variable vector backed by `K` variable indices. -/
def padVarVec (W K : Nat) (vars : Fin K → Nat) : BVec W :=
  fun j => if hj : j.1 < K then .var (vars ⟨j.1, hj⟩) else .bot

/-- Every bit of `padVarVec W K vars` has formula size `1`. -/
theorem maxSz_padVarVec (W K : Nat) (vars : Fin K → Nat) :
    (padVarVec W K vars).maxSz 1 := fun j => by
  dsimp only [padVarVec]
  if hj : j.1 < K then
    simp only [hj, ↓reduceDIte]; exact Nat.le_refl 1
  else
    simp only [hj, ↓reduceDIte]; exact Nat.le_refl 1

/-- `padVarVec W K vars` is definitionally `.bot` at all bit indices `≥ K`. -/
theorem zeroAbove_padVarVec {W K M : Nat} {Γ : BForm} (hΓ : Γ.bSize ≤ M) (vars : Fin K → Nat) :
    ZeroAbove Γ (padVarVec W K vars) K (ruleCost M) := fun j hj => by
  have hnot : ¬ (j.1 < K) := Nat.not_lt.mpr hj
  dsimp only [padVarVec]
  simp only [hnot, ↓reduceDIte]
  exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)

/-- Single-bit `W`-bit vector `[b, ⊥, ..., ⊥]`. -/
def bitVec (W : Nat) (b : BForm) : BVec W :=
  fun j => if j.1 = 0 then b else .bot

/-- Formula size bound for `bitVec W b`. -/
theorem maxSz_bitVec {W M : Nat} {b : BForm} (hb : b.bSize ≤ M) (hM : 1 ≤ M) :
    (bitVec W b).maxSz M := fun j => by
  dsimp only [bitVec]
  if h0 : j.1 = 0 then
    simp only [h0, ↓reduceIte]; exact hb
  else
    simp only [h0, ↓reduceIte]; exact hM

/-- `bitVec W b` is `.bot` above bit `1`. -/
theorem zeroAbove_bitVec {W M : Nat} {Γ b : BForm} (hΓ : Γ.bSize ≤ M) :
    ZeroAbove Γ (bitVec W b) 1 (ruleCost M) := fun j hj => by
  have hne : j.1 ≠ 0 := by omega
  dsimp only [bitVec]
  simp only [hne, ↓reduceIte]
  exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)

/-- `zeroAbove` for `shiftLVec A 1`: shifts cutoff `K` to `K + 1`. -/
theorem zeroAbove_shiftL1 {W M K S : Nat} {Γ : BForm} {A : BVec W}
    (_hΓ : Γ.bSize ≤ M) (hz : ZeroAbove Γ A K S) :
    ZeroAbove Γ (shiftLVec A 1) (K + 1) (S + ruleCost M) := fun j hj => by
  have h1 : 1 ≤ j.1 := by omega
  dsimp only [shiftLVec]
  simp only [h1, ↓reduceDIte]
  exact (hz ⟨j.1 - 1, by omega⟩ (by dsimp; omega)).mono (Nat.le_add_right S _)

/-- Direct MSB-first `t`-bit prefix vector of `e`: bits `0 .. t - 1` hold `e[k - t .. k - 1]`. -/
def msbPrefixVec {W : Nat} (k : Nat) (e : BVec W) (t : Nat) : BVec W :=
  fun j => if h : j.1 < t ∧ k - t + j.1 < W then e ⟨k - t + j.1, h.2⟩ else .bot

/-- `msbPrefixVec k e t` preserves uniform bit-formula size `M` (`1 ≤ M`) with zero growth in `t`. -/
theorem maxSz_msbPrefixVec {W M : Nat} (k : Nat) {e : BVec W}
    (he : e.maxSz M) (hM : 1 ≤ M) (t : Nat) :
    (msbPrefixVec k e t).maxSz M := fun j => by
  dsimp only [msbPrefixVec]
  split
  · exact he _
  · exact hM

/-- `msbPrefixVec k e t` is `.bot` at all bit indices `≥ t`. -/
theorem zeroAbove_msbPrefixVec {W M : Nat} {Γ : BForm} (k : Nat) (e : BVec W)
    (hΓ : Γ.bSize ≤ M) (t : Nat) :
    ZeroAbove Γ (msbPrefixVec k e t) t (ruleCost M) := fun j hj => by
  dsimp only [msbPrefixVec]
  split
  · rename_i hc; exact False.elim (Nat.not_lt.mpr hj hc.1)
  · exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)

/-- Base identity `msbPrefixVec k e 0 = zeroVec W`. -/
theorem msbPrefixVec_zero {W : Nat} (k : Nat) (e : BVec W) :
    msbPrefixVec k e 0 = zeroVec W := by
  funext j
  dsimp only [msbPrefixVec, zeroVec]
  split
  · rename_i hc; exact False.elim (Nat.not_lt_zero j.1 hc.1)
  · rfl

/-- Full-prefix equivalence `FVecEq Γ (msbPrefixVec k e k) e` when `k ≤ W` and `ZeroAbove Γ e k`. -/
theorem frege_msbPrefixVec_full {W M S : Nat} {Γ : BForm} {k : Nat} (e : BVec W)
    (hkW : k ≤ W) (hΓ : Γ.bSize ≤ M) (he : e.maxSz M) (hM : 1 ≤ M) (hz : ZeroAbove Γ e k S) :
    FVecEq Γ (msbPrefixVec k e k) e (S + ruleCost M) := fun j => by
  dsimp only [msbPrefixVec]
  by_cases hcond : j.1 < k
  · have hcond2 : j.1 < k ∧ k - k + j.1 < W := ⟨hcond, Nat.lt_of_lt_of_le (by omega) hkW⟩
    rw [dite_eq_left hcond2]
    have hidx : (⟨k - k + j.1, hcond2.2⟩ : Fin W) = j := Fin.ext (by dsimp; omega)
    rw [hidx]
    exact (fderives_iff_refl Γ (e j)).mono (by
      have := he j; dsimp only [ruleCost, BForm.bSize]; omega)
  · have hnot : ¬ (j.1 < k ∧ k - k + j.1 < W) := fun h => hcond h.1
    rw [dite_eq_right hnot]
    have hge : k ≤ j.1 := by omega
    exact fderives_iff_symm hΓ (he j) hM (hz j hge)

private theorem bSize_carryBit_le_addSz_gen {W M : Nat} {A B : BVec W}
    (hA : A.maxSz M) (hB : B.maxSz M) {r : Nat} (hr : r ≤ W) :
    (carryBit A B r).bSize ≤ addSz W M := by
  have h1 := bSize_carryBit_le hA hB r
  have h2 : r * (4 * M + 5) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul hr (by omega)
  have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
    rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
  dsimp only [addSz]; omega

/-- Doubling identity `addVecW A A = shiftLVec A 1` proved in Frege with zero induction. -/
theorem frege_addVecW_self_eq_shiftL1 {W M : Nat} {Γ : BForm} (A : BVec W)
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (_hM : 1 ≤ M) :
    FVecEq Γ (addVecW A A) (shiftLVec A 1) (ruleCost7 (addSz W M)) := fun j => by
  let M1 := addSz W M
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  cases hj : j.1 with
  | zero =>
      have hnot1 : ¬ (1 ≤ j.1) := by omega
      have hsh : shiftLVec A 1 j = .bot := by
        dsimp only [shiftLVec]; simp only [hnot1, ↓reduceDIte]
      have had : addVecW A A j = xor3 (A j) (A j) .bot := by
        dsimp only [addVecW]; rw [hj]; rfl
      rw [hsh, had]
      let σ : Nat → BForm := fun | 0 => A j | _ => .bot
      let T : BForm := (xor3 (.var 0) (.var 0) .bot).iff .bot
      have ht : FProves ((xor3 (A j) (A j) .bot).iff .bot) (10 ^ 10 * (M1 + 1)) :=
        fproves_of_small_taut 1 M1 σ T (by decide) (by decide)
          (fun i _ => by match i with | 0 => exact Nat.le_trans (hA j) hM_M1 | _ + 1 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]; cases v 0 <;> rfl)
      refine (fderives_weaken Γ ht).mono ?_
      have hx := bSize_xor3 (A j) (A j) .bot
      have ha := Nat.le_trans (hA j) hM_M1
      have hg := Nat.le_trans hΓ hM_M1
      dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hx ⊢; omega
  | succ r =>
      have hrW : r < W := by have := j.2; omega
      have hle1 : 1 ≤ j.1 := by omega
      have hsh : shiftLVec A 1 j = A ⟨r, hrW⟩ := by
        dsimp only [shiftLVec]
        simp only [hle1, ↓reduceDIte]
        exact congrArg A (Fin.ext (by dsimp; omega))
      have had : addVecW A A j =
          xor3 (A j) (A j) (.or (.and (A ⟨r, hrW⟩) (A ⟨r, hrW⟩))
            (.and (.or (A ⟨r, hrW⟩) (A ⟨r, hrW⟩)) (carryBit A A r))) := by
        dsimp only [addVecW]
        congr 1
        rw [hj]
        dsimp only [carryBit]
        simp only [hrW, ↓reduceDIte]
      rw [hsh, had]
      let σ : Nat → BForm := fun | 0 => A j | 1 => A ⟨r, hrW⟩ | 2 => carryBit A A r | _ => .bot
      let cForm : BForm := .or (.and (.var 1) (.var 1)) (.and (.or (.var 1) (.var 1)) (.var 2))
      let T : BForm := (xor3 (.var 0) (.var 0) cForm).iff (.var 1)
      have hcb_M1 : (carryBit A A r).bSize ≤ M1 := bSize_carryBit_le_addSz_gen hA hA (Nat.le_of_lt hrW)
      have ht : FProves ((xor3 (A j) (A j)
          (.or (.and (A ⟨r, hrW⟩) (A ⟨r, hrW⟩))
            (.and (.or (A ⟨r, hrW⟩) (A ⟨r, hrW⟩)) (carryBit A A r)))).iff (A ⟨r, hrW⟩))
          (10 ^ 12 * (M1 + 1)) :=
        fproves_of_taut7 3 M1 σ T (by decide) (by decide)
          (fun i _ => by
            match i with
            | 0 => exact Nat.le_trans (hA j) hM_M1
            | 1 => exact Nat.le_trans (hA _) hM_M1
            | 2 => exact hcb_M1
            | _ + 3 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by
            simp only [T, cForm, BForm.bEval, BForm.bEval_iff, bEval_xor3]
            cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
      refine (fderives_weaken Γ ht).mono ?_
      let cf := BForm.or (.and (A ⟨r, hrW⟩) (A ⟨r, hrW⟩))
        (.and (.or (A ⟨r, hrW⟩) (A ⟨r, hrW⟩)) (carryBit A A r))
      have hx := bSize_xor3 (A j) (A j) cf
      have ha0 := Nat.le_trans (hA j) hM_M1
      have ha1 := Nat.le_trans (hA ⟨r, hrW⟩) hM_M1
      have hg := Nat.le_trans hΓ hM_M1
      dsimp only [cf, ruleCost7, BForm.iff, BForm.bSize] at hx ⊢; omega

/-- Helper: every carry bit of `addVecW (shiftLVec A 1) (bitVec W b)` is provably `⊥`. -/
private theorem frege_carryBit_shiftL1_bitVec_bot {W M : Nat} {Γ b : BForm} (A : BVec W)
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hb : b.bSize ≤ M) (hM : 1 ≤ M) :
    ∀ r ≤ W, FDerives Γ ((carryBit (shiftLVec A 1) (bitVec W b) r).iff .bot)
      ((r + 1) * ruleCost7 (addSz W M)) := by
  let M1 := addSz W M
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hsh : (shiftLVec A 1).maxSz M := maxSz_shiftLVec hA hM 1
  have hbv : (bitVec W b).maxSz M := maxSz_bitVec hb hM
  intro r hr
  induction r with
  | zero =>
      dsimp only [carryBit, Nat.zero_add, Nat.one_mul]
      exact (fderives_iff_refl Γ .bot).mono (by
        have := Nat.le_trans hΓ hM_M1; dsimp only [ruleCost7, BForm.bSize]; omega)
  | succ t ih =>
      have htW : t < W := hr
      have hprev := ih (Nat.le_of_lt htW)
      dsimp only [carryBit]
      simp only [htW, ↓reduceDIte]
      have hcb_M1 : (carryBit (shiftLVec A 1) (bitVec W b) t).bSize ≤ M1 :=
        bSize_carryBit_le_addSz_gen hsh hbv (Nat.le_of_lt htW)
      cases t with
      | zero =>
          have hL : shiftLVec A 1 ⟨0, htW⟩ = .bot := by
            dsimp only [shiftLVec]; simp
          have hR : bitVec W b ⟨0, htW⟩ = b := rfl
          rw [hL, hR]
          let σ : Nat → BForm := fun | 0 => b | 1 => carryBit (shiftLVec A 1) (bitVec W b) 0 | _ => .bot
          let stepF : BForm := .or (.and .bot (.var 0)) (.and (.or .bot (.var 0)) (.var 1))
          let T : BForm := .imp (BForm.iff (.var 1) .bot) (BForm.iff stepF .bot)
          have htaut : FProves (.imp ((carryBit (shiftLVec A 1) (bitVec W b) 0).iff .bot)
              ((BForm.or (.and .bot b)
                (.and (.or .bot b) (carryBit (shiftLVec A 1) (bitVec W b) 0))).iff .bot))
              (10 ^ 10 * (M1 + 1)) :=
            fproves_of_small_taut 2 M1 σ T (by decide) (by decide)
              (fun i _ => by
                match i with
                | 0 => exact Nat.le_trans hb hM_M1 | 1 => exact hcb_M1 | _ + 2 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, stepF, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
          refine (fderives_apply1 htaut hprev).mono ?_
          have hb1 := Nat.le_trans hb hM_M1
          have hg1 := Nat.le_trans hΓ hM_M1
          dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hcb_M1 ⊢; omega
      | succ s =>
          have hne : s + 1 ≠ 0 := Nat.succ_ne_zero s
          have hR : bitVec W b ⟨s + 1, htW⟩ = .bot := by
            dsimp only [bitVec]; simp only [hne, ↓reduceIte]
          rw [hR]
          let L := shiftLVec A 1 ⟨s + 1, htW⟩
          have hL_M1 : L.bSize ≤ M1 := Nat.le_trans (hsh ⟨s + 1, htW⟩) hM_M1
          let σ : Nat → BForm := fun
            | 0 => L | 1 => carryBit (shiftLVec A 1) (bitVec W b) (s + 1) | _ => .bot
          let stepF : BForm := .or (.and (.var 0) .bot) (.and (.or (.var 0) .bot) (.var 1))
          let T : BForm := .imp (BForm.iff (.var 1) .bot) (BForm.iff stepF .bot)
          have htaut : FProves (.imp ((carryBit (shiftLVec A 1) (bitVec W b) (s + 1)).iff .bot)
              ((BForm.or (.and L .bot)
                (.and (.or L .bot) (carryBit (shiftLVec A 1) (bitVec W b) (s + 1)))).iff .bot))
              (10 ^ 10 * (M1 + 1)) :=
            fproves_of_small_taut 2 M1 σ T (by decide) (by decide)
              (fun i _ => by match i with | 0 => exact hL_M1 | 1 => exact hcb_M1 | _ + 2 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, stepF, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
          refine (fderives_apply1 htaut hprev).mono ?_
          have hg1 := Nat.le_trans hΓ hM_M1
          have hrc : 10 ^ 10 * (M1 + 1) + 12 * (Γ.bSize +
              ((carryBit (shiftLVec A 1) (bitVec W b) (s + 1)).iff .bot).bSize +
              ((BForm.or (.and L .bot)
                (.and (.or L .bot) (carryBit (shiftLVec A 1) (bitVec W b) (s + 1)))).iff .bot).bSize) + 25 ≤
              ruleCost7 M1 := by
            dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hL_M1 hcb_M1 ⊢; omega
          have hmul : (s + 1 + 1 + 1) * ruleCost7 M1 = (s + 1 + 1) * ruleCost7 M1 + ruleCost7 M1 := by
            rw [Nat.add_mul (s + 1 + 1) 1, Nat.one_mul]
          rw [hmul]
          have hg : ∀ p x y z r : Nat, x + y + z ≤ r → p + x + y + z ≤ p + r :=
            fun _ _ _ _ _ _ => by omega
          exact hg _ _ _ _ _ hrc

/-- Step identity `addVecW (addVecW P_t P_t) (bitVec W (e[k - 1 - t])) = msbPrefixVec k e (t + 1)`. -/
theorem frege_msbPrefixVec_step {W M : Nat} {Γ : BForm} {k t : Nat} (e : BVec W)
    (htk : t < k) (hkW : k ≤ W)
    (hΓ : Γ.bSize ≤ M) (he : e.maxSz M) (hM : 1 ≤ M) :
    let b := e ⟨k - 1 - t, by omega⟩
    let P_t := msbPrefixVec k e t
    FVecEq Γ (addVecW (addVecW P_t P_t) (bitVec W b)) (msbPrefixVec k e (t + 1))
      (2 * vecStep W (addSz W M) + (3 * W + 30) * ruleCost7 (addSz W M)) := by
  intro b P_t
  let M1 := addSz W M
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hPt : P_t.maxSz M := maxSz_msbPrefixVec k he hM t
  have hb : b.bSize ≤ M := he _
  have hbv : (bitVec W b).maxSz M := maxSz_bitVec hb hM
  have hsh : (shiftLVec P_t 1).maxSz M := maxSz_shiftLVec hPt hM 1
  have hdbl := frege_addVecW_self_eq_shiftL1 P_t hΓ hPt hM
  have hcong := frege_addVecW_cong_step (M := M1)
    (Nat.le_trans hΓ hM_M1)
    (maxSz_addVecW_simple hPt hPt)
    (maxSz_mono hsh hM_M1)
    (maxSz_mono hbv hM_M1)
    (maxSz_mono hbv hM_M1)
    hdbl
    (fveceq_refl Γ (bitVec W b) (Nat.le_trans hΓ hM_M1) (maxSz_mono hbv hM_M1))
  have hmid : FVecEq Γ (addVecW (shiftLVec P_t 1) (bitVec W b)) (msbPrefixVec k e (t + 1))
      ((W + 2) * ruleCost7 M1) := fun j => by
    have hcb := frege_carryBit_shiftL1_bitVec_bot P_t hΓ hPt hb hM j.1 (Nat.le_of_lt j.2)
    have hcb_M1 : (carryBit (shiftLVec P_t 1) (bitVec W b) j.1).bSize ≤ M1 :=
      bSize_carryBit_le_addSz_gen hsh hbv (Nat.le_of_lt j.2)
    cases hj : j.1 with
    | zero =>
        have hnot1 : ¬ (1 ≤ j.1) := by omega
        have hL : shiftLVec P_t 1 j = .bot := by
          dsimp only [shiftLVec]; simp only [hnot1, ↓reduceDIte]
        have hR : bitVec W b j = b := by
          dsimp only [bitVec]; simp only [hj, ↓reduceIte]
        have hTarget : msbPrefixVec k e (t + 1) j = b := by
          dsimp only [msbPrefixVec, b]
          split
          · rename_i hcond; exact congrArg e (Fin.ext (by dsimp; omega))
          · rename_i hnot; exact False.elim (hnot ⟨by omega, by omega⟩)
        dsimp only [addVecW]
        rw [hL, hR, hTarget]
        let σ : Nat → BForm := fun
          | 0 => b | 1 => carryBit (shiftLVec P_t 1) (bitVec W b) j.1 | _ => .bot
        let T : BForm := .imp (BForm.iff (.var 1) .bot) (BForm.iff (xor3 .bot (.var 0) (.var 1)) (.var 0))
        have htaut : FProves (.imp ((carryBit (shiftLVec P_t 1) (bitVec W b) j.1).iff .bot)
            ((xor3 .bot b (carryBit (shiftLVec P_t 1) (bitVec W b) j.1)).iff b))
            (10 ^ 10 * (M1 + 1)) :=
          fproves_of_small_taut 2 M1 σ T (by decide) (by decide)
            (fun i _ => by
              match i with
              | 0 => exact Nat.le_trans hb hM_M1 | 1 => exact hcb_M1 | _ + 2 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by
              simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]; cases v 0 <;> cases v 1 <;> rfl)
        refine (fderives_apply1 htaut hcb).mono ?_
        have hx := bSize_xor3 .bot b (carryBit (shiftLVec P_t 1) (bitVec W b) j.1)
        have hb1 := Nat.le_trans hb hM_M1
        have hg1 := Nat.le_trans hΓ hM_M1
        have hrc : 10 ^ 10 * (M1 + 1) + 12 * (Γ.bSize +
            ((carryBit (shiftLVec P_t 1) (bitVec W b) j.1).iff .bot).bSize +
            ((xor3 .bot b (carryBit (shiftLVec P_t 1) (bitVec W b) j.1)).iff b).bSize) + 25 ≤
            ruleCost7 M1 := by
          dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hx hcb_M1 ⊢; omega
        have hle : (j.1 + 1) * ruleCost7 M1 + ruleCost7 M1 ≤ (W + 2) * ruleCost7 M1 := by
          have : (j.1 + 2) * ruleCost7 M1 ≤ (W + 2) * ruleCost7 M1 :=
            Nat.mul_le_mul_right _ (by omega)
          rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, Nat.add_mul, Nat.one_mul] at this
          exact this
        have hg : ∀ a x y z r bnd : Nat, x + y + z ≤ r → a + r ≤ bnd → a + x + y + z ≤ bnd :=
          fun _ _ _ _ _ _ _ _ => by omega
        exact hg _ _ _ _ _ _ hrc hle
    | succ r =>
        have hrW : r < W := by have := j.2; omega
        have hle1 : 1 ≤ j.1 := by omega
        have hne0 : j.1 ≠ 0 := by omega
        have hL : shiftLVec P_t 1 j = P_t ⟨r, hrW⟩ := by
          dsimp only [shiftLVec]
          simp only [hle1, ↓reduceDIte]
          exact congrArg P_t (Fin.ext (by dsimp; omega))
        have hR : bitVec W b j = .bot := by
          dsimp only [bitVec]; simp only [hne0, ↓reduceIte]
        have hTarget : msbPrefixVec k e (t + 1) j = P_t ⟨r, hrW⟩ := by
          dsimp only [msbPrefixVec, P_t]
          split <;> split
          · exact congrArg e (Fin.ext (by dsimp; omega))
          · rename_i hc1 hc2; exact False.elim (hc2 ⟨by omega, by omega⟩)
          · rename_i hc1 hc2; exact False.elim (hc1 ⟨by omega, by omega⟩)
          · rfl
        dsimp only [addVecW]
        rw [hL, hR, hTarget]
        let p := P_t ⟨r, hrW⟩
        have hp_M1 : p.bSize ≤ M1 := Nat.le_trans (hPt ⟨r, hrW⟩) hM_M1
        let σ : Nat → BForm := fun
          | 0 => p | 1 => carryBit (shiftLVec P_t 1) (bitVec W b) j.1 | _ => .bot
        let T : BForm := .imp (BForm.iff (.var 1) .bot) (BForm.iff (xor3 (.var 0) .bot (.var 1)) (.var 0))
        have htaut : FProves (.imp ((carryBit (shiftLVec P_t 1) (bitVec W b) j.1).iff .bot)
            ((xor3 p .bot (carryBit (shiftLVec P_t 1) (bitVec W b) j.1)).iff p))
            (10 ^ 10 * (M1 + 1)) :=
          fproves_of_small_taut 2 M1 σ T (by decide) (by decide)
            (fun i _ => by match i with | 0 => exact hp_M1 | 1 => exact hcb_M1 | _ + 2 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by
              simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]; cases v 0 <;> cases v 1 <;> rfl)
        refine (fderives_apply1 htaut hcb).mono ?_
        have hx := bSize_xor3 p .bot (carryBit (shiftLVec P_t 1) (bitVec W b) j.1)
        have hg1 := Nat.le_trans hΓ hM_M1
        have hrc : 10 ^ 10 * (M1 + 1) + 12 * (Γ.bSize +
            ((carryBit (shiftLVec P_t 1) (bitVec W b) j.1).iff .bot).bSize +
            ((xor3 p .bot (carryBit (shiftLVec P_t 1) (bitVec W b) j.1)).iff p).bSize) + 25 ≤
            ruleCost7 M1 := by
          dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hx hp_M1 hcb_M1 ⊢; omega
        have hle : (j.1 + 1) * ruleCost7 M1 + ruleCost7 M1 ≤ (W + 2) * ruleCost7 M1 := by
          have : (j.1 + 2) * ruleCost7 M1 ≤ (W + 2) * ruleCost7 M1 :=
            Nat.mul_le_mul_right _ (by omega)
          rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, Nat.add_mul, Nat.one_mul] at this
          exact this
        have hg : ∀ a x y z r bnd : Nat, x + y + z ≤ r → a + r ≤ bnd → a + x + y + z ≤ bnd :=
          fun _ _ _ _ _ _ _ _ => by omega
        exact hg _ _ _ _ _ _ hrc hle
  let M2 := addSz W M1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have htr := fveceq_trans (M := M2)
    (Nat.le_trans (Nat.le_trans hΓ hM_M1) hM1_M2)
    (maxSz_addVecW_simple (maxSz_addVecW_simple hPt hPt) (maxSz_mono hbv hM_M1))
    (maxSz_mono (maxSz_addVecW_simple hsh hbv) hM1_M2)
    (maxSz_mono (maxSz_msbPrefixVec k he hM (t + 1)) (Nat.le_trans hM_M1 hM1_M2))
    hcong hmid
  refine fveceq_mono htr ?_
  have hcsa : M2 ≤ 12 * csaCarryBound W M1 := by
    have hg : ∀ w m : Nat, 16 * (w + 2) * (m + 2) ≤
        12 * ((w + 1) * (w * (32 * m + 40) + 80 * m + 160) + 20) := fun w m => by
      have h1 : 16 * (w + 2) * (m + 2) = 16 * (w * m) + 32 * w + 32 * m + 64 := by
        rw [Nat.mul_assoc 16 (w + 2) (m + 2), Nat.add_mul w 2 (m + 2),
            Nat.mul_add w m 2, Nat.mul_add 2 m 2]
        omega
      have h2 : w * (32 * m + 40) = 32 * (w * m) + 40 * w := by
        rw [Nat.mul_add w (32 * m) 40, ← Nat.mul_assoc w 32 m, Nat.mul_comm w 32,
            Nat.mul_assoc 32 w m, Nat.mul_comm w 40]
      have h3 : w * (32 * m + 40) + 80 * m + 160 ≤
          (w + 1) * (w * (32 * m + 40) + 80 * m + 160) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos w)
      omega
    exact hg W M1
  have hrcM2 : ruleCost M2 ≤ vecStep W M1 := by
    have hm := ruleCost_mono hcsa
    have h1 : ruleCost M2 ≤ ruleCost7 (12 * csaCarryBound W M1) :=
      Nat.le_trans hm (Nat.mul_le_mul_right _ (by decide : 2 * 10 ^ 10 ≤ 2 * 10 ^ 12))
    dsimp only [vecStep]
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by decide : 0 < 200) (Nat.add_pos_right W (by decide : 0 < 4))))
  have hrc_M1 : ruleCost7 M1 + ruleCost M1 ≤ 2 * ruleCost7 M1 := by
    rw [Nat.two_mul]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_right (M1 + 1) (by decide : 2 * 10 ^ 10 ≤ 2 * 10 ^ 12)) _
  have hmul_c : (W + 12) * (ruleCost7 M1 + ruleCost M1) + (W + 2) * ruleCost7 M1 ≤
      (3 * W + 30) * ruleCost7 M1 := by
    have h1 : (W + 12) * (ruleCost7 M1 + ruleCost M1) ≤ (W + 12) * (2 * ruleCost7 M1) :=
      Nat.mul_le_mul_left _ hrc_M1
    have h2 : (W + 12) * (2 * ruleCost7 M1) + (W + 2) * ruleCost7 M1 =
        (3 * W + 26) * ruleCost7 M1 := by
      have hw1 : (W + 12) * 2 = 2 * W + 24 := by rw [Nat.add_mul, Nat.mul_comm W 2]
      have hw2 : 2 * W + 24 + (W + 2) = 3 * W + 26 := by
        have hg : ∀ w : Nat, 2 * w + 24 + (w + 2) = 3 * w + 26 := fun _ => by omega
        exact hg W
      rw [← Nat.mul_assoc (W + 12) 2, hw1, ← Nat.add_mul, hw2]
    have h3 : (3 * W + 26) * ruleCost7 M1 ≤ (3 * W + 30) * ruleCost7 M1 :=
      Nat.mul_le_mul_right _ (by
        have hg : ∀ w : Nat, 3 * w + 26 ≤ 3 * w + 30 := fun _ => by omega
        exact hg W)
    have hg : ∀ x y z w : Nat, x ≤ y → y + z = w → w ≤ (3 * W + 30) * ruleCost7 M1 →
        x + z ≤ (3 * W + 30) * ruleCost7 M1 := fun _ _ _ _ _ _ _ => by omega
    exact hg _ _ _ _ h1 h2 h3
  have hfin : ∀ a vs b r target : Nat, a + b ≤ target → r ≤ vs →
      a + vs + b + r ≤ 2 * vs + target := fun _ _ _ _ _ _ _ => by omega
  exact hfin _ (vecStep W M1) _ _ _ hmul_c hrcM2

private theorem rc_le_rc7 (X : Nat) : ruleCost X ≤ ruleCost7 X :=
  Nat.mul_le_mul_right (X + 1) (by decide : 2 * 10 ^ 10 ≤ 2 * 10 ^ 12)

private theorem rc7_le_barStep {W M X : Nat} (hX : X ≤ addSz W (barSz W M)) :
    ruleCost7 X ≤ barStep W M :=
  Nat.le_trans (ruleCost7_mono (orderBound_bounds W X).1) (ruleCost7_orderBound_le_barStep hX)

private theorem c_le_bprScale {W c : Nat} (hc : c ≤ 16) : c ≤ bprScale W :=
  Nat.le_trans
    (by have h1 : c ≤ (W + 16) ^ 1 := by rw [Nat.pow_one]; exact Nat.le_trans hc (Nat.le_add_left 16 W)
        exact h1)
    (bar_pow_le_bprScale (W := W) (a := 1) (by decide))

private theorem scale_absorb2 {W a b d U : Nat}
    (ha : a ≤ bprScale W ^ d * U) (hb : b ≤ bprScale W ^ d * U) :
    a + b ≤ bprScale W ^ (d + 1) * U := by
  have hs : a + b ≤ 2 * (bprScale W ^ d * U) := by
    rw [Nat.two_mul]; exact Nat.add_le_add ha hb
  calc a + b ≤ 2 * (bprScale W ^ d * U) := hs
    _ ≤ bprScale W * (bprScale W ^ d * U) := Nat.mul_le_mul_right _ (c_le_bprScale (by decide))
    _ = bprScale W ^ (d + 1) * U := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale W), ← Nat.pow_succ]

private theorem scale_absorb3 {W a b c d U : Nat}
    (ha : a ≤ bprScale W ^ d * U) (hb : b ≤ bprScale W ^ d * U) (hc : c ≤ bprScale W ^ d * U) :
    a + b + c ≤ bprScale W ^ (d + 1) * U := by
  have hs : a + b + c ≤ 3 * (bprScale W ^ d * U) := by
    have hg : ∀ x y z u : Nat, x ≤ u → y ≤ u → z ≤ u → x + y + z ≤ 3 * u :=
      fun _ _ _ _ _ _ _ => by omega
    exact hg a b c _ ha hb hc
  calc a + b + c ≤ 3 * (bprScale W ^ d * U) := hs
    _ ≤ bprScale W * (bprScale W ^ d * U) := Nat.mul_le_mul_right _ (c_le_bprScale (by decide))
    _ = bprScale W ^ (d + 1) * U := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale W), ← Nat.pow_succ]

private theorem scale_absorb4 {W a b c e d U : Nat}
    (ha : a ≤ bprScale W ^ d * U) (hb : b ≤ bprScale W ^ d * U)
    (hc : c ≤ bprScale W ^ d * U) (he : e ≤ bprScale W ^ d * U) :
    a + b + c + e ≤ bprScale W ^ (d + 1) * U := by
  have hs : a + b + c + e ≤ 4 * (bprScale W ^ d * U) := by
    have hg : ∀ x y z w u : Nat, x ≤ u → y ≤ u → z ≤ u → w ≤ u → x + y + z + w ≤ 4 * u :=
      fun _ _ _ _ _ _ _ _ _ => by omega
    exact hg a b c e _ ha hb hc he
  calc a + b + c + e ≤ 4 * (bprScale W ^ d * U) := hs
    _ ≤ bprScale W * (bprScale W ^ d * U) := Nat.mul_le_mul_right _ (c_le_bprScale (by decide))
    _ = bprScale W ^ (d + 1) * U := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale W), ← Nat.pow_succ]

private theorem u_le_scale_pow (W d U : Nat) : U ≤ bprScale W ^ d * U :=
  Nat.le_mul_of_pos_left U (one_le_bprScale_pow W d)

private theorem scale_pow_mul (W a b U : Nat) :
    bprScale W ^ a * (bprScale W ^ b * U) = bprScale W ^ (a + b) * U := by
  rw [← Nat.mul_assoc, ← Nat.pow_add]

/-- Conditional bit-factor evaluation for `modExpConst`:
`g^{A · bitVec b} = iteVec b (g^A) 1` in polynomial Frege size. -/
theorem frege_modExpConst_mul_bitVec {k M m g : Nat} {Γ b : BForm} (A : BVec (bprW k))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hb : b.bSize ≤ M) (hM : 1 ≤ M) :
    FVecEq Γ (modExpConst k m g (mulVecW A (bitVec (bprW k) b)))
      (iteVec b (modExpConst k m g A) (oneVec (bprW k)))
      (bprScale (bprW k) ^ 16 *
        (modExpUnit k (barSzN (bprW k) 1 M) +
          barStep (bprW k) (barSzN (bprW k) 4 (modExpSz k (barSzN (bprW k) 1 M))))) := fun j => by
  let W := bprW k
  let M_b1 := barSzN W 1 M
  let M_e := modExpSz k M_b1
  let U := modExpUnit k M_b1 + barStep W (barSzN W 4 M_e)
  have hM_a1 : M ≤ addSz W M := (le_addSz W M).1
  have ha1_a2 : addSz W M ≤ addSz W (addSz W M) := (le_addSz W _).1
  have ha2_b1 : addSz W (addSz W M) ≤ M_b1 := addSz2_le_barSz W M
  have hM_b1 : M ≤ M_b1 := Nat.le_trans hM_a1 (Nat.le_trans ha1_a2 ha2_b1)
  have hMb1_1 : 1 ≤ M_b1 := Nat.le_trans hM hM_b1
  have hMb1_e : M_b1 ≤ M_e := le_modExpSz k M_b1 hMb1_1
  have hM_e : M ≤ M_e := Nat.le_trans hM_b1 hMb1_e
  have hMe_1 : 1 ≤ M_e := Nat.le_trans hM hM_e
  have hmeu_U : modExpUnit k M_b1 ≤ U := Nat.le_add_right _ _
  have hbar4 : barStep W (barSzN W 4 M_e) ≤ U := Nat.le_add_left _ _
  have hbarN : ∀ n ≤ 4, barStep W (barSzN W n M_e) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add W M_e n (4 - n)
      rw [show n + (4 - n) = 4 by omega] at h; exact h)) hbar4
  have hbv_M : (bitVec W b).maxSz M := maxSz_bitVec hb hM
  have hAb_b1 : (mulVecW A (bitVec W b)).maxSz M_b1 :=
    maxSz_mono (maxSz_mulVecW_simple hA hbv_M) (mulSz_le_barSz W M)
  have hA_b1 : A.maxSz M_b1 := maxSz_mono hA hM_b1
  have hLHS_e : (modExpConst k m g (mulVecW A (bitVec W b))).maxSz M_e :=
    maxSz_modExpConst hAb_b1 hMb1_1
  have hEA_e : (modExpConst k m g A).maxSz M_e := maxSz_modExpConst hA_b1 hMb1_1
  have h1_e : (oneVec W).maxSz M_e := maxSz_mono (maxSz_constVec W 1) hMe_1
  have hRHS_ae : (iteVec b (modExpConst k m g A) (oneVec W)).maxSz (addSz W M_e) :=
    maxSz_mono (maxSz_iteVec (Nat.le_trans hb hM_e) hEA_e h1_e)
      (Nat.le_trans (Nat.le_succ _) (four_add_five_le_addSz W M_e))
  let M_eb1 := barSzN W 1 M_e
  have hMe_eb1 : M_e ≤ M_eb1 := barSzN_le_add W M_e 0 1
  have hRHS_eb1 : (iteVec b (modExpConst k m g A) (oneVec W)).maxSz M_eb1 :=
    maxSz_mono hRHS_ae (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M_e))
  have hrc_b1 : ruleCost M_b1 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hMb1_e
      (Nat.le_trans (le_barSz W M_e).1 (le_addSz W _).1))) (hbarN 0 (by decide))
  have hrc7_a_b1 : ruleCost7 (addSz W M_b1) ≤ U :=
    Nat.le_trans (rc7_le_barStep (Nat.le_trans (addSz_mono hMb1_e)
      (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (addSz2_le_barSz W M_e) (le_addSz W _).1))))
      (hbarN 0 (by decide))
  have hrc7_e : ruleCost7 M_e ≤ U :=
    Nat.le_trans (rc7_le_barStep (Nat.le_trans (le_barSz W M_e).1 (le_addSz W _).1))
      (hbarN 0 (by decide))
  have hrc_e : ruleCost M_e ≤ U := Nat.le_trans (rc_le_rc7 M_e) hrc7_e
  have hrc_eb1 : ruleCost M_eb1 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_eb1).1 (le_addSz W _).1))
      (hbarN 1 (by decide))
  have hms_a2 : mulStep W (addSz W (addSz W M)) ≤ U :=
    Nat.le_trans (mulStep_le_barStep (Nat.le_trans ha2_b1 (Nat.le_trans hMb1_e (le_barSz W M_e).1)))
      (hbarN 0 (by decide))
  -- Branch 1: `Γ₁ := Γ.and b`
  let Γ₁ := Γ.and b
  have hΓ₁_a2 : Γ₁.bSize ≤ addSz W (addSz W M) :=
    Nat.le_trans (bSize_and_le_addSz hΓ hb) ha1_a2
  have hΓ₁_b1 : Γ₁.bSize ≤ M_b1 := Nat.le_trans hΓ₁_a2 ha2_b1
  have hΓ₁_e : Γ₁.bSize ≤ M_e := Nat.le_trans hΓ₁_b1 hMb1_e
  have hΓ₁_eb1 : Γ₁.bSize ≤ M_eb1 := Nat.le_trans hΓ₁_e hMe_eb1
  have hb_top : FDerives Γ₁ (b.iff .top) U := by
    let σ : Nat → BForm := fun | 0 => Γ | 1 => b | _ => .bot
    let T : BForm := .imp (.and (.var 0) (.var 1)) ((BForm.var 1).iff .top)
    have ht : FProves (.imp Γ₁ (b.iff .top)) (10 ^ 10 * (M_b1 + 1)) :=
      fproves_of_small_taut 2 M_b1 σ T (by decide) (by decide)
        (fun i _ => by
          match i with
          | 0 => exact Nat.le_trans hΓ hM_b1 | 1 => exact Nat.le_trans hb hM_b1 | _ + 2 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
    exact ht.mono (Nat.le_trans (taut_cost_le_ruleCost M_b1) hrc_b1)
  have hbv_one : FVecEq Γ₁ (bitVec W b) (oneVec W) U := fun i => by
    dsimp only [bitVec, oneVec, constVec]
    cases hi : i.1 with
    | zero =>
        have ht1 : (1 : Nat).testBit 0 = true := by decide
        simp only [↓reduceIte, ht1]
        exact hb_top
    | succ r =>
        have hne : r + 1 ≠ 0 := Nat.succ_ne_zero r
        have h1_lt : 1 < 2 ^ (r + 1) :=
          Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (two_pow_le_two_pow (by omega))
        have ht0 : (1 : Nat).testBit (r + 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h1_lt]; decide
        simp only [hne, ↓reduceIte, ht0, Bool.false_eq_true]
        exact (fderives_iff_refl Γ₁ .bot).mono (Nat.le_trans (by
          have := hΓ₁_b1; dsimp only [ruleCost, BForm.bSize]; omega) hrc_b1)
  have hmul_c1 : FVecEq Γ₁ (mulVecW A (bitVec W b)) (mulVecW A (oneVec W)) ((W + 16) ^ 4 * U) :=
    frege_mulVecW_cong_pow (M := addSz W (addSz W M)) (a := 0) (b := 0) (U := U)
      hΓ₁_a2 (maxSz_mono hA (Nat.le_trans hM_a1 ha1_a2))
      (maxSz_mono hA (Nat.le_trans hM_a1 ha1_a2))
      (maxSz_mono hbv_M (Nat.le_trans hM_a1 ha1_a2))
      (maxSz_mono (maxSz_constVec W 1) (Nat.le_trans hM (Nat.le_trans hM_a1 ha1_a2)))
      (Nat.le_trans hM (Nat.le_trans hM_a1 ha1_a2)) hms_a2
      (fveceq_mono (fveceq_refl Γ₁ A hΓ₁_b1 hA_b1) (by rw [Nat.pow_zero, Nat.one_mul]; exact hrc_b1))
      (by rw [Nat.pow_zero, Nat.one_mul]; exact hbv_one)
  have hmul_1R : FVecEq Γ₁ (mulVecW A (oneVec W)) A U :=
    fveceq_mono (frege_mulVecW_oneR hΓ₁_a2 (maxSz_mono hA (Nat.le_trans hM_a1 ha1_a2))
      (Nat.le_trans hM (Nat.le_trans hM_a1 ha1_a2))) hms_a2
  have hAb_A : FVecEq Γ₁ (mulVecW A (bitVec W b)) A (bprScale W ^ 2 * U) := by
    have htr := fveceq_trans (M := M_b1) hΓ₁_b1 hAb_b1
      (maxSz_mono (maxSz_mulVecW_simple hA (maxSz_mono (maxSz_constVec W 1) hM)) (mulSz_le_barSz W M))
      hA_b1 hmul_c1 hmul_1R
    refine fveceq_mono htr ?_
    exact scale_absorb3 (W := W) (d := 1)
      (Nat.mul_le_mul_right U
        (by simpa [Nat.pow_one] using bar_pow_le_bprScale (W := W) (a := 4) (by decide)))
      (u_le_scale_pow W 1 U)
      (Nat.le_trans hrc_b1 (u_le_scale_pow W 1 U))
  have hExp_T : FVecEq Γ₁ (modExpConst k m g (mulVecW A (bitVec W b))) (modExpConst k m g A)
      (bprScale W ^ 14 * U) := by
    have hc := frege_modExpConst_congr (M := M_b1) (m := m) (g := g)
      (mulVecW A (bitVec W b)) A hk hm2 hmk hΓ₁_b1 hAb_b1 hA_b1 hMb1_1 hAb_A
    refine fveceq_mono hc ?_
    have hsum : modExpUnit k M_b1 + (bprScale W ^ 2 * U + ruleCost7 (addSz W M_b1)) ≤
        bprScale W ^ 3 * U := by
      rw [← Nat.add_assoc]
      exact scale_absorb3 (W := W) (d := 2)
        (Nat.le_trans hmeu_U (u_le_scale_pow W 2 U))
        (Nat.le_refl _)
        (Nat.le_trans hrc7_a_b1 (u_le_scale_pow W 2 U))
    calc bprScale W ^ 11 * _ ≤ bprScale W ^ 11 * (bprScale W ^ 3 * U) := Nat.mul_le_mul_left _ hsum
      _ = bprScale W ^ 14 * U := scale_pow_mul W 11 3 U
  have hIte_T : FVecEq Γ₁ (iteVec b (modExpConst k m g A) (oneVec W)) (modExpConst k m g A)
      (bprScale W ^ 1 * U) := by
    have hi := frege_iteVec_true (M := M_e) hΓ₁_e (Nat.le_trans hb hM_e) hEA_e h1_e hb_top
    exact fveceq_mono hi (scale_absorb2 (W := W) (d := 0)
      (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _) (by rw [Nat.pow_zero, Nat.one_mul]; exact hrc7_e))
  have hBr1 : FDerives Γ₁ ((modExpConst k m g (mulVecW A (bitVec W b)) j).iff
      (iteVec b (modExpConst k m g A) (oneVec W) j)) (bprScale W ^ 15 * U) := by
    have hsym := fderives_iff_symm hΓ₁_eb1 (hRHS_eb1 j) (Nat.le_trans (hEA_e j) hMe_eb1) (hIte_T j)
    have htr := fderives_iff_trans hΓ₁_eb1 (Nat.le_trans (hLHS_e j) hMe_eb1)
      (Nat.le_trans (hEA_e j) hMe_eb1) (hRHS_eb1 j) (hExp_T j) hsym
    refine htr.mono ?_
    rw [← Nat.add_assoc]
    exact scale_absorb4 (W := W) (d := 14)
      (Nat.le_refl _)
      (Nat.mul_le_mul_right U (bprScale_pow_le (by decide)))
      (Nat.le_trans hrc_eb1 (u_le_scale_pow W 14 U))
      (Nat.le_trans hrc_eb1 (u_le_scale_pow W 14 U))
  -- Branch 2: `Γ₂ := Γ.and (.neg b)`
  let Γ₂ := Γ.and (.neg b)
  have hnb_a1 : (BForm.neg b).bSize ≤ addSz W M := by
    have h1 : (BForm.neg b).bSize ≤ 4 * M + 5 := by
      have hg : ∀ s m : Nat, s ≤ m → s + 1 ≤ 4 * m + 5 := fun _ _ _ => by omega
      exact hg b.bSize M hb
    exact Nat.le_trans h1 (four_add_five_le_addSz W M)
  have hΓ₂_a2 : Γ₂.bSize ≤ addSz W (addSz W M) :=
    bSize_and_le_addSz (Nat.le_trans hΓ hM_a1) hnb_a1
  have hΓ₂_b1 : Γ₂.bSize ≤ M_b1 := Nat.le_trans hΓ₂_a2 ha2_b1
  have hΓ₂_e : Γ₂.bSize ≤ M_e := Nat.le_trans hΓ₂_b1 hMb1_e
  have hΓ₂_eb1 : Γ₂.bSize ≤ M_eb1 := Nat.le_trans hΓ₂_e hMe_eb1
  have hb_bot : FDerives Γ₂ (b.iff .bot) U := by
    let σ : Nat → BForm := fun | 0 => Γ | 1 => b | _ => .bot
    let T : BForm := .imp (.and (.var 0) (.neg (.var 1))) ((BForm.var 1).iff .bot)
    have ht : FProves (.imp Γ₂ (b.iff .bot)) (10 ^ 10 * (M_b1 + 1)) :=
      fproves_of_small_taut 2 M_b1 σ T (by decide) (by decide)
        (fun i _ => by
          match i with
          | 0 => exact Nat.le_trans hΓ hM_b1 | 1 => exact Nat.le_trans hb hM_b1 | _ + 2 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
    exact ht.mono (Nat.le_trans (taut_cost_le_ruleCost M_b1) hrc_b1)
  have hbv_zero : FVecEq Γ₂ (bitVec W b) (zeroVec W) U := fun i => by
    dsimp only [bitVec, zeroVec]
    cases hi : i.1 with
    | zero =>
        simp only [↓reduceIte]
        exact hb_bot
    | succ r =>
        have hne : r + 1 ≠ 0 := Nat.succ_ne_zero r
        simp only [hne, ↓reduceIte]
        exact (fderives_iff_refl Γ₂ .bot).mono (Nat.le_trans (by
          have := hΓ₂_b1; dsimp only [ruleCost, BForm.bSize]; omega) hrc_b1)
  have hmul_c0 : FVecEq Γ₂ (mulVecW A (bitVec W b)) (mulVecW A (zeroVec W)) ((W + 16) ^ 4 * U) :=
    frege_mulVecW_cong_pow (M := addSz W (addSz W M)) (a := 0) (b := 0) (U := U)
      hΓ₂_a2 (maxSz_mono hA (Nat.le_trans hM_a1 ha1_a2))
      (maxSz_mono hA (Nat.le_trans hM_a1 ha1_a2))
      (maxSz_mono hbv_M (Nat.le_trans hM_a1 ha1_a2))
      (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hM (Nat.le_trans hM_a1 ha1_a2)))
      (Nat.le_trans hM (Nat.le_trans hM_a1 ha1_a2)) hms_a2
      (fveceq_mono (fveceq_refl Γ₂ A hΓ₂_b1 hA_b1) (by rw [Nat.pow_zero, Nat.one_mul]; exact hrc_b1))
      (by rw [Nat.pow_zero, Nat.one_mul]; exact hbv_zero)
  have hmul_0R : FVecEq Γ₂ (mulVecW A (zeroVec W)) (zeroVec W) U :=
    fveceq_mono (frege_mulVecW_zeroR hΓ₂_a2 (maxSz_mono hA (Nat.le_trans hM_a1 ha1_a2))
      (Nat.le_trans hM (Nat.le_trans hM_a1 ha1_a2))) hms_a2
  have hAb_0 : FVecEq Γ₂ (mulVecW A (bitVec W b)) (zeroVec W) (bprScale W ^ 2 * U) := by
    have htr := fveceq_trans (M := M_b1) hΓ₂_b1 hAb_b1
      (maxSz_mono (maxSz_mulVecW_simple hA (maxSz_mono (maxSz_zeroVec W) hM)) (mulSz_le_barSz W M))
      (maxSz_mono (maxSz_zeroVec W) hMb1_1) hmul_c0 hmul_0R
    refine fveceq_mono htr ?_
    exact scale_absorb3 (W := W) (d := 1)
      (Nat.mul_le_mul_right U
        (by simpa [Nat.pow_one] using bar_pow_le_bprScale (W := W) (a := 4) (by decide)))
      (u_le_scale_pow W 1 U)
      (Nat.le_trans hrc_b1 (u_le_scale_pow W 1 U))
  have hExp_F1 : FVecEq Γ₂ (modExpConst k m g (mulVecW A (bitVec W b)))
      (modExpConst k m g (zeroVec W)) (bprScale W ^ 14 * U) := by
    have hc := frege_modExpConst_congr (M := M_b1) (m := m) (g := g)
      (mulVecW A (bitVec W b)) (zeroVec W)
      hk hm2 hmk hΓ₂_b1 hAb_b1 (maxSz_mono (maxSz_zeroVec W) hMb1_1) hMb1_1 hAb_0
    refine fveceq_mono hc ?_
    have hsum : modExpUnit k M_b1 + (bprScale W ^ 2 * U + ruleCost7 (addSz W M_b1)) ≤
        bprScale W ^ 3 * U := by
      rw [← Nat.add_assoc]
      exact scale_absorb3 (W := W) (d := 2)
        (Nat.le_trans hmeu_U (u_le_scale_pow W 2 U))
        (Nat.le_refl _)
        (Nat.le_trans hrc7_a_b1 (u_le_scale_pow W 2 U))
    calc bprScale W ^ 11 * _ ≤ bprScale W ^ 11 * (bprScale W ^ 3 * U) := Nat.mul_le_mul_left _ hsum
      _ = bprScale W ^ 14 * U := scale_pow_mul W 11 3 U
  have hExp_F2 : FVecEq Γ₂ (modExpConst k m g (zeroVec W)) (oneVec W) (bprScale W ^ 11 * U) :=
    fveceq_mono (frege_modExpConst_zeroVec (M := M_b1) (m := m) (g := g) hk hm2 hmk hΓ₂_b1 hMb1_1)
      (Nat.mul_le_mul_left _ hmeu_U)
  have hIte_F : FVecEq Γ₂ (iteVec b (modExpConst k m g A) (oneVec W)) (oneVec W)
      (bprScale W ^ 1 * U) := by
    have hi := frege_iteVec_false (M := M_e) hΓ₂_e (Nat.le_trans hb hM_e) hEA_e h1_e hb_bot
    exact fveceq_mono hi (scale_absorb2 (W := W) (d := 0)
      (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _) (by rw [Nat.pow_zero, Nat.one_mul]; exact hrc7_e))
  have hBr2 : FDerives Γ₂ ((modExpConst k m g (mulVecW A (bitVec W b)) j).iff
      (iteVec b (modExpConst k m g A) (oneVec W) j)) (bprScale W ^ 15 * U) := by
    have hExp_01 := fderives_iff_trans hΓ₂_e (hLHS_e j)
      (maxSz_modExpConst (maxSz_mono (maxSz_zeroVec W) hMb1_1) hMb1_1 j) (h1_e j)
      (hExp_F1 j) (hExp_F2 j)
    have hsym := fderives_iff_symm hΓ₂_eb1 (hRHS_eb1 j) (Nat.le_trans (h1_e j) hMe_eb1) (hIte_F j)
    have htr := fderives_iff_trans hΓ₂_eb1 (Nat.le_trans (hLHS_e j) hMe_eb1)
      (Nat.le_trans (h1_e j) hMe_eb1) (hRHS_eb1 j) hExp_01 hsym
    refine htr.mono ?_
    have h01_le : bprScale W ^ 14 * U + bprScale W ^ 11 * U + ruleCost M_e ≤
        3 * (bprScale W ^ 14 * U) := by
      have ha : bprScale W ^ 11 * U ≤ bprScale W ^ 14 * U :=
        Nat.mul_le_mul_right U (bprScale_pow_le (by decide))
      have hb' : ruleCost M_e ≤ bprScale W ^ 14 * U :=
        Nat.le_trans hrc_e (u_le_scale_pow W 14 U)
      have hg : ∀ x y z : Nat, y ≤ x → z ≤ x → x + y + z ≤ 3 * x := fun _ _ _ _ _ => by omega
      exact hg _ _ _ ha hb'
    have hsym_le : bprScale W ^ 1 * U + ruleCost M_eb1 ≤ 2 * (bprScale W ^ 14 * U) := by
      have ha : bprScale W ^ 1 * U ≤ bprScale W ^ 14 * U :=
        Nat.mul_le_mul_right U (bprScale_pow_le (by decide))
      have hb' : ruleCost M_eb1 ≤ bprScale W ^ 14 * U :=
        Nat.le_trans hrc_eb1 (u_le_scale_pow W 14 U)
      have hg : ∀ x y u : Nat, x ≤ u → y ≤ u → x + y ≤ 2 * u := fun _ _ _ _ _ => by omega
      exact hg _ _ _ ha hb'
    have htot : (bprScale W ^ 14 * U + bprScale W ^ 11 * U + ruleCost M_e) +
        (bprScale W ^ 1 * U + ruleCost M_eb1) + ruleCost M_eb1 ≤ 6 * (bprScale W ^ 14 * U) := by
      have hc' : ruleCost M_eb1 ≤ bprScale W ^ 14 * U :=
        Nat.le_trans hrc_eb1 (u_le_scale_pow W 14 U)
      have hg : ∀ p q r u : Nat, p ≤ 3 * u → q ≤ 2 * u → r ≤ u → p + q + r ≤ 6 * u :=
        fun _ _ _ _ _ _ _ => by omega
      exact hg _ _ _ _ h01_le hsym_le hc'
    calc _ ≤ 6 * (bprScale W ^ 14 * U) := htot
      _ ≤ bprScale W * (bprScale W ^ 14 * U) := Nat.mul_le_mul_right _ (c_le_bprScale (by decide))
      _ = bprScale W ^ 15 * U := by
          rw [← Nat.mul_assoc, Nat.mul_comm (bprScale W), ← Nat.pow_succ]
  -- Combine Branch 1 and Branch 2 via `fderives_caseSplit`
  have hcs := fderives_caseSplit hBr1 hBr2
  refine hcs.mono ?_
  let goalJ := (modExpConst k m g (mulVecW A (bitVec W b)) j).iff
    (iteVec b (modExpConst k m g A) (oneVec W) j)
  have hgoal_b2 : goalJ.bSize ≤ barSzN W 2 M_e := by
    have h1 : goalJ.bSize ≤ addSz W M_eb1 := by
      have hl := Nat.le_trans (hLHS_e j) hMe_eb1
      have hr := hRHS_eb1 j
      have h45 := four_add_five_le_addSz W M_eb1
      dsimp only [goalJ, BForm.iff, BForm.bSize]
      have hg : ∀ l r m a : Nat, l ≤ m → r ≤ m → 4 * m + 5 ≤ a →
          (l + r + 1) + (r + l + 1) + 1 ≤ a := fun _ _ _ _ _ _ _ => by omega
      exact hg _ _ M_eb1 (addSz W M_eb1) hl hr h45
    exact Nat.le_trans h1 (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M_eb1))
  have hcs_ov : 60000 * (Γ.bSize + b.bSize + goalJ.bSize) + 120000 ≤ U := by
    have hsum_b2 : Γ.bSize + b.bSize + goalJ.bSize ≤ 3 * barSzN W 2 M_e := by
      have hg1 : Γ.bSize ≤ barSzN W 2 M_e :=
        Nat.le_trans hΓ (Nat.le_trans hM_e (barSzN_le_add W M_e 0 2))
      have hb1 : b.bSize ≤ barSzN W 2 M_e :=
        Nat.le_trans hb (Nat.le_trans hM_e (barSzN_le_add W M_e 0 2))
      have hg : ∀ x y z m : Nat, x ≤ m → y ≤ m → z ≤ m → x + y + z ≤ 3 * m :=
        fun _ _ _ _ _ _ _ => by omega
      exact hg _ _ _ _ hg1 hb1 hgoal_b2
    have hrc_b3 : 60000 * (3 * barSzN W 2 M_e) + 120000 ≤ ruleCost (barSzN W 2 M_e) := by
      have hg : ∀ m : Nat, 60000 * (3 * m) + 120000 ≤ 2 * 10 ^ 10 * (m + 1) :=
        fun _ => by omega
      exact hg (barSzN W 2 M_e)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 60000 hsum_b2) 120000)
      (Nat.le_trans hrc_b3
        (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W (barSzN W 2 M_e)).1
          (le_addSz W _).1)) (hbarN 2 (by decide))))
  rw [Nat.add_assoc (bprScale W ^ 15 * U + bprScale W ^ 15 * U)]
  exact scale_absorb3 (W := W) (d := 15)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans hcs_ov (u_le_scale_pow W 15 U))


/-! ### MSB-First Repeated-Squaring Step Formulas & Polynomial-Size Frege Soundness -/

/-- Step-`t` base factor `iteVec (e[k - 1 - t]) base 1` for MSB-first repeated squaring. -/
def repSqFactor (k : Nat) (base e : BVec (bprW k)) (t : Nat) : BVec (bprW k) :=
  if ht : k - 1 - t < bprW k then
    iteVec (e ⟨k - 1 - t, ht⟩) base (oneVec (bprW k))
  else
    oneVec (bprW k)

/-- Formula size bound `(repSqFactor k base e t).maxSz (addSz (bprW k) M)`. -/
theorem maxSz_repSqFactor {k M : Nat} {base e : BVec (bprW k)}
    (hbase : base.maxSz M) (he : e.maxSz M) (hM : 1 ≤ M) (t : Nat) :
    (repSqFactor k base e t).maxSz (addSz (bprW k) M) := by
  dsimp only [repSqFactor]
  split
  · rename_i ht
    exact maxSz_mono (maxSz_iteVec (he ⟨k - 1 - t, ht⟩) hbase
      (maxSz_mono (maxSz_constVec (bprW k) 1) hM))
      (Nat.le_trans (Nat.le_succ _) (four_add_five_le_addSz (bprW k) M))
  · exact maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hM (le_addSz (bprW k) M).1)

/-- Single repeated-squaring Euclidean division step:
`(u_cur * u_cur) * factor_t = u_next + q_t * m ∧ u_next < m ∧ q_t < 2^{3 * k + 1}`.
Explicitly padding Alice/Bob's private quotient witness `q_t` with zeros in its `2 * k + 1`
leading bits (via `padVarVec (bprW k) (3 * k)`) already enforces `q_t < 2^{3 * k}` syntactically,
and `ltVec q_t (constVec (bprW k) (2 ^ (3 * k)))` ensures it in Frege even for arbitrary `BVec`s! -/
def repSqStepForm (k m : Nat) (base e u_cur u_next q_t : BVec (bprW k)) (t : Nat) : BForm :=
  .and
    (vecEqForm
      (mulVecW (mulVecW u_cur u_cur) (repSqFactor k base e t))
      (addVecW u_next (mulVecW q_t (constVec (bprW k) m))))
    (.and
      (ltVec u_next (constVec (bprW k) m))
      (ltVec q_t (constVec (bprW k) (2 ^ (3 * k)))))

/-- Formula size bound `(repSqStepForm ...).bSize ≤ barSzN (bprW k) 4 M` without unfolding `barSz`. -/
theorem bSize_repSqStepForm_le {k M : Nat} (m : Nat) {base e u_cur u_next q_t : BVec (bprW k)}
    (hbase : base.maxSz M) (he : e.maxSz M) (huc : u_cur.maxSz M)
    (hun : u_next.maxSz M) (hq : q_t.maxSz M) (hM : 1 ≤ M) (t : Nat) :
    (repSqStepForm k m base e u_cur u_next q_t t).bSize ≤ barSzN (bprW k) 4 M := by
  let W := bprW k
  let M1 := barSzN W 1 M
  let M2 := barSzN W 2 M
  let M3 := barSzN W 3 M
  have hM_1 : M ≤ M1 := barSzN_le_add W M 0 1
  have huu : (mulVecW u_cur u_cur).maxSz M1 :=
    maxSz_mono (maxSz_mulVecW_simple huc huc) (mulSz_le_barSz W M)
  have hrf : (repSqFactor k base e t).maxSz M1 :=
    maxSz_mono (maxSz_repSqFactor hbase he hM t)
      (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M))
  have hprod : (mulVecW (mulVecW u_cur u_cur) (repSqFactor k base e t)).maxSz M2 :=
    maxSz_mono (maxSz_mulVecW_simple huu hrf) (mulSz_le_barSz W M1)
  have hqm : (mulVecW q_t (constVec W m)).maxSz M1 :=
    maxSz_mono (maxSz_mulVecW_simple hq (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_le_barSz W M)
  have hrhs : (addVecW u_next (mulVecW q_t (constVec W m))).maxSz M2 :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hun hM_1) hqm)
      (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M1))
  have heq_sz : (vecEqForm _ _).bSize ≤ M3 :=
    Nat.le_trans (bSize_vecEqForm_le hprod hrhs)
      (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M2))
  have hlt1_sz : (ltVec u_next (constVec W m)).bSize ≤ M1 :=
    Nat.le_trans (bSize_ltVec_addSz hun (maxSz_mono (maxSz_constVec W m) hM))
      (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M))
  have hlt2_sz : (ltVec q_t (constVec W (2 ^ (3 * k)))).bSize ≤ M1 :=
    Nat.le_trans (bSize_ltVec_addSz hq (maxSz_mono (maxSz_constVec W (2 ^ (3 * k))) hM))
      (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M))
  have hlt_sz : (BForm.and (ltVec u_next (constVec W m))
      (ltVec q_t (constVec W (2 ^ (3 * k))))).bSize ≤ M2 :=
    Nat.le_trans (bSize_and_le_addSz hlt1_sz hlt2_sz)
      (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M1))
  exact Nat.le_trans (bSize_and_le_addSz heq_sz (Nat.le_trans hlt_sz (barSzN_le_add W M 2 1)))
    (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M3))

/-- Prefix conjunction of the first `r` MSB-first repeated-squaring step formulas. -/
def repSqSteps (k m : Nat) (base e : BVec (bprW k))
    (u q : Nat → BVec (bprW k)) : Nat → BForm
  | 0 => .top
  | r + 1 =>
      .and (repSqSteps k m base e u q r)
        (repSqStepForm k m base e (u r) (u (r + 1)) (q r) r)

/-- Formula size bound `(repSqSteps k m base e u q r).bSize ≤ (r + 1) * (barSzN (bprW k) 4 M + 1)`. -/
theorem bSize_repSqSteps_le {k M : Nat} (m : Nat) {base e : BVec (bprW k)} {u q : Nat → BVec (bprW k)}
    (hbase : base.maxSz M) (he : e.maxSz M) (hu : ∀ i, (u i).maxSz M) (hq : ∀ i, (q i).maxSz M)
    (hM : 1 ≤ M) :
    ∀ r : Nat, (repSqSteps k m base e u q r).bSize ≤ (r + 1) * (barSzN (bprW k) 4 M + 1)
  | 0 => by dsimp only [repSqSteps, BForm.bSize]; omega
  | r + 1 => by
      have ih := bSize_repSqSteps_le m hbase he hu hq hM r
      have hst := bSize_repSqStepForm_le m hbase he (hu r) (hu (r + 1)) (hq r) hM r
      dsimp only [repSqSteps, BForm.bSize]
      rw [show r + 1 + 1 = (r + 1) + 1 from rfl, Nat.add_mul (r + 1) 1, Nat.one_mul]
      have hg : ∀ a b x m4 : Nat, a ≤ x → b ≤ m4 → a + b + 1 ≤ x + (m4 + 1) :=
        fun _ _ _ _ _ _ => by omega
      exact hg _ _ _ _ ih hst

/-- Sequence packaging `[uInit, uMid_1, ..., uMid_{k-1}, uOut]` for `k`-step repeated squaring. -/
def repSqUSeq {W : Nat} (k : Nat) (uInit uOut : BVec W) (uMid : Fin k → BVec W) (t : Nat) : BVec W :=
  if t = 0 then uInit
  else if ht : t < k then uMid ⟨t, ht⟩
  else uOut

/-- Extract step `t < r` from `FDerives Γ (repSqSteps k m base e u q r) S`. -/
theorem fderives_repSqSteps_proj {k m M S : Nat} {Γ : BForm}
    {base e : BVec (bprW k)} {u q : Nat → BVec (bprW k)}
    (hΓ : Γ.bSize ≤ M) (hbase : base.maxSz M) (he : e.maxSz M) (hM : 1 ≤ M)
    (hu : ∀ i, (u i).maxSz M) (hq : ∀ i, (q i).maxSz M) :
    ∀ {r t : Nat}, t < r →
      (repSqSteps k m base e u q r).bSize ≤ M →
      FDerives Γ (repSqSteps k m base e u q r) S →
      FDerives Γ (repSqStepForm k m base e (u t) (u (t + 1)) (q t) t)
        (S + (r - t) * ruleCost (barSzN (bprW k) 4 M))
  | 0, _, ht, _, _ => False.elim (Nat.not_lt_zero _ ht)
  | r + 1, t, ht, hsz, hd => by
      let W := bprW k
      let M_b4 := barSzN W 4 M
      have hM_b4 : M ≤ M_b4 := barSzN_le_add W M 0 4
      if htr : t = r then
        subst htr
        have her := fderives_andER hd
        rw [Nat.add_sub_cancel_left, Nat.one_mul]
        refine her.mono ?_
        have hΓ4 := Nat.le_trans hΓ hM_b4
        have hsz4 := Nat.le_trans hsz hM_b4
        have hst := bSize_repSqStepForm_le m hbase he (hu t) (hu (t + 1)) (hq t) hM t
        dsimp only [repSqSteps, BForm.bSize] at hsz4
        have hg : ∀ s g a b m4 : Nat, g ≤ m4 → a + b + 1 ≤ m4 → b ≤ m4 →
            s + 10 * g + 10 * a + 18 * b + 30 ≤ s + 2 * 10 ^ 10 * (m4 + 1) :=
          fun _ _ _ _ _ _ _ _ => by omega
        exact hg S Γ.bSize _ _ M_b4 hΓ4 hsz4 hst
      else
        have hlt : t < r := by omega
        have hel : FDerives Γ (repSqSteps k m base e u q r) (S + ruleCost M_b4) := by
          refine (fderives_andEL hd).mono ?_
          have hΓ4 := Nat.le_trans hΓ hM_b4
          have hsz4 := Nat.le_trans hsz hM_b4
          dsimp only [repSqSteps, BForm.bSize] at hsz4
          have hg : ∀ s g a b m4 : Nat, g ≤ m4 → a + b + 1 ≤ m4 →
              s + 10 * g + 18 * a + 10 * b + 30 ≤ s + 2 * 10 ^ 10 * (m4 + 1) :=
            fun _ _ _ _ _ _ _ => by omega
          exact hg S Γ.bSize _ _ M_b4 hΓ4 hsz4
        have hsz_prev : (repSqSteps k m base e u q r).bSize ≤ M := by
          dsimp only [repSqSteps, BForm.bSize] at hsz
          have hg : ∀ a b m0 : Nat, a + b + 1 ≤ m0 → a ≤ m0 := fun _ _ _ _ => by omega
          exact hg _ _ M hsz
        have ih := fderives_repSqSteps_proj hΓ hbase he hM hu hq hlt hsz_prev hel
        have hsub : r + 1 - t = 1 + (r - t) := by omega
        rw [hsub, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
        exact ih

private theorem to_bar0 {W d₁ d₂ U X : Nat} (hx : X ≤ bprScale W ^ d₁ * U) (hd : d₁ ≤ d₂) :
    X ≤ (W + 16) ^ 0 * (bprScale W ^ d₂ * U) := by
  rw [Nat.pow_zero, Nat.one_mul]
  exact Nat.le_trans hx (Nat.mul_le_mul_right U (bprScale_pow_le hd))

private theorem fveceq_to_bar0 {W d₁ d₂ U : Nat} {Γ : BForm} {A B : BVec W}
    (h : FVecEq Γ A B (bprScale W ^ d₁ * U)) (hd : d₁ ≤ d₂) :
    FVecEq Γ A B ((W + 16) ^ 0 * (bprScale W ^ d₂ * U)) :=
  fveceq_mono h (to_bar0 (Nat.le_refl _) hd)

private theorem barStep_trans_aux (W X : Nat) :
    barStep W (mulSz W (addSz W X)) ≤ barStep W (barSz W X) :=
  barStep_mono (by
    dsimp only [barSz]
    exact Nat.le_trans (mulSz_mono (le_addSz W _).1)
      (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))

private theorem k_le_bprW (k : Nat) : k ≤ bprW k := by
  unfold bprW bprKM bprKP bprKp bprB; omega

private theorem cut4k10_width (k : Nat) : 2 * (4 * k + 10) + 4 ≤ bprW k := by
  unfold bprW bprKM bprKP bprKp bprB; omega

/-- Uniform proof-cost unit for `frege_repSq_modExpConst`. -/
def repSqUnit (k M S₀ : Nat) : Nat :=
  let W := bprW k
  let M_exp := barSzN W 5 M
  let M_base := modExpSz k M_exp + modExpAddModSz k M_exp
  S₀ +
    modExpUnit k (barSzN W 1 M) +
    barStep W (barSzN W 4 (modExpSz k (barSzN W 1 M))) +
    modExpUnit k M_exp +
    modExpAddUnit k M_exp 0 +
    barStep W (barSzN W 8 M_base)

private theorem le_repSqUnit_S0 (k M S₀ : Nat) : S₀ ≤ repSqUnit k M S₀ := by
  dsimp only [repSqUnit]
  exact Nat.le_trans (Nat.le_add_right S₀ _)
    (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem le_repSqUnit_meu1 (k M S₀ : Nat) :
    modExpUnit k (barSzN (bprW k) 1 M) +
      barStep (bprW k) (barSzN (bprW k) 4 (modExpSz k (barSzN (bprW k) 1 M))) ≤
    repSqUnit k M S₀ := by
  dsimp only [repSqUnit]
  have h1 : modExpUnit k (barSzN (bprW k) 1 M) +
      barStep (bprW k) (barSzN (bprW k) 4 (modExpSz k (barSzN (bprW k) 1 M))) ≤
      S₀ + modExpUnit k (barSzN (bprW k) 1 M) +
      barStep (bprW k) (barSzN (bprW k) 4 (modExpSz k (barSzN (bprW k) 1 M))) := by
    rw [Nat.add_assoc S₀]; exact Nat.le_add_left _ S₀
  exact Nat.le_trans h1
    (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

private theorem le_repSqUnit_meuExp (k M S₀ : Nat) :
    modExpUnit k (barSzN (bprW k) 5 M) ≤ repSqUnit k M S₀ := by
  dsimp only [repSqUnit]
  exact Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem le_repSqUnit_meau0 (k M S₀ : Nat) :
    modExpAddUnit k (barSzN (bprW k) 5 M) 0 ≤ repSqUnit k M S₀ := by
  dsimp only [repSqUnit]
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem le_repSqUnit_bar8 (k M S₀ : Nat) :
    barStep (bprW k)
      (barSzN (bprW k) 8
        (modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M))) ≤
    repSqUnit k M S₀ := by
  dsimp only [repSqUnit]; exact Nat.le_add_left _ _

/-- `repSqUnit k (M k) (S₀ k)` is polynomially bounded in `k` whenever `M` and `S₀` are. -/
theorem isPolyBound_repSqUnit {M S₀ : Nat → Nat} (hM : IsPolyBound M) (hS : IsPolyBound S₀) :
    IsPolyBound (fun k => repSqUnit k (M k) (S₀ k)) := by
  dsimp only [repSqUnit]
  have hW := isPolyBound_bprW
  have hM1 := isPolyBound_barSzN hW hM 1
  have hMexp := isPolyBound_barSzN hW hM 5
  have hMbase := isPolyBound_add (isPolyBound_modExpSz hMexp) (isPolyBound_modExpAddModSz hMexp)
  exact isPolyBound_add
    (isPolyBound_add
      (isPolyBound_add
        (isPolyBound_add
          (isPolyBound_add hS (isPolyBound_modExpUnit hM1))
          (isPolyBound_barStep hW (isPolyBound_barSzN hW (isPolyBound_modExpSz hM1) 4)))
        (isPolyBound_modExpUnit hMexp))
      (isPolyBound_modExpAddUnit hMexp (isPolyBound_const 0)))
    (isPolyBound_barStep hW (isPolyBound_barSzN hW hMbase 8))

attribute [irreducible] repSqUnit

private theorem mul_le_pow1_mul {W a U : Nat} (h : a ≤ bprScale W * U) :
    a ≤ bprScale W ^ 1 * U := by
  rw [Nat.pow_one]; exact h

private theorem repSq_hbar_base {k M S₀ : Nat} :
    ∀ n ≤ 8, barStep (bprW k) (barSzN (bprW k) n
      (modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M))) ≤
      repSqUnit k M S₀ := fun n hn => by
  have h := barSzN_le_add (bprW k)
    (modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M)) n (8 - n)
  rw [show n + (8 - n) = 8 by omega] at h
  exact Nat.le_trans (barStep_mono h) (le_repSqUnit_bar8 k M S₀)

private theorem repSq_hbar_exp {k M S₀ : Nat} (hM : 1 ≤ M) :
    ∀ n ≤ 8, barStep (bprW k) (barSzN (bprW k) n (barSzN (bprW k) 5 M)) ≤
      repSqUnit k M S₀ := fun n hn => by
  have hM_exp : M ≤ barSzN (bprW k) 5 M := barSzN_le_add (bprW k) M 0 5
  have hMexp_base : barSzN (bprW k) 5 M ≤
      modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M) :=
    Nat.le_trans (le_modExpSz k _ (Nat.le_trans hM hM_exp)) (Nat.le_add_right _ _)
  exact Nat.le_trans (barStep_mono (barSzN_mono n hMexp_base)) (repSq_hbar_base n hn)

private theorem barSzN_zero (W X : Nat) : barSzN W 0 X = X := rfl

private theorem barSzN_one (W X : Nat) : barSz W X = barSzN W 1 X := rfl

private theorem mulSz_le_barSzN1 (W X : Nat) : mulSz W X ≤ barSzN W 1 X := by
  have h := mulSz_le_barSz W X
  rw [barSzN_one] at h
  exact h

private theorem addSz2_le_barSzN1 (W X : Nat) : addSz W (addSz W X) ≤ barSzN W 1 X := by
  have h := addSz2_le_barSz W X
  rw [barSzN_one] at h
  exact h

private theorem addSz2_le_barSzN_succ (W M n : Nat) :
    addSz W (addSz W (barSzN W n M)) ≤ barSzN W (n + 1) M := by
  have h := addSz2_le_barSz W (barSzN W n M)
  rw [barSzN_one, barSzN_add, Nat.add_comm 1 n] at h
  exact h

private theorem addSz_mulSz_le_barSzN_succ (W M n : Nat) :
    addSz W (mulSz W (barSzN W n M)) ≤ barSzN W (n + 1) M := by
  have h := addSz_mulSz_le_barSz W (barSzN W n M)
  rw [barSzN_one, barSzN_add, Nat.add_comm 1 n] at h
  exact h

private theorem barStep_trans_barSzN_aux (W M n : Nat) :
    barStep W (mulSz W (addSz W (barSzN W n M))) ≤ barStep W (barSzN W (n + 1) M) := by
  have h := barStep_trans_aux W (barSzN W n M)
  rw [barSzN_one, barSzN_add, Nat.add_comm 1 n] at h
  exact h

private theorem mulSz_le_barSzN_succ (W M n : Nat) :
    mulSz W (barSzN W n M) ≤ barSzN W (n + 1) M := by
  have h := mulSz_le_barSz W (barSzN W n M)
  rw [barSzN_one, barSzN_add, Nat.add_comm 1 n] at h
  exact h

private theorem barStep_barSz_barSzN_le {W M n U : Nat}
    (h : barStep W (barSzN W (n + 1) M) ≤ U) :
    barStep W (barSz W (barSzN W n M)) ≤ U := by
  rw [barSzN_one, barSzN_add, Nat.add_comm 1 n]
  exact h

private theorem maxSz_barSz_barSzN_le {W M n : Nat} {A : BVec W}
    (h : A.maxSz (barSz W (barSzN W n M))) :
    A.maxSz (barSzN W (n + 1) M) := by
  rw [barSzN_one, barSzN_add, Nat.add_comm 1 n] at h
  exact h

private theorem ruleCost_le_barStep_barSzN_succ (W M n : Nat) :
    ruleCost (4 * addSz W (mulSz W (barSzN W n M)) + 5) ≤ barStep W (barSzN W (n + 1) M) := by
  have h1 : 4 * addSz W (mulSz W (barSzN W n M)) + 5 ≤
      addSz W (barSz W (barSz W (barSzN W n M))) :=
    Nat.le_trans (four_add_five_le_addSz W (addSz W (mulSz W (barSzN W n M))))
      (Nat.le_trans (addSz_mono (addSz_mulSz_le_barSz W (barSzN W n M)))
        (addSz_mono (le_barSz W (barSz W (barSzN W n M))).1))
  have hle := ruleCost_le_barStep h1
  rw [barSzN_one, barSzN_add, Nat.add_comm 1 n] at hle
  exact hle

private theorem repSq_hbar0_base {k M S₀ : Nat} :
    barStep (bprW k) (modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M)) ≤
      repSqUnit k M S₀ := by
  have h := repSq_hbar_base (k := k) (M := M) (S₀ := S₀) 0 (by decide)
  rw [barSzN_zero] at h
  exact h

private theorem repSq_hbar0_exp {k M S₀ : Nat} (hM : 1 ≤ M) :
    barStep (bprW k) (barSzN (bprW k) 5 M) ≤ repSqUnit k M S₀ := by
  have h := repSq_hbar_exp (k := k) (M := M) (S₀ := S₀) hM 0 (by decide)
  rw [barSzN_zero] at h
  exact h

private theorem repSq_hbar_M {k M S₀ : Nat} (hM : 1 ≤ M) :
    ∀ n ≤ 3, barStep (bprW k) (barSzN (bprW k) n M) ≤ repSqUnit k M S₀ := fun n hn => by
  have h := barSzN_le_add (bprW k) M n (5 - n)
  rw [show n + (5 - n) = 5 by omega] at h
  exact Nat.le_trans (barStep_mono h) (repSq_hbar0_exp hM)

private theorem repSq_hbar0_M {k M S₀ : Nat} (hM : 1 ≤ M) :
    barStep (bprW k) M ≤ repSqUnit k M S₀ := by
  have h := repSq_hbar_M (k := k) (M := M) (S₀ := S₀) hM 0 (by decide)
  rw [barSzN_zero] at h
  exact h

private theorem frege_repSq_factor_eq_bit {k M S₀ m g t : Nat} {Γ : BForm}
    {base baseExp e : BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (ht : t < k)
    (hΓ : Γ.bSize ≤ M) (hbase : base.maxSz M) (hbE : baseExp.maxSz M) (he : e.maxSz M)
    (hM : 1 ≤ M)
    (hbase_eq : FVecEq Γ base (modExpConst k m g baseExp) S₀) :
    let W := bprW k
    let U := repSqUnit k M S₀
    let htW : k - 1 - t < W := Nat.lt_of_lt_of_le (by omega) (k_le_bprW k)
    let B_t := bitVec W (e ⟨k - 1 - t, htW⟩)
    let E_bit := modExpConst k m g (mulVecW baseExp B_t)
    FVecEq Γ (repSqFactor k base e t) E_bit (bprScale W ^ 18 * U) := by
  intro W U htW B_t E_bit
  have hM_exp : M ≤ barSzN W 5 M := barSzN_le_add W M 0 5
  have hMexp_1 : 1 ≤ barSzN W 5 M := Nat.le_trans hM hM_exp
  have hExp_base : modExpSz k (barSzN W 5 M) ≤
      modExpSz k (barSzN W 5 M) + modExpAddModSz k (barSzN W 5 M) := Nat.le_add_right _ _
  let M_base := modExpSz k (barSzN W 5 M) + modExpAddModSz k (barSzN W 5 M)
  have hM_base : M ≤ M_base := Nat.le_trans hM_exp (Nat.le_trans (le_modExpSz k _ hMexp_1) hExp_base)
  have hMbase_1 : 1 ≤ M_base := Nat.le_trans hM hM_base
  have hS0_U : S₀ ≤ U := le_repSqUnit_S0 k M S₀
  have hmeu1_U : modExpUnit k (barSzN W 1 M) + barStep W (barSzN W 4 (modExpSz k (barSzN W 1 M))) ≤ U :=
    le_repSqUnit_meu1 k M S₀
  let b := e ⟨k - 1 - t, htW⟩
  have hb_M : b.bSize ≤ M := he _
  have hrf_def : repSqFactor k base e t = iteVec b base (oneVec W) := by
    dsimp only [repSqFactor]
    have ht_lt : k - 1 - t < bprW k := htW
    simp only [ht_lt, ↓reduceDIte]
    rfl
  have hEbE_sz : (modExpConst k m g baseExp).maxSz M_base :=
    maxSz_mono (maxSz_modExpConst (maxSz_mono hbE hM_exp) hMexp_1) hExp_base
  have hite_cong : FVecEq Γ (iteVec b base (oneVec W))
      (iteVec b (modExpConst k m g baseExp) (oneVec W)) (bprScale W ^ 1 * U) := fun j => by
    have h1_sz : (oneVec W j).bSize ≤ M_base := Nat.le_trans (maxSz_constVec W 1 j) hMbase_1
    have h1_ref : FDerives Γ ((oneVec W j).iff (oneVec W j)) (ruleCost M_base) :=
      (fderives_iff_refl Γ (oneVec W j)).mono (by
        have hg := Nat.le_trans hΓ hM_base
        have hg1 : ∀ x y z : Nat, x ≤ z → y ≤ z → 100 * (x + y) + 100 ≤ 2 * 10 ^ 10 * (z + 1) :=
          fun _ _ _ _ _ => by omega
        exact hg1 Γ.bSize (oneVec W j).bSize M_base hg h1_sz)
    have hb_ref : FDerives Γ (b.iff b) (ruleCost M_base) :=
      (fderives_iff_refl Γ b).mono (by
        have hg := Nat.le_trans hΓ hM_base; have hbb := Nat.le_trans hb_M hM_base
        have hg1 : ∀ x y z : Nat, x ≤ z → y ≤ z → 100 * (x + y) + 100 ≤ 2 * 10 ^ 10 * (z + 1) :=
          fun _ _ _ _ _ => by omega
        exact hg1 Γ.bSize b.bSize M_base hg hbb)
    have hc := fderives_cong_ite (M := M_base) (Nat.le_trans hΓ hM_base)
      (Nat.le_trans hb_M hM_base) (Nat.le_trans hb_M hM_base)
      (Nat.le_trans (hbase j) hM_base) (hEbE_sz j) h1_sz h1_sz
      hb_ref (hbase_eq j) h1_ref
    have hrc : ruleCost M_base ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_base).1 (le_addSz W _).1))
        (repSq_hbar0_base)
    have hg : ∀ r s u : Nat, r ≤ u → s ≤ u → 2 * r + s + r + 16 * r ≤ 20 * u :=
      fun _ _ _ _ _ => by omega
    have h20 : 2 * ruleCost M_base + S₀ + ruleCost M_base + 16 * ruleCost M_base ≤ 20 * U :=
      hg (ruleCost M_base) S₀ U hrc hS0_U
    have h20_b : 20 ≤ bprScale W := by
      have hp2 : 20 ≤ (W + 16) ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.le_trans (by decide : 20 ≤ 16 * 16)
          (Nat.mul_le_mul (Nat.le_add_left 16 W) (Nat.le_add_left 16 W))
      exact Nat.le_trans hp2 (bar_pow_le_bprScale (by decide : 2 ≤ 200))
    have hsc : 20 * U ≤ bprScale W ^ 1 * U := by
      rw [Nat.pow_one]; exact Nat.mul_le_mul_right U h20_b
    exact hc.mono (Nat.le_trans h20 hsc)
  have hbit_law : FVecEq Γ (iteVec b (modExpConst k m g baseExp) (oneVec W)) E_bit
      (bprScale W ^ 17 * U) := by
    have hraw := frege_modExpConst_mul_bitVec (g := g) baseExp hk hm2 hmk hΓ hbE hb_M hM
    have hMb1_exp : barSzN W 1 M ≤ barSzN W 5 M := barSzN_le_add W M 1 4
    have hEbit_sz : E_bit.maxSz M_base :=
      maxSz_mono (maxSz_modExpConst (maxSz_mono
        (maxSz_mono (maxSz_mulVecW_simple hbE (maxSz_bitVec hb_M hM)) (mulSz_le_barSz W M))
        hMb1_exp) hMexp_1) hExp_base
    have hite_sz : (iteVec b (modExpConst k m g baseExp) (oneVec W)).maxSz (barSzN W 1 M_base) :=
      maxSz_mono (maxSz_iteVec (Nat.le_trans hb_M hM_base) hEbE_sz
        (maxSz_mono (maxSz_constVec W 1) hMbase_1))
        (Nat.le_trans (Nat.le_succ _)
          (Nat.le_trans (four_add_five_le_addSz W M_base)
            (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M_base))))
    have hsym := fveceq_symm (M := barSzN W 1 M_base)
      (Nat.le_trans hΓ (Nat.le_trans hM_base (barSzN_le_add W M_base 0 1)))
      (maxSz_mono hEbit_sz (barSzN_le_add W M_base 0 1)) hite_sz
      (fveceq_mono hraw (Nat.mul_le_mul_left _ hmeu1_U))
    exact fveceq_mono hsym (scale_absorb2 (W := W) (d := 16) (Nat.le_refl _)
      (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
        (Nat.le_trans (le_barSz W (barSzN W 1 M_base)).1 (le_addSz W _).1))
        (repSq_hbar_base 1 (by decide))) (u_le_scale_pow W 16 U)))
  rw [hrf_def]
  have hMb1_exp : barSzN W 1 M ≤ barSzN W 5 M := barSzN_le_add W M 1 4
  have hEbit_sz : E_bit.maxSz M_base :=
    maxSz_mono (maxSz_modExpConst (maxSz_mono
      (maxSz_mono (maxSz_mulVecW_simple hbE (maxSz_bitVec hb_M hM)) (mulSz_le_barSz W M))
      hMb1_exp) hMexp_1) hExp_base
  have htr := fveceq_trans (M := barSzN W 1 M_base)
    (Nat.le_trans hΓ (Nat.le_trans hM_base (barSzN_le_add W M_base 0 1)))
    (maxSz_mono (maxSz_iteVec (Nat.le_trans hb_M hM_base) (maxSz_mono hbase hM_base)
      (maxSz_mono (maxSz_constVec W 1) hMbase_1))
      (Nat.le_trans (Nat.le_succ _)
        (Nat.le_trans (four_add_five_le_addSz W M_base)
          (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M_base)))))
    (maxSz_mono (maxSz_iteVec (Nat.le_trans hb_M hM_base) hEbE_sz
      (maxSz_mono (maxSz_constVec W 1) hMbase_1))
      (Nat.le_trans (Nat.le_succ _)
        (Nat.le_trans (four_add_five_le_addSz W M_base)
          (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M_base)))))
    (maxSz_mono hEbit_sz (barSzN_le_add W M_base 0 1))
    hite_cong hbit_law
  exact fveceq_mono htr (scale_absorb3 (W := W) (d := 17)
    (Nat.mul_le_mul_right U (bprScale_pow_le (by decide)))
    (Nat.le_refl _)
    (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
      (Nat.le_trans (le_barSz W (barSzN W 1 M_base)).1 (le_addSz W _).1))
      (repSq_hbar_base 1 (by decide))) (u_le_scale_pow W 17 U)))

private theorem frege_repSq_exp_arith_aux {k M S₀ t : Nat} {Γ : BForm}
    {baseExp e : BVec (bprW k)}
    (hk : 1 ≤ k) (ht : t < k)
    (hΓ : Γ.bSize ≤ M) (hbE : baseExp.maxSz M) (he : e.maxSz M) (hM : 1 ≤ M)
    (hz_bE : ZeroAbove Γ baseExp k S₀) :
    let W := bprW k
    let U := repSqUnit k M S₀
    let htW : k - 1 - t < W := Nat.lt_of_lt_of_le (by omega) (k_le_bprW k)
    let B_t := bitVec W (e ⟨k - 1 - t, htW⟩)
    let P_t := msbPrefixVec k e t
    let P_next := msbPrefixVec k e (t + 1)
    let X₁ := mulVecW baseExp P_t
    let X₂ := mulVecW baseExp (addVecW P_t P_t)
    let X_b := mulVecW baseExp B_t
    let X_next := mulVecW baseExp P_next
    ZeroAbove Γ X₁ (2 * k) (bprScale W ^ 1 * U) ∧
    ZeroAbove Γ X₂ (2 * k) (bprScale W ^ 2 * U) ∧
    FVecEq Γ (addVecW X₁ X₁) X₂ (bprScale W ^ 2 * U) ∧
    ZeroAbove Γ (addVecW X₁ X₁) (2 * k) (bprScale W ^ 3 * U) ∧
    ZeroAbove Γ X_b (2 * k) (bprScale W ^ 1 * U) ∧
    ZeroAbove Γ X_next (2 * k) (bprScale W ^ 1 * U) ∧
    FVecEq Γ (addVecW X₂ X_b) X_next (bprScale W ^ 4 * U) ∧
    ZeroAbove Γ (addVecW X₂ X_b) (2 * k) (bprScale W ^ 5 * U) := by
  intro W U htW B_t P_t P_next X₁ X₂ X_b X_next
  have hkW : k ≤ W := k_le_bprW k
  let M_exp := barSzN W 5 M
  have hM_exp : M ≤ M_exp := barSzN_le_add W M 0 5
  have hMexp_1 : 1 ≤ M_exp := Nat.le_trans hM hM_exp
  have hS0_U : S₀ ≤ U := le_repSqUnit_S0 k M S₀
  let b := e ⟨k - 1 - t, htW⟩
  have hb_M : b.bSize ≤ M := he _
  have hPt_M : P_t.maxSz M := maxSz_msbPrefixVec k he hM t
  have hPn_M : P_next.maxSz M := maxSz_msbPrefixVec k he hM (t + 1)
  have hBt_M : B_t.maxSz M := maxSz_bitVec hb_M hM
  have hX1_b1 : X₁.maxSz (barSzN W 1 M) := maxSz_mono (maxSz_mulVecW_simple hbE hPt_M) (mulSz_le_barSzN1 W M)
  have hX2_b2 : X₂.maxSz (barSzN W 2 M) :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hbE (le_addSz W M).1) (maxSz_addVecW_simple hPt_M hPt_M))
      (Nat.le_trans (mulSz_mono (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN1 W M)))
        (mulSz_le_barSzN_succ W M 1))
  have hXb_b1 : X_b.maxSz (barSzN W 1 M) := maxSz_mono (maxSz_mulVecW_simple hbE hBt_M) (mulSz_le_barSzN1 W M)
  have hXn_b1 : X_next.maxSz (barSzN W 1 M) := maxSz_mono (maxSz_mulVecW_simple hbE hPn_M) (mulSz_le_barSzN1 W M)
  have hX2_exp : X₂.maxSz M_exp := maxSz_mono hX2_b2 (barSzN_le_add W M 2 3)
  have hXn_exp : X_next.maxSz M_exp := maxSz_mono hXn_b1 (barSzN_le_add W M 1 4)
  have hrc_M : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) (repSq_hbar0_M hM)
  have hz_X1 : ZeroAbove Γ X₁ (2 * k) (bprScale W ^ 1 * U) := by
    have hz := zeroAbove_mulVecW_u hΓ hbE hPt_M hM (repSq_hbar0_M hM)
      (zeroAbove_mono hz_bE (Nat.le_refl k) (by rw [Nat.one_mul]; exact hS0_U))
      (zeroAbove_mono (zeroAbove_msbPrefixVec k e hΓ t) (Nat.le_refl t) (by rw [Nat.one_mul]; exact hrc_M))
    refine zeroAbove_mono hz (by
      have hg : ∀ t k : Nat, t < k → k + t ≤ 2 * k := fun _ _ _ => by omega
      exact hg t k ht) ?_
    have hc : (W + 16) ^ 4 * (1 + 1) + 1 ≤ bprScale W := by
      have hg : ∀ w : Nat, (w + 16) ^ 4 * (1 + 1) + 1 ≤ (w + 16) ^ 5 := fun w => by
        have h1 : 0 < w + 16 := Nat.add_pos_right w (by decide)
        have hlt : (w + 16) ^ 4 * 2 < (w + 16) ^ 4 * (w + 16) :=
          Nat.mul_lt_mul_of_pos_left (by omega : 2 < w + 16) (Nat.pow_pos h1)
        have hlt5 : (w + 16) ^ 4 * 2 < (w + 16) ^ 5 := by
          rw [Nat.pow_succ]; exact hlt
        have hg1 : ∀ a b : Nat, a * 2 < b → a * (1 + 1) + 1 ≤ b := fun _ _ h => by omega
        exact hg1 ((w + 16) ^ 4) ((w + 16) ^ 5) hlt5
      exact Nat.le_trans (hg W) (bar_pow_le_bprScale (by decide))
    rw [Nat.pow_one]; exact Nat.mul_le_mul_right U hc
  have hz_Xsh : ZeroAbove Γ (mulVecW baseExp (shiftLVec P_t 1)) (2 * k) (bprScale W ^ 1 * U) := by
    have hz_sh : ZeroAbove Γ (shiftLVec P_t 1) (t + 1) (2 * U) := by
      rw [Nat.two_mul]
      exact zeroAbove_mono (zeroAbove_shiftL1 hΓ (zeroAbove_msbPrefixVec k e hΓ t))
        (Nat.le_refl _) (Nat.add_le_add hrc_M hrc_M)
    have hz := zeroAbove_mulVecW_u hΓ hbE (maxSz_shiftLVec hPt_M hM 1) hM (repSq_hbar0_M hM)
      (zeroAbove_mono hz_bE (Nat.le_refl k) (by rw [Nat.one_mul]; exact hS0_U)) hz_sh
    refine zeroAbove_mono hz (by
      have hg : ∀ t k : Nat, t < k → k + (t + 1) ≤ 2 * k := fun _ _ _ => by omega
      exact hg t k ht) ?_
    have hc : (W + 16) ^ 4 * (1 + 2) + 1 ≤ bprScale W := by
      have hg : ∀ w : Nat, (w + 16) ^ 4 * (1 + 2) + 1 ≤ (w + 16) ^ 5 := fun w => by
        have h1 : 0 < w + 16 := Nat.add_pos_right w (by decide)
        have hlt : (w + 16) ^ 4 * 3 < (w + 16) ^ 4 * (w + 16) :=
          Nat.mul_lt_mul_of_pos_left (by omega : 3 < w + 16) (Nat.pow_pos h1)
        have hlt5 : (w + 16) ^ 4 * 3 < (w + 16) ^ 5 := by
          rw [Nat.pow_succ]; exact hlt
        have hg1 : ∀ a b : Nat, a * 3 < b → a * (1 + 2) + 1 ≤ b := fun _ _ h => by omega
        exact hg1 ((w + 16) ^ 4) ((w + 16) ^ 5) hlt5
      exact Nat.le_trans (hg W) (bar_pow_le_bprScale (by decide))
    rw [Nat.pow_one]; exact Nat.mul_le_mul_right U hc
  have heq_X2_sh : FVecEq Γ X₂ (mulVecW baseExp (shiftLVec P_t 1)) (bprScale W ^ 1 * U) := by
    have hdbl := frege_addVecW_self_eq_shiftL1 P_t hΓ hPt_M hM
    have hM1 := (le_addSz W M).1
    have ha1_a2 : addSz W M ≤ addSz W (addSz W M) := (le_addSz W _).1
    have hms_a1 : mulStep W (addSz W M) ≤ U :=
      Nat.le_trans (mulStep_le_barStep (Nat.le_trans ha1_a2 (addSz2_le_barSz W M)))
        (repSq_hbar0_M hM)
    have hrc7_a1 : ruleCost7 (addSz W M) ≤ U :=
      Nat.le_trans (rc7_le_barStep (Nat.le_trans ha1_a2 (Nat.le_trans (addSz2_le_barSz W M) (le_addSz W _).1)))
        (repSq_hbar0_M hM)
    have hc := frege_mulVecW_cong_pow (M := addSz W M) (a := 0) (b := 0) (U := U)
      (Nat.le_trans hΓ hM1) (maxSz_mono hbE hM1) (maxSz_mono hbE hM1)
      (maxSz_addVecW_simple hPt_M hPt_M) (maxSz_mono (maxSz_shiftLVec hPt_M hM 1) hM1)
      (Nat.le_trans hM hM1) hms_a1
      (by rw [Nat.pow_zero, Nat.one_mul]
          exact fveceq_mono (fveceq_refl Γ baseExp hΓ hbE) hrc_M)
      (by rw [Nat.pow_zero, Nat.one_mul]; exact fveceq_mono hdbl hrc7_a1)
    rw [Nat.pow_one]
    exact fveceq_mono hc (Nat.mul_le_mul_right U (bar_pow_le_bprScale (by decide)))
  have hz_X2 : ZeroAbove Γ X₂ (2 * k) (bprScale W ^ 2 * U) := by
    have hz := za_of_fveceq (M := M_exp) (Nat.le_trans hΓ hM_exp) hX2_exp
      (maxSz_mono (maxSz_mono (maxSz_mulVecW_simple hbE (maxSz_shiftLVec hPt_M hM 1)) (mulSz_le_barSz W M))
        (barSzN_le_add W M 1 4))
      hMexp_1 heq_X2_sh hz_Xsh
    exact zeroAbove_mono hz (Nat.le_refl _) (scale_absorb3 (W := W) (d := 1)
      (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
        (Nat.le_trans (le_barSz W M_exp).1 (le_addSz W _).1)) (repSq_hbar0_exp hM))
        (u_le_scale_pow W 1 U)))
  have heq_addX1_X2 : FVecEq Γ (addVecW X₁ X₁) X₂ (bprScale W ^ 2 * U) := by
    have hdist := frege_mulVecW_distribR hΓ hbE hPt_M hPt_M hM
    have hrs : 4 * (W + 16) * ringStep W (addSz W M) ≤ bprScale W ^ 1 * U := by
      have hrs1 : ringStep W (addSz W M) ≤ U :=
        Nat.le_trans (ringStep_le_barStep (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M)))
          (repSq_hbar0_M hM)
      have hc : 4 * (W + 16) ≤ bprScale W :=
        Nat.le_trans (by omega : 4 * (W + 16) ≤ 16 * (W + 16))
          (Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le_bprScale (by decide)))
      rw [Nat.pow_one]; exact Nat.mul_le_mul hc hrs1
    have hsym := fveceq_symm (M := M_exp) (Nat.le_trans hΓ hM_exp) hX2_exp
      (maxSz_mono (maxSz_addVecW_simple hX1_b1 hX1_b1)
        (Nat.le_trans (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W _)) (barSzN_le_add W M 2 3)))
      (fveceq_mono hdist hrs)
    exact fveceq_mono hsym (scale_absorb2 (W := W) (d := 1) (Nat.le_refl _)
      (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
        (Nat.le_trans (le_barSz W M_exp).1 (le_addSz W _).1)) (repSq_hbar0_exp hM))
        (u_le_scale_pow W 1 U)))
  have hz_addX1 : ZeroAbove Γ (addVecW X₁ X₁) (2 * k) (bprScale W ^ 3 * U) := by
    have hz := za_of_fveceq (M := M_exp) (Nat.le_trans hΓ hM_exp)
      (maxSz_mono (maxSz_addVecW_simple hX1_b1 hX1_b1)
        (Nat.le_trans (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W _)) (barSzN_le_add W M 2 3)))
      hX2_exp hMexp_1 heq_addX1_X2 hz_X2
    exact zeroAbove_mono hz (Nat.le_refl _) (scale_absorb3 (W := W) (d := 2)
      (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
        (Nat.le_trans (le_barSz W M_exp).1 (le_addSz W _).1)) (repSq_hbar0_exp hM))
        (u_le_scale_pow W 2 U)))
  have hz_Xb : ZeroAbove Γ X_b (2 * k) (bprScale W ^ 1 * U) := by
    have hz := zeroAbove_mulVecW_u hΓ hbE hBt_M hM (repSq_hbar0_M hM)
      (zeroAbove_mono hz_bE (Nat.le_refl k) (by rw [Nat.one_mul]; exact hS0_U))
      (zeroAbove_mono (zeroAbove_bitVec (b := b) hΓ) (Nat.le_refl 1) (by rw [Nat.one_mul]; exact hrc_M))
    refine zeroAbove_mono hz (by
      have hg : ∀ k : Nat, 1 ≤ k → k + 1 ≤ 2 * k := fun _ _ => by omega
      exact hg k hk) ?_
    have hc : (W + 16) ^ 4 * (1 + 1) + 1 ≤ bprScale W := by
      have hg : ∀ w : Nat, (w + 16) ^ 4 * (1 + 1) + 1 ≤ (w + 16) ^ 5 := fun w => by
        have h1 : 0 < w + 16 := Nat.add_pos_right w (by decide)
        have hlt : (w + 16) ^ 4 * 2 < (w + 16) ^ 4 * (w + 16) :=
          Nat.mul_lt_mul_of_pos_left (by omega : 2 < w + 16) (Nat.pow_pos h1)
        have hlt5 : (w + 16) ^ 4 * 2 < (w + 16) ^ 5 := by
          rw [Nat.pow_succ]; exact hlt
        have hg1 : ∀ a b : Nat, a * 2 < b → a * (1 + 1) + 1 ≤ b := fun _ _ h => by omega
        exact hg1 ((w + 16) ^ 4) ((w + 16) ^ 5) hlt5
      exact Nat.le_trans (hg W) (bar_pow_le_bprScale (by decide))
    rw [Nat.pow_one]; exact Nat.mul_le_mul_right U hc
  have hz_Xn : ZeroAbove Γ X_next (2 * k) (bprScale W ^ 1 * U) := by
    have hz := zeroAbove_mulVecW_u hΓ hbE hPn_M hM (repSq_hbar0_M hM)
      (zeroAbove_mono hz_bE (Nat.le_refl k) (by rw [Nat.one_mul]; exact hS0_U))
      (zeroAbove_mono (zeroAbove_msbPrefixVec k e hΓ (t + 1)) (Nat.le_refl _)
        (by rw [Nat.one_mul]; exact hrc_M))
    refine zeroAbove_mono hz (by
      have hg : ∀ t k : Nat, t < k → k + (t + 1) ≤ 2 * k := fun _ _ _ => by omega
      exact hg t k ht) ?_
    have hc : (W + 16) ^ 4 * (1 + 1) + 1 ≤ bprScale W := by
      have hg : ∀ w : Nat, (w + 16) ^ 4 * (1 + 1) + 1 ≤ (w + 16) ^ 5 := fun w => by
        have h1 : 0 < w + 16 := Nat.add_pos_right w (by decide)
        have hlt : (w + 16) ^ 4 * 2 < (w + 16) ^ 4 * (w + 16) :=
          Nat.mul_lt_mul_of_pos_left (by omega : 2 < w + 16) (Nat.pow_pos h1)
        have hlt5 : (w + 16) ^ 4 * 2 < (w + 16) ^ 5 := by
          rw [Nat.pow_succ]; exact hlt
        have hg1 : ∀ a b : Nat, a * 2 < b → a * (1 + 1) + 1 ≤ b := fun _ _ h => by omega
        exact hg1 ((w + 16) ^ 4) ((w + 16) ^ 5) hlt5
      exact Nat.le_trans (hg W) (bar_pow_le_bprScale (by decide))
    rw [Nat.pow_one]; exact Nat.mul_le_mul_right U hc
  have heq_sum_Xn : FVecEq Γ (addVecW X₂ X_b) X_next (bprScale W ^ 4 * U) := by
    have hM1 := (le_addSz W M).1
    have ha1_a2 : addSz W M ≤ addSz W (addSz W M) := (le_addSz W _).1
    have ha2_b1 : addSz W (addSz W M) ≤ barSzN W 1 M := addSz2_le_barSz W M
    have hdist := frege_mulVecW_distribR (M := addSz W M) (Nat.le_trans hΓ hM1)
      (maxSz_mono hbE hM1) (maxSz_addVecW_simple hPt_M hPt_M) (maxSz_mono hBt_M hM1) (Nat.le_trans hM hM1)
    have hrs : 4 * (W + 16) * ringStep W (addSz W (addSz W M)) ≤ bprScale W ^ 1 * U := by
      have hrs1 : ringStep W (addSz W (addSz W M)) ≤ U :=
        Nat.le_trans (ringStep_le_barStep ha2_b1) (repSq_hbar0_M hM)
      have hc : 4 * (W + 16) ≤ bprScale W :=
        Nat.le_trans (by omega : 4 * (W + 16) ≤ 16 * (W + 16))
          (Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le_bprScale (by decide)))
      rw [Nat.pow_one]; exact Nat.mul_le_mul hc hrs1
    have hmid_sz : (mulVecW baseExp (addVecW (addVecW P_t P_t) B_t)).maxSz M_exp :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hbE (barSzN_le_add W M 0 1))
        (maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple hPt_M hPt_M) (maxSz_mono hBt_M hM1))
          ha2_b1))
        (Nat.le_trans (mulSz_le_barSz W (barSzN W 1 M)) (barSzN_le_add W M 2 3))
    have hadd_sz : (addVecW X₂ X_b).maxSz M_exp :=
      maxSz_mono (maxSz_addVecW_simple hX2_b2 (maxSz_mono hXb_b1 (barSzN_le_add W M 1 1)))
        (Nat.le_trans (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W _)) (barSzN_le_add W M 3 2))
    have hsym := fveceq_symm (M := M_exp) (Nat.le_trans hΓ hM_exp) hmid_sz hadd_sz
      (fveceq_mono hdist hrs)
    have hpstep := frege_msbPrefixVec_step e ht hkW hΓ he hM
    have hpstep_u : FVecEq Γ (addVecW (addVecW P_t P_t) B_t) P_next (bprScale W ^ 2 * U) := by
      refine fveceq_mono hpstep ?_
      have hvs : 2 * vecStep W (addSz W M) ≤ bprScale W ^ 1 * U := by
        have h1 : vecStep W (addSz W M) ≤ U :=
          Nat.le_trans (vecStep_le_barStep (Nat.le_trans ha1_a2 (Nat.le_trans ha2_b1 (le_addSz W _).1)))
            (repSq_hbar0_M hM)
        rw [Nat.pow_one]; exact Nat.mul_le_mul (c_le_bprScale (by decide)) h1
      have hrc7 : (3 * W + 30) * ruleCost7 (addSz W M) ≤ bprScale W ^ 1 * U := by
        have h1 : ruleCost7 (addSz W M) ≤ U :=
          Nat.le_trans (rc7_le_barStep (Nat.le_trans ha1_a2 (Nat.le_trans ha2_b1 (le_addSz W _).1)))
            (repSq_hbar0_M hM)
        have hc : 3 * W + 30 ≤ bprScale W :=
          Nat.le_trans (by omega : 3 * W + 30 ≤ 16 * (W + 16))
            (Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le_bprScale (by decide)))
        rw [Nat.pow_one]; exact Nat.mul_le_mul hc h1
      exact scale_absorb2 (W := W) (d := 1) hvs hrc7
    have hcong := frege_mulVecW_cong_pow (M := barSzN W 1 M) (a := 0) (b := 0) (U := bprScale W ^ 2 * U)
      (Nat.le_trans hΓ (barSzN_le_add W M 0 1))
      (maxSz_mono hbE (barSzN_le_add W M 0 1)) (maxSz_mono hbE (barSzN_le_add W M 0 1))
      (maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple hPt_M hPt_M) (maxSz_mono hBt_M hM1))
        (addSz2_le_barSz W M))
      (maxSz_mono hPn_M (barSzN_le_add W M 0 1))
      (Nat.le_trans hM (barSzN_le_add W M 0 1))
      (Nat.le_trans (mulStep_le_barStep (le_barSz W _).1)
        (Nat.le_trans (repSq_hbar_M hM 1 (by decide)) (u_le_scale_pow W 2 U)))
      (fveceq_to_bar0 (d₁ := 0) (d₂ := 2)
        (by rw [Nat.pow_zero, Nat.one_mul]; exact fveceq_mono (fveceq_refl Γ baseExp hΓ hbE) hrc_M) (by decide))
      (fveceq_to_bar0 hpstep_u (Nat.le_refl 2))
    have hcong_u : FVecEq Γ (mulVecW baseExp (addVecW (addVecW P_t P_t) B_t)) X_next
        (bprScale W ^ 3 * U) := fveceq_mono hcong (bar_mul_bprScale_le (by decide))
    have htr := fveceq_trans (M := M_exp) (Nat.le_trans hΓ hM_exp) hadd_sz hmid_sz hXn_exp hsym hcong_u
    exact fveceq_mono htr (scale_absorb4 (W := W) (d := 3)
      (Nat.mul_le_mul_right U (bprScale_pow_le (by decide)))
      (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
        (Nat.le_trans (le_barSz W M_exp).1 (le_addSz W _).1)) (repSq_hbar0_exp hM))
        (u_le_scale_pow W 3 U))
      (Nat.le_refl _)
      (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
        (Nat.le_trans (le_barSz W M_exp).1 (le_addSz W _).1)) (repSq_hbar0_exp hM))
        (u_le_scale_pow W 3 U)))
  have hz_sum2 : ZeroAbove Γ (addVecW X₂ X_b) (2 * k) (bprScale W ^ 5 * U) := by
    have hz := za_of_fveceq (M := M_exp) (Nat.le_trans hΓ hM_exp)
      (maxSz_mono (maxSz_addVecW_simple hX2_b2 (maxSz_mono hXb_b1 (barSzN_le_add W M 1 1)))
        (Nat.le_trans (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W _)) (barSzN_le_add W M 3 2)))
      hXn_exp hMexp_1 heq_sum_Xn hz_Xn
    exact zeroAbove_mono hz (Nat.le_refl _) (scale_absorb3 (W := W) (d := 4)
      (Nat.le_refl _)
      (Nat.mul_le_mul_right U (bprScale_pow_le (by decide)))
      (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
        (Nat.le_trans (le_barSz W M_exp).1 (le_addSz W _).1)) (repSq_hbar0_exp hM))
        (u_le_scale_pow W 4 U)))
  exact ⟨hz_X1, hz_X2, heq_addX1_X2, hz_addX1, hz_Xb, hz_Xn, heq_sum_Xn, hz_sum2⟩

private theorem frege_repSq_exp_sq_mod {k M S₀ m g : Nat} {Γ : BForm}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M)
    {X₁ X₂ : BVec (bprW k)}
    (hX1 : X₁.maxSz (barSzN (bprW k) 5 M)) (hX2 : X₂.maxSz (barSzN (bprW k) 5 M))
    (hX1_b1 : X₁.maxSz (barSzN (bprW k) 1 M))
    (hz_X1 : ZeroAbove Γ X₁ (2 * k) (bprScale (bprW k) ^ 1 * repSqUnit k M S₀))
    (hz_addX1 : ZeroAbove Γ (addVecW X₁ X₁) (2 * k) (bprScale (bprW k) ^ 3 * repSqUnit k M S₀))
    (heq_addX1_X2 : FVecEq Γ (addVecW X₁ X₁) X₂ (bprScale (bprW k) ^ 2 * repSqUnit k M S₀)) :
    let W := bprW k
    let U := repSqUnit k M S₀
    let M_base := modExpSz k (barSzN W 5 M) + modExpAddModSz k (barSzN W 5 M)
    Nonempty (FModEq Γ m (2 * k + 5) (barSzN W 2 M_base)
      (mulVecW (modExpConst k m g X₁) (modExpConst k m g X₁)) (modExpConst k m g X₂) (bprScale W ^ 20 * U)) := by
  intro W U M_base
  let M_exp := barSzN W 5 M
  let E_t := modExpConst k m g X₁
  let E_2 := modExpConst k m g X₂
  have hM_exp : M ≤ M_exp := barSzN_le_add W M 0 5
  have hMexp_1 : 1 ≤ M_exp := Nat.le_trans hM hM_exp
  have hExp_base : modExpSz k M_exp ≤ M_base := Nat.le_add_right _ _
  have hAdd_base : modExpAddModSz k M_exp ≤ M_base := Nat.le_add_left _ _
  have hMexp_base : M_exp ≤ M_base := Nat.le_trans (le_modExpSz k M_exp hMexp_1) hExp_base
  have hM_base : M ≤ M_base := Nat.le_trans hM_exp hMexp_base
  have hMbase_1 : 1 ≤ M_base := Nat.le_trans hM hM_base
  have hmeu_exp_U : modExpUnit k M_exp ≤ U := le_repSqUnit_meuExp k M S₀
  have hmeau0_U : modExpAddUnit k M_exp 0 ≤ U := le_repSqUnit_meau0 k M S₀
  let Sz := bprScale W ^ 5 * U
  have hmeau_le : modExpAddUnit k M_exp Sz ≤ bprScale W ^ 6 * U := by
    have heq : modExpAddUnit k M_exp Sz = modExpAddUnit k M_exp 0 + Sz := by
      dsimp only [modExpAddUnit]; rw [Nat.add_zero]
    rw [heq]
    exact scale_absorb2 (W := W) (d := 5)
      (Nat.le_trans hmeau0_U (u_le_scale_pow W 5 U)) (Nat.le_refl _)
  have hadd1 := frege_modExpConst_add (M := M_exp) (S₀ := Sz) (m := m) (g := g) X₁ X₁
    hk hm2 hmk (Nat.le_trans hΓ hM_exp) hX1 hX1 hMexp_1
    (zeroAbove_mono hz_X1 (Nat.le_refl _) (Nat.mul_le_mul_right U (bprScale_pow_le (by decide))))
    (zeroAbove_mono hz_X1 (Nat.le_refl _) (Nat.mul_le_mul_right U (bprScale_pow_le (by decide))))
    (zeroAbove_mono hz_addX1 (Nat.le_refl _) (Nat.mul_le_mul_right U (bprScale_pow_le (by decide))))
  have hadd1_u : Nonempty (FModEq Γ m (2 * k + 4) M_base
      (mulVecW E_t E_t) (modExpConst k m g (addVecW X₁ X₁)) (bprScale W ^ 19 * U)) :=
    fmodeq_ne_mono hadd1 (Nat.le_refl _) hAdd_base
      (calc bprScale W ^ 13 * modExpAddUnit k M_exp Sz
          ≤ bprScale W ^ 13 * (bprScale W ^ 6 * U) := Nat.mul_le_mul_left _ hmeau_le
        _ = bprScale W ^ 19 * U := scale_pow_mul W 13 6 U)
  have haddX1_exp : (addVecW X₁ X₁).maxSz M_exp :=
    maxSz_mono (maxSz_addVecW_simple hX1_b1 hX1_b1)
      (Nat.le_trans (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W _)) (barSzN_le_add W M 2 3))
  have hc_E2 : FVecEq Γ (modExpConst k m g (addVecW X₁ X₁)) E_2 (bprScale W ^ 14 * U) := by
    have hc := frege_modExpConst_congr (M := M_exp) (m := m) (g := g) (addVecW X₁ X₁) X₂
      hk hm2 hmk (Nat.le_trans hΓ hM_exp) haddX1_exp hX2 hMexp_1 heq_addX1_X2
    refine fveceq_mono hc ?_
    have hsum : modExpUnit k M_exp + (bprScale W ^ 2 * U + ruleCost7 (addSz W M_exp)) ≤
        bprScale W ^ 3 * U := by
      rw [← Nat.add_assoc]
      exact scale_absorb3 (W := W) (d := 2)
        (Nat.le_trans hmeu_exp_U (u_le_scale_pow W 2 U))
        (Nat.le_refl _)
        (Nat.le_trans (Nat.le_trans (rc7_le_barStep
          (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (addSz2_le_barSz W M_exp) (le_addSz W _).1)))
          (repSq_hbar0_exp hM)) (u_le_scale_pow W 2 U))
    calc bprScale W ^ 11 * _ ≤ bprScale W ^ 11 * (bprScale W ^ 3 * U) := Nat.mul_le_mul_left _ hsum
      _ = bprScale W ^ 14 * U := scale_pow_mul W 11 3 U
  have hEt_sz : E_t.maxSz M_base := maxSz_mono (maxSz_modExpConst hX1 hMexp_1) hExp_base
  have hE2_sz : E_2.maxSz M_base := maxSz_mono (maxSz_modExpConst hX2 hMexp_1) hExp_base
  have hEadd1_sz : (modExpConst k m g (addVecW X₁ X₁)).maxSz M_base :=
    maxSz_mono (maxSz_modExpConst haddX1_exp hMexp_1) hExp_base
  let M_b1 := barSzN W 1 M_base
  have hMb_b1 : M_base ≤ M_b1 := barSzN_le_add W M_base 0 1
  have hmod_c_E2 : Nonempty (FModEq Γ m (2 * k + 4) M_b1
      (modExpConst k m g (addVecW X₁ X₁)) E_2 (bprScale W ^ 15 * U)) := by
    have hm0 := fmodeq_ne_of_fveceq_u (M := M_b1) (K := 2 * k + 4) (a := 0) (U := bprScale W ^ 14 * U)
      (m := m) (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
      (maxSz_mono hEadd1_sz hMb_b1) (maxSz_mono hE2_sz hMb_b1) (Nat.le_trans hMbase_1 hMb_b1)
      (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz W M_b1) (le_addSz W _).1))
        (repSq_hbar_base 1 (by decide))) (u_le_scale_pow W 14 U))
      (Nat.le_trans (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz W M_b1) (le_addSz W _).1))
        (repSq_hbar_base 1 (by decide))) (u_le_scale_pow W 14 U))
      (fveceq_to_bar0 hc_E2 (Nat.le_refl 14))
    exact fmodeq_ne_mono hm0 (Nat.le_refl _) (Nat.le_refl _) (bar_mul_bprScale_le (by decide))
  have htr := fmodeq_ne_trans_u (M := M_b1) (K := 2 * k + 4) (a := 0) (b := 0)
    (U := bprScale W ^ 19 * U) (m := m)
    (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
    (maxSz_mono (maxSz_mulVecW_simple hEt_sz hEt_sz) (mulSz_le_barSzN1 W M_base))
    (maxSz_mono hEadd1_sz hMb_b1) (maxSz_mono hE2_sz hMb_b1) (Nat.le_trans hMbase_1 hMb_b1)
    (Nat.le_trans (Nat.le_trans (barStep_trans_barSzN_aux W M_base 1)
      (repSq_hbar_base 2 (by decide))) (u_le_scale_pow W 19 U))
    (fmodeq_ne_mono hadd1_u (Nat.le_refl _) hMb_b1 (to_bar0 (Nat.le_refl _) (Nat.le_refl 19)))
    (fmodeq_ne_mono hmod_c_E2 (Nat.le_refl _) (Nat.le_refl _) (to_bar0 (Nat.le_refl _) (by decide)))
  exact fmodeq_ne_mono htr (Nat.le_refl _)
    (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN_succ W M_base 1))
    (bar_mul_bprScale_le (by decide))

private theorem frege_repSq_exp_mul_mod {k M S₀ m g : Nat} {Γ : BForm}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M)
    {X₂ X_b X_next : BVec (bprW k)}
    (hX2 : X₂.maxSz (barSzN (bprW k) 5 M)) (hXb : X_b.maxSz (barSzN (bprW k) 5 M))
    (hXn : X_next.maxSz (barSzN (bprW k) 5 M))
    (hX2_b2 : X₂.maxSz (barSzN (bprW k) 2 M)) (hXb_b1 : X_b.maxSz (barSzN (bprW k) 1 M))
    (hz_X2 : ZeroAbove Γ X₂ (2 * k) (bprScale (bprW k) ^ 2 * repSqUnit k M S₀))
    (hz_Xb : ZeroAbove Γ X_b (2 * k) (bprScale (bprW k) ^ 1 * repSqUnit k M S₀))
    (heq_sum_Xn : FVecEq Γ (addVecW X₂ X_b) X_next (bprScale (bprW k) ^ 4 * repSqUnit k M S₀))
    (hz_sum2 : ZeroAbove Γ (addVecW X₂ X_b) (2 * k) (bprScale (bprW k) ^ 5 * repSqUnit k M S₀)) :
    let W := bprW k
    let U := repSqUnit k M S₀
    let M_base := modExpSz k (barSzN W 5 M) + modExpAddModSz k (barSzN W 5 M)
    Nonempty (FModEq Γ m (4 * k + 7) (barSzN W 2 M_base)
      (mulVecW (modExpConst k m g X₂) (modExpConst k m g X_b))
      (modExpConst k m g X_next) (bprScale W ^ 20 * U)) := by
  intro W U M_base
  let M_exp := barSzN W 5 M
  let E_2 := modExpConst k m g X₂
  let E_bit := modExpConst k m g X_b
  let E_next := modExpConst k m g X_next
  have hM_exp : M ≤ M_exp := barSzN_le_add W M 0 5
  have hMexp_1 : 1 ≤ M_exp := Nat.le_trans hM hM_exp
  have hExp_base : modExpSz k M_exp ≤ M_base := Nat.le_add_right _ _
  have hAdd_base : modExpAddModSz k M_exp ≤ M_base := Nat.le_add_left _ _
  have hMexp_base : M_exp ≤ M_base := Nat.le_trans (le_modExpSz k M_exp hMexp_1) hExp_base
  have hM_base : M ≤ M_base := Nat.le_trans hM_exp hMexp_base
  have hMbase_1 : 1 ≤ M_base := Nat.le_trans hM hM_base
  have hmeu_exp_U : modExpUnit k M_exp ≤ U := le_repSqUnit_meuExp k M S₀
  have hmeau0_U : modExpAddUnit k M_exp 0 ≤ U := le_repSqUnit_meau0 k M S₀
  let Sz := bprScale W ^ 5 * U
  have hmeau_le : modExpAddUnit k M_exp Sz ≤ bprScale W ^ 6 * U := by
    have heq : modExpAddUnit k M_exp Sz = modExpAddUnit k M_exp 0 + Sz := by
      dsimp only [modExpAddUnit]; rw [Nat.add_zero]
    rw [heq]
    exact scale_absorb2 (W := W) (d := 5)
      (Nat.le_trans hmeau0_U (u_le_scale_pow W 5 U)) (Nat.le_refl _)
  have hadd2 := frege_modExpConst_add (M := M_exp) (S₀ := Sz) (m := m) (g := g) X₂ X_b
    hk hm2 hmk (Nat.le_trans hΓ hM_exp) hX2 hXb hMexp_1
    (zeroAbove_mono hz_X2 (Nat.le_refl _) (Nat.mul_le_mul_right U (bprScale_pow_le (by decide))))
    (zeroAbove_mono hz_Xb (Nat.le_refl _) (Nat.mul_le_mul_right U (bprScale_pow_le (by decide))))
    hz_sum2
  have hadd2_u : Nonempty (FModEq Γ m (4 * k + 6) M_base
      (mulVecW E_2 E_bit) (modExpConst k m g (addVecW X₂ X_b)) (bprScale W ^ 19 * U)) :=
    fmodeq_ne_mono hadd2 (by omega) hAdd_base
      (calc bprScale W ^ 13 * modExpAddUnit k M_exp Sz
          ≤ bprScale W ^ 13 * (bprScale W ^ 6 * U) := Nat.mul_le_mul_left _ hmeau_le
        _ = bprScale W ^ 19 * U := scale_pow_mul W 13 6 U)
  have hsum2_exp : (addVecW X₂ X_b).maxSz M_exp :=
    maxSz_mono (maxSz_addVecW_simple hX2_b2 (maxSz_mono hXb_b1 (barSzN_le_add W M 1 1)))
      (Nat.le_trans (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W _)) (barSzN_le_add W M 3 2))
  have hE2_sz : E_2.maxSz M_base := maxSz_mono (maxSz_modExpConst hX2 hMexp_1) hExp_base
  have hEb_sz : E_bit.maxSz M_base := maxSz_mono (maxSz_modExpConst hXb hMexp_1) hExp_base
  have hEn_sz : E_next.maxSz M_base := maxSz_mono (maxSz_modExpConst hXn hMexp_1) hExp_base
  have hEsum2_sz : (modExpConst k m g (addVecW X₂ X_b)).maxSz M_base :=
    maxSz_mono (maxSz_modExpConst hsum2_exp hMexp_1) hExp_base
  have hc_En : FVecEq Γ (modExpConst k m g (addVecW X₂ X_b)) E_next (bprScale W ^ 16 * U) := by
    have hc := frege_modExpConst_congr (M := M_exp) (m := m) (g := g) (addVecW X₂ X_b) X_next
      hk hm2 hmk (Nat.le_trans hΓ hM_exp) hsum2_exp hXn hMexp_1 heq_sum_Xn
    refine fveceq_mono hc ?_
    have hsum : modExpUnit k M_exp + (bprScale W ^ 4 * U + ruleCost7 (addSz W M_exp)) ≤
        bprScale W ^ 5 * U := by
      rw [← Nat.add_assoc]
      exact scale_absorb3 (W := W) (d := 4)
        (Nat.le_trans hmeu_exp_U (u_le_scale_pow W 4 U))
        (Nat.le_refl _)
        (Nat.le_trans (Nat.le_trans (rc7_le_barStep
          (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (addSz2_le_barSz W M_exp) (le_addSz W _).1)))
          (repSq_hbar0_exp hM)) (u_le_scale_pow W 4 U))
    calc bprScale W ^ 11 * _ ≤ bprScale W ^ 11 * (bprScale W ^ 5 * U) := Nat.mul_le_mul_left _ hsum
      _ = bprScale W ^ 16 * U := scale_pow_mul W 11 5 U
  let M_b1 := barSzN W 1 M_base
  have hMb_b1 : M_base ≤ M_b1 := barSzN_le_add W M_base 0 1
  have hmod_c_En : Nonempty (FModEq Γ m (4 * k + 6) M_b1
      (modExpConst k m g (addVecW X₂ X_b)) E_next (bprScale W ^ 17 * U)) := by
    have hm0 := fmodeq_ne_of_fveceq_u (M := M_b1) (K := 4 * k + 6) (a := 0) (U := bprScale W ^ 16 * U)
      (m := m) (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
      (maxSz_mono hEsum2_sz hMb_b1) (maxSz_mono hEn_sz hMb_b1) (Nat.le_trans hMbase_1 hMb_b1)
      (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz W M_b1) (le_addSz W _).1))
        (repSq_hbar_base 1 (by decide))) (u_le_scale_pow W 16 U))
      (Nat.le_trans (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz W M_b1) (le_addSz W _).1))
        (repSq_hbar_base 1 (by decide))) (u_le_scale_pow W 16 U))
      (fveceq_to_bar0 hc_En (Nat.le_refl 16))
    exact fmodeq_ne_mono hm0 (Nat.le_refl _) (Nat.le_refl _) (bar_mul_bprScale_le (by decide))
  have htr := fmodeq_ne_trans_u (M := M_b1) (K := 4 * k + 6) (a := 0) (b := 0)
    (U := bprScale W ^ 19 * U) (m := m)
    (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
    (maxSz_mono (maxSz_mulVecW_simple hE2_sz hEb_sz) (mulSz_le_barSzN1 W M_base))
    (maxSz_mono hEsum2_sz hMb_b1) (maxSz_mono hEn_sz hMb_b1) (Nat.le_trans hMbase_1 hMb_b1)
    (Nat.le_trans (Nat.le_trans (barStep_trans_barSzN_aux W M_base 1)
      (repSq_hbar_base 2 (by decide))) (u_le_scale_pow W 19 U))
    (fmodeq_ne_mono hadd2_u (Nat.le_refl _) hMb_b1 (to_bar0 (Nat.le_refl _) (Nat.le_refl 19)))
    (fmodeq_ne_mono hmod_c_En (Nat.le_refl _) (Nat.le_refl _) (to_bar0 (Nat.le_refl _) (by decide)))
  exact fmodeq_ne_mono htr (Nat.le_refl _)
    (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN_succ W M_base 1))
    (bar_mul_bprScale_le (by decide))

/-- Exponent-side step congruence under `Γ`: proves `repSqFactor = g^{baseExp · bit}` and
`(E_t * E_t) * g^{baseExp · bit} ≡ E_{t+1} (mod m)` without touching the step invariant `inv t`. -/
private theorem frege_repSq_exp_step_aux {k M S₀ m g t : Nat} {Γ : BForm}
    {base baseExp e : BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (ht : t < k)
    (hΓ : Γ.bSize ≤ M) (hbase : base.maxSz M) (hbE : baseExp.maxSz M) (he : e.maxSz M)
    (hM : 1 ≤ M)
    (hz_bE : ZeroAbove Γ baseExp k S₀)
    (hbase_eq : FVecEq Γ base (modExpConst k m g baseExp) S₀) :
    let W := bprW k
    let U := repSqUnit k M S₀
    let M_exp := barSzN W 5 M
    let M_base := modExpSz k M_exp + modExpAddModSz k M_exp
    let htW : k - 1 - t < W := Nat.lt_of_lt_of_le (by omega) (k_le_bprW k)
    let B_t := bitVec W (e ⟨k - 1 - t, htW⟩)
    let E_t := modExpConst k m g (mulVecW baseExp (msbPrefixVec k e t))
    let E_bit := modExpConst k m g (mulVecW baseExp B_t)
    let E_next := modExpConst k m g (mulVecW baseExp (msbPrefixVec k e (t + 1)))
    FVecEq Γ (repSqFactor k base e t) E_bit (bprScale W ^ 18 * U) ∧
    Nonempty (FModEq Γ m (4 * k + 8) (barSzN W 4 M_base)
      (mulVecW (mulVecW E_t E_t) E_bit) E_next (bprScale W ^ 25 * U)) := by
  intro W U M_exp M_base htW B_t E_t E_bit E_next
  have hM_exp : M ≤ M_exp := barSzN_le_add W M 0 5
  have hMexp_1 : 1 ≤ M_exp := Nat.le_trans hM hM_exp
  have hExp_base : modExpSz k M_exp ≤ M_base := Nat.le_add_right _ _
  have hMexp_base : M_exp ≤ M_base := Nat.le_trans (le_modExpSz k M_exp hMexp_1) hExp_base
  have hM_base : M ≤ M_base := Nat.le_trans hM_exp hMexp_base
  have hMbase_1 : 1 ≤ M_base := Nat.le_trans hM hM_base
  have hmeu_exp_U : modExpUnit k M_exp ≤ U := le_repSqUnit_meuExp k M S₀
  have hrf_eq := frege_repSq_factor_eq_bit hk hm2 hmk ht hΓ hbase hbE he hM hbase_eq
  have har := frege_repSq_exp_arith_aux hk ht hΓ hbE he hM hz_bE
  rcases har with ⟨hz_X1, hz_X2, heq_addX1_X2, hz_addX1, hz_Xb, hz_Xn, heq_sum_Xn, hz_sum2⟩
  let P_t := msbPrefixVec k e t
  let P_next := msbPrefixVec k e (t + 1)
  let X₁ := mulVecW baseExp P_t
  let X₂ := mulVecW baseExp (addVecW P_t P_t)
  let X_b := mulVecW baseExp B_t
  let X_next := mulVecW baseExp P_next
  have hb_M : (e ⟨k - 1 - t, htW⟩).bSize ≤ M := he _
  have hPt_M : P_t.maxSz M := maxSz_msbPrefixVec k he hM t
  have hPn_M : P_next.maxSz M := maxSz_msbPrefixVec k he hM (t + 1)
  have hBt_M : B_t.maxSz M := maxSz_bitVec hb_M hM
  have hX1_b1 : X₁.maxSz (barSzN W 1 M) := maxSz_mono (maxSz_mulVecW_simple hbE hPt_M) (mulSz_le_barSzN1 W M)
  have hX2_b2 : X₂.maxSz (barSzN W 2 M) :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hbE (le_addSz W M).1) (maxSz_addVecW_simple hPt_M hPt_M))
      (Nat.le_trans (mulSz_mono (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN1 W M)))
        (mulSz_le_barSzN_succ W M 1))
  have hXb_b1 : X_b.maxSz (barSzN W 1 M) := maxSz_mono (maxSz_mulVecW_simple hbE hBt_M) (mulSz_le_barSzN1 W M)
  have hXn_b1 : X_next.maxSz (barSzN W 1 M) := maxSz_mono (maxSz_mulVecW_simple hbE hPn_M) (mulSz_le_barSzN1 W M)
  have hX1_exp : X₁.maxSz M_exp := maxSz_mono hX1_b1 (barSzN_le_add W M 1 4)
  have hX2_exp : X₂.maxSz M_exp := maxSz_mono hX2_b2 (barSzN_le_add W M 2 3)
  have hXb_exp : X_b.maxSz M_exp := maxSz_mono hXb_b1 (barSzN_le_add W M 1 4)
  have hXn_exp : X_next.maxSz M_exp := maxSz_mono hXn_b1 (barSzN_le_add W M 1 4)
  let E_2 := modExpConst k m g X₂
  have hEt_sz : E_t.maxSz M_base := maxSz_mono (maxSz_modExpConst hX1_exp hMexp_1) hExp_base
  have hE2_sz : E_2.maxSz M_base := maxSz_mono (maxSz_modExpConst hX2_exp hMexp_1) hExp_base
  have hEb_sz : E_bit.maxSz M_base := maxSz_mono (maxSz_modExpConst hXb_exp hMexp_1) hExp_base
  have hEn_sz : E_next.maxSz M_base := maxSz_mono (maxSz_modExpConst hXn_exp hMexp_1) hExp_base
  let M_b1 := barSzN W 1 M_base
  let M_b2 := barSzN W 2 M_base
  let M_b3 := barSzN W 3 M_base
  have hMb_b1 : M_base ≤ M_b1 := barSzN_le_add W M_base 0 1
  have hMb_b2 : M_base ≤ M_b2 := barSzN_le_add W M_base 0 2
  have hMb_b3 : M_base ≤ M_b3 := barSzN_le_add W M_base 0 3
  have hsq_mod := frege_repSq_exp_sq_mod (m := m) (g := g) hk hm2 hmk hΓ hM hX1_exp hX2_exp hX1_b1
    hz_X1 hz_addX1 heq_addX1_X2
  have hrhs_mod := frege_repSq_exp_mul_mod (m := m) (g := g) hk hm2 hmk hΓ hM hX2_exp hXb_exp hXn_exp
    hX2_b2 hXb_b1 hz_X2 hz_Xb heq_sum_Xn hz_sum2
  have hz_E2 : ZeroAbove Γ E_2 k (bprScale W ^ 1 * U) :=
    zeroAbove_mono (frege_modExpConst_lt X₂ hk hm2 hmk (Nat.le_trans hΓ hM_exp) hX2_exp hMexp_1).2
      (Nat.le_refl k) (by rw [Nat.pow_one]; exact Nat.mul_le_mul_left _ hmeu_exp_U)
  have hz_Eb : ZeroAbove Γ E_bit k (bprScale W ^ 1 * U) :=
    zeroAbove_mono (frege_modExpConst_lt X_b hk hm2 hmk (Nat.le_trans hΓ hM_exp) hXb_exp hMexp_1).2
      (Nat.le_refl k) (by rw [Nat.pow_one]; exact Nat.mul_le_mul_left _ hmeu_exp_U)
  have hrefl_Eb : Nonempty (FModEq Γ m (2 * k + 5) M_b2 E_bit E_bit U) :=
    ⟨fmodeq_mono (fmodeq_refl m (Nat.le_trans hΓ hM_base) hEb_sz hMbase_1) (Nat.zero_le _)
      (Nat.le_trans hMbase_1 hMb_b2)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mulSz_le_barSz W M_base) (le_addSz W _).1))
        (repSq_hbar0_base))⟩
  have hmul_mod : Nonempty (FModEq Γ m (4 * k + 6) M_b3
      (mulVecW (mulVecW E_t E_t) E_bit) (mulVecW E_2 E_bit) (bprScale W ^ 21 * U)) := by
    have hEt2_sz : (mulVecW E_t E_t).maxSz M_b2 :=
      maxSz_mono (maxSz_mulVecW_simple hEt_sz hEt_sz)
        (Nat.le_trans (mulSz_le_barSzN1 W M_base) (barSzN_le_add W M_base 1 1))
    let U20 := bprScale W ^ 20 * U
    have hbar_le : barStep W (barSz W M_b2) ≤ U20 :=
      barStep_barSz_barSzN_le (Nat.le_trans (repSq_hbar_base 3 (by decide)) (u_le_scale_pow W 20 U))
    have hMb2_1 : 1 ≤ M_b2 := Nat.le_trans hMbase_1 hMb_b2
    have hm := fmodeq_ne_mul_u (M := M_b2) (K := 2 * k + 5) (K_B := k) (K_C := k)
      (a := 0) (b := 0) (c := 0) (U := U20) (m := m)
      (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b2)) hEt2_sz (maxSz_mono hE2_sz hMb_b2)
      (maxSz_mono hEb_sz hMb_b2) (maxSz_mono hEb_sz hMb_b2) hMb2_1 hbar_le
      (zeroAbove_mono hz_E2 (Nat.le_refl k) (to_bar0 (Nat.le_refl _) (by decide)))
      (zeroAbove_mono hz_Eb (Nat.le_refl k) (to_bar0 (Nat.le_refl _) (by decide)))
      (fmodeq_ne_mono hsq_mod (Nat.le_refl _) (Nat.le_refl _) (to_bar0 (Nat.le_refl _) (Nat.le_refl 20)))
      (fmodeq_ne_mono hrefl_Eb (Nat.le_refl _) (Nat.le_refl _) (to_bar0 (u_le_scale_pow W 0 U) (by decide)))
    have hm_sub : Nonempty (FModEq Γ m (4 * k + 6) (addSz W (mulSz W M_b2))
        (mulVecW (mulVecW E_t E_t) E_bit) (mulVecW E_2 E_bit) ((W + 16) ^ 19 * U20)) := by
      have hK_eq : 2 * k + 5 + k + k + 1 = 4 * k + 6 := by
        have hg : ∀ x : Nat, 2 * x + 5 + x + x + 1 = 4 * x + 6 := fun _ => by omega
        exact hg k
      exact fmodeq_ne_mono hm (Nat.le_of_eq hK_eq) (Nat.le_refl _)
        (Nat.mul_le_mul_right U20
          (Nat.pow_le_pow_right (by omega : 0 < W + 16) (by decide : max (max 0 0) 0 + 19 ≤ 19)))
    have h21 : (W + 16) ^ 19 * U20 ≤ bprScale W ^ 21 * U := bar_mul_bprScale_le (by decide)
    exact fmodeq_ne_mono hm_sub (Nat.le_refl _) (addSz_mulSz_le_barSzN_succ W M_base 2) h21
  have htr := fmodeq_ne_trans_u (M := M_b3) (K := 4 * k + 7) (a := 0) (b := 0)
    (U := bprScale W ^ 21 * U) (m := m)
    (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b3))
    (maxSz_mono (maxSz_mulVecW_simple
      (maxSz_mono (maxSz_mulVecW_simple hEt_sz hEt_sz) (mulSz_le_barSzN1 W M_base))
      (maxSz_mono hEb_sz hMb_b1))
      (Nat.le_trans (mulSz_le_barSzN_succ W M_base 1) (barSzN_le_add W M_base 2 1)))
    (maxSz_mono (maxSz_mulVecW_simple hE2_sz hEb_sz)
      (Nat.le_trans (mulSz_le_barSzN1 W M_base) (barSzN_le_add W M_base 1 2)))
    (maxSz_mono hEn_sz hMb_b3) (Nat.le_trans hMbase_1 hMb_b3)
    (Nat.le_trans (Nat.le_trans (barStep_trans_barSzN_aux W M_base 3)
      (repSq_hbar_base 4 (by decide))) (u_le_scale_pow W 21 U))
    (fmodeq_ne_mono hmul_mod (by omega) (Nat.le_refl _) (to_bar0 (Nat.le_refl _) (Nat.le_refl 21)))
    (fmodeq_ne_mono hrhs_mod (Nat.le_refl _) (barSzN_le_add W M_base 2 1)
      (to_bar0 (Nat.le_refl _) (by decide)))
  exact ⟨hrf_eq, fmodeq_ne_mono htr (Nat.le_refl _)
    (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN_succ W M_base 3))
    (Nat.le_trans (bar_mul_bprScale_le (by decide))
      (Nat.mul_le_mul_right U (bprScale_pow_le (by decide))))⟩

private theorem frege_ltVec_cong_left {W M S₁ S₂ : Nat} {Γ : BForm} {A₁ A₂ B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA₁ : A₁.maxSz M) (hA₂ : A₂.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (heq : FVecEq Γ A₁ A₂ S₁) (hlt : FDerives Γ (ltVec A₁ B) S₂) :
    FDerives Γ (ltVec A₂ B) (2 * W * S₁ + S₂ + (9 * W + 3) * ruleCost (addSz W (addSz W M))) := by
  let M1 := addSz W M
  let M2 := addSz W M1
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ hM_M2
  have h45 : 4 * M + 5 ≤ M1 := four_add_five_le_addSz W M
  have h45_2 : 4 * M1 + 5 ≤ M2 := four_add_five_le_addSz W M1
  have haux : ∀ r ≤ W,
      FDerives Γ ((ltVecAux A₁ B r).iff (ltVecAux A₂ B r)) (r * (2 * S₁ + 8 * ruleCost M2) + ruleCost M2) := by
    intro r hr
    induction r with
    | zero =>
        dsimp only [ltVecAux, Nat.zero_mul, Nat.zero_add]
        exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)
    | succ r ih =>
        have hrW : r < W := hr
        have hih := ih (Nat.le_of_lt hrW)
        dsimp only [ltVecAux]; simp only [hrW, ↓reduceDIte]
        let a1 := A₁ ⟨r, hrW⟩; let a2 := A₂ ⟨r, hrW⟩; let b := B ⟨r, hrW⟩
        let l1 := ltVecAux A₁ B r; let l2 := ltVecAux A₂ B r
        have ha1 : a1.bSize ≤ M2 := Nat.le_trans (hA₁ ⟨r, hrW⟩) hM_M2
        have ha2 : a2.bSize ≤ M2 := Nat.le_trans (hA₂ ⟨r, hrW⟩) hM_M2
        have hb : b.bSize ≤ M2 := Nat.le_trans (hB ⟨r, hrW⟩) hM_M2
        have hl1_1 : l1.bSize ≤ M1 := Nat.le_trans (bSize_ltVecAux_le hA₁ hB r) (by
          have h1 : r * (6 * M + 9) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul (Nat.le_of_lt hrW) (by omega)
          have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
            rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
          dsimp only [M1, addSz]; omega)
        have hl2_1 : l2.bSize ≤ M1 := Nat.le_trans (bSize_ltVecAux_le hA₂ hB r) (by
          have h1 : r * (6 * M + 9) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul (Nat.le_of_lt hrW) (by omega)
          have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
            rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
          dsimp only [M1, addSz]; omega)
        have hbref : FDerives Γ (b.iff b) (ruleCost M2) :=
          (fderives_iff_refl Γ b).mono (by dsimp only [ruleCost, BForm.bSize] at *; omega)
        have hneg := fderives_cong_neg hΓ2 ha1 ha2 (heq ⟨r, hrW⟩)
        have hiff := fderives_cong_iff hΓ2 ha1 ha2 hb hb (heq ⟨r, hrW⟩) hbref
        have ha1_M : a1.bSize ≤ M := hA₁ ⟨r, hrW⟩
        have ha2_M : a2.bSize ≤ M := hA₂ ⟨r, hrW⟩
        have hb_M : b.bSize ≤ M := hB ⟨r, hrW⟩
        have hn1 : (BForm.neg a1).bSize ≤ M2 := by
          dsimp only [BForm.bSize]
          exact Nat.le_trans (by omega : a1.bSize + 1 ≤ 4 * M + 5) (Nat.le_trans h45 hM1_M2)
        have hn2 : (BForm.neg a2).bSize ≤ M2 := by
          dsimp only [BForm.bSize]
          exact Nat.le_trans (by omega : a2.bSize + 1 ≤ 4 * M + 5) (Nat.le_trans h45 hM1_M2)
        have hi1 : (a1.iff b).bSize ≤ M1 := by
          dsimp only [BForm.iff, BForm.bSize]
          exact Nat.le_trans (by omega : a1.bSize + b.bSize + 1 + (b.bSize + a1.bSize + 1) + 1 ≤ 4 * M + 5) h45
        have hi2 : (a2.iff b).bSize ≤ M1 := by
          dsimp only [BForm.iff, BForm.bSize]
          exact Nat.le_trans (by omega : a2.bSize + b.bSize + 1 + (b.bSize + a2.bSize + 1) + 1 ≤ 4 * M + 5) h45
        have hand1 := fderives_cong_and hΓ2 hn1 hn2 hb hb hneg hbref
        have hand2 := fderives_cong_and hΓ2 (Nat.le_trans hi1 hM1_M2) (Nat.le_trans hi2 hM1_M2)
          (Nat.le_trans hl1_1 hM1_M2) (Nat.le_trans hl2_1 hM1_M2) hiff hih
        have hs1_sz : (BForm.and (.neg a1) b).bSize ≤ M2 := by
          dsimp only [BForm.bSize]
          exact Nat.le_trans (by omega : a1.bSize + 1 + b.bSize + 1 ≤ 4 * M + 5) (Nat.le_trans h45 hM1_M2)
        have hs2_sz : (BForm.and (.neg a2) b).bSize ≤ M2 := by
          dsimp only [BForm.bSize]
          exact Nat.le_trans (by omega : a2.bSize + 1 + b.bSize + 1 ≤ 4 * M + 5) (Nat.le_trans h45 hM1_M2)
        have hs3_sz : (BForm.and (a1.iff b) l1).bSize ≤ M2 := by
          dsimp only [BForm.bSize] at hi1 hl1_1 ⊢; omega
        have hs4_sz : (BForm.and (a2.iff b) l2).bSize ≤ M2 := by
          dsimp only [BForm.bSize] at hi2 hl2_1 ⊢; omega
        have hor := fderives_cong_or hΓ2 hs1_sz hs2_sz hs3_sz hs4_sz hand1 hand2
        refine hor.mono ?_
        rw [Nat.add_mul r 1 (2 * S₁ + 8 * ruleCost M2), Nat.one_mul]
        omega
  have hiffW : FDerives Γ ((ltVec A₁ B).iff (ltVec A₂ B)) (W * (2 * S₁ + 8 * ruleCost M2) + ruleCost M2) :=
    haux W (Nat.le_refl W)
  have hmp := fderives_iff_mp hiffW hlt
  refine hmp.mono ?_
  have hlW1 : (ltVec A₁ B).bSize ≤ M1 := Nat.le_trans (bSize_ltVec_le hA₁ hB) (by
    have h1 : W * (6 * M + 9) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    dsimp only [M1, addSz]; omega)
  have hlW2 : (ltVec A₂ B).bSize ≤ M1 := Nat.le_trans (bSize_ltVec_le hA₂ hB) (by
    have h1 : W * (6 * M + 9) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    dsimp only [M1, addSz]; omega)
  have h40 : 40 * (Γ.bSize + (ltVec A₁ B).bSize + (ltVec A₂ B).bSize) + 80 ≤ ruleCost M2 := by
    have h1 := Nat.le_trans hΓ hM_M2
    have h2 := Nat.le_trans hlW1 hM1_M2
    have h3 := Nat.le_trans hlW2 hM1_M2
    dsimp only [ruleCost]; omega
  have hW_mul : W * (2 * S₁ + 8 * ruleCost M2) = 2 * W * S₁ + 8 * W * ruleCost M2 := by
    rw [Nat.mul_add, ← Nat.mul_assoc W 2 S₁, ← Nat.mul_assoc W 8 (ruleCost M2),
        Nat.mul_comm W 2, Nat.mul_comm W 8]
  have h9W : (9 * W + 3) * ruleCost M2 = 9 * W * ruleCost M2 + 3 * ruleCost M2 := by
    rw [Nat.add_mul (9 * W) 3 (ruleCost M2), Nat.mul_assoc 9 W (ruleCost M2)]
  have h89 : 8 * W * ruleCost M2 ≤ 9 * W * ruleCost M2 :=
    Nat.mul_le_mul_right (ruleCost M2) (Nat.mul_le_mul_right W (by decide : 8 ≤ 9))
  rw [hW_mul, h9W]
  omega

private theorem fveceq_unpack_cost_le_bprScale_rc (W M : Nat) :
    50 * (W + 1) * (W * (4 * M + 6) + (4 * M + 5) + 2) +
      10 * M + 8 * addSz W M + 8 * (4 * M + 5) + 20 ≤ bprScale W * ruleCost M := by
  have h1 : W * (4 * M + 6) + (4 * M + 5) + 2 ≤ 6 * (W + 2) * (M + 1) := by
    have ha : W * (4 * M + 6) ≤ 6 * W * (M + 1) := by
      have h0 : 4 * M + 6 ≤ 6 * (M + 1) := by omega
      rw [Nat.mul_comm 6 W, Nat.mul_assoc W 6 (M + 1)]; exact Nat.mul_le_mul_left W h0
    have hc : 6 * (W + 2) * (M + 1) = 6 * W * (M + 1) + 12 * (M + 1) := by
      rw [Nat.mul_add 6 W 2, Nat.add_mul (6 * W) (6 * 2) (M + 1)]
    omega
  have h2 : 50 * (W + 1) * (W * (4 * M + 6) + (4 * M + 5) + 2) ≤ 300 * (W + 2) ^ 2 * (M + 1) := by
    have ha : 50 * (W + 1) * (W * (4 * M + 6) + (4 * M + 5) + 2) ≤
        50 * (W + 2) * (6 * (W + 2) * (M + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 50 (by omega)) h1
    have hb : 50 * (W + 2) * (6 * (W + 2) * (M + 1)) = 300 * (W + 2) ^ 2 * (M + 1) := by
      have h50 : 50 * 6 = 300 := rfl
      rw [Nat.pow_two, ← h50]; ac_rfl
    rw [hb] at ha; exact ha
  have h3 : 8 * addSz W M ≤ 256 * (W + 2) * (M + 1) := by
    dsimp only [addSz]
    have hm : M + 2 ≤ 2 * (M + 1) := by omega
    have ha : 16 * (W + 2) * (M + 2) ≤ 32 * (W + 2) * (M + 1) := by
      rw [Nat.mul_assoc 16 (W + 2), Nat.mul_assoc 32 (W + 2)]
      calc 16 * ((W + 2) * (M + 2)) ≤ 16 * ((W + 2) * (2 * (M + 1))) :=
          Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left (W + 2) hm)
        _ = 32 * ((W + 2) * (M + 1)) := by
          rw [Nat.mul_left_comm (W + 2) 2 (M + 1), ← Nat.mul_assoc 16 2]
    calc 8 * (16 * (W + 2) * (M + 2)) ≤ 8 * (32 * (W + 2) * (M + 1)) := Nat.mul_le_mul_left 8 ha
      _ = 256 * (W + 2) * (M + 1) := by
          rw [← Nat.mul_assoc 8 (32 * (W + 2)) (M + 1), ← Nat.mul_assoc 8 32 (W + 2)]
  have h4 : 10 * M + 8 * (4 * M + 5) + 20 ≤ 60 * (M + 1) := by omega
  have hW1 : W + 2 ≤ (W + 2) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left (W + 2) (by omega)
  have h1le : 1 ≤ (W + 2) ^ 2 := Nat.le_trans (by omega : 1 ≤ W + 2) hW1
  have h5 : 256 * (W + 2) * (M + 1) ≤ 256 * (W + 2) ^ 2 * (M + 1) :=
    Nat.mul_le_mul_right (M + 1) (Nat.mul_le_mul_left 256 hW1)
  have h6 : 60 * (M + 1) ≤ 60 * (W + 2) ^ 2 * (M + 1) :=
    Nat.mul_le_mul_right (M + 1) (Nat.le_mul_of_pos_right 60 h1le)
  have hsum : 50 * (W + 1) * (W * (4 * M + 6) + (4 * M + 5) + 2) +
      10 * M + 8 * addSz W M + 8 * (4 * M + 5) + 20 ≤ 616 * (W + 2) ^ 2 * (M + 1) := by
    have hadd : 300 * (W + 2) ^ 2 * (M + 1) + 256 * (W + 2) ^ 2 * (M + 1) +
        60 * (W + 2) ^ 2 * (M + 1) = 616 * (W + 2) ^ 2 * (M + 1) := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    omega
  have hrc : 616 * (W + 2) ^ 2 * (M + 1) ≤ (W + 2) ^ 2 * ruleCost M := by
    dsimp only [ruleCost]
    have h616 : 616 ≤ 2 * 10 ^ 10 := by decide
    have h1' : 616 * ((W + 2) ^ 2 * (M + 1)) ≤ 2 * 10 ^ 10 * ((W + 2) ^ 2 * (M + 1)) :=
      Nat.mul_le_mul_right _ h616
    have heq1 : 616 * (W + 2) ^ 2 * (M + 1) = 616 * ((W + 2) ^ 2 * (M + 1)) := Nat.mul_assoc ..
    have heq2 : (W + 2) ^ 2 * (2 * 10 ^ 10 * (M + 1)) = 2 * 10 ^ 10 * ((W + 2) ^ 2 * (M + 1)) :=
      Nat.mul_left_comm ((W + 2) ^ 2) (2 * 10 ^ 10) (M + 1)
    omega
  have hsc : (W + 2) ^ 2 * ruleCost M ≤ bprScale W * ruleCost M :=
    Nat.mul_le_mul_right (ruleCost M)
      (Nat.le_trans (Nat.pow_le_pow_left (by omega : W + 2 ≤ W + 16) 2) (bar_pow_le_bprScale (by decide)))
  exact Nat.le_trans hsum (Nat.le_trans hrc hsc)

private theorem fveceq_pack_cost_le_bprScale_rc (W M S : Nat) :
    (W + 1) * (S + 50 * (M + W * (4 * M + 6) + (4 * M + 5) + 2)) ≤
      (W + 1) * S + bprScale W * ruleCost M := by
  have h1 : M + W * (4 * M + 6) + (4 * M + 5) + 2 ≤ 6 * (W + 2) * (M + 1) := by
    have ha : W * (4 * M + 6) ≤ 6 * W * (M + 1) := by
      have h0 : 4 * M + 6 ≤ 6 * (M + 1) := by omega
      rw [Nat.mul_comm 6 W, Nat.mul_assoc W 6 (M + 1)]; exact Nat.mul_le_mul_left W h0
    have hc : 6 * (W + 2) * (M + 1) = 6 * W * (M + 1) + 12 * (M + 1) := by
      rw [Nat.mul_add 6 W 2, Nat.add_mul (6 * W) (6 * 2) (M + 1)]
    omega
  have h2 : (W + 1) * (50 * (M + W * (4 * M + 6) + (4 * M + 5) + 2)) ≤ 300 * (W + 2) ^ 2 * (M + 1) := by
    have ha : (W + 1) * (50 * (M + W * (4 * M + 6) + (4 * M + 5) + 2)) ≤
        (W + 2) * (50 * (6 * (W + 2) * (M + 1))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 50 h1)
    have hb : (W + 2) * (50 * (6 * (W + 2) * (M + 1))) = 300 * (W + 2) ^ 2 * (M + 1) := by
      have h50 : 50 * 6 = 300 := rfl
      rw [Nat.pow_two, ← h50]; ac_rfl
    rw [hb] at ha; exact ha
  have h3 : 300 * (W + 2) ^ 2 * (M + 1) ≤ (W + 2) ^ 2 * ruleCost M := by
    dsimp only [ruleCost]
    have h300 : 300 ≤ 2 * 10 ^ 10 := by decide
    have h1' : 300 * ((W + 2) ^ 2 * (M + 1)) ≤ 2 * 10 ^ 10 * ((W + 2) ^ 2 * (M + 1)) :=
      Nat.mul_le_mul_right _ h300
    have heq1 : 300 * (W + 2) ^ 2 * (M + 1) = 300 * ((W + 2) ^ 2 * (M + 1)) := Nat.mul_assoc ..
    have heq2 : (W + 2) ^ 2 * (2 * 10 ^ 10 * (M + 1)) = 2 * 10 ^ 10 * ((W + 2) ^ 2 * (M + 1)) :=
      Nat.mul_left_comm ((W + 2) ^ 2) (2 * 10 ^ 10) (M + 1)
    omega
  have hsc : (W + 2) ^ 2 * ruleCost M ≤ bprScale W * ruleCost M :=
    Nat.mul_le_mul_right (ruleCost M)
      (Nat.le_trans (Nat.pow_le_pow_left (by omega : W + 2 ≤ W + 16) 2) (bar_pow_le_bprScale (by decide)))
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_trans h2 (Nat.le_trans h3 hsc)) _

private theorem addVecW_cong_unit_le {W r1 r2 U : Nat} (h1 : r1 ≤ U) (h2 : r2 ≤ U) :
    (W + 12) * (r1 + U) + r2 ≤ bprScale W ^ 1 * U := by
  have hc : 2 * (W + 12) + 1 ≤ bprScale W := by
    have h2w : ∀ w : Nat, 2 * (w + 12) + 1 ≤ 2 * (w + 16) := fun w => by omega
    have hsq : 2 * (W + 16) ≤ (W + 16) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right (W + 16) (Nat.le_trans (by decide : 2 ≤ 16) (Nat.le_add_left 16 W))
    exact Nat.le_trans (h2w W) (Nat.le_trans hsq (bar_pow_le_bprScale (by decide : 2 ≤ 200)))
  have ha := Nat.mul_le_mul_left (W + 12) (Nat.add_le_add h1 (Nat.le_refl U))
  have hsum := Nat.add_le_add ha h2
  have heq : (W + 12) * (U + U) + U = (2 * (W + 12) + 1) * U := by
    have h1' : (W + 12) * (U + U) = 2 * (W + 12) * U := by
      rw [← Nat.two_mul U, ← Nat.mul_assoc, Nat.mul_comm (W + 12) 2]
    have h2' : (2 * (W + 12) + 1) * U = 2 * (W + 12) * U + U := by
      rw [Nat.add_mul (2 * (W + 12)) 1 U, Nat.one_mul]
    rw [h1', h2']
  rw [Nat.pow_one]
  exact Nat.le_trans hsum (Nat.le_trans (Nat.le_of_eq heq) (Nat.mul_le_mul_right U hc))

/-- Non-recursive single-step lemma for repeated squaring over fixed witness
`Γ' := Γ.and (vecEqForm (u t) E_t)`. Having `vecEqForm (u t) E_t` in the antecedent keeps the
step cost `O(bprScale W ^ C * repSqUnit k M S₀)` strictly independent of `t`, avoiding
exponential `W^{3t}` blowup across `k` steps! -/
private theorem frege_repSq_step_invariant {k M S₀ m g t : Nat} {Γ : BForm}
    {base baseExp e : BVec (bprW k)} {u q : Nat → BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (ht : t < k)
    (hΓ : Γ.bSize ≤ M) (hbase : base.maxSz M) (hbE : baseExp.maxSz M) (he : e.maxSz M)
    (hu : ∀ i, (u i).maxSz M) (hq : ∀ i, (q i).maxSz M) (hM : 1 ≤ M)
    (hz_bE : ZeroAbove Γ baseExp k S₀)
    (hbase_eq : FVecEq Γ base (modExpConst k m g baseExp) S₀)
    (hst : FDerives Γ (repSqStepForm k m base e (u t) (u (t + 1)) (q t) t) (bprScale (bprW k) ^ 1 * repSqUnit k M S₀)) :
    let W := bprW k
    let U := repSqUnit k M S₀
    let E_t := modExpConst k m g (mulVecW baseExp (msbPrefixVec k e t))
    let E_next := modExpConst k m g (mulVecW baseExp (msbPrefixVec k e (t + 1)))
    FDerives (Γ.and (vecEqForm (u t) E_t)) (vecEqForm (u (t + 1)) E_next)
      (bprScale W ^ 33 * U) ∧
    FDerives Γ (ltVec (u (t + 1)) (constVec W m)) (bprScale W ^ 2 * U) := by
  intro W U E_t E_next
  let M_exp := barSzN W 5 M
  let M_base := modExpSz k M_exp + modExpAddModSz k M_exp
  have hM_exp : M ≤ M_exp := barSzN_le_add W M 0 5
  have hMexp_1 : 1 ≤ M_exp := Nat.le_trans hM hM_exp
  have hExp_base : modExpSz k M_exp ≤ M_base := Nat.le_add_right _ _
  have hMexp_base : M_exp ≤ M_base := Nat.le_trans (le_modExpSz k M_exp hMexp_1) hExp_base
  have hM_base : M ≤ M_base := Nat.le_trans hM_exp hMexp_base
  have hMbase_1 : 1 ≤ M_base := Nat.le_trans hM hM_base
  have hS0_U : S₀ ≤ U := le_repSqUnit_S0 k M S₀
  have hmeu_exp_U : modExpUnit k M_exp ≤ U := le_repSqUnit_meuExp k M S₀
  have hbar8_U : barStep W (barSzN W 8 M_base) ≤ U := le_repSqUnit_bar8 k M S₀
  have hbar_base : ∀ n ≤ 8, barStep W (barSzN W n M_base) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add W M_base n (8 - n)
      rw [show n + (8 - n) = 8 by omega] at h; exact h)) hbar8_U
  have hbar_exp : ∀ n ≤ 8, barStep W (barSzN W n M_exp) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (barSzN_mono n hMexp_base)) (hbar_base n hn)
  have hbar_M : ∀ n ≤ 3, barStep W (barSzN W n M) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add W M n (5 - n)
      rw [show n + (5 - n) = 5 by omega] at h; exact h)) (repSq_hbar0_exp hM)
  have hst_sz : (repSqStepForm k m base e (u t) (u (t + 1)) (q t) t).bSize ≤ barSzN W 4 M :=
    bSize_repSqStepForm_le m hbase he (hu t) (hu (t + 1)) (hq t) hM t
  have hrc_M : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) (repSq_hbar0_M hM)
  have hrc_b4M : ruleCost (barSzN W 4 M) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W (barSzN W 4 M)).1 (le_addSz W _).1))
      (Nat.le_trans (barStep_mono (barSzN_mono 4 (Nat.le_trans hM_exp hMexp_base))) (hbar_base 4 (by decide)))
  have hst_M4 : (repSqStepForm k m base e (u t) (u (t + 1)) (q t) t).bSize ≤ barSzN W 4 M := hst_sz
  let lhsEq := vecEqForm
    (mulVecW (mulVecW (u t) (u t)) (repSqFactor k base e t))
    (addVecW (u (t + 1)) (mulVecW (q t) (constVec (bprW k) m)))
  let ltU := ltVec (u (t + 1)) (constVec (bprW k) m)
  let ltQ := ltVec (q t) (constVec (bprW k) (2 ^ (3 * k)))
  let rhsLt := BForm.and ltU ltQ
  have hsplit_sz : lhsEq.bSize + rhsLt.bSize + 1 ≤ barSzN W 4 M := hst_M4
  have ha_sz : lhsEq.bSize ≤ barSzN W 4 M := by omega
  have hb_sz : rhsLt.bSize ≤ barSzN W 4 M := by omega
  have hsplit_rhs : ltU.bSize + ltQ.bSize + 1 ≤ barSzN W 4 M :=
    Nat.le_trans (Nat.le_refl _) hb_sz
  have hb1_sz : ltU.bSize ≤ barSzN W 4 M := by omega
  have hb2_sz : ltQ.bSize ≤ barSzN W 4 M := by omega
  have hg_4 : Γ.bSize ≤ barSzN W 4 M := Nat.le_trans hΓ (barSzN_le_add W M 0 4)
  have hlt_next : FDerives Γ ltU (bprScale W ^ 2 * U) := by
    have hand_lt2 := fderives_andEL (fderives_andER hst)
    have hre : ∀ s : Nat,
        (s + 10 * Γ.bSize + 10 * lhsEq.bSize + 18 * rhsLt.bSize + 30) +
          10 * Γ.bSize + 18 * ltU.bSize + 10 * ltQ.bSize + 30 =
        s + (20 * Γ.bSize + 10 * lhsEq.bSize + 18 * rhsLt.bSize +
          18 * ltU.bSize + 10 * ltQ.bSize + 60) :=
      fun _ => by omega
    have hrc_b4M' : 20 * Γ.bSize + 10 * lhsEq.bSize + 18 * rhsLt.bSize +
        18 * ltU.bSize + 10 * ltQ.bSize + 60 ≤ ruleCost (barSzN W 4 M) := by
      dsimp only [ruleCost]; omega
    refine hand_lt2.mono ?_
    rw [hre (bprScale W ^ 1 * U)]
    exact scale_absorb2 (W := W) (d := 1) (Nat.le_refl _)
      (Nat.le_trans (Nat.le_trans hrc_b4M' hrc_b4M) (u_le_scale_pow W 1 U))
  have hlt_qt : FDerives Γ ltQ (bprScale W ^ 2 * U) := by
    have hand_lt2 := fderives_andER (fderives_andER hst)
    have hre : ∀ s : Nat,
        (s + 10 * Γ.bSize + 10 * lhsEq.bSize + 18 * rhsLt.bSize + 30) +
          10 * Γ.bSize + 10 * ltU.bSize + 18 * ltQ.bSize + 30 =
        s + (20 * Γ.bSize + 10 * lhsEq.bSize + 18 * rhsLt.bSize +
          10 * ltU.bSize + 18 * ltQ.bSize + 60) :=
      fun _ => by omega
    have hrc_b4M' : 20 * Γ.bSize + 10 * lhsEq.bSize + 18 * rhsLt.bSize +
        10 * ltU.bSize + 18 * ltQ.bSize + 60 ≤ ruleCost (barSzN W 4 M) := by
      dsimp only [ruleCost]; omega
    refine hand_lt2.mono ?_
    rw [hre (bprScale W ^ 1 * U)]
    exact scale_absorb2 (W := W) (d := 1) (Nat.le_refl _)
      (Nat.le_trans (Nat.le_trans hrc_b4M' hrc_b4M) (u_le_scale_pow W 1 U))
  have heq_form : FDerives Γ lhsEq (bprScale W ^ 2 * U) := by
    refine (fderives_andEL hst).mono ?_
    have hre : ∀ s : Nat,
        s + 10 * Γ.bSize + 18 * lhsEq.bSize + 10 * rhsLt.bSize + 30 =
        s + (10 * Γ.bSize + 18 * lhsEq.bSize + 10 * rhsLt.bSize + 30) :=
      fun _ => by omega
    have hcost : 10 * Γ.bSize + 18 * lhsEq.bSize + 10 * rhsLt.bSize + 30 ≤ ruleCost (barSzN W 4 M) := by
      dsimp only [ruleCost]; omega
    rw [hre (bprScale W ^ 1 * U)]
    exact scale_absorb2 (W := W) (d := 1) (Nat.le_refl _)
      (Nat.le_trans (Nat.le_trans hcost hrc_b4M) (u_le_scale_pow W 1 U))
  let M_b2M := barSzN W 2 M
  have hveq : FVecEq Γ (mulVecW (mulVecW (u t) (u t)) (repSqFactor k base e t))
      (addVecW (u (t + 1)) (mulVecW (q t) (constVec W m))) (bprScale W ^ 3 * U) := by
    have hL_sz : (mulVecW (mulVecW (u t) (u t)) (repSqFactor k base e t)).maxSz M_b2M :=
      maxSz_mono (maxSz_mulVecW_simple
        (maxSz_mono (maxSz_mulVecW_simple (hu t) (hu t)) (mulSz_le_barSzN1 W M))
        (maxSz_mono (maxSz_repSqFactor hbase he hM t)
          (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN1 W M))))
        (mulSz_le_barSzN_succ W M 1)
    have hqm_sz : (mulVecW (q t) (constVec W m)).maxSz (barSzN W 1 M) :=
      maxSz_mono (maxSz_mulVecW_simple (hq t) (maxSz_mono (maxSz_constVec W m) hM))
        (mulSz_le_barSzN1 W M)
    have hR_sz : (addVecW (u (t + 1)) (mulVecW (q t) (constVec W m))).maxSz M_b2M :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono (hu (t + 1)) (barSzN_le_add W M 0 1)) hqm_sz)
        (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN_succ W M 1))
    have hu_raw := fveceq_unpack_u (M := M_b2M) (U := bprScale W ^ 2 * U)
      (Nat.le_trans hΓ (barSzN_le_add W M 0 2)) hL_sz hR_sz
      (Nat.le_trans (hbar_M 2 (by decide)) (u_le_scale_pow W 2 U))
      heq_form
    exact fveceq_mono hu_raw (scale_absorb2 (W := W) (d := 2) (Nat.le_refl _) (Nat.le_refl _))
  -- Now work under `Γ' := Γ.and (vecEqForm (u t) E_t)`
  let Γ' := Γ.and (vecEqForm (u t) E_t)
  have hPt_M : (msbPrefixVec k e t).maxSz M := maxSz_msbPrefixVec k he hM t
  have hPn_M : (msbPrefixVec k e (t + 1)).maxSz M := maxSz_msbPrefixVec k he hM (t + 1)
  have hX1_exp : (mulVecW baseExp (msbPrefixVec k e t)).maxSz M_exp :=
    maxSz_mono (maxSz_mono (maxSz_mulVecW_simple hbE hPt_M) (mulSz_le_barSzN1 W M)) (barSzN_le_add W M 1 4)
  have hXn_exp : (mulVecW baseExp (msbPrefixVec k e (t + 1))).maxSz M_exp :=
    maxSz_mono (maxSz_mono (maxSz_mulVecW_simple hbE hPn_M) (mulSz_le_barSzN1 W M)) (barSzN_le_add W M 1 4)
  have hEt_sz : E_t.maxSz M_base := maxSz_mono (maxSz_modExpConst hX1_exp hMexp_1) hExp_base
  have hEn_sz : E_next.maxSz M_base := maxSz_mono (maxSz_modExpConst hXn_exp hMexp_1) hExp_base
  let M_b1 := barSzN W 1 M_base
  have hMb_b1 : M_base ≤ M_b1 := barSzN_le_add W M_base 0 1
  have hΓ'_b1 : Γ'.bSize ≤ M_b1 := by
    have hv : (vecEqForm (u t) E_t).bSize ≤ addSz W M_base :=
      bSize_vecEqForm_le (maxSz_mono (hu t) hM_base) hEt_sz
    have ha1 := bSize_and_le_addSz (W := W) (Nat.le_trans hΓ (Nat.le_trans hM_base (le_addSz W M_base).1)) hv
    exact Nat.le_trans ha1 (addSz2_le_barSzN1 W M_base)
  have hΓ'_Γ : FDerives Γ' Γ U := by
    have hel := fderives_andEL (fderives_id Γ')
    refine hel.mono ?_
    have hrc_b1 : ruleCost M_b1 ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_b1).1 (le_addSz W _).1)) (hbar_base 1 (by decide))
    have hsz : Γ.bSize ≤ M_b1 := Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1)
    have hv : (vecEqForm (u t) E_t).bSize ≤ M_b1 :=
      Nat.le_trans (bSize_vecEqForm_le (maxSz_mono (hu t) hM_base) hEt_sz)
        (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (addSz2_le_barSzN1 W M_base) (Nat.le_refl _)))
    dsimp only [Γ'] at hΓ'_b1 ⊢
    dsimp only [ruleCost, BForm.bSize] at hΓ'_b1 hrc_b1 ⊢; omega
  have hut_Et : FVecEq Γ' (u t) E_t (bprScale W ^ 2 * U) := by
    have her : FDerives Γ' (vecEqForm (u t) E_t) U := by
      refine (fderives_andER (fderives_id Γ')).mono ?_
      have hrc_b1 : ruleCost M_b1 ≤ U :=
        Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_b1).1 (le_addSz W _).1)) (hbar_base 1 (by decide))
      have hv : (vecEqForm (u t) E_t).bSize ≤ M_b1 :=
        Nat.le_trans (bSize_vecEqForm_le (maxSz_mono (hu t) hM_base) hEt_sz)
          (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN1 W M_base))
      dsimp only [Γ'] at hΓ'_b1 ⊢
      dsimp only [ruleCost, BForm.bSize] at hΓ'_b1 hrc_b1 ⊢; omega
    have hu_raw := fveceq_unpack_u (M := M_b1) (U := bprScale W ^ 1 * U) hΓ'_b1
      (maxSz_mono (hu t) (Nat.le_trans hM_base hMb_b1)) (maxSz_mono hEt_sz hMb_b1)
      (Nat.le_trans (hbar_base 1 (by decide)) (u_le_scale_pow W 1 U))
      (her.mono (u_le_scale_pow W 1 U))
    exact fveceq_mono hu_raw (scale_absorb2 (W := W) (d := 1) (Nat.le_refl _) (Nat.le_refl _))
  -- Pull `hexp`, `hveq`, `hlt_next`, and `frege_modExpConst_lt` back to `Γ'`
  have hrc_b2 : ruleCost (4 * M_b1 + 5) ≤ U := by
    have h1 : 4 * M_b1 + 5 ≤ addSz W (barSz W M_b1) :=
      Nat.le_trans (four_add_five_le_addSz W M_b1) (addSz_mono (le_barSz W M_b1).1)
    exact Nat.le_trans (ruleCost_le_barStep h1) (hbar_base 1 (by decide))
  have hpull_cost : ∀ d : Nat, 1 ≤ d →
      U + bprScale W ^ d * U + ruleCost (4 * M_b1 + 5) ≤ bprScale W ^ (d + 1) * U :=
    fun d _ => scale_absorb3 (W := W) (d := d) (u_le_scale_pow W d U) (Nat.le_refl _)
      (Nat.le_trans hrc_b2 (u_le_scale_pow W d U))
  let B_t := bitVec W (e ⟨k - 1 - t, Nat.lt_of_lt_of_le (by omega) (k_le_bprW k)⟩)
  let E_bit := modExpConst k m g (mulVecW baseExp B_t)
  have hBt_M : B_t.maxSz M := maxSz_bitVec (he _) hM
  have hXb_exp : (mulVecW baseExp B_t).maxSz M_exp :=
    maxSz_mono (maxSz_mono (maxSz_mulVecW_simple hbE hBt_M) (mulSz_le_barSzN1 W M)) (barSzN_le_add W M 1 4)
  have hEb_sz : E_bit.maxSz M_base := maxSz_mono (maxSz_modExpConst hXb_exp hMexp_1) hExp_base
  have hexp := frege_repSq_exp_step_aux hk hm2 hmk ht hΓ hbase hbE he hM hz_bE hbase_eq
  have hrf_eq : FVecEq Γ' (repSqFactor k base e t) E_bit (bprScale W ^ 19 * U) := by
    have hrf_sz : (repSqFactor k base e t).maxSz M_b1 :=
      maxSz_mono (maxSz_repSqFactor hbase he hM t)
        (Nat.le_trans (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN1 W M))
          (Nat.le_trans (barSzN_le_add W M 1 4) (Nat.le_trans hMexp_base hMb_b1)))
    have hp := fveceq_pullback hΓ'_b1 (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
      hrf_sz (maxSz_mono hEb_sz hMb_b1) hΓ'_Γ hexp.1
    exact fveceq_mono hp (hpull_cost 18 (by decide))
  have hexp_mod : Nonempty (FModEq Γ' m (4 * k + 8) (barSzN W 4 M_base)
      (mulVecW (mulVecW E_t E_t) E_bit) E_next (bprScale W ^ 26 * U)) := by
    let M_b4 := barSzN W 4 M_base
    have hMb_b4 : M_base ≤ M_b4 := barSzN_le_add W M_base 0 4
    have hEt2_b4 : (mulVecW (mulVecW E_t E_t) E_bit).maxSz M_b4 :=
      maxSz_mono (maxSz_mulVecW_simple
        (maxSz_mono (maxSz_mulVecW_simple hEt_sz hEt_sz) (mulSz_le_barSzN1 W M_base))
        (maxSz_mono hEb_sz hMb_b1))
        (Nat.le_trans (mulSz_le_barSzN_succ W M_base 1) (barSzN_le_add W M_base 2 2))
    have hp := fmodeq_ne_pullback (M := M_b4) (M_Q := M_b4)
      (Nat.le_trans hΓ'_b1 (barSzN_le_add W M_base 1 3))
      (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b4))
      hEt2_b4 (maxSz_mono hEn_sz hMb_b4) (Nat.le_refl _) (Nat.le_trans hMbase_1 hMb_b4)
      hΓ'_Γ hexp.2
    refine fmodeq_ne_mono hp (Nat.le_refl _) (Nat.le_refl _) ?_
    have hrc_b5 : ruleCost (4 * addSz W (mulSz W M_b4) + 5) ≤ U :=
      Nat.le_trans (ruleCost_le_barStep_barSzN_succ W M_base 4) (hbar_base 5 (by decide))
    exact scale_absorb3 (W := W) (d := 25) (u_le_scale_pow W 25 U) (Nat.le_refl _)
      (Nat.le_trans hrc_b5 (u_le_scale_pow W 25 U))
  have hveq' : FVecEq Γ' (mulVecW (mulVecW (u t) (u t)) (repSqFactor k base e t))
      (addVecW (u (t + 1)) (mulVecW (q t) (constVec W m))) (bprScale W ^ 4 * U) := by
    have hL_sz : (mulVecW (mulVecW (u t) (u t)) (repSqFactor k base e t)).maxSz M_b1 :=
      maxSz_mono (maxSz_mulVecW_simple
        (maxSz_mono (maxSz_mulVecW_simple (hu t) (hu t)) (mulSz_le_barSzN1 W M))
        (maxSz_mono (maxSz_repSqFactor hbase he hM t)
          (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN1 W M))))
        (Nat.le_trans (mulSz_le_barSzN_succ W M 1)
          (Nat.le_trans (barSzN_le_add W M 2 3) (Nat.le_trans hMexp_base hMb_b1)))
    have hqm_sz : (mulVecW (q t) (constVec W m)).maxSz (barSzN W 1 M) :=
      maxSz_mono (maxSz_mulVecW_simple (hq t) (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_le_barSzN1 W M)
    have hR_sz : (addVecW (u (t + 1)) (mulVecW (q t) (constVec W m))).maxSz M_b1 :=
      maxSz_mono (maxSz_addVecW_simple (maxSz_mono (hu (t + 1)) (barSzN_le_add W M 0 1)) hqm_sz)
        (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (addSz2_le_barSzN_succ W M 1)
          (Nat.le_trans (barSzN_le_add W M 2 3) (Nat.le_trans hMexp_base hMb_b1))))
    have hp := fveceq_pullback hΓ'_b1 (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1)) hL_sz hR_sz hΓ'_Γ hveq
    exact fveceq_mono hp (hpull_cost 3 (by decide))
  have hsq_u : FVecEq Γ' (mulVecW (u t) (u t)) (mulVecW E_t E_t) (bprScale W ^ 3 * U) := by
    have hc := frege_mulVecW_cong_pow (M := M_b1) (a := 0) (b := 0) (U := bprScale W ^ 2 * U)
      hΓ'_b1 (maxSz_mono (hu t) (Nat.le_trans hM_base hMb_b1)) (maxSz_mono hEt_sz hMb_b1)
      (maxSz_mono (hu t) (Nat.le_trans hM_base hMb_b1)) (maxSz_mono hEt_sz hMb_b1) (Nat.le_trans hMbase_1 hMb_b1)
      (Nat.le_trans (mulStep_le_barStep (le_barSz W M_b1).1)
        (Nat.le_trans (hbar_base 1 (by decide)) (u_le_scale_pow W 2 U)))
      (fveceq_to_bar0 hut_Et (Nat.le_refl 2)) (fveceq_to_bar0 hut_Et (Nat.le_refl 2))
    exact fveceq_mono hc (bar_mul_bprScale_le (by decide))
  have hprod_u : FVecEq Γ' (mulVecW (mulVecW (u t) (u t)) (repSqFactor k base e t))
      (mulVecW (mulVecW E_t E_t) E_bit) (bprScale W ^ 20 * U) := by
    have hut2 : (mulVecW (u t) (u t)).maxSz M_b1 :=
      maxSz_mono (maxSz_mulVecW_simple (hu t) (hu t))
        (Nat.le_trans (mulSz_le_barSzN1 W M) (Nat.le_trans (barSzN_le_add W M 1 4) (Nat.le_trans hMexp_base hMb_b1)))
    have hEt2 : (mulVecW E_t E_t).maxSz M_b1 :=
      maxSz_mono (maxSz_mulVecW_simple hEt_sz hEt_sz) (mulSz_le_barSzN1 W M_base)
    have hrf_sz : (repSqFactor k base e t).maxSz M_b1 :=
      maxSz_mono (maxSz_repSqFactor hbase he hM t)
        (Nat.le_trans (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN1 W M))
          (Nat.le_trans (barSzN_le_add W M 1 4) (Nat.le_trans hMexp_base hMb_b1)))
    have hc := frege_mulVecW_cong_pow (M := M_b1) (a := 0) (b := 0) (U := bprScale W ^ 19 * U)
      hΓ'_b1 hut2 hEt2 hrf_sz (maxSz_mono hEb_sz hMb_b1) (Nat.le_trans hMbase_1 hMb_b1)
      (Nat.le_trans (mulStep_le_barStep (le_barSz W M_b1).1)
        (Nat.le_trans (hbar_base 1 (by decide)) (u_le_scale_pow W 19 U)))
      (fveceq_to_bar0 hsq_u (by decide)) (fveceq_to_bar0 hrf_eq (Nat.le_refl 19))
    exact fveceq_mono hc (bar_mul_bprScale_le (by decide))
  -- Combine: `u(t+1) + (q t)*m = (u t)^2 * factor = E_t^2 * E_bit` -> `FModEq Γ' m ... (u (t+1)) (E_t^2 * E_bit)`
  let M_b4 := barSzN W 4 M_base
  have hMb_b4 : M_base ≤ M_b4 := barSzN_le_add W M_base 0 4
  have hΓ'_b4 : Γ'.bSize ≤ M_b4 := Nat.le_trans hΓ'_b1 (barSzN_le_add W M_base 1 3)
  have hMb4_1 : 1 ≤ M_b4 := Nat.le_trans hMbase_1 hMb_b4
  have hmod_u_Et2 : Nonempty (FModEq Γ' m (4 * k + 8) M_b4
      (u (t + 1)) (mulVecW (mulVecW E_t E_t) E_bit) (bprScale W ^ 25 * U)) := by
    have hqt_sz : (q t).maxSz M_b4 := maxSz_mono (hq t) (Nat.le_trans hM_base hMb_b4)
    have hcongr_eq : FVecEq Γ' (addVecW (u (t + 1)) (mulVecW (q t) (constVec W m)))
        (addVecW (mulVecW (mulVecW E_t E_t) E_bit) (mulVecW (zeroVec W) (constVec W m)))
        (bprScale W ^ 23 * U) := by
      -- First prove `mulVecW (mulVecW (u t) (u t)) factor = mulVecW (E_t^2) E_bit + 0*m`
      have hqm_sz : (mulVecW (q t) (constVec W m)).maxSz (barSzN W 1 M) :=
        maxSz_mono (maxSz_mulVecW_simple (hq t) (maxSz_mono (maxSz_constVec W m) hM)) (mulSz_le_barSzN1 W M)
      have hR_sz : (addVecW (u (t + 1)) (mulVecW (q t) (constVec W m))).maxSz M_b4 :=
        maxSz_mono (maxSz_addVecW_simple (maxSz_mono (hu (t + 1)) (barSzN_le_add W M 0 1)) hqm_sz)
          (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (addSz2_le_barSzN_succ W M 1)
            (Nat.le_trans (barSzN_le_add W M 2 3) (Nat.le_trans hMexp_base hMb_b4))))
      have hL_sz : (mulVecW (mulVecW (u t) (u t)) (repSqFactor k base e t)).maxSz M_b4 :=
        maxSz_mono (maxSz_mulVecW_simple
          (maxSz_mono (maxSz_mulVecW_simple (hu t) (hu t)) (mulSz_le_barSzN1 W M))
          (maxSz_mono (maxSz_repSqFactor hbase he hM t)
            (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN1 W M))))
          (Nat.le_trans (mulSz_le_barSzN_succ W M 1)
            (Nat.le_trans (barSzN_le_add W M 2 3) (Nat.le_trans hMexp_base hMb_b4)))
      let M_b2 := barSzN W 2 M_base
      have hMb1_2 : M_b1 ≤ M_b2 := barSzN_le_add W M_base 1 1
      have hMb2_4 : M_b2 ≤ M_b4 := barSzN_le_add W M_base 2 2
      have hEt2_sz : (mulVecW (mulVecW E_t E_t) E_bit).maxSz M_b2 :=
        maxSz_barSz_barSzN_le (maxSz_mono (maxSz_mulVecW_simple
          (maxSz_mono (maxSz_mulVecW_simple hEt_sz hEt_sz) (mulSz_le_barSzN1 W M_base))
          (maxSz_mono hEb_sz hMb_b1)) (mulSz_le_barSz W M_b1))
      have hrc_b4 : ruleCost M_b4 ≤ U :=
        Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_b4).1 (le_addSz W _).1))
          (hbar_base 4 (by decide))
      have hsym := fveceq_mono (fveceq_symm (M := M_b4) hΓ'_b4 hL_sz hR_sz hveq')
        (scale_absorb2 (W := W) (d := 20)
          (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 4 ≤ 20)))
          (Nat.le_trans hrc_b4 (u_le_scale_pow W 20 U)))
      have htr1_raw := fveceq_trans (M := M_b4) hΓ'_b4 hR_sz hL_sz (maxSz_mono hEt2_sz hMb2_4) hsym
        (fveceq_mono hprod_u (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 20 ≤ 21))))
      have htr1 := fveceq_mono htr1_raw (scale_absorb3 (W := W) (d := 21) (Nat.le_refl (bprScale W ^ 21 * U))
        (Nat.le_refl (bprScale W ^ 21 * U)) (Nat.le_trans hrc_b4 (u_le_scale_pow W 21 U)))
      have hz0 : FVecEq Γ' (addVecW (mulVecW (mulVecW E_t E_t) E_bit) (mulVecW (zeroVec W) (constVec W m)))
          (mulVecW (mulVecW E_t E_t) E_bit) (bprScale W ^ 2 * U) := by
        let M_b3 := barSzN W 3 M_base
        have hMb2_3 : M_b2 ≤ M_b3 := barSzN_le_add W M_base 2 1
        have hMb1_3 : M_b1 ≤ M_b3 := barSzN_le_add W M_base 1 2
        have hMb_3 : M_base ≤ M_b3 := barSzN_le_add W M_base 0 3
        have hm0 := fveceq_mono (frege_mulVecW_zeroL (M := M_b1) hΓ'_b1
          (maxSz_mono (maxSz_constVec W m) (Nat.le_trans hMbase_1 hMb_b1)) (Nat.le_trans hMbase_1 hMb_b1))
          (Nat.le_trans (mulStep_le_barStep (le_barSz W M_b1).1) (hbar_base 1 (by decide)))
        have hqm0_sz : (mulVecW (zeroVec W) (constVec W m)).maxSz M_b3 := by
          have h1 := maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hMbase_1 hMb_b1))
            (maxSz_mono (maxSz_constVec W m) (Nat.le_trans hMbase_1 hMb_b1))) (mulSz_le_barSzN_succ W M_base 1)
          exact maxSz_mono h1 hMb2_3
        have ha0 := frege_addVecW_cong_step (M := M_b3)
          (Nat.le_trans hΓ'_b1 hMb1_3)
          (maxSz_mono hEt2_sz hMb2_3) (maxSz_mono hEt2_sz hMb2_3)
          hqm0_sz
          (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hMbase_1 hMb_3))
          (fveceq_refl Γ' _ (Nat.le_trans hΓ'_b1 hMb1_3) (maxSz_mono hEt2_sz hMb2_3)) hm0
        have haR := fveceq_mono (frege_addVecW_zeroR_step (M := M_b2) (Nat.le_trans hΓ'_b1 hMb1_2) hEt2_sz
          (Nat.le_trans hMbase_1 (Nat.le_trans hMb_b1 hMb1_2)))
          (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M_b2).1 (le_addSz W _).1))
            (hbar_base 2 (by decide)))
        have hrc_b3 : ruleCost M_b3 ≤ U :=
          Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_b3).1 (le_addSz W _).1))
            (hbar_base 3 (by decide))
        have hvs_b3 : vecStep W M_b3 ≤ U :=
          Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_barSz W M_b3).1 (le_addSz W _).1))
            (hbar_base 3 (by decide))
        have ha0_u : FVecEq Γ' (addVecW (mulVecW (mulVecW E_t E_t) E_bit) (mulVecW (zeroVec W) (constVec W m)))
            (addVecW (mulVecW (mulVecW E_t E_t) E_bit) (zeroVec W)) (bprScale W ^ 1 * U) :=
          fveceq_mono ha0 (addVecW_cong_unit_le hrc_b3 hvs_b3)
        have hadd0_sz :
            (addVecW (mulVecW (mulVecW E_t E_t) E_bit) (mulVecW (zeroVec W) (constVec W m))).maxSz M_b3 := by
          have h1 := maxSz_addVecW_simple hEt2_sz (maxSz_mono (maxSz_mulVecW_simple
            (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hMbase_1 hMb_b1))
            (maxSz_mono (maxSz_constVec W m) (Nat.le_trans hMbase_1 hMb_b1))) (mulSz_le_barSzN_succ W M_base 1))
          exact maxSz_mono h1 (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN_succ W M_base 2))
        have hadd1_sz : (addVecW (mulVecW (mulVecW E_t E_t) E_bit) (zeroVec W)).maxSz M_b3 := by
          have h1 := maxSz_addVecW_simple hEt2_sz
            (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hMbase_1 (Nat.le_trans hMb_b1 hMb1_2)))
          exact maxSz_mono h1 (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN_succ W M_base 2))
        have htr := fveceq_trans (M := M_b3) (Nat.le_trans hΓ'_b1 hMb1_3)
          hadd0_sz hadd1_sz (maxSz_mono hEt2_sz hMb2_3) ha0_u haR
        exact fveceq_mono htr (scale_absorb3 (W := W) (d := 1) (Nat.le_refl _) (u_le_scale_pow W 1 U)
          (Nat.le_trans hrc_b3 (u_le_scale_pow W 1 U)))
      have hadd0_b4 : (addVecW (mulVecW (mulVecW E_t E_t) E_bit) (mulVecW (zeroVec W) (constVec W m))).maxSz M_b4 := by
        have h1 := maxSz_addVecW_simple hEt2_sz (maxSz_mono (maxSz_mulVecW_simple
          (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hMbase_1 hMb_b1))
          (maxSz_mono (maxSz_constVec W m) (Nat.le_trans hMbase_1 hMb_b1))) (mulSz_le_barSzN_succ W M_base 1))
        exact maxSz_mono (maxSz_mono h1 (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN_succ W M_base 2)))
          (barSzN_le_add W M_base 3 1)
      have hsym_z0 := fveceq_mono (fveceq_symm (M := M_b4) hΓ'_b4 hadd0_b4 (maxSz_mono hEt2_sz hMb2_4) hz0)
        (scale_absorb2 (W := W) (d := 21)
          (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 2 ≤ 21)))
          (Nat.le_trans hrc_b4 (u_le_scale_pow W 21 U)))
      have htr2 := fveceq_trans (M := M_b4) hΓ'_b4 hR_sz (maxSz_mono hEt2_sz hMb2_4) hadd0_b4 htr1 hsym_z0
      exact fveceq_mono htr2 (scale_absorb3 (W := W) (d := 22) (Nat.le_refl (bprScale W ^ 22 * U))
        (Nat.le_refl (bprScale W ^ 22 * U))
        (Nat.le_trans hrc_b4 (u_le_scale_pow W 22 U)))
    have hqt_k : ZeroAbove Γ' (q t) (4 * k + 8) (bprScale W ^ 4 * U) := by
      have h3kW : 3 * k ≤ W := by
        have hw := cut4k10_width k; dsimp only [W]; omega
      have hz_raw := zeroAbove_of_lt_constVec_le (W := W) (K := 3 * k) hΓ (hq t) hM (Nat.le_refl _)
        h3kW hlt_qt
      have hpull := zeroAbove_pullback hΓ'_b1 (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
        (maxSz_mono (hq t) (Nat.le_trans hM_base hMb_b1)) hΓ'_Γ
        (zeroAbove_mono hz_raw (by omega : 3 * k ≤ 4 * k + 8) (Nat.le_refl _))
      refine zeroAbove_mono hpull (Nat.le_refl _) ?_
      have hrc_ob : ruleCost7 (orderBound W M) ≤ U :=
        Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1))
          (repSq_hbar0_M hM)
      have hW1 : (W + 1) * ruleCost7 (orderBound W M) ≤ bprScale W ^ 2 * U := by
        have hW_b := Nat.le_trans (Nat.le_mul_of_pos_right (W + 1) (by decide : 0 < 1))
          (mul_W_succ_le_bprScale (by decide : 1 ≤ 16))
        have h1 : (W + 1) * ruleCost7 (orderBound W M) ≤ bprScale W * (bprScale W ^ 1 * U) :=
          Nat.mul_le_mul hW_b (Nat.le_trans hrc_ob (u_le_scale_pow W 1 U))
        have h2 : bprScale W * (bprScale W ^ 1 * U) = bprScale W ^ 2 * U := by
          rw [← Nat.mul_assoc, Nat.pow_one, ← Nat.pow_two]
        exact h2 ▸ h1
      have hadd := scale_absorb4 (W := W) (d := 2)
        (u_le_scale_pow W 2 U) (Nat.le_refl (bprScale W ^ 2 * U)) hW1
        (Nat.le_trans hrc_b2 (u_le_scale_pow W 2 U))
      rw [← Nat.add_assoc U (bprScale W ^ 2 * U)]
      exact Nat.le_trans hadd (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 3 ≤ 4)))
    exact ⟨⟨q t, zeroVec W, maxSz_mono (hq t) (Nat.le_trans hM_base hMb_b4),
      maxSz_mono (maxSz_zeroVec W) hMb4_1,
      zeroAbove_mono hqt_k (Nat.le_refl _) (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 4 ≤ 25))),
      zeroAbove_mono (zeroAbove_zeroVec hΓ'_b4) (Nat.zero_le (4 * k + 8))
        (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_b4).1 (le_addSz W _).1))
          (hbar_base 4 (by decide))) (u_le_scale_pow W 25 U)),
      fveceq_mono hcongr_eq (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 23 ≤ 25)))⟩⟩
  have hmod_u_En : Nonempty (FModEq Γ' m (4 * k + 9) (barSzN W 5 M_base)
      (u (t + 1)) E_next (bprScale W ^ 27 * U)) := by
    have hEt2_sz : (mulVecW (mulVecW E_t E_t) E_bit).maxSz M_b4 := by
      have h1 := maxSz_mono (maxSz_mulVecW_simple
        (maxSz_mono (maxSz_mulVecW_simple hEt_sz hEt_sz) (mulSz_le_barSzN1 W M_base))
        (maxSz_mono hEb_sz hMb_b1)) (mulSz_le_barSzN_succ W M_base 1)
      exact maxSz_mono h1 (barSzN_le_add W M_base 2 2)
    have htr := fmodeq_ne_trans_u (M := M_b4) (K := 4 * k + 8) (a := 0) (b := 0)
      (U := bprScale W ^ 26 * U) (m := m)
      hΓ'_b4 (maxSz_mono (hu (t + 1)) (Nat.le_trans hM_base hMb_b4)) hEt2_sz
      (maxSz_mono hEn_sz hMb_b4) hMb4_1
      (Nat.le_trans (Nat.le_trans (barStep_trans_barSzN_aux W M_base 4)
        (hbar_base 5 (by decide))) (u_le_scale_pow W 26 U))
      (fmodeq_ne_mono hmod_u_Et2 (Nat.le_refl _) (Nat.le_refl _)
        (to_bar0 (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 25 ≤ 26))) (Nat.le_refl 26)))
      (fmodeq_ne_mono hexp_mod (Nat.le_refl _) (Nat.le_refl _) (to_bar0 (Nat.le_refl _) (Nat.le_refl 26)))
    exact fmodeq_ne_mono htr (Nat.le_refl _)
      (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN_succ W M_base 4))
      (bar_mul_bprScale_le (by decide))
  have hrc_b1 : ruleCost M_b1 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_b1).1 (le_addSz W _).1))
      (hbar_base 1 (by decide))
  have hlt_En : FDerives Γ' (ltVec E_next (constVec W m)) (bprScale W ^ 2 * U) := by
    have hElt := (frege_modExpConst_lt (g := g) _ hk hm2 hmk (Nat.le_trans hΓ hM_exp) hXn_exp hMexp_1).1
    have hElt_u : FDerives Γ (ltVec E_next (constVec W m)) (bprScale W ^ 1 * U) :=
      hElt.mono (by rw [Nat.pow_one]; exact Nat.mul_le_mul_left _ hmeu_exp_U)
    have hp := fderives_pullback hΓ'_b1 (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
      (Nat.le_trans (bSize_ltVec_addSz hEn_sz (maxSz_mono (maxSz_constVec W m) hMbase_1))
        (Nat.le_trans (le_addSz W (addSz W M_base)).1 (addSz2_le_barSzN1 W M_base)))
      hΓ'_Γ hElt_u
    exact hp.mono (scale_absorb3 (W := W) (d := 1) (u_le_scale_pow W 1 U)
      (Nat.le_refl (bprScale W ^ 1 * U)) (Nat.le_trans hrc_b1 (u_le_scale_pow W 1 U)))
  have hlt_un' : FDerives Γ' (ltVec (u (t + 1)) (constVec W m)) (bprScale W ^ 3 * U) := by
    have hp := fderives_pullback hΓ'_b1 (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
      (Nat.le_trans (bSize_ltVec_addSz (maxSz_mono (hu (t + 1)) hM_base)
        (maxSz_mono (maxSz_constVec W m) hMbase_1))
        (Nat.le_trans (le_addSz W (addSz W M_base)).1 (addSz2_le_barSzN1 W M_base)))
      hΓ'_Γ hlt_next
    exact hp.mono (scale_absorb3 (W := W) (d := 2) (u_le_scale_pow W 2 U)
      (Nat.le_refl (bprScale W ^ 2 * U)) (Nat.le_trans hrc_b1 (u_le_scale_pow W 2 U)))
  have hun_En : FVecEq Γ' (u (t + 1)) E_next (bprScale W ^ 28 * U) := by
    let M_b5 := barSzN W 5 M_base
    have hMb_b5 : M_base ≤ M_b5 := barSzN_le_add W M_base 0 5
    have hbar5 : barStep W (barSzN W 1 M_b5) ≤ bprScale W ^ 27 * U := by
      have h6 := hbar_base 6 (by decide)
      rw [show (6 : Nat) = 1 + 5 by decide, ← barSzN_add W M_base 5 1] at h6
      exact Nat.le_trans h6 (u_le_scale_pow W 27 U)
    have huniq := fmodeq_ne_unique_lt_u (M := M_b5) (K := 4 * k + 9)
      (S₁ := bprScale W ^ 3 * U) (S₂ := bprScale W ^ 27 * U) (U := bprScale W ^ 27 * U) (m := m)
      (Nat.le_trans hΓ'_b4 (barSzN_le_add W M_base 4 1))
      (maxSz_mono (hu (t + 1)) (Nat.le_trans hM_base hMb_b5))
      (maxSz_mono hEn_sz hMb_b5) (Nat.le_trans hMbase_1 hMb_b5)
      (Nat.lt_of_le_of_lt hmk (two_pow_lt_two_pow (by omega)))
      (Nat.le_trans (by
        have hg : ∀ x : Nat, 2 * (4 * x + 9) + 4 ≤ 2 * (4 * x + 10) + 4 := fun _ => by omega
        exact hg k) (cut4k10_width k))
      hlt_un' (hlt_En.mono (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 2 ≤ 3))))
      hmod_u_En
      (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 3 ≤ 27)))
      (Nat.le_refl _)
      hbar5
    exact fveceq_mono huniq (by rw [← Nat.mul_assoc, ← Nat.pow_succ']; exact Nat.le_refl _)
  have hpack : FDerives Γ' (vecEqForm (u (t + 1)) E_next) (bprScale W ^ 30 * U) := by
    have hrc_b1 : ruleCost (addSz W M_b1) ≤ bprScale W ^ 28 * U :=
      Nat.le_trans (ruleCost_le_barStep (addSz_mono (le_barSz W M_b1).1))
        (Nat.le_trans (hbar_base 1 (by decide)) (u_le_scale_pow W 28 U))
    have hp := fveceq_pack_u (M := M_b1) (U := bprScale W ^ 28 * U) hΓ'_b1
      (maxSz_mono (hu (t + 1)) (Nat.le_trans hM_base hMb_b1))
      (maxSz_mono hEn_sz hMb_b1) (Nat.le_refl _) hrc_b1 hun_En
    exact hp.mono (Nat.le_trans
      (by rw [← Nat.mul_assoc, Nat.mul_comm (bprScale W), ← Nat.pow_succ]; exact Nat.le_refl _)
      (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 29 ≤ 30))))
  exact ⟨hpack.mono (Nat.mul_le_mul_right U (bprScale_pow_le (by decide))), hlt_next⟩

/-- **Repeated-Squaring Polynomial-Size Frege Verification (`frege_repSq_modExpConst`):**
Whenever `Γ ⊢ base = modExpConst k m g baseExp`, `Γ ⊢ uInit = oneVec`, and `Γ ⊢ repSqSteps ... r`,
`Γ` proves `u r = modExpConst k m g (mulVecW baseExp (msbPrefixVec k e r))` and `u r < m`
in polynomial Frege size. -/
theorem frege_repSq_modExpConst {k M S₀ m g : Nat} {Γ : BForm}
    {base baseExp e : BVec (bprW k)} {u q : Nat → BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (hbase : base.maxSz M) (hbE : baseExp.maxSz M) (he : e.maxSz M)
    (hu : ∀ i, (u i).maxSz M) (hq : ∀ i, (q i).maxSz M) (hM : 1 ≤ M)
    (hz_bE : ZeroAbove Γ baseExp k S₀)
    (hbase_eq : FVecEq Γ base (modExpConst k m g baseExp) S₀)
    (hu0 : FVecEq Γ (u 0) (oneVec (bprW k)) S₀) :
    ∀ {r : Nat}, r ≤ k →
      (repSqSteps k m base e u q r).bSize ≤ M →
      FDerives Γ (repSqSteps k m base e u q r) S₀ →
      FVecEq Γ (u r) (modExpConst k m g (mulVecW baseExp (msbPrefixVec k e r)))
        (bprScale (bprW k) ^ 38 * repSqUnit k M S₀) ∧
      FDerives Γ (ltVec (u r) (constVec (bprW k) m))
        (bprScale (bprW k) ^ 38 * repSqUnit k M S₀) := by
  intro r hrk hsteps_sz hsteps
  let W := bprW k
  let U := repSqUnit k M S₀
  let M_exp := barSzN W 5 M
  let M_base := modExpSz k M_exp + modExpAddModSz k M_exp
  have hM_exp : M ≤ M_exp := barSzN_le_add W M 0 5
  have hMexp_1 : 1 ≤ M_exp := Nat.le_trans hM hM_exp
  have hExp_base : modExpSz k M_exp ≤ M_base := Nat.le_add_right _ _
  have hMexp_base : M_exp ≤ M_base := Nat.le_trans (le_modExpSz k M_exp hMexp_1) hExp_base
  have hM_base : M ≤ M_base := Nat.le_trans hM_exp hMexp_base
  have hMbase_1 : 1 ≤ M_base := Nat.le_trans hM hM_base
  have hS0_U : S₀ ≤ U := le_repSqUnit_S0 k M S₀
  have hmeu_exp_U : modExpUnit k M_exp ≤ U := le_repSqUnit_meuExp k M S₀
  have hbar8_U : barStep W (barSzN W 8 M_base) ≤ U := le_repSqUnit_bar8 k M S₀
  have hbar_base : ∀ n ≤ 8, barStep W (barSzN W n M_base) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add W M_base n (8 - n)
      rw [show n + (8 - n) = 8 by omega] at h; exact h)) hbar8_U
  have hbar_exp : ∀ n ≤ 8, barStep W (barSzN W n M_exp) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (barSzN_mono n hMexp_base)) (hbar_base n hn)
  have hbar_M : ∀ n ≤ 3, barStep W (barSzN W n M) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (by
      have h := barSzN_le_add W M n (5 - n)
      rw [show n + (5 - n) = 5 by omega] at h; exact h)) (repSq_hbar0_exp hM)
  have hstep : ∀ {r : Nat}, r ≤ k →
      (repSqSteps k m base e u q r).bSize ≤ M →
      FDerives Γ (repSqSteps k m base e u q r) (S₀ + (k - r) * ruleCost M) →
      FDerives Γ (vecEqForm (u r) (modExpConst k m g (mulVecW baseExp (msbPrefixVec k e r))))
        (bprScale W ^ 19 * U + r * (bprScale W ^ 35 * U)) ∧
      FDerives Γ (ltVec (u r) (constVec W m)) (bprScale W ^ 20 * U) := by
    intro r hrk hsteps_sz hsteps
    induction r with
    | zero =>
        let P0 := msbPrefixVec k e 0
        let X0 := mulVecW baseExp P0
        let M_b1 := barSzN W 1 M_base
        have hMb_b1 : M_base ≤ M_b1 := barSzN_le_add W M_base 0 1
        have hP0_M : P0.maxSz M := maxSz_msbPrefixVec k he hM 0
        have hX0_b1 : X0.maxSz (barSzN W 1 M) := maxSz_mono (maxSz_mulVecW_simple hbE hP0_M) (mulSz_le_barSzN1 W M)
        have hX0_exp : X0.maxSz M_exp := maxSz_mono hX0_b1 (barSzN_le_add W M 1 4)
        have hz_X0 : ZeroAbove Γ X0 0 (bprScale W ^ 2 * U) := by
          have hmul0 : FVecEq Γ X0 (zeroVec W) (bprScale W ^ 1 * U) := by
            have hzR := fveceq_mono (frege_mulVecW_zeroR hΓ hbE hM)
              (Nat.le_trans (mulStep_le_barStep (le_barSz W M).1) (repSq_hbar0_M (S₀ := S₀) hM))
            have hP0_eq : P0 = zeroVec W := msbPrefixVec_zero k e
            have hX0_eq : X0 = mulVecW baseExp (zeroVec W) := by dsimp only [X0]; rw [hP0_eq]
            rw [hX0_eq]
            exact fveceq_mono hzR (u_le_scale_pow W 1 U)
          have hza := za_of_fveceq (M := M_exp) (Nat.le_trans hΓ hM_exp) hX0_exp
            (maxSz_mono (maxSz_zeroVec W) hMexp_1) hMexp_1
            hmul0 (zeroAbove_zeroVec (Nat.le_trans hΓ hM_exp))
          exact zeroAbove_mono hza (Nat.le_refl 0) (scale_absorb3 (W := W) (d := 1)
            (Nat.le_refl _)
            (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
              (Nat.le_trans (le_barSz W M_exp).1 (le_addSz W _).1)) (repSq_hbar0_exp hM))
              (u_le_scale_pow W 1 U))
            (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
              (Nat.le_trans (le_barSz W M_exp).1 (le_addSz W _).1)) (repSq_hbar0_exp hM))
              (u_le_scale_pow W 1 U)))
        have hE0_one : FVecEq Γ (modExpConst k m g X0) (oneVec W) (bprScale W ^ 15 * U) := by
          have hraw := frege_modExpConst_zero (g := g) X0 hk hm2 hmk (Nat.le_trans hΓ hM_exp) hX0_exp hMexp_1 hz_X0
          refine fveceq_mono hraw ?_
          have hsum : modExpUnit k M_exp + bprScale W ^ 2 * U ≤ bprScale W ^ 3 * U :=
            scale_absorb2 (W := W) (d := 2) (Nat.le_trans hmeu_exp_U (u_le_scale_pow W 2 U)) (Nat.le_refl _)
          calc bprScale W ^ 12 * (modExpUnit k M_exp + bprScale W ^ 2 * U)
              ≤ bprScale W ^ 12 * (bprScale W ^ 3 * U) := Nat.mul_le_mul_left _ hsum
            _ = bprScale W ^ 15 * U := scale_pow_mul W 12 3 U
        have hu0_E0 : FVecEq Γ (u 0) (modExpConst k m g X0) (bprScale W ^ 17 * U) := by
          have hsym := fveceq_symm (M := M_b1)
            (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
            (maxSz_mono (maxSz_modExpConst hX0_exp hMexp_1) (Nat.le_trans hExp_base hMb_b1))
            (maxSz_mono (maxSz_constVec W 1) (Nat.le_trans hMbase_1 hMb_b1)) hE0_one
          have hrc_b1 : ruleCost M_b1 ≤ U :=
            Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_b1).1 (le_addSz W _).1))
              (hbar_base 1 (by decide))
          have hsym_u : FVecEq Γ (oneVec W) (modExpConst k m g X0) (bprScale W ^ 16 * U) :=
            fveceq_mono hsym (scale_absorb2 (W := W) (d := 15) (Nat.le_refl (bprScale W ^ 15 * U))
              (Nat.le_trans hrc_b1 (u_le_scale_pow W 15 U)))
          have htr := fveceq_trans (M := M_b1)
            (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
            (maxSz_mono (hu 0) (Nat.le_trans hM_base hMb_b1))
            (maxSz_mono (maxSz_constVec W 1) (Nat.le_trans hMbase_1 hMb_b1))
            (maxSz_mono (maxSz_modExpConst hX0_exp hMexp_1) (Nat.le_trans hExp_base hMb_b1))
            (fveceq_mono hu0 hS0_U) hsym_u
          exact fveceq_mono htr (scale_absorb3 (W := W) (d := 16)
            (u_le_scale_pow W 16 U) (Nat.le_refl (bprScale W ^ 16 * U))
            (Nat.le_trans hrc_b1 (u_le_scale_pow W 16 U)))
        have hpack0 : FDerives Γ (vecEqForm (u 0) (modExpConst k m g X0)) (bprScale W ^ 19 * U) := by
          have h1 : addSz W M_base ≤ addSz W (barSz W M_base) :=
            addSz_mono (le_barSz W M_base).1
          have hrc_b : ruleCost (addSz W M_base) ≤ bprScale W ^ 17 * U :=
            Nat.le_trans (ruleCost_le_barStep h1)
              (Nat.le_trans
                (by have h0 := hbar_base 0 (by decide); rw [barSzN_zero] at h0; exact h0)
                (u_le_scale_pow W 17 U))
          have hp := fveceq_pack_u (M := M_base) (U := bprScale W ^ 17 * U)
            (Nat.le_trans hΓ hM_base) (maxSz_mono (hu 0) hM_base)
            (maxSz_mono (maxSz_modExpConst hX0_exp hMexp_1) hExp_base)
            (Nat.le_refl (bprScale W ^ 17 * U)) hrc_b hu0_E0
          have hm18 : bprScale W * (bprScale W ^ 17 * U) ≤ bprScale W ^ 19 * U := by
            rw [← Nat.mul_assoc, Nat.mul_comm (bprScale W), ← Nat.pow_succ]
            exact Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 18 ≤ 19))
          exact hp.mono hm18
        have hlt0 : FDerives Γ (ltVec (u 0) (constVec W m)) (bprScale W ^ 20 * U) := by
          have hElt := (frege_modExpConst_lt (g := g) X0 hk hm2 hmk (Nat.le_trans hΓ hM_exp) hX0_exp hMexp_1).1
          have hsym := fveceq_symm (M := M_b1)
            (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
            (maxSz_mono (hu 0) (Nat.le_trans hM_base hMb_b1))
            (maxSz_mono (maxSz_modExpConst hX0_exp hMexp_1) (Nat.le_trans hExp_base hMb_b1)) hu0_E0
          have hsym_u : FVecEq Γ (modExpConst k m g X0) (u 0) (bprScale W ^ 18 * U) :=
            fveceq_mono hsym (scale_absorb2 (W := W) (d := 17) (Nat.le_refl _)
              (Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
                (Nat.le_trans (le_barSz W M_b1).1 (le_addSz W _).1)) (hbar_base 1 (by decide)))
                (u_le_scale_pow W 17 U)))
          have hcong := frege_ltVec_cong_left (M := M_b1)
            (Nat.le_trans hΓ (Nat.le_trans hM_base hMb_b1))
            (maxSz_mono (maxSz_modExpConst hX0_exp hMexp_1) (Nat.le_trans hExp_base hMb_b1))
            (maxSz_mono (hu 0) (Nat.le_trans hM_base hMb_b1))
            (maxSz_mono (maxSz_constVec W m) (Nat.le_trans hMbase_1 hMb_b1))
            (Nat.le_trans hMbase_1 hMb_b1)
            hsym_u (hElt.mono (Nat.mul_le_mul_left _ hmeu_exp_U))
          refine hcong.mono ?_
          have hrc_b2 : ruleCost (addSz W (addSz W M_b1)) ≤ U :=
            Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz2_le_barSz W M_b1) (le_addSz W _).1))
              (hbar_base 1 (by decide))
          have hW2 : 2 * W ≤ bprScale W := by
            have hg : ∀ w : Nat, 2 * w ≤ (w + 1) * 2 := fun _ => by omega
            exact Nat.le_trans (hg W) (mul_W_succ_le_bprScale (by decide : 2 ≤ 16))
          have hW9 : 9 * W + 3 ≤ bprScale W := by
            have hg : ∀ w : Nat, 9 * w + 3 ≤ (w + 1) * 9 := fun _ => by omega
            exact Nat.le_trans (hg W) (mul_W_succ_le_bprScale (by decide : 9 ≤ 16))
          have hp1 : 2 * W * (bprScale W ^ 18 * U) ≤ bprScale W ^ 19 * U := by
            rw [← Nat.mul_assoc]
            calc (2 * W) * bprScale W ^ 18 * U ≤ bprScale W * bprScale W ^ 18 * U :=
                Nat.mul_le_mul_right U (Nat.mul_le_mul_right (bprScale W ^ 18) hW2)
              _ = bprScale W ^ 19 * U := by
                rw [Nat.mul_comm (bprScale W), ← Nat.pow_succ]
          have hp2 : bprScale W * U ≤ bprScale W ^ 19 * U := by
            have h19 : bprScale W ≤ bprScale W ^ 19 :=
              Nat.le_trans (Nat.le_of_eq (Nat.pow_one (bprScale W)).symm) (bprScale_pow_le (by decide : 1 ≤ 19))
            exact Nat.mul_le_mul_right U h19
          have hp3 : (9 * W + 3) * ruleCost (addSz W (addSz W M_b1)) ≤ bprScale W ^ 19 * U :=
            Nat.le_trans (Nat.mul_le_mul hW9 hrc_b2) hp2
          exact scale_absorb3 (W := W) (d := 19) hp1 hp2 hp3
        exact ⟨hpack0.mono (by rw [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _), hlt0⟩
    | succ t ih =>
        have htk : t < k := hrk
        have hsteps_prev_sz : (repSqSteps k m base e u q t).bSize ≤ M := by
          dsimp only [repSqSteps, BForm.bSize] at hsteps_sz
          have hg : ∀ a b m0 : Nat, a + b + 1 ≤ m0 → a ≤ m0 := fun _ _ _ _ => by omega
          exact hg _ _ M hsteps_sz
        have hsteps_prev : FDerives Γ (repSqSteps k m base e u q t) (S₀ + (k - t) * ruleCost M) := by
          have hel := (fderives_andEL hsteps).mono (by
            dsimp only [repSqSteps, BForm.bSize] at hsteps_sz
            have hg : ∀ s g a b m0 : Nat, g ≤ m0 → a + b + 1 ≤ m0 →
                s + 10 * g + 18 * a + 10 * b + 30 ≤ s + 2 * 10 ^ 10 * (m0 + 1) :=
              fun _ _ _ _ _ _ _ => by omega
            exact hg (S₀ + (k - (t + 1)) * ruleCost M) Γ.bSize _ _ M hΓ hsteps_sz)
          have hsub : k - t = k - (t + 1) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
          exact hel
        obtain ⟨ih_pack, _⟩ := ih (Nat.le_of_lt htk) hsteps_prev_sz hsteps_prev
        have hst : FDerives Γ (repSqStepForm k m base e (u t) (u (t + 1)) (q t) t)
            (bprScale W ^ 1 * U) := by
          have her := (fderives_andER hsteps).mono (by
            dsimp only [repSqSteps, BForm.bSize] at hsteps_sz
            have hg : ∀ s g a b m0 : Nat, g ≤ m0 → a + b + 1 ≤ m0 →
                s + 10 * g + 10 * a + 18 * b + 30 ≤ s + 2 * 10 ^ 10 * (m0 + 1) :=
              fun _ _ _ _ _ _ _ => by omega
            exact hg (S₀ + (k - (t + 1)) * ruleCost M) Γ.bSize _ _ M hΓ hsteps_sz)
          have hrc_M : ruleCost M ≤ U :=
            Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1))
              (repSq_hbar0_M hM)
          have hkW : k - (t + 1) ≤ W := Nat.le_trans (Nat.sub_le k (t + 1)) (k_le_bprW k)
          have hm1 : (k - (t + 1)) * ruleCost M ≤ W * U := Nat.mul_le_mul hkW hrc_M
          have h2e : 2 * 10 ^ 10 * (M + 1) ≤ ruleCost M := by dsimp only [ruleCost]; omega
          have hW2 : W + 2 ≤ bprScale W := by
            have hg : ∀ w : Nat, w + 2 ≤ (w + 16) ^ 1 := fun w => by rw [Nat.pow_one]; omega
            exact Nat.le_trans (hg W) (bar_pow_le_bprScale (by decide))
          refine her.mono ?_
          rw [Nat.pow_one]
          have hWU : U + W * U + U = (W + 2) * U := by
            rw [Nat.add_mul (W : Nat) 2 U]; omega
          calc S₀ + (k - (t + 1)) * ruleCost M + 2 * 10 ^ 10 * (M + 1)
              ≤ U + W * U + U := Nat.add_le_add (Nat.add_le_add hS0_U hm1) (Nat.le_trans h2e hrc_M)
            _ = (W + 2) * U := hWU
            _ ≤ bprScale W * U := Nat.mul_le_mul_right U hW2
        have hstep1 := frege_repSq_step_invariant hk hm2 hmk htk hΓ hbase hbE he hu hq hM hz_bE hbase_eq hst
        let E_t := modExpConst k m g (mulVecW baseExp (msbPrefixVec k e t))
        let E_next := modExpConst k m g (mulVecW baseExp (msbPrefixVec k e (t + 1)))
        have hPt_M : (msbPrefixVec k e t).maxSz M := maxSz_msbPrefixVec k he hM t
        have hPn_M : (msbPrefixVec k e (t + 1)).maxSz M := maxSz_msbPrefixVec k he hM (t + 1)
        have hX1_exp : (mulVecW baseExp (msbPrefixVec k e t)).maxSz M_exp :=
          maxSz_mono (maxSz_mono (maxSz_mulVecW_simple hbE hPt_M) (mulSz_le_barSzN1 W M)) (barSzN_le_add W M 1 4)
        have hXn_exp : (mulVecW baseExp (msbPrefixVec k e (t + 1))).maxSz M_exp :=
          maxSz_mono (maxSz_mono (maxSz_mulVecW_simple hbE hPn_M) (mulSz_le_barSzN1 W M)) (barSzN_le_add W M 1 4)
        have hEt_sz : E_t.maxSz M_base := maxSz_mono (maxSz_modExpConst hX1_exp hMexp_1) hExp_base
        have hEn_sz : E_next.maxSz M_base := maxSz_mono (maxSz_modExpConst hXn_exp hMexp_1) hExp_base
        have hpair_raw := fderives_andI (fderives_id Γ) ih_pack
        have hpair_eq : ∀ s19 ts : Nat,
            25 * Γ.bSize + 20 + (s19 + ts) + 20 * Γ.bSize + 24 * Γ.bSize +
              24 * (vecEqForm (u t) E_t).bSize + 50 =
            (s19 + ts) + (69 * Γ.bSize + 24 * (vecEqForm (u t) E_t).bSize + 70) :=
          fun _ _ => by omega
        have hpair : FDerives Γ (Γ.and (vecEqForm (u t) E_t))
            ((bprScale W ^ 19 * U + t * (bprScale W ^ 35 * U)) +
              (69 * Γ.bSize + 24 * (vecEqForm (u t) E_t).bSize + 70)) :=
          hpair_raw.mono (Nat.le_of_eq (hpair_eq (bprScale W ^ 19 * U) (t * (bprScale W ^ 35 * U))))
        have hcut := fderives_syl hpair hstep1.1
        dsimp only [BForm.bSize] at hcut
        have hfin_pack : FDerives Γ (vecEqForm (u (t + 1)) E_next)
            (bprScale W ^ 19 * U + (t + 1) * (bprScale W ^ 35 * U)) := by
          refine hcut.mono ?_
          let M_b1 := barSzN W 1 M_base
          have hvt1 : (vecEqForm (u t) E_t).bSize ≤ M_b1 :=
            Nat.le_trans (bSize_vecEqForm_le (maxSz_mono (hu t) hM_base) hEt_sz)
              (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN1 W M_base))
          have hvn1 : (vecEqForm (u (t + 1)) E_next).bSize ≤ M_b1 :=
            Nat.le_trans (bSize_vecEqForm_le (maxSz_mono (hu (t + 1)) hM_base) hEn_sz)
              (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSzN1 W M_base))
          have hΓ1 : Γ.bSize ≤ M_b1 := Nat.le_trans hΓ (Nat.le_trans hM_base (barSzN_le_add W M_base 0 1))
          have hrc_b1 : ruleCost M_b1 ≤ U :=
            Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_b1).1 (le_addSz W _).1))
              (hbar_base 1 (by decide))
          have hov : (69 * Γ.bSize + 24 * (vecEqForm (u t) E_t).bSize + 70) +
              (10 * Γ.bSize + 8 * (Γ.bSize + (vecEqForm (u t) E_t).bSize + 1) +
                8 * (vecEqForm (u (t + 1)) E_next).bSize + 20) ≤ ruleCost M_b1 := by
            dsimp only [ruleCost]; omega
          have h19_33 : bprScale W ^ 19 * U + bprScale W ^ 33 * U ≤ bprScale W ^ 34 * U :=
            scale_absorb2 (W := W) (d := 33)
              (Nat.mul_le_mul_right U (bprScale_pow_le (by decide))) (Nat.le_refl _)
          have hstep_cost : bprScale W ^ 34 * U + ruleCost M_b1 ≤ bprScale W ^ 35 * U :=
            scale_absorb2 (W := W) (d := 34) (Nat.le_refl _) (Nat.le_trans hrc_b1 (u_le_scale_pow W 34 U))
          rw [Nat.add_mul (t : Nat) 1, Nat.one_mul]
          have hg : ∀ b g v1 v2 r0 s19 ts s33 s34 s35 : Nat,
              b + (10 * g + 8 * (g + v1 + 1) + 8 * v2 + 20) ≤ r0 → s19 + s33 ≤ s34 → s34 + r0 ≤ s35 →
              ((s19 + ts) + b) + s33 + 10 * g + 8 * (g + v1 + 1) + 8 * v2 + 20 ≤ s19 + (ts + s35) :=
            fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega
          exact hg (69 * Γ.bSize + 24 * (vecEqForm (u t) E_t).bSize + 70)
            Γ.bSize (vecEqForm (u t) E_t).bSize (vecEqForm (u (t + 1)) E_next).bSize
            (ruleCost M_b1) (bprScale W ^ 19 * U) (t * (bprScale W ^ 35 * U))
            (bprScale W ^ 33 * U) (bprScale W ^ 34 * U) (bprScale W ^ 35 * U)
            hov h19_33 hstep_cost
        exact ⟨hfin_pack, hstep1.2.mono (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 2 ≤ 20)))⟩
  obtain ⟨hpack, hlt⟩ := hstep hrk hsteps_sz (hsteps.mono (Nat.le_add_right S₀ _))
  let E_r := modExpConst k m g (mulVecW baseExp (msbPrefixVec k e r))
  have hPr_M : (msbPrefixVec k e r).maxSz M := maxSz_msbPrefixVec k he hM r
  have hXr_exp : (mulVecW baseExp (msbPrefixVec k e r)).maxSz M_exp :=
    maxSz_mono (maxSz_mono (maxSz_mulVecW_simple hbE hPr_M) (mulSz_le_barSzN1 W M)) (barSzN_le_add W M 1 4)
  have hEr_sz : E_r.maxSz M_base := maxSz_mono (maxSz_modExpConst hXr_exp hMexp_1) hExp_base
  have hpack_37 : FDerives Γ (vecEqForm (u r) E_r) (bprScale W ^ 37 * U) := by
    refine hpack.mono ?_
    have hrW : r ≤ bprScale W := by
      have hg : ∀ w : Nat, w ≤ (w + 16) ^ 1 := fun w => by rw [Nat.pow_one]; omega
      exact Nat.le_trans hrk (Nat.le_trans (k_le_bprW k) (Nat.le_trans (hg W) (bar_pow_le_bprScale (by decide))))
    have hr36 : r * (bprScale W ^ 35 * U) ≤ bprScale W ^ 36 * U := by
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right U (Nat.mul_le_mul_right _ hrW))
        (by rw [Nat.mul_comm (bprScale W), ← Nat.pow_succ]; exact Nat.le_refl _)
    exact scale_absorb2 (W := W) (d := 36)
      (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 19 ≤ 36))) hr36
  have hunp := fveceq_unpack_u (M := M_base) (U := bprScale W ^ 37 * U)
    (Nat.le_trans hΓ hM_base) (maxSz_mono (hu r) hM_base) hEr_sz
    (Nat.le_trans (barStep_mono (le_barSz W M_base).1)
      (Nat.le_trans
        (by have h0 := barStep_barSz_barSzN_le (n := 0) (hbar_base 1 (by decide))
            rw [barSzN_zero] at h0; exact h0)
        (u_le_scale_pow W 37 U))) hpack_37
  have hunp_38 : FVecEq Γ (u r) E_r (bprScale W ^ 38 * U) :=
    fveceq_mono hunp (scale_absorb2 (W := W) (d := 37) (Nat.le_refl _) (Nat.le_refl _))
  exact ⟨hunp_38, hlt.mono (Nat.mul_le_mul_right U (bprScale_pow_le (by decide : 20 ≤ 38)))⟩

private theorem repSqUnit_add_eq (k M S₁ : Nat) :
    repSqUnit k M S₁ = S₁ + repSqUnit k M 0 := by
  unfold repSqUnit; dsimp only; simp only [Nat.zero_add, Nat.add_assoc]

private theorem repSqUnit_zero_le (k M S₀ : Nat) :
    repSqUnit k M 0 ≤ repSqUnit k M S₀ := by
  rw [repSqUnit_add_eq k M S₀]; exact Nat.le_add_left _ _

private theorem repSq_unit_shift_le (k M S₀ d : Nat) :
    bprScale (bprW k) ^ 38 * repSqUnit k M (bprScale (bprW k) ^ d * repSqUnit k M S₀) ≤
      bprScale (bprW k) ^ (d + 39) * repSqUnit k M S₀ := by
  have hU : repSqUnit k M (bprScale (bprW k) ^ d * repSqUnit k M S₀) ≤
      bprScale (bprW k) ^ (d + 1) * repSqUnit k M S₀ := by
    rw [repSqUnit_add_eq]
    exact scale_absorb2 (W := bprW k) (d := d) (Nat.le_refl _)
      (Nat.le_trans (repSqUnit_zero_le k M S₀) (u_le_scale_pow (bprW k) d (repSqUnit k M S₀)))
  have hpow : bprScale (bprW k) ^ 38 * (bprScale (bprW k) ^ (d + 1) * repSqUnit k M S₀) =
      bprScale (bprW k) ^ (d + 39) * repSqUnit k M S₀ := by
    rw [scale_pow_mul (bprW k) 38 (d + 1) (repSqUnit k M S₀), show 38 + (d + 1) = d + 39 by omega]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hU) (Nat.le_of_eq hpow)

private theorem repSq_M_le_base {k M : Nat} (hM : 1 ≤ M) :
    M ≤ modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M) :=
  Nat.le_trans (barSzN_le_add (bprW k) M 0 5)
    (Nat.le_trans (le_modExpSz k _ (Nat.le_trans hM (barSzN_le_add (bprW k) M 0 5))) (Nat.le_add_right _ _))

private theorem repSq_rc_base (k M S₀ : Nat) :
    ruleCost (modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M)) ≤
      repSqUnit k M S₀ := by
  have h0 := repSq_hbar_base (k := k) (M := M) (S₀ := S₀) 0 (by decide)
  rw [barSzN_zero] at h0
  exact Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz _ _).1)) h0

private theorem repSq_rc_M {k M S₀ : Nat} (hM : 1 ≤ M) :
    ruleCost M ≤ repSqUnit k M S₀ :=
  Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M).1 (le_addSz _ _).1))
    (repSq_hbar0_M (S₀ := S₀) hM)

private theorem repSq_maxSz_exp {k M : Nat} (m g : Nat) (hM : 1 ≤ M) {e : BVec (bprW k)}
    (he : e.maxSz (barSzN (bprW k) 5 M)) :
    (modExpConst k m g e).maxSz
      (modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M)) :=
  maxSz_mono (maxSz_modExpConst he (Nat.le_trans hM (barSzN_le_add (bprW k) M 0 5))) (Nat.le_add_right _ _)

private theorem repSq_fveceq_trans {k M S₀ d : Nat} {Γ : BForm} {A B C : BVec (bprW k)}
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M)
    (hA : A.maxSz (modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M)))
    (hB : B.maxSz (modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M)))
    (hC : C.maxSz (modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M)))
    (h1 : FVecEq Γ A B (bprScale (bprW k) ^ d * repSqUnit k M S₀))
    (h2 : FVecEq Γ B C (bprScale (bprW k) ^ d * repSqUnit k M S₀)) :
    FVecEq Γ A C (bprScale (bprW k) ^ (d + 1) * repSqUnit k M S₀) :=
  fveceq_mono (fveceq_trans (Nat.le_trans hΓ (repSq_M_le_base hM)) hA hB hC h1 h2)
    (scale_absorb3 (W := bprW k) (d := d) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_trans (repSq_rc_base k M S₀) (u_le_scale_pow (bprW k) d (repSqUnit k M S₀))))

private theorem frege_mulVecW_cong_scale {W M d U : Nat} {Γ : BForm} {A A' B B' : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hA' : A'.maxSz M) (hB : B.maxSz M) (hB' : B'.maxSz M)
    (hM : 1 ≤ M) (hms : mulStep W M ≤ U)
    (h1 : FVecEq Γ A A' (bprScale W ^ d * U)) (h2 : FVecEq Γ B B' (bprScale W ^ d * U)) :
    FVecEq Γ (mulVecW A B) (mulVecW A' B') (bprScale W ^ (d + 1) * U) := by
  refine fveceq_mono (frege_mulVecW_cong hΓ hA hA' hB hB' hM h1 h2) ?_
  have hcb : (W + 4) * (W + 12) ^ 2 * 2 + 1 ≤ bprScale W := by
    have ha : (W + 4) * (W + 12) ^ 2 * 2 ≤ 2 * (W + 16) ^ 3 := by
      rw [Nat.mul_comm _ 2, show (3 : Nat) = 1 + 2 by decide, Nat.pow_add, Nat.pow_one]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
    have h16 : (W + 4) * (W + 12) ^ 2 * 2 + 1 ≤ (W + 16) ^ 4 := by
      rw [show (4 : Nat) = 1 + 3 by decide, Nat.pow_add, Nat.pow_one]
      have h1_le : 1 ≤ (W + 16) ^ 3 := Nat.one_le_pow 3 (W + 16) (by omega)
      calc _ ≤ 2 * (W + 16) ^ 3 + 1 := Nat.add_le_add_right ha 1
        _ ≤ 3 * (W + 16) ^ 3 := by omega
        _ ≤ (W + 16) * (W + 16) ^ 3 := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h16 (bar_pow_le_bprScale (by decide))
  have heq : (W + 4) * (W + 12) ^ 2 * (bprScale W ^ d * U + bprScale W ^ d * U) + mulStep W M ≤
      ((W + 4) * (W + 12) ^ 2 * 2 + 1) * (bprScale W ^ d * U) := by
    let c := (W + 4) * (W + 12) ^ 2
    let x := bprScale W ^ d * U
    have hmul : c * (x + x) = c * 2 * x := by rw [← Nat.two_mul x, ← Nat.mul_assoc c 2 x]
    rw [Nat.add_mul (c * 2) 1 x, Nat.one_mul]
    exact Nat.add_le_add (Nat.le_of_eq hmul) (Nat.le_trans hms (u_le_scale_pow W d U))
  calc _ ≤ ((W + 4) * (W + 12) ^ 2 * 2 + 1) * (bprScale W ^ d * U) := heq
    _ ≤ bprScale W * (bprScale W ^ d * U) := Nat.mul_le_mul_right _ hcb
    _ = bprScale W ^ (d + 1) * U := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale W), ← Nat.pow_succ]

private theorem frege_modExpConst_congr_u {k M U d m g : Nat} {Γ : BForm}
    (e₁ e₂ : BVec (bprW k)) (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he₁ : e₁.maxSz (barSzN (bprW k) 1 M))
    (he₂ : e₂.maxSz (barSzN (bprW k) 1 M)) (hM : 1 ≤ M)
    (hmeu : modExpUnit k (barSzN (bprW k) 5 M) ≤ U)
    (hrc7 : ruleCost7 (addSz (bprW k) (barSzN (bprW k) 5 M)) ≤ U)
    (heq : FVecEq Γ e₁ e₂ (bprScale (bprW k) ^ d * U)) :
    FVecEq Γ (modExpConst k m g e₁) (modExpConst k m g e₂)
      (bprScale (bprW k) ^ (d + 12) * U) := by
  have hM_exp : M ≤ barSzN (bprW k) 5 M := barSzN_le_add (bprW k) M 0 5
  have hc := frege_modExpConst_congr (M := barSzN (bprW k) 5 M) (g := g) e₁ e₂ hk hm2 hmk
    (Nat.le_trans hΓ hM_exp) (maxSz_mono he₁ (barSzN_le_add (bprW k) M 1 4))
    (maxSz_mono he₂ (barSzN_le_add (bprW k) M 1 4)) (Nat.le_trans hM hM_exp) heq
  refine fveceq_mono hc ?_
  have h1 : modExpUnit k (barSzN (bprW k) 5 M) ≤ bprScale (bprW k) ^ d * U :=
    Nat.le_trans hmeu (u_le_scale_pow (bprW k) d U)
  have h2 : ruleCost7 (addSz (bprW k) (barSzN (bprW k) 5 M)) ≤ bprScale (bprW k) ^ d * U :=
    Nat.le_trans hrc7 (u_le_scale_pow (bprW k) d U)
  have h3 : modExpUnit k (barSzN (bprW k) 5 M) +
      (bprScale (bprW k) ^ d * U + ruleCost7 (addSz (bprW k) (barSzN (bprW k) 5 M))) ≤
      3 * (bprScale (bprW k) ^ d * U) := by omega
  have hsum : modExpUnit k (barSzN (bprW k) 5 M) +
      (bprScale (bprW k) ^ d * U + ruleCost7 (addSz (bprW k) (barSzN (bprW k) 5 M))) ≤
      bprScale (bprW k) ^ (d + 1) * U := by
    calc modExpUnit k (barSzN (bprW k) 5 M) +
          (bprScale (bprW k) ^ d * U + ruleCost7 (addSz (bprW k) (barSzN (bprW k) 5 M)))
        ≤ 3 * (bprScale (bprW k) ^ d * U) := h3
      _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ d * U) :=
          Nat.mul_le_mul_right _ (c_le_bprScale (c := 3) (by decide))
      _ = bprScale (bprW k) ^ (d + 1) * U := by
          rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
  calc bprScale (bprW k) ^ 11 *
        (modExpUnit k (barSzN (bprW k) 5 M) +
          (bprScale (bprW k) ^ d * U + ruleCost7 (addSz (bprW k) (barSzN (bprW k) 5 M))))
      ≤ bprScale (bprW k) ^ 11 * (bprScale (bprW k) ^ (d + 1) * U) :=
        Nat.mul_le_mul_left (bprScale (bprW k) ^ 11) hsum
    _ = bprScale (bprW k) ^ (11 + (d + 1)) * U := scale_pow_mul (bprW k) 11 (d + 1) U
    _ = bprScale (bprW k) ^ (d + 12) * U := by rw [show 11 + (d + 1) = d + 12 by omega]

private theorem frege_modExpConst_congr_scale {k M S₀ d m g : Nat} {Γ : BForm}
    (e₁ e₂ : BVec (bprW k)) (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he₁ : e₁.maxSz (barSzN (bprW k) 1 M))
    (he₂ : e₂.maxSz (barSzN (bprW k) 1 M)) (hM : 1 ≤ M)
    (heq : FVecEq Γ e₁ e₂ (bprScale (bprW k) ^ d * repSqUnit k M S₀)) :
    FVecEq Γ (modExpConst k m g e₁) (modExpConst k m g e₂)
      (bprScale (bprW k) ^ (d + 12) * repSqUnit k M S₀) :=
  frege_modExpConst_congr_u e₁ e₂ hk hm2 hmk hΓ he₁ he₂ hM (le_repSqUnit_meuExp k M S₀)
    (Nat.le_trans (rc7_le_barStep (addSz_mono (le_barSz (bprW k) _).1))
      (repSq_hbar0_exp (S₀ := S₀) hM)) heq

private theorem frege_modPow_var_base {k M S₀ d m g : Nat} {Γ : BForm}
    {base baseExp e : BVec (bprW k)} {u q : Nat → BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hΓ : Γ.bSize ≤ M)
    (hbase : base.maxSz M) (hbE : baseExp.maxSz M) (he : e.maxSz M)
    (hu : ∀ i, (u i).maxSz M) (hq : ∀ i, (q i).maxSz M) (hM : 1 ≤ M)
    (hzb : ZeroAbove Γ baseExp k (bprScale (bprW k) ^ d * repSqUnit k M S₀))
    (hze : ZeroAbove Γ e k S₀)
    (hbase_eq : FVecEq Γ base (modExpConst k m g baseExp) (bprScale (bprW k) ^ d * repSqUnit k M S₀))
    (hu0 : FVecEq Γ (u 0) (oneVec (bprW k)) S₀)
    (hsz : (repSqSteps k m base e u q k).bSize ≤ M)
    (hsteps : FDerives Γ (repSqSteps k m base e u q k) S₀) :
    FVecEq Γ (u k) (modExpConst k m g (mulVecW baseExp e))
      (bprScale (bprW k) ^ (d + 41) * repSqUnit k M S₀) := by
  have hS0_in : S₀ ≤ bprScale (bprW k) ^ d * repSqUnit k M S₀ :=
    Nat.le_trans (le_repSqUnit_S0 k M S₀) (u_le_scale_pow (bprW k) d (repSqUnit k M S₀))
  have hrep := (frege_repSq_modExpConst hk hm2 hmk hΓ hbase hbE he hu hq hM
    hzb hbase_eq (fveceq_mono hu0 hS0_in) (Nat.le_refl k) hsz (hsteps.mono hS0_in)).1
  have hrep_u := fveceq_mono hrep (repSq_unit_shift_le k M S₀ d)
  have hmul : FVecEq Γ (mulVecW baseExp (msbPrefixVec k e k)) (mulVecW baseExp e)
      (bprScale (bprW k) ^ 2 * repSqUnit k M S₀) := by
    have hpf := fveceq_mono (frege_msbPrefixVec_full e (k_le_bprW k) hΓ he hM hze)
      (scale_absorb2 (W := bprW k) (d := 0)
        (by rw [Nat.pow_zero, Nat.one_mul]; exact le_repSqUnit_S0 k M S₀)
        (by rw [Nat.pow_zero, Nat.one_mul]; exact repSq_rc_M hM))
    have hms : mulStep (bprW k) M ≤ repSqUnit k M S₀ :=
      Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M).1) (repSq_hbar0_M (S₀ := S₀) hM)
    exact frege_mulVecW_cong_scale hΓ hbE hbE (maxSz_msbPrefixVec k he hM k) he hM hms
      (fveceq_mono (fveceq_refl Γ baseExp hΓ hbE)
        (Nat.le_trans (repSq_rc_M hM) (u_le_scale_pow (bprW k) 1 (repSqUnit k M S₀)))) hpf
  have hX1_sz : (mulVecW baseExp (msbPrefixVec k e k)).maxSz (barSzN (bprW k) 1 M) :=
    maxSz_mono (maxSz_mulVecW_simple hbE (maxSz_msbPrefixVec k he hM k)) (mulSz_le_barSzN1 (bprW k) M)
  have hX2_sz : (mulVecW baseExp e).maxSz (barSzN (bprW k) 1 M) :=
    maxSz_mono (maxSz_mulVecW_simple hbE he) (mulSz_le_barSzN1 (bprW k) M)
  have he_c := frege_modExpConst_congr_scale (g := g) _ _ hk hm2 hmk hΓ hX1_sz hX2_sz hM hmul
  have htr := repSq_fveceq_trans hΓ hM (maxSz_mono (hu k) (repSq_M_le_base hM))
    (repSq_maxSz_exp m g hM (maxSz_mono hX1_sz (barSzN_le_add (bprW k) M 1 4)))
    (repSq_maxSz_exp m g hM (maxSz_mono hX2_sz (barSzN_le_add (bprW k) M 1 4)))
    hrep_u (fveceq_mono he_c (Nat.mul_le_mul_right _ (bprScale_pow_le (by omega : 14 ≤ d + 39))))
  exact fveceq_mono htr (Nat.mul_le_mul_right _ (bprScale_pow_le (by omega : d + 39 + 1 ≤ d + 41)))

private theorem frege_modPow_base_const {k M S₀ m g : Nat} {Γ : BForm}
    {X e : BVec (bprW k)} {u q : Nat → BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m)
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (he : e.maxSz M)
    (hu : ∀ i, (u i).maxSz M) (hq : ∀ i, (q i).maxSz M) (hM : 1 ≤ M)
    (hze : ZeroAbove Γ e k S₀) (hX_eq : FVecEq Γ X (u k) S₀)
    (hu0 : FVecEq Γ (u 0) (oneVec (bprW k)) S₀)
    (hsz : (repSqSteps k m (constVec (bprW k) g) e u q k).bSize ≤ M)
    (hsteps : FDerives Γ (repSqSteps k m (constVec (bprW k) g) e u q k) S₀) :
    FVecEq Γ X (modExpConst k m g e) (bprScale (bprW k) ^ 55 * repSqUnit k M S₀) := by
  have hM_exp : M ≤ barSzN (bprW k) 5 M := barSzN_le_add (bprW k) M 0 5
  have hM_base := repSq_M_le_base (k := k) hM
  have hbase_eq : FVecEq Γ (constVec (bprW k) g) (modExpConst k m g (oneVec (bprW k)))
      (bprScale (bprW k) ^ 12 * repSqUnit k M S₀) := by
    have h1 := frege_modExpConst_oneVec (M := barSzN (bprW k) 5 M) hk hm2 hmk hgm
      (Nat.le_trans hΓ hM_exp) (Nat.le_trans hM hM_exp)
    have hsym := fveceq_symm
      (M := modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M))
      (Nat.le_trans hΓ hM_base)
      (repSq_maxSz_exp m g hM (maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hM hM_exp)))
      (maxSz_mono (maxSz_constVec (bprW k) g) (Nat.le_trans hM hM_base))
      (fveceq_mono h1 (Nat.mul_le_mul_left _ (le_repSqUnit_meuExp k M S₀)))
    exact fveceq_mono hsym (scale_absorb2 (W := bprW k) (d := 11) (Nat.le_refl _)
      (Nat.le_trans (repSq_rc_base k M S₀) (u_le_scale_pow (bprW k) 11 (repSqUnit k M S₀))))
  have hz1 : ZeroAbove Γ (oneVec (bprW k)) k (bprScale (bprW k) ^ 12 * repSqUnit k M S₀) :=
    zeroAbove_mono (zeroAbove_constVec hΓ 1 k
      (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) hk)))
      (Nat.le_refl k) (Nat.le_trans (repSq_rc_M hM) (u_le_scale_pow (bprW k) 12 (repSqUnit k M S₀)))
  have huk := frege_modPow_var_base hk hm2 hmk hΓ (maxSz_mono (maxSz_constVec (bprW k) g) hM)
    (maxSz_mono (maxSz_constVec (bprW k) 1) hM) he hu hq hM hz1 hze hbase_eq hu0 hsz hsteps
  have h1l : FVecEq Γ (mulVecW (oneVec (bprW k)) e) e (bprScale (bprW k) ^ 1 * repSqUnit k M S₀) := by
    have hrs : ringStep (bprW k) M ≤ repSqUnit k M S₀ :=
      Nat.le_trans (ringStep_le_barStep (le_barSz (bprW k) M).1) (repSq_hbar0_M (S₀ := S₀) hM)
    refine fveceq_mono (frege_mulVecW_oneL hΓ he hM) (Nat.le_trans (Nat.mul_le_mul_left 2 hrs) ?_)
    rw [Nat.pow_one]; exact Nat.mul_le_mul_right _ (c_le_bprScale (c := 2) (by decide))
  have hX1_sz : (mulVecW (oneVec (bprW k)) e).maxSz (barSzN (bprW k) 1 M) :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec (bprW k) 1) hM) he)
      (mulSz_le_barSzN1 (bprW k) M)
  have he_c := frege_modExpConst_congr_scale (g := g) _ e hk hm2 hmk hΓ hX1_sz
    (maxSz_mono he (barSzN_le_add (bprW k) M 0 1)) hM h1l
  have hE1_sz := repSq_maxSz_exp m g hM (maxSz_mono hX1_sz (barSzN_le_add (bprW k) M 1 4))
  have h1 := repSq_fveceq_trans hΓ hM (maxSz_mono hX hM_base) (maxSz_mono (hu k) hM_base) hE1_sz
    (fveceq_mono hX_eq (Nat.le_trans (le_repSqUnit_S0 k M S₀) (u_le_scale_pow (bprW k) 53 (repSqUnit k M S₀)))) huk
  exact repSq_fveceq_trans hΓ hM (maxSz_mono hX hM_base) hE1_sz
    (repSq_maxSz_exp m g hM (maxSz_mono he hM_exp)) h1
    (fveceq_mono he_c (Nat.mul_le_mul_right _ (bprScale_pow_le (by decide : 13 ≤ 54))))

/-- **Repeated-Squaring Power-of-Power Commutativity (`(g^a)^b ≡ (g^b)^a mod m`):**
Proves `FVecEq Γ (uKA k) (uKB k)` in polynomial DAG Frege size (`O(poly(k) * repSqUnit k M S₀)`). -/
theorem frege_proves_modPow_comm {k M S₀ m g : Nat} {Γ : BForm}
    {X Y a b : BVec (bprW k)} {uA qA uB qB uKA qKA uKB qKB : Nat → BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m) (hΓ : Γ.bSize ≤ M)
    (hX : X.maxSz M) (hY : Y.maxSz M) (ha : a.maxSz M) (hb : b.maxSz M)
    (huA : ∀ i, (uA i).maxSz M) (hqA : ∀ i, (qA i).maxSz M)
    (huB : ∀ i, (uB i).maxSz M) (hqB : ∀ i, (qB i).maxSz M)
    (huKA : ∀ i, (uKA i).maxSz M) (hqKA : ∀ i, (qKA i).maxSz M)
    (huKB : ∀ i, (uKB i).maxSz M) (hqKB : ∀ i, (qKB i).maxSz M) (hM : 1 ≤ M)
    (hza : ZeroAbove Γ a k S₀) (hzb : ZeroAbove Γ b k S₀)
    (hX_eq : FVecEq Γ X (uA k) S₀) (hY_eq : FVecEq Γ Y (uB k) S₀)
    (huA0 : FVecEq Γ (uA 0) (oneVec (bprW k)) S₀) (huB0 : FVecEq Γ (uB 0) (oneVec (bprW k)) S₀)
    (huKA0 : FVecEq Γ (uKA 0) (oneVec (bprW k)) S₀) (huKB0 : FVecEq Γ (uKB 0) (oneVec (bprW k)) S₀)
    (hszA1 : (repSqSteps k m (constVec (bprW k) g) a uA qA k).bSize ≤ M)
    (hszB1 : (repSqSteps k m (constVec (bprW k) g) b uB qB k).bSize ≤ M)
    (hszA2 : (repSqSteps k m Y a uKA qKA k).bSize ≤ M)
    (hszB2 : (repSqSteps k m X b uKB qKB k).bSize ≤ M)
    (hA1 : FDerives Γ (repSqSteps k m (constVec (bprW k) g) a uA qA k) S₀)
    (hB1 : FDerives Γ (repSqSteps k m (constVec (bprW k) g) b uB qB k) S₀)
    (hA2 : FDerives Γ (repSqSteps k m Y a uKA qKA k) S₀)
    (hB2 : FDerives Γ (repSqSteps k m X b uKB qKB k) S₀) :
    FVecEq Γ (uKA k) (uKB k) (bprScale (bprW k) ^ 99 * repSqUnit k M S₀) := by
  have hM_base := repSq_M_le_base (k := k) hM
  have hX_exp := frege_modPow_base_const hk hm2 hmk hgm hΓ hX ha huA hqA hM hza hX_eq huA0 hszA1 hA1
  have hY_exp := frege_modPow_base_const hk hm2 hmk hgm hΓ hY hb huB hqB hM hzb hY_eq huB0 hszB1 hB1
  have hza_55 : ZeroAbove Γ a k (bprScale (bprW k) ^ 55 * repSqUnit k M S₀) :=
    zeroAbove_mono hza (Nat.le_refl k)
      (Nat.le_trans (le_repSqUnit_S0 k M S₀) (u_le_scale_pow (bprW k) 55 (repSqUnit k M S₀)))
  have hzb_55 : ZeroAbove Γ b k (bprScale (bprW k) ^ 55 * repSqUnit k M S₀) :=
    zeroAbove_mono hzb (Nat.le_refl k)
      (Nat.le_trans (le_repSqUnit_S0 k M S₀) (u_le_scale_pow (bprW k) 55 (repSqUnit k M S₀)))
  have hKA := frege_modPow_var_base hk hm2 hmk hΓ hY hb ha huKA hqKA hM hzb_55 hza hY_exp huKA0 hszA2 hA2
  have hKB := frege_modPow_var_base hk hm2 hmk hΓ hX ha hb huKB hqKB hM hza_55 hzb hX_exp huKB0 hszB2 hB2
  have hcomm_mul : FVecEq Γ (mulVecW b a) (mulVecW a b) (bprScale (bprW k) ^ 1 * repSqUnit k M S₀) :=
    fveceq_mono (frege_mulVecW_comm hΓ hb ha hM)
      (Nat.le_trans (ringStep_le_barStep (le_barSz (bprW k) M).1)
        (Nat.le_trans (repSq_hbar0_M (S₀ := S₀) hM) (u_le_scale_pow (bprW k) 1 (repSqUnit k M S₀))))
  have hcomm := frege_modExpConst_congr_scale (g := g) (mulVecW b a) (mulVecW a b) hk hm2 hmk hΓ
    (maxSz_mono (maxSz_mulVecW_simple hb ha) (mulSz_le_barSzN1 (bprW k) M))
    (maxSz_mono (maxSz_mulVecW_simple ha hb) (mulSz_le_barSzN1 (bprW k) M)) hM hcomm_mul
  have hEab_sz := repSq_maxSz_exp m g hM
    (maxSz_mono (maxSz_mulVecW_simple ha hb)
      (Nat.le_trans (mulSz_le_barSzN1 (bprW k) M) (barSzN_le_add (bprW k) M 1 4)))
  have hEba_sz := repSq_maxSz_exp m g hM
    (maxSz_mono (maxSz_mulVecW_simple hb ha)
      (Nat.le_trans (mulSz_le_barSzN1 (bprW k) M) (barSzN_le_add (bprW k) M 1 4)))
  have hKB_sym := fveceq_symm
    (M := modExpSz k (barSzN (bprW k) 5 M) + modExpAddModSz k (barSzN (bprW k) 5 M))
    (Nat.le_trans hΓ hM_base) (maxSz_mono (huKB k) hM_base) hEab_sz hKB
  have hKA_ab := repSq_fveceq_trans hΓ hM (maxSz_mono (huKA k) hM_base) hEba_sz hEab_sz hKA
    (fveceq_mono hcomm (Nat.mul_le_mul_right _ (bprScale_pow_le (by decide : 13 ≤ 96))))
  have htr := repSq_fveceq_trans hΓ hM (maxSz_mono (huKA k) hM_base) hEab_sz
    (maxSz_mono (huKB k) hM_base) hKA_ab
    (fveceq_mono hKB_sym (scale_absorb2 (W := bprW k) (d := 96) (Nat.le_refl _)
      (Nat.le_trans (repSq_rc_base k M S₀) (u_le_scale_pow (bprW k) 96 (repSqUnit k M S₀)))))
  exact fveceq_mono htr (Nat.mul_le_mul_right _ (bprScale_pow_le (by decide : 98 ≤ 99)))

end PNP.BonetPitassiRazRepSqProof
