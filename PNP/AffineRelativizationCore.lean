/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebrizationBarrier
import PNP.MachineAlgebrizationCore

/-!
# Affine Relativization Core: Affine Oracles, Closure Laws, and Symmetric Subsumption

This module formalizes the core **Affine Relativization** framework of
**Aydinlioglu & Bach** (*CCC 2018* / `ECCC TR16-040` Rev #3, *Affine Relativization:
Unifying the Algebrization and Relativization Barriers*), resolving the asymmetric
`O` vs `Õ` oracle problem of **Aaronson & Wigderson** (*STOC 2008* / *ACM TOCT 2009*,
*Algebrization: A New Barrier in Complexity Theory*).

Prior mechanization credit: Aaronson–Wigderson asymmetric algebrization was
formalized in `open-goat/pequalnp-proofs` (`Library/L065.lean`, `Library/L076.lean`)
and in `PNP.AlgebrizationBarrier` and `PNP.MachineAlgebrizationBarrier`; to our
knowledge this module, `PNP.AffineOracleMachines`, and `PNP.AffineRelativizationBarrier`
provide the first mechanized formalization of Aydinlioglu–Bach symmetric affine
relativization.

## Main Components

1. **Affine Oracles (`IsAffineOracle`, `AffineExtension`, `affineExt`):**
   - Formalizes `IsAffineOracle A`: an algebraic oracle `A : AlgOracle` over the fixed
     per-length prime fields `ZMod (algPrime m)` that is coordinate-wise multilinear
     (`IsCoordMultilinear (algPrime m) (A m)`) and Boolean-valued on `{0, 1}^m`
     (`IsBoolValuedOnCube m (A m)`).
   - Defines `affineExt (O : BooleanOracle) : AlgOracle` and `extractBoolOracle A`,
     proving Boolean-cube agreement (`affineExt_agrees_on_boolean_cube`), uniqueness
     (`affineExt_unique`), and the exact bijection `IsAffineOracle A → A = affineExt
     (extractBoolOracle A)` (`affineOracle_eq_affineExt`).
   - Proves `boolOracleAsAlg_not_isAffineOracle`: for any Boolean oracle `O` that is
     `true` on some vector of positive length `m + 1`, its zero-padded Boolean embedding
     `boolOracleAsAlg O` fails `IsAffineOracle`, pinpointing why classical
     Baker–Gill–Solovay Boolean oracles break affine-line Sumcheck while affine
     extensions preserve it.
2. **Closure Under Affine Lines, Coordinate-Disjoint Maps, and General Affine Maps:**
   - `polyTowerLineSubst` and `affineExt_comp_affineLine_deg_le`: restricting any
     `A` (`IsAffineOracle A`) along an affine line `t ↦ u + t • v` produces a
     univariate polynomial `UPoly (algPrime m)` of degree `≤ m`.
   - `affineExt_comp_coordAffineMap`: coordinate-disjoint affine maps (injective
     variable permutations with per-coordinate affine rescaling) preserve
     coordinate-wise multilinearity, and Boolean cube bit-flips preserve
     `IsAffineOracle` slices (`affineExt_cubeFlip`).
   - `polyTowerAffineSubst` and `affineExt_comp_affineMap`: composing `A m` with any
     general affine map `AffineMap (algPrime m) k m` produces a `PolyTower` of total
     degree `≤ m`.
3. **Symmetric Single-Oracle Complexity Classes and Circuit Filter:**
   - Defines `InSymP A L`, `InSymNP A L`, `InSymCoNP A L`, `InSymPSPACE A L`,
     `InSymPPoly A L`, and `InSymIP A L` where **one and the same oracle `A`** is
     queried on both sides.
   - Constructs `filterBoolQueryCircuit` (`AlgOracleCircuit`), proving Boolean-oracle
     simulation (`inAlgPPoly_bool_subseteq_inSymPPoly`) and circuit-level subsumption
     (`affine_relativization_subsumes_bgs_and_aw_circuits`); the machine-level compiler
     `filterBoolQueryMachine` and full subsumption theorem live in
     `PNP.AffineOracleMachines`.

**Scope boundary.** All complexity classes and oracle constructions here are
relativized or algebraically relativized over explicit oracle models; unrelativized
`P vs NP` remains open and is not claimed.
-/

namespace PNP.AffineRelativizationCore

open PNP.AlgebrizationBarrier
open PNP.MachineAlgebrizationCore

/-! ## Section 1: Affine Oracles, Uniqueness, and Non-Affineness of `boolOracleAsAlg` -/

/-- A field map `f : (Fin m → ZMod (algPrime m)) → ZMod (algPrime m)` is Boolean-valued on
the hypercube `{0, 1}^m` if it takes only values `0` or `1` on every Boolean vector. -/
def IsBoolValuedOnCube (m : Nat) (f : (Fin m → ZMod (algPrime m)) → ZMod (algPrime m)) : Prop :=
  ∀ b : Fin m → Bool, f (boolVec (algPrime m) b) = 0 ∨ f (boolVec (algPrime m) b) = 1

/-- An algebraic oracle `A : AlgOracle` is an **affine oracle** (`IsAffineOracle A`) if at
every dimension `m`, `A m` is coordinate-wise multilinear (individual degree `≤ 1` in each
variable) and Boolean-valued on the Boolean hypercube `{0, 1}^m`. -/
def IsAffineOracle (A : AlgOracle) : Prop :=
  ∀ m : Nat, IsCoordMultilinear (algPrime m) (A m) ∧ IsBoolValuedOnCube m (A m)

/-- Predicate stating that `A : AlgOracle` is a valid affine oracle extension of the
Boolean oracle `O : BooleanOracle`. -/
def AffineExtension (O : BooleanOracle) (A : AlgOracle) : Prop :=
  IsAffineOracle A ∧ ∀ (m : Nat) (b : Fin m → Bool),
    A m (boolVec (algPrime m) b) = boolToZMod (algPrime m) (O m b)

/-- Canonical single-oracle affine extension `affineExt O : AlgOracle` of any Boolean oracle
`O : BooleanOracle`, defined as its fixed-prime multilinear extension `mleExtFixed O`. -/
def affineExt (O : BooleanOracle) : AlgOracle :=
  mleExtFixed O

/-- Extract the underlying `BooleanOracle` from any algebraic oracle `A : AlgOracle` by
evaluating `A` on the embedded Boolean hypercube `{0, 1}^m`. -/
def extractBoolOracle (A : AlgOracle) : BooleanOracle :=
  fun m b => decide (A m (boolVec (algPrime m) b) = 1)

/-- `affineExt O` agrees identically with `O` on the Boolean hypercube `{0, 1}^m`. -/
theorem affineExt_agrees_on_boolean_cube (O : BooleanOracle) (m : Nat) (b : Fin m → Bool) :
    affineExt O m (boolVec (algPrime m) b) = boolToZMod (algPrime m) (O m b) :=
  mleExtFixed_agrees_bool O m b

/-- Extracting the Boolean restriction of `affineExt O` recovers `O` identically. -/
theorem extractBoolOracle_affineExt (O : BooleanOracle) :
    extractBoolOracle (affineExt O) = O := by
  funext m b
  have h10 : (1 : ZMod (algPrime m)) ≠ 0 := zmod_one_ne_zero (algPrime_two_le m)
  simp only [extractBoolOracle, affineExt_agrees_on_boolean_cube]
  cases h : O m b <;> simp [boolToZMod, h10.symm]

/-- On `{0, 1}^m`, `boolToZMod (algPrime m) b` is always `0` or `1`. -/
theorem boolToZMod_zero_or_one (m : Nat) (b : Bool) :
    boolToZMod (algPrime m) b = 0 ∨ boolToZMod (algPrime m) b = 1 := by
  cases b <;> simp [boolToZMod]

/-- Every canonical affine extension `affineExt O` satisfies `IsAffineOracle`. -/
theorem affineExt_isAffineOracle (O : BooleanOracle) : IsAffineOracle (affineExt O) := by
  intro m
  refine ⟨(mleExtFixed_multilinear O m).1, fun b => ?_⟩
  rw [affineExt_agrees_on_boolean_cube]
  exact boolToZMod_zero_or_one m (O m b)

/-- `affineExt O` satisfies `AffineExtension O (affineExt O)`. -/
theorem affineExt_spec (O : BooleanOracle) : AffineExtension O (affineExt O) :=
  ⟨affineExt_isAffineOracle O, affineExt_agrees_on_boolean_cube O⟩

/-- Uniqueness of coordinate-wise multilinear affine extensions: any coordinate-wise
multilinear function over `ZMod (algPrime m)` agreeing with `O m` on `{0, 1}^m` equals
`affineExt O m` pointwise everywhere. -/
theorem affineExt_unique (O : BooleanOracle) (m : Nat)
    (f : (Fin m → ZMod (algPrime m)) → ZMod (algPrime m))
    (hf : IsCoordMultilinear (algPrime m) f)
    (hbool : ∀ b : Fin m → Bool, f (boolVec (algPrime m) b) = boolToZMod (algPrime m) (O m b)) :
    ∀ x : Fin m → ZMod (algPrime m), f x = affineExt O m x :=
  mleExtFixed_unique O m f hf hbool

/-- Any two `AffineExtension`s of the same Boolean oracle `O` are identical. -/
theorem affineExtension_unique {O : BooleanOracle} {A : AlgOracle}
    (hA : AffineExtension O A) : A = affineExt O := by
  funext m x
  exact affineExt_unique O m (A m) (hA.1 m).1 (hA.2 m) x

/-- Every `IsAffineOracle A` is identically the affine extension of `extractBoolOracle A`. -/
theorem affineOracle_eq_affineExt {A : AlgOracle} (hA : IsAffineOracle A) :
    A = affineExt (extractBoolOracle A) := by
  refine affineExtension_unique ⟨hA, fun m b => ?_⟩
  rcases (hA m).2 b with h0 | h1
  · have h10 : (1 : ZMod (algPrime m)) ≠ 0 := zmod_one_ne_zero (algPrime_two_le m)
    simp [extractBoolOracle, h0, boolToZMod, h10.symm]
  · simp [extractBoolOracle, h1, boolToZMod]

/-- Extracting `extractBoolOracle A` agrees with `A` on every Boolean vector when `IsAffineOracle A`. -/
theorem extractBoolOracle_agrees {A : AlgOracle} (hA : IsAffineOracle A) (m : Nat)
    (b : Fin m → Bool) :
    boolToZMod (algPrime m) (extractBoolOracle A m b) = A m (boolVec (algPrime m) b) := by
  conv_rhs => rw [affineOracle_eq_affineExt hA]
  exact (affineExt_agrees_on_boolean_cube (extractBoolOracle A) m b).symm

/-- Two affine oracles agreeing on all Boolean vectors `{0, 1}^m` agree everywhere. -/
theorem affineOracle_unique_from_cube {A B : AlgOracle} (hA : IsAffineOracle A)
    (hB : IsAffineOracle B)
    (hbool : ∀ m (b : Fin m → Bool), A m (boolVec (algPrime m) b) = B m (boolVec (algPrime m) b)) :
    A = B := by
  have hex : extractBoolOracle A = extractBoolOracle B := by
    funext m b
    simp [extractBoolOracle, hbool m b]
  rw [affineOracle_eq_affineExt hA, affineOracle_eq_affineExt hB, hex]

/-- Non-affineness of classical Boolean-padded oracles: whenever `O (m + 1) b = true` for some
dimension `m + 1 ≥ 1` and Boolean vector `b`, `boolOracleAsAlg O` fails `IsAffineOracle` (because
the zero-padded Boolean table violates coordinate-wise multilinearity at coordinate `2` over
`ZMod (algPrime (m + 1))`, where `5 ≤ algPrime (m + 1)`). -/
theorem boolOracleAsAlg_not_isAffineOracle (O : BooleanOracle)
    (hnt : ∃ (m : Nat) (b : Fin (m + 1) → Bool), O (m + 1) b = true) :
    ¬ IsAffineOracle (boolOracleAsAlg O) := by
  intro hAff
  obtain ⟨m, b, hb⟩ := hnt
  let d := m + 1
  have h5 : 5 ≤ algPrime d := algPrime_ge_five d
  have h10 : (1 : ZMod (algPrime d)) ≠ 0 := zmod_one_ne_zero (algPrime_two_le d)
  have h20 : (2 : ZMod (algPrime d)) ≠ 0 := by
    intro h
    let _ : NeZero (algPrime d) := ⟨Nat.ne_of_gt (algPrime_pos d)⟩
    have hv := congrArg ZMod.val h
    rw [show (2 : ZMod (algPrime d)) = ((2 : Nat) : ZMod (algPrime d)) from by simp,
      ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    exact absurd hv (by decide)
  have h21 : (2 : ZMod (algPrime d)) ≠ 1 := by
    intro h
    have hsub : (2 : ZMod (algPrime d)) - 1 = 0 := sub_eq_zero.mpr h
    have h1 : (2 : ZMod (algPrime d)) - 1 = 1 := by ring
    rw [h1] at hsub
    exact h10 hsub
  let pt0 : Fin d → ZMod (algPrime d) := updateFin (boolVec (algPrime d) b) 0 0
  let pt1 : Fin d → ZMod (algPrime d) := updateFin (boolVec (algPrime d) b) 0 1
  let pt2 : Fin d → ZMod (algPrime d) := updateFin (boolVec (algPrime d) b) 0 2
  have hpt0_bool : pt0 = boolVec (algPrime d) (updateFin b 0 false) := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [pt0, updateFin, boolVec, boolToZMod]
    · simp [pt0, updateFin, hi, boolVec]
  have hpt1_bool : pt1 = boolVec (algPrime d) (updateFin b 0 true) := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [pt1, updateFin, boolVec, boolToZMod]
    · simp [pt1, updateFin, hi, boolVec]
  have hpt2_nonbool : boolOracleAsAlg O d pt2 = 0 := by
    unfold boolOracleAsAlg
    have hnot : ((List.finRange d).all fun i => decide (pt2 i = 0 ∨ pt2 i = 1)) = false := by
      rw [List.all_eq_false]
      refine ⟨0, List.mem_finRange 0, ?_⟩
      simp [pt2, updateFin, h20, h21]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨c₀, c₁, hc⟩ := (hAff d).1 (boolVec (algPrime d) b) 0
  have heq0 : boolOracleAsAlg O d pt0 = c₀ := by
    have h := hc 0; simp only [mul_zero, add_zero] at h; exact h
  have heq1 : boolOracleAsAlg O d pt1 = c₀ + c₁ := by
    have h := hc 1; simp only [mul_one] at h; exact h
  have heq2 : boolOracleAsAlg O d pt2 = c₀ + c₁ * 2 := hc 2
  rw [hpt2_nonbool] at heq2
  rw [hpt0_bool, boolOracleAsAlg_agrees_bool] at heq0
  rw [hpt1_bool, boolOracleAsAlg_agrees_bool] at heq1
  cases hb0 : b 0 with
  | false =>
      have hub : updateFin b 0 false = b := by
        funext i; by_cases hi : i = 0 <;> simp [updateFin, hi, hb0]
      rw [hub, hb] at heq0
      simp only [boolToZMod, ↓reduceIte] at heq0
      cases hb1 : O d (updateFin b 0 true) with
      | false =>
          rw [hb1] at heq1
          simp only [boolToZMod, Bool.false_eq_true, ↓reduceIte] at heq1
          have hbad : (1 : ZMod (algPrime d)) = 0 := by
            calc (1 : ZMod (algPrime d)) = c₀ := heq0
              _ = 2 * (c₀ + c₁) - (c₀ + c₁ * 2) := by ring
              _ = 2 * 0 - 0 := by rw [← heq1, ← heq2]
              _ = 0 := by ring
          exact h10 hbad
      | true =>
          rw [hb1] at heq1
          simp only [boolToZMod, ↓reduceIte] at heq1
          have hc1 : c₁ = 0 := by
            calc c₁ = (c₀ + c₁) - c₀ := by ring
              _ = 1 - 1 := by rw [← heq1, ← heq0]
              _ = 0 := sub_self 1
          have hbad : (1 : ZMod (algPrime d)) = 0 := by
            calc (1 : ZMod (algPrime d)) = c₀ + 0 * 2 := by rw [← heq0]; ring
              _ = c₀ + c₁ * 2 := by rw [hc1]
              _ = 0 := heq2.symm
          exact h10 hbad
  | true =>
      have hub : updateFin b 0 true = b := by
        funext i; by_cases hi : i = 0 <;> simp [updateFin, hi, hb0]
      rw [hub, hb] at heq1
      simp only [boolToZMod, ↓reduceIte] at heq1
      cases hb0' : O d (updateFin b 0 false) with
      | false =>
          rw [hb0'] at heq0
          simp only [boolToZMod, Bool.false_eq_true, ↓reduceIte] at heq0
          have hc0 : c₀ = 0 := heq0.symm
          have hc1 : c₁ = 1 := by
            calc c₁ = (c₀ + c₁) - c₀ := by ring
              _ = 1 - 0 := by rw [← heq1, ← heq0]
              _ = 1 := sub_zero 1
          have h2eq : (0 : ZMod (algPrime d)) = 2 := by
            calc (0 : ZMod (algPrime d)) = c₀ + c₁ * 2 := heq2
              _ = 0 + 1 * 2 := by rw [hc0, hc1]
              _ = 2 := by ring
          exact h20 h2eq.symm
      | true =>
          rw [hb0'] at heq0
          simp only [boolToZMod, ↓reduceIte] at heq0
          have hc1 : c₁ = 0 := by
            calc c₁ = (c₀ + c₁) - c₀ := by ring
              _ = 1 - 1 := by rw [← heq1, ← heq0]
              _ = 0 := sub_self 1
          have hbad : (1 : ZMod (algPrime d)) = 0 := by
            calc (1 : ZMod (algPrime d)) = c₀ + 0 * 2 := by rw [← heq0]; ring
              _ = c₀ + c₁ * 2 := by rw [hc1]
              _ = 0 := heq2.symm
          exact h10 hbad

/-! ## Section 2: Closure Under Affine Lines, Coordinate-Disjoint Maps, and General Affine Maps -/

/-- Scalar multiplication of a univariate polynomial `P : UPoly p` by `c : ZMod p`. -/
def uPolyScale (p : Nat) (c : ZMod p) (P : UPoly p) : UPoly p :=
  P.map (c * ·)

/-- Evaluation of `uPolyScale p c P` is `c * evalUPoly p P x`. -/
theorem evalUPoly_scale (p : Nat) (c : ZMod p) :
    ∀ (P : UPoly p) (x : ZMod p), evalUPoly p (uPolyScale p c P) x = c * evalUPoly p P x
  | [], _ => by simp [uPolyScale, evalUPoly]
  | a :: P, x => by
      simp only [uPolyScale, List.map_cons, evalUPoly]
      have ih := evalUPoly_scale p c P x
      simp only [uPolyScale] at ih
      rw [ih]; ring

/-- Length of `uPolyScale p c P` equals `P.length`. -/
@[simp] theorem uPolyScale_length (p : Nat) (c : ZMod p) (P : UPoly p) :
    (uPolyScale p c P).length = P.length :=
  List.length_map _

/-- Multiply `Q : UPoly p` by the linear polynomial `a + b * X` (returning `[]` when `Q = []`). -/
def uPolyMulLinear (p : Nat) (a b : ZMod p) : UPoly p → UPoly p
  | [] => []
  | c :: cs => uPolyAdd p (uPolyScale p a (c :: cs)) (0 :: uPolyScale p b (c :: cs))

/-- Evaluation of `uPolyMulLinear p a b Q` at `t` equals `(a + t * b) * evalUPoly p Q t`. -/
theorem evalUPoly_mulLinear (p : Nat) (a b : ZMod p) :
    ∀ (Q : UPoly p) (t : ZMod p),
      evalUPoly p (uPolyMulLinear p a b Q) t = (a + t * b) * evalUPoly p Q t
  | [], _ => by simp [uPolyMulLinear, evalUPoly]
  | c :: cs, t => by
      simp only [uPolyMulLinear, evalUPoly_add, evalUPoly_scale, evalUPoly, zero_add]
      ring

private theorem uPolyTrim_length_le_add (p : Nat) (P Q : UPoly p) :
    (uPolyTrim p (uPolyAdd p P Q)).length ≤
      max (uPolyTrim p P).length (uPolyTrim p Q).length := by
  induction P generalizing Q with
  | nil => simp [uPolyAdd]
  | cons a P ih =>
      cases Q with
      | nil => simp [uPolyAdd]
      | cons b Q =>
          have ih' := ih Q
          simp only [uPolyAdd, uPolyTrim]
          by_cases hsum : (uPolyTrim p (uPolyAdd p P Q)).isEmpty && decide (a + b = 0)
          · simp [hsum]
          · simp only [hsum, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            by_cases ha : (uPolyTrim p P).isEmpty && decide (a = 0) <;>
              by_cases hb : (uPolyTrim p Q).isEmpty && decide (b = 0)
            · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at ha hb
              have hne : (uPolyTrim p (uPolyAdd p P Q)).isEmpty = false := by
                cases h : (uPolyTrim p (uPolyAdd p P Q)).isEmpty
                · rfl
                · exfalso; apply hsum
                  simp only [Bool.and_eq_true, decide_eq_true_eq, h, true_and]
                  rw [ha.2, hb.2, add_zero]
              have hlen0 : (uPolyTrim p (uPolyAdd p P Q)).length = 0 := by
                rw [ha.1, hb.1] at ih'
                simpa using ih'
              have hne' := List.isEmpty_eq_false_iff.mp hne
              cases hq : uPolyTrim p (uPolyAdd p P Q)
              · exact absurd hq hne'
              · rw [hq] at hlen0; simp at hlen0
            · simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, List.length_cons]
              simp only [Bool.and_eq_true, List.isEmpty_iff] at ha
              rw [ha.1] at ih'
              simp only [List.length_nil, Nat.zero_max] at ih' ⊢
              omega
            · simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, List.length_cons]
              simp only [Bool.and_eq_true, List.isEmpty_iff] at hb
              rw [hb.1] at ih'
              simp only [List.length_nil, Nat.max_zero] at ih' ⊢
              omega
            · simp only [ha, hb, ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega

private theorem uPolyTrim_scale_length_le (p : Nat) (c : ZMod p) :
    ∀ P : UPoly p, (uPolyTrim p (uPolyScale p c P)).length ≤ (uPolyTrim p P).length
  | [] => Nat.le_refl 0
  | a :: P => by
      have ih := uPolyTrim_scale_length_le p c P
      simp only [uPolyScale, List.map_cons, uPolyTrim]
      by_cases h1 : (uPolyTrim p (List.map (fun x => c * x) P)).isEmpty && decide (c * a = 0)
      · simp only [h1, ↓reduceIte, List.length_nil]; exact Nat.zero_le _
      · simp only [h1, ↓reduceIte, Bool.false_eq_true, List.length_cons]
        by_cases h2 : (uPolyTrim p P).isEmpty && decide (a = 0)
        · simp only [h2, ↓reduceIte]
          simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h2
          rw [h2.1] at ih
          have h0 : (uPolyTrim p (List.map (fun x => c * x) P)).isEmpty = true := by
            have hnil : uPolyTrim p (uPolyScale p c P) = [] :=
              List.eq_nil_of_length_eq_zero (by simpa using ih)
            change (uPolyTrim p (uPolyScale p c P)).isEmpty = true
            rw [hnil]; rfl
          exfalso; apply h1
          simp only [Bool.and_eq_true, decide_eq_true_eq, h0, true_and, h2.2, mul_zero]
        · simp only [h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          simp only [uPolyScale] at ih
          omega

private theorem uPolyTrim_cons_zero_length (p : Nat) (P : UPoly p) :
    (uPolyTrim p (0 :: P)).length = if uPolyTrim p P = [] then 0 else (uPolyTrim p P).length + 1 := by
  simp only [uPolyTrim, decide_true, Bool.and_true]
  cases h : uPolyTrim p P <;> simp

private theorem uPolyTrim_mulLinear_length_le (p : Nat) (a b : ZMod p) (Q : UPoly p) :
    (uPolyTrim p (uPolyMulLinear p a b Q)).length ≤
      if (uPolyTrim p Q).isEmpty then 0 else (uPolyTrim p Q).length + 1 := by
  cases Q with
  | nil => simp [uPolyMulLinear, uPolyTrim]
  | cons c cs =>
      simp only [uPolyMulLinear]
      have hadd := uPolyTrim_length_le_add p (uPolyScale p a (c :: cs)) (0 :: uPolyScale p b (c :: cs))
      have hs1 := uPolyTrim_scale_length_le p a (c :: cs)
      have hs2 := uPolyTrim_scale_length_le p b (c :: cs)
      have hcz := uPolyTrim_cons_zero_length p (uPolyScale p b (c :: cs))
      by_cases hq : (uPolyTrim p (c :: cs)).isEmpty
      · simp only [hq, ↓reduceIte]
        have hq0 : (uPolyTrim p (c :: cs)).length = 0 := by
          rw [List.isEmpty_iff.mp hq]; rfl
        have hlen1 : (uPolyTrim p (uPolyScale p a (c :: cs))).length = 0 := by omega
        have hlen2 : (uPolyTrim p (uPolyScale p b (c :: cs))).length = 0 := by omega
        have hnil2 : uPolyTrim p (uPolyScale p b (c :: cs)) = [] := List.eq_nil_of_length_eq_zero hlen2
        rw [hnil2] at hcz; simp only [↓reduceIte] at hcz
        omega
      · simp only [hq, ↓reduceIte, Bool.false_eq_true]
        split at hcz <;> omega

/-- Affine line parameterized by origin `u` and direction `v`: `t ↦ u + t • v`. -/
def affineLine {p n : Nat} (u v : Fin n → ZMod p) (t : ZMod p) : Fin n → ZMod p :=
  fun i => u i + t * v i

private def lineSubstList {p n : Nat}
    (sub : PolyTower p n → (Fin n → ZMod p) → (Fin n → ZMod p) → UPoly p)
    (u0 v0 : ZMod p) (ut vt : Fin n → ZMod p) : List (PolyTower p n) → UPoly p
  | [] => []
  | P₀ :: Ps =>
      uPolyAdd p (sub P₀ ut vt) (uPolyMulLinear p u0 v0 (lineSubstList sub u0 v0 ut vt Ps))

/-- Substitute the affine line `u + t • v` into a multivariate `PolyTower p n`, producing
a univariate polynomial `UPoly p` of degree at most `P.totalDeg`. -/
def polyTowerLineSubst {p : Nat} :
    {n : Nat} → PolyTower p n → (Fin n → ZMod p) → (Fin n → ZMod p) → UPoly p
  | 0, c, _, _ => [c]
  | n + 1, Ps, u, v =>
      lineSubstList (@polyTowerLineSubst p n) (u 0) (v 0) (Fin.tail u) (Fin.tail v) Ps

/-- Exact evaluation law: `evalUPoly p (polyTowerLineSubst P u v) t = P.eval (affineLine u v t)`. -/
theorem polyTowerLineSubst_eval {p : Nat} :
    ∀ {n : Nat} (P : PolyTower p n) (u v : Fin n → ZMod p) (t : ZMod p),
      evalUPoly p (polyTowerLineSubst P u v) t = P.eval (affineLine u v t)
  | 0, c, _, _, _ => by simp [polyTowerLineSubst, evalUPoly, PolyTower.eval]
  | n + 1, Ps, u, v, t => by
      have htail : Fin.tail (affineLine u v t) = affineLine (Fin.tail u) (Fin.tail v) t := rfl
      have h0 : (affineLine u v t) 0 = u 0 + t * v 0 := rfl
      change evalUPoly p
        (lineSubstList polyTowerLineSubst (u 0) (v 0) (Fin.tail u) (Fin.tail v) Ps) t =
        PolyTower.evalList PolyTower.eval Ps (affineLine u v t)
      induction (Ps : List (PolyTower p n)) with
      | nil => simp [lineSubstList, evalUPoly]
      | cons P₀ Ps ih =>
          simp only [lineSubstList, evalUPoly_add, evalUPoly_mulLinear,
            polyTowerLineSubst_eval P₀ (Fin.tail u) (Fin.tail v) t, ih,
            PolyTower.evalList_cons, htail, h0]

private theorem polyTower_listTotalDeg_pos_of_ne_zero {p n : Nat} :
    ∀ (j : Nat) (Ps : List (PolyTower p n)),
      Ps.all PolyTower.isZero = false →
      j ≤ PolyTower.listTotalDeg PolyTower.totalDeg j Ps
  | _, [], h => by simp at h
  | j, P₀ :: Ps, h => by
      simp only [PolyTower.listTotalDeg]
      by_cases hP0 : P₀.isZero = true
      · simp only [hP0, ↓reduceIte]
        have hPs : Ps.all PolyTower.isZero = false := by
          cases hps : Ps.all PolyTower.isZero
          · rfl
          · exfalso; simp [hP0, hps] at h
        exact le_trans (by omega) (polyTower_listTotalDeg_pos_of_ne_zero (j + 1) Ps hPs)
      · have hP0f : P₀.isZero = false := by cases he : P₀.isZero <;> simp_all
        simp only [hP0f, Bool.false_eq_true, ↓reduceIte]
        exact le_trans (by omega) (Nat.le_max_left _ _)

private theorem polyTowerLineSubst_deg_le_aux {p : Nat} :
    ∀ {n : Nat} (P : PolyTower p n) (u v : Fin n → ZMod p),
      (uPolyTrim p (polyTowerLineSubst P u v)).length ≤
        if P.isZero then 0 else P.totalDeg + 1
  | 0, c, _, _ => by
      by_cases hc : (c : ZMod p) = 0
      · simp [PolyTower.isZero, hc, polyTowerLineSubst, uPolyTrim]
      · simp [PolyTower.isZero, hc, polyTowerLineSubst, uPolyTrim, PolyTower.totalDeg]
  | n + 1, Ps, u, v => by
      change (uPolyTrim p
        (lineSubstList polyTowerLineSubst (u 0) (v 0) (Fin.tail u) (Fin.tail v) Ps)).length ≤
        if (Ps : List (PolyTower p n)).all PolyTower.isZero then 0
        else PolyTower.listTotalDeg PolyTower.totalDeg 0 Ps + 1
      have hlist : ∀ (j : Nat) (Qs : List (PolyTower p n)),
          (uPolyTrim p
            (lineSubstList polyTowerLineSubst (u 0) (v 0) (Fin.tail u) (Fin.tail v) Qs)).length ≤
          if Qs.all PolyTower.isZero then 0
          else PolyTower.listTotalDeg PolyTower.totalDeg j Qs - j + 1 := by
        intro j Qs
        induction Qs generalizing j with
        | nil => simp [lineSubstList, uPolyTrim]
        | cons P₀ Qs ih =>
            have ih' := ih (j + 1)
            have h0 := polyTowerLineSubst_deg_le_aux P₀ (Fin.tail u) (Fin.tail v)
            set tailPoly := lineSubstList polyTowerLineSubst (u 0) (v 0) (Fin.tail u) (Fin.tail v) Qs
            have hadd := uPolyTrim_length_le_add p
              (polyTowerLineSubst P₀ (Fin.tail u) (Fin.tail v))
              (uPolyMulLinear p (u 0) (v 0) tailPoly)
            have hml := uPolyTrim_mulLinear_length_le p (u 0) (v 0) tailPoly
            change (uPolyTrim p (uPolyAdd p
              (polyTowerLineSubst P₀ (Fin.tail u) (Fin.tail v))
              (uPolyMulLinear p (u 0) (v 0) tailPoly))).length ≤ _
            simp only [List.all_cons, PolyTower.listTotalDeg]
            by_cases hP0 : P₀.isZero <;> by_cases hQs : Qs.all PolyTower.isZero
            · simp only [hP0, hQs, Bool.and_self, ↓reduceIte] at h0 ih' ⊢
              have hemp : (uPolyTrim p tailPoly).isEmpty = true := by
                cases h : uPolyTrim p tailPoly <;> [rfl; (rw [h] at ih'; simp at ih')]
              simp only [hemp, ↓reduceIte] at hml
              omega
            · simp only [hP0, hQs, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h0 ih' ⊢
              have hQsf : Qs.all PolyTower.isZero = false := by
                cases h : Qs.all PolyTower.isZero <;> simp_all
              have hge := polyTower_listTotalDeg_pos_of_ne_zero (j + 1) Qs hQsf
              by_cases hemp : (uPolyTrim p tailPoly).isEmpty
              · simp only [hemp, ↓reduceIte] at hml; omega
              · simp only [hemp, ↓reduceIte, Bool.false_eq_true] at hml; omega
            · simp only [hP0, hQs, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at h0 ih' ⊢
              have hemp : (uPolyTrim p tailPoly).isEmpty = true := by
                cases h : uPolyTrim p tailPoly <;> [rfl; (rw [h] at ih'; simp at ih')]
              simp only [hemp, ↓reduceIte] at hml
              omega
            · simp only [hP0, hQs, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at h0 ih' ⊢
              have hQsf : Qs.all PolyTower.isZero = false := by
                cases h : Qs.all PolyTower.isZero <;> simp_all
              have hge := polyTower_listTotalDeg_pos_of_ne_zero (j + 1) Qs hQsf
              by_cases hemp : (uPolyTrim p tailPoly).isEmpty
              · simp only [hemp, ↓reduceIte] at hml; omega
              · simp only [hemp, ↓reduceIte, Bool.false_eq_true] at hml; omega
      simpa using hlist 0 Ps

/-- Degree bound for univariate line substitution: `uPolyHasDegLe p P.totalDeg (polyTowerLineSubst P u v) = true`. -/
theorem polyTowerLineSubst_hasDegLe {p n : Nat} (P : PolyTower p n) (u v : Fin n → ZMod p) :
    uPolyHasDegLe p P.totalDeg (polyTowerLineSubst P u v) = true := by
  unfold uPolyHasDegLe
  have h := polyTowerLineSubst_deg_le_aux P u v
  cases hiz : P.isZero <;> simp only [hiz, ↓reduceIte, Bool.false_eq_true] at h <;>
    exact decide_eq_true (by omega)

/-- **Affine-Line Closure (`affineExt_comp_affineLine_deg_le`):**
For every affine oracle `A` (`IsAffineOracle A`), dimension `m`, and affine line
`t ↦ u + t • v` in `(ZMod (algPrime m))^m`, restricting `A m` along the line yields an
explicit univariate polynomial `g : UPoly (algPrime m)` of degree at most `m`. -/
theorem affineExt_comp_affineLine_deg_le {A : AlgOracle} (hA : IsAffineOracle A) (m : Nat)
    (u v : Fin m → ZMod (algPrime m)) :
    ∃ g : UPoly (algPrime m),
      uPolyHasDegLe (algPrime m) m g = true ∧
      ∀ t : ZMod (algPrime m), evalUPoly (algPrime m) g t = A m (affineLine u v t) := by
  let O := extractBoolOracle A
  let P := mlePoly (algPrime m) (O m)
  refine ⟨polyTowerLineSubst P u v, ?_, fun t => ?_⟩
  · have hdeg : P.totalDeg ≤ m := mleExtFixed_totalDeg_le O m
    have h1 := polyTowerLineSubst_hasDegLe P u v
    simp only [uPolyHasDegLe, decide_eq_true_eq] at h1 ⊢
    omega
  · rw [polyTowerLineSubst_eval, mlePoly_eval]
    have hAO : A = affineExt O := affineOracle_eq_affineExt hA
    conv_rhs => rw [hAO]
    rfl

/-- A coordinate-disjoint affine map `(Fin k → ZMod p) → (Fin n → ZMod p)`: each output
coordinate `i` is `shift i + scale i * y (idx i)`, where `idx : Fin n → Fin k` is injective. -/
structure CoordDisjointAffineMap (p k n : Nat) where
  -- Variable selection map from output coordinates to input coordinates.
  idx : Fin n → Fin k
  -- Distinct output coordinates depend on distinct input coordinates.
  inj : Function.Injective idx
  -- Per-coordinate scaling factors.
  scale : Fin n → ZMod p
  -- Per-coordinate additive shifts.
  shift : Fin n → ZMod p

/-- Apply a `CoordDisjointAffineMap` to a field vector `y : Fin k → ZMod p`. -/
def CoordDisjointAffineMap.apply {p k n : Nat} (M : CoordDisjointAffineMap p k n)
    (y : Fin k → ZMod p) : Fin n → ZMod p :=
  fun i => M.shift i + M.scale i * y (M.idx i)

/-- **Coordinate-Disjoint Affine Closure (`affineExt_comp_coordAffineMap`):**
Composing any affine oracle `A` (`IsAffineOracle A`) at slice `m` with a
`CoordDisjointAffineMap (algPrime m) k m` preserves coordinate-wise multilinearity
(`IsCoordMultilinear (algPrime m)`). -/
theorem affineExt_comp_coordAffineMap {A : AlgOracle} (hA : IsAffineOracle A) {k m : Nat}
    (M : CoordDisjointAffineMap (algPrime m) k m) :
    IsCoordMultilinear (algPrime m) (fun y => A m (M.apply y)) := by
  classical
  intro y j
  by_cases himg : ∃ i : Fin m, M.idx i = j
  · obtain ⟨i₀, hi₀⟩ := himg
    obtain ⟨c₀, c₁, hc⟩ := (hA m).1 (M.apply y) i₀
    refine ⟨c₀ + c₁ * M.shift i₀, c₁ * M.scale i₀, fun t => ?_⟩
    have hpt : M.apply (updateFin y j t) =
        updateFin (M.apply y) i₀ (M.shift i₀ + M.scale i₀ * t) := by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [CoordDisjointAffineMap.apply, updateFin, hi₀]
      · have hne : M.idx i ≠ j := fun h => hi (M.inj (h.trans hi₀.symm))
        simp [CoordDisjointAffineMap.apply, updateFin, hi, hne]
    change A m (M.apply (updateFin y j t)) = _
    rw [hpt, hc (M.shift i₀ + M.scale i₀ * t)]
    ring
  · refine ⟨A m (M.apply y), 0, fun t => ?_⟩
    have hpt : M.apply (updateFin y j t) = M.apply y := by
      funext i
      have hne : M.idx i ≠ j := fun h => himg ⟨i, h⟩
      simp [CoordDisjointAffineMap.apply, updateFin, hne]
    change A m (M.apply (updateFin y j t)) = _
    rw [hpt, zero_mul, add_zero]

/-- Boolean hypercube XOR translation `b ↦ fun i => xor (b i) (c i)`. -/
def cubeFlip {m : Nat} (c b : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (b i) (c i)

/-- **Hypercube Bit-Flip Affine Closure (`affineExt_cubeFlip`):**
Flipping coordinates `c : Fin m → Bool` via `xᵢ ↦ if c i then 1 - xᵢ else xᵢ` maps
every affine oracle `A` (`IsAffineOracle A`) at slice `m` to the unique affine extension
of `fun b => extractBoolOracle A m (cubeFlip c b)`. -/
theorem affineExt_cubeFlip {A : AlgOracle} (hA : IsAffineOracle A) (m : Nat)
    (c : Fin m → Bool) :
    let flipMap : (Fin m → ZMod (algPrime m)) → (Fin m → ZMod (algPrime m)) :=
      fun x i => if c i then 1 - x i else x i
    IsCoordMultilinear (algPrime m) (fun x => A m (flipMap x)) ∧
    IsBoolValuedOnCube m (fun x => A m (flipMap x)) ∧
    ∀ x : Fin m → ZMod (algPrime m),
      A m (flipMap x) = mleExt (algPrime m) (fun b => extractBoolOracle A m (cubeFlip c b)) x := by
  intro flipMap
  let M : CoordDisjointAffineMap (algPrime m) m m :=
    { idx := id
      inj := Function.injective_id
      scale := fun i => if c i then -1 else 1
      shift := fun i => if c i then 1 else 0 }
  have hM : M.apply = flipMap := by
    funext x i
    cases hci : c i <;> simp [M, CoordDisjointAffineMap.apply, flipMap, hci, sub_eq_add_neg]
  have hcm : IsCoordMultilinear (algPrime m) (fun x => A m (flipMap x)) := by
    rw [← hM]
    exact affineExt_comp_coordAffineMap hA M
  have hflip_bool (b : Fin m → Bool) :
      flipMap (boolVec (algPrime m) b) = boolVec (algPrime m) (cubeFlip c b) := by
    funext i
    cases hci : c i <;> cases hbi : b i <;> simp [flipMap, boolVec, boolToZMod, cubeFlip, hci, hbi]
  have hbv : IsBoolValuedOnCube m (fun x => A m (flipMap x)) := by
    intro b
    change A m (flipMap (boolVec (algPrime m) b)) = 0 ∨ A m (flipMap (boolVec (algPrime m) b)) = 1
    rw [hflip_bool b]
    exact (hA m).2 (cubeFlip c b)
  refine ⟨hcm, hbv, fun x => ?_⟩
  refine mleExt_unique (algPrime_two_le m) (fun b => extractBoolOracle A m (cubeFlip c b))
    (fun x => A m (flipMap x)) hcm (fun b => ?_) x
  rw [hflip_bool b]
  exact (extractBoolOracle_agrees hA m (cubeFlip c b)).symm

/-- General affine map `(Fin k → ZMod p) → (Fin n → ZMod p)` given by
`y ↦ shift + matrix * y`. -/
structure AffineMap (p k n : Nat) where
  -- Additive shift vector.
  shift : Fin n → ZMod p
  -- Linear transformation matrix.
  matrix : Fin n → Fin k → ZMod p

/-- Evaluate a general `AffineMap p k n` on `y : Fin k → ZMod p`. -/
def AffineMap.apply {p k n : Nat} (L : AffineMap p k n) (y : Fin k → ZMod p) : Fin n → ZMod p :=
  fun i => L.shift i + ((List.finRange k).map fun j => L.matrix i j * y j).sum

/-- Drop coordinate `0` of an `AffineMap p k (n + 1)` to obtain `AffineMap p k n`. -/
def AffineMap.tail {p k n : Nat} (L : AffineMap p k (n + 1)) : AffineMap p k n where
  shift := Fin.tail L.shift
  matrix := Fin.tail L.matrix

/-- Tail projection commutes with `AffineMap.apply`. -/
theorem AffineMap.apply_tail {p k n : Nat} (L : AffineMap p k (n + 1)) (y : Fin k → ZMod p) :
    Fin.tail (L.apply y) = L.tail.apply y := rfl

/-- Construct the `PolyTower p k` representing coordinate `i` of `AffineMap p k n`,
having total degree at most `1`. -/
def affineCoordPoly {p k n : Nat} (L : AffineMap p k n) (i : Fin n) : PolyTower p k :=
  (List.finRange k).foldr
    (fun j acc => PolyTower.add (PolyTower.scale (L.matrix i j) (PolyTower.var p j)) acc)
    (PolyTower.const p k (L.shift i))

/-- Evaluating `affineCoordPoly L i` at `y` equals `L.apply y i`. -/
theorem affineCoordPoly_eval {p k n : Nat} (L : AffineMap p k n) (i : Fin n)
    (y : Fin k → ZMod p) :
    (affineCoordPoly L i).eval y = L.apply y i := by
  unfold affineCoordPoly AffineMap.apply
  have hfold : ∀ (js : List (Fin k)),
      (js.foldr (fun j acc => PolyTower.add (PolyTower.scale (L.matrix i j) (PolyTower.var p j)) acc)
        (PolyTower.const p k (L.shift i))).eval y =
      L.shift i + (js.map fun j => L.matrix i j * y j).sum := by
    intro js
    induction js with
    | nil => simp [PolyTower.eval_const]
    | cons j js ih =>
        simp only [List.foldr_cons, PolyTower.eval_add, PolyTower.eval_scale, PolyTower.eval_var,
          ih, List.map_cons, List.sum_cons]
        ring
  exact hfold (List.finRange k)

private theorem polyTower_totalDeg_eq_zero_of_isZero {p : Nat} :
    ∀ {n : Nat} {P : PolyTower p n}, P.isZero = true → P.totalDeg = 0
  | 0, _, _ => rfl
  | n + 1, Ps, hP => by
      have h_list : ∀ (j : Nat) (As : List (PolyTower p n)),
          As.all PolyTower.isZero = true →
          PolyTower.listTotalDeg PolyTower.totalDeg j As = 0 := by
        intro j As
        induction As generalizing j with
        | nil => intro _; rfl
        | cons A As ih =>
            intro hAs
            simp only [List.all_cons, Bool.and_eq_true] at hAs
            simp only [PolyTower.listTotalDeg, hAs.1, ↓reduceIte]
            exact ih (j + 1) hAs.2
      exact h_list 0 Ps hP

private theorem polyTower_isZero_add {p : Nat} :
    ∀ {n : Nat} {A B : PolyTower p n},
      A.isZero = true → B.isZero = true → (PolyTower.add A B).isZero = true
  | 0, A, B, hA, hB => by
      simp only [PolyTower.isZero, decide_eq_true_eq] at hA hB ⊢
      change (A : ZMod p) + (B : ZMod p) = 0; rw [hA, hB, add_zero]
  | n + 1, As, Bs, hA, hB => by
      have hl : ∀ (Xs Ys : List (PolyTower p n)),
          Xs.all PolyTower.isZero = true → Ys.all PolyTower.isZero = true →
          (PolyTower.addList PolyTower.add Xs Ys).all PolyTower.isZero = true := by
        intro Xs; induction Xs with
        | nil => intro Ys _ hY; simpa [PolyTower.addList] using hY
        | cons X Xs ihX =>
            intro Ys hX hY; cases Ys with
            | nil => simpa [PolyTower.addList] using hX
            | cons Y Ys =>
                simp only [List.all_cons, Bool.and_eq_true] at hX hY
                simp only [PolyTower.addList, List.all_cons, Bool.and_eq_true]
                exact ⟨polyTower_isZero_add hX.1 hY.1, ihX Ys hX.2 hY.2⟩
      exact hl As Bs hA hB

private theorem polyTower_totalDeg_add_le {p : Nat} :
    ∀ {n : Nat} (P Q : PolyTower p n), (PolyTower.add P Q).totalDeg ≤ max P.totalDeg Q.totalDeg
  | 0, _, _ => Nat.le_refl 0
  | n + 1, Ps, Qs => by
      have h_list : ∀ (j : Nat) (As Bs : List (PolyTower p n)),
          PolyTower.listTotalDeg PolyTower.totalDeg j (PolyTower.addList PolyTower.add As Bs) ≤
            max (PolyTower.listTotalDeg PolyTower.totalDeg j As)
              (PolyTower.listTotalDeg PolyTower.totalDeg j Bs) := by
        intro j As; induction As generalizing j with
        | nil => intro Bs; simp only [PolyTower.addList]; exact Nat.le_max_right _ _
        | cons A₀ As ih =>
            intro Bs; cases Bs with
            | nil => simp only [PolyTower.addList]; exact Nat.le_max_left _ _
            | cons B₀ Bs =>
                simp only [PolyTower.addList, PolyTower.listTotalDeg]
                have htl := ih (j + 1) Bs
                have hadd := polyTower_totalDeg_add_le A₀ B₀
                cases hz : (PolyTower.add A₀ B₀).isZero
                · cases hzA : A₀.isZero <;> cases hzB : B₀.isZero <;>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                  · omega
                  · have := polyTower_totalDeg_eq_zero_of_isZero hzB; omega
                  · have := polyTower_totalDeg_eq_zero_of_isZero hzA; omega
                  · exact absurd (polyTower_isZero_add hzA hzB) (by rw [hz]; decide)
                · simp only [↓reduceIte]; split <;> split <;> omega
      exact h_list 0 Ps Qs

private theorem polyTower_totalDeg_scale_le {p : Nat} (c : ZMod p) :
    ∀ {n : Nat} (P : PolyTower p n), (PolyTower.scale c P).totalDeg ≤ P.totalDeg
  | 0, _ => Nat.le_refl 0
  | n + 1, Ps => by
      have hsz : ∀ {m : Nat} (A : PolyTower p m),
          A.isZero = true → (PolyTower.scale c A).isZero = true := by
        intro m
        induction m with
        | zero =>
            intro A hA
            simp only [PolyTower.isZero, decide_eq_true_eq] at hA ⊢
            change c * (A : ZMod p) = 0; rw [hA, mul_zero]
        | succ m' ihM =>
            intro A hA
            change ((A : List (PolyTower p m')).map (PolyTower.scale c)).all PolyTower.isZero = true
            rw [List.all_map]
            exact List.all_eq_true.mpr fun Q hQ => ihM Q (List.all_eq_true.mp hA Q hQ)
      have h_list : ∀ (j : Nat) (As : List (PolyTower p n)),
          PolyTower.listTotalDeg PolyTower.totalDeg j (As.map (PolyTower.scale c)) ≤
            PolyTower.listTotalDeg PolyTower.totalDeg j As := by
        intro j As; induction As generalizing j with
        | nil => exact Nat.le_refl 0
        | cons A As ih =>
            simp only [List.map_cons, PolyTower.listTotalDeg]
            have hsc := polyTower_totalDeg_scale_le c A
            have htl := ih (j + 1)
            cases hzS : (PolyTower.scale c A).isZero <;> cases hzA : A.isZero
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · exact absurd (hsz A hzA) (by rw [hzS]; decide)
            · simp only [↓reduceIte, Bool.false_eq_true]; omega
            · simp only [↓reduceIte]; exact htl
      exact h_list 0 Ps

private theorem polyTower_totalDeg_const_zero {p : Nat} :
    ∀ (n : Nat) (c : ZMod p), (PolyTower.const p n c).totalDeg = 0
  | 0, _ => rfl
  | n + 1, c => by
      change PolyTower.listTotalDeg PolyTower.totalDeg 0
        (if c = 0 then [] else [PolyTower.const p n c]) = 0
      by_cases hc : c = 0
      · simp [hc, PolyTower.listTotalDeg]
      · simp [hc, PolyTower.listTotalDeg, polyTower_totalDeg_const_zero n c]

private theorem polyTower_totalDeg_var_le {p : Nat} :
    ∀ {n : Nat} (i : Fin n), (PolyTower.var p i).totalDeg ≤ 1
  | 0, i => Fin.elim0 i
  | n + 1, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · change PolyTower.listTotalDeg PolyTower.totalDeg 0
          [PolyTower.const p n 0, PolyTower.const p n 1] ≤ 1
        simp only [PolyTower.listTotalDeg]
        have hc0 := polyTower_totalDeg_const_zero n (0 : ZMod p)
        have hc1 := polyTower_totalDeg_const_zero n (1 : ZMod p)
        split <;> split <;> omega
      · have ih := @polyTower_totalDeg_var_le p n j
        change PolyTower.listTotalDeg PolyTower.totalDeg 0 [PolyTower.var p j] ≤ 1
        simp only [PolyTower.listTotalDeg]
        split <;> omega

private theorem polyTower_isZero_const_zero {p : Nat} (n : Nat) :
    (PolyTower.const p n 0).isZero = true := by
  cases n <;> simp [PolyTower.const, PolyTower.isZero]

private theorem polyTower_isZero_mul_right {p : Nat} :
    ∀ {n : Nat} (A B : PolyTower p n), B.isZero = true → (PolyTower.mul A B).isZero = true
  | 0, A, B, hB => by
      simp only [PolyTower.isZero, decide_eq_true_eq] at hB ⊢
      change (A : ZMod p) * (B : ZMod p) = 0; rw [hB, mul_zero]
  | n + 1, As, Bs, hB => by
      have hml : ∀ (Xs Ys : List (PolyTower p n)),
          Ys.all PolyTower.isZero = true →
          (PolyTower.mulList PolyTower.mul PolyTower.add Xs Ys).all PolyTower.isZero = true := by
        intro Xs Ys hYs
        induction Xs with
        | nil => rfl
        | cons X Xs ihX =>
            simp only [PolyTower.mulList]
            change (PolyTower.add (PolyTower.poly (Ys.map (PolyTower.mul X)))
              (PolyTower.poly (PolyTower.const p n 0 ::
                PolyTower.mulList PolyTower.mul PolyTower.add Xs Ys))).isZero = true
            refine polyTower_isZero_add ?_ ?_
            · change (Ys.map (PolyTower.mul X)).all PolyTower.isZero = true
              rw [List.all_map]
              exact List.all_eq_true.mpr fun Y hY =>
                polyTower_isZero_mul_right X Y (List.all_eq_true.mp hYs Y hY)
            · change ((PolyTower.const p n 0).isZero &&
                (PolyTower.mulList PolyTower.mul PolyTower.add Xs Ys).all PolyTower.isZero) = true
              simp only [Bool.and_eq_true]
              exact ⟨polyTower_isZero_const_zero n, ihX⟩
      exact hml As Bs hB

private theorem polyTower_isZero_mul_left {p : Nat} :
    ∀ {n : Nat} (A B : PolyTower p n), A.isZero = true → (PolyTower.mul A B).isZero = true
  | 0, A, B, hA => by
      simp only [PolyTower.isZero, decide_eq_true_eq] at hA ⊢
      change (A : ZMod p) * (B : ZMod p) = 0; rw [hA, zero_mul]
  | n + 1, As, Bs, hA => by
      have hml : ∀ (Xs Ys : List (PolyTower p n)),
          Xs.all PolyTower.isZero = true →
          (PolyTower.mulList PolyTower.mul PolyTower.add Xs Ys).all PolyTower.isZero = true := by
        intro Xs Ys hXs
        induction Xs with
        | nil => rfl
        | cons X Xs ihX =>
            simp only [List.all_cons, Bool.and_eq_true] at hXs
            simp only [PolyTower.mulList]
            change (PolyTower.add (PolyTower.poly (Ys.map (PolyTower.mul X)))
              (PolyTower.poly (PolyTower.const p n 0 ::
                PolyTower.mulList PolyTower.mul PolyTower.add Xs Ys))).isZero = true
            refine polyTower_isZero_add ?_ ?_
            · change (Ys.map (PolyTower.mul X)).all PolyTower.isZero = true
              rw [List.all_map]
              exact List.all_eq_true.mpr fun Y _ => polyTower_isZero_mul_left X Y hXs.1
            · change ((PolyTower.const p n 0).isZero &&
                (PolyTower.mulList PolyTower.mul PolyTower.add Xs Ys).all PolyTower.isZero) = true
              simp only [Bool.and_eq_true]
              exact ⟨polyTower_isZero_const_zero n, ihX hXs.2⟩
      exact hml As Bs hA

private theorem polyTower_listTotalDeg_succ_eq {p n : Nat} :
    ∀ (j : Nat) (Ps : List (PolyTower p n)),
      Ps.all PolyTower.isZero = false →
      PolyTower.listTotalDeg PolyTower.totalDeg (j + 1) Ps =
        1 + PolyTower.listTotalDeg PolyTower.totalDeg j Ps
  | _, [], h => by simp at h
  | j, P₀ :: Ps, h => by
      simp only [PolyTower.listTotalDeg]
      by_cases hP0 : P₀.isZero = true
      · simp only [hP0, ↓reduceIte]
        have hPs : Ps.all PolyTower.isZero = false := by
          cases hps : Ps.all PolyTower.isZero
          · rfl
          · exfalso; simp [hP0, hps] at h
        exact polyTower_listTotalDeg_succ_eq (j + 1) Ps hPs
      · have hP0f : P₀.isZero = false := by cases he : P₀.isZero <;> simp_all
        simp only [hP0f, Bool.false_eq_true, ↓reduceIte]
        by_cases hPs : Ps.all PolyTower.isZero = true
        · have hz1 : PolyTower.listTotalDeg PolyTower.totalDeg (j + 2) Ps = 0 := by
            clear h hP0 hP0f
            induction Ps generalizing j with
            | nil => rfl
            | cons R Rs ih =>
                simp only [List.all_cons, Bool.and_eq_true] at hPs
                simp only [PolyTower.listTotalDeg, hPs.1, ↓reduceIte]
                exact ih (j + 1) hPs.2
          have hz0 : PolyTower.listTotalDeg PolyTower.totalDeg (j + 1) Ps = 0 := by
            clear h hP0 hP0f hz1
            induction Ps generalizing j with
            | nil => rfl
            | cons R Rs ih =>
                simp only [List.all_cons, Bool.and_eq_true] at hPs
                simp only [PolyTower.listTotalDeg, hPs.1, ↓reduceIte]
                exact ih (j + 1) hPs.2
          rw [hz1, hz0]; omega
        · have hPsf : Ps.all PolyTower.isZero = false := by cases he : Ps.all PolyTower.isZero <;> simp_all
          rw [polyTower_listTotalDeg_succ_eq (j + 1) Ps hPsf]
          omega

private theorem listTotalDeg_map_mul_right_zero {p n : Nat} (A : PolyTower p n) :
    ∀ (j : Nat) (Bs : List (PolyTower p n)),
      Bs.all PolyTower.isZero = true →
      PolyTower.listTotalDeg PolyTower.totalDeg j (Bs.map (PolyTower.mul A)) = 0
  | _, [], _ => rfl
  | j, B' :: Bs', hBs => by
      simp only [List.all_cons, Bool.and_eq_true] at hBs
      simp only [List.map_cons, PolyTower.listTotalDeg,
        polyTower_isZero_mul_right A B' hBs.1, ↓reduceIte]
      exact listTotalDeg_map_mul_right_zero A (j + 1) Bs' hBs.2

private theorem polyTower_totalDeg_mul_le {p : Nat} :
    ∀ {n : Nat} (P Q : PolyTower p n), (PolyTower.mul P Q).totalDeg ≤ P.totalDeg + Q.totalDeg
  | 0, _, _ => Nat.le_refl 0
  | n + 1, Ps, Qs => by
      have h_map : ∀ (A : PolyTower p n) (j : Nat) (Bs : List (PolyTower p n)),
          PolyTower.listTotalDeg PolyTower.totalDeg j (Bs.map (PolyTower.mul A)) ≤
            if A.isZero ∨ Bs.all PolyTower.isZero then 0
            else A.totalDeg + PolyTower.listTotalDeg PolyTower.totalDeg j Bs := by
        intro A j Bs
        induction Bs generalizing j with
        | nil => simp [PolyTower.listTotalDeg]
        | cons B Bs ih =>
            have ih' := ih (j + 1)
            have hmul := polyTower_totalDeg_mul_le A B
            simp only [List.map_cons, List.all_cons, PolyTower.listTotalDeg]
            by_cases hA : A.isZero
            · have hzAB := polyTower_isZero_mul_left A B hA
              simp only [hA, true_or, ↓reduceIte, hzAB] at ih' ⊢
              exact ih'
            · simp only [hA, false_or, Bool.false_eq_true] at ih' ⊢
              by_cases hAB : (PolyTower.mul A B).isZero
              · simp only [hAB, ↓reduceIte]
                by_cases hB : B.isZero <;> by_cases hBs : Bs.all PolyTower.isZero
                · simp only [hB, hBs, Bool.and_self, ↓reduceIte]
                  exact Nat.le_trans (le_of_eq (listTotalDeg_map_mul_right_zero A (j + 1) Bs hBs))
                    (Nat.zero_le _)
                · simp [hB, hBs] at ih' ⊢; exact ih'
                · simp only [hB, hBs, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
                  exact Nat.le_trans (le_of_eq (listTotalDeg_map_mul_right_zero A (j + 1) Bs hBs))
                    (Nat.zero_le _)
                · simp only [hB, hBs, Bool.and_self, ↓reduceIte, Bool.false_eq_true] at ih' ⊢
                  exact le_trans ih' (Nat.add_le_add_left (Nat.le_max_right _ _) _)
              · have hB : B.isZero = false := by
                  cases h : B.isZero
                  · rfl
                  · exact absurd (polyTower_isZero_mul_right A B h) hAB
                simp only [hAB, hB, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at ih' ⊢
                by_cases hBs : Bs.all PolyTower.isZero
                · rw [listTotalDeg_map_mul_right_zero A (j + 1) Bs hBs]; omega
                · simp only [hBs, ↓reduceIte, Bool.false_eq_true] at ih'
                  omega
      have h_addList : ∀ (j : Nat) (As Bs : List (PolyTower p n)),
          PolyTower.listTotalDeg PolyTower.totalDeg j (PolyTower.addList PolyTower.add As Bs) ≤
            max (PolyTower.listTotalDeg PolyTower.totalDeg j As)
              (PolyTower.listTotalDeg PolyTower.totalDeg j Bs) := by
        intro j As; induction As generalizing j with
        | nil => intro Bs; simp only [PolyTower.addList]; exact Nat.le_max_right _ _
        | cons A₀ As ih =>
            intro Bs; cases Bs with
            | nil => simp only [PolyTower.addList]; exact Nat.le_max_left _ _
            | cons B₀ Bs =>
                simp only [PolyTower.addList, PolyTower.listTotalDeg]
                have htl := ih (j + 1) Bs
                have hadd := polyTower_totalDeg_add_le A₀ B₀
                cases hz : (PolyTower.add A₀ B₀).isZero
                · cases hzA : A₀.isZero <;> cases hzB : B₀.isZero <;>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                  · omega
                  · have := polyTower_totalDeg_eq_zero_of_isZero hzB; omega
                  · have := polyTower_totalDeg_eq_zero_of_isZero hzA; omega
                  · exact absurd (polyTower_isZero_add hzA hzB) (by rw [hz]; decide)
                · simp only [↓reduceIte]; split <;> split <;> omega
      have h_list : ∀ (j : Nat) (As Bs : List (PolyTower p n)),
          PolyTower.listTotalDeg PolyTower.totalDeg j
            (PolyTower.mulList PolyTower.mul PolyTower.add As Bs) ≤
            if As.all PolyTower.isZero ∨ Bs.all PolyTower.isZero then 0
            else PolyTower.listTotalDeg PolyTower.totalDeg j As +
              PolyTower.listTotalDeg PolyTower.totalDeg 0 Bs := by
        intro j As Bs
        have hshift : ∀ (k : Nat) (Rs : List (PolyTower p n)),
            Rs.all PolyTower.isZero = false →
            PolyTower.listTotalDeg PolyTower.totalDeg k Rs =
              k + PolyTower.listTotalDeg PolyTower.totalDeg 0 Rs := by
          intro k Rs hRs
          induction k with
          | zero => simp
          | succ k ihk => rw [polyTower_listTotalDeg_succ_eq k Rs hRs, ihk]; omega
        induction As generalizing j with
        | nil => simp [PolyTower.mulList, PolyTower.listTotalDeg]
        | cons A As ih =>
            have ih' := ih (j + 1)
            have hm := h_map A j Bs
            simp only [PolyTower.mulList, List.all_cons, PolyTower.listTotalDeg]
            have hstep := h_addList j (Bs.map (PolyTower.mul A))
              (PolyTower.const p n 0 :: PolyTower.mulList PolyTower.mul PolyTower.add As Bs)
            have hcons : PolyTower.listTotalDeg PolyTower.totalDeg j
                (PolyTower.const p n 0 :: PolyTower.mulList PolyTower.mul PolyTower.add As Bs) =
                PolyTower.listTotalDeg PolyTower.totalDeg (j + 1)
                  (PolyTower.mulList PolyTower.mul PolyTower.add As Bs) := by
              simp [PolyTower.listTotalDeg, polyTower_isZero_const_zero n]
            rw [hcons] at hstep
            by_cases hBs : Bs.all PolyTower.isZero
            · simp only [hBs, or_true, ↓reduceIte] at hm ih' ⊢; omega
            · simp only [hBs, or_false, Bool.false_eq_true] at hm ih' ⊢
              have hBsf : Bs.all PolyTower.isZero = false := by
                cases h : Bs.all PolyTower.isZero <;> simp_all
              by_cases hA : A.isZero <;> by_cases hAs : As.all PolyTower.isZero
              · simp [hA, hAs] at hm ih' ⊢; omega
              · simp only [hA, hAs, Bool.true_and, ↓reduceIte, Bool.false_eq_true] at hm ih' ⊢
                omega
              · simp only [hA, hAs, Bool.and_true, ↓reduceIte, Bool.false_eq_true] at hm ih' ⊢
                rw [hshift j Bs hBsf] at hm
                omega
              · simp only [hA, hAs, Bool.and_self, ↓reduceIte, Bool.false_eq_true] at hm ih' ⊢
                rw [hshift j Bs hBsf] at hm
                omega
      have hl := h_list 0 Ps Qs
      change PolyTower.listTotalDeg PolyTower.totalDeg 0
        (PolyTower.mulList PolyTower.mul PolyTower.add Ps Qs) ≤ _
      split at hl <;> [exact le_trans hl (Nat.zero_le _); exact hl]

/-- Total degree of `affineCoordPoly L i` is at most `1`. -/
theorem affineCoordPoly_totalDeg_le {p k n : Nat} (L : AffineMap p k n) (i : Fin n) :
    (affineCoordPoly L i).totalDeg ≤ 1 := by
  unfold affineCoordPoly
  have hfold : ∀ (js : List (Fin k)),
      (js.foldr (fun j acc => PolyTower.add (PolyTower.scale (L.matrix i j) (PolyTower.var p j)) acc)
        (PolyTower.const p k (L.shift i))).totalDeg ≤ 1 := by
    intro js
    induction js with
    | nil =>
        change (PolyTower.const p k (L.shift i)).totalDeg ≤ 1
        rw [polyTower_totalDeg_const_zero]
        exact Nat.zero_le 1
    | cons j js ih =>
        have ha := polyTower_totalDeg_add_le
          (PolyTower.scale (L.matrix i j) (PolyTower.var p j))
          (js.foldr (fun j acc => PolyTower.add (PolyTower.scale (L.matrix i j) (PolyTower.var p j)) acc)
            (PolyTower.const p k (L.shift i)))
        have hs := polyTower_totalDeg_scale_le (L.matrix i j) (PolyTower.var p j)
        have hv := polyTower_totalDeg_var_le (p := p) j
        change (PolyTower.add (PolyTower.scale (L.matrix i j) (PolyTower.var p j))
          (js.foldr _ (PolyTower.const p k (L.shift i)))).totalDeg ≤ 1
        omega
  exact hfold (List.finRange k)

private def affineSubstList {p k n : Nat}
    (sub : PolyTower p n → AffineMap p k n → PolyTower p k)
    (x0 : PolyTower p k) (Ltail : AffineMap p k n) :
    List (PolyTower p n) → PolyTower p k
  | [] => PolyTower.const p k 0
  | P₀ :: Ps => PolyTower.add (sub P₀ Ltail) (PolyTower.mul x0 (affineSubstList sub x0 Ltail Ps))

/-- Compose a `PolyTower p n` with a general `AffineMap p k n`, producing a `PolyTower p k`
of total degree at most `P.totalDeg`. -/
def polyTowerAffineSubst {p : Nat} :
    {n k : Nat} → PolyTower p n → AffineMap p k n → PolyTower p k
  | 0, k, c, _ => PolyTower.const p k c
  | n + 1, k, Ps, L =>
      affineSubstList (fun P₀ L' => @polyTowerAffineSubst p n k P₀ L') (affineCoordPoly L 0) L.tail Ps

/-- Exact evaluation law for `polyTowerAffineSubst`:
`(polyTowerAffineSubst P L).eval y = P.eval (L.apply y)`. -/
theorem polyTowerAffineSubst_eval {p : Nat} :
    ∀ {n k : Nat} (P : PolyTower p n) (L : AffineMap p k n) (y : Fin k → ZMod p),
      (polyTowerAffineSubst P L).eval y = P.eval (L.apply y)
  | 0, k, c, L, y => by simp [polyTowerAffineSubst, PolyTower.eval_const, PolyTower.eval]
  | n + 1, k, Ps, L, y => by
      change (affineSubstList polyTowerAffineSubst (affineCoordPoly L 0) L.tail Ps).eval y =
        PolyTower.evalList PolyTower.eval Ps (L.apply y)
      induction (Ps : List (PolyTower p n)) with
      | nil => simp [affineSubstList, PolyTower.eval_const]
      | cons P₀ Ps ih =>
          simp only [affineSubstList, PolyTower.eval_add, PolyTower.eval_mul,
            affineCoordPoly_eval, polyTowerAffineSubst_eval P₀ L.tail y, ih,
            PolyTower.evalList_cons, AffineMap.apply_tail]

private theorem polyTower_isZero_affineSubst {p k : Nat} :
    ∀ {n : Nat} {P : PolyTower p n} (L : AffineMap p k n),
      P.isZero = true → (polyTowerAffineSubst P L).isZero = true
  | 0, c, _, hc => by
      simp only [PolyTower.isZero, decide_eq_true_eq] at hc
      change (PolyTower.const p k c).isZero = true
      rw [hc]
      exact polyTower_isZero_const_zero k
  | n + 1, Ps, L, hP => by
      change (Ps : List (PolyTower p n)).all PolyTower.isZero = true at hP
      change (affineSubstList polyTowerAffineSubst (affineCoordPoly L 0) L.tail Ps).isZero = true
      induction (Ps : List (PolyTower p n)) with
      | nil => exact polyTower_isZero_const_zero k
      | cons P₀ Ps ih =>
          simp only [List.all_cons, Bool.and_eq_true] at hP
          simp only [affineSubstList]
          exact polyTower_isZero_add (polyTower_isZero_affineSubst L.tail hP.1)
            (polyTower_isZero_mul_right _ _ (ih hP.2))

private theorem affineSubstList_isZero {p k n : Nat} (x0 : PolyTower p k)
    (Ltail : AffineMap p k n) :
    ∀ (Qs : List (PolyTower p n)), Qs.all PolyTower.isZero = true →
      (affineSubstList polyTowerAffineSubst x0 Ltail Qs).isZero = true
  | [], _ => polyTower_isZero_const_zero k
  | R :: Rs, hQs => by
      simp only [List.all_cons, Bool.and_eq_true] at hQs
      simp only [affineSubstList]
      exact polyTower_isZero_add (polyTower_isZero_affineSubst Ltail hQs.1)
        (polyTower_isZero_mul_right _ _ (affineSubstList_isZero x0 Ltail Rs hQs.2))

private theorem polyTowerAffineSubst_totalDeg_le_aux {p : Nat} :
    ∀ {n k : Nat} (P : PolyTower p n) (L : AffineMap p k n),
      (polyTowerAffineSubst P L).totalDeg ≤ P.totalDeg
  | 0, k, c, _ => by
      simp only [polyTowerAffineSubst, polyTower_totalDeg_const_zero]; exact Nat.le_refl 0
  | n + 1, k, Ps, L => by
      let x0 := affineCoordPoly L 0
      have hx0 : x0.totalDeg ≤ 1 := affineCoordPoly_totalDeg_le L 0
      change (affineSubstList polyTowerAffineSubst x0 L.tail Ps).totalDeg ≤
        PolyTower.listTotalDeg PolyTower.totalDeg 0 Ps
      have hlist : ∀ (j : Nat) (Qs : List (PolyTower p n)),
          (affineSubstList polyTowerAffineSubst x0 L.tail Qs).totalDeg ≤
            if Qs.all PolyTower.isZero then 0
            else PolyTower.listTotalDeg PolyTower.totalDeg j Qs - j := by
        intro j Qs
        induction Qs generalizing j with
        | nil => simp [affineSubstList, polyTower_totalDeg_const_zero]
        | cons P₀ Qs ih =>
            have ih' := ih (j + 1)
            have h0 := polyTowerAffineSubst_totalDeg_le_aux P₀ L.tail
            have hadd := polyTower_totalDeg_add_le
              (polyTowerAffineSubst P₀ L.tail)
              (PolyTower.mul x0 (affineSubstList polyTowerAffineSubst x0 L.tail Qs))
            have hmul := polyTower_totalDeg_mul_le x0
              (affineSubstList polyTowerAffineSubst x0 L.tail Qs)
            change (PolyTower.add (polyTowerAffineSubst P₀ L.tail)
              (PolyTower.mul x0 (affineSubstList polyTowerAffineSubst x0 L.tail Qs))).totalDeg ≤ _
            simp only [List.all_cons, PolyTower.listTotalDeg]
            by_cases hP0 : P₀.isZero <;> by_cases hQs : Qs.all PolyTower.isZero
            · simp only [hP0, hQs, Bool.and_self, ↓reduceIte]
              have hz0 := polyTower_isZero_affineSubst L.tail hP0
              have hzQ := affineSubstList_isZero x0 L.tail Qs hQs
              have hztot := polyTower_isZero_add hz0 (polyTower_isZero_mul_right x0 _ hzQ)
              exact le_of_eq (polyTower_totalDeg_eq_zero_of_isZero hztot)
            · simp only [hP0, hQs, Bool.true_and, ↓reduceIte, Bool.false_eq_true] at ih' ⊢
              have hz0 := polyTower_totalDeg_eq_zero_of_isZero (polyTower_isZero_affineSubst L.tail hP0)
              have hQsf : Qs.all PolyTower.isZero = false := by
                cases h : Qs.all PolyTower.isZero <;> simp_all
              have hpos := polyTower_listTotalDeg_pos_of_ne_zero (j + 1) Qs hQsf
              omega
            · simp only [hP0, hQs, Bool.and_true, ↓reduceIte, Bool.false_eq_true] at ih' ⊢
              have hzQ := affineSubstList_isZero x0 L.tail Qs hQs
              have hzm := polyTower_totalDeg_eq_zero_of_isZero (polyTower_isZero_mul_right x0 _ hzQ)
              omega
            · simp only [hP0, hQs, Bool.and_self, ↓reduceIte, Bool.false_eq_true] at ih' ⊢
              have hQsf : Qs.all PolyTower.isZero = false := by
                cases h : Qs.all PolyTower.isZero <;> simp_all
              have hpos := polyTower_listTotalDeg_pos_of_ne_zero (j + 1) Qs hQsf
              omega
      have hl := hlist 0 Ps
      split at hl <;> [exact le_trans hl (Nat.zero_le _); simpa using hl]

/-- **General Affine-Map Closure (`affineExt_comp_affineMap`):**
Composing any affine oracle `A` (`IsAffineOracle A`) at dimension `m` with any general
affine transformation `L : AffineMap (algPrime m) k m` yields a multivariate polynomial
`Q : PolyTower (algPrime m) k` of total degree at most `m`. -/
theorem affineExt_comp_affineMap {A : AlgOracle} (hA : IsAffineOracle A) {k m : Nat}
    (L : AffineMap (algPrime m) k m) :
    ∃ Q : PolyTower (algPrime m) k,
      Q.totalDeg ≤ m ∧ ∀ y : Fin k → ZMod (algPrime m), Q.eval y = A m (L.apply y) := by
  let O := extractBoolOracle A
  let P := mlePoly (algPrime m) (O m)
  refine ⟨polyTowerAffineSubst P L, ?_, fun y => ?_⟩
  · exact le_trans (polyTowerAffineSubst_totalDeg_le_aux P L) (mleExtFixed_totalDeg_le O m)
  · rw [polyTowerAffineSubst_eval, mlePoly_eval]
    have hAO : A = affineExt O := affineOracle_eq_affineExt hA
    conv_rhs => rw [hAO]
    rfl

/-! ## Section 3: Symmetric Single-Oracle Complexity Classes & Boolean-Query Simulation

Aydinlioglu and Bach define affine-relativizing complexity classes by giving **both** the
upper-bound machine/circuit class `C` and the lower-bound or target class `D` access to
**one and the same affine oracle** `A` (`IsAffineOracle A`). We instantiate symmetric
single-oracle classes `InSymP`, `InSymNP`, `InSymCoNP`, `InSymPSPACE`, `InSymPPoly`, and
`InSymIP` directly over `MachineAlgebrizationCore`'s clocked `AlgOracleMachine` and
`AlgOracleCircuit` models. We then construct explicit Boolean-query simulation compilers
`filterBoolQueryCircuit` and `filterBoolQueryMachine` proving that whenever `A` is affine
with Boolean restriction `O := extractBoolOracle A`, every Boolean-oracle computation
(`boolOracleAsAlg O`) embeds into the symmetric class over `A`. -/

/-- **Symmetric Single-Oracle Polynomial Time (`InSymP A L`):** `L` is decided by a clocked
polynomial-time `AlgOracleMachine` with oracle `A`. -/
def InSymP (A : AlgOracle) (L : List Bool → Bool) : Prop :=
  InAlgP A L

/-- **Symmetric Single-Oracle Nondeterministic Polynomial Time (`InSymNP A L`):** `L x = true`
iff a polynomial-length witness `w` is accepted by a clocked `AlgOracleMachine` verifier
querying oracle `A`. -/
def InSymNP (A : AlgOracle) (L : List Bool → Bool) : Prop :=
  ∃ (V : AlgOracleMachine) (c_w k_w c_v k_v : Nat), ∀ x : List Bool,
    L x = true ↔ ∃ w : List Bool,
      w.length ≤ c_w * (x.length + 2) ^ k_w ∧
      runAlgMachineWithWitness V A x w (c_v * (x.length + 2) ^ k_v) = some true

/-- **Symmetric Single-Oracle Co-Nondeterministic Polynomial Time (`InSymCoNP A L`):**
`L` lies in `coNP^A` iff its complement `!L` lies in `InSymNP A`. -/
def InSymCoNP (A : AlgOracle) (L : List Bool → Bool) : Prop :=
  InSymNP A (fun x => !L x)

/-- **Symmetric Single-Oracle Polynomial Space (`InSymPSPACE A L`):** `L` is decided by an
`AlgOracleMachine` querying oracle `A` within space `S = c * (|x| + 2) ^ k` and time `2 ^ S`. -/
def InSymPSPACE (A : AlgOracle) (L : List Bool → Bool) : Prop :=
  ∃ (M : AlgOracleMachine) (c k : Nat), ∀ x : List Bool,
    let S := c * (x.length + 2) ^ k
    runAlgMachine M A x (2 ^ S) = some (L x) ∧
      runAlgMachineSpace M A (2 ^ S) (initAlgState x) ≤ S

/-- **Symmetric Single-Oracle Non-Uniform Polynomial-Size Circuits (`InSymPPoly A L`):**
`L` is decided by polynomial-size well-formed `AlgOracleCircuit` families querying `A`. -/
def InSymPPoly (A : AlgOracle) (L : List Bool → Bool) : Prop :=
  InAlgPPoly A L

/-- **Symmetric Single-Oracle Interactive Proofs (`InSymIP A L`):** `L` is verified by a
clocked polynomial-time `AlgOracleMachine` verifier querying `A` with completeness `1` and
soundness error strictly below `2 ^ (-dim x)`. -/
def InSymIP (A : AlgOracle) (L : List Bool → Bool) : Prop :=
  InAlgIP A L

/-- `InSymP A` is closed under complementation. -/
theorem inSymP_compl {A : AlgOracle} {L : List Bool → Bool} (h : InSymP A L) :
    InSymP A (fun x => !L x) :=
  inAlgP_compl h

/-- `InSymPPoly A` is closed under complementation. -/
theorem inSymPPoly_compl {A : AlgOracle} {L : List Bool → Bool} (h : InSymPPoly A L) :
    InSymPPoly A (fun x => !L x) :=
  inAlgPPoly_compl h

/-- Every `InSymP A` language lies in `InSymNP A` (by ignoring a length-0 witness). -/
theorem inSymP_subseteq_inSymNP {A : AlgOracle} {L : List Bool → Bool} (h : InSymP A L) :
    InSymNP A L := by
  rcases h with ⟨M, c, k, hM⟩
  refine ⟨M, 0, 0, c, k, fun x => ?_⟩
  have hx := hM x
  constructor
  · intro hL
    refine ⟨[], Nat.le_refl 0, ?_⟩
    change (runAlgMachineSteps M A (c * (x.length + 2) ^ k) (initAlgState x [])).halted = some true
    rw [← hL]; exact hx
  · rintro ⟨w, hlen, hw⟩
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hw0
    change runAlgMachine M A x (c * (x.length + 2) ^ k) = some true at hw
    rw [hx] at hw
    exact Option.some.inj hw

/-! ### Boolean-Query Circuit Compiler (`filterBoolQueryCircuit`) -/

/-- Remap the input wire references of an `AlgGate` using `wireMap`. -/
def remapAlgGate (wireMap : List Nat) : AlgGate → AlgGate
  | .input i => .input i
  | .constBit b => .constBit b
  | .notGate a => .notGate (wireMap.getD a 0)
  | .andGate a b => .andGate (wireMap.getD a 0) (wireMap.getD b 0)
  | .orGate a b => .orGate (wireMap.getD a 0) (wireMap.getD b 0)
  | .addMod m a b => .addMod m (wireMap.getD a 0) (wireMap.getD b 0)
  | .subMod m a b => .subMod m (wireMap.getD a 0) (wireMap.getD b 0)
  | .mulMod m a b => .mulMod m (wireMap.getD a 0) (wireMap.getD b 0)
  | .eqGate a b => .eqGate (wireMap.getD a 0) (wireMap.getD b 0)
  | .bitGate a k => .bitGate (wireMap.getD a 0) k
  | .oracle m args => .oracle m (args.map fun a => wireMap.getD a 0)

/-- Emit gates verifying that every wire in `args'` reduces modulo `algPrime m` to `0` or `1`,
returning the appended gate list and the final conjunction wire index. -/
def compileBoolArgs (m zeroIdx oneIdx : Nat) : List Nat → Nat → Nat → List AlgGate × Nat
  | [], _, indIdx => ([], indIdx)
  | a :: rest, base, indIdx =>
      let g0 := AlgGate.addMod m a zeroIdx
      let g1 := AlgGate.eqGate base zeroIdx
      let g2 := AlgGate.eqGate base oneIdx
      let g3 := AlgGate.orGate (base + 1) (base + 2)
      let g4 := AlgGate.andGate indIdx (base + 3)
      let (tailGates, finalInd) := compileBoolArgs m zeroIdx oneIdx rest (base + 5) (base + 4)
      ([g0, g1, g2, g3, g4] ++ tailGates, finalInd)

/-- Compile a single `AlgGate` relative to current `wireMap` and starting wire `base`,
replacing each `.oracle m args` gate with a Booleanity-guarded affine oracle call. -/
def compileBoolGate (wireMap : List Nat) (base : Nat) : AlgGate → List AlgGate × Nat
  | .oracle m args =>
      let args' := args.map fun a => wireMap.getD a 0
      let zeroIdx := base
      let oneIdx := base + 1
      let ind0 := base + 2
      let (argGates, indLast) := compileBoolArgs m zeroIdx oneIdx args' (base + 3) ind0
      let oqIdx := base + 3 + argGates.length
      let outIdx := oqIdx + 1
      ([.constBit false, .constBit true, .constBit true] ++ argGates ++
        [.oracle m args', .andGate indLast oqIdx], outIdx)
  | g => ([remapAlgGate wireMap g], base)

/-- Compile a list of gates sequentially, tracking accumulated gates and old-to-new `wireMap`. -/
def compileBoolGates : List AlgGate → List AlgGate → List Nat → List AlgGate × List Nat
  | [], acc, wireMap => (acc, wireMap)
  | g :: gs, acc, wireMap =>
      let (newGates, outIdx) := compileBoolGate wireMap acc.length g
      compileBoolGates gs (acc ++ newGates) (wireMap ++ [outIdx])

/-- **Boolean-Query Circuit Filter (`filterBoolQueryCircuit`):**
Transforms an `AlgOracleCircuit` intended for a Boolean oracle `boolOracleAsAlg O` into an
equivalent circuit over any affine extension `A = affineExt O`, enforcing `{0, 1}^m` inputs
at every `.oracle` gate with only a linear (`≤ 10×`) blowup in size. -/
def filterBoolQueryCircuit (C : AlgOracleCircuit) : AlgOracleCircuit :=
  let (gs, wireMap) := compileBoolGates C.gates [] []
  { gates := gs, output := wireMap.getD C.output 0 }

private theorem list_getD_append_self (xs : List Nat) (v : Nat) :
    (xs ++ [v]).getD xs.length 0 = v := by
  simp [List.getD]

private theorem list_getD_append_lt (xs ys : List Nat) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp [List.getD, List.getElem?_append_left hi]

private theorem evalAlgGates_getD_lt {n : Nat} (Õ : AlgOracle) (x : Fin n → Bool)
    (gs : List AlgGate) (acc : List Nat) {i : Nat} (hi : i < acc.length) :
    (evalAlgGates Õ x gs acc).getD i 0 = acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalAlgGates]
      rw [ih (acc ++ [evalAlgGate Õ x acc g]) (by simp; omega)]
      simp only [List.getD, List.getElem?_append_left hi]

private theorem compileBoolArgs_len_and_ind (m zeroIdx oneIdx : Nat) :
    ∀ (args : List Nat) (base indIdx : Nat),
      (compileBoolArgs m zeroIdx oneIdx args base indIdx).1.length = 5 * args.length ∧
      (indIdx < base →
        (compileBoolArgs m zeroIdx oneIdx args base indIdx).2 = indIdx ∨
          (base ≤ (compileBoolArgs m zeroIdx oneIdx args base indIdx).2 ∧
            (compileBoolArgs m zeroIdx oneIdx args base indIdx).2 <
              base + 5 * args.length))
  | [], base, indIdx => by
      exact ⟨by simp [compileBoolArgs], fun _ => Or.inl rfl⟩
  | a :: rest, base, indIdx => by
      have ih := compileBoolArgs_len_and_ind m zeroIdx oneIdx rest (base + 5) (base + 4)
      simp only [compileBoolArgs, List.length_append, List.length_cons, List.length_nil]
      refine ⟨by omega, ?_⟩
      intro _
      have hsub := ih.2 (by omega)
      right; rcases hsub with heq | ⟨hle, hlt⟩ <;> omega

private theorem compileBoolArgs_wellFormed (n m zeroIdx oneIdx : Nat) :
    ∀ (args : List Nat) (base indIdx : Nat),
      zeroIdx < base → oneIdx < base → indIdx < base → (∀ a ∈ args, a < base) →
      ∀ k (hk : k < (compileBoolArgs m zeroIdx oneIdx args base indIdx).1.length),
        ((compileBoolArgs m zeroIdx oneIdx args base indIdx).1[k]'hk).WellFormed n (base + k)
  | [], base, indIdx, _, _, _, _, k, hk => by
      simp [compileBoolArgs] at hk
  | a :: rest, base, indIdx, hz, ho, hi, hargs, k, hk => by
      simp only [compileBoolArgs] at hk ⊢
      have ha : a < base := hargs a (by simp)
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk5
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · have hrest : ∀ b ∈ rest, b < base + 5 := fun b hb =>
          Nat.lt_trans (hargs b (by simp [hb])) (by omega)
        let pref := [AlgGate.addMod m a zeroIdx, AlgGate.eqGate base zeroIdx,
            AlgGate.eqGate base oneIdx, AlgGate.orGate (base + 1) (base + 2),
            AlgGate.andGate indIdx (base + 3)]
        let suf := (compileBoolArgs m zeroIdx oneIdx rest (base + 5) (base + 4)).1
        let full := pref ++ suf
        have hprefLen : pref.length = 5 := rfl
        have hget : full[k]'hk = suf[k - 5]'(by
            have hkLen : k < full.length := hk
            simp only [full, List.length_append, hprefLen] at hkLen
            omega) := by
          simp only [full]
          rw [List.getElem_append_right (by omega)]
          simp [hprefLen]
        change (full[k]'hk).WellFormed n (base + k)
        rw [hget]
        have hkSuf : k - 5 < (compileBoolArgs m zeroIdx oneIdx rest (base + 5) (base + 4)).1.length := by
          have hkLen : k < full.length := hk
          simp only [full, suf, List.length_append, hprefLen] at hkLen
          omega
        have hwf := compileBoolArgs_wellFormed n m zeroIdx oneIdx rest (base + 5) (base + 4)
          (by omega) (by omega) (by omega) hrest (k - 5) hkSuf
        have heq : base + 5 + (k - 5) = base + k := by omega
        rwa [heq] at hwf

private theorem compileBoolGate_props {n : Nat} (wireMap : List Nat) (base : Nat) (g : AlgGate)
    (hwf : g.WellFormed n wireMap.length)
    (hmap : ∀ j, j < wireMap.length → wireMap.getD j 0 < base) :
    let res := compileBoolGate wireMap base g
    res.2 < base + res.1.length ∧
    (∀ k (hk : k < res.1.length), (res.1[k]'hk).WellFormed n (base + k)) ∧
    (res.1.map AlgGate.gateCost).sum ≤ 10 * (g.gateCost * g.gateCost) := by
  cases g with
  | oracle m args =>
      simp only [AlgGate.WellFormed] at hwf
      simp only [compileBoolGate]
      let args' := args.map fun a => wireMap.getD a 0
      let ca := compileBoolArgs m base (base + 1) args' (base + 3) (base + 2)
      have hlen := compileBoolArgs_len_and_ind m base (base + 1) args' (base + 3) (base + 2)
      have hargs : ∀ b ∈ args', b < base + 3 := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        exact Nat.lt_trans (hmap a (hwf.2 a ha)) (by omega)
      have hargLen : args'.length = m := by simp [args', hwf.1]
      have hsub := hlen.2 (by omega)
      have hcaLt : ca.2 < base + 3 + ca.1.length := by
        dsimp only [ca]
        rcases hsub with heq | ⟨_, hlt⟩ <;> omega
      refine ⟨(by
        simp only [List.length_append, List.length_cons, List.length_nil]
        have hltCa : (compileBoolArgs m base (base + 1) args' (base + 3) (base + 2)).2 <
            base + 3 + (compileBoolArgs m base (base + 1) args' (base + 3) (base + 2)).1.length :=
          hcaLt
        omega), ?_, ?_⟩
      · intro k hk
        let hdr : List AlgGate :=
          [AlgGate.constBit false, AlgGate.constBit true, AlgGate.constBit true]
        let trl : List AlgGate := [.oracle m args', .andGate ca.2 (base + 3 + ca.1.length)]
        let full := hdr ++ ca.1 ++ trl
        have hk' : k < 3 + ca.1.length + 2 := by
          have h1 : hdr.length = 3 := rfl
          have h2 : trl.length = 2 := rfl
          have hk0 : k < full.length := hk
          simp only [full, List.length_append, h1, h2] at hk0
          exact hk0
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨
          (3 ≤ k ∧ k < 3 + ca.1.length) ∨
          k = 3 + ca.1.length ∨ k = 3 + ca.1.length + 1) with
          rfl | rfl | rfl | ⟨hk3, hkca⟩ | rfl | rfl
        · exact trivial
        · exact trivial
        · exact trivial
        · have hkFull : k < full.length := hk
          have hget : full[k]'hkFull = ca.1[k - 3]'(by omega) := by
            have hlt1 : k < (hdr ++ ca.1).length := by
              have h1 : hdr.length = 3 := rfl
              simp only [List.length_append, h1]; omega
            simp only [full]
            rw [List.getElem_append_left hlt1, List.getElem_append_right (by have : hdr.length = 3 := rfl; omega)]
            simp [hdr]
          change (full[k]'hkFull).WellFormed n (base + k)
          rw [hget]
          have hw := compileBoolArgs_wellFormed n m base (base + 1) args' (base + 3) (base + 2)
            (by omega) (by omega) (by omega) hargs (k - 3) (by dsimp only [ca] at hkca; omega)
          have heq : base + 3 + (k - 3) = base + k := by omega
          rwa [heq] at hw
        · have hge1 : (hdr ++ ca.1).length ≤ 3 + ca.1.length := by
            have h1 : hdr.length = 3 := rfl
            simp only [List.length_append, h1]; omega
          change (full[3 + ca.1.length]'hk).WellFormed n (base + (3 + ca.1.length))
          simp only [full]
          rw [List.getElem_append_right hge1]
          have hidx : 3 + ca.1.length - (hdr ++ ca.1).length = 0 := by
            have h1 : hdr.length = 3 := rfl
            simp only [List.length_append, h1]; omega
          simp only [trl, hidx, List.getElem_cons_zero, AlgGate.WellFormed]
          exact ⟨hargLen, fun b hb => by
            have hlt3 := hargs b hb
            dsimp only [ca] at *
            omega⟩
        · have hge1 : (hdr ++ ca.1).length ≤ 3 + ca.1.length + 1 := by
            have h1 : hdr.length = 3 := rfl
            simp only [List.length_append, h1]; omega
          change (full[3 + ca.1.length + 1]'hk).WellFormed n (base + (3 + ca.1.length + 1))
          simp only [full]
          rw [List.getElem_append_right hge1]
          have hidx : 3 + ca.1.length + 1 - (hdr ++ ca.1).length = 1 := by
            have h1 : hdr.length = 3 := rfl
            simp only [List.length_append, h1]; dsimp only [ca]; omega
          simp only [trl, hidx, List.getElem_cons_succ, List.getElem_cons_zero, AlgGate.WellFormed]
          have hcaLt' : ca.2 < base + 3 + ca.1.length := hcaLt
          exact ⟨by omega, by omega⟩
      · have hcostArgs : (ca.1.map AlgGate.gateCost).sum = (5 + m) * args'.length := by
          clear hwf hmap hargs hargLen hsub hcaLt
          dsimp only [ca]
          generalize (base + 3) = b0
          generalize (base + 2) = i0
          induction args' generalizing b0 i0 with
          | nil => simp [compileBoolArgs]
          | cons a rest ih =>
              simp only [compileBoolArgs, List.map_append, List.sum_append]
              have h5 : ([AlgGate.addMod m a base, AlgGate.eqGate b0 base,
                  AlgGate.eqGate b0 (base + 1), AlgGate.orGate (b0 + 1) (b0 + 2),
                  AlgGate.andGate i0 (b0 + 3)].map AlgGate.gateCost).sum = 5 + m := by
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  AlgGate.gateCost]
                omega
              rw [h5, ih (b0 + 5) (b0 + 4), List.length_cons]
              nlinarith
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, AlgGate.gateCost]
        rw [hcostArgs, hargLen, hwf.1]
        nlinarith
  | input i => exact ⟨by simp [compileBoolGate], fun k hk => by
      simp [compileBoolGate] at hk; subst hk
      simp [compileBoolGate, remapAlgGate, AlgGate.WellFormed]; exact hwf,
      by simp [compileBoolGate, remapAlgGate, AlgGate.gateCost]⟩
  | constBit b => exact ⟨by simp [compileBoolGate], fun k hk => by
      simp [compileBoolGate] at hk; subst hk
      simp [compileBoolGate, remapAlgGate, AlgGate.WellFormed],
      by simp [compileBoolGate, remapAlgGate, AlgGate.gateCost]⟩
  | notGate a => exact ⟨by simp [compileBoolGate], fun k hk => by
      simp [compileBoolGate] at hk; subst hk
      simpa [compileBoolGate, remapAlgGate, AlgGate.WellFormed] using hmap a hwf,
      by simp [compileBoolGate, remapAlgGate, AlgGate.gateCost]⟩
  | andGate a b => exact ⟨by simp [compileBoolGate], fun k hk => by
      simp [compileBoolGate] at hk; subst hk
      simpa [compileBoolGate, remapAlgGate, AlgGate.WellFormed] using
        ⟨hmap a hwf.1, hmap b hwf.2⟩,
      by simp [compileBoolGate, remapAlgGate, AlgGate.gateCost]⟩
  | orGate a b => exact ⟨by simp [compileBoolGate], fun k hk => by
      simp [compileBoolGate] at hk; subst hk
      simpa [compileBoolGate, remapAlgGate, AlgGate.WellFormed] using
        ⟨hmap a hwf.1, hmap b hwf.2⟩,
      by simp [compileBoolGate, remapAlgGate, AlgGate.gateCost]⟩
  | addMod m a b => exact ⟨by simp [compileBoolGate], fun k hk => by
      simp [compileBoolGate] at hk; subst hk
      simpa [compileBoolGate, remapAlgGate, AlgGate.WellFormed] using
        ⟨hmap a hwf.1, hmap b hwf.2⟩,
      by simp [compileBoolGate, remapAlgGate, AlgGate.gateCost]; nlinarith⟩
  | subMod m a b => exact ⟨by simp [compileBoolGate], fun k hk => by
      simp [compileBoolGate] at hk; subst hk
      simpa [compileBoolGate, remapAlgGate, AlgGate.WellFormed] using
        ⟨hmap a hwf.1, hmap b hwf.2⟩,
      by simp [compileBoolGate, remapAlgGate, AlgGate.gateCost]; nlinarith⟩
  | mulMod m a b => exact ⟨by simp [compileBoolGate], fun k hk => by
      simp [compileBoolGate] at hk; subst hk
      simpa [compileBoolGate, remapAlgGate, AlgGate.WellFormed] using
        ⟨hmap a hwf.1, hmap b hwf.2⟩,
      by simp [compileBoolGate, remapAlgGate, AlgGate.gateCost]; nlinarith⟩
  | eqGate a b => exact ⟨by simp [compileBoolGate], fun k hk => by
      simp [compileBoolGate] at hk; subst hk
      simpa [compileBoolGate, remapAlgGate, AlgGate.WellFormed] using
        ⟨hmap a hwf.1, hmap b hwf.2⟩,
      by simp [compileBoolGate, remapAlgGate, AlgGate.gateCost]⟩
  | bitGate a k0 => exact ⟨by simp [compileBoolGate], fun k hk => by
      simp [compileBoolGate] at hk; subst hk
      simpa [compileBoolGate, remapAlgGate, AlgGate.WellFormed] using hmap a hwf,
      by simp [compileBoolGate, remapAlgGate, AlgGate.gateCost]; nlinarith⟩

/-- `filterBoolQueryCircuit C` preserves well-formedness on `n` inputs. -/
theorem filterBoolQueryCircuit_wellFormed {n : Nat} {C : AlgOracleCircuit} (hC : C.WellFormed n) :
    (filterBoolQueryCircuit C).WellFormed n := by
  have haux : ∀ (gs acc : List AlgGate) (wireMap : List Nat),
      (∀ idx (hidx : idx < wireMap.length), wireMap.getD idx 0 < acc.length) →
      (∀ idx (hidx : idx < acc.length), (acc[idx]'hidx).WellFormed n idx) →
      (∀ idx (hidx : idx < gs.length), (gs[idx]'hidx).WellFormed n (wireMap.length + idx)) →
      let res := compileBoolGates gs acc wireMap
      res.2.length = wireMap.length + gs.length ∧
      (∀ idx (hidx : idx < res.2.length), res.2.getD idx 0 < res.1.length) ∧
      (∀ idx (hidx : idx < res.1.length), (res.1[idx]'hidx).WellFormed n idx) := by
    intro gs
    induction gs with
    | nil =>
        intro acc wireMap hmap hacc _
        exact ⟨rfl, hmap, hacc⟩
    | cons g gs ih =>
        intro acc wireMap hmap hacc hgs
        have hg0 : g.WellFormed n wireMap.length :=
          (hgs 0 (by simp) : AlgGate.WellFormed n (wireMap.length + 0) g)
        have hgp := compileBoolGate_props wireMap acc.length g hg0 hmap
        let cg := compileBoolGate wireMap acc.length g
        have hmap' : ∀ idx (hidx : idx < (wireMap ++ [cg.2]).length),
            (wireMap ++ [cg.2]).getD idx 0 < (acc ++ cg.1).length := by
          intro idx hidx
          simp only [List.length_append, List.length_singleton] at hidx ⊢
          by_cases hlt : idx < wireMap.length
          · simp only [list_getD_append_lt _ _ hlt]
            exact Nat.lt_of_lt_of_le (hmap idx hlt) (by omega)
          · have heq : idx = wireMap.length := by omega
            subst heq
            rw [list_getD_append_self]
            exact hgp.1
        have hacc' : ∀ idx (hidx : idx < (acc ++ cg.1).length),
            (let accNext := acc ++ cg.1; accNext[idx]'hidx).WellFormed n idx := by
          intro idx hidx
          dsimp only
          simp only [List.length_append] at hidx
          by_cases hlt : idx < acc.length
          · rw [List.getElem_append_left hlt]; exact hacc idx hlt
          · rw [List.getElem_append_right (by omega)]
            have hw := hgp.2.1 (idx - acc.length) (by
              have hlenCg : cg.1.length = (compileBoolGate wireMap acc.length g).1.length := rfl
              omega)
            have heq : acc.length + (idx - acc.length) = idx := by omega
            rwa [heq] at hw
        have hgs' : ∀ idx (hidx : idx < gs.length),
            (gs[idx]'hidx).WellFormed n ((wireMap ++ [cg.2]).length + idx) := by
          intro idx hidx
          have hw : (gs[idx]'hidx).WellFormed n (wireMap.length + (idx + 1)) :=
            hgs (idx + 1) (by simp; omega)
          have heq : (wireMap ++ [cg.2]).length + idx = wireMap.length + (idx + 1) := by
            simp; omega
          rwa [← heq] at hw
        have hres := ih (acc ++ cg.1) (wireMap ++ [cg.2]) hmap' hacc' hgs'
        refine ⟨by
          change (compileBoolGates gs (acc ++ cg.1) (wireMap ++ [cg.2])).2.length =
            wireMap.length + (g :: gs).length
          rw [hres.1, List.length_append, List.length_singleton, List.length_cons]
          omega, hres.2.1, hres.2.2⟩
  have hmain := haux C.gates [] [] (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun idx hidx => by simpa using hC.2 idx hidx)
  exact ⟨by simp [filterBoolQueryCircuit]; exact hmain.2.1 C.output (by rw [hmain.1]; simpa using hC.1),
    hmain.2.2⟩

/-- `filterBoolQueryCircuit C` has size at most `10 * C.size * C.size`. -/
theorem filterBoolQueryCircuit_size_le {n : Nat} {C : AlgOracleCircuit} (hC : C.WellFormed n) :
    (filterBoolQueryCircuit C).size ≤ 10 * (C.size * C.size) := by
  have haux : ∀ (gs acc : List AlgGate) (wireMap : List Nat),
      (∀ idx (hidx : idx < wireMap.length), wireMap.getD idx 0 < acc.length) →
      (∀ idx (hidx : idx < gs.length), (gs[idx]'hidx).WellFormed n (wireMap.length + idx)) →
      ((compileBoolGates gs acc wireMap).1.map AlgGate.gateCost).sum ≤
        (acc.map AlgGate.gateCost).sum +
          10 * (gs.map fun g => g.gateCost * g.gateCost).sum := by
    intro gs
    induction gs with
    | nil => intro acc wireMap _ _; simp [compileBoolGates]
    | cons g gs ih =>
        intro acc wireMap hmap hgs
        have hg0 : g.WellFormed n wireMap.length :=
          (hgs 0 (by simp) : AlgGate.WellFormed n (wireMap.length + 0) g)
        have hgp := compileBoolGate_props wireMap acc.length g hg0 hmap
        let cg := compileBoolGate wireMap acc.length g
        have hmap' : ∀ idx (hidx : idx < (wireMap ++ [cg.2]).length),
            (wireMap ++ [cg.2]).getD idx 0 < (acc ++ cg.1).length := by
          intro idx hidx
          simp only [List.length_append, List.length_singleton] at hidx ⊢
          by_cases hlt : idx < wireMap.length
          · simp only [list_getD_append_lt _ _ hlt]
            exact Nat.lt_of_lt_of_le (hmap idx hlt) (by omega)
          · have heq : idx = wireMap.length := by omega
            subst heq
            rw [list_getD_append_self]
            exact hgp.1
        have hgs' : ∀ idx (hidx : idx < gs.length),
            (gs[idx]'hidx).WellFormed n ((wireMap ++ [cg.2]).length + idx) := by
          intro idx hidx
          have hw : (gs[idx]'hidx).WellFormed n (wireMap.length + (idx + 1)) :=
            hgs (idx + 1) (by simp; omega)
          have heq : (wireMap ++ [cg.2]).length + idx = wireMap.length + (idx + 1) := by
            simp; omega
          rwa [← heq] at hw
        have hrec := ih (acc ++ cg.1) (wireMap ++ [cg.2]) hmap' hgs'
        simp only [List.map_append, List.sum_append] at hrec
        dsimp only [cg] at hrec
        simp only [compileBoolGates, List.map_cons, List.sum_cons]
        have hgc := hgp.2.2
        omega
  have hsq : ∀ gs : List AlgGate,
      (gs.map fun g => g.gateCost * g.gateCost).sum ≤
        (gs.map AlgGate.gateCost).sum * (gs.map AlgGate.gateCost).sum := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons]
        calc g.gateCost * g.gateCost + (gs.map fun g => g.gateCost * g.gateCost).sum
            ≤ g.gateCost * g.gateCost +
                (gs.map AlgGate.gateCost).sum * (gs.map AlgGate.gateCost).sum :=
              Nat.add_le_add_left ih _
          _ ≤ (g.gateCost + (gs.map AlgGate.gateCost).sum) *
                (g.gateCost + (gs.map AlgGate.gateCost).sum) := by
              simp only [Nat.add_mul, Nat.mul_add]
              omega
  have hmain := haux C.gates [] [] (fun _ h => by simp at h)
    (fun idx hidx => by simpa using hC.2 idx hidx)
  exact le_trans (by simpa [filterBoolQueryCircuit, AlgOracleCircuit.size] using hmain)
    (Nat.mul_le_mul_left 10 (hsq C.gates))

private theorem evalAlgGates_compileBoolArgs {n m zeroIdx oneIdx : Nat}
    (A : AlgOracle) (x : Fin n → Bool) (args : List Nat) (acc : List Nat) (indIdx : Nat)
    (hz : zeroIdx < acc.length) (ho : oneIdx < acc.length) (hi : indIdx < acc.length)
    (hargs : ∀ a ∈ args, a < acc.length)
    (hzero : acc.getD zeroIdx 0 = 0) (hone : acc.getD oneIdx 0 = 1)
    (hind : acc.getD indIdx 0 = 0 ∨ acc.getD indIdx 0 = 1) :
    let res := compileBoolArgs m zeroIdx oneIdx args acc.length indIdx
    let vals := evalAlgGates A x res.1 acc
    vals.getD res.2 0 =
      (if acc.getD indIdx 0 ≠ 0 ∧
          args.all (fun a => decide (acc.getD a 0 % algPrime m = 0 ∨ acc.getD a 0 % algPrime m = 1))
        then 1 else 0) ∧
    (∀ i, i < acc.length → vals.getD i 0 = acc.getD i 0) := by
  induction args generalizing acc indIdx with
  | nil =>
      refine ⟨?_, fun _ _ => rfl⟩
      simp only [compileBoolArgs, evalAlgGates, List.all_nil]
      rcases hind with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp
  | cons a rest ih =>
      simp only [compileBoolArgs]
      let base := acc.length
      let g0 := AlgGate.addMod m a zeroIdx
      let g1 := AlgGate.eqGate base zeroIdx
      let g2 := AlgGate.eqGate base oneIdx
      let g3 := AlgGate.orGate (base + 1) (base + 2)
      let g4 := AlgGate.andGate indIdx (base + 3)
      let acc1 := acc ++ [evalAlgGate A x acc g0]
      let acc2 := acc1 ++ [evalAlgGate A x acc1 g1]
      let acc3 := acc2 ++ [evalAlgGate A x acc2 g2]
      let acc4 := acc3 ++ [evalAlgGate A x acc3 g3]
      let acc5 := acc4 ++ [evalAlgGate A x acc4 g4]
      have hacc5 : evalAlgGates A x [g0, g1, g2, g3, g4] acc = acc5 := rfl
      have hlen1 : acc1.length = base + 1 := by simp [acc1, base]
      have hlen2 : acc2.length = base + 2 := by simp [acc2, hlen1]
      have hlen3 : acc3.length = base + 3 := by simp [acc3, hlen2]
      have hlen4 : acc4.length = base + 4 := by simp [acc4, hlen3]
      have hlen5 : acc5.length = base + 5 := by simp [acc5, hlen4]
      have hpref1 : ∀ i, i < base → acc1.getD i 0 = acc.getD i 0 := fun i hi0 =>
        list_getD_append_lt acc _ hi0
      have hpref2 : ∀ i, i < base → acc2.getD i 0 = acc.getD i 0 := fun i hi0 => by
        rw [list_getD_append_lt acc1 _ (by omega), hpref1 i hi0]
      have hpref3 : ∀ i, i < base → acc3.getD i 0 = acc.getD i 0 := fun i hi0 => by
        rw [list_getD_append_lt acc2 _ (by omega), hpref2 i hi0]
      have hpref4 : ∀ i, i < base → acc4.getD i 0 = acc.getD i 0 := fun i hi0 => by
        rw [list_getD_append_lt acc3 _ (by omega), hpref3 i hi0]
      have hpref5 : ∀ i, i < base → acc5.getD i 0 = acc.getD i 0 := fun i hi0 => by
        rw [list_getD_append_lt acc4 _ (by omega), hpref4 i hi0]
      have hv0_1 : acc1.getD base 0 = acc.getD a 0 % algPrime m := by
        dsimp only [acc1, g0, evalAlgGate]
        rw [show base = acc.length from rfl, list_getD_append_self, hzero, Nat.add_zero]
      have hv0_2 : acc2.getD base 0 = acc1.getD base 0 :=
        list_getD_append_lt acc1 _ (by omega)
      have hv0_3 : acc3.getD base 0 = acc1.getD base 0 := by
        rw [list_getD_append_lt acc2 _ (by omega), hv0_2]
      have hv1_2 : acc2.getD (base + 1) 0 = if acc.getD a 0 % algPrime m = 0 then 1 else 0 := by
        dsimp only [acc2, g1, evalAlgGate]
        rw [← hlen1, list_getD_append_self, hv0_1, hpref1 zeroIdx hz, hzero]
      have hv1_3 : acc3.getD (base + 1) 0 = acc2.getD (base + 1) 0 :=
        list_getD_append_lt acc2 _ (by omega)
      have hv2_3 : acc3.getD (base + 2) 0 = if acc.getD a 0 % algPrime m = 1 then 1 else 0 := by
        dsimp only [acc3, g2, evalAlgGate]
        rw [← hlen2, list_getD_append_self, hv0_2, hv0_1, hpref2 oneIdx ho, hone]
      have hv3_4 : acc4.getD (base + 3) 0 =
          if acc.getD a 0 % algPrime m = 0 ∨ acc.getD a 0 % algPrime m = 1 then 1 else 0 := by
        dsimp only [acc4, g3, evalAlgGate]
        rw [← hlen3, list_getD_append_self, hv1_3, hv1_2, hv2_3]
        by_cases hm0 : acc.getD a 0 % algPrime m = 0 <;>
          by_cases hm1 : acc.getD a 0 % algPrime m = 1 <;>
          simp only [hm0, hm1, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true,
            not_true_eq_false, or_self, or_true, true_or]
      have hv4 : acc5.getD (base + 4) 0 =
          if acc.getD indIdx 0 ≠ 0 ∧
              (acc.getD a 0 % algPrime m = 0 ∨ acc.getD a 0 % algPrime m = 1)
            then 1 else 0 := by
        dsimp only [acc5, g4, evalAlgGate]
        rw [← hlen4, list_getD_append_self, hpref4 indIdx hi, hv3_4]
        by_cases h0 : acc.getD a 0 % algPrime m = 0 <;>
          by_cases h1 : acc.getD a 0 % algPrime m = 1 <;>
          simp only [h0, h1, or_self, or_true, true_or, ↓reduceIte, ne_eq, Nat.one_ne_zero,
            not_false_eq_true, not_true_eq_false, and_true, and_false]
      have ih' := ih acc5 (base + 4)
        (by omega) (by omega) (by omega)
        (fun b hb => by rw [hlen5]; exact Nat.lt_trans (hargs b (by simp [hb])) (by omega))
        (by rw [hpref5 zeroIdx hz, hzero]) (by rw [hpref5 oneIdx ho, hone])
        (by rw [hv4]; split <;> [exact Or.inr rfl; exact Or.inl rfl])
      simp only [evalAlgGates_append]
      rw [hacc5]
      change (evalAlgGates A x (compileBoolArgs m zeroIdx oneIdx rest (base + 5) (base + 4)).1 acc5).getD
        (compileBoolArgs m zeroIdx oneIdx rest (base + 5) (base + 4)).2 0 = _ ∧ _
      rw [← hlen5]
      refine ⟨?_, fun i hi0 => ?_⟩
      · have h1 := ih'.1
        rw [hv4] at h1
        have hall : rest.all (fun b =>
            decide (acc5.getD b 0 % algPrime m = 0 ∨ acc5.getD b 0 % algPrime m = 1)) =
            rest.all (fun b =>
              decide (acc.getD b 0 % algPrime m = 0 ∨ acc.getD b 0 % algPrime m = 1)) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          constructor <;> intro h b hb <;>
            have hrb := hpref5 b (hargs b (by simp [hb])) <;> [rw [← hrb]; rw [hrb]] <;>
            exact h b hb
        rw [hall] at h1
        rw [h1]
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hind0 : acc.getD indIdx 0 ≠ 0 <;>
          by_cases ha0 : acc.getD a 0 % algPrime m = 0 ∨ acc.getD a 0 % algPrime m = 1 <;>
          simp only [hind0, ha0, ne_eq, Nat.one_ne_zero, not_false_eq_true, not_true_eq_false,
            ↓reduceIte, and_true, and_false, true_and, false_and]
      · have h2 := ih'.2 i (by rw [hlen5]; omega)
        rw [h2, hpref5 i hi0]

/-- Evaluation correctness for `filterBoolQueryCircuit`: running `filterBoolQueryCircuit C`
over an affine oracle `A = affineExt O` yields the exact same output bit as running `C` over
`boolOracleAsAlg O`. -/
theorem filterBoolQueryCircuit_eval {n : Nat} {C : AlgOracleCircuit} (hC : C.WellFormed n)
    {A : AlgOracle} (hA : IsAffineOracle A) (x : Fin n → Bool) :
    evalAlgCircuit (filterBoolQueryCircuit C) A x =
      evalAlgCircuit C (boolOracleAsAlg (extractBoolOracle A)) x := by
  let O := extractBoolOracle A
  have hAO : A = affineExt O := affineOracle_eq_affineExt hA
  have hstep : ∀ (g : AlgGate) (accA accO : List Nat) (wireMap : List Nat),
      wireMap.length = accO.length →
      g.WellFormed n accO.length →
      (∀ idx, idx < wireMap.length → wireMap.getD idx 0 < accA.length) →
      (∀ idx, idx < accO.length → accA.getD (wireMap.getD idx 0) 0 = accO.getD idx 0) →
      let cg := compileBoolGate wireMap accA.length g
      let accA' := evalAlgGates A x cg.1 accA
      accA'.getD cg.2 0 = evalAlgGate (boolOracleAsAlg O) x accO g ∧
      (∀ i, i < accA.length → accA'.getD i 0 = accA.getD i 0) := by
    intro g accA accO wireMap hlen hgf hmap hag
    cases g with
    | oracle m args =>
        simp only [AlgGate.WellFormed] at hgf
        simp only [compileBoolGate]
        set args' := args.map fun a => wireMap.getD a 0
        set base := accA.length
        set acc3 := evalAlgGates A x [.constBit false, .constBit true, .constBit true] accA
        have hlen3 : acc3.length = base + 3 := by simp [acc3, base, evalAlgGates_length]
        have hpref3 : ∀ i, i < base → acc3.getD i 0 = accA.getD i 0 :=
          fun i hi => evalAlgGates_getD_lt A x _ accA hi
        have hz3 : acc3.getD base 0 = 0 := by
          simp [acc3, evalAlgGates, evalAlgGate, base, List.getD]
        have ho3 : acc3.getD (base + 1) 0 = 1 := by
          simp [acc3, evalAlgGates, evalAlgGate, base, List.getD]
        have hi3 : acc3.getD (base + 2) 0 = 1 := by
          simp [acc3, evalAlgGates, evalAlgGate, base, List.getD]
        have hargs3 : ∀ b ∈ args', b < acc3.length := by
          intro b hb
          rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
          rw [hlen3]
          exact Nat.lt_trans (hmap a (by rw [hlen]; exact hgf.2 a ha)) (by omega)
        have hca := evalAlgGates_compileBoolArgs (m := m) A x args' acc3
          (zeroIdx := base) (oneIdx := base + 1) (indIdx := base + 2)
          (by rw [hlen3]; omega) (by rw [hlen3]; omega) (by rw [hlen3]; omega)
          hargs3 hz3 ho3 (Or.inr hi3)
        rw [hlen3] at hca
        set ca := compileBoolArgs m base (base + 1) args' (base + 3) (base + 2)
        set accCa := evalAlgGates A x ca.1 acc3
        have hlenCa : accCa.length = base + 3 + ca.1.length := by
          simp [accCa, evalAlgGates_length, hlen3]
        have hprefCa : ∀ i, i < base → accCa.getD i 0 = accA.getD i 0 := fun i hi => by
          have h1 := hca.2 i (by omega)
          rw [h1, hpref3 i hi]
        have hoqLen : (accCa ++ [evalAlgGate A x accCa (.oracle m args')]).length =
            base + 3 + ca.1.length + 1 := by simp [hlenCa]
        have hres : evalAlgGates A x
            ([.constBit false, .constBit true, .constBit true] ++ ca.1 ++
              [.oracle m args', .andGate ca.2 (base + 3 + ca.1.length)]) accA =
            (accCa ++ [evalAlgGate A x accCa (.oracle m args')]) ++
              [evalAlgGate A x (accCa ++ [evalAlgGate A x accCa (.oracle m args')])
                (.andGate ca.2 (base + 3 + ca.1.length))] := by
          simp [evalAlgGates_append, accCa, acc3, evalAlgGates]
        rw [hres]
        have hcaLen := compileBoolArgs_len_and_ind m base (base + 1) args' (base + 3) (base + 2)
        have hindLt : ca.2 < base + 3 + ca.1.length := by
          dsimp only [ca] at *
          have := hcaLen.2 (by omega)
          rcases this with h0 | ⟨_, hlt⟩ <;> omega
        have hvalInd : accCa.getD ca.2 0 =
            if args'.all (fun b =>
              decide (accA.getD b 0 % algPrime m = 0 ∨ accA.getD b 0 % algPrime m = 1))
            then 1 else 0 := by
          rw [hca.1, hi3]
          simp only [ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and]
          have hall : args'.all (fun b =>
              decide (acc3.getD b 0 % algPrime m = 0 ∨ acc3.getD b 0 % algPrime m = 1)) =
              args'.all (fun b =>
                decide (accA.getD b 0 % algPrime m = 0 ∨ accA.getD b 0 % algPrime m = 1)) := by
            rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
            constructor <;> intro h b hb <;>
              rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩ <;>
              have hrb := hpref3 (wireMap.getD a 0) (hmap a (by rw [hlen]; exact hgf.2 a ha)) <;>
              [rw [← hrb]; rw [hrb]] <;>
              exact h _ (List.mem_map_of_mem ha)
          rw [hall]
        have hptMatch : ∀ j : Fin m,
            ((accCa.getD (args'.getD j.1 0) 0 : Nat) : ZMod (algPrime m)) =
            ((accO.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime m)) := by
          intro j
          have hj : j.1 < args.length := by omega
          have hmem : args[j.1]'hj ∈ args := List.getElem_mem hj
          have hmapj := hmap (args[j.1]'hj) (by rw [hlen]; exact hgf.2 _ hmem)
          have hargsj : args'.getD j.1 0 = wireMap.getD (args.getD j.1 0) 0 := by
            simp [args', List.getD, List.getElem?_map, List.getElem?_eq_getElem hj]
          rw [hargsj, hprefCa _ (by
            simpa [List.getD, List.getElem?_eq_getElem hj] using hmapj)]
          rw [hag _ (by simpa [List.getD, List.getElem?_eq_getElem hj] using hgf.2 _ hmem)]
        refine ⟨?_, fun i hi => ?_⟩
        · set oqVal := evalAlgGate A x accCa (.oracle m args')
          have hgetRes : ((accCa ++ [oqVal]) ++
              [evalAlgGate A x (accCa ++ [oqVal])
                (.andGate ca.2 (base + 3 + ca.1.length))]).getD
              (base + 3 + ca.1.length + 1) 0 =
              evalAlgGate A x (accCa ++ [oqVal]) (.andGate ca.2 (base + 3 + ca.1.length)) := by
            rw [← hoqLen, list_getD_append_self]
          rw [hgetRes]
          have h1' : (accCa ++ [oqVal]).getD ca.2 0 = accCa.getD ca.2 0 :=
            list_getD_append_lt accCa _ (by rw [hlenCa]; exact hindLt)
          have h2' : (accCa ++ [oqVal]).getD (base + 3 + ca.1.length) 0 = oqVal := by
            rw [← hlenCa, list_getD_append_self]
          simp only [evalAlgGate, h1', h2', hvalInd]
          let pt : Fin m → ZMod (algPrime m) := fun j =>
            ((accO.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime m))
          have hoqEq : oqVal = (A m pt).val := by
            simp only [oqVal, evalAlgGate]
            exact congrArg (fun p => (A m p).val) (funext hptMatch)
          have hallBool : args'.all (fun b =>
              decide (accA.getD b 0 % algPrime m = 0 ∨ accA.getD b 0 % algPrime m = 1)) =
              (List.finRange m).all fun j => decide (pt j = 0 ∨ pt j = 1) := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, decide_eq_true_eq, List.mem_finRange, forall_true_left]
            constructor
            · intro h j
              have hj : j.1 < args.length := by omega
              have hmem' : wireMap.getD (args.getD j.1 0) 0 ∈ args' := by
                simp only [args', List.mem_map]
                exact ⟨args[j.1]'hj, List.getElem_mem hj, by
                  simp [List.getD, List.getElem?_eq_getElem hj]⟩
              have hm := h _ hmem'
              have hagj : accA.getD (wireMap.getD (args.getD j.1 0) 0) 0 =
                  accO.getD (args.getD j.1 0) 0 :=
                hag _ (by simpa [List.getD, List.getElem?_eq_getElem hj] using hgf.2 _ (List.getElem_mem hj))
              rw [hagj] at hm
              have _instNZ : NeZero (algPrime m) := ⟨Nat.ne_of_gt (algPrime_pos m)⟩
              rcases hm with h0 | h1
              · left; apply ZMod.val_injective
                dsimp only [pt]; rw [ZMod.val_natCast, ZMod.val_zero]; exact h0
              · right; apply ZMod.val_injective
                have _inst1 : Fact (1 < algPrime m) := ⟨Nat.lt_of_lt_of_le (by decide) (algPrime_two_le m)⟩
                dsimp only [pt]; rw [ZMod.val_natCast, ZMod.val_one]; exact h1
            · intro h b hb
              rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
              rcases List.getElem_of_mem ha with ⟨j, hj, rfl⟩
              have hj' : j < m := by omega
              have hpj := h ⟨j, hj'⟩
              have hagj : accA.getD (wireMap.getD (args.getD j 0) 0) 0 =
                  accO.getD (args.getD j 0) 0 :=
                hag _ (by simpa [List.getD, List.getElem?_eq_getElem hj] using hgf.2 _ ha)
              have hweq : wireMap.getD args[j] 0 = wireMap.getD (args.getD j 0) 0 := by
                simp [List.getD, List.getElem?_eq_getElem hj]
              simp only [hweq, hagj]
              have _instNZ : NeZero (algPrime m) := ⟨Nat.ne_of_gt (algPrime_pos m)⟩
              rcases hpj with h0 | h1
              · left
                have hv := congrArg ZMod.val h0
                dsimp only [pt] at hv
                rw [ZMod.val_natCast, ZMod.val_zero] at hv
                exact hv
              · right
                have hv := congrArg ZMod.val h1
                have hp2 := algPrime_two_le m
                have _inst1 : Fact (1 < algPrime m) := ⟨Nat.lt_of_lt_of_le (by decide) hp2⟩
                dsimp only [pt] at hv
                rw [ZMod.val_natCast, ZMod.val_one] at hv
                exact hv
          rw [hallBool, hoqEq]
          by_cases hall : ((List.finRange m).all fun j => decide (pt j = 0 ∨ pt j = 1)) = true
          · simp only [hall, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and]
            have hallPt : ∀ j : Fin m, pt j = 0 ∨ pt j = 1 := by
              intro j
              simpa using (List.all_eq_true.mp hall) j (List.mem_finRange j)
            let bv : Fin m → Bool := fun j => decide (pt j = 1)
            have hptbv : pt = boolVec (algPrime m) bv := by
              funext j
              rcases hallPt j with h0 | h1
              · have hne : (1 : ZMod (algPrime m)) ≠ 0 :=
                  zmod_one_ne_zero (algPrime_two_le m)
                simp [bv, boolVec, boolToZMod, h0, hne.symm]
              · simp [bv, boolVec, boolToZMod, h1]
            have hAbv : A m pt = boolToZMod (algPrime m) (O m bv) := by
              rw [hAO, hptbv]; exact affineExt_agrees_on_boolean_cube O m bv
            have hObv : boolOracleAsAlg O m pt = boolToZMod (algPrime m) (O m bv) := by
              simp only [boolOracleAsAlg, hall, ↓reduceIte, bv]
            rw [hAbv, hObv]
            have hp2 := algPrime_two_le m
            have _inst1 : Fact (1 < algPrime m) := ⟨Nat.lt_of_lt_of_le (by decide) hp2⟩
            cases O m bv <;> simp [boolToZMod, ZMod.val_one]
          · have hallF : ((List.finRange m).all fun j => decide (pt j = 0 ∨ pt j = 1)) = false :=
              Bool.eq_false_iff.mpr hall
            rw [hallF]
            dsimp only [pt] at hallF
            simp only [boolOracleAsAlg, hallF, Bool.false_eq_true, ↓reduceIte, ne_eq]
            have _instNZ : NeZero (algPrime m) := ⟨Nat.ne_of_gt (algPrime_pos m)⟩
            exact (ZMod.val_zero : (0 : ZMod (algPrime m)).val = 0).symm
        · rw [list_getD_append_lt _ _ (by simp only [List.length_append, hlenCa]; omega),
            list_getD_append_lt accCa _ (by rw [hlenCa]; omega), hprefCa i hi]
    | input i => exact ⟨by
        simp [compileBoolGate, remapAlgGate, evalAlgGates, evalAlgGate, List.getD],
        fun j hj => by simp [compileBoolGate, evalAlgGates, List.getD, List.getElem?_append_left hj]⟩
    | constBit b => exact ⟨by
        simp [compileBoolGate, remapAlgGate, evalAlgGates, evalAlgGate, List.getD],
        fun j hj => by simp [compileBoolGate, evalAlgGates, List.getD, List.getElem?_append_left hj]⟩
    | notGate a => exact ⟨by
        simp only [AlgGate.WellFormed] at hgf
        simp only [compileBoolGate, remapAlgGate, evalAlgGates, evalAlgGate]
        rw [list_getD_append_self, hag a hgf],
        fun j hj => by simp [compileBoolGate, evalAlgGates, List.getD, List.getElem?_append_left hj]⟩
    | andGate a b => exact ⟨by
        simp only [AlgGate.WellFormed] at hgf
        simp only [compileBoolGate, remapAlgGate, evalAlgGates, evalAlgGate]
        rw [list_getD_append_self, hag a hgf.1, hag b hgf.2],
        fun j hj => by simp [compileBoolGate, evalAlgGates, List.getD, List.getElem?_append_left hj]⟩
    | orGate a b => exact ⟨by
        simp only [AlgGate.WellFormed] at hgf
        simp only [compileBoolGate, remapAlgGate, evalAlgGates, evalAlgGate]
        rw [list_getD_append_self, hag a hgf.1, hag b hgf.2],
        fun j hj => by simp [compileBoolGate, evalAlgGates, List.getD, List.getElem?_append_left hj]⟩
    | addMod m a b => exact ⟨by
        simp only [AlgGate.WellFormed] at hgf
        simp only [compileBoolGate, remapAlgGate, evalAlgGates, evalAlgGate]
        rw [list_getD_append_self, hag a hgf.1, hag b hgf.2],
        fun j hj => by simp [compileBoolGate, evalAlgGates, List.getD, List.getElem?_append_left hj]⟩
    | subMod m a b => exact ⟨by
        simp only [AlgGate.WellFormed] at hgf
        simp only [compileBoolGate, remapAlgGate, evalAlgGates, evalAlgGate]
        rw [list_getD_append_self, hag a hgf.1, hag b hgf.2],
        fun j hj => by simp [compileBoolGate, evalAlgGates, List.getD, List.getElem?_append_left hj]⟩
    | mulMod m a b => exact ⟨by
        simp only [AlgGate.WellFormed] at hgf
        simp only [compileBoolGate, remapAlgGate, evalAlgGates, evalAlgGate]
        rw [list_getD_append_self, hag a hgf.1, hag b hgf.2],
        fun j hj => by simp [compileBoolGate, evalAlgGates, List.getD, List.getElem?_append_left hj]⟩
    | eqGate a b => exact ⟨by
        simp only [AlgGate.WellFormed] at hgf
        simp only [compileBoolGate, remapAlgGate, evalAlgGates, evalAlgGate]
        rw [list_getD_append_self, hag a hgf.1, hag b hgf.2],
        fun j hj => by simp [compileBoolGate, evalAlgGates, List.getD, List.getElem?_append_left hj]⟩
    | bitGate a k => exact ⟨by
        simp only [AlgGate.WellFormed] at hgf
        simp only [compileBoolGate, remapAlgGate, evalAlgGates, evalAlgGate]
        rw [list_getD_append_self, hag a hgf],
        fun j hj => by simp [compileBoolGate, evalAlgGates, List.getD, List.getElem?_append_left hj]⟩
  have hind : ∀ (gs : List AlgGate) (gsA gsO : List AlgGate) (accA accO : List Nat)
      (wireMap : List Nat),
      accA = evalAlgGates A x gsA [] →
      accO = evalAlgGates (boolOracleAsAlg O) x gsO [] →
      wireMap.length = accO.length →
      (∀ idx, idx < wireMap.length → wireMap.getD idx 0 < accA.length) →
      (∀ idx, idx < accO.length → accA.getD (wireMap.getD idx 0) 0 = accO.getD idx 0) →
      (∀ idx (hidx : idx < gs.length), (gs[idx]'hidx).WellFormed n (accO.length + idx)) →
      let cgs := compileBoolGates gs gsA wireMap
      let valsA := evalAlgGates A x cgs.1 []
      let valsO := evalAlgGates (boolOracleAsAlg O) x (gsO ++ gs) []
      cgs.2.length = valsO.length ∧
      ∀ idx, idx < valsO.length → valsA.getD (cgs.2.getD idx 0) 0 = valsO.getD idx 0 := by
    intro gs
    induction gs with
    | nil =>
        intro gsA gsO accA accO wireMap hAeq hOeq hlen _ hag _
        simp only [compileBoolGates, List.append_nil]
        rw [← hAeq, ← hOeq]
        exact ⟨hlen, hag⟩
    | cons g gs ih =>
        intro gsA gsO accA accO wireMap hAeq hOeq hlen hmap hag hgs
        have hlenA : accA.length = gsA.length := by
          rw [hAeq, evalAlgGates_length]; simp
        have hgf : g.WellFormed n accO.length :=
          (hgs 0 (by simp) : AlgGate.WellFormed n (accO.length + 0) g)
        have hs := hstep g accA accO wireMap hlen hgf hmap hag
        set cg := compileBoolGate wireMap accA.length g
        have hgp := compileBoolGate_props wireMap accA.length g (by rwa [hlen]) hmap
        set accA' := evalAlgGates A x cg.1 accA
        set accO' := accO ++ [evalAlgGate (boolOracleAsAlg O) x accO g]
        have hAeq' : accA' = evalAlgGates A x (gsA ++ cg.1) [] := by
          rw [evalAlgGates_append, ← hAeq]
        have hOeq' : accO' = evalAlgGates (boolOracleAsAlg O) x (gsO ++ [g]) [] := by
          rw [evalAlgGates_append, ← hOeq]; rfl
        have hlen' : (wireMap ++ [cg.2]).length = accO'.length := by
          simp [accO', hlen]
        have hmap' : ∀ idx, idx < (wireMap ++ [cg.2]).length →
            (wireMap ++ [cg.2]).getD idx 0 < accA'.length := by
          intro idx hidx
          rw [evalAlgGates_length]
          simp only [List.length_append, List.length_singleton] at hidx
          by_cases hlt : idx < wireMap.length
          · simp only [List.getD, List.getElem?_append_left hlt]
            exact Nat.lt_of_lt_of_le (hmap idx hlt) (by omega)
          · have heq : idx = wireMap.length := by omega
            subst heq
            simp only [List.getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact hgp.1
        have hag' : ∀ idx, idx < accO'.length →
            accA'.getD ((wireMap ++ [cg.2]).getD idx 0) 0 = accO'.getD idx 0 := by
          intro idx hidx
          simp only [accO', List.length_append, List.length_singleton] at hidx
          by_cases hlt : idx < accO.length
          · have hltw : idx < wireMap.length := by omega
            have hwm : (wireMap ++ [cg.2]).getD idx 0 = wireMap.getD idx 0 := by
              simp only [List.getD, List.getElem?_append_left hltw]
            have ho' : accO'.getD idx 0 = accO.getD idx 0 := by
              simp only [accO', List.getD, List.getElem?_append_left hlt]
            rw [hwm, ho']
            have hltA := hmap idx hltw
            dsimp only [accA', cg] at hs ⊢
            rw [hs.2 (wireMap.getD idx 0) hltA]
            exact hag idx hlt
          · have heq : idx = accO.length := by omega
            subst heq
            have hwm : (wireMap ++ [cg.2]).getD accO.length 0 = cg.2 := by
              simp only [List.getD, List.getElem?_append_right (by omega : wireMap.length ≤ accO.length),
                hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have ho' : accO'.getD accO.length 0 = evalAlgGate (boolOracleAsAlg O) x accO g := by
              simp only [accO', List.getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hwm, ho']
            exact hs.1
        have hgs' : ∀ idx (hidx : idx < gs.length),
            (gs[idx]'hidx).WellFormed n (accO'.length + idx) := by
          intro idx hidx
          have hw : (gs[idx]'hidx).WellFormed n (accO.length + (idx + 1)) :=
            hgs (idx + 1) (by simp; omega)
          have heq : accO'.length + idx = accO.length + (idx + 1) := by
            simp [accO']; omega
          rwa [← heq] at hw
        have hrec := ih (gsA ++ cg.1) (gsO ++ [g]) accA' accO' (wireMap ++ [cg.2])
          hAeq' hOeq' hlen' hmap' hag' hgs'
        simpa [compileBoolGates, cg, hlenA, List.append_assoc] using hrec
  have hmain := hind C.gates [] [] [] [] [] rfl rfl rfl (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun idx hidx => by simpa using hC.2 idx hidx)
  simp only [evalAlgCircuit, filterBoolQueryCircuit]
  have hout : C.output < (evalAlgGates (boolOracleAsAlg O) x C.gates []).length := by
    rw [evalAlgGates_length]; simpa using hC.1
  exact congrArg (fun b => decide (b ≠ 0)) (hmain.2 C.output hout)

/-- **Boolean-Query Circuits Embed into Symmetric Affine Circuits (`inAlgPPoly_bool_subseteq_inSymPPoly`):**
Every language in `P^O/poly` (`InAlgPPoly (boolOracleAsAlg O) L`) belongs to `P^A/poly`
(`InSymPPoly A L`) for any affine extension `A` (`IsAffineOracle A`) whose Boolean trace
is `O = extractBoolOracle A`. -/
theorem inAlgPPoly_bool_subseteq_inSymPPoly {A : AlgOracle} (hA : IsAffineOracle A)
    {L : List Bool → Bool} (h : InAlgPPoly (boolOracleAsAlg (extractBoolOracle A)) L) :
    InSymPPoly A L := by
  rcases h with ⟨c, d, hC⟩
  refine ⟨10 * (c * c), 2 * d, fun n => ?_⟩
  rcases hC n with ⟨C, hwf, hsz, hev⟩
  refine ⟨filterBoolQueryCircuit C, filterBoolQueryCircuit_wellFormed hwf, ?_, fun x => ?_⟩
  · exact le_trans (filterBoolQueryCircuit_size_le hwf) (by
      calc 10 * (C.size * C.size)
          ≤ 10 * (c * (n + 2) ^ d * (c * (n + 2) ^ d)) :=
            Nat.mul_le_mul_left 10 (Nat.mul_le_mul hsz hsz)
        _ = 10 * (c * c) * (n + 2) ^ (2 * d) := by ring)
  · rw [filterBoolQueryCircuit_eval hwf hA x, hev x]

/-! ## Section 4: Circuit-Level and Abstract Symmetric Subsumption

Any oracle-relativized class `C : AlgOracle → (List Bool → Bool) → Prop` that respects
Boolean-query simulation (`∀ A, IsAffineOracle A → C (boolOracleAsAlg (extractBoolOracle A)) ⊆ C A`)
projects both Aaronson–Wigderson asymmetric inclusions `C^{boolOracleAsAlg O} ⊆ D^{affineExt O}`
and asymmetric separations `C^{boolOracleAsAlg O} ⊄ D^{affineExt O}` cleanly onto single-oracle
symmetric statements `∀ A, IsAffineOracle A → C A ⊆ D A` and `∃ A, IsAffineOracle A ∧ ¬ C A ⊆ D A`.
At the same time, every non-trivial Boolean oracle `boolOracleAsAlg O` fails `IsAffineOracle`,
explaining why non-algebrizing Boolean relativizations need not transfer to affine extensions.
In this core module we prove this projection abstractly and concretely for `InSymPPoly`;
`PNP.AffineOracleMachines` extends it to `InSymP`, `InSymNP`, and `InSymCoNP`. -/

/-- Predicate capturing classes that allow Boolean-query simulation inside any affine extension. -/
def SupportsBoolQuerySim (C : AlgOracle → (List Bool → Bool) → Prop) : Prop :=
  ∀ (A : AlgOracle) (L : List Bool → Bool),
    IsAffineOracle A → C (boolOracleAsAlg (extractBoolOracle A)) L → C A L

/-- `InSymPPoly` satisfies `SupportsBoolQuerySim` via `filterBoolQueryCircuit`. -/
theorem inSymPPoly_supportsBoolQuerySim : SupportsBoolQuerySim InSymPPoly :=
  fun _ _ hA h => inAlgPPoly_bool_subseteq_inSymPPoly hA h

/-- **Abstract & Circuit Symmetric Subsumption (`affine_relativization_subsumes_bgs_and_aw_circuits`):**
1. **Unique Affine Extension Equivalence:** A single `AlgOracle` `A` is affine iff
   `A = affineExt (extractBoolOracle A)` (`affineOracle_eq_affineExt`).
2. **Symmetric Inclusion Implies Asymmetric AW Inclusion:** For any class `C` supporting
   Boolean-query simulation (`SupportsBoolQuerySim C`) and any class `D`, if
   `∀ A, IsAffineOracle A → ∀ L, C A L → D A L`, then for every Boolean oracle `O`,
   `∀ L, C (boolOracleAsAlg O) L → D (affineExt O) L`.
3. **Asymmetric AW Separation Implies Symmetric Separation:** Contrapositively, if there
   exists a Boolean oracle `O` and language `L` with `C (boolOracleAsAlg O) L` and
   `¬ D (affineExt O) L`, then `∃ A, IsAffineOracle A ∧ ∃ L, C A L ∧ ¬ D A L`.
4. **Concrete `P^A/poly` Projection & Non-Affineness of BGS Boolean Embeddings:**
   Applies parts (2)–(3) directly to `D = InSymPPoly`, while `boolOracleAsAlg O` is
   never affine on positive lengths whenever `O` accepts at least one Boolean point. -/
theorem affine_relativization_subsumes_bgs_and_aw_circuits :
    (∀ A : AlgOracle, IsAffineOracle A ↔ A = affineExt (extractBoolOracle A)) ∧
    (∀ (C D : AlgOracle → (List Bool → Bool) → Prop),
      SupportsBoolQuerySim C →
      (∀ A, IsAffineOracle A → ∀ L, C A L → D A L) →
      (∀ O : BooleanOracle, ∀ L, C (boolOracleAsAlg O) L → D (affineExt O) L)) ∧
    (∀ (C D : AlgOracle → (List Bool → Bool) → Prop),
      SupportsBoolQuerySim C →
      (∃ (O : BooleanOracle) (L : List Bool → Bool),
        C (boolOracleAsAlg O) L ∧ ¬ D (affineExt O) L) →
      (∃ (A : AlgOracle), IsAffineOracle A ∧ ∃ L, C A L ∧ ¬ D A L)) ∧
    (∀ O : BooleanOracle, ∀ L : List Bool → Bool,
      InAlgPPoly (boolOracleAsAlg O) L → InSymPPoly (affineExt O) L) ∧
    (∀ (O : BooleanOracle) (m : Nat) (b : Fin (m + 1) → Bool),
      O (m + 1) b = true → ¬ IsAffineOracle (boolOracleAsAlg O)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A
    refine ⟨affineOracle_eq_affineExt, fun hEq => ?_⟩
    rw [hEq]
    exact affineExt_isAffineOracle (extractBoolOracle A)
  · intro C D hSim hSym O L hC
    have hA : IsAffineOracle (affineExt O) := affineExt_isAffineOracle O
    have hExt : extractBoolOracle (affineExt O) = O := extractBoolOracle_affineExt O
    have hC' : C (boolOracleAsAlg (extractBoolOracle (affineExt O))) L := by rwa [hExt]
    exact hSym (affineExt O) hA L (hSim (affineExt O) L hA hC')
  · intro C D hSim ⟨O, L, hCO, hnD⟩
    have hA : IsAffineOracle (affineExt O) := affineExt_isAffineOracle O
    have hExt : extractBoolOracle (affineExt O) = O := extractBoolOracle_affineExt O
    refine ⟨affineExt O, hA, L, ?_, hnD⟩
    have hC' : C (boolOracleAsAlg (extractBoolOracle (affineExt O))) L := by rwa [hExt]
    exact hSim (affineExt O) L hA hC'
  · intro O L hL
    have hA : IsAffineOracle (affineExt O) := affineExt_isAffineOracle O
    have hExt : extractBoolOracle (affineExt O) = O := extractBoolOracle_affineExt O
    apply inAlgPPoly_bool_subseteq_inSymPPoly hA
    rwa [hExt]
  · intro O m b hb
    exact boolOracleAsAlg_not_isAffineOracle O ⟨m, b, hb⟩

end PNP.AffineRelativizationCore
