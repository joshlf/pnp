/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TardosBUVDPFingerprintingCore
import PNP.UV11NC0SyntheticDataHardnessCore
import PNP.ALMMRamseyPrivatePACLittlestoneCore
import PNP.BLMPrivatePACStableHistCore
import PNP.GLWGVToNC0AvoidCore
import PNP.RWZDemiBitsAvoidAndAPC1Core
import PNP.RamseyBoundedArithAndTFNP
import PNP.AC0ParityLowerBound
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Privacy, Learning, Ramsey, & Range-Avoidance Unified Atlas (`PNP.PrivacyLearningRamseyAvoidAtlas`)

This synthesis atlas imports zero Mathlib modules directly; it unites four approximate-DP
and private-PAC core modules (`PNP.TardosBUVDPFingerprintingCore`,
`PNP.UV11NC0SyntheticDataHardnessCore`, `PNP.ALMMRamseyPrivatePACLittlestoneCore`,
`PNP.BLMPrivatePACStableHistCore`) with five existing cross-trunk lower-bound, range-avoidance,
bounded-arithmetic, and barrier modules (`PNP.GLWGVToNC0AvoidCore`,
`PNP.RWZDemiBitsAvoidAndAPC1Core`, `PNP.RamseyBoundedArithAndTFNP`, `PNP.AC0ParityLowerBound`,
`PNP.NaturalProofsBarrier`, and `PNP.GrandBarrierSynthesis`):

1. **`SQdim` ≠ Circuit Lower Bounds & `TC⁰` Smooth-Boosting Guardrail (Section 1):**
   - Formalizes binary Walsh characters `walshChar S x = (-1)^⟨S,x⟩`, proves exact orthogonality
     over `{0,1}^n` (`walsh_orthogonality`), Bessel's inequality (`bessel_walsh_bound`), and
     the exponential statistical-query dimension lower bound `SQdim(PARITY) ≥ 2^n`
     (`sqdim_parity_lower_bound_walsh`), alongside a choice-free `decide` witness at `n = 3`
     (`parity_orthogonality_n3_decide`).
   - Bridges directly to `AC0ParityLowerBound.parityWord_inP` (`PARITY ∈ P ∩ AC⁰[2]`, proving
     exponential `SQdim` does **not** yield general circuit lower bounds) and formalizes
     `TC⁰` majority aggregation `majorityVote` (`majorityVote_error_le_two_avg`), recording that
     smooth boosting into `MAJ_T` enters `TC⁰` and escapes `AC⁰` (`parity_not_in_AC0`), which
     meets Razborov–Rudich natural proofs (`rsApproxProp_shallow_prf_barrier`).
2. **Cross-Trunk Structural Bridges & Conditional Hygiene (Section 2):**
   - `bridge_uv11_glw_avoid`: `BUV '14/'18` + `HU '14`/`SU '15/'16` + `UV '11` `NC⁰_4`
     hardness bridged to `GLWGVToNC0AvoidCore` (`NC⁰_2` collapse vs. `NC⁰_4` non-affine
     `quad4Gate` rank-3 avoidance), keeping `UV '11` strictly under `uv11_conditional_guardrail`.
   - `bridge_rwz_demibits_and_apc1`: `RWZDemiBitsAvoidAndAPC1Core` `LPN`/`AVOID` duality,
     `PV₁ ⊊ APC₁`, and `dWPHP`/`AVOID` (`Σ₂ᵇ`) vs. `sWPHP`/`LossyCode` (`TFNP`) disambiguation.
   - `bridge_almm_ramsey_tfnp`: `ALMM '19` ↔ `BLM '20` finite-Littlestone equivalence linked to
     `RamseyBoundedArithAndTFNP` (`succinctRamsey_total` in `TFNP`, `queryRamsey_not_reducible_to_pls`).
   - Two cleanly separated capstones: unconditional `privacy_learning_ramsey_avoid_unconditional_atlas`
     and `[Entailment.Consistent Peano]`-parameterized `privacy_learning_ramsey_avoid_grand_atlas`.

## Attribution & Prior Art

- Credits `https://github.com/cslib-community/cslib-frontier` (`Privacy/DifferentialPrivacy/*`,
  `StatisticalQuery/VStat.lean`, `Littlestone.lean`, `RangeAvoidance/*`, and
  `LWENormalSearchToDecisionAndLPN.lean`) for pure-DP packing, stateless SQ, online Littlestone,
  and algebraic `LPN` libraries disjoint from these approximate-DP and cross-trunk theorems.
- Literature: Kearns (*J. ACM* '98), Blum–Furst–Jackson–Kearns–Mansour–Rudich (*STOC '94*),
  Razborov–Rudich (*JCSS* '97), Tardos (*J. ACM* '08), Ullman–Vadhan (*TCC '11*),
  Bun–Ullman–Vadhan (*SICOMP* '18), Hardt–Ullman (*FOCS '14*), Steinke–Ullman (*ITA '16*),
  Alon–Livni–Malliaris–Moran (*STOC '19*), and Bun–Livni–Moran (*FOCS '20*).
-/

namespace PNP.PrivacyLearningRamseyAvoidAtlas

open PNP
open PNP.ResXorLinearAlgebraCore
open PNP.GLWGVToNC0AvoidCore
open PNP.TardosBUVDPFingerprintingCore
open PNP.UV11NC0SyntheticDataHardnessCore
open PNP.ALMMRamseyPrivatePACLittlestoneCore
open PNP.BLMPrivatePACStableHistCore
open PNP.PV1BoundedArithmetic
open PNP.APC1ApproxCounting
open PNP.PropositionalRamseyCore
open PNP.ConstructiveKarpLipton
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Walsh Orthogonality, `SQdim(PARITY) = 2^n`, & `TC⁰` Boosting Guardrail -/

/-- Signed Walsh parity character `χ_S(x) = (-1)^⟨S, x⟩ ∈ {+1, -1}` over `𝔽₂^n`. -/
def walshChar {n : Nat} (S x : F2Vec n) : ℚ :=
  if f2Dot S x then -1 else 1

/-- Every Walsh character squares to `1` pointwise. -/
theorem walshChar_sq {n : Nat} (S x : F2Vec n) : walshChar S x * walshChar S x = 1 := by
  dsimp only [walshChar]; cases f2Dot S x <;> norm_num

/-- Product of Walsh characters adds their frequency masks in `𝔽₂^n`. -/
theorem walshChar_mul {n : Nat} (S T x : F2Vec n) :
    walshChar S x * walshChar T x = walshChar (f2Add S T) x := by
  dsimp only [walshChar]; rw [f2Dot_add_left]
  cases f2Dot S x <;> cases f2Dot T x <;> norm_num

private theorem f2Dot_succ {n : Nat} (U : F2Vec (n + 1)) (b : Bool) (f : F2Vec n) :
    f2Dot U (Fin.cases b f) = xor (U 0 && b) (f2Dot (fun i => U i.succ) f) := by
  dsimp only [f2Dot]
  rw [List.finRange_succ, List.foldr_cons]
  simp only [Fin.cases_zero, List.foldr_map, Fin.cases_succ]

private theorem allF2Vecs_succ (n : Nat) :
    allF2Vecs (n + 1) =
      (allF2Vecs n).map (Fin.cases (motive := fun _ => Bool) false) ++
      (allF2Vecs n).map (Fin.cases (motive := fun _ => Bool) true) := by
  dsimp only [allF2Vecs, TreeCPDensityCore.allFinFuns]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem allF2Vecs_length_pow (n : Nat) : (allF2Vecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [allF2Vecs_succ, List.length_append, List.length_map, List.length_map, ih,
        Nat.pow_succ]; omega

/-- Exact character sum over `𝔽₂^n`: `∑_x χ_U(x) = 2^n` when `U = 0^n`, and `0` otherwise. -/
theorem walsh_sum_eq (n : Nat) (U : F2Vec n) :
    ratSum (allF2Vecs n) (walshChar U) = if U = f2Zero n then (2 ^ n : ℚ) else 0 := by
  induction n with
  | zero =>
      have hU : U = f2Zero 0 := funext fun i => Fin.elim0 i
      rw [hU]
      simp only [↓reduceIte, pow_zero]
      dsimp only [allF2Vecs, TreeCPDensityCore.allFinFuns]
      rw [ratSum_cons, ratSum_nil, add_zero]
      dsimp only [walshChar, f2Dot]; simp
  | succ n ih =>
      rw [allF2Vecs_succ, ratSum_append, ratSum_map, ratSum_map]
      let U' : F2Vec n := fun i => U i.succ
      have hF : ratSum (allF2Vecs n) (fun f => walshChar U (Fin.cases false f)) =
          ratSum (allF2Vecs n) (walshChar U') :=
        ratSum_congr fun f _ => by
          dsimp only [walshChar]; rw [f2Dot_succ]; simp [U']
      have hT : ratSum (allF2Vecs n) (fun f => walshChar U (Fin.cases true f)) =
          if U 0 then -ratSum (allF2Vecs n) (walshChar U')
          else ratSum (allF2Vecs n) (walshChar U') := by
        cases hU0 : U 0
        · refine ratSum_congr fun f _ => ?_
          dsimp only [walshChar]; rw [f2Dot_succ, hU0]; simp [U']
        · rw [← ratSum_neg]
          refine ratSum_congr fun f _ => ?_
          dsimp only [walshChar]; rw [f2Dot_succ, hU0]
          cases f2Dot U' f <;> rfl
      change ratSum (allF2Vecs n) (fun f => walshChar U (Fin.cases false f)) +
          ratSum (allF2Vecs n) (fun f => walshChar U (Fin.cases true f)) = _
      rw [hF, hT]
      cases hU0 : U 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hU' : U' = f2Zero n
        · have hUz : U = f2Zero (n + 1) := by
            funext i; cases i using Fin.cases with
            | zero => exact hU0
            | succ j => exact congrFun hU' j
          rw [ih U']
          simp only [hU', hUz, ↓reduceIte, pow_succ']; ring
        · have hUz : U ≠ f2Zero (n + 1) := fun h => hU' (funext fun j => congrFun h j.succ)
          rw [ih U']
          simp only [hU', hUz, ↓reduceIte]; ring
      · have hUz : U ≠ f2Zero (n + 1) := fun h => by
          have h0 := congrFun h 0; dsimp only [f2Zero] at h0; rw [hU0] at h0; cases h0
        simp only [↓reduceIte, hUz]; ring

/-- **Exact Walsh Orthogonality (`walsh_orthogonality`):**
For all masks `S, T : F2Vec n`, `∑_{x ∈ {0,1}^n} χ_S(x) χ_T(x) = 2^n` iff `S = T`, else `0`. -/
theorem walsh_orthogonality (n : Nat) (S T : F2Vec n) :
    ratSum (allF2Vecs n) (fun x => walshChar S x * walshChar T x) =
      if S = T then (2 ^ n : ℚ) else 0 := by
  have heq : f2Add S T = f2Zero n ↔ S = T := by
    constructor
    · intro h; funext i
      have hi := congrFun h i
      dsimp only [f2Add, f2Zero] at hi
      cases hSi : S i <;> cases hTi : T i <;> simp_all
    · rintro rfl; exact f2Add_self S
  have h1 : ratSum (allF2Vecs n) (fun x => walshChar S x * walshChar T x) =
      ratSum (allF2Vecs n) (walshChar (f2Add S T)) :=
    ratSum_congr fun x _ => walshChar_mul S T x
  rw [h1, walsh_sum_eq]
  by_cases hST : S = T
  · have hz : f2Add S T = f2Zero n := heq.mpr hST
    rw [hz]; simp only [hST, ↓reduceIte]
  · have hnz : f2Add S T ≠ f2Zero n := mt heq.mp hST
    simp only [hnz, hST, ↓reduceIte]

private theorem walsh_list_orthog_sq {n : Nat} (T : List (F2Vec n)) (hnd : T.Nodup)
    (c : F2Vec n → ℚ) :
    ratSum (allF2Vecs n) (fun x => (ratSum T (fun S => c S * walshChar S x)) ^ 2) =
      (2 ^ n : ℚ) * ratSum T (fun S => (c S) ^ 2) := by
  induction T with
  | nil => simp [ratSum_const]
  | cons A R ih =>
      obtain ⟨hA_not, hR_nd⟩ := List.nodup_cons.mp hnd
      have hpt : ∀ x : F2Vec n,
          (ratSum (A :: R) (fun S => c S * walshChar S x)) ^ 2 =
            (c A) ^ 2 * (walshChar A x * walshChar A x) +
              (2 * c A * ratSum R (fun S => c S * (walshChar A x * walshChar S x)) +
                (ratSum R (fun S => c S * walshChar S x)) ^ 2) := fun x => by
        rw [ratSum_cons]
        have hmul : walshChar A x * ratSum R (fun S => c S * walshChar S x) =
            ratSum R (fun S => c S * (walshChar A x * walshChar S x)) := by
          rw [ratSum_mul_left]; exact ratSum_congr fun S _ => by ring
        rw [← hmul]; ring
      rw [ratSum_congr fun x _ => hpt x, ratSum_add, ratSum_add, ih hR_nd]
      have hAA : ratSum (allF2Vecs n) (fun x => (c A) ^ 2 * (walshChar A x * walshChar A x)) =
          (2 ^ n : ℚ) * (c A) ^ 2 := by
        rw [← ratSum_mul_left, walsh_orthogonality]
        simp only [↓reduceIte]; ring
      have hcross : ratSum (allF2Vecs n) (fun x =>
            2 * c A * ratSum R (fun S => c S * (walshChar A x * walshChar S x))) = 0 := by
        rw [← ratSum_mul_left, ratSum_comm]
        have hzero : ∀ S ∈ R,
            ratSum (allF2Vecs n) (fun x => c S * (walshChar A x * walshChar S x)) = 0 := fun S hS => by
          rw [← ratSum_mul_left, walsh_orthogonality]
          have hne : A ≠ S := fun h => hA_not (h ▸ hS)
          simp only [hne, ↓reduceIte, mul_zero]
        rw [ratSum_congr fun S hS => hzero S hS, ratSum_const, mul_zero, mul_zero]
      rw [hAA, hcross, zero_add, ratSum_cons, mul_add]

/-- **Bessel's Inequality & `SQdim(PARITY) = 2^n` Lower Bound (`bessel_walsh_bound`):**
For any rational function `g : F2Vec n → ℚ` with `|g x| ≤ 1` (e.g., an SQ oracle response)
and any duplicate-free list `T` of Walsh parity masks, the squared uniform correlations
`(𝔼_x[g(x) χ_S(x)])^2` sum to at most `1`. Consequently, at most `1 / α^2` parities can have
correlation `≥ α > 0` with `g`, forcing `≥ 2^n * α^2` queries for uniform `SQ` learning. -/
theorem bessel_walsh_bound (n : Nat) (g : F2Vec n → ℚ) (hg : ∀ x, |g x| ≤ 1)
    (T : List (F2Vec n)) (hnd : T.Nodup) :
    ratSum T (fun S => (ratSum (allF2Vecs n) (fun x => g x * walshChar S x) / (2 ^ n : ℚ)) ^ 2) ≤ 1 := by
  let corr : F2Vec n → ℚ := fun S =>
    ratSum (allF2Vecs n) (fun x => g x * walshChar S x) / (2 ^ n : ℚ)
  have h2n : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have hsq_nn : 0 ≤ ratSum (allF2Vecs n) (fun x =>
      (g x - ratSum T (fun S => corr S * walshChar S x)) ^ 2) :=
    ratSum_nonneg fun _ _ => sq_nonneg _
  have hexp : ratSum (allF2Vecs n) (fun x =>
        (g x - ratSum T (fun S => corr S * walshChar S x)) ^ 2) =
      ratSum (allF2Vecs n) (fun x => (g x) ^ 2) -
        (2 ^ n : ℚ) * ratSum T (fun S => (corr S) ^ 2) := by
    have hpt : ∀ x : F2Vec n,
        (g x - ratSum T (fun S => corr S * walshChar S x)) ^ 2 =
          (g x) ^ 2 - 2 * (g x * ratSum T (fun S => corr S * walshChar S x)) +
            (ratSum T (fun S => corr S * walshChar S x)) ^ 2 := fun _ => by ring
    rw [ratSum_congr fun x _ => hpt x, ratSum_add, ratSum_sub, walsh_list_orthog_sq T hnd corr]
    have hmid : ratSum (allF2Vecs n) (fun x =>
          2 * (g x * ratSum T (fun S => corr S * walshChar S x))) =
        2 * (2 ^ n : ℚ) * ratSum T (fun S => (corr S) ^ 2) := by
      rw [← ratSum_mul_left]
      have hcomm : ratSum (allF2Vecs n) (fun x => g x * ratSum T (fun S => corr S * walshChar S x)) =
          ratSum T (fun S => corr S * ratSum (allF2Vecs n) (fun x => g x * walshChar S x)) := by
        have h1 : ratSum (allF2Vecs n) (fun x => g x * ratSum T (fun S => corr S * walshChar S x)) =
            ratSum (allF2Vecs n) (fun x => ratSum T (fun S => corr S * (g x * walshChar S x))) := by
          refine ratSum_congr fun x _ => ?_
          rw [ratSum_mul_left]
          exact ratSum_congr fun S _ => by ring
        rw [h1, ratSum_comm]
        exact ratSum_congr fun S _ => (ratSum_mul_left (allF2Vecs n) (corr S) _).symm
      rw [hcomm]
      have hterm : ratSum T (fun S => corr S * ratSum (allF2Vecs n) (fun x => g x * walshChar S x)) =
          (2 ^ n : ℚ) * ratSum T (fun S => (corr S) ^ 2) := by
        rw [ratSum_mul_left]
        refine ratSum_congr fun S _ => ?_
        have hdef : ratSum (allF2Vecs n) (fun x => g x * walshChar S x) = (2 ^ n : ℚ) * corr S := by
          dsimp only [corr]; field_simp [ne_of_gt h2n]
        rw [hdef]; ring
      rw [hterm]; ring
    rw [hmid]; ring
  have hg_bd : ratSum (allF2Vecs n) (fun x => (g x) ^ 2) ≤ (2 ^ n : ℚ) := by
    have h1 : ratSum (allF2Vecs n) (fun x => (g x) ^ 2) ≤ ratSum (allF2Vecs n) (fun _ => (1 : ℚ)) :=
      ratSum_le_ratSum fun x _ => by nlinarith [abs_le.mp (hg x)]
    have hlen : ratSum (allF2Vecs n) (fun _ => (1 : ℚ)) = (2 ^ n : ℚ) := by
      rw [ratSum_const, allF2Vecs_length_pow]; push_cast; ring
    linarith
  rw [hexp] at hsq_nn
  have hmul : (2 ^ n : ℚ) * ratSum T (fun S => (corr S) ^ 2) ≤ (2 ^ n : ℚ) * 1 := by linarith
  exact le_of_mul_le_mul_left hmul h2n

/-- **`SQdim(PARITY) ≥ 2^n` Over `{0,1}^n` (`sqdim_parity_lower_bound_walsh`):**
1. There exist `2^n` pairwise distinct Boolean functions `f_S(x) = ⟨S, x⟩` (`S ∈ allF2Vecs n`)
   whose signed versions `χ_S` have exact pairwise uniform correlation `0` (`|𝔼[χ_S χ_T]| = 0`).
2. Any bounded SQ oracle response `g` (`|g| ≤ 1`) correlates `≥ α > 0` with at most `1 / α^2`
   distinct parity masks `S ∈ T` (forcing `≥ 2^n * α^2` statistical queries). -/
theorem sqdim_parity_lower_bound_walsh (n : Nat) :
    ((allF2Vecs n).Nodup ∧ (allF2Vecs n).length = 2 ^ n ∧
      (∀ S T : F2Vec n, f2Dot S = f2Dot T → S = T) ∧
      (∀ S T : F2Vec n, S ≠ T →
        ratSum (allF2Vecs n) (fun x => walshChar S x * walshChar T x) / (2 ^ n : ℚ) = 0)) ∧
    (∀ (g : F2Vec n → ℚ), (∀ x, |g x| ≤ 1) →
      ∀ (T : List (F2Vec n)), T.Nodup → ∀ α : ℚ, 0 < α →
      (∀ S ∈ T, α ≤ |ratSum (allF2Vecs n) (fun x => g x * walshChar S x) / (2 ^ n : ℚ)|) →
      (T.length : ℚ) * α ^ 2 ≤ 1) := by
  have hinj : ∀ S T : F2Vec n, f2Dot S = f2Dot T → S = T := fun S T hdot => by
    funext i
    have hi := congrFun hdot (f2Unit n i)
    have hsym : ∀ U : F2Vec n, f2Dot U (f2Unit n i) = U i := fun U => by
      have hcomm : f2Dot U (f2Unit n i) = f2Dot (f2Unit n i) U := by
        dsimp only [f2Dot]
        congr 1; funext j acc; rw [Bool.and_comm]
      rw [hcomm, f2Dot_unit_left]
    rw [hsym S, hsym T] at hi
    exact hi
  refine ⟨⟨allF2Vecs_nodup n, allF2Vecs_length_pow n, hinj, fun S T hne => by
    rw [walsh_orthogonality]; simp only [hne, ↓reduceIte]; norm_num⟩, ?_⟩
  intro g hg T hnd α hα hcorr
  have hb := bessel_walsh_bound n g hg T hnd
  have hsum : (T.length : ℚ) * α ^ 2 ≤
      ratSum T (fun S => (ratSum (allF2Vecs n) (fun x => g x * walshChar S x) / (2 ^ n : ℚ)) ^ 2) := by
    calc (T.length : ℚ) * α ^ 2 = ratSum T (fun _ => α ^ 2) := (ratSum_const T (α ^ 2)).symm
      _ ≤ _ := ratSum_le_ratSum fun S hS => by
            have h1 := hcorr S hS
            nlinarith [sq_abs (ratSum (allF2Vecs n) (fun x => g x * walshChar S x) / (2 ^ n : ℚ))]
  exact le_trans hsum hb

/-- Full-mask parity `f2Dot (fun _ => true) x` agrees identically with `AC0ParityLowerBound.parityWord`
on `List.ofFn x` for all `n` and `x : F2Vec n`. -/
theorem parityVec_eq_parityWord :
    ∀ {n : Nat} (x : F2Vec n),
      f2Dot (fun _ => true) x = AC0ParityLowerBound.parityWord (List.ofFn x)
  | 0, x => by rw [List.ofFn_zero]; rfl
  | n + 1, x => by
      have hx : x = Fin.cases (x 0) (fun i => x i.succ) := by
        funext i; cases i using Fin.cases <;> rfl
      conv_lhs => rw [hx, f2Dot_succ]
      rw [List.ofFn_succ, AC0ParityLowerBound.parityWord_cons,
        parityVec_eq_parityWord (fun i => x i.succ)]
      simp

private theorem list_filter_bipartition {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun a => !p a).length = l.length
  | [] => rfl
  | a :: l => by
      have ih := list_filter_bipartition p l
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
      · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega

private theorem dist_expect_congr {α : Type} (D : FinDist α) {X Y : α → ℚ}
    (h : ∀ a, X a = Y a) : D.expect X = D.expect Y :=
  ratSum_congr fun p _ => by rw [h p.1]

/-- **`TC⁰` Majority Gate (`majorityVote`):**
Computes the strict-majority `MAJ_T` threshold gate (`> T / 2` votes) over `T` hypotheses
`hs : Fin T → (F2Vec n → Bool)`. Note smooth boosting aggregates via `MAJ_T`, entering `TC⁰`. -/
def majorityVote {n T : Nat} (hs : Fin T → (F2Vec n → Bool)) (x : F2Vec n) : Bool :=
  decide (T < 2 * ((List.finRange T).filter fun j => hs j x).length)

/-- **`TC⁰` Majority Aggregation Error Bound (`majorityVote_error_le_two_avg`):**
If a `T`-tuple of hypotheses `hs` achieves average error `μ` under distribution `P` relative to
target `hstar`, then `majorityVote hs` incurs error `≤ 2 * μ` (`Markov` on disagreeing votes). -/
theorem majorityVote_error_le_two_avg {n T : Nat} (hT : 1 ≤ T) (P : FinDist (F2Vec n))
    (hstar : F2Vec n → Bool) (hs : Fin T → (F2Vec n → Bool)) :
    trueErr P hstar (majorityVote hs) ≤
      2 * (ratSum (List.finRange T) (fun j => trueErr P hstar (hs j)) / (T : ℚ)) := by
  have hT_pos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT
  have hpt : ∀ x : F2Vec n,
      (if (majorityVote hs x != hstar x) = true then (1 : ℚ) else 0) ≤
      2 / (T : ℚ) * ratSum (List.finRange T) (fun j => if (hs j x != hstar x) = true then 1 else 0) :=
    fun x => by
      by_cases herr : (majorityVote hs x != hstar x) = true
      · simp only [herr, ↓reduceIte]
        have hmaj : majorityVote hs x = !hstar x := by
          cases h1 : majorityVote hs x <;> cases h2 : hstar x <;> simp_all
        have hdis_len : T ≤ 2 * ((List.finRange T).filter fun j => hs j x != hstar x).length := by
          cases hb : hstar x
          · have hm : majorityVote hs x = true := by simp [hmaj, hb]
            have hlt : T < 2 * ((List.finRange T).filter fun j => hs j x).length := by
              simpa [majorityVote] using hm
            have hcongr : ((List.finRange T).filter fun j => hs j x != false) =
                (List.finRange T).filter fun j => hs j x := List.filter_congr fun j _ => by simp
            rw [hcongr]; omega
          · have hm : majorityVote hs x = false := by simp [hmaj, hb]
            have hle : 2 * ((List.finRange T).filter fun j => hs j x).length ≤ T := by
              have hnf : decide (T < 2 * ((List.finRange T).filter fun j => hs j x).length) = false := by
                simpa [majorityVote] using hm
              exact Nat.not_lt.mp (decide_eq_false_iff_not.mp hnf)
            have hbp := list_filter_bipartition (fun j => hs j x) (List.finRange T)
            rw [List.length_finRange] at hbp
            have hcongr : ((List.finRange T).filter fun j => hs j x != true) =
                (List.finRange T).filter fun j => !hs j x := List.filter_congr fun j _ => by simp
            rw [hcongr]; omega
        have hsum_eq : ratSum (List.finRange T) (fun j => if (hs j x != hstar x) = true then (1 : ℚ) else 0) =
            (((List.finRange T).filter fun j => hs j x != hstar x).length : ℚ) := by
          clear herr hmaj hdis_len
          suffices hgen : ∀ l : List (Fin T),
              ratSum l (fun j => if (hs j x != hstar x) = true then (1 : ℚ) else 0) =
                ((l.filter fun j => hs j x != hstar x).length : ℚ) from hgen (List.finRange T)
          intro l
          induction l with
          | nil => simp
          | cons j js ih =>
              rw [ratSum_cons, List.filter_cons, ih]
              cases hs j x != hstar x <;> simp [add_comm]
        rw [hsum_eq]
        have hq : (T : ℚ) ≤ 2 * (((List.finRange T).filter fun j => hs j x != hstar x).length : ℚ) := by
          exact_mod_cast hdis_len
        have hdiv : 1 ≤ 2 / (T : ℚ) * (((List.finRange T).filter fun j => hs j x != hstar x).length : ℚ) := by
          rw [show 2 / (T : ℚ) * (((List.finRange T).filter fun j => hs j x != hstar x).length : ℚ) =
              (2 * (((List.finRange T).filter fun j => hs j x != hstar x).length : ℚ)) / (T : ℚ) by ring]
          exact (one_le_div hT_pos).mpr hq
        exact hdiv
      · simp only [herr, Bool.false_eq_true, ↓reduceIte]
        exact mul_nonneg (by positivity) (ratSum_nonneg fun _ _ => by split <;> norm_num)
  have hexp_sum : ratSum (List.finRange T) (fun j => trueErr P hstar (hs j)) =
      P.expect (fun x => ratSum (List.finRange T) (fun j => if (hs j x != hstar x) = true then 1 else 0)) := by
    dsimp only [trueErr, FinDist.prob, FinDist.expect]
    rw [ratSum_comm (List.finRange T) P.weights _]
    refine ratSum_congr fun p _ => ?_
    rw [← ratSum_mul_left (List.finRange T) p.2 _]
    refine congrArg (p.2 * ·) (ratSum_congr fun j _ => ?_)
    by_cases h1 : hs j p.1 = true <;> by_cases h2 : hstar p.1 = true <;> simp [h1, h2]
  have hlhs_eq : trueErr P hstar (majorityVote hs) =
      P.expect (fun x => if (majorityVote hs x != hstar x) = true then (1 : ℚ) else 0) := by
    dsimp only [trueErr, FinDist.prob]
    exact dist_expect_congr P fun x => by
      by_cases h1 : majorityVote hs x = true <;> by_cases h2 : hstar x = true <;> simp [h1, h2]
  rw [hlhs_eq]
  calc P.expect (fun x => if (majorityVote hs x != hstar x) = true then (1 : ℚ) else 0)
      ≤ P.expect (fun x => 2 / (T : ℚ) *
          ratSum (List.finRange T) (fun j => if (hs j x != hstar x) = true then 1 else 0)) :=
        P.expect_le_expect fun p _ => hpt p.1
    _ = 2 / (T : ℚ) * P.expect (fun x =>
          ratSum (List.finRange T) (fun j => if (hs j x != hstar x) = true then 1 else 0)) := P.expect_smul _ _
    _ = 2 * (ratSum (List.finRange T) (fun j => trueErr P hstar (hs j)) / (T : ℚ)) := by
        rw [hexp_sum]; ring

/-- Integer-valued Walsh inner product on `𝔽₂^n` for fast choice-free kernel `decide` checks. -/
def walshDotInt (n : Nat) (S T : F2Vec n) : Int :=
  (allF2Vecs n).foldl (fun acc x => acc + if f2Dot S x == f2Dot T x then (1 : Int) else -1) 0

private theorem walshDotInt_cast (n : Nat) (S T : F2Vec n) :
    (walshDotInt n S T : ℚ) = ratSum (allF2Vecs n) (fun x => walshChar S x * walshChar T x) := by
  have hgen : ∀ (l : List (F2Vec n)) (init : Int),
      ((l.foldl (fun acc x => acc + if f2Dot S x == f2Dot T x then (1 : Int) else -1) init : Int) : ℚ) =
        (init : ℚ) + ratSum l (fun x => walshChar S x * walshChar T x) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, ratSum_cons, ih]
        have h1 : ((if f2Dot S x == f2Dot T x then (1 : Int) else -1 : Int) : ℚ) =
            walshChar S x * walshChar T x := by
          dsimp only [walshChar]; cases f2Dot S x <;> cases f2Dot T x <;> norm_num
        rw [Int.cast_add, h1]; ring
  have hs := hgen (allF2Vecs n) 0
  dsimp only [walshDotInt]
  simpa using hs

/-- Boolean vector equality over `Fin n`. -/
def funEqF2Vec {n : Nat} (S T : F2Vec n) : Bool :=
  (List.finRange n).all fun i => S i == T i

/-- Choice-free `decide` witness verifying full `8 × 8` Walsh orthogonality on `𝔽₂^3`:
all `64` pairs `(S, T)` satisfy `∑_x χ_S(x) χ_T(x) = 8` on the diagonal and `0` off-diagonal. -/
theorem parity_orthogonality_n3_decide :
    (allF2Vecs 3).all (fun S => (allF2Vecs 3).all (fun T =>
      decide (walshDotInt 3 S T = if funEqF2Vec S T then 8 else 0))) = true := by
  decide

/-! ## Section 2: Cross-Trunk Bridges & Unified Privacy–Learning–Ramsey–Avoidance Atlases -/

/-- **Bridge 1 (`bridge_uv11_glw_avoid`): Approximate-DP Fingerprinting, Adaptive SQ, `UV '11`
`NC⁰_4` Synthetic-Data Hardness, & `GLW '22` `NC⁰_2`/`NC⁰_4` Avoidance Boundary.**
Connects `buv_dp_marginal_sample_lower_bound` (`Tardos`/`BUV`), `hu_su_adaptive_sq_lower_bound`
(`HU`/`SU`), `uv11_conditional_guardrail` (`NC⁰_4` OWF + PRG assumption guard, NOT `P ≠ NP` or
`TFNP`), `uv11_glw_nc04_bridge` (`glwRank2BilinearNC04`), and `glw_gv_to_nc04_avoid_synthesis`
(`GV`, `NC⁰_2` collapse, non-affine 4-essential `quad4Gate`, rank-3 avoidance). -/
theorem bridge_uv11_glw_avoid :
    (∀ (n k : Nat), 1 ≤ n → 1 ≤ k → ∀ (E δ α : ℚ),
      1 ≤ E → δ * (128 * (n : ℚ)) ≤ 1 → 0 ≤ α → α ≤ 1 / 16 →
      ∀ (M : (Fin k → F2Vec n) → FinDist (Fin k → ℚ)),
      IsApproxDP M E δ →
      (∀ (X : Fin k → F2Vec n) (j : Fin k), (M X).expect (fun y => |clamp01 (y j) - colMean (X j)|) ≤ α) →
      (k : ℚ) ≤ 4194304 * E ^ 2 * max 1 (α * (n : ℚ)) ^ 2) ∧
    (∀ (n d k : Nat), 1 ≤ n → 1 ≤ k → ∀ (E δ α : ℚ),
      1 ≤ E → δ * (128 * (n : ℚ)) ≤ 1 → 0 ≤ α → α ≤ 1 / 16 →
      (∀ (Z : Fin n → F2Vec d) (qs : List (SQQuery d)),
        ∀ q ∈ qs, |empiricalSQ Z q - empiricalSQ Z q| ≤ α) ∧
      (∀ (C : AdaptiveSQCurator n k k), IsAdaptiveTranscriptDP C E δ →
        IsAdaptiveCuratorAccurate C α →
        (k : ℚ) ≤ 4194304 * E ^ 2 * max 1 (α * (n : ℚ)) ^ 2)) ∧
    (∀ {n m_syn k_vk k_msg k_sig m_out : Nat},
      1 ≤ n → 1 ≤ m_syn → 1 ≤ k_msg →
      ∀ (Ver : NC0Circuit 4 (k_vk + k_msg + k_sig) m_out) (vk : F2Vec k_vk)
      (validPair : F2Vec k_msg → FinDist (F2Vec k_sig)),
      (∀ msg p, p ∈ (validPair msg).weights → Ver.eval (pack3 vk msg p.1) = fun _ => true) →
      ∀ (E δ α γ_acc : ℚ), 1 ≤ E → 0 ≤ α →
      2 * ((k_vk : ℚ) + 161 * (m_out : ℚ)) * α ≤ 1 →
      ∀ (M : (Fin n → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)) →
        FinDist (Fin m_syn → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out))),
      IsRowApproxDP M E δ →
      (∀ X, (∀ i : Fin n, ∃ x : F2Vec (k_vk + k_msg + k_sig),
        (∀ s : Fin k_vk, x ⟨s.val, by omega⟩ = vk s) ∧ (Ver.eval x = fun _ => true) ∧
        X i = encodeNC04Row Ver x) →
        (M X).prob (fun Y => (allTwoWayQueries (uvRowWidth (k_vk + k_msg + k_sig) m_out)).any
          fun q => decide (α < |twoWayMarginal Y q - twoWayMarginal X q|)) ≤ γ_acc) →
      1 - γ_acc - (n : ℚ) * (E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ) ≤
        (finDistBind (uvDatasetSampler Ver vk validPair n) fun p =>
          finDistMap (fun Y => (p.1, Y)) (M p.2)).prob (fun pair =>
          decide (∃ r : Fin m_syn,
            (∀ i : Fin n, decodeUVMsg k_vk k_msg k_sig m_out (pair.2 r) ≠ pair.1 i) ∧
            Ver.eval (pack3 vk (decodeUVMsg k_vk k_msg k_sig m_out (pair.2 r))
              (decodeUVSig k_vk k_msg k_sig m_out (pair.2 r))) = fun _ => true))) ∧
    ((∀ {n m : Nat} (C : NC0Circuit 2 n m), n < m → IsAvoidNC0 C (solveNC02Avoid C)) ∧
      ((¬ ∃ (v : F2Vec 4) (c : Bool), ∀ b : F2Vec 4, quad4Gate b = xor (f2Dot v b) c) ∧
        (∀ i : Fin 4, ∃ b : F2Vec 4, quad4Gate b ≠ quad4Gate (f2Add b (f2Unit 4 i))) ∧
        IsAvoidNC0 (glwRank2BilinearNC04 5 5 (by decide)) concreteId5Vec) ∧
      (∀ (n m p q : Nat), 1 ≤ n → 1 ≤ m → ∀ (hq : 1 ≤ q)
        (X : Fin n → F2Vec (uvRowWidth (0 + 2 * (p + q) + 0) (p * q)))
        (Y : Fin m → F2Vec (uvRowWidth (0 + 2 * (p + q) + 0) (p * q))) {α : ℚ}, 0 ≤ α →
        (∀ i : Fin n, ∃ x : F2Vec (0 + 2 * (p + q) + 0),
          ((glwRank2BilinearNC04 p q hq).eval (fun t => x ⟨t.val, by omega⟩) = fun _ => true) ∧
          X i = encodeNC04Row (glwBilinearUVCircuit p q hq) x) →
        (∀ qry : TwoWayQuery (uvRowWidth (0 + 2 * (p + q) + 0) (p * q)),
          |twoWayMarginal Y qry - twoWayMarginal X qry| ≤ α) →
        (((List.finRange m).filter (fun i =>
          !isValidUVRow (glwBilinearUVCircuit p q hq) Fin.elim0 (Y i))).length : ℚ) / (m : ℚ) ≤
          161 * ((p * q : Nat) : ℚ) * α)) :=
  ⟨fun n k hn hk E δ α hE hδ hα0 hα16 M hdp hacc =>
      buv_dp_marginal_sample_lower_bound n k hn hk E δ α hE hδ hα0 hα16 M hdp hacc,
   fun n d k hn hk E δ α hE hδ hα0 hα16 =>
      stateless_vs_adaptive_sq_separation n d k hn hk E δ α hE hδ hα0 hα16,
   fun hn hm hk Ver vk vp hv E δ α γ hE hα ht M hdp hacc =>
      uv11_conditional_guardrail hn hm hk Ver vk vp hv E δ α γ hE hα ht M hdp hacc,
   ⟨glw_gv_to_nc04_avoid_synthesis.2.1,
    glw_gv_to_nc04_avoid_synthesis.2.2.2.1,
    uv11_glw_nc04_bridge⟩⟩

/-- **Bridge 2 (`bridge_rwz_demibits_and_apc1`): `RWZ` Demi-Bit / `LPN` Avoidance, `PV₁ ⊊ APC₁`,
& Strict `dWPHP`/`AVOID` (`Σ₂ᵇ`) vs. `sWPHP`/`LossyCode` (`TFNP`) Disambiguation.**
Packages `RWZDemiBitsAvoidAndAPC1Core.rwz_demibits_avoid_and_apc1_synthesis` alongside the explicit
`UV '11` degree-4 `NC⁰` local-PRG guardrail (`uv11_conditional_guardrail`), separating
cryptographic `NC⁰` synthetic-data hardness (`DNRRV` / `UV '11`) from `TFNP` (`LossyCode`/`sWPHP`)
and `Σ₂ᵇ` range avoidance (`dWPHP`/`AVOID`/`APC₁`). -/
theorem bridge_rwz_demibits_and_apc1 :
    (∀ {n m : Nat} (A : Fin m → F2Vec n) (t : Nat) (y : F2Vec m),
      ¬ RWZDemiBitsAvoidAndAPC1Core.lpnSparseRange A t y ↔
        GLWGVToNC0AvoidCore.IsGVAvoidWitness A (t + 1) y) ∧
    (∀ {α : Type} {m : Nat} (k : Nat) (G : α → F2Vec m) (D : F2Vec m → Bool),
      RWZDemiBitsAvoidAndAPC1Core.IsOneSidedDist G D →
      (∀ xs : Fin k → α, RWZDemiBitsAvoidAndAPC1Core.prodDist k D
        (RWZDemiBitsAvoidAndAPC1Core.prodGen k G xs) = true) ∧
      ((RWZDemiBitsAvoidAndAPC1Core.allProdVecs k m).filter
        (RWZDemiBitsAvoidAndAPC1Core.prodDist k D)).length =
          (RWZDemiBitsAvoidAndAPC1Core.acceptCount D) ^ k) ∧
    ((¬ PV1BoundedArithmetic.PV1SeqProof true [] [] PV1BoundedArithmetic.pv1RwphpBody) ∧
      PV1BoundedArithmetic.PV1APC1Proof [] [] PV1BoundedArithmetic.pv1RwphpBody) ∧
    (∀ {ctx : Nat} (I : WeakPigeonholeTFNPSubclasses.PV1LossyCodeInstance ctx),
      Nonempty (TFNPBoundedArithLattice.ManyOneReduces I.toSearchProblem I.toSWPHP.toSearchProblem) ∧
      Nonempty (TFNPBoundedArithLattice.ManyOneReduces I.toSearchProblem
        (WeakPigeonholeTFNPSubclasses.PV1PPLSInstance.mk
          (WeakPigeonholeTFNPSubclasses.trivialPLSInstance ctx)
          (WeakPigeonholeTFNPSubclasses.swphpToWeakPigeon I.toSWPHP)).toSearchProblem)) ∧
    HeytingRefutationLattice.PolyReduces
      AvoidAndIntuitionisticBounds.dwphpSearchProblem.toSearchProblem
      AvoidAndIntuitionisticBounds.avoidSearchProblem.toSearchProblem :=
  ⟨RWZDemiBitsAvoidAndAPC1Core.rwz_demibits_avoid_and_apc1_synthesis.1,
   RWZDemiBitsAvoidAndAPC1Core.rwz_demibits_avoid_and_apc1_synthesis.2.2.1,
   RWZDemiBitsAvoidAndAPC1Core.rwz_demibits_avoid_and_apc1_synthesis.2.2.2.2.2.1,
   RWZDemiBitsAvoidAndAPC1Core.dwphp_vs_swphp_lossyCode_disambiguation.2.2.1,
   RWZDemiBitsAvoidAndAPC1Core.dwphp_vs_swphp_lossyCode_disambiguation.2.2.2.2⟩

/-- **Bridge 3 (`bridge_almm_ramsey_tfnp`): `ALMM '19` ↔ `BLM '20` Finite-Littlestone Private
PAC Equivalence Bridged to `RAMSEY ∈ TFNP` & Black-Box `RAMSEY ⊈ PLS`.**
Connects `almm_blm_private_pac_iff_finite_ldim`, the improper universal packing bound
`almm_threshold_to_dp_impossible_improper`, `RamseyBoundedArithAndTFNP.succinctRamsey_total`,
and `RamseyBoundedArithAndTFNP.queryRamsey_not_reducible_to_pls`. -/
theorem bridge_almm_ramsey_tfnp :
    (∀ {X : Type} (dom : List X), (∀ x : X, x ∈ dom) →
      ∀ (H : List (X → Bool)) (d : Nat), ¬ HasLdimAtLeast H (d + 1) →
      ∀ (P : FinDist X) (hstar : X → Bool), hstar ∈ H →
      ∀ {E δ α β : ℚ} (hE : 1 < E), 0 < δ → 0 < α → 0 < β →
      let m₀ := ratCeil (2 / min α (1 / 2))
      let η := stabProb d / (4 * ((d + 1 : Nat) : ℚ))
      let ps := mkBLMPrivParams E δ α β η
      have hW : 1 ≤ ps.W_bot := by dsimp only [ps, mkBLMPrivParams]; exact_mod_cast le_max_left 1 _
      IsDatasetDP (blmPrivateLearner dom (blmTournament dom H d m₀) E hE ps hW) E δ ∧
      (finDistBind (sampleBatch P hstar (blmSampleBudget d E δ α β))
        (blmPrivateLearner dom (blmTournament dom H d m₀) E hE ps hW)).prob
          (fun h => decide (trueErr P hstar h ≤ α)) ≥ 1 - β) ∧
    (∀ {X : Type} {H : List (X → Bool)} {K : Nat},
      HasLdimAtLeast H (almmDepth (K + 1)) →
      ∃ ts : ThresholdSeq X H (K + 1),
        (∀ {n : Nat} (hn : 1 ≤ n) {E δ : ℚ} (hE : 1 ≤ E), 0 ≤ δ → 256 * (n : ℚ) * δ ≤ 1 →
          (let m := 256 * ratCeil E * n ^ 2
           hyperRamsey m (m - 1) (m + 2 * (ratCeil (2 * (5 / 4 : ℚ) ^ 2 * (m : ℚ)) + 1)) ≤ K) →
          ∀ (L : (Fin n → X × Bool) → FinDist (X → Bool)),
            IsDatasetDP L E δ →
            (∀ S p, p ∈ (L S).weights → ∃ i : Fin (K + 2), p.1 = ts.hs i) →
            (∀ (D : Fin (256 * ratCeil E * n ^ 2) → X × Bool),
              (∃ u : Fin (K + 2), ∀ r, ts.hs u (D r).1 = (D r).2) →
              (subsampleMech (by
                have hc : 1 ≤ ratCeil E := by
                  have hs := (ratCeil_spec E (by linarith)).1
                  by_contra hlt; have h0 : ratCeil E = 0 := by omega
                  rw [h0] at hs; norm_num at hs; linarith
                exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 256) hc) (Nat.one_le_pow 2 n hn)
                : 1 ≤ 256 * ratCeil E * n ^ 2) L D).prob
                  (fun h => decide (datasetErr (by
                    have hc : 1 ≤ ratCeil E := by
                      have hs := (ratCeil_spec E (by linarith)).1
                      by_contra hlt; have h0 : ratCeil E = 0 := by omega
                      rw [h0] at hs; norm_num at hs; linarith
                    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 256) hc) (Nat.one_le_pow 2 n hn)
                    : 1 ≤ 256 * ratCeil E * n ^ 2) D h ≤ 1 / 16)) ≥ 15 / 16) →
            False)) ∧
    (∀ {k : Nat}, 2 ≤ k → ∀ inst : RamseyBoundedArithAndTFNP.SuccinctRamseyInstance k,
      ∃ w : RamseyBoundedArithAndTFNP.SuccinctRamseyWitness k, inst.checkWitness w = true) ∧
    (∀ {k N d : Nat} {State : Type}, 4 ≤ k → 4 ^ k ≤ N →
      ∀ (R : RamseyBoundedArithAndTFNP.BlackBoxPLSReduction N State),
      R.MaxDepth d → 8 * d + k ≤ 2 ^ (k / 2) →
      ∃ (σ : FiniteSearch.Assignment (PropositionalRamseyCore.ramseyNumVars N))
        (sStar : State),
        R.IsLocalOpt σ sStar ∧
        RamseyBoundedArithAndTFNP.checkQueryRamseyWitness k k σ ((R.witTree sStar).eval σ) = false) :=
  ⟨almm_blm_private_pac_iff_finite_ldim.1,
   almm_blm_private_pac_iff_finite_ldim.2,
   fun hk inst => RamseyBoundedArithAndTFNP.succinctRamsey_total hk inst,
   fun hk hN R hd hbud => (RamseyBoundedArithAndTFNP.queryRamsey_not_reducible_to_pls hk hN R hd hbud).2⟩

/-- **Bridge 4 (`bridge_sqdim_ac0_natural_proofs`): `SQdim ≠ Circuit Lower Bound`, `MAJ_T` in
`TC⁰`, `PARITY ∉ AC⁰`, & Razborov–Rudich Natural-Proofs vs. Anti-Large Evasion.**
Unites `sqdim_parity_lower_bound_walsh`, `parityVec_eq_parityWord`, `AC0ParityLowerBound.parityWord_inP`,
`AC0ParityLowerBound.parity_not_in_AC0`, `majorityVote_error_le_two_avg`, and
`AC0ParityLowerBound.naturalization_vs_trunkB_evasion`. -/
theorem bridge_sqdim_ac0_natural_proofs (n : Nat) (S : Nat → Nat)
    (hS : ∃ n₀ : Nat, ∀ m ≥ n₀, S m + 1 ≤ 2 ^ m) :
    ((allF2Vecs n).length = 2 ^ n ∧
      (∀ (g : F2Vec n → ℚ), (∀ x, |g x| ≤ 1) →
        ∀ (T : List (F2Vec n)), T.Nodup → ∀ α : ℚ, 0 < α →
        (∀ M ∈ T, α ≤ |ratSum (allF2Vecs n) (fun x => g x * walshChar M x) / (2 ^ n : ℚ)|) →
        (T.length : ℚ) * α ^ 2 ≤ 1)) ∧
    ((∀ x : F2Vec n, f2Dot (fun _ => true) x = AC0ParityLowerBound.parityWord (List.ofFn x)) ∧
      SATCertificate.InP AC0ParityLowerBound.parityWord) ∧
    (∀ (T : Nat), 1 ≤ T → ∀ (P : FinDist (F2Vec n)) (hstar : F2Vec n → Bool)
      (hs : Fin T → (F2Vec n → Bool)),
      trueErr P hstar (majorityVote hs) ≤
        2 * (ratSum (List.finRange T) (fun j => trueErr P hstar (hs j)) / (T : ℚ))) ∧
    (∀ (d A k : Nat) (C : Nat → AC0ParityLowerBound.AC0Circuit),
      (∀ m, (C m).WellFormed) → (∀ m, (C m).varCount = m) →
      (∀ m, (C m).depth ≤ d) → (∀ m, (C m).gates.length ≤ A * (m + 2) ^ k) →
      ¬ (∀ m, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen m, (C m).eval x = AC0ParityLowerBound.parityWord x)) ∧
    (NaturalProofsBarrier.LargeDensity AC0ParityLowerBound.rsApproxProp (fun _ => 2) ∧
      (∀ F : NaturalProofsBarrier.PRFEnsemble S, NaturalProofsBarrier.PRFSecure F (fun _ => 2) →
        NaturalProofsBarrier.UsefulAgainstBitSize AC0ParityLowerBound.rsApproxProp S →
        ¬ NaturalProofsBarrier.ConstructiveProperty AC0ParityLowerBound.rsApproxProp) ∧
      (NaturalProofsBarrier.UsefulAgainstBitSize (NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ m : Nat, S m + 1 ≤ 2 ^ m →
          NaturalProofsBarrier.uniformHits (NaturalProofsBarrier.isFirstHardProp S) m = 1) ∧
        ∀ invDenom : Nat → Nat, (∃ m, S m + 1 ≤ 2 ^ m ∧ invDenom m < 2 ^ (2 ^ m)) →
          ¬ NaturalProofsBarrier.LargeDensity (NaturalProofsBarrier.isFirstHardProp S) invDenom)) :=
  have hsq := sqdim_parity_lower_bound_walsh n
  have hnat := AC0ParityLowerBound.naturalization_vs_trunkB_evasion S hS
  ⟨⟨hsq.1.2.1, hsq.2⟩,
   ⟨fun x => parityVec_eq_parityWord x, AC0ParityLowerBound.parityWord_inP⟩,
   fun _ hT P hstar hs => majorityVote_error_le_two_avg hT P hstar hs,
   fun d A k C hwf hvc hdep hsz => AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hdep hsz,
   ⟨hnat.1, hnat.2.1, hnat.2.2.1⟩⟩

/-- **Unconditional Cross-Domain Atlas (`privacy_learning_ramsey_avoid_unconditional_atlas`):**
Jointly packages **all** unconditional results across approximate-DP fingerprinting (`Tardos`/`BUV`),
adaptive SQ lower bounds (`HU`/`SU`), conditional `NC⁰_4` local-PRG synthetic-data hardness vs. `GLW`
`NC⁰_2`/`NC⁰_4` avoidance, `RWZ` `LPN`/demi-bit/`APC₁`/`dWPHP`-vs-`sWPHP` disambiguation, `ALMM`/`BLM`
finite-Littlestone equivalence (plus improper packing), `TFNP` `RAMSEY ⊈ PLS`, and `SQdim(PARITY) = 2^n`
vs. `PARITY ∈ P \ AC⁰` + `TC⁰` boosting & Razborov–Rudich evasion — requiring **zero** unproved
consistency axioms (`Peano` assumptions kept strictly isolated in `privacy_learning_ramsey_avoid_grand_atlas`). -/
theorem privacy_learning_ramsey_avoid_unconditional_atlas :
    -- (1) Tardos–BUV approximate-DP sample lower bound & HU/SU adaptive SQ separation:
    (∀ (n k : Nat), 1 ≤ n → 1 ≤ k → ∀ (E δ α : ℚ),
      1 ≤ E → δ * (128 * (n : ℚ)) ≤ 1 → 0 ≤ α → α ≤ 1 / 16 →
      ∀ (M : (Fin k → F2Vec n) → FinDist (Fin k → ℚ)),
      IsApproxDP M E δ →
      (∀ (X : Fin k → F2Vec n) (j : Fin k), (M X).expect (fun y => |clamp01 (y j) - colMean (X j)|) ≤ α) →
      (k : ℚ) ≤ 4194304 * E ^ 2 * max 1 (α * (n : ℚ)) ^ 2) ∧
    -- (2) UV '11 conditional NC⁰_4 OWF/PRG guardrail & GLW NC⁰_2/NC⁰_4 avoidance boundary:
    (∀ (n m p q : Nat), 1 ≤ n → 1 ≤ m → ∀ (hq : 1 ≤ q)
      (X : Fin n → F2Vec (uvRowWidth (0 + 2 * (p + q) + 0) (p * q)))
      (Y : Fin m → F2Vec (uvRowWidth (0 + 2 * (p + q) + 0) (p * q))) {α : ℚ}, 0 ≤ α →
      (∀ i : Fin n, ∃ x : F2Vec (0 + 2 * (p + q) + 0),
        ((glwRank2BilinearNC04 p q hq).eval (fun t => x ⟨t.val, by omega⟩) = fun _ => true) ∧
        X i = encodeNC04Row (glwBilinearUVCircuit p q hq) x) →
      (∀ qry : TwoWayQuery (uvRowWidth (0 + 2 * (p + q) + 0) (p * q)),
        |twoWayMarginal Y qry - twoWayMarginal X qry| ≤ α) →
      (((List.finRange m).filter (fun i =>
        !isValidUVRow (glwBilinearUVCircuit p q hq) Fin.elim0 (Y i))).length : ℚ) / (m : ℚ) ≤
        161 * ((p * q : Nat) : ℚ) * α) ∧
    -- (3) RWZ LPN/demi-bits/APC₁ & Σ₂ᵇ dWPHP/AVOID vs TFNP sWPHP/LossyCode:
    ((¬ PV1BoundedArithmetic.PV1SeqProof true [] [] PV1BoundedArithmetic.pv1RwphpBody) ∧
      PV1BoundedArithmetic.PV1APC1Proof [] [] PV1BoundedArithmetic.pv1RwphpBody ∧
      HeytingRefutationLattice.PolyReduces
        AvoidAndIntuitionisticBounds.dwphpSearchProblem.toSearchProblem
        AvoidAndIntuitionisticBounds.avoidSearchProblem.toSearchProblem) ∧
    -- (4) ALMM '19 ↔ BLM '20 equivalence & RAMSEY ∈ TFNP \ PLS:
    ((∀ {X : Type} (dom : List X), (∀ x : X, x ∈ dom) →
        ∀ (H : List (X → Bool)) (d : Nat), ¬ HasLdimAtLeast H (d + 1) →
        ∀ (P : FinDist X) (hstar : X → Bool), hstar ∈ H →
        ∀ {E δ α β : ℚ} (hE : 1 < E), 0 < δ → 0 < α → 0 < β →
        let m₀ := ratCeil (2 / min α (1 / 2))
        let η := stabProb d / (4 * ((d + 1 : Nat) : ℚ))
        let ps := mkBLMPrivParams E δ α β η
        have hW : 1 ≤ ps.W_bot := by dsimp only [ps, mkBLMPrivParams]; exact_mod_cast le_max_left 1 _
        IsDatasetDP (blmPrivateLearner dom (blmTournament dom H d m₀) E hE ps hW) E δ ∧
        (finDistBind (sampleBatch P hstar (blmSampleBudget d E δ α β))
          (blmPrivateLearner dom (blmTournament dom H d m₀) E hE ps hW)).prob
            (fun h => decide (trueErr P hstar h ≤ α)) ≥ 1 - β) ∧
      (∀ {k N d : Nat} {State : Type}, 4 ≤ k → 4 ^ k ≤ N →
        ∀ (R : RamseyBoundedArithAndTFNP.BlackBoxPLSReduction N State),
        R.MaxDepth d → 8 * d + k ≤ 2 ^ (k / 2) →
        ∃ (σ : FiniteSearch.Assignment (PropositionalRamseyCore.ramseyNumVars N))
          (sStar : State),
          R.IsLocalOpt σ sStar ∧
          RamseyBoundedArithAndTFNP.checkQueryRamseyWitness k k σ ((R.witTree sStar).eval σ) = false)) ∧
    -- (5) SQdim(PARITY) = 2^n vs PARITY ∈ P, TC⁰ MAJ_T error bound, & anti-large evasion:
    ((∀ n : Nat, (allF2Vecs n).length = 2 ^ n ∧
        ∀ S T : F2Vec n, ratSum (allF2Vecs n) (fun x => walshChar S x * walshChar T x) =
          if S = T then (2 ^ n : ℚ) else 0) ∧
      SATCertificate.InP AC0ParityLowerBound.parityWord ∧
      (∀ (n T : Nat), 1 ≤ T → ∀ (P : FinDist (F2Vec n)) (hstar : F2Vec n → Bool)
        (hs : Fin T → (F2Vec n → Bool)),
        trueErr P hstar (majorityVote hs) ≤
          2 * (ratSum (List.finRange T) (fun j => trueErr P hstar (hs j)) / (T : ℚ)))) :=
  ⟨bridge_uv11_glw_avoid.1,
   bridge_uv11_glw_avoid.2.2.2.2.2,
   ⟨bridge_rwz_demibits_and_apc1.2.2.1.1,
    bridge_rwz_demibits_and_apc1.2.2.1.2,
    bridge_rwz_demibits_and_apc1.2.2.2.2⟩,
   ⟨bridge_almm_ramsey_tfnp.1, bridge_almm_ramsey_tfnp.2.2.2⟩,
   ⟨fun n => ⟨allF2Vecs_length_pow n, walsh_orthogonality n⟩,
    AC0ParityLowerBound.parityWord_inP,
    fun _ _ hT P hstar hs => majorityVote_error_le_two_avg hT P hstar hs⟩⟩

/-- **Grand Cross-Trunk Atlas Under `[Entailment.Consistent Peano]`
(`privacy_learning_ramsey_avoid_grand_atlas`):**
Composes `privacy_learning_ramsey_avoid_unconditional_atlas` with the Peano-consistency-gated
barriers and diagonal switches of `PNP.NaturalProofsBarrier` and `PNP.GrandBarrierSynthesis`:
1. Unconditional privacy–learning–Ramsey–avoidance atlas (`privacy_learning_ramsey_avoid_unconditional_atlas`);
2. `NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat` &
   `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`;
3. `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` &
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem privacy_learning_ramsey_avoid_grand_atlas [Entailment.Consistent Peano] :
    ((∀ (n k : Nat), 1 ≤ n → 1 ≤ k → ∀ (E δ α : ℚ),
        1 ≤ E → δ * (128 * (n : ℚ)) ≤ 1 → 0 ≤ α → α ≤ 1 / 16 →
        ∀ (M : (Fin k → F2Vec n) → FinDist (Fin k → ℚ)),
        IsApproxDP M E δ →
        (∀ (X : Fin k → F2Vec n) (j : Fin k), (M X).expect (fun y => |clamp01 (y j) - colMean (X j)|) ≤ α) →
        (k : ℚ) ≤ 4194304 * E ^ 2 * max 1 (α * (n : ℚ)) ^ 2) ∧
      SATCertificate.InP AC0ParityLowerBound.parityWord) ∧
    ((∀ n : Nat, NaturalProofsBarrier.switchedCollapseTrigger n = false) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
          (ConstructiveKarpLipton.evalTable n (NaturalProofsBarrier.switchedHardTable n S)) n S) ∧
      (Peano ⊬ NaturalProofsBarrier.switchedGuardASTSentence)) ∧
    ((¬ SATCertificate.InP SATCertificate.satWord ↔
        ¬ SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
      (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
        NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : NaturalProofsBarrier.TruthTableProperty,
          ¬(NaturalProofsBarrier.ConstructiveProperty P ∧
            NaturalProofsBarrier.LargeDensity P invDenom ∧
            NaturalProofsBarrier.UsefulAgainstBitSize P S))) :=
  have hsw := NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat
  have hpa := NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  have h7 := GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨privacy_learning_ramsey_avoid_unconditional_atlas.1,
    privacy_learning_ramsey_avoid_unconditional_atlas.2.2.2.2.2.1⟩,
   ⟨hsw.1, hsw.2.2, hpa.2.1⟩,
   ⟨h7.1, h4.2.1.1⟩⟩

end PNP.PrivacyLearningRamseyAvoidAtlas
