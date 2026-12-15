/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Remscrim16HilbertRegCore
import PNP.Remscrim16RFSVersatilityCore
import PNP.BBF98OracleSeparationAndSharpnessTheorem
import PNP.Tarui93ProbIntPolyCore
import PNP.SU05ReedMullerCurvePRGCore

/-!
# Remscrim (2016): RFS Polynomial Degree Lower Bounds, OR-Circuits, and Cross-Model Bridges

This module implements Sections 5.3 (`Theorems 2–3`), 5.4 (OR-circuit structural preservation via
`Lemma 8`), and 6 (`Theorem 4`) of Zachary Remscrim, *"The Hilbert Function, Algebraic Extractors,
and Recursive Fourier Sampling"*, *FOCS* 2016 (`doi:10.1109/focs.2016.29`) / *ECCC* `TR16-020`,
and establishes clean `𝔽_2`-polynomial cone bridges to `Smol93`, `BBF98`, `Tarui93`, and `SU05`.

## Main Results

1. **Theorem 2 (`thm2_rfs_maj_*`):** For `n = 2^k - 1` (`1 ≤ k, 1 ≤ h`), no multilinear `𝔽_2`
   polynomial (`PolyLe`) or multivariate polynomial (`MvPolynomial`) of degree `< ((n + 1)/2)^h =
   2^{(k - 1)h}` computes `RFS_{n,h}^{MAJ}` on `rfsUp (majFun n) h`, even one-sidedly (`rfsU0`
   vs `rfsU1`); conversely, `rfsEvalPoly (majFun n) h` achieves exact degree `((n + 1)/2)^h`.
2. **Theorem 3 (`thm3_rfs_gip_*`):** For `1 ≤ d`, `1 ≤ h`, `d ∣ n`, and `n ≥ d * (2^(d^2) + d - 1)`,
   no `PolyLe` or `MvPolynomial` of degree `< d^h` computes `RFS_{n,h}^{GIP_{n,d}}` on `rfsUp`,
   one-sided vanishing rigidity holds below `d^h`, and `rfsEvalPoly (gipFun n d) h` witnesses exact
   degree `d^h`.
3. **Section 5.4 OR-Circuit Corollary (`orAcceptSet`, `lemma8_or_circuit_sm_eq`):** Specializes
   `lemma8_versatile_inter_union_sm_eq` to OR-acceptance sets `⋃ i, {x | p i x = 1}` over both
   general critical versatile sets and the concrete `RFS^{MAJ}` and `RFS^{GIP}` instances.
4. **Section 6 (`Theorem 4`, `thm4_hilbert_and_aMinDeg_package`):** Packages inclusion-matrix
   rank saturation `reg C = r`, `1 ≤ reg C ↔ 2 ≤ C.card`, and the singleton counterexample
   (`reg {x₀} = 0`, `aMinDeg {x₀}ᶜ = n`).
5. **Cross-Model Cone Bridges:** Pure-`𝔽_2` embeddings without rationals or reals connecting
   `Remscrim16` bounds to `Smol93` restriction surjectivity (`S.card ≤ binomSum n (reg S)`),
   `BBF98` `GF2Poly` / decision trees / `parityEval`, `Tarui93` `IntPolyExpr` / `ProbIntPoly` mod `2`,
   and `SU05` `MvPolyDeg 2` with Fermat `X^2 = X` reduction.
-/

set_option autoImplicit false

namespace PNP.Remscrim16RFSLowerBoundTheorem

open PNP.Smol93HilbertDimensionCore
open PNP.Remscrim16HilbertRegCore
open PNP.Remscrim16RFSVersatilityCore

-- Membership equivalence for `Finset.filter` invariant under the `DecidablePred` instance.
private theorem mem_filter_any {α : Type*} {s : Finset α} {p : α → Prop}
    {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := by
  let _ := inst
  exact Finset.mem_filter

-- Relate `rfsU0 g h` to any `DecidablePred`-filtered preimage on `rfsUp g h`.
private theorem rfsU0_eq_filter {n h : ℕ} (g : FuncSpace (ZMod 2) n)
    (inst : DecidablePred fun x => rfsEval g h x = 0) :
    rfsU0 g h = @Finset.filter _ (fun x => rfsEval g h x = 0) inst (rfsUp g h) := by
  ext x
  rw [mem_rfsU0, mem_filter_any, mem_rfsUp]

-- Relate `rfsU1 g h` to any `DecidablePred`-filtered preimage on `rfsUp g h`.
private theorem rfsU1_eq_filter {n h : ℕ} (g : FuncSpace (ZMod 2) n)
    (inst : DecidablePred fun x => rfsEval g h x = 1) :
    rfsU1 g h = @Finset.filter _ (fun x => rfsEval g h x = 1) inst (rfsUp g h) := by
  ext x
  rw [mem_rfsU1, mem_filter_any, mem_rfsUp]

-- Helper converting a `mldeg p ≤ d₂` bound via `d₁ ≤ d₂` into `PolyLe` membership.
private theorem polyLe_of_le {M d₁ d₂ : ℕ} {p : FuncSpace (ZMod 2) M}
    (hp : p ∈ PolyLe (ZMod 2) M d₁) (hle : d₁ ≤ d₂) :
    p ∈ PolyLe (ZMod 2) M d₂ :=
  (mem_polyLe_iff_mldeg_le p).mpr (le_trans ((mem_polyLe_iff_mldeg_le p).mp hp) hle)

/-! ## Section 1: Exact Degree Threshold and `Theorem 2` (`MAJ` RFS) -/

/-- Exact `PolyLe` degree threshold `δ` for computing `f` on promise domain `U`:
some polynomial of degree `≤ δ` computes `f` on `U`, and no polynomial of degree `< δ` does. -/
def ExactPolyThreshold {M : ℕ} (U : Finset (Cube M)) (f : FuncSpace (ZMod 2) M)
    (δ : ℕ) : Prop :=
  (∃ p ∈ PolyLe (ZMod 2) M δ, ∀ x ∈ U, p x = f x) ∧
  (∀ d < δ, ∀ p ∈ PolyLe (ZMod 2) M d, ¬ ∀ x ∈ U, p x = f x)

/-- **`Theorem 2` (`PolyLe` Lower Bound for `RFS_{n,h}^{MAJ}`):**
for `n = 2 ^ k - 1` (`1 ≤ k`, `1 ≤ h`), no multilinear polynomial of degree `< ((n + 1) / 2) ^ h`
computes `rfsEval (majFun n) h` on `rfsUp (majFun n) h`. -/
theorem thm2_rfs_maj_no_low_deg {k h d : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hd : d < ((2 ^ k - 1 + 1) / 2) ^ h)
    (p : FuncSpace (ZMod 2) (rfsDim (2 ^ k - 1) h))
    (hp : p ∈ PolyLe (ZMod 2) (rfsDim (2 ^ k - 1) h) d) :
    ¬ ∀ x ∈ rfsUp (majFun (2 ^ k - 1)) h, p x = rfsEval (majFun (2 ^ k - 1)) h x :=
  lemma6_versatile_no_low_deg (lemma15_rfs_maj_versatile hk hh).1 hd p hp

/-- **`Theorem 2` (`MvPolynomial` Lower Bound for `RFS_{n,h}^{MAJ}`):**
no multivariate polynomial over `𝔽_2` of total degree `< ((n + 1) / 2) ^ h` agrees with
`rfsEval (majFun n) h` on `rfsUp (majFun n) h` (`n = 2 ^ k - 1`). -/
theorem thm2_rfs_maj_no_low_deg_mvPoly {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (P : MvPolynomial (Fin (rfsDim (2 ^ k - 1) h)) (ZMod 2))
    (hd : P.totalDegree < ((2 ^ k - 1 + 1) / 2) ^ h) :
    ¬ ∀ x ∈ rfsUp (majFun (2 ^ k - 1)) h,
      mvEvalBool P x = rfsEval (majFun (2 ^ k - 1)) h x :=
  lemma6_versatile_no_low_deg_mvPoly (lemma15_rfs_maj_versatile hk hh).1 P hd

/-- **`Theorem 2` (One-Sided Vanishing Rigidity for `RFS_{n,h}^{MAJ}`):**
any `q ∈ PolyLe` of degree `< ((2 ^ k - 1 + 1) / 2) ^ h` vanishes on `rfsU0 (majFun n) h` if and
only if it vanishes on `rfsU1 (majFun n) h`. -/
theorem thm2_rfs_maj_one_sided_vanish {k h d : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hd : d < ((2 ^ k - 1 + 1) / 2) ^ h)
    {q : FuncSpace (ZMod 2) (rfsDim (2 ^ k - 1) h)}
    (hq : q ∈ PolyLe (ZMod 2) (rfsDim (2 ^ k - 1) h) d) :
    q ∈ vanishingIdeal (rfsU0 (majFun (2 ^ k - 1)) h) ↔
      q ∈ vanishingIdeal (rfsU1 (majFun (2 ^ k - 1)) h) := by
  have h15 := lemma15_rfs_maj_versatile hk hh
  have h7 := lemma7_versatile_one_sided_vanish h15.2 h15.1 hd hq
  rw [rfsU0_eq_filter (majFun (2 ^ k - 1)) _, rfsU1_eq_filter (majFun (2 ^ k - 1)) _]
  exact h7

/-- **`Theorem 2` (`MvPolynomial` One-Sided Vanishing for `RFS_{n,h}^{MAJ}`):**
any `Q : MvPolynomial` of total degree `< ((2 ^ k - 1 + 1) / 2) ^ h` vanishes on `rfsU0` iff it
vanishes on `rfsU1`. -/
theorem thm2_rfs_maj_one_sided_vanish_mvPoly {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (Q : MvPolynomial (Fin (rfsDim (2 ^ k - 1) h)) (ZMod 2))
    (hd : Q.totalDegree < ((2 ^ k - 1 + 1) / 2) ^ h) :
    mvEvalBool Q ∈ vanishingIdeal (rfsU0 (majFun (2 ^ k - 1)) h) ↔
      mvEvalBool Q ∈ vanishingIdeal (rfsU1 (majFun (2 ^ k - 1)) h) :=
  thm2_rfs_maj_one_sided_vanish hk hh hd (mvEvalBool_mem_polyLe Q)

/-- Closed-form exponent identity `((2 ^ k - 1 + 1) / 2) ^ h = 2 ^ ((k - 1) * h)` for `1 ≤ k`. -/
theorem maj_threshold_eq_two_pow {k h : ℕ} (hk : 1 ≤ k) :
    ((2 ^ k - 1 + 1) / 2) ^ h = 2 ^ ((k - 1) * h) := by
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk_rw : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [Nat.sub_add_cancel h2k_pos, hk_rw, Nat.mul_div_right _ (by decide), pow_mul]

/-- **`Theorem 2` (Sharp Degree Threshold `((n + 1) / 2) ^ h = 2 ^ ((k - 1) * h)`):**
`rfsEvalPoly (majFun n) h` realizes `RFS_{n,h}^{MAJ}` on `rfsUp (majFun n) h` at degree at most
`((n + 1) / 2) ^ h`, matching the lower bound tightly. -/
theorem thm2_rfs_maj_exact_threshold {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) :
    let n := 2 ^ k - 1
    ExactPolyThreshold (rfsUp (majFun n) h) (rfsEval (majFun n) h) (2 ^ ((k - 1) * h)) := by
  intro n
  have hthr : ((n + 1) / 2) ^ h = 2 ^ ((k - 1) * h) := maj_threshold_eq_two_pow hk
  refine ⟨⟨rfsEvalPoly (majFun n) h, ?_, fun x hx => rfsEvalPoly_eq_on_up _ hx⟩, ?_⟩
  · rw [mem_polyLe_iff_mldeg_le]
    calc mldeg (rfsEvalPoly (majFun n) h)
        ≤ (mldeg (majFun n)) ^ h := mldeg_rfsEvalPoly_le (majFun n) h
      _ = ((n + 1) / 2) ^ h := by rw [(lemma11_maj_two_pow_sub_one hk).2]
      _ = 2 ^ ((k - 1) * h) := hthr
  · intro d hd p hp
    have hd' : d < ((n + 1) / 2) ^ h := by omega
    exact thm2_rfs_maj_no_low_deg hk hh hd' p hp

/-! ## Section 2: `Theorem 3` (`GIP_{n,d}` RFS) -/

/-- **`Theorem 3` (`PolyLe` Lower Bound for `RFS_{n,h}^{GIP_{n,d}}`):**
when `1 ≤ d`, `1 ≤ h`, `d ∣ n`, and `n ≥ d * (2 ^ (d ^ 2) + d - 1)`, no multilinear `𝔽_2`
polynomial of degree `< d ^ h` computes `rfsEval (gipFun n d) h` on `rfsUp (gipFun n d) h`. -/
theorem thm3_rfs_gip_no_low_deg {n d h m : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n) (hm : m < d ^ h)
    (p : FuncSpace (ZMod 2) (rfsDim n h))
    (hp : p ∈ PolyLe (ZMod 2) (rfsDim n h) m) :
    ¬ ∀ x ∈ rfsUp (gipFun n d) h, p x = rfsEval (gipFun n d) h x :=
  lemma6_versatile_no_low_deg (lemma18_gip_versatile_and_critical hd hh hdn hbound).1 hm p hp

/-- **`Theorem 3` (`MvPolynomial` Lower Bound for `RFS_{n,h}^{GIP_{n,d}}`):**
no multivariate polynomial over `𝔽_2` of total degree `< d ^ h` agrees with
`rfsEval (gipFun n d) h` on `rfsUp (gipFun n d) h`. -/
theorem thm3_rfs_gip_no_low_deg_mvPoly {n d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n)
    (P : MvPolynomial (Fin (rfsDim n h)) (ZMod 2)) (hm : P.totalDegree < d ^ h) :
    ¬ ∀ x ∈ rfsUp (gipFun n d) h, mvEvalBool P x = rfsEval (gipFun n d) h x :=
  lemma6_versatile_no_low_deg_mvPoly
    (lemma18_gip_versatile_and_critical hd hh hdn hbound).1 P hm

/-- **`Theorem 3` (One-Sided Vanishing Rigidity for `RFS_{n,h}^{GIP_{n,d}}`):**
any `q ∈ PolyLe` of degree `< d ^ h` vanishes on `rfsU0 (gipFun n d) h` iff it vanishes on
`rfsU1 (gipFun n d) h`. -/
theorem thm3_rfs_gip_one_sided_vanish {n d h m : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n) (hm : m < d ^ h)
    {q : FuncSpace (ZMod 2) (rfsDim n h)} (hq : q ∈ PolyLe (ZMod 2) (rfsDim n h) m) :
    q ∈ vanishingIdeal (rfsU0 (gipFun n d) h) ↔ q ∈ vanishingIdeal (rfsU1 (gipFun n d) h) := by
  have h18 := lemma18_gip_versatile_and_critical hd hh hdn hbound
  have h7 := lemma7_versatile_one_sided_vanish h18.2 h18.1 hm hq
  rw [rfsU0_eq_filter (gipFun n d) _, rfsU1_eq_filter (gipFun n d) _]
  exact h7

/-- **`Theorem 3` (`MvPolynomial` One-Sided Vanishing for `RFS_{n,h}^{GIP_{n,d}}`):**
any `Q : MvPolynomial` of total degree `< d ^ h` vanishes on `rfsU0` iff it vanishes on `rfsU1`. -/
theorem thm3_rfs_gip_one_sided_vanish_mvPoly {n d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n)
    (Q : MvPolynomial (Fin (rfsDim n h)) (ZMod 2)) (hm : Q.totalDegree < d ^ h) :
    mvEvalBool Q ∈ vanishingIdeal (rfsU0 (gipFun n d) h) ↔
      mvEvalBool Q ∈ vanishingIdeal (rfsU1 (gipFun n d) h) :=
  thm3_rfs_gip_one_sided_vanish hd hh hdn hbound hm (mvEvalBool_mem_polyLe Q)

/-- **`Theorem 3` (Sharp Degree Threshold `d ^ h` for `RFS_{n,h}^{GIP_{n,d}}`):**
`rfsEvalPoly (gipFun n d) h` realizes `RFS_{n,h}^{GIP_{n,d}}` on `rfsUp (gipFun n d) h` at degree
at most `d ^ h`, matching the `d ^ h` lower bound. -/
theorem thm3_rfs_gip_exact_threshold {n d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n) :
    ExactPolyThreshold (rfsUp (gipFun n d) h) (rfsEval (gipFun n d) h) (d ^ h) := by
  have hpow2 : 1 ≤ 2 ^ (d ^ 2) := Nat.one_le_two_pow
  have hge1 : 1 ≤ 2 ^ (d ^ 2) + d - 1 := by omega
  have hdn_le : d ≤ n := by nlinarith
  refine ⟨⟨rfsEvalPoly (gipFun n d) h, ?_, fun x hx => rfsEvalPoly_eq_on_up _ hx⟩, ?_⟩
  · rw [mem_polyLe_iff_mldeg_le]
    calc mldeg (rfsEvalPoly (gipFun n d) h)
        ≤ (mldeg (gipFun n d)) ^ h := mldeg_rfsEvalPoly_le (gipFun n d) h
      _ = d ^ h := by rw [mldeg_gipFun hd hdn hdn_le]
  · intro m hm p hp
    exact thm3_rfs_gip_no_low_deg hd hh hdn hbound hm p hp

/-! ## Section 3: Section 5.4 `OR`-Circuit Structural Corollary -/

/-- Acceptance set of an `OR` gate over `k` Boolean predicates `p : Fin k → FuncSpace (ZMod 2) M`:
`{x ∈ Cube M | ∃ i, p i x = 1}`. -/
noncomputable def orAcceptSet {M k : ℕ} (p : Fin k → FuncSpace (ZMod 2) M) : Finset (Cube M) := by
  classical
  exact Finset.univ.filter (fun x => ∃ i : Fin k, p i x = 1)

/-- **`Section 5.4` Structural Corollary (`OR` Acceptance Sets Preserve Standard Monomials):**
if `U` is critical, `f` is `δ`-versatile on `U`, and `p₁, ..., p_k` have degree `< d < δ`,
then `G_or = orAcceptSet p` satisfies `SM_deg (U ∩ G_or) j = SM_deg (U₀ ∩ G_or) j = SM_deg (U₁ ∩ G_or) j`
for all `j ≤ δ - d`. -/
theorem section54_or_circuit_sm_eq {M δ d j k : ℕ} {U : Finset (Cube M)}
    {f : FuncSpace (ZMod 2) M} (hcrit : IsCritical U) (hv : IsDeltaVersatile U f δ)
    (hd : d < δ) (p : Fin k → FuncSpace (ZMod 2) M)
    (hp : ∀ i : Fin k, ∃ di < d, p i ∈ PolyLe (ZMod 2) M di) (hj : j ≤ δ - d) :
    let G := orAcceptSet p
    let U₀ := U.filter (fun x => f x = 0)
    let U₁ := U.filter (fun x => f x = 1)
    SM_deg (U ∩ G) j = SM_deg (U₀ ∩ G) j ∧ SM_deg (U ∩ G) j = SM_deg (U₁ ∩ G) j := by
  intro G U₀ U₁
  let g : Fin k → FuncSpace (ZMod 2) M := fun i x => 1 + p i x
  have hg : ∀ i : Fin k, ∃ di < d, g i ∈ PolyLe (ZMod 2) M di := by
    intro i
    rcases hp i with ⟨di, hdi, hpi⟩
    refine ⟨di, hdi, ?_⟩
    have h1 : (1 : FuncSpace (ZMod 2) M) ∈ PolyLe (ZMod 2) M di := by
      have hm := monomialFun_mem_polyLe (ZMod 2) (n := M) (d := di)
        (T := (∅ : Finset (Fin M))) (by simp)
      rwa [monomialFun_empty] at hm
    exact (PolyLe (ZMod 2) M di).add_mem h1 hpi
  have hG_eq : G = Finset.univ.filter (fun x => ∃ i : Fin k, g i x = 0) := by
    ext x
    simp only [G, orAcceptSet, mem_filter_any, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨i, hi⟩
    · refine ⟨i, ?_⟩
      change 1 + p i x = 0
      rw [hi, zmod2_add_self]
    · refine ⟨i, ?_⟩
      change 1 + p i x = 0 at hi
      rcases zmod2_eq_zero_or_one (p i x) with h0 | h1
      · rw [h0, add_zero] at hi; exact absurd hi one_ne_zero
      · exact h1
  have h8 := lemma8_versatile_inter_union_sm_eq hcrit hv hd g hg hj
  dsimp only at h8
  rw [← hG_eq] at h8
  exact h8

/-- **`Section 5.4` Corollary for `RFS_{n,h}^{MAJ}`:**
for `n = 2 ^ k - 1` (`1 ≤ k, 1 ≤ h`) and `OR` inputs `p i` of degree `< d < ((n + 1)/2)^h`,
`SM_deg` agrees across `rfsUp ∩ G`, `rfsU0 ∩ G`, and `rfsU1 ∩ G` up to `((n + 1)/2)^h - d`. -/
theorem section54_rfs_maj_or_sm_eq {k h d j m : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hd : d < ((2 ^ k - 1 + 1) / 2) ^ h)
    (p : Fin m → FuncSpace (ZMod 2) (rfsDim (2 ^ k - 1) h))
    (hp : ∀ i : Fin m, ∃ di < d, p i ∈ PolyLe (ZMod 2) (rfsDim (2 ^ k - 1) h) di)
    (hj : j ≤ ((2 ^ k - 1 + 1) / 2) ^ h - d) :
    let n := 2 ^ k - 1
    let G := orAcceptSet p
    SM_deg (rfsUp (majFun n) h ∩ G) j = SM_deg (rfsU0 (majFun n) h ∩ G) j ∧
    SM_deg (rfsUp (majFun n) h ∩ G) j = SM_deg (rfsU1 (majFun n) h ∩ G) j := by
  intro n G
  have h15 := lemma15_rfs_maj_versatile hk hh
  have h54 := section54_or_circuit_sm_eq h15.2 h15.1 hd p hp hj
  dsimp only at h54
  rw [rfsU0_eq_filter (majFun n) _, rfsU1_eq_filter (majFun n) _]
  exact h54

/-- **`Section 5.4` Corollary for `RFS_{n,h}^{GIP_{n,d}}`:**
for `1 ≤ d`, `1 ≤ h`, `d ∣ n`, `n ≥ d * (2 ^ (d ^ 2) + d - 1)`, and `OR` inputs `p i` of degree
`< b < d ^ h`, `SM_deg` agrees across `rfsUp ∩ G`, `rfsU0 ∩ G`, and `rfsU1 ∩ G` up to `d ^ h - b`. -/
theorem section54_rfs_gip_or_sm_eq {n d h b j m : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n) (hb : b < d ^ h)
    (p : Fin m → FuncSpace (ZMod 2) (rfsDim n h))
    (hp : ∀ i : Fin m, ∃ di < b, p i ∈ PolyLe (ZMod 2) (rfsDim n h) di)
    (hj : j ≤ d ^ h - b) :
    let G := orAcceptSet p
    SM_deg (rfsUp (gipFun n d) h ∩ G) j = SM_deg (rfsU0 (gipFun n d) h ∩ G) j ∧
    SM_deg (rfsUp (gipFun n d) h ∩ G) j = SM_deg (rfsU1 (gipFun n d) h ∩ G) j := by
  intro G
  have h18 := lemma18_gip_versatile_and_critical hd hh hdn hbound
  have h54 := section54_or_circuit_sm_eq h18.2 h18.1 hb p hp hj
  dsimp only at h54
  rw [rfsU0_eq_filter (gipFun n d) _, rfsU1_eq_filter (gipFun n d) _]
  exact h54

/-! ## Section 4: Section 6 (`Theorem 4`) — Inclusion Matrix Rank & Dual Regularity -/

/-- **`Theorem 4` (Packaged Inclusion-Matrix Characterization of Regularity & `aMinDeg`):**
for any nonempty subset `C ⊆ Cube n`:
1. `reg C = r` iff `rank (inclusionMatrix C r) = C.card` minimally in `r : ℕ`;
2. `hilbertAffine C d = rank (inclusionMatrix C d)` for all `d`;
3. `aMinDeg Cᶜ + reg C = n`;
4. `1 ≤ reg C ↔ 2 ≤ C.card` (explicitly witnessing why singletons have `reg {x₀} = 0`). -/
theorem thm4_hilbert_and_aMinDeg_package {n r : ℕ} {C : Finset (Cube n)} (hC : C.Nonempty) :
    (reg C = r ↔ Matrix.rank (inclusionMatrix C r) = C.card ∧
      ∀ k : ℕ, k < r → Matrix.rank (inclusionMatrix C k) < C.card) ∧
    (∀ d : ℕ, hilbertAffine C d = Matrix.rank (inclusionMatrix C d)) ∧
    aMinDeg Cᶜ + reg C = n ∧
    (1 ≤ reg C ↔ 2 ≤ C.card) :=
  ⟨thm4_reg_iff_inclusion_rank C r,
   fun d => lemma3_hilbert_eq_rank_inclusion C d,
   lemma2_a_add_reg_eq hC,
   thm4_reg_pos_iff_two_le_card hC⟩

/-- **`Theorem 4` Singleton Witness:**
for every `x₀ : Cube n`, `{x₀}` has `card = 1`, `rank (inclusionMatrix {x₀} 0) = 1`, `reg {x₀} = 0`,
and `aMinDeg {x₀}ᶜ = n`. -/
theorem thm4_singleton_witness {n : ℕ} (x₀ : Cube n) :
    ({x₀} : Finset (Cube n)).card = 1 ∧
    Matrix.rank (inclusionMatrix ({x₀} : Finset (Cube n)) 0) = 1 ∧
    reg ({x₀} : Finset (Cube n)) = 0 ∧
    aMinDeg ({x₀} : Finset (Cube n))ᶜ = n := by
  have hsc := thm4_singleton_counterexample x₀
  have h2 := lemma2_a_add_reg_eq (Finset.singleton_nonempty x₀)
  rw [hsc.2.2, add_zero] at h2
  exact ⟨hsc.1, hsc.2.1, hsc.2.2, h2⟩

/-! ## Section 5: Cross-Model Cone Bridges (`Smol93`, `BBF98`, `Tarui93`, `SU05`) -/

/-- **`Smol93` Cone Bridge (`smol93_polyLe_surjective_res_bound`):**
for every `S ⊆ Cube M`, `PolyLe (ZMod 2) M (reg S)` surjects onto all functions `S → ZMod 2`,
yielding the `Smol93` Hilbert-dimension upper bound `S.card ≤ binomSum M (reg S)` and
`2 ^ M - binomSum M (reg S) ≤ Sᶜ.card`. -/
theorem smol93_card_le_binomSum_reg {M : ℕ} (S : Finset (Cube M)) :
    S.card ≤ binomSum M (reg S) ∧ 2 ^ M - binomSum M (reg S) ≤ Sᶜ.card := by
  apply smol93_polyLe_surjective_res_bound (ZMod 2) S
  intro g
  exact (reg_le_iff_interpolates (V := S) (d := reg S)).mp le_rfl g

/-- **`Smol93` Non-Surjectivity below `reg S`:**
if `k < reg S`, `PolyLe (ZMod 2) M k` cannot compute every `g : FuncSpace (ZMod 2) M` on `S`. -/
theorem smol93_polyLe_not_surjective_lt_reg {M k : ℕ} (S : Finset (Cube M)) (hk : k < reg S) :
    ¬ ∀ g : FuncSpace (ZMod 2) M, ∃ u ∈ PolyLe (ZMod 2) M k, ∀ x ∈ S, u x = g x := by
  intro hsurj
  have hle : reg S ≤ k := (reg_le_iff_interpolates (V := S) (d := k)).mpr hsurj
  omega

/-- Embed a `BBF98.GF2Poly M` multilinear polynomial as a `ZMod 2` function on `Cube M`. -/
def gf2PolyToFunc {M : ℕ} (P : PNP.BBF98.GF2Poly M) : FuncSpace (ZMod 2) M :=
  fun x => boolToField (ZMod 2) (PNP.BBF98.evalPoly P x)

-- `evalMono m x` lifts under `boolToField (ZMod 2)` directly to `monomialFun (ZMod 2) m x`.
private theorem boolToField_evalMono {M : ℕ} (m : Finset (Fin M)) (x : Fin M → Bool) :
    boolToField (ZMod 2) (PNP.BBF98.evalMono m x) = monomialFun (ZMod 2) m x := by
  rw [monomialFun_eq_ite, PNP.BBF98.evalMono]
  simp [boolToField]

-- `boolToField (ZMod 2)` converts `Bool.xor` to addition in `ZMod 2`.
private theorem boolToField_xor (a b : Bool) :
    boolToField (ZMod 2) (Bool.xor a b) = boolToField (ZMod 2) a + boolToField (ZMod 2) b := by
  cases a <;> cases b <;> decide

/-- **`BBF98` Degree Embedding:** every `P : BBF98.GF2Poly M` lies in `PolyLe (ZMod 2) M (degPoly P)`. -/
theorem gf2PolyToFunc_mem_polyLe {M : ℕ} (P : PNP.BBF98.GF2Poly M) :
    gf2PolyToFunc P ∈ PolyLe (ZMod 2) M (PNP.BBF98.degPoly P) := by
  induction P with
  | nil =>
    have h0 : gf2PolyToFunc ([] : PNP.BBF98.GF2Poly M) = 0 := by
      funext x; simp [gf2PolyToFunc, PNP.BBF98.evalPoly, boolToField]
    rw [h0]
    exact (PolyLe (ZMod 2) M _).zero_mem
  | cons S rest ih =>
    have hcons : PNP.BBF98.polyAdd [S] rest = S :: rest := rfl
    have hsum : gf2PolyToFunc (S :: rest) = monomialFun (ZMod 2) S + gf2PolyToFunc rest := by
      funext x
      have hev : PNP.BBF98.evalPoly (S :: rest) x =
          Bool.xor (PNP.BBF98.evalMono S x) (PNP.BBF98.evalPoly rest x) := by
        rw [← hcons, PNP.BBF98.evalPoly_polyAdd]
        simp [PNP.BBF98.evalPoly]
      simp only [gf2PolyToFunc, Pi.add_apply, hev, boolToField_xor, boolToField_evalMono]
    have hdeg_split : PNP.BBF98.degPoly (S :: rest) =
        max S.card (PNP.BBF98.degPoly rest) := by
      rw [← hcons, PNP.BBF98.degPoly_polyAdd]
      simp [PNP.BBF98.degPoly]
    rw [hsum, hdeg_split]
    exact (PolyLe (ZMod 2) M _).add_mem
      (monomialFun_mem_polyLe (ZMod 2) (le_max_left _ _))
      (polyLe_of_le ih (le_max_right _ _))

/-- **`BBF98` Cone Bridge (`GF2Poly` Lower Bound on `RFS_{n,h}^{MAJ}`):**
no `GF2Poly` polynomial of `degPoly < 2 ^ ((k - 1) * h)` computes `RFS_{n,h}^{MAJ}` on `rfsUp`. -/
theorem bbf98_gf2Poly_no_low_deg_rfs_maj {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (P : PNP.BBF98.GF2Poly (rfsDim (2 ^ k - 1) h))
    (hdeg : PNP.BBF98.degPoly P < 2 ^ ((k - 1) * h)) :
    ¬ ∀ x ∈ rfsUp (majFun (2 ^ k - 1)) h,
      gf2PolyToFunc P x = rfsEval (majFun (2 ^ k - 1)) h x := by
  have hdeg' : PNP.BBF98.degPoly P < ((2 ^ k - 1 + 1) / 2) ^ h := by
    rw [maj_threshold_eq_two_pow hk]; exact hdeg
  exact thm2_rfs_maj_no_low_deg hk hh hdeg' (gf2PolyToFunc P) (gf2PolyToFunc_mem_polyLe P)

/-- **`BBF98` Cone Bridge (`DecTree` Lower Bound on `RFS_{n,h}^{GIP_{n,d}}`):**
if every oracle query of length `< B` is a `GF2Poly` of degree `≤ D`, no decision tree
`T` satisfying `T.queriesLt B` and `T.depth * D < d ^ h` computes `RFS_{n,h}^{GIP_{n,d}}` on `rfsUp`. -/
theorem bbf98_decTree_no_low_deg_rfs_gip {n d h B D : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n)
    (oracleOf : Cube (rfsDim n h) → PNP.BBF98.Oracle)
    (hquery : ∀ q : PNP.BBF98.Word, q.length < B →
      ∃ P : PNP.BBF98.GF2Poly (rfsDim n h), PNP.BBF98.degPoly P ≤ D ∧
        ∀ x : Cube (rfsDim n h), PNP.BBF98.evalPoly P x = oracleOf x q)
    (T : PNP.BBF98.DecTree Bool) (hQ : T.queriesLt B) (hdep : T.depth * D < d ^ h) :
    ¬ ∀ x ∈ rfsUp (gipFun n d) h,
      boolToField (ZMod 2) (T.eval (oracleOf x)) = rfsEval (gipFun n d) h x := by
  intro hagree
  obtain ⟨P, hP_deg, hP_eval⟩ := PNP.BBF98.decTree_to_gf2Poly oracleOf hquery T hQ
  have hlt : PNP.BBF98.degPoly P < d ^ h := lt_of_le_of_lt hP_deg hdep
  apply thm3_rfs_gip_no_low_deg hd hh hdn hbound hlt (gf2PolyToFunc P) (gf2PolyToFunc_mem_polyLe P)
  intro x hx
  have hx' := hagree x hx
  simpa [gf2PolyToFunc, hP_eval x] using hx'

/-- **`BBF98` Parity-Oracle (`⊕P^A`) Cone Bridge for `RFS_{n,h}^{GIP_{n,d}}`:**
no `t`-step oracle machine whose `GF2Poly` queries have degree `≤ D` with `t * D < d ^ h` computes
`RFS_{n,h}^{GIP_{n,d}}` via `parityEval` on `rfsUp`. -/
theorem bbf98_parityEval_no_low_deg_rfs_gip {n d h D m t : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n)
    (oracleOf : Cube (rfsDim n h) → PNP.BBF98.Oracle)
    (hquery : ∀ q : PNP.BBF98.Word, q.length < t →
      ∃ P : PNP.BBF98.GF2Poly (rfsDim n h), PNP.BBF98.degPoly P ≤ D ∧
        ∀ x : Cube (rfsDim n h), PNP.BBF98.evalPoly P x = oracleOf x q)
    (p : PNP.BBF98.OracleProg) (inp : PNP.BBF98.Word) (ht : t * D < d ^ h) :
    ¬ ∀ x ∈ rfsUp (gipFun n d) h,
      boolToField (ZMod 2) (PNP.BBF98.parityEval (oracleOf x) p inp m t) =
        rfsEval (gipFun n d) h x := by
  intro hagree
  obtain ⟨P, hP_deg, hP_eval⟩ := PNP.BBF98.parityEval_to_gf2Poly oracleOf p inp m t hquery
  have hlt : PNP.BBF98.degPoly P < d ^ h := lt_of_le_of_lt hP_deg ht
  apply thm3_rfs_gip_no_low_deg hd hh hdn hbound hlt (gf2PolyToFunc P) (gf2PolyToFunc_mem_polyLe P)
  intro x hx
  simpa [gf2PolyToFunc, hP_eval x] using hagree x hx

/-- **`BBF98` Chevalley–Warning Witness Compatibility:**
`BBF98.zeroIndicatorPoly M` embeds into `PolyLe (ZMod 2) M M` with sharp degree `M`. -/
theorem bbf98_zeroIndicatorPoly_polyLe_sharp (M : ℕ) :
    PNP.BBF98.degPoly (PNP.BBF98.zeroIndicatorPoly M) = M ∧
    gf2PolyToFunc (PNP.BBF98.zeroIndicatorPoly M) ∈ PolyLe (ZMod 2) M M := by
  have hsharp := PNP.BBF98.gf2_chevalley_warning_degree_sharp M
  have hmem := gf2PolyToFunc_mem_polyLe (PNP.BBF98.zeroIndicatorPoly M)
  rw [hsharp.1] at hmem
  exact ⟨hsharp.1, hmem⟩

/-- Reduce an integer polynomial `P : Tarui93.IntPolyExpr M` modulo `2` on Boolean inputs `boolPt x`. -/
def intPolyMod2ToFunc {M : ℕ} (P : PNP.Tarui93ProbIntPolyCore.IntPolyExpr M) :
    FuncSpace (ZMod 2) M :=
  fun x => (P.eval (PNP.Tarui93ProbIntPolyCore.boolPt x) : ZMod 2)

/-- **`Tarui93` Degree Embedding:** for every `P : IntPolyExpr M`, its mod-`2` Boolean evaluation
belongs to `PolyLe (ZMod 2) M P.totalDeg`. -/
theorem intPolyMod2ToFunc_mem_polyLe {M : ℕ} (P : PNP.Tarui93ProbIntPolyCore.IntPolyExpr M) :
    intPolyMod2ToFunc P ∈ PolyLe (ZMod 2) M P.totalDeg := by
  induction P with
  | const c =>
    have hc : intPolyMod2ToFunc (M := M) (.const c) =
        (c : ZMod 2) • monomialFun (ZMod 2) (∅ : Finset (Fin M)) := by
      funext x; simp [intPolyMod2ToFunc, PNP.Tarui93ProbIntPolyCore.IntPolyExpr.eval, monomialFun]
    rw [hc]
    exact (PolyLe (ZMod 2) M _).smul_mem _
      (monomialFun_mem_polyLe (ZMod 2) (Finset.card_empty.le.trans (Nat.zero_le _)))
  | var i =>
    have hv : intPolyMod2ToFunc (M := M) (.var i) = monomialFun (ZMod 2) ({i} : Finset (Fin M)) := by
      funext x
      simp only [intPolyMod2ToFunc, PNP.Tarui93ProbIntPolyCore.IntPolyExpr.eval,
        PNP.Tarui93ProbIntPolyCore.boolPt, monomialFun, Finset.prod_singleton]
      cases x i <;> simp [boolToField]
    rw [hv]
    exact monomialFun_mem_polyLe (ZMod 2) (by simp [PNP.Tarui93ProbIntPolyCore.IntPolyExpr.totalDeg])
  | add p q ihp ihq =>
    have hadd : intPolyMod2ToFunc (M := M) (.add p q) =
        intPolyMod2ToFunc p + intPolyMod2ToFunc q := by
      funext x
      simp [intPolyMod2ToFunc, PNP.Tarui93ProbIntPolyCore.IntPolyExpr.eval]
    rw [hadd]
    exact (PolyLe (ZMod 2) M _).add_mem
      (polyLe_of_le ihp (le_max_left _ _))
      (polyLe_of_le ihq (le_max_right _ _))
  | mul p q ihp ihq =>
    have hmul : intPolyMod2ToFunc (M := M) (.mul p q) =
        intPolyMod2ToFunc p * intPolyMod2ToFunc q := by
      funext x
      simp [intPolyMod2ToFunc, PNP.Tarui93ProbIntPolyCore.IntPolyExpr.eval]
    rw [hmul, mem_polyLe_iff_mldeg_le]
    have hp := (mem_polyLe_iff_mldeg_le _).mp ihp
    have hq := (mem_polyLe_iff_mldeg_le _).mp ihq
    exact le_trans (mldeg_mul_le _ _) (Nat.add_le_add hp hq)

/-- **`Tarui93` Cone Bridge (`ProbIntPoly` Seed-Wise Lower Bound on `RFS_{n,h}^{MAJ}`):**
for any probabilistic integer polynomial `PP` with `PP.degBound < 2 ^ ((k - 1) * h)`, every random
coin word `w` fails to match `RFS_{n,h}^{MAJ}` modulo `2` across `rfsUp (majFun n) h`. -/
theorem tarui93_probIntPoly_no_low_deg_rfs_maj {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (PP : PNP.Tarui93ProbIntPolyCore.ProbIntPoly (rfsDim (2 ^ k - 1) h))
    (hdeg : PP.degBound < 2 ^ ((k - 1) * h)) (w : List Bool) :
    ¬ ∀ x ∈ rfsUp (majFun (2 ^ k - 1)) h,
      ((PP.poly w).eval (PNP.Tarui93ProbIntPolyCore.boolPt x) : ZMod 2) =
        rfsEval (majFun (2 ^ k - 1)) h x := by
  have hlt : (PP.poly w).totalDeg < ((2 ^ k - 1 + 1) / 2) ^ h := by
    rw [maj_threshold_eq_two_pow hk]
    exact lt_of_le_of_lt (PP.deg_le w) hdeg
  exact thm2_rfs_maj_no_low_deg hk hh hlt (intPolyMod2ToFunc (PP.poly w))
    (intPolyMod2ToFunc_mem_polyLe (PP.poly w))

/-- **`Tarui93` Cone Bridge (One-Sided Seed-Wise Vanishing on `RFS_{n,h}^{GIP_{n,d}}`):**
for any `PP : ProbIntPoly (rfsDim n h)` with `PP.degBound < d ^ h` and any seed `w`, `PP.poly w`
vanishes mod `2` on `rfsU0 (gipFun n d) h` iff it vanishes mod `2` on `rfsU1 (gipFun n d) h`. -/
theorem tarui93_probIntPoly_one_sided_rfs_gip {n d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n)
    (PP : PNP.Tarui93ProbIntPolyCore.ProbIntPoly (rfsDim n h))
    (hdeg : PP.degBound < d ^ h) (w : List Bool) :
    intPolyMod2ToFunc (PP.poly w) ∈ vanishingIdeal (rfsU0 (gipFun n d) h) ↔
      intPolyMod2ToFunc (PP.poly w) ∈ vanishingIdeal (rfsU1 (gipFun n d) h) :=
  thm3_rfs_gip_one_sided_vanish hd hh hdn hbound
    (lt_of_le_of_lt (PP.deg_le w) hdeg) (intPolyMod2ToFunc_mem_polyLe (PP.poly w))

/-- Embed an `SU05.MvPolyDeg 2 M r` polynomial on `Cube M` via `boolToField (ZMod 2)`. -/
noncomputable def su05PolyToFunc {M r : ℕ}
    (P : PNP.SU05ReedMullerCurvePRGCore.MvPolyDeg 2 M r) : FuncSpace (ZMod 2) M :=
  fun x => PNP.SU05ReedMullerCurvePRGCore.evalPoly P (fun i => boolToField (ZMod 2) (x i))

/-- Pointwise identity `su05PolyToFunc P = mvEvalBool P.poly` and Fermat `X^2 = X` multilinearization
without degree growth: `toMvPoly (su05PolyToFunc P)` has `totalDegree ≤ r`. -/
theorem su05_fermat_multilinear_reduction {M r : ℕ}
    (P : PNP.SU05ReedMullerCurvePRGCore.MvPolyDeg 2 M r) :
    su05PolyToFunc P = mvEvalBool P.poly ∧
    su05PolyToFunc P ∈ PolyLe (ZMod 2) M r ∧
    (toMvPoly (su05PolyToFunc P)).totalDegree ≤ r := by
  have heq : su05PolyToFunc P = mvEvalBool P.poly := rfl
  have hmem : su05PolyToFunc P ∈ PolyLe (ZMod 2) M r := by
    rw [heq]
    exact polyLe_of_le (mvEvalBool_mem_polyLe P.poly) P.deg_le
  have hdeg : (toMvPoly (su05PolyToFunc P)).totalDegree ≤ r :=
    le_trans (totalDegree_toMvPoly_le _) ((mem_polyLe_iff_mldeg_le _).mp hmem)
  exact ⟨heq, hmem, hdeg⟩

/-- **`SU05` Cone Bridge (`MvPolyDeg 2` Lower Bound & One-Sided Rigidity on `RFS_{n,h}^{MAJ}`):**
no `P : SU05.MvPolyDeg 2 (rfsDim (2^k - 1) h) r` with `r < 2 ^ ((k - 1) * h)` computes `RFS^{MAJ}`
on `rfsUp`, and vanishing on `rfsU0` forces vanishing on `rfsU1`. -/
theorem su05_mvPolyDeg_no_low_deg_rfs_maj {k h r : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hr : r < 2 ^ ((k - 1) * h))
    (P : PNP.SU05ReedMullerCurvePRGCore.MvPolyDeg 2 (rfsDim (2 ^ k - 1) h) r) :
    (¬ ∀ x ∈ rfsUp (majFun (2 ^ k - 1)) h,
        su05PolyToFunc P x = rfsEval (majFun (2 ^ k - 1)) h x) ∧
    (su05PolyToFunc P ∈ vanishingIdeal (rfsU0 (majFun (2 ^ k - 1)) h) ↔
      su05PolyToFunc P ∈ vanishingIdeal (rfsU1 (majFun (2 ^ k - 1)) h)) := by
  have hr' : r < ((2 ^ k - 1 + 1) / 2) ^ h := by
    rw [maj_threshold_eq_two_pow hk]; exact hr
  have hmem := (su05_fermat_multilinear_reduction P).2.1
  exact ⟨thm2_rfs_maj_no_low_deg hk hh hr' (su05PolyToFunc P) hmem,
    thm2_rfs_maj_one_sided_vanish hk hh hr' hmem⟩

/-- **`SU05` Cone Bridge (`MvPolyDeg 2` Lower Bound & One-Sided Rigidity on `RFS_{n,h}^{GIP}`):**
no `P : SU05.MvPolyDeg 2 (rfsDim n h) r` with `r < d ^ h` computes `RFS^{GIP_{n,d}}` on `rfsUp`,
and vanishing on `rfsU0` forces vanishing on `rfsU1`. -/
theorem su05_mvPolyDeg_no_low_deg_rfs_gip {n d h r : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hdn : d ∣ n) (hbound : d * (2 ^ (d ^ 2) + d - 1) ≤ n) (hr : r < d ^ h)
    (P : PNP.SU05ReedMullerCurvePRGCore.MvPolyDeg 2 (rfsDim n h) r) :
    (¬ ∀ x ∈ rfsUp (gipFun n d) h, su05PolyToFunc P x = rfsEval (gipFun n d) h x) ∧
    (su05PolyToFunc P ∈ vanishingIdeal (rfsU0 (gipFun n d) h) ↔
      su05PolyToFunc P ∈ vanishingIdeal (rfsU1 (gipFun n d) h)) := by
  have hmem := (su05_fermat_multilinear_reduction P).2.1
  exact ⟨thm3_rfs_gip_no_low_deg hd hh hdn hbound hr (su05PolyToFunc P) hmem,
    thm3_rfs_gip_one_sided_vanish hd hh hdn hbound hr hmem⟩

end PNP.Remscrim16RFSLowerBoundTheorem
