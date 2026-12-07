/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gal01SuperpolyMonoSpanLBTheorem

/-!
# Atlas: Gál (2001) & Beimel–Gál–Paterson (1995) Monotone Span Program Theory

This atlas integrates the four-module formalization of Anna Gál (2001, *Comput. Complex.*;
preliminary *STOC* 1998) and Amos Beimel, Anna Gál, and Mike Paterson (1995, *FOCS*) on monotone
span programs over arbitrary fields `F`, bridging the new modules (`PNP.Gal01SpanSizeCharCore`,
`PNP.Gal01SelfAvoidingAndCriticalCore`, `PNP.Gal01SuperpolyMonoSpanLBTheorem`) to the existing
span program, Karchmer–Wigderson, circuit, and lifted-Tseitin developments
(`PNP.MonotoneSpanProgramAndKWCore`, `PNP.PudlakSgallSpanProgramCore`,
`PNP.StronglyExpMonotoneSpanAtlas`, and `PNP.GKRSTFNPBlackBoxAndMonotoneSeps`).

1. **Duality and Complementation Invariance (Section 1):**
   Bridging `PNP.Gal01SpanSizeCharCore` with `PNP.PudlakSgallSpanProgramCore.mspDual` and
   `spComplement`, we prove exact minimum-size invariance under monotone duality
   `minMSPSize F (monotoneDualFn f) = minMSPSize F f` (`minMSPSize_monotoneDual_eq`) and under
   Boolean negation `minSPSize F (fun x => !f x) = minSPSize F f` (`minSPSize_not_eq`), yielding
   the superpolynomial dual lower bound `gal01ExplicitFn_dual_superpoly_msp_lb`.

2. **Karchmer–Wigderson Depth, `P/poly`, and the GKRS Monotone Landscape (Section 2):**
   - Transfers the explicit superpolynomial bound to monotone Karchmer–Wigderson protocols via
     `kw_monotone_depth_iff` (`gal01_explicit_kw_depth_lb`).
   - Combines Gál's Theorem 2.1 matrix characterization over `𝔽₂` with
     `PNP.StronglyExpMonotoneSpanAtlas.f2_msp_general_circuit` to compile small `𝔽₂` matrix-rank
     decompositions into polynomial-size general circuits (`gal01_matrix_char_to_f2_circuit`).
   - Contrasts the unconditional all-field superpolynomial `mSP_F` lower bound on
     `gal01ExplicitFn` with `PNP.GKRSTFNPBlackBoxAndMonotoneSeps.liftedTseitin_msp_poly_vs_monotoneCircuit_exp`
     (`gkrs_poly_msp_vs_monotoneCircuit_and_gal01_lb`).

3. **Capstone Atlas (Section 3):**
   `Gal01MonotoneSpanAtlas` and `monotone_span_programs_gal01_atlas` assemble all four
   pillars into a single unified theorem.

## Exact Asymptotic Rate and Scope Notes

- The explicit symplectic Lagrangian construction `lagrangianFn c q` on `n = q ^ (2 * c)`
  variables (`1 ≤ c < q`, `q` prime) proves `q ^ (c * (c + 1) / 2) ≤ minMSPSize F (lagrangianFn c q)`,
  equivalently `n ^ (c + 1) ≤ (minMSPSize F (lagrangianFn c q)) ^ 4`, over **every** field `F`
  using only elementary hyperplane counting (zero character-sum or Weil-bound assumptions).
- Padding via Bertrand's postulate gives the explicit indexed family `gal01ExplicitFn n` with
  unconditional all-field superpolynomial lower bound
  `∀ d, ∃ n₀, ∀ n ≥ n₀, n ^ d < minMSPSize F (gal01ExplicitFn n)` at exact asymptotic rate
  `n^{Ω(log n / log log n)}` (explicit threshold `n₀ = (2 * (8 * d + 1)) ^ (2 * (8 * d + 1))`).
  Tightening the exponent from `Ω(log n / log log n)` to `Ω(log n)` via Paley-type graphs or
  quadratic character sums is not mechanized here.
- The characteristic contrast pairs an unconditional exact separation on the 6-variable Fano
  matroid (`minMSPSize (ZMod 2) fanoAccessFn = 6 < 7 ≤ minMSPSize F fanoAccessFn` whenever
  `(2 : F) ≠ 0`) with the published lifted expander Tseitin contrast in
  `PNP.StronglyExpMonotoneSpanAtlas`.

## References

- Anna Gál, *A characterization of span program size and improved lower bounds for monotone span
  programs*, Computational Complexity 10(4):277–296, 2001, `doi:10.1007/s000370100001`
  (preliminary version in STOC 1998, `doi:10.1145/276698.276855`).
- Amos Beimel, Anna Gál, and Mike Paterson, *Lower bounds for monotone span programs*, FOCS 1995,
  674–681, `doi:10.1109/sfcs.1995.492669`.
- Mauricio Karchmer and Avi Wigderson, *On span programs*, SCT 1993, 102–111,
  `doi:10.1109/SCT.1993.336536`.
- Pavel Pudlák and Jiří Sgall, *Algebraic models of computation and interpolation for algebraic
  proof systems*, DIMACS Series 39:279–295, 1997, `doi:10.1090/dimacs/039/15`.
-/

namespace PNP.MonotoneSpanProgramsGal01Atlas

open PNP.FiniteSearch
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps (MonotoneSpanProgram mspAccepts mspEvalBool
  mspEvalBool_eq_true_iff liftedTseitin_msp_poly_vs_monotoneCircuit_exp)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula KWProtocol kw_monotone_depth_iff)
open PNP.BoundedDepthFregeAndInterpolation (InterpCircuit)
open PNP.MonotoneSpanProgramAndKWCore (IsMonotoneFn MSPComputes MSPSizeLE formula_to_msp varLeaves)
open PNP.PudlakSgallSpanProgramCore (SpanProgram spAccepts mspDual mspDual_spec spComplement
  spComplement_spec)
open PNP.StronglyExpMonotoneSpanAtlas (f2_msp_general_circuit pitassi_robere_atlas)
open PNP.Gal01SpanSizeCharCore
open PNP.Gal01SelfAvoidingAndCriticalCore
open PNP.Gal01SuperpolyMonoSpanLBTheorem

/-! ## Section 1: Monotone Duality and Complementation Invariance -/

section DualityBridges

/-- The **monotone dual** `f^d(x) = !f(!x)` of a Boolean function `f : Assignment n → Bool`. -/
def monotoneDualFn {n : Nat} (f : Assignment n → Bool) (x : Assignment n) : Bool :=
  !f (fun i => !x i)

/-- The monotone dual of a monotone function is monotone. -/
theorem monotoneDualFn_isMonotone {n : Nat} {f : Assignment n → Bool} (hf : IsMonotoneFn f) :
    IsMonotoneFn (monotoneDualFn f) := by
  intro x y hle hx
  simp only [monotoneDualFn, Bool.not_eq_true'] at hx ⊢
  rw [Bool.eq_false_iff]
  intro hfy
  have hle' : ∀ i : Fin n, (!y i) = true → (!x i) = true := by
    intro i hyi
    cases hxi : x i with
    | false => rfl
    | true =>
        have hyt := hle i hxi
        rw [hyt] at hyi
        cases hyi
  have hfx := hf (fun i => !y i) (fun i => !x i) hle' hfy
  rw [hx] at hfx
  exact Bool.false_ne_true hfx

/-- Monotone duality is an involution: `monotoneDualFn (monotoneDualFn f) = f`. -/
theorem monotoneDualFn_involutive {n : Nat} (f : Assignment n → Bool) :
    monotoneDualFn (monotoneDualFn f) = f := by
  funext x
  simp only [monotoneDualFn, Bool.not_not]

/-- `MSPSizeLE` is preserved by monotone duality over every field `F` via
`PNP.PudlakSgallSpanProgramCore.mspDual`. -/
theorem mspSizeLE_monotoneDual_iff {F : Type} [Field F] {n : Nat}
    (f : Assignment n → Bool) (m : Nat) :
    MSPSizeLE F (monotoneDualFn f) m ↔ MSPSizeLE F f m := by
  have hdir : ∀ g : Assignment n → Bool, MSPSizeLE F g m → MSPSizeLE F (monotoneDualFn g) m := by
    rintro g ⟨P, hP, hle⟩
    refine ⟨mspDual P, fun x => ?_, ?_⟩
    · rw [(mspDual_spec P).2 x, hP (fun i => !x i)]
      simp [monotoneDualFn]
    · rw [(mspDual_spec P).1]
      exact hle
  refine ⟨fun h => ?_, hdir f⟩
  have h2 := hdir (monotoneDualFn f) h
  rwa [monotoneDualFn_involutive] at h2

/-- **Exact Monotone-Duality Invariance of `minMSPSize` (`minMSPSize_monotoneDual_eq`):**
Over every field `F`, the minimum monotone span program size of `monotoneDualFn f` equals the
minimum monotone span program size of `f`. -/
theorem minMSPSize_monotoneDual_eq (F : Type) [Field F] {n : Nat} (f : Assignment n → Bool) :
    minMSPSize F (monotoneDualFn f) = minMSPSize F f := by
  unfold minMSPSize
  congr 1
  ext m
  exact mspSizeLE_monotoneDual_iff f m

/-- **Exact Complementation Invariance of `minSPSize` (`minSPSize_not_eq`):**
Over every field `F`, the minimum general span program size of `fun x => !f x` equals the minimum
general span program size of `f`, via `PNP.PudlakSgallSpanProgramCore.spComplement`. -/
theorem minSPSize_not_eq (F : Type) [Field F] {n : Nat} (f : Assignment n → Bool) :
    minSPSize F (fun x => !f x) = minSPSize F f := by
  have hdir : ∀ g : Assignment n → Bool, ∀ m : Nat,
      SPSizeLE F g m → SPSizeLE F (fun x => !g x) m := by
    rintro g m ⟨S, hS, hle⟩
    refine ⟨spComplement S, fun x => ?_, ?_⟩
    · rw [(spComplement_spec S).2 x, hS x]
      simp
    · rw [(spComplement_spec S).1]
      exact hle
  unfold minSPSize
  congr 1
  ext m
  constructor
  · intro h
    have h2 := hdir (fun x => !f x) m h
    have hinv : (fun x => !(!f x)) = f := by funext x; exact Bool.not_not (f x)
    rwa [hinv] at h2
  · exact hdir f m

/-- **Superpolynomial All-Field Lower Bound for the Monotone Dual of `gal01ExplicitFn`:**
Over every field `F`, `monotoneDualFn (gal01ExplicitFn n)` also requires superpolynomial monotone
span program size. -/
theorem gal01ExplicitFn_dual_superpoly_msp_lb (F : Type) [Field F] :
    ∀ d : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
      n ^ d < minMSPSize F (monotoneDualFn (gal01ExplicitFn n)) := by
  intro d
  obtain ⟨n₀, hn₀⟩ := gal01_explicit_superpoly_msp_lb F d
  refine ⟨n₀, fun n hn => ?_⟩
  rw [minMSPSize_monotoneDual_eq]
  exact hn₀ n hn

end DualityBridges

/-! ## Section 2: Karchmer–Wigderson Depth, `P/poly`, and the GKRS Monotone Landscape -/

section LandscapeBridges

/-- **Super-Logarithmic Karchmer–Wigderson Protocol Depth Lower Bound (`gal01_explicit_kw_depth_lb`):**
Every monotone Karchmer–Wigderson protocol `π` solving `gal01ExplicitFn n` requires
`n ^ d < 2 ^ π.depth` for all sufficiently large `n`. -/
theorem gal01_explicit_kw_depth_lb :
    ∀ d : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∀ π : KWProtocol n, π.SolvesMonoKW (gal01ExplicitFn n) → n ^ d < 2 ^ π.depth := by
  intro d
  obtain ⟨n₀, hn₀⟩ := gal01_explicit_formula_depth_lb d
  refine ⟨max n₀ 1, fun n hn π hπ => ?_⟩
  have hn1 : 0 < n := by omega
  have hnn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨φ, hdepth, hφ⟩ := (kw_monotone_depth_iff hn1 (gal01ExplicitFn n) π.depth).mp
    ⟨π, le_rfl, hπ⟩
  have hlt := hn₀ n hnn0 φ hφ
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hdepth)

/-- **From Gál's Matrix-Rank Decomposition Over `𝔽₂` to `P/poly` (`gal01_matrix_char_to_f2_circuit`):**
If a Boolean function `f : Assignment n → Bool` admits a Gál Theorem 2.1 matrix decomposition over
`ZMod 2` of rank sum at most `m`, then `f` is computed by a well-formed general Boolean circuit
with at most `(m + 2) * (9 * (m + 1) ^ 2 + 6 * (m + 1)) + m + 2` gates. -/
theorem gal01_matrix_char_to_f2_circuit {n m : Nat} (f : Assignment n → Bool)
    (M : Fin n → Matrix (OneInput f) (ZeroInput f) (ZMod 2))
    (hsupp : ∀ i u v, (u.1 i = false ∨ v.1 i = true) → M i u v = 0)
    (hsum : ∀ u v, (∑ i : Fin n, M i u v) = 1)
    (hrk : (∑ i : Fin n, (M i).rank) ≤ m) :
    ∃ Cg : InterpCircuit n, Cg.WellFormed ∧
      Cg.size ≤ (m + 2) * (9 * (m + 1) ^ 2 + 6 * (m + 1)) + m + 2 ∧
      ∀ u, Cg.eval u = f u := by
  obtain ⟨P, hP, hrows⟩ := (gal01_msp_size_char (F := ZMod 2) f m).mpr ⟨M, hsupp, hsum, hrk⟩
  obtain ⟨Cg, hwf, hsize, heval⟩ := f2_msp_general_circuit P
  refine ⟨Cg, hwf, hsize.trans ?_, fun u => ?_⟩
  · have h1 : 9 * (P.rows + 1) ^ 2 + 6 * (P.rows + 1) ≤ 9 * (m + 1) ^ 2 + 6 * (m + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hrows 1) 2))
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hrows 1))
    have h2 : (P.rows + 2) * (9 * (P.rows + 1) ^ 2 + 6 * (P.rows + 1)) ≤
        (m + 2) * (9 * (m + 1) ^ 2 + 6 * (m + 1)) :=
      Nat.mul_le_mul (Nat.add_le_add_right hrows 2) h1
    omega
  · rw [heval u]
    cases hf : f u with
    | true => exact (mspEvalBool_eq_true_iff P u).mpr ((hP u).mpr hf)
    | false =>
        cases hPb : mspEvalBool P u with
        | false => rfl
        | true =>
            have ht := (hP u).mp ((mspEvalBool_eq_true_iff P u).mp hPb)
            rw [hf] at ht
            exact absurd ht Bool.false_ne_true

/-- **Two-Sided Monotone Span Program Landscape (`gkrs_poly_msp_vs_monotoneCircuit_and_gal01_lb`):**
Unites the published GKRS exponential separation showing `mSP_{𝔽₂}` beats monotone circuits on
lifted grid Tseitin (`liftedTseitin_msp_poly_vs_monotoneCircuit_exp`) with the unconditional
all-field superpolynomial lower bound showing `mSP_F` still requires superpolynomial size over
every field `F` on `gal01ExplicitFn`. -/
theorem gkrs_poly_msp_vs_monotoneCircuit_and_gal01_lb :
    (type_of% @liftedTseitin_msp_poly_vs_monotoneCircuit_exp) ∧
    (∀ (F : Type) [Field F] (d : Nat), ∃ n₀ : Nat, ∀ n ≥ n₀,
      n ^ d < minMSPSize F (gal01ExplicitFn n)) :=
  ⟨@liftedTseitin_msp_poly_vs_monotoneCircuit_exp, fun F _ => gal01_explicit_superpoly_msp_lb F⟩

end LandscapeBridges

/-! ## Section 3: Capstone Atlas -/

/-- The **Gál (2001) and Beimel–Gál–Paterson (1995) Monotone Span Programs Atlas**: packages all
four pillars of the formalization together with bridges to published span program, Karchmer–Wigderson,
duality, `P/poly`, and lifted-Tseitin modules. -/
structure Gal01MonotoneSpanAtlas : Prop where
  -- Pillar 1: Exact matrix-rank-sum characterization for monotone span programs (Gál 2001 Thm 2.1).
  msp_size_char : type_of% @gal01_msp_size_char
  -- Pillar 1: Exact matrix-rank-sum characterization for general span programs.
  sp_size_char : type_of% @gal01_sp_size_char
  -- Pillar 1: Exact infimum equality for `minMSPSize`.
  min_msp_rank_sum : type_of% @minMSPSize_eq_sInf_rank_sum
  -- Pillar 1: Exact share-size equivalence `minLSSSSize = minMSPSize`.
  lsss_size_equiv : type_of% @minLSSSSize_eq_minMSPSize
  -- Pillar 1: Information-theoretic counting perfect secrecy for LSSS over finite fields.
  lsss_perfect_privacy_card : type_of% @lsss_perfect_privacy_card_eq
  -- Pillar 1: Exact simulation of monotone symmetric branching programs by monotone span programs.
  msbp_simulation : type_of% @msbpToMSP_accepts_iff
  -- Pillar 1: Monotone span program lower bounds transfer to `mSBP`.
  msbp_lb_transfer : type_of% @msbp_lb_of_msp_lb
  -- Pillar 2: Direct linear-independence proof of `|ℱ| ≤ P.size` for critical families (BGP 1995).
  critical_lb_direct : type_of% @critical_family_msp_lb_direct
  -- Pillar 2: Matrix-decomposition proof of `|ℱ| ≤ ∑ rank(M_i)` for critical families.
  critical_lb_matrix : type_of% @critical_family_rank_decomp_lb
  -- Pillar 2: Second independent proof of `|ℱ| ≤ P.size` via Gál's Theorem 2.1.
  critical_lb_via_gal : type_of% @critical_family_msp_lb_via_gal01_char
  -- Pillar 2: Unconditional all-field BGP lower bound for self-avoiding families.
  self_avoiding_lb : type_of% @selfAvoiding_msp_lb
  -- Pillar 2: Gál's Theorem 3.1 rank-ratio lower bound.
  gal_rank_ratio_lb : type_of% @gal01_rank_ratio_lb
  -- Pillar 2: Gál's Theorem 3.2 matrix rank-vs-cover lifting.
  gal_rect_cover_lifting : type_of% @gal01_rect_cover_lifting
  -- Pillar 2: Monochromatic rectangle cover lifting.
  gal_monochromatic_cover_lifting : type_of% @gal01_monochromatic_rect_cover_lifting
  -- Pillar 2: `L`-intersecting anti-domination lower bound criterion.
  l_intersecting_criterion : type_of% @l_intersecting_anti_dom_msp_lb
  -- Pillar 3: Self-avoidingness of the explicit symplectic Lagrangian family `LG(c, 2c; 𝔽_q)`.
  lagrangian_self_avoiding : type_of% @lagrangianFamily_isSelfAvoiding
  -- Pillar 3: All-field quantitative lower bound `q^{c(c+1)/2} ≤ mSP_F(lagrangianFn c q)`.
  lagrangian_msp_lb : type_of% @lagrangianFn_msp_lb
  -- Pillar 3: Quantitative `n^{c+1} ≤ mSP_F^4` bound on `n = q^{2c}` variables.
  lagrangian_msp_lb_pow4 : type_of% @lagrangianFn_msp_lb_pow4
  -- Pillar 3: Validity of `gal01ExplicitFn n` as a monotone access structure.
  explicit_fn_valid : type_of% @gal01ExplicitFn_isValidAccessStructure
  -- Pillar 3: Unconditional explicit superpolynomial `mSP_F` lower bound over every field `F`.
  explicit_superpoly_msp_lb : type_of% @gal01_explicit_superpoly_msp_lb
  -- Pillar 3: Superpolynomial `LSSS` total share-size lower bound over every field `F`.
  explicit_superpoly_lsss_lb : type_of% @gal01_explicit_superpoly_lsss_lb
  -- Pillar 3: Superpolynomial monotone formula leaf-size lower bound.
  explicit_superpoly_formula_lb : type_of% @gal01_explicit_superpoly_formula_lb
  -- Pillar 3: Super-logarithmic monotone formula depth (`mNC¹`) lower bound.
  explicit_formula_depth_lb : type_of% @gal01_explicit_formula_depth_lb
  -- Pillar 3: Superpolynomial monotone symmetric branching program (`mSBP`) lower bound.
  explicit_superpoly_msbp_lb : type_of% @gal01_explicit_superpoly_msbp_lb
  -- Pillar 3: Exact unconditional characteristic-`2` vs. characteristic-`≠ 2` Fano separation.
  fano_char_separation : type_of% @fano_char2_vs_odd_char_separation
  -- Pillar 3: Characteristic contrast pairing all-field LB with Fano and lifted Tseitin.
  characteristic_contrast : type_of% @gal01_vs_tseitin_characteristic_contrast
  -- Pillar 4: Monotone-duality invariance of `minMSPSize` via `PudlakSgallSpanProgramCore`.
  monotone_dual_invariance : type_of% @minMSPSize_monotoneDual_eq
  -- Pillar 4: Complementation invariance of `minSPSize` via `PudlakSgallSpanProgramCore`.
  complement_invariance : type_of% @minSPSize_not_eq
  -- Pillar 4: Superpolynomial lower bound for the monotone dual of `gal01ExplicitFn`.
  dual_superpoly_lb : type_of% @gal01ExplicitFn_dual_superpoly_msp_lb
  -- Pillar 4: Super-logarithmic Karchmer–Wigderson protocol depth lower bound.
  explicit_kw_depth_lb : type_of% @gal01_explicit_kw_depth_lb
  -- Pillar 4: `𝔽₂` matrix-rank decomposition to `P/poly` general circuit bridge.
  f2_matrix_to_ppoly : type_of% @gal01_matrix_char_to_f2_circuit
  -- Pillar 4: Two-sided monotone landscape uniting GKRS separation and all-field LB.
  gkrs_landscape_bridge : type_of% @gkrs_poly_msp_vs_monotoneCircuit_and_gal01_lb
  -- Pillar 4: Published monotone formula simulation (`MonotoneSpanProgramAndKWCore`).
  published_formula_simulation : type_of% @formula_to_msp
  -- Pillar 4: Published Pitassi–Robere strongly exponential atlas (`StronglyExpMonotoneSpanAtlas`).
  published_pitassi_robere_atlas : PNP.StronglyExpMonotoneSpanAtlas.PitassiRobereAtlas

/-- **Capstone Theorem (`monotone_span_programs_gal01_atlas`):**
All four pillars of the Gál (2001) and Beimel–Gál–Paterson (1995) monotone span program
formalization and their cross-module bridges hold unconditionally. -/
theorem monotone_span_programs_gal01_atlas : Gal01MonotoneSpanAtlas where
  msp_size_char := @gal01_msp_size_char
  sp_size_char := @gal01_sp_size_char
  min_msp_rank_sum := @minMSPSize_eq_sInf_rank_sum
  lsss_size_equiv := @minLSSSSize_eq_minMSPSize
  lsss_perfect_privacy_card := @lsss_perfect_privacy_card_eq
  msbp_simulation := @msbpToMSP_accepts_iff
  msbp_lb_transfer := @msbp_lb_of_msp_lb
  critical_lb_direct := @critical_family_msp_lb_direct
  critical_lb_matrix := @critical_family_rank_decomp_lb
  critical_lb_via_gal := @critical_family_msp_lb_via_gal01_char
  self_avoiding_lb := @selfAvoiding_msp_lb
  gal_rank_ratio_lb := @gal01_rank_ratio_lb
  gal_rect_cover_lifting := @gal01_rect_cover_lifting
  gal_monochromatic_cover_lifting := @gal01_monochromatic_rect_cover_lifting
  l_intersecting_criterion := @l_intersecting_anti_dom_msp_lb
  lagrangian_self_avoiding := @lagrangianFamily_isSelfAvoiding
  lagrangian_msp_lb := @lagrangianFn_msp_lb
  lagrangian_msp_lb_pow4 := @lagrangianFn_msp_lb_pow4
  explicit_fn_valid := @gal01ExplicitFn_isValidAccessStructure
  explicit_superpoly_msp_lb := @gal01_explicit_superpoly_msp_lb
  explicit_superpoly_lsss_lb := @gal01_explicit_superpoly_lsss_lb
  explicit_superpoly_formula_lb := @gal01_explicit_superpoly_formula_lb
  explicit_formula_depth_lb := @gal01_explicit_formula_depth_lb
  explicit_superpoly_msbp_lb := @gal01_explicit_superpoly_msbp_lb
  fano_char_separation := @fano_char2_vs_odd_char_separation
  characteristic_contrast := @gal01_vs_tseitin_characteristic_contrast
  monotone_dual_invariance := @minMSPSize_monotoneDual_eq
  complement_invariance := @minSPSize_not_eq
  dual_superpoly_lb := @gal01ExplicitFn_dual_superpoly_msp_lb
  explicit_kw_depth_lb := @gal01_explicit_kw_depth_lb
  f2_matrix_to_ppoly := @gal01_matrix_char_to_f2_circuit
  gkrs_landscape_bridge := @gkrs_poly_msp_vs_monotoneCircuit_and_gal01_lb
  published_formula_simulation := @formula_to_msp
  published_pitassi_robere_atlas := pitassi_robere_atlas

end PNP.MonotoneSpanProgramsGal01Atlas
