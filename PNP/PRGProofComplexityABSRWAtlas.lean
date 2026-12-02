/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABSRWGeneratorTautologyCore
import PNP.ABSRWNWResolutionWidthSizeLB
import PNP.ABSRWNWPolynomialCalculusLB
import PNP.BSWWidthSizeAndExpanderRes
import PNP.AlekhnovichRazborovExpanderPC
import PNP.GrigorievTseitinAlgebraicAtlas
import PNP.StructuredPHPAndHardTautologiesAtlas

/-!
# Atlas: Pseudorandom Generators in Propositional Proof Complexity (ABSRW 2004)

This capstone atlas unites our three-pillar mechanization of Alekhnovich, Ben-Sasson, Razborov,
and Wigderson (*FOCS* 2000; *SIAM J. Comput.* 34(1):67–88, 2004) on the proof-complexity hardness
of Nisan–Wigderson pseudorandom generator tautologies `τ(NW_f)_b` with published companion atlases
in Resolution, Polynomial Calculus, Tseitin algebraic lower bounds, and structured PHP / iterable
generators:

1. **Pillar I — Generator Tautologies, Boundary Expansion, & Local Consistency
   (`absrw_generator_tautology_pillar`):**
   - `BipartiteGenGraph m n d`, exact `F2Matrix` correspondence, and the choice-free degree-`8`
     `(n / 604, 2)`-boundary-expanding stretching graph `explicitNWGenGraph n hn` (`m = 2 * n`).
   - Exact Boolean semantics of `tauCNF G f b` (`≤ m * 2 ^ d` width-`d` clauses, `Nodup`,
     unsatisfiable iff `b ∉ range(NW_{G, f})`) and `tauPolySys F G f b` (degree `≤ d`, zero-locus
     equivalence over every nontrivial commutative ring `F`).
   - Pigeonhole non-surjectivity (`exists_nonOutput_of_lt`), predicate sensitivity (`xorPred d`),
     non-`𝔽₂`-affine `(d - 1)`-immune predicates (`xorAndPred d hd`, `xorAnd3Pred`), and peeling
     local satisfiability (`tauCNF_locally_sat_of_expansion`,
     `tauCNF_locally_sat_of_kImmune_expansion`, `LocalConsistencyStrategy`).

2. **Pillar II — Resolution (`DAGRes` & `TreeRes`) Width & Exponential Size Lower Bounds
   (`absrw_nw_resolution_lb_pillar`):**
   - General `(r, c)`-boundary-expander width lower bounds: `absrw_nw_res_width_lb`
     (`c * (r / 2 + 1) ≤ π.width` for full-sensitive predicates) and
     `absrw_nw_kImmune_res_width_lb` (`(c + k - d) * (r / 2 + 1) ≤ π.width` for `k`-immune
     predicates with `d < c + k`), lifted via Ben-Sasson–Wigderson size–width tradeoffs.
   - Unconditional explicit-expander `Ω(n)` width and `2^{Ω(n)}` `DAGRes` & `TreeRes` size lower
     bounds for **every** non-output `b ∉ range(NW_{G, f})` on both linear `xorPred 8`
     (`absrw_explicit_nw_xor_dagRes_exp_lb`) and non-`𝔽₂`-affine `7`-immune `xorAndPred 8 _`
     (`absrw_explicit_nw_nonlinear_dagRes_exp_lb`), plus the `3`-ary `x₀ ⊕ (x₁ ∧ x₂)` bound
     (`absrw_nw_xorAnd3_res_width_size_lb`).

3. **Pillar III — Polynomial Calculus (`PC_F` / `PCR_F`) Lower Bounds & `PC_{𝔽₂}` Dichotomy
   (`absrw_nw_pc_lb_and_dichotomy_pillar`):**
   - Characteristic `≠ 2`: unconditional `Ω(n)` `PC_F`/`PCR_F` degree and `2^{Ω(n)}` `PCR_F`
     monomial-size lower bounds on `tauPolySys F G xor b` / `tauCNF G xor b` for every non-output
     `b` (`absrw_nw_xor_pc_pcr_deg_lb`, `absrw_explicit_nw_xor_pc_pcr_exp_lb`).
   - Characteristic `≠ 3` (including `𝔽₂`!): unconditional `Ω(n)` `PC_F`/`PCR_F` degree and
     `2^{Ω(n)}` `PCR_F` size lower bounds on the ternary `MOD_3` NW generator tautology
     `tauMod3CNF G b` (`absrw_nw_mod3_pc_pcr_deg_lb`, `absrw_explicit_nw_mod3_pc_pcr_exp_lb`).
   - All fields `[Field F]` simultaneously: uniform field-independent `Ω(n)` `PC_F`/`PCR_F` degree
     and `2^{Ω(n)}` `PCR_F` size lower bounds on the selector-guarded `tauAllFieldNWCNF G b2 b3`
     (`absrw_explicit_nw_all_fields_pc_pcr_exp_lb`).
   - **Linear-vs.-Non-Linear `PC_{𝔽₂}` Dichotomy (`absrw_pc_f2_linear_vs_nonlinear_dichotomy`):**
     on the exact same explicit `(n / 604, 2)`-boundary expander `explicitNWGenGraph n hn`, linear
     `NW_{XOR}` collapses to constant degree `≤ 8` in `PC_{𝔽₂}` (`absrw_nw_xor_pc_f2_const_deg_ub`)
     while non-linear `NW_{MOD_3}` remains `Ω(n)`-degree and `2^{Ω(n)}`-size hard in `PC_{𝔽₂}` /
     `PCR_{𝔽₂}`.

4. **Pillar IV — Published Proof-Complexity Bridges (`absrw_published_bridges_pillar`):**
   - Bridges verbatim to `BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb`,
     `AlekhnovichRazborovExpanderPC.pcr_prime_field_incomparability` and
     `universalExpanderKCNF_pcr_exp_lb_all_fields`,
     `GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas`, and
     `StructuredPHPAndHardTautologiesAtlas.krajicek_structured_php_grand_atlas`.

## Scope & Parameter Notes

- Explicit-expander asymptotic bounds use the choice-free degree-`8` `(n / 604, 2)`-boundary
  expander `explicitNWGenGraph n hn` (`m = 2 * n`), yielding concrete explicit threshold constants
  (`C = 60,000,000` for Resolution and `C = 240,500,000` for `PC_F`/`PCR_F`) without optimizing
  constant factors.
- In `PC_F` / `PCR_F`, the `char(F) ≠ 2` lower bound targets the direct binary `tauCNF`/`tauPolySys`
  encoding of `NW_{XOR}`, while the `char(F) = 2` (and all-field) lower bounds use the ternary
  `MOD_3` base gadget `tauMod3CNF` (and selector combination `tauAllFieldNWCNF`), cleanly
  contrasting the degree-`≤ 8` `PC_{𝔽₂}` collapse of `NW_{XOR}` against `Ω(n)` hardness in
  characteristic `2`. General non-binomial `PC_{𝔽₂}` immunity for arbitrary binary Boolean
  predicates (such as `xorAndPred`) is outside the binomial/group-algebra `R`-operator engine
  and left as a clearly delimited future extension.

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2004),
  *"Pseudorandom generators in propositional proof complexity"*, SIAM J. Comput. 34(1):67–88,
  `doi:10.1137/s0097539701389944` (*FOCS* 2000, pp. 43–53, `doi:10.1109/sfcs.2000.892064`).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  J. ACM 48(2):149–169 (*STOC* 1999).
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *"Linear gaps between
  degrees for the polynomial calculus modulo distinct primes"*, J. Comput. Syst. Sci. 62(2):267–289.
- Michael Alekhnovich and Alexander A. Razborov (2001), *"Lower bounds for polynomial calculus:
  non-binomial case"*, *FOCS* 2001, pp. 290–299.
-/

namespace PNP.PRGProofComplexityABSRWAtlas

open PNP.ABSRWGeneratorTautologyCore
open PNP.ABSRWNWResolutionWidthSizeLB
open PNP.ABSRWNWPolynomialCalculusLB

/-- **Pillar I (`absrw_generator_tautology_pillar`):**
packages bipartite generator tautology encodings (`tauCNF`, `tauPolySys`), pigeonhole
non-surjectivity, explicit `(n / 604, 2)`-boundary expansion, non-`𝔽₂`-affine `(d - 1)`-immune
predicates (`xorAndPred`), and peeling local satisfiability / `r`-consistency strategies. -/
theorem absrw_generator_tautology_pillar :
    (type_of% @exists_nonOutput_of_lt) ∧
    (type_of% @tauCNF_unsat_iff) ∧
    (type_of% @tauPolySys_no_bool_sol_iff) ∧
    (type_of% @explicitNWGenGraph_boundary_expansion) ∧
    (type_of% @xorPred_fullSensitive) ∧
    (type_of% @xorAndPred_not_f2_affine) ∧
    (type_of% @xorAndPred_kImmune) ∧
    (type_of% @tauCNF_locally_sat_of_expansion) ∧
    (type_of% @tauCNF_locally_sat_of_kImmune_expansion) ∧
    (type_of% @exists_localConsistencyStrategy_of_expansion) :=
  ⟨@exists_nonOutput_of_lt,
   @tauCNF_unsat_iff,
   @tauPolySys_no_bool_sol_iff,
   @explicitNWGenGraph_boundary_expansion,
   @xorPred_fullSensitive,
   @xorAndPred_not_f2_affine,
   @xorAndPred_kImmune,
   @tauCNF_locally_sat_of_expansion,
   @tauCNF_locally_sat_of_kImmune_expansion,
   @exists_localConsistencyStrategy_of_expansion⟩

/-- **Pillar II (`absrw_nw_resolution_lb_pillar`):**
packages ABSRW's general boundary-expander Resolution width bounds (`absrw_nw_res_width_lb`,
`absrw_nw_kImmune_res_width_lb`), parametric BSW width–size lifts, unconditional explicit-expander
`Ω(n)` width and `2^{Ω(n)}` `DAGRes`/`TreeRes` size lower bounds for both linear `NW_{XOR}` and
non-linear `7`-immune `NW_{xorAnd}`, and the `3`-ary `x₀ ⊕ (x₁ ∧ x₂)` bound. -/
theorem absrw_nw_resolution_lb_pillar :
    (type_of% @absrw_nw_res_width_lb) ∧
    (type_of% @absrw_nw_kImmune_res_width_lb) ∧
    (type_of% @absrw_nw_kImmune_res_width_size_lb) ∧
    (type_of% @absrw_explicit_nw_xor_dagRes_exp_lb) ∧
    (type_of% @absrw_explicit_nw_nonlinear_dagRes_exp_lb) ∧
    (type_of% @absrw_nw_xorAnd3_res_width_size_lb) :=
  ⟨@absrw_nw_res_width_lb,
   @absrw_nw_kImmune_res_width_lb,
   @absrw_nw_kImmune_res_width_size_lb,
   @absrw_explicit_nw_xor_dagRes_exp_lb,
   @absrw_explicit_nw_nonlinear_dagRes_exp_lb,
   @absrw_nw_xorAnd3_res_width_size_lb⟩

/-- **Pillar III (`absrw_nw_pc_lb_and_dichotomy_pillar`):**
packages ABSRW's Polynomial Calculus (`PC_F` / `PCR_F`) lower bounds across `char(F) ≠ 2`
(`NW_{XOR}`), `char(F) ≠ 3` including `𝔽₂` (`NW_{MOD_3}`), and all fields simultaneously
(`tauAllFieldNWCNF`), together with the constant-degree `PC_{𝔽₂}` collapse of linear `NW_{XOR}`
and the linear-vs.-nonlinear `PC_{𝔽₂}` dichotomy. -/
theorem absrw_nw_pc_lb_and_dichotomy_pillar :
    (type_of% @absrw_nw_xor_pc_pcr_deg_lb) ∧
    (type_of% @absrw_explicit_nw_xor_pc_pcr_exp_lb) ∧
    (type_of% @absrw_nw_xor_pc_f2_const_deg_ub) ∧
    (type_of% @absrw_nw_mod3_pc_pcr_deg_lb) ∧
    (type_of% @absrw_explicit_nw_mod3_pc_pcr_exp_lb) ∧
    (type_of% @absrw_explicit_nw_all_fields_pc_pcr_exp_lb) ∧
    (type_of% @absrw_pc_f2_linear_vs_nonlinear_dichotomy) :=
  ⟨@absrw_nw_xor_pc_pcr_deg_lb,
   @absrw_explicit_nw_xor_pc_pcr_exp_lb,
   @absrw_nw_xor_pc_f2_const_deg_ub,
   @absrw_nw_mod3_pc_pcr_deg_lb,
   @absrw_explicit_nw_mod3_pc_pcr_exp_lb,
   @absrw_explicit_nw_all_fields_pc_pcr_exp_lb,
   @absrw_pc_f2_linear_vs_nonlinear_dichotomy⟩

/-- **Pillar IV (`absrw_published_bridges_pillar`):**
joins the published Resolution, Polynomial Calculus, Tseitin algebraic, and structured-PHP /
proof-complexity-generator companion results verbatim by type. -/
theorem absrw_published_bridges_pillar :
    (type_of% @PNP.BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb) ∧
    (type_of% @PNP.AlekhnovichRazborovExpanderPC.pcr_prime_field_incomparability) ∧
    (type_of% @PNP.AlekhnovichRazborovExpanderPC.universalExpanderKCNF_pcr_exp_lb_all_fields) ∧
    (type_of% @PNP.GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas) ∧
    (type_of% @PNP.StructuredPHPAndHardTautologiesAtlas.krajicek_structured_php_grand_atlas) :=
  ⟨PNP.BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb,
   PNP.AlekhnovichRazborovExpanderPC.pcr_prime_field_incomparability,
   PNP.AlekhnovichRazborovExpanderPC.universalExpanderKCNF_pcr_exp_lb_all_fields,
   PNP.GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas,
   PNP.StructuredPHPAndHardTautologiesAtlas.krajicek_structured_php_grand_atlas⟩

/-- **ABSRW PRG Proof Complexity Grand Atlas (`prg_proof_complexity_absrw_grand_atlas`):**
unified four-pillar capstone theorem combining:
1. Bipartite `NW` generator tautology encodings, boundary expansion, `k`-immunity, and peeling
   local consistency (`absrw_generator_tautology_pillar`),
2. Unconditional `Ω(n)` width and `2^{Ω(n)}` `DAGRes`/`TreeRes` lower bounds for linear and
   non-linear resilient `NW` generators (`absrw_nw_resolution_lb_pillar`),
3. Unconditional all-field `Ω(n)` degree and `2^{Ω(n)}` size `PC_F`/`PCR_F` lower bounds and the
   linear-vs.-nonlinear `PC_{𝔽₂}` dichotomy (`absrw_nw_pc_lb_and_dichotomy_pillar`), and
4. Published Resolution, `PC`/`PCR`, Grigoriev–Tseitin, and structured-PHP proof-complexity
   bridges (`absrw_published_bridges_pillar`). -/
theorem prg_proof_complexity_absrw_grand_atlas :
    (type_of% @absrw_generator_tautology_pillar) ∧
    (type_of% @absrw_nw_resolution_lb_pillar) ∧
    (type_of% @absrw_nw_pc_lb_and_dichotomy_pillar) ∧
    (type_of% @absrw_published_bridges_pillar) :=
  ⟨absrw_generator_tautology_pillar,
   absrw_nw_resolution_lb_pillar,
   absrw_nw_pc_lb_and_dichotomy_pillar,
   absrw_published_bridges_pillar⟩

end PNP.PRGProofComplexityABSRWAtlas
