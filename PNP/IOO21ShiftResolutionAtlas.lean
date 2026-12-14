/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IOO21ShiftResPrelimCore
import PNP.IOO21ShiftResLowerBoundTheorem
import PNP.Urquhart87TseitinExpResLBTheorem

/-!
# Itsykson-Okhotin-Oparin (2021) Shift-Resolution Lower Bound and Separation Atlas

Zero-Mathlib flagship atlas integrating the kernel-verified formalization of Dmitry Itsykson,
Alexander Okhotin, and Vsevolod Oparin, *Computational and proof complexity of partial string
avoidability* (MFCS 2016 `doi:10.4230/LIPIcs.MFCS.2016.51`; ECCC TR20-067
`https://eccc.weizmann.ac.il/report/2020/067/`; ACM Trans. Comput. Theory 13(1):1-25, 2021,
`doi:10.1145/3442365`), strictly scoped to Sections 4.1, 4.2, and 5.1 (Theorem 24 only, with
zero black-box assumptions and zero direct `Mathlib` imports in this Atlas):

1. **`ioo21_flagship_shift_resolution_atlas`:** bundles Theorem 16 (Shift-Resolution to
   weakening-free Resolution translation), Corollary 18 (unconditional exponential Shift-Resolution
   lower bound via `Urquhart87`), Theorem 21 (exponential separation between `Shift-Resolution`
   `O(n^2)` and classical Resolution `Omega(2^n)` on `Psi_n`), Theorem 24 (general `Shift-Pi`
   lower-bound translation for any substitution-closed calculus with constant-true elimination),
   general-calculus `Omega(2^n)` hardness of `Psi_n` (Lemma 22), and the concrete Resolution
   non-vacuity instantiation `resRefutCalculus`.
2. **`ioo21_urquhart87_three_way_comparison`:** compares proof systems on the EXACT SAME
   8-regular connected expander Tseitin family `(G, sigma)` from `PNP.Urquhart87TseitinExpResLBTheorem`
   (`G.numV = 2 * m`, `G.numE = 8 * m`, `m >= 530841600`):
   - Classical DAG Resolution (`Urquhart87`) requires width `>= G.numV / 240` and size
     `>= 2^(G.numV / 14745600)`.
   - `Shift-Resolution` on `phiShiftCNF` (IOO21 Corollary 18) requires `>= 2^(G.numE / 117964800)`.
   - `Shift-Pi` on `resRefutCalculus` (IOO21 Theorem 24) requires `>= 2^(G.numE / 117964800)`.
   - `Res(xor)` / `LinearResProof` (Gaussian elimination) refutes `tseitinCNF G sigma` in
     `2 * G.numV - 1` steps.
   Contrasted directly with `Psi_n`, where `Shift-Resolution` succeeds in `O(n^2)` steps while
   every sound non-shift calculus `Pi` (including classical Resolution) requires `Omega(2^n)`.
3. **`ioo21_errata_and_controls_capstone`:** certifies all five pre-formalization audit errata
   and negative controls (`one_hole_pattern_fails_tau_control`, `[IOO21-E1, E2]` counterexample
   `stepClauses_printed_buggy_counterexample`, `[IOO21-P1-1]` carry-necessity witness
   `ioo21_p1_1_carry_next_bit_necessary`, `[LEM22-N4]` boundary witness
   `ioo21_lem22_n4_boundary_control`, and `[IOO21-E3, E4]` quadratic Shift-Resolution upper bound).
-/

set_option autoImplicit false

namespace PNP.IOO21ShiftResolutionAtlas

open PNP.IOO21ShiftResPrelimCore
open PNP.IOO21ShiftResLowerBoundTheorem
open PNP.Urquhart87ExpanderTseitinCore
open PNP.Urquhart87ResolutionClauseWidthCore
open PNP.Urquhart87TseitinExpResLBTheorem

/-- **Flagship Atlas Theorem (IOO21 Sections 4.1, 4.2, and 5.1 / Theorem 24):**
simultaneously packages:
1. Theorem 16 (`Shift-Resolution` to weakening-free Resolution with `4 * (n + 1)` factor),
2. Corollary 18 (unconditional `2^(N / 117964800)` `Shift-Resolution` lower bound via Urquhart 1987),
3. Theorem 21 (exponential separation: `Omega(2^n)` classical Resolution vs `O(n^2)`
   `Shift-Resolution` on `psiShiftCNF n hn`),
4. Theorem 24 (general `Shift-Pi` to `Pi` translation `4 * (n + 1) * s + overhead n`),
5. General-calculus `Omega(2^n)` lower bound on `psiShiftCNF n hn` for every sound `RefutCalculus`,
6. End-to-end Resolution non-vacuity instantiation of Theorem 24 on `Urquhart87`. -/
theorem ioo21_flagship_shift_resolution_atlas :
    (∀ (n : ℕ) (φ : Finset (SClause (Fin n))) (π : ShiftResProof (phiShiftCNF n φ)),
      ∃ π' : WResProof (↑φ : Set (SClause (Fin n))),
        NoWeakening π'.steps ∧ π'.size ≤ 4 * (n + 1) * π.size) ∧
    (∀ (m : ℕ), 7372800 ≤ m →
      ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
        G.numV = 2 * m ∧ G.numE = 8 * m ∧
        (∀ C ∈ tseitinCNF G σ, C.width ≤ 8) ∧
        (tseitinCNF G σ).card ≤ 256 * m ∧
        (tseitinCNF G σ).Unsat ∧
        ∀ π : ShiftResProof (phiShiftCNF G.numE (urqCNFToFinset (tseitinCNF G σ))),
          (2 : ℝ) ^ ((2 * m : ℝ) / 14745600) ≤ (4 * ((G.numE + 1 : ℕ) : ℝ)) * (π.size : ℝ) ∧
          (530841600 ≤ m → (2 : ℝ) ^ ((G.numE : ℝ) / 117964800) ≤ (π.size : ℝ))) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
      (∀ π : WResProof (psiShiftCNF n hn), 2 ^ (n - 2) < 3 * π.size) ∧
      (∃ π : ShiftResProof (psiShiftCNF n hn), π.size ≤ 1600 * n ^ 2 + 600 * n + 700)) ∧
    (∀ (K : RefutCalculus) (overhead : ℕ → ℕ), HasConstTrueElim K overhead →
      ∀ (n : ℕ) (φ : Finset (SClause (Fin n))) (π : ShiftPiProof K (phiShiftCNF n φ)),
        ∃ π' : PiProof K (↑φ : Set (SClause (Fin n))),
          π'.size ≤ 4 * (n + 1) * π.size + overhead n) ∧
    (∀ (K : RefutCalculus) (n : ℕ) (hn : 1 ≤ n) (π : PiProof K (psiShiftCNF n hn)),
      2 ^ (n - 2) < 3 * π.size) ∧
    (∀ (m : ℕ), 530841600 ≤ m →
      ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
        G.numV = 2 * m ∧ G.numE = 8 * m ∧ (tseitinCNF G σ).Unsat ∧
        ∀ π : ShiftPiProof resRefutCalculus (phiShiftCNF G.numE (urqCNFToFinset (tseitinCNF G σ))),
          (2 : ℝ) ^ ((G.numE : ℝ) / 117964800) ≤ (π.size : ℝ)) :=
  ⟨ioo21_theorem16_shift_res_lb,
   ioo21_corollary18_urquhart87_shift_res_exp_lb,
   ioo21_theorem21_exponential_separation,
   ioo21_theorem24_general_shift_pi_lb,
   ioo21_lemma22_general_calculus_lb,
   ioo21_theorem24_res_urquhart_instance⟩

/-- **IOO21-Urquhart87 Cross-Family Comparison Theorem:**
juxtaposes the hard Tseitin expander family (where shifting does NOT help Resolution, while
`Res(xor)` / Gaussian elimination succeeds linearly) with the `Psi_n` counter-avoidability family
(where shifting yields an exponential speedup over every sound non-shift calculus):
1. For every `m >= 530841600`, on the exact same 8-regular connected expander `(G, sigma)` with
   `G.numV = 2 * m` and `G.numE = 8 * m`, `tseitinCNF G sigma` is unsatisfiable and simultaneously
   requires `>= 2^(G.numV / 14745600)` in classical DAG Resolution, `>= 2^(G.numE / 117964800)`
   in `Shift-Resolution`, and `>= 2^(G.numE / 117964800)` in `Shift-Pi` (`resRefutCalculus`),
   while admitting a linear-size `LinearResProof` of exact length `2 * G.numV - 1`.
2. Conversely, for every `n >= 1`, `psiShiftCNF n hn` admits a quadratic `O(n^2)`
   `Shift-Resolution` refutation while every sound non-shift calculus `K` requires `2^(n-2) / 3`. -/
theorem ioo21_urquhart87_three_way_comparison :
    (∀ (m : ℕ), 530841600 ≤ m →
      ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
        G.numV = 2 * m ∧ G.numE = 8 * m ∧ (tseitinCNF G σ).Unsat ∧
        (∀ π : ResProof (tseitinCNF G σ),
          (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧
          (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ)) ∧
        (∀ π : ShiftResProof (phiShiftCNF G.numE (urqCNFToFinset (tseitinCNF G σ))),
          (2 : ℝ) ^ ((G.numE : ℝ) / 117964800) ≤ (π.size : ℝ)) ∧
        (∀ π : ShiftPiProof resRefutCalculus (phiShiftCNF G.numE (urqCNFToFinset (tseitinCNF G σ))),
          (2 : ℝ) ^ ((G.numE : ℝ) / 117964800) ≤ (π.size : ℝ)) ∧
        (∃ π_lin : LinearResProof G σ, π_lin.size = 2 * G.numV - 1)) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
      (∃ π : ShiftResProof (psiShiftCNF n hn), π.size ≤ 1600 * n ^ 2 + 600 * n + 700) ∧
      (∀ (K : RefutCalculus) (π : PiProof K (psiShiftCNF n hn)), 2 ^ (n - 2) < 3 * π.size)) :=
  ⟨ioo21_urquhart87_four_way_witness,
   fun n hn => ⟨ioo21_theorem21_shift_res_poly_ub n hn,
     fun K π => ioo21_lemma22_general_calculus_lb K n hn π⟩⟩

/-- **Errata and Negative Controls Capstone:**
bundles all five mechanically checked negative controls, counterexamples, and boundary witnesses
documenting the exact repairs applied to the printed paper:
1. One-hole control: `01_1` fails `tauMod` elimination (`one_hole_pattern_fails_tau_control`),
   proving two holes (`01__1`, `01__00`) are necessary in `W_n`.
2. `[IOO21-E1, E2]` counterexample: `Step_0^3(000, 011)` satisfies the printed upper bound
   `i <= n - k - 1` (`stepClausesPrintedBuggy`) while violating repaired `stepClauses` (`0 + 1 != 3`).
3. `[IOO21-P1-1]` carry-necessity control: `carryStepClauses(x, y)` and `carryStepClauses(y, z)`
   alone do not entail `carryStepClauses(x, z)` without the `i + 1` carry-exclusivity clauses.
4. `[LEM22-N4]` boundary control: `2^(n-2) / 3 = 0` for `n in {1, 2, 3}` vs `>= 1` for `n >= 4`,
   where `2^(n-2) < 2^(n-1)` keeps the MSB false across all touched blocks.
5. `[IOO21-E3, E4]` repaired quadratic `O(n^2)` upper bound witness (`<= 1600*n^2 + 600*n + 700`)
   plus `Lemma 20` linear refutation (`<= 480*n + 639`). -/
theorem ioo21_errata_and_controls_capstone :
    (∀ (n : ℕ), 1 ≤ n →
      substClause (tauMod n)
        (shiftClause 4 (forbidPattern [some false, some true, none, some true])) ≠ none) ∧
    (let x : Fin 3 → Fin 6 := fun j => ⟨j.val, by omega⟩
     let y : Fin 3 → Fin 6 := fun j => ⟨j.val + 3, by omega⟩
     let a : Fin 6 → Bool := fun v => v.val = 4 ∨ v.val = 5
     (∀ C ∈ stepClausesPrintedBuggy 3 0 (by omega) x y, C.eval a) ∧
     ¬ (∀ C ∈ stepClauses 3 0 (by omega) x y, C.eval a) ∧
     binVal 3 (a ∘ x) = 0 ∧ binVal 3 (a ∘ y) = 3) ∧
    (let a : Fin 6 → Bool := fun v => v.val = 1 ∨ v.val = 5
     (∀ C ∈ carryStepClauses (0 : Fin 6) 1 3 4, C.eval a) ∧
     (∀ C ∈ carryStepClauses (1 : Fin 6) 2 4 5, C.eval a) ∧
     ¬ (∀ C ∈ carryStepClauses (0 : Fin 6) 2 3 5, C.eval a)) ∧
    ((2 ^ (1 - 2) / 3 = 0 ∧ 2 ^ (2 - 2) / 3 = 0 ∧ 2 ^ (3 - 2) / 3 = 0 ∧ 2 ^ (4 - 2) / 3 = 1) ∧
     (∀ n : ℕ, 4 ≤ n → 1 ≤ 2 ^ (n - 2) / 3 ∧ 2 ^ (n - 2) < 2 ^ (n - 1))) ∧
    ((∀ n : ℕ, ∃ π : WResProof (Shifts (↑(wnClauses n ∪ {sepClause}) : Set (SClause ℤ))),
        π.size ≤ 480 * n + 639) ∧
     (∀ (n : ℕ) (hn : 1 ≤ n),
        ∃ π : ShiftResProof (psiShiftCNF n hn), π.size ≤ 1600 * n ^ 2 + 600 * n + 700)) :=
  ⟨one_hole_pattern_fails_tau_control,
   stepClauses_printed_buggy_counterexample,
   ioo21_p1_1_carry_next_bit_necessary,
   ioo21_lem22_n4_boundary_control,
   ⟨ioo21_lemma20_wn_sep_linear_refutation, ioo21_theorem21_shift_res_poly_ub⟩⟩

/-- **Proof-System Soundness Summary:**
collects the soundness theorems for classical Resolution with weakening (`wResProof_sound`),
`Shift-Resolution` (`shiftResProof_sound`), general `Pi`-refutations (`piLineProof_sound`),
and `Urquhart87` linear Gaussian refutations (`linearResProof_sound`). -/
theorem ioo21_soundness_summary :
    (∀ {α : Type} [DecidableEq α] {F : Set (SClause α)}, WResProof F → ∀ a : α → Bool,
      ¬ ∀ C ∈ F, C.eval a) ∧
    (∀ {F : Set (SClause ℤ)}, IsShiftClosed F → ShiftResProof F → ∀ a : ℤ → Bool,
      ¬ ∀ C ∈ F, C.eval a) ∧
    (∀ (K : RefutCalculus) {α : Type} [DecidableEq α] {Ax : Set (K.Line α)},
      PiLineProof K Ax → ∀ a : α → Bool, ¬ ∀ L ∈ Ax, K.eval a L) ∧
    (∀ {G : UrqGraph} {σ : VertexCharge G.numV}, LinearResProof G σ →
      (tseitinCNF G σ).Unsat) :=
  ⟨fun π a => wResProof_sound π a,
   fun hclosed π a => shiftResProof_sound hclosed π a,
   piLineProof_sound,
   fun π => linearResProof_sound π⟩

end PNP.IOO21ShiftResolutionAtlas
