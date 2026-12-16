/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RS59FiniteAutomataCore
import PNP.RS59TwoWayCrossingTableCore
import PNP.Minsky61CounterMachineCore
import PNP.Almagor24CounterNetDimensionCore
import PNP.AlmagorCY25TwoWayOneCounterNetsCore
import PNP.AlmagorCY25DPAndMinskyTheorem
import PNP.AlmagorCY25PumpingAndSepTheorem

/-!
# Two-Way One-Counter Nets Synthesis Atlas (`PNP.AlmagorCY25TwoWayOneCounterNetsAtlas`)

Zero-direct-`Mathlib` synthesis module aggregating the complete formalization of:

- Shaull Almagor, Michaël Cadilhac, and Asaf Yeshurun,
  *"Two-Way One-Counter Nets Revisited"*, in *33rd EACSL Annual Conference on Computer Science Logic
  (CSL 2025)*, *LIPIcs* Vol. 326, Article 19, pp. 19:1–19:25
  (`https://doi.org/10.4230/LIPIcs.CSL.2025.19`, `arXiv:2410.22845v2`, including Appendix C).

## Contents

1. **Cross-Anchor Expressiveness & Hierarchy Synthesis (`RS59` + `Almagor24` + `AlmagorCY25`):**
   - Bridges `TwoWayDFA` through Shepherdson–Rabin–Scott crossing tables (`shepherdsonDFA`, exact
     `(|Q| + 1)^{|Q| + 1}` cardinality) into `2-DOCN` (`twoWayDFAToTwoWayOCN`, `twoWayDFA_in2DOCN`).
   - Combines the `2-OCN` inclusion lattice (`Sweeping 2-DOCN ⊆ 2-DOCN, Sweeping 2-OCN ⊆ 2-OCN`,
     `1-OCN ⊆ Sweeping 2-OCN`) with `Almagor24` (`0-CN = Reg ⊊ 1-CN ⊊ 2-CN`, `2-DCN ⊊ 2-CN`),
     `Example 1` (`{a^n b^n}`), `Example 2` (`L₂`), `Corollary 16` (`1-OCN \ 2-DOCN`), and
     `Proposition 12` (sweeping `2-DOCN` nonsemilinearity).
2. **Decision Problems & Reductions (`Theorem 8`, `Fig. 4`, & `Theorem 3` via `Minsky61`):**
   - Packages the polynomial-time DP membership decider (`dpDecide2OCN`, `thm8_dp_membership_iff`,
     `thm8_dp_polytime_bound`) alongside `minimal_accept_dichotomy` and the `Fig. 4` exponential
     shortest accepting run (`2^k + 3`).
   - Connects `Minsky61.minsky_k_to_2_simulation` (`k`-CM to `2`-CM compilation) with `Theorem 3`
     (`minskyTo2DOCN`, `thm3_minsky2CM_halts_iff_nonempty`) for `2-DOCN` emptiness undecidability.
3. **Unified Atlas Package & Ground Checks (`AlmagorCY25TwoWayOneCounterNetsPackage`):**
   - Master theorem `almagor_cadilhac_yeshurun_2025_atlas` plus kernel-checked `decide` / `rfl`
     ground sanity checks (`almagorCY25_ground_sanity_checks`).
-/

set_option autoImplicit false

namespace PNP.AlmagorCY25TwoWayOneCounterNetsAtlas

open PNP.RS59FiniteAutomataCore
open PNP.RS59FiniteAutomataCore.TwoWayDFA
open PNP.RS59TwoWayCrossingTableCore
open PNP.Minsky61
open PNP.Almagor24CounterNetDimensionCore
open PNP.AlmagorCY25TwoWayOneCounterNetsCore
open PNP.AlmagorCY25DPAndMinskyTheorem
open PNP.AlmagorCY25PumpingAndSepTheorem

/-! ## Section 1: Cross-Anchor Expressiveness & Hierarchy Synthesis -/

section ExpressivenessAndHierarchy

/-- **Two-Way DFA, Shepherdson Crossing-Table, and `2-DOCN` Bridge:**
Every `TwoWayDFA Q α` over finite `Q` and `α` compiles to both the one-way `shepherdsonDFA M`
(with exact state count `(|Q| + 1)^{|Q| + 1}`) and the counter-zero `2-DOCN`
`twoWayDFAToTwoWayOCN M`, placing `{w | M.accepts w}` in `In2DOCN`. -/
theorem twoWayDFA_shepherdson_2DOCN_bridge {Q α : Type}
    [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α] (M : TwoWayDFA Q α) :
    (∀ w : List α, (twoWayDFAToTwoWayOCN M).accepts w ↔ (shepherdsonDFA M).accepts w) ∧
    (∀ w : List α, (shepherdsonDFA M).accepts w ↔ M.accepts w) ∧
    (∀ w : List α, (twoWayDFAToTwoWayOCN M).accepts w ↔ M.accepts w) ∧
    Fintype.card (CrossingTable Q) = (Fintype.card Q + 1) ^ (Fintype.card Q + 1) ∧
    In2DOCN {w | M.accepts w} :=
  ⟨fun w => twoWayDFAToTwoWayOCN_iff_shepherdson M w,
   fun w => shepherdson_2dfa_to_1dfa M w,
   fun w => (twoWayDFAToTwoWayOCN_iff_shepherdson M w).trans (shepherdson_2dfa_to_1dfa M w),
   shepherdsonDFA_card_eq (Q := Q),
   twoWayDFA_in2DOCN M⟩

/-- **Inclusion Lattice for Two-Way One-Counter Nets (`Sweeping 2-DOCN`, `2-DOCN`, `Sweeping 2-OCN`,
`2-OCN`, and `1-OCN`):** Packages all structural inclusions across the `2-OCN` subclasses and the
one-way `CounterNet` embedding `1-OCN ⊆ Sweeping 2-OCN`. -/
theorem twoWayOCN_inclusion_lattice {α : Type} [Finite α] (L : Language α) :
    (InSweeping2DOCN L → In2DOCN L ∧ InSweeping2OCN L ∧ In2OCN L) ∧
    (In2DOCN L → In2OCN L) ∧
    (InSweeping2OCN L → In2OCN L) ∧
    (InKCN 1 L → InSweeping2OCN L ∧ In2OCN L) :=
  ⟨fun h => ⟨h.toIn2DOCN, h.toInSweeping2OCN, h.toIn2DOCN.toIn2OCN⟩,
   fun h => h.toIn2OCN,
   fun h => h.toIn2OCN,
   fun h => let hs := in1OCN_subset_inSweeping2OCN h; ⟨hs, hs.toIn2OCN⟩⟩

/-- **Combined `Almagor24` + `AlmagorCY25` Counter-Net Separation Synthesis:**
Combines the one-way dimension hierarchy (`0-CN = Reg ⊊ 1-CN ⊊ 2-CN`, `2-DCN ⊊ 2-CN`) with the
two-way `AlmagorCY25` witnesses:
1. `Example 1`: `{a^n b^n}` lies in `Sweeping 2-DOCN`.
2. `Example 2`: `ex2Lang` lies in `2-OCN`.
3. `Corollary 16`: `cor16Lang` separates `1-OCN` and `Sweeping 2-OCN` from `2-DOCN`.
4. `Proposition 12`: `prop12Lang` lies in `Sweeping 2-DOCN` with nonsemilinear Parikh image. -/
theorem almagor24_almagorCY25_separation_synthesis :
    (∀ k : ℕ, ∃ L : Language (DimSepAlpha (k + 1)), InKDCN (k + 1) L ∧ ¬ InKCN k L) ∧
    (InKCN 2 primeTwoLang ∧ ¬ InKDCN 2 primeTwoLang) ∧
    InSweeping2DOCN {w : List Ex1Sym | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b} ∧
    In2OCN ex2Lang ∧
    (InKCN 1 cor16Lang ∧ InSweeping2OCN cor16Lang ∧ ¬ In2DOCN cor16Lang) ∧
    (InSweeping2DOCN prop12Lang ∧ ¬ ∃ sets, parikhImage prop12Lang = SemilinearSet sets) :=
  ⟨fun k => ⟨dimSepLang (k + 1), dimSepLang_inKDCN (k + 1), dimSepLang_not_inKCN_pred k⟩,
   twoDCN_ssubset_twoCN,
   ex1_anbn_in_2DOCN,
   ex2_in_2OCN,
   ⟨⟨Fin 6, inferInstance, cor16Net, cor16Net_language⟩,
     in1OCN_subset_inSweeping2OCN ⟨Fin 6, inferInstance, cor16Net, cor16Net_language⟩,
     cor16Lang_not_in_2DOCN⟩,
   ⟨⟨Fin 31, inferInstance, prop12DOCN, prop12DOCN_isWellFormed, prop12DOCN_isDeterministic,
       prop12DOCN_isSweeping, prop12DOCN_language_eq⟩,
     thm_prop12_parikh_not_semilinear⟩⟩

end ExpressivenessAndHierarchy

/-! ## Section 2: `Theorem 8` DP Membership, `Fig. 4`, & `Theorem 3` (`Minsky61`) Synthesis -/

section DecisionProblemsAndReductions

/-- **`Theorem 8` Membership DP & `Fig. 4` Exponential Shortest Run Synthesis:**
Packages the exact polynomial-time membership decider `dpDecide2OCN` (`thm8_dp_membership_iff`),
its explicit `O(|w|^5 * |Q|^5 * |Δ|)` work bound (`thm8_dp_polytime_bound`), and the `Fig. 4`
witness family `fig4Net k` whose shortest accepting run has exact length `2^k + 3` for `k ≥ 1`. -/
theorem thm8_dp_and_fig4_synthesis :
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
      (A : TwoWayOCN Q α) (w : List α),
      dpDecide2OCN A w = true ↔ A.accepts w) ∧
    (∀ {Q α : Type} [Fintype Q] (A : TwoWayOCN Q α) (w : List α),
      dpDecideWorkOps A w ≤
        16 * (w.length + 2) ^ 5 * (Fintype.card Q + 1) ^ 5 * (A.trans.length + 1)) ∧
    (∀ k : ℕ, (fig4Net k).IsWellFormed) ∧
    (∀ k : ℕ, (fig4Net k).accepts [.a, .b] ∧
      (1 ≤ k →
        (∃ c_end, (fig4Net k).Steps (fullTape [.a, .b]) (2 ^ k + 3) ⟨0, 0, 0⟩ c_end ∧
          c_end.q = 2) ∧
        ∀ n c_end, (fig4Net k).Steps (fullTape [.a, .b]) n ⟨0, 0, 0⟩ c_end →
          c_end.q = 2 → 2 ^ k + 3 ≤ n)) :=
  ⟨@thm8_dp_membership_iff,
   @thm8_dp_polytime_bound,
   fig4Net_wellFormed,
   fun k => let h := fig4Net_shortest_accept k; ⟨h.1, fun hk => ⟨(h.2.2 hk).2.2.1, (h.2.2 hk).2.2.2⟩⟩⟩

/-- **`Minsky61` + `Theorem 3` (`2-DOCN` Emptiness Undecidability) Cross-Anchor Bridge:**
Combines Minsky's constructive `k`-counter to `2`-counter compilation (`minsky_k_to_2_simulation`)
with `AlmagorCY25` `Theorem 3` (`minskyTo2DOCN`, `thm3_minsky2CM_halts_iff_nonempty`), showing that
every `Minsky2CM` reduces to an endmarker well-formed deterministic `2-DOCN` whose language is
non-empty iff `M` halts from `zeroConfig 2`. -/
theorem minsky_kCM_to_2DOCN_nonemptiness :
    (∀ {k : ℕ} (M : MinskyMachine k) (c : MinskyConfig k),
      MinskyHaltsFrom M c ↔ MinskyHaltsFrom (compileKTo2 M) (encodeKTo2Cfg M c)) ∧
    (∀ M : Minsky2CM,
      (minskyTo2DOCN M).IsWellFormed ∧
      (minskyTo2DOCN M).IsDeterministic ∧
      (MinskyHaltsFrom M (zeroConfig 2) ↔ ∃ w : List MinskySym, (minskyTo2DOCN M).accepts w)) :=
  ⟨fun M c => (minsky_k_to_2_simulation M c).1,
   fun M => ⟨minskyTo2DOCN_wellFormed M, minskyTo2DOCN_isDeterministic M,
     thm3_minsky2CM_halts_iff_nonempty M⟩⟩

end DecisionProblemsAndReductions

/-! ## Section 3: Master Atlas Package & Kernel-Checked Ground Verification -/

section MasterAtlas

/-- Complete formalization package aggregating all three `AlmagorCY25` implementation modules
(`AlmagorCY25TwoWayOneCounterNetsCore`, `AlmagorCY25DPAndMinskyTheorem`,
`AlmagorCY25PumpingAndSepTheorem`) and cross-anchor bridges to `RS59`, `Minsky61`, and
`Almagor24`. -/
structure AlmagorCY25TwoWayOneCounterNetsPackage : Prop where
  -- `2-DFA` ↔ `shepherdsonDFA` (`(|Q|+1)^{|Q|+1}` states) ↔ `twoWayDFAToTwoWayOCN` (`2-DOCN`).
  twoWayDFA_bridge :
    ∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α] (M : TwoWayDFA Q α),
      (∀ w : List α, (twoWayDFAToTwoWayOCN M).accepts w ↔ (shepherdsonDFA M).accepts w) ∧
      (∀ w : List α, (shepherdsonDFA M).accepts w ↔ M.accepts w) ∧
      Fintype.card (CrossingTable Q) = (Fintype.card Q + 1) ^ (Fintype.card Q + 1) ∧
      In2DOCN {w | M.accepts w}
  -- `Example 1` (`{a^n b^n}` in `Sweeping 2-DOCN`) and `Example 2` (`ex2Lang` in `2-OCN`).
  examples_1_and_2 :
    (ex1OCN.IsWellFormed ∧ ex1OCN.IsDeterministic ∧ ex1OCN.IsSweeping ∧
      ex1OCN.language = {w | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b} ∧
      InSweeping2DOCN {w : List Ex1Sym | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b}) ∧
    (ex2OCN.IsWellFormed ∧ ex2OCN.language = ex2Lang ∧ In2OCN ex2Lang)
  -- Minimal accepting run dichotomy (`Theorem 8` core structural lemma).
  accept_dichotomy :
    ∀ {Q α : Type} [Fintype Q] (A : TwoWayOCN Q α) (w : List α), A.accepts w →
      (∃ n ≤ (fullTape w).length * Fintype.card Q,
        ∃ c_end, A.Steps (fullTape w) n ⟨A.qinit, 0, 0⟩ c_end ∧ c_end.q = A.qacc) ∨
      (∃ (i k n₂ : ℕ) (q : Q) (c₀ c₁ pos pos_end : ℕ),
        i + k ≤ (fullTape w).length * Fintype.card Q ∧ 0 < k ∧ c₀ < c₁ ∧
        n₂ ≤ (fullTape w).length * Fintype.card Q ∧
        A.Steps (fullTape w) i ⟨A.qinit, 0, 0⟩ ⟨q, c₀, pos⟩ ∧
        A.Steps (fullTape w) k ⟨q, c₀, pos⟩ ⟨q, c₁, pos⟩ ∧
        A.TwoNFASteps (fullTape w) n₂ (q, pos) (A.qacc, pos_end))
  -- `Theorem 8` exact DP membership decider (`dpDecide2OCN`) and polynomial work bound.
  thm8_dp_membership :
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
      (A : TwoWayOCN Q α) (w : List α),
      dpDecide2OCN A w = true ↔ A.accepts w) ∧
    (∀ {Q α : Type} [Fintype Q] (A : TwoWayOCN Q α) (w : List α),
      dpDecideWorkOps A w ≤
        16 * (w.length + 2) ^ 5 * (Fintype.card Q + 1) ^ 5 * (A.trans.length + 1))
  -- `Fig. 4` exponential shortest accepting run (`3` at `k = 0`, exact `2^k + 3` for `k ≥ 1`).
  fig4_exponential_run :
    (∀ k : ℕ, (fig4Net k).IsWellFormed) ∧
    (∀ k : ℕ,
      (fig4Net k).accepts [.a, .b] ∧
      (k = 0 →
        (∃ c_end, (fig4Net k).Steps (fullTape [.a, .b]) 3 ⟨0, 0, 0⟩ c_end ∧ c_end.q = 2) ∧
        ∀ n c_end, (fig4Net k).Steps (fullTape [.a, .b]) n ⟨0, 0, 0⟩ c_end →
          c_end.q = 2 → 3 ≤ n) ∧
      (1 ≤ k →
        (∃ c_mid, (fig4Net k).Steps (fullTape [.a, .b]) (2 ^ k + 1) ⟨0, 0, 0⟩ c_mid ∧
          c_mid.q = 0 ∧ c_mid.pos = 1 ∧ 2 ^ k ≤ c_mid.cnt) ∧
        (∀ n c_mid, (fig4Net k).Steps (fullTape [.a, .b]) n ⟨0, 0, 0⟩ c_mid →
          c_mid.q = 0 → c_mid.pos = 1 → 2 ^ k ≤ c_mid.cnt → 2 ^ k + 1 ≤ n) ∧
        (∃ c_end, (fig4Net k).Steps (fullTape [.a, .b]) (2 ^ k + 3) ⟨0, 0, 0⟩ c_end ∧
          c_end.q = 2) ∧
        ∀ n c_end, (fig4Net k).Steps (fullTape [.a, .b]) n ⟨0, 0, 0⟩ c_end →
          c_end.q = 2 → 2 ^ k + 3 ≤ n))
  -- `Theorem 3`: `Minsky2CM` halting from `zeroConfig 2` ↔ `minskyTo2DOCN M` nonemptiness,
  -- paired with `Minsky61` `k`-CM to `2`-CM compilation.
  thm3_minsky_undecidability :
    (∀ {k : ℕ} (M : MinskyMachine k) (c : MinskyConfig k),
      MinskyHaltsFrom M c ↔ MinskyHaltsFrom (compileKTo2 M) (encodeKTo2Cfg M c)) ∧
    (∀ M : Minsky2CM,
      (minskyTo2DOCN M).IsWellFormed ∧ (minskyTo2DOCN M).IsDeterministic ∧
      (MinskyHaltsFrom M (zeroConfig 2) ↔ ∃ w : List MinskySym, (minskyTo2DOCN M).accepts w))
  -- `Lemma 15` (`2-DOCN` non-acceptance pumping, Appendix C).
  lemma15_pumping :
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
      (A : TwoWayOCN Q α), A.IsDeterministic → ∀ (a : α) (x y : List α),
      ¬ A.accepts (x ++ List.replicate (pumpingThreshold Q) a ++ y) →
      ∃ K' : ℕ, K' ≠ pumpingThreshold Q ∧ ¬ A.accepts (x ++ List.replicate K' a ++ y)) ∧
    (∀ {α : Type} [DecidableEq α] {L : Set (List α)}, In2DOCN L →
      ∃ M : ℕ, 0 < M ∧
        let K := 2 * M + (M + 1) ^ (2 * (M + 1)) + 1
        ∀ (a : α) (x y : List α), x ++ List.replicate K a ++ y ∉ L →
          ∃ K' ≠ K, x ++ List.replicate K' a ++ y ∉ L)
  -- `Corollary 16`: `1-OCN ⊆ Sweeping 2-OCN` and `cor16Lang ∈ 1-OCN \ 2-DOCN`, paired with
  -- `Almagor24` one-way counter-net hierarchy.
  cor16_separation :
    (∀ {α : Type} [Finite α] {L : Language α}, InKCN 1 L → InSweeping2OCN L) ∧
    (cor16Net.language = cor16Lang ∧ ¬ In2DOCN cor16Lang) ∧
    (∃ L : Language (Fin 3), InKCN 1 L ∧ InSweeping2OCN L ∧ ¬ In2DOCN L) ∧
    (∀ k : ℕ, ∃ L : Language (DimSepAlpha (k + 1)), InKDCN (k + 1) L ∧ ¬ InKCN k L) ∧
    (InKCN 2 primeTwoLang ∧ ¬ InKDCN 2 primeTwoLang)
  -- `Proposition 12`: `prop12DOCN` is a `0`-`ε` sweeping `2-DOCN` whose Parikh image is not
  -- semilinear (`|w| ≤ 2 * n^2`, tight at `prop12Witness n`).
  prop12_nonsemilinearity :
    prop12DOCN.IsWellFormed ∧ prop12DOCN.IsDeterministic ∧ prop12DOCN.IsSweeping ∧
    prop12DOCN.language = prop12Lang ∧
    (∀ {n : ℕ} {w : List Prop12Sym}, Prop12Body n w → w.length ≤ 2 * (n * n)) ∧
    (∀ {n : ℕ}, 0 < n →
      (List.replicate n .c ++ [.hash] ++ prop12Witness n) ∈ prop12Lang ∧
      (prop12Witness n).length = 2 * (n * n)) ∧
    (¬ ∃ sets : List ((Fin 4 → ℕ) × List (Fin 4 → ℕ)),
      parikhImage prop12Lang = SemilinearSet sets) ∧
    (∃ L : Language Prop12Sym, InSweeping2DOCN L ∧ ¬ ∃ sets, parikhImage L = SemilinearSet sets)

/-- Canonical `0`-direct-`Mathlib` realization of `AlmagorCY25TwoWayOneCounterNetsPackage`
aggregating all formalization modules and cross-anchor bridges. -/
theorem almagor_cadilhac_yeshurun_2025_atlas : AlmagorCY25TwoWayOneCounterNetsPackage where
  twoWayDFA_bridge := fun M =>
    let h := twoWayDFA_shepherdson_2DOCN_bridge M
    ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  examples_1_and_2 :=
    ⟨⟨ex1OCN_wellFormed, ex1OCN_isDeterministic, ex1OCN_isSweeping,
        ex1OCN_language, ex1_anbn_in_2DOCN⟩,
     ⟨ex2OCN_wellFormed, ex2OCN_language, ex2_in_2OCN⟩⟩
  accept_dichotomy := @TwoWayOCN.minimal_accept_dichotomy
  thm8_dp_membership := ⟨@thm8_dp_membership_iff, @thm8_dp_polytime_bound⟩
  fig4_exponential_run := ⟨fig4Net_wellFormed, fig4Net_shortest_accept⟩
  thm3_minsky_undecidability := minsky_kCM_to_2DOCN_nonemptiness
  lemma15_pumping := ⟨@thm_lemma15_2DOCN_pumping, @lemma15_in2DOCN⟩
  cor16_separation :=
    ⟨@in1OCN_subset_inSweeping2OCN,
     ⟨cor16Net_language, cor16Lang_not_in_2DOCN⟩,
     cor16_1OCN_not_subset_2DOCN,
     fun k => ⟨dimSepLang (k + 1), dimSepLang_inKDCN (k + 1), dimSepLang_not_inKCN_pred k⟩,
     twoDCN_ssubset_twoCN⟩
  prop12_nonsemilinearity :=
    ⟨prop12DOCN_isWellFormed, prop12DOCN_isDeterministic, prop12DOCN_isSweeping,
     prop12DOCN_language_eq, @prop12_word_length_le, @prop12_witness_mem,
     thm_prop12_parikh_not_semilinear, prop12_sweeping2DOCN_nonsemilinear⟩

/-- Concrete kernel-checked ground sanity checks (`decide` / `rfl`) validating:
1. `dpDecide2OCNList` on `fig4Net 0` and `fig4Net 1` (`[.a, .b]` accepted, `[.b]` rejected);
2. `TwoWayOCN.detRun` on `ex1OCN` for `[]` (5-step accepting run) and `[.a, .b]` (13-step
   accepting run), plus deterministic rejection of `[.a]` within 8 steps;
3. `pumpingThreshold (Fin 1) = 19` (`2 * 1 + 2^4 + 1`);
4. `prop12Witness` lengths and `prop12Parikh` counts on `c # a b` and `c^2 # (a^2 b^2)^2`;
5. `tracesWord []` layout (`[.hash, .hash]`). -/
theorem almagorCY25_ground_sanity_checks :
    dpDecide2OCNList (List.finRange 3) (fig4Net 0) [.a, .b] = true ∧
    dpDecide2OCNList (List.finRange 3) (fig4Net 1) [.a, .b] = true ∧
    dpDecide2OCNList (List.finRange 3) (fig4Net 0) [.b] = false ∧
    (TwoWayOCN.detRun (ex1OCN.detStep (fullTape [])) 5 ⟨.fwdA, 0, 0⟩).map OCNCfg.q = some .acc ∧
    (TwoWayOCN.detRun (ex1OCN.detStep (fullTape [.a, .b])) 13 ⟨.fwdA, 0, 0⟩).map OCNCfg.q =
      some .acc ∧
    TwoWayOCN.detRun (ex1OCN.detStep (fullTape [.a])) 8 ⟨.fwdA, 0, 0⟩ = none ∧
    pumpingThreshold (Fin 1) = 19 ∧
    (prop12Witness 1).length = 2 ∧
    (prop12Witness 2).length = 8 ∧
    prop12Parikh ([.c, .hash] ++ prop12Witness 1) 0 = 1 ∧
    prop12Parikh ([.c, .hash] ++ prop12Witness 1) 2 = 1 ∧
    prop12Parikh ([.c, .hash] ++ prop12Witness 1) 3 = 1 ∧
    tracesWord [] = [.hash, .hash] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩

end MasterAtlas

end PNP.AlmagorCY25TwoWayOneCounterNetsAtlas
