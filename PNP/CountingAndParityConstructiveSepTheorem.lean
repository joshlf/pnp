/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.QuantifierClosedAndPHConstructiveSepCore

/-!
# Downward Self-Reducible, `PH`, `PP`, and `⊕P` Constructive Separations (CJSW '24)

This module continues the formalization of Lijie Chen, Ce Jin, Rahul Santhanam, and
R. Ryan Williams, *"Constructive Separations and Their Consequences"*, *TheoretiCS* **3**:3 (2024),
`doi:10.46298/theoretics.24.3` (Theorems 5.5, 5.7, 5.8, Corollary 5.6, and unified Theorem 1.2), in
this development's own operational `OracleProg` model. It addresses the `facebookresearch/atlas-lean`
target `WantedExt/TheoryOfComputation/ConstructiveSeparationWanted.lean` up to the two conditional
cases listed under *Scope* below.

## Architecture

1. **Section 1 — CJSW '24 Theorem 5.5 (DSR Constructive Separations) & Corollary 5.6 (`PH`):**
   - Environment-threading syntactic oracle inlining (`inlineOracleWithEnv`, `allDecidedWithEnv`)
     and the uniform `{0,1}^{≤ n}` union bound (`card_filter_all_words_le_union_bound`), proving
     Condition-(3) membership in `InNP` (for `rc ∈ {P, ZPP}`) and `InSigmaK 2` (for `rc = BPP`).
   - 9-coordinate length-first Algorithm 2 list-refuter (`cjsw24_thm55_dsr_constructive_sep`):
     exact `ConstructiveSeparation` for `rc ∈ {P, ZPP}` when `InNP ⊆ D`, for `rc = BPP` when
     `InSigmaK 2 ⊆ D`, and for `rc = BPP` when only `InNP ⊆ D` under the extra hypothesis `BPP ⊆ NP`.
   - Inductive prefix-closure DSR construction for every level of `PH` (`exists_dsr_of_inPHLevel`)
     and **CJSW '24 Corollary 5.6 (`cjsw24_cor56_ph_constructive_sep`)** across `{Σ_k^P}_{k ≥ 1}`.
2. **Section 2 — Concrete `CNF`, `InPP`, `InParityP`, `InMA`, and Pure-`Nat` `InMA ⊆ InPP`:**
   - Concrete CNF formulas (`Lit`, `Clause`, `CNF`, `Is3CNF`, `restrictCNF`, `countSatCNF`,
     `paritySatCNF`) with exact counting and parity downward self-reduction identities.
   - Operational `InPP`, `InParityP`, and `InMA` over `OracleProg`, pure-`Nat` `inNP_subset_inPP`
     and Vereshchagin's `inMA_subset_inPP` (zero reals, zero axioms), plus algebraic `P^{⊕P} = ⊕P`
     finite-OR closure (`1 ⊕ ∏ (1 ⊕ c_i)`).
3. **Section 3 — CJSW '24 Theorem 5.7 (`PP` Constructive Separations):**
   - MSB-first counting binary search `ppBinarySearchCount`, exact query-trace lemmas, and the
     pure-`Nat` 3-query contradiction (`pp_three_query_contradiction`, plus executable `decide`
     witness `pp_three_query_contradiction_toy_decide`).
   - Unconditional exact `ConstructiveSeparation rc L (classOfRefuter rc)` for all
     `rc ∈ {P, ZPP, BPP}` and every paddable `PP`-complete `L` (`cjsw24_thm57_pp_constructive_sep`).
4. **Section 4 — Valiant–Vazirani Isolation & CJSW '24 Theorem 5.8 (`⊕P`, Exact-Refuter Form):**
   - Pure-`Nat` GF(2) pairwise-independent **Valiant–Vazirani isolation lemma**
     (`valiant_vazirani_isolation`, `≥ 1/8` unique-witness probability).
   - Prefix-parity language `parityPrefLang` (in `⊕P`, downward self-reducible, `⊕P`-hard) and
     `cjsw24_thm58_parityP_constructive_sep`: exact `ConstructiveSeparation` for every paddable
     `⊕P`-complete `L` under the containment hypotheses `NP ⊆ ⊕P` or `Σ₂^P ⊆ ⊕P`.
5. **Section 5 — Unified CJSW '24 Theorem 1.2 (`cjsw24_thm12_separations_are_constructive`).**

## Scope

Relative to the paper's Theorem 1.2, two cases are covered only conditionally: (i) `D = NP` with
`C = BPP` needs the extra hypothesis `BPP ⊆ NP`; (ii) for `D = ⊕P`, the paper's unconditional
`BPP`-constructive separation (a randomized Valiant–Vazirani search, given there as a proof sketch) is
**not** formalized: only the isolation lemma and the exact-refuter form under `NP ⊆ ⊕P` or
`Σ₂^P ⊆ ⊕P` are proved here.
-/

set_option autoImplicit false

namespace PNP.CountingAndParityConstructiveSepTheorem

open scoped BigOperators
open PNP.ConstantSizeListRefuterCore
open PNP.QuantifierClosedAndPHConstructiveSepCore

private theorem polyTimeFn_headOf {p : OracleProg} (hp : p.oracleFree = true) :
    PolyTimeFn (fun w => [wordToBool (p.eval emptyOracle w)]) :=
  ⟨.comp .headBit p, by simp [OracleProg.oracleFree, hp], fun w => by simp [OracleProg.eval]⟩

private theorem polyTimeFn_compHead {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun z => [wordToBool (f z)]) :=
  polyTimeFn_comp polyTimeFn_headBit hf

private theorem polyTimeFn_compHeadOf {p : OracleProg} (hp : p.oracleFree = true)
    {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun z => [wordToBool (p.eval emptyOracle (f z))]) :=
  polyTimeFn_comp (polyTimeFn_headOf hp) hf

private theorem polyTimeFn_compNot {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun z => [!wordToBool (f z)]) :=
  polyTimeFn_comp polyTimeFn_notBit hf

private theorem capMul16_ge (c N : Nat) :
    c * N + 16 ≤ (((PolyBound.const c).mul (PolyBound.linear 1)).add (PolyBound.const 16)).eval N := by
  have hc : c * N ≤ ((PolyBound.const c).mul (PolyBound.linear 1)).eval N := by
    rw [← PolyBound.eval_mul]; exact Nat.mul_le_mul (PolyBound.le_const_eval c N) (PolyBound.le_linear_one N)
  have := PolyBound.le_const_eval 16 N
  have := PolyBound.eval_add_le ((PolyBound.const c).mul (PolyBound.linear 1)) (PolyBound.const 16) N; omega

private theorem polyTimeFn_unaryDiv_aux (d : Nat) (hd : 0 < d)
    (hdiv : ∀ n, d ≤ n → n / d = (n - d) / d + 1)
    (step : Word → Word) (hstep : PolyTimeFn step)
    (hbase : ∀ w r0 acc, r0.length < d → step (pairWord w (pairWord r0 acc)) = pairWord [] acc)
    (hrec : ∀ w r0 acc, d ≤ r0.length →
      step (pairWord w (pairWord r0 acc)) = pairWord (r0.drop d) (true :: acc)) :
    PolyTimeFn (fun w => unary (w.length / d)) := by
  let cap : PolyBound := ((PolyBound.const 4).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  obtain ⟨pd, hpd, epd⟩ := polyTimeFn_comp polyTimeFn_snd <|
    polyTimeFn_iter cap polyTimeFn_id (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const [])) hstep
  refine ⟨pd, hpd, fun w => ?_⟩; rw [epd w]
  have hcap_ok : ∀ rem acc : Word, rem.length + acc.length ≤ w.length →
      (pairWord rem acc).length ≤ cap.eval w.length := fun rem acc hle => by
    rw [pairWord_length]; have := capMul16_ge 4 w.length; dsimp only [cap] at *; omega
  have hspec : ∀ (t : Nat) (rem acc : Word), rem.length ≤ t → rem.length + acc.length ≤ w.length →
      (unpairWord (iterSteps (cap.eval w.length) (fun s => step (pairWord w s)) t
        (pairWord rem acc))).2 = unary (rem.length / d) ++ acc := fun t => by
    induction t with
    | zero => intro rem acc ht _; cases List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ht); simp [iterSteps, unary]
    | succ t ih =>
        intro rem acc ht hsum; by_cases hr : rem.length < d
        · have htk := List.take_of_length_le (hcap_ok [] acc (by simp at hsum ⊢; omega))
          rw [Nat.div_eq_of_lt hr]; simp only [iterSteps, hbase w rem acc hr, htk]
          simpa [unary] using ih [] acc (by simp) (by simp at hsum ⊢; omega)
        · have hge : d ≤ rem.length := Nat.le_of_not_lt hr
          have htk := List.take_of_length_le (hcap_ok (rem.drop d) (true :: acc) (by simp at hsum ⊢; omega))
          simp only [iterSteps, hrec w rem acc hge, htk]
          rw [ih (rem.drop d) (true :: acc) (by simp; omega) (by simp at hsum ⊢; omega),
            List.length_drop, hdiv rem.length hge]; simp [unary, List.replicate_succ', List.append_assoc]
  simpa [List.take_of_length_le (hcap_ok w [] (by simp))] using hspec w.length w [] (Nat.le_refl _) (by simp)

private theorem polyTimeFn_unaryDiv3 : PolyTimeFn (fun w => unary (w.length / 3)) := by
  refine polyTimeFn_unaryDiv_aux 3 (by omega) (fun _ _ => by omega)
    (fun z => let st := (unpairWord z).2; let rem := (unpairWord st).1; let acc := (unpairWord st).2
      if rem.tail.tail == [] then pairWord [] acc else pairWord rem.tail.tail.tail (true :: acc)) ?_
    (fun _ r0 _ hr0 => by
      rcases r0 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> (simp [unpairWord_pairWord] at hr0 ⊢; try omega))
    (fun _ r0 _ hr0 => by
      rcases r0 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> (simp [unpairWord_pairWord] at hr0 ⊢; try omega))
  have hrem := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
  have hacc := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
  have htl2 := polyTimeFn_comp polyTimeFn_tailWord (polyTimeFn_comp polyTimeFn_tailWord hrem)
  exact polyTimeFn_ite (polyTimeFn_eq htl2 (polyTimeFn_const [])) (polyTimeFn_pair (polyTimeFn_const []) hacc)
    (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_tailWord htl2) (polyTimeFn_comp (polyTimeFn_consBit true) hacc))

private theorem polyTimeFn_unaryDiv2 : PolyTimeFn (fun w => unary (w.length / 2)) := by
  refine polyTimeFn_unaryDiv_aux 2 (by omega) (fun _ _ => by omega)
    (fun z => let st := (unpairWord z).2; let rem := (unpairWord st).1; let acc := (unpairWord st).2
      if rem.tail == [] then pairWord [] acc else pairWord rem.tail.tail (true :: acc)) ?_
    (fun _ r0 _ hr0 => by rcases r0 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> (simp [unpairWord_pairWord] at hr0 ⊢; try omega))
    (fun _ r0 _ hr0 => by rcases r0 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> (simp [unpairWord_pairWord] at hr0 ⊢; try omega))
  have hrem := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
  have hacc := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
  have htl := polyTimeFn_comp polyTimeFn_tailWord hrem
  exact polyTimeFn_ite (polyTimeFn_eq htl (polyTimeFn_const [])) (polyTimeFn_pair (polyTimeFn_const []) hacc)
    (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_tailWord htl) (polyTimeFn_comp (polyTimeFn_consBit true) hacc))

/-! ## Section 1: CJSW '24 Theorem 5.5 (DSR) & Corollary 5.6 (`PH`) -/

/-- Syntactically inline an environment-parameterized oracle `bit` (receiving `pairWord env q`)
into `p`, producing an oracle-free program taking `pairWord env x`. -/
noncomputable def inlineOracleWithEnv : OracleProg → OracleProg → OracleProg
  | .id, _ => .snd
  | .const w, _ => .const w
  | .fst, _ => .comp .fst .snd
  | .snd, _ => .comp .snd .snd
  | .consBit b, _ => .comp (.consBit b) .snd
  | .tailWord, _ => .comp .tailWord .snd
  | .headBit, _ => .comp .headBit .snd
  | .notBit, _ => .comp .notBit .snd
  | .lenUnary, _ => .comp .lenUnary .snd
  | .oracle, bit => .comp .headBit bit
  | .comp f g, bit => .comp (inlineOracleWithEnv f bit) (.pair .fst (inlineOracleWithEnv g bit))
  | .pair f g, bit => .pair (inlineOracleWithEnv f bit) (inlineOracleWithEnv g bit)
  | .append f g, bit => .append (inlineOracleWithEnv f bit) (inlineOracleWithEnv g bit)
  | .eqWord f g, bit => .eqWord (inlineOracleWithEnv f bit) (inlineOracleWithEnv g bit)
  | .takeLen f g, bit => .takeLen (inlineOracleWithEnv f bit) (inlineOracleWithEnv g bit)
  | .dropLen f g, bit => .dropLen (inlineOracleWithEnv f bit) (inlineOracleWithEnv g bit)
  | .ite c t e, bit =>
      .ite (inlineOracleWithEnv c bit) (inlineOracleWithEnv t bit) (inlineOracleWithEnv e bit)
  | .iter cap cnt init step, bit =>
      let capP := Classical.choose (polyTimeFn_polyBound_unary cap)
      let stArg := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)
      .iter cap (inlineOracleWithEnv cnt bit)
        (.takeLen (inlineOracleWithEnv init bit) (.comp capP .snd))
        (.takeLen (.comp (inlineOracleWithEnv step bit) stArg) (.comp capP (.comp .snd .fst)))

/-- `inlineOracleWithEnv p bit` is oracle-free whenever `bit` is oracle-free. -/
theorem inlineOracleWithEnv_oracleFree {bit : OracleProg} (hbit : bit.oracleFree = true)
    (p : OracleProg) : (inlineOracleWithEnv p bit).oracleFree = true := by
  induction p with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary => rfl
  | oracle => simp [inlineOracleWithEnv, OracleProg.oracleFree, hbit]
  | comp _ _ ihf ihg | pair _ _ ihf ihg | append _ _ ihf ihg | eqWord _ _ ihf ihg
  | takeLen _ _ ihf ihg | dropLen _ _ ihf ihg =>
      simp [inlineOracleWithEnv, OracleProg.oracleFree, ihf, ihg]
  | ite _ _ _ ihc iht ihe =>
      simp [inlineOracleWithEnv, OracleProg.oracleFree, ihc, iht, ihe]
  | iter cap _ _ _ ihcnt ihinit ihstep =>
      simp [inlineOracleWithEnv, OracleProg.oracleFree, ihcnt, ihinit, ihstep,
        (Classical.choose_spec (polyTimeFn_polyBound_unary cap)).1]

/-- Operational soundness of `inlineOracleWithEnv`. -/
theorem inlineOracleWithEnv_eval (bit : OracleProg) (p : OracleProg) :
    ∀ (env x : Word),
      (inlineOracleWithEnv p bit).eval emptyOracle (pairWord env x) =
        p.eval (fun q => wordToBool (bit.eval emptyOracle (pairWord env q))) x := by
  induction p with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary | oracle =>
      intro env x; simp [inlineOracleWithEnv, OracleProg.eval]
  | comp f g ihf ihg =>
      intro env x; simp [inlineOracleWithEnv, OracleProg.eval, ihg, ihf]
  | pair f g ihf ihg | append f g ihf ihg | eqWord f g ihf ihg
  | takeLen f g ihf ihg | dropLen f g ihf ihg =>
      intro env x; simp [inlineOracleWithEnv, OracleProg.eval, ihf, ihg]
  | ite c t e ihc iht ihe =>
      intro env x; simp [inlineOracleWithEnv, OracleProg.eval, ihc, iht, ihe]
  | iter cap cnt init step ihcnt ihinit ihstep =>
      intro env x
      have hcapP := (Classical.choose_spec (polyTimeFn_polyBound_unary cap)).2
      have hcap_le : cap.eval x.length ≤ cap.eval (pairWord env x).length :=
        cap.eval_mono (by simp [pairWord_length]; omega)
      have htk_id : ∀ w : Word, (w.take (cap.eval x.length)).take (cap.eval (pairWord env x).length) =
          w.take (cap.eval x.length) := fun w =>
        List.take_of_length_le (Nat.le_trans (List.length_take_le _ _) hcap_le)
      let O : Lang := fun q => wordToBool (bit.eval emptyOracle (pairWord env q))
      have hstep_eq : ∀ k s,
          iterSteps (cap.eval (pairWord env x).length)
            (fun s' => ((step.eval O (pairWord x s')).take (cap.eval x.length))) k s =
          iterSteps (cap.eval x.length) (fun s' => step.eval O (pairWord x s')) k s := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih => intro s; simp only [iterSteps, htk_id]; exact ih _
      simp only [inlineOracleWithEnv, OracleProg.eval, unpairWord_pairWord, ihcnt, ihinit,
        hcapP, unary_length, htk_id]
      have hfn : (fun s => ((inlineOracleWithEnv step bit).eval emptyOracle
          (pairWord env (pairWord x s))).take (cap.eval x.length)) =
          (fun s => (step.eval O (pairWord x s)).take (cap.eval x.length)) :=
        funext fun s => by rw [ihstep env (pairWord x s)]
      rw [hfn, hstep_eq]

/-- Environment-threading syntactic compiler checking that `dec` accepts `pairWord env q` on every
oracle query `q` emitted by `p` when queries are answered by `bit`. -/
noncomputable def allDecidedWithEnv : OracleProg → OracleProg → OracleProg → OracleProg
  | .id, _, _ | .const _, _, _ | .fst, _, _ | .snd, _, _ | .consBit _, _, _
  | .tailWord, _, _ | .headBit, _, _ | .notBit, _, _ | .lenUnary, _, _ => .const [true]
  | .oracle, _, dec => .comp .headBit dec
  | .comp f g, bit, dec =>
      .ite (allDecidedWithEnv g bit dec)
        (.comp (allDecidedWithEnv f bit dec) (.pair .fst (inlineOracleWithEnv g bit)))
        (.const [false])
  | .pair f g, bit, dec | .append f g, bit, dec | .eqWord f g, bit, dec
  | .takeLen f g, bit, dec | .dropLen f g, bit, dec =>
      .ite (allDecidedWithEnv f bit dec) (allDecidedWithEnv g bit dec) (.const [false])
  | .ite c t e, bit, dec =>
      .ite (allDecidedWithEnv c bit dec)
        (.ite (inlineOracleWithEnv c bit) (allDecidedWithEnv t bit dec)
          (allDecidedWithEnv e bit dec))
        (.const [false])
  | .iter cap cnt init step, bit, dec =>
      let capP := Classical.choose (polyTimeFn_polyBound_unary cap)
      let cap' := cap.add (PolyBound.const 6)
      let stArg := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) (.comp .snd .snd))
      let stOk := .ite (.comp .fst .snd)
        (.comp .headBit (.comp (allDecidedWithEnv step bit dec) stArg)) (.const [false])
      let stVal := .takeLen (.comp (inlineOracleWithEnv step bit) stArg)
        (.comp capP (.comp .snd .fst))
      let loop := .iter cap' (inlineOracleWithEnv cnt bit)
        (.pair (.const [true]) (.takeLen (inlineOracleWithEnv init bit) (.comp capP .snd)))
        (.pair stOk stVal)
      .ite (allDecidedWithEnv cnt bit dec)
        (.ite (allDecidedWithEnv init bit dec) (.comp .fst loop) (.const [false])) (.const [false])

/-- `allDecidedWithEnv p bit dec` is oracle-free whenever `bit` and `dec` are oracle-free. -/
theorem allDecidedWithEnv_oracleFree {bit dec : OracleProg}
    (hbit : bit.oracleFree = true) (hdec : dec.oracleFree = true) (p : OracleProg) :
    (allDecidedWithEnv p bit dec).oracleFree = true := by
  induction p with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary => rfl
  | oracle => simp [allDecidedWithEnv, OracleProg.oracleFree, hdec]
  | comp f g ihf ihg =>
      simp [allDecidedWithEnv, OracleProg.oracleFree, ihf, ihg, inlineOracleWithEnv_oracleFree hbit g]
  | pair _ _ ihf ihg | append _ _ ihf ihg | eqWord _ _ ihf ihg
  | takeLen _ _ ihf ihg | dropLen _ _ ihf ihg =>
      simp [allDecidedWithEnv, OracleProg.oracleFree, ihf, ihg]
  | ite c _ _ ihc iht ihe =>
      simp [allDecidedWithEnv, OracleProg.oracleFree, ihc, iht, ihe,
        inlineOracleWithEnv_oracleFree hbit c]
  | iter cap cnt init step ihcnt ihinit ihstep =>
      simp [allDecidedWithEnv, OracleProg.oracleFree, ihcnt, ihinit, ihstep,
        (Classical.choose_spec (polyTimeFn_polyBound_unary cap)).1,
        inlineOracleWithEnv_oracleFree hbit cnt,
        inlineOracleWithEnv_oracleFree hbit init,
        inlineOracleWithEnv_oracleFree hbit step]

/-- Exact soundness of `allDecidedWithEnv`: accepts `pairWord env x` iff `dec` accepts
`pairWord env q` for every query `q ∈ p.queries O x`. -/
theorem allDecidedWithEnv_eval_iff (bit dec : OracleProg) (p : OracleProg) :
    ∀ (env x : Word),
      wordToBool ((allDecidedWithEnv p bit dec).eval emptyOracle (pairWord env x)) = true ↔
        ∀ q ∈ p.queries (fun y => wordToBool (bit.eval emptyOracle (pairWord env y))) x,
          wordToBool (dec.eval emptyOracle (pairWord env q)) = true := by
  induction p with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary | oracle =>
      intro env x; simp [allDecidedWithEnv, OracleProg.eval, OracleProg.queries]
  | comp f g ihf ihg =>
      intro env x; simp only [allDecidedWithEnv, OracleProg.eval, OracleProg.queries, List.mem_append,
        unpairWord_pairWord, inlineOracleWithEnv_eval]
      cases hg : wordToBool ((allDecidedWithEnv g bit dec).eval emptyOracle (pairWord env x))
      · exact ⟨fun h => by simp at h, fun hall => False.elim <| Bool.noConfusion
          (hg.symm.trans ((ihg env x).mpr fun q hq => hall q (Or.inl hq)))⟩
      · simp only [↓reduceIte, ihf env _]; have h1 := (ihg env x).mp hg
        exact ⟨fun h2 q hq => hq.elim (h1 q) (h2 q), fun hall q hq => hall q (Or.inr hq)⟩
  | pair f g ihf ihg | append f g ihf ihg | eqWord f g ihf ihg
  | takeLen f g ihf ihg | dropLen f g ihf ihg =>
      intro env x; simp only [allDecidedWithEnv, OracleProg.eval, OracleProg.queries, List.mem_append]
      cases hf : wordToBool ((allDecidedWithEnv f bit dec).eval emptyOracle (pairWord env x))
      · exact ⟨fun h => by simp at h, fun hall => False.elim <| Bool.noConfusion
          (hf.symm.trans ((ihf env x).mpr fun q hq => hall q (Or.inl hq)))⟩
      · simp only [↓reduceIte, ihg env x]; have h1 := (ihf env x).mp hf
        exact ⟨fun h2 q hq => hq.elim (h1 q) (h2 q), fun hall q hq => hall q (Or.inr hq)⟩
  | ite c t e ihc iht ihe =>
      intro env x; simp only [allDecidedWithEnv, OracleProg.eval, OracleProg.queries, List.mem_append,
        inlineOracleWithEnv_eval]
      cases hc : wordToBool ((allDecidedWithEnv c bit dec).eval emptyOracle (pairWord env x))
      · exact ⟨fun h => by simp at h, fun hall => False.elim <| Bool.noConfusion
          (hc.symm.trans ((ihc env x).mpr fun q hq => hall q (Or.inl hq)))⟩
      · have h1 := (ihc env x).mp hc; simp only [↓reduceIte]
        cases wordToBool (c.eval (fun y => wordToBool (bit.eval emptyOracle (pairWord env y))) x) <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> [rw [ihe env x]; rw [iht env x]] <;>
          exact ⟨fun h2 q hq => hq.elim (h1 q) (h2 q), fun hall q hq => hall q (Or.inr hq)⟩
  | iter cap cnt init step ihcnt ihinit ihstep =>
      intro env x; let O : Lang := fun y => wordToBool (bit.eval emptyOracle (pairWord env y))
      have hcapP := (Classical.choose_spec (polyTimeFn_polyBound_unary cap)).2
      have hcap_le : ∀ (ok : Bool) (v : Word), v.length ≤ cap.eval x.length →
          (pairWord [ok] v).length ≤ (cap.add (PolyBound.const 6)).eval (pairWord env x).length := fun ok v hv => by
        rw [pairWord_length, List.length_singleton]
        have := cap.eval_mono (show x.length ≤ (pairWord env x).length by simp [pairWord_length]; omega)
        have := PolyBound.le_const_eval 6 (pairWord env x).length
        have := PolyBound.eval_add_le cap (PolyBound.const 6) (pairWord env x).length; omega
      let stFn : Word → Word := fun s => pairWord
        (if wordToBool (unpairWord s).1 = true then
          [wordToBool ((allDecidedWithEnv step bit dec).eval emptyOracle (pairWord env (pairWord x (unpairWord s).2)))]
         else [false]) ((step.eval O (pairWord x (unpairWord s).2)).take (cap.eval x.length))
      have hloop : ∀ (k : Nat) (ok : Bool) (v : Word), v.length ≤ cap.eval x.length →
          (wordToBool (unpairWord (iterSteps ((cap.add (PolyBound.const 6)).eval (pairWord env x).length)
            stFn k (pairWord [ok] v))).1 = true ↔ (ok = true ∧ ∀ q ∈ iterQueries (cap.eval x.length)
              (fun s => step.eval O (pairWord x s)) (fun s => step.queries O (pairWord x s)) k v,
              wordToBool (dec.eval emptyOracle (pairWord env q)) = true)) := by
        intro k; induction k with
        | zero => intro _ _ _; simp [iterSteps, iterQueries]
        | succ k ih =>
            intro ok v _; set v' := (step.eval O (pairWord x v)).take (cap.eval x.length)
            have hv' : v'.length ≤ cap.eval x.length := List.length_take_le _ _
            cases ok with
            | false =>
                rw [iterSteps, show stFn (pairWord [false] v) = pairWord [false] v' by simp [stFn, v'],
                  List.take_of_length_le (hcap_le false v' hv'), ih false v' hv']; simp
            | true =>
                let bok := wordToBool ((allDecidedWithEnv step bit dec).eval emptyOracle (pairWord env (pairWord x v)))
                rw [iterSteps, show stFn (pairWord [true] v) = pairWord [bok] v' by simp [stFn, v', bok],
                  List.take_of_length_le (hcap_le bok v' hv'), ih _ v' hv']
                simp only [ihstep env (pairWord x v), iterQueries, List.mem_append, true_and, bok]
                exact ⟨fun ⟨h1, h2⟩ q hq => hq.elim (h1 q) (h2 q),
                  fun hall => ⟨fun q hq => hall q (Or.inl hq), fun q hq => hall q (Or.inr hq)⟩⟩
      simp only [allDecidedWithEnv, OracleProg.eval, OracleProg.queries, List.mem_append,
        unpairWord_pairWord, inlineOracleWithEnv_eval, hcapP, unary_length]
      cases h1 : wordToBool ((allDecidedWithEnv cnt bit dec).eval emptyOracle (pairWord env x)) with
      | false =>
          exact ⟨fun h => by simp at h, fun hall => False.elim <| Bool.noConfusion
            (h1.symm.trans ((ihcnt env x).mpr fun q hq => hall q (Or.inl (Or.inl hq))))⟩
      | true =>
          have hc1 := (ihcnt env x).mp h1
          cases h2 : wordToBool ((allDecidedWithEnv init bit dec).eval emptyOracle (pairWord env x)) with
          | false =>
              exact ⟨fun h => by simp at h, fun hall => False.elim <| Bool.noConfusion
                (h2.symm.trans ((ihinit env x).mpr fun q hq => hall q (Or.inl (Or.inr hq))))⟩
          | true =>
              have hi2 := (ihinit env x).mp h2
              have htk0 := List.take_of_length_le
                (hcap_le true ((init.eval O x).take (cap.eval x.length)) (List.length_take_le _ _))
              simp only [↓reduceIte]
              change wordToBool (unpairWord (iterSteps ((cap.add (PolyBound.const 6)).eval (pairWord env x).length)
                stFn (cnt.eval O x).length ((pairWord [true] ((init.eval O x).take (cap.eval x.length))).take
                  ((cap.add (PolyBound.const 6)).eval (pairWord env x).length)))).1 = true ↔ _
              rw [htk0, hloop _ true _ (List.length_take_le _ _)]
              exact ⟨fun ⟨_, h3⟩ q hq => hq.elim (fun h12 => h12.elim (hc1 q) (hi2 q)) (h3 q),
                     fun hall => ⟨rfl, fun q hq => hall q (Or.inr hq)⟩⟩

private theorem cond3_lenOk_poly :
    PolyTimeFn (fun z => [decide ((unpairWord z).2.length ≤ (unpairWord z).1.length)]) := by
  obtain ⟨p, hp, ep⟩ := polyTimeFn_eq
    (polyTimeFn_dropLen (polyTimeFn_comp polyTimeFn_lenUnary polyTimeFn_snd) polyTimeFn_fst)
    (polyTimeFn_const [])
  refine ⟨p, hp, fun z => ?_⟩; rw [ep z]; simp only [unary, List.drop_replicate]
  by_cases h : (unpairWord z).2.length ≤ (unpairWord z).1.length <;>
    simp [h, show (unpairWord z).2.length - (unpairWord z).1.length = 0 ↔
      (unpairWord z).2.length ≤ (unpairWord z).1.length by omega]

private theorem cond3_envFn_poly (q : PolyBound) (ℓ : StrictPoly) :
    PolyTimeFn (fun zr =>
      let z := (unpairWord zr).1; let n := (unpairWord z).1.length
      pairWord (pairWord (unary n) ((unpairWord zr).2.take (q.eval (ℓ.eval n)))) (unpairWord z).2) := by
  have hz := polyTimeFn_fst
  have hun := polyTimeFn_comp polyTimeFn_lenUnary (polyTimeFn_comp polyTimeFn_fst hz)
  have hqLen : PolyTimeFn (fun z => unary (q.eval (ℓ.eval (unpairWord z).1.length))) := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp (polyTimeFn_polyBound_unary q)
      (polyTimeFn_comp ℓ.unary_poly polyTimeFn_fst)
    exact ⟨p, hp, fun z => by simpa only [unary_length] using ep z⟩
  have hr := polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp hqLen hz)
  obtain ⟨p, hp, ep⟩ := polyTimeFn_pair (polyTimeFn_pair hun hr) (polyTimeFn_comp polyTimeFn_snd hz)
  exact ⟨p, hp, fun zr => by simpa only [unary_length] using ep zr⟩

private theorem cond3_qR_le (q : PolyBound) (ℓ : StrictPoly) (z : Word) :
    q.eval (ℓ.eval (unpairWord z).1.length) ≤ (q.comp ℓ.bound).eval z.length :=
  Nat.le_trans (q.eval_mono (Nat.le_trans (ℓ.eval_le _) (ℓ.bound.eval_mono (unpairWord_fst_length_le z))))
    (PolyBound.eval_comp_le q ℓ.bound z.length)

private theorem cond3_s_ge (ℓ : StrictPoly) (n : Nat) :
    n + 4 ≤ ((PolyBound.linear 1).add (PolyBound.const 4)).eval (ℓ.eval n) := by
  have h1 : n ≤ (PolyBound.linear 1).eval (ℓ.eval n) :=
    Nat.le_trans (ℓ.ge_id n) (PolyBound.le_linear_one _)
  have h2 := PolyBound.le_const_eval 4 (ℓ.eval n)
  have h3 := PolyBound.eval_add_le (PolyBound.linear 1) (PolyBound.const 4) (ℓ.eval n); omega

private theorem cond3_call_poly (p : OracleProg) (hp : p.oracleFree = true) {pn : Word → Word} (hpn : PolyTimeFn pn) :
    PolyTimeFn (fun ey =>
      p.eval emptyOracle (pairWord (pn (pairWord (unpairWord (unpairWord ey).1).1 (unpairWord ey).2))
        (unpairWord (unpairWord ey).1).2)) :=
  polyTimeFn_comp ⟨p, hp, fun _ => rfl⟩
    (polyTimeFn_pair (polyTimeFn_comp hpn
      (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst) polyTimeFn_snd))
      (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst))

private theorem cond3_bad_union {M n : Nat} (Bad : Word → Finset (Fin M → Bool))
    [DecidablePred fun r : Fin M → Bool => ∃ y : Word, y.length ≤ n ∧ r ∈ Bad y]
    (hBad : ∀ y, y.length ≤ n → 2 ^ (n + 4) * (Bad y).card ≤ 2 ^ M) :
    2 * 2 ^ M ≤ 3 * (Finset.univ.filter fun r : Fin M → Bool =>
      ¬ (∃ y : Word, y.length ≤ n ∧ r ∈ Bad y)).card ∧
    (Finset.univ.filter fun r : Fin M → Bool => ∃ y : Word, y.length ≤ n ∧ r ∈ Bad y).card < 2 ^ M := by
  have hub := card_filter_all_words_le_union_bound Bad hBad
  have hsum : (Finset.univ.filter fun r : Fin M → Bool => ∃ y : Word, y.length ≤ n ∧ r ∈ Bad y).card +
      (Finset.univ.filter fun r : Fin M → Bool => ¬ (∃ y : Word, y.length ≤ n ∧ r ∈ Bad y)).card = 2 ^ M := by
    simpa [Fintype.card_pi] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin M → Bool))) (fun r => ∃ y : Word, y.length ≤ n ∧ r ∈ Bad y)
  have := Nat.two_pow_pos M; omega

/-- **Condition-(3) Membership in `InNP` for `A ∈ InZPP` (covering `P` and `ZPP`):**
if `D` is strictly length-decreasing and `pn` maps `pairWord (unary n) x` (`|x| ≤ n`) to length
`ℓ.eval n`, then the Condition-(3) defect predicate
`A (pn (1^n, x)) ≠ wordToBool (D.eval (fun y => A (pn (1^n, y))) x)` (guarded by `|x| ≤ n`)
lies in `InNP`. -/
theorem cond3_inNP_of_inZPP {D : OracleProg} {pn : Word → Word} {ℓ : StrictPoly} {A : Lang}
    (hshort : ∀ (O : Lang) (x q : Word), q ∈ D.queries O x → q.length < x.length)
    (hpn : PolyTimeFn pn) (hlen : ∀ n x, x.length ≤ n → (pn (pairWord (unary n) x)).length = ℓ.eval n)
    (hA : InZPP A) :
    InNP (fun z => let n := (unpairWord z).1.length; let x := (unpairWord z).2
      @decide (x.length ≤ n ∧ A (pn (pairWord (unary n) x)) ≠
        wordToBool (D.eval (fun y => A (pn (pairWord (unary n) y))) x)) (Classical.propDecidable _)) := by
  classical
  obtain ⟨pz, qz, hpz_free, hpz⟩ := zpp_amplify_exp hA ((PolyBound.linear 1).add (PolyBound.const 4))
  obtain ⟨pCall, hpCall, eCall⟩ := cond3_call_poly pz hpz_free hpn
  let decP : OracleProg := .comp .fst pCall; let bitP : OracleProg := .comp .snd pCall
  have hdecFree : decP.oracleFree = true := by simp [decP, OracleProg.oracleFree, hpCall]
  have hbitFree : bitP.oracleFree = true := by simp [bitP, OracleProg.oracleFree, hpCall]
  let dEval := inlineOracleWithEnv D bitP; let dDec := allDecidedWithEnv D bitP decP
  let envFn := fun zr : Word => let z := (unpairWord zr).1; let n := (unpairWord z).1.length
    pairWord (pairWord (unary n) ((unpairWord zr).2.take (qz.eval (ℓ.eval n)))) (unpairWord z).2
  have henvFn : PolyTimeFn envFn := cond3_envFn_poly qz ℓ
  let V : Lang := fun zr =>
    decide ((unpairWord (unpairWord zr).1).2.length ≤ (unpairWord (unpairWord zr).1).1.length) &&
      wordToBool (decP.eval emptyOracle (envFn zr)) && wordToBool (dDec.eval emptyOracle (envFn zr)) &&
      (wordToBool (bitP.eval emptyOracle (envFn zr)) != wordToBool (dEval.eval emptyOracle (envFn zr)))
  have hV : InP V := by
    obtain ⟨p1, hp1, ep1⟩ := polyTimeFn_comp cond3_lenOk_poly polyTimeFn_fst
    have h1 : InP (fun zr => decide ((unpairWord (unpairWord zr).1).2.length ≤
        (unpairWord (unpairWord zr).1).1.length)) := ⟨p1, hp1, fun zr => by simp [ep1]⟩
    have h2 : InP (fun zr => wordToBool (decP.eval emptyOracle (envFn zr))) :=
      inP_red_closed ⟨envFn, henvFn, fun _ => rfl⟩ ⟨decP, hdecFree, fun _ => rfl⟩
    have h3 : InP (fun zr => wordToBool (dDec.eval emptyOracle (envFn zr))) :=
      inP_red_closed ⟨envFn, henvFn, fun _ => rfl⟩
        ⟨dDec, allDecidedWithEnv_oracleFree hbitFree hdecFree D, fun _ => rfl⟩
    have hdFree : dEval.oracleFree = true := inlineOracleWithEnv_oracleFree hbitFree D
    obtain ⟨px, hpx, epx⟩ := polyTimeFn_boolComb (· != ·) (polyTimeFn_compHeadOf hbitFree henvFn)
      (polyTimeFn_compHeadOf hdFree henvFn)
    exact (inPHLevel_bool_closed true 0).1
      ((inPHLevel_bool_closed true 0).1 ((inPHLevel_bool_closed true 0).1 h1 h2) h3)
      ⟨px, hpx, fun zr => by simp [epx zr]⟩
  refine ⟨V, qz.comp ℓ.bound, hV, fun z => ?_⟩
  set n := (unpairWord z).1.length; set x := (unpairWord z).2; set M := qz.eval (ℓ.eval n)
  have hqle : M ≤ (qz.comp ℓ.bound).eval z.length := cond3_qR_le qz ℓ z
  have hbit_eq : ∀ (r : Fin M → Bool) (y : Word), y.length ≤ n →
      wordToBool (decP.eval emptyOracle (pairWord (pairWord (unary n) (coinsWord r)) y)) = true →
      wordToBool (bitP.eval emptyOracle (pairWord (pairWord (unary n) (coinsWord r)) y)) =
        A (pn (pairWord (unary n) y)) := fun r y hyl hd => by
    simp only [decP, OracleProg.eval, eCall, unpairWord_pairWord] at hd
    let r' : Fin (qz.eval (pn (pairWord (unary n) y)).length) → Bool :=
      fun i => r ⟨i.1, by dsimp only [M]; rw [← hlen n y hyl]; exact i.2⟩
    have hr'eq : coinsWord r' = coinsWord r :=
      List.ext_getElem (by simp [coinsWord_length, hlen n y hyl, M]) (fun i _ _ => by simp [coinsWord, r'])
    have h2 := (hpz (pn (pairWord (unary n) y))).1 r' (by rw [hr'eq]; exact hd)
    rw [hr'eq] at h2; simpa only [bitP, OracleProg.eval, eCall, unpairWord_pairWord] using h2
  simp only [decide_eq_true_eq]; constructor
  · rintro ⟨hxlen, hdef⟩
    let Bad (y : Word) : Finset (Fin M → Bool) := Finset.univ.filter fun r =>
      wordToBool (unpairWord (pz.eval emptyOracle (pairWord (pn (pairWord (unary n) y)) (coinsWord r)))).1 = false
    have hbu := (cond3_bad_union Bad fun y hyl => by
      have hspec := (hpz (pn (pairWord (unary n) y))).2; rw [hlen n y hyl] at hspec
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (cond3_s_ge ℓ n))) hspec).2
    have hex_good : ∃ r : Fin M → Bool, ∀ y : Word, y.length ≤ n → r ∉ Bad y := by
      by_contra hall; push Not at hall
      have hcov : (Finset.univ.filter fun r : Fin M → Bool => ∃ y : Word, y.length ≤ n ∧ r ∈ Bad y) = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun r => Finset.mem_filter.mpr ⟨Finset.mem_univ r, hall r⟩
      rw [hcov, Finset.card_univ, Fintype.card_pi] at hbu
      simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hbu
      exact absurd hbu (lt_irrefl _)
    obtain ⟨r, hr⟩ := hex_good
    let rF := coinsWord r ++ List.replicate ((qz.comp ℓ.bound).eval z.length - M) false
    refine ⟨rF, by dsimp only [rF]; rw [List.length_append, coinsWord_length, List.length_replicate,
      Nat.add_sub_of_le hqle], ?_⟩
    have htk : rF.take M = coinsWord r := List.take_left' (coinsWord_length r)
    have hdec_all : ∀ y : Word, y.length ≤ n →
        wordToBool (decP.eval emptyOracle (pairWord (pairWord (unary n) (coinsWord r)) y)) = true ∧
        wordToBool (bitP.eval emptyOracle (pairWord (pairWord (unary n) (coinsWord r)) y)) =
          A (pn (pairWord (unary n) y)) := fun y hyl => by
      have hnot := hr y hyl
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Bool.eq_false_iff, ne_eq, not_not] at hnot
      have hd : wordToBool (decP.eval emptyOracle (pairWord (pairWord (unary n) (coinsWord r)) y)) = true := by
        simpa only [decP, OracleProg.eval, eCall, unpairWord_pairWord] using hnot
      exact ⟨hd, hbit_eq r y hyl hd⟩
    have hcongr := D.eval_oracle_congr _ _ x fun q hq =>
      (hdec_all q (Nat.le_trans (Nat.le_of_lt (hshort _ x q hq)) hxlen)).2
    have hallD := (allDecidedWithEnv_eval_iff bitP decP D _ x).mpr fun q hq =>
      (hdec_all q (Nat.le_trans (Nat.le_of_lt (hshort _ x q hq)) hxlen)).1
    simp only [V, envFn, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
      dEval, inlineOracleWithEnv_eval, bne_iff_ne, ne_eq]
    rw [show (rF.take M) = coinsWord r from htk, (hdec_all x hxlen).1, hallD, (hdec_all x hxlen).2, hcongr]
    exact ⟨⟨⟨hxlen, rfl⟩, rfl⟩, hdef⟩
  · rintro ⟨rF, hrFl, hVok⟩
    have hrLen : (rF.take M).length = M := by simp [List.length_take, hrFl, hqle]
    let rf : Fin M → Bool := fun i => (rF.take M)[i.1]'(by omega)
    have hrf : coinsWord rf = rF.take M :=
      List.ext_getElem (by rw [coinsWord_length, hrLen]) (fun i _ _ => by simp [coinsWord, rf])
    simp only [V, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq, dEval,
      inlineOracleWithEnv_eval, bne_iff_ne, ne_eq,
      show envFn (pairWord z rF) = pairWord (pairWord (unary n) (coinsWord rf)) x by
        simp [envFn, ← hrf, n, x, M]] at hVok
    obtain ⟨⟨⟨hxlen, hdecX⟩, hdecAll⟩, hne⟩ := hVok
    have hqDec := (allDecidedWithEnv_eval_iff bitP decP D _ x).mp hdecAll
    have hcongr := D.eval_oracle_congr _ _ x fun q hq =>
      hbit_eq rf q (Nat.le_trans (Nat.le_of_lt (hshort _ x q hq)) hxlen) (hqDec q hq)
    rw [hbit_eq rf x hxlen hdecX, hcongr] at hne; exact ⟨hxlen, hne⟩

/-- **Condition-(3) Membership in `InBPP` (and hence `InSigmaK 2`) for `A ∈ InBPP`:**
under the same hypotheses as `cond3_inNP_of_inZPP`, for any `A ∈ InBPP`, the Condition-(3) defect
predicate lies in `InBPP`, hence in `InSigmaK 2` by Sipser–Gács–Lautemann. -/
theorem cond3_inBPP_of_inBPP {D : OracleProg} {pn : Word → Word} {ℓ : StrictPoly} {A : Lang}
    (hshort : ∀ (O : Lang) (x q : Word), q ∈ D.queries O x → q.length < x.length)
    (hpn : PolyTimeFn pn) (hlen : ∀ n x, x.length ≤ n → (pn (pairWord (unary n) x)).length = ℓ.eval n)
    (hA : InBPP A) :
    InBPP (fun z => let n := (unpairWord z).1.length; let x := (unpairWord z).2
      @decide (x.length ≤ n ∧ A (pn (pairWord (unary n) x)) ≠
        wordToBool (D.eval (fun y => A (pn (pairWord (unary n) y))) x)) (Classical.propDecidable _)) := by
  classical
  obtain ⟨pb, qb, hpb_free, hpb⟩ := bpp_amplify_exp hA ((PolyBound.linear 1).add (PolyBound.const 4))
  obtain ⟨bitP, hbitFree, eBit⟩ := polyTimeFn_comp polyTimeFn_headBit (cond3_call_poly pb hpb_free hpn)
  let dEval := inlineOracleWithEnv D bitP
  have hdFree : dEval.oracleFree = true := inlineOracleWithEnv_oracleFree hbitFree D
  have hlenOk : PolyTimeFn (fun zr =>
      [(fun z => decide ((unpairWord z).2.length ≤ (unpairWord z).1.length)) (unpairWord zr).1]) :=
    polyTimeFn_comp cond3_lenOk_poly polyTimeFn_fst
  obtain ⟨pm, hpmFree, epm⟩ := polyTimeFn_boolComb (· && ·) hlenOk
    (polyTimeFn_boolComb (· != ·) (polyTimeFn_compHeadOf hbitFree (cond3_envFn_poly qb ℓ))
      (polyTimeFn_compHeadOf hdFree (cond3_envFn_poly qb ℓ)))
  refine ⟨pm, qb.comp ℓ.bound, hpmFree, fun z => ?_⟩
  set n := (unpairWord z).1.length; set x := (unpairWord z).2
  set M := qb.eval (ℓ.eval n); set M' := (qb.comp ℓ.bound).eval z.length; have hqle := cond3_qR_le qb ℓ z
  let Bad (y : Word) : Finset (Fin M → Bool) := Finset.univ.filter fun r =>
    wordToBool (pb.eval emptyOracle (pairWord (pn (pairWord (unary n) y)) (coinsWord r))) =
      !A (pn (pairWord (unary n) y))
  let GoodM : Finset (Fin M → Bool) := Finset.univ.filter fun r => ¬ (∃ y : Word, y.length ≤ n ∧ r ∈ Bad y)
  have hGoodM := (cond3_bad_union Bad fun y hyl => by
    have hspec := hpb (pn (pairWord (unary n) y)); rw [hlen n y hyl] at hspec
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (cond3_s_ge ℓ n))) hspec).1
  have hsub : (Finset.univ.filter fun rF : Fin M' → Bool => prefixCoins hqle rF ∈ GoodM) ⊆
      Finset.univ.filter fun rF : Fin M' → Bool =>
        wordToBool (pm.eval emptyOracle (pairWord z (coinsWord rF))) = @decide (x.length ≤ n ∧
          A (pn (pairWord (unary n) x)) ≠ wordToBool (D.eval (fun y => A (pn (pairWord (unary n) y))) x))
          (Classical.propDecidable _) := by
    intro rF hrF; simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodM] at hrF ⊢; push Not at hrF
    rw [epm (pairWord z (coinsWord rF))]
    simp only [unpairWord_pairWord, wordToBool_singleton, dEval, inlineOracleWithEnv_eval]
    change (decide (x.length ≤ n) &&
      (wordToBool (bitP.eval emptyOracle (pairWord (pairWord (unary n) ((coinsWord rF).take M)) x)) !=
        wordToBool (D.eval (fun y => wordToBool (bitP.eval emptyOracle
          (pairWord (pairWord (unary n) ((coinsWord rF).take M)) y))) x))) = _
    rw [take_coinsWord_prefix hqle rF]
    by_cases hxlen : x.length ≤ n
    · have hag : ∀ y : Word, y.length ≤ n →
          wordToBool (bitP.eval emptyOracle (pairWord (pairWord (unary n) (coinsWord (prefixCoins hqle rF))) y)) =
            A (pn (pairWord (unary n) y)) := fun y hyl => by
        have hnot := hrF y hyl; simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [eBit]; simp only [unpairWord_pairWord, wordToBool_singleton]
        cases h1 : wordToBool (pb.eval emptyOracle (pairWord (pn (pairWord (unary n) y))
            (coinsWord (prefixCoins hqle rF)))) <;> cases h2 : A (pn (pairWord (unary n) y)) <;> simp [h1, h2] at hnot ⊢
      have hcongr := D.eval_oracle_congr _ _ x fun q hq => hag q (Nat.le_trans (Nat.le_of_lt (hshort _ x q hq)) hxlen)
      rw [hag x hxlen, hcongr]; apply Bool.eq_iff_iff.mpr; simp [hxlen]
    · simp [hxlen]
  have hlift : (Finset.univ.filter fun rF : Fin M' → Bool => prefixCoins hqle rF ∈ GoodM).card =
      GoodM.card * 2 ^ (M' - M) := by simpa using card_filter_prefixCoins hqle (fun r => r ∈ GoodM)
  have hcard := Finset.card_le_card hsub
  rw [hlift, show 2 ^ M' = 2 ^ M * 2 ^ (M' - M) by rw [← Nat.pow_add, Nat.add_sub_of_le hqle]] at *
  calc 2 * (2 ^ M * 2 ^ (M' - M)) = (2 * 2 ^ M) * 2 ^ (M' - M) := by ring
    _ ≤ (3 * GoodM.card) * 2 ^ (M' - M) := Nat.mul_le_mul_right _ hGoodM
    _ ≤ 3 * coinAgreeCount pm z M' _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left 3 hcard

/-- 9-coordinate candidate list built from `alg2Run R A (2 * n + 1)` for CJSW '24 Theorem 5.5. -/
def dsrNineCand (R : TwoQueryReduction) (pn : Word → Word) (A : Lang) (n : Nat) : Fin 9 → Word
  | ⟨0, _⟩ => pn (pairWord (unary n) (decodeLen n (alg2Run R A (2 * n + 1) 0)))
  | ⟨1, _⟩ => alg2Run R A (2 * n + 1) 1
  | ⟨2, _⟩ => alg2Run R A (2 * n + 1) 2
  | ⟨3, _⟩ => alg2Run R A (2 * n + 1) 3
  | ⟨4, _⟩ => alg2Run R A (2 * n + 1) 4
  | ⟨5, _⟩ => alg2Run R A (2 * n + 1) 5
  | ⟨6, _⟩ => alg2Run R A (2 * n + 1) 6
  | ⟨7, _⟩ => R.q₁ (pairWord (unary (2 * n + 1)) (dsrNextPref n (alg2Run R A (2 * n + 1) 0)))
  | ⟨8, _⟩ => R.q₂ (pairWord (unary (2 * n + 1)) (dsrNextPref n (alg2Run R A (2 * n + 1) 0)))

/-- Exact target length map for the 9 coordinates of `dsrNineCand`. -/
def dsrNineLengths (R : TwoQueryReduction) (ℓM : StrictPoly) : Fin 9 → StrictPoly
  | ⟨0, _⟩ => ℓM
  | ⟨_ + 1, _⟩ => R.ℓ.comp StrictPoly.twicePlusOne

/-- Every coordinate of `dsrNineCand` has exact length `(dsrNineLengths R ℓM i).eval n`. -/
theorem dsrNineCand_length (R : TwoQueryReduction) {pn : Word → Word} {ℓM : StrictPoly}
    (hlen : ∀ n x, x.length ≤ n → (pn (pairWord (unary n) x)).length = ℓM.eval n)
    (A : Lang) (n : Nat) (i : Fin 9) :
    (dsrNineCand R pn A n i).length = (dsrNineLengths R ℓM i).eval n := by
  fin_cases i
  · exact hlen n _ (by simp [decodeLen, List.length_take])
  all_goals
    first
    | exact by simpa [dsrNineCand, dsrNineLengths, alg2Lengths, StrictPoly.comp, StrictPoly.twicePlusOne] using
        alg2Run_length R A (2 * n + 1) _
    | exact by simpa [dsrNineCand, dsrNineLengths, StrictPoly.comp, StrictPoly.twicePlusOne] using
        R.hlen₁ (2 * n + 1) _ (dsrNextPref_length_le n _)
    | exact by simpa [dsrNineCand, dsrNineLengths, StrictPoly.comp, StrictPoly.twicePlusOne] using
        R.hlen₂ (2 * n + 1) _ (dsrNextPref_length_le n _)

/-- **Core Refutation Soundness of `dsrNineCand`:**
whenever `A ∘ p_n` disagrees with a DSR language `M` on `{0, 1}^{≤ n}` and `R^L` decides prefix
extendability to a length-first Condition-(3) defect at `N = 2 * n + 1`, at least one of the 9
coordinates of `dsrNineCand R pn A n` refutes `A` against `L`. -/
theorem dsrNineCand_refutes (R : TwoQueryReduction) {pn : Word → Word} {ℓM : StrictPoly}
    {D : OracleProg} {M L A : Lang}
    (hshort : ∀ (O : Lang) (x q : Word), q ∈ D.queries O x → q.length < x.length)
    (heval : ∀ x : Word, wordToBool (D.eval M x) = M x)
    (hlen : ∀ n x, x.length ≤ n → (pn (pairWord (unary n) x)).length = ℓM.eval n)
    (hML : ∀ n x, x.length ≤ n → M x = L (pn (pairWord (unary n) x)))
    (n : Nat)
    (hR : ∀ pref, pref.length ≤ 2 * n + 1 →
      (R.evalOracle L (pairWord (unary (2 * n + 1)) pref) = true ↔
        ∃ y : Word, y.length = 2 * n + 1 ∧ pref <+: y ∧ countTrues y ≤ n ∧
          A (pn (pairWord (unary n) (decodeLen n y))) ≠
            wordToBool (D.eval (fun z => A (pn (pairWord (unary n) z))) (decodeLen n y))))
    (hdis : ∃ x : Word, x.length ≤ n ∧ A (pn (pairWord (unary n) x)) ≠ M x) :
    ∃ i : Fin 9, (dsrNineCand R pn A n i).length = (dsrNineLengths R ℓM i).eval n ∧
      L (dsrNineCand R pn A n i) ≠ A (dsrNineCand R pn A n i) := by
  classical
  let O_A : Lang := fun z => A (pn (pairWord (unary n) z))
  let P : Word → Bool := fun y =>
    @decide (countTrues y ≤ n ∧ O_A (decodeLen n y) ≠ wordToBool (D.eval O_A (decodeLen n y)))
      (Classical.propDecidable _)
  have henc_ok : ∀ x : Word, x.length ≤ n →
      let y := unary (n - x.length) ++ false :: x ++ List.replicate n false
      y.length = 2 * n + 1 ∧ countTrues y = n - x.length ∧ decodeLen n y = x := fun x hxl =>
    ⟨by simp [unary]; omega,
     by simpa [unary, List.append_assoc] using
          countTrues_replicate_false (n - x.length) (x ++ List.replicate n false),
     by unfold decodeLen
        rw [show countTrues (unary (n - x.length) ++ false :: x ++ List.replicate n false) = n - x.length by
            simpa [unary, List.append_assoc] using
              countTrues_replicate_false (n - x.length) (x ++ List.replicate n false),
          show unary (n - x.length) ++ false :: x ++ List.replicate n false =
            (unary (n - x.length) ++ [false]) ++ (x ++ List.replicate n false) by simp [List.append_assoc],
          List.drop_left' (by simp [unary]), show n - (n - x.length) = x.length by omega]
        exact List.take_left' rfl⟩
  obtain ⟨x₀, hx₀l, hx₀def⟩ := dsr_defect_exists_of_disagreement hshort heval hdis
  have hexP : ∃ y : Word, y.length = 2 * n + 1 ∧ P y = true :=
    ⟨_, (henc_ok x₀ hx₀l).1,
      by simp only [P, decide_eq_true_eq, (henc_ok x₀ hx₀l).2.1, (henc_ok x₀ hx₀l).2.2]; exact ⟨by omega, hx₀def⟩⟩
  by_contra hno; push Not at hno
  have hagree : ∀ i : Fin 9, L (dsrNineCand R pn A n i) = A (dsrNineCand R pn A n i) :=
    fun i => hno i (dsrNineCand_length R hlen A n i)
  have hq : ∀ j : Fin 6, L (alg2Run R A (2 * n + 1) j.succ) = A (alg2Run R A (2 * n + 1) j.succ) := fun j => by
    fin_cases j <;> [exact hagree 1; exact hagree 2; exact hagree 3; exact hagree 4; exact hagree 5; exact hagree 6]
  have hP0 : P (alg2Run R A (2 * n + 1) 0) = true := (alg2Run_refutes_of_disagreement R A L P (2 * n + 1)
    (by omega) (fun pref hpr => by simpa only [P, decide_eq_true_eq] using hR pref hpr) hexP).elim id
    (fun ⟨j, hj⟩ => absurd (hq j) hj)
  set w := alg2Run R A (2 * n + 1) 0
  have hwlen : w.length = 2 * n + 1 := by simpa [alg2Lengths, StrictPoly.id] using alg2Run_length R A (2 * n + 1) 0
  simp only [P, decide_eq_true_eq] at hP0; obtain ⟨hct_le, hdef_w⟩ := hP0
  set k := countTrues w; set m := n - k; set xStar := decodeLen n w
  have hxStar_len : xStar.length = m := decodeLen_length hct_le hwlen
  by_cases hmin : ∀ y : Word, y.length < m → O_A y = wordToBool (D.eval O_A y)
  · have herr := dsr_minimal_length_defect_is_error hshort heval hdef_w (fun y hy => hmin y (by omega))
    have hML0 := hML n xStar (by omega); have hag0 := hagree 0
    simp only [dsrNineCand, O_A, xStar] at herr hML0 hag0; exact herr (hag0.symm.trans hML0.symm)
  · push Not at hmin; obtain ⟨y, hylt, hydef⟩ := hmin; have hkltn : k < n := by omega
    have hnp : dsrNextPref n w = unary (k + 1) := by simp [dsrNextPref, k, hkltn]
    have hRL_true : R.evalOracle L (pairWord (unary (2 * n + 1)) (unary (k + 1))) = true := by
      rw [hR _ (by simp; omega)]; have hy' := henc_ok y (by omega)
      refine ⟨_, hy'.1, ⟨unary (n - y.length - (k + 1)) ++ false :: y ++ List.replicate n false, ?_⟩,
        by rw [hy'.2.1]; omega, by rw [hy'.2.2]; exact hydef⟩
      simp only [unary, ← List.append_assoc, ← List.replicate_add]; congr 3; omega
    set st := alg2Loop R A (2 * n + 1) (2 * n + 1)
    obtain ⟨hst_le, hst_run, hst_pos, hst_stop⟩ := alg2Loop_invariant R A (2 * n + 1) (2 * n + 1)
    have hst_full : st.2.length = 2 * n + 1 := by
      by_contra hne_len; have hlt : st.2.length < 2 * n + 1 := Nat.lt_of_le_of_ne hst_le hne_len
      obtain ⟨h1A, h0A⟩ := hst_stop (by cases hs : st.1 <;> [exact absurd (hst_run hs) hne_len; rfl])
      have hev_eq : ∀ u (j₁ j₂ : Fin 6), alg2Run R A (2 * n + 1) j₁.succ = R.q₁ u →
          alg2Run R A (2 * n + 1) j₂.succ = R.q₂ u → R.evalOracle A u = R.evalOracle L u := fun u j₁ j₂ e₁ e₂ => by
        unfold TwoQueryReduction.evalOracle; rw [← e₁, ← e₂, (hq j₁).symm, (hq j₂).symm]
      have hev_cur := hev_eq (pairWord (unary (2 * n + 1)) st.2) 0 1 rfl rfl
      have hev_1 := hev_eq (pairWord (unary (2 * n + 1)) (st.2 ++ [true])) 2 3
        (by simp [alg2Run, alg2Extract, st, hlt]) (by simp [alg2Run, alg2Extract, st, hlt])
      have hev_0 := hev_eq (pairWord (unary (2 * n + 1)) (st.2 ++ [false])) 4 5
        (by simp [alg2Run, alg2Extract, st, hlt]) (by simp [alg2Run, alg2Extract, st, hlt])
      have hex_cur : ∃ z : Word, z.length = 2 * n + 1 ∧ st.2 <+: z ∧ P z = true := by
        by_cases hnil : st.2 = []
        · obtain ⟨z, hzl, hPz⟩ := hexP; exact ⟨z, hzl, by simp [hnil], hPz⟩
        · have htr := hst_pos hnil; rw [hev_cur] at htr; simpa only [P, decide_eq_true_eq] using (hR st.2 hst_le).mp htr
      obtain ⟨z, hzl, ⟨t, ht⟩, hPz⟩ := hex_cur; cases t with
      | nil => rw [List.append_nil] at ht; rw [ht, hzl] at hlt; omega
      | cons b tl =>
          have htrL : R.evalOracle L (pairWord (unary (2 * n + 1)) (st.2 ++ [b])) = true :=
            (hR (st.2 ++ [b]) (by simp; omega)).mpr ⟨z, hzl, ⟨tl, by simpa [List.append_assoc] using ht⟩,
              by simpa only [P, decide_eq_true_eq] using hPz⟩
          cases b <;> [rw [hev_0, htrL] at h0A; rw [hev_1, htrL] at h1A] <;> simp at h0A h1A
    have hst_eq_w : st.2 = w := by simp [w, alg2Run, alg2Extract, st, hst_full]
    have hRA_false : R.evalOracle A (pairWord (unary (2 * n + 1)) (unary (k + 1))) = false := by
      have h := alg2Loop_false_step_implies_true_branch_false R A (2 * n + 1) (2 * n + 1) (unary k)
        (by rw [hst_eq_w]; exact countTrues_prefix_false w (by omega))
      rwa [show unary k ++ [true] = unary (k + 1) by simp [unary, List.replicate_succ']] at h
    have hev_78 : R.evalOracle A (pairWord (unary (2 * n + 1)) (unary (k + 1))) =
        R.evalOracle L (pairWord (unary (2 * n + 1)) (unary (k + 1))) := by
      unfold TwoQueryReduction.evalOracle; have h7 := hagree 7; have h8 := hagree 8
      simp only [dsrNineCand] at h7 h8
      change L (R.q₁ (pairWord (unary (2 * n + 1)) (dsrNextPref n w))) = A _ at h7
      change L (R.q₂ (pairWord (unary (2 * n + 1)) (dsrNextPref n w))) = A _ at h8
      rw [hnp] at h7 h8; rw [h7.symm, h8.symm]
    rw [hev_78, hRL_true] at hRA_false; cases hRA_false

private theorem dsr_call7_poly (progs7 : Fin 7 → OracleProg)
    (hfree7 : ∀ j, (progs7 j).oracleFree = true) (q7 : PolyBound) (j : Fin 7) :
    PolyTimeFn (fun inp => (progs7 j).eval emptyOracle (pairWord (unary (2 * (unpairWord inp).1.length + 1))
      ((unpairWord inp).2.take (q7.eval (2 * (unpairWord inp).1.length + 1))))) := by
  have hu := polyTimeFn_comp StrictPoly.twicePlusOne.unary_poly polyTimeFn_fst
  obtain ⟨p, hp, ep⟩ := polyTimeFn_comp ⟨progs7 j, hfree7 j, fun _ => rfl⟩
    (polyTimeFn_pair hu (polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp (polyTimeFn_polyBound_unary q7) hu)))
  exact ⟨p, hp, fun inp => by simpa only [StrictPoly.twicePlusOne, unary_length] using ep inp⟩

private theorem dsr_call7_mid (progs7 : Fin 7 → OracleProg) (hfree7 : ∀ j, (progs7 j).oracleFree = true)
    (q7 : PolyBound) (j : Fin 7) :
    ∃ p : OracleProg, p.oracleFree = true ∧ ∀ (n : Nat)
      (r : Fin ((q7.comp StrictPoly.twicePlusOne.bound).eval n) → Bool),
      p.eval emptyOracle (pairWord (unary n) (coinsWord r)) =
        (progs7 j).eval emptyOracle (pairWord (unary (2 * n + 1)) (coinsWord (prefixCoins
          (Nat.le_trans (q7.eval_mono (StrictPoly.twicePlusOne.eval_le n))
            (PolyBound.eval_comp_le q7 StrictPoly.twicePlusOne.bound n)) r))) := by
  obtain ⟨p, hp, ep⟩ := dsr_call7_poly progs7 hfree7 q7 j
  refine ⟨p, hp, fun n r => ?_⟩
  have hle : q7.eval (2 * n + 1) ≤ (q7.comp StrictPoly.twicePlusOne.bound).eval n :=
    Nat.le_trans (q7.eval_mono (StrictPoly.twicePlusOne.eval_le n))
      (PolyBound.eval_comp_le q7 StrictPoly.twicePlusOne.bound n)
  rw [ep]; simp only [unpairWord_pairWord, unary_length, take_coinsWord_prefix hle r]; rfl

private theorem dsr_card_lift_two_three {M M' : Nat} (hle : M ≤ M') (c7 c9 : Nat)
    (h7 : 2 * 2 ^ M ≤ 3 * c7) (hcard : c7 * 2 ^ (M' - M) ≤ c9) : 2 * 2 ^ M' ≤ 3 * c9 := by
  have hpow : 2 ^ M' = 2 ^ M * 2 ^ (M' - M) := by rw [← Nat.pow_add, Nat.add_sub_of_le hle]
  calc 2 * 2 ^ M' = (2 * 2 ^ M) * 2 ^ (M' - M) := by rw [hpow]; ring
    _ ≤ (3 * c7) * 2 ^ (M' - M) := Nat.mul_le_mul_right _ h7
    _ = 3 * (c7 * 2 ^ (M' - M)) := by ring
    _ ≤ 3 * c9 := Nat.mul_le_mul_left 3 hcard

/-- Compile `dsrNineCand` into an exact `HasRefuter rc L A` for any `rc ∈ {P, ZPP, BPP}` using
`alg2_polyTimeFn`, `alg2_pseudodet_zpp`, or `alg2_pseudodet_bpp` and CJSW '24 Lemma 5.2. -/
theorem dsrNineCand_hasRefuter (rc : RefuterClass) (R : TwoQueryReduction)
    {pn : Word → Word} {ℓM : StrictPoly} {D : OracleProg} {M L A : Lang}
    (hshort : ∀ (O : Lang) (x q : Word), q ∈ D.queries O x → q.length < x.length)
    (heval : ∀ x : Word, wordToBool (D.eval M x) = M x)
    (hpn : PolyTimeFn pn) (hlen : ∀ n x, x.length ≤ n → (pn (pairWord (unary n) x)).length = ℓM.eval n)
    (hML : ∀ n x, x.length ≤ n → M x = L (pn (pairWord (unary n) x)))
    (hR : ∀ n pref, pref.length ≤ 2 * n + 1 →
      (R.evalOracle L (pairWord (unary (2 * n + 1)) pref) = true ↔
        ∃ y : Word, y.length = 2 * n + 1 ∧ pref <+: y ∧ countTrues y ≤ n ∧
          A (pn (pairWord (unary n) (decodeLen n y))) ≠
            wordToBool (D.eval (fun z => A (pn (pairWord (unary n) z))) (decodeLen n y))))
    (hinf : ∀ N : Nat, ∃ n ≥ N, ∃ x : Word, x.length ≤ n ∧ A (pn (pairWord (unary n) x)) ≠ M x)
    (hA : classOfRefuter rc A) : HasRefuter rc L A := by
  have hcan : ∀ N : Nat, ∃ n ≥ N, ∃ i : Fin 9,
      (dsrNineCand R pn A n i).length = (dsrNineLengths R ℓM i).eval n ∧
      L (dsrNineCand R pn A n i) ≠ A (dsrNineCand R pn A n i) := fun N => by
    obtain ⟨n, hn, hex⟩ := hinf N; exact ⟨n, hn, dsrNineCand_refutes R hshort heval hlen hML n (hR n) hex⟩
  have h2n1 := StrictPoly.twicePlusOne.unary_poly
  have hpost0 : PolyTimeFn (fun z =>
      pn (pairWord (unpairWord z).1 (decodeLen (unpairWord z).1.length (unpairWord z).2))) :=
    polyTimeFn_comp hpn (polyTimeFn_pair polyTimeFn_fst polyTimeFn_decodeLen)
  have hpost7 : PolyTimeFn (fun z => R.q₁ (pairWord (unary (2 * (unpairWord z).1.length + 1))
      (dsrNextPref (unpairWord z).1.length (unpairWord z).2))) := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp R.hq₁
      (polyTimeFn_pair (polyTimeFn_comp h2n1 polyTimeFn_fst) polyTimeFn_dsrNextPref)
    exact ⟨p, hp, fun z => by simpa [StrictPoly.twicePlusOne] using ep z⟩
  have hpost8 : PolyTimeFn (fun z => R.q₂ (pairWord (unary (2 * (unpairWord z).1.length + 1))
      (dsrNextPref (unpairWord z).1.length (unpairWord z).2))) := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp R.hq₂
      (polyTimeFn_pair (polyTimeFn_comp h2n1 polyTimeFn_fst) polyTimeFn_dsrNextPref)
    exact ⟨p, hp, fun z => by simpa [StrictPoly.twicePlusOne] using ep z⟩
  cases rc with
  | P =>
      have hmidP : ∀ j : Fin 7, PolyTimeFn (fun u => alg2Run R A (2 * u.length + 1) j) := fun j => by
        obtain ⟨p, hp, ep⟩ := polyTimeFn_comp (alg2_polyTimeFn R hA j) h2n1
        exact ⟨p, hp, fun u => by simpa [StrictPoly.twicePlusOne, unary_length] using ep u⟩
      let f9 : Fin 9 → Word → Word := fun i u =>
        if i.1 = 0 then pn (pairWord u (decodeLen u.length (alg2Run R A (2 * u.length + 1) 0)))
        else if i.1 = 7 then
          R.q₁ (pairWord (unary (2 * u.length + 1)) (dsrNextPref u.length (alg2Run R A (2 * u.length + 1) 0)))
        else if i.1 = 8 then
          R.q₂ (pairWord (unary (2 * u.length + 1)) (dsrNextPref u.length (alg2Run R A (2 * u.length + 1) 0)))
        else alg2Run R A (2 * u.length + 1) ⟨i.1 % 7, Nat.mod_lt _ (by omega)⟩
      have hf9 : ∀ i : Fin 9, PolyTimeFn (f9 i) := fun i => by
        fin_cases i <;> dsimp only [f9] <;> simp only [Nat.reduceEqDiff, ↓reduceIte] <;>
          first
          | exact hmidP _
          | (obtain ⟨p, hp, ep⟩ := polyTimeFn_comp hpost0 (polyTimeFn_pair polyTimeFn_id (hmidP 0))
             exact ⟨p, hp, fun u => by simpa using ep u⟩)
          | (obtain ⟨p, hp, ep⟩ := polyTimeFn_comp hpost7 (polyTimeFn_pair polyTimeFn_id (hmidP 0))
             exact ⟨p, hp, fun u => by simpa using ep u⟩)
          | (obtain ⟨p, hp, ep⟩ := polyTimeFn_comp hpost8 (polyTimeFn_pair polyTimeFn_id (hmidP 0))
             exact ⟨p, hp, fun u => by simpa using ep u⟩)
      exact cjsw24_lemma52_p ⟨by omega, hf9, fun N => by
        obtain ⟨n, hn, i, hlen_i, hne_i⟩ := hcan N
        refine ⟨n, hn, i, ?_, ?_⟩ <;> (fin_cases i <;> simpa [f9, dsrNineCand, unary_length] using ‹_›)⟩
  | ZPP =>
      obtain ⟨progs7, q7, hfree7, hspec7⟩ := alg2_pseudodet_zpp R hA
      let q9 := q7.comp StrictPoly.twicePlusOne.bound; have hcall7 := dsr_call7_poly progs7 hfree7 q7
      let hq9_le : ∀ n, q7.eval (2 * n + 1) ≤ q9.eval n := fun n => Nat.le_trans
        (q7.eval_mono (StrictPoly.twicePlusOne.eval_le n)) (PolyBound.eval_comp_le q7 StrictPoly.twicePlusOne.bound n)
      have hbuild : ∀ i : Fin 9, ∃ p : OracleProg, p.oracleFree = true ∧ ∀ (n : Nat) (r : Fin (q9.eval n) → Bool),
          let w0 := (progs7 0).eval emptyOracle (pairWord (unary (2 * n + 1)) (coinsWord (prefixCoins (hq9_le n) r)))
          p.eval emptyOracle (pairWord (unary n) (coinsWord r)) =
            if i.1 = 0 then pairWord (unpairWord w0).1 (pn (pairWord (unary n) (decodeLen n (unpairWord w0).2)))
            else if i.1 = 7 then
              pairWord (unpairWord w0).1 (R.q₁ (pairWord (unary (2 * n + 1)) (dsrNextPref n (unpairWord w0).2)))
            else if i.1 = 8 then
              pairWord (unpairWord w0).1 (R.q₂ (pairWord (unary (2 * n + 1)) (dsrNextPref n (unpairWord w0).2)))
            else (progs7 ⟨i.1 % 7, Nat.mod_lt _ (by omega)⟩).eval emptyOracle
              (pairWord (unary (2 * n + 1)) (coinsWord (prefixCoins (hq9_le n) r))) := fun i => by
        fin_cases i <;> dsimp only <;> simp only [Nat.reduceEqDiff, ↓reduceIte] <;>
          try exact dsr_call7_mid progs7 hfree7 q7 _
        · obtain ⟨p, hp, ep⟩ := polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst (hcall7 0))
            (polyTimeFn_comp hpost0 (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd (hcall7 0))))
          exact ⟨p, hp, fun n r => by
            rw [ep]; simp only [unpairWord_pairWord, unary_length, take_coinsWord_prefix (hq9_le n) r]⟩
        · obtain ⟨p, hp, ep⟩ := polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst (hcall7 0))
            (polyTimeFn_comp hpost7 (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd (hcall7 0))))
          exact ⟨p, hp, fun n r => by
            rw [ep]; simp only [unpairWord_pairWord, unary_length, take_coinsWord_prefix (hq9_le n) r]⟩
        · obtain ⟨p, hp, ep⟩ := polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst (hcall7 0))
            (polyTimeFn_comp hpost8 (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd (hcall7 0))))
          exact ⟨p, hp, fun n r => by
            rw [ep]; simp only [unpairWord_pairWord, unary_length, take_coinsWord_prefix (hq9_le n) r]⟩
      choose progs9 hfree9 hspec9 using hbuild
      refine cjsw24_lemma52_zpp_pseudodet (q := q9) (ℓ := dsrNineLengths R ℓM) ⟨by omega, hfree9, fun N => ?_⟩
      obtain ⟨n, hn, i, hlen_i, hne_i⟩ := hcan N
      refine ⟨n, hn, dsrNineCand R pn A n, ⟨i, hlen_i, hne_i⟩, fun j r hok => ?_, ?_⟩
      · have hs := hspec9 j n r; dsimp only at hs hok ⊢
        fin_cases j <;> simp only [hs, unpairWord_pairWord, Nat.reduceEqDiff, ↓reduceIte] at hok ⊢ <;>
          first | (rw [(hspec7 (2 * n + 1)).1 0 (prefixCoins (hq9_le n) r) hok]; rfl)
                | exact (hspec7 (2 * n + 1)).1 _ (prefixCoins (hq9_le n) r) hok
      · have hlift := card_filter_prefixCoins (hq9_le n) (fun u => ∀ j : Fin 7, wordToBool (unpairWord
          ((progs7 j).eval emptyOracle (pairWord (unary (2 * n + 1)) (coinsWord u)))).1 = true)
        have hcard := Finset.card_le_card (show (Finset.univ.filter fun r : Fin (q9.eval n) → Bool => ∀ j : Fin 7,
            wordToBool (unpairWord ((progs7 j).eval emptyOracle
              (pairWord (unary (2 * n + 1)) (coinsWord (prefixCoins (hq9_le n) r))))).1 = true) ⊆
            (Finset.univ.filter fun r : Fin (q9.eval n) → Bool => ∀ j : Fin 9,
              wordToBool (unpairWord ((progs9 j).eval emptyOracle (pairWord (unary n) (coinsWord r)))).1 = true) by
          intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          intro j; have hs := hspec9 j n r; dsimp only at hs
          fin_cases j <;> simp only [hs, unpairWord_pairWord, Nat.reduceEqDiff, ↓reduceIte] <;> exact hr _)
        rw [hlift] at hcard; exact dsr_card_lift_two_three (hq9_le n) _ _ (hspec7 (2 * n + 1)).2 hcard
  | BPP =>
      obtain ⟨progs7, q7, hfree7, hspec7⟩ := alg2_pseudodet_bpp R hA
      let q9 := q7.comp StrictPoly.twicePlusOne.bound; have hcall7 := dsr_call7_poly progs7 hfree7 q7
      let hq9_le : ∀ n, q7.eval (2 * n + 1) ≤ q9.eval n := fun n => Nat.le_trans
        (q7.eval_mono (StrictPoly.twicePlusOne.eval_le n)) (PolyBound.eval_comp_le q7 StrictPoly.twicePlusOne.bound n)
      have hbuild : ∀ i : Fin 9, ∃ p : OracleProg, p.oracleFree = true ∧ ∀ (n : Nat) (r : Fin (q9.eval n) → Bool),
          let w0 := (progs7 0).eval emptyOracle (pairWord (unary (2 * n + 1)) (coinsWord (prefixCoins (hq9_le n) r)))
          p.eval emptyOracle (pairWord (unary n) (coinsWord r)) =
            if i.1 = 0 then pn (pairWord (unary n) (decodeLen n w0))
            else if i.1 = 7 then R.q₁ (pairWord (unary (2 * n + 1)) (dsrNextPref n w0))
            else if i.1 = 8 then R.q₂ (pairWord (unary (2 * n + 1)) (dsrNextPref n w0))
            else (progs7 ⟨i.1 % 7, Nat.mod_lt _ (by omega)⟩).eval emptyOracle
              (pairWord (unary (2 * n + 1)) (coinsWord (prefixCoins (hq9_le n) r))) := fun i => by
        fin_cases i <;> dsimp only <;> simp only [Nat.reduceEqDiff, ↓reduceIte] <;>
          try exact dsr_call7_mid progs7 hfree7 q7 _
        · obtain ⟨p, hp, ep⟩ := polyTimeFn_comp hpost0 (polyTimeFn_pair polyTimeFn_fst (hcall7 0))
          exact ⟨p, hp, fun n r => by
            rw [ep]; simp only [unpairWord_pairWord, unary_length, take_coinsWord_prefix (hq9_le n) r]⟩
        · obtain ⟨p, hp, ep⟩ := polyTimeFn_comp hpost7 (polyTimeFn_pair polyTimeFn_fst (hcall7 0))
          exact ⟨p, hp, fun n r => by
            rw [ep]; simp only [unpairWord_pairWord, unary_length, take_coinsWord_prefix (hq9_le n) r]⟩
        · obtain ⟨p, hp, ep⟩ := polyTimeFn_comp hpost8 (polyTimeFn_pair polyTimeFn_fst (hcall7 0))
          exact ⟨p, hp, fun n r => by
            rw [ep]; simp only [unpairWord_pairWord, unary_length, take_coinsWord_prefix (hq9_le n) r]⟩
      choose progs9 hfree9 hspec9 using hbuild
      refine cjsw24_lemma52_bpp_pseudodet (q := q9) (ℓ := dsrNineLengths R ℓM) ⟨by omega, hfree9, fun N => ?_⟩
      obtain ⟨n, hn, i, hlen_i, hne_i⟩ := hcan N; refine ⟨n, hn, dsrNineCand R pn A n, ⟨i, hlen_i, hne_i⟩, ?_⟩
      have hlift := card_filter_prefixCoins (hq9_le n) (fun u => ∀ j : Fin 7,
        (progs7 j).eval emptyOracle (pairWord (unary (2 * n + 1)) (coinsWord u)) = alg2Run R A (2 * n + 1) j)
      have hcard := Finset.card_le_card (show (Finset.univ.filter fun r : Fin (q9.eval n) → Bool => ∀ j : Fin 7,
          (progs7 j).eval emptyOracle (pairWord (unary (2 * n + 1)) (coinsWord (prefixCoins (hq9_le n) r))) =
            alg2Run R A (2 * n + 1) j) ⊆
          (Finset.univ.filter fun r : Fin (q9.eval n) → Bool => ∀ j : Fin 9,
            (progs9 j).eval emptyOracle (pairWord (unary n) (coinsWord r)) = dsrNineCand R pn A n j) by
        intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        intro j; have hs := hspec9 j n r; dsimp only at hs
        fin_cases j <;> simp only [hs, dsrNineCand, Nat.reduceEqDiff, ↓reduceIte] <;> simp [hr])
      rw [hlift] at hcard; exact dsr_card_lift_two_three (hq9_le n) _ _ (hspec7 (2 * n + 1)) hcard

private theorem dsr_prefix_existsPolyOp (P : ComplexityClass) {C3 : Lang}
    (hRed : ∀ {L₁ L₂ : Lang}, PolyManyOneRed L₁ L₂ → P L₂ → P L₁)
    (hAndP : ∀ {L₁ L₂ : Lang}, P L₁ → InP L₂ → P (fun x => L₁ x && L₂ x)) (hC3 : P C3) :
    ExistsPolyOp P (fun u =>
      let N := (unpairWord u).1.length; let pref := (unpairWord u).2; let n := N / 2
      @decide (∃ y : Word, y.length = N ∧ pref <+: y ∧ countTrues y ≤ n ∧
        C3 (pairWord (unary n) (decodeLen n y)) = true) (Classical.propDecidable _)) := by
  classical
  have hsliceY := polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
  have hun := polyTimeFn_comp polyTimeFn_unaryDiv2 (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
  have hdecY : PolyTimeFn (fun w => decodeLen ((unpairWord (unpairWord w).1).1.length / 2)
      ((unpairWord w).2.take (unpairWord (unpairWord w).1).1.length)) := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_comp polyTimeFn_decodeLen (polyTimeFn_pair hun hsliceY)
    exact ⟨p, hp, fun w => by simpa only [unpairWord_pairWord, unary_length] using ep w⟩
  have hprefP : InP (fun w => decide ((unpairWord (unpairWord w).1).2 <+:
      (unpairWord w).2.take (unpairWord (unpairWord w).1).1.length)) :=
    inP_red_closed ⟨_, polyTimeFn_pair (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst) hsliceY, fun _ => by simp⟩
      inP_isPrefix
  have hctP : InP (fun w => decide (countTrues ((unpairWord w).2.take (unpairWord (unpairWord w).1).1.length) ≤
      (unpairWord (unpairWord w).1).1.length / 2)) := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_eq (polyTimeFn_dropLen (polyTimeFn_comp polyTimeFn_countTruesUnary hsliceY) hun)
      (polyTimeFn_const [])
    refine ⟨p, hp, fun w => ?_⟩; rw [ep w]; simp only [wordToBool_singleton, unary, List.drop_replicate,
      List.length_replicate]
    set lhs := countTrues ((unpairWord w).2.take (unpairWord (unpairWord w).1).1.length)
    set rhs := (unpairWord (unpairWord w).1).1.length / 2
    by_cases h : lhs ≤ rhs <;> simp [h, show lhs - rhs = 0 ↔ lhs ≤ rhs by omega]
  have hbody := hAndP (hAndP (hRed ⟨_, polyTimeFn_pair hun hdecY, fun _ => rfl⟩ hC3) hctP) hprefP
  refine ⟨_, PolyBound.linear 1, hbody, fun u => ?_⟩
  have hNle := Nat.le_trans (unpairWord_fst_length_le u) (PolyBound.le_linear_one u.length)
  simp only [decide_eq_true_eq, Bool.and_eq_true, unpairWord_pairWord]; constructor
  · rintro ⟨y, hyl, hpr, hct, hc3⟩
    refine ⟨y ++ List.replicate ((PolyBound.linear 1).eval u.length - y.length) false, by simp; omega, ?_⟩
    rw [List.take_left' hyl]; exact ⟨⟨hc3, hct⟩, hpr⟩
  · rintro ⟨z, hzl, ⟨hc3, hct⟩, hpr⟩; exact ⟨z.take (unpairWord u).1.length, by simp [hzl, hNle], hpr, hct, hc3⟩

/-- Helper: given any Condition-(3) language `C3 ∈ InPHLevel true k` (`k ≥ 1`), the prefix-extension
search language `G_pref` at `N = 2 * n + 1` lies in `InPHLevel true k` (by `existsPolyOp_idem`). -/
private theorem dsr_prefix_lang_inPHLevel (k : Nat) (hk : 1 ≤ k) {C3 : Lang}
    (hC3 : InPHLevel true k C3) :
    InPHLevel true k (fun u =>
      let N := (unpairWord u).1.length; let pref := (unpairWord u).2; let n := N / 2
      @decide (∃ y : Word, y.length = N ∧ pref <+: y ∧ countTrues y ≤ n ∧
        C3 (pairWord (unary n) (decodeLen n y)) = true) (Classical.propDecidable _)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact existsPolyOp_idem (fun hr h => inPHLevel_red_closed false k' hr h) <|
    dsr_prefix_existsPolyOp (InPHLevel true (k' + 1)) (inPHLevel_red_closed true (k' + 1))
      (fun h1 h2 => (inPHLevel_bool_closed true (k' + 1)).1 h1 (inP_subset_inPHLevel true (k' + 1) h2)) hC3

private theorem inf_disagree_of_not_class {rc : RefuterClass} {M A : Lang} {pn : Word → Word}
    (hnotM : ¬ classOfRefuter rc M) (hA : classOfRefuter rc A) (hpn : PolyTimeFn pn) :
    ∀ N : Nat, ∃ n ≥ N, ∃ x : Word, x.length ≤ n ∧ A (pn (pairWord (unary n) x)) ≠ M x := by
  intro N; by_contra hall; push Not at hall
  have hmx : PolyTimeFn (fun x => unary (max x.length N)) := by
    obtain ⟨p, hp, ep⟩ := polyTimeFn_append (polyTimeFn_dropLen polyTimeFn_lenUnary (polyTimeFn_const (unary N)))
      (polyTimeFn_const (unary N))
    exact ⟨p, hp, fun x => by
      rw [ep x]; simp only [unary, List.drop_replicate, List.length_replicate, ← List.replicate_add]
      congr 1; omega⟩
  exact hnotM (classOfRefuter_red_closed rc ⟨_, polyTimeFn_comp hpn (polyTimeFn_pair hmx polyTimeFn_id),
    fun x => (hall (max x.length N) (Nat.le_max_right _ _) x (Nat.le_max_left _ _)).symm⟩ hA)

/-- **CJSW '24 Theorem 5.5 (Downward Self-Reducible Constructive Separations):**
given any class `D` and paddable `D`-complete language `L` with a downward self-reducible language
`M ∈ D`:
1. For `rc ∈ {P, ZPP}` when `InNP ⊆ D`: `M ∉ classOfRefuter rc` yields an unconditional exact
   `rc`-constructive separation `ConstructiveSeparation rc L (classOfRefuter rc)`.
2. For `rc = BPP` when `InSigmaK 2 ⊆ D`: `M ∉ InBPP` yields an unconditional exact
   `BPP`-constructive separation `ConstructiveSeparation .BPP L InBPP`.
3. For `rc = BPP` when only `InNP ⊆ D` (e.g. `D = NP`): if `InBPP ⊆ InNP`, `M ∉ InBPP` yields an
   exact `BPP`-constructive separation `ConstructiveSeparation .BPP L InBPP`. -/
theorem cjsw24_thm55_dsr_constructive_sep {D : ComplexityClass} {L M : Lang}
    (hpad : IsPaddable L) (hcomp : IsCompleteIn D L) (hM_D : D M) (hDSR : IsDownwardSelfReducible M) :
    ((∀ Q, InNP Q → D Q) →
      (∀ rc : RefuterClass, rc ≠ .BPP → ¬ classOfRefuter rc M →
        ConstructiveSeparation rc L (classOfRefuter rc))) ∧
    ((∀ Q, InSigmaK 2 Q → D Q) → ¬ InBPP M → ConstructiveSeparation .BPP L InBPP) ∧
    ((∀ Q, InNP Q → D Q) → (∀ Q, InBPP Q → InNP Q) → ¬ InBPP M → ConstructiveSeparation .BPP L InBPP) := by
  classical
  obtain ⟨Dprog, hshort, heval⟩ := hDSR
  obtain ⟨pn, ℓM, hpn, hlen, hML⟩ := paddable_fixed_length_reduction_le (hcomp.2 M hM_D) hpad
  have hfrom_C3 : ∀ (rc : RefuterClass) (k : Nat) (_ : 1 ≤ k) (_ : ∀ Q, InPHLevel true k Q → D Q)
      (_ : ¬ classOfRefuter rc M) (A : Lang) (_ : classOfRefuter rc A),
      InPHLevel true k (fun z => let n := (unpairWord z).1.length; let x := (unpairWord z).2
        @decide (x.length ≤ n ∧ A (pn (pairWord (unary n) x)) ≠
          wordToBool (Dprog.eval (fun y => A (pn (pairWord (unary n) y))) x)) (Classical.propDecidable _)) →
      HasRefuter rc L A := by
    intro rc k hk hsubD hnotM A hA hC3
    obtain ⟨q₁, ℓR, hq₁, hlen₁, hGq₁⟩ :=
      paddable_fixed_length_reduction (hcomp.2 _ (hsubD _ (dsr_prefix_lang_inPHLevel k hk hC3))) hpad
    let R : TwoQueryReduction :=
      { q₁ := q₁, q₂ := q₁, comb := fun _ b₁ _ => b₁, ℓ := ℓR, hq₁ := hq₁, hq₂ := hq₁,
        hcomb := polyTimeFn_compHead (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd),
        hlen₁ := hlen₁, hlen₂ := hlen₁ }
    refine dsrNineCand_hasRefuter rc R hshort heval hpn hlen hML (fun n pref hpr => ?_)
      (inf_disagree_of_not_class hnotM hA hpn) hA
    simp only [TwoQueryReduction.evalOracle, R]; rw [← hGq₁ (2 * n + 1) pref hpr]
    simp only [unpairWord_pairWord, unary_length, show (2 * n + 1) / 2 = n by omega, decide_eq_true_eq]
    exact ⟨fun ⟨y, hy, hp, hc, hd⟩ => ⟨y, hy, hp, hc, hd.2⟩,
      fun ⟨y, hy, hp, hc, hd⟩ => ⟨y, hy, hp, hc, ⟨by rw [decodeLen_length hc hy]; omega, hd⟩⟩⟩
  refine ⟨fun hNP rc hneBPP hnotM A hA => ?_, fun hS2 hnotM A hA => ?_, fun hNP hBPPNP hnotM A hA => ?_⟩
  · have hAzpp : InZPP A := by cases rc <;> [exact inP_subset_inZPP hA; exact hA; exact absurd rfl hneBPP]
    exact hfrom_C3 rc 1 (by omega) hNP hnotM A hA (cond3_inNP_of_inZPP hshort hpn hlen hAzpp)
  · exact hfrom_C3 .BPP 2 (by omega) hS2 hnotM A hA
      (inBPP_subset_inSigmaK2 (cond3_inBPP_of_inBPP hshort hpn hlen hA))
  · exact hfrom_C3 .BPP 1 (by omega) hNP hnotM A hA (hBPPNP _ (cond3_inBPP_of_inBPP hshort hpn hlen hA))

private theorem mapOracleProg_consFalse_queries :
    ∀ (p0 : OracleProg) (O : Lang) (u q : Word),
      q ∈ (mapOracleProg p0 (.consBit false)).queries O u →
      ∃ q', q = false :: q' ∧ q' ∈ p0.queries (fun y => O (false :: y)) u := by
  have hev : ∀ (p0 : OracleProg) (O : Lang) (u : Word),
      (mapOracleProg p0 (.consBit false)).eval O u = p0.eval (fun y => O (false :: y)) u :=
    fun p0 O u => by simpa [OracleProg.eval] using eval_mapOracleProg O (g := .consBit false) rfl p0 u
  intro p0; induction p0 with
  | id | const _ | fst | snd | consBit _ | tailWord | headBit | notBit | lenUnary =>
      intro _ _ _ h; simp [mapOracleProg, OracleProg.queries] at h
  | oracle =>
      intro O u q h; simp [mapOracleProg, OracleProg.queries, OracleProg.eval] at h
      exact ⟨u, h, by simp [OracleProg.queries]⟩
  | comp f g ihf ihg =>
      intro O u q h; simp only [mapOracleProg, OracleProg.queries, List.mem_append, hev g O u] at h
      rcases h with h | h <;> [obtain ⟨q', rfl, hq'⟩ := ihg O u q h; obtain ⟨q', rfl, hq'⟩ := ihf O _ q h] <;>
        exact ⟨q', rfl, by simp [OracleProg.queries, hq']⟩
  | pair f g ihf ihg | append f g ihf ihg | eqWord f g ihf ihg | takeLen f g ihf ihg | dropLen f g ihf ihg =>
      intro O u q h; simp only [mapOracleProg, OracleProg.queries, List.mem_append] at h
      rcases h with h | h <;> [obtain ⟨q', rfl, hq'⟩ := ihf O u q h; obtain ⟨q', rfl, hq'⟩ := ihg O u q h] <;>
        exact ⟨q', rfl, by simp [OracleProg.queries, hq']⟩
  | ite c t e ihc iht ihe =>
      intro O u q h; simp only [mapOracleProg, OracleProg.queries, List.mem_append, hev c O u] at h
      rcases h with h | h
      · obtain ⟨q', rfl, hq'⟩ := ihc O u q h; exact ⟨q', rfl, by simp [OracleProg.queries, hq']⟩
      · split_ifs at h with hc <;> [obtain ⟨q', rfl, hq'⟩ := iht O u q h; obtain ⟨q', rfl, hq'⟩ := ihe O u q h] <;>
          exact ⟨q', rfl, by simp [OracleProg.queries, hc, hq']⟩
  | iter cap cnt init step ihcnt ihinit ihstep =>
      intro O u q h
      simp only [mapOracleProg, OracleProg.queries, List.mem_append, hev cnt O u, hev init O u] at h
      rcases h with (h | h) | h
      · obtain ⟨q', rfl, hq'⟩ := ihcnt O u q h; exact ⟨q', rfl, by simp [OracleProg.queries, hq']⟩
      · obtain ⟨q', rfl, hq'⟩ := ihinit O u q h; exact ⟨q', rfl, by simp [OracleProg.queries, hq']⟩
      · rw [show (fun s => (mapOracleProg step (.consBit false)).eval O (pairWord u s)) =
          (fun s => step.eval (fun y => O (false :: y)) (pairWord u s)) from funext fun s => hev step O _] at h
        have hit : ∀ k s, q ∈ iterQueries (cap.eval u.length)
            (fun s' => step.eval (fun y => O (false :: y)) (pairWord u s'))
            (fun s' => (mapOracleProg step (.consBit false)).queries O (pairWord u s')) k s →
            ∃ q', q = false :: q' ∧ q' ∈ iterQueries (cap.eval u.length)
              (fun s' => step.eval (fun y => O (false :: y)) (pairWord u s'))
              (fun s' => step.queries (fun y => O (false :: y)) (pairWord u s')) k s := by
          intro k; induction k with
          | zero => intro _ h0; simp [iterQueries] at h0
          | succ k ihk =>
              intro s h1; simp only [iterQueries, List.mem_append] at h1; rcases h1 with h1 | h1
              · obtain ⟨q', rfl, hq'⟩ := ihstep O (pairWord u s) q h1; exact ⟨q', rfl, by simp [iterQueries, hq']⟩
              · obtain ⟨q', rfl, hq'⟩ := ihk _ h1; exact ⟨q', rfl, by simp [iterQueries, hq']⟩
        obtain ⟨q', rfl, hq'⟩ := hit _ _ h; exact ⟨q', rfl, by simp [OracleProg.queries, hq']⟩

/-- **Universal Prefix-Closure DSR Construction for Every Level of `PH` (`exists_dsr_of_inPHLevel`):**
for every `b : Bool`, `k : Nat`, and `M ∈ InPHLevel b k`, there exists a downward self-reducible
language `M' ∈ InPHLevel b k` such that `PolyManyOneRed M M'`. -/
theorem exists_dsr_of_inPHLevel (b : Bool) (k : Nat) :
    ∀ {M : Lang}, InPHLevel b k M →
      ∃ M' : Lang, InPHLevel b k M' ∧ IsDownwardSelfReducible M' ∧ PolyManyOneRed M M' := by
  classical
  induction k generalizing b with
  | zero =>
      intro M ⟨p, hp, hev⟩
      exact ⟨M, ⟨p, hp, hev⟩,
        ⟨p, (fun O x q hq => by rw [oracleFree_queries_eq_nil p hp O x] at hq; cases hq),
            fun x => by rw [OracleProg.eval_oracleFree_eq hp M emptyOracle, hev x]⟩,
        ⟨id, polyTimeFn_id, fun _ => rfl⟩⟩
  | succ k ih =>
      intro M hM
      have ⟨M₁, p, hM₁, hMspec⟩ : ∃ (M₁ : Lang) (p : PolyBound), InPHLevel (!b) k M₁ ∧ ∀ x : Word, M x = true ↔
          (if b then ∃ w : Word, w.length = p.eval x.length ∧ M₁ (pairWord x w) = true
           else ∀ w : Word, w.length = p.eval x.length → M₁ (pairWord x w) = true) := by
        cases b <;> obtain ⟨M₁, p, h1, hs⟩ := hM <;> exact ⟨M₁, p, h1, fun x => by simpa using hs x⟩
      obtain ⟨M₁', hM₁'_in, ⟨D₁, hD₁_short, hD₁_eval⟩, ⟨f₁, hf₁, hred₁⟩⟩ := ih (!b) hM₁
      obtain ⟨pf₁, hpf₁, ef₁⟩ := hf₁; obtain ⟨Bf₁, hBf₁⟩ := polyTimeFn_length_bound ⟨pf₁, hpf₁, ef₁⟩
      let evalRem (x pref : Word) (d : Nat) : Bool :=
        if b then @decide (∃ suf : Word, suf.length = d ∧ M₁' (f₁ (pairWord x (pref ++ suf))) = true)
          (Classical.propDecidable _)
        else @decide (∀ suf : Word, suf.length = d → M₁' (f₁ (pairWord x (pref ++ suf))) = true)
          (Classical.propDecidable _)
      have hevalRem_zero : ∀ x pref, evalRem x pref 0 = M₁' (f₁ (pairWord x pref)) := fun x pref => by
        dsimp only [evalRem]; cases b <;> apply Bool.eq_iff_iff.mpr <;> simp
      have hevalRem_succ : ∀ x pref d, evalRem x pref (d + 1) =
          (if b then evalRem x (pref ++ [false]) d || evalRem x (pref ++ [true]) d
           else evalRem x (pref ++ [false]) d && evalRem x (pref ++ [true]) d) := fun x pref d => by
        dsimp only [evalRem]; cases b <;> apply Bool.eq_iff_iff.mpr
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]
          refine ⟨fun h => ⟨fun s hs => by simpa [List.append_assoc] using h (false :: s) (by simp [hs]),
              fun s hs => by simpa [List.append_assoc] using h (true :: s) (by simp [hs])⟩, fun ⟨h0, h1⟩ s hs => ?_⟩
          rcases s with _ | ⟨_ | _, tl⟩ <;> simp at hs
          · simpa [List.append_assoc] using h0 tl (by omega)
          · simpa [List.append_assoc] using h1 tl (by omega)
        · simp only [↓reduceIte, decide_eq_true_eq, Bool.or_eq_true]
          refine ⟨?_, fun h => h.elim
            (fun ⟨s, hs, hm⟩ => ⟨false :: s, by simp [hs], by simpa [List.append_assoc] using hm⟩)
            (fun ⟨s, hs, hm⟩ => ⟨true :: s, by simp [hs], by simpa [List.append_assoc] using hm⟩)⟩
          rintro ⟨_ | ⟨_ | _, tl⟩, hs, hm⟩ <;> simp at hs
          · exact Or.inl ⟨tl, by omega, by simpa [List.append_assoc] using hm⟩
          · exact Or.inr ⟨tl, by omega, by simpa [List.append_assoc] using hm⟩
      let guardW : Word → Bool := fun w =>
        let xp := (unpairWord w).1; let sr := (unpairWord w).2
        let x := (unpairWord xp).1; let pref := (unpairWord xp).2
        let slack := (unpairWord sr).1; let rem := (unpairWord sr).2
        (w == pairWord (pairWord x pref) (pairWord slack rem)) &&
        decide (Bf₁.eval (2 * x.length + (pref.length + rem.length / 3) + 2) + 1 ≤ slack.length)
      let M' : Lang := fun z => if z == [] then false else if !wordToBool z then M₁' z.tail
        else if guardW z.tail then evalRem (unpairWord (unpairWord z.tail).1).1
          (unpairWord (unpairWord z.tail).1).2 ((unpairWord (unpairWord z.tail).2).2.length / 3) else false
      have hne_P : InP (fun z => !(z == [])) := by
        obtain ⟨p0, hp0, ep0⟩ := polyTimeFn_compNot (polyTimeFn_eq polyTimeFn_id (polyTimeFn_const []))
        exact ⟨p0, hp0, fun z => by rw [ep0 z]; simp⟩
      have hguard_P : InP (fun z => !(z == []) && wordToBool z && guardW z.tail) := by
        have hw := polyTimeFn_tailWord; have hxp := polyTimeFn_comp polyTimeFn_fst hw
        have hsr := polyTimeFn_comp polyTimeFn_snd hw; have hx := polyTimeFn_comp polyTimeFn_fst hxp
        have hpref := polyTimeFn_comp polyTimeFn_snd hxp; have hslack := polyTimeFn_comp polyTimeFn_fst hsr
        have hrem := polyTimeFn_comp polyTimeFn_snd hsr
        obtain ⟨pc, hpc, epc⟩ := polyTimeFn_eq hw
          (polyTimeFn_pair (polyTimeFn_pair hx hpref) (polyTimeFn_pair hslack hrem))
        have hslack_ok : InP (fun z => decide (Bf₁.eval (2 * (unpairWord (unpairWord z.tail).1).1.length +
            ((unpairWord (unpairWord z.tail).1).2.length + (unpairWord (unpairWord z.tail).2).2.length / 3) + 2) +
            1 ≤ (unpairWord (unpairWord z.tail).2).1.length)) := by
          have harg := polyTimeFn_append (polyTimeFn_append (polyTimeFn_append hx hx)
            (polyTimeFn_append hpref (polyTimeFn_comp polyTimeFn_unaryDiv3 hrem))) (polyTimeFn_const [true, true])
          obtain ⟨ps, hps, eps⟩ := polyTimeFn_eq (polyTimeFn_dropLen (polyTimeFn_comp (polyTimeFn_consBit true)
            (polyTimeFn_comp (polyTimeFn_polyBound_unary Bf₁) harg)) hslack) (polyTimeFn_const [])
          refine ⟨ps, hps, fun z => ?_⟩; rw [eps z]
          have hlen_arg : ((unpairWord (unpairWord z.tail).1).1 ++ (unpairWord (unpairWord z.tail).1).1 ++
              ((unpairWord (unpairWord z.tail).1).2 ++ unary ((unpairWord (unpairWord z.tail).2).2.length / 3)) ++
              [true, true]).length = 2 * (unpairWord (unpairWord z.tail).1).1.length +
              ((unpairWord (unpairWord z.tail).1).2.length + (unpairWord (unpairWord z.tail).2).2.length / 3) + 2 := by
            simp [unary_length]; omega
          simp only [wordToBool_singleton]; rw [hlen_arg]
          simp only [unary, ← List.replicate_succ, List.drop_replicate]
          by_cases h : Bf₁.eval (2 * (unpairWord (unpairWord z.tail).1).1.length +
              ((unpairWord (unpairWord z.tail).1).2.length + (unpairWord (unpairWord z.tail).2).2.length / 3) + 2) + 1 ≤
              (unpairWord (unpairWord z.tail).2).1.length <;> simp [h, Nat.sub_eq_zero_iff_le]
        exact (inPHLevel_bool_closed true 0).1 ((inPHLevel_bool_closed true 0).1 hne_P
          ⟨.headBit, rfl, fun z => by simp [OracleProg.eval]⟩)
          ((inPHLevel_bool_closed true 0).1 ⟨pc, hpc, fun z => by simp [epc z]⟩ hslack_ok)
      have hM'_in : InPHLevel b (k + 1) M' := by
        have hfalse_part : InPHLevel b (k + 1) (fun z => !(z == []) && !wordToBool z && M₁' z.tail) := by
          have htail := inPHLevel_subset_flip_succ (!b) k
            (inPHLevel_red_closed (!b) k ⟨List.tail, polyTimeFn_tailWord, fun _ => rfl⟩ hM₁'_in)
          rw [Bool.not_not] at htail
          exact (inPHLevel_bool_closed b (k + 1)).1 (inP_subset_inPHLevel b (k + 1)
            ((inPHLevel_bool_closed true 0).1 hne_P ⟨.notBit, rfl, fun z => by simp [OracleProg.eval]⟩)) htail
        have htrue_core : InPHLevel b (k + 1) (fun z => evalRem (unpairWord (unpairWord z.tail).1).1
            (unpairWord (unpairWord z.tail).1).2 ((unpairWord (unpairWord z.tail).2).2.length / 3)) := by
          have hmap : PolyTimeFn (fun zs => let w := (unpairWord zs).1.tail; let xp := (unpairWord w).1
              f₁ (pairWord (unpairWord xp).1 ((unpairWord xp).2 ++
                (unpairWord zs).2.take ((unpairWord (unpairWord w).2).2.length / 3)))) := by
            have hw := polyTimeFn_comp polyTimeFn_tailWord polyTimeFn_fst; have hxp := polyTimeFn_comp polyTimeFn_fst hw
            have hsuf := polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp polyTimeFn_unaryDiv3
              (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hw)))
            obtain ⟨pm, hpm, epm⟩ := polyTimeFn_comp ⟨pf₁, hpf₁, ef₁⟩
              (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst hxp)
                (polyTimeFn_append (polyTimeFn_comp polyTimeFn_snd hxp) hsuf))
            exact ⟨pm, hpm, fun zs => by simpa only [unary_length] using epm zs⟩
          have hdle : ∀ z : Word, (unpairWord (unpairWord z.tail).2).2.length / 3 ≤
              (PolyBound.linear 1).eval z.length := fun z => by
            have := unpairWord_snd_length_le (unpairWord z.tail).2; have := unpairWord_snd_length_le z.tail
            have : z.tail.length ≤ z.length := by cases z <;> simp
            have := PolyBound.le_linear_one z.length; omega
          have hM₁'_red := inPHLevel_red_closed (!b) k ⟨_, hmap, fun _ => rfl⟩ hM₁'_in
          cases b <;> refine ⟨_, PolyBound.linear 1, hM₁'_red, fun z => ?_⟩ <;>
            simp only [evalRem, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, unpairWord_pairWord]
          · exact ⟨fun h s hsl => h (s.take _) (by simp [List.length_take, hsl, hdle z]), fun h s hsl => by
              have h' := h (s ++ List.replicate ((PolyBound.linear 1).eval z.length - s.length) false)
                (by have := hdle z; simp; omega)
              rwa [List.take_left' hsl] at h'⟩
          · exact ⟨fun ⟨s, hsl, hs⟩ => ⟨s ++ List.replicate ((PolyBound.linear 1).eval z.length - s.length) false,
                by have := hdle z; simp; omega, by rwa [List.take_left' hsl]⟩,
              fun ⟨s, hsl, hs⟩ => ⟨s.take _, by simp [List.length_take, hsl, hdle z], hs⟩⟩
        have hor := (inPHLevel_bool_closed b (k + 1)).2 hfalse_part
          ((inPHLevel_bool_closed b (k + 1)).1 (inP_subset_inPHLevel b (k + 1) hguard_P) htrue_core)
        have heq : (fun z => (!(z == []) && !wordToBool z && M₁' z.tail) || ((!(z == []) && wordToBool z &&
            guardW z.tail) && evalRem (unpairWord (unpairWord z.tail).1).1 (unpairWord (unpairWord z.tail).1).2
              ((unpairWord (unpairWord z.tail).2).2.length / 3))) = M' := by
          funext z; dsimp only [M']; cases z == [] <;> cases wordToBool z <;> cases guardW z.tail <;> simp
        rwa [heq] at hor
      have hM'_DSR : IsDownwardSelfReducible M' := by
        obtain ⟨pG, hpG, eG⟩ := hguard_P
        let hw := OracleProg.tailWord; let hxp := OracleProg.comp .fst hw; let hsr := OracleProg.comp .snd hw
        let hx := OracleProg.comp .fst hxp; let hpref := OracleProg.comp .snd hxp
        let hslack := OracleProg.comp .fst hsr; let hrem := OracleProg.comp .snd hsr
        let child (bit : Bool) : OracleProg := .comp (.consBit true) (.pair (.pair hx (.append hpref (.const [bit])))
          (.pair hslack (.comp .tailWord (.comp .tailWord (.comp .tailWord hrem)))))
        let leafCall : OracleProg := .comp .oracle (.comp (.consBit false) (.comp pf₁ (.pair hx hpref)))
        let branchCall : OracleProg := if b then .ite (.comp .oracle (child false)) (.const [true])
          (.comp .oracle (child true)) else
          .ite (.comp .oracle (child false)) (.comp .oracle (child true)) (.const [false])
        let remGe3 : OracleProg := .comp .notBit (.eqWord (.comp .tailWord (.comp .tailWord hrem)) (.const []))
        let D : OracleProg := .ite (.eqWord .id (.const [])) (.const [false]) (.ite .notBit
          (.comp (mapOracleProg D₁ (.consBit false)) .tailWord)
          (.ite pG (.ite remGe3 branchCall leafCall) (.const [false])))
        have hev_map : ∀ (p0 : OracleProg) (O : Lang) (u : Word),
            (mapOracleProg p0 (.consBit false)).eval O u = p0.eval (fun y => O (false :: y)) u :=
          fun p0 O u => by simpa [OracleProg.eval] using eval_mapOracleProg O (g := .consBit false) rfl p0 u
        have hqfree := oracleFree_queries_eq_nil
        have hrem_ev : ∀ O w, wordToBool (remGe3.eval O (true :: w)) =
            decide (3 ≤ (unpairWord (unpairWord w).2).2.length) := fun O w => by
          simp only [remGe3, hrem, hsr, hw, OracleProg.eval, List.tail_cons, wordToBool_singleton]
          rcases (unpairWord (unpairWord w).2).2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
        have hpG_ev : ∀ O w, wordToBool (pG.eval O (true :: w)) = guardW w := fun O w => by
          rw [OracleProg.eval_oracleFree_eq hpG O emptyOracle, eG]
          simp only [List.tail_cons, show ∀ (hd : Bool) (u : Word), ((hd :: u) == []) = false from fun _ _ => rfl,
            show ∀ u : Word, wordToBool (true :: u) = true from fun _ => rfl, Bool.not_false, Bool.true_and]
        refine ⟨D, fun O z q hq => ?_, fun z => ?_⟩
        · cases z with
          | nil => simp [D, OracleProg.queries, OracleProg.eval] at hq
          | cons hd w =>
              cases hd with
              | false =>
                  simp only [D, OracleProg.queries, OracleProg.eval, List.tail_cons, wordToBool_singleton,
                    show ((false :: w) == []) = false from rfl, show wordToBool (false :: w) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.nil_append] at hq
                  obtain ⟨q', rfl, hq'⟩ := mapOracleProg_consFalse_queries D₁ O w q hq
                  have := hD₁_short _ w q' hq'; simp; omega
              | true =>
                  have hrem_q :=
                    hqfree remGe3 (by simp [remGe3, hrem, hsr, hw, OracleProg.oracleFree]) O (true :: w)
                  simp only [D, OracleProg.queries, OracleProg.eval, wordToBool_singleton,
                    hqfree pG hpG, List.nil_append, show ((true :: w) == []) = false from rfl,
                    show wordToBool (true :: w) = true from rfl,
                    Bool.false_eq_true, ↓reduceIte, Bool.not_true, hpG_ev, hrem_q, hrem_ev] at hq
                  by_cases hG : guardW w = true
                  · simp only [hG, ↓reduceIte] at hq
                    have hG' := hG; simp only [guardW, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hG'
                    set x := (unpairWord (unpairWord w).1).1; set pref := (unpairWord (unpairWord w).1).2
                    set slack := (unpairWord (unpairWord w).2).1; set rem := (unpairWord (unpairWord w).2).2
                    have hwlen : w.length = 2 * (2 * x.length + pref.length + 2) +
                        (2 * slack.length + rem.length + 2) + 2 := by rw [hG'.1]; simp [pairWord_length]
                    by_cases hrem3 : 3 ≤ rem.length
                    · simp only [hrem3, decide_true, ↓reduceIte] at hq
                      have hchild_q : ∀ bit, (child bit).queries O (true :: w) = [] := fun bit => hqfree (child bit)
                        (by simp [child, hx, hpref, hslack, hrem, hxp, hsr, hw, OracleProg.oracleFree]) O _
                      have hchild_len : ∀ bit,
                          ((child bit).eval O (true :: w)).length < (true :: w).length := fun bit => by
                        simp only [child, hx, hpref, hslack, hrem, hxp, hsr, hw, OracleProg.eval, List.tail_cons,
                          List.length_cons, pairWord_length, List.length_append, List.length_nil, List.length_tail]
                        change 2 * (2 * x.length + (pref.length + 1) + 2) +
                          (2 * slack.length + (rem.length - 1 - 1 - 1) + 2) + 2 + 1 < w.length + 1; omega
                      cases b <;> simp only [branchCall, ↓reduceIte, Bool.false_eq_true, OracleProg.queries,
                        hchild_q, List.nil_append, List.mem_append, List.mem_singleton] at hq
                      all_goals
                        rcases hq with rfl | h2
                        · exact hchild_len false
                        · split_ifs at h2 <;> simp at h2; subst h2; exact hchild_len true
                    · simp only [hrem3, decide_false, Bool.false_eq_true, ↓reduceIte] at hq
                      have hlf_q := hqfree (OracleProg.comp (.consBit false) (.comp pf₁ (.pair hx hpref)))
                        (by simp [hx, hpref, hxp, hw, OracleProg.oracleFree, hpf₁]) O (true :: w)
                      have hlf_eq : leafCall.queries O (true :: w) =
                          [((OracleProg.consBit false).comp (pf₁.comp (hx.pair hpref))).eval O (true :: w)] := by
                        unfold leafCall OracleProg.queries; rw [hlf_q]; rfl
                      rw [hlf_eq, List.mem_singleton] at hq; subst hq
                      simp only [hx, hpref, hxp, hw, OracleProg.eval, List.tail_cons, List.length_cons,
                        OracleProg.eval_oracleFree_eq hpf₁ O emptyOracle, ef₁, hwlen]
                      have := hBf₁ (pairWord x pref); have := hG'.2
                      have := Bf₁.eval_mono (show (pairWord x pref).length ≤
                        2 * x.length + (pref.length + rem.length / 3) + 2 by simp [pairWord_length])
                      change (f₁ (pairWord x pref)).length + 1 <
                        2 * (2 * x.length + pref.length + 2) + (2 * slack.length + rem.length + 2) + 2 + 1; omega
                  · simp [hG] at hq
        · cases z with
          | nil => simp [D, M', OracleProg.eval]
          | cons hd w =>
              cases hd with
              | false =>
                  have hO_eq : (fun y => M' (false :: y)) = M₁' := funext fun y => by
                    simp only [M', show ∀ (hd : Bool) (u : Word), ((hd :: u) == []) = false from fun _ _ => rfl,
                      show ∀ u : Word, wordToBool (false :: u) = false from fun _ => rfl,
                      Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.tail_cons]
                  rw [show M' (false :: w) = M₁' w from congrFun hO_eq w]
                  simp only [D, OracleProg.eval, List.tail_cons, show ((false :: w) == []) = false from rfl,
                    show wordToBool (false :: w) = false from rfl, wordToBool_singleton,
                    Bool.false_eq_true, ↓reduceIte, Bool.not_false, hev_map, hO_eq, hD₁_eval w]
              | true =>
                  change _ = if guardW w = true then evalRem (unpairWord (unpairWord w).1).1
                    (unpairWord (unpairWord w).1).2 ((unpairWord (unpairWord w).2).2.length / 3) else false
                  simp only [D, OracleProg.eval, show ((true :: w) == []) = false from rfl,
                    show wordToBool (true :: w) = true from rfl, wordToBool_singleton,
                    Bool.false_eq_true, ↓reduceIte, Bool.not_true, hpG_ev]
                  by_cases hG : guardW w = true
                  · simp only [hG, ↓reduceIte, hrem_ev]
                    set x := (unpairWord (unpairWord w).1).1; set pref := (unpairWord (unpairWord w).1).2
                    set slack := (unpairWord (unpairWord w).2).1; set rem := (unpairWord (unpairWord w).2).2
                    by_cases hrem3 : 3 ≤ rem.length
                    · have hrem_div : rem.length / 3 = rem.tail.tail.tail.length / 3 + 1 := by
                        simp [List.length_tail]; omega
                      have hchild_M' : ∀ bit, M' ((child bit).eval M' (true :: w)) =
                          evalRem x (pref ++ [bit]) (rem.tail.tail.tail.length / 3) := fun bit => by
                        have hG' := hG; simp only [guardW, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hG'
                        have hgc : guardW (pairWord (pairWord x (pref ++ [bit]))
                            (pairWord slack rem.tail.tail.tail)) = true := by
                          simp only [guardW, unpairWord_pairWord, beq_self_eq_true, Bool.true_and,
                            decide_eq_true_eq, List.length_append, List.length_singleton]
                          have := hG'.2
                          rwa [show pref.length + 1 + rem.tail.tail.tail.length / 3 =
                            pref.length + rem.length / 3 by omega]
                        have hev_c : (child bit).eval M' (true :: w) =
                            true :: pairWord (pairWord x (pref ++ [bit])) (pairWord slack rem.tail.tail.tail) := by
                          simp only [child, hx, hpref, hslack, hrem, hxp, hsr, hw, OracleProg.eval, List.tail_cons]; rfl
                        rw [hev_c]; simp only [M', show ∀ u : Word, ((true :: u) == []) = false from fun _ => rfl,
                          show ∀ u : Word, wordToBool (true :: u) = true from fun _ => rfl,
                          Bool.false_eq_true, ↓reduceIte, Bool.not_true, List.tail_cons, hgc, unpairWord_pairWord]
                      simp only [hrem3, decide_true, ↓reduceIte, hrem_div, hevalRem_succ]
                      cases b <;> simp only [branchCall, ↓reduceIte, Bool.false_eq_true, OracleProg.eval,
                        wordToBool_singleton, hchild_M'] <;>
                        cases evalRem x (pref ++ [false]) (rem.tail.tail.tail.length / 3) <;> simp
                    · have hdiv0 : rem.length / 3 = 0 := by omega
                      simp only [hrem3, decide_false, Bool.false_eq_true, ↓reduceIte, hdiv0, hevalRem_zero,
                        leafCall, hx, hpref, hxp, hw, OracleProg.eval, List.tail_cons,
                        OracleProg.eval_oracleFree_eq hpf₁ M' emptyOracle, ef₁, M',
                        show ∀ u : Word, ((false :: u) == []) = false from fun _ => rfl,
                        show ∀ u : Word, wordToBool (false :: u) = false from fun _ => rfl,
                        Bool.not_false, wordToBool_singleton]; rfl
                  · simp [hG]
      have hred_M' : PolyManyOneRed M M' := by
        let f : Word → Word := fun x =>
          true :: pairWord (pairWord x []) (pairWord (unary (Bf₁.eval (2 * x.length + p.eval x.length + 2) + 1))
            (unary (3 * p.eval x.length)))
        have hf : PolyTimeFn f := by
          have hpU := polyTimeFn_polyBound_unary p
          have hslack := polyTimeFn_comp (polyTimeFn_consBit true) (polyTimeFn_comp (polyTimeFn_polyBound_unary Bf₁)
            (polyTimeFn_append (polyTimeFn_append (polyTimeFn_append polyTimeFn_id polyTimeFn_id) hpU)
              (polyTimeFn_const [true, true])))
          obtain ⟨pF, hpF, epF⟩ := polyTimeFn_comp (polyTimeFn_consBit true) (polyTimeFn_pair
            (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const [])) (polyTimeFn_pair hslack
              (polyTimeFn_append (polyTimeFn_append hpU hpU) hpU)))
          refine ⟨pF, hpF, fun x => ?_⟩; rw [epF x]; dsimp only [f, id_eq]
          rw [show (x ++ x ++ unary (p.eval x.length) ++ [true, true]).length = 2 * x.length + p.eval x.length + 2 by
              simp [unary_length]; omega,
            show unary (p.eval x.length) ++ unary (p.eval x.length) ++ unary (p.eval x.length) =
              unary (3 * p.eval x.length) by simp only [unary, ← List.replicate_add]; congr 1; omega]
          simp only [unary, List.replicate_succ]
        refine ⟨f, hf, fun x => Bool.eq_iff_iff.mpr ?_⟩
        have hgf : guardW (pairWord (pairWord x []) (pairWord
            (unary (Bf₁.eval (2 * x.length + p.eval x.length + 2) + 1)) (unary (3 * p.eval x.length)))) = true := by
          simp only [guardW, unpairWord_pairWord, beq_self_eq_true, Bool.true_and, unary_length, List.length_nil,
            Nat.zero_add, show 3 * p.eval x.length / 3 = p.eval x.length by omega, Nat.le_refl, decide_true]
        simp only [f, M', show ∀ (hd : Bool) (w : Word), ((hd :: w) == []) = false from fun _ _ => rfl,
          show ∀ w : Word, wordToBool (true :: w) = true from fun _ => rfl, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, Bool.not_true, hgf, unpairWord_pairWord, unary_length,
          show 3 * p.eval x.length / 3 = p.eval x.length by omega]
        rw [hMspec x]
        cases b <;> simp only [evalRem, ↓reduceIte, Bool.false_eq_true, List.nil_append, ← hred₁, decide_eq_true_eq]
      exact ⟨M', hM'_in, hM'_DSR, hred_M'⟩

/-- **CJSW '24 Corollary 5.6 (Constructive Separations for Every Level of the Polynomial Hierarchy):**
1. For every `k ≥ 1`, every `rc ∈ {P, ZPP}`, and every paddable `Σ_k^P`-complete `L`:
   if `Σ_k^P ⊈ classOfRefuter rc`, then `ConstructiveSeparation rc L (classOfRefuter rc)`.
2. For every `k ≥ 2` and every paddable `Σ_k^P`-complete `L`:
   if `Σ_k^P ⊈ BPP`, then `ConstructiveSeparation .BPP L InBPP`.
3. For `k = 1` (`NP`) and `rc = BPP`: if `BPP ⊆ NP` and `NP ⊈ BPP`, then every paddable
   `NP`-complete `L` admits `ConstructiveSeparation .BPP L InBPP`. -/
theorem cjsw24_cor56_ph_constructive_sep :
    (∀ (k : Nat), 1 ≤ k → ∀ (rc : RefuterClass), rc ≠ .BPP →
      ∀ {L : Lang}, IsPaddable L → IsCompleteIn (InSigmaK k) L →
        (∃ M : Lang, InSigmaK k M ∧ ¬ classOfRefuter rc M) →
        ConstructiveSeparation rc L (classOfRefuter rc)) ∧
    (∀ (k : Nat), 2 ≤ k →
      ∀ {L : Lang}, IsPaddable L → IsCompleteIn (InSigmaK k) L →
        (∃ M : Lang, InSigmaK k M ∧ ¬ InBPP M) →
        ConstructiveSeparation .BPP L InBPP) ∧
    ((∀ Q, InBPP Q → InNP Q) →
      ∀ {L : Lang}, IsPaddable L → IsCompleteIn InNP L →
        (∃ M : Lang, InNP M ∧ ¬ InBPP M) →
        ConstructiveSeparation .BPP L InBPP) := by
  refine ⟨fun k hk rc hne L hpad hcomp ⟨M, hM, hnotM⟩ => ?_,
          fun k hk L hpad hcomp ⟨M, hM, hnotM⟩ => ?_,
          fun hBPPNP L hpad hcomp ⟨M, hM, hnotM⟩ => ?_⟩
  · obtain ⟨M', hM', hDSR, hred⟩ := exists_dsr_of_inPHLevel true k hM
    have hnotM' : ¬ classOfRefuter rc M' := fun h => hnotM (classOfRefuter_red_closed rc hred h)
    exact (cjsw24_thm55_dsr_constructive_sep hpad hcomp hM' hDSR).1
      (fun Q hQ => inPHLevel_mono true hk hQ) rc hne hnotM'
  · obtain ⟨M', hM', hDSR, hred⟩ := exists_dsr_of_inPHLevel true k hM
    have hnotM' : ¬ InBPP M' := fun h => hnotM (inBPP_red_closed hred h)
    exact (cjsw24_thm55_dsr_constructive_sep hpad hcomp hM' hDSR).2.1
      (fun Q hQ => inPHLevel_mono true hk hQ) hnotM'
  · obtain ⟨M', hM', hDSR, hred⟩ := exists_dsr_of_inPHLevel true 1 hM
    have hnotM' : ¬ InBPP M' := fun h => hnotM (inBPP_red_closed hred h)
    exact (cjsw24_thm55_dsr_constructive_sep hpad hcomp hM' hDSR).2.2
      (fun _ h => h) hBPPNP hnotM'

/-! ## Section 2: Concrete 3-CNF Counting/Parity DSR, `PP`, `⊕P`, Vereshchagin `MA ⊆ PP`, and `P^{⊕P} = ⊕P` -/

/-- A Boolean literal `(var, negated)`. -/
abbrev Lit := Nat × Bool

/-- A disjunctive clause of Boolean literals. -/
abbrev Clause := List Lit

/-- A CNF formula represented as a list of clauses. -/
abbrev CNF := List Clause

/-- A CNF formula is a 3-CNF when every clause has width at most `3`. -/
def Is3CNF (φ : CNF) : Prop := ∀ c ∈ φ, c.length ≤ 3

/-- Evaluate a literal under assignment `a : Nat → Bool`. -/
def evalLit (a : Nat → Bool) (l : Lit) : Bool :=
  if l.2 then !a l.1 else a l.1

/-- Evaluate a clause under assignment `a`. -/
def evalClause (a : Nat → Bool) (c : Clause) : Bool := c.any (evalLit a)

/-- Evaluate a CNF formula under assignment `a`. -/
def evalCNF (a : Nat → Bool) (φ : CNF) : Bool := φ.all (evalClause a)

/-- Restrict a clause by setting variable `0 := b` and shifting higher variables down by `1`. -/
def restrictClause (b : Bool) (c : Clause) : Option Clause :=
  if c.any (fun l => decide (l.1 = 0) && (if l.2 then !b else b)) then none
  else some (c.filterMap fun l => match l.1 with | 0 => none | v + 1 => some (v, l.2))

/-- Restrict a CNF formula by setting variable `0 := b` and shifting remaining variables down by `1`. -/
def restrictCNF (b : Bool) (φ : CNF) : CNF := φ.filterMap (restrictClause b)

/-- Restricting a 3-CNF preserves the 3-CNF clause-width bound. -/
theorem is3CNF_restrictCNF (b : Bool) {φ : CNF} (h : Is3CNF φ) : Is3CNF (restrictCNF b φ) := by
  intro c' hc'; simp only [restrictCNF, List.mem_filterMap] at hc'
  obtain ⟨c, hc, hrc⟩ := hc'; unfold restrictClause at hrc
  by_cases hsat : c.any (fun l => decide (l.1 = 0) && (if l.2 then !b else b)) = true
  · simp [hsat] at hrc
  · simp only [Bool.eq_false_iff.mpr hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrc
    subst hrc; exact Nat.le_trans (List.length_filterMap_le _ _) (h c hc)

/-- Semantic correctness of `restrictCNF`: evaluating `φ` on `(b, a 0, a 1, ...)` equals evaluating
`restrictCNF b φ` on `a`. -/
theorem evalCNF_restrictCNF (b : Bool) (a : Nat → Bool) (φ : CNF) :
    evalCNF (fun i => match i with | 0 => b | i' + 1 => a i') φ = evalCNF a (restrictCNF b φ) := by
  have hcl : ∀ c : Clause, (match restrictClause b c with | none => true | some c' => evalClause a c') =
      evalClause (fun i => match i with | 0 => b | i' + 1 => a i') c := fun cl => by
    unfold restrictClause
    by_cases hsat : cl.any (fun l => decide (l.1 = 0) && (if l.2 then !b else b)) = true
    · obtain ⟨l, hl, hv, hval⟩ := by simpa only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hsat
      simp only [hsat, ↓reduceIte]; exact (List.any_eq_true.mpr ⟨l, hl, by simp only [evalLit, hv]; exact hval⟩).symm
    · simp only [Bool.eq_false_iff.mpr hsat, Bool.false_eq_true, ↓reduceIte]
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_exists, not_and] at hsat
      apply Bool.eq_iff_iff.mpr; simp only [evalClause, List.any_eq_true, List.mem_filterMap]; constructor
      · rintro ⟨l', ⟨l, hl, hm⟩, hev⟩; cases hv : l.1 with
        | zero => simp [hv] at hm
        | succ v => simp only [hv, Option.some.injEq] at hm; subst hm; exact ⟨l, hl, by simpa [evalLit, hv] using hev⟩
      · rintro ⟨l, hl, hev⟩; cases hv : l.1 with
        | zero => exact absurd (by simpa [evalLit, hv] using hev) (hsat l hl hv)
        | succ v => exact ⟨(v, l.2), ⟨l, hl, by simp [hv]⟩, by simpa [evalLit, hv] using hev⟩
  induction φ with
  | nil => rfl
  | cons c cs ih =>
      unfold evalCNF restrictCNF; rw [List.all_cons, List.filterMap_cons]
      have h1 := hcl c; cases hr : restrictClause b c <;> rw [hr] at h1
      · simp only [← h1, Bool.true_and]; exact ih
      · rw [List.all_cons, ← h1]; exact congrArg (evalClause _ _ && ·) ih

/-- Exact number of satisfying `m`-bit assignments to a CNF formula `φ`. -/
def countSatCNF (m : Nat) (φ : CNF) : Nat :=
  (Finset.univ.filter fun r : Fin m → Bool => evalCNF (fun i => if h : i < m then r ⟨i, h⟩ else false) φ = true).card

/-- Exact parity (`#SAT mod 2`) of a CNF formula `φ` over `m` variables. -/
def paritySatCNF (m : Nat) (φ : CNF) : Bool := decide (countSatCNF m φ % 2 = 1)

/-- **Exact Counting Downward Self-Reduction for CNF / 3-CNF:**
`#SAT_{m+1}(φ) = #SAT_m(φ|_{x_0=0}) + #SAT_m(φ|_{x_0=1})`. -/
theorem countSatCNF_succ (m : Nat) (φ : CNF) :
    countSatCNF (m + 1) φ = countSatCNF m (restrictCNF false φ) + countSatCNF m (restrictCNF true φ) := by
  unfold countSatCNF
  let P (r : Fin (m + 1) → Bool) : Prop := evalCNF (fun i => if h : i < m + 1 then r ⟨i, h⟩ else false) φ = true
  have hsplit : (Finset.univ.filter P).card =
      (Finset.univ.filter fun r => P r ∧ r 0 = false).card + (Finset.univ.filter fun r => P r ∧ r 0 = true).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; cases r 0 <;> simp
    · rw [Finset.disjoint_left]; intro r h1 h2; simp at h1 h2; rw [h1.2] at h2; cases h2.2
  have hbranch : ∀ b : Bool, (Finset.univ.filter fun r : Fin (m + 1) → Bool => P r ∧ r 0 = b).card =
      (Finset.univ.filter fun r : Fin m → Bool =>
        evalCNF (fun i => if h : i < m then r ⟨i, h⟩ else false) (restrictCNF b φ) = true).card := fun b => by
    refine Finset.card_bij (fun r _ => Fin.tail r) ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hr ⊢
      rw [← evalCNF_restrictCNF]; convert hr.1 using 2; funext i; cases i with
      | zero => simp [hr.2]
      | succ i' => by_cases h : i' < m <;> simp [h, show i' + 1 < m + 1 ↔ i' < m by omega, Fin.tail]
    · intro r₁ h₁ r₂ h₂ ht; simp only [Finset.mem_filter] at h₁ h₂
      funext i; exact Fin.cases (h₁.2.2.trans h₂.2.2.symm) (fun j => congrFun ht j) i
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨Fin.cons b s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp⟩, by simp⟩
      rw [← evalCNF_restrictCNF] at hs; convert hs using 2; funext i
      cases i with
      | zero => simp
      | succ i' =>
          by_cases h : i' < m
          · dsimp only; split_ifs <;> try omega
            exact Fin.cons_succ (α := fun _ => Bool) b s ⟨i', h⟩
          · simp [h, show ¬ (i' + 1 < m + 1) by omega]
  rw [hsplit, hbranch false, hbranch true]

/-- **Exact Parity Downward Self-Reduction for CNF / 3-CNF:**
`⊕SAT_{m+1}(φ) = ⊕SAT_m(φ|_{x_0=0}) ⊕ ⊕SAT_m(φ|_{x_0=1})`. -/
theorem paritySatCNF_succ (m : Nat) (φ : CNF) :
    paritySatCNF (m + 1) φ = (paritySatCNF m (restrictCNF false φ) != paritySatCNF m (restrictCNF true φ)) := by
  simp only [paritySatCNF, countSatCNF_succ]
  by_cases ha : countSatCNF m (restrictCNF false φ) % 2 = 1 <;>
    by_cases hb : countSatCNF m (restrictCNF true φ) % 2 = 1 <;> simp [ha, hb] <;> omega

/-- Operational `PP`: strict majority acceptance (`2 ^ q(|x|) < 2 * #{r : p(x, r) = 1}`) by an
oracle-free polynomial-time `OracleProg`. -/
def InPP (L : Lang) : Prop :=
  ∃ (p : OracleProg) (q : PolyBound), p.oracleFree = true ∧
    ∀ x : Word, L x = true ↔ 2 ^ (q.eval x.length) < 2 * coinAgreeCount p x (q.eval x.length) true

/-- Operational `⊕P`: odd acceptance count (`#{r : p(x, r) = 1} % 2 = 1`) by an oracle-free
polynomial-time `OracleProg`. -/
def InParityP (L : Lang) : Prop :=
  ∃ (p : OracleProg) (q : PolyBound), p.oracleFree = true ∧
    ∀ x : Word, L x = true ↔ coinAgreeCount p x (q.eval x.length) true % 2 = 1

/-- Operational `MA` (Merlin–Arthur): polynomial-length witness `w ∈ {0, 1}^{q₁(|x|)}` verified with
bounded two-sided error `≥ 2/3` vs `≤ 1/3` over `q₂(|x|)` Arthur coins. -/
def InMA (L : Lang) : Prop :=
  ∃ (p : OracleProg) (q₁ q₂ : PolyBound), p.oracleFree = true ∧
    ∀ x : Word,
      (L x = true → ∃ w : Word, w.length = q₁.eval x.length ∧
        2 * 2 ^ (q₂.eval x.length) ≤ 3 * coinAgreeCount p (pairWord x w) (q₂.eval x.length) true) ∧
      (L x = false → ∀ w : Word, w.length = q₁.eval x.length →
        3 * coinAgreeCount p (pairWord x w) (q₂.eval x.length) true ≤ 2 ^ (q₂.eval x.length))

private theorem wordToBool_coinsWord {m : Nat} (hm : 0 < m) (r : Fin m → Bool) :
    wordToBool (coinsWord r) = r ⟨0, hm⟩ := by
  cases m with
  | zero => omega
  | succ m' => cases h0 : r 0 <;> simp [coinsWord, List.ofFn_succ, wordToBool, h0]

private theorem two_pow_eq_two_mul_pred {m : Nat} (hm : 1 ≤ m) : 2 ^ m = 2 * 2 ^ (m - 1) := by
  cases m with | zero => omega | succ m' => simp [Nat.pow_succ]; ring

private theorem card_filter_first_false {m : Nat} (hm : 0 < m) :
    (Finset.univ.filter fun r : Fin m → Bool => r ⟨0, hm⟩ = false).card = 2 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ m' =>
      refine (Finset.card_bij (fun r _ => Fin.tail r) (fun _ _ => Finset.mem_univ _)
        (fun r₁ h₁ r₂ h₂ ht => by
          simp only [Finset.mem_filter] at h₁ h₂
          funext i; exact Fin.cases (h₁.2.trans h₂.2.symm) (fun j => congrFun ht j) i)
        (fun s _ => ⟨Fin.cons false s, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl, by simp⟩)).trans ?_
      simp [Fintype.card_pi]

private theorem polyTimeFn_ite_bit {c t e : Word → Bool}
    (hc : PolyTimeFn (fun x => [c x]))
    (ht : PolyTimeFn (fun x => [t x]))
    (he : PolyTimeFn (fun x => [e x])) :
    PolyTimeFn (fun x => [if c x then t x else e x]) := by
  obtain ⟨p, hp, ep⟩ := polyTimeFn_ite hc ht he
  exact ⟨p, hp, fun x => by have h := ep x; dsimp only at h ⊢; rw [h]; cases c x <;> rfl⟩

private theorem coinAgreeCount_pad {pm p : OracleProg} {x y : Word} {m M : Nat} {b : Bool} (hle : m ≤ M)
    (hev : ∀ r : Fin M → Bool, wordToBool (pm.eval emptyOracle (pairWord x (coinsWord r))) =
      wordToBool (p.eval emptyOracle (pairWord y ((coinsWord r).take m)))) :
    coinAgreeCount pm x M b = coinAgreeCount p y m b * 2 ^ (M - m) := by
  unfold coinAgreeCount
  rw [← card_filter_prefixCoins hle (fun u => wordToBool (p.eval emptyOracle (pairWord y (coinsWord u))) = b)]
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev, take_coinsWord_prefix hle r]

private theorem pairWord_len_le_poly2 (B : PolyBound) (x w : Word) (hw : w.length ≤ B.eval x.length) :
    (pairWord x w).length ≤ (((PolyBound.linear 2).add B).add (PolyBound.const 2)).eval x.length := by
  rw [pairWord_length]
  have h1 : 2 * x.length ≤ (PolyBound.linear 2).eval x.length := by simp [PolyBound.linear, PolyBound.eval]; omega
  have h2 := PolyBound.le_const_eval 2 x.length
  have h3 := PolyBound.eval_add_le (PolyBound.linear 2) B x.length
  have h4 := PolyBound.eval_add_le ((PolyBound.linear 2).add B) (PolyBound.const 2) x.length; omega

private theorem polyTimeFn_padCoins {p : OracleProg} (hp : p.oracleFree = true) (q : PolyBound) :
    PolyTimeFn (fun xwr => p.eval emptyOracle (pairWord (unpairWord xwr).1
      ((unpairWord xwr).2.take (q.eval (unpairWord xwr).1.length)))) := by
  have hrt := polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp (polyTimeFn_polyBound_unary q) polyTimeFn_fst)
  obtain ⟨pm, hpm, epm⟩ := polyTimeFn_comp ⟨p, hp, fun _ => rfl⟩ (polyTimeFn_pair polyTimeFn_fst hrt)
  exact ⟨pm, hpm, fun xwr => by simpa only [unary_length] using epm xwr⟩

private theorem card_pad_true_tail (p : OracleProg) (x : Word) {m M : Nat} (hle : m ≤ M) :
    (Finset.univ.filter fun r : Fin M → Bool =>
      wordToBool (p.eval emptyOracle (pairWord x ((coinsWord r).take m))) = true ∧
      (coinsWord r).drop m = unary (M - m)).card = coinAgreeCount p x m true := by
  unfold coinAgreeCount; refine Finset.card_bij (fun r _ => prefixCoins hle r) ?_ ?_ ?_
  · intro r hr; simpa [take_coinsWord_prefix hle r] using (Finset.mem_filter.mp hr).2.1
  · intro r₁ h₁ r₂ h₂ hpr; simp only [Finset.mem_filter] at h₁ h₂
    funext i; by_cases hi : i.1 < m
    · exact congrFun hpr ⟨i.1, hi⟩
    · have g := (congrArg (fun l => l[i.1 - m]?) h₁.2.2).trans (congrArg (fun l => l[i.1 - m]?) h₂.2.2).symm
      rw [List.getElem?_drop, List.getElem?_drop] at g
      simp only [coinsWord, List.getElem?_ofFn, show m + (i.1 - m) = i.1 by omega, i.2, ↓reduceDIte] at g
      exact Option.some.inj g
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let r : Fin M → Bool := fun i => if h : i.1 < m then u ⟨i.1, h⟩ else true
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, funext fun i => by simp [prefixCoins, r, i.2]⟩
    · have htk : (coinsWord r).take m = coinsWord u := List.ext_getElem
        (by simp [coinsWord_length, List.length_take, hle])
        (fun i hi _ => by simp [coinsWord, r, show i < m by simp [coinsWord_length] at hi; omega])
      rwa [htk]
    · exact List.ext_getElem (by simp [coinsWord_length, List.length_drop, unary])
        (fun i _ _ => by simp [coinsWord, r, unary, show ¬(m + i < m) by omega])

private theorem card_shifted_pad_true_tail (p : OracleProg) (x : Word) {m M : Nat} (hle : m + 1 ≤ M) :
    (Finset.univ.filter fun r : Fin M → Bool =>
      if wordToBool (coinsWord r) = true then
        wordToBool (p.eval emptyOracle (pairWord x ((coinsWord r).tail.take m))) = true ∧
        (coinsWord r).tail.drop m = unary (M - 1 - m)
      else (coinsWord r).tail = unary (M - 1)).card = 1 + coinAgreeCount p x m true := by
  have hMpos : 0 < M := by omega
  let S0 := Finset.univ.filter fun r : Fin M → Bool => r ⟨0, hMpos⟩ = false ∧ (coinsWord r).tail = unary (M - 1)
  let S1 := Finset.univ.filter fun r : Fin M → Bool => r ⟨0, hMpos⟩ = true ∧
    wordToBool (p.eval emptyOracle (pairWord x ((coinsWord r).tail.take m))) = true ∧
    (coinsWord r).tail.drop m = unary (M - 1 - m)
  have hsp : (Finset.univ.filter fun r : Fin M → Bool =>
      if wordToBool (coinsWord r) = true then
        wordToBool (p.eval emptyOracle (pairWord x ((coinsWord r).tail.take m))) = true ∧
        (coinsWord r).tail.drop m = unary (M - 1 - m)
      else (coinsWord r).tail = unary (M - 1)).card = S0.card + S1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext r; simp only [S0, S1, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
        wordToBool_coinsWord hMpos r]
      cases r ⟨0, hMpos⟩ <;> simp
    · rw [Finset.disjoint_left]; intro r h1 h2; simp [S0, S1] at h1 h2; rw [h1.1] at h2; cases h2.1
  have hS0 : S0.card = 1 := by
    let r0 : Fin M → Bool := fun i => if i.1 = 0 then false else true
    have heq : S0 = {r0} := by
      ext r; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h0, htl⟩; funext i; by_cases hi : i.1 = 0
        · rw [show i = ⟨0, hMpos⟩ from Fin.ext hi, h0]; simp [r0]
        · have g := congrArg (fun l => l[i.1 - 1]?) htl
          rw [← List.drop_one, List.getElem?_drop] at g
          simp only [coinsWord, unary, List.getElem?_ofFn, List.getElem?_replicate,
            show 1 + (i.1 - 1) = i.1 by omega, i.2, ↓reduceDIte, show i.1 - 1 < M - 1 by omega] at g
          simp [r0, hi, Option.some.inj g]
      · rintro rfl; exact ⟨by simp [r0], List.ext_getElem (by simp [coinsWord_length, List.length_tail, unary])
          (fun i _ _ => by simp [coinsWord, r0, unary])⟩
    rw [heq, Finset.card_singleton]
  have hS1 : S1.card = coinAgreeCount p x m true := by
    rw [← card_pad_true_tail p x (M := M - 1) (by omega)]
    refine Finset.card_bij (fun r _ => fun i : Fin (M - 1) => r ⟨1 + i.1, by omega⟩) ?_ ?_ ?_
    · intro r hr; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have htl : (coinsWord r).tail = coinsWord (fun i : Fin (M - 1) => r ⟨1 + i.1, by omega⟩) :=
        List.ext_getElem (by simp [coinsWord_length, List.length_tail]) (fun i _ _ => by simp [coinsWord, Nat.add_comm])
      rw [← htl]; exact hr.2
    · intro r₁ h₁ r₂ h₂ hf; simp only [S1, Finset.mem_filter] at h₁ h₂
      funext i; by_cases hi : i.1 = 0
      · rw [show i = ⟨0, hMpos⟩ from Fin.ext hi, h₁.2.1, h₂.2.1]
      · simpa [show 1 + (i.1 - 1) = i.1 by omega] using congrFun hf ⟨i.1 - 1, by omega⟩
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      let r : Fin M → Bool := fun i => if h : i.1 = 0 then true else u ⟨i.1 - 1, by omega⟩
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r], ?_⟩, funext fun i => by simp [r]⟩
      have htl : (coinsWord r).tail = coinsWord u :=
        List.ext_getElem (by simp [coinsWord_length, List.length_tail]) (fun i _ _ => by simp [coinsWord, r])
      rwa [htl]
  rw [hsp, hS0, hS1]

/-- `InPP` is closed under polynomial-time many-one reductions. -/
theorem inPP_red_closed {L₁ L₂ : Lang} (hred : PolyManyOneRed L₁ L₂) (h₂ : InPP L₂) : InPP L₁ := by
  obtain ⟨f, hf, hfeq⟩ := hred; obtain ⟨Bf, hBf⟩ := polyTimeFn_length_bound hf
  obtain ⟨p, q, hp, hspec⟩ := h₂; let q' : PolyBound := q.comp Bf
  have hfx := polyTimeFn_comp hf polyTimeFn_fst
  have hrt := polyTimeFn_takeLen polyTimeFn_snd (polyTimeFn_comp (polyTimeFn_polyBound_unary q) hfx)
  obtain ⟨pm, hpm, epm⟩ := polyTimeFn_comp ⟨p, hp, fun _ => rfl⟩ (polyTimeFn_pair hfx hrt)
  refine ⟨pm, q', hpm, fun x => ?_⟩; rw [hfeq x, hspec (f x)]
  have hle : q.eval (f x).length ≤ q'.eval x.length :=
    Nat.le_trans (q.eval_mono (hBf x)) (PolyBound.eval_comp_le q Bf x.length)
  have hcnt := coinAgreeCount_pad hle (pm := pm) (p := p) (x := x) (y := f x) (b := true)
    (fun r => by simp [epm])
  have hpow : 2 ^ (q'.eval x.length) = 2 ^ (q.eval (f x).length) * 2 ^ (q'.eval x.length - q.eval (f x).length) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hle]
  rw [hcnt, hpow, ← Nat.mul_assoc]; exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).symm

/-- `InNP ⊆ InPP`: add one coin bit `b` accepting unconditionally on `b = false` (`2^{M-1}` accepts)
and running the `NP` verifier on `b = true`, so strict majority holds iff a witness exists. -/
theorem inNP_subset_inPP {L : Lang} (hL : InNP L) : InPP L := by
  obtain ⟨V, q, ⟨pV, hpV, eV⟩, hspec⟩ := hL; let q' : PolyBound := q.add (PolyBound.const 1)
  have hrt := polyTimeFn_takeLen (polyTimeFn_comp polyTimeFn_tailWord polyTimeFn_snd)
    (polyTimeFn_comp (polyTimeFn_polyBound_unary q) polyTimeFn_fst)
  obtain ⟨pm, hpm, epm⟩ := polyTimeFn_ite (polyTimeFn_compHead polyTimeFn_snd)
    (polyTimeFn_compHeadOf hpV (polyTimeFn_pair polyTimeFn_fst hrt)) (polyTimeFn_const [true])
  refine ⟨pm, q', hpm, fun x => ?_⟩; set m := q.eval x.length; set M := q'.eval x.length
  have hM : m + 1 ≤ M := by
    have := PolyBound.le_const_eval 1 x.length; have := PolyBound.eval_add_le q (PolyBound.const 1) x.length
    dsimp only [M, q', m] at *; omega
  have hMpos : 0 < M := by omega
  have hsplit : coinAgreeCount pm x M true =
      (Finset.univ.filter fun r : Fin M → Bool => r ⟨0, hMpos⟩ = false).card +
      (Finset.univ.filter fun r : Fin M → Bool => r ⟨0, hMpos⟩ = true ∧
        V (pairWord x ((coinsWord r).tail.take m)) = true).card := by
    unfold coinAgreeCount; rw [← Finset.card_union_of_disjoint]
    · congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, epm,
        unpairWord_pairWord, wordToBool_coinsWord hMpos r]; cases r ⟨0, hMpos⟩ <;> simp [eV, m]
    · rw [Finset.disjoint_left]; intro r h1 h2; simp at h1 h2; rw [h1] at h2; cases h2.1
  rw [hspec x, hsplit, card_filter_first_false hMpos, two_pow_eq_two_mul_pred (by omega)]; constructor
  · rintro ⟨w, hwl, hVw⟩
    let r0 : Fin M → Bool :=
      fun i => if i.1 = 0 then true else if h : i.1 - 1 < m then w[i.1 - 1]'(by omega) else false
    have htail : (coinsWord r0).tail.take m = w :=
      List.ext_getElem (by simp [coinsWord_length, List.length_tail, List.length_take]; omega)
        (fun i _ _ => by simp [coinsWord, r0, show i < m by omega])
    have hmem : r0 ∈ Finset.univ.filter fun r : Fin M → Bool =>
        r ⟨0, hMpos⟩ = true ∧ V (pairWord x ((coinsWord r).tail.take m)) = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by rw [htail]; exact hVw⟩
    have := Finset.card_pos.mpr ⟨r0, hmem⟩; omega
  · intro hlt
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun r : Fin M → Bool =>
      r ⟨0, hMpos⟩ = true ∧ V (pairWord x ((coinsWord r).tail.take m)) = true).card by omega)
    exact ⟨(coinsWord r).tail.take m, by simp [coinsWord_length, List.length_tail, List.length_take]; omega,
      (Finset.mem_filter.mp hr).2.2⟩

/-- `InBPP ⊆ InMA` (zero-length witness). -/
theorem inBPP_subset_inMA {L : Lang} (hL : InBPP L) : InMA L := by
  obtain ⟨p, q, hp, hspec⟩ := hL
  obtain ⟨pm, hpm, epm⟩ := polyTimeFn_comp ⟨p, hp, fun _ => rfl⟩
    (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst) polyTimeFn_snd)
  refine ⟨pm, PolyBound.const 0, q, hpm, fun x => ⟨fun hT => ?_, fun hF w _ => ?_⟩⟩
  · refine ⟨List.replicate ((PolyBound.const 0).eval x.length) false, by simp, ?_⟩
    have h1 := hspec x; rw [hT] at h1; simpa [coinAgreeCount, epm] using h1
  · have h1 := hspec x; rw [hF] at h1; have hsum := coinAgreeCount_add_not p x (q.eval x.length) false
    have h2 : coinAgreeCount pm (pairWord x w) (q.eval x.length) true = coinAgreeCount p x (q.eval x.length) true := by
      unfold coinAgreeCount; congr 1; ext r; simp [epm]
    rw [h2]; simp only [Bool.not_false] at hsum; omega

/-- Every existential polynomial projection of a `BPP` predicate (`ExistsPolyOp InBPP`) lies in `InMA`. -/
theorem existsPolyOp_inBPP_subset_inMA {L : Lang} (h : ExistsPolyOp InBPP L) : InMA L := by
  obtain ⟨M, q₁, ⟨p, q₂, hp, hspec⟩, hL⟩ := h
  let q₂' : PolyBound := q₂.comp (((PolyBound.linear 2).add q₁).add (PolyBound.const 2))
  obtain ⟨pm, hpm, epm⟩ := polyTimeFn_padCoins hp q₂
  have hle_q2 : ∀ x w : Word, w.length = q₁.eval x.length → q₂.eval (pairWord x w).length ≤ q₂'.eval x.length :=
    fun x w hwl => Nat.le_trans (q₂.eval_mono (pairWord_len_le_poly2 q₁ x w (by omega)))
      (PolyBound.eval_comp_le q₂ _ x.length)
  have hlift : ∀ x w : Word, w.length = q₁.eval x.length →
      coinAgreeCount pm (pairWord x w) (q₂'.eval x.length) true =
      coinAgreeCount p (pairWord x w) (q₂.eval (pairWord x w).length) true *
        2 ^ (q₂'.eval x.length - q₂.eval (pairWord x w).length) :=
    fun x w hwl => coinAgreeCount_pad (hle_q2 x w hwl) (fun r => by simp [epm])
  refine ⟨pm, q₁, q₂', hpm, fun x => ⟨fun hT => ?_, fun hF w hwl => ?_⟩⟩
  · obtain ⟨w, hwl, hMw⟩ := (hL x).mp hT; refine ⟨w, hwl, ?_⟩
    have hle := hle_q2 x w hwl; have h1 := hspec (pairWord x w); rw [hMw] at h1
    have hpow : 2 ^ (q₂'.eval x.length) = 2 ^ (q₂.eval (pairWord x w).length) *
        2 ^ (q₂'.eval x.length - q₂.eval (pairWord x w).length) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    rw [hlift x w hwl, hpow, ← Nat.mul_assoc 2, ← Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ h1
  · have hMw : M (pairWord x w) = false := by
      cases hM : M (pairWord x w) with | false => rfl | true => exact absurd ((hL x).mpr ⟨w, hwl, hM⟩) (by simp [hF])
    have hle := hle_q2 x w hwl; have h1 := hspec (pairWord x w); rw [hMw] at h1
    have hsum := coinAgreeCount_add_not p (pairWord x w) (q₂.eval (pairWord x w).length) false
    simp only [Bool.not_false] at hsum
    have h3 : 3 * coinAgreeCount p (pairWord x w) (q₂.eval (pairWord x w).length) true ≤
        2 ^ (q₂.eval (pairWord x w).length) := by omega
    have hpow : 2 ^ (q₂'.eval x.length) = 2 ^ (q₂.eval (pairWord x w).length) *
        2 ^ (q₂'.eval x.length - q₂.eval (pairWord x w).length) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    rw [hlift x w hwl, hpow, ← Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ h3

/-- **Vereshchagin's Theorem (`inMA_subset_inPP`, pure `Nat`):** `MA ⊆ PP`.
Amplifies the Arthur verifier via `majority_amplify_exp_core` to error `≤ 2^{-(q₁(|x|) + 3)}`, then
flips one outer coin `b`: `b = true` simulates the amplified verifier on `(w, R)`, and `b = false`
rejects solely when `w = 1^{q₁(|x|)}` and `R[0] = false` (size `2^{Q-1}`). -/
theorem inMA_subset_inPP {L : Lang} (hL : InMA L) : InPP L := by
  obtain ⟨p, q₁, q₂, hp, hspec⟩ := hL
  have hp0Fn : PolyTimeFn (fun xwr => p.eval emptyOracle (pairWord (unpairWord xwr).1
      ((unpairWord xwr).2.take (q₂.eval (unpairWord (unpairWord xwr).1).1.length)))) := by
    have hrt := polyTimeFn_takeLen polyTimeFn_snd
      (polyTimeFn_comp (polyTimeFn_polyBound_unary q₂) (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst))
    obtain ⟨p0, hp0, ep0⟩ := polyTimeFn_comp ⟨p, hp, fun _ => rfl⟩ (polyTimeFn_pair polyTimeFn_fst hrt)
    exact ⟨p0, hp0, fun xwr => by simpa only [unary_length] using ep0 xwr⟩
  obtain ⟨p0, hp0, ep0⟩ := hp0Fn
  let s : PolyBound := q₁.add (PolyBound.const 3)
  obtain ⟨p', q', hp', _, hAmp'⟩ := majority_amplify_exp_core p0 hp0 q₂ s
  let lenB : PolyBound := ((PolyBound.linear 2).add q₁).add (PolyBound.const 2)
  let Q : PolyBound := q'.comp lenB
  obtain ⟨pAmp, hpAmp, epAmp⟩ := polyTimeFn_padCoins hp' q'
  have hAmp : ∀ (x w : Word) (b : Bool), w.length = q₁.eval x.length →
      3 * coinAgreeCount p (pairWord x w) (q₂.eval x.length) (!b) ≤ 2 ^ (q₂.eval x.length) →
      2 ^ (s.eval x.length) * coinAgreeCount pAmp (pairWord x w) (Q.eval x.length) (!b) ≤ 2 ^ (Q.eval x.length) := by
    intro x w b hwl hbad
    have hxw_ge : x.length ≤ (pairWord x w).length := by rw [pairWord_length]; omega
    have hq2_le : q₂.eval x.length ≤ q₂.eval (pairWord x w).length := q₂.eval_mono hxw_ge
    have hbad0 : 3 * coinAgreeCount p0 (pairWord x w) (q₂.eval (pairWord x w).length) (!b) ≤
        2 ^ (q₂.eval (pairWord x w).length) := by
      have hcnt := coinAgreeCount_pad hq2_le (pm := p0) (p := p) (x := pairWord x w) (y := pairWord x w)
        (b := !b) (fun r => by simp [ep0])
      have hpow : 2 ^ (q₂.eval (pairWord x w).length) = 2 ^ (q₂.eval x.length) *
          2 ^ (q₂.eval (pairWord x w).length - q₂.eval x.length) := by rw [← Nat.pow_add, Nat.add_sub_of_le hq2_le]
      rw [hcnt, hpow, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hbad
    have ha' := hAmp' (pairWord x w) b hbad0
    have hQle : q'.eval (pairWord x w).length ≤ Q.eval x.length :=
      Nat.le_trans (q'.eval_mono (pairWord_len_le_poly2 q₁ x w (by omega))) (PolyBound.eval_comp_le q' lenB x.length)
    have hcntA := coinAgreeCount_pad hQle (pm := pAmp) (p := p') (x := pairWord x w) (y := pairWord x w)
      (b := !b) (fun r => by simp [epAmp])
    have hpowQ : 2 ^ (Q.eval x.length) = 2 ^ (q'.eval (pairWord x w).length) *
        2 ^ (Q.eval x.length - q'.eval (pairWord x w).length) := by rw [← Nat.pow_add, Nat.add_sub_of_le hQle]
    have hs_le : 2 ^ (s.eval x.length) ≤ 2 ^ (s.eval (pairWord x w).length) :=
      Nat.pow_le_pow_right (by omega) (s.eval_mono hxw_ge)
    rw [hcntA, hpowQ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ hs_le) ha')
  let qTot : PolyBound := ((PolyBound.const 1).add q₁).add Q
  have hcomp : PolyTimeFn (fun xr =>
      let x := (unpairWord xr).1; let r := (unpairWord xr).2
      let w := r.tail.take (q₁.eval x.length)
      let R := (r.tail.drop (q₁.eval x.length)).take (Q.eval x.length)
      if wordToBool r then [wordToBool (pAmp.eval emptyOracle (pairWord (pairWord x w) R))]
      else [!(w == unary (q₁.eval x.length) && !wordToBool R)]) := by
    have hx := polyTimeFn_fst; have hrt := polyTimeFn_comp polyTimeFn_tailWord polyTimeFn_snd
    have hq1u := polyTimeFn_comp (polyTimeFn_polyBound_unary q₁) hx
    have hQu := polyTimeFn_comp (polyTimeFn_polyBound_unary Q) hx
    have hw := polyTimeFn_takeLen hrt hq1u; have hR := polyTimeFn_takeLen (polyTimeFn_dropLen hrt hq1u) hQu
    have htrueB := polyTimeFn_compHeadOf hpAmp (polyTimeFn_pair (polyTimeFn_pair hx hw) hR)
    have hnotR : PolyTimeFn (fun xr => [!wordToBool (((unpairWord xr).2.tail.drop
        (unary (q₁.eval (unpairWord xr).1.length)).length).take
        (unary (Q.eval (unpairWord xr).1.length)).length)]) := polyTimeFn_compNot hR
    have hfalseB := polyTimeFn_compNot (polyTimeFn_boolComb (· && ·) (polyTimeFn_eq hw hq1u) hnotR)
    obtain ⟨pm, hpm, epm⟩ := polyTimeFn_ite (polyTimeFn_compHead polyTimeFn_snd) htrueB hfalseB
    exact ⟨pm, hpm, fun xr => by simpa only [wordToBool_singleton, unary_length] using epm xr⟩
  obtain ⟨pm, hpm, epm⟩ := hcomp
  refine ⟨pm, qTot, hpm, fun x => ?_⟩
  set W := q₁.eval x.length; set M := Q.eval x.length; set Tot := qTot.eval x.length
  have hMpos : 0 < M := Q.eval_pos x.length
  have hTot_ge : 1 + W + M ≤ Tot := by
    have := PolyBound.le_const_eval 1 x.length; have := PolyBound.eval_add_le (PolyBound.const 1) q₁ x.length
    have := PolyBound.eval_add_le ((PolyBound.const 1).add q₁) Q x.length; dsimp only [Tot, qTot, W, M] at *; omega
  set D := Tot - (1 + W + M)
  let dec (r : Fin Tot → Bool) : (Bool × (Fin W → Bool) × (Fin M → Bool)) × (Fin D → Bool) :=
    ((r ⟨0, by omega⟩, fun i => r ⟨1 + i.1, by omega⟩, fun j => r ⟨1 + W + j.1, by omega⟩),
     fun k => r ⟨1 + W + M + k.1, by omega⟩)
  let inv (v : (Bool × (Fin W → Bool) × (Fin M → Bool)) × (Fin D → Bool)) : Fin Tot → Bool := fun idx =>
    if h0 : idx.1 = 0 then v.1.1 else if h1 : idx.1 < 1 + W then v.1.2.1 ⟨idx.1 - 1, by omega⟩
    else if h2 : idx.1 < 1 + W + M then v.1.2.2 ⟨idx.1 - (1 + W), by omega⟩
    else v.2 ⟨idx.1 - (1 + W + M), by dsimp only [D]; omega⟩
  let decEquiv : (Fin Tot → Bool) ≃ (Bool × (Fin W → Bool) × (Fin M → Bool)) × (Fin D → Bool) :=
    ⟨dec, inv, fun r => funext fun idx => by
        dsimp only [dec, inv]; split_ifs <;> exact congrArg r (Fin.ext (by dsimp; omega)),
      fun ⟨⟨_, _, _⟩, _⟩ => Prod.ext (Prod.ext (by simp [dec, inv]) (Prod.ext
        (funext fun i => by simp [dec, inv, show 1 + i.1 < 1 + W by omega])
        (funext fun j => by simp [dec, inv, show ¬(1 + W + j.1 < 1 + W) by omega,
          show 1 + W + j.1 < 1 + W + M by omega])))
        (funext fun k => by simp [dec, inv, show ¬(1 + W + M + k.1 < 1 + W) by omega,
          show ¬(1 + W + M + k.1 < 1 + W + M) by omega])⟩
  have hparts : ∀ r : Fin Tot → Bool, wordToBool (coinsWord r) = (dec r).1.1 ∧ (coinsWord r).tail.take W =
      coinsWord (dec r).1.2.1 ∧ ((coinsWord r).tail.drop W).take M = coinsWord (dec r).1.2.2 := fun r =>
    ⟨wordToBool_coinsWord (by omega) r,
     List.ext_getElem (by simp [coinsWord_length, List.length_tail, List.length_take]; omega)
       (fun i _ _ => by simp [coinsWord, dec, Nat.add_comm]),
     List.ext_getElem (by simp [coinsWord_length, List.length_drop, List.length_take]; omega)
       (fun i _ _ => by simp [coinsWord, dec]; congr 1; exact Fin.ext (by dsimp; omega))⟩
  let goodCore (u : Bool × (Fin W → Bool) × (Fin M → Bool)) : Bool :=
    if u.1 then wordToBool (pAmp.eval emptyOracle (pairWord (pairWord x (coinsWord u.2.1)) (coinsWord u.2.2)))
    else !(coinsWord u.2.1 == unary W && !wordToBool (coinsWord u.2.2))
  have hcnt_eq : coinAgreeCount pm x Tot true =
      (Finset.univ.filter fun u : Bool × (Fin W → Bool) × (Fin M → Bool) => goodCore u = true).card * 2 ^ D := by
    have heq : (Finset.univ.filter fun r : Fin Tot → Bool =>
        wordToBool (pm.eval emptyOracle (pairWord x (coinsWord r))) = true).card =
        ((Finset.univ.filter fun u : Bool × (Fin W → Bool) × (Fin M → Bool) => goodCore u = true) ×ˢ
          (Finset.univ : Finset (Fin D → Bool))).card := by
      refine Finset.card_bij (fun r _ => dec r) ?_ (fun _ _ _ _ h => decEquiv.injective h) ?_
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hr ⊢
        obtain ⟨h1, h2, h3⟩ := hparts r; rw [epm] at hr; dsimp only at hr; rw [unpairWord_pairWord, h1, h2, h3] at hr
        refine ⟨?_, trivial⟩; unfold goodCore; cases hb : (dec r).1.1 <;> simpa [hb] using hr
      · intro v hv; obtain ⟨r, rfl⟩ := decEquiv.surjective v; refine ⟨r, ?_, rfl⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        obtain ⟨h1, h2, h3⟩ := hparts r; rw [epm]; dsimp only; rw [unpairWord_pairWord, h1, h2, h3]
        have hv1 : goodCore (dec r).1 = true := hv.1; unfold goodCore at hv1
        cases hb : (dec r).1.1 <;> simpa [hb] using hv1
    unfold coinAgreeCount; rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set sumA : Nat := ∑ fw : Fin W → Bool, coinAgreeCount pAmp (pairWord x (coinsWord fw)) M true
  have hcore_split : (Finset.univ.filter fun u : Bool × (Fin W → Bool) × (Fin M → Bool) => goodCore u = true).card =
      sumA + (2 ^ W * 2 ^ M - 2 ^ (M - 1)) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have hBad_card : (Finset.univ.filter fun p : (Fin W → Bool) × (Fin M → Bool) =>
        (coinsWord p.1 == unary W && !wordToBool (coinsWord p.2)) = true).card = 2 ^ (M - 1) := by
      have hBad_eq : (Finset.univ.filter fun p : (Fin W → Bool) × (Fin M → Bool) =>
          (coinsWord p.1 == unary W && !wordToBool (coinsWord p.2)) = true) = (({fun _ => true} : Finset (Fin W → Bool))
          ×ˢ (Finset.univ.filter fun fR : Fin M → Bool => fR ⟨0, hMpos⟩ = false)) := by
        ext ⟨fw, fR⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', wordToBool_coinsWord hMpos fR]
        exact ⟨fun ⟨hfw, hfR⟩ => ⟨funext fun i => by simpa [coinsWord, unary, i.2] using congrArg (·[i.1]?) hfw, hfR⟩,
          fun ⟨hfw, hfR⟩ => ⟨List.ext_getElem? fun i => by simp [coinsWord, unary, List.getElem?_replicate, hfw], hfR⟩⟩
      rw [hBad_eq, Finset.card_product, Finset.card_singleton, Nat.one_mul, card_filter_first_false hMpos]
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ((Fin W → Bool) × (Fin M → Bool))))
      (fun p => (coinsWord p.1 == unary W && !wordToBool (coinsWord p.2)) = true)
    have huniv : (Finset.univ : Finset ((Fin W → Bool) × (Fin M → Bool))).card = 2 ^ W * 2 ^ M := by
      simp [Fintype.card_pi]
    have hST : (∑ u : (Fin W → Bool) × (Fin M → Bool), if goodCore (true, u) = true then 1 else 0) = sumA := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun fw _ => by rw [← Finset.card_filter]; rfl
    have hSF : (∑ u : (Fin W → Bool) × (Fin M → Bool), if goodCore (false, u) = true then 1 else 0) =
        2 ^ W * 2 ^ M - 2 ^ (M - 1) := by
      rw [← Finset.card_filter]
      have heq1 : (Finset.univ.filter fun p : (Fin W → Bool) × (Fin M → Bool) =>
          ¬((coinsWord p.1 == unary W && !wordToBool (coinsWord p.2)) = true)).card =
          (Finset.univ.filter fun u : (Fin W → Bool) × (Fin M → Bool) => goodCore (false, u) = true).card := by
        congr 1; ext ⟨fw, fR⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodCore]
        cases hb : (coinsWord fw == unary W && !wordToBool (coinsWord fR)) <;> simp
      have heq2 := hcomp; simp only [huniv, hBad_card] at heq2; omega
    rw [hST, hSF]
  have hpowTot : 2 ^ Tot = (2 * 2 ^ W * 2 ^ M) * 2 ^ D := by
    rw [show Tot = (1 + W + M) + D by omega, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hpowM : 2 ^ M = 2 * 2 ^ (M - 1) := two_pow_eq_two_mul_pred (by omega)
  rw [hcnt_eq, hcore_split, hpowTot, ← Nat.mul_assoc, Nat.mul_lt_mul_right (Nat.two_pow_pos D),
    Nat.mul_assoc 2 (2 ^ W) (2 ^ M)]
  have hs_ge : W + 3 ≤ s.eval x.length := by
    have := PolyBound.le_const_eval 3 x.length; have := PolyBound.eval_add_le q₁ (PolyBound.const 3) x.length
    dsimp only [s, W] at *; omega
  have h2s_ge : 8 * 2 ^ W ≤ 2 ^ (s.eval x.length) :=
    calc 8 * 2 ^ W = 2 ^ (W + 3) := by rw [Nat.pow_add]; ring
      _ ≤ 2 ^ (s.eval x.length) := Nat.pow_le_pow_right (by omega) hs_ge
  have hle_sub : 2 ^ (M - 1) ≤ 2 ^ W * 2 ^ M := by
    calc 2 ^ (M - 1) = 1 * 2 ^ (M - 1) := (Nat.one_mul _).symm
      _ ≤ 2 ^ W * (2 * 2 ^ (M - 1)) := Nat.mul_le_mul (Nat.two_pow_pos W) (by omega)
      _ = 2 ^ W * 2 ^ M := by rw [← hpowM]
  cases hLx : L x with
  | true =>
      simp only [true_iff]; obtain ⟨w₀, hw₀l, hw₀⟩ := (hspec x).1 hLx
      let fw₀ : Fin W → Bool := fun i => w₀[i.1]'(by omega)
      have hfw₀ : coinsWord fw₀ = w₀ :=
        List.ext_getElem (by rw [coinsWord_length, hw₀l]) (fun i _ _ => by simp [coinsWord, fw₀])
      have ha0 := hAmp x w₀ true hw₀l
        (by have := coinAgreeCount_add_not p (pairWord x w₀) (q₂.eval x.length) true; omega)
      have hsumA_ge : coinAgreeCount pAmp (pairWord x w₀) M true ≤ sumA := by
        rw [← hfw₀]; exact Finset.single_le_sum (f := fun fw => coinAgreeCount pAmp (pairWord x (coinsWord fw)) M true)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ fw₀)
      have hcompl := coinAgreeCount_add_not pAmp (pairWord x w₀) M true; simp only [Bool.not_true] at hcompl
      have h8 : 8 * coinAgreeCount pAmp (pairWord x w₀) M false ≤ 2 ^ M :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (by have := Nat.two_pow_pos W; omega) h2s_ge)) ha0
      have : 1 ≤ 2 ^ (M - 1) := Nat.two_pow_pos (M - 1); omega
  | false =>
      simp only [Bool.false_eq_true, false_iff, not_lt]
      have hsum_le : 8 * 2 ^ W * sumA ≤ 2 ^ W * 2 ^ M := by
        rw [Finset.mul_sum]
        calc _ ≤ ∑ _fw : Fin W → Bool, 2 ^ M := Finset.sum_le_sum fun fw _ =>
            Nat.le_trans (Nat.mul_le_mul_right _ h2s_ge)
              (hAmp x (coinsWord fw) false (coinsWord_length fw) ((hspec x).2 hLx (coinsWord fw) (coinsWord_length fw)))
          _ = 2 ^ W * 2 ^ M := by simp [Fintype.card_pi]
      have h8sum : 8 * sumA ≤ 2 ^ M :=
        Nat.le_of_mul_le_mul_left (by linarith : 2 ^ W * (8 * sumA) ≤ 2 ^ W * 2 ^ M) (Nat.two_pow_pos W)
      omega

/-- `InBPP ⊆ InPP` (immediate from `InBPP ⊆ InMA ⊆ InPP`). -/
theorem inBPP_subset_inPP {L : Lang} (hL : InBPP L) : InPP L := inMA_subset_inPP (inBPP_subset_inMA hL)

/-- `InP ⊆ InPP`. -/
theorem inP_subset_inPP {L : Lang} (hL : InP L) : InPP L :=
  inBPP_subset_inPP (inZPP_subset_inBPP (inP_subset_inZPP hL))

/-- `InParityP` is closed under polynomial-time many-one reductions (exact count preserved via
requiring all padding coin bits to be `true`). -/
theorem inParityP_red_closed {L₁ L₂ : Lang} (hred : PolyManyOneRed L₁ L₂) (h₂ : InParityP L₂) : InParityP L₁ := by
  obtain ⟨f, hf, hfeq⟩ := hred; obtain ⟨Bf, hBf⟩ := polyTimeFn_length_bound hf
  obtain ⟨p, q, hp, hspec⟩ := h₂; let q' : PolyBound := q.comp Bf
  have hfx := polyTimeFn_comp hf polyTimeFn_fst
  have hmu := polyTimeFn_comp (polyTimeFn_polyBound_unary q) hfx
  have hMu := polyTimeFn_comp (polyTimeFn_polyBound_unary q') polyTimeFn_fst
  obtain ⟨pm, hpm, epm⟩ := polyTimeFn_boolComb (· && ·)
    (polyTimeFn_compHeadOf hp (polyTimeFn_pair hfx (polyTimeFn_takeLen polyTimeFn_snd hmu)))
    (polyTimeFn_eq (polyTimeFn_dropLen polyTimeFn_snd hmu) (polyTimeFn_dropLen hMu hmu))
  refine ⟨pm, q', hpm, fun x => ?_⟩; rw [hfeq x, hspec (f x)]
  have hle : q.eval (f x).length ≤ q'.eval x.length :=
    Nat.le_trans (q.eval_mono (hBf x)) (PolyBound.eval_comp_le q Bf x.length)
  have hcnt : coinAgreeCount pm x (q'.eval x.length) true = coinAgreeCount p (f x) (q.eval (f x).length) true := by
    rw [← card_pad_true_tail p (f x) hle]; unfold coinAgreeCount; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [epm, unpairWord_pairWord, wordToBool_singleton, Bool.and_eq_true, beq_iff_eq,
      unary, List.length_replicate, List.drop_replicate]
  rw [hcnt]

/-- `InParityP` is closed under complement (`1 + c mod 2`). -/
theorem inParityP_comp {L : Lang} (hL : InParityP L) : InParityP (fun x => !L x) := by
  obtain ⟨p, q, hp, hspec⟩ := hL; let q' : PolyBound := q.add (PolyBound.const 1)
  have hx := polyTimeFn_fst; have hrt := polyTimeFn_comp polyTimeFn_tailWord polyTimeFn_snd
  have hmu := polyTimeFn_comp (polyTimeFn_polyBound_unary q) hx
  have hM1 := polyTimeFn_comp polyTimeFn_tailWord (polyTimeFn_comp (polyTimeFn_polyBound_unary q') hx)
  obtain ⟨pm, hpm, epm⟩ := polyTimeFn_ite (polyTimeFn_compHead polyTimeFn_snd)
    (polyTimeFn_boolComb (· && ·)
      (polyTimeFn_compHeadOf hp (polyTimeFn_pair hx (polyTimeFn_takeLen hrt hmu)))
      (polyTimeFn_eq (polyTimeFn_dropLen hrt hmu) (polyTimeFn_dropLen hM1 hmu)))
    (polyTimeFn_eq hrt hM1)
  refine ⟨pm, q', hpm, fun x => ?_⟩
  have hMge : q.eval x.length + 1 ≤ q'.eval x.length := by
    have := PolyBound.le_const_eval 1 x.length; have := PolyBound.eval_add_le q (PolyBound.const 1) x.length
    dsimp only [q']; omega
  have hcnt : coinAgreeCount pm x (q'.eval x.length) true = 1 + coinAgreeCount p x (q.eval x.length) true := by
    rw [← card_shifted_pad_true_tail p x hMge]; unfold coinAgreeCount; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [epm, unpairWord_pairWord, unary, List.length_replicate, List.tail_replicate, List.drop_replicate]
    cases wordToBool (coinsWord r) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, wordToBool_singleton, Bool.and_eq_true, beq_iff_eq]
  rw [hcnt]; cases hLx : L x with
  | true =>
      have h1 := (hspec x).mp hLx; dsimp only; rw [hLx]; simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      intro hmod; rw [Nat.add_mod, h1] at hmod; cases hmod
  | false =>
      have hne : coinAgreeCount p x (q.eval x.length) true % 2 ≠ 1 := fun h => by
        have := (hspec x).mpr h; rw [hLx] at this; cases this
      dsimp only; rw [hLx]; simp [Nat.add_mod, show coinAgreeCount p x (q.eval x.length) true % 2 = 0 by omega]

/-- **Algebraic `P^{⊕P} = ⊕P` Polynomial-Arity OR (`inParityP_poly_or`):**
if `L ∈ InParityP` and `B : PolyBound`, then `fun x => decide (∃ k < B.eval |x|, L (pairWord x (unary k)))`
lies in `InParityP` via `1 ⊕ ∏_{k < B(|x|)} (1 ⊕ c_k)`. -/
theorem inParityP_poly_or {L : Lang} (hL : InParityP L) (B : PolyBound) :
    InParityP (fun x => decide (∃ k < B.eval x.length, L (pairWord x (unary k)) = true)) := by
  have hprod : InParityP (fun x => decide (∀ k < B.eval x.length, L (pairWord x (unary k)) = false)) := by
    obtain ⟨p, q, hp, hspec⟩ := hL
    let lenB : PolyBound := ((PolyBound.linear 2).add B).add (PolyBound.const 2)
    let qMax : PolyBound := (q.comp lenB).add (PolyBound.const 1)
    let Q : PolyBound := B.mul qMax
    let cap : PolyBound := ((PolyBound.const 4).mul (PolyBound.linear 1)).add (PolyBound.const 16)
    let step : Word → Word := fun z =>
      let x := (unpairWord (unpairWord z).1).1; let st := (unpairWord z).2
      let fi := (unpairWord st).1; let rem := (unpairWord st).2
      let ok := wordToBool (unpairWord fi).1; let idx := (unpairWord fi).2
      let S := qMax.eval x.length; let blk := rem.take S
      let xk := pairWord x idx; let mk := q.eval xk.length
      let blkOk : Bool :=
        if wordToBool blk then
          wordToBool (p.eval emptyOracle (pairWord xk (blk.tail.take mk))) && (blk.tail.drop mk == unary (S - 1 - mk))
        else (blk.tail == unary (S - 1))
      pairWord (pairWord [ok && blkOk] (true :: idx)) (rem.drop S)
    have hstep : PolyTimeFn step := by
      have hx := polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst
      have hfi := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
      have hrem := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
      have hok := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst hfi)
      have hidx := polyTimeFn_comp polyTimeFn_snd hfi; have hSU := polyTimeFn_comp (polyTimeFn_polyBound_unary qMax) hx
      have hSM1 := polyTimeFn_comp polyTimeFn_tailWord hSU; have hblk := polyTimeFn_takeLen hrem hSU
      have hblkt := polyTimeFn_comp polyTimeFn_tailWord hblk; have hxk := polyTimeFn_pair hx hidx
      have hmk := polyTimeFn_comp (polyTimeFn_polyBound_unary q) hxk
      have hblkHd : PolyTimeFn (fun z => [wordToBool ((unpairWord (unpairWord z).2).2.take
          (unary (qMax.eval (unpairWord (unpairWord z).1).1.length)).length)]) :=
        polyTimeFn_comp polyTimeFn_headBit hblk
      have hblkOk := polyTimeFn_ite_bit hblkHd (polyTimeFn_boolComb (· && ·)
        (polyTimeFn_compHeadOf hp (polyTimeFn_pair hxk (polyTimeFn_takeLen hblkt hmk)))
        (polyTimeFn_eq (polyTimeFn_dropLen hblkt hmk) (polyTimeFn_dropLen hSM1 hmk))) (polyTimeFn_eq hblkt hSM1)
      obtain ⟨ps, hps, eps⟩ := polyTimeFn_pair (polyTimeFn_pair (polyTimeFn_boolComb (· && ·) hok hblkOk)
        (polyTimeFn_comp (polyTimeFn_consBit true) hidx)) (polyTimeFn_dropLen hrem hSU)
      exact ⟨ps, hps, fun z => by simpa only [step, wordToBool_singleton, unary, List.length_replicate,
        List.tail_replicate, List.drop_replicate] using eps z⟩
    have hloop : PolyTimeFn (fun xr =>
        let outSt := iterSteps (cap.eval xr.length) (fun s => step (pairWord xr s))
          (B.eval (unpairWord xr).1.length)
          ((pairWord (pairWord [true] []) (unpairWord xr).2).take (cap.eval xr.length))
        [wordToBool (unpairWord (unpairWord outSt).1).1]) := by
      have hout := polyTimeFn_iter cap (polyTimeFn_comp (polyTimeFn_polyBound_unary B) polyTimeFn_fst)
        (polyTimeFn_pair (polyTimeFn_const (pairWord [true] [])) polyTimeFn_snd) hstep
      obtain ⟨pm, hpm, epm⟩ := polyTimeFn_comp polyTimeFn_headBit
        (polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_fst hout))
      exact ⟨pm, hpm, fun xr => by simpa only [unary_length] using epm xr⟩
    obtain ⟨pm, hpm, epm⟩ := hloop; refine ⟨pm, Q, hpm, fun x => ?_⟩
    set K := B.eval x.length; set S := qMax.eval x.length
    have hQeq : Q.eval x.length = K * S := (PolyBound.eval_mul B qMax x.length).symm
    have hSpos : 0 < S := qMax.eval_pos x.length
    have hmk_le : ∀ k < K, q.eval (pairWord x (unary k)).length + 1 ≤ S := fun k hk => by
      have hq1 := Nat.le_trans (q.eval_mono (pairWord_len_le_poly2 B x (unary k) (by simp [unary_length]; omega)))
        (PolyBound.eval_comp_le q lenB x.length)
      have := PolyBound.le_const_eval 1 x.length
      have := PolyBound.eval_add_le (q.comp lenB) (PolyBound.const 1) x.length; dsimp only [S, qMax] at *; omega
    let blkAccept (k : Fin K) (u : Fin S → Bool) : Bool :=
      let mk := q.eval (pairWord x (unary k.1)).length
      if wordToBool (coinsWord u) then wordToBool (p.eval emptyOracle (pairWord (pairWord x (unary k.1))
        ((coinsWord u).tail.take mk))) && ((coinsWord u).tail.drop mk == unary (S - 1 - mk))
      else ((coinsWord u).tail == unary (S - 1))
    have hblk_card : ∀ k : Fin K, (Finset.univ.filter fun u : Fin S → Bool => blkAccept k u = true).card =
        1 + coinAgreeCount p (pairWord x (unary k.1)) (q.eval (pairWord x (unary k.1)).length) true := fun k => by
      rw [← card_shifted_pad_true_tail p (pairWord x (unary k.1)) (hmk_le k.1 k.2)]; congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blkAccept]; cases wordToBool (coinsWord u) <;> simp
    let eR : (Fin (Q.eval x.length) → Bool) ≃ (Fin K → Fin S → Bool) :=
      (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hQeq)).trans (splitBlockEquiv K S hSpos)
    have heR_coins : ∀ R, coinsWord R = (List.ofFn fun k : Fin K => coinsWord (eR R k)).flatten := fun R => by
      let R' : Fin (K * S) → Bool := Equiv.piCongrLeft' (fun _ => Bool) (finCongr hQeq) R
      rw [show coinsWord R = coinsWord R' from List.ext_getElem (by simp [coinsWord_length, hQeq])
        (fun i _ _ => by simp [coinsWord, R', finCongr]), ← coinsWord_eq_flatten_blocks hSpos R']; rfl
    have hpm_ev : ∀ R : Fin (Q.eval x.length) → Bool,
        wordToBool (pm.eval emptyOracle (pairWord x (coinsWord R))) = true ↔
        ∀ k : Fin K, blkAccept k (eR R k) = true := fun R => by
      set r := coinsWord R; set xr := pairWord x r; have hr_len : r.length = K * S := by rw [coinsWord_length, hQeq]
      have hcap_ok : ∀ (ok : Bool) (idx : Nat) (rem : Word), idx + rem.length ≤ K * S →
          (pairWord (pairWord [ok] (unary idx)) rem).length ≤ cap.eval xr.length := fun ok idx rem hle => by
        have hxr : K * S ≤ xr.length := by rw [← hr_len]; simpa [xr] using unpairWord_snd_length_le xr
        rw [pairWord_length, pairWord_length, List.length_singleton, unary_length]
        have := capMul16_ge 4 xr.length; dsimp only [cap] at *; omega
      have hinv : ∀ (d j : Nat) (hj : j ≤ K) (hd : K - j = d) (ok : Bool),
          let rem := (List.ofFn fun i : Fin (K - j) => coinsWord (eR R ⟨j + i.1, by omega⟩)).flatten
          wordToBool (unpairWord (unpairWord (iterSteps (cap.eval xr.length) (fun s => step (pairWord xr s))
            (K - j) (pairWord (pairWord [ok] (unary j)) rem))).1).1 = true ↔
          (ok = true ∧ ∀ k : Fin K, j ≤ k.1 → blkAccept k (eR R k) = true) := fun d => by
        induction d with
        | zero => intro j _ hd ok; simp only [hd, iterSteps, unpairWord_pairWord, wordToBool_singleton]
                  exact ⟨fun h => ⟨h, fun k hk => by omega⟩, fun h => h.1⟩
        | succ d ih =>
            intro j hj hd ok; have hjlt : j < K := by omega
            set rem' := (List.ofFn fun i : Fin (K - (j + 1)) => coinsWord (eR R ⟨(j + 1) + i.1, by omega⟩)).flatten
            have hrem'_len : rem'.length = (K - (j + 1)) * S := by
              rw [List.length_flatten, show List.map List.length (List.ofFn fun i : Fin (K - (j + 1)) =>
                  coinsWord (eR R ⟨(j + 1) + i.1, by omega⟩)) = List.replicate (K - (j + 1)) S from
                List.ext_getElem (by simp) (fun _ _ _ => by simp [coinsWord_length]), List.sum_replicate, smul_eq_mul]
            have hst : step (pairWord xr (pairWord (pairWord [ok] (unary j)) (coinsWord (eR R ⟨j, hjlt⟩) ++ rem'))) =
                pairWord (pairWord [ok && blkAccept ⟨j, hjlt⟩ (eR R ⟨j, hjlt⟩)] (unary (j + 1))) rem' := by
              simp only [step, xr, unpairWord_pairWord, wordToBool_singleton,
                List.take_left' (coinsWord_length _), List.drop_left' (coinsWord_length _)]
              simp only [unary, List.replicate_succ, blkAccept, S]
            have hle_next : (j + 1) + rem'.length ≤ K * S := by
              rw [hrem'_len]; have : (j + 1) + (K - (j + 1)) * S ≤ (j + 1) * S + (K - (j + 1)) * S := by nlinarith
              rwa [← Nat.add_mul, Nat.add_sub_of_le (by omega)] at this
            have htk := List.take_of_length_le
              (hcap_ok (ok && blkAccept ⟨j, hjlt⟩ (eR R ⟨j, hjlt⟩)) (j + 1) rem' hle_next)
            rw [ofFn_coins_suffix_cons (eR R) hjlt, hd, show (List.ofFn fun i : Fin (K - (j + 1)) =>
              coinsWord (eR R ⟨(j + 1) + i.1, by omega⟩)).flatten = rem' from rfl]; simp only [iterSteps, hst, htk]
            have hih := ih (j + 1) (by omega) (by omega) (ok && blkAccept ⟨j, hjlt⟩ (eR R ⟨j, hjlt⟩))
            dsimp only at hih; rw [show d = K - (j + 1) by omega, hih, Bool.and_eq_true]
            exact ⟨fun ⟨⟨hok, hbj⟩, hrest⟩ => ⟨hok, fun k hk =>
                if hkj : k.1 = j then (show k = ⟨j, hjlt⟩ from Fin.ext hkj) ▸ hbj else hrest k (by omega)⟩,
              fun ⟨hok, hall⟩ => ⟨⟨hok, hall ⟨j, hjlt⟩ (Nat.le_refl _)⟩, fun k hk => hall k (by omega)⟩⟩
      have hinit_tk := List.take_of_length_le (hcap_ok true 0 r (by rw [hr_len]; omega))
      have hrem0 : (List.ofFn fun i : Fin (K - 0) => coinsWord (eR R ⟨0 + i.1, by omega⟩)).flatten = r := by
        rw [show r = coinsWord R from rfl, heR_coins R]; congr 1; apply List.ext_getElem <;> simp
      have hfin := hinv K 0 (Nat.zero_le K) (Nat.sub_zero K) true
      simp only [true_and, Nat.zero_le, forall_const] at hfin; rw [hrem0, Nat.sub_zero] at hfin; rw [epm xr]
      dsimp only; simp only [xr, unpairWord_pairWord, wordToBool_singleton]
      rw [show pairWord (pairWord [true] []) r = pairWord (pairWord [true] (unary 0)) r from rfl, hinit_tk]; exact hfin
    have hprod_cnt : coinAgreeCount pm x (Q.eval x.length) true = ∏ k : Fin K,
        (1 + coinAgreeCount p (pairWord x (unary k.1)) (q.eval (pairWord x (unary k.1)).length) true) := by
      unfold coinAgreeCount
      have hbij : (Finset.univ.filter fun R : Fin (Q.eval x.length) → Bool =>
          wordToBool (pm.eval emptyOracle (pairWord x (coinsWord R))) = true).card =
          Fintype.card (∀ k : Fin K, {u : Fin S → Bool // blkAccept k u = true}) := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr
          ⟨fun ⟨R, hR⟩ k => ⟨eR R k, (hpm_ev R).mp (by simpa using hR) k⟩,
           fun v => ⟨eR.symm fun k => (v k).1, by simp [hpm_ev, fun k => (v k).2]⟩,
           fun ⟨R, _⟩ => Subtype.ext (eR.symm_apply_apply R),
           fun v => funext fun k => Subtype.ext (congrFun (eR.apply_symm_apply _) k)⟩
      rw [hbij, Fintype.card_pi]; exact Finset.prod_congr rfl fun k _ => (Fintype.card_subtype _).trans (hblk_card k)
    rw [hprod_cnt]
    have hprod_odd : ∀ (s : Finset (Fin K)) (f : Fin K → Nat), (∏ k ∈ s, f k) % 2 = 1 ↔ ∀ k ∈ s, f k % 2 = 1 := by
      intro s f; induction s using Finset.induction with | empty => simp | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one (f a) with h0 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one (∏ k ∈ s, f k) with g0 | g1 <;> simp_all [Finset.mem_insert]
    rw [hprod_odd Finset.univ, decide_eq_true_eq]; constructor
    · intro h k _; have hk := h k.1 k.2; have hne :
        coinAgreeCount p (pairWord x (unary k.1)) (q.eval (pairWord x (unary k.1)).length) true % 2 ≠ 1 :=
          fun h1 => by have := (hspec _).mpr h1; rw [hk] at this; cases this
      omega
    · intro h k hk; have h1 := h ⟨k, hk⟩ (Finset.mem_univ _); dsimp only at h1
      cases hL' : L (pairWord x (unary k)) with | false => rfl | true => have := (hspec _).mp hL'; omega
  have hcomp := inParityP_comp hprod
  have heq : (fun x : Word => !decide (∀ k < B.eval x.length, L (pairWord x (unary k)) = false)) =
      (fun x : Word => decide (∃ k < B.eval x.length, L (pairWord x (unary k)) = true)) := by
    funext x; apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_forall]
    exact ⟨fun ⟨k, hk, hne⟩ => ⟨k, hk, by cases h : L (pairWord x (unary k)) <;> simp_all⟩,
      fun ⟨k, hk, htr⟩ => ⟨k, hk, by simp [htr]⟩⟩
  rwa [heq] at hcomp

/-! ## Section 3: CJSW '24 Theorem 5.7 (`PP` Constructive Separations) -/

/-- Little-endian binary strict comparison accumulator. -/
def ltWordAux : Bool → Word → Word → Bool
  | lt, [], _ => lt
  | lt, _, [] => lt
  | lt, a :: u, b :: v => ltWordAux (if a == b then lt else (!a && b)) u v

/-- Little-endian binary strict inequality `natOfWord u < natOfWord v` on equal-length words. -/
def ltWord (u v : Word) : Bool := ltWordAux false u v

private theorem ltWordAux_iff : ∀ (u v : Word) (lt : Bool), u.length = v.length →
    (ltWordAux lt u v = true ↔ natOfWord u < natOfWord v ∨ (natOfWord u = natOfWord v ∧ lt = true))
  | [], [], lt, _ => by simp [ltWordAux, natOfWord]
  | a :: u, b :: v, lt, hlen => by
      have ih := ltWordAux_iff u v (if a == b then lt else (!a && b)) (by simp at hlen; exact hlen)
      simp only [ltWordAux, ih, natOfWord]
      cases a <;> cases b <;> cases lt <;> simp <;> omega

/-- For equal-length words `u, v`, `ltWord u v = true ↔ natOfWord u < natOfWord v`. -/
theorem ltWord_iff {u v : Word} (h : u.length = v.length) :
    ltWord u v = true ↔ natOfWord u < natOfWord v := by
  simpa [ltWord] using ltWordAux_iff u v false h

private theorem polyTimeFn_ltWord :
    PolyTimeFn (fun z => [ltWord (unpairWord z).1 (unpairWord z).2]) := by
  let cap : PolyBound := ((PolyBound.const 6).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  let step : Word → Word := fun w =>
    let st := (unpairWord w).2; let lt := wordToBool (unpairWord st).1
    let remU := (unpairWord (unpairWord st).2).1; let remV := (unpairWord (unpairWord st).2).2
    if remU == [] then pairWord [lt] (pairWord [] [])
    else if remV == [] then pairWord [lt] (pairWord [] [])
    else pairWord [if wordToBool remU == wordToBool remV then lt else (!wordToBool remU && wordToBool remV)]
      (pairWord remU.tail remV.tail)
  have hstep : PolyTimeFn step := by
    have hlt := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd)
    have hremU := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd)
    have hremV := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd)
    have ha := polyTimeFn_comp polyTimeFn_headBit hremU; have hb := polyTimeFn_comp polyTimeFn_headBit hremV
    have hlt' := polyTimeFn_ite_bit (polyTimeFn_boolComb (· == ·) ha hb) hlt
      (polyTimeFn_boolComb (· && ·) (polyTimeFn_compNot hremU) hb)
    have hdone := polyTimeFn_pair hlt (polyTimeFn_const (pairWord [] []))
    exact polyTimeFn_ite (polyTimeFn_eq hremU (polyTimeFn_const [])) hdone
      (polyTimeFn_ite (polyTimeFn_eq hremV (polyTimeFn_const [])) hdone (polyTimeFn_pair hlt'
        (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_tailWord hremU) (polyTimeFn_comp polyTimeFn_tailWord hremV))))
  obtain ⟨p, hp, ep⟩ := polyTimeFn_comp polyTimeFn_fst <| polyTimeFn_iter cap polyTimeFn_fst
    (polyTimeFn_pair (polyTimeFn_const [false]) (polyTimeFn_pair polyTimeFn_fst polyTimeFn_snd)) hstep
  refine ⟨p, hp, fun z => ?_⟩; rw [ep z]
  have hcap_ok : ∀ (lt : Bool) (u v : Word), u.length + v.length ≤ 2 * z.length →
      (pairWord [lt] (pairWord u v)).length ≤ cap.eval z.length := fun lt u v hle => by
    simp only [pairWord_length, List.length_singleton]; have := capMul16_ge 6 z.length; dsimp only [cap] at *; omega
  have hspec : ∀ (k : Nat) (lt : Bool) (u v : Word), u.length ≤ k → u.length + v.length ≤ 2 * z.length →
      (unpairWord (iterSteps (cap.eval z.length) (fun s => step (pairWord z s)) k
        (pairWord [lt] (pairWord u v)))).1 = [ltWordAux lt u v] := fun k => by
    induction k with
    | zero => intro lt u _ hk _; cases List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk); simp [iterSteps, ltWordAux]
    | succ k ih =>
        intro lt u v hk hsum; cases u with
        | nil =>
            simp only [iterSteps, show step (pairWord z (pairWord [lt] (pairWord [] v))) =
              pairWord [lt] (pairWord [] []) by simp [step], List.take_of_length_le (hcap_ok lt [] [] (by simp))]
            simpa [ltWordAux] using ih lt [] [] (by simp) (by simp)
        | cons a ut => cases v with
          | nil =>
              simp only [iterSteps, show step (pairWord z (pairWord [lt] (pairWord (a :: ut) []))) =
                pairWord [lt] (pairWord [] []) by simp [step], List.take_of_length_le (hcap_ok lt [] [] (by simp))]
              simpa [ltWordAux] using ih lt [] [] (by simp) (by simp)
          | cons b vt =>
              let lt' := if a == b then lt else (!a && b)
              have hst : step (pairWord z (pairWord [lt] (pairWord (a :: ut) (b :: vt)))) =
                  pairWord [lt'] (pairWord ut vt) := by
                simp only [step, unpairWord_pairWord, wordToBool_singleton, List.tail_cons, lt']
                cases a <;> cases b <;> rfl
              simp only [iterSteps, hst, List.take_of_length_le (hcap_ok lt' ut vt (by simp at hsum ⊢; omega))]
              simpa [ltWordAux, lt'] using ih lt' ut vt (by simp at hk; omega) (by simp at hsum ⊢; omega)
  have hsum0 : (unpairWord z).1.length + (unpairWord z).2.length ≤ 2 * z.length := by
    have := unpairWord_fst_length_le z; have := unpairWord_snd_length_le z; omega
  simpa [List.take_of_length_le (hcap_ok false _ _ hsum0), ltWord] using
    hspec (unpairWord z).1.length false (unpairWord z).1 (unpairWord z).2 (Nat.le_refl _) hsum0

/-- Little-endian binary ripple-carry addition with initial carry bit `c`. -/
def addWordAux : Bool → Word → Word → Word
  | _, [], _ => [] | _, _, [] => []
  | c, a :: u, b :: v => (a != (b != c)) :: addWordAux ((a && b) || (c && (a != b))) u v

/-- Little-endian binary addition `addWord u v` on equal-length words (truncated to `min |u| |v|`). -/
def addWord (u v : Word) : Word := addWordAux false u v

private theorem addWordAux_length : ∀ (c : Bool) (u v : Word), (addWordAux c u v).length = min u.length v.length
  | _, [], _ => by simp [addWordAux] | _, _ :: _, [] => by simp [addWordAux]
  | c, a :: u, b :: v => by simp [addWordAux, addWordAux_length _ u v]

private theorem addWordAux_val : ∀ (u v : Word) (c : Bool), u.length = v.length →
    ∃ carry : Nat, natOfWord (addWordAux c u v) + 2 ^ u.length * carry =
      natOfWord u + natOfWord v + (if c then 1 else 0)
  | [], [], c, _ => ⟨if c then 1 else 0, by simp [addWordAux, natOfWord]⟩
  | a :: u, b :: v, c, hlen => by
      obtain ⟨k, ih⟩ := addWordAux_val u v ((a && b) || (c && (a != b))) (by simp at hlen; exact hlen)
      refine ⟨k, ?_⟩; simp only [addWordAux, natOfWord, List.length_cons, Nat.pow_succ]
      have hmul : 2 ^ u.length * 2 * k = 2 * (2 ^ u.length * k) := by ring
      have hbit : 2 * (if (a && b) || (c && (a != b)) then 1 else 0) + (if a != (b != c) then 1 else 0) =
          (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
        cases a <;> cases b <;> cases c <;> decide
      omega

/-- When `natOfWord u + natOfWord v < 2 ^ u.length` and `u.length = v.length`,
`addWord u v` computes exact addition. -/
theorem natOfWord_addWord {u v : Word} (hlen : u.length = v.length)
    (hlt : natOfWord u + natOfWord v < 2 ^ u.length) :
    natOfWord (addWord u v) = natOfWord u + natOfWord v := by
  obtain ⟨k, hk⟩ := addWordAux_val u v false hlen; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact hk
  · have := Nat.le_mul_of_pos_right (2 ^ u.length) hkpos; omega

private theorem polyTimeFn_addWord : PolyTimeFn (fun z => addWord (unpairWord z).1 (unpairWord z).2) := by
  let cap : PolyBound := ((PolyBound.const 6).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  let enc (c : Bool) (u v out : Word) : Word := pairWord [c] (pairWord u (pairWord v out))
  let step : Word → Word := fun w =>
    let st := (unpairWord w).2; let c := wordToBool (unpairWord st).1; let st2 := (unpairWord st).2
    let u := (unpairWord st2).1; let v := (unpairWord (unpairWord st2).2).1
    let out := (unpairWord (unpairWord st2).2).2
    if u == [] then enc c [] [] out else if v == [] then enc c [] [] out
    else let a := wordToBool u; let b := wordToBool v
      enc ((a && b) || (c && (a != b))) u.tail v.tail (out ++ [a != (b != c)])
  have hstep : PolyTimeFn step := by
    have hc := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd)
    have hst2 := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd; have hu := polyTimeFn_comp polyTimeFn_fst hst2
    have hv := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hst2)
    have hout := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hst2)
    have ha := polyTimeFn_comp polyTimeFn_headBit hu; have hb := polyTimeFn_comp polyTimeFn_headBit hv
    have hc' := polyTimeFn_boolComb (· || ·) (polyTimeFn_boolComb (· && ·) ha hb)
      (polyTimeFn_boolComb (· && ·) hc (polyTimeFn_boolComb (· != ·) ha hb))
    have hbit := polyTimeFn_boolComb (· != ·) ha (polyTimeFn_boolComb (· != ·) hb hc)
    have hdone := polyTimeFn_pair hc
      (polyTimeFn_pair (polyTimeFn_const []) (polyTimeFn_pair (polyTimeFn_const []) hout))
    have hbr := polyTimeFn_pair hc' (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_tailWord hu)
      (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_tailWord hv) (polyTimeFn_append hout hbit)))
    exact polyTimeFn_ite (polyTimeFn_eq hu (polyTimeFn_const [])) hdone
      (polyTimeFn_ite (polyTimeFn_eq hv (polyTimeFn_const [])) hdone hbr)
  obtain ⟨p, hp, ep⟩ := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd
    (polyTimeFn_iter cap polyTimeFn_fst (polyTimeFn_pair (polyTimeFn_const [false])
      (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_pair polyTimeFn_snd (polyTimeFn_const [])))) hstep)))
  refine ⟨p, hp, fun z => ?_⟩; rw [ep z]
  have hcap_ok : ∀ (c : Bool) (u v out : Word), u.length + v.length + out.length ≤ 2 * z.length →
      (enc c u v out).length ≤ cap.eval z.length := fun c u v out hle => by
    simp only [enc, pairWord_length, List.length_singleton]
    have := capMul16_ge 6 z.length; dsimp only [cap] at *; omega
  have hspec : ∀ (k : Nat) (c : Bool) (u v out : Word), u.length ≤ k → u.length + v.length + out.length ≤ 2 * z.length →
      (unpairWord (unpairWord (unpairWord (iterSteps (cap.eval z.length) (fun s => step (pairWord z s)) k
        (enc c u v out))).2).2).2 = out ++ addWordAux c u v := fun k => by
    induction k with
    | zero =>
        intro c u _ out hk _; cases List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
        simp [iterSteps, enc, addWordAux]
    | succ k ih =>
        intro c u v out hk hsum; cases u with
        | nil =>
            simp only [iterSteps, show step (pairWord z (enc c [] v out)) = enc c [] [] out by simp [step, enc],
              List.take_of_length_le (hcap_ok c [] [] out (by simp at hsum ⊢; omega))]
            simpa [addWordAux] using ih c [] [] out (by simp) (by simp at hsum ⊢; omega)
        | cons a ut => cases v with
          | nil =>
              simp only [iterSteps,
                show step (pairWord z (enc c (a :: ut) [] out)) = enc c [] [] out by simp [step, enc],
                List.take_of_length_le (hcap_ok c [] [] out (by simp at hsum ⊢; omega))]
              simpa [addWordAux] using ih c [] [] out (by simp) (by simp at hsum ⊢; omega)
          | cons b vt =>
              let c' := (a && b) || (c && (a != b)); let sbit := a != (b != c)
              have hst : step (pairWord z (enc c (a :: ut) (b :: vt) out)) = enc c' ut vt (out ++ [sbit]) := by
                simp only [step, enc, unpairWord_pairWord, wordToBool_singleton, List.tail_cons, c', sbit]
                cases a <;> cases b <;> cases c <;> rfl
              simp only [iterSteps, hst,
                List.take_of_length_le (hcap_ok c' ut vt (out ++ [sbit]) (by simp at hsum ⊢; omega))]
              rw [ih c' ut vt (out ++ [sbit]) (by simp at hk; omega) (by simp at hsum ⊢; omega)]
              simp [addWordAux, c', sbit, List.append_assoc]
  have hsum0 : (unpairWord z).1.length + (unpairWord z).2.length + 0 ≤ 2 * z.length := by
    have := unpairWord_fst_length_le z; have := unpairWord_snd_length_le z; omega
  simpa [enc, List.take_of_length_le (hcap_ok false _ _ [] hsum0), addWord] using
    hspec (unpairWord z).1.length false (unpairWord z).1 (unpairWord z).2 [] (Nat.le_refl _) hsum0

private theorem natOfWord_wordOfNat : ∀ (m k : Nat), k < 2 ^ m → natOfWord (wordOfNat m k) = k
  | 0, k, hk => by simp at hk; subst hk; rfl
  | m + 1, k, hk => by
      have ih := natOfWord_wordOfNat m (k / 2) (by rw [Nat.pow_succ] at hk; omega)
      simp only [wordOfNat, natOfWord, ih]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h] <;> omega

private theorem natOfWord_append_false : ∀ w : Word, natOfWord (w ++ [false]) = natOfWord w
  | [] => rfl | b :: tl => by simp [natOfWord, natOfWord_append_false tl]

private theorem natOfWord_replicate_false : ∀ m : Nat, natOfWord (List.replicate m false) = 0
  | 0 => rfl | m + 1 => by simp [List.replicate_succ, natOfWord, natOfWord_replicate_false m]

private theorem natOfWord_replicate_false_cons_true :
    ∀ m : Nat, natOfWord (List.replicate m false ++ [true]) = 2 ^ m
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, natOfWord, natOfWord_replicate_false_cons_true m, Nat.pow_succ]; ring

private theorem natOfWord_replicate_false_append (m : Nat) (w : Word) :
    natOfWord (List.replicate m false ++ w) = 2 ^ m * natOfWord w := by
  induction m with | zero => simp | succ m ih => simp [List.replicate_succ, natOfWord, ih, Nat.pow_succ]; ring

/-- Pure-`Nat` three-query inconsistency lemma for `PP` counting binary search (CJSW '24 §5.3):
whenever `realC = realA + realB` and predicted counts satisfy `c ≠ a + b`, either `c < a + b` refutes
`realC ≤ c ∧ a ≤ realA ∧ b ≤ realB`, or `a + b < c` refutes `c ≤ realC ∧ realA ≤ a ∧ realB ≤ b`. -/
theorem pp_three_query_contradiction {c a b realC realA realB : Nat}
    (heq : realC = realA + realB) (hne : c ≠ a + b) :
    (c < a + b ∧ ¬ (realC ≤ c ∧ a ≤ realA ∧ b ≤ realB)) ∨
    (a + b < c ∧ ¬ (c ≤ realC ∧ realA ≤ a ∧ realB ≤ b)) := by
  rcases Nat.lt_trichotomy c (a + b) with hlt | hEq | hgt
  · exact Or.inl ⟨hlt, by omega⟩
  · exact absurd hEq hne
  · exact Or.inr ⟨hgt, by omega⟩

/-- Decidable finite-case verification witness for `pp_three_query_contradiction`. -/
theorem pp_three_query_contradiction_toy_decide :
    ∀ (realC : Fin 3) (realA realB : Fin 2) (c : Fin 3) (a b : Fin 2),
      realC.1 = realA.1 + realB.1 → c.1 ≠ a.1 + b.1 →
      (c.1 < a.1 + b.1 ∧ !(decide (realC.1 ≤ c.1) && decide (a.1 ≤ realA.1) && decide (b.1 ≤ realB.1))) ∨
      (a.1 + b.1 < c.1 ∧ !(decide (c.1 ≤ realC.1) && decide (realA.1 ≤ a.1) && decide (realB.1 ≤ b.1))) := by decide

private theorem natOfWord_eq_zero_iff : ∀ w : Word, natOfWord w = 0 ↔ w = List.replicate w.length false
  | [] => by simp [natOfWord]
  | b :: tl => by cases b <;> simp [natOfWord, List.replicate_succ, natOfWord_eq_zero_iff tl]

private theorem xorWord_self : ∀ w : Word, xorWord w w = List.replicate w.length false
  | [] => rfl | b :: tl => by cases b <;> exact congrArg (false :: ·) (xorWord_self tl)

private theorem card_coins_ge_nat (m t : Nat) (ht : t ≤ 2 ^ m) :
    (Finset.univ.filter fun u : Fin m → Bool => t ≤ natOfWord (coinsWord u)).card = 2 ^ m - t := by
  refine (Finset.card_bij (fun u hu => (⟨natOfWord (coinsWord u) - t, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have := natOfWord_lt (coinsWord u); rw [coinsWord_length] at this; omega⟩ : Fin (2 ^ m - t)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (Finset.card_fin _)
  · intro u₁ h₁ u₂ h₂ heq; simp only [Finset.mem_filter] at h₁ h₂
    have hnat : natOfWord (coinsWord u₁) = natOfWord (coinsWord u₂) := by have := Fin.mk.inj heq; omega
    have h1 := wordOfNat_natOfWord (coinsWord u₁); have h2 := wordOfNat_natOfWord (coinsWord u₂)
    rw [coinsWord_length] at h1 h2
    have hcw : coinsWord u₁ = coinsWord u₂ := by rw [← h1, ← h2, hnat]
    funext i; exact Option.some.inj (by
      simpa [coinsWord, i.2] using congrArg (fun l => l[i.1]?) hcw)
  · intro k _
    let w := wordOfNat m (k.1 + t)
    let u : Fin m → Bool := fun i => w[i.1]'(by rw [wordOfNat_length]; exact i.2)
    have hcu : coinsWord u = w := List.ext_getElem (by rw [coinsWord_length, wordOfNat_length])
      (fun i _ _ => by simp [coinsWord, u])
    have hval : natOfWord (coinsWord u) = k.1 + t := by
      rw [hcu]; exact natOfWord_wordOfNat m (k.1 + t) (by have := k.2; omega)
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Fin.ext (by simp [hval])⟩

/-- Suffix coin-acceptance count `#{u ∈ {0,1}^m : wordToBool (p(x, pref ++ u)) = true}`. -/
def countSuffix (p : OracleProg) (x pref : Word) (m : Nat) : Nat :=
  (Finset.univ.filter fun u : Fin m → Bool =>
    wordToBool (p.eval emptyOracle (pairWord x (pref ++ coinsWord u))) = true).card

private theorem countSuffix_zero (p : OracleProg) (x pref : Word) :
    countSuffix p x pref 0 = if wordToBool (p.eval emptyOracle (pairWord x pref)) then 1 else 0 := by
  unfold countSuffix
  have hnil : ∀ u : Fin 0 → Bool, coinsWord u = [] := fun _ => rfl
  cases hb : wordToBool (p.eval emptyOracle (pairWord x pref)) <;> simp [hnil, hb]

private theorem countSuffix_succ (p : OracleProg) (x pref : Word) (m : Nat) :
    countSuffix p x pref (m + 1) =
      countSuffix p x (pref ++ [false]) m + countSuffix p x (pref ++ [true]) m := by
  unfold countSuffix
  let P (u : Fin (m + 1) → Bool) : Prop := wordToBool (p.eval emptyOracle (pairWord x (pref ++ coinsWord u))) = true
  have hsplit : (Finset.univ.filter P).card =
      (Finset.univ.filter fun u => P u ∧ u 0 = false).card + (Finset.univ.filter fun u => P u ∧ u 0 = true).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext u; cases hu : u 0 <;> simp [hu]
    · rw [Finset.disjoint_left]; intro u h1 h2; simp at h1 h2; rw [h1.2] at h2; cases h2.2
  have hbranch : ∀ b : Bool, (Finset.univ.filter fun u : Fin (m + 1) → Bool => P u ∧ u 0 = b).card =
      (Finset.univ.filter fun s : Fin m → Bool =>
        wordToBool (p.eval emptyOracle (pairWord x ((pref ++ [b]) ++ coinsWord s))) = true).card := fun b => by
    refine Finset.card_bij (fun u _ => Fin.tail u) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hu ⊢
      have hcw : coinsWord u = u 0 :: coinsWord (Fin.tail u) :=
        List.ext_getElem (by simp [coinsWord_length]) (fun i _ _ => by cases i <;> simp [coinsWord, Fin.tail])
      rw [hcw, hu.2] at hu; simpa [List.append_assoc] using hu.1
    · intro u₁ h₁ u₂ h₂ htl; simp only [Finset.mem_filter] at h₁ h₂
      funext i; exact Fin.cases (h₁.2.2.trans h₂.2.2.symm) (fun j => congrFun htl j) i
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨Fin.cons b s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp⟩, by simp⟩
      have hcw : coinsWord (Fin.cons b s) = b :: coinsWord s :=
        List.ext_getElem (by simp [coinsWord_length]) (fun i _ _ => by cases i <;> simp [coinsWord])
      simpa [P, hcw, List.append_assoc] using hs
  rw [hsplit, hbranch false, hbranch true]

private theorem countSuffix_le (p : OracleProg) (x pref : Word) (m : Nat) : countSuffix p x pref m ≤ 2 ^ m := by
  calc countSuffix p x pref m ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ m := by simp [Fintype.card_pi]

/-- Canonical well-formedness guard for threshold counting instances `((x, pref), (T, rem))`. -/
def guardThresh (q : PolyBound) (z : Word) : Bool :=
  let xp := (unpairWord z).1; let tr := (unpairWord z).2
  let x := (unpairWord xp).1; let pref := (unpairWord xp).2
  let T := (unpairWord tr).1; let rem := (unpairWord tr).2; let m := rem.length / 3
  (z == pairWord (pairWord x pref) (pairWord T rem)) &&
  (pref.length + m == q.eval x.length) && (T.length == m + 1) && (rem == unary (3 * m))

private theorem polyTimeFn_guardThresh (q : PolyBound) : PolyTimeFn (fun z => [guardThresh q z]) := by
  have hx := polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst
  have hpref := polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst
  have hT := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
  have hm := polyTimeFn_comp polyTimeFn_unaryDiv3 (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd)
  have hrem := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
  obtain ⟨pg, hpg, epg⟩ := polyTimeFn_boolComb (· && ·)
    (polyTimeFn_boolComb (· && ·)
      (polyTimeFn_boolComb (· && ·)
        (polyTimeFn_eq polyTimeFn_id (polyTimeFn_pair (polyTimeFn_pair hx hpref) (polyTimeFn_pair hT hrem)))
        (polyTimeFn_eq (polyTimeFn_append (polyTimeFn_comp polyTimeFn_lenUnary hpref) hm)
          (polyTimeFn_comp (polyTimeFn_polyBound_unary q) hx)))
      (polyTimeFn_eq (polyTimeFn_comp polyTimeFn_lenUnary hT) (polyTimeFn_comp (polyTimeFn_consBit true) hm)))
    (polyTimeFn_eq hrem (polyTimeFn_append (polyTimeFn_append hm hm) hm))
  refine ⟨pg, hpg, fun z => ?_⟩; rw [epg z]; dsimp only [guardThresh]
  have heq : (unpairWord (unpairWord z).2).2.length / 3 + (unpairWord (unpairWord z).2).2.length / 3 +
      (unpairWord (unpairWord z).2).2.length / 3 = 3 * ((unpairWord (unpairWord z).2).2.length / 3) := by omega
  have hrb : ∀ a b : Nat, (List.replicate a true == List.replicate b true) = (a == b) :=
    fun a b => Bool.eq_iff_iff.mpr (by simp)
  simp [unary, ← List.replicate_succ, id_eq, heq, hrb]

/-- Prefix-threshold counting language `countThresh p q` for CJSW '24 Theorem 5.7 (`PP`). -/
noncomputable def countThresh (p : OracleProg) (q : PolyBound) : Lang := fun z =>
  guardThresh q z &&
  @decide (natOfWord (unpairWord (unpairWord z).2).1 ≤
    countSuffix p (unpairWord (unpairWord z).1).1 (unpairWord (unpairWord z).1).2
      ((unpairWord (unpairWord z).2).2.length / 3)) (Classical.propDecidable _)

private theorem ppDiv3Prog_spec :
    ∃ p : OracleProg, p.oracleFree = true ∧ ∀ w, p.eval emptyOracle w = unary (w.length / 3) :=
  polyTimeFn_unaryDiv3

private noncomputable def ppDiv3Prog : OracleProg := Classical.choose ppDiv3Prog_spec
private noncomputable def ppXorProg : OracleProg := Classical.choose polyTimeFn_xorWord

private theorem ppDiv3Prog_free : ppDiv3Prog.oracleFree = true := (Classical.choose_spec ppDiv3Prog_spec).1
private theorem ppDiv3Prog_eval (w : Word) : ppDiv3Prog.eval emptyOracle w = unary (w.length / 3) :=
  (Classical.choose_spec ppDiv3Prog_spec).2 w
private theorem ppXorProg_free : ppXorProg.oracleFree = true := (Classical.choose_spec polyTimeFn_xorWord).1
private theorem ppXorProg_eval (w : Word) :
    ppXorProg.eval emptyOracle w = xorWord (unpairWord w).1 (unpairWord w).2 :=
  (Classical.choose_spec polyTimeFn_xorWord).2 w

/-- Oracle-program binary search querying `O` on candidate thresholds `2^{m-1}, ..., 2^0`. -/
noncomputable def ppSearchProg (bit : Bool) : OracleProg :=
  let cap : PolyBound := ((PolyBound.const 4).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  let hrem := OracleProg.comp .snd .snd; let hm : OracleProg := .comp ppDiv3Prog hrem
  let hx := OracleProg.comp .fst .fst; let hpref := OracleProg.comp .snd .fst
  let hz := OracleProg.fst; let hs := OracleProg.snd
  let hremZ := OracleProg.comp .fst hs; let hmsb := OracleProg.comp .snd hs
  let hcand := OracleProg.append hremZ (.comp (.consBit true) hmsb)
  let hrem3 := OracleProg.comp .tailWord (.comp .tailWord (.comp .tailWord (.comp hrem hz)))
  let hqW := OracleProg.pair (.pair (.comp hx hz) (.append (.comp hpref hz) (.const [bit]))) (.pair hcand hrem3)
  let step : OracleProg := .pair (.comp .tailWord hremZ) (.append (.comp .oracle hqW) hmsb)
  let hm1 := OracleProg.comp .tailWord hm
  .comp .snd (.iter cap hm (.pair (.comp ppXorProg (.pair hm1 hm1)) (.const [])) step)

/-- Binary-search count recovered by `ppSearchProg bit` under oracle `O`. -/
noncomputable def ppBinarySearchCount (bit : Bool) (O : Lang) (z : Word) : Nat :=
  natOfWord ((ppSearchProg bit).eval O z)

private theorem ppSearchProg_spec (bit : Bool) (O : Lang) (z : Word) :
    let m := (unpairWord (unpairWord z).2).2.length / 3
    let x := (unpairWord (unpairWord z).1).1; let pref := (unpairWord (unpairWord z).1).2
    let rem3 := (unpairWord (unpairWord z).2).2.tail.tail.tail
    (∀ q ∈ (ppSearchProg bit).queries O z, ∃ remZ msb : Word,
      q = pairWord (pairWord x (pref ++ [bit])) (pairWord (remZ ++ true :: msb) rem3) ∧
      remZ.length + 1 + msb.length = m) ∧
    (∀ bound : Nat, 1 ≤ m → bound ≤ 2 ^ (m - 1) →
      (∀ cand : Word, cand.length = m →
        O (pairWord (pairWord x (pref ++ [bit])) (pairWord cand rem3)) = decide (natOfWord cand ≤ bound)) →
      ppBinarySearchCount bit O z = bound ∧ ((ppSearchProg bit).eval O z).length = m) := by
  dsimp only
  set m := (unpairWord (unpairWord z).2).2.length / 3
  set x := (unpairWord (unpairWord z).1).1; set pref := (unpairWord (unpairWord z).1).2
  set rem3 := (unpairWord (unpairWord z).2).2.tail.tail.tail
  let cap : PolyBound := ((PolyBound.const 4).mul (PolyBound.linear 1)).add (PolyBound.const 16)
  let hrem := OracleProg.comp .snd .snd; let hm : OracleProg := .comp ppDiv3Prog hrem
  let hx := OracleProg.comp .fst .fst; let hpref := OracleProg.comp .snd .fst
  let hz := OracleProg.fst; let hs := OracleProg.snd
  let hremZ := OracleProg.comp .fst hs; let hmsb := OracleProg.comp .snd hs
  let hcand := OracleProg.append hremZ (.comp (.consBit true) hmsb)
  let hrem3 := OracleProg.comp .tailWord (.comp .tailWord (.comp .tailWord (.comp hrem hz)))
  let hqW := OracleProg.pair (.pair (.comp hx hz) (.append (.comp hpref hz) (.const [bit]))) (.pair hcand hrem3)
  let step : OracleProg := .pair (.comp .tailWord hremZ) (.append (.comp .oracle hqW) hmsb)
  let hm1 := OracleProg.comp .tailWord hm; let hzeros : OracleProg := .comp ppXorProg (.pair hm1 hm1)
  have hm_len : (hm.eval O z).length = m := by
    simp only [hm, OracleProg.eval, OracleProg.eval_oracleFree_eq ppDiv3Prog_free O emptyOracle,
      ppDiv3Prog_eval, hrem, unary_length]; rfl
  have hzeros_eq : hzeros.eval O z = List.replicate (m - 1) false := by
    simp only [hzeros, hm1, hm, OracleProg.eval, OracleProg.eval_oracleFree_eq ppXorProg_free O emptyOracle,
      ppXorProg_eval, OracleProg.eval_oracleFree_eq ppDiv3Prog_free O emptyOracle, ppDiv3Prog_eval,
      hrem, unpairWord_pairWord, xorWord_self]; simp [unary, m]
  have hhm_q : hm.queries O z = [] :=
    oracleFree_queries_eq_nil hm (by simp [hm, hrem, OracleProg.oracleFree, ppDiv3Prog_free]) O z
  have hzeros_q : hzeros.queries O z = [] := oracleFree_queries_eq_nil hzeros
    (by simp [hzeros, hm1, hm, hrem, OracleProg.oracleFree, ppDiv3Prog_free, ppXorProg_free]) O z
  have hqW_free : hqW.oracleFree = true := by
    simp [hqW, hcand, hrem3, hremZ, hmsb, hx, hpref, hrem, hz, hs, OracleProg.oracleFree]
  have hqW_ev : ∀ remZ msb : Word, hqW.eval O (pairWord z (pairWord remZ msb)) =
      pairWord (pairWord x (pref ++ [bit])) (pairWord (remZ ++ true :: msb) rem3) := fun _ _ => by
    simp only [hqW, hcand, hrem3, hremZ, hmsb, hx, hpref, hrem, hz, hs, OracleProg.eval, unpairWord_pairWord]; rfl
  have hstep_q : ∀ s : Word, step.queries O (pairWord z s) = [hqW.eval O (pairWord z s)] := fun s => by
    simp only [step, OracleProg.queries,
      oracleFree_queries_eq_nil hremZ (by simp [hremZ, hs, OracleProg.oracleFree]),
      oracleFree_queries_eq_nil hqW hqW_free,
      oracleFree_queries_eq_nil hmsb (by simp [hmsb, hs, OracleProg.oracleFree]), List.nil_append, List.append_nil]
  have hstep_ev : ∀ remZ msb : Word, step.eval O (pairWord z (pairWord remZ msb)) = pairWord remZ.tail
      (O (pairWord (pairWord x (pref ++ [bit])) (pairWord (remZ ++ true :: msb) rem3)) :: msb) := fun _ _ => by
    simp only [step, OracleProg.eval, hremZ, hmsb, hs, unpairWord_pairWord, hqW_ev]; rfl
  have hcap_ok : ∀ r m' : Word, r.length + m'.length ≤ m → (pairWord r m').length ≤ cap.eval z.length := fun _ _ _ => by
    have := unpairWord_snd_length_le (unpairWord z).2; have := unpairWord_snd_length_le z
    have := capMul16_ge 4 z.length; rw [pairWord_length]; dsimp only [cap, m] at *; omega
  have hinvQ : ∀ (k : Nat) (remZ msb : Word), k ≤ m → remZ.length = k - 1 → msb.length = m - k →
      ∀ q ∈ iterQueries (cap.eval z.length) (fun s => step.eval O (pairWord z s))
        (fun s => step.queries O (pairWord z s)) k (pairWord remZ msb),
      ∃ r' m' : Word, q = pairWord (pairWord x (pref ++ [bit])) (pairWord (r' ++ true :: m') rem3) ∧
        r'.length + 1 + m'.length = m := fun k => by
    induction k with
    | zero => intro _ _ _ _ _ q hq; simp [iterQueries] at hq
    | succ k ih =>
        intro remZ msb hk hr hm_s q hq
        simp only [iterQueries, hstep_q, hqW_ev, List.mem_append, List.mem_singleton] at hq
        rcases hq with rfl | hq
        · exact ⟨remZ, msb, rfl, by omega⟩
        · have htk : (step.eval O (pairWord z (pairWord remZ msb))).take (cap.eval z.length) = pairWord remZ.tail
              (O (pairWord (pairWord x (pref ++ [bit])) (pairWord (remZ ++ true :: msb) rem3)) :: msb) := by
            rw [hstep_ev]; exact List.take_of_length_le (hcap_ok _ _ (by simp [hr, hm_s]; omega))
          rw [htk] at hq; exact ih _ _ (by omega) (by simp [hr]) (by simp [hm_s]; omega) q hq
  have htk0 : ((OracleProg.pair hzeros (.const [])).eval O z).take (cap.eval z.length) =
      pairWord (List.replicate (m - 1) false) [] := by
    rw [show (OracleProg.pair hzeros (.const [])).eval O z = pairWord (List.replicate (m - 1) false) [] by
      simp [OracleProg.eval, hzeros_eq]]; exact List.take_of_length_le (hcap_ok _ _ (by simp))
  constructor
  · intro q hq; change q ∈ (OracleProg.comp .snd (.iter cap hm (.pair hzeros (.const [])) step)).queries O z at hq
    simp only [OracleProg.queries, hhm_q, hzeros_q, List.nil_append, List.append_nil, hm_len, htk0] at hq
    exact hinvQ m (List.replicate (m - 1) false) [] (Nat.le_refl _) (by simp) (by simp) q hq
  · intro bound hm1 hb_le hO
    have hinvV : ∀ (k : Nat) (remZ msb : Word), k ≤ m → remZ = List.replicate (k - 1) false →
        msb.length = m - k → 2 ^ k * natOfWord msb ≤ bound ∧ bound < 2 ^ k * natOfWord msb + 2 ^ k →
        let out := unpairWord (iterSteps (cap.eval z.length)
          (fun s => step.eval O (pairWord z s)) k (pairWord remZ msb))
        natOfWord out.2 = bound ∧ out.2.length = m := fun k => by
      induction k with
      | zero => intro _ msb _ _ hm0 ⟨_, _⟩; simp only [iterSteps, unpairWord_pairWord, Nat.pow_zero, Nat.one_mul] at *
                exact ⟨by omega, by simpa using hm0⟩
      | succ k ih =>
          intro remZ msb hk hr hm_s ⟨hlo, hhi⟩; have hr' : remZ = List.replicate k false := hr
          let cand := remZ ++ true :: msb; have hcand_len : cand.length = m := by simp [cand, hr', hm_s]; omega
          have hcand_val : natOfWord cand = 2 ^ (k + 1) * natOfWord msb + 2 ^ k := by
            simp only [cand, hr', natOfWord_replicate_false_append, natOfWord, ↓reduceIte, Nat.pow_succ]; ring
          have hO_c := hO cand hcand_len; let b := O (pairWord (pairWord x (pref ++ [bit])) (pairWord cand rem3))
          have htk : (step.eval O (pairWord z (pairWord remZ msb))).take (cap.eval z.length) =
              pairWord remZ.tail (b :: msb) := by
            rw [hstep_ev]; exact List.take_of_length_le (hcap_ok _ _ (by simp [hr', hm_s]; omega))
          simp only [iterSteps, htk]; apply ih remZ.tail (b :: msb) (by omega)
            (by rw [hr']; cases k <;> simp [List.replicate_succ]) (by simp [hm_s]; omega)
          · have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
            cases hb : b
            · have hgt : bound < natOfWord cand := by have := hO_c.symm.trans hb; simp at this; exact this
              have : 2 ^ k * (2 * natOfWord msb) = 2 ^ (k + 1) * natOfWord msb := by rw [Nat.pow_succ]; ring
              simp only [natOfWord, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
            · have hle : natOfWord cand ≤ bound := of_decide_eq_true (hO_c.symm.trans hb)
              have : 2 ^ k * (1 + 2 * natOfWord msb) = 2 ^ (k + 1) * natOfWord msb + 2 ^ k := by
                rw [Nat.pow_succ]; ring
              simp only [natOfWord, ↓reduceIte]; omega
    change natOfWord ((OracleProg.comp .snd (.iter cap hm (.pair hzeros (.const [])) step)).eval O z) = bound ∧
      ((OracleProg.comp .snd (.iter cap hm (.pair hzeros (.const [])) step)).eval O z).length = m
    simp only [OracleProg.eval, hm_len]
    rw [show (pairWord (hzeros.eval O z) []).take (cap.eval z.length) = pairWord (List.replicate (m - 1) false) [] by
      rw [hzeros_eq]; exact List.take_of_length_le (hcap_ok _ _ (by simp))]
    exact hinvV m (List.replicate (m - 1) false) [] (Nat.le_refl _) rfl (by simp) ⟨by simp [natOfWord],
      by have := Nat.pow_lt_pow_right (a := 2) (by omega) (show m - 1 < m by omega); simp [natOfWord]; omega⟩

private theorem ppSearchProg_queries (bit : Bool) (O : Lang) (z q : Word)
    (hq : q ∈ (ppSearchProg bit).queries O z) :
    ∃ remZ msb : Word, q = pairWord (pairWord (unpairWord (unpairWord z).1).1
        ((unpairWord (unpairWord z).1).2 ++ [bit]))
        (pairWord (remZ ++ true :: msb) (unpairWord (unpairWord z).2).2.tail.tail.tail) ∧
      remZ.length + 1 + msb.length = (unpairWord (unpairWord z).2).2.length / 3 :=
  (ppSearchProg_spec bit O z).1 q hq

private lemma coinsWord_parts2 {n m : Nat} (hle : 2 + m ≤ n) (r : Fin n → Bool) :
    wordToBool (coinsWord r) = r ⟨0, by omega⟩ ∧ wordToBool (coinsWord r).tail = r ⟨1, by omega⟩ ∧
    (coinsWord r).tail.tail.take m = coinsWord (fun i : Fin m => r ⟨2 + i.1, by omega⟩) := by
  have hwtb : ∀ l : Word, wordToBool l = l[0]?.getD false := fun l => by
    cases l with | nil => rfl | cons b _ => cases b <;> rfl
  have htlq : ∀ (l : Word) (i : Nat), l.tail[i]? = l[i + 1]? := fun l i => by cases l <;> rfl
  refine ⟨wordToBool_coinsWord (by omega) r, ?_, ?_⟩
  · rw [hwtb, htlq, coinsWord, List.getElem?_ofFn]; simp [show 1 < n by omega]
  · apply List.ext_getElem?; intro i; simp only [List.getElem?_take, htlq, coinsWord, List.getElem?_ofFn]
    split_ifs with h1 h2
    · congr 2; exact Fin.ext (by dsimp; omega)
    · exfalso; omega
    · rfl

/-- `countThresh p q ∈ InPP`: augments coin sampling with 2 auxiliary bits `(b, c)` so that for
`1 ≤ T ≤ 2^m`, accepts equal `2 * count + 2^{m+1} + 1 - 2 * T > 2^{m+1} ↔ T ≤ count`. -/
theorem countThresh_inPP (p : OracleProg) (hp : p.oracleFree = true) (q : PolyBound) :
    InPP (countThresh p q) := by
  let qTot : PolyBound := (PolyBound.const 2).add (PolyBound.linear 1)
  have hcomp : PolyTimeFn (fun zr =>
      let z := (unpairWord zr).1; let r := (unpairWord zr).2
      let xp := (unpairWord z).1; let tr := (unpairWord z).2
      let x := (unpairWord xp).1; let pref := (unpairWord xp).2
      let T := (unpairWord tr).1; let m := (unpairWord tr).2.length / 3
      let b := wordToBool r; let c := wordToBool r.tail; let suf := r.tail.tail.take m
      if guardThresh q z then
        if T == xorWord T T then [true]
        else if ltWord (xorWord T.tail T.tail ++ [true]) T then [false]
        else if b then [wordToBool (p.eval emptyOracle (pairWord x (pref ++ suf)))]
        else if c then [!ltWord (suf ++ [false]) T] else [!ltWord (incWord (suf ++ [false])) T]
      else [false]) := by
    have hz := polyTimeFn_fst; have hr := polyTimeFn_snd
    have hx := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_fst hz)
    have hpref := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_fst hz)
    have hT := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hz)
    have hm := polyTimeFn_comp polyTimeFn_unaryDiv3
      (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hz))
    have hb := polyTimeFn_compHead hr; have hc := polyTimeFn_compHead (polyTimeFn_comp polyTimeFn_tailWord hr)
    have hsuf := polyTimeFn_takeLen (polyTimeFn_comp polyTimeFn_tailWord (polyTimeFn_comp polyTimeFn_tailWord hr)) hm
    have hg : PolyTimeFn (fun zr => [guardThresh q (unpairWord zr).1]) := polyTimeFn_comp (polyTimeFn_guardThresh q) hz
    have hTt := polyTimeFn_comp polyTimeFn_tailWord hT
    have hgtT := polyTimeFn_comp polyTimeFn_ltWord (polyTimeFn_pair
      (polyTimeFn_append (polyTimeFn_comp polyTimeFn_xorWord (polyTimeFn_pair hTt hTt)) (polyTimeFn_const [true])) hT)
    have hsuf0 := polyTimeFn_append hsuf (polyTimeFn_const [false])
    have hbc := polyTimeFn_ite hc (polyTimeFn_compNot (polyTimeFn_comp polyTimeFn_ltWord (polyTimeFn_pair hsuf0 hT)))
      (polyTimeFn_compNot (polyTimeFn_comp polyTimeFn_ltWord
        (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_incWord hsuf0) hT)))
    have hzero := polyTimeFn_ite (polyTimeFn_eq hT (polyTimeFn_comp polyTimeFn_xorWord (polyTimeFn_pair hT hT)))
      (polyTimeFn_const [true]) (polyTimeFn_ite hgtT (polyTimeFn_const [false])
      (polyTimeFn_ite hb (polyTimeFn_compHeadOf hp (polyTimeFn_pair hx (polyTimeFn_append hpref hsuf))) hbc))
    obtain ⟨pm, hpm, epm⟩ := polyTimeFn_ite hg hzero (polyTimeFn_const [false])
    exact ⟨pm, hpm, fun zr => by simpa only [wordToBool_singleton, unary_length, unpairWord_pairWord] using epm zr⟩
  obtain ⟨pm, hpm, epm⟩ := hcomp; refine ⟨pm, qTot, hpm, fun z => ?_⟩
  set xp := (unpairWord z).1; set tr := (unpairWord z).2; set x := (unpairWord xp).1; set pref := (unpairWord xp).2
  set T := (unpairWord tr).1; set rem := (unpairWord tr).2; set m := rem.length / 3; set Tot := qTot.eval z.length
  have hm_le : 2 + m ≤ Tot := by
    have h1 := unpairWord_snd_length_le tr; have h2 := unpairWord_snd_length_le z
    have := PolyBound.le_const_eval 2 z.length; have := PolyBound.le_linear_one z.length
    have := PolyBound.eval_add_le (PolyBound.const 2) (PolyBound.linear 1) z.length
    dsimp only [Tot, qTot, m, rem, tr] at *; omega
  cases hG : guardThresh q z
  · have hcnt0 : coinAgreeCount pm z Tot true = 0 := by
      unfold coinAgreeCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _; simp [epm, unpairWord_pairWord, hG]
    simp [countThresh, hG, hcnt0]
  · have hG' := hG; simp only [guardThresh, Bool.and_eq_true, beq_iff_eq] at hG'; obtain ⟨⟨⟨_, _⟩, hTlen⟩, _⟩ := hG'
    have hlift : coinAgreeCount pm z Tot true = (Finset.univ.filter fun r : Fin (2 + m) → Bool =>
        wordToBool (pm.eval emptyOracle (pairWord z (coinsWord r))) = true).card * 2 ^ (Tot - (2 + m)) := by
      unfold coinAgreeCount; rw [← card_filter_prefixCoins hm_le
        (fun u => wordToBool (pm.eval emptyOracle (pairWord z (coinsWord u))) = true)]
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, epm, unpairWord_pairWord]
      obtain ⟨ha0, ha1, ha2⟩ := coinsWord_parts2 hm_le r
      obtain ⟨hb0, hb1, hb2⟩ := coinsWord_parts2 (Nat.le_refl (2 + m)) (prefixCoins hm_le r)
      dsimp only [xp, tr, x, pref, T, rem, m] at ha2 hb2 ⊢
      simp only [hG, ↓reduceIte, ha0, ha1, ha2, hb0, hb1, hb2, prefixCoins]
    have hpowTot : 2 ^ Tot = 2 ^ (2 + m) * 2 ^ (Tot - (2 + m)) := by rw [← Nat.pow_add, Nat.add_sub_of_le hm_le]
    rw [hlift, hpowTot, ← Nat.mul_assoc, Nat.mul_lt_mul_right (Nat.two_pow_pos _)]
    have hT_lt : natOfWord T < 2 ^ (m + 1) := by rw [← hTlen]; exact natOfWord_lt T
    have hxT : (T == xorWord T T) = decide (natOfWord T = 0) := by
      rw [xorWord_self]; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, natOfWord_eq_zero_iff]
    have hTtail : (xorWord T.tail T.tail ++ [true]).length = T.length := by
      rw [xorWord_self, List.length_append, List.length_replicate, List.length_singleton, List.length_tail, hTlen]
      omega
    have hgtT_eq : ltWord (xorWord T.tail T.tail ++ [true]) T = decide (2 ^ m < natOfWord T) := by
      apply Bool.eq_iff_iff.mpr; rw [ltWord_iff hTtail, xorWord_self, List.length_tail, hTlen,
        Nat.add_sub_cancel, natOfWord_replicate_false_cons_true, decide_eq_true_eq]
    have hpm_val : ∀ r : Fin (2 + m) → Bool, wordToBool (pm.eval emptyOracle (pairWord z (coinsWord r))) =
        (if T == xorWord T T then true else if ltWord (xorWord T.tail T.tail ++ [true]) T then false
         else if r ⟨0, by omega⟩ then
           wordToBool (p.eval emptyOracle (pairWord x (pref ++ coinsWord (fun i : Fin m => r ⟨2 + i.1, by omega⟩))))
         else if r ⟨1, by omega⟩ then !ltWord (coinsWord (fun i : Fin m => r ⟨2 + i.1, by omega⟩) ++ [false]) T
         else !ltWord (incWord (coinsWord (fun i : Fin m => r ⟨2 + i.1, by omega⟩) ++ [false])) T) := fun r => by
      obtain ⟨h1, h2, h3⟩ := coinsWord_parts2 (Nat.le_refl (2 + m)) r
      rw [epm]; dsimp only [xp, tr, x, pref, T, rem, m] at h1 h2 h3 ⊢
      simp only [unpairWord_pairWord, hG, ↓reduceIte, h1, h2, h3]; split_ifs <;> simp only [wordToBool_singleton]
    have hct : countThresh p q z = @decide (natOfWord T ≤ countSuffix p x pref m) (Classical.propDecidable _) := by
      simp only [countThresh, hG, Bool.true_and]; rfl
    by_cases hT0 : natOfWord T = 0
    · have hcnt_all : (Finset.univ.filter fun r : Fin (2 + m) → Bool =>
          wordToBool (pm.eval emptyOracle (pairWord z (coinsWord r))) = true).card = 2 ^ (2 + m) := by
        rw [Finset.filter_eq_self.mpr (fun r _ => by rw [hpm_val]; simp [hxT, hT0]), Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [hcnt_all, hct]; refine ⟨fun _ => by have := Nat.two_pow_pos (2 + m); omega,
        fun _ => by rw [@decide_eq_true_eq _ (Classical.propDecidable _), hT0]; exact Nat.zero_le _⟩
    · by_cases hTbig : 2 ^ m < natOfWord T
      · have hcnt_z : (Finset.univ.filter fun r : Fin (2 + m) → Bool =>
            wordToBool (pm.eval emptyOracle (pairWord z (coinsWord r))) = true).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _; rw [hpm_val]; simp [hxT, hT0, hgtT_eq, hTbig]
        rw [hcnt_z, hct, @decide_eq_true_eq _ (Classical.propDecidable _)]; have := countSuffix_le p x pref m
        exact ⟨fun _ => by omega, fun h => False.elim (Nat.not_lt_zero _ h)⟩
      · have hT_range : 1 ≤ natOfWord T ∧ natOfWord T ≤ 2 ^ m := by omega
        let e2 : (Fin 2 → Bool) ≃ Bool × Bool := ⟨fun f => (f 0, f 1), fun bc i => if i.1 = 0 then bc.1 else bc.2,
          fun f => funext fun i => by fin_cases i <;> rfl, fun ⟨_, _⟩ => rfl⟩
        let decEquiv : (Fin (2 + m) → Bool) ≃ Bool × Bool × (Fin m → Bool) :=
          ((splitCoinsEquiv 2 m).trans (Equiv.prodCongr e2 (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
        let good (u : Bool × Bool × (Fin m → Bool)) : Bool :=
          if u.1 then wordToBool (p.eval emptyOracle (pairWord x (pref ++ coinsWord u.2.2)))
          else if u.2.1 then !ltWord (coinsWord u.2.2 ++ [false]) T
          else !ltWord (incWord (coinsWord u.2.2 ++ [false])) T
        have heq_good : ∀ r : Fin (2 + m) → Bool,
            wordToBool (pm.eval emptyOracle (pairWord z (coinsWord r))) = good (decEquiv r) := fun r => by
          rw [hpm_val, hxT, hgtT_eq]; simp only [hT0, decide_false, Bool.false_eq_true, ↓reduceIte, hTbig]; rfl
        have hcnt_u : (Finset.univ.filter fun r : Fin (2 + m) → Bool =>
            wordToBool (pm.eval emptyOracle (pairWord z (coinsWord r))) = true).card =
            (Finset.univ.filter fun u : Bool × Bool × (Fin m → Bool) => good u = true).card :=
          Finset.card_bij (fun r _ => decEquiv r) (fun r hr => by simpa [heq_good] using hr)
            (fun _ _ _ _ h => decEquiv.injective h)
            (fun u hu => ⟨decEquiv.symm u, by simpa [heq_good] using hu, decEquiv.apply_symm_apply u⟩)
        have hsplit : (Finset.univ.filter fun u : Bool × Bool × (Fin m → Bool) => good u = true).card =
            (2 * countSuffix p x pref m) + ((2 ^ m - natOfWord T) + (2 ^ m - (natOfWord T - 1))) := by
          rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type,
            Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_bool]
          have hFC : (∑ f : Fin m → Bool, if good (false, true, f) = true then 1 else 0) = 2 ^ m - natOfWord T := by
            rw [← Finset.card_filter, ← card_coins_ge_nat m (natOfWord T) hT_range.2]; congr 1; ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, good,
              Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
            rw [Bool.eq_false_iff, ne_eq, ltWord_iff (by rw [List.length_append, List.length_singleton,
              coinsWord_length, hTlen]), natOfWord_append_false]; omega
          have hFF : (∑ f : Fin m → Bool, if good (false, false, f) = true then 1 else 0) =
              2 ^ m - (natOfWord T - 1) := by
            rw [← Finset.card_filter, ← card_coins_ge_nat m (natOfWord T - 1) (by omega)]; congr 1; ext f
            have hlt1 : natOfWord (coinsWord f) + 1 < 2 ^ (m + 1) := by
              have := natOfWord_lt (coinsWord f); rw [coinsWord_length] at this; rw [Nat.pow_succ]; omega
            have hinc_eq : incWord (coinsWord f ++ [false]) = wordOfNat (m + 1) (natOfWord (coinsWord f) + 1) := by
              have hw := wordOfNat_natOfWord (coinsWord f ++ [false])
              rw [List.length_append, coinsWord_length, List.length_singleton, natOfWord_append_false] at hw
              rw [← hw, incWord_wordOfNat]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, good,
              Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
            rw [Bool.eq_false_iff, ne_eq, ltWord_iff (by rw [incWord_length, List.length_append,
              List.length_singleton, coinsWord_length, hTlen]), hinc_eq, natOfWord_wordOfNat (m + 1) _ hlt1]; omega
          rw [show (∑ f : Fin m → Bool, if good (true, true, f) = true then 1 else 0) = countSuffix p x pref m by
              rw [← Finset.card_filter]; rfl,
            show (∑ f : Fin m → Bool, if good (true, false, f) = true then 1 else 0) = countSuffix p x pref m by
              rw [← Finset.card_filter]; rfl,
            hFC, hFF]; ring
        rw [hcnt_u, hsplit, hct, @decide_eq_true_eq _ (Classical.propDecidable _)]
        have : 2 ^ (2 + m) = 4 * 2 ^ m := by rw [Nat.pow_add]
        omega

/-- `countThresh p q` is downward self-reducible via two recursive calls (`false`/`true` prefix bit)
using MSB-first binary search (`ppSearchProg`) and ripple-carry addition `addWord`. -/
theorem countThresh_isDSR (p : OracleProg) (hp : p.oracleFree = true) (q : PolyBound) :
    IsDownwardSelfReducible (countThresh p q) := by
  obtain ⟨pG, hpG, epG⟩ := polyTimeFn_guardThresh q
  obtain ⟨padd, hpadd, epadd⟩ := polyTimeFn_addWord; obtain ⟨plt, hplt, eplt⟩ := polyTimeFn_ltWord
  let hx := OracleProg.comp .fst .fst; let hpref := OracleProg.comp .snd .fst
  let hT := OracleProg.comp .fst .snd; let hrem := OracleProg.comp .snd .snd
  let remGe3 : OracleProg := .comp .notBit (.eqWord (.comp .tailWord (.comp .tailWord hrem)) (.const []))
  let leafRes : OracleProg := .ite hT (.comp .headBit (.comp p (.pair hx hpref))) (.const [true])
  let c0 := OracleProg.append (ppSearchProg false) (.const [false])
  let c1 := OracleProg.append (ppSearchProg true) (.const [false])
  let sumW := OracleProg.comp padd (.pair c0 c1)
  let D := OracleProg.ite pG (.ite remGe3 (.comp .notBit (.comp plt (.pair sumW hT))) leafRes) (.const [false])
  have hleaf_free : leafRes.oracleFree = true := by simp [leafRes, hT, hx, hpref, hp, OracleProg.oracleFree]
  have hrem_free : remGe3.oracleFree = true := by simp [remGe3, hrem, OracleProg.oracleFree]
  have hrem_ev : ∀ O z, wordToBool (remGe3.eval O z) =
      decide (3 ≤ (unpairWord (unpairWord z).2).2.length) := fun O z => by
    simp only [remGe3, hrem, OracleProg.eval, wordToBool_singleton]
    rcases (unpairWord (unpairWord z).2).2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
  refine ⟨D, fun O z q' hq' => ?_, fun z => ?_⟩
  · have hG_ev : wordToBool (pG.eval O z) = guardThresh q z := by
      simp only [OracleProg.eval_oracleFree_eq hpG O emptyOracle, epG z, wordToBool_singleton]
    have hq_D : D.queries O z = if guardThresh q z = true then
        if decide (3 ≤ (unpairWord (unpairWord z).2).2.length) = true then
          (ppSearchProg false).queries O z ++ (ppSearchProg true).queries O z else [] else [] := by
      simp only [D, OracleProg.queries, oracleFree_queries_eq_nil pG hpG, hG_ev, List.nil_append]
      cases guardThresh q z
      · rfl
      · simp only [↓reduceIte, oracleFree_queries_eq_nil remGe3 hrem_free, hrem_ev, List.nil_append]
        cases decide (3 ≤ (unpairWord (unpairWord z).2).2.length)
        · simp only [↓reduceIte, Bool.false_eq_true, oracleFree_queries_eq_nil leafRes hleaf_free]
        · simp only [sumW, c0, c1, ↓reduceIte, OracleProg.queries,
            oracleFree_queries_eq_nil hT (by simp [hT, OracleProg.oracleFree]),
            oracleFree_queries_eq_nil padd hpadd, oracleFree_queries_eq_nil plt hplt, List.append_nil]
    rw [hq_D] at hq'; split_ifs at hq' with hG h3
    · have hG' := hG; simp only [guardThresh, Bool.and_eq_true, beq_iff_eq] at hG'
      obtain ⟨⟨⟨hz_eq, _⟩, hTlen⟩, _⟩ := hG'; set rem := (unpairWord (unpairWord z).2).2
      have hlen_z : z.length = 2 * (2 * (unpairWord (unpairWord z).1).1.length +
          (unpairWord (unpairWord z).1).2.length + 2) + (2 * (rem.length / 3 + 1) + rem.length + 2) + 2 := by
        conv_lhs => rw [hz_eq]; simp only [pairWord_length, hTlen]
      have hfrom : ∀ bit, q' ∈ (ppSearchProg bit).queries O z → q'.length < z.length := fun bit hqb => by
        obtain ⟨remZ, msb, rfl, hsum⟩ := ppSearchProg_queries bit O z q' hqb; dsimp only [rem] at hlen_z
        rw [pairWord_length, pairWord_length, List.length_append, List.length_singleton, pairWord_length,
          show (remZ ++ true :: msb).length = remZ.length + 1 + msb.length by simp; omega,
          hsum, List.length_tail, List.length_tail, List.length_tail]
        have h3le : 3 ≤ (unpairWord (unpairWord z).2).2.length := by simpa using h3
        omega
      rcases List.mem_append.mp hq' with hq0 | hq1 <;> [exact hfrom false hq0; exact hfrom true hq1]
    all_goals cases hq'
  · have hite : ∀ (O : Lang) (c t e : OracleProg) (w : Word), (OracleProg.ite c t e).eval O w =
        if wordToBool (c.eval O w) = true then t.eval O w else e.eval O w := fun _ _ _ _ _ => rfl
    have hG_ev : wordToBool (pG.eval (countThresh p q) z) = guardThresh q z := by
      simp only [OracleProg.eval_oracleFree_eq hpG _ emptyOracle, epG z, wordToBool_singleton]
    change wordToBool (D.eval (countThresh p q) z) = countThresh p q z; dsimp only [D]; rw [hite, hG_ev]
    cases hG : guardThresh q z
    · simp [OracleProg.eval, countThresh, hG]
    · simp only [↓reduceIte]; have hG' := hG; simp only [guardThresh, Bool.and_eq_true, beq_iff_eq] at hG'
      obtain ⟨⟨⟨_, hpmq⟩, hTlen⟩, hrem_eq⟩ := hG'
      set x := (unpairWord (unpairWord z).1).1; set pref := (unpairWord (unpairWord z).1).2
      set T := (unpairWord (unpairWord z).2).1; set rem := (unpairWord (unpairWord z).2).2; set m := rem.length / 3
      rw [hite, hrem_ev]
      cases h3 : decide (3 ≤ (unpairWord (unpairWord z).2).2.length) with
      | false =>
          simp only [decide_eq_false_iff_not] at h3
          have hm0 : m = 0 := by
            have hrl : rem.length = 3 * m := by rw [hrem_eq, unary_length]
            dsimp [rem] at hrl; omega
          have hT1 : T = [wordToBool T] := by
            cases hTc : T with
            | nil => rw [hTc] at hTlen; simp [hm0] at hTlen
            | cons b tl => cases tl with
              | nil => cases b <;> rfl | cons _ _ => rw [hTc] at hTlen; simp [hm0] at hTlen
          have hctL : countThresh p q z =
              @decide (natOfWord T ≤ countSuffix p x pref 0) (Classical.propDecidable _) := by
            simp only [countThresh, hG, Bool.true_and]; dsimp only [T, x, pref, rem, m] at hm0 ⊢; rw [hm0]
          change wordToBool (leafRes.eval (countThresh p q) z) = countThresh p q z; rw [hctL]
          simp only [leafRes, OracleProg.eval, hT, hx, hpref, OracleProg.eval_oracleFree_eq hp _ emptyOracle,
            countSuffix_zero]
          change wordToBool (if wordToBool T = true then [wordToBool (p.eval emptyOracle (pairWord x pref))]
            else [true]) =
            decide (natOfWord T ≤ if wordToBool (p.eval emptyOracle (pairWord x pref)) = true then 1 else 0)
          cases hb : wordToBool T with
          | false => rw [show natOfWord T = 0 by rw [hT1, hb]; rfl]; exact (decide_eq_true (Nat.zero_le _)).symm
          | true => rw [show natOfWord T = 1 by rw [hT1, hb]; rfl]; simp only [↓reduceIte, wordToBool_singleton]
                    cases wordToBool (p.eval emptyOracle (pairWord x pref)) <;> simp
      | true =>
          simp only [decide_eq_true_eq] at h3
          have hm_pos : 1 ≤ m := by
            have hrl : rem.length = 3 * m := by rw [hrem_eq, unary_length]
            dsimp [rem] at hrl; omega
          have hO : ∀ (bit : Bool) (cand : Word), cand.length = m → countThresh p q
              (pairWord (pairWord x (pref ++ [bit])) (pairWord cand rem.tail.tail.tail)) =
              decide (natOfWord cand ≤ countSuffix p x (pref ++ [bit]) (m - 1)) := fun bit cand hcl => by
            have hr3 : rem.tail.tail.tail = unary (3 * (m - 1)) := by
              rw [hrem_eq, unary, show 3 * m = (3 * (m - 1)).succ.succ.succ by omega]; rfl
            have hdiv3 : rem.tail.tail.tail.length / 3 = m - 1 := by rw [hr3, unary_length]; omega
            have hgc : guardThresh q
                (pairWord (pairWord x (pref ++ [bit])) (pairWord cand rem.tail.tail.tail)) = true := by
              have hpmq' : pref.length + m = q.eval x.length := by simpa using hpmq
              rw [guardThresh]; simp only [unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq, List.length_append,
                List.length_singleton, hcl, hr3, unary_length, show (3 * (m - 1)) / 3 = m - 1 by omega,
                beq_self_eq_true, true_and, and_true]; constructor <;> omega
            simp only [countThresh, hgc, Bool.true_and, unpairWord_pairWord, hdiv3]
          have hs0 := (ppSearchProg_spec false (countThresh p q) z).2 (countSuffix p x (pref ++ [false]) (m - 1))
            hm_pos (countSuffix_le p x (pref ++ [false]) (m - 1)) (hO false)
          have hs1 := (ppSearchProg_spec true (countThresh p q) z).2 (countSuffix p x (pref ++ [true]) (m - 1))
            hm_pos (countSuffix_le p x (pref ++ [true]) (m - 1)) (hO true)
          have hlen_c0 : (c0.eval (countThresh p q) z).length = m + 1 := by
            simp only [c0, OracleProg.eval, List.length_append, List.length_singleton, hs0.2]; rfl
          have hlen_c1 : (c1.eval (countThresh p q) z).length = m + 1 := by
            simp only [c1, OracleProg.eval, List.length_append, List.length_singleton, hs1.2]; rfl
          have hsum_ev : sumW.eval (countThresh p q) z =
              addWord (c0.eval (countThresh p q) z) (c1.eval (countThresh p q) z) := by
            simp only [sumW, OracleProg.eval, OracleProg.eval_oracleFree_eq hpadd _ emptyOracle,
              epadd, unpairWord_pairWord]
          have hval_sum : natOfWord (sumW.eval (countThresh p q) z) =
              countSuffix p x (pref ++ [false]) (m - 1) + countSuffix p x (pref ++ [true]) (m - 1) := by
            have h0v : natOfWord ((ppSearchProg false).eval (countThresh p q) z) =
                countSuffix p x (pref ++ [false]) (m - 1) := hs0.1
            have h1v : natOfWord ((ppSearchProg true).eval (countThresh p q) z) =
                countSuffix p x (pref ++ [true]) (m - 1) := hs1.1
            dsimp only [c0, c1, OracleProg.eval] at *
            rw [hsum_ev, natOfWord_addWord (by rw [hlen_c0, hlen_c1]),
              natOfWord_append_false, natOfWord_append_false, h0v, h1v]
            rw [hlen_c0, natOfWord_append_false, natOfWord_append_false, h0v, h1v]
            have := countSuffix_le p x (pref ++ [false]) (m - 1)
            have := countSuffix_le p x (pref ++ [true]) (m - 1)
            have := two_pow_eq_two_mul_pred hm_pos
            have := Nat.pow_lt_pow_right (a := 2) (by omega) (Nat.lt_succ_self m); omega
          have hlen_sum : (sumW.eval (countThresh p q) z).length = T.length := by
            rw [hsum_ev, addWord, addWordAux_length, hlen_c0, hlen_c1, min_self, hTlen]
          have hsucc := countSuffix_succ p x pref (m - 1); rw [show m - 1 + 1 = m by omega] at hsucc
          change wordToBool ((OracleProg.comp .notBit (.comp plt (.pair sumW hT))).eval
            (countThresh p q) z) = countThresh p q z
          simp only [OracleProg.eval, OracleProg.eval_oracleFree_eq hplt _ emptyOracle, eplt,
            unpairWord_pairWord, wordToBool_singleton, hT]
          change (!ltWord (sumW.eval (countThresh p q) z) T) =
            (guardThresh q z && @decide (natOfWord T ≤ countSuffix p x pref m) (Classical.propDecidable _))
          rw [hG, Bool.true_and]; apply Bool.eq_iff_iff.mpr
          rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ltWord_iff hlen_sum, hval_sum, ← hsucc,
            @decide_eq_true_eq _ (Classical.propDecidable _)]; omega

/-- Every `M ∈ InPP` (`2 ^ q(|x|) < 2 * count(x)`) reduces to `countThresh p q` via `[]` prefix
and initial threshold `T₀ = 2^{q(|x|) - 1} + 1`. -/
theorem inPP_red_countThresh {M : Lang} (p : OracleProg) (q : PolyBound)
    (hspec : ∀ x : Word, M x = true ↔ 2 ^ (q.eval x.length) < 2 * coinAgreeCount p x (q.eval x.length) true) :
    PolyManyOneRed M (countThresh p q) := by
  let f : Word → Word := fun x =>
    pairWord (pairWord x []) (pairWord (incWord (List.replicate (q.eval x.length - 1) false ++ [true, false]))
      (unary (3 * q.eval x.length)))
  have hf : PolyTimeFn f := by
    have hm := polyTimeFn_polyBound_unary q; have hm1 := polyTimeFn_comp polyTimeFn_tailWord hm
    have hz := polyTimeFn_comp polyTimeFn_xorWord (polyTimeFn_pair hm1 hm1)
    obtain ⟨pf, hpf, epf⟩ := polyTimeFn_pair (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const []))
      (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_incWord (polyTimeFn_append hz (polyTimeFn_const [true, false])))
        (polyTimeFn_append (polyTimeFn_append hm hm) hm))
    refine ⟨pf, hpf, fun x => ?_⟩; rw [epf x]; dsimp only [f, id_eq]
    have hzr : xorWord (unary (q.eval x.length)).tail (unary (q.eval x.length)).tail =
        List.replicate (q.eval x.length - 1) false := by rw [xorWord_self]; simp [unary]
    have h3 : unary (q.eval x.length) ++ unary (q.eval x.length) ++ unary (q.eval x.length) =
        unary (3 * q.eval x.length) := by simp only [unary, ← List.replicate_add]; congr 1; omega
    simp only [unpairWord_pairWord, hzr, h3]
  refine ⟨f, hf, fun x => Bool.eq_iff_iff.mpr ?_⟩
  set m := q.eval x.length; have hm_pos : 1 ≤ m := q.eval_pos x.length
  let T0 := incWord (List.replicate (m - 1) false ++ [true, false])
  have hT0_val : natOfWord T0 = 2 ^ (m - 1) + 1 := by
    dsimp only [T0]; cases hm1 : m - 1 with
    | zero => rfl
    | succ k => simp only [List.replicate_succ, List.cons_append, incWord, natOfWord,
                  natOfWord_replicate_false_append, ↓reduceIte, Bool.false_eq_true]; rw [Nat.pow_succ]; ring
  have hguard : guardThresh q (f x) = true := by
    simp only [f, guardThresh, unpairWord_pairWord, List.length_nil, Nat.zero_add, unary_length, beq_self_eq_true,
      Bool.true_and, incWord_length, List.length_append, List.length_replicate, List.length_cons]
    rw [show 3 * q.eval x.length / 3 = q.eval x.length by omega,
      show q.eval x.length - 1 + (1 + 1) = q.eval x.length + 1 by omega]; simp
  have hcnt : countSuffix p x [] (q.eval x.length) = coinAgreeCount p x (q.eval x.length) true := rfl
  simp only [countThresh, f, hguard, Bool.true_and, unpairWord_pairWord, unary_length, decide_eq_true_eq]
  rw [show 3 * q.eval x.length / 3 = q.eval x.length by omega, hcnt]
  change M x = true ↔ natOfWord T0 ≤ coinAgreeCount p x (q.eval x.length) true
  dsimp only [m] at hT0_val hm_pos; rw [hT0_val, hspec x, two_pow_eq_two_mul_pred hm_pos]; omega

private theorem inBPP_and_inP {L₁ L₂ : Lang} (h₁ : InBPP L₁) (h₂ : InP L₂) : InBPP (fun x => L₁ x && L₂ x) := by
  obtain ⟨p₁, q, hp₁, hspec₁⟩ := h₁; obtain ⟨p₂, hp₂, ep₂⟩ := h₂
  obtain ⟨pm, hpm, epm⟩ := polyTimeFn_ite (polyTimeFn_compHeadOf hp₂ polyTimeFn_fst)
    (polyTimeFn_headOf hp₁) (polyTimeFn_const [false])
  refine ⟨pm, q, hpm, fun x => ?_⟩; cases h2x : L₂ x
  · have hc0 : coinAgreeCount pm x (q.eval x.length) true = 0 := by
      unfold coinAgreeCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _; simp [epm, unpairWord_pairWord, ep₂ x, h2x]
    have := coinAgreeCount_add_not pm x (q.eval x.length) true; simp only [Bool.not_true] at this
    simp [h2x, show coinAgreeCount pm x (q.eval x.length) false = 2 ^ q.eval x.length by omega]
  · have hce : ∀ b, coinAgreeCount pm x (q.eval x.length) b = coinAgreeCount p₁ x (q.eval x.length) b :=
      fun b => by unfold coinAgreeCount; congr 1; ext r; simp [epm, unpairWord_pairWord, ep₂ x, h2x]
    simpa [h2x, hce (L₁ x)] using hspec₁ x

private theorem dsr_prefix_lang_existsPolyOp_inBPP {C3 : Lang} (hC3 : InBPP C3) :
    ExistsPolyOp InBPP (fun u =>
      let N := (unpairWord u).1.length; let pref := (unpairWord u).2; let n := N / 2
      @decide (∃ y : Word, y.length = N ∧ pref <+: y ∧ countTrues y ≤ n ∧
        C3 (pairWord (unary n) (decodeLen n y)) = true) (Classical.propDecidable _)) :=
  dsr_prefix_existsPolyOp InBPP inBPP_red_closed inBPP_and_inP hC3

/-- **CJSW '24 Theorem 5.7 (`PP` Constructive Separations):**
for every `rc ∈ {P, ZPP, BPP}` and every paddable `PP`-complete language `L`, if `PP ⊈ classOfRefuter rc`,
then `ConstructiveSeparation rc L (classOfRefuter rc)` holds unconditionally. -/
theorem cjsw24_thm57_pp_constructive_sep (rc : RefuterClass) {L : Lang}
    (hpad : IsPaddable L) (hcomp : IsCompleteIn InPP L) (hsep : ∃ M : Lang, InPP M ∧ ¬ classOfRefuter rc M) :
    ConstructiveSeparation rc L (classOfRefuter rc) := by
  classical
  obtain ⟨M, ⟨p, q, hp, hMspec⟩, hnotM⟩ := hsep
  let M' := countThresh p q
  have hM'_PP : InPP M' := countThresh_inPP p hp q
  have hM'_DSR : IsDownwardSelfReducible M' := countThresh_isDSR p hp q
  have hnotM' : ¬ classOfRefuter rc M' :=
    fun h => hnotM (classOfRefuter_red_closed rc (inPP_red_countThresh p q hMspec) h)
  obtain ⟨Dprog, hshort, heval⟩ := hM'_DSR
  obtain ⟨pn, ℓM, hpn, hlen, hML⟩ := paddable_fixed_length_reduction_le (hcomp.2 M' hM'_PP) hpad
  intro A hA
  let C3 : Lang := fun z => let n := (unpairWord z).1.length; let x := (unpairWord z).2
    @decide (x.length ≤ n ∧ A (pn (pairWord (unary n) x)) ≠
      wordToBool (Dprog.eval (fun y => A (pn (pairWord (unary n) y))) x)) (Classical.propDecidable _)
  let G_pref : Lang := fun u => let N := (unpairWord u).1.length; let pref := (unpairWord u).2; let n := N / 2
    @decide (∃ y : Word, y.length = N ∧ pref <+: y ∧ countTrues y ≤ n ∧
      C3 (pairWord (unary n) (decodeLen n y)) = true) (Classical.propDecidable _)
  have hG_PP : InPP G_pref := by
    cases rc with
    | P => exact inNP_subset_inPP (dsr_prefix_lang_inPHLevel 1 (by omega)
        (cond3_inNP_of_inZPP hshort hpn hlen (inP_subset_inZPP hA)))
    | ZPP => exact inNP_subset_inPP (dsr_prefix_lang_inPHLevel 1 (by omega) (cond3_inNP_of_inZPP hshort hpn hlen hA))
    | BPP => exact inMA_subset_inPP (existsPolyOp_inBPP_subset_inMA
        (dsr_prefix_lang_existsPolyOp_inBPP (cond3_inBPP_of_inBPP hshort hpn hlen hA)))
  obtain ⟨q₁, ℓR, hq₁, hlen₁, hGq₁⟩ := paddable_fixed_length_reduction (hcomp.2 G_pref hG_PP) hpad
  let R : TwoQueryReduction :=
    { q₁ := q₁, q₂ := q₁, comb := fun _ b₁ _ => b₁, ℓ := ℓR, hq₁ := hq₁, hq₂ := hq₁,
      hcomb := polyTimeFn_comp polyTimeFn_headBit (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd),
      hlen₁ := hlen₁, hlen₂ := hlen₁ }
  refine dsrNineCand_hasRefuter rc R hshort heval hpn hlen hML (fun n pref hpr => ?_)
    (inf_disagree_of_not_class hnotM' hA hpn) hA
  simp only [TwoQueryReduction.evalOracle, R]; rw [← hGq₁ (2 * n + 1) pref hpr]
  simp only [G_pref, C3, unpairWord_pairWord, unary_length, show (2 * n + 1) / 2 = n by omega, decide_eq_true_eq]
  exact ⟨fun ⟨y, hyl, hpre, hct, hcond⟩ => ⟨y, hyl, hpre, hct, hcond.2⟩,
    fun ⟨y, hyl, hpre, hct, hne⟩ => ⟨y, hyl, hpre, hct, ⟨by rw [decodeLen_length hct hyl]; omega, hne⟩⟩⟩

/-! ## Section 4: Valiant–Vazirani Isolation and CJSW '24 Theorem 5.8 (`⊕P`, Exact-Refuter Form) -/

/-- GF(2) inner product `⟨a, x⟩ = (∑_j a_j x_j) mod 2` over `Fin m`. -/
def vvDot {m : Nat} (a x : Fin m → Bool) : Bool :=
  decide ((Finset.univ.filter fun j : Fin m => a j && x j).card % 2 = 1)

/-- GF(2) affine linear equation evaluation `(⟨A_i, x⟩ ⊕ b_i)` for row `i : Fin k`. -/
def vvEval {k m : Nat} (A : Fin k → Fin m → Bool) (b : Fin k → Bool) (x : Fin m → Bool) (i : Fin k) : Bool :=
  vvDot (A i) x != b i

private def vvRest {m : Nat} (a x : Fin m → Bool) (j₀ : Fin m) : Bool :=
  decide (((Finset.univ.erase j₀).filter fun j : Fin m => a j && x j).card % 2 = 1)

private theorem vvDot_split {m : Nat} (a x : Fin m → Bool) (j₀ : Fin m) :
    vvDot a x = ((a j₀ && x j₀) != vvRest a x j₀) := by
  unfold vvDot vvRest
  have hnot : j₀ ∉ (Finset.univ.erase j₀).filter fun j : Fin m => a j && x j := by simp
  cases h : a j₀ && x j₀ with
  | false =>
      have hflt : (Finset.univ.filter fun j => a j && x j) =
          (Finset.univ.erase j₀).filter fun j => a j && x j := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨_, hj⟩ => ⟨⟨fun he => by subst he; exact Bool.false_ne_true (h.symm.trans hj),
          Finset.mem_univ _⟩, hj⟩, fun ⟨_, hj⟩ => ⟨Finset.mem_univ _, hj⟩⟩
      rw [hflt]; simp
  | true =>
      have hflt : (Finset.univ.filter fun j => a j && x j) =
          insert j₀ ((Finset.univ.erase j₀).filter fun j => a j && x j) := by
        ext j; simp only [Bool.and_eq_true] at h; by_cases hj : j = j₀ <;> simp [hj, h]
      rw [hflt, Finset.card_insert_of_notMem hnot, Bool.true_bne]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega

private theorem vvEval_count_one (k m : Nat) (x : Fin m → Bool) :
    (Finset.univ.filter fun p : (Fin k → Fin m → Bool) × (Fin k → Bool) =>
      ∀ i : Fin k, vvEval p.1 p.2 x i = false).card = 2 ^ (k * m) := by
  have heq : Fintype.card { p : (Fin k → Fin m → Bool) × (Fin k → Bool) //
      ∀ i : Fin k, vvEval p.1 p.2 x i = false } = Fintype.card (Fin k → Fin m → Bool) :=
    Fintype.card_congr
      ⟨fun ⟨p, _⟩ => p.1,
       fun A => ⟨(A, fun i => vvDot (A i) x), fun i => by simp [vvEval]⟩,
       fun ⟨⟨A, b⟩, h⟩ => Subtype.ext <| Prod.ext rfl <| funext fun i => by
         have hi := h i; unfold vvEval at hi; cases vvDot (A i) x <;> cases b i <;> simp_all,
       fun _ => rfl⟩
  rw [Fintype.card_subtype] at heq; rw [heq]; simp [Fintype.card_pi, ← Nat.pow_mul, Nat.mul_comm]

private theorem vvEval_count_two (k m : Nat) {x y : Fin m → Bool} (hxy : x ≠ y) :
    (Finset.univ.filter fun p : (Fin k → Fin m → Bool) × (Fin k → Bool) =>
      (∀ i : Fin k, vvEval p.1 p.2 x i = false) ∧
      (∀ i : Fin k, vvEval p.1 p.2 y i = false)).card = 2 ^ (k * (m - 1)) := by
  have hex : ∃ j₀ : Fin m, x j₀ ≠ y j₀ := by by_contra h; push Not at h; exact hxy (funext h)
  obtain ⟨j₀, hxny⟩ := hex
  let padRow (u : { j : Fin m // j ≠ j₀ } → Bool) (bit : Bool) : Fin m → Bool :=
    fun j => if h : j = j₀ then bit else u ⟨j, h⟩
  have hrest_pad : ∀ u bit v, vvRest (padRow u bit) v j₀ = vvRest (padRow u false) v j₀ := fun u _ v =>
    congrArg (fun s : Finset (Fin m) => decide (s.card % 2 = 1)) <| by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase]; by_cases hj : j = j₀ <;> simp [hj, padRow]
  have hrest_proj : ∀ f v, vvRest (padRow (fun j => f j.1) false) v j₀ = vvRest f v j₀ := fun f v =>
    congrArg (fun s : Finset (Fin m) => decide (s.card % 2 = 1)) <| by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase]; by_cases hj : j = j₀ <;> simp [hj, padRow]
  have hcard_sub : Fintype.card { j : Fin m // j ≠ j₀ } = m - 1 := by simp [Fintype.card_subtype_compl]
  have heq : Fintype.card { p : (Fin k → Fin m → Bool) × (Fin k → Bool) //
      (∀ i : Fin k, vvEval p.1 p.2 x i = false) ∧ (∀ i : Fin k, vvEval p.1 p.2 y i = false) } =
      Fintype.card (Fin k → { j : Fin m // j ≠ j₀ } → Bool) :=
    Fintype.card_congr
      ⟨fun ⟨p, _⟩ i j => p.1 i j.1,
       fun u =>
         let rx := fun i => vvRest (padRow (u i) false) x j₀
         let ry := fun i => vvRest (padRow (u i) false) y j₀
         ⟨(fun i => padRow (u i) (rx i != ry i), fun i => ((rx i != ry i) && x j₀) != rx i),
          ⟨fun i => by unfold vvEval; rw [vvDot_split _ _ j₀, hrest_pad]; simp [padRow, rx],
           fun i => by
            unfold vvEval; rw [vvDot_split _ _ j₀, hrest_pad]; dsimp only [padRow, rx, ry]
            cases hx : x j₀ <;> cases hy : y j₀ <;> simp_all;
              cases vvRest (padRow (u i) false) x j₀ <;> cases vvRest (padRow (u i) false) y j₀ <;> rfl⟩⟩,
       fun ⟨⟨A, b⟩, ⟨hx, hy⟩⟩ => Subtype.ext <| Prod.ext
         (funext fun i => funext fun j => by
           by_cases hj : j = j₀
           · have h1 := hx i; have h2 := hy i; unfold vvEval at h1 h2; dsimp only at h1 h2 ⊢
             rw [vvDot_split (A i) x j₀] at h1; rw [vvDot_split (A i) y j₀] at h2
             rw [hj, hrest_proj (A i) x, hrest_proj (A i) y]; dsimp only [padRow]; simp only [↓reduceDIte]
             cases hx0 : x j₀ <;> cases hy0 : y j₀ <;> simp_all; cases hAi : A i j₀ <;> cases bi : b i <;>
               cases rx : vvRest (A i) x j₀ <;> cases ry : vvRest (A i) y j₀ <;> simp_all
           · simp [padRow, hj])
         (funext fun i => by
           have h1 := hx i; have h2 := hy i; unfold vvEval at h1 h2; dsimp only at h1 h2 ⊢
           rw [vvDot_split (A i) x j₀] at h1; rw [vvDot_split (A i) y j₀] at h2
           rw [hrest_proj (A i) x, hrest_proj (A i) y]
           cases hx0 : x j₀ <;> cases hy0 : y j₀ <;> simp_all; cases hAi : A i j₀ <;> cases bi : b i <;>
             cases rx : vvRest (A i) x j₀ <;> cases ry : vvRest (A i) y j₀ <;> simp_all),
       fun u => funext fun i => funext fun ⟨j, hj⟩ => by simp [padRow, hj]⟩
  rw [Fintype.card_subtype] at heq; rw [heq]; simp [Fintype.card_pi, hcard_sub, ← Nat.pow_mul, Nat.mul_comm]

section
open Classical

/-- **Pure-`Nat` GF(2) Pairwise-Independent Valiant–Vazirani Isolation Lemma:**
for any nonempty set `S ⊆ {0, 1}^m`, there exists `k ≤ m + 1` such that at least `1 / 8` of
matrices `(A, b) ∈ GF(2)^{k × (m + 1)}` isolate a unique element of `S` (`∃! x ∈ S, A x = b`),
expressed cleanly as `2 ^ (k * m + k) ≤ 8 * |Isolated|`. -/
theorem valiant_vazirani_isolation {m : Nat} (S : Finset (Fin m → Bool)) (hS : S.Nonempty) :
    ∃ k ≤ m + 1, 2 ^ (k * m + k) ≤
      8 * (Finset.univ.filter fun p : (Fin k → Fin m → Bool) × (Fin k → Bool) =>
        ∃! x ∈ S, ∀ i : Fin k, vvEval p.1 p.2 x i = false).card := by
  classical
  by_cases hS1 : S.card = 1
  · obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hS1; refine ⟨0, by omega, ?_⟩
    have huniv : (Finset.univ.filter fun p : (Fin 0 → Fin m → Bool) × (Fin 0 → Bool) =>
        ∃! x ∈ ({x₀} : Finset (Fin m → Bool)), ∀ i : Fin 0, vvEval p.1 p.2 x i = false) = Finset.univ := by
      ext p; simp
    rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_pi]; simp
  · have hS2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hS; omega
    have hSm : S.card ≤ 2 ^ m := by
      calc S.card ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_le_univ S
        _ = 2 ^ m := by simp [Fintype.card_pi]
    have hm1 : 1 ≤ m := by
      by_contra h; have hm0 : m = 0 := by omega
      subst hm0; simp at hSm; omega
    let J := (Finset.Icc 1 m).filter fun j => S.card ≤ 2 ^ j
    have hmJ : m ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_refl m⟩, hSm⟩
    let j := J.min' ⟨m, hmJ⟩
    have hjMem := Finset.mem_filter.mp (Finset.min'_mem J ⟨m, hmJ⟩)
    have hjIcc := Finset.mem_Icc.mp hjMem.1
    have hj_lo : 2 ^ (j - 1) < S.card := by
      by_cases hj1 : j = 1
      · rw [hj1]; simp; omega
      · by_contra hle; push Not at hle
        have hmem1 : j - 1 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
        have := Finset.min'_le J (j - 1) hmem1; omega
    refine ⟨j + 1, by omega, ?_⟩
    set k := j + 1
    let Good (x : Fin m → Bool) := Finset.univ.filter fun p : (Fin k → Fin m → Bool) × (Fin k → Bool) =>
      ∀ i : Fin k, vvEval p.1 p.2 x i = false
    let U (x : Fin m → Bool) := Good x \ (S.erase x).biUnion fun y => Good x ∩ Good y
    let Iso := Finset.univ.filter fun p : (Fin k → Fin m → Bool) × (Fin k → Bool) =>
      ∃! x ∈ S, ∀ i : Fin k, vvEval p.1 p.2 x i = false
    have hU_sub : ∀ x ∈ S, U x ⊆ Iso := fun x hx p hp => by
      simp only [U, Good, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter, not_exists, not_and] at hp
      simp only [Iso, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, ⟨hx, hp.1⟩, fun y ⟨hyS, hy⟩ => by_contra fun hne => hp.2 y ⟨hne, hyS⟩ hp.1 hy⟩
    have hU_disj : Set.PairwiseDisjoint (↑S : Set (Fin m → Bool)) U := fun x _ y hy hxy =>
      Finset.disjoint_left.mpr fun p hpx hpy => by
        simp only [U, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter,
          not_exists, not_and] at hpx hpy
        exact hpx.2 y ⟨hxy.symm, Finset.mem_coe.mp hy⟩ hpx.1 hpy.1
    have hsum_le : ∑ x ∈ S, (U x).card ≤ Iso.card := by
      rw [← Finset.card_biUnion hU_disj]; exact Finset.card_le_card (Finset.biUnion_subset.mpr hU_sub)
    have hUx_lb : ∀ x ∈ S, (2 ^ k - (S.card - 1)) * 2 ^ (k * (m - 1)) ≤ (U x).card := fun x hx => by
      have hcov : Good x ⊆ U x ∪ (S.erase x).biUnion (fun y => Good x ∩ Good y) := by
        intro p hp; by_cases hpU : p ∈ U x; exact Finset.mem_union_left _ hpU
        simp only [U, Finset.mem_sdiff] at hpU; push Not at hpU
        exact Finset.mem_union_right _ (hpU hp)
      have hcard_cov := Nat.le_trans (Finset.card_le_card hcov)
        (Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hsum_inter : ∑ y ∈ S.erase x, (Good x ∩ Good y).card = (S.card - 1) * 2 ^ (k * (m - 1)) := by
        have hterm : ∀ y ∈ S.erase x, (Good x ∩ Good y).card = 2 ^ (k * (m - 1)) := fun y hy => by
          rw [show Good x ∩ Good y = Finset.univ.filter fun p : (Fin k → Fin m → Bool) × (Fin k → Bool) =>
              (∀ i, vvEval p.1 p.2 x i = false) ∧ (∀ i, vvEval p.1 p.2 y i = false) by
            ext p; simp [Good, Finset.mem_inter]]
          exact vvEval_count_two k m (Finset.mem_erase.mp hy).1.symm
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
      have hGx : (Good x).card = 2 ^ k * 2 ^ (k * (m - 1)) := by
        rw [vvEval_count_one k m x]; conv_lhs => rw [show m = 1 + (m - 1) by omega, Nat.mul_add, Nat.mul_one]
        rw [Nat.pow_add]
      rw [hGx, hsum_inter] at hcard_cov; rw [Nat.sub_mul]
      exact Nat.sub_le_of_le_add hcard_cov
    have hmul_S : S.card * (2 ^ k - (S.card - 1)) * 2 ^ (k * (m - 1)) ≤ Iso.card := by
      have h1 := Finset.sum_le_sum hUx_lb; rw [Finset.sum_const, smul_eq_mul] at h1
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.le_trans h1 hsum_le
    have h8_lo : 2 ^ k * 2 ^ k ≤ 8 * (S.card * (2 ^ k - (S.card - 1))) := by
      have h4S : 2 ^ k ≤ 4 * S.card := by
        have hk2 : 2 ^ k = 4 * 2 ^ (j - 1) := by
          rw [show k = (j - 1) + 2 by omega, Nat.pow_add]; ring
        omega
      have h2U : 2 ^ k ≤ 2 * (2 ^ k - (S.card - 1)) := by
        have hpow : 2 ^ k = 2 * 2 ^ j := by rw [show k = j + 1 by rfl, Nat.pow_succ]; ring
        have hjle : S.card ≤ 2 ^ j := hjMem.2; omega
      calc 2 ^ k * 2 ^ k ≤ (4 * S.card) * (2 * (2 ^ k - (S.card - 1))) := Nat.mul_le_mul h4S h2U
        _ = 8 * (S.card * (2 ^ k - (S.card - 1))) := by ring
    calc 2 ^ (k * m + k) = 2 ^ (k + k + k * (m - 1)) := by
          congr 1; conv_lhs => rw [show m = 1 + (m - 1) by omega, Nat.mul_add, Nat.mul_one]
          omega
      _ = (2 ^ k * 2 ^ k) * 2 ^ (k * (m - 1)) := by rw [Nat.pow_add, Nat.pow_add]
      _ ≤ (8 * (S.card * (2 ^ k - (S.card - 1)))) * 2 ^ (k * (m - 1)) := Nat.mul_le_mul_right _ h8_lo
      _ = 8 * (S.card * (2 ^ k - (S.card - 1)) * 2 ^ (k * (m - 1))) := by ring
      _ ≤ 8 * Iso.card := Nat.mul_le_mul_left 8 hmul_S

end

/-- Prefix-parity language for CJSW '24 Theorem 5.8 (`⊕P`): on well-formed instances
`((x, pref), (T, rem))` (the `guardThresh` format, whose slot `T` is unused padding here), accepts iff
the number of suffixes `u ∈ {0,1}^m` (`m = |rem| / 3`) with `p(x, pref ++ u) = 1` is odd. -/
def parityPrefLang (p : OracleProg) (q : PolyBound) : Lang := fun z =>
  guardThresh q z && decide (countSuffix p (unpairWord (unpairWord z).1).1 (unpairWord (unpairWord z).1).2
    ((unpairWord (unpairWord z).2).2.length / 3) % 2 = 1)

/-- `parityPrefLang p q ∈ InParityP`: the counting machine guesses the `m` suffix bits and forces every
remaining padding coin to `true`, so its accepting-path count is exactly `countSuffix p x pref m`. -/
theorem parityPrefLang_inParityP (p : OracleProg) (hp : p.oracleFree = true) (q : PolyBound) :
    InParityP (parityPrefLang p q) := by
  obtain ⟨p', hp', ep'⟩ := polyTimeFn_comp ⟨p, hp, fun _ => rfl⟩ (polyTimeFn_pair
    (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
    (polyTimeFn_append (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst) polyTimeFn_snd))
  have hm := polyTimeFn_comp polyTimeFn_unaryDiv3
    (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst))
  have hMu := polyTimeFn_comp (polyTimeFn_polyBound_unary (PolyBound.linear 1)) polyTimeFn_fst
  have hg : PolyTimeFn (fun zr => [guardThresh q (unpairWord zr).1]) :=
    polyTimeFn_comp (polyTimeFn_guardThresh q) polyTimeFn_fst
  obtain ⟨pm, hpm, epm⟩ := polyTimeFn_boolComb (· && ·) hg (polyTimeFn_boolComb (· && ·)
    (polyTimeFn_compHeadOf hp' (polyTimeFn_pair (polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst)
      (polyTimeFn_takeLen polyTimeFn_snd hm)))
    (polyTimeFn_eq (polyTimeFn_dropLen polyTimeFn_snd hm) (polyTimeFn_dropLen hMu hm)))
  refine ⟨pm, PolyBound.linear 1, hpm, fun z => ?_⟩
  have hle : (unpairWord (unpairWord z).2).2.length / 3 ≤ (PolyBound.linear 1).eval z.length := by
    have := unpairWord_snd_length_le (unpairWord z).2; have := unpairWord_snd_length_le z
    have := PolyBound.le_linear_one z.length; omega
  cases hG : guardThresh q z
  · have hc0 : coinAgreeCount pm z ((PolyBound.linear 1).eval z.length) true = 0 := by
      unfold coinAgreeCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _; simp [epm, unpairWord_pairWord, hG]
    simp [parityPrefLang, hG, hc0]
  · have hcs : countSuffix p (unpairWord (unpairWord z).1).1 (unpairWord (unpairWord z).1).2
        ((unpairWord (unpairWord z).2).2.length / 3) =
        coinAgreeCount p' (unpairWord z).1 ((unpairWord (unpairWord z).2).2.length / 3) true := by
      unfold coinAgreeCount countSuffix; simp only [ep', unpairWord_pairWord]
    have hcnt : coinAgreeCount pm z ((PolyBound.linear 1).eval z.length) true =
        coinAgreeCount p' (unpairWord z).1 ((unpairWord (unpairWord z).2).2.length / 3) true := by
      rw [← card_pad_true_tail p' (unpairWord z).1 hle]; unfold coinAgreeCount; congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [epm, unpairWord_pairWord, hG, wordToBool_singleton, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
        unary, List.length_replicate, List.drop_replicate]
    simp only [parityPrefLang, hG, Bool.true_and, hcs, hcnt, decide_eq_true_eq]

/-- `parityPrefLang p q` is downward self-reducible: the suffix parity at `pref` is the XOR of the
suffix parities at `pref ++ [false]` and `pref ++ [true]`, each queried on a strictly shorter instance. -/
theorem parityPrefLang_isDSR (p : OracleProg) (hp : p.oracleFree = true) (q : PolyBound) :
    IsDownwardSelfReducible (parityPrefLang p q) := by
  obtain ⟨pG, hpG, epG⟩ := polyTimeFn_guardThresh q
  let hx := OracleProg.comp .fst .fst; let hpref := OracleProg.comp .snd .fst
  let hT := OracleProg.comp .fst .snd; let hrem := OracleProg.comp .snd .snd
  let remGe3 : OracleProg := .comp .notBit (.eqWord (.comp .tailWord (.comp .tailWord hrem)) (.const []))
  let leafRes : OracleProg := .comp .headBit (.comp p (.pair hx hpref))
  let child (bit : Bool) : OracleProg := .pair (.pair hx (.append hpref (.const [bit])))
    (.pair (.comp .tailWord hT) (.comp .tailWord (.comp .tailWord (.comp .tailWord hrem))))
  let xorRes : OracleProg := .ite (.comp .oracle (child false))
    (.comp .notBit (.comp .oracle (child true))) (.comp .oracle (child true))
  let D := OracleProg.ite pG (.ite remGe3 xorRes leafRes) (.const [false])
  have hleaf_free : leafRes.oracleFree = true := by simp [leafRes, hx, hpref, hp, OracleProg.oracleFree]
  have hrem_free : remGe3.oracleFree = true := by simp [remGe3, hrem, OracleProg.oracleFree]
  have hchild_q : ∀ (O : Lang) (bit : Bool) (z : Word), (child bit).queries O z = [] := fun O bit z =>
    oracleFree_queries_eq_nil _ (by simp [child, hx, hpref, hT, hrem, OracleProg.oracleFree]) O z
  have hchild_ev : ∀ (O : Lang) (bit : Bool) (z : Word), (child bit).eval O z =
      pairWord (pairWord (unpairWord (unpairWord z).1).1 ((unpairWord (unpairWord z).1).2 ++ [bit]))
        (pairWord (unpairWord (unpairWord z).2).1.tail (unpairWord (unpairWord z).2).2.tail.tail.tail) :=
    fun _ _ _ => rfl
  have hrem_ev : ∀ O z, wordToBool (remGe3.eval O z) =
      decide (3 ≤ (unpairWord (unpairWord z).2).2.length) := fun O z => by
    simp only [remGe3, hrem, OracleProg.eval, wordToBool_singleton]
    rcases (unpairWord (unpairWord z).2).2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
  have hG_ev : ∀ O z, wordToBool (pG.eval O z) = guardThresh q z := fun O z => by
    simp only [OracleProg.eval_oracleFree_eq hpG O emptyOracle, epG z, wordToBool_singleton]
  have hD_ev : ∀ (O : Lang) (z : Word), D.eval O z = if guardThresh q z = true then
      (if decide (3 ≤ (unpairWord (unpairWord z).2).2.length) = true then xorRes.eval O z
        else leafRes.eval O z) else [false] := fun O z => by
    rw [← hG_ev O z, ← hrem_ev O z]; rfl
  have hleaf_ev : ∀ (O : Lang) (z : Word), leafRes.eval O z = [wordToBool (p.eval emptyOracle
      (pairWord (unpairWord (unpairWord z).1).1 (unpairWord (unpairWord z).1).2))] := fun O z => by
    rw [← OracleProg.eval_oracleFree_eq hp O emptyOracle]; rfl
  have hxor_ev : ∀ (O : Lang) (z : Word), wordToBool (xorRes.eval O z) =
      (O ((child false).eval O z) != O ((child true).eval O z)) := fun O z => by
    change wordToBool (if wordToBool [O ((child false).eval O z)] = true then
      [!wordToBool [O ((child true).eval O z)]] else [O ((child true).eval O z)]) = _
    cases O ((child false).eval O z) <;> cases O ((child true).eval O z) <;> rfl
  refine ⟨D, fun O z q' hq' => ?_, fun z => ?_⟩
  · have hq_D : D.queries O z = if guardThresh q z = true then
        if decide (3 ≤ (unpairWord (unpairWord z).2).2.length) = true then
          [(child false).eval O z, (child true).eval O z] else [] else [] := by
      simp only [D, OracleProg.queries, oracleFree_queries_eq_nil pG hpG, hG_ev, List.nil_append]
      cases guardThresh q z
      · rfl
      · simp only [↓reduceIte, oracleFree_queries_eq_nil remGe3 hrem_free, hrem_ev, List.nil_append]
        cases decide (3 ≤ (unpairWord (unpairWord z).2).2.length)
        · simp only [↓reduceIte, Bool.false_eq_true, oracleFree_queries_eq_nil leafRes hleaf_free]
        · simp only [xorRes, ↓reduceIte, OracleProg.queries, hchild_q, List.nil_append, List.append_nil,
            ite_self, List.cons_append]
    rw [hq_D] at hq'; split_ifs at hq' with hG h3
    · have hG' := hG; simp only [guardThresh, Bool.and_eq_true, beq_iff_eq] at hG'
      obtain ⟨⟨⟨hz_eq, _⟩, hTlen⟩, _⟩ := hG'
      have h3le : 3 ≤ (unpairWord (unpairWord z).2).2.length := by simpa using h3
      have hlen_z : z.length = 2 * (2 * (unpairWord (unpairWord z).1).1.length +
          (unpairWord (unpairWord z).1).2.length + 2) + (2 * (unpairWord (unpairWord z).2).1.length +
          (unpairWord (unpairWord z).2).2.length + 2) + 2 := by
        conv_lhs => rw [hz_eq]; simp only [pairWord_length]
      have hfrom : ∀ bit, ((child bit).eval O z).length < z.length := fun bit => by
        rw [hchild_ev, hlen_z]
        simp only [pairWord_length, List.length_append, List.length_singleton, List.length_tail]; omega
      rcases List.mem_cons.mp hq' with rfl | hq1
      · exact hfrom false
      · rw [List.mem_singleton.mp hq1]; exact hfrom true
    all_goals cases hq'
  · rw [hD_ev]
    cases hG : guardThresh q z with
    | false => rw [show parityPrefLang p q z = false by simp only [parityPrefLang, hG, Bool.false_and]]; rfl
    | true =>
        simp only [↓reduceIte]; have hG' := hG; simp only [guardThresh, Bool.and_eq_true, beq_iff_eq] at hG'
        obtain ⟨⟨⟨hz_eq, hpmq⟩, hTlen⟩, hrem_eq⟩ := hG'
        obtain ⟨x, pref, T, rem, rfl⟩ : ∃ x pref T rem, z = pairWord (pairWord x pref) (pairWord T rem) :=
          ⟨_, _, _, _, hz_eq⟩
        simp only [unpairWord_pairWord] at hpmq hTlen hrem_eq ⊢
        obtain ⟨m, rfl⟩ : ∃ m, rem = unary (3 * m) := ⟨_, hrem_eq⟩
        have hdiv : (unary (3 * m)).length / 3 = m := by rw [unary_length]; omega
        rw [hdiv] at hpmq hTlen
        rw [show parityPrefLang p q (pairWord (pairWord x pref) (pairWord T (unary (3 * m)))) =
          decide (countSuffix p x pref m % 2 = 1) by
            simp only [parityPrefLang, hG, Bool.true_and, unpairWord_pairWord, hdiv]]
        cases m with
        | zero =>
            have h0 : decide (3 ≤ (unary (3 * 0)).length) = false := by decide
            simp only [h0, Bool.false_eq_true, ↓reduceIte]; rw [hleaf_ev, countSuffix_zero]
            simp only [unpairWord_pairWord, wordToBool_singleton]
            cases wordToBool (p.eval emptyOracle (pairWord x pref)) <;> rfl
        | succ m' =>
            have hr3 : (unary (3 * (m' + 1))).tail.tail.tail = unary (3 * m') := by
              rw [show 3 * (m' + 1) = (3 * m').succ.succ.succ by omega]; rfl
            have hMc : ∀ bit, parityPrefLang p q ((child bit).eval (parityPrefLang p q)
                (pairWord (pairWord x pref) (pairWord T (unary (3 * (m' + 1)))))) =
                decide (countSuffix p x (pref ++ [bit]) m' % 2 = 1) := fun bit => by
              have hgc : guardThresh q (pairWord (pairWord x (pref ++ [bit]))
                  (pairWord T.tail (unary (3 * m')))) = true := by
                rw [guardThresh]; simp only [unpairWord_pairWord, Bool.and_eq_true, beq_iff_eq, List.length_append,
                  List.length_singleton, List.length_tail, unary_length, show 3 * m' / 3 = m' by omega,
                  beq_self_eq_true, true_and, and_true]
                constructor <;> omega
              rw [hchild_ev]; simp only [unpairWord_pairWord, hr3, parityPrefLang, hgc, Bool.true_and,
                unary_length, show 3 * m' / 3 = m' by omega]
            have h3 : decide (3 ≤ (unary (3 * (m' + 1))).length) = true := by
              rw [unary_length]; exact decide_eq_true (by omega)
            simp only [h3, ↓reduceIte]; rw [hxor_ev, hMc, hMc, countSuffix_succ]; symm
            by_cases ha : countSuffix p x (pref ++ [false]) m' % 2 = 1 <;>
              by_cases hb : countSuffix p x (pref ++ [true]) m' % 2 = 1 <;> simp [ha, hb] <;> omega

/-- Every `M ∈ InParityP` (odd acceptance count of `p` over `q(|x|)` coins) reduces to
`parityPrefLang p q` via the empty prefix. -/
theorem inParityP_red_parityPrefLang {M : Lang} (p : OracleProg) (q : PolyBound)
    (hspec : ∀ x : Word, M x = true ↔ coinAgreeCount p x (q.eval x.length) true % 2 = 1) :
    PolyManyOneRed M (parityPrefLang p q) := by
  let f : Word → Word := fun x =>
    pairWord (pairWord x []) (pairWord (unary (q.eval x.length + 1)) (unary (3 * q.eval x.length)))
  have hf : PolyTimeFn f := by
    have hm := polyTimeFn_polyBound_unary q
    obtain ⟨pf, hpf, epf⟩ := polyTimeFn_pair (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const []))
      (polyTimeFn_pair (polyTimeFn_comp (polyTimeFn_consBit true) hm)
        (polyTimeFn_append (polyTimeFn_append hm hm) hm))
    refine ⟨pf, hpf, fun x => ?_⟩; rw [epf x]; dsimp only [f, id_eq]
    rw [show unary (q.eval x.length) ++ unary (q.eval x.length) ++ unary (q.eval x.length) =
      unary (3 * q.eval x.length) by simp only [unary, ← List.replicate_add]; congr 1; omega]; rfl
  refine ⟨f, hf, fun x => Bool.eq_iff_iff.mpr ?_⟩
  have hguard : guardThresh q (f x) = true := by
    simp only [f, guardThresh, unpairWord_pairWord, List.length_nil, Nat.zero_add, unary_length, beq_self_eq_true,
      Bool.true_and]
    rw [show 3 * q.eval x.length / 3 = q.eval x.length by omega]; simp
  have hcnt : countSuffix p x [] (q.eval x.length) = coinAgreeCount p x (q.eval x.length) true := rfl
  simp only [parityPrefLang, f, hguard, Bool.true_and, unpairWord_pairWord, unary_length, decide_eq_true_eq]
  rw [show 3 * q.eval x.length / 3 = q.eval x.length by omega, hcnt]; exact hspec x

/-- **CJSW '24 Theorem 5.8 (`⊕P`), exact-refuter form under `NP ⊆ ⊕P` or `Σ₂^P ⊆ ⊕P`:**
for every paddable `⊕P`-complete language `L`:
1. if `InNP ⊆ InParityP`, then for `rc ∈ {P, ZPP}`, `⊕P ⊈ classOfRefuter rc` yields
   `ConstructiveSeparation rc L (classOfRefuter rc)`;
2. if `InSigmaK 2 ⊆ InParityP`, then `⊕P ⊈ BPP` yields `ConstructiveSeparation .BPP L InBPP`;
3. if `InNP ⊆ InParityP` and `InBPP ⊆ InNP`, then `⊕P ⊈ BPP` yields `ConstructiveSeparation .BPP L InBPP`.

The containment hypotheses stand in for the randomized Valiant–Vazirani search of the original proof
sketch. The unconditional `BPP`-constructive separation stated in the paper is **not** derived here;
`valiant_vazirani_isolation` supplies only the combinatorial core of that argument. -/
theorem cjsw24_thm58_parityP_constructive_sep {L : Lang} (hpad : IsPaddable L)
    (hcomp : IsCompleteIn InParityP L) :
    ((∀ Q, InNP Q → InParityP Q) → ∀ rc : RefuterClass, rc ≠ .BPP →
      (∃ M : Lang, InParityP M ∧ ¬ classOfRefuter rc M) → ConstructiveSeparation rc L (classOfRefuter rc)) ∧
    ((∀ Q, InSigmaK 2 Q → InParityP Q) → (∃ M : Lang, InParityP M ∧ ¬ InBPP M) →
      ConstructiveSeparation .BPP L InBPP) ∧
    ((∀ Q, InNP Q → InParityP Q) → (∀ Q, InBPP Q → InNP Q) → (∃ M : Lang, InParityP M ∧ ¬ InBPP M) →
      ConstructiveSeparation .BPP L InBPP) := by
  have key : ∀ {M : Lang}, InParityP M → ∃ M' : Lang, InParityP M' ∧ IsDownwardSelfReducible M' ∧
      PolyManyOneRed M M' := fun ⟨p, q, hp, hspec⟩ => ⟨parityPrefLang p q, parityPrefLang_inParityP p hp q,
    parityPrefLang_isDSR p hp q, inParityP_red_parityPrefLang p q hspec⟩
  refine ⟨fun hNP rc hne ⟨M, hM, hnot⟩ => ?_, fun hS2 ⟨M, hM, hnot⟩ => ?_, fun hNP hBN ⟨M, hM, hnot⟩ => ?_⟩
  · obtain ⟨M', hM', hDSR, hred⟩ := key hM
    exact (cjsw24_thm55_dsr_constructive_sep hpad hcomp hM' hDSR).1 hNP rc hne
      (fun h => hnot (classOfRefuter_red_closed rc hred h))
  · obtain ⟨M', hM', hDSR, hred⟩ := key hM
    exact (cjsw24_thm55_dsr_constructive_sep hpad hcomp hM' hDSR).2.1 hS2 (fun h => hnot (inBPP_red_closed hred h))
  · obtain ⟨M', hM', hDSR, hred⟩ := key hM
    exact (cjsw24_thm55_dsr_constructive_sep hpad hcomp hM' hDSR).2.2 hNP hBN
      (fun h => hnot (inBPP_red_closed hred h))

/-! ## Section 5: Unified CJSW '24 Theorem 1.2 -/

/-- **CJSW '24 Theorem 1.2 (most conjectured separations are constructive), as formalized:**
let `rc ∈ {P, ZPP, BPP}`, `C = classOfRefuter rc`, and let `L` be paddable.
1. For `D ∈ {PSPACE, EXP, NEXP, EXP^{NP}, PP}`, for `D = Σ_k^P` with `k ≥ 2`, and for `D = NP` (the
   latter when `rc ≠ BPP` or `InBPP ⊆ InNP`): if `L` is `D`-complete and `D ⊈ C`, then there is an exact
   `rc`-constructive separation `ConstructiveSeparation rc L C`.
2. For `D = ⊕P`: the exact-refuter form `cjsw24_thm58_parityP_constructive_sep` under `NP ⊆ ⊕P` or
   `Σ₂^P ⊆ ⊕P`.

Two cases of the original statement are therefore covered only conditionally: `NP` versus `BPP` (extra
hypothesis `InBPP ⊆ InNP`) and `⊕P` (the unconditional randomized `BPP`-refuter is not derived). -/
theorem cjsw24_thm12_separations_are_constructive (rc : RefuterClass) {L : Lang} (hpad : IsPaddable L) :
    (∀ D : ComplexityClass, (D = InPSPACE ∨ D = InEXP ∨ D = InNEXP ∨ D = InEXPWithNP ∨ D = InPP ∨
        (∃ k, 2 ≤ k ∧ D = InSigmaK k) ∨ (D = InNP ∧ (rc ≠ .BPP ∨ ∀ Q, InBPP Q → InNP Q))) →
      IsCompleteIn D L → (∃ M : Lang, D M ∧ ¬ classOfRefuter rc M) →
      ConstructiveSeparation rc L (classOfRefuter rc)) ∧
    (∀ hcomp : IsCompleteIn InParityP L, type_of% (cjsw24_thm58_parityP_constructive_sep hpad hcomp)) := by
  refine ⟨fun D hD hcomp hsep => ?_, fun hcomp => cjsw24_thm58_parityP_constructive_sep hpad hcomp⟩
  rcases hD with rfl | rfl | rfl | rfl | rfl | ⟨k, hk, rfl⟩ | ⟨rfl, hrc⟩
  · exact (cjsw24_cor54_constructive_sep rc).1 hpad hcomp hsep
  · exact (cjsw24_cor54_constructive_sep rc).2.1 hpad hcomp hsep
  · exact (cjsw24_cor54_constructive_sep rc).2.2.1 hpad hcomp hsep
  · exact (cjsw24_cor54_constructive_sep rc).2.2.2 hpad hcomp hsep
  · exact cjsw24_thm57_pp_constructive_sep rc hpad hcomp hsep
  · by_cases hB : rc = .BPP
    · subst hB; exact cjsw24_cor56_ph_constructive_sep.2.1 k hk hpad hcomp hsep
    · exact cjsw24_cor56_ph_constructive_sep.1 k (by omega) rc hB hpad hcomp hsep
  · by_cases hB : rc = .BPP
    · subst hB
      exact cjsw24_cor56_ph_constructive_sep.2.2 (hrc.resolve_left (fun h => h rfl)) hpad hcomp hsep
    · exact cjsw24_cor56_ph_constructive_sep.1 1 (by omega) rc hB hpad hcomp hsep

end PNP.CountingAndParityConstructiveSepTheorem
