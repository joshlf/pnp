/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ogihara95FrontierPruningCore

/-!
# Ogihara (1995): `c log n` Collapse, Unconditional `NP` Collapse, Corollaries, & Sharpness

This module establishes the three flagship theorems of Mitsunori Ogihara,
*"Polynomial-Time Membership Comparable Sets"*, *SIAM Journal on Computing*,
Vol. 24, Issue 5, pp. 1068–1081 (1995), `doi:10.1137/s0097539793258131`:

1. **Flagship Theorem 1 (`SAT ∈ P-mc(c log n) ⇒ SAT ∈ P` and `NP ⊆ P-mc(c log n) ⇒ P = NP`):**
   - `ogihara95_sat_pmc_clog_implies_inP` and `ogihara95_sat_pmc_clog_implies_manyOne_inP`:
     for every pair of positive naturals `0 < a < b` (`c = a / b < 1`), if `satLang` is
     `(a · ⌊log₂ N⌋ / b)`-membership comparable, then `satLang ∈ InP` and every language
     polynomial-time many-one reducible to `satLang` belongs to `InP`.
   - `ogihara95_np_subset_pmc_clog_implies_p_eq_np`: directly via witness-prefix
     disjunctive self-reducibility on concrete clocked `WordProg` verifiers, if EVERY
     language in `InNP` belongs to `InPMc (fun N => a * Nat.log 2 N / b)` for any
     `0 < a < b`, then `∀ L, InNP L → InP L` (`P = NP`).

2. **Flagship Theorem 2 (Constant-`k`, Selman 1979 `P`-Selective, & Beigel Cheatable Corollaries):**
   - `ogihara95_sat_pmc_const_implies_p_eq_np`: for every constant `k ≥ 1`,
     `InPMc (fun _ => k) satLang` implies `InP satLang` and `∀ L, ManyOneReduces L satLang → InP L`.
   - `ogihara95_selman79_recovery`: Selman's (1979) theorem `InPSelective satLang → InP satLang`
     recovered as the `k = 2` special case.
   - `ogihara95_cheatable_recovery`: `∀ k, InPCheatable k satLang → InP satLang` recovered via
     `2 ^ k`-membership comparability.
   - Contrapositive lower bounds: `¬ InP satLang → ∀ a b, 0 < a → a < b → ¬ InPMc ... satLang`
     and `(∃ L, InNP L ∧ ¬ InP L) → ∀ a b, 0 < a → a < b → ∃ L, InNP L ∧ ¬ InPMc ... L`.

3. **Flagship Theorem 3 (Sharpness & Kernel-Checked `decide` Witnesses):**
   - `ogihara95_c_eq_1_padding_fails`: proves why `c = 1` (`k = ⌊log₂ N⌋`) breaks the
     binary-disjunction padding budget for every `N ≥ 1` and `n ≥ 4` (and for encoded
     disjunctions at every `n ≥ 1`), establishing `c < 1` as the exact threshold of the
     binary-disjunction padding method.
   - `zero_vector_forces_sat_witness`: concrete `k = 2` witness proving that forbidding the
     all-zero vector `b = (false, false)` cannot safely drop `F 0` without halting and
     accepting.
   - Exhaustive kernel-checked `decide` witnesses for `k = 2` (all `16` truth vectors),
     `k = 3` (all `256` truth vectors), and concrete `3`-variable `SAT` and `UNSAT`
     instances evaluated end-to-end through `ogihara95_sat_decider`.
-/

namespace PNP.Ogihara95CLogCollapseAndSharpnessTheorem

open PNP.Ogihara95MembershipCompCore
open PNP.Ogihara95FrontierPruningCore

/-! ## Section 1: Flagship Theorem 1 (`SAT ∈ P-mc(c log n) ⇒ SAT ∈ P` & Many-One Closure) -/

/-- **Flagship Theorem 1a (`ogihara95_sat_pmc_clog_implies_inP`):**
For every pair of positive naturals `0 < a < b` (`c = a / b < 1`), if concrete `CNF-SAT`
(`satLang`) is polynomial-time `(a · ⌊log₂ N⌋ / b)`-membership comparable, then
`satLang ∈ InP`. -/
theorem ogihara95_sat_pmc_clog_implies_inP {a b : Nat} (ha : 0 < a) (hab : a < b)
    (hpmc : InPMc (fun N => a * Nat.log 2 N / b) satLang) :
    InP satLang :=
  ogihara95_sat_inP_of_pmc_clog ha hab hpmc

/-- **Flagship Theorem 1b (`ogihara95_sat_pmc_clog_implies_manyOne_inP`):**
For every `0 < a < b`, `satLang ∈ InPMc (fun N => a * Nat.log 2 N / b)` implies both
`InP satLang` and `InP L` for every language `L` polynomial-time many-one reducible to
`satLang`. -/
theorem ogihara95_sat_pmc_clog_implies_manyOne_inP {a b : Nat} (ha : 0 < a) (hab : a < b)
    (hpmc : InPMc (fun N => a * Nat.log 2 N / b) satLang) :
    InP satLang ∧ ∀ L : Word → Bool, ManyOneReduces L satLang → InP L := by
  have hsat : InP satLang := ogihara95_sat_inP_of_pmc_clog ha hab hpmc
  exact ⟨hsat, fun L hred => manyOne_inP_of_inP hred hsat⟩

/-! ## Section 2: Flagship Theorem 2 (Constant-`k`, Selman 1979, Cheatable, & Lower Bounds) -/

/-- Quadratic padding parameter `N_const(k, n) = 32 · 2 ^ k · (k + 1) · (n + 4) ^ 2`
for constant `k`-membership comparability. -/
def ogiharaConstPadN (k n : Nat) : Nat :=
  32 * 2 ^ k * (k + 1) * (n + 4) ^ 2

/-- `WordProg` computing `unaryWord (ogiharaConstPadN k x.length)` for a fixed constant `k`. -/
def progOgiharaConstPadN (k : Nat) : WordProg :=
  progUnaryMul (.const (unaryWord (32 * 2 ^ k * (k + 1))))
    (progUnaryPow 2 (.append (.const (unaryWord 4)) (progUnaryLen .id)))

/-- Exact semantics of `progOgiharaConstPadN`. -/
@[simp] theorem run_progOgiharaConstPadN (k : Nat) (x : Word) :
    (progOgiharaConstPadN k).run x = unaryWord (ogiharaConstPadN k x.length) := by
  simp only [progOgiharaConstPadN, ogiharaConstPadN]
  have h1 : (WordProg.append (.const (unaryWord 4)) (progUnaryLen .id)).run x =
      unaryWord (x.length + 4) := by
    simp [Nat.add_comm]
  exact run_progUnaryMul_unary (run_const _ x) (run_progUnaryPow_unary h1 2)

/-- `progOgiharaConstPadN k` runs in polynomial time for every constant `k`. -/
theorem hasPolyTime_progOgiharaConstPadN (k : Nat) : HasPolyTime (progOgiharaConstPadN k) :=
  hasPolyTime_progUnaryMul (hasPolyTime_const _)
    (hasPolyTime_progUnaryPow
      (hasPolyTime_append (hasPolyTime_const _) (hasPolyTime_progUnaryLen hasPolyTime_id)) 2)

/-- Concrete clocked `WordProg` deciding `satLang` from any constant-`k` comparator `f`. -/
def progOgiharaConstSatDecider (k : Nat) (f : WordProg) : WordProg :=
  let nP := progOgiharaConstPadN k
  let kP := WordProg.const (unaryWord k)
  let p2P := WordProg.const (unaryWord (2 ^ k))
  let capP := progUnaryMul (.append nP nP) (.append (.const [true, true]) (progUnaryLen .id))
  let stepRaw : WordProg :=
    .cond (.comp .fst iterAcc) iterAcc
      (.comp (progPruneFrontier nP kP p2P f)
        (.pair (progExpandFrontier (progUnaryToBin iterIdx) (.comp .snd iterAcc)) iterOrig))
  let stepGuarded : WordProg :=
    .cond (progUnaryLe (.comp .snd stepRaw) (.comp capP iterOrig)) stepRaw
      (.const (pairWord [false] []))
  let finalSt : WordProg := .iter .fst (.pair (.const [false]) (.pair .id (.const []))) stepGuarded
  let evalBase : WordProg := progAnyList (.comp .snd finalSt) (.comp .isEmpty (.comp .snd .fst))
  .cond progIsValidCNF
    (.cond (.comp .fst finalSt) (.const [true]) evalBase)
    (.const [false])

private theorem progPruneFrontier_const_iter_inv (nP kP p2P f : WordProg) (z : Word) (s : Nat) :
    let res := iterState (.comp (progPruneStep nP kP p2P f)
      (.pair iterAcc (.comp .snd iterOrig))) z (pairWord [false] (fstWord z)) s
    (fstWord res).length ≤ 1 ∧ isPairWord res = true := by
  induction s with
  | zero => simp [iterState]
  | succ s ih =>
      rw [iterState]
      generalize iterState (.comp (progPruneStep nP kP p2P f)
        (.pair iterAcc (.comp .snd iterOrig))) z (pairWord [false] (fstWord z)) s = prev at ih ⊢
      simp only [run_comp, run_pair, iterAcc, iterOrig, run_fst, run_snd, fstWord_pairWord,
        sndWord_pairWord]
      simp only [progPruneStep, run_cond, run_progUnaryLe, run_progListLen, run_comp, run_fst,
        run_snd, run_const, run_pair, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      split
      · exact ih
      · split
        · split <;> simp [isPairWord_pairWord]
        · exact ih

/-- `progOgiharaConstSatDecider k f` runs in polynomial time for any constant `k` and poly-time `f`. -/
theorem hasPolyTime_progOgiharaConstSatDecider (k : Nat) {f : WordProg} (hf : HasPolyTime f) :
    HasPolyTime (progOgiharaConstSatDecider k f) := by
  let nP := progOgiharaConstPadN k
  let kP := WordProg.const (unaryWord k)
  let p2P := WordProg.const (unaryWord (2 ^ k))
  let capP := progUnaryMul (.append nP nP) (.append (.const [true, true]) (progUnaryLen .id))
  have hn : HasPolyTime nP := hasPolyTime_progOgiharaConstPadN k
  have hcap : HasPolyTime capP :=
    hasPolyTime_progUnaryMul (hasPolyTime_append hn hn)
      (hasPolyTime_append (hasPolyTime_const _) (hasPolyTime_progUnaryLen hasPolyTime_id))
  have hpf := hasPolyTime_progPruneFrontier hn (hasPolyTime_const (unaryWord k))
    (hasPolyTime_const (unaryWord (2 ^ k))) hf
  have hexp := hasPolyTime_progExpandFrontier (hasPolyTime_progUnaryToBin hasPolyTime_iterIdx)
    (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)
  let stepRaw : WordProg :=
    .cond (.comp .fst iterAcc) iterAcc
      (.comp (progPruneFrontier nP kP p2P f)
        (.pair (progExpandFrontier (progUnaryToBin iterIdx) (.comp .snd iterAcc)) iterOrig))
  let stepGuarded : WordProg :=
    .cond (progUnaryLe (.comp .snd stepRaw) (.comp capP iterOrig)) stepRaw
      (.const (pairWord [false] []))
  have hraw : HasPolyTime stepRaw :=
    hasPolyTime_cond (hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc)
      hasPolyTime_iterAcc (hasPolyTime_comp hpf (hasPolyTime_pair hexp hasPolyTime_iterOrig))
  have hguard : HasPolyTime stepGuarded :=
    hasPolyTime_cond (hasPolyTime_progUnaryLe (hasPolyTime_comp hasPolyTime_snd hraw)
      (hasPolyTime_comp hcap hasPolyTime_iterOrig)) hraw (hasPolyTime_const (pairWord [false] []))
  have hinit : HasPolyTime (.pair (.const [false]) (.pair .id (.const []))) :=
    hasPolyTime_pair (hasPolyTime_const [false]) (hasPolyTime_pair hasPolyTime_id (hasPolyTime_const []))
  rcases hcap.output_poly with ⟨Ocap, hOcap⟩
  have hfinal : HasPolyTime (.iter .fst (.pair (.const [false]) (.pair .id (.const []))) stepGuarded) := by
    have hinv : ∀ (x : Word) (t : Nat),
        let res := iterState stepGuarded x (pairWord [false] (pairWord x [])) t
        (fstWord res).length ≤ 1 ∧ (sndWord res).length ≤ max (2 * x.length + 2) (capP.run x).length ∧
          isPairWord res = true := by
      intro x t
      induction t with
      | zero => simp [iterState, pairWord_length]
      | succ t ih =>
          rw [iterState]
          generalize iterState stepGuarded x (pairWord [false] (pairWord x [])) t = prev at ih ⊢
          simp only [stepGuarded, run_cond, run_progUnaryLe, run_comp, run_snd, run_const,
            iterOrig, sndWord_pairWord, List.headD_cons]
          by_cases hle : (sndWord (stepRaw.run (pairWord (unaryWord t) (pairWord prev x)))).length ≤
              (capP.run x).length
          · simp only [decide_eq_true hle, ↓reduceIte]
            have hraw_inv :
                (fstWord (stepRaw.run (pairWord (unaryWord t) (pairWord prev x)))).length ≤ 1 ∧
                isPairWord (stepRaw.run (pairWord (unaryWord t) (pairWord prev x))) = true := by
              simp only [stepRaw, run_cond, run_comp, run_fst, run_snd, iterAcc, iterOrig,
                fstWord_pairWord, sndWord_pairWord]
              split
              · exact ⟨ih.1, ih.2.2⟩
              · simp only [progPruneFrontier, run_iter, run_pair, run_const, run_fst]
                exact progPruneFrontier_const_iter_inv nP kP p2P f _ _
            exact ⟨hraw_inv.1, Nat.le_trans hle (Nat.le_max_right _ _), hraw_inv.2⟩
          · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
              sndWord_pairWord, isPairWord_pairWord, List.length_singleton, List.length_nil]
            exact ⟨Nat.le_refl 1, Nat.zero_le _, trivial⟩
    refine hasPolyTime_iter hasPolyTime_fst hinit hguard
      ⟨((PolyBound.linear 2).add Ocap).add (PolyBound.const 6), fun x t _ => ?_⟩
    simp only [run_pair, run_const, run_id]
    let res := iterState stepGuarded x (pairWord [false] (pairWord x [])) t
    have hr := hinv x t
    have heq : res = pairWord (fstWord res) (sndWord res) := eq_pairWord_of_isPairWord hr.2.2
    have hlen : res.length = 2 * (fstWord res).length + (sndWord res).length + 2 := by
      rw [← pairWord_length (fstWord res) (sndWord res), ← heq]
    have h1 := hOcap x
    have ha := (PolyBound.linear 2).eval_add_le Ocap x.length
    have hb2 := ((PolyBound.linear 2).add Ocap).eval_add_le (PolyBound.const 6) x.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha hb2
    have hr1 : (fstWord res).length ≤ 1 := hr.1
    have hr2 : (sndWord res).length ≤ max (2 * x.length + 2) (capP.run x).length := hr.2.1
    change res.length ≤ _
    omega
  exact hasPolyTime_cond hasPolyTime_progIsValidCNF
    (hasPolyTime_cond (hasPolyTime_comp hasPolyTime_fst hfinal) (hasPolyTime_const [true])
      (hasPolyTime_progAnyList (hasPolyTime_comp hasPolyTime_snd hfinal)
        (hasPolyTime_comp hasPolyTime_isEmpty (hasPolyTime_comp hasPolyTime_snd hasPolyTime_fst))))
    (hasPolyTime_const [false])

/-- **Flagship Theorem 2a (`ogihara95_sat_pmc_const_implies_inP`):**
For every constant `k ≥ 1`, if `satLang` is polynomial-time `k`-membership comparable,
then `satLang ∈ InP`. -/
theorem ogihara95_sat_pmc_const_implies_inP {k : Nat} (hk : 1 ≤ k)
    (hpmc : InPMc (fun _ => k) satLang) :
    InP satLang := by
  rcases hpmc with ⟨f, hf, hfSpec⟩
  refine ⟨progOgiharaConstSatDecider k f, hasPolyTime_progOgiharaConstSatDecider k hf, fun x => ?_⟩
  by_cases hvalid : (progIsValidCNF.run x).headD false = true
  · have hsome := (run_progIsValidCNF_iff x).mp hvalid
    cases hdec : decodeCNF x with
    | none => simp [hdec] at hsome
    | some φ =>
        obtain ⟨hwf, henc⟩ := encodeCNF_of_decodeCNF hdec
        let N := ogiharaConstPadN k x.length
        have h2k_le_N : 2 ^ k ≤ N := by
          simp only [N, ogiharaConstPadN]
          have hpos : 1 ≤ 32 * (k + 1) * (x.length + 4) ^ 2 := by
            exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega))
          have hrearr : 32 * 2 ^ k * (k + 1) * (x.length + 4) ^ 2 =
              2 ^ k * (32 * (k + 1) * (x.length + 4) ^ 2) := by
            rw [Nat.mul_comm 32 (2 ^ k), Nat.mul_assoc (2 ^ k), Nat.mul_assoc (2 ^ k)]
          rw [hrearr]
          exact Nat.le_mul_of_pos_right (2 ^ k) hpos
        let cmp : (Fin k → CNFFormula) → (Fin k → Bool) := fun fs j =>
          (f.run (pairWord (unaryWord N)
            (encodeList (List.ofFn (fun r => encodeCNF (fs r)))))).getD j.val false
        have hcmp_valid : ValidComparator k
            (fun ψ => ψ.WellFormed = true ∧ (encodeCNF ψ).length ≤ (encodeCNF φ).length) cmp := by
          intro F hF
          have hlen_disj : ∀ j : Fin k, (encodeCNF (binaryDisj k F j)).length ≤ N := fun j =>
            encodeCNF_binaryDisj_length_le (k := k) (n := x.length)
              (fun i => ⟨(hF i).1, henc ▸ (hF i).2⟩) j
          have htuple := InPMc.applyTuple hfSpec N
            (fun j : Fin k => encodeCNF (binaryDisj k F j)) hlen_disj
          have hex : ∃ j : Fin k, satLang (encodeCNF (binaryDisj k F j)) ≠ cmp (binaryDisj k F) j := by
            by_contra hall
            apply htuple
            funext j
            by_contra hne
            exact hall ⟨j, hne⟩
          rcases hex with ⟨j, hj⟩
          refine ⟨j, fun hiff => hj ?_⟩
          have hwj := binaryDisj_wellFormed (fun i => (hF i).1) j
          have hsat_iff := satLang_encodeCNF_iff hwj
          cases hsl : satLang (encodeCNF (binaryDisj k F j)) <;> cases hbj : cmp (binaryDisj k F) j
          · rfl
          · rw [hbj] at hiff
            have ht := hsat_iff.mpr (hiff.mpr rfl)
            rw [hsl] at ht; cases ht
          · rw [hbj] at hiff
            exact absurd (hiff.mp (hsat_iff.mp hsl)) (by decide)
          · rfl
        let nP := progOgiharaConstPadN k
        let kP := WordProg.const (unaryWord k)
        let p2P := WordProg.const (unaryWord (2 ^ k))
        let capP := progUnaryMul (.append nP nP) (.append (.const [true, true]) (progUnaryLen .id))
        have hn_run : nP.run x = unaryWord N := run_progOgiharaConstPadN k x
        have hk_run : kP.run x = unaryWord k := rfl
        have hp2_run : p2P.run x = unaryWord (2 ^ k) := rfl
        have hcap_run : capP.run x = unaryWord (2 * N * (x.length + 2)) := by
          simp only [capP]
          have h1 : (WordProg.append nP nP).run x = unaryWord (2 * N) := by
            simp [hn_run]; congr 1; omega
          have h2 : (WordProg.append (.const [true, true]) (progUnaryLen .id)).run x =
              unaryWord (x.length + 2) := by
            simp only [run_append, run_const, run_progUnaryLen, run_id]
            have : [true, true] = unaryWord 2 := rfl
            rw [this, unaryWord_add, Nat.add_comm]
          exact run_progUnaryMul_unary h1 h2
        let stepRaw : WordProg :=
          .cond (.comp .fst iterAcc) iterAcc
            (.comp (progPruneFrontier nP kP p2P f)
              (.pair (progExpandFrontier (progUnaryToBin iterIdx) (.comp .snd iterAcc)) iterOrig))
        let stepGuarded : WordProg :=
          .cond (progUnaryLe (.comp .snd stepRaw) (.comp capP iterOrig)) stepRaw
            (.const (pairWord [false] []))
        have hloop_eq : ∀ r : Nat,
            iterState stepGuarded x (pairWord [false] (pairWord x [])) r =
              encodeFrontier (ogiharaLoop k cmp r (some [φ])) := by
          intro r
          induction r with
          | zero => simp [iterState, ogiharaLoop, encodeFrontier, henc]
          | succ r ih =>
              rw [iterState, ih]
              have hinv_r : match ogiharaLoop k cmp r (some [φ]) with
                  | none => isSat φ
                  | some L =>
                      (∀ ψ ∈ L, ψ.WellFormed = true ∧ ψ.numVars = φ.numVars ∧
                        (encodeCNF ψ).length ≤ (encodeCNF φ).length ∧
                        (∀ c ∈ ψ.clauses, ∀ l ∈ c, r ≤ l.1)) ∧
                      (isSat φ ↔ ∃ ψ ∈ L, isSat ψ) := by
                have hzero : ∀ ψ ∈ ([φ] : List CNFFormula),
                    ψ.WellFormed = true ∧ ψ.numVars = φ.numVars ∧
                    (encodeCNF ψ).length ≤ (encodeCNF φ).length ∧
                    (∀ c ∈ ψ.clauses, ∀ l ∈ c, 0 ≤ l.1) := by
                  intro ψ hψ; simp only [List.mem_singleton] at hψ; subst hψ
                  exact ⟨hwf, rfl, Nat.le_refl _, fun _ _ _ _ => Nat.zero_le _⟩
                clear ih
                induction r with
                | zero => exact ⟨hzero, by simp⟩
                | succ m ihm =>
                    simp only [ogiharaLoop]
                    cases hm : ogiharaLoop k cmp m (some [φ]) with
                    | none => rw [hm] at ihm; exact ihm
                    | some M =>
                        rw [hm] at ihm
                        rcases ihm with ⟨hM, hMsat⟩
                        have hexp : ∀ ψ ∈ expandFrontier m M,
                            (ψ.WellFormed = true ∧ (encodeCNF ψ).length ≤ (encodeCNF φ).length) ∧
                            ψ.numVars = φ.numVars ∧ (∀ c ∈ ψ.clauses, ∀ l ∈ c, m + 1 ≤ l.1) := by
                          intro ψ hψ
                          simp only [expandFrontier, List.mem_flatMap, List.mem_cons,
                            List.not_mem_nil, or_false] at hψ
                          rcases hψ with ⟨χ, hχ, rfl | rfl⟩
                          · exact ⟨⟨substVar_wellFormed (hM χ hχ).1 m false,
                              Nat.le_trans (substVar_encodeCNF_length_le m false χ) (hM χ hχ).2.2.1⟩,
                              (hM χ hχ).2.1, fun c hc l hl => by
                                obtain ⟨hne, c', hc', hl'⟩ := substVar_mem_lit hc hl
                                have hge := (hM χ hχ).2.2.2 c' hc' l hl'
                                omega⟩
                          · exact ⟨⟨substVar_wellFormed (hM χ hχ).1 m true,
                              Nat.le_trans (substVar_encodeCNF_length_le m true χ) (hM χ hχ).2.2.1⟩,
                              (hM χ hχ).2.1, fun c hc l hl => by
                                obtain ⟨hne, c', hc', hl'⟩ := substVar_mem_lit hc hl
                                have hge := (hM χ hχ).2.2.2 c' hc' l hl'
                                omega⟩
                        have hpr := pruneFrontier_spec hcmp_valid (fun ψ hψ => (hexp ψ hψ).1)
                        have hexp_sat := exists_isSat_expandFrontier_iff m M
                        dsimp only
                        cases hst : pruneFrontier k cmp (expandFrontier m M) with
                        | none =>
                            rw [hst] at hpr
                            exact hMsat.mpr (hexp_sat.mp hpr)
                        | some L' =>
                            rw [hst] at hpr
                            rcases hpr with ⟨_, hsub, hiff⟩
                            refine ⟨fun ψ hψ => ?_, hMsat.trans (hexp_sat.symm.trans hiff.symm)⟩
                            have h1 := hexp ψ (hsub ψ hψ)
                            exact ⟨h1.1.1, h1.2.1, h1.1.2, h1.2.2⟩
              simp only [ogiharaLoop]
              cases hprev : ogiharaLoop k cmp r (some [φ]) with
              | none =>
                  simp only [stepGuarded, stepRaw, encodeFrontier, run_cond, run_progUnaryLe,
                    run_comp, run_fst, run_snd, iterAcc, iterOrig, fstWord_pairWord,
                    sndWord_pairWord, List.headD_cons, ↓reduceIte, List.length_nil, Nat.zero_le,
                    decide_true]
              | some L =>
                  rw [hprev] at hinv_r
                  rcases hinv_r with ⟨hL_inv, _⟩
                  have hexp_wf : ∀ ψ ∈ expandFrontier r L,
                      ψ.WellFormed = true ∧ (encodeCNF ψ).length ≤ x.length := by
                    intro ψ hψ
                    simp only [expandFrontier, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                      or_false] at hψ
                    rcases hψ with ⟨χ, hχ, rfl | rfl⟩
                    · exact ⟨substVar_wellFormed (hL_inv χ hχ).1 r false,
                        Nat.le_trans (substVar_encodeCNF_length_le r false χ)
                          (henc ▸ (hL_inv χ hχ).2.2.1)⟩
                    · exact ⟨substVar_wellFormed (hL_inv χ hχ).1 r true,
                        Nat.le_trans (substVar_encodeCNF_length_le r true χ)
                          (henc ▸ (hL_inv χ hχ).2.2.1)⟩
                  have hraw_eq :
                      stepRaw.run (pairWord (unaryWord r) (pairWord (encodeFrontier (some L)) x)) =
                        encodeFrontier (pruneFrontier k cmp (expandFrontier r L)) := by
                    have hcond_fl :
                        ((WordProg.comp .fst iterAcc).run
                          (pairWord (unaryWord r) (pairWord (encodeFrontier (some L)) x))).headD false = false := by
                      simp [iterAcc, encodeFrontier]
                    have hexp_eq :
                        (progExpandFrontier (progUnaryToBin iterIdx) (.comp .snd iterAcc)).run
                          (pairWord (unaryWord r) (pairWord (encodeFrontier (some L)) x)) =
                        encodeList ((expandFrontier r L).map encodeCNF) :=
                      run_progExpandFrontier (by simp [iterIdx]) (by simp [iterAcc, encodeFrontier])
                    dsimp only [stepRaw]
                    rw [run_cond, hcond_fl]
                    simp only [Bool.false_eq_true, ↓reduceIte, run_comp, run_pair, hexp_eq]
                    have horig_eq : iterOrig.run
                        (pairWord (unaryWord r) (pairWord (encodeFrontier (some L)) x)) = x := by
                      simp [iterOrig]
                    rw [horig_eq]
                    exact run_progPruneFrontier (f := f) hn_run hk_run hp2_run
                      (fun ψ hψ => (hexp_wf ψ hψ).1)
                  have hpr_spec := pruneFrontier_spec hcmp_valid
                    (fun ψ hψ => ⟨(hexp_wf ψ hψ).1, henc.symm ▸ (hexp_wf ψ hψ).2⟩)
                  have hcap_ok :
                      (sndWord (encodeFrontier (pruneFrontier k cmp (expandFrontier r L)))).length ≤
                        (capP.run x).length := by
                    rw [hcap_run, unaryWord_length]
                    cases hpr : pruneFrontier k cmp (expandFrontier r L) with
                    | none => simp [encodeFrontier]
                    | some L' =>
                        rw [hpr] at hpr_spec
                        rcases hpr_spec with ⟨hL'_lt, hL'_sub, _⟩
                        simp only [encodeFrontier, sndWord_pairWord]
                        have henc_le : (encodeList (L'.map encodeCNF)).length ≤
                            L'.length * (2 * x.length + 2) := by
                          have h := encodeList_length_le (ws := L'.map encodeCNF) (M := x.length)
                            (fun w hw => by
                              rw [List.mem_map] at hw
                              rcases hw with ⟨ψ, hψ, rfl⟩
                              exact (hexp_wf ψ (hL'_sub ψ hψ)).2)
                          rwa [List.length_map] at h
                        have hL'_le_N : L'.length ≤ N := Nat.le_trans (Nat.le_of_lt hL'_lt) h2k_le_N
                        have hmul := Nat.mul_le_mul hL'_le_N (show 2 * x.length + 2 ≤ 2 * (x.length + 2) by omega)
                        have hcomm : N * (2 * (x.length + 2)) = 2 * N * (x.length + 2) := by
                          rw [Nat.mul_left_comm N 2, ← Nat.mul_assoc]
                        omega
                  simp only [stepGuarded, run_cond, run_progUnaryLe, run_comp, run_snd, iterOrig,
                    sndWord_pairWord, hraw_eq, decide_eq_true hcap_ok,
                    List.headD_cons, ↓reduceIte]
        have hnv_x : (fstWord x).length = φ.numVars := by
          rw [← henc, encodeCNF, fstWord_pairWord, unaryWord_length]
        have hfin_eq :
            iterState stepGuarded x (pairWord [false] (pairWord x [])) (fstWord x).length =
              encodeFrontier (ogiharaLoop k cmp φ.numVars (some [φ])) := by
          rw [hnv_x]; exact hloop_eq φ.numVars
        have hdec_eq :
            ((progOgiharaConstSatDecider k f).run x).headD false =
              ogihara95_sat_decider k cmp φ := by
          simp only [progOgiharaConstSatDecider, run_cond, hvalid, ↓reduceIte, run_comp, run_fst,
            run_snd, run_iter, run_pair, run_const, run_id, run_progAnyList, run_isEmpty,
            fstWord_pairWord, List.headD_cons]
          let finW := iterState stepGuarded x (pairWord [false] (pairWord x [])) (fstWord x).length
          change (if (fstWord finW).headD false = true then [true]
              else [(decodeList (sndWord finW)).any (fun e => (sndWord e).isEmpty)]).headD false =
            ogihara95_sat_decider k cmp φ
          have hfinW : finW = encodeFrontier (ogiharaLoop k cmp φ.numVars (some [φ])) := hfin_eq
          rw [hfinW]
          simp only [ogihara95_sat_decider]
          cases hloop : ogiharaLoop k cmp φ.numVars (some [φ]) with
          | none => simp [encodeFrontier]
          | some L =>
              simp only [encodeFrontier, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                Bool.false_eq_true, ↓reduceIte, decodeList_encodeList, List.any_map]
              congr 1
              funext ψ
              simp only [Function.comp_def, encodeCNF, sndWord_pairWord]
              cases hcs : ψ.clauses with
              | nil => simp
              | cons c cs => simp [pairWord]
        rw [hdec_eq]
        have hcorr := ogihara95_sat_decider_correct hwf hcmp_valid
        have hsat_iff := satLang_encodeCNF_iff hwf
        rw [henc] at hsat_iff
        exact Bool.eq_iff_iff.mpr (hcorr.trans hsat_iff.symm)
  · have hnone : decodeCNF x = none := by
      cases hdec : decodeCNF x with
      | none => rfl
      | some φ => exact absurd ((run_progIsValidCNF_iff x).mpr (by simp [hdec])) hvalid
    have hfl : (progIsValidCNF.run x).headD false = false := Bool.eq_false_iff.mpr hvalid
    simp only [progOgiharaConstSatDecider, run_cond, hfl, Bool.false_eq_true, ↓reduceIte,
      run_const, List.headD_cons, satLang, hnone]

/-- **Flagship Theorem 2b (`ogihara95_sat_pmc_const_implies_p_eq_np`):**
For every constant `k ≥ 1`, `satLang ∈ InPMc (fun _ => k)` implies `InP satLang` and
`InP L` for every `L` polynomial-time many-one reducible to `satLang`. -/
theorem ogihara95_sat_pmc_const_implies_p_eq_np {k : Nat} (hk : 1 ≤ k)
    (hpmc : InPMc (fun _ => k) satLang) :
    InP satLang ∧ ∀ L : Word → Bool, ManyOneReduces L satLang → InP L := by
  have hsat := ogihara95_sat_pmc_const_implies_inP hk hpmc
  exact ⟨hsat, fun L hred => manyOne_inP_of_inP hred hsat⟩

/-- **Flagship Theorem 2c (`ogihara95_selman79_recovery`):**
Selman's (1979) landmark theorem recovered as the `k = 2` special case of Ogihara (1995):
if `satLang` is `P`-selective, then `satLang ∈ InP` (and every `L ≤_m^p satLang` is in `InP`). -/
theorem ogihara95_selman79_recovery (hsel : InPSelective satLang) :
    InP satLang ∧ ∀ L : Word → Bool, ManyOneReduces L satLang → InP L :=
  ogihara95_sat_pmc_const_implies_p_eq_np (k := 2) (by omega) (pselective_subset_pmc_two hsel)

/-- **Flagship Theorem 2d (`ogihara95_cheatable_recovery`):**
Beigel's (1987) `k`-cheatable collapse for `SAT` recovered via `2 ^ k`-membership
comparability: for every `k : Nat`, `InPCheatable k satLang → InP satLang`. -/
theorem ogihara95_cheatable_recovery {k : Nat} (hch : InPCheatable k satLang) :
    InP satLang ∧ ∀ L : Word → Bool, ManyOneReduces L satLang → InP L :=
  ogihara95_sat_pmc_const_implies_p_eq_np (k := 2 ^ k) (Nat.two_pow_pos k)
    (pcheatable_subset_pmc hch)

/-- **Contrapositive Lower Bound (`ogihara95_sat_not_pmc_clog_of_not_inP`):**
If `satLang ∉ InP`, then `satLang` is NOT `(c log n)`-membership comparable for any
rational constant `0 < c < 1` (`c = a / b`), nor `k`-membership comparable for any
constant `k ≥ 1`, nor `P`-selective. -/
theorem ogihara95_sat_not_pmc_clog_of_not_inP (hneq : ¬ InP satLang) :
    (∀ a b : Nat, 0 < a → a < b → ¬ InPMc (fun N => a * Nat.log 2 N / b) satLang) ∧
    (∀ k : Nat, 1 ≤ k → ¬ InPMc (fun _ => k) satLang) ∧
    ¬ InPSelective satLang :=
  ⟨fun _ _ ha hab hpmc => hneq (ogihara95_sat_pmc_clog_implies_inP ha hab hpmc),
   fun _ hk hpmc => hneq (ogihara95_sat_pmc_const_implies_inP hk hpmc),
   fun hsel => hneq (ogihara95_selman79_recovery hsel).1⟩

/-! ## Section 3: Unconditional `NP ⊆ P-mc(c log n) ⇒ P = NP` via Witness-Prefix Self-Reducibility -/

/-- Polymorphic Ogihara (1995) binary-disjunction pruning lemma over any boolean predicate `P`. -/
theorem ogihara95_binary_disjunction_prune_pred {α : Type} (P : α → Bool) (k : Nat)
    (F : Fin (2 ^ k) → α) (b : Fin k → Bool)
    (hforbid : ∃ j : Fin k,
      (((List.finRange (2 ^ k)).filter (fun i => i.val.testBit j.val)).any (fun i => P (F i))) ≠
        b j) :
    ((∀ j : Fin k, b j = false) → ∃ i : Fin (2 ^ k), P (F i) = true) ∧
    ((∃ j : Fin k, b j = true) →
      ((∃ i : Fin (2 ^ k), P (F i) = true) ↔
        (∃ i : Fin (2 ^ k), i ≠ bitsToNatFin k b ∧ P (F i) = true))) := by
  constructor
  · intro hall0
    rcases hforbid with ⟨j, hj⟩
    rw [hall0 j] at hj
    have htrue : (((List.finRange (2 ^ k)).filter (fun i => i.val.testBit j.val)).any
        (fun i => P (F i))) = true := by
      cases h : (((List.finRange (2 ^ k)).filter (fun i => i.val.testBit j.val)).any
          (fun i => P (F i)))
      · exact absurd h hj
      · rfl
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨i, _, hPi⟩
    exact ⟨i, hPi⟩
  · intro _
    constructor
    · rintro ⟨i, hPi⟩
      by_cases hi : i = bitsToNatFin k b
      · subst hi
        by_contra hnone
        have hunique : ∀ r : Fin (2 ^ k), P (F r) = true → r = bitsToNatFin k b := by
          intro r hPr
          by_contra hne
          exact hnone ⟨r, hne, hPr⟩
        rcases hforbid with ⟨j, hj⟩
        apply hj
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        constructor
        · rintro ⟨r, hr, hPr⟩
          rw [List.mem_filter] at hr
          have hrEq := hunique r hPr
          subst hrEq
          have ht : (bitsToNatFin k b).val.testBit j.val = b j := bitsToNat_testBit k b j
          rw [← ht]; exact hr.2
        · intro hbj
          refine ⟨bitsToNatFin k b, ?_, hPi⟩
          rw [List.mem_filter]
          exact ⟨List.mem_finRange _, by rw [bitsToNatFin_val, bitsToNat_testBit]; exact hbj⟩
      · exact ⟨i, hi, hPi⟩
    · rintro ⟨i, _, hPi⟩
      exact ⟨i, hPi⟩

/-- All binary words of exact length `n`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWordsOfLen n).flatMap (fun w => [false :: w, true :: w])

/-- Every word `w` belongs to `allWordsOfLen w.length`. -/
theorem mem_allWordsOfLen : ∀ w : Word, w ∈ allWordsOfLen w.length
  | [] => by simp [allWordsOfLen]
  | b :: bs => by
      simp only [List.length_cons, allWordsOfLen, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false]
      refine ⟨bs, mem_allWordsOfLen bs, ?_⟩
      cases b <;> simp

/-- Every word in `allWordsOfLen n` has length `n`. -/
theorem length_of_mem_allWordsOfLen : ∀ {n : Nat} {w : Word}, w ∈ allWordsOfLen n → w.length = n
  | 0, w, hw => by simp only [allWordsOfLen, List.mem_singleton] at hw; subst hw; rfl
  | n + 1, w, hw => by
      simp only [allWordsOfLen, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨u, hu, rfl | rfl⟩ <;> simp [length_of_mem_allWordsOfLen hu]

/-- Decidable check whether prefix `p` extends to an accepting `V`-witness of total length
`≤ q.eval x.length` for input `x`. -/
def hasWitnessExt (V : WordProg) (q : PolyBound) (x p : Word) : Bool :=
  (List.range (q.eval x.length + 1 - p.length)).any fun d =>
    (allWordsOfLen d).any fun s => (V.run (pairWord x (p ++ s))).headD false

/-- Exact characterization of `hasWitnessExt`. -/
theorem hasWitnessExt_eq_true_iff (V : WordProg) (q : PolyBound) (x p : Word) :
    hasWitnessExt V q x p = true ↔
      ∃ s : Word, p.length + s.length ≤ q.eval x.length ∧
        (V.run (pairWord x (p ++ s))).headD false = true := by
  simp only [hasWitnessExt, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨d, hd, s, hs, hacc⟩
    have hsl := length_of_mem_allWordsOfLen hs
    exact ⟨s, by omega, hacc⟩
  · rintro ⟨s, hlen, hacc⟩
    exact ⟨s.length, by omega, s, mem_allWordsOfLen s, hacc⟩

/-- Disjunctive witness-prefix language `npDisjLang V q` for any concrete `NP` verifier `(V, q)`:
accepts `pairWord x (encodeList ps)` iff at least one prefix `p ∈ ps` extends to a valid
`V`-witness of length `≤ q.eval x.length`. -/
def npDisjLang (V : WordProg) (q : PolyBound) (z : Word) : Bool :=
  isPairWord z && (decodeList (sndWord z)).any (fun p => hasWitnessExt V q (fstWord z) p)

/-- Concrete clocked `WordProg` verifier for `npDisjLang V q`. -/
def npDisjVerifier (V : WordProg) (q : PolyBound) : WordProg :=
  let zP := WordProg.fst
  let wP := WordProg.snd
  let xP := WordProg.comp .fst zP
  let psP := WordProg.comp .snd zP
  let pP := WordProg.comp .fst wP
  let sP := WordProg.comp .snd wP
  let catP := WordProg.append pP sP
  let inList := progAnyList psP (.eqWord .fst (.comp pP .snd))
  let lenOk := progUnaryLe catP (progPolyBound q xP)
  let accV := WordProg.comp V (.pair xP catP)
  progAnd (.comp .isPair zP)
    (progAnd (.comp .isPair wP) (progAnd inList (progAnd lenOk accV)))

/-- `npDisjLang V q` belongs to `InNP` for every polynomial-time verifier `V` and polynomial bound `q`. -/
theorem npDisjLang_inNP {V : WordProg} {q : PolyBound} (hV : HasPolyTime V) :
    InNP (npDisjLang V q) := by
  have hz := hasPolyTime_fst
  have hw := hasPolyTime_snd
  have hx := hasPolyTime_comp hasPolyTime_fst hz
  have hps := hasPolyTime_comp hasPolyTime_snd hz
  have hp := hasPolyTime_comp hasPolyTime_fst hw
  have hs := hasPolyTime_comp hasPolyTime_snd hw
  have hcat := hasPolyTime_append hp hs
  have hmem := hasPolyTime_progAnyList hps
    (hasPolyTime_eqWord hasPolyTime_fst (hasPolyTime_comp hp hasPolyTime_snd))
  have hlen := hasPolyTime_progUnaryLe hcat (hasPolyTime_progPolyBound q hx)
  have hacc := hasPolyTime_comp hV (hasPolyTime_pair hx hcat)
  have hVer : HasPolyTime (npDisjVerifier V q) :=
    hasPolyTime_progAnd (hasPolyTime_comp hasPolyTime_isPair hz)
      (hasPolyTime_progAnd (hasPolyTime_comp hasPolyTime_isPair hw)
        (hasPolyTime_progAnd hmem (hasPolyTime_progAnd hlen hacc)))
  refine ⟨npDisjVerifier V q, (PolyBound.linear 2).add (q.add (PolyBound.const 2)), hVer, fun z => ?_⟩
  simp only [npDisjLang, Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hzp, p, hp_mem, hext⟩
    obtain ⟨s, hslen, hVacc⟩ := (hasWitnessExt_eq_true_iff V q (fstWord z) p).mp hext
    refine ⟨pairWord p s, ?_, ?_⟩
    · have hp_le : p.length ≤ z.length :=
        Nat.le_trans (mem_decodeList_length_le (sndWord z) p hp_mem) (sndWord_length_le z)
      have hs_le : s.length ≤ q.eval z.length :=
        Nat.le_trans (by omega) (q.mono (fstWord_length_le z))
      have ha := q.eval_add_le (PolyBound.const 2) z.length
      have hb := (PolyBound.linear 2).eval_add_le (q.add (PolyBound.const 2)) z.length
      simp only [PolyBound.eval_linear, PolyBound.eval_const, pairWord_length] at ha hb ⊢
      omega
    · simp only [npDisjVerifier, run_progAnd_head, run_comp, run_isPair, run_progAnyList,
        run_eqWord, run_progUnaryLe, run_progPolyBound, run_append, run_pair, run_fst, run_snd,
        fstWord_pairWord, sndWord_pairWord, isPairWord_pairWord, List.headD_cons,
        Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq, unaryWord_length,
        List.length_append]
      exact ⟨hzp, trivial, ⟨p, hp_mem, rfl⟩, hslen, hVacc⟩
  · rintro ⟨w, _, hacc⟩
    simp only [npDisjVerifier, run_progAnd_head, run_comp, run_isPair, run_progAnyList,
      run_eqWord, run_progUnaryLe, run_progPolyBound, run_append, run_pair, run_fst, run_snd,
      fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.and_eq_true, List.any_eq_true,
      beq_iff_eq, decide_eq_true_eq, unaryWord_length, List.length_append] at hacc
    rcases hacc with ⟨hzp, _, ⟨p, hp_mem, hpeq⟩, hslen, hVacc⟩
    subst hpeq
    exact ⟨hzp, fstWord w, hp_mem,
      (hasWitnessExt_eq_true_iff V q (fstWord z) (fstWord w)).mpr ⟨sndWord w, hslen, hVacc⟩⟩

/-- Prefix frontier state for direct `NP` witness-tree pruning: `none` = halted with acceptance;
`some L` = active list of candidate witness prefixes `L : List Word`. -/
abbrev WordFrontierState := Option (List Word)

/-- First `2 ^ k` prefixes of `L` as a total family `Fin (2 ^ k) → Word`. -/
def wordPrefixFamily (k : Nat) (L : List Word) (i : Fin (2 ^ k)) : Word :=
  L.getD i.val []

/-- Binary-indexed slice of `F : Fin (2 ^ k) → Word` at bit `j : Fin k`. -/
def wordBinarySlice (k : Nat) (F : Fin (2 ^ k) → Word) (j : Fin k) : List Word :=
  ((List.finRange (2 ^ k)).filter (fun i => i.val.testBit j.val)).map F

/-- One pruning step on a `WordFrontierState` given a comparator `cmp : (Fin k → List Word) → (Fin k → Bool)`. -/
def pruneWordStep (k : Nat) (cmp : (Fin k → List Word) → (Fin k → Bool)) :
    WordFrontierState → WordFrontierState
  | none => none
  | some L =>
      if 2 ^ k ≤ L.length then
        let b := cmp (wordBinarySlice k (wordPrefixFamily k L))
        if isAllFalse k b then none
        else some (L.eraseIdx (bitsToNat k b))
      else some L

/-- Iterated `t`-step word-frontier pruning. -/
def pruneWordFrontierAux (k : Nat) (cmp : (Fin k → List Word) → (Fin k → Bool)) :
    Nat → WordFrontierState → WordFrontierState
  | 0, st => st
  | t + 1, st => pruneWordFrontierAux k cmp t (pruneWordStep k cmp st)

/-- Full word-frontier pruning reducing `L` to length `< 2 ^ k` (or halting with `none`). -/
def pruneWordFrontier (k : Nat) (cmp : (Fin k → List Word) → (Fin k → Bool))
    (L : List Word) : WordFrontierState :=
  pruneWordFrontierAux k cmp L.length (some L)

/-- Expand every witness prefix `p ∈ L` into `[p ++ [false], p ++ [true]]`. -/
def expandWordFrontier (L : List Word) : List Word :=
  L.flatMap (fun p => [p ++ [false], p ++ [true]])

/-- One round of direct `NP` self-reducibility pruning: accept immediately if any prefix in `L`
is already a complete witness (`V(x, p) = true`), otherwise expand and prune. -/
def npOgiharaRound (V : WordProg) (x : Word) (k : Nat)
    (cmp : (Fin k → List Word) → (Fin k → Bool)) : WordFrontierState → WordFrontierState
  | none => none
  | some L =>
      if L.any (fun p => (V.run (pairWord x p)).headD false) then none
      else pruneWordFrontier k cmp (expandWordFrontier L)

/-- `r`-round direct `NP` self-reducibility loop. -/
def npOgiharaLoop (V : WordProg) (x : Word) (k : Nat)
    (cmp : (Fin k → List Word) → (Fin k → Bool)) : Nat → WordFrontierState → WordFrontierState
  | 0, st => st
  | r + 1, st => npOgiharaRound V x k cmp (npOgiharaLoop V x k cmp r st)

/-- Validity predicate for a `k`-tuple comparator on word-prefix slices with extension predicate `P`. -/
def ValidWordComparator (k : Nat) (bound : Nat) (P : Word → Bool)
    (cmp : (Fin k → List Word) → (Fin k → Bool)) : Prop :=
  ∀ F : Fin (2 ^ k) → Word, (∀ i, (F i).length ≤ bound) →
    ∃ j : Fin k, ((wordBinarySlice k F j).any P) ≠ cmp (wordBinarySlice k F) j

private theorem mem_eraseIdx_imp {α : Type} :
    ∀ {l : List α} {i : Nat} {a : α}, a ∈ l.eraseIdx i → a ∈ l
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => List.mem_cons_of_mem _ h
  | b :: bs, i + 1, _, h => by
      simp only [List.eraseIdx_cons_succ, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (mem_eraseIdx_imp h)

private theorem getElem_mem_eraseIdx_ne {α : Type} :
    ∀ {l : List α} {i j : Nat} (hj : j < l.length), j ≠ i → l[j] ∈ l.eraseIdx i
  | [], _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _, hne => absurd rfl hne
  | _ :: bs, 0, j + 1, hj, _ => by
      simp only [List.eraseIdx_zero, List.tail_cons]
      exact List.getElem_mem (by simp at hj; omega)
  | b :: _, i + 1, 0, _, _ => List.mem_cons_self
  | _ :: bs, i + 1, j + 1, hj, hne =>
      List.mem_cons_of_mem _ (getElem_mem_eraseIdx_ne (by simp at hj; omega) (by omega))

private theorem encodeList_filterIdxAux_le (p : Nat → Word → Bool) :
    ∀ (idx : Nat) (es : List Word),
      (encodeList (filterIdxAux p idx es)).length ≤ (encodeList es).length
  | _, [] => Nat.le_refl 0
  | idx, e :: es => by
      simp only [filterIdxAux, encodeList_cons, pairWord_length]
      have ih := encodeList_filterIdxAux_le p (idx + 1) es
      cases p idx e
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, encodeList_cons, pairWord_length]; omega

private theorem pruneWordStep_spec {k bound : Nat} {P : Word → Bool}
    {cmp : (Fin k → List Word) → (Fin k → Bool)}
    (hcmp : ValidWordComparator k bound P cmp) {L : List Word}
    (hlenL : ∀ p ∈ L, p.length ≤ bound) :
    match pruneWordStep k cmp (some L) with
    | none => ∃ p ∈ L, P p = true
    | some L' =>
        (2 ^ k ≤ L.length → L'.length + 1 = L.length) ∧
        (L.length < 2 ^ k → L' = L) ∧
        (∀ p ∈ L', p ∈ L) ∧
        ((∃ p ∈ L', P p = true) ↔ (∃ p ∈ L, P p = true)) := by
  simp only [pruneWordStep]
  by_cases hge : 2 ^ k ≤ L.length
  · simp only [hge, ↓reduceIte]
    have hFlen : ∀ i : Fin (2 ^ k), (wordPrefixFamily k L i).length ≤ bound := fun i => by
      have hilt : i.val < L.length := Nat.lt_of_lt_of_le i.isLt hge
      simp only [wordPrefixFamily, List.getD, hilt, List.getElem?_eq_getElem, Option.getD_some]
      exact hlenL _ (List.getElem_mem hilt)
    have hforbid : ∃ j : Fin k,
        (((List.finRange (2 ^ k)).filter (fun i => i.val.testBit j.val)).any
          (fun i => P (wordPrefixFamily k L i))) ≠
          cmp (wordBinarySlice k (wordPrefixFamily k L)) j := by
      obtain ⟨j, hj⟩ := hcmp (wordPrefixFamily k L) hFlen
      exact ⟨j, by simpa only [wordBinarySlice, List.any_map, Function.comp_def] using hj⟩
    have hpr := ogihara95_binary_disjunction_prune_pred P k (wordPrefixFamily k L)
      (cmp (wordBinarySlice k (wordPrefixFamily k L))) hforbid
    by_cases hz : isAllFalse k (cmp (wordBinarySlice k (wordPrefixFamily k L))) = true
    · simp only [hz, ↓reduceIte]
      obtain ⟨i, hPi⟩ := hpr.1 ((isAllFalse_eq_true_iff _ _).mp hz)
      have hilt : i.val < L.length := Nat.lt_of_lt_of_le i.isLt hge
      refine ⟨L[i.val], List.getElem_mem hilt, ?_⟩
      simpa only [wordPrefixFamily, List.getD, hilt, List.getElem?_eq_getElem, Option.getD_some] using hPi
    · simp only [hz]
      have hne0 : ∃ j : Fin k, cmp (wordBinarySlice k (wordPrefixFamily k L)) j = true := by
        by_contra hnone
        apply hz
        exact (isAllFalse_eq_true_iff _ _).mpr (fun j =>
          Bool.eq_false_iff.mpr (fun ht => hnone ⟨j, ht⟩))
      let iStar := bitsToNat k (cmp (wordBinarySlice k (wordPrefixFamily k L)))
      have hiStar_lt : iStar < L.length := Nat.lt_of_lt_of_le (bitsToNat_lt k _) hge
      have hsub : ∀ p ∈ L.eraseIdx iStar, p ∈ L := fun p hp => mem_eraseIdx_imp hp
      refine ⟨fun _ => by rw [List.length_eraseIdx_of_lt hiStar_lt]; omega,
        fun hlt => by omega, hsub, ?_⟩
      constructor
      · rintro ⟨p, hp, hPp⟩; exact ⟨p, hsub p hp, hPp⟩
      · rintro ⟨p, hp, hPp⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
        by_cases heq : idx = iStar
        · subst heq
          have hex : ∃ i : Fin (2 ^ k), P (wordPrefixFamily k L i) = true := by
            refine ⟨bitsToNatFin k (cmp (wordBinarySlice k (wordPrefixFamily k L))), ?_⟩
            simpa only [wordPrefixFamily, bitsToNatFin_val, List.getD, hiStar_lt,
              List.getElem?_eq_getElem, Option.getD_some, iStar] using hPp
          obtain ⟨r, hrne, hPr⟩ := (hpr.2 hne0).mp hex
          have hrlt : r.val < L.length := Nat.lt_of_lt_of_le r.isLt hge
          have hrne_val : r.val ≠ iStar := fun h => hrne (Fin.ext h)
          refine ⟨L[r.val], getElem_mem_eraseIdx_ne hrlt hrne_val, ?_⟩
          simpa only [wordPrefixFamily, List.getD, hrlt, List.getElem?_eq_getElem,
            Option.getD_some] using hPr
        · exact ⟨L[idx], getElem_mem_eraseIdx_ne hidx heq, hPp⟩
  · simp [hge]

private theorem pruneWordFrontier_spec {k bound : Nat} {P : Word → Bool}
    {cmp : (Fin k → List Word) → (Fin k → Bool)}
    (hcmp : ValidWordComparator k bound P cmp) {L : List Word}
    (hlenL : ∀ p ∈ L, p.length ≤ bound) :
    match pruneWordFrontier k cmp L with
    | none => ∃ p ∈ L, P p = true
    | some L' =>
        L'.length < 2 ^ k ∧
        (∀ p ∈ L', p ∈ L) ∧
        ((∃ p ∈ L', P p = true) ↔ (∃ p ∈ L, P p = true)) := by
  have haux : ∀ (t : Nat) (M : List Word),
      (∀ p ∈ M, p.length ≤ bound) → M.length < 2 ^ k + t →
      match pruneWordFrontierAux k cmp t (some M) with
      | none => ∃ p ∈ M, P p = true
      | some L' =>
          L'.length < 2 ^ k ∧ (∀ p ∈ L', p ∈ M) ∧
          ((∃ p ∈ L', P p = true) ↔ (∃ p ∈ M, P p = true)) := by
    intro t
    induction t with
    | zero =>
        intro M _ hlt
        exact ⟨by omega, fun _ h => h, Iff.rfl⟩
    | succ t ih =>
        intro M hM hlt
        have hstep := pruneWordStep_spec hcmp hM
        simp only [pruneWordFrontierAux]
        cases hst : pruneWordStep k cmp (some M) with
        | none =>
            have hnone : ∀ m, pruneWordFrontierAux k cmp m none = none := by
              intro m; induction m with | zero => rfl | succ m ihm => exact ihm
            rw [hnone]
            rw [hst] at hstep; exact hstep
        | some M1 =>
            rw [hst] at hstep
            rcases hstep with ⟨hdec, hkeep, hsub1, hiff1⟩
            have hM1_len : M1.length < 2 ^ k + t := by
              by_cases hge : 2 ^ k ≤ M.length
              · have := hdec hge; omega
              · rw [hkeep (by omega)]; omega
            have hih := ih M1 (fun p hp => hM p (hsub1 p hp)) hM1_len
            cases hfin : pruneWordFrontierAux k cmp t (some M1) with
            | none =>
                rw [hfin] at hih; exact hiff1.mp hih
            | some L' =>
                rw [hfin] at hih
                rcases hih with ⟨hL'lt, hsub2, hiff2⟩
                exact ⟨hL'lt, fun p hp => hsub1 p (hsub2 p hp), hiff2.trans hiff1⟩
  exact haux L.length L hlenL (by have := Nat.two_pow_pos k; omega)

private theorem npOgiharaLoop_invariant {V : WordProg} {q : PolyBound} {x : Word} {k : Nat}
    {cmp : (Fin k → List Word) → (Fin k → Bool)}
    (hcmp : ValidWordComparator k (q.eval x.length + 1) (hasWitnessExt V q x) cmp) :
    ∀ r : Nat, r ≤ q.eval x.length + 1 →
      match npOgiharaLoop V x k cmp r (some [[]]) with
      | none => hasWitnessExt V q x [] = true
      | some L =>
          (∀ p ∈ L, p.length = r) ∧
          (hasWitnessExt V q x [] = true ↔ ∃ p ∈ L, hasWitnessExt V q x p = true) := by
  intro r
  induction r with
  | zero =>
      intro _
      simp [npOgiharaLoop]
  | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      simp only [npOgiharaLoop, npOgiharaRound]
      cases hst : npOgiharaLoop V x k cmp r (some [[]]) with
      | none =>
          rw [hst] at hprev; exact hprev
      | some L =>
          rw [hst] at hprev
          rcases hprev with ⟨hLlen, hLiff⟩
          by_cases hany : L.any (fun p => (V.run (pairWord x p)).headD false) = true
          · simp only [hany, ↓reduceIte]
            rw [List.any_eq_true] at hany
            rcases hany with ⟨p, hp, hacc⟩
            apply hLiff.mpr
            refine ⟨p, hp, (hasWitnessExt_eq_true_iff V q x p).mpr ⟨[], ?_, ?_⟩⟩
            · have := hLlen p hp; simp; omega
            · simpa using hacc
          · simp only [hany]
            have hno_exact : ∀ p ∈ L, (V.run (pairWord x p)).headD false ≠ true := by
              intro p hp ht
              apply hany
              exact List.any_eq_true.mpr ⟨p, hp, ht⟩
            have hexp_len : ∀ p ∈ expandWordFrontier L, p.length = r + 1 := by
              intro p hp
              simp only [expandWordFrontier, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                or_false] at hp
              rcases hp with ⟨u, hu, rfl | rfl⟩ <;> simp [hLlen u hu]
            have hexp_iff : (∃ p ∈ L, hasWitnessExt V q x p = true) ↔
                (∃ p ∈ expandWordFrontier L, hasWitnessExt V q x p = true) := by
              constructor
              · rintro ⟨p, hp, hext⟩
                obtain ⟨s, hslen, hVacc⟩ := (hasWitnessExt_eq_true_iff V q x p).mp hext
                cases s with
                | nil =>
                    simp only [List.append_nil] at hVacc
                    exact absurd hVacc (hno_exact p hp)
                | cons b bs =>
                    refine ⟨p ++ [b], ?_, (hasWitnessExt_eq_true_iff V q x (p ++ [b])).mpr
                      ⟨bs, by simp at hslen ⊢; omega, by simpa [List.append_assoc] using hVacc⟩⟩
                    simp only [expandWordFrontier, List.mem_flatMap, List.mem_cons,
                      List.not_mem_nil, or_false]
                    exact ⟨p, hp, by cases b <;> simp⟩
              · rintro ⟨p, hp, hext⟩
                simp only [expandWordFrontier, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                  or_false] at hp
                obtain ⟨s, hslen, hVacc⟩ := (hasWitnessExt_eq_true_iff V q x p).mp hext
                rcases hp with ⟨u, hu, rfl | rfl⟩
                · refine ⟨u, hu, (hasWitnessExt_eq_true_iff V q x u).mpr
                    ⟨false :: s, by simp at hslen ⊢; omega, by simpa [List.append_assoc] using hVacc⟩⟩
                · refine ⟨u, hu, (hasWitnessExt_eq_true_iff V q x u).mpr
                    ⟨true :: s, by simp at hslen ⊢; omega, by simpa [List.append_assoc] using hVacc⟩⟩
            have hpr := pruneWordFrontier_spec hcmp
              (fun p hp => by have := hexp_len p hp; omega)
            cases hpf : pruneWordFrontier k cmp (expandWordFrontier L) with
            | none =>
                rw [hpf] at hpr
                exact hLiff.mpr (hexp_iff.mpr hpr)
            | some L' =>
                rw [hpf] at hpr
                rcases hpr with ⟨_, hsub, hiff⟩
                exact ⟨fun p hp => hexp_len p (hsub p hp),
                  hLiff.trans (hexp_iff.trans hiff.symm)⟩

/-- Exact correctness of `npOgiharaLoop` after `q.eval x.length + 1` rounds: halts with `none`
iff `x` has an accepting `V`-witness of length `≤ q.eval x.length`. -/
theorem npOgiharaLoop_correct {V : WordProg} {q : PolyBound} {x : Word} {k : Nat}
    {cmp : (Fin k → List Word) → (Fin k → Bool)}
    (hcmp : ValidWordComparator k (q.eval x.length + 1) (hasWitnessExt V q x) cmp) :
    (npOgiharaLoop V x k cmp (q.eval x.length + 1) (some [[]])).isNone = true ↔
      hasWitnessExt V q x [] = true := by
  have hinv := npOgiharaLoop_invariant hcmp (q.eval x.length + 1) (Nat.le_refl _)
  cases hfin : npOgiharaLoop V x k cmp (q.eval x.length + 1) (some [[]]) with
  | none =>
      rw [hfin] at hinv
      simp [hinv]
  | some L =>
      rw [hfin] at hinv
      rcases hinv with ⟨hLlen, hLiff⟩
      simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
      intro hex
      obtain ⟨p, hp, hext⟩ := hLiff.mp hex
      obtain ⟨s, hslen, _⟩ := (hasWitnessExt_eq_true_iff V q x p).mp hext
      have := hLlen p hp
      omega

/-- Canonical encoding of a `WordFrontierState` as `pairWord [halted] (encodeList L)`. -/
def encodeWordFrontier : WordFrontierState → Word
  | none => pairWord [true] []
  | some L => pairWord [false] (encodeList L)

/-- `WordProg` building `pairWord x (encodeList (wordBinarySlice k F (k - 1 - t)))` from
`pairWord (unaryWord t) orig`. -/
def progWordBinaryDisjAt (xP kP pow2kP listP : WordProg) : WordProg :=
  let kO := WordProg.comp kP .snd
  let p2O := WordProg.comp pow2kP .snd
  let listO := WordProg.comp listP .snd
  let jU := progUnarySub (progUnarySub kO (.const [true])) .fst
  let pref := progFilterIdxList listO (progUnaryLt foldIdx (.comp p2O (.comp .snd .snd)))
  let slice := progFilterIdxList pref (progTestBit foldIdx (.comp jU (.comp .snd .snd)))
  .pair (.comp xP .snd) slice

/-- `progWordBinaryDisjAt` preserves polynomial time. -/
theorem hasPolyTime_progWordBinaryDisjAt {xP kP pow2kP listP : WordProg}
    (hx : HasPolyTime xP) (hk : HasPolyTime kP) (hp2 : HasPolyTime pow2kP)
    (hL : HasPolyTime listP) :
    HasPolyTime (progWordBinaryDisjAt xP kP pow2kP listP) := by
  have hkO := hasPolyTime_comp hk hasPolyTime_snd
  have hp2O := hasPolyTime_comp hp2 hasPolyTime_snd
  have hLO := hasPolyTime_comp hL hasPolyTime_snd
  have hjU := hasPolyTime_progUnarySub (hasPolyTime_progUnarySub hkO (hasPolyTime_const [true]))
    hasPolyTime_fst
  have hpref := hasPolyTime_progFilterIdxList hLO
    (hasPolyTime_progUnaryLt hasPolyTime_foldIdx
      (hasPolyTime_comp hp2O (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd)))
  have hslice := hasPolyTime_progFilterIdxList hpref
    (hasPolyTime_progTestBit hasPolyTime_foldIdx
      (hasPolyTime_comp hjU (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd)))
  exact hasPolyTime_pair (hasPolyTime_comp hx hasPolyTime_snd) hslice

private theorem filterIdxAux_take_lt_w (m : Nat) :
    ∀ (idx : Nat) (es : List Word),
      filterIdxAux (fun i _ => decide (i < m)) idx es = es.take (m - idx)
  | _, [] => by simp [filterIdxAux]
  | idx, e :: es => by
      simp only [filterIdxAux]
      by_cases h : idx < m
      · rw [show m - idx = (m - (idx + 1)) + 1 by omega, List.take_succ_cons]
        simp only [decide_eq_true h, ↓reduceIte, filterIdxAux_take_lt_w m (idx + 1) es]
      · rw [show m - idx = 0 by omega, List.take_zero]
        have hfl : decide (idx < m) = false := decide_eq_false h
        simp only [hfl, Bool.false_eq_true, ↓reduceIte]
        rw [filterIdxAux_take_lt_w m (idx + 1) es, show m - (idx + 1) = 0 by omega, List.take_zero]

private theorem filterIdxAux_wordBinarySlice (k : Nat) (L : List Word)
    (hlen : 2 ^ k ≤ L.length) (j : Fin k) :
    filterIdxAux (fun i _ => i.testBit j.val) 0 (L.take (2 ^ k)) =
      wordBinarySlice k (wordPrefixFamily k L) j := by
  have hlen_take : (L.take (2 ^ k)).length = 2 ^ k := by simp [Nat.min_eq_left hlen]
  have hgen : ∀ (m : Nat) (hm : m ≤ 2 ^ k),
      filterIdxAux (fun i _ => i.testBit j.val) (2 ^ k - m) ((L.take (2 ^ k)).drop (2 ^ k - m)) =
      (((List.finRange (2 ^ k)).drop (2 ^ k - m)).filter (fun i => i.val.testBit j.val)).map
        (wordPrefixFamily k L) := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [Nat.sub_zero, List.drop_eq_nil_of_le (by rw [hlen_take]),
          List.drop_eq_nil_of_le (by simp)]
        rfl
    | succ m ih =>
        intro hm
        have hpos : 2 ^ k - (m + 1) < 2 ^ k := by omega
        have hidxL : 2 ^ k - (m + 1) < L.length := Nat.lt_of_lt_of_le hpos hlen
        have hdrop1 : (L.take (2 ^ k)).drop (2 ^ k - (m + 1)) =
            L[2 ^ k - (m + 1)] :: (L.take (2 ^ k)).drop (2 ^ k - m) := by
          have h := List.drop_eq_getElem_cons (l := L.take (2 ^ k)) (i := 2 ^ k - (m + 1)) (by omega)
          rw [show 2 ^ k - (m + 1) + 1 = 2 ^ k - m by omega] at h
          rw [h]; simp [List.getElem_take]
        have hdrop2 : (List.finRange (2 ^ k)).drop (2 ^ k - (m + 1)) =
            ⟨2 ^ k - (m + 1), hpos⟩ :: (List.finRange (2 ^ k)).drop (2 ^ k - m) := by
          have h := List.drop_eq_getElem_cons (l := List.finRange (2 ^ k))
            (i := 2 ^ k - (m + 1)) (by simp [hpos])
          rw [show 2 ^ k - (m + 1) + 1 = 2 ^ k - m by omega] at h
          simpa using h
        rw [hdrop1, hdrop2, filterIdxAux, List.filter_cons,
          show 2 ^ k - (m + 1) + 1 = 2 ^ k - m by omega, ih (by omega)]
        cases hb : (2 ^ k - (m + 1)).testBit j.val
        · simp
        · simp only [↓reduceIte, List.map_cons]
          congr 1; simp [wordPrefixFamily, List.getD, hidxL]
  simpa [wordBinarySlice] using hgen (2 ^ k) (Nat.le_refl _)

/-- `WordProg` building the `k`-element `encodeList` of word-prefix binary disjunctions. -/
def progWordBuildBinaryDisj (xP kP pow2kP listP : WordProg) : WordProg :=
  .iter kP (.const [])
    (.pair (.comp (progWordBinaryDisjAt xP kP pow2kP listP) (.pair iterIdx iterOrig)) iterAcc)

/-- Exact semantics of `progWordBuildBinaryDisj`. -/
theorem run_progWordBuildBinaryDisj {xP kP pow2kP listP : WordProg} {z x : Word} {k : Nat}
    {L : List Word} (hx : xP.run z = x) (hk : kP.run z = unaryWord k)
    (hp2 : pow2kP.run z = unaryWord (2 ^ k)) (hL : listP.run z = encodeList L)
    (hlen : 2 ^ k ≤ L.length) :
    (progWordBuildBinaryDisj xP kP pow2kP listP).run z =
      encodeList (List.ofFn (fun j : Fin k =>
        pairWord x (encodeList (wordBinarySlice k (wordPrefixFamily k L) j)))) := by
  simp only [progWordBuildBinaryDisj, run_iter, run_const, hk, unaryWord_length]
  have haux : ∀ t : Nat, (ht : t ≤ k) →
      iterState (.pair (.comp (progWordBinaryDisjAt xP kP pow2kP listP) (.pair iterIdx iterOrig)) iterAcc)
        z [] t =
      encodeList (List.ofFn (fun r : Fin t =>
        pairWord x (encodeList (wordBinarySlice k (wordPrefixFamily k L) ⟨k - t + r.val, by omega⟩)))) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        rw [iterState, ih (by omega)]
        simp only [run_pair, run_comp, iterIdx, iterOrig, iterAcc, run_fst, run_snd,
          fstWord_pairWord, sndWord_pairWord]
        have hat : (progWordBinaryDisjAt xP kP pow2kP listP).run (pairWord (unaryWord t) z) =
            pairWord x (encodeList (wordBinarySlice k (wordPrefixFamily k L) ⟨k - 1 - t, by omega⟩)) := by
          simp only [progWordBinaryDisjAt, run_pair, run_comp, run_snd, sndWord_pairWord, hx,
            run_progFilterIdxList, run_progUnaryLt, run_progTestBit, run_progUnarySub, run_fst,
            run_const, foldIdx, fstWord_pairWord, hL, decodeList_encodeList, hp2, hk,
            unaryWord_length, List.headD_cons, filterIdxAux_take_lt_w, Nat.sub_zero,
            List.length_singleton, List.length_drop]
          congr 2
          exact filterIdxAux_wordBinarySlice k L hlen ⟨k - 1 - t, by omega⟩
        rw [hat]
        simp only [List.ofFn_succ, encodeList_cons]
        congr 1
        · congr 3; apply Fin.ext; dsimp; omega
        · congr 1; apply List.ext_getElem
          · simp
          · intro r h1 h2
            simp only [List.getElem_ofFn]
            congr 3; apply Fin.ext; dsimp; omega
  rw [haux k (Nat.le_refl k)]
  congr 1; apply List.ext_getElem
  · simp
  · intro i h1 h2; simp only [List.getElem_ofFn]; congr 3; apply Fin.ext; dsimp; omega

/-- `progWordBuildBinaryDisj` preserves polynomial time. -/
theorem hasPolyTime_progWordBuildBinaryDisj {xP kP pow2kP listP : WordProg}
    (hx : HasPolyTime xP) (hk : HasPolyTime kP) (hp2 : HasPolyTime pow2kP)
    (hL : HasPolyTime listP) :
    HasPolyTime (progWordBuildBinaryDisj xP kP pow2kP listP) := by
  have hat := hasPolyTime_progWordBinaryDisjAt hx hk hp2 hL
  rcases hk.output_poly with ⟨Ok, hOk⟩
  rcases hat.output_poly with ⟨Od, hOd⟩
  let argB : PolyBound := (Ok.add Ok).add ((PolyBound.linear 1).add (PolyBound.const 2))
  let elemB : PolyBound := Od.comp argB
  let perElem : PolyBound := (elemB.add elemB).add (PolyBound.const 2)
  refine hasPolyTime_iter hk (hasPolyTime_const [])
    (hasPolyTime_pair (hasPolyTime_comp hat (hasPolyTime_pair hasPolyTime_iterIdx hasPolyTime_iterOrig))
      hasPolyTime_iterAcc)
    ⟨Ok.mul perElem, fun z t ht => ?_⟩
  rw [run_const]
  have hlen_t : ∀ s : Nat, s ≤ (kP.run z).length →
      (iterState (.pair (.comp (progWordBinaryDisjAt xP kP pow2kP listP) (.pair iterIdx iterOrig)) iterAcc)
        z [] s).length ≤ s * (2 * elemB.eval z.length + 2) := by
    intro s
    induction s with
    | zero => intro _; simp [iterState]
    | succ s ih =>
        intro hs
        rw [iterState]
        have hstep_run :
            (WordProg.pair (.comp (progWordBinaryDisjAt xP kP pow2kP listP) (.pair iterIdx iterOrig))
              iterAcc).run (pairWord (unaryWord s) (pairWord (iterState
                (.pair (.comp (progWordBinaryDisjAt xP kP pow2kP listP) (.pair iterIdx iterOrig)) iterAcc)
                z [] s) z)) =
            pairWord ((progWordBinaryDisjAt xP kP pow2kP listP).run (pairWord (unaryWord s) z))
              (iterState (.pair (.comp (progWordBinaryDisjAt xP kP pow2kP listP) (.pair iterIdx iterOrig))
                iterAcc) z [] s) := by
          simp only [run_pair, run_comp, iterIdx, iterOrig, iterAcc, run_fst, run_snd,
            fstWord_pairWord, sndWord_pairWord]
        rw [hstep_run, pairWord_length]
        have harg : (pairWord (unaryWord s) z).length ≤ argB.eval z.length := by
          simp only [pairWord_length, unaryWord_length]
          have h1 := hOk z
          have ha := Ok.eval_add_le Ok z.length
          have hb := (PolyBound.linear 1).eval_add_le (PolyBound.const 2) z.length
          have hc := (Ok.add Ok).eval_add_le ((PolyBound.linear 1).add (PolyBound.const 2)) z.length
          simp only [PolyBound.eval_linear, PolyBound.eval_const, Nat.one_mul] at hb
          dsimp only [argB] at hc ⊢; omega
        have hd_le : ((progWordBinaryDisjAt xP kP pow2kP listP).run (pairWord (unaryWord s) z)).length ≤
            elemB.eval z.length :=
          Nat.le_trans (hOd _) (Nat.le_trans (Od.mono harg) (Od.eval_comp_le argB z.length))
        have ih' := ih (by omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
  have h1 := hlen_t t ht
  have hper : 2 * elemB.eval z.length + 2 ≤ perElem.eval z.length := by
    have ha := elemB.eval_add_le elemB z.length
    have hb := (elemB.add elemB).eval_add_le (PolyBound.const 2) z.length
    simp only [PolyBound.eval_const] at hb; dsimp only [perElem] at hb ⊢; omega
  rw [← Ok.eval_mul_eq perElem z.length]
  exact Nat.le_trans h1 (Nat.mul_le_mul (Nat.le_trans ht (hOk z)) hper)

/-- `WordProg` realizing one `pruneWordStep` on `pairWord st x`. -/
def progWordPruneStep (nP kP pow2kP f : WordProg) : WordProg :=
  let st := WordProg.fst
  let orig := WordProg.snd
  let halted := WordProg.comp .fst st
  let listW := WordProg.comp .snd st
  let nO := WordProg.comp nP orig
  let kO := WordProg.comp kP orig
  let p2O := WordProg.comp pow2kP orig
  let disjs := progWordBuildBinaryDisj orig kO p2O listW
  let bW := WordProg.comp f (.pair nO disjs)
  let allZero := progAllZeroPrefix kO bW
  let iStarU := WordProg.comp .snd (progBinToUnaryCapped p2O (progTakePrefixBits kO bW))
  let dropped := progFilterIdxList listW (progNot (.eqWord foldIdx (.comp iStarU (.comp .snd .snd))))
  .cond halted st
    (.cond (progUnaryLe p2O (progListLen listW))
      (.cond allZero (.const (pairWord [true] [])) (.pair (.const [false]) dropped))
      st)

/-- `progWordPruneStep` preserves polynomial time. -/
theorem hasPolyTime_progWordPruneStep {nP kP pow2kP f : WordProg}
    (hn : HasPolyTime nP) (hk : HasPolyTime kP) (hp2 : HasPolyTime pow2kP) (hf : HasPolyTime f) :
    HasPolyTime (progWordPruneStep nP kP pow2kP f) := by
  have hst := hasPolyTime_fst
  have horig := hasPolyTime_snd
  have hhalted := hasPolyTime_comp hasPolyTime_fst hst
  have hlistW := hasPolyTime_comp hasPolyTime_snd hst
  have hnO := hasPolyTime_comp hn horig
  have hkO := hasPolyTime_comp hk horig
  have hp2O := hasPolyTime_comp hp2 horig
  have hdisjs := hasPolyTime_progWordBuildBinaryDisj horig hkO hp2O hlistW
  have hbW := hasPolyTime_comp hf (hasPolyTime_pair hnO hdisjs)
  have hallZ := hasPolyTime_progAllZeroPrefix hkO hbW
  have hiStar := hasPolyTime_comp hasPolyTime_snd
    (hasPolyTime_progBinToUnaryCapped hp2O (hasPolyTime_progTakePrefixBits hkO hbW))
  have hdrop := hasPolyTime_progFilterIdxList hlistW
    (hasPolyTime_progNot (hasPolyTime_eqWord hasPolyTime_foldIdx
      (hasPolyTime_comp hiStar (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd))))
  exact hasPolyTime_cond hhalted hst
    (hasPolyTime_cond (hasPolyTime_progUnaryLe hp2O (hasPolyTime_progListLen hlistW))
      (hasPolyTime_cond hallZ (hasPolyTime_const _) (hasPolyTime_pair (hasPolyTime_const [false]) hdrop))
      hst)

/-- `WordProg` realizing `pruneWordFrontier` on `pairWord listW x`. -/
def progWordPruneFrontier (nP kP pow2kP f : WordProg) : WordProg :=
  .iter (progListLen .fst) (.pair (.const [false]) .fst)
    (.comp (progWordPruneStep nP kP pow2kP f) (.pair iterAcc (.comp .snd iterOrig)))

/-- Loop invariant for `progWordPruneFrontier` bounding header length, payload length, and pair tag. -/
theorem progWordPruneFrontier_iter_inv (nP kP p2P f : WordProg) (z : Word) (s : Nat) :
    let res := iterState (.comp (progWordPruneStep nP kP p2P f)
      (.pair iterAcc (.comp .snd iterOrig))) z (pairWord [false] (fstWord z)) s
    (fstWord res).length ≤ 1 ∧ (sndWord res).length ≤ (fstWord z).length ∧ isPairWord res = true := by
  induction s with
  | zero => simp [iterState]
  | succ s ih =>
      rw [iterState]
      generalize iterState (.comp (progWordPruneStep nP kP p2P f)
        (.pair iterAcc (.comp .snd iterOrig))) z (pairWord [false] (fstWord z)) s = prev at ih ⊢
      simp only [run_comp, run_pair, iterAcc, iterOrig, run_fst, run_snd, fstWord_pairWord,
        sndWord_pairWord]
      simp only [progWordPruneStep, run_cond, run_progUnaryLe, run_progListLen, run_comp, run_fst,
        run_snd, run_const, run_pair, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      split
      · exact ih
      · split
        · split
          · simp [isPairWord_pairWord]
          · refine ⟨by simp, ?_, isPairWord_pairWord _ _⟩
            rw [sndWord_pairWord, run_progFilterIdxList]
            simp only [run_comp, run_snd, run_fst, fstWord_pairWord]
            exact Nat.le_trans (encodeList_filterIdxAux_le _ 0 _)
              (Nat.le_trans (encodeList_decodeList_length_le (sndWord prev)) ih.2.1)
        · exact ih

/-- `progWordPruneFrontier` preserves polynomial time. -/
theorem hasPolyTime_progWordPruneFrontier {nP kP pow2kP f : WordProg}
    (hn : HasPolyTime nP) (hk : HasPolyTime kP) (hp2 : HasPolyTime pow2kP) (hf : HasPolyTime f) :
    HasPolyTime (progWordPruneFrontier nP kP pow2kP f) := by
  have hstep := hasPolyTime_comp (hasPolyTime_progWordPruneStep hn hk hp2 hf)
    (hasPolyTime_pair hasPolyTime_iterAcc (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterOrig))
  refine hasPolyTime_iter (hasPolyTime_progListLen hasPolyTime_fst)
    (hasPolyTime_pair (hasPolyTime_const [false]) hasPolyTime_fst) hstep
    ⟨(PolyBound.linear 1).add (PolyBound.const 4), fun z t _ => ?_⟩
  simp only [run_pair, run_const, run_fst]
  let res := iterState (.comp (progWordPruneStep nP kP pow2kP f)
    (.pair iterAcc (.comp .snd iterOrig))) z (pairWord [false] (fstWord z)) t
  have hres := progWordPruneFrontier_iter_inv nP kP pow2kP f z t
  have heq : res = pairWord (fstWord res) (sndWord res) := eq_pairWord_of_isPairWord hres.2.2
  have hlen : res.length = 2 * (fstWord res).length + (sndWord res).length + 2 := by
    rw [← pairWord_length (fstWord res) (sndWord res), ← heq]
  have hfst := fstWord_length_le z
  have ha := (PolyBound.linear 1).eval_add_le (PolyBound.const 4) z.length
  simp only [PolyBound.eval_linear, PolyBound.eval_const, Nat.one_mul] at ha
  have h1 : (fstWord res).length ≤ 1 := hres.1
  have h2 : (sndWord res).length ≤ (fstWord z).length := hres.2.1
  change res.length ≤ _
  omega

private theorem filterIdxAux_eraseIdx_w (target : Nat) :
    ∀ (idx : Nat) (es : List Word),
      filterIdxAux (fun i _ => !(unaryWord i == unaryWord target)) idx es =
        if idx ≤ target then es.eraseIdx (target - idx) else es
  | _, [] => by split <;> rfl
  | idx, e :: es => by
      simp only [filterIdxAux]
      by_cases hlt : idx < target
      · have hne : (unaryWord idx == unaryWord target) = false :=
          beq_eq_false_iff_ne.mpr (fun heq => by have := unaryWord_inj heq; omega)
        have hle1 : idx ≤ target := by omega
        have hle2 : idx + 1 ≤ target := by omega
        have hsub : target - idx = (target - (idx + 1)) + 1 := by omega
        simp only [hne, Bool.not_false, ↓reduceIte, hle1, hsub, List.eraseIdx_cons_succ]
        rw [filterIdxAux_eraseIdx_w target (idx + 1) es]; simp [hle2]
      · by_cases heq : idx = target
        · subst heq
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Nat.le_refl, Nat.sub_self, List.eraseIdx_zero, List.tail_cons]
          rw [filterIdxAux_eraseIdx_w idx (idx + 1) es]
          have hnot : ¬ (idx + 1 ≤ idx) := by omega
          simp [hnot]
        · have hne : (unaryWord idx == unaryWord target) = false :=
            beq_eq_false_iff_ne.mpr (fun h => heq (unaryWord_inj h))
          have hnot1 : ¬ (idx ≤ target) := by omega
          have hnot2 : ¬ (idx + 1 ≤ target) := by omega
          simp only [hne, Bool.not_false, ↓reduceIte, hnot1]
          rw [filterIdxAux_eraseIdx_w target (idx + 1) es]; simp [hnot2]

private theorem binToNat_ofFn_w :
    ∀ (k : Nat) (b : Fin k → Bool), binToNat (List.ofFn b) = bitsToNat k b
  | 0, _ => rfl
  | k + 1, b => by
      have hof : List.ofFn b =
          List.ofFn (fun j : Fin k => b ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ++
            [b ⟨k, Nat.lt_succ_self k⟩] := by
        apply List.ext_getElem
        · simp
        · intro i h1 _
          simp only [List.length_ofFn] at h1
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn, List.getElem_ofFn]
          · have hi : i = k := by omega
            subst hi
            rw [List.getElem_append_right (by simp), List.getElem_ofFn]; simp [List.length_ofFn]
      have hbin_app : ∀ (xs ys : Word), binToNat (xs ++ ys) = binToNat xs + 2 ^ xs.length * binToNat ys := by
        intro xs ys
        induction xs with
        | nil => simp [binToNat]
        | cons c cs ih =>
            simp only [List.cons_append, binToNat, List.length_cons, ih, Nat.pow_succ]
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ cs.length)]; omega
      rw [hof, hbin_app, binToNat_ofFn_w k, List.length_ofFn, bitsToNat]
      simp only [binToNat, Nat.mul_zero, Nat.add_zero]
      cases b ⟨k, Nat.lt_succ_self k⟩ <;> simp

/-- Exact semantics of `progWordPruneStep`. -/
theorem run_progWordPruneStep {nP kP pow2kP f : WordProg} {x : Word} {N k : Nat}
    (hn : nP.run x = unaryWord N) (hk : kP.run x = unaryWord k)
    (hp2 : pow2kP.run x = unaryWord (2 ^ k)) (st : WordFrontierState) :
    let cmp : (Fin k → List Word) → (Fin k → Bool) := fun fs j =>
      (f.run (pairWord (unaryWord N)
        (encodeList (List.ofFn (fun r => pairWord x (encodeList (fs r))))))).getD j.val false
    (progWordPruneStep nP kP pow2kP f).run (pairWord (encodeWordFrontier st) x) =
      encodeWordFrontier (pruneWordStep k cmp st) := by
  intro cmp
  cases st with
  | none => simp [progWordPruneStep, encodeWordFrontier, pruneWordStep]
  | some L =>
      simp only [progWordPruneStep, encodeWordFrontier, pruneWordStep, run_cond, run_progUnaryLe,
        run_progListLen, run_comp, run_fst, run_snd, run_const, run_pair, fstWord_pairWord,
        sndWord_pairWord, hp2, unaryWord_length, decodeList_encodeList, List.headD_cons,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hlen : 2 ^ k ≤ L.length
      · simp only [decide_eq_true hlen, ↓reduceIte]
        have hdisj :
            (progWordBuildBinaryDisj .snd (.comp kP .snd) (.comp pow2kP .snd) (.comp .snd .fst)).run
              (pairWord (pairWord [false] (encodeList L)) x) =
            encodeList (List.ofFn (fun j : Fin k =>
              pairWord x (encodeList (wordBinarySlice k (wordPrefixFamily k L) j)))) :=
          run_progWordBuildBinaryDisj (by simp) (by simp [hk]) (by simp [hp2]) (by simp) hlen
        let bWord := f.run (pairWord (unaryWord N)
          (encodeList (List.ofFn (fun j : Fin k =>
            pairWord x (encodeList (wordBinarySlice k (wordPrefixFamily k L) j))))))
        have hbW_eq :
            (WordProg.comp f (.pair (.comp nP .snd)
              (progWordBuildBinaryDisj .snd (.comp kP .snd) (.comp pow2kP .snd) (.comp .snd .fst)))).run
              (pairWord (pairWord [false] (encodeList L)) x) = bWord := by
          simp only [run_comp, run_pair, run_snd, sndWord_pairWord, hn, hdisj, bWord]
        have hkl : ((WordProg.comp kP .snd).run (pairWord (pairWord [false] (encodeList L)) x)).length = k := by
          simp [hk]
        have hallZ_eq :
            ((progAllZeroPrefix (.comp kP .snd)
              (.comp f (.pair (.comp nP .snd)
                (progWordBuildBinaryDisj .snd (.comp kP .snd) (.comp pow2kP .snd) (.comp .snd .fst))))).run
              (pairWord (pairWord [false] (encodeList L)) x)).headD false =
            isAllFalse k (cmp (wordBinarySlice k (wordPrefixFamily k L))) := by
          rw [run_progAllZeroPrefix, List.headD_cons]
          apply Bool.eq_iff_iff.mpr
          simp only [isAllFalse_eq_true_iff]
          constructor
          · intro h j; have hj := h ⟨j.val, by omega⟩; rw [hbW_eq] at hj; exact hj
          · intro h j; rw [hbW_eq]; exact h ⟨j.val, by omega⟩
        rw [hallZ_eq]
        by_cases hz : isAllFalse k (cmp (wordBinarySlice k (wordPrefixFamily k L))) = true
        · simp only [hlen, hz, ↓reduceIte]
        · simp only [hlen, hz, ↓reduceIte]
          rw [run_progFilterIdxList]
          simp only [run_comp, run_snd, run_fst, fstWord_pairWord, sndWord_pairWord, decodeList_encodeList]
          have hiStar :
              (WordProg.comp .snd (progBinToUnaryCapped (.comp pow2kP .snd)
                (progTakePrefixBits (.comp kP .snd)
                  (.comp f (.pair (.comp nP .snd)
                    (progWordBuildBinaryDisj .snd (.comp kP .snd) (.comp pow2kP .snd)
                      (.comp .snd .fst))))))).run
                (pairWord (pairWord [false] (encodeList L)) x) =
              unaryWord (bitsToNat k (cmp (wordBinarySlice k (wordPrefixFamily k L)))) := by
            rw [run_comp, run_snd, run_progBinToUnaryCapped, run_progTakePrefixBits, hbW_eq]
            have hp2l : ((WordProg.comp pow2kP .snd).run
                (pairWord (pairWord [false] (encodeList L)) x)).length = 2 ^ k := by simp [hp2]
            rw [hp2l, sndWord_pairWord]
            have hof_eq :
                List.ofFn (fun j : Fin ((WordProg.comp kP .snd).run
                    (pairWord (pairWord [false] (encodeList L)) x)).length => bWord.getD j.val false) =
                List.ofFn (cmp (wordBinarySlice k (wordPrefixFamily k L))) := by
              apply List.ext_getElem
              · simp [hk]
              · intro i h1 h2; simp [cmp, bWord]
            rw [hof_eq]
            have hle_bits : binToNat (List.ofFn (cmp (wordBinarySlice k (wordPrefixFamily k L)))) ≤ 2 ^ k := by
              rw [binToNat_ofFn_w]; exact Nat.le_of_lt (bitsToNat_lt k _)
            rw [binToUnaryCappedAux_exact (2 ^ k) _ hle_bits, binToNat_ofFn_w]
          have hfn_eq :
              (fun i (e : Word) =>
                ((progNot (.eqWord foldIdx (.comp (.comp .snd (progBinToUnaryCapped
                  (.comp pow2kP .snd) (progTakePrefixBits (.comp kP .snd)
                    (.comp f (.pair (.comp nP .snd)
                      (progWordBuildBinaryDisj .snd (.comp kP .snd) (.comp pow2kP .snd)
                        (.comp .snd .fst)))))))
                  (.comp .snd .snd)))).run
                  (pairWord (unaryWord i) (pairWord e (pairWord (pairWord [false] (encodeList L)) x)))).headD false) =
              (fun i _ =>
                !(unaryWord i == unaryWord (bitsToNat k (cmp (wordBinarySlice k (wordPrefixFamily k L)))))) := by
            funext i e
            simp only [run_progNot, run_eqWord, run_comp, foldIdx, run_fst, run_snd,
              fstWord_pairWord, sndWord_pairWord, hiStar, List.headD_cons]
          rw [hfn_eq, filterIdxAux_eraseIdx_w]; simp
      · simp [hlen]

/-- Exact semantics of `progWordPruneFrontier`. -/
theorem run_progWordPruneFrontier {nP kP pow2kP f : WordProg} {x : Word} {N k : Nat}
    (hn : nP.run x = unaryWord N) (hk : kP.run x = unaryWord k)
    (hp2 : pow2kP.run x = unaryWord (2 ^ k)) (L : List Word) :
    let cmp : (Fin k → List Word) → (Fin k → Bool) := fun fs j =>
      (f.run (pairWord (unaryWord N)
        (encodeList (List.ofFn (fun r => pairWord x (encodeList (fs r))))))).getD j.val false
    (progWordPruneFrontier nP kP pow2kP f).run (pairWord (encodeList L) x) =
      encodeWordFrontier (pruneWordFrontier k cmp L) := by
  intro cmp
  simp only [progWordPruneFrontier, run_iter, run_progListLen, run_pair, run_const, run_fst,
    fstWord_pairWord, decodeList_encodeList, unaryWord_length, pruneWordFrontier]
  have hcomm : ∀ (m : Nat) (s : WordFrontierState),
      pruneWordFrontierAux k cmp (m + 1) s = pruneWordStep k cmp (pruneWordFrontierAux k cmp m s) := by
    intro m; induction m with
    | zero => intro s; rfl
    | succ m ihm => intro s; exact ihm (pruneWordStep k cmp s)
  have haux : ∀ (t : Nat) (st : WordFrontierState),
      iterState (.comp (progWordPruneStep nP kP pow2kP f) (.pair iterAcc (.comp .snd iterOrig)))
        (pairWord (encodeList L) x) (encodeWordFrontier st) t =
      encodeWordFrontier (pruneWordFrontierAux k cmp t st) := by
    intro t; induction t with
    | zero => intro st; rfl
    | succ t ih =>
        intro st
        rw [iterState, ih st, hcomm t st]
        simp only [run_comp, run_pair, iterAcc, iterOrig, run_fst, run_snd, fstWord_pairWord,
          sndWord_pairWord]
        exact run_progWordPruneStep (f := f) hn hk hp2 (pruneWordFrontierAux k cmp t st)
  exact haux L.length (some L)

/-- `WordProg` realizing `expandWordFrontier L` on `encodeList L`. -/
def progExpandWordFrontier (listP : WordProg) : WordProg :=
  let pP := WordProg.comp .fst .snd
  progFlatMapIdxList listP
    (.pair (.append pP (.const [false])) (.pair (.append pP (.const [true])) (.const [])))

/-- Exact semantics of `progExpandWordFrontier`. -/
theorem run_progExpandWordFrontier {listP : WordProg} {x : Word} {L : List Word}
    (hL : listP.run x = encodeList L) :
    (progExpandWordFrontier listP).run x = encodeList (expandWordFrontier L) := by
  simp only [progExpandWordFrontier]
  rw [run_progFlatMapIdxList _ _ _ (fun _ e => ⟨[e ++ [false], e ++ [true]], by
    simp [encodeList]⟩), hL, decodeList_encodeList]
  congr 1
  have haux : ∀ (idx : Nat) (M : List Word),
      flatMapIdxAux (fun i e => decodeList
        ((WordProg.pair (.append (.comp .fst .snd) (.const [false]))
          (.pair (.append (.comp .fst .snd) (.const [true])) (.const []))).run
          (pairWord (unaryWord i) (pairWord e x)))) idx M =
      expandWordFrontier M := by
    intro idx M; induction M generalizing idx with
    | nil => rfl
    | cons p ps ih =>
        simp only [flatMapIdxAux, expandWordFrontier, List.flatMap_cons]
        rw [ih (idx + 1)]
        simp only [run_pair, run_append, run_comp, run_fst, run_snd, run_const,
          fstWord_pairWord, sndWord_pairWord]
        rw [show pairWord (p ++ [false]) (pairWord (p ++ [true]) []) =
          encodeList [p ++ [false], p ++ [true]] from rfl, decodeList_encodeList]
        rfl
  exact haux 0 L

/-- `progExpandWordFrontier` preserves polynomial time. -/
theorem hasPolyTime_progExpandWordFrontier {listP : WordProg} (hL : HasPolyTime listP) :
    HasPolyTime (progExpandWordFrontier listP) :=
  hasPolyTime_progFlatMapIdxList hL
    (hasPolyTime_pair
      (hasPolyTime_append (hasPolyTime_comp hasPolyTime_fst hasPolyTime_snd) (hasPolyTime_const [false]))
      (hasPolyTime_pair
        (hasPolyTime_append (hasPolyTime_comp hasPolyTime_fst hasPolyTime_snd) (hasPolyTime_const [true]))
        (hasPolyTime_const [])))

/-- Full concrete clocked `WordProg` deciding any `InNP` language `(V, q)` from any
`InPMc (fun N => a * Nat.log 2 N / b) (npDisjLang V q)` comparator `f`. -/
def progNPOgiharaDecider (a b : Nat) (V : WordProg) (q : PolyBound) (f : WordProg) : WordProg :=
  let mP := WordProg.append (progUnaryLen .id) (progPolyBound q .id)
  let nP := WordProg.comp (progOgiharaPadN a b) mP
  let kP := progDivConst b (progUnaryMul (.const (unaryWord a)) (progNatLog2 nP))
  let p2P := progPow2Capped nP kP
  let capP := progUnaryMul (.append nP nP) (.append (.const [true, true, true]) mP)
  let stepRaw : WordProg :=
    let halted := WordProg.comp .fst iterAcc
    let listW := WordProg.comp .snd iterAcc
    let hitNow := progAnyList listW (.comp V (.pair (.comp iterOrig .snd) .fst))
    let pruned := .comp (progWordPruneFrontier nP kP p2P f)
      (.pair (progExpandWordFrontier listW) iterOrig)
    .cond halted iterAcc (.cond hitNow (.const (pairWord [true] [])) pruned)
  let stepGuarded : WordProg :=
    .cond (progUnaryLe (.comp .snd stepRaw) (.comp capP iterOrig)) stepRaw
      (.const (pairWord [false] []))
  let roundsP := WordProg.comp (.cons true) (progPolyBound q .id)
  let initSt : WordProg := .const (pairWord [false] (pairWord [] []))
  .comp .fst (.iter roundsP initSt stepGuarded)

/-- `progNPOgiharaDecider a b V q f` runs in polynomial time. -/
theorem hasPolyTime_progNPOgiharaDecider {a b : Nat} (hb : 0 < b) {V : WordProg}
    (hV : HasPolyTime V) (q : PolyBound) {f : WordProg} (hf : HasPolyTime f) :
    HasPolyTime (progNPOgiharaDecider a b V q f) := by
  let mP := WordProg.append (progUnaryLen .id) (progPolyBound q .id)
  let nP := WordProg.comp (progOgiharaPadN a b) mP
  let kP := progDivConst b (progUnaryMul (.const (unaryWord a)) (progNatLog2 nP))
  let p2P := progPow2Capped nP kP
  let capP := progUnaryMul (.append nP nP) (.append (.const [true, true, true]) mP)
  have hm : HasPolyTime mP := hasPolyTime_append (hasPolyTime_progUnaryLen hasPolyTime_id)
    (hasPolyTime_progPolyBound q hasPolyTime_id)
  have hn : HasPolyTime nP := hasPolyTime_comp (hasPolyTime_progOgiharaPadN a b) hm
  have hk : HasPolyTime kP :=
    hasPolyTime_progDivConst hb (hasPolyTime_progUnaryMul (hasPolyTime_const _)
      (hasPolyTime_progNatLog2 hn))
  have hp2 : HasPolyTime p2P := hasPolyTime_progPow2Capped hn hk
  have hcap : HasPolyTime capP :=
    hasPolyTime_progUnaryMul (hasPolyTime_append hn hn)
      (hasPolyTime_append (hasPolyTime_const _) hm)
  have hpf := hasPolyTime_progWordPruneFrontier hn hk hp2 hf
  let stepRaw : WordProg :=
    .cond (.comp .fst iterAcc) iterAcc
      (.cond (progAnyList (.comp .snd iterAcc) (.comp V (.pair (.comp iterOrig .snd) .fst)))
        (.const (pairWord [true] []))
        (.comp (progWordPruneFrontier nP kP p2P f)
          (.pair (progExpandWordFrontier (.comp .snd iterAcc)) iterOrig)))
  let stepGuarded : WordProg :=
    .cond (progUnaryLe (.comp .snd stepRaw) (.comp capP iterOrig)) stepRaw
      (.const (pairWord [false] []))
  have hhit := hasPolyTime_progAnyList (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)
    (hasPolyTime_comp hV (hasPolyTime_pair (hasPolyTime_comp hasPolyTime_iterOrig hasPolyTime_snd)
      hasPolyTime_fst))
  have hexp := hasPolyTime_progExpandWordFrontier (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)
  have hraw : HasPolyTime stepRaw :=
    hasPolyTime_cond (hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc) hasPolyTime_iterAcc
      (hasPolyTime_cond hhit (hasPolyTime_const (pairWord [true] []))
        (hasPolyTime_comp hpf (hasPolyTime_pair hexp hasPolyTime_iterOrig)))
  have hguard : HasPolyTime stepGuarded :=
    hasPolyTime_cond (hasPolyTime_progUnaryLe (hasPolyTime_comp hasPolyTime_snd hraw)
      (hasPolyTime_comp hcap hasPolyTime_iterOrig)) hraw (hasPolyTime_const (pairWord [false] []))
  rcases hcap.output_poly with ⟨Ocap, hOcap⟩
  have hinv : ∀ (x : Word) (t : Nat),
      let res := iterState stepGuarded x (pairWord [false] (pairWord [] [])) t
      (fstWord res).length ≤ 1 ∧ (sndWord res).length ≤ max 2 (capP.run x).length ∧
        isPairWord res = true := by
    intro x t
    induction t with
    | zero => simp [iterState, pairWord_length]
    | succ t ih =>
        rw [iterState]
        generalize iterState stepGuarded x (pairWord [false] (pairWord [] [])) t = prev at ih ⊢
        simp only [stepGuarded, run_cond, run_progUnaryLe, run_comp, run_snd, run_const,
          iterOrig, sndWord_pairWord, List.headD_cons]
        by_cases hle : (sndWord (stepRaw.run (pairWord (unaryWord t) (pairWord prev x)))).length ≤
            (capP.run x).length
        · simp only [decide_eq_true hle, ↓reduceIte]
          have hraw_inv :
              (fstWord (stepRaw.run (pairWord (unaryWord t) (pairWord prev x)))).length ≤ 1 ∧
              isPairWord (stepRaw.run (pairWord (unaryWord t) (pairWord prev x))) = true := by
            simp only [stepRaw, run_cond, run_comp, run_fst, run_snd, run_const, iterAcc, iterOrig,
              fstWord_pairWord, sndWord_pairWord]
            split
            · exact ⟨ih.1, ih.2.2⟩
            · split
              · simp [isPairWord_pairWord]
              · simp only [progWordPruneFrontier, run_iter, run_pair, run_const, run_fst]
                exact ⟨(progWordPruneFrontier_iter_inv nP kP p2P f _ _).1,
                  (progWordPruneFrontier_iter_inv nP kP p2P f _ _).2.2⟩
          exact ⟨hraw_inv.1, Nat.le_trans hle (Nat.le_max_right _ _), hraw_inv.2⟩
        · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
            sndWord_pairWord, isPairWord_pairWord, List.length_singleton, List.length_nil]
          exact ⟨Nat.le_refl 1, Nat.zero_le _, trivial⟩
  refine hasPolyTime_comp hasPolyTime_fst
    (hasPolyTime_iter (hasPolyTime_comp (hasPolyTime_cons true) (hasPolyTime_progPolyBound q hasPolyTime_id))
      (hasPolyTime_const (pairWord [false] (pairWord [] []))) hguard
      ⟨Ocap.add (PolyBound.const 6), fun x t _ => ?_⟩)
  rw [run_const]
  let res := iterState stepGuarded x (pairWord [false] (pairWord [] [])) t
  have hr := hinv x t
  have heq : res = pairWord (fstWord res) (sndWord res) := eq_pairWord_of_isPairWord hr.2.2
  have hlen : res.length = 2 * (fstWord res).length + (sndWord res).length + 2 := by
    rw [← pairWord_length (fstWord res) (sndWord res), ← heq]
  have h1 := hOcap x
  have ha := Ocap.eval_add_le (PolyBound.const 6) x.length
  simp only [PolyBound.eval_const] at ha
  have hr1 : (fstWord res).length ≤ 1 := hr.1
  have hr2 : (sndWord res).length ≤ max 2 (capP.run x).length := hr.2.1
  change res.length ≤ _
  omega

/-- **Flagship Theorem 1c (`ogihara95_np_subset_pmc_clog_implies_p_eq_np`):**
**Unconditional `NP ⊆ P-mc(c log n) ⇒ P = NP` directly on concrete clocked `InNP`:**
For every pair of positive naturals `0 < a < b` (`c = a / b < 1`), if EVERY language in `InNP`
is polynomial-time `(a · ⌊log₂ N⌋ / b)`-membership comparable, then `∀ L, InNP L → InP L`. -/
theorem ogihara95_np_subset_pmc_clog_implies_p_eq_np {a b : Nat} (ha : 0 < a) (hab : a < b)
    (hNP : ∀ L : Word → Bool, InNP L → InPMc (fun N => a * Nat.log 2 N / b) L) :
    ∀ L : Word → Bool, InNP L → InP L := by
  intro L hL
  rcases hL with ⟨V, q, hV, hLspec⟩
  have hdisj_inNP : InNP (npDisjLang V q) := npDisjLang_inNP hV
  rcases hNP (npDisjLang V q) hdisj_inNP with ⟨f, hf, hfSpec⟩
  have hb : 0 < b := by omega
  refine ⟨progNPOgiharaDecider a b V q f, hasPolyTime_progNPOgiharaDecider hb hV q hf, fun x => ?_⟩
  let M := x.length + q.eval x.length
  let N := ogiharaPadN a b M
  let k := a * Nat.log 2 N / b
  obtain ⟨hk1, h2k_le_N, hbudget⟩ := ogihara95_padding_poly_bound ha hab M
  let cmp : (Fin k → List Word) → (Fin k → Bool) := fun fs j =>
    (f.run (pairWord (unaryWord N)
      (encodeList (List.ofFn (fun r => pairWord x (encodeList (fs r))))))).getD j.val false
  have hcmp_valid : ValidWordComparator k (q.eval x.length + 1) (hasWitnessExt V q x) cmp := by
    intro F hF
    have hlen_disj : ∀ j : Fin k,
        (pairWord x (encodeList (wordBinarySlice k F j))).length ≤ N := by
      intro j
      have hsl_len : (wordBinarySlice k F j).length ≤ 2 ^ k := by
        simp only [wordBinarySlice, List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have henc_le : (encodeList (wordBinarySlice k F j)).length ≤
          (wordBinarySlice k F j).length * (2 * (M + 1) + 2) :=
        encodeList_length_le fun p hp => by
          simp only [wordBinarySlice, List.mem_map] at hp
          rcases hp with ⟨i, _, rfl⟩
          have := hF i; omega
      have h1 : (encodeList (wordBinarySlice k F j)).length ≤ 2 ^ k * (2 * M + 4) :=
        Nat.le_trans henc_le (Nat.mul_le_mul hsl_len (by omega))
      have h2 : (pairWord x (encodeList (wordBinarySlice k F j))).length ≤
          2 * M + 2 + 2 ^ k * (2 * M + 4) := by
        rw [pairWord_length]; omega
      have h3 : 2 * M + 2 + 2 ^ k * (2 * M + 4) ≤ 32 * 2 ^ k * (k + 1) * (M + 4) ^ 2 := by
        have h2kp : 1 ≤ 2 ^ k := Nat.two_pow_pos k
        have hM4 : 2 * M + 4 ≤ 2 * (M + 4) := by omega
        have hsq : M + 4 ≤ (M + 4) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
        have h4 : 2 * M + 2 + 2 ^ k * (2 * M + 4) ≤ 2 ^ k * (4 * (M + 4)) := by
          have ha1 : 2 * M + 2 ≤ 2 ^ k * (2 * (M + 4)) :=
            Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (2 * (M + 4)) h2kp)
          have ha2 : 2 ^ k * (2 * M + 4) ≤ 2 ^ k * (2 * (M + 4)) :=
            Nat.mul_le_mul_left (2 ^ k) hM4
          calc
            2 * M + 2 + 2 ^ k * (2 * M + 4)
                ≤ 2 ^ k * (2 * (M + 4)) + 2 ^ k * (2 * (M + 4)) := Nat.add_le_add ha1 ha2
            _ = 2 ^ k * (4 * (M + 4)) := by rw [← Nat.mul_add]; congr 1; omega
        have h5 : 2 ^ k * (4 * (M + 4)) ≤ 32 * 2 ^ k * (k + 1) * (M + 4) ^ 2 := by
          have ha1 : 2 ^ k * 4 ≤ 32 * 2 ^ k * (k + 1) := by
            have h4le : 4 ≤ 32 * (k + 1) :=
              Nat.le_trans (by decide : 4 ≤ 32) (Nat.le_mul_of_pos_right 32 (Nat.succ_pos k))
            have hb1 : 2 ^ k * 4 ≤ 2 ^ k * (32 * (k + 1)) := Nat.mul_le_mul_left (2 ^ k) h4le
            rw [Nat.mul_comm 32 (2 ^ k), Nat.mul_assoc]; exact hb1
          have hb2 := Nat.mul_le_mul ha1 hsq
          rwa [Nat.mul_assoc] at hb2
        exact Nat.le_trans h4 h5
      exact Nat.le_trans h2 (Nat.le_trans h3 hbudget)
    have htuple := InPMc.applyTuple hfSpec N
      (fun j : Fin k => pairWord x (encodeList (wordBinarySlice k F j))) hlen_disj
    have hex : ∃ j : Fin k, npDisjLang V q (pairWord x (encodeList (wordBinarySlice k F j))) ≠
        cmp (wordBinarySlice k F) j := by
      by_contra hall
      apply htuple; funext j; by_contra hne; exact hall ⟨j, hne⟩
    rcases hex with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    simpa only [npDisjLang, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      decodeList_encodeList, Bool.true_and] using hj
  let mP := WordProg.append (progUnaryLen .id) (progPolyBound q .id)
  let nP := WordProg.comp (progOgiharaPadN a b) mP
  let kP := progDivConst b (progUnaryMul (.const (unaryWord a)) (progNatLog2 nP))
  let p2P := progPow2Capped nP kP
  let capP := progUnaryMul (.append nP nP) (.append (.const [true, true, true]) mP)
  have hm_run : mP.run x = unaryWord M := by
    simp only [mP, run_append, run_progUnaryLen, run_progPolyBound, run_id, unaryWord_add, M]
  have hn_run : nP.run x = unaryWord N := by
    simp only [nP, run_comp, run_progOgiharaPadN, hm_run, unaryWord_length, N]
  have hk_run : kP.run x = unaryWord k := by
    dsimp only [kP]
    rw [run_progDivConst hb,
      run_progUnaryMul_unary (run_const _ x)
        (by rw [run_progNatLog2, hn_run, unaryWord_length]), unaryWord_length]
  have hp2_run : p2P.run x = unaryWord (2 ^ k) := by
    dsimp only [p2P]
    rw [run_progPow2Capped, hk_run, hn_run, unaryWord_length, unaryWord_length,
      Nat.min_eq_left h2k_le_N]
  have hcap_run : capP.run x = unaryWord (2 * N * (M + 3)) := by
    simp only [capP]
    have h1 : (WordProg.append nP nP).run x = unaryWord (2 * N) := by
      simp [hn_run]; congr 1; omega
    have h2 : (WordProg.append (.const [true, true, true]) mP).run x = unaryWord (M + 3) := by
      simp only [run_append, run_const, hm_run]
      have : [true, true, true] = unaryWord 3 := rfl
      rw [this, unaryWord_add, Nat.add_comm]
    exact run_progUnaryMul_unary h1 h2
  let stepRaw : WordProg :=
    .cond (.comp .fst iterAcc) iterAcc
      (.cond (progAnyList (.comp .snd iterAcc) (.comp V (.pair (.comp iterOrig .snd) .fst)))
        (.const (pairWord [true] []))
        (.comp (progWordPruneFrontier nP kP p2P f)
          (.pair (progExpandWordFrontier (.comp .snd iterAcc)) iterOrig)))
  let stepGuarded : WordProg :=
    .cond (progUnaryLe (.comp .snd stepRaw) (.comp capP iterOrig)) stepRaw
      (.const (pairWord [false] []))
  have hloop_eq : ∀ r : Nat, r ≤ q.eval x.length + 1 →
      iterState stepGuarded x (pairWord [false] (pairWord [] [])) r =
        encodeWordFrontier (npOgiharaLoop V x k cmp r (some [[]])) := by
    intro r
    induction r with
    | zero => intro _; simp [iterState, npOgiharaLoop, encodeWordFrontier, encodeList]
    | succ r ih =>
        intro hr
        rw [iterState, ih (by omega)]
        have hinv_r := npOgiharaLoop_invariant hcmp_valid r (by omega)
        simp only [npOgiharaLoop, npOgiharaRound]
        cases hprev : npOgiharaLoop V x k cmp r (some [[]]) with
        | none =>
            simp only [stepGuarded, stepRaw, encodeWordFrontier, run_cond, run_progUnaryLe,
              run_comp, run_fst, run_snd, iterAcc, iterOrig, fstWord_pairWord, sndWord_pairWord,
              List.headD_cons, ↓reduceIte, List.length_nil, Nat.zero_le, decide_true]
        | some L =>
            rw [hprev] at hinv_r
            rcases hinv_r with ⟨hLlen, _⟩
            have hraw_eq :
                stepRaw.run (pairWord (unaryWord r) (pairWord (encodeWordFrontier (some L)) x)) =
                  encodeWordFrontier (if L.any (fun p => (V.run (pairWord x p)).headD false) then none
                    else pruneWordFrontier k cmp (expandWordFrontier L)) := by
              have hcond_fl :
                  ((WordProg.comp .fst iterAcc).run
                    (pairWord (unaryWord r) (pairWord (encodeWordFrontier (some L)) x))).headD false = false := by
                simp [iterAcc, encodeWordFrontier]
              have hhit_eq :
                  ((progAnyList (.comp .snd iterAcc) (.comp V (.pair (.comp iterOrig .snd) .fst))).run
                    (pairWord (unaryWord r) (pairWord (encodeWordFrontier (some L)) x))).headD false =
                  L.any (fun p => (V.run (pairWord x p)).headD false) := by
                simp [run_progAnyList, iterAcc, iterOrig, encodeWordFrontier]
              dsimp only [stepRaw]
              rw [run_cond, hcond_fl]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [run_cond, hhit_eq]
              cases hany : L.any (fun p => (V.run (pairWord x p)).headD false)
              · simp only [Bool.false_eq_true, ↓reduceIte, run_comp, run_pair]
                have hexp_eq :
                    (progExpandWordFrontier (.comp .snd iterAcc)).run
                      (pairWord (unaryWord r) (pairWord (encodeWordFrontier (some L)) x)) =
                    encodeList (expandWordFrontier L) :=
                  run_progExpandWordFrontier (by simp [iterAcc, encodeWordFrontier])
                have horig_eq : iterOrig.run
                    (pairWord (unaryWord r) (pairWord (encodeWordFrontier (some L)) x)) = x := by
                  simp [iterOrig]
                rw [hexp_eq, horig_eq]
                exact run_progWordPruneFrontier (f := f) hn_run hk_run hp2_run (expandWordFrontier L)
              · simp [encodeWordFrontier]
            have hcap_ok :
                (sndWord (encodeWordFrontier
                  (if L.any (fun p => (V.run (pairWord x p)).headD false) then none
                    else pruneWordFrontier k cmp (expandWordFrontier L)))).length ≤
                  (capP.run x).length := by
              rw [hcap_run, unaryWord_length]
              cases hany : L.any (fun p => (V.run (pairWord x p)).headD false)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hexp_len : ∀ p ∈ expandWordFrontier L, p.length ≤ q.eval x.length + 1 := by
                  intro p hp
                  simp only [expandWordFrontier, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                    or_false] at hp
                  rcases hp with ⟨u, hu, rfl | rfl⟩ <;> simp [hLlen u hu] <;> omega
                have hpr := pruneWordFrontier_spec hcmp_valid hexp_len
                cases hpf : pruneWordFrontier k cmp (expandWordFrontier L) with
                | none => simp [encodeWordFrontier]
                | some L' =>
                    rw [hpf] at hpr
                    rcases hpr with ⟨hL'lt, hsub, _⟩
                    simp only [encodeWordFrontier, sndWord_pairWord]
                    have henc_le : (encodeList L').length ≤ L'.length * (2 * (M + 1) + 2) :=
                      encodeList_length_le fun p hp => by have := hexp_len p (hsub p hp); omega
                    have hL'_le_N : L'.length ≤ N := Nat.le_trans (Nat.le_of_lt hL'lt) h2k_le_N
                    have hmul := Nat.mul_le_mul hL'_le_N (show 2 * (M + 1) + 2 ≤ 2 * (M + 3) by omega)
                    have hcomm : N * (2 * (M + 3)) = 2 * N * (M + 3) := by
                      rw [Nat.mul_left_comm N 2, ← Nat.mul_assoc]
                    omega
              · simp [encodeWordFrontier]
            simp only [stepGuarded, run_cond, run_progUnaryLe, run_comp, run_snd, iterOrig,
              sndWord_pairWord, hraw_eq, decide_eq_true hcap_ok, List.headD_cons, ↓reduceIte]
  have hdec :
      ((progNPOgiharaDecider a b V q f).run x).headD false =
        (npOgiharaLoop V x k cmp (q.eval x.length + 1) (some [[]])).isNone := by
    simp only [progNPOgiharaDecider, run_comp, run_fst, run_iter, run_cons, run_progPolyBound,
      run_id, run_const, List.length_cons, unaryWord_length]
    change (fstWord (iterState stepGuarded x (pairWord [false] (pairWord [] []))
        (q.eval x.length + 1))).headD false = _
    rw [hloop_eq (q.eval x.length + 1) (Nat.le_refl _)]
    cases npOgiharaLoop V x k cmp (q.eval x.length + 1) (some [[]]) <;>
      simp [encodeWordFrontier]
  rw [hdec]
  apply Bool.eq_iff_iff.mpr
  rw [npOgiharaLoop_correct hcmp_valid, hasWitnessExt_eq_true_iff, hLspec x]
  simp

/-- **Contrapositive `P ≠ NP` Lower Bound (`ogihara95_np_not_subset_pmc_clog_of_p_ne_np`):**
If `P ≠ NP` (there exists `L ∈ InNP` with `¬ InP L`), then for every rational constant
`0 < a / b < 1`, there exists `L' ∈ InNP` that is NOT `(a · ⌊log₂ N⌋ / b)`-membership
comparable. -/
theorem ogihara95_np_not_subset_pmc_clog_of_p_ne_np
    (hneq : ∃ L : Word → Bool, InNP L ∧ ¬ InP L) :
    ∀ a b : Nat, 0 < a → a < b →
      ∃ L' : Word → Bool, InNP L' ∧ ¬ InPMc (fun N => a * Nat.log 2 N / b) L' := by
  intro a b ha hab
  by_contra hnone
  have hall : ∀ L : Word → Bool, InNP L → InPMc (fun N => a * Nat.log 2 N / b) L := by
    intro L hL
    by_contra hnot
    exact hnone ⟨L, hL, hnot⟩
  rcases hneq with ⟨L, hL, hnotP⟩
  exact hnotP (ogihara95_np_subset_pmc_clog_implies_p_eq_np ha hab hall L hL)

/-! ## Section 4: Flagship Theorem 3 (Sharpness of `c < 1`, All-Zero Vector, & `decide` Witnesses) -/

/-- **Flagship Theorem 3a (`ogihara95_c_eq_1_padding_fails`):**
Exact critical-exponent sharpness of Ogihara's `N = n^{1/(1 - c)}` padding method at `c = 1`:
for every padding length `N ≥ 1` and every `n ≥ 4`, setting `k := Nat.log 2 N` (`c = 1`)
forces BOTH `2 ^ k > N / 2` AND `2 ^ (k - 1) * n > N`. Thus a binary disjunction of
`2 ^ (k - 1)` subformulas of size `n ≥ 4` strictly exceeds the padding bound `N` for EVERY
choice of `N ≥ 1`. -/
theorem ogihara95_c_eq_1_padding_fails {N n : Nat} (hN : 1 ≤ N) (hn : 4 ≤ n) :
    let k := Nat.log 2 N
    2 ^ k > N / 2 ∧ 2 ^ (k - 1) * n > N := by
  intro k
  have hlt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  constructor
  · omega
  · by_cases hN1 : N = 1
    · subst hN1; simp [k]; omega
    · have hk1 : 1 ≤ k := by
        have h2le : 2 ^ 1 ≤ N := by omega
        have h := Nat.log_mono_right (b := 2) h2le
        rwa [Nat.log_pow (by omega)] at h
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
      have h4 : 4 * 2 ^ (k - 1) > N := by omega
      have hmul : 4 * 2 ^ (k - 1) ≤ 2 ^ (k - 1) * n := by
        rw [Nat.mul_comm (2 ^ (k - 1)) n]
        exact Nat.mul_le_mul_right (2 ^ (k - 1)) hn
      omega

/-- **Flagship Theorem 3b (`ogihara95_c_eq_1_encoded_disj_fails`):**
Under our concrete bit-doubling encoding (where each subformula of bit-length `n ≥ 1` occupies
at least `2 * n + 2 ≥ 4` bits in an `encodeList`), setting `c = 1` (`k = Nat.log 2 N`) violates
the padding budget `2 ^ (k - 1) * (2 * n + 2) > N` for EVERY `N ≥ 1` and EVERY `n ≥ 1`, and
likewise `2 ^ k * n > N` for every `N ≥ 1` and `n ≥ 2`. -/
theorem ogihara95_c_eq_1_encoded_disj_fails {N n : Nat} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    let k := Nat.log 2 N
    2 ^ k > N / 2 ∧ 2 ^ (k - 1) * (2 * n + 2) > N ∧ (2 ≤ n → 2 ^ k * n > N) := by
  intro k
  have h1 := ogihara95_c_eq_1_padding_fails hN (show 4 ≤ 2 * n + 2 by omega)
  have hlt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  refine ⟨h1.1, h1.2, fun hn2 => ?_⟩
  have hmul : 2 ^ k * 2 ≤ 2 ^ k * n := Nat.mul_le_mul_left (2 ^ k) hn2
  omega

/-- Concrete `1`-variable satisfiable CNF formula `(x₀)`. -/
def unitSatCNF : CNFFormula := ⟨1, [[(0, true)]]⟩

/-- Concrete `1`-variable unsatisfiable CNF formula containing the empty clause `[]`. -/
def unitUnsatCNF : CNFFormula := ⟨1, [[]]⟩

/-- `unitSatCNF` is satisfiable. -/
theorem isSat_unitSatCNF : isSat unitSatCNF :=
  ⟨fun _ => true, by decide⟩

/-- `unitUnsatCNF` is unsatisfiable. -/
theorem not_isSat_unitUnsatCNF : ¬ isSat unitUnsatCNF := by
  rintro ⟨α, hα⟩
  simp [unitUnsatCNF, evalCNF, evalClause] at hα

/-- Concrete `k = 2` family of four `1`-variable formulas where only index `0` is satisfiable. -/
def onlyZeroSatFamily : Fin 4 → CNFFormula :=
  fun i => if i.val = 0 then unitSatCNF else unitUnsatCNF

/-- **Flagship Theorem 3c (`zero_vector_forces_sat_witness`):**
Exact structural sharpness of the all-zero forbidden vector `b = 0^k` vs. nonzero `b ≠ 0^k`
at `k = 2`:
1. For EVERY nonzero index `i₀ ∈ {1, 2, 3}`, there is a concrete family `F : Fin 4 → CNFFormula`
   such that `b = (false, false)` IS a valid forbidden vector, `F i₀` is the UNIQUE satisfiable
   formula (so dropping `F i₀` breaks satisfiability!), while halting with `true` is exact.
2. Conversely, for EVERY nonzero vector `b : Fin 2 → Bool` (`∃ j, b j = true`), halting with
   `true` is UNSOUND: on the all-UNSAT family `fun _ => unitUnsatCNF`, `b` is a valid forbidden
   vector yet NO formula in the family is satisfiable.
3. On `onlyZeroSatFamily` (where index `0` is the UNIQUE satisfiable formula),
   `b = (false, false)` CANNOT be forbidden (every binary disjunction is unsatisfiable),
   every nonzero `b ≠ (false, false)` IS valid, and dropping index `0` breaks satisfiability
   whereas dropping index `bitsToNatFin 2 b` preserves index `0`. -/
theorem zero_vector_forces_sat_witness :
    (∀ i₀ : Fin 4, i₀ ≠ ⟨0, Nat.zero_lt_succ 3⟩ →
      ∃ F : Fin 4 → CNFFormula,
        (∃ j : Fin 2, ¬ (isSat (binaryDisj 2 F j) ↔ false = true)) ∧
        (∃ i : Fin 4, isSat (F i)) ∧
        ¬ (∃ i : Fin 4, i ≠ i₀ ∧ isSat (F i))) ∧
    (∀ b : Fin 2 → Bool, (∃ j : Fin 2, b j = true) →
      (∃ j : Fin 2, ¬ (isSat (binaryDisj 2 (fun _ => unitUnsatCNF) j) ↔ b j = true)) ∧
      ¬ (∃ i : Fin 4, isSat ((fun _ : Fin 4 => unitUnsatCNF) i))) ∧
    ((∀ j : Fin 2, ¬ isSat (binaryDisj 2 onlyZeroSatFamily j)) ∧
      (∀ b : Fin 2 → Bool, (∃ j : Fin 2, b j = true) →
        (∃ j : Fin 2, ¬ (isSat (binaryDisj 2 onlyZeroSatFamily j) ↔ b j = true)) ∧
        (∃ i : Fin 4, i ≠ bitsToNatFin 2 b ∧ isSat (onlyZeroSatFamily i))) ∧
      ¬ (∃ i : Fin 4, i ≠ ⟨0, Nat.zero_lt_succ 3⟩ ∧ isSat (onlyZeroSatFamily i))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i₀ hi₀
    let F : Fin 4 → CNFFormula := fun i => if i = i₀ then unitSatCNF else unitUnsatCNF
    refine ⟨F, ?_, ⟨i₀, by simp [F, isSat_unitSatCNF]⟩, ?_⟩
    · have hbit : ∃ j : Fin 2, i₀.val.testBit j.val = true := by
        have hne : i₀.val ≠ 0 := fun h => hi₀ (Fin.ext h)
        have hlt : i₀.val < 4 := i₀.isLt
        have hcases : i₀.val = 1 ∨ i₀.val = 2 ∨ i₀.val = 3 := by omega
        rcases hcases with h1 | h2 | h3
        · exact ⟨⟨0, by decide⟩, by rw [h1]; decide⟩
        · exact ⟨⟨1, by decide⟩, by rw [h2]; decide⟩
        · exact ⟨⟨0, by decide⟩, by rw [h3]; decide⟩
      rcases hbit with ⟨j, hj⟩
      refine ⟨j, fun hiff => ?_⟩
      have hsat_j : isSat (binaryDisj 2 F j) :=
        (isSat_binaryDisj_iff 2 F j).mpr ⟨i₀, hj, by simp [F, isSat_unitSatCNF]⟩
      exact absurd (hiff.mp hsat_j) (by decide)
    · rintro ⟨i, hne, hsat⟩
      simp only [F, hne, ↓reduceIte] at hsat
      exact not_isSat_unitUnsatCNF hsat
  · intro b ⟨j, hbj⟩
    refine ⟨⟨j, fun hiff => ?_⟩, fun ⟨_, hs⟩ => not_isSat_unitUnsatCNF hs⟩
    have hsat_j : isSat (binaryDisj 2 (fun _ => unitUnsatCNF) j) := hiff.mpr hbj
    obtain ⟨_, _, hs⟩ := (isSat_binaryDisj_iff 2 (fun _ => unitUnsatCNF) j).mp hsat_j
    exact not_isSat_unitUnsatCNF hs
  · have hno_disj : ∀ j : Fin 2, ¬ isSat (binaryDisj 2 onlyZeroSatFamily j) := by
      intro j hsat
      obtain ⟨i, hbit, hi_sat⟩ := (isSat_binaryDisj_iff 2 onlyZeroSatFamily j).mp hsat
      have hne0 : i.val ≠ 0 := by
        intro h0; rw [h0] at hbit; simp at hbit
      simp only [onlyZeroSatFamily, hne0, ↓reduceIte] at hi_sat
      exact not_isSat_unitUnsatCNF hi_sat
    refine ⟨hno_disj, fun b ⟨j, hbj⟩ => ⟨⟨j, fun hiff => hno_disj j (hiff.mpr hbj)⟩, ?_⟩, ?_⟩
    · refine ⟨⟨0, Nat.zero_lt_succ 3⟩, ?_, by simp [onlyZeroSatFamily, isSat_unitSatCNF]⟩
      intro heq
      have hval : 0 = (bitsToNatFin 2 b).val := congrArg Fin.val heq
      have ht := bitsToNat_testBit 2 b j
      rw [← bitsToNatFin_val, ← hval] at ht
      simp [hbj] at ht
    · rintro ⟨i, hne, hsat⟩
      have hne0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp only [onlyZeroSatFamily, hne0, ↓reduceIte] at hsat
      exact not_isSat_unitUnsatCNF hsat

/-- Depth-`d` binary divide-and-conquer universal quantifier over `0 ≤ m < 2 ^ d` (recursion
depth `d`, avoiding linear-list recursion limits in kernel `decide`). -/
def forallPow2 : Nat → (Nat → Bool) → Bool
  | 0, p => p 0
  | d + 1, p => forallPow2 d (fun m => p (2 * m)) && forallPow2 d (fun m => p (2 * m + 1))

/-- Exact soundness/completeness of `forallPow2`: `forallPow2 d p = true` iff `∀ m < 2 ^ d, p m = true`. -/
theorem forallPow2_eq_true_iff :
    ∀ (d : Nat) (p : Nat → Bool), forallPow2 d p = true ↔ ∀ m : Nat, m < 2 ^ d → p m = true
  | 0, p => by
      simp only [forallPow2, Nat.pow_zero]
      constructor
      · intro h m hm
        have hm0 : m = 0 := by omega
        subst hm0; exact h
      · intro h; exact h 0 (by omega)
  | d + 1, p => by
      simp only [forallPow2, Bool.and_eq_true, forallPow2_eq_true_iff d]
      constructor
      · rintro ⟨he, ho⟩ m hm
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        by_cases hmod : m % 2 = 0
        · have : m = 2 * (m / 2) := by omega
          rw [this]; exact he (m / 2) (by omega)
        · have : m = 2 * (m / 2) + 1 := by omega
          rw [this]; exact ho (m / 2) (by omega)
      · intro hall
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        exact ⟨fun m hm => hall (2 * m) (by omega), fun m hm => hall (2 * m + 1) (by omega)⟩

/-- Single `(mask, bmask)` case check for Ogihara's binary-disjunction pruning lemma at `k`. -/
def checkPruneCase (k mask bmask : Nat) : Bool :=
  let sliceSat (j : Nat) : Bool :=
    !(forallPow2 k (fun i => !(i.testBit j && mask.testBit i)))
  let isValid : Bool := (List.range k).any fun j => sliceSat j != bmask.testBit j
  if !isValid then true
  else if bmask == 0 then
    !(forallPow2 k (fun i => !(mask.testBit i)))
  else
    let anyAll : Bool := !(forallPow2 k (fun i => !(mask.testBit i)))
    let anyDrop : Bool := !(forallPow2 k (fun i => !((i != bmask) && mask.testBit i)))
    anyAll == anyDrop

/-- Computable truth-table verifier checking Ogihara's binary-disjunction pruning theorem across
ALL `2 ^ (2 ^ k)` boolean truth vectors `v` (`mask < 2 ^ (2 ^ k)`) and ALL `2 ^ k` candidate
forbidden vectors `b` (`bmask < 2 ^ k`). -/
def checkAllPruneCases (k : Nat) : Bool :=
  forallPow2 (2 ^ k) fun mask => forallPow2 k fun bmask => checkPruneCase k mask bmask

/-- **Kernel-Checked `decide` Witness 1 (`ogihara95_exhaustive_k2_decide`):**
Exhaustively verifies Ogihara's binary-disjunction pruning lemma at `k = 2` (`2 ^ 2 = 4`
formulas, all `16` truth vectors × all `4` candidate forbidden vectors `b`). -/
theorem ogihara95_exhaustive_k2_decide : checkAllPruneCases 2 = true := by
  decide

/-- **Kernel-Checked `decide` Witness 2 (`ogihara95_exhaustive_k3_decide`):**
Exhaustively verifies Ogihara's binary-disjunction pruning lemma at `k = 3` (`2 ^ 3 = 8`
formulas, all `256` truth vectors × all `8` candidate forbidden vectors `b` — `2,048` cases). -/
theorem ogihara95_exhaustive_k3_decide : checkAllPruneCases 3 = true := by
  decide

/-- Concrete `3`-variable satisfiable CNF formula:
`(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₂) ∧ (¬x₁ ∨ ¬x₂) ∧ (x₀ ∨ x₂)` (satisfied by `x₀ = true, x₁ = false, x₂ = true`). -/
def sampleSat3CNF : CNFFormula :=
  ⟨3, [[(0, true), (1, true)], [(0, false), (2, true)],
       [(1, false), (2, false)], [(0, true), (2, true)]]⟩

/-- Concrete `3`-variable unsatisfiable CNF formula (all 8 assignments falsified via 4 clauses
blocking `x₀=0`, `x₀=1 ∧ x₁=0`, `x₀=1 ∧ x₁=1 ∧ x₂=0`, and `x₀=1 ∧ x₁=1 ∧ x₂=1`). -/
def sampleUnsat3CNF : CNFFormula :=
  ⟨3, [[(0, true)], [(0, false), (1, true)],
       [(0, false), (1, false), (2, true)], [(0, false), (1, false), (2, false)]]⟩

/-- Concrete valid `k = 2` comparator flipping bit `0` and preserving bit `1`
(`(¬isSatBool (fs 0), isSatBool (fs 1))`), exercising both nonzero erasure and all-zero halting. -/
def sampleCmp2 (fs : Fin 2 → CNFFormula) (j : Fin 2) : Bool :=
  if j.val = 0 then !(isSatBool (fs j)) else isSatBool (fs j)

/-- **Kernel-Checked `decide` Witness 3 (`ogihara95_sat_decider_3var_sat_decide`):**
End-to-end execution of `ogihara95_sat_decider` with `k = 2` and `sampleCmp2` on `sampleSat3CNF`
returns `true`, matching `isSatBool sampleSat3CNF = true`. -/
theorem ogihara95_sat_decider_3var_sat_decide :
    ogihara95_sat_decider 2 sampleCmp2 sampleSat3CNF = true ∧
    isSatBool sampleSat3CNF = true ∧
    sampleSat3CNF.WellFormed = true := by
  decide

/-- **Kernel-Checked `decide` Witness 4 (`ogihara95_sat_decider_3var_unsat_decide`):**
End-to-end execution of `ogihara95_sat_decider` with `k = 2` and `sampleCmp2` on `sampleUnsat3CNF`
returns `false`, matching `isSatBool sampleUnsat3CNF = false`. -/
theorem ogihara95_sat_decider_3var_unsat_decide :
    ogihara95_sat_decider 2 sampleCmp2 sampleUnsat3CNF = false ∧
    isSatBool sampleUnsat3CNF = false ∧
    sampleUnsat3CNF.WellFormed = true := by
  decide

end PNP.Ogihara95CLogCollapseAndSharpnessTheorem
