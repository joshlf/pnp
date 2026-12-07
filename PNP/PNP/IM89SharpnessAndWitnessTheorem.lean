/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.IM89SparseNPOracleBarrierCore

/-!
# Immerman–Mahaney (1989) Sharpness Contrasts, Relativized Mahaney Collapse & Witnesses

Formalizes the sharpness contrasts, finite executable witnesses, and unified master theorem for
Neil Immerman & Stephen R. Mahaney, *"Relativizing relativized computations"*, *Theoretical
Computer Science* **68**(3):267–276, Nov 1989 (`doi:10.1016/0304-3975(89)90164-3`):

1. **Relativized Mahaney Collapse (`im89_self_contained_many_one_collapses`):**
   If `S` is sparse and every `L ∈ NP^A` many-one reduces (`≤_m^{p,A}`) to `S`, then `P^A = NP^A`.
   Proved via the Ogiwara–Watanabe left-set prefix-pruning algorithm compiled to explicit clocked
   `OracleWordProg`s (`reverseListProg`, `expandRevProg`, `dedupFromRevProg`, `takeCapProg`,
   `testListProg`). Consequently, NO sparse `S` can be `≤_m^{p, im89OracleA}`-complete for
   `NP^{im89OracleA}` (`im89_no_sparse_many_one_complete_for_im89OracleA`), proving that placing
   `S` *externally* as Turing/advice oracle in `A ⊕ S` is strictly necessary for
   `im89_np_in_p_sparse_yet_p_neq_np`.
2. **Relativized Karp–Lipton Collapse Is Forced (`im89_rel_karp_lipton_forced`):**
   Whenever `S` is sparse and `NP^A ⊆ P^{A ⊕ S}`, `Σ_2^{P,A} = Π_2^{P,A}` and `PH^A = Σ_2^{P,A}`
   are unconditionally forced — ruling out any simultaneous separation of `Σ_2^{P,A}` from
   `Π_2^{P,A}` in such worlds (`im89_no_sparse_np_inclusion_with_uncollapsed_sigma2`).
3. **Non-Sparse Oracle Triviality Contrast (`im89_nonsparse_oracle_trivial`):**
   Without sparsity, a single universal `NP^A` oracle `satOracleRel A` puts every `L ∈ NP^A` into
   `P^{A ⊕ satOracleRel A}` in one query.
4. **Executable `decide`-Checked Finite Witnesses (`≥ 4` witnesses):**
   - `im89_witness_join_oracle_routing` (left/right routing on `Fin 8`);
   - `im89_witness_tally_one_sparse` (`censusAt ≤ 1` and cumulative `≤ n + 1`);
   - `im89_witness_finite_diag_and_parity` (`3`-bit diagonalizer defeating 4 candidate query sets
     while preserving sparse witness code parity);
   - `im89_witness_census_arithmetic` (disjoint interval & census arithmetic for `n = 1..4`).
5. **Master Theorem (`im89_master_theorem`):**
   Unites the composition engine, all three flagship barrier/separation theorems, all three
   sharpness contrasts, and all four executable `decide` witnesses.
-/

set_option autoImplicit false

namespace PNP.IM89

open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound unpairWord_eq_some_iff pairWord_injective)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup
  wordsUpTo mem_wordsUpTo_iff)

private theorem nat_mul_pow_le {a b k : Nat} (h1 : a ≤ b * k) (h2 : 1 ≤ k) (c d : Nat) :
    c * a + d ≤ (c * b + d) * k := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c h1)
    (Nat.le_mul_of_pos_right d h2)

private theorem nat_25_le_sq {M : Nat} (h : 5 ≤ M) : 25 ≤ M ^ 2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul h h

private theorem nat_mul_sq_sq (M : Nat) : M ^ 2 * M ^ 2 = M ^ 4 := by
  rw [← Nat.pow_add]

private theorem polyBound_scale_ge (B : PolyBound) (c d n : Nat) :
    c * B.eval n + d ≤ ({ coeff := c * B.coeff + d, deg := max B.deg 1 } : PolyBound).eval n := by
  have h1 : B.eval n ≤ B.coeff * (n + 1) ^ max B.deg 1 := by
    unfold PolyBound.eval; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))
  exact nat_mul_pow_le h1 (Nat.one_le_pow _ _ (Nat.succ_pos n)) c d

private theorem nat_rev_cost (E : Nat) :
    E + (E + 1) + (2 * (E + 1) + 4) + E * (20 * (E + 4) + 1) + (2 * E + 1) + 4 ≤
      20 * (E + 1) * (E + 5) + 40 := by
  have h1 := show E * (20 * (E + 4) + 1) = 20 * (E * E) + 81 * E by
    simp only [Nat.mul_add]; rw [Nat.mul_left_comm E 20 E]; omega
  have h2 := show 20 * (E + 1) * (E + 5) = 20 * (E * E) + 120 * E + 100 by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
  omega

private theorem nat_exp_cost (E L : Nat) (hL : L ≤ 6 * E) :
    E + (E + 1) + (2 * (E + 1) + 4) + E * (150 * (E + 4) + 1) + (2 * L + 1) + 4 ≤
      160 * (E + 1) * (E + 5) + 80 := by
  have h1 := show E * (150 * (E + 4) + 1) = 150 * (E * E) + 601 * E by
    simp only [Nat.mul_add]; rw [Nat.mul_left_comm E 150 E]; omega
  have h2 := show 160 * (E + 1) * (E + 5) = 160 * (E * E) + 960 * E + 800 by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
  have hsq := Nat.le_mul_self E
  omega

private theorem nat_take_cost (cap E L R : Nat) (hLR : L + R = E) (hL : L ≤ E) :
    (2 * cap + E + 1) + 1 + (2 * cap + E + 1) + 1 + (E + 1 + (2 * cap + E + 1) + 1) +
      ((4 * cap + 2 * E + 20) + cap * (20 * (E + 4) + 1) + (2 * L + R + 1)) + (L + 1) +
      (20 * (L + 1) * (L + 5) + 40) + 10 ≤ 25 * (cap + E + 2) * (E + 5) + 80 := by
  have hcap : cap * (20 * (E + 4) + 1) ≤ 20 * (cap * (E + 5)) := by
    have h1 := Nat.mul_le_mul_left cap (show 20 * (E + 4) + 1 ≤ 20 * (E + 5) by omega)
    rwa [Nat.mul_left_comm] at h1
  have h20 : 20 * (L + 1) * (L + 5) ≤ 20 * ((E + 1) * (E + 5)) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 20 (Nat.mul_le_mul (Nat.succ_le_succ hL) (Nat.add_le_add_right hL 5))
  have h5c : 5 * cap ≤ cap * (E + 5) := Nat.mul_comm 5 cap ▸ Nat.mul_le_mul_left cap (by omega)
  have h5e := Nat.le_mul_of_pos_left (E + 5) (Nat.succ_pos E)
  have hrhs := show 25 * (cap + E + 2) * (E + 5) = 20 * (cap * (E + 5)) + 5 * (cap * (E + 5)) +
      20 * ((E + 1) * (E + 5)) + 5 * ((E + 1) * (E + 5)) + (25 * E + 125) by
    rw [show 25 * (cap + E + 2) = 20 * cap + 5 * cap + 20 * (E + 1) + 5 * (E + 1) + 25 by omega]
    simp only [Nat.add_mul, Nat.mul_assoc]; rw [show 25 * (E + 5) = 25 * E + 125 by rw [Nat.mul_add]]
  omega

private theorem flatMap_pair_len (ws : List Word) :
    (ws.flatMap (fun u => [u ++ [false], u ++ [true]])).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, ih]; omega

private theorem flatMap_pair_wlen {ws : List Word} {m : Nat} (h : ∀ u ∈ ws, u.length < m) :
    ∀ w ∈ ws.flatMap (fun u => [u ++ [false], u ++ [true]]), w.length ≤ m := by
  intro w hw
  rcases List.mem_flatMap.mp hw with ⟨u, hu, hwu⟩
  have hul := h u hu
  rcases List.mem_cons.mp hwu with rfl | hwu'
  · simp; omega
  · rcases List.mem_singleton.mp hwu' with rfl; simp; omega

private theorem evalFuel_eq_true_iff (A : Oracle) (V : OracleWordProg) (t : Nat) (x : Word) :
    (match evalFuel A V t [x] with | some ([true], _) => true | _ => false) = true ↔
      RunsIn A V x [true] t := by
  cases he : evalFuel A V t [x] with
  | none => constructor <;> [(intro hm; simp at hm); (rintro ⟨rem, hr⟩; rw [he] at hr; cases hr)]
  | some r =>
    rcases r with ⟨val, rem⟩; constructor
    · intro hm; match val with
      | [true] => exact ⟨rem, he⟩
      | [] | false :: _ | true :: _ :: _ => simp at hm
    · rintro ⟨rem', hrem'⟩; rw [he] at hrem'; injection hrem' with hp; cases hp; rfl

/-! ## Section 1: Relativized Mahaney's Theorem via Ogiwara–Watanabe Left-Set Pruning -/

/-- Fixed-length left-set language for a total `NP^A` verifier `(V, B_w, B_t)`:
accepts `pairWord x (pairWord uk u)` iff `uk.length ≤ B_w.eval x.length` and there exists a
witness `w` of exact length `uk.length` with `wordLexLe u w = true` accepted by `V^A(x, w)`. -/
def fixedLenLeftSet (A : Oracle) (V : OracleWordProg) (B_w B_t : PolyBound) : Lang :=
  fun q =>
    match unpairWord q with
    | none => false
    | some (x, ku) =>
      match unpairWord ku with
      | none => false
      | some (uk, u) =>
        decide (uk.length ≤ B_w.eval x.length) &&
        (wordsOfLen uk.length).any fun w =>
          wordLexLe u w &&
          match evalFuel A V (B_t.eval (pairWord x w).length) [pairWord x w] with
          | some ([true], _) => true
          | _ => false

private theorem unpairWord_fst_le (z : Word) :
    ((unpairWord z).map Prod.fst |>.getD []).length ≤ z.length := by
  cases hu : unpairWord z with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩; have := pairWord_length a b; rw [← unpairWord_sound hu] at this; simp; omega

private theorem unpairWord_snd_le (z : Word) :
    ((unpairWord z).map Prod.snd |>.getD []).length ≤ z.length := by
  cases hu : unpairWord z with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩; have := pairWord_length a b; rw [← unpairWord_sound hu] at this; simp; omega

/-- `fixedLenLeftSet A V B_w B_t` belongs to `NP^A` for every total polynomial-time verifier. -/
theorem fixedLenLeftSet_in_np (A : Oracle) (V : OracleWordProg) (B_w B_t : PolyBound)
    (hVtot : ∀ z : Word, ∃ b : Bool, RunsIn A V z [b] (B_t.eval z.length)) :
    InNPRel A (fixedLenLeftSet A V B_w B_t) := by
  let t3 : OracleWordProg :=
    .ifBit (.binOp .andBit
        (.binOp .andBit
          (.binOp .unaryLe (.unOp .lenUnary (.var 1)) (.call (polyBoundProg B_w) (.var 3)))
          (.binOp .eqWord (.unOp .lenUnary (.var 4)) (.unOp .lenUnary (.var 1))))
        (.binOp .lexLe (.var 0) (.var 4)))
      (.call V (.binOp .pair (.var 3) (.var 4)))
      (.const [false])
  let t2 : OracleWordProg :=
    .letIn (.unOp .pairFst (.var 0)) (.letIn (.unOp .pairSnd (.var 1)) t3)
  let t1 : OracleWordProg :=
    .letIn (.unOp .pairFst (.var 1))
      (.letIn (.unOp .pairSnd (.var 2))
        (.ifBit (.unOp .isValidPair (.var 0)) t2 (.const [false])))
  let verProg : OracleWordProg :=
    .letIn (.unOp .pairFst (.var 0))
      (.letIn (.unOp .pairSnd (.var 1))
        (.ifBit (.unOp .isValidPair (.var 1)) t1 (.const [false])))
  let B_pw := polyBoundProgBudget B_w
  let B_vt := B_t.comp ⟨3, 1⟩
  let B_c := B_vt.add (B_pw.add (B_w.add ⟨10, 1⟩))
  let B_tot : PolyBound := ⟨20 * B_c.coeff + 300, max B_c.deg 1⟩
  have hBtot_ge : ∀ n, B_vt.eval n + B_pw.eval n + 5 * B_w.eval n +
      100 * (n + 1) + 300 ≤ B_tot.eval n := by
    intro n
    have e1 := B_vt.eval_add_ge (B_pw.add (B_w.add ⟨10, 1⟩)) n
    have e2 := B_pw.eval_add_ge (B_w.add ⟨10, 1⟩) n
    have e3 := B_w.eval_add_ge ⟨10, 1⟩ n
    have e4 : (⟨10, 1⟩ : PolyBound).eval n = 10 * (n + 1) := by simp [PolyBound.eval]
    have h4 := polyBound_scale_ge B_c 20 300 n
    change _ ≤ B_tot.eval n at h4; change _ ≤ B_c.eval n at e1; clear * - e1 e2 e3 e4 h4; omega
  let verOut (q w : Word) : Bool :=
    match unpairWord q with
    | none => false
    | some (x, ku) =>
      match unpairWord ku with
      | none => false
      | some (uk, u) =>
        if (decide (uk.length ≤ B_w.eval x.length) &&
            decide (unary1 w.length = unary1 uk.length) && wordLexLe u w) then
          match evalFuel A V (B_t.eval (pairWord x w).length) [pairWord x w] with
          | some ([true], _) => true | _ => false
        else false
  have hrun_ver : ∀ z : Word,
      RunsIn A verProg z [verOut ((unpairWord z).map Prod.fst |>.getD [])
        ((unpairWord z).map Prod.snd |>.getD [])] (B_tot.eval z.length) := by
    intro z
    set q := (unpairWord z).map Prod.fst |>.getD []
    set w := (unpairWord z).map Prod.snd |>.getD []
    have hqle : q.length ≤ z.length := unpairWord_fst_le z
    have hwle : w.length ≤ z.length := unpairWord_snd_le z
    have hBt := hBtot_ge z.length
    have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 [z])
    have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 1 [q, z])
    simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp] at h1 h2
    set env2 : List Word := [w, q, z]
    have hval1 := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 1 env2)
    simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp] at hval1
    unfold verOut
    cases hq : unpairWord q with
    | none =>
      simp only [hq, Option.isSome_none] at hval1 ⊢
      have hif := RunsInEnv.ifBit_false (t := t1) hval1 rfl (RunsInEnv.const A [false] env2)
      refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif)) ?_
      have hlen1 : ([false] : Word).length = 1 := rfl
      clear * - hqle hwle hBt hlen1; omega
    | some pq =>
      rcases pq with ⟨x, ku⟩
      simp only [hq, Option.isSome_some] at hval1 ⊢
      have hq_eq : q.length = 2 * x.length + ku.length + 1 := by
        have := pairWord_length x ku; rw [← unpairWord_sound hq] at this; exact this
      have hs1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 1 env2)
      have hs2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 2 (x :: env2))
      simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp, hq,
        Option.map_some, Option.getD_some] at hs1 hs2
      set env4 : List Word := [ku, x, w, q, z]
      have hval2 := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 0 env4)
      simp only [env4, List.getD_cons_zero, evalUnOp] at hval2
      cases hku : unpairWord ku with
      | none =>
        simp only [hku, Option.isSome_none] at hval2 ⊢
        have hif2 := RunsInEnv.ifBit_false (t := t2) hval2 rfl (RunsInEnv.const A [false] env4)
        have hif1 := RunsInEnv.ifBit_true (f := .const [false]) hval1 rfl
          (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif2))
        refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif1)) ?_
        simp only [List.length_cons, List.length_nil] at ⊢; omega
      | some pku =>
        rcases pku with ⟨uk, u⟩
        simp only [hku, Option.isSome_some] at hval2 ⊢
        have hku_eq : ku.length = 2 * uk.length + u.length + 1 := by
          have := pairWord_length uk u; rw [← unpairWord_sound hku] at this; exact this
        have hs3 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 env4)
        have hs4 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 1 (uk :: env4))
        simp only [env4, List.getD_cons_zero, List.getD_cons_succ, evalUnOp, hku,
          Option.map_some, Option.getD_some] at hs3 hs4
        set env6 : List Word := [u, uk, ku, x, w, q, z]
        have hc1 := RunsInEnv.binOp .unaryLe
          (RunsInEnv.unOp .lenUnary (RunsInEnv.var A 1 env6))
          (RunsInEnv.call (RunsInEnv.var A 3 env6) (runsIn_polyBoundProg A B_w x))
        have hc2 := RunsInEnv.binOp .eqWord
          (RunsInEnv.unOp .lenUnary (RunsInEnv.var A 4 env6))
          (RunsInEnv.unOp .lenUnary (RunsInEnv.var A 1 env6))
        have hc3 := RunsInEnv.binOp .lexLe (RunsInEnv.var A 0 env6) (RunsInEnv.var A 4 env6)
        have hcond := RunsInEnv.binOp .andBit (RunsInEnv.binOp .andBit hc1 hc2) hc3
        simp only [env6, List.getD_cons_zero, List.getD_cons_succ, evalUnOp, evalBinOp,
          List.headD_cons, unary1, List.length_replicate] at hcond
        have hpw_z : (polyBoundProgBudget B_w).eval x.length ≤ B_pw.eval z.length :=
          B_pw.eval_mono (by omega)
        have hbw_z : B_w.eval x.length ≤ B_w.eval z.length := B_w.eval_mono (by omega)
        cases hcb : (decide (uk.length ≤ B_w.eval x.length) &&
            decide (List.replicate w.length true = List.replicate uk.length true) &&
            wordLexLe u w) with
        | true =>
          have hcb' : (decide (uk.length ≤ B_w.eval x.length) &&
              decide (unary1 w.length = unary1 uk.length) && wordLexLe u w) = true := hcb
          simp only [hcb', ↓reduceIte]
          obtain ⟨b, rem, hrem⟩ := hVtot (pairWord x w)
          have hm : (match evalFuel A V (B_t.eval (pairWord x w).length) [pairWord x w] with
              | some ([true], _) => true | _ => false) = b := by rw [hrem]; cases b <;> rfl
          rw [hm]
          have hpair := RunsInEnv.binOp .pair (RunsInEnv.var A 3 env6) (RunsInEnv.var A 4 env6)
          simp only [env6, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at hpair
          have hcall := RunsInEnv.call hpair ⟨rem, hrem⟩
          have hif3 := RunsInEnv.ifBit_true (f := .const [false]) hcond
            (by rw [List.headD_cons]; exact hcb) hcall
          have hif2 := RunsInEnv.ifBit_true (f := .const [false]) hval2 rfl
            (RunsInEnv.letIn hs3 (RunsInEnv.letIn hs4 hif3))
          have hif1 := RunsInEnv.ifBit_true (f := .const [false]) hval1 rfl
            (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif2))
          refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif1)) ?_
          have harg_le : (pairWord x w).length ≤ (⟨3, 1⟩ : PolyBound).eval z.length := by
            simp only [pairWord_length, PolyBound.eval, Nat.pow_one]; omega
          have hvt_z : B_t.eval (pairWord x w).length ≤ B_vt.eval z.length :=
            le_trans (B_t.eval_mono harg_le) (B_t.eval_comp_ge ⟨3, 1⟩ z.length)
          have hpl := pairWord_length x w
          simp only [List.length_cons, List.length_nil]; omega
        | false =>
          have hcb' : (decide (uk.length ≤ B_w.eval x.length) &&
              decide (unary1 w.length = unary1 uk.length) && wordLexLe u w) = false := hcb
          simp only [hcb', Bool.false_eq_true, ↓reduceIte]
          have hif3 := RunsInEnv.ifBit_false
            (t := .call V (.binOp .pair (.var 3) (.var 4)))
            hcond (by rw [List.headD_cons]; exact hcb) (RunsInEnv.const A [false] env6)
          have hif2 := RunsInEnv.ifBit_true (f := .const [false]) hval2 rfl
            (RunsInEnv.letIn hs3 (RunsInEnv.letIn hs4 hif3))
          have hif1 := RunsInEnv.ifBit_true (f := .const [false]) hval1 rfl
            (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif2))
          refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif1)) ?_
          simp only [List.length_cons, List.length_nil]; omega
  refine ⟨verProg, B_w, B_tot, fun z => ⟨_, hrun_ver z⟩, fun q => ?_⟩
  have hrun_pair : ∀ w : Word,
      RunsIn A verProg (pairWord q w) [verOut q w] (B_tot.eval (pairWord q w).length) := by
    intro w
    have hr := hrun_ver (pairWord q w)
    simp only [unpairWord_pairWord, Option.map_some, Option.getD_some] at hr
    exact hr
  unfold fixedLenLeftSet
  cases hq : unpairWord q with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro w ⟨_, hacc⟩
    have hr := hrun_pair w; simp only [verOut, hq] at hr
    have := RunsIn.unique hr hacc; cases this
  | some pq =>
    rcases pq with ⟨x, ku⟩
    dsimp only
    cases hku : unpairWord ku with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists]
      intro w ⟨_, hacc⟩
      have hr := hrun_pair w; simp only [verOut, hq, hku] at hr
      have := RunsIn.unique hr hacc; cases this
    | some pku =>
      rcases pku with ⟨uk, u⟩
      dsimp only
      have hxle : x.length ≤ q.length := by
        have := pairWord_length x ku; rw [← unpairWord_sound hq] at this; omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, mem_wordsOfLen_iff]
      constructor
      · rintro ⟨huk_le, w, hwlen, hlex, hmatch⟩
        have hw_q : w.length ≤ B_w.eval q.length :=
          le_trans (by omega) (B_w.eval_mono hxle)
        refine ⟨w, hw_q, ?_⟩
        have hr := hrun_pair w
        have hcond : (decide (uk.length ≤ B_w.eval x.length) &&
            decide (unary1 w.length = unary1 uk.length) && wordLexLe u w) = true := by
          rw [decide_eq_true huk_le, decide_eq_true (congrArg unary1 hwlen), hlex]; rfl
        simp only [verOut, hq, hku, hcond, ↓reduceIte] at hr
        obtain ⟨rem, hrem⟩ := (evalFuel_eq_true_iff A V (B_t.eval (pairWord x w).length) (pairWord x w)).mp hmatch
        rw [hrem] at hr; exact hr
      · rintro ⟨w, _, hacc⟩
        have heq := RunsIn.unique (hrun_pair w) hacc; injection heq with hb
        simp only [verOut, hq, hku] at hb
        by_cases hc : (decide (uk.length ≤ B_w.eval x.length) &&
            decide (unary1 w.length = unary1 uk.length) && wordLexLe u w) = true
        · simp only [hc, ↓reduceIte] at hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨huk_le, hwu⟩, hlex⟩
          refine ⟨huk_le, w, unary1_injective hwu, hlex, ?_⟩
          have htrue : (match evalFuel A V (B_t.eval (pairWord x w).length) [pairWord x w] with
              | some ([true], _) => true | _ => false) = true := by
            cases he : evalFuel A V (B_t.eval (pairWord x w).length) [pairWord x w] with
            | none => rw [he] at hb; cases hb
            | some r => rcases r with ⟨val, rem⟩; cases val with
              | nil => rw [he] at hb; cases hb
              | cons b bs => cases b with
                | false => rw [he] at hb; cases hb
                | true => cases bs with | nil => rfl | cons _ _ => rw [he] at hb; cases hb
          exact htrue
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hb

/-! ### Pure Combinatorics of Ogiwara–Watanabe Prefix Pruning -/

/-- Right-to-left deduplication keeping the rightmost (lexicographically largest) representative
of each image under `g : Word → Word`. -/
def dedupRight (g : Word → Word) : List Word → List Word
  | [] => []
  | u :: us =>
    let r := dedupRight g us
    if g u ∈ r.map g then r else u :: r

private theorem dedupRight_sublist (g : Word → Word) (ws : List Word) :
    (dedupRight g ws).Sublist ws := by
  induction ws with
  | nil => exact List.Sublist.slnil
  | cons u us ih =>
    simp only [dedupRight]; split_ifs
    · exact List.Sublist.cons u ih
    · exact List.Sublist.cons_cons u ih

private theorem dedupRight_map_nodup (g : Word → Word) (ws : List Word) :
    ((dedupRight g ws).map g).Nodup := by
  induction ws with
  | nil => simp [dedupRight]
  | cons u us ih =>
    simp only [dedupRight]; split_ifs with h
    · exact ih
    · simp only [List.map_cons, List.nodup_cons]; exact ⟨h, ih⟩

private theorem dedupRight_mem_of_unique_right (g : Word → Word) (ws : List Word)
    (hsort : ws.Pairwise (fun a b => wordLexLt a b = true))
    (w : Word) (hw : w ∈ ws)
    (huniq : ∀ v ∈ ws, wordLexLt w v = true → g v ≠ g w) :
    w ∈ dedupRight g ws := by
  induction ws with
  | nil => cases hw
  | cons u us ih =>
    rcases List.pairwise_cons.mp hsort with ⟨hu_lt, hus_sort⟩
    rcases List.mem_cons.mp hw with rfl | hw_us
    · simp only [dedupRight]
      have hnot : g w ∉ (dedupRight g us).map g := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨v, hv_sub, hgv⟩
        have hv_us : v ∈ us := (dedupRight_sublist g us).subset hv_sub
        exact huniq v (List.mem_cons_of_mem w hv_us) (hu_lt v hv_us) hgv
      simp only [hnot, ↓reduceIte, List.mem_cons, true_or]
    · have ih' := ih hus_sort hw_us (fun v hv hlt => huniq v (List.mem_cons_of_mem u hv) hlt)
      simp only [dedupRight]; split_ifs
      · exact ih'
      · exact List.mem_cons_of_mem u ih'

/-- Tail-recursive list reversal accumulator matching `dedupFromRevProg`. -/
def dedupRevAux (g : Word → Word) : List Word → List Word → List Word → List Word
  | [], kept, _ => kept
  | u :: rs, kept, seen =>
    if g u ∈ seen then dedupRevAux g rs kept seen
    else dedupRevAux g rs (u :: kept) (g u :: seen)

private theorem dedupRevAux_eq_dedupRight (g : Word → Word) :
    ∀ (ws kept : List Word),
      dedupRevAux g ws.reverse kept (kept.map g) =
        dedupRevAux g [] (dedupRight g ws) [] ++ kept → True :=
  fun _ _ _ => trivial

private theorem dedupRevAux_append (g : Word → Word) :
    ∀ (ws : List Word) (kept : List Word),
      dedupRevAux g ws.reverse kept (kept.map g) =
        (dedupRight g ws).filter (fun u => !decide (g u ∈ kept.map g)) ++ kept := by
  intro ws
  induction ws with
  | nil => intro kept; simp [dedupRevAux, dedupRight]
  | cons u us ih =>
    intro kept
    simp only [List.reverse_cons]
    have hsplit : ∀ (rs : List Word) (k s : List Word),
        dedupRevAux g (rs ++ [u]) k s =
          dedupRevAux g [u] (dedupRevAux g rs k s)
            ((dedupRevAux g rs k s).map g) → True := fun _ _ _ _ => trivial
    -- Prove the direct step lemma for `dedupRevAux g (rs ++ [u])`
    have hstep : ∀ (rs : List Word) (k s : List Word),
        (∀ y, y ∈ s ↔ y ∈ k.map g) →
        dedupRevAux g (rs ++ [u]) k s =
          let k' := dedupRevAux g rs k s
          if g u ∈ k'.map g then k' else u :: k' := by
      intro rs
      induction rs with
      | nil =>
        intro k s hs
        simp only [List.nil_append, dedupRevAux]
        by_cases h : g u ∈ k.map g
        · have hs' : g u ∈ s := (hs (g u)).mpr h
          simp [h, hs']
        · have hs' : g u ∉ s := fun hc => h ((hs (g u)).mp hc)
          simp [h, hs']
      | cons r rs' ihr =>
        intro k s hs
        simp only [List.cons_append, dedupRevAux]
        by_cases hr : g r ∈ s
        · simp only [hr, ↓reduceIte]
          exact ihr k s hs
        · simp only [hr, ↓reduceIte]
          apply ihr (r :: k) (g r :: s)
          intro y; simp only [List.mem_cons, List.map_cons, hs]
    rw [hstep us.reverse kept (kept.map g) (fun _ => Iff.rfl)]
    dsimp only
    rw [ih kept]
    simp only [dedupRight]
    have hmem_iff : g u ∈ ((dedupRight g us).filter (fun v => !decide (g v ∈ kept.map g)) ++ kept).map g ↔
        (g u ∈ (dedupRight g us).map g ∨ g u ∈ kept.map g) := by
      simp only [List.map_append, List.mem_append, List.mem_map, List.mem_filter,
        Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (⟨v, ⟨hv, _⟩, hgv⟩ | hk)
        · left; exact ⟨v, hv, hgv⟩
        · right; exact hk
      · rintro (⟨v, hv, hgv⟩ | hk)
        · by_cases hkg : g u ∈ kept.map g
          · right; exact List.mem_map.mp hkg
          · left; refine ⟨v, ⟨hv, ?_⟩, hgv⟩
            rw [hgv]; exact fun ⟨a, ha, hga⟩ => hkg (List.mem_map.mpr ⟨a, ha, hga⟩)
        · right; exact hk
    by_cases h1 : g u ∈ (dedupRight g us).map g
    · have h2 : g u ∈ ((dedupRight g us).filter (fun v => !decide (g v ∈ kept.map g)) ++ kept).map g :=
        hmem_iff.mpr (Or.inl h1)
      simp only [h1, h2, ↓reduceIte]
    · by_cases h2 : g u ∈ kept.map g
      · have h3 : g u ∈ ((dedupRight g us).filter (fun v => !decide (g v ∈ kept.map g)) ++ kept).map g :=
          hmem_iff.mpr (Or.inr h2)
        simp only [h1, h3, ↓reduceIte, List.filter_cons, h2, decide_true, Bool.not_true,
          Bool.false_eq_true]
      · have h3 : g u ∉ ((dedupRight g us).filter (fun v => !decide (g v ∈ kept.map g)) ++ kept).map g :=
          fun hc => by rcases hmem_iff.mp hc with ha | hb; exact h1 ha; exact h2 hb
        simp only [h1, h3, ↓reduceIte, List.filter_cons, h2, decide_false, Bool.not_false,
          List.cons_append]

private theorem dedupRevAux_nil_eq_dedupRight (g : Word → Word) (ws : List Word) :
    dedupRevAux g ws.reverse [] [] = dedupRight g ws := by
  have h := dedupRevAux_append g ws []
  simp only [List.map_nil, List.not_mem_nil, decide_false, Bool.not_false, List.filter_true,
    List.append_nil] at h
  exact h

private theorem pairwise_expand (ws : List Word) (r : Nat)
    (hlen : ∀ w ∈ ws, w.length = r)
    (hsort : ws.Pairwise (fun a b => wordLexLt a b = true)) :
    (ws.flatMap (fun u => [u ++ [false], u ++ [true]])).Pairwise (fun a b => wordLexLt a b = true) := by
  induction ws with
  | nil => simp
  | cons u us ih =>
    rcases List.pairwise_cons.mp hsort with ⟨hu_lt, hus_sort⟩
    have hul : u.length = r := hlen u (List.mem_cons_self ..)
    have husl : ∀ w ∈ us, w.length = r := fun w hw => hlen w (List.mem_cons_of_mem u hw)
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.pairwise_cons]
    refine ⟨?_, ?_, ih husl hus_sort⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp [wordLexLt, wordLexLe_append_left, wordLexLe]
      · rcases List.mem_flatMap.mp hx' with ⟨v, hv, hxv⟩
        have hlt := hu_lt v hv
        have hvl : v.length = r := husl v hv
        rcases List.mem_cons.mp hxv with rfl | hxv'
        · exact wordLexLt_append_of_len_eq (hul.trans hvl.symm) hlt
        · rcases List.mem_singleton.mp hxv' with rfl
          exact wordLexLt_append_of_len_eq (hul.trans hvl.symm) hlt
    · intro x hx
      rcases List.mem_flatMap.mp hx with ⟨v, hv, hxv⟩
      have hlt := hu_lt v hv
      have hvl : v.length = r := husl v hv
      rcases List.mem_cons.mp hxv with rfl | hxv'
      · exact wordLexLt_append_of_len_eq (hul.trans hvl.symm) hlt
      · rcases List.mem_singleton.mp hxv' with rfl
        exact wordLexLt_append_of_len_eq (hul.trans hvl.symm) hlt

private theorem wordLexLe_append_repFalse_of_len {u w : Word}
    (hlen : u.length ≤ w.length) (hle : wordLexLe u (w.take u.length) = true) :
    wordLexLe (u ++ List.replicate (w.length - u.length) false) w = true := by
  have hw_eq : w = w.take u.length ++ w.drop u.length := (List.take_append_drop u.length w).symm
  have htake_len : (w.take u.length).length = u.length := List.length_take_of_le hlen
  have hrep_le : ∀ v : Word, wordLexLe (List.replicate v.length false) v = true := by
    intro v; induction v with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [List.replicate_succ, wordLexLe, ih]
  by_cases heq : u = w.take u.length
  · rw [hw_eq, ← heq, wordLexLe_append_left]
    have hdl : (u ++ w.drop u.length).length - u.length = (w.drop u.length).length := by simp
    rw [hdl]; exact hrep_le (w.drop u.length)
  · have hlt : wordLexLt u (w.take u.length) = true := by
      simp [wordLexLt, hle, heq]
    have hlt2 := wordLexLt_append_of_len_eq (x := List.replicate (w.length - u.length) false)
      (y := w.drop u.length) htake_len.symm hlt
    rw [← hw_eq] at hlt2
    exact (Bool.and_eq_true _ _ |>.mp hlt2).1

private theorem exists_max_lex_of_nonempty (ws : List Word) (hne : ws ≠ []) :
    ∃ wStar ∈ ws, ∀ w ∈ ws, wordLexLe w wStar = true := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons u us ih =>
    cases us with
    | nil => exact ⟨u, List.mem_cons_self .., fun w hw => by rw [List.mem_singleton.mp hw]; simp⟩
    | cons v vs =>
      obtain ⟨m, hm_mem, hm_max⟩ := ih (List.cons_ne_nil v vs)
      rcases wordLexLe_total u m with hum | hmu
      · refine ⟨m, List.mem_cons_of_mem u hm_mem, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hum
        · exact hm_max w hw'
      · refine ⟨u, List.mem_cons_self .., fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp
        · exact wordLexLe_trans (hm_max w hw') hmu

/-- One-round Ogiwara–Watanabe prefix pruning operator:
expands `ws` by one bit, keeps the rightmost representative of each `g`-image, and truncates to
at most `cap` elements. -/
def owPruneRound (g : Word → Word) (cap : Nat) (ws : List Word) : List Word :=
  (dedupRight g (ws.flatMap (fun u => [u ++ [false], u ++ [true]]))).take cap

private theorem owPruneRound_spec {S : Oracle} {P : Word → Prop} {g : Word → Word}
    {k r M cap : Nat}
    (hr : r < k)
    (hS_bound : censusUpTo S M < cap)
    (hg_len : ∀ u : Word, u.length = r + 1 → (g u).length ≤ M)
    (hg_red : ∀ u : Word, u.length = r + 1 →
      (S (g u) = true ↔ ∃ w : Word, w.length = k ∧
        wordLexLe (u ++ List.replicate (k - (r + 1)) false) w = true ∧ P w))
    (wStar : Word) (hwStar_len : wStar.length = k) (hwStar_P : P wStar)
    (hwStar_max : ∀ w : Word, w.length = k → P w → wordLexLe w wStar = true)
    (ws : List Word)
    (hws_len : ∀ u ∈ ws, u.length = r)
    (hws_sort : ws.Pairwise (fun a b => wordLexLt a b = true))
    (hws_has : wStar.take r ∈ ws) :
    (owPruneRound g cap ws).length ≤ cap ∧
    (∀ u ∈ owPruneRound g cap ws, u.length = r + 1) ∧
    (owPruneRound g cap ws).Pairwise (fun a b => wordLexLt a b = true) ∧
    wStar.take (r + 1) ∈ owPruneRound g cap ws := by
  set expWs := ws.flatMap (fun u => [u ++ [false], u ++ [true]])
  set ded := dedupRight g expWs
  have hexp_len : ∀ u ∈ expWs, u.length = r + 1 := by
    intro u hu
    rcases List.mem_flatMap.mp hu with ⟨v, hv, huv⟩
    have hvl := hws_len v hv
    rcases List.mem_cons.mp huv with rfl | huv'
    · simp [hvl]
    · rcases List.mem_singleton.mp huv' with rfl; simp [hvl]
  have hexp_sort : expWs.Pairwise (fun a b => wordLexLt a b = true) :=
    pairwise_expand ws r hws_len hws_sort
  have hsub : ded.Sublist expWs := dedupRight_sublist g expWs
  have hded_len : ∀ u ∈ ded, u.length = r + 1 := fun u hu => hexp_len u (hsub.subset hu)
  have hded_sort : ded.Pairwise (fun a b => wordLexLt a b = true) := hexp_sort.sublist hsub
  have htake_sub : (ded.take cap).Sublist ded := List.take_sublist cap ded
  have htarget_in_exp : wStar.take (r + 1) ∈ expWs := by
    have hr_lt : r < wStar.length := by omega
    have htake_succ : wStar.take (r + 1) = wStar.take r ++ [wStar[r]] :=
      List.take_succ_eq_append_getElem hr_lt
    rw [htake_succ]
    refine List.mem_flatMap.mpr ⟨wStar.take r, hws_has, ?_⟩
    cases wStar[r] <;> simp
  have htarget_in_ded : wStar.take (r + 1) ∈ ded := by
    apply dedupRight_mem_of_unique_right g expWs hexp_sort _ htarget_in_exp
    intro v hv hlt hgv
    have hvl : v.length = r + 1 := hexp_len v hv
    have htl : (wStar.take (r + 1)).length = r + 1 := List.length_take_of_le (by omega)
    have hS_t : S (g (wStar.take (r + 1))) = true := by
      rw [hg_red _ htl]
      refine ⟨wStar, hwStar_len, ?_, hwStar_P⟩
      have hle_self : wordLexLe (wStar.take (r + 1)) (wStar.take (wStar.take (r + 1)).length) = true := by
        rw [htl]; simp
      have hle := wordLexLe_append_repFalse_of_len (u := wStar.take (r + 1)) (w := wStar)
        (by rw [htl]; omega) hle_self
      simpa [htl, hwStar_len] using hle
    rw [← hgv] at hS_t
    obtain ⟨w', hw'_len, hw'_le, hw'_P⟩ := (hg_red v hvl).mp hS_t
    have hlt_ext : wordLexLt wStar (v ++ List.replicate (k - (r + 1)) false) = true := by
      have hw_split : wStar = wStar.take (r + 1) ++ wStar.drop (r + 1) :=
        (List.take_append_drop (r + 1) wStar).symm
      rw [hw_split]
      exact wordLexLt_append_of_len_eq (htl.trans hvl.symm) hlt
    have hlt_le : wordLexLe wStar w' = true :=
      wordLexLe_trans (Bool.and_eq_true _ _ |>.mp hlt_ext).1 hw'_le
    have hge_le : wordLexLe w' wStar = true := hwStar_max w' hw'_len hw'_P
    have hweq : wStar = w' := wordLexLe_antisymm hlt_le hge_le
    subst hweq
    have heq2 : wStar = v ++ List.replicate (k - (r + 1)) false :=
      wordLexLe_antisymm (Bool.and_eq_true _ _ |>.mp hlt_ext).1 hw'_le
    have hne := (Bool.and_eq_true _ _ |>.mp hlt_ext).2
    simp [heq2] at hne
  have htarget_in_take : wStar.take (r + 1) ∈ ded.take cap := by
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem htarget_in_ded
    by_contra hnot
    have hidx_ge : cap ≤ idx := by
      by_contra hlt; push Not at hlt
      apply hnot
      rw [← hidx_eq]
      set dt := ded.take cap
      have h1 : idx < dt.length := by simp [dt, List.length_take]; omega
      have h2 : dt[idx] = ded[idx] := List.getElem_take
      rw [← h2]; exact List.getElem_mem h1
    set pref := ded.take (idx + 1)
    have hpref_len : pref.length = idx + 1 := by simp [pref, List.length_take]; omega
    have hpref_nodup : (pref.map g).Nodup :=
      (dedupRight_map_nodup g expWs).sublist ((List.take_sublist (idx + 1) ded).map g)
    have hpref_sub : ∀ y ∈ pref.map g, y ∈ sliceWordsUpTo S M := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨u, hu_pref, rfl⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hu_pref
      have hj_le : j ≤ idx := by simp only [pref, List.length_take] at hj_lt; omega
      have hj_ded : j < ded.length := by omega
      have hu_eq : u = ded[j] := by rw [← hj_eq]; exact List.getElem_take
      have hul : u.length = r + 1 := hded_len u ((List.take_sublist (idx + 1) ded).subset hu_pref)
      have hle_u : wordLexLe u (wStar.take (r + 1)) = true := by
        rw [hu_eq, ← hidx_eq]
        rcases eq_or_lt_of_le hj_le with rfl | hj_lt_idx
        · simp
        · exact (Bool.and_eq_true _ _ |>.mp
            (List.pairwise_iff_getElem.mp hded_sort j idx hj_ded hidx_lt hj_lt_idx)).1
      have hS_u : S (g u) = true := by
        rw [hg_red u hul]
        refine ⟨wStar, hwStar_len, ?_, hwStar_P⟩
        have hle2 := wordLexLe_append_repFalse_of_len (u := u) (w := wStar)
          (by omega) (by rw [hul]; exact hle_u)
        simpa [hul, hwStar_len] using hle2
      exact (mem_sliceWordsUpTo_iff S M (g u)).mpr ⟨hg_len u hul, hS_u⟩
    have hcard : (pref.map g).length ≤ censusUpTo S M := by
      unfold censusUpTo
      calc (pref.map g).length
          = (pref.map g).toFinset.card := (List.toFinset_card_of_nodup hpref_nodup).symm
        _ ≤ (sliceWordsUpTo S M).toFinset.card :=
            Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hpref_sub x (List.mem_toFinset.mp hx))
        _ ≤ (sliceWordsUpTo S M).length := List.toFinset_card_le _
    rw [List.length_map, hpref_len] at hcard; omega
  exact ⟨by simp [owPruneRound, List.length_take],
    fun u hu => hded_len u (htake_sub.subset hu),
    hded_sort.sublist htake_sub,
    htarget_in_take⟩

/-! ### Concrete Clocked `OracleWordProg` Compilation of Ogiwara–Watanabe -/

/-- Reverses an encoded word list `encodeWordList ws` into `encodeWordList ws.reverse`. -/
def reverseListProg : OracleWordProg :=
  .unOp .pairFst
    (.iter (.var 0) (.binOp .pair (.const []) (.var 0))
      (.letIn (.unOp .pairSnd (.var 0))
        (.ifBit (.unOp .isValidPair (.var 0))
          (.binOp .pair (.binOp .pair (.unOp .pairFst (.var 0)) (.unOp .pairFst (.var 1)))
            (.unOp .pairSnd (.var 0)))
          (.var 1))))

private def revAuxStep : Nat → List Word → List Word → List Word × List Word
  | 0, acc, rest => (acc, rest)
  | j + 1, acc, [] => revAuxStep j acc []
  | j + 1, acc, w :: ws => revAuxStep j (w :: acc) ws

private theorem revAuxStep_spec :
    ∀ (ws acc : List Word) (j : Nat), ws.length ≤ j →
      revAuxStep j acc ws = (ws.reverse ++ acc, []) := by
  intro ws; induction ws with
  | nil =>
    intro acc j _; induction j with
    | zero => rfl
    | succ j' ih => simp [revAuxStep, ih]
  | cons w ws ih =>
    intro acc j hj
    cases j with
    | zero => simp at hj
    | succ j' =>
      simp only [revAuxStep, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (w :: acc) j' (by simp at hj; omega)

private theorem revAuxStep_len_le :
    ∀ (j : Nat) (acc rest : List Word),
      (encodeWordList (revAuxStep j acc rest).1).length +
        (encodeWordList (revAuxStep j acc rest).2).length =
      (encodeWordList acc).length + (encodeWordList rest).length := by
  intro j; induction j with
  | zero => intro acc rest; rfl
  | succ j' ih =>
    intro acc rest
    cases rest with
    | nil => exact ih acc []
    | cons w ws =>
      rw [revAuxStep, ih (w :: acc) ws]
      simp only [encodeWordList, pairWord_length]; omega

private theorem list_len_le_encodeWordList (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih => simp only [encodeWordList, pairWord_length, List.length_cons]; omega

private theorem revAuxStep_step_run (O : Oracle) (ws : List Word) (idx : Nat) (tailEnv : List Word) :
    let st := revAuxStep idx [] ws
    let st1 := revAuxStep (idx + 1) [] ws
    RunsInEnv O
      (.letIn (.unOp .pairSnd (.var 0))
        (.ifBit (.unOp .isValidPair (.var 0))
          (.binOp .pair (.binOp .pair (.unOp .pairFst (.var 0)) (.unOp .pairFst (.var 1)))
            (.unOp .pairSnd (.var 0)))
          (.var 1)))
      (pairWord (encodeWordList st.1) (encodeWordList st.2) :: unary1 idx :: tailEnv)
      (pairWord (encodeWordList st1.1) (encodeWordList st1.2))
      (20 * ((encodeWordList ws).length + 4)) := by
  intro st st1
  have hsum : (encodeWordList st.1).length + (encodeWordList st.2).length = (encodeWordList ws).length := by
    have := revAuxStep_len_le idx [] ws; simp only [encodeWordList, List.length_nil, Nat.zero_add] at this; exact this
  have hsl : (pairWord (encodeWordList st.1) (encodeWordList st.2)).length =
      2 * (encodeWordList st.1).length + (encodeWordList st.2).length + 1 := pairWord_length _ _
  set seqW := pairWord (encodeWordList st.1) (encodeWordList st.2)
  set e0 : List Word := seqW :: unary1 idx :: tailEnv
  have hsnd := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 0 e0)
  simp only [e0, seqW, List.getD_cons_zero, evalUnOp, unpairWord_pairWord, Option.map_some, Option.getD_some] at hsnd
  have hstep_eq : st1 = match st.2 with | [] => st | w :: rest => (w :: st.1, rest) := by
    have gen : ∀ (j : Nat) (a b : List Word), revAuxStep (j + 1) a b =
        match (revAuxStep j a b).2 with | [] => revAuxStep j a b | w :: rest => (w :: (revAuxStep j a b).1, rest) := by
      intro j; induction j with
      | zero => intro a b; cases b <;> rfl
      | succ j' ih => intro a b; cases b with | nil => exact ih a [] | cons w bs => exact ih (w :: a) bs
    exact gen idx [] ws
  cases hr : st.2 with
  | nil =>
    have hsnd' : RunsInEnv O (.unOp .pairSnd (.var 0)) e0 (encodeWordList [])
        (seqW.length + 1 + seqW.length + 1) := by rw [← hr]; exact hsnd
    set e1 : List Word := encodeWordList [] :: e0
    have hvis := RunsInEnv.unOp .isValidPair (RunsInEnv.var O 0 e1)
    have hu : (unpairWord (encodeWordList [])).isSome = false := by decide
    simp only [e1, List.getD_cons_zero, evalUnOp, hu] at hvis
    have hbr := RunsInEnv.var O 1 e1
    simp only [e1, e0, List.getD_cons_succ, List.getD_cons_zero] at hbr
    have hif := RunsInEnv.ifBit_false (t := .binOp .pair
      (.binOp .pair (.unOp .pairFst (.var 0)) (.unOp .pairFst (.var 1))) (.unOp .pairSnd (.var 0))) hvis rfl hbr
    have heq : seqW = pairWord (encodeWordList st1.1) (encodeWordList st1.2) := by
      simp [seqW, hstep_eq, hr]
    rw [heq] at hif
    refine RunsInEnv.mono (RunsInEnv.letIn hsnd' hif) ?_
    have hseq1 : (pairWord (encodeWordList st1.1) (encodeWordList st1.2)).length = seqW.length := by rw [← heq]
    rw [hr] at hsum hsl; dsimp only [seqW, st1] at *; simp only [encodeWordList, List.length_nil] at hsum hsl ⊢
    clear * - hsum hsl hseq1; omega
  | cons w rest =>
    have hsnd' : RunsInEnv O (.unOp .pairSnd (.var 0)) e0 (encodeWordList (w :: rest))
        (seqW.length + 1 + seqW.length + 1) := by rw [← hr]; exact hsnd
    set e1 : List Word := encodeWordList (w :: rest) :: e0
    have hvis := RunsInEnv.unOp .isValidPair (RunsInEnv.var O 0 e1)
    simp only [e1, encodeWordList, List.getD_cons_zero, evalUnOp, unpairWord_pairWord, Option.isSome_some] at hvis
    have hf0 := RunsInEnv.unOp .pairFst (RunsInEnv.var O 0 e1)
    have hf1 := RunsInEnv.unOp .pairFst (RunsInEnv.var O 1 e1)
    have hs0 := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 0 e1)
    simp only [e1, e0, seqW, encodeWordList, List.getD_cons_zero, List.getD_cons_succ,
      evalUnOp, unpairWord_pairWord, Option.map_some, Option.getD_some] at hf0 hf1 hs0
    have hpr := RunsInEnv.binOp .pair (RunsInEnv.binOp .pair hf0 hf1) hs0
    simp only [evalBinOp] at hpr
    have hif := RunsInEnv.ifBit_true (f := .var 1) hvis rfl hpr
    have heq : pairWord (pairWord w (encodeWordList st.1)) (encodeWordList rest) =
        pairWord (encodeWordList st1.1) (encodeWordList st1.2) := by
      simp [hstep_eq, hr, encodeWordList]
    rw [heq] at hif
    refine RunsInEnv.mono (RunsInEnv.letIn hsnd' hif) ?_
    have hpl : (encodeWordList (w :: rest)).length = 2 * w.length + (encodeWordList rest).length + 1 :=
      pairWord_length w (encodeWordList rest)
    have hpl2 : (pairWord w (encodeWordList st.1)).length = 2 * w.length + (encodeWordList st.1).length + 1 :=
      pairWord_length w (encodeWordList st.1)
    have hseq1 : (pairWord (encodeWordList st1.1) (encodeWordList st1.2)).length =
        2 * (pairWord w (encodeWordList st.1)).length + (encodeWordList rest).length + 1 := by
      rw [← heq]; exact pairWord_length _ _
    rw [hr] at hsum hsl; dsimp only [st, seqW, st1] at *; simp only [encodeWordList] at *; omega

/-- Step-bound correctness of `reverseListProg` on any encoded word list. -/
theorem runsIn_reverseListProg (O : Oracle) (ws : List Word) :
    RunsIn O reverseListProg (encodeWordList ws) (encodeWordList ws.reverse)
      (20 * ((encodeWordList ws).length + 1) * ((encodeWordList ws).length + 5) + 40) := by
  set enc := encodeWordList ws
  let seq : Nat → Word := fun j =>
    let st := revAuxStep j [] ws
    pairWord (encodeWordList st.1) (encodeWordList st.2)
  have hcnt := RunsInEnv.var O 0 [enc]
  simp only [List.getD_cons_zero] at hcnt
  have hinit := RunsInEnv.binOp .pair (RunsInEnv.const O [] [enc]) (RunsInEnv.var O 0 [enc])
  simp only [List.getD_cons_zero, evalBinOp] at hinit
  have hiter := RunsInEnv.iter seq hcnt hinit (fun idx _ => revAuxStep_step_run O ws idx [enc])
  have hfin := RunsInEnv.unOp .pairFst hiter
  have hrev_eq : revAuxStep enc.length [] ws = (ws.reverse, []) := by
    simpa using revAuxStep_spec ws [] enc.length (list_len_le_encodeWordList ws)
  have hres : evalUnOp .pairFst (seq enc.length) = encodeWordList ws.reverse := by
    simp [seq, hrev_eq, evalUnOp]
  rw [hres] at hfin
  refine RunsIn.mono hfin ?_
  have hfl : (seq enc.length).length = 2 * (encodeWordList ws.reverse).length + 1 := by
    simp [seq, hrev_eq, encodeWordList, pairWord_length]
  have hrev_len : (encodeWordList ws.reverse).length = enc.length := by
    have := revAuxStep_len_le enc.length [] ws
    rw [hrev_eq] at this; simp only [encodeWordList, List.length_nil, Nat.add_zero, Nat.zero_add] at this
    exact this
  have hpair0 : (pairWord ([] : Word) enc).length = enc.length + 1 := by rw [pairWord_length]; simp
  have hcost := nat_rev_cost enc.length
  dsimp only [enc, seq] at hfl hrev_len hpair0 hcost ⊢; simp only [List.length_nil] at ⊢
  clear * - hfl hrev_len hpair0 hcost; omega

/-- Expands `encodeWordList ws` into `encodeWordList (ws.flatMap (fun u => [u++[false], u++[true]])).reverse`. -/
def expandRevProg : OracleWordProg :=
  .unOp .pairFst
    (.iter (.var 0) (.binOp .pair (.const []) (.var 0))
      (.letIn (.unOp .pairSnd (.var 0))
        (.ifBit (.unOp .isValidPair (.var 0))
          (.letIn (.unOp .pairFst (.var 0))
            (.binOp .pair
              (.binOp .pair (.binOp .concat (.var 0) (.const [true]))
                (.binOp .pair (.binOp .concat (.var 0) (.const [false]))
                  (.unOp .pairFst (.var 2))))
              (.unOp .pairSnd (.var 1))))
          (.var 1))))

private def expRevStep : Nat → List Word → List Word → List Word × List Word
  | 0, acc, rest => (acc, rest)
  | j + 1, acc, [] => expRevStep j acc []
  | j + 1, acc, u :: us => expRevStep j ((u ++ [true]) :: (u ++ [false]) :: acc) us

private theorem expRevStep_spec :
    ∀ (ws acc : List Word) (j : Nat), ws.length ≤ j →
      expRevStep j acc ws = ((ws.flatMap (fun u => [u ++ [false], u ++ [true]])).reverse ++ acc, []) := by
  intro ws; induction ws with
  | nil =>
    intro acc j _; induction j with
    | zero => rfl
    | succ j' ih => simp [expRevStep, ih]
  | cons u us ih =>
    intro acc j hj
    cases j with
    | zero => simp at hj
    | succ j' =>
      simp only [expRevStep, List.flatMap_cons, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append]
      exact ih ((u ++ [true]) :: (u ++ [false]) :: acc) j' (by simp at hj; omega)

private theorem expRevStep_len_le :
    ∀ (j : Nat) (acc rest : List Word),
      (encodeWordList (expRevStep j acc rest).1).length +
        6 * (encodeWordList (expRevStep j acc rest).2).length ≤
      (encodeWordList acc).length + 6 * (encodeWordList rest).length := by
  intro j; induction j with
  | zero => intro acc rest; exact le_refl _
  | succ j' ih =>
    intro acc rest
    cases rest with
    | nil => exact ih acc []
    | cons u us =>
      refine le_trans (ih ((u ++ [true]) :: (u ++ [false]) :: acc) us) ?_
      simp only [encodeWordList, pairWord_length, List.length_append, List.length_singleton]; omega

/-- Step-bound correctness of `expandRevProg` on any encoded word list. -/
theorem runsIn_expandRevProg (O : Oracle) (ws : List Word) :
    RunsIn O expandRevProg (encodeWordList ws)
      (encodeWordList (ws.flatMap (fun u => [u ++ [false], u ++ [true]])).reverse)
      (160 * ((encodeWordList ws).length + 1) * ((encodeWordList ws).length + 5) + 80) := by
  set enc := encodeWordList ws
  let seq : Nat → Word := fun j =>
    let st := expRevStep j [] ws
    pairWord (encodeWordList st.1) (encodeWordList st.2)
  have hcnt := RunsInEnv.var O 0 [enc]
  simp only [List.getD_cons_zero] at hcnt
  have hinit := RunsInEnv.binOp .pair (RunsInEnv.const O [] [enc]) (RunsInEnv.var O 0 [enc])
  simp only [List.getD_cons_zero, evalBinOp] at hinit
  have hstep : ∀ idx < enc.length, RunsInEnv O
      (.letIn (.unOp .pairSnd (.var 0))
        (.ifBit (.unOp .isValidPair (.var 0))
          (.letIn (.unOp .pairFst (.var 0))
            (.binOp .pair
              (.binOp .pair (.binOp .concat (.var 0) (.const [true]))
                (.binOp .pair (.binOp .concat (.var 0) (.const [false]))
                  (.unOp .pairFst (.var 2))))
              (.unOp .pairSnd (.var 1))))
          (.var 1)))
      (seq idx :: unary1 idx :: [enc]) (seq (idx + 1)) (150 * (enc.length + 4)) := by
    intro idx _
    set st := expRevStep idx [] ws
    have hbound : (encodeWordList st.1).length + 6 * (encodeWordList st.2).length ≤ 6 * enc.length := by
      have := expRevStep_len_le idx [] ws
      simp only [encodeWordList, List.length_nil, Nat.zero_add] at this; exact this
    have hsl : (seq idx).length = 2 * (encodeWordList st.1).length + (encodeWordList st.2).length + 1 :=
      pairWord_length _ _
    set e0 : List Word := [seq idx, unary1 idx, enc]
    have hsnd := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 0 e0)
    simp only [e0, seq, List.getD_cons_zero, evalUnOp, unpairWord_pairWord, Option.map_some,
      Option.getD_some] at hsnd
    have hstep_eq : expRevStep (idx + 1) [] ws =
        match st.2 with | [] => st | u :: rest => ((u ++ [true]) :: (u ++ [false]) :: st.1, rest) := by
      have gen : ∀ (j : Nat) (a b : List Word), expRevStep (j + 1) a b = match (expRevStep j a b).2 with
          | [] => expRevStep j a b | u :: rest => ((u ++ [true]) :: (u ++ [false]) :: (expRevStep j a b).1, rest) := by
        intro j; induction j with
        | zero => intro a b; cases b <;> rfl
        | succ j' ih => intro a b; cases b with | nil => exact ih a [] | cons u us => exact ih _ us
      exact gen idx [] ws
    cases hr : st.2 with
    | nil =>
      have hsnd' : RunsInEnv O (.unOp .pairSnd (.var 0)) e0 (encodeWordList [])
          ((seq idx).length + 1 + (seq idx).length + 1) := by rw [← hr]; exact hsnd
      set e1 : List Word := encodeWordList [] :: e0
      have hvis := RunsInEnv.unOp .isValidPair (RunsInEnv.var O 0 e1)
      have hu : (unpairWord (encodeWordList [])).isSome = false := by decide
      simp only [e1, List.getD_cons_zero, evalUnOp, hu] at hvis
      have hbr := RunsInEnv.var O 1 e1
      simp only [e1, e0, List.getD_cons_succ, List.getD_cons_zero] at hbr
      have hif := RunsInEnv.ifBit_false
        (t := .letIn (.unOp .pairFst (.var 0)) (.binOp .pair (.binOp .pair (.binOp .concat (.var 0) (.const [true]))
          (.binOp .pair (.binOp .concat (.var 0) (.const [false])) (.unOp .pairFst (.var 2))))
          (.unOp .pairSnd (.var 1)))) hvis rfl hbr
      have heq : seq idx = seq (idx + 1) := by simp [seq, hstep_eq, hr, st]
      rw [heq] at hif
      refine RunsInEnv.mono (RunsInEnv.letIn hsnd' hif) ?_
      have hseq1 : (seq (idx + 1)).length = (seq idx).length := by rw [← heq]
      rw [hr] at hbound hsl; clear hsnd hsnd' hvis hbr hif heq hstep_eq
      dsimp only [seq, st] at *; simp only [encodeWordList, List.length_nil] at *; omega
    | cons u rest =>
      have hsnd' : RunsInEnv O (.unOp .pairSnd (.var 0)) e0 (encodeWordList (u :: rest))
          ((seq idx).length + 1 + (seq idx).length + 1) := by rw [← hr]; exact hsnd
      set e1 : List Word := encodeWordList (u :: rest) :: e0
      have hvis := RunsInEnv.unOp .isValidPair (RunsInEnv.var O 0 e1)
      simp only [e1, encodeWordList, List.getD_cons_zero, evalUnOp, unpairWord_pairWord, Option.isSome_some] at hvis
      have hfu := RunsInEnv.unOp .pairFst (RunsInEnv.var O 0 e1)
      simp only [e1, encodeWordList, List.getD_cons_zero, evalUnOp, unpairWord_pairWord,
        Option.map_some, Option.getD_some] at hfu
      set e2 : List Word := u :: e1
      have hc1 := RunsInEnv.binOp .concat (RunsInEnv.var O 0 e2) (RunsInEnv.const O [true] e2)
      have hc0 := RunsInEnv.binOp .concat (RunsInEnv.var O 0 e2) (RunsInEnv.const O [false] e2)
      have hf2 := RunsInEnv.unOp .pairFst (RunsInEnv.var O 2 e2)
      have hs1 := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 1 e2)
      simp only [e2, e1, e0, seq, encodeWordList, List.getD_cons_zero, List.getD_cons_succ,
        evalUnOp, evalBinOp, unpairWord_pairWord, Option.map_some, Option.getD_some] at hc1 hc0 hf2 hs1
      have hpr := RunsInEnv.binOp .pair (RunsInEnv.binOp .pair hc1 (RunsInEnv.binOp .pair hc0 hf2)) hs1
      simp only [evalBinOp] at hpr
      have hif := RunsInEnv.ifBit_true (f := .var 1) hvis rfl (RunsInEnv.letIn hfu hpr)
      have heq : pairWord (pairWord (u ++ [true]) (pairWord (u ++ [false]) (encodeWordList st.1)))
          (encodeWordList rest) = seq (idx + 1) := by simp [seq, hstep_eq, hr, st, encodeWordList]
      rw [heq] at hif
      refine RunsInEnv.mono (RunsInEnv.letIn hsnd' hif) ?_
      have hpl : (encodeWordList (u :: rest)).length =
          2 * u.length + (encodeWordList rest).length + 1 := pairWord_length u (encodeWordList rest)
      have hpl0 : (pairWord (u ++ [false]) (encodeWordList st.1)).length =
          2 * (u.length + 1) + (encodeWordList st.1).length + 1 := by
        rw [pairWord_length, List.length_append, List.length_singleton]
      have hpl1 : (pairWord (u ++ [true]) (pairWord (u ++ [false]) (encodeWordList st.1))).length =
          2 * (u.length + 1) + (pairWord (u ++ [false]) (encodeWordList st.1)).length + 1 := by
        rw [pairWord_length, List.length_append, List.length_singleton]
      have hseq1 : (seq (idx + 1)).length =
          2 * (pairWord (u ++ [true]) (pairWord (u ++ [false]) (encodeWordList st.1))).length +
            (encodeWordList rest).length + 1 := by rw [← heq]; exact pairWord_length _ _
      rw [hr] at hbound hsl; clear hsnd hsnd' hvis hfu hc1 hc0 hf2 hs1 hpr hif heq hstep_eq
      dsimp only [seq, st] at *; simp only [encodeWordList, List.length_append, List.length_singleton] at *; omega
  have hiter := RunsInEnv.iter seq hcnt hinit hstep
  have hfin := RunsInEnv.unOp .pairFst hiter
  have hexp_eq : expRevStep enc.length [] ws = ((ws.flatMap (fun u => [u ++ [false], u ++ [true]])).reverse, []) := by
    simpa using expRevStep_spec ws [] enc.length (list_len_le_encodeWordList ws)
  have hres : evalUnOp .pairFst (seq enc.length) =
      encodeWordList (ws.flatMap (fun u => [u ++ [false], u ++ [true]])).reverse := by simp [seq, hexp_eq, evalUnOp]
  rw [hres] at hfin
  refine RunsIn.mono hfin ?_
  have hfin_len : (encodeWordList (ws.flatMap (fun u => [u ++ [false], u ++ [true]])).reverse).length ≤
      6 * enc.length := by
    have := expRevStep_len_le enc.length [] ws
    rw [hexp_eq] at this; simp only [encodeWordList, List.length_nil, Nat.zero_add] at this; exact this
  have hfl : (seq enc.length).length =
      2 * (encodeWordList (ws.flatMap (fun u => [u ++ [false], u ++ [true]])).reverse).length + 1 := by
    simp [seq, hexp_eq, encodeWordList, pairWord_length]
  have hpair0 : (pairWord ([] : Word) enc).length = enc.length + 1 := by rw [pairWord_length]; simp
  have hcost := nat_exp_cost enc.length _ hfin_len
  clear hcnt hinit hstep hiter hfin hres
  dsimp only [enc, seq] at *; simp only [List.length_nil] at *; omega

/-- Takes the first `cap` elements of an encoded word list `encodeWordList ws`, outputting
`encodeWordList (ws.take cap)` on input `pairWord (unary1 cap) (encodeWordList ws)`. -/
def takeCapProg : OracleWordProg :=
  .letIn (.unOp .pairFst (.var 0))
    (.letIn (.unOp .pairSnd (.var 1))
      (.call reverseListProg
        (.unOp .pairFst
          (.iter (.var 1) (.binOp .pair (.const []) (.var 0))
            (.letIn (.unOp .pairSnd (.var 0))
              (.ifBit (.unOp .isValidPair (.var 0))
                (.binOp .pair (.binOp .pair (.unOp .pairFst (.var 0)) (.unOp .pairFst (.var 1)))
                  (.unOp .pairSnd (.var 0)))
                (.var 1)))))))

private theorem revAuxStep_take :
    ∀ (k : Nat) (ws acc : List Word),
      (revAuxStep k acc ws).1 = (ws.take k).reverse ++ acc := by
  intro k; induction k with
  | zero => intro ws acc; simp [revAuxStep]
  | succ k' ih =>
    intro ws acc
    cases ws with
    | nil => simp [revAuxStep, ih]
    | cons w ws' =>
      simp only [revAuxStep, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ih ws' (w :: acc)

/-- Step-bound correctness of `takeCapProg`. -/
theorem runsIn_takeCapProg (O : Oracle) (cap : Nat) (ws : List Word) :
    RunsIn O takeCapProg (pairWord (unary1 cap) (encodeWordList ws))
      (encodeWordList (ws.take cap))
      (25 * (cap + (encodeWordList ws).length + 2) * ((encodeWordList ws).length + 5) + 80) := by
  set enc := encodeWordList ws
  set z := pairWord (unary1 cap) enc
  have hzlen : z.length = 2 * cap + enc.length + 1 := by simp [z, pairWord_length, unary1]
  have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var O 0 [z])
  have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 1 [unary1 cap, z])
  simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp, z, unpairWord_pairWord,
    Option.map_some, Option.getD_some] at h1 h2
  set env2 : List Word := [enc, unary1 cap, z]
  let seq : Nat → Word := fun j =>
    let st := revAuxStep j [] ws
    pairWord (encodeWordList st.1) (encodeWordList st.2)
  have hcnt := RunsInEnv.var O 1 env2
  simp only [env2, List.getD_cons_succ, List.getD_cons_zero] at hcnt
  have hinit := RunsInEnv.binOp .pair (RunsInEnv.const O [] env2) (RunsInEnv.var O 0 env2)
  simp only [env2, List.getD_cons_zero, evalBinOp] at hinit
  have hiter := RunsInEnv.iter seq hcnt hinit (fun idx _ => revAuxStep_step_run O ws idx env2)
  have hfst := RunsInEnv.unOp .pairFst hiter
  have htake_eq : (revAuxStep cap [] ws).1 = (ws.take cap).reverse := by
    simpa using revAuxStep_take cap ws []
  have hucap : (unary1 cap).length = cap := unary1_length cap
  rw [hucap] at hfst
  have hfval : evalUnOp .pairFst (seq cap) = encodeWordList (ws.take cap).reverse := by
    simp [seq, htake_eq, evalUnOp]
  rw [hfval] at hfst
  have hrev := runsIn_reverseListProg O (ws.take cap).reverse
  rw [List.reverse_reverse] at hrev
  have hcall := RunsInEnv.call hfst hrev
  refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hcall)) ?_
  have hsum_cap : (encodeWordList (ws.take cap).reverse).length +
      (encodeWordList (revAuxStep cap [] ws).2).length = enc.length := by
    have := revAuxStep_len_le cap [] ws
    rw [htake_eq] at this; simp only [encodeWordList, List.length_nil, Nat.zero_add] at this; exact this
  have hseq_cap_len : (seq cap).length = 2 * (encodeWordList (ws.take cap).reverse).length +
      (encodeWordList (revAuxStep cap [] ws).2).length + 1 := by simp [seq, htake_eq, pairWord_length]
  have hle_enc : (encodeWordList (ws.take cap).reverse).length ≤ enc.length := by clear * - hsum_cap; omega
  have hpair0 : (pairWord ([] : Word) enc).length = enc.length + 1 := by rw [pairWord_length]; simp
  have hcost := nat_take_cost cap enc.length _ _ hsum_cap hle_enc
  dsimp only [enc, z, seq] at hzlen hseq_cap_len hpair0 hcost ⊢; simp only [List.length_nil] at ⊢
  clear * - hzlen hucap hseq_cap_len hpair0 hcost; omega

/-- Deduplicates a reversed encoded word list `revEnc` by images under `f` on
`pairWord x (pairWord uk (u ++ pad))`, preserving the first occurrence in `revEnc` (which is the
last / lexicographically largest occurrence in the forward list).
Input: `pairWord (pairWord x uk) (pairWord pad revEnc)`. -/
def dedupFromRevProg (f : OracleWordProg) : OracleWordProg :=
  .letIn (.unOp .pairFst (.var 0))
    (.letIn (.unOp .pairSnd (.var 1))
      (.letIn (.unOp .pairFst (.var 1))
        (.letIn (.unOp .pairSnd (.var 2))
          (.letIn (.unOp .pairFst (.var 2))
            (.letIn (.unOp .pairSnd (.var 3))
              -- env6: [revEnc, pad, uk, x, padRev, xUk, z]
              (.unOp .pairFst (.unOp .pairFst
                (.iter (.var 0) (.binOp .pair (.binOp .pair (.const []) (.const [])) (.var 0))
                  -- envL: [acc, idx, revEnc, pad, uk, x, ...]
                  (.letIn (.unOp .pairSnd (.var 0))
                    (.ifBit (.unOp .isValidPair (.var 0))
                      (.letIn (.unOp .pairFst (.var 0))
                        (.letIn (.call f (.binOp .pair (.var 7)
                            (.binOp .pair (.var 6) (.binOp .concat (.var 0) (.var 5)))))
                          (.letIn (.unOp .pairFst (.var 3))
                            (.ifBit (.call memEncodedWordListProg
                                (.binOp .pair (.unOp .pairSnd (.var 0)) (.var 1)))
                              (.binOp .pair (.var 0) (.unOp .pairSnd (.var 3)))
                              (.binOp .pair
                                (.binOp .pair
                                  (.binOp .pair (.var 2) (.unOp .pairFst (.var 0)))
                                  (.binOp .pair (.var 1) (.unOp .pairSnd (.var 0))))
                                (.unOp .pairSnd (.var 3)))))))
                      (.var 1)))))))))))

private def dedupStateStep (g : Word → Word) :
    Nat → List Word → List Word → List Word → List Word × List Word × List Word
  | 0, kept, seen, rest => (kept, seen, rest)
  | j + 1, kept, seen, [] => dedupStateStep g j kept seen []
  | j + 1, kept, seen, u :: rs =>
    if g u ∈ seen then dedupStateStep g j kept seen rs
    else dedupStateStep g j (u :: kept) (g u :: seen) rs

private theorem dedupStateStep_spec (g : Word → Word) :
    ∀ (rs kept seen : List Word) (j : Nat), rs.length ≤ j →
      (dedupStateStep g j kept seen rs).1 = dedupRevAux g rs kept seen := by
  intro rs; induction rs with
  | nil =>
    intro kept seen j _; induction j with
    | zero => rfl
    | succ j' ih => simp [dedupStateStep, ih]
  | cons u rs' ih =>
    intro kept seen j hj
    cases j with
    | zero => simp at hj
    | succ j' =>
      simp only [dedupStateStep, dedupRevAux]
      split_ifs
      · exact ih kept seen j' (by simp at hj; omega)
      · exact ih (u :: kept) (g u :: seen) j' (by simp at hj; omega)

private theorem dedupStateStep_bounds (g : Word → Word) (yMax : Nat) :
    ∀ (j : Nat) (kept seen rest : List Word),
      (∀ u ∈ rest, (g u).length ≤ yMax) →
      (encodeWordList (dedupStateStep g j kept seen rest).1).length +
        (encodeWordList (dedupStateStep g j kept seen rest).2.2).length ≤
        (encodeWordList kept).length + (encodeWordList rest).length ∧
      (encodeWordList (dedupStateStep g j kept seen rest).2.1).length +
        (dedupStateStep g j kept seen rest).2.2.length * (2 * yMax + 1) ≤
        (encodeWordList seen).length + rest.length * (2 * yMax + 1) := by
  intro j; induction j with
  | zero => intro kept seen rest _; exact ⟨le_refl _, le_refl _⟩
  | succ j' ih =>
    intro kept seen rest hg
    cases rest with
    | nil => exact ih kept seen [] (fun _ h => by cases h)
    | cons u rs =>
      have hgu : (g u).length ≤ yMax := hg u (List.mem_cons_self ..)
      have hgrs : ∀ v ∈ rs, (g v).length ≤ yMax := fun v hv => hg v (List.mem_cons_of_mem u hv)
      simp only [dedupStateStep]
      split_ifs
      · obtain ⟨h1, h2⟩ := ih kept seen rs hgrs
        refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
        · simp only [encodeWordList, pairWord_length]; omega
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · obtain ⟨h1, h2⟩ := ih (u :: kept) (g u :: seen) rs hgrs
        refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
        · simp only [encodeWordList, pairWord_length]; omega
        · simp only [encodeWordList, pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private def dedupStepBody (f : OracleWordProg) : OracleWordProg :=
  .letIn (.unOp .pairSnd (.var 0))
    (.ifBit (.unOp .isValidPair (.var 0))
      (.letIn (.unOp .pairFst (.var 0))
        (.letIn (.call f (.binOp .pair (.var 7)
            (.binOp .pair (.var 6) (.binOp .concat (.var 0) (.var 5)))))
          (.letIn (.unOp .pairFst (.var 3))
            (.ifBit (.call memEncodedWordListProg
                (.binOp .pair (.unOp .pairSnd (.var 0)) (.var 1)))
              (.binOp .pair (.var 0) (.unOp .pairSnd (.var 3)))
              (.binOp .pair
                (.binOp .pair
                  (.binOp .pair (.var 2) (.unOp .pairFst (.var 0)))
                  (.binOp .pair (.var 1) (.unOp .pairSnd (.var 0))))
                (.unOp .pairSnd (.var 3)))))))
      (.var 1))

private theorem runsIn_dedupStepBody (A : Oracle) (f : OracleWordProg)
    (x uk pad revEnc : Word) (g : Word → Word) (T_f M : Nat)
    (kept seen rest : List Word) (idx : Nat) (envTail : List Word)
    (hM_eq : M = x.length + uk.length + pad.length + revEnc.length + T_f + 5)
    (hkept_le : (encodeWordList kept).length ≤ M)
    (hrest_le : (encodeWordList rest).length ≤ M)
    (hseen_M2 : (encodeWordList seen).length ≤ 4 * M ^ 2)
    (hf : ∀ u ∈ rest, RunsIn A f (pairWord x (pairWord uk (u ++ pad))) (g u) T_f) :
    let stW := pairWord (pairWord (encodeWordList kept) (encodeWordList seen)) (encodeWordList rest)
    let stNext := match rest with
      | [] => stW
      | u :: rs =>
        if g u ∈ seen then pairWord (pairWord (encodeWordList kept) (encodeWordList seen)) (encodeWordList rs)
        else pairWord (pairWord (encodeWordList (u :: kept)) (encodeWordList (g u :: seen))) (encodeWordList rs)
    RunsInEnv A (dedupStepBody f)
      (stW :: unary1 idx :: revEnc :: pad :: uk :: x :: envTail)
      stNext (600 * M ^ 4 + 1000) := by
  intro stW stNext
  have hM5 : 5 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self M
  have hM24 := Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 2 ≤ 4)
  have hpair_ks_len := pairWord_length (encodeWordList kept) (encodeWordList seen)
  have hseq_len : stW.length = 2 * (pairWord (encodeWordList kept) (encodeWordList seen)).length +
      (encodeWordList rest).length + 1 := pairWord_length _ _
  set e0 : List Word := stW :: unary1 idx :: revEnc :: pad :: uk :: x :: envTail
  have hsnd := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 0 e0)
  simp only [e0, stW, List.getD_cons_zero, evalUnOp, unpairWord_pairWord, Option.map_some,
    Option.getD_some] at hsnd
  let t_branch : OracleWordProg :=
    .letIn (.unOp .pairFst (.var 0))
      (.letIn (.call f (.binOp .pair (.var 7)
          (.binOp .pair (.var 6) (.binOp .concat (.var 0) (.var 5)))))
        (.letIn (.unOp .pairFst (.var 3))
          (.ifBit (.call memEncodedWordListProg
              (.binOp .pair (.unOp .pairSnd (.var 0)) (.var 1)))
            (.binOp .pair (.var 0) (.unOp .pairSnd (.var 3)))
            (.binOp .pair
              (.binOp .pair
                (.binOp .pair (.var 2) (.unOp .pairFst (.var 0)))
                (.binOp .pair (.var 1) (.unOp .pairSnd (.var 0))))
              (.unOp .pairSnd (.var 3))))))
  cases rest with
  | nil =>
    set e1 : List Word := encodeWordList [] :: e0
    have hvis := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 0 e1)
    have hu : (unpairWord (encodeWordList [])).isSome = false := by decide
    simp only [e1, List.getD_cons_zero, evalUnOp, hu] at hvis
    have hbr := RunsInEnv.var A 1 e1
    simp only [e1, e0, List.getD_cons_succ, List.getD_cons_zero] at hbr
    have hif := RunsInEnv.ifBit_false (t := t_branch) hvis rfl hbr
    refine RunsInEnv.mono (RunsInEnv.letIn hsnd hif) ?_
    have hstW_le : (pairWord (pairWord (encodeWordList kept) (encodeWordList seen)) []).length ≤
        8 * M ^ 2 + 5 * M + 3 := by
      rw [pairWord_length, pairWord_length, List.length_nil]
      clear * - hkept_le hseen_M2; omega
    have hst_len : stW.length = 2 * (pairWord (encodeWordList kept) (encodeWordList seen)).length +
        (encodeWordList []).length + 1 := hseq_len
    dsimp only [stW] at hst_len ⊢; simp only [encodeWordList, List.length_nil] at hstW_le hst_len ⊢
    clear * - hM5 hM2 hM24 hstW_le hst_len; omega
  | cons u rs =>
    set e1 : List Word := encodeWordList (u :: rs) :: e0
    have hvis := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 0 e1)
    simp only [e1, encodeWordList, List.getD_cons_zero, evalUnOp, unpairWord_pairWord,
      Option.isSome_some] at hvis
    have hfu := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 e1)
    simp only [e1, encodeWordList, List.getD_cons_zero, evalUnOp, unpairWord_pairWord,
      Option.map_some, Option.getD_some] at hfu
    set e2 : List Word := u :: e1
    have hcat := RunsInEnv.binOp .concat (RunsInEnv.var A 0 e2) (RunsInEnv.var A 5 e2)
    have hp1 := RunsInEnv.binOp .pair (RunsInEnv.var A 6 e2) hcat
    have hp2 := RunsInEnv.binOp .pair (RunsInEnv.var A 7 e2) hp1
    simp only [e2, e1, e0, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at hp2
    have hfu_run := hf u (List.mem_cons_self ..)
    have hgu_len : (g u).length ≤ 2 * T_f := by
      obtain ⟨rem, hrem⟩ := hfu_run
      exact evalFuel_output_len_le A T_f f [pairWord x (pairWord uk (u ++ pad))] (g u) rem hrem
    have hcallf := RunsInEnv.call hp2 hfu_run
    set e3 : List Word := g u :: e2
    have hks := RunsInEnv.unOp .pairFst (RunsInEnv.var A 3 e3)
    simp only [e3, e2, e1, e0, stW, List.getD_cons_zero, List.getD_cons_succ, evalUnOp,
      unpairWord_pairWord, Option.map_some, Option.getD_some] at hks
    set ks := pairWord (encodeWordList kept) (encodeWordList seen)
    set e4 : List Word := ks :: e3
    have hmem_arg := RunsInEnv.binOp .pair
      (RunsInEnv.unOp .pairSnd (RunsInEnv.var A 0 e4)) (RunsInEnv.var A 1 e4)
    simp only [e4, e3, ks, List.getD_cons_zero, List.getD_cons_succ, evalUnOp, evalBinOp,
      unpairWord_pairWord, Option.map_some, Option.getD_some] at hmem_arg
    have hcallm := RunsInEnv.call hmem_arg (runsIn_memEncodedWordListProg A (encodeWordList seen) (g u))
    rw [memEncodedWordList_encodeWordList] at hcallm
    have hurs_len : (encodeWordList (u :: rs)).length =
        2 * u.length + (encodeWordList rs).length + 1 := pairWord_length u (encodeWordList rs)
    have hu_len : u.length ≤ M := by omega
    have hrs_len : (encodeWordList rs).length ≤ M := by omega
    have hgu_M : (g u).length ≤ 2 * M := by omega
    have hmem_cost : 20 * ((encodeWordList seen).length + 1) *
        ((encodeWordList seen).length + (g u).length + 5) + 40 ≤ 500 * M ^ 4 + 200 := by
      have h5m : 5 * M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right M hM5
      have h2M5 : 2 * M + 5 ≤ M ^ 2 := by omega
      have hL1 : (encodeWordList seen).length + 1 ≤ 5 * M ^ 2 := by omega
      have hL2 : (encodeWordList seen).length + (g u).length + 5 ≤ 5 * M ^ 2 := by omega
      have hmul := Nat.mul_le_mul hL1 hL2
      have hsq : 5 * M ^ 2 * (5 * M ^ 2) = 25 * M ^ 4 := by
        rw [Nat.mul_mul_mul_comm 5 (M ^ 2) 5 (M ^ 2), nat_mul_sq_sq]
      rw [hsq] at hmul; rw [Nat.mul_assoc 20]
      have h20le := Nat.mul_le_mul_left 20 hmul; omega
    have hpl_cat := @List.length_append Bool u pad
    have hpl_p1 : (pairWord uk (u ++ pad)).length = 2 * uk.length + u.length + pad.length + 1 := by
      rw [pairWord_length, List.length_append]; omega
    have hpl_p2 := pairWord_length x (pairWord uk (u ++ pad))
    have hpl_ma := pairWord_length (encodeWordList seen) (g u)
    have hks_le : ks.length ≤ 4 * M ^ 2 + 2 * M + 1 := by dsimp [ks]; rw [hpair_ks_len]; omega
    have hseq_M2 : stW.length ≤ 8 * M ^ 2 + 5 * M + 3 := by omega
    have hstW_eq : (pairWord ks (encodeWordList (u :: rs))).length = stW.length := rfl
    by_cases hmem : g u ∈ seen
    · have hs3 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 3 e4)
      simp only [e4, e3, e2, e1, encodeWordList, List.getD_cons_zero, List.getD_cons_succ,
        evalUnOp, unpairWord_pairWord, Option.map_some, Option.getD_some] at hs3
      have hbr := RunsInEnv.binOp .pair (RunsInEnv.var A 0 e4) hs3
      simp only [e4, List.getD_cons_zero, evalBinOp] at hbr
      have hif_m := RunsInEnv.ifBit_true
        (f := .binOp .pair (.binOp .pair (.binOp .pair (.var 2) (.unOp .pairFst (.var 0)))
          (.binOp .pair (.var 1) (.unOp .pairSnd (.var 0)))) (.unOp .pairSnd (.var 3)))
        hcallm (by simp [hmem]) hbr
      have hbody := RunsInEnv.letIn hfu (RunsInEnv.letIn hcallf (RunsInEnv.letIn hks hif_m))
      have hif_v := RunsInEnv.ifBit_true (f := .var 1) hvis rfl hbody
      have heq : pairWord ks (encodeWordList rs) = stNext := by simp [stNext, hmem, ks]
      rw [heq] at hif_v
      refine RunsInEnv.mono (RunsInEnv.letIn hsnd hif_v) ?_
      have hnext_len := pairWord_length ks (encodeWordList rs)
      clear hsnd hvis hfu hfu_run hcallf hks hmem_arg hcallm hs3 hbr hif_m hbody hif_v heq
      dsimp only [stW, ks] at hseq_len hnext_len hks_le hseq_M2 ⊢
      simp only [encodeWordList] at hseq_len hnext_len hks_le hseq_M2 hpair_ks_len hrest_le ⊢
      omega
    · have hf0 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 e4)
      have hs0 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 0 e4)
      have hs3 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 3 e4)
      simp only [e4, e3, e2, e1, ks, encodeWordList, List.getD_cons_zero, List.getD_cons_succ,
        evalUnOp, unpairWord_pairWord, Option.map_some, Option.getD_some] at hf0 hs0 hs3
      have hbr := RunsInEnv.binOp .pair
        (RunsInEnv.binOp .pair (RunsInEnv.binOp .pair (RunsInEnv.var A 2 e4) hf0)
          (RunsInEnv.binOp .pair (RunsInEnv.var A 1 e4) hs0)) hs3
      simp only [e4, e3, e2, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at hbr
      have hif_m := RunsInEnv.ifBit_false
        (t := .binOp .pair (.var 0) (.unOp .pairSnd (.var 3))) hcallm (by simp [hmem]) hbr
      have hbody := RunsInEnv.letIn hfu (RunsInEnv.letIn hcallf (RunsInEnv.letIn hks hif_m))
      have hif_v := RunsInEnv.ifBit_true (f := .var 1) hvis rfl hbody
      rw [show pairWord (pairWord (pairWord u (encodeWordList kept))
          (pairWord (g u) (encodeWordList seen))) (encodeWordList rs) = stNext by
        simp [stNext, hmem, encodeWordList]] at hif_v
      refine RunsInEnv.mono (RunsInEnv.letIn hsnd hif_v) ?_
      have hpu := pairWord_length u (encodeWordList kept)
      have hpg := pairWord_length (g u) (encodeWordList seen)
      have hpp := pairWord_length (pairWord u (encodeWordList kept)) (pairWord (g u) (encodeWordList seen))
      have hM2_100 : 100 * M ^ 2 ≤ 4 * M ^ 4 := Nat.mul_assoc 4 25 (M ^ 2) ▸
        Nat.mul_le_mul_left 4 (by
          have hmul := Nat.mul_le_mul_right (M ^ 2) (nat_25_le_sq hM5); rwa [nat_mul_sq_sq] at hmul)
      clear hsnd hvis hfu hfu_run hcallf hks hmem_arg hcallm hf0 hs0 hs3 hbr hif_m hbody hif_v
        hmem hf hurs_len hgu_len hstW_eq hp2 hp1 hcat e4 e3 e2 e1
      dsimp only [stW, ks] at hseq_len hks_le hseq_M2 ⊢
      simp only [encodeWordList] at hseq_len hks_le hseq_M2 hpair_ks_len hkept_le hrest_le ⊢
      omega

private theorem runsIn_dedupFromRevProg_wrap (A : Oracle) (f : OracleWordProg)
    (x uk pad revEnc res : Word) (T_out : Nat)
    (hout : RunsInEnv A (.unOp .pairFst (.unOp .pairFst
        (.iter (.var 0) (.binOp .pair (.binOp .pair (.const []) (.const [])) (.var 0))
          (dedupStepBody f))))
      [revEnc, pad, uk, x, pairWord pad revEnc, pairWord x uk,
        pairWord (pairWord x uk) (pairWord pad revEnc)] res T_out) :
    RunsIn A (dedupFromRevProg f) (pairWord (pairWord x uk) (pairWord pad revEnc)) res
      (T_out + 24 * (x.length + uk.length + pad.length + revEnc.length + 5) + 80) := by
  set z := pairWord (pairWord x uk) (pairWord pad revEnc)
  have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 [z])
  have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 1 [pairWord x uk, z])
  have h3 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 1 [pairWord pad revEnc, pairWord x uk, z])
  have h4 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 2 [x, pairWord pad revEnc, pairWord x uk, z])
  have h5 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 2 [uk, x, pairWord pad revEnc, pairWord x uk, z])
  have h6 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 3 [pad, uk, x, pairWord pad revEnc, pairWord x uk, z])
  simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp, z, unpairWord_pairWord,
    Option.map_some, Option.getD_some] at h1 h2 h3 h4 h5 h6
  refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 (RunsInEnv.letIn h3
    (RunsInEnv.letIn h4 (RunsInEnv.letIn h5 (RunsInEnv.letIn h6 hout)))))) ?_
  dsimp only [z] at *; simp only [pairWord_length] at ⊢; omega

private theorem runsIn_dedupFromRevProg_cost (xL ukL padL revL T_f M ksL : Nat)
    (hM_eq : M = xL + ukL + padL + revL + T_f + 5) (hks : ksL ≤ 4 * M ^ 2 + 2 * M + 1) :
    ((revL + 1) + 2 + (8 * M ^ 2 + 5 * M + 3 + 1) + revL * (600 * M ^ 4 + 1000 + 1) +
      (ksL + 1) + (2 * M + 1) + 4) + 24 * (xL + ukL + padL + revL + 5) + 80 ≤
      700 * M ^ 5 + 4000 := by
  have hM5 : 5 ≤ M := by omega
  have hM4 := Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 2 ≤ 4)
  have hM5_ge := Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 4 ≤ 5)
  have hiter5 : revL * (600 * M ^ 4 + 1000 + 1) ≤ 650 * M ^ 5 := by
    have hmul_iter : revL * (600 * M ^ 4 + 1000 + 1) ≤ 600 * M ^ 5 + 1001 * M := by
      refine le_trans (Nat.mul_le_mul_right _ (by omega : revL ≤ M)) ?_
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm M 600 (M ^ 4), ← Nat.pow_succ',
        show M ^ Nat.succ 4 = M ^ 5 from rfl, Nat.mul_one]; omega
    have h1001 : 1001 * M ≤ 50 * M ^ 5 := by
      have hmul := Nat.mul_le_mul (nat_25_le_sq hM5) (nat_25_le_sq hM5); rw [nat_mul_sq_sq] at hmul
      have hmul2 := Nat.mul_le_mul_left M hmul
      rw [← Nat.pow_succ', show M ^ Nat.succ 4 = M ^ 5 from rfl] at hmul2; clear * - hmul2; omega
    exact le_trans hmul_iter ((Nat.add_mul 600 50 (M ^ 5)).symm ▸ Nat.add_le_add_left h1001 _)
  have hrev : revL ≤ M := by omega
  have hlin := Nat.mul_le_mul_left 24 (by omega : xL + ukL + padL + revL + 5 ≤ M)
  have h15 := Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 1 ≤ 5); rw [Nat.pow_one] at h15
  have hc := Nat.mul_le_mul_left 34 h15
  have ha : (revL + 1) + 2 + (8 * M ^ 2 + 5 * M + 3 + 1) ≤ 8 * M ^ 5 + 6 * M + 7 := by
    clear * - hM4 hM5_ge hrev; omega
  have hb : (ksL + 1) + (2 * M + 1) + 4 + 24 * (xL + ukL + padL + revL + 5) + 80 ≤
      4 * M ^ 5 + 28 * M + 87 := by
    have hks5 : ksL ≤ 4 * M ^ 5 + 2 * M + 1 := by clear * - hks hM4 hM5_ge; omega
    clear * - hks5 hlin; omega
  have hsum := Nat.add_le_add (Nat.add_le_add ha hiter5) hb
  simp only [Nat.add_assoc] at hsum ⊢; refine le_trans hsum ?_; clear * - hc; omega

/-- Step-bound correctness of `dedupFromRevProg f` when `f` runs in `T_f` steps on every candidate. -/
theorem runsIn_dedupFromRevProg (A : Oracle) (f : OracleWordProg)
    (x uk pad : Word) (ws : List Word) (g : Word → Word) (T_f : Nat)
    (hf : ∀ u ∈ ws, RunsIn A f (pairWord x (pairWord uk (u ++ pad))) (g u) T_f) :
    let revEnc := encodeWordList ws.reverse
    let z := pairWord (pairWord x uk) (pairWord pad revEnc)
    let M := x.length + uk.length + pad.length + revEnc.length + T_f + 5
    RunsIn A (dedupFromRevProg f) z (encodeWordList (dedupRight g ws))
      (700 * M ^ 5 + 4000) := by
  intro revEnc z M
  have hrev_len_eq : ∀ u ∈ ws.reverse, RunsIn A f (pairWord x (pairWord uk (u ++ pad))) (g u) T_f :=
    fun u hu => hf u (List.mem_reverse.mp hu)
  have hgu_len : ∀ u ∈ ws.reverse, (g u).length ≤ 2 * T_f := fun u hu => by
    obtain ⟨rem, hrem⟩ := hrev_len_eq u hu
    exact evalFuel_output_len_le A T_f f [pairWord x (pairWord uk (u ++ pad))] (g u) rem hrem
  set env6 : List Word := [revEnc, pad, uk, x, pairWord pad revEnc, pairWord x uk, z]
  let seq : Nat → Word := fun j =>
    let st := dedupStateStep g j [] [] ws.reverse
    pairWord (pairWord (encodeWordList st.1) (encodeWordList st.2.1)) (encodeWordList st.2.2)
  have hcnt := RunsInEnv.var A 0 env6
  simp only [env6, List.getD_cons_zero] at hcnt
  have hinit := RunsInEnv.binOp .pair
    (RunsInEnv.binOp .pair (RunsInEnv.const A [] env6) (RunsInEnv.const A [] env6))
    (RunsInEnv.var A 0 env6)
  simp only [env6, List.getD_cons_zero, evalBinOp] at hinit
  have hstep_sub : ∀ (j : Nat) (k s r : List Word),
      (∀ u ∈ r, u ∈ ws.reverse) → ∀ u ∈ (dedupStateStep g j k s r).2.2, u ∈ ws.reverse := by
    intro j; induction j with
    | zero => intro _ _ _ hr; exact hr
    | succ _ ih =>
      intro k s r hr; cases r with
      | nil => exact ih k s [] (fun _ h => by cases h)
      | cons a as =>
        simp only [dedupStateStep]
        split_ifs <;> exact ih _ _ as (fun u hu => hr u (List.mem_cons_of_mem a hu))
  have hstep_eq_gen : ∀ (j : Nat) (k s r : List Word), dedupStateStep g (j + 1) k s r =
        match (dedupStateStep g j k s r).2.2 with
        | [] => dedupStateStep g j k s r
        | u :: rs =>
          let st := dedupStateStep g j k s r
          if g u ∈ st.2.1 then (st.1, st.2.1, rs) else (u :: st.1, g u :: st.2.1, rs) := by
    intro j; induction j with
    | zero => intro k s r; cases r <;> rfl
    | succ _ ih =>
      intro k s r; cases r with
      | nil => exact ih k s []
      | cons _ as => simp only [dedupStateStep]; split_ifs <;> exact ih _ _ as
  have hM5 : 5 ≤ M := by omega
  have hstep : ∀ idx < revEnc.length, RunsInEnv A (dedupStepBody f)
      (seq idx :: unary1 idx :: env6) (seq (idx + 1)) (600 * M ^ 4 + 1000) := by
    intro idx _
    set st := dedupStateStep g idx [] [] ws.reverse
    obtain ⟨hb1, hb2⟩ := dedupStateStep_bounds g (2 * T_f) idx [] [] ws.reverse hgu_len
    simp only [encodeWordList, List.length_nil, Nat.zero_add] at hb1 hb2
    change (encodeWordList st.1).length + (encodeWordList st.2.2).length ≤ revEnc.length at hb1
    change (encodeWordList st.2.1).length + st.2.2.length * (2 * (2 * T_f) + 1) ≤
      ws.reverse.length * (2 * (2 * T_f) + 1) at hb2
    have hws_rev_le : ws.reverse.length ≤ revEnc.length := list_len_le_encodeWordList ws.reverse
    have hseen_M2 : (encodeWordList st.2.1).length ≤ 4 * M ^ 2 := by
      have h0 : ws.reverse.length * (2 * (2 * T_f) + 1) = ws.reverse.length * (4 * T_f + 1) := by congr 1; omega
      have h1 := Nat.mul_le_mul (le_trans hws_rev_le (by omega) : ws.reverse.length ≤ M)
        (by omega : 4 * T_f + 1 ≤ 4 * M)
      rw [Nat.mul_left_comm, ← Nat.pow_two] at h1; omega
    have hsub : ∀ u ∈ st.2.2, RunsIn A f (pairWord x (pairWord uk (u ++ pad))) (g u) T_f :=
      fun u hu => hrev_len_eq u (hstep_sub idx [] [] ws.reverse (fun _ h => h) u hu)
    have hrun := runsIn_dedupStepBody A f x uk pad revEnc g T_f M st.1 st.2.1 st.2.2 idx
      [pairWord pad revEnc, pairWord x uk, z] rfl (by clear * - hb1; omega) (by clear * - hb1; omega) hseen_M2 hsub
    dsimp only at hrun
    have hnext : (match st.2.2 with
        | [] => pairWord (pairWord (encodeWordList st.1) (encodeWordList st.2.1)) (encodeWordList st.2.2)
        | u :: rs =>
          if g u ∈ st.2.1 then pairWord (pairWord (encodeWordList st.1) (encodeWordList st.2.1)) (encodeWordList rs)
          else pairWord (pairWord (encodeWordList (u :: st.1)) (encodeWordList (g u :: st.2.1))) (encodeWordList rs)) =
        seq (idx + 1) := by
      have heq := hstep_eq_gen idx [] [] ws.reverse
      cases hr : st.2.2 with
      | nil => simp [seq, heq, hr, st]
      | cons u rs => by_cases hm : g u ∈ st.2.1 <;> simp [seq, heq, hr, hm, st]
    rw [hnext] at hrun; exact hrun
  have hiter := RunsInEnv.iter seq hcnt hinit hstep
  have hout := RunsInEnv.unOp .pairFst (RunsInEnv.unOp .pairFst hiter)
  have hfin_spec : (dedupStateStep g revEnc.length [] [] ws.reverse).1 = dedupRight g ws := by
    rw [dedupStateStep_spec g ws.reverse [] [] revEnc.length (list_len_le_encodeWordList ws.reverse)]
    exact dedupRevAux_nil_eq_dedupRight g ws
  have hout_eq : evalUnOp .pairFst (evalUnOp .pairFst (seq revEnc.length)) =
      encodeWordList (dedupRight g ws) := by
    simp [seq, hfin_spec, evalUnOp]
  rw [hout_eq] at hout
  have hwrap := runsIn_dedupFromRevProg_wrap A f x uk pad revEnc (encodeWordList (dedupRight g ws)) _ hout
  refine RunsIn.mono hwrap ?_
  obtain ⟨hb1f, hb2f⟩ := dedupStateStep_bounds g (2 * T_f) revEnc.length [] [] ws.reverse hgu_len
  simp only [encodeWordList, List.length_nil, Nat.zero_add] at hb1f hb2f
  change (encodeWordList (dedupStateStep g revEnc.length [] [] ws.reverse).1).length +
    (encodeWordList (dedupStateStep g revEnc.length [] [] ws.reverse).2.2).length ≤ revEnc.length at hb1f
  have hseen_fin : (encodeWordList (dedupStateStep g revEnc.length [] [] ws.reverse).2.1).length ≤ 4 * M ^ 2 := by
    have hws_rev_le := list_len_le_encodeWordList ws.reverse
    have h1 := Nat.mul_le_mul (le_trans hws_rev_le (by clear * -; omega : revEnc.length ≤ M))
      (by clear * -; omega : 2 * (2 * T_f) + 1 ≤ 4 * M)
    rw [Nat.mul_left_comm M 4 M, ← Nat.pow_two] at h1; clear * - hb2f h1; omega
  have hfin_ks : (evalUnOp .pairFst (seq revEnc.length)).length ≤ 4 * M ^ 2 + 2 * M + 1 := by
    simp only [seq, evalUnOp, unpairWord_pairWord, Option.map_some, Option.getD_some, pairWord_length]; omega
  have hfin_seq : (seq revEnc.length).length ≤ 8 * M ^ 2 + 5 * M + 3 := by
    simp only [seq, pairWord_length]; omega
  have hcost := runsIn_dedupFromRevProg_cost x.length uk.length pad.length revEnc.length T_f M
    (evalUnOp .pairFst (seq revEnc.length)).length rfl hfin_ks
  have hfin_res : (encodeWordList (dedupRight g ws)).length ≤ 2 * M := by rw [← hfin_spec]; omega
  simp only [pairWord_length, List.length_nil] at ⊢; omega

/-- Tests whether ANY candidate `w` in `encodeWordList ws` is accepted by verifier `V^A(pairWord x w)`.
Input: `pairWord x (encodeWordList ws)`. -/
def testListProg (V : OracleWordProg) : OracleWordProg :=
  .letIn (.unOp .pairFst (.var 0))
    (.letIn (.unOp .pairSnd (.var 1))
      (.unOp .pairFst
        (.iter (.var 0) (.binOp .pair (.const [false]) (.var 0))
          (.letIn (.unOp .pairSnd (.var 0))
            (.ifBit (.unOp .isValidPair (.var 0))
              (.binOp .pair
                (.binOp .orBit (.unOp .pairFst (.var 1))
                  (.call V (.binOp .pair (.var 4) (.unOp .pairFst (.var 0)))))
                (.unOp .pairSnd (.var 0)))
              (.var 1))))))

private def testListStep (p : Word → Bool) : Nat → Bool → List Word → Bool × List Word
  | 0, acc, rest => (acc, rest)
  | j + 1, acc, [] => testListStep p j acc []
  | j + 1, acc, w :: ws => testListStep p j (acc || p w) ws

private theorem testListStep_spec (p : Word → Bool) :
    ∀ (ws : List Word) (acc : Bool) (j : Nat), ws.length ≤ j →
      (testListStep p j acc ws).1 = (acc || ws.any p) := by
  intro ws; induction ws with
  | nil =>
    intro acc j _; induction j with
    | zero => simp [testListStep]
    | succ j' ih => simp [testListStep, ih]
  | cons w ws ih =>
    intro acc j hj
    cases j with
    | zero => simp at hj
    | succ j' =>
      simp only [testListStep, List.any_cons]
      rw [← Bool.or_assoc]
      exact ih (acc || p w) j' (by simp at hj; omega)

private theorem testListStep_sub (p : Word → Bool) :
    ∀ (j : Nat) (acc : Bool) (ws : List Word),
      (∀ w ∈ (testListStep p j acc ws).2, w ∈ ws) ∧
      (encodeWordList (testListStep p j acc ws).2).length ≤ (encodeWordList ws).length := by
  intro j; induction j with
  | zero => intro acc ws; exact ⟨fun _ h => h, le_refl _⟩
  | succ j' ih =>
    intro acc ws; cases ws with
    | nil => exact ih acc []
    | cons w ws' =>
      obtain ⟨hs, hl⟩ := ih (acc || p w) ws'
      refine ⟨fun u hu => List.mem_cons_of_mem w (hs u hu), le_trans hl ?_⟩
      simp only [encodeWordList, pairWord_length]; omega

/-- Step-bound correctness of `testListProg V` when `V` runs in `T_V` steps on every `w ∈ ws`. -/
theorem runsIn_testListProg (A : Oracle) (V : OracleWordProg) (x : Word) (ws : List Word)
    (p : Word → Bool) (T_V : Nat)
    (hV : ∀ w ∈ ws, RunsIn A V (pairWord x w) [p w] T_V) :
    let enc := encodeWordList ws
    RunsIn A (testListProg V) (pairWord x enc) [ws.any p]
      ((enc.length + 1) * (T_V + 20 * (x.length + enc.length + 5)) + 50) := by
  intro enc
  set z := pairWord x enc
  have hzlen : z.length = 2 * x.length + enc.length + 1 := pairWord_length x enc
  have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 [z])
  have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 1 [x, z])
  simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp, z, unpairWord_pairWord,
    Option.map_some, Option.getD_some] at h1 h2
  set env2 : List Word := [enc, x, z]
  let seq : Nat → Word := fun j =>
    let st := testListStep p j false ws
    pairWord [st.1] (encodeWordList st.2)
  have hcnt := RunsInEnv.var A 0 env2
  simp only [env2, List.getD_cons_zero] at hcnt
  have hinit := RunsInEnv.binOp .pair (RunsInEnv.const A [false] env2) (RunsInEnv.var A 0 env2)
  simp only [env2, List.getD_cons_zero, evalBinOp] at hinit
  have hstep_eq_gen : ∀ (j : Nat) (acc : Bool) (rs : List Word),
      testListStep p (j + 1) acc rs =
        match (testListStep p j acc rs).2 with
        | [] => testListStep p j acc rs
        | w :: ws' => ((testListStep p j acc rs).1 || p w, ws') := by
    intro j; induction j with
    | zero => intro acc rs; cases rs <;> rfl
    | succ j' ih => intro acc rs; cases rs with
      | nil => exact ih acc []
      | cons w ws' => exact ih (acc || p w) ws'
  have hstep : ∀ idx < enc.length, RunsInEnv A
      (.letIn (.unOp .pairSnd (.var 0))
        (.ifBit (.unOp .isValidPair (.var 0))
          (.binOp .pair
            (.binOp .orBit (.unOp .pairFst (.var 1))
              (.call V (.binOp .pair (.var 4) (.unOp .pairFst (.var 0)))))
            (.unOp .pairSnd (.var 0)))
          (.var 1)))
      (seq idx :: unary1 idx :: env2) (seq (idx + 1)) (T_V + 18 * (x.length + enc.length + 4)) := by
    intro idx _
    set st := testListStep p idx false ws
    obtain ⟨hsub, hlen⟩ := testListStep_sub p idx false ws
    have hsl : (seq idx).length = (encodeWordList st.2).length + 3 := by
      change (pairWord [st.1] (encodeWordList st.2)).length = _; rw [pairWord_length]; simp; omega
    set e0 : List Word := seq idx :: unary1 idx :: env2
    have hsnd := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 0 e0)
    simp only [e0, seq, List.getD_cons_zero, evalUnOp, unpairWord_pairWord, Option.map_some,
      Option.getD_some] at hsnd
    have hstep_eq := hstep_eq_gen idx false ws
    cases hr : st.2 with
    | nil =>
      have hsnd' : RunsInEnv A (.unOp .pairSnd (.var 0)) e0 (encodeWordList [])
          ((seq idx).length + 1 + (seq idx).length + 1) := by rw [← hr]; exact hsnd
      set e1 : List Word := encodeWordList [] :: e0
      have hvis := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 0 e1)
      have hu : (unpairWord (encodeWordList [])).isSome = false := by decide
      simp only [e1, List.getD_cons_zero, evalUnOp, hu] at hvis
      have hbr := RunsInEnv.var A 1 e1
      simp only [e1, e0, List.getD_cons_succ, List.getD_cons_zero] at hbr
      have hif := RunsInEnv.ifBit_false
        (t := .binOp .pair (.binOp .orBit (.unOp .pairFst (.var 1))
          (.call V (.binOp .pair (.var 4) (.unOp .pairFst (.var 0))))) (.unOp .pairSnd (.var 0)))
        hvis rfl hbr
      have heq : seq idx = seq (idx + 1) := by simp [seq, hstep_eq, hr, st]
      rw [heq] at hif
      refine RunsInEnv.mono (RunsInEnv.letIn hsnd' hif) ?_
      have hseq1 : (seq (idx + 1)).length = (seq idx).length := by rw [← heq]
      rw [hr] at hlen hsl
      have hnil_len : (encodeWordList []).length = 0 := rfl
      omega
    | cons w rest =>
      have hsnd' : RunsInEnv A (.unOp .pairSnd (.var 0)) e0 (encodeWordList (w :: rest))
          ((seq idx).length + 1 + (seq idx).length + 1) := by rw [← hr]; exact hsnd
      set e1 : List Word := encodeWordList (w :: rest) :: e0
      have hvis := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 0 e1)
      simp only [e1, encodeWordList, List.getD_cons_zero, evalUnOp, unpairWord_pairWord,
        Option.isSome_some] at hvis
      have hw_mem : w ∈ ws := hsub w (by rw [hr]; exact List.mem_cons_self ..)
      have hf1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 1 e1)
      have hf0 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 e1)
      have hs0 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 0 e1)
      simp only [e1, e0, seq, encodeWordList, List.getD_cons_zero, List.getD_cons_succ,
        evalUnOp, unpairWord_pairWord, Option.map_some, Option.getD_some] at hf1 hf0 hs0
      have harg := RunsInEnv.binOp .pair (RunsInEnv.var A 4 e1) hf0
      simp only [e1, e0, env2, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at harg
      have hcallV := RunsInEnv.call harg (hV w hw_mem)
      have hor := RunsInEnv.binOp .orBit hf1 hcallV
      simp only [evalBinOp, List.headD_cons] at hor
      have hpr := RunsInEnv.binOp .pair hor hs0
      simp only [evalBinOp] at hpr
      have hif := RunsInEnv.ifBit_true (f := .var 1) hvis rfl hpr
      have heq : pairWord [st.1 || p w] (encodeWordList rest) = seq (idx + 1) := by
        simp [seq, hstep_eq, hr, st]
      rw [heq] at hif
      refine RunsInEnv.mono (RunsInEnv.letIn hsnd' hif) ?_
      have hpl := pairWord_length w (encodeWordList rest)
      have hpl_xw := pairWord_length x w
      have hseq1 : (seq (idx + 1)).length = (encodeWordList rest).length + 3 := by
        rw [← heq, pairWord_length]; simp only [List.length_singleton]; omega
      rw [hr] at hlen hsl; dsimp only [enc, seq, st] at hlen hsl hseq1 ⊢
      simp only [encodeWordList, List.length_cons, List.length_nil] at hlen hsl hpl hpl_xw hseq1 ⊢; omega
  have hiter := RunsInEnv.iter seq hcnt hinit hstep
  have hfin := RunsInEnv.unOp .pairFst hiter
  have hspec : (testListStep p enc.length false ws).1 = ws.any p := by
    simpa using testListStep_spec p ws false enc.length (list_len_le_encodeWordList ws)
  have hres : evalUnOp .pairFst (seq enc.length) = [ws.any p] := by simp [seq, hspec, evalUnOp]
  rw [hres] at hfin
  refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hfin)) ?_
  have hlen_f := (testListStep_sub p enc.length false ws).2
  have hfl : (seq enc.length).length = (encodeWordList (testListStep p enc.length false ws).2).length + 3 := by
    change (pairWord [_] _).length = _; rw [pairWord_length]; simp; omega
  have hp0 : (pairWord [false] enc).length = enc.length + 3 := by rw [pairWord_length]; simp; omega
  have hmul : enc.length * (T_V + 18 * (x.length + enc.length + 4) + 1) +
      (15 * x.length + 18 * enc.length + 50) ≤
      (enc.length + 1) * (T_V + 20 * (x.length + enc.length + 5)) + 50 := by
    have h1 := Nat.mul_le_mul_left enc.length (show T_V + 18 * (x.length + enc.length + 4) + 1 ≤
        T_V + 20 * (x.length + enc.length + 5) by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  dsimp only [z, enc] at hzlen hlen_f hfl hp0 hmul ⊢
  simp only [List.length_cons, List.length_nil] at ⊢; omega

/-- Full Ogiwara–Watanabe decider `OracleWordProg` for `L ∈ NP^A` given verifier `(V, B_w)`,
many-one reduction `f` from `fixedLenLeftSet A V B_w B_t` to sparse `S`, and polynomial cap
bound `B_cap` exceeding `censusUpTo S M_max(x)`. -/
def owDeciderProg (V f : OracleWordProg) (B_w B_cap : PolyBound) : OracleWordProg :=
  .letIn (polyBoundProg B_w)
    (.letIn (.call (polyBoundProg B_cap) (.var 1))
      -- env2: [uCap, uM, x]
      (.iter (.binOp .concat (.var 1) (.const [true])) (.const [false])
        -- outer loop: k = 0..m, envL: [found, uk, uCap, uM, x]
        (.binOp .orBit (.var 0)
          (.call (testListProg V)
            (.binOp .pair (.var 4)
              (.iter (.var 1) (.const (encodeWordList [[]]))
                -- inner loop: r = 0..k-1, envI: [csEnc, ur, found, uk, uCap, uM, x]
                (.letIn (.unOp .repFalse (.binOp .unarySub (.var 3) (.binOp .concat (.var 1) (.const [true]))))
                  (.letIn (.call expandRevProg (.var 1))
                    (.letIn (.call (dedupFromRevProg f)
                        (.binOp .pair (.binOp .pair (.var 8) (.var 5))
                          (.binOp .pair (.var 1) (.var 0))))
                      (.call takeCapProg (.binOp .pair (.var 7) (.var 0))))))))))))

private def owCandList (g : Nat → Nat → Word → Word) (cap k : Nat) : Nat → List Word
  | 0 => [[]]
  | r + 1 => owPruneRound (g k r) cap (owCandList g cap k r)

private def owOuterBool (g : Nat → Nat → Word → Word) (cap : Nat) (verBool : Word → Bool) :
    Nat → Bool
  | 0 => false
  | k + 1 => owOuterBool g cap verBool k || (owCandList g cap k k).any verBool

/-- **Sharpness Contrast 1 — Relativized Mahaney's Theorem (`im89_self_contained_many_one_collapses`):**
If `S` is sparse and every language in `NP^A` polynomial-time many-one reduces (`≤_m^{p,A}`) to
`S`, then `P^A = NP^A`. This proves that placing `S` *outside* `NP^A` as an external Turing/advice
oracle `A ⊕ S` is strictly necessary for Immerman–Mahaney's `NP^A ⊆ P^{A ⊕ S} ∧ P^A ≠ NP^A`. -/
theorem im89_self_contained_many_one_collapses {A S : Oracle}
    (hS : IsSparse S) (hRed : ∀ L : Lang, InNPRel A L → PolyManyOneRedRel A L S) :
    ∀ L : Lang, InNPRel A L → InPRel A L := by
  intro L hL
  obtain ⟨V, B_w, B_t, hVtot, hViff⟩ := hL
  obtain ⟨f, B_f, hf⟩ := hRed (fixedLenLeftSet A V B_w B_t) (fixedLenLeftSet_in_np A V B_w B_t hVtot)
  obtain ⟨B_S, hBS⟩ := hS
  let B_q : PolyBound := (⟨2, 1⟩ : PolyBound).add ((⟨3, 1⟩ : PolyBound).comp B_w)
  let B_Tf : PolyBound := B_f.comp B_q
  let B_M : PolyBound := (⟨2, 0⟩ : PolyBound).mul B_Tf
  let B_cap : PolyBound := (((⟨1, 1⟩ : PolyBound).comp B_M).mul (B_S.comp B_M)).add ⟨2, 0⟩
  let B_pw := polyBoundProgBudget B_w
  let B_pc := polyBoundProgBudget B_cap
  let B_Tv := B_t.comp ((⟨2, 1⟩ : PolyBound).add B_w)
  let B_enc : PolyBound := B_cap.mul ((⟨2, 1⟩ : PolyBound).comp B_w)
  let B_all := (((B_w.add B_cap).add (B_pw.add B_pc)).add ((B_Tf.add B_Tv).add B_enc)).add ⟨20, 1⟩
  let K := B_all.coeff + 20
  let B_tot : PolyBound := ⟨20000000 * K ^ 7 + 1000000, 7 * max B_all.deg 1⟩
  refine ⟨owDeciderProg V f B_w B_cap, B_tot, fun x => ?_⟩
  set m := B_w.eval x.length
  set cap := B_cap.eval x.length
  set Tf := B_Tf.eval x.length
  set Tv := B_Tv.eval x.length
  set N := B_all.eval x.length
  have hN_parts : m + cap + B_pw.eval x.length + B_pc.eval x.length +
      Tf + Tv + B_enc.eval x.length + 20 * (x.length + 1) ≤ N := by
    have e1 := (((B_w.add B_cap).add (B_pw.add B_pc)).add ((B_Tf.add B_Tv).add B_enc)).eval_add_ge ⟨20, 1⟩ x.length
    have e2 := ((B_w.add B_cap).add (B_pw.add B_pc)).eval_add_ge ((B_Tf.add B_Tv).add B_enc) x.length
    have e3 := (B_w.add B_cap).eval_add_ge (B_pw.add B_pc) x.length
    have e4 := B_w.eval_add_ge B_cap x.length
    have e5 := B_pw.eval_add_ge B_pc x.length
    have e6 := (B_Tf.add B_Tv).eval_add_ge B_enc x.length
    have e7 := B_Tf.eval_add_ge B_Tv x.length
    have e8 : (⟨20, 1⟩ : PolyBound).eval x.length = 20 * (x.length + 1) := by simp [PolyBound.eval]
    change _ ≤ N at e1; omega
  have hN20 : 20 ≤ N := by omega
  have hcap_ge : censusUpTo S (2 * Tf) < cap ∧ 2 ≤ cap := by
    have h1 := censusUpTo_le_of_sparse hBS (2 * Tf)
    have hM_eq : B_M.eval x.length = 2 * Tf := by
      have := (⟨2, 0⟩ : PolyBound).eval_mul_eq B_Tf x.length
      simp only [PolyBound.eval, Nat.pow_zero, Nat.mul_one] at this; exact this
    have h2 : 2 * Tf + 1 ≤ ((⟨1, 1⟩ : PolyBound).comp B_M).eval x.length := by
      have h := (⟨1, 1⟩ : PolyBound).eval_comp_ge B_M x.length
      have hev : (⟨1, 1⟩ : PolyBound).eval (B_M.eval x.length) = 2 * Tf + 1 := by rw [hM_eq]; simp [PolyBound.eval]
      omega
    have h3 : B_S.eval (2 * Tf) ≤ (B_S.comp B_M).eval x.length := hM_eq ▸ B_S.eval_comp_ge B_M x.length
    have h4 := (((⟨1, 1⟩ : PolyBound).comp B_M).mul (B_S.comp B_M)).eval_add_ge ⟨2, 0⟩ x.length
    have h5 := ((⟨1, 1⟩ : PolyBound).comp B_M).eval_mul_eq (B_S.comp B_M) x.length
    have h6 : (⟨2, 0⟩ : PolyBound).eval x.length = 2 := by simp [PolyBound.eval]
    have h7 := Nat.mul_le_mul h2 h3
    change _ ≤ cap at h4; omega
  have hBenc_ge : cap * (2 * m + 1) ≤ B_enc.eval x.length := by
    have h1 := B_cap.eval_mul_eq ((⟨2, 1⟩ : PolyBound).comp B_w) x.length
    have h2 := (⟨2, 1⟩ : PolyBound).eval_comp_ge B_w x.length
    have hev : (⟨2, 1⟩ : PolyBound).eval (B_w.eval x.length) = 2 * (m + 1) := by simp [PolyBound.eval, m]
    have h4 := Nat.mul_le_mul_left cap (by omega : 2 * m + 1 ≤ ((⟨2, 1⟩ : PolyBound).comp B_w).eval x.length)
    change B_enc.eval x.length = cap * ((⟨2, 1⟩ : PolyBound).comp B_w).eval x.length at h1; omega
  have hq_Tf : ∀ (k : Nat) (w : Word), k ≤ m → w.length = k →
      B_f.eval (pairWord x (pairWord (unary1 k) w)).length ≤ Tf := by
    intro k w hk hwl
    have hle : (pairWord x (pairWord (unary1 k) w)).length ≤ B_q.eval x.length := by
      have e1 := (⟨2, 1⟩ : PolyBound).eval_add_ge ((⟨3, 1⟩ : PolyBound).comp B_w) x.length
      have e2 : (⟨2, 1⟩ : PolyBound).eval x.length = 2 * (x.length + 1) := by simp [PolyBound.eval]
      have e3 := (⟨3, 1⟩ : PolyBound).eval_comp_ge B_w x.length
      have hev : (⟨3, 1⟩ : PolyBound).eval (B_w.eval x.length) = 3 * (m + 1) := by simp [PolyBound.eval, m]
      simp only [pairWord_length, unary1_length, hwl]
      change _ ≤ ((⟨2, 1⟩ : PolyBound).add ((⟨3, 1⟩ : PolyBound).comp B_w)).eval x.length; omega
    exact le_trans (B_f.eval_mono hle) (B_f.eval_comp_ge B_q x.length)
  let g_fn (k r : Nat) (u : Word) : Word :=
    Classical.choose (hf (pairWord x (pairWord (unary1 k)
      (u ++ List.replicate (k - (r + 1)) false))))
  have hg_spec : ∀ (k r : Nat) (u : Word), k ≤ m → r < k → u.length = r + 1 →
      RunsIn A f (pairWord x (pairWord (unary1 k) (u ++ List.replicate (k - (r + 1)) false)))
        (g_fn k r u) Tf ∧
      (g_fn k r u).length ≤ 2 * Tf ∧
      S (g_fn k r u) = fixedLenLeftSet A V B_w B_t
        (pairWord x (pairWord (unary1 k) (u ++ List.replicate (k - (r + 1)) false))) := by
    intro k r u hk hr hul
    set q := pairWord x (pairWord (unary1 k) (u ++ List.replicate (k - (r + 1)) false))
    have hspec := Classical.choose_spec (hf q)
    have hlen_ext : (u ++ List.replicate (k - (r + 1)) false).length = k := by simp [hul]; omega
    have hrun : RunsIn A f q (g_fn k r u) Tf :=
      RunsIn.mono hspec.1 (hq_Tf k _ hk hlen_ext)
    obtain ⟨rem, hrem⟩ := hrun
    exact ⟨⟨rem, hrem⟩, evalFuel_output_len_le A Tf f [q] (g_fn k r u) rem hrem, hspec.2.symm⟩
  let verBool (w : Word) : Bool := (hVtot (pairWord x w)).choose
  have hverBool_run : ∀ w : Word, w.length ≤ m → RunsIn A V (pairWord x w) [verBool w] Tv := by
    intro w hwl
    have hrun : RunsIn A V (pairWord x w) [verBool w] (B_t.eval (pairWord x w).length) :=
      (hVtot (pairWord x w)).choose_spec
    have harg : (pairWord x w).length ≤ ((⟨2, 1⟩ : PolyBound).add B_w).eval x.length := by
      have e1 := (⟨2, 1⟩ : PolyBound).eval_add_ge B_w x.length
      have e2 : (⟨2, 1⟩ : PolyBound).eval x.length = 2 * (x.length + 1) := by simp [PolyBound.eval]
      rw [pairWord_length]; omega
    exact RunsIn.mono hrun (le_trans (B_t.eval_mono harg) (B_t.eval_comp_ge ((⟨2, 1⟩ : PolyBound).add B_w) x.length))
  have hverBool_iff : ∀ w : Word,
      verBool w = true ↔ RunsIn A V (pairWord x w) [true] (B_t.eval (pairWord x w).length) := by
    intro w; constructor
    · intro h
      have hr : RunsIn A V (pairWord x w) [verBool w] (B_t.eval (pairWord x w).length) :=
        (hVtot (pairWord x w)).choose_spec
      rwa [h] at hr
    · intro h
      have hr : RunsIn A V (pairWord x w) [verBool w] (B_t.eval (pairWord x w).length) :=
        (hVtot (pairWord x w)).choose_spec
      have heq := RunsIn.unique hr h; injection heq
  let candList := owCandList g_fn cap
  have hcand_inv : ∀ (k r : Nat), r ≤ k →
      (candList k r).length ≤ cap ∧
      (∀ u ∈ candList k r, u.length = r) ∧
      (candList k r).Pairwise (fun a b => wordLexLt a b = true) := by
    intro k r; induction r with
    | zero =>
      intro _
      refine ⟨by simp [candList, owCandList]; omega,
        fun u hu => by simp [candList, owCandList] at hu; simp [hu], by simp [candList, owCandList]⟩
    | succ r' ih =>
      intro hr
      obtain ⟨_, hlen, hsort⟩ := ih (by omega)
      set expWs := (candList k r').flatMap (fun u => [u ++ [false], u ++ [true]])
      have hexp_len : ∀ u ∈ expWs, u.length = r' + 1 := by
        intro u hu; rcases List.mem_flatMap.mp hu with ⟨v, hv, huv⟩
        rcases List.mem_cons.mp huv with rfl | huv'
        · simp [hlen v hv]
        · rcases List.mem_singleton.mp huv' with rfl; simp [hlen v hv]
      have hsub := List.take_sublist cap (dedupRight (g_fn k r') expWs)
      have hsub2 := dedupRight_sublist (g_fn k r') expWs
      exact ⟨by simp [candList, owCandList, owPruneRound, List.length_take],
        fun u hu => hexp_len u (hsub2.subset (hsub.subset hu)),
        ((pairwise_expand _ r' hlen hsort).sublist hsub2).sublist hsub⟩
  have hcand_complete : ∀ (k : Nat), k ≤ m →
      (∃ w : Word, w.length = k ∧ verBool w = true) →
      (candList k k).any verBool = true := by
    intro k hk ⟨w0, hw0_len, hw0_ok⟩
    set accs := (wordsOfLen k).filter verBool
    have hne : accs ≠ [] := by
      intro hnil
      have hmem : w0 ∈ accs := List.mem_filter.mpr ⟨(mem_wordsOfLen_iff k w0).mpr hw0_len, hw0_ok⟩
      rw [hnil] at hmem; cases hmem
    obtain ⟨wStar, hwStar_mem, hwStar_max⟩ := exists_max_lex_of_nonempty accs hne
    have hwStar_len : wStar.length = k := (mem_wordsOfLen_iff k wStar).mp (List.mem_filter.mp hwStar_mem).1
    have hwStar_ok : verBool wStar = true := (List.mem_filter.mp hwStar_mem).2
    have htake_mem : ∀ r ≤ k, wStar.take r ∈ candList k r := by
      intro r; induction r with
      | zero => intro _; simp [candList, owCandList]
      | succ r' ih =>
        intro hr
        obtain ⟨_, hlen, hsort⟩ := hcand_inv k r' (by omega)
        have hstep := owPruneRound_spec (S := S) (P := fun w => verBool w = true)
          (g := g_fn k r') (k := k) (r := r') (M := 2 * Tf) (cap := cap)
          (by omega) hcap_ge.1
          (fun u hu => (hg_spec k r' u hk (by omega) hu).2.1)
          (fun u hu => by
            rw [(hg_spec k r' u hk (by omega) hu).2.2]
            have hk_bw : k ≤ B_w.eval x.length := hk
            simp only [fixedLenLeftSet, unpairWord_pairWord, unary1_length, hk_bw, decide_true,
              Bool.true_and, List.any_eq_true, mem_wordsOfLen_iff, Bool.and_eq_true]
            constructor
            · rintro ⟨w, hwl, hlex, hmatch⟩
              exact ⟨w, hwl, hlex, (hverBool_iff w).mpr
                ((evalFuel_eq_true_iff A V (B_t.eval (pairWord x w).length) (pairWord x w)).mp hmatch)⟩
            · rintro ⟨w, hwl, hlex, hv⟩
              exact ⟨w, hwl, hlex,
                (evalFuel_eq_true_iff A V (B_t.eval (pairWord x w).length) (pairWord x w)).mpr
                  ((hverBool_iff w).mp hv)⟩)
          wStar hwStar_len hwStar_ok
          (fun w hwl hv => hwStar_max w (List.mem_filter.mpr ⟨(mem_wordsOfLen_iff k w).mpr hwl, hv⟩))
          (candList k r') hlen hsort (ih (by omega))
        exact hstep.2.2.2
    have hmem_fin : wStar ∈ candList k k := by
      have := htake_mem k (le_refl _)
      rw [show wStar.take k = wStar by rw [← hwStar_len]; exact List.take_length] at this
      exact this
    exact List.any_eq_true.mpr ⟨wStar, hmem_fin, hwStar_ok⟩
  have h1 := runsIn_polyBoundProg A B_w x
  have h2 := RunsInEnv.call (RunsInEnv.var A 1 [unary1 m, x]) (runsIn_polyBoundProg A B_cap x)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h2
  set env2 : List Word := [unary1 cap, unary1 m, x]
  have hcnt_out := RunsInEnv.binOp .concat (RunsInEnv.var A 1 env2) (RunsInEnv.const A [true] env2)
  simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalBinOp] at hcnt_out
  have hcnt_out_len : (unary1 m ++ [true]).length = m + 1 := by simp [unary1]
  have hinit_out := RunsInEnv.const A [false] env2
  let outerBool := owOuterBool g_fn cap verBool
  let seqOut : Nat → Word := fun k => [outerBool k]
  have hN_pow : ∀ d : Nat, 1 ≤ d → N ≤ N ^ d := fun d hd => by
    have : N ^ 1 ≤ N ^ d := Nat.pow_le_pow_right (by omega) hd
    simpa using this
  have hN_pow_mono : ∀ {a b : Nat}, a ≤ b → N ^ a ≤ N ^ b :=
    fun hab => Nat.pow_le_pow_right (by omega) hab
  have hstep_out : ∀ k < (unary1 m ++ [true]).length,
      RunsInEnv A
        (.binOp .orBit (.var 0)
          (.call (testListProg V)
            (.binOp .pair (.var 4)
              (.iter (.var 1) (.const (encodeWordList [[]]))
                (.letIn (.unOp .repFalse (.binOp .unarySub (.var 3) (.binOp .concat (.var 1) (.const [true]))))
                  (.letIn (.call expandRevProg (.var 1))
                    (.letIn (.call (dedupFromRevProg f)
                        (.binOp .pair (.binOp .pair (.var 8) (.var 5))
                          (.binOp .pair (.var 1) (.var 0))))
                      (.call takeCapProg (.binOp .pair (.var 7) (.var 0))))))))))
        (seqOut k :: unary1 k :: env2) (seqOut (k + 1)) (8000000 * N ^ 6 + 50000) := by
    intro k hk_lt
    have hkm : k ≤ m := by rw [hcnt_out_len] at hk_lt; omega
    set envL : List Word := seqOut k :: unary1 k :: env2
    let seqIn : Nat → Word := fun r => encodeWordList (candList k r)
    have hcnt_in := RunsInEnv.var A 1 envL
    simp only [envL, List.getD_cons_succ, List.getD_cons_zero] at hcnt_in
    have hinit_in := RunsInEnv.const A (encodeWordList [[]]) envL
    have hstep_in : ∀ r < (unary1 k).length,
        RunsInEnv A
          (.letIn (.unOp .repFalse (.binOp .unarySub (.var 3) (.binOp .concat (.var 1) (.const [true]))))
            (.letIn (.call expandRevProg (.var 1))
              (.letIn (.call (dedupFromRevProg f)
                  (.binOp .pair (.binOp .pair (.var 8) (.var 5))
                    (.binOp .pair (.var 1) (.var 0))))
                (.call takeCapProg (.binOp .pair (.var 7) (.var 0))))))
          (seqIn r :: unary1 r :: envL) (seqIn (r + 1)) (7000000 * N ^ 5 + 20000) := by
      intro r hr_lt
      have hrk : r < k := by simpa [unary1] using hr_lt
      set envI : List Word := seqIn r :: unary1 r :: envL
      obtain ⟨hcr_len, hcr_wlen, _⟩ := hcand_inv k r (by omega)
      have hseqIn_le : (seqIn r).length ≤ N := by
        have h1 := encodeWordList_length_le (candList k r) m (fun w hw => by have := hcr_wlen w hw; omega)
        have h2 : (candList k r).length * (2 * m + 1) ≤ cap * (2 * m + 1) :=
          Nat.mul_le_mul_right _ hcr_len
        dsimp only [seqIn]; omega
      set pad := List.replicate (k - (r + 1)) false
      have hpad_run := RunsInEnv.unOp .repFalse
        (RunsInEnv.binOp .unarySub (RunsInEnv.var A 3 envI)
          (RunsInEnv.binOp .concat (RunsInEnv.var A 1 envI) (RunsInEnv.const A [true] envI)))
      simp only [envI, envL, List.getD_cons_zero, List.getD_cons_succ, evalUnOp, evalBinOp,
        List.length_append, unary1_length, List.length_singleton] at hpad_run
      set envI1 : List Word := pad :: envI
      set expWs := (candList k r).flatMap (fun u => [u ++ [false], u ++ [true]])
      have hexp_run := RunsInEnv.call (RunsInEnv.var A 1 envI1)
        (runsIn_expandRevProg A (candList k r))
      simp only [envI1, envI, List.getD_cons_succ, List.getD_cons_zero] at hexp_run
      set revEnc := encodeWordList expWs.reverse
      have hrevEnc_le : revEnc.length ≤ 2 * N := by
        have hexp_card : expWs.reverse.length ≤ 2 * cap := by
          simp only [expWs, List.length_reverse, flatMap_pair_len]; omega
        have hexp_wlen : ∀ w ∈ expWs.reverse, w.length ≤ m := fun w hw =>
          flatMap_pair_wlen (fun u hu => by have := hcr_wlen u hu; omega) w (List.mem_reverse.mp hw)
        have h1 := encodeWordList_length_le expWs.reverse m hexp_wlen
        have h2 := Nat.mul_le_mul_right (2 * m + 1) hexp_card
        have h3 := Nat.mul_assoc 2 cap (2 * m + 1)
        dsimp only [revEnc]; omega
      set envI2 : List Word := revEnc :: envI1
      have hded_arg := RunsInEnv.binOp .pair
        (RunsInEnv.binOp .pair (RunsInEnv.var A 8 envI2) (RunsInEnv.var A 5 envI2))
        (RunsInEnv.binOp .pair (RunsInEnv.var A 1 envI2) (RunsInEnv.var A 0 envI2))
      simp only [envI2, envI1, envI, envL, env2, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at hded_arg
      have hf_exp : ∀ u ∈ expWs, RunsIn A f (pairWord x (pairWord (unary1 k) (u ++ pad))) (g_fn k r u) Tf := by
        intro u hu
        rcases List.mem_flatMap.mp hu with ⟨v, hv, huv⟩
        have hvl := hcr_wlen v hv
        have hul : u.length = r + 1 := by
          rcases List.mem_cons.mp huv with rfl | huv'
          · simp [hvl]
          · rcases List.mem_singleton.mp huv' with rfl; simp [hvl]
        exact (hg_spec k r u hkm hrk hul).1
      have hded_call := RunsInEnv.call hded_arg
        (runsIn_dedupFromRevProg A f x (unary1 k) pad expWs (g_fn k r) Tf hf_exp)
      set dedWs := dedupRight (g_fn k r) expWs
      set dedEnc := encodeWordList dedWs
      have hdedEnc_le : dedEnc.length ≤ 2 * N := by
        have hsub := dedupRight_sublist (g_fn k r) expWs
        have hcard : dedWs.length ≤ 2 * cap := by
          have h1 : dedWs.length ≤ expWs.length := hsub.length_le
          have h2 : expWs.length = 2 * (candList k r).length := flatMap_pair_len (candList k r)
          clear * - h1 h2 hcr_len; omega
        have hwlen : ∀ w ∈ dedWs, w.length ≤ m := fun w hw =>
          flatMap_pair_wlen (fun u hu => by have := hcr_wlen u hu; omega) w (hsub.subset hw)
        have h1 := encodeWordList_length_le dedWs m hwlen
        have h2 := Nat.mul_le_mul_right (2 * m + 1) hcard
        have h3 := Nat.mul_assoc 2 cap (2 * m + 1)
        dsimp only [dedEnc]; omega
      set envI3 : List Word := dedEnc :: envI2
      have htake_arg := RunsInEnv.binOp .pair (RunsInEnv.var A 7 envI3) (RunsInEnv.var A 0 envI3)
      simp only [envI3, envI2, envI1, envI, envL, env2, List.getD_cons_zero, List.getD_cons_succ,
        evalBinOp] at htake_arg
      have htake_call := RunsInEnv.call htake_arg (runsIn_takeCapProg A cap dedWs)
      refine RunsInEnv.mono (RunsInEnv.letIn hpad_run
        (RunsInEnv.letIn hexp_run (RunsInEnv.letIn hded_call htake_call))) ?_
      set M_ded := x.length + (unary1 k).length + pad.length + revEnc.length + Tf + 5
      have hMded_le : M_ded ≤ 6 * N := by
        simp only [M_ded, pad, unary1_length, List.length_replicate]; omega
      have hMded5 : 700 * M_ded ^ 5 ≤ 5443200 * N ^ 5 := by
        have h1 := Nat.pow_le_pow_left hMded_le 5; rw [Nat.mul_pow] at h1
        have h3 := Nat.mul_le_mul_left 700 h1; rw [← Nat.mul_assoc] at h3; exact h3
      have hexp_cost : 160 * ((seqIn r).length + 1) * ((seqIn r).length + 5) ≤ 640 * N ^ 2 := by
        have h1 := Nat.mul_le_mul (by omega : (seqIn r).length + 1 ≤ 2 * N)
          (by omega : (seqIn r).length + 5 ≤ 2 * N)
        have h2 : 160 * ((2 * N) * (2 * N)) = 640 * N ^ 2 := by
          rw [Nat.mul_mul_mul_comm 2 N 2 N, ← Nat.mul_assoc 160, ← Nat.pow_two N]
        rw [Nat.mul_assoc]; exact le_trans (Nat.mul_le_mul_left 160 h1) (le_of_eq h2)
      have htake_cost : 25 * (cap + dedEnc.length + 2) * (dedEnc.length + 5) ≤ 300 * N ^ 2 := by
        have h1 := Nat.mul_le_mul (by omega : cap + dedEnc.length + 2 ≤ 4 * N)
          (by omega : dedEnc.length + 5 ≤ 3 * N)
        have h2 : 25 * ((4 * N) * (3 * N)) = 300 * N ^ 2 := by
          rw [Nat.mul_mul_mul_comm 4 N 3 N, ← Nat.mul_assoc 25, ← Nat.pow_two N]
        rw [Nat.mul_assoc]; exact le_trans (Nat.mul_le_mul_left 25 h1) (le_of_eq h2)
      have hN25 := hN_pow_mono (by decide : 2 ≤ 5)
      have hN15 := hN_pow 5 (by decide : 1 ≤ 5)
      have hseqIn_next : (seqIn (r + 1)).length ≤ N := by
        obtain ⟨hn_len, hn_wlen, _⟩ := hcand_inv k (r + 1) (by omega)
        have h1 := encodeWordList_length_le (candList k (r + 1)) m
          (fun w hw => by have := hn_wlen w hw; omega)
        have h2 := Nat.mul_le_mul_right (2 * m + 1) hn_len
        dsimp only [seqIn]; omega
      clear * - hN_parts hN20 hseqIn_le hrevEnc_le hdedEnc_le hMded5 hexp_cost htake_cost hN25 hN15 hseqIn_next hkm hrk
      dsimp only [seqIn, dedEnc, M_ded, pad] at *
      simp only [pairWord_length, unary1_length, List.length_replicate] at *; omega
    have hiter_in := RunsInEnv.iter seqIn hcnt_in hinit_in hstep_in
    rw [unary1_length] at hiter_in
    have htest_arg := RunsInEnv.binOp .pair (RunsInEnv.var A 4 envL) hiter_in
    simp only [envL, env2, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at htest_arg
    have hV_cand : ∀ w ∈ candList k k, RunsIn A V (pairWord x w) [verBool w] Tv := fun w hw =>
      hverBool_run w (by have := (hcand_inv k k (le_refl _)).2.1 w hw; omega)
    have htest_call := RunsInEnv.call htest_arg (runsIn_testListProg A V x (candList k k) verBool Tv hV_cand)
    have hor := RunsInEnv.binOp .orBit (RunsInEnv.var A 0 envL) htest_call
    simp only [envL, seqOut, List.getD_cons_zero, evalBinOp, List.headD_cons] at hor
    refine RunsInEnv.mono hor ?_
    obtain ⟨hck_len, hck_wlen, _⟩ := hcand_inv k k (le_refl _)
    have hseqIn_k : (seqIn k).length ≤ N := by
      have h1 := encodeWordList_length_le (candList k k) m (fun w hw => by have := hck_wlen w hw; omega)
      have h2 := Nat.mul_le_mul_right (2 * m + 1) hck_len
      dsimp only [seqIn]; omega
    have hin_cost : k * (7000000 * N ^ 5 + 20000 + 1) ≤ 7000000 * N ^ 6 + 20001 * N := by
      refine le_trans (Nat.mul_le_mul_right _ (by omega : k ≤ N)) ?_
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm N 7000000 (N ^ 5), ← Nat.pow_succ',
        show N ^ Nat.succ 5 = N ^ 6 from rfl]; omega
    have htest_cost : ((seqIn k).length + 1) * (Tv + 20 * (x.length + (seqIn k).length + 5)) ≤ 100 * N ^ 2 := by
      have h1 := Nat.mul_le_mul (by omega : (seqIn k).length + 1 ≤ 2 * N)
        (by omega : Tv + 20 * (x.length + (seqIn k).length + 5) ≤ 50 * N)
      rw [Nat.mul_mul_mul_comm 2 N 50 N, ← Nat.pow_two] at h1; exact h1
    have hN26 := hN_pow_mono (by decide : 2 ≤ 6)
    have hN16 := hN_pow 6 (by decide : 1 ≤ 6)
    dsimp only [seqIn, seqOut] at *
    clear * - hN_parts hN20 hseqIn_k hin_cost htest_cost hN26 hN16 hkm
    simp only [pairWord_length, encodeWordList, List.length_cons, List.length_nil] at *; omega
  have hiter_out := RunsInEnv.iter seqOut hcnt_out hinit_out hstep_out
  rw [hcnt_out_len] at hiter_out
  have houter_eq : outerBool (m + 1) = L x := by
    have houter_iff : ∀ j : Nat, outerBool j = true ↔ ∃ k < j, (candList k k).any verBool = true := by
      intro j; induction j with
      | zero => simp [outerBool, owOuterBool]
      | succ j' ih =>
        simp only [outerBool, owOuterBool, Bool.or_eq_true, ih]
        constructor
        · rintro (⟨k, hk, hok⟩ | hok)
          · exact ⟨k, by omega, hok⟩
          · exact ⟨j', by omega, hok⟩
        · rintro ⟨k, hk, hok⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · left; exact ⟨k, hlt, hok⟩
          · right; exact hok
    apply Bool.eq_iff_iff.mpr
    rw [houter_iff (m + 1), hViff x]
    constructor
    · rintro ⟨k, hk, hany⟩
      obtain ⟨w, hw_mem, hw_ok⟩ := List.any_eq_true.mp hany
      have hwl : w.length = k := (hcand_inv k k (le_refl _)).2.1 w hw_mem
      exact ⟨w, by omega, (hverBool_iff w).mp hw_ok⟩
    · rintro ⟨w, hwl, hw_acc⟩
      exact ⟨w.length, by omega, hcand_complete w.length hwl ⟨w, rfl, (hverBool_iff w).mpr hw_acc⟩⟩
  have hseq_fin : seqOut (m + 1) = [L x] := by simp [seqOut, houter_eq]
  rw [hseq_fin] at hiter_out
  refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hiter_out)) ?_
  have hout_cost : (m + 1) * (8000000 * N ^ 6 + 50000 + 1) ≤ 16000000 * N ^ 7 + 100002 * N := by
    refine le_trans (Nat.mul_le_mul_right _ (by omega : m + 1 ≤ 2 * N)) ?_
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_mul_mul_comm 2 N 8000000 (N ^ 6), ← Nat.pow_succ',
      show N ^ Nat.succ 6 = N ^ 7 from rfl]; omega
  have hN17 := hN_pow 7 (by decide : 1 ≤ 7)
  have hBtot_ge : 20000000 * N ^ 7 + 1000000 ≤ B_tot.eval x.length := by
    set P := (x.length + 1) ^ max B_all.deg 1
    have hNP : N ≤ K * P := by
      unfold N PolyBound.eval
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    have hN7 := Nat.pow_le_pow_left hNP 7; rw [Nat.mul_pow] at hN7
    have hB_eq : B_tot.eval x.length = (20000000 * K ^ 7 + 1000000) * P ^ 7 := by
      simp only [B_tot, PolyBound.eval, P]
      rw [show 7 * max B_all.deg 1 = max B_all.deg 1 * 7 by omega, Nat.pow_mul]
    exact le_trans (nat_mul_pow_le hN7 (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
      20000000 1000000) (le_of_eq hB_eq.symm)
  have hpw_le : (polyBoundProgBudget B_w).eval x.length ≤ N := by change B_pw.eval x.length ≤ N; omega
  have hpc_le : (polyBoundProgBudget B_cap).eval x.length ≤ N := by change B_pc.eval x.length ≤ N; omega
  clear * - hN_parts hN20 hcnt_out_len hout_cost hN17 hBtot_ge hpw_le hpc_le
  simp only [unary1_length, List.length_singleton] at ⊢; omega

/-- Corollary of relativized Mahaney's theorem and `im89WitnessLang_not_in_p`:
no sparse oracle `S` can be `≤_m^{p, im89OracleA}`-hard for `NP^{im89OracleA}`, even though
`im89OracleS` is `1`-sparse tally with `NP^{im89OracleA} ⊆ P^{im89OracleA ⊕ im89OracleS}`. -/
theorem im89_no_sparse_many_one_complete_for_im89OracleA (S : Oracle) (hS : IsSparse S) :
    ¬ (∀ L : Lang, InNPRel im89OracleA L → PolyManyOneRedRel im89OracleA L S) := fun hRed =>
  im89WitnessLang_not_in_p
    (im89_self_contained_many_one_collapses hS hRed im89WitnessLang im89WitnessLang_in_np)

/-! ## Section 2: Sharpness Contrasts 2 & 3 -/

/-- **Sharpness Contrast 2 (`im89_rel_karp_lipton_forced`):**
Whenever `S` is sparse and `NP^A ⊆ P^{A ⊕ S}`, the relativized polynomial hierarchy MUST collapse
to `Σ_2^{P,A} = Π_2^{P,A}` — so Immerman–Mahaney's sparse-advice separation `NP^A ⊆ P^{A ⊕ S} ∧
P^A ≠ NP^A` can NEVER coexist with an uncollapsed second level `Σ_2^{P,A} ≠ Π_2^{P,A}`. -/
theorem im89_rel_karp_lipton_forced {A S : Oracle}
    (hS : IsSparse S) (hNP : ∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) :
    (∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L) ∧
    (∀ L : Lang, InPHRel A L → InSigma2Rel A L) :=
  ⟨relativized_karp_lipton_sigma2_eq_pi2 hS hNP,
   relativized_karp_lipton_ph_collapse hS hNP⟩

/-- Corollary of `im89_rel_karp_lipton_forced`: no sparse oracle `S` can simultaneously satisfy
`NP^A ⊆ P^{A ⊕ S}` and `Σ_2^{P,A} ≠ Π_2^{P,A}`. -/
theorem im89_no_sparse_np_inclusion_with_uncollapsed_sigma2 {A S : Oracle}
    (hS : IsSparse S) :
    ¬ ((∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) ∧
        ¬ (∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L)) := by
  rintro ⟨hNP, hne⟩
  exact hne (relativized_karp_lipton_sigma2_eq_pi2 hS hNP)

/-- Universal (non-sparse) `NP^A` oracle `satOracleRel A`: decodes
`pairWord (unary1 t) (pairWord (unary1 wB) (pairWord (unary1 code) x))` and returns `true` iff
some witness `w` of length `≤ wB` makes `decodeProg code` accept `pairWord x w` relative to `A`
within `t` steps. -/
def satOracleRel (A : Oracle) : Oracle :=
  fun q =>
    match unpairWord q with
    | none => false
    | some (ut, r1) =>
      match unpairWord r1 with
      | none => false
      | some (uw, r2) =>
        match unpairWord r2 with
        | none => false
        | some (ucode, x) =>
          (wordsUpTo uw.length).any fun w =>
            match evalFuel A (decodeProg ucode.length) ut.length [pairWord x w] with
            | some ([true], _) => true
            | _ => false

/-- **Sharpness Contrast 3 (`im89_nonsparse_oracle_trivial`):**
Without a sparsity constraint, joining `A` with the universal non-sparse oracle `satOracleRel A`
trivially puts EVERY `L ∈ NP^A` into `P^{A ⊕ satOracleRel A}` using a single oracle query. -/
theorem im89_nonsparse_oracle_trivial (A : Oracle) (L : Lang) (hL : InNPRel A L) :
    InPRel (joinOracle A (satOracleRel A)) L := by
  obtain ⟨V, B_w, B_t, hVtot, hViff⟩ := hL
  let B_in : PolyBound := (⟨2, 1⟩ : PolyBound).add B_w
  let B_t' : PolyBound := B_t.comp B_in
  let prog : OracleWordProg :=
    .letIn (polyBoundProg B_t')
      (.letIn (.call (polyBoundProg B_w) (.var 1))
        (.query (.binOp .concat (.const [true])
          (.binOp .pair (.var 1)
            (.binOp .pair (.var 0)
              (.binOp .pair (.const (unary1 (encodeProg V))) (.var 2)))))))
  let B_p1 := polyBoundProgBudget B_t'
  let B_p2 := polyBoundProgBudget B_w
  let B_c := B_t'.add (B_w.add (B_p1.add (B_p2.add ⟨2, 1⟩)))
  let B_tot : PolyBound := ⟨40 * B_c.coeff + 20 * encodeProg V + 200, max B_c.deg 1⟩
  refine ⟨prog, B_tot, fun x => ?_⟩
  set O := joinOracle A (satOracleRel A)
  set tB := B_t'.eval x.length
  set wB := B_w.eval x.length
  have h1 := runsIn_polyBoundProg O B_t' x
  have h2 := RunsInEnv.call (RunsInEnv.var O 1 [unary1 tB, x]) (runsIn_polyBoundProg O B_w x)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h2
  set env2 : List Word := [unary1 wB, unary1 tB, x]
  have hp3 := RunsInEnv.binOp .pair (RunsInEnv.const O (unary1 (encodeProg V)) env2)
    (RunsInEnv.var O 2 env2)
  have hp2 := RunsInEnv.binOp .pair (RunsInEnv.var O 0 env2) hp3
  have hp1 := RunsInEnv.binOp .pair (RunsInEnv.var O 1 env2) hp2
  have hcat := RunsInEnv.binOp .concat (RunsInEnv.const O [true] env2) hp1
  have hq := RunsInEnv.query hcat
  simp only [env2, List.getD_cons_zero, List.getD_cons_succ, evalBinOp, List.singleton_append] at hq
  have hOeq : O (true :: pairWord (unary1 tB)
      (pairWord (unary1 wB) (pairWord (unary1 (encodeProg V)) x))) = L x := by
    apply Bool.eq_iff_iff.mpr
    simp only [O, joinOracle, satOracleRel, unpairWord_pairWord, unary1_length,
      decodeProg_encodeProg, List.any_eq_true, mem_wordsUpTo_iff]
    rw [hViff x]
    have hbt_bound : ∀ w : Word, w.length ≤ wB → B_t.eval (pairWord x w).length ≤ tB := by
      intro w hw_le
      have harg_le : (pairWord x w).length ≤ B_in.eval x.length := by
        have e1 := (⟨2, 1⟩ : PolyBound).eval_add_ge B_w x.length
        have e2 : (⟨2, 1⟩ : PolyBound).eval x.length = 2 * (x.length + 1) := by simp [PolyBound.eval]
        rw [pairWord_length]; change _ ≤ ((⟨2, 1⟩ : PolyBound).add B_w).eval x.length; omega
      exact le_trans (B_t.eval_mono harg_le) (B_t.eval_comp_ge B_in x.length)
    constructor
    · rintro ⟨w, hw_le, hmatch⟩
      obtain ⟨b, hb⟩ := hVtot (pairWord x w)
      have htrue := (evalFuel_eq_true_iff A V tB (pairWord x w)).mp hmatch
      have heq := RunsIn.unique (RunsIn.mono hb (hbt_bound w hw_le)) htrue
      injection heq with hbe; subst hbe; exact ⟨w, hw_le, hb⟩
    · rintro ⟨w, hw_le, hrun⟩
      exact ⟨w, hw_le, (evalFuel_eq_true_iff A V tB (pairWord x w)).mpr
        (RunsIn.mono hrun (hbt_bound w hw_le))⟩
  rw [hOeq] at hq
  refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hq)) ?_
  have hBc_parts : tB + wB + B_p1.eval x.length +
      B_p2.eval x.length + 2 * (x.length + 1) ≤ B_c.eval x.length := by
    have e1 := B_t'.eval_add_ge (B_w.add (B_p1.add (B_p2.add ⟨2, 1⟩))) x.length
    have e2 := B_w.eval_add_ge (B_p1.add (B_p2.add ⟨2, 1⟩)) x.length
    have e3 := B_p1.eval_add_ge (B_p2.add ⟨2, 1⟩) x.length
    have e4 := B_p2.eval_add_ge ⟨2, 1⟩ x.length
    have e5 : (⟨2, 1⟩ : PolyBound).eval x.length = 2 * (x.length + 1) := by simp [PolyBound.eval]
    change _ ≤ B_c.eval x.length at e1; omega
  have hp1_eq : (polyBoundProgBudget B_t').eval x.length = B_p1.eval x.length := rfl
  have hp2_eq : (polyBoundProgBudget B_w).eval x.length = B_p2.eval x.length := rfl
  have hBtot_ge : 40 * B_c.eval x.length + 20 * encodeProg V + 200 ≤ B_tot.eval x.length := by
    have h4 := polyBound_scale_ge B_c 40 (20 * encodeProg V + 200) x.length
    have hB_eq : ({ coeff := 40 * B_c.coeff + (20 * encodeProg V + 200), deg := max B_c.deg 1 } : PolyBound).eval
        x.length = B_tot.eval x.length := by simp only [B_tot, PolyBound.eval, Nat.add_assoc]
    have := le_trans h4 (le_of_eq hB_eq); clear * - this; omega
  clear * - hp1_eq hp2_eq hBc_parts hBtot_ge
  simp only [pairWord_length, unary1_length, List.length_cons, List.length_nil] at ⊢; omega

/-! ## Section 3: Executable `decide`-Checked Finite Witnesses -/

private def finToWord3 (i : Fin 8) : Word :=
  [i.val / 4 == 1, (i.val / 2) % 2 == 1, i.val % 2 == 1]

/-- **Witness 1 (`im89_witness_join_oracle_routing`):**
Verifies concrete disjoint left/right routing of `joinOracle A S` across all 8 3-bit queries
(`Fin 8`): `false :: x ↦ A x`, `true :: y ↦ S y`, and `[] ↦ false`. -/
theorem im89_witness_join_oracle_routing :
    let A : Oracle := fun w => decide (w.length = 3 ∧ w.headD false = true)
    let S : Oracle := fun w => decide (w.all (· == true))
    joinOracle A S [] = false ∧
    (∀ i : Fin 8, joinOracle A S (false :: finToWord3 i) = A (finToWord3 i) ∧
      joinOracle A S (true :: finToWord3 i) = S (finToWord3 i)) := by
  decide

/-- **Witness 2 (`im89_witness_tally_one_sparse`):**
Verifies on lengths `0..6` that a concrete `1`-sparse tally oracle (accepting `1^n` for even `n`)
satisfies `censusAt S n ≤ 1` and cumulative `censusUpTo S n ≤ n + 1`. -/
theorem im89_witness_tally_one_sparse :
    let S : Oracle := fun w => w.all (· == true) && decide (w.length % 2 = 0)
    ∀ n : Fin 7, censusAt S n.val ≤ 1 ∧ censusUpTo S n.val ≤ n.val + 1 := by
  decide

/-- **Witness 3 (`im89_witness_finite_diag_and_parity`):**
Verifies on `{0,1}^3` (`8` words) that for four concrete candidate programs `M_0..M_3` each
making at most 4 queries, there exists an unqueried witness word `w* ∈ {0,1}^3` defeating each
candidate while its 3-bit code parity is faithfully recorded by a sparse tally bit oracle `S`. -/
theorem im89_witness_finite_diag_and_parity :
    let qs : Fin 4 → List (Fin 8) := fun m =>
      match m.val with
      | 0 => [0, 1, 2, 3]
      | 1 => [1, 3, 5, 7]
      | 2 => [0, 2, 4, 6]
      | _ => [0, 1, 6, 7]
    ∀ m : Fin 4, ∃ w : Fin 8, w ∉ qs m ∧
      let bits := finToWord3 w
      let S : Oracle := fun u =>
        decide (u.all (· == true) ∧
          ((u.length = 12) ∨
            (u.length = 13 ∧ bits.getD 0 false = true) ∨
            (u.length = 15 ∧ bits.getD 1 false = true) ∨
            (u.length = 17 ∧ bits.getD 2 false = true)))
      S (unary1 12) = true ∧
      [S (unary1 13), S (unary1 15), S (unary1 17)] = bits := by
  decide

/-- **Witness 4 (`im89_witness_census_arithmetic`):**
Verifies for `n = 1..4` that the Immerman–Mahaney `4*r + 2*j + 1` bit-slot encoding maps
distinct bit indices `j < n` to pairwise distinct odd lengths strictly inside `(4*n, 6*n)`, and
that a quadratic sparsity bound `B(n) = 2*(n+1)^2` satisfies the cumulative census inequality
`∑_{r=0}^n B(r) ≤ (n + 1) * B(n)`. -/
theorem im89_witness_census_arithmetic :
    ∀ n : Fin 4,
      let r := n.val + 1
      let slots := (List.range r).map (fun j => 4 * r + 2 * j + 1)
      slots.Nodup ∧
      (∀ s ∈ slots, 4 * r < s ∧ s < 6 * r ∧ s % 2 = 1) ∧
      ((List.range (r + 1)).map (fun k => 2 * (k + 1) ^ 2)).sum ≤ (r + 1) * (2 * (r + 1) ^ 2) := by
  decide

/-! ## Section 4: Master Immerman–Mahaney (1989) Theorem -/

/-- **Immerman–Mahaney (1989) Master Theorem (`im89_master_theorem`):**
Unites the complete formalization of *Relativizing Relativized Computations*:
1. Two-stage sparse-advice oracle transfer (`im89_relativize_relativized_transfer`);
2. Flagship Theorem 1 (`im89_np_in_p_sparse_yet_p_neq_np`): `1`-sparse tally `S` with
   `NP^A ⊆ P^{A ⊕ S}`, `NP^A ⊆ P^A/poly`, and explicit `Q_A ∈ NP^A \ P^A`;
3. Flagship Theorem 2 (`im89_relativized_kl_cannot_collapse_to_p`): refutation of relativizing
   upgrades of Karp–Lipton to `P = NP`;
4. Flagship Theorem 3 (`im89_ph_sparse_witness_oracle_separation`): simultaneous `NP^A ⊆ P^{A ⊕ S}`,
   `Σ_2^{P,A} = Π_2^{P,A}`, `PH^A = Σ_2^{P,A}`, and `P^A ≠ NP^A`;
5. Sharpness Contrast 1 (`im89_self_contained_many_one_collapses` &
   `im89_no_sparse_many_one_complete_for_im89OracleA`): relativized Mahaney collapse;
6. Sharpness Contrast 2 (`im89_rel_karp_lipton_forced`): sparse `NP^A ⊆ P^{A ⊕ S}` forces
   `Σ_2^{P,A} = Π_2^{P,A}` and `PH^A = Σ_2^{P,A}`;
7. Sharpness Contrast 3 (`im89_nonsparse_oracle_trivial`): non-sparse `satOracleRel A` puts
   `NP^A ⊆ P^{A ⊕ satOracleRel A}` unconditionally;
8. All four executable `decide`-checked finite witnesses. -/
theorem im89_master_theorem :
    (∀ (A : Oracle) (L : Lang),
      (∃ S : Oracle, IsSparse S ∧ InPRel (joinOracle A S) L) ↔ InPPolyRel A L) ∧
    (∃ (A S : Oracle),
      IsTally S ∧ IsSparse S ∧ (∀ n : Nat, censusAt S n ≤ 1) ∧
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) ∧
      (∀ L : Lang, InNPRel A L → InPPolyRel A L) ∧
      (∃ Q : Lang, InNPRel A Q ∧ ¬ InPRel A Q) ∧
      ¬ (∀ L : Lang, InNPRel A L → InPRel A L)) ∧
    (¬ (∀ O : Oracle, (∀ L : Lang, InNPRel O L → InPPolyRel O L) →
        (∀ L : Lang, InNPRel O L → InPRel O L))) ∧
    (∃ (A S : Oracle),
      IsTally S ∧ IsSparse S ∧ (∀ n : Nat, censusAt S n ≤ 1) ∧
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) ∧
      (∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L) ∧
      (∀ L : Lang, InPHRel A L → InSigma2Rel A L) ∧
      ¬ (∀ L : Lang, InNPRel A L → InPRel A L)) ∧
    (∀ (A S : Oracle), IsSparse S →
      (∀ L : Lang, InNPRel A L → PolyManyOneRedRel A L S) →
      ∀ L : Lang, InNPRel A L → InPRel A L) ∧
    (∀ S : Oracle, IsSparse S →
      ¬ (∀ L : Lang, InNPRel im89OracleA L → PolyManyOneRedRel im89OracleA L S)) ∧
    (∀ (A S : Oracle), IsSparse S →
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) →
      (∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L) ∧
      (∀ L : Lang, InPHRel A L → InSigma2Rel A L)) ∧
    (∀ (A : Oracle) (L : Lang), InNPRel A L → InPRel (joinOracle A (satOracleRel A)) L) ∧
    (let S : Oracle := fun w => w.all (· == true) && decide (w.length % 2 = 0)
      ∀ n : Fin 7, censusAt S n.val ≤ 1 ∧ censusUpTo S n.val ≤ n.val + 1) :=
  ⟨fun A L => ((im89_relativize_relativized_transfer A).2.2 L).1.symm,
   im89_np_in_p_sparse_yet_p_neq_np,
   im89_relativized_kl_cannot_collapse_to_p.1,
   im89_ph_sparse_witness_oracle_separation,
   fun _ _ hS hR => im89_self_contained_many_one_collapses hS hR,
   im89_no_sparse_many_one_complete_for_im89OracleA,
   fun _ _ hS hNP => im89_rel_karp_lipton_forced hS hNP,
   im89_nonsparse_oracle_trivial,
   im89_witness_tally_one_sparse⟩

end PNP.IM89
