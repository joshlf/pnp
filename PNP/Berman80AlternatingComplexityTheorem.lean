/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Berman80SmallWitnessElimCore
import PNP.CKSAlternatingTMCore
import PNP.CKSAlternatingTimeVsSpaceCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Berman's (1980) Alternating Complexity Upper Bound and Full Decidability of Presburger Arithmetic

This module completes the core formalization of Leonard Berman, *The complexity of logical
theories* (Theoretical Computer Science 11(1):71–77, 1980,
`doi:10.1016/0304-3975(80)90037-7`), building on the prenex NNF compiler of
`PNP.Berman80LinearFormulaCore` and the Cooper / Ferrante–Rackoff small-witness quantifier
elimination of `PNP.Berman80SmallWitnessElimCore`.

## Main Theorems

1. **Full Computable Decidability of `Th(ℤ, +)` and `Th(ℕ, +)` (`berman80_presburger_decidable_full`):**
   Explicit computable decision procedures `decidePresburger : PresForm → Bool` and
   `decideNatPresburger : NatPresForm → Bool` proved sound and complete for every quantified
   first-order Presburger sentence (`decidePresburger_iff_evalPres`,
   `decideNatPresburger_iff_evalNatPres`).
2. **Signed-Integer Alternating Evaluator (`presburgerATM`):**
   A binary-branching configuration-graph alternating machine (`PNP.CKSAlternatingTMCore.ATM`)
   that guesses each quantified integer sign-and-magnitude bit by bit within its small-witness
   bit-width schedule and evaluates the quantifier-free matrix at leaves. Proved exact
   (`presburgerATM_eval_iff`), halting (`presburgerATM_halts`), dualizable (`presburgerATM_dual`),
   and mode-alternation bounded (`presburgerATM_traceAlts_le`).
3. **Berman's `STA(*, 2^{2^{O(n)}}, n)` Upper Bound (`berman80_presburger_in_sta_2exp_lin`):**
   Both `Th(ℤ, +)` and `Th(ℕ, +)` are decided by `presburgerATM` in doubly-exponential
   alternating depth `2^{2^{O(n)}}` with at most `n` mode alternations along every path.
4. **Immediate Complexity Corollaries:**
   * **`berman80_presburger_in_2expspace` (`DSPACE(2^{2^{O(n)}})`):** via CKS path-replay
     evaluation (`PNP.CKSAlternatingTimeVsSpaceCore.dfsEval`) with stack height `≤ 2^{2^{O(n)}}`
     and binary branch indices.
   * **`berman80_presburger_in_3exptime` (`DTIME(2^{2^{2^{O(n)}}})`):** via total game-tree
     evaluation node count (`evalSteps_le_two_pow`), matching Oppen (1978).
   * **`berman80_fixed_quantifiers_poly_depth`:** for any fixed quantifier count `k`, alternating
     depth collapses to a polynomial `O_k(n^{2^k + 2})` with at most `k` alternations.
5. **Kernel-Checked Concrete Witnesses:**
   Executable `decide` proofs for the Frobenius coin problem (`∀ z ≥ 8, ∃ a b, 3a + 5b = z`),
   sharpness at `z = 7`, integer parity (`∀ x, ∃ y, x = 2y ∨ x = 2y + 1`), unsolvability of
   `2x = 3`, and quantifier-order sensitivity (`∀ x ∃ y, x < y` vs. `∃ y ∀ x, x < y`).
-/

namespace PNP.Berman80AlternatingComplexityTheorem

open PNP.Berman80LinearFormulaCore
open PNP.Berman80SmallWitnessElimCore
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore

/-! ## Section 1: Computable Decision Procedures for `Th(ℤ, +)` and `Th(ℕ, +)` -/

/-- Compile a `PresForm` into a compact prenex NNF formula over variables `< 1 + φ.qCount` that
is equivalent to `φ` at the zero assignment `fun _ => 0` (regardless of raw variable indices in
`φ`). -/
def toPrenexClosed (φ : PresForm) : PrenexForm :=
  (toPrenexAux (fun _ => 0) 1 true φ).1

/-- Exact equivalence of `toPrenexClosed φ` with `φ` at `fun _ => 0`. -/
theorem eval_toPrenexClosed_iff (φ : PresForm) :
    (toPrenexClosed φ).eval (fun _ => 0) ↔ φ.eval (fun _ => 0) := by
  have h := (toPrenexAux_spec φ (fun _ => 0) 1 true (fun _ _ => Nat.zero_lt_one)).2.2.2.2.2.2
    (fun _ => 0)
  simpa [toPrenexClosed] using h

/-- Structural and parameter bounds for `toPrenexClosed φ`, with variable bound `1 + φ.qCount`
independent of the raw variable indices in `φ`. -/
theorem toPrenexClosed_spec (φ : PresForm) :
    (toPrenexClosed φ).quants.length = φ.qCount ∧
    (∀ q ∈ (toPrenexClosed φ).quants, q.var < 1 + φ.qCount) ∧
    QFBoundSpec (toPrenexClosed φ).matrix (2 * φ.bitSize) (2 ^ φ.bitSize) (1 + φ.qCount) := by
  have hspec := toPrenexAux_spec φ (fun _ => 0) 1 true (fun _ _ => Nat.zero_lt_one)
  have hparam := toPrenexAux_param_bounds φ (fun _ => 0) 1 true
  have hcnt := atomCount_toPrenexAux_le φ (fun _ => 0) 1 true
  obtain ⟨hf, hq, hqb, hv, hpm, hcan, _⟩ := hspec
  obtain ⟨hdiv, hatoms⟩ := hparam
  have hbs : 1 ≤ φ.bitSize := φ.bitSize_pos
  have hB2 : 2 ≤ 2 ^ φ.bitSize := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ φ.bitSize := Nat.pow_le_pow_right (by omega) hbs
  refine ⟨hq, fun q hqm => by have := (hqb q hqm).2; omega, ?_⟩
  refine ⟨hpm, hcan, ?_, by omega, hB2,
    ⟨(toPrenexClosed φ).matrix.atoms.map (fun a => a.term.coeffs),
      by rw [List.length_map, QFForm.length_atoms]; exact hcnt,
      fun a ha => List.mem_map.mpr ⟨a, ha, rfl⟩⟩,
    fun a ha => ⟨(hatoms a ha).1, (hatoms a ha).2.1⟩,
    ⟨(toPrenexClosed φ).matrix.divProd, QFForm.divProd_pos _, hdiv, QFForm.dvd_divProd hpm⟩⟩
  rw [← hf]
  exact hv

/-- Computable decision procedure for all first-order Presburger sentences over `ℤ`. -/
def decidePresburger (φ : PresForm) : Bool :=
  (elimPrenex (toPrenexClosed φ)).evalBool (fun _ => 0)

/-- Exact soundness and completeness of `decidePresburger` for `Th(ℤ, +)`. -/
theorem decidePresburger_iff_evalPres (φ : PresForm) :
    decidePresburger φ = true ↔ φ.eval (fun _ => 0) := by
  have hpm := (toPrenexClosed_spec φ).2.2.posMod
  rw [decidePresburger, QFForm.evalBool_eq_true_iff, eval_elimPrenex_iff hpm,
    eval_toPrenexClosed_iff]

/-- Computable decision procedure for all first-order Presburger sentences over `ℕ`. -/
def decideNatPresburger (φ : NatPresForm) : Bool :=
  decidePresburger φ.natToIntPres

/-- Exact soundness and completeness of `decideNatPresburger` for `Th(ℕ, +)`. -/
theorem decideNatPresburger_iff_evalNatPres (φ : NatPresForm) :
    decideNatPresburger φ = true ↔ φ.eval (fun _ => 0) := by
  have h := decidePresburger_iff_evalPres φ.natToIntPres
  have hnat := NatPresForm.evalPres_natToIntPres_iff φ (fun _ => 0)
  simpa [decideNatPresburger] using h.trans hnat

/-- Constructive `Decidable` instance for `PresForm.eval φ (fun _ => 0)`. -/
def decidableEvalPres (φ : PresForm) : Decidable (φ.eval (fun _ => 0)) :=
  decidable_of_iff (decidePresburger φ = true) (decidePresburger_iff_evalPres φ)

/-- Constructive `Decidable` instance for `NatPresForm.eval φ (fun _ => 0)`. -/
def decidableEvalNatPres (φ : NatPresForm) : Decidable (φ.eval (fun _ => 0)) :=
  decidable_of_iff (decideNatPresburger φ = true) (decideNatPresburger_iff_evalNatPres φ)

/-- **Flagship Theorem 1 (`berman80_presburger_decidable_full`):**
Both `Th(ℤ, +)` (`PresForm`) and `Th(ℕ, +)` (`NatPresForm`) have sound and complete computable
decision procedures verified inside the kernel. -/
theorem berman80_presburger_decidable_full :
    (∀ φ : PresForm, decidePresburger φ = true ↔ φ.eval (fun _ => 0)) ∧
    (∀ φ : NatPresForm, decideNatPresburger φ = true ↔ φ.eval (fun _ => 0)) :=
  ⟨decidePresburger_iff_evalPres, decideNatPresburger_iff_evalNatPres⟩

/-! ## Section 2: Signed-Integer Bit Encoding and Alternating Machine `presburgerATM` -/

/-- Least-significant-first `w`-bit unsigned binary encoding of a natural number `n`. -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, n => (n % 2 == 1) :: natToBits w (n / 2)

/-- Value of a least-significant-first binary bit list. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `natToBits w n` has exact length `w`. -/
@[simp] theorem natToBits_length : ∀ (w n : ℕ), (natToBits w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp [natToBits, natToBits_length w]

/-- Every bit list of length `w` decodes to a natural number strictly below `2 ^ w`. -/
theorem bitsToNat_lt : ∀ (bs : List Bool), bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt bs
    simp only [bitsToNat, List.length_cons, Nat.pow_succ']
    cases b <;> simp <;> omega

/-- `bitsToNat (natToBits w n) = n % 2 ^ w`. -/
theorem bitsToNat_natToBits : ∀ (w n : ℕ), bitsToNat (natToBits w n) = n % 2 ^ w
  | 0, n => by simp [natToBits, bitsToNat, Nat.mod_one]
  | w + 1, n => by
    simp only [natToBits, bitsToNat, bitsToNat_natToBits w]
    rw [Nat.pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Signed integer decoded from a sign bit (`true` for negative) and unsigned magnitude bits. -/
def decodeSigned (neg : Bool) (bs : List Bool) : ℤ :=
  if neg then -(bitsToNat bs : ℤ) else (bitsToNat bs : ℤ)

/-- Every signed `w`-bit encoding decodes to an integer with `|x| < 2 ^ w`. -/
theorem decodeSigned_natAbs_lt (neg : Bool) (bs : List Bool) :
    (decodeSigned neg bs).natAbs < 2 ^ bs.length := by
  cases neg <;> simp [decodeSigned, bitsToNat_lt]

/-- Every integer `x` with `|x| < 2 ^ w` has an exact signed `w`-bit encoding. -/
theorem exists_decodeSigned {w : ℕ} {x : ℤ} (hx : x.natAbs < 2 ^ w) :
    ∃ (neg : Bool) (bs : List Bool), bs.length = w ∧ decodeSigned neg bs = x := by
  refine ⟨decide (x < 0), natToBits w x.natAbs, natToBits_length w x.natAbs, ?_⟩
  have hval : bitsToNat (natToBits w x.natAbs) = x.natAbs := by
    rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hx]
  by_cases hneg : x < 0
  · simp only [decodeSigned, hneg, decide_true, ↓reduceIte, hval]
    omega
  · simp only [decodeSigned, hneg, decide_false, Bool.false_eq_true, ↓reduceIte, hval]
    omega

/-- Configuration of Berman's bit-by-bit alternating Presburger evaluator. -/
structure PresCfg where
  -- Remaining `(quantifier, magnitudeBitWidth)` schedule.
  rem : List (Quant × ℕ)
  -- Current integer environment from completed quantifier guesses.
  env : ℕ → ℤ
  -- Optional sign bit (`none` before guessing the sign; `some s` while guessing magnitude bits).
  sign : Option Bool
  -- Magnitude bits guessed so far, stored most-recent first (reversed).
  bits : List Bool

/-- Berman's binary-branching alternating machine for evaluating a bit-bounded prenex Presburger
sentence with quantifier-free matrix `m`. -/
def presburgerATM (m : QFForm) : ATM PresCfg where
  mode c :=
    match c.rem with
    | [] => if m.evalBool c.env then .acc else .rej
    | (q, _) :: _ => if q.isEx then .exist else .univ
  next c :=
    match c.rem with
    | [] => []
    | (q, w) :: rest =>
      match c.sign with
      | none =>
        [⟨(q, w) :: rest, c.env, some false, []⟩,
         ⟨(q, w) :: rest, c.env, some true, []⟩]
      | some s =>
        if c.bits.length < w then
          [⟨(q, w) :: rest, c.env, some s, false :: c.bits⟩,
           ⟨(q, w) :: rest, c.env, some s, true :: c.bits⟩]
        else
          [⟨rest, updateEnv c.env q.var (decodeSigned s c.bits.reverse), none, []⟩]

/-- Every configuration of `presburgerATM m` has branching factor at most `2`. -/
theorem presburgerATM_branching (m : QFForm) (c : PresCfg) :
    ((presburgerATM m).next c).length ≤ 2 := by
  cases hrem : c.rem with
  | nil => simp [presburgerATM, hrem]
  | cons p rest =>
    rcases p with ⟨q, w⟩
    cases hs : c.sign with
    | none => simp [presburgerATM, hrem, hs]
    | some s =>
      simp only [presburgerATM, hrem, hs]
      split_ifs <;> simp

/-- Total alternating time (depth) required by `presburgerATM` for a width schedule:
`w + 2` steps per quantifier (1 sign bit + `w` magnitude bits + 1 commit step). -/
def schedDepth : List (Quant × ℕ) → ℕ
  | [] => 0
  | (_, w) :: rest => (w + 2) + schedDepth rest

/-- Bit-by-bit magnitude guessing lemma for `presburgerATM`: with `j` magnitude bits left to
guess, acceptance at depth `D + j + 1` matches quantifying over all `j`-bit completions `z`. -/
theorem presburgerATM_guess_bits (m : QFForm) (D w : ℕ) (q : Quant) (rest : List (Quant × ℕ))
    (ρ : ℕ → ℤ) (s : Bool) :
    ∀ (j : ℕ) (bs : List Bool), j + bs.length = w →
      ((presburgerATM m).eval (D + j + 1) ⟨(q, w) :: rest, ρ, some s, bs⟩ = true ↔
        if q.isEx then
          ∃ z : List Bool, z.length = j ∧
            (presburgerATM m).eval D
              ⟨rest, updateEnv ρ q.var (decodeSigned s (bs.reverse ++ z)), none, []⟩ = true
        else
          ∀ z : List Bool, z.length = j →
            (presburgerATM m).eval D
              ⟨rest, updateEnv ρ q.var (decodeSigned s (bs.reverse ++ z)), none, []⟩ = true)
  | 0, bs, hbs => by
    have hlt : ¬bs.length < w := by omega
    have hn : (presburgerATM m).next ⟨(q, w) :: rest, ρ, some s, bs⟩ =
        [⟨rest, updateEnv ρ q.var (decodeSigned s bs.reverse), none, []⟩] := by
      simp [presburgerATM, hlt]
    rw [show D + 0 + 1 = D + 1 by omega]
    cases q with
    | ex v =>
      have hm : (presburgerATM m).mode ⟨(Quant.ex v, w) :: rest, ρ, some s, bs⟩ = .exist := rfl
      rw [ATM.eval_succ_exist D hm, hn]
      simp only [Quant.isEx, ↓reduceIte, List.mem_singleton, exists_eq_left, Quant.var]
      constructor
      · intro h; exact ⟨[], rfl, by simpa using h⟩
      · rintro ⟨z, hz, h⟩; rw [List.length_eq_zero_iff.mp hz, List.append_nil] at h; exact h
    | all v =>
      have hm : (presburgerATM m).mode ⟨(Quant.all v, w) :: rest, ρ, some s, bs⟩ = .univ := rfl
      rw [ATM.eval_succ_univ D hm, hn]
      simp only [Quant.isEx, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, forall_eq,
        Quant.var]
      constructor
      · intro h z hz; rw [List.length_eq_zero_iff.mp hz, List.append_nil]; exact h
      · intro h; simpa using h [] rfl
  | j + 1, bs, hbs => by
    have hlt : bs.length < w := by omega
    have hn : (presburgerATM m).next ⟨(q, w) :: rest, ρ, some s, bs⟩ =
        [⟨(q, w) :: rest, ρ, some s, false :: bs⟩,
         ⟨(q, w) :: rest, ρ, some s, true :: bs⟩] := by
      simp [presburgerATM, hlt]
    have ih := fun b => presburgerATM_guess_bits m D w q rest ρ s j (b :: bs) (by simp; omega)
    rw [show D + (j + 1) + 1 = (D + j + 1) + 1 by omega]
    cases q with
    | ex v =>
      have hm : (presburgerATM m).mode ⟨(Quant.ex v, w) :: rest, ρ, some s, bs⟩ = .exist := rfl
      rw [ATM.eval_succ_exist _ hm, hn]
      simp only [Quant.isEx, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false,
        Quant.var] at ih ⊢
      constructor
      · rintro ⟨d, rfl | rfl, hdt⟩
        · obtain ⟨z, hz, h⟩ := (ih false).mp hdt
          exact ⟨false :: z, by simp [hz], by simpa using h⟩
        · obtain ⟨z, hz, h⟩ := (ih true).mp hdt
          exact ⟨true :: z, by simp [hz], by simpa using h⟩
      · rintro ⟨z, hz, h⟩
        cases z with
        | nil => simp at hz
        | cons b z =>
          have hz' : z.length = j := by simpa using hz
          have hb := (ih b).mpr ⟨z, hz', by simpa using h⟩
          cases b
          · exact ⟨_, Or.inl rfl, hb⟩
          · exact ⟨_, Or.inr rfl, hb⟩
    | all v =>
      have hm : (presburgerATM m).mode ⟨(Quant.all v, w) :: rest, ρ, some s, bs⟩ = .univ := rfl
      rw [ATM.eval_succ_univ _ hm, hn]
      simp only [Quant.isEx, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_nil_iff,
        or_false, forall_eq_or_imp, forall_eq, Quant.var] at ih ⊢
      rw [ih false, ih true]
      constructor
      · rintro ⟨h0, h1⟩ z hz
        cases z with
        | nil => simp at hz
        | cons b z =>
          have hz' : z.length = j := by simpa using hz
          cases b
          · simpa using h0 z hz'
          · simpa using h1 z hz'
      · intro h
        exact ⟨fun z hz => by simpa using h (false :: z) (by simp [hz]),
          fun z hz => by simpa using h (true :: z) (by simp [hz])⟩

/-- **Exact Alternating Evaluation Theorem (`presburgerATM_eval_iff`):**
For any matrix `m`, schedule `sched`, and base environment `ρ`, `presburgerATM m` accepts at depth
`schedDepth sched` iff `evalPrefixBitBounded sched m.eval ρ` holds. -/
theorem presburgerATM_eval_iff (m : QFForm) :
    ∀ (sched : List (Quant × ℕ)) (ρ : ℕ → ℤ),
      (presburgerATM m).eval (schedDepth sched) ⟨sched, ρ, none, []⟩ = true ↔
        evalPrefixBitBounded sched m.eval ρ
  | [], ρ => by
    simp only [schedDepth, ATM.eval_zero_iff, evalPrefixBitBounded]
    show (if m.evalBool ρ then Mode.acc else Mode.rej) = .acc ↔ m.eval ρ
    rw [← QFForm.evalBool_eq_true_iff]
    cases m.evalBool ρ <;> simp
  | (q, w) :: rest, ρ => by
    have hdepth : schedDepth ((q, w) :: rest) = (schedDepth rest + w + 1) + 1 := by
      simp [schedDepth]; omega
    rw [hdepth]
    have hn : (presburgerATM m).next ⟨(q, w) :: rest, ρ, none, []⟩ =
        [⟨(q, w) :: rest, ρ, some false, []⟩,
         ⟨(q, w) :: rest, ρ, some true, []⟩] := rfl
    have hbits := fun s => presburgerATM_guess_bits m (schedDepth rest) w q rest ρ s w [] (by simp)
    cases q with
    | ex v =>
      have hm : (presburgerATM m).mode ⟨(Quant.ex v, w) :: rest, ρ, none, []⟩ = .exist := rfl
      rw [ATM.eval_succ_exist _ hm, hn]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, evalPrefixBitBounded]
      constructor
      · rintro ⟨d, rfl | rfl, hd⟩
        · obtain ⟨z, hz, hrest⟩ := (by simpa [Quant.isEx, Quant.var] using (hbits false).mp hd :
            ∃ z : List Bool, z.length = w ∧
              (presburgerATM m).eval (schedDepth rest)
                ⟨rest, updateEnv ρ v (decodeSigned false z), none, []⟩ = true)
          exact ⟨decodeSigned false z, hz ▸ decodeSigned_natAbs_lt false z,
            (presburgerATM_eval_iff m rest _).mp hrest⟩
        · obtain ⟨z, hz, hrest⟩ := (by simpa [Quant.isEx, Quant.var] using (hbits true).mp hd :
            ∃ z : List Bool, z.length = w ∧
              (presburgerATM m).eval (schedDepth rest)
                ⟨rest, updateEnv ρ v (decodeSigned true z), none, []⟩ = true)
          exact ⟨decodeSigned true z, hz ▸ decodeSigned_natAbs_lt true z,
            (presburgerATM_eval_iff m rest _).mp hrest⟩
      · rintro ⟨x, hxlt, hxev⟩
        obtain ⟨neg, bs, hbslen, hbsval⟩ := exists_decodeSigned hxlt
        have hrest := (presburgerATM_eval_iff m rest _).mpr (hbsval ▸ hxev)
        have hgo : (presburgerATM m).eval (schedDepth rest + w + 1)
            ⟨(Quant.ex v, w) :: rest, ρ, some neg, []⟩ = true :=
          (hbits neg).mpr (by simpa [Quant.isEx, Quant.var] using ⟨bs, hbslen, hrest⟩)
        cases neg
        · exact ⟨_, Or.inl rfl, hgo⟩
        · exact ⟨_, Or.inr rfl, hgo⟩
    | all v =>
      have hm : (presburgerATM m).mode ⟨(Quant.all v, w) :: rest, ρ, none, []⟩ = .univ := rfl
      rw [ATM.eval_succ_univ _ hm, hn]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
        evalPrefixBitBounded]
      constructor
      · rintro ⟨h0, h1⟩ x hxlt
        obtain ⟨neg, bs, hbslen, hbsval⟩ := exists_decodeSigned hxlt
        rw [← hbsval]
        cases neg
        · have hrest := (by simpa [Quant.isEx, Quant.var] using (hbits false).mp h0 :
            ∀ z : List Bool, z.length = w →
              (presburgerATM m).eval (schedDepth rest)
                ⟨rest, updateEnv ρ v (decodeSigned false z), none, []⟩ = true) bs hbslen
          exact (presburgerATM_eval_iff m rest _).mp hrest
        · have hrest := (by simpa [Quant.isEx, Quant.var] using (hbits true).mp h1 :
            ∀ z : List Bool, z.length = w →
              (presburgerATM m).eval (schedDepth rest)
                ⟨rest, updateEnv ρ v (decodeSigned true z), none, []⟩ = true) bs hbslen
          exact (presburgerATM_eval_iff m rest _).mp hrest
      · intro hall
        refine ⟨(hbits false).mpr ?_, (hbits true).mpr ?_⟩
        · simp only [Quant.isEx, Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append,
            Quant.var]
          intro z hz
          exact (presburgerATM_eval_iff m rest _).mpr
            (hall (decodeSigned false z) (hz ▸ decodeSigned_natAbs_lt false z))
        · simp only [Quant.isEx, Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append,
            Quant.var]
          intro z hz
          exact (presburgerATM_eval_iff m rest _).mpr
            (hall (decodeSigned true z) (hz ▸ decodeSigned_natAbs_lt true z))

/-- Every computation path of `presburgerATM m` halts within `schedDepth sched` steps. -/
theorem presburgerATM_halts (m : QFForm) :
    ∀ (sched : List (Quant × ℕ)) (ρ : ℕ → ℤ),
      (presburgerATM m).HaltsIn (schedDepth sched) ⟨sched, ρ, none, []⟩ := by
  have hbits : ∀ (D w : ℕ) (q : Quant) (rest : List (Quant × ℕ)) (ρ : ℕ → ℤ) (s : Bool)
      (j : ℕ) (bs : List Bool), j + bs.length = w →
      (∀ ρ', (presburgerATM m).HaltsIn D ⟨rest, ρ', none, []⟩) →
      (presburgerATM m).HaltsIn (D + j + 1) ⟨(q, w) :: rest, ρ, some s, bs⟩ := by
    intro D w q rest ρ s j
    induction j with
    | zero =>
      intro bs hbs hrest
      have hlt : ¬bs.length < w := by omega
      rw [show D + 0 + 1 = D + 1 by omega]
      refine Or.inr (Or.inr fun d hd => ?_)
      simp only [presburgerATM, hlt, ↓reduceIte, List.mem_singleton] at hd
      subst hd; exact hrest _
    | succ j ih =>
      intro bs hbs hrest
      have hlt : bs.length < w := by omega
      rw [show D + (j + 1) + 1 = (D + j + 1) + 1 by omega]
      refine Or.inr (Or.inr fun d hd => ?_)
      simp only [presburgerATM, hlt, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl
      · exact ih (false :: bs) (by simp; omega) hrest
      · exact ih (true :: bs) (by simp; omega) hrest
  intro sched
  induction sched with
  | nil =>
    intro ρ
    show (if m.evalBool ρ then Mode.acc else Mode.rej) = .acc ∨
      (if m.evalBool ρ then Mode.acc else Mode.rej) = .rej
    cases m.evalBool ρ <;> simp
  | cons p rest ih =>
    rcases p with ⟨q, w⟩
    intro ρ
    rw [show schedDepth ((q, w) :: rest) = (schedDepth rest + w + 1) + 1 by simp [schedDepth]; omega]
    refine Or.inr (Or.inr fun d hd => ?_)
    have hn : (presburgerATM m).next ⟨(q, w) :: rest, ρ, none, []⟩ =
        [⟨(q, w) :: rest, ρ, some false, []⟩, ⟨(q, w) :: rest, ρ, some true, []⟩] := rfl
    rw [hn] at hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl
    · exact hbits (schedDepth rest) w q rest ρ false w [] (by simp) ih
    · exact hbits (schedDepth rest) w q rest ρ true w [] (by simp) ih

/-- **CKS Duality for `presburgerATM`:** dualizing `presburgerATM m` computes the exact negation
at the same depth. -/
theorem presburgerATM_dual (m : QFForm) (sched : List (Quant × ℕ)) (ρ : ℕ → ℤ) :
    (presburgerATM m).dual.eval (schedDepth sched) ⟨sched, ρ, none, []⟩ =
      !(presburgerATM m).eval (schedDepth sched) ⟨sched, ρ, none, []⟩ :=
  (presburgerATM m).eval_dual (presburgerATM_halts m sched ρ)

/-- Number of active mode alternations (`∃ ↔ ∀`) along an indexed computation path from `c`. -/
def traceAlts {C : Type} (M : ATM C) : C → List ℕ → ℕ
  | _, [] => 0
  | c, i :: is =>
    match (M.next c)[i]? with
    | none => 0
    | some d =>
      (if (M.mode c).IsActive ∧ (M.mode d).IsActive ∧ M.mode c ≠ M.mode d then 1 else 0) +
        traceAlts M d is

/-- Potential function counting remaining quantifier polarity alternations in a `PresCfg`. -/
def cfgRemAlts (c : PresCfg) : ℕ :=
  PrenexForm.altCount (c.rem.map Prod.fst)

/-- Each transition of `presburgerATM m` never increases `cfgRemAlts`, and strictly decreases it
by at least `1` whenever an active mode switch (`∃ ↔ ∀`) occurs. -/
theorem presburgerATM_step_remAlts (m : QFForm) {c d : PresCfg}
    (hd : d ∈ (presburgerATM m).next c) :
    cfgRemAlts d +
      (if ((presburgerATM m).mode c).IsActive ∧ ((presburgerATM m).mode d).IsActive ∧
          (presburgerATM m).mode c ≠ (presburgerATM m).mode d then 1 else 0) ≤
      cfgRemAlts c := by
  cases hrem : c.rem with
  | nil => simp [presburgerATM, hrem] at hd
  | cons p rest =>
    rcases p with ⟨q, w⟩
    cases hs : c.sign with
    | none =>
      simp only [presburgerATM, hrem, hs, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl <;>
        simp [cfgRemAlts, hrem, presburgerATM]
    | some s =>
      simp only [presburgerATM, hrem, hs] at hd
      by_cases hlt : c.bits.length < w
      · simp only [hlt, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl <;>
          simp [cfgRemAlts, hrem, presburgerATM]
      · simp only [hlt, ↓reduceIte, List.mem_singleton] at hd
        subst hd
        cases rest with
        | nil =>
          have hnot_act : ¬((presburgerATM m).mode ⟨[], updateEnv c.env q.var
              (decodeSigned s c.bits.reverse), none, []⟩).IsActive := by
            simp only [presburgerATM, Mode.IsActive]
            cases m.evalBool _ <;> simp
          simp [cfgRemAlts, hrem, hnot_act, PrenexForm.altCount]
        | cons p₂ rest₂ =>
          rcases p₂ with ⟨q₂, w₂⟩
          simp only [cfgRemAlts, hrem, List.map_cons, PrenexForm.altCount, presburgerATM]
          cases hq₁ : q.isEx <;> cases hq₂ : q₂.isEx <;> simp [Mode.IsActive] <;> omega

/-- **Mode-Alternation Bound along Every Path (`presburgerATM_traceAlts_le`):**
Along any computation path `path` starting at `c`, the total number of `∃ ↔ ∀` mode alternations
is at most `cfgRemAlts c`. In particular, starting from `sched`, it is at most
`PrenexForm.altCount (sched.map Prod.fst) ≤ sched.length`. -/
theorem presburgerATM_traceAlts_le (m : QFForm) :
    ∀ (path : List ℕ) (c : PresCfg), traceAlts (presburgerATM m) c path ≤ cfgRemAlts c
  | [], _ => Nat.zero_le _
  | i :: is, c => by
    simp only [traceAlts]
    cases hget : ((presburgerATM m).next c)[i]? with
    | none => exact Nat.zero_le _
    | some d =>
      dsimp only
      have hd : d ∈ (presburgerATM m).next c := List.mem_of_getElem? hget
      have hstep := presburgerATM_step_remAlts m hd
      have ih := presburgerATM_traceAlts_le m is d
      split_ifs at hstep ⊢ <;> omega

/-- Total game-tree nodes visited by evaluating `M.eval t c`. -/
def evalSteps {C : Type} (M : ATM C) : ℕ → C → ℕ
  | 0, _ => 1
  | t + 1, c =>
    match M.mode c with
    | .acc => 1
    | .rej => 1
    | .exist => 1 + ((M.next c).map (evalSteps M t)).sum
    | .univ => 1 + ((M.next c).map (evalSteps M t)).sum

/-- Stronger induction invariant: `evalSteps M t c + 1 ≤ 2 ^ (t + 1)` for binary-branching `ATM`s. -/
private theorem evalSteps_add_one_le_two_pow {C : Type} (M : ATM C)
    (hb : ∀ c, (M.next c).length ≤ 2) :
    ∀ (t : ℕ) (c : C), evalSteps M t c + 1 ≤ 2 ^ (t + 1)
  | 0, _ => by simp [evalSteps]
  | t + 1, c => by
    have hsum : ∀ (xs : List C), xs.length ≤ 2 →
        (xs.map (evalSteps M t)).sum + 2 ≤ 2 * 2 ^ (t + 1) := by
      intro xs hlen
      cases xs with
      | nil =>
        have hpos : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
        simp; omega
      | cons x₁ rest =>
        cases rest with
        | nil =>
          have h1 := evalSteps_add_one_le_two_pow M hb t x₁
          have hpos : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
        | cons x₂ rest₂ =>
          cases rest₂ with
          | nil =>
            have h1 := evalSteps_add_one_le_two_pow M hb t x₁
            have h2 := evalSteps_add_one_le_two_pow M hb t x₂
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            omega
          | cons _ _ => simp at hlen
    simp only [evalSteps]
    have hpow : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [Nat.pow_succ]; ring
    have hge2 : 2 ≤ 2 ^ (t + 2) := by
      have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
      omega
    cases M.mode c with
    | acc => exact hge2
    | rej => exact hge2
    | exist =>
      dsimp only
      have hs := hsum (M.next c) (hb c)
      rw [hpow]; omega
    | univ =>
      dsimp only
      have hs := hsum (M.next c) (hb c)
      rw [hpow]; omega

/-- For any binary-branching `ATM` (`(M.next c).length ≤ 2`), total game-tree evaluation nodes at
depth `t` are at most `2 ^ (t + 1)`. -/
theorem evalSteps_le_two_pow {C : Type} (M : ATM C) (hb : ∀ c, (M.next c).length ≤ 2)
    (t : ℕ) (c : C) : evalSteps M t c ≤ 2 ^ (t + 1) :=
  Nat.le_of_succ_le (evalSteps_add_one_le_two_pow M hb t c)

/-! ## Section 3: Berman's `STA(*, T(n), A(n))` Class and Exact Upper Bounds -/

/-- Berman's alternating time–alternation complexity class `STA(*, T(n), A(n))` on Presburger
sentences over `ℤ`: every formula `φ` of bit-size `n` is decided by a binary-branching
configuration-graph alternating machine halting in depth `d ≤ T n` with at most `A n` active
mode alternations along every computation path. -/
def InSTA_Pres (T A : ℕ → ℕ) : Prop :=
  ∀ φ : PresForm,
    ∃ (C : Type) (M : ATM C) (root : C) (d : ℕ),
      (∀ c, (M.next c).length ≤ 2) ∧
      M.HaltsIn d root ∧
      d ≤ T φ.bitSize ∧
      (∀ path : List ℕ, traceAlts M root path ≤ A φ.bitSize) ∧
      (M.eval d root = true ↔ φ.eval (fun _ => 0))

/-- Berman's alternating time–alternation complexity class `STA(*, T(n), A(n))` on Presburger
sentences over `ℕ`. -/
def InSTA_NatPres (T A : ℕ → ℕ) : Prop :=
  ∀ φ : NatPresForm,
    ∃ (C : Type) (M : ATM C) (root : C) (d : ℕ),
      (∀ c, (M.next c).length ≤ 2) ∧
      M.HaltsIn d root ∧
      d ≤ T φ.bitSize ∧
      (∀ path : List ℕ, traceAlts M root path ≤ A φ.bitSize) ∧
      (M.eval d root = true ↔ φ.eval (fun _ => 0))

/-- Exact schedule depth bound for `mkWidthSchedule stepW idx qs`. -/
theorem schedDepth_mkWidthSchedule (stepW : ℕ) :
    ∀ (idx : ℕ) (qs : List Quant),
      schedDepth (mkWidthSchedule stepW idx qs) ≤
        qs.length * ((idx + qs.length) * stepW + 2)
  | _, [] => by simp [mkWidthSchedule, schedDepth]
  | idx, q :: qs => by
    have ih := schedDepth_mkWidthSchedule stepW (idx + 1) qs
    simp only [mkWidthSchedule, schedDepth, List.length_cons]
    have h1 : (idx + 1) * stepW ≤ (idx + (qs.length + 1)) * stepW :=
      Nat.mul_le_mul_right stepW (by omega)
    have h2 : qs.length * ((idx + 1 + qs.length) * stepW + 2) =
        qs.length * ((idx + (qs.length + 1)) * stepW + 2) := by
      congr 2; ring
    rw [h2] at ih
    have h3 : (qs.length + 1) * ((idx + (qs.length + 1)) * stepW + 2) =
        ((idx + (qs.length + 1)) * stepW + 2) +
          qs.length * ((idx + (qs.length + 1)) * stepW + 2) := by ring
    omega

/-- Explicit `PresForm` width schedule built from `toPrenexClosed φ`. -/
def presSchedule (φ : PresForm) : List (Quant × ℕ) :=
  mkWidthSchedule
    (stepBitWidth φ.qCount (2 * φ.bitSize) (2 ^ φ.bitSize) (1 + φ.qCount))
    0 (toPrenexClosed φ).quants

/-- Exact alternating equivalence for `presburgerATM (toPrenexClosed φ).matrix` on `presSchedule φ`. -/
theorem presburgerATM_presForm_iff (φ : PresForm) :
    (presburgerATM (toPrenexClosed φ).matrix).eval
      (schedDepth (presSchedule φ))
      ⟨presSchedule φ, fun _ => 0, none, []⟩ = true ↔ φ.eval (fun _ => 0) := by
  obtain ⟨hqlen, hqV, hspec⟩ := toPrenexClosed_spec φ
  rw [presburgerATM_eval_iff, ← eval_toPrenexClosed_iff]
  have hsched : presSchedule φ =
      mkWidthSchedule
        (stepBitWidth (toPrenexClosed φ).quants.length
          (2 * φ.bitSize) (2 ^ φ.bitSize) (1 + φ.qCount))
        0 (toPrenexClosed φ).quants := by
    simp [presSchedule, hqlen]
  rw [hsched]
  exact (berman80_small_witness_equiv hspec hqV).symm

/-- Elementary bound `m ≤ 2 ^ m` for every natural number `m`. -/
private theorem le_two_pow_self : ∀ m : ℕ, m ≤ 2 ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := le_two_pow_self m
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

/-- Elementary bound `Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1`. -/
private theorem log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases hz : a * b = 0
  · simp [hz]
  · have ha : a < 2 ^ (Nat.log2 a + 1) := lt_two_pow_log2_succ a
    have hb : b < 2 ^ (Nat.log2 b + 1) := lt_two_pow_log2_succ b
    have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
      have h1 : a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
        Nat.mul_lt_mul'' ha hb
      rw [← Nat.pow_add] at h1
      have heq : Nat.log2 a + 1 + (Nat.log2 b + 1) = Nat.log2 a + Nat.log2 b + 2 := by omega
      rwa [heq] at h1
    have hlt := (Nat.log2_lt hz).mpr hmul
    omega

/-- Elementary bound `Nat.log2 (2 ^ k) = k`. -/
private theorem log2_two_pow (k : ℕ) : Nat.log2 (2 ^ k) = k := by
  have h1 : 2 ^ k ≠ 0 := Nat.ne_of_gt Nat.one_le_two_pow
  have hlt : Nat.log2 (2 ^ k) < k + 1 :=
    (Nat.log2_lt h1).mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))
  have hge : k ≤ Nat.log2 (2 ^ k) := (Nat.le_log2 h1).mpr (Nat.le_refl _)
  omega

/-- Elementary polynomial-in-`n` bound on `stepBitWidth` parameterized by `q` and `n`. -/
theorem stepBitWidth_le_poly (q n : ℕ) (hn : 1 ≤ n) (hqn : q ≤ n) :
    stepBitWidth q (2 * n) (2 ^ n) (1 + q) ≤
      n + 3 + n * (128 * n) ^ (2 ^ q) := by
  have hB2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hrec := recB_le_closed_form (U₀ := 2 * n) (B₀ := 2 ^ n) (by omega) hB2 q
  have h64 : 64 * (2 * n) = 128 * n := by ring
  rw [h64] at hrec
  have hexp_le : (128 * n) ^ (2 ^ q - 1) ≤ (128 * n) ^ (2 ^ q) :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have hrec2 : recB (2 * n) (2 ^ n) q ≤ 2 ^ (n * (128 * n) ^ (2 ^ q)) := by
    calc recB (2 * n) (2 ^ n) q
        ≤ (2 ^ n) ^ ((128 * n) ^ (2 ^ q - 1)) := hrec
      _ ≤ (2 ^ n) ^ ((128 * n) ^ (2 ^ q)) := Nat.pow_le_pow_right (by omega) hexp_le
      _ = 2 ^ (n * (128 * n) ^ (2 ^ q)) := by rw [← Nat.pow_mul]
  have hV : 1 + q + 1 ≤ 2 ^ (n + 1) := by
    have h1 : n + 2 ≤ 2 ^ (n + 1) := by
      have := le_two_pow_self n
      rw [Nat.pow_succ]; omega
    omega
  have hprod : (1 + q + 1) * recB (2 * n) (2 ^ n) q ≤
      2 ^ (n + 1 + n * (128 * n) ^ (2 ^ q)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hV hrec2
  have hlog : Nat.log2 ((1 + q + 1) * recB (2 * n) (2 ^ n) q) ≤
      n + 1 + n * (128 * n) ^ (2 ^ q) := by
    by_cases hz : (1 + q + 1) * recB (2 * n) (2 ^ n) q = 0
    · simp [hz]
    · have hlt : (1 + q + 1) * recB (2 * n) (2 ^ n) q <
          2 ^ (n + 1 + n * (128 * n) ^ (2 ^ q) + 1) :=
        Nat.lt_of_le_of_lt hprod
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      have hlog_lt := (Nat.log2_lt hz).mpr hlt
      omega
  simp only [stepBitWidth]
  omega

/-- Doubly-exponential depth bound for `presSchedule φ`:
`schedDepth (presSchedule φ) ≤ 2 ^ (2 ^ (4 * φ.bitSize + 4))`. -/
theorem schedDepth_presSchedule_le (φ : PresForm) :
    schedDepth (presSchedule φ) ≤ 2 ^ (2 ^ (4 * φ.bitSize + 4)) := by
  set n := φ.bitSize
  set q := φ.qCount
  have hn : 1 ≤ n := φ.bitSize_pos
  have hqn : q ≤ n := φ.qCount_le_bitSize
  have hqlen : (toPrenexClosed φ).quants.length = q := (toPrenexClosed_spec φ).1
  have hdepth := schedDepth_mkWidthSchedule
    (stepBitWidth q (2 * n) (2 ^ n) (1 + q)) 0 (toPrenexClosed φ).quants
  rw [hqlen, Nat.zero_add] at hdepth
  have hstep := stepBitWidth_le_poly q n hn hqn
  -- Bound `128 * n ≤ 2 ^ (n + 7)`.
  have h128 : 128 * n ≤ 2 ^ (n + 7) := by
    have h1 : n ≤ 2 ^ n := le_two_pow_self n
    have h2 : 2 ^ (n + 7) = 128 * 2 ^ n := by
      rw [Nat.pow_add]; norm_num; ring
    omega
  -- Bound `(128 * n) ^ (2 ^ q) ≤ 2 ^ (2 ^ (2 * n + 4))`.
  have hbase : (128 * n) ^ (2 ^ q) ≤ 2 ^ (2 ^ (2 * n + 4)) := by
    have h1 : (128 * n) ^ (2 ^ q) ≤ (2 ^ (n + 7)) ^ (2 ^ n) :=
      Nat.le_trans (Nat.pow_le_pow_left h128 _)
        (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hqn))
    have h2 : (2 ^ (n + 7)) ^ (2 ^ n) = 2 ^ ((n + 7) * 2 ^ n) := by rw [← Nat.pow_mul]
    have h3 : n + 7 ≤ 2 ^ (n + 4) := by
      have h4 : n ≤ 2 ^ n := le_two_pow_self n
      have h5 : 2 ^ (n + 4) = 16 * 2 ^ n := by rw [Nat.pow_add]; norm_num; ring
      omega
    have h4 : (n + 7) * 2 ^ n ≤ 2 ^ (2 * n + 4) := by
      calc (n + 7) * 2 ^ n ≤ 2 ^ (n + 4) * 2 ^ n := Nat.mul_le_mul_right _ h3
        _ = 2 ^ (n + 4 + n) := by rw [← Nat.pow_add]
        _ = 2 ^ (2 * n + 4) := by congr 1; omega
    exact Nat.le_trans h1 (h2 ▸ Nat.pow_le_pow_right (by omega) h4)
  -- Bound `q * (q * stepW + 2) ≤ 2 ^ (2 ^ (4 * n + 4))`.
  have hstep2 : stepBitWidth q (2 * n) (2 ^ n) (1 + q) ≤ 4 * n * 2 ^ (2 ^ (2 * n + 4)) := by
    have hpos : 1 ≤ 2 ^ (2 ^ (2 * n + 4)) := Nat.one_le_two_pow
    have h1 : n * (128 * n) ^ (2 ^ q) ≤ n * 2 ^ (2 ^ (2 * n + 4)) :=
      Nat.mul_le_mul_left n hbase
    have h2 : n + 3 ≤ 3 * n * 2 ^ (2 ^ (2 * n + 4)) := by
      have : n + 3 ≤ 4 * n := by omega
      have : 3 * n ≤ 3 * n * 2 ^ (2 ^ (2 * n + 4)) := Nat.le_mul_of_pos_right _ hpos
      have hge4 : 4 ≤ 2 ^ (2 ^ (2 * n + 4)) := by
        have : 2 ≤ 2 ^ (2 * n + 4) := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ (2 * n + 4) := Nat.pow_le_pow_right (by omega) (by omega)
        calc 4 = 2 ^ 2 := by simp
          _ ≤ 2 ^ (2 ^ (2 * n + 4)) := Nat.pow_le_pow_right (by omega) this
      nlinarith
    have h3 : 3 * n * 2 ^ (2 ^ (2 * n + 4)) + n * 2 ^ (2 ^ (2 * n + 4)) =
        4 * n * 2 ^ (2 ^ (2 * n + 4)) := by ring
    omega
  have hq2 : q * (q * stepBitWidth q (2 * n) (2 ^ n) (1 + q) + 2) ≤
      2 ^ (3 * n + 3) * 2 ^ (2 ^ (2 * n + 4)) := by
    have hpos : 1 ≤ 2 ^ (2 ^ (2 * n + 4)) := Nat.one_le_two_pow
    have hq_le : q * (q * stepBitWidth q (2 * n) (2 ^ n) (1 + q) + 2) ≤
        n * (n * (4 * n * 2 ^ (2 ^ (2 * n + 4))) + 2) :=
      Nat.mul_le_mul hqn (Nat.add_le_add_right (Nat.mul_le_mul hqn hstep2) 2)
    have hpoly : n * (n * (4 * n * 2 ^ (2 ^ (2 * n + 4))) + 2) ≤
        8 * n ^ 3 * 2 ^ (2 ^ (2 * n + 4)) := by
      have hge1 : 2 ≤ 4 * n ^ 2 * 2 ^ (2 ^ (2 * n + 4)) := by nlinarith
      nlinarith
    have h8n3 : 8 * n ^ 3 ≤ 2 ^ (3 * n + 3) := by
      have h1 : n ≤ 2 ^ n := le_two_pow_self n
      have h2 : n ^ 3 ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_left h1 3
      have h3 : (2 ^ n) ^ 3 = 2 ^ (3 * n) := by rw [← Nat.pow_mul]; congr 1; ring
      have h4 : 2 ^ (3 * n + 3) = 8 * 2 ^ (3 * n) := by rw [Nat.pow_add]; norm_num; ring
      omega
    exact Nat.le_trans hq_le (Nat.le_trans hpoly (Nat.mul_le_mul_right _ h8n3))
  have hfin : 2 ^ (3 * n + 3) * 2 ^ (2 ^ (2 * n + 4)) ≤ 2 ^ (2 ^ (4 * n + 4)) := by
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by omega)
    have h1 : 3 * n + 3 ≤ 2 ^ (2 * n + 4) := by
      have h2 : n ≤ 2 ^ n := le_two_pow_self n
      have h3 : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 2 ^ (2 * n + 4) = 16 * 2 ^ (2 * n) := by rw [Nat.pow_add]; norm_num; ring
      omega
    have h2 : 2 ^ (2 * n + 4) + 2 ^ (2 * n + 4) = 2 ^ (2 * n + 5) := by rw [Nat.pow_succ]; ring
    have h3 : 2 ^ (2 * n + 5) ≤ 2 ^ (4 * n + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact Nat.le_trans hdepth (Nat.le_trans hq2 hfin)

/-- **Flagship Theorem 2 (`berman80_presburger_in_sta_2exp_lin`):**
Both `Th(ℤ, +)` and `Th(ℕ, +)` lie in Berman's alternating complexity class
`STA(*, 2^{2^{O(n)}}, n)` — doubly-exponential alternating time with at most `n` alternations. -/
theorem berman80_presburger_in_sta_2exp_lin :
    InSTA_Pres (fun n => 2 ^ (2 ^ (4 * n + 4))) (fun n => n) ∧
    InSTA_NatPres (fun n => 2 ^ (2 ^ (64 * n + 4))) (fun n => n) := by
  constructor
  · intro φ
    refine ⟨PresCfg, presburgerATM (toPrenexClosed φ).matrix,
      ⟨presSchedule φ, fun _ => 0, none, []⟩, schedDepth (presSchedule φ),
      presburgerATM_branching _,
      presburgerATM_halts _ _ _,
      schedDepth_presSchedule_le φ,
      ?_,
      presburgerATM_presForm_iff φ⟩
    intro path
    have h1 := presburgerATM_traceAlts_le (toPrenexClosed φ).matrix path
      ⟨presSchedule φ, fun _ => 0, none, []⟩
    have h2 : cfgRemAlts ⟨presSchedule φ, fun _ => 0, none, []⟩ ≤ (presSchedule φ).length := by
      have hle := PrenexForm.altCount_le_length ((presSchedule φ).map Prod.fst)
      simpa [cfgRemAlts, List.length_map] using hle
    have hlen : (presSchedule φ).length = φ.qCount := by
      suffices ∀ (stepW idx : ℕ) (qs : List Quant),
          (mkWidthSchedule stepW idx qs).length = qs.length by
        rw [presSchedule, this, (toPrenexClosed_spec φ).1]
      intro stepW idx qs
      induction qs generalizing idx with
      | nil => rfl
      | cons _ _ ih => simp [mkWidthSchedule, ih]
    have hqn : φ.qCount ≤ φ.bitSize := φ.qCount_le_bitSize
    exact Nat.le_trans h1 (Nat.le_trans h2 (hlen ▸ hqn))
  · intro φ
    let ψ := φ.natToIntPres
    have hsz : ψ.bitSize ≤ 16 * φ.bitSize := NatPresForm.bitSize_natToIntPres_le φ
    have hqeq : ψ.qCount = φ.qCount := NatPresForm.qCount_natToIntPres φ
    have hqle : φ.qCount ≤ φ.bitSize := by
      suffices ∀ χ : NatPresForm, χ.qCount ≤ χ.bitSize from this φ
      intro χ
      induction χ with
      | top => simp [NatPresForm.qCount, NatPresForm.bitSize]
      | bot => simp [NatPresForm.qCount, NatPresForm.bitSize]
      | atom _ => simp [NatPresForm.qCount, NatPresForm.bitSize]
      | and _ _ ih₁ ih₂ => simp [NatPresForm.qCount, NatPresForm.bitSize]; omega
      | or _ _ ih₁ ih₂ => simp [NatPresForm.qCount, NatPresForm.bitSize]; omega
      | neg _ ih => simp [NatPresForm.qCount, NatPresForm.bitSize]; omega
      | ex _ _ ih => simp [NatPresForm.qCount, NatPresForm.bitSize]; omega
      | all _ _ ih => simp [NatPresForm.qCount, NatPresForm.bitSize]; omega
    refine ⟨PresCfg, presburgerATM (toPrenexClosed ψ).matrix,
      ⟨presSchedule ψ, fun _ => 0, none, []⟩, schedDepth (presSchedule ψ),
      presburgerATM_branching _,
      presburgerATM_halts _ _ _,
      ?_,
      ?_,
      ?_⟩
    · exact Nat.le_trans (schedDepth_presSchedule_le ψ)
        (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega)))
    · intro path
      have h1 := presburgerATM_traceAlts_le (toPrenexClosed ψ).matrix path
        ⟨presSchedule ψ, fun _ => 0, none, []⟩
      have h2 : cfgRemAlts ⟨presSchedule ψ, fun _ => 0, none, []⟩ ≤ (presSchedule ψ).length := by
        have hle := PrenexForm.altCount_le_length ((presSchedule ψ).map Prod.fst)
        simpa [cfgRemAlts, List.length_map] using hle
      have hlen : (presSchedule ψ).length = ψ.qCount := by
        suffices ∀ (stepW idx : ℕ) (qs : List Quant),
            (mkWidthSchedule stepW idx qs).length = qs.length by
          rw [presSchedule, this, (toPrenexClosed_spec ψ).1]
        intro stepW idx qs
        induction qs generalizing idx with
        | nil => rfl
        | cons _ _ ih => simp [mkWidthSchedule, ih]
      exact Nat.le_trans h1 (Nat.le_trans h2 (by rw [hlen, hqeq]; exact hqle))
    · rw [presburgerATM_presForm_iff ψ]
      exact NatPresForm.evalPres_natToIntPres_iff φ (fun _ => 0)

/-- **Corollary 1 (`berman80_presburger_in_2expspace` — Ferrante–Rackoff / Berman `DSPACE(2^{2^{O(n)}})`):**
Via CKS path-replay evaluation (`dfsEval`), every Presburger sentence `φ` of bit-size `n` is
decided deterministically with a branch-index stack of length at most `2 ^ (2 ^ (4 * n + 4))` and
binary indices `< 2`. -/
theorem berman80_presburger_in_2expspace (φ : PresForm) :
    let M := presburgerATM (toPrenexClosed φ).matrix
    let root : PresCfg := ⟨presSchedule φ, fun _ => 0, none, []⟩
    let D := schedDepth (presSchedule φ)
    D ≤ 2 ^ (2 ^ (4 * φ.bitSize + 4)) ∧
    (dfsEval M root D [] = true ↔ φ.eval (fun _ => 0)) ∧
    (∀ t' q, Calls M root D [] t' q → q.length ≤ D ∧ ∀ i ∈ q, i < 2) := by
  refine ⟨schedDepth_presSchedule_le φ, ?_, ?_⟩
  · rw [dfsEval_eq_eval]
    exact presburgerATM_presForm_iff φ
  · intro t' q hc
    obtain ⟨h1, h2, -⟩ := dfs_calls_bound (presburgerATM (toPrenexClosed φ).matrix)
      ⟨presSchedule φ, fun _ => 0, none, []⟩ (fun _ => 0) 2 (schedDepth (presSchedule φ)) 0
      (presburgerATM_branching _) (fun _ _ _ => le_refl 0) hc
    exact ⟨h1, h2⟩

/-- **Corollary 2 (`berman80_presburger_in_3exptime` — Oppen `DTIME(2^{2^{2^{O(n)}}})`):**
Deterministic minimax tree evaluation of `presburgerATM` visits at most
`2 ^ (2 ^ (2 ^ (4 * φ.bitSize + 4)) + 1)` game-tree nodes. -/
theorem berman80_presburger_in_3exptime (φ : PresForm) :
    evalSteps (presburgerATM (toPrenexClosed φ).matrix)
      (schedDepth (presSchedule φ)) ⟨presSchedule φ, fun _ => 0, none, []⟩ ≤
      2 ^ (2 ^ (2 ^ (4 * φ.bitSize + 4)) + 1) := by
  have h1 := evalSteps_le_two_pow (presburgerATM (toPrenexClosed φ).matrix)
    (presburgerATM_branching _) (schedDepth (presSchedule φ))
    ⟨presSchedule φ, fun _ => 0, none, []⟩
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega)
    (Nat.add_le_add_right (schedDepth_presSchedule_le φ) 1))

/-- **Corollary 3 (`berman80_fixed_quantifiers_poly_depth` — Fixed-Quantifier Collapse):**
When a `PresForm` `φ` has at most a fixed constant `k` quantifiers (`φ.qCount ≤ k`), its
alternating evaluation depth collapses from doubly exponential to a polynomial in `n = φ.bitSize`,
specifically `k * (k * (n + 3 + n * (128 * n) ^ (2 ^ k)) + 2)` with at most `k` alternations. -/
theorem berman80_fixed_quantifiers_poly_depth (k : ℕ) (φ : PresForm) (hk : φ.qCount ≤ k) :
    schedDepth (presSchedule φ) ≤
      k * (k * (φ.bitSize + 3 + φ.bitSize * (128 * φ.bitSize) ^ (2 ^ k)) + 2) ∧
    (∀ path : List ℕ,
      traceAlts (presburgerATM (toPrenexClosed φ).matrix)
        ⟨presSchedule φ, fun _ => 0, none, []⟩ path ≤ k) := by
  set n := φ.bitSize
  have hn : 1 ≤ n := φ.bitSize_pos
  have hqn : φ.qCount ≤ n := φ.qCount_le_bitSize
  have hqlen : (toPrenexClosed φ).quants.length = φ.qCount := (toPrenexClosed_spec φ).1
  have hdepth := schedDepth_mkWidthSchedule
    (stepBitWidth φ.qCount (2 * n) (2 ^ n) (1 + φ.qCount)) 0 (toPrenexClosed φ).quants
  rw [hqlen, Nat.zero_add] at hdepth
  have hstep := stepBitWidth_le_poly φ.qCount n hn hqn
  have hpow : (128 * n) ^ (2 ^ φ.qCount) ≤ (128 * n) ^ (2 ^ k) :=
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hk)
  have hstep_k : stepBitWidth φ.qCount (2 * n) (2 ^ n) (1 + φ.qCount) ≤
      n + 3 + n * (128 * n) ^ (2 ^ k) :=
    Nat.le_trans hstep (Nat.add_le_add_left (Nat.mul_le_mul_left n hpow) _)
  constructor
  · exact Nat.le_trans hdepth
      (Nat.mul_le_mul hk (Nat.add_le_add_right (Nat.mul_le_mul hk hstep_k) 2))
  · intro path
    have h1 := presburgerATM_traceAlts_le (toPrenexClosed φ).matrix path
      ⟨presSchedule φ, fun _ => 0, none, []⟩
    have h2 : cfgRemAlts ⟨presSchedule φ, fun _ => 0, none, []⟩ ≤ (presSchedule φ).length := by
      have hle := PrenexForm.altCount_le_length ((presSchedule φ).map Prod.fst)
      simpa [cfgRemAlts] using hle
    have hlen : (presSchedule φ).length = φ.qCount := by
      suffices ∀ (stepW idx : ℕ) (qs : List Quant),
          (mkWidthSchedule stepW idx qs).length = qs.length by
        rw [presSchedule, this, hqlen]
      intro stepW idx qs
      induction qs generalizing idx with
      | nil => rfl
      | cons _ _ ih => simp [mkWidthSchedule, ih]
    omega

/-! ## Section 4: Kernel-Checked Concrete Witnesses and Sharpness -/

/-- Frobenius coin formula for `(3, 5)` in Presburger divisibility form:
`∀ z, 8 ≤ z → ∃ a, 0 ≤ a ∧ 3a ≤ z ∧ 5 ∣ (z - 3a)`. -/
def frobenius35Form : PresForm :=
  .all 0 (.imp (PresForm.le (LinTerm.ofConst 8) (LinTerm.var 0))
    (.ex 1 (.and (PresForm.le (LinTerm.ofConst 0) (LinTerm.var 1))
      (.and (PresForm.le (LinTerm.scaledVar 3 1) (LinTerm.var 0))
        (.atom (.dvd 5 ((LinTerm.var 0).sub (LinTerm.scaledVar 3 1))))))))

/-- Kernel-checked decision for `frobenius35Form`. -/
theorem decide_frobenius35Form : decidePresburger frobenius35Form = true := by decide

/-- Frobenius coin theorem for `(3, 5)` (`∀ z ≥ 8, ∃ a b : ℕ, 3a + 5b = z`) proved directly from
our kernel-checked `decidePresburger` execution on `frobenius35Form`. -/
theorem frobenius35_verified : ∀ z : ℕ, 8 ≤ z → ∃ a b : ℕ, 3 * a + 5 * b = z := by
  have h := (decidePresburger_iff_evalPres frobenius35Form).mp decide_frobenius35Form
  intro z hz
  have hspec := h (z : ℤ)
  simp only [PresForm.eval, PresForm.eval_imp, PresForm.eval_le,
    LinAtom.eval, LinTerm.eval_ofConst, LinTerm.eval_var, LinTerm.eval_scaledVar,
    LinTerm.eval_sub, updateEnv_same] at hspec
  have h8 : (8 : ℤ) ≤ (z : ℤ) := by exact_mod_cast hz
  obtain ⟨a, ha0, ha3, k, hk⟩ := hspec h8
  simp only [updateEnv_other _ (show (0 : ℕ) ≠ 1 by decide), updateEnv_same] at ha3 hk
  have hk0 : 0 ≤ k := by omega
  lift a to ℕ using ha0
  lift k to ℕ using hk0
  exact ⟨a, k, by omega⟩

/-- Sharpness counterexample for `(3, 5)` at `z = 7`: `∃ a, ∃ b, 3a + 5b = 7`. -/
def frobenius7Form : NatPresForm :=
  .ex 0 (.ex 1 (.atom (.eq ⟨0, [(0, 3), (1, 5)]⟩ (NatTerm.ofConst 7))))

/-- Kernel-checked refutation of `frobenius7Form`. -/
theorem decide_frobenius7Form : decideNatPresburger frobenius7Form = false := by decide

/-- Proof that `7` is not representable as `3a + 5b` over `ℕ`, via `decideNatPresburger`. -/
theorem frobenius7_unrepresentable : ¬∃ a b : ℕ, 3 * a + 5 * b = 7 := by
  intro ⟨a, b, hab⟩
  have htrue : frobenius7Form.eval (fun _ => 0) := by
    refine ⟨a, b, ?_⟩
    show 0 + (3 * a + (5 * b + 0)) = 7 + 0
    omega
  have hdec := (decideNatPresburger_iff_evalNatPres frobenius7Form).mpr htrue
  rw [decide_frobenius7Form] at hdec
  cases hdec

/-- Positive witness for `(3, 5)` at `z = 8`: `∃ a, ∃ b, 3a + 5b = 8`. -/
def frobenius8Form : NatPresForm :=
  .ex 0 (.ex 1 (.atom (.eq ⟨0, [(0, 3), (1, 5)]⟩ (NatTerm.ofConst 8))))

/-- Kernel-checked witness for `frobenius8Form`. -/
theorem decide_frobenius8Form : decideNatPresburger frobenius8Form = true := by decide

/-- Parity formula over `ℤ`: `∀ x, ∃ y, x = 2y ∨ x = 2y + 1`. -/
def parityForm : PresForm :=
  .all 0 (.ex 1 (.or
    (PresForm.eq (LinTerm.var 0) (LinTerm.scaledVar 2 1))
    (PresForm.eq (LinTerm.var 0) ((LinTerm.scaledVar 2 1).addConst 1))))

/-- Kernel-checked decision for `parityForm`. -/
theorem decide_parityForm : decidePresburger parityForm = true := by decide

/-- Unsolvable linear Diophantine sentence: `∃ x, 2x = 3`. -/
def twoXEqThreeForm : PresForm :=
  .ex 0 (PresForm.eq (LinTerm.scaledVar 2 0) (LinTerm.ofConst 3))

/-- Kernel-checked refutation of `twoXEqThreeForm`. -/
theorem decide_twoXEqThreeForm : decidePresburger twoXEqThreeForm = false := by decide

/-- Quantifier-alternation witness (true): `∀ x, ∃ y, x < y`. -/
def altOrderTrueForm : PresForm :=
  .all 0 (.ex 1 (PresForm.lt (LinTerm.var 0) (LinTerm.var 1)))

/-- Quantifier-alternation witness (false): `∃ y, ∀ x, x < y`. -/
def altOrderFalseForm : PresForm :=
  .ex 1 (.all 0 (PresForm.lt (LinTerm.var 0) (LinTerm.var 1)))

/-- Kernel-checked separation of `∀∃` vs. `∃∀` quantifier order in Presburger arithmetic. -/
theorem decide_altOrder_separation :
    decidePresburger altOrderTrueForm = true ∧ decidePresburger altOrderFalseForm = false := by
  decide

end PNP.Berman80AlternatingComplexityTheorem
