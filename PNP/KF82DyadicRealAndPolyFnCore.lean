/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CuttingPlanesWordArith
import PNP.PolyTimeTransducerBridge
import PNP.ImpagliazzoFiveWorldsCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ko–Friedman (1982) Core: Pure-Dyadic Reals, Clocked Complexity Classes, and Tent-Bump Embeddings

This module builds the self-contained computable-analysis and complexity-theoretic foundation for
Ker-I Ko and Harvey Friedman, *"Computational complexity of real functions"*,
*Theoretical Computer Science* **20**(3):323–352, 1982 (`doi:10.1016/s0304-3975(82)80003-0`):

1. **Concrete Clocked Word-Machine Complexity Classes (`WordProg`, `PolyWordFn`, `InP`, `InNP`,
   `InFP`, `InSharpP`, `satLang`, `sharpSat`):**
   - `WordProg` packages 1-closed programs in the pure functional `WordExpr` fragment
     (`IsCoreWordExpr`) with explicit bit-charged step budgets (`evalWordProg`), equivalent to
     both `CorePolyTimeFn` and physical clocked `BinaryMachine` transducers (`BMPolyTimeFn`).
   - Defines `InP`, `InNP`, `InFP`, and `InSharpP` directly over binary words, bridges `InP` to
     `SATCertificate.InP` and `InNP` to exact polynomial-length `PolyWordFn` verifiers, proves
     `satLang ∈ InNP` and `satLang_np_complete` (via constructive Cook–Levin), proves
     `sharpSat ∈ InSharpP`, `InP ⊆ InNP`, `InFP ⊆ InSharpP`, `FP = #P ⇒ P = NP`, and proves
     general closure of `InSharpP` under polynomial-bounded nonnegative weighted sums
     (`inSharpP_weighted_sum`).
2. **Pure-`ℤ`/`ℚ` Dyadic Reals and Polynomial-Time Real Functions (`Dyadic`, `DyadicReal`,
   `PolyTimeReal`, `PolyTimeRealFn`, `SignedPolyTimeRealFn`):**
   - Represents dyadic rationals `d = m / 2^k` as `Dyadic := { num : Int, prec : Nat }` with
     word encoding `encodeDyadic d = pairWord (encodeIntB d.num) (List.replicate d.prec true)`
     (fixed-point length `O(log |m| + k)`), avoiding real-number transcendental overhead.
   - Represents reals as dyadic Cauchy sequences `DyadicReal` with explicit modulus
     `|x(n) - x(m)| ≤ 2^{-min(n, m)}`, together with `PolyTimeReal`, `[0, 1] → [0, 1]`
     polynomial-time real functions `PolyTimeRealFn` carrying an explicit polynomial modulus of
     continuity `m(n) = modC · (n + 1)^modK`, and signed `[-1, 1]` functions `SignedPolyTimeRealFn`.
3. **Constructive Piecewise-Linear Tent-Bump Embedding Engine (`tentFnVal`, `tentApproxEval`,
   `tentRealFn`):**
   - For any polynomial-time verifier relation `R : Word → Word → Bool` with polynomial witness
     length `p(n) = cw · (n + 1)^kw`, places disjoint binary-scale bands `B_n = [2^{-(n+1)}, 2^{-n}]`
     subdivided into `2^n` input intervals `I_u = [a_u, b_u]` (width `2^{-(2n + 1)}`) and `2^{p(n)}`
     micro-tents `J_{u, w}` of height `2^{-(2n + 2)}` and exact slope `2^{p(n)}` whenever
     `R u w = true` (and `0` otherwise).
   - Proves `tentRealFn` is a `PolyTimeRealFn` with polynomial modulus `m(k) = k + p(k) + 1`,
     exact interval maximum `2^{-(2n + 2)}` iff `∃ w, R u w = true` (else `0`), and exact
     `2^m`-panel Riemann sum `|{w ∈ {0,1}^{p(n)} | R u w = true}| · 2^{-(4n + 4 + p(n))}` on `I_u`.
-/

set_option autoImplicit false

namespace PNP.KF82DyadicRealAndPolyFnCore

open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord
    sndWord_pairWord isPairWord_pairWord fstWord_length_le sndWord_length_le
    WordExpr evalExpr evalExpr_mono evalExpr_length_le IsClosed)
open PNP.HeytingFPBinaryBridge
  (IsCoreWordExpr CorePolyWitness CorePolyTimeFn BMPolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_id core_const core_comp core_pair core_fst core_snd core_fst_of core_snd_of
    core_ite core_iteBool core_eq core_consBit core_consBit_of core_headBit core_tailW
    core_tailW_of core_isNil core_isNil_of core_append core_polyBudget core_loopBits_bounded)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup)
open PNP.PolyTimeTransducerBridge
  (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_satInP inBM_P_implies_inBM_NP
    inBM_P_complement inBM_NP_cookLevin_reduction inBM_NP_of_corePolyTimeReduces)
open PNP.ImpagliazzoFiveWorldsCore
  (dropUnary dropUnary_eq core_dropUnary takeUnary takeUnary_eq core_takeUnary
    unaryLe unaryLe_eq core_unaryLe revWord revWord_eq core_revWord
    core_unaryPolyPlusOne core_unaryId core_zeroRep core_verifier_implies_inNP)
open PNP.CuttingPlanesWordArith
  (encodeNatB decodeNatB decodeNatB_nil decodeNatB_cons decodeNatB_encodeNatB
    encodeNatB_length_le isCanonNatB isCanonNatB_encodeNatB encodeNatB_decodeNatB
    trimZerosW trimZerosW_spec core_trimZerosW_of
    addNatB addNatB_spec core_addNatB_of
    subNatB subNatB_spec core_subNatB_of
    ltNatB ltNatB_iff core_ltNatB_of
    mulNatB mulNatB_spec core_mulNatB_of
    encodeIntB decodeIntB mkIntB isCanonIntB encodeIntB_spec encodeIntB_decodeIntB
    core_mkIntB_of core_negIntB_of core_addIntB_of core_subIntB_of core_mulIntB_of
    core_ltIntB_of core_leIntB_of encodeIntB_length_le
    core_notW core_orW core_revW_of core_out_bound)

/-! ## Section 1: Clocked Word Machine (`WordProg`) and Complexity Classes (`P`, `NP`, `FP`, `#P`) -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Binary decision language `Word → Bool`. -/
abbrev Lang := Word → Bool

/-- Concrete syntactic clocked word program: a 1-closed `WordExpr` in the pure functional
fragment (`IsCoreWordExpr`), compiling bijectively to clocked `BinaryMachine` transducers. -/
structure WordProg where
  -- Underlying pure functional `WordExpr` syntax tree.
  expr : WordExpr
  -- Single-input closedness certificate (`IsClosed 1`).
  closed : IsClosed 1 expr = true
  -- Membership in the pure functional `IsCoreWordExpr` fragment.
  core : IsCoreWordExpr expr = true
  deriving DecidableEq

/-- Execute a `WordProg` on input `x` with explicit bit-charged step budget `fuel`. -/
def evalWordProg (p : WordProg) (fuel : Nat) (x : Word) : Option Word :=
  (evalExpr fuel [x] p.expr).map Prod.fst

/-- Monotonicity of `evalWordProg` in the step budget. -/
theorem evalWordProg_mono {p : WordProg} {f₁ f₂ : Nat} {x out : Word}
    (hle : f₁ ≤ f₂) (h : evalWordProg p f₁ x = some out) :
    evalWordProg p f₂ x = some out := by
  unfold evalWordProg at h ⊢
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, r⟩, hev, rfl⟩
  simp [evalExpr_mono hle hev]

/-- Output length of any halting `evalWordProg` execution is bounded by `fuel + x.length`. -/
theorem evalWordProg_length_le {p : WordProg} {fuel : Nat} {x out : Word}
    (h : evalWordProg p fuel x = some out) :
    out.length ≤ fuel + x.length := by
  unfold evalWordProg at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, r⟩, hev, rfl⟩
  have hle := evalExpr_length_le hev
  dsimp only
  omega

/-- A function `f : Word → Word` is polynomial-time computable (`PolyWordFn f`) iff some
`WordProg` computes `f x` within an explicit polynomial bit-charged step bound
`c * (x.length + 1) ^ k`. -/
def PolyWordFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (c k : Nat),
    ∀ x : Word, evalWordProg p (c * (x.length + 1) ^ k) x = some (f x)

/-- Exact equivalence between `PolyWordFn` and `CorePolyTimeFn`. -/
theorem polyWordFn_iff_corePolyTimeFn (f : Word → Word) :
    PolyWordFn f ↔ CorePolyTimeFn f := by
  constructor
  · rintro ⟨p, c, k, h⟩
    refine ⟨⟨⟨p.expr, p.closed, c, k, fun x => ?_⟩, p.core⟩⟩
    have hx := h x
    unfold evalWordProg at hx
    rcases Option.map_eq_some_iff.mp hx with ⟨⟨v, r⟩, hev, hEq⟩
    exact ⟨r, hEq ▸ hev⟩
  · rintro ⟨w⟩
    refine ⟨⟨w.prog, w.closed, w.core⟩, w.coeff, w.deg, fun x => ?_⟩
    obtain ⟨r, hev⟩ := w.spec x
    simp [evalWordProg, hev]

/-- Exact equivalence between `PolyWordFn` and physical clocked `BinaryMachine` transducers. -/
theorem polyWordFn_iff_bmPolyTimeFn (f : Word → Word) :
    PolyWordFn f ↔ BMPolyTimeFn f :=
  (polyWordFn_iff_corePolyTimeFn f).trans (corePolyTimeFn_iff_bmPolyTimeFn f)

/-- Every `PolyWordFn` admits an explicit polynomial output-length bound. -/
theorem polyWordFn_length_bound {f : Word → Word} (hf : PolyWordFn f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k := by
  rcases hf with ⟨p, c, k, h⟩
  refine ⟨c + 1, max k 1, fun x => ?_⟩
  have hle := evalWordProg_length_le (h x)
  have h1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hk1 : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
    Nat.pow_le_pow_right h1 (le_max_left k 1)
  have hx1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
    simpa [Nat.pow_one] using Nat.pow_le_pow_right h1 (le_max_right k 1)
  calc (f x).length ≤ c * (x.length + 1) ^ k + x.length := hle
    _ ≤ c * (x.length + 1) ^ max k 1 + (x.length + 1) ^ max k 1 := by
        have := Nat.mul_le_mul_left c hk1; omega
    _ = (c + 1) * (x.length + 1) ^ max k 1 := by ring

/-- Concrete deterministic polynomial time (`P`) over clocked `WordProg`s. -/
def InP (L : Lang) : Prop :=
  PolyWordFn (fun x => [L x])

/-- Concrete nondeterministic polynomial time (`NP`) over clocked `BinaryMachine`s. -/
def InNP (L : Lang) : Prop :=
  UniversalMachineNKt.InBM_NP L

/-- `InP` agrees identically with `SecondOrderBoundedArith.InBM_P`. -/
theorem inP_iff_inBM_P (L : Lang) :
    InP L ↔ SecondOrderBoundedArith.InBM_P L :=
  (polyWordFn_iff_corePolyTimeFn _).trans (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- `InP` agrees identically with `SATCertificate.InP`. -/
theorem inP_iff_satInP (L : Lang) :
    InP L ↔ SATCertificate.InP L :=
  (inP_iff_inBM_P L).trans (inBM_P_iff_satInP L)

/-- Every `InP` language lies in `InNP`. -/
theorem inP_subset_inNP {L : Lang} (h : InP L) : InNP L :=
  inBM_P_implies_inBM_NP ((inP_iff_inBM_P L).mp h)

/-- Boolean conjunction in `CorePolyTimeFn`. -/
theorem core_andBool {a b : Word → Bool}
    (ha : CorePolyTimeFn (fun x => [a x])) (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x && b x]) :=
  (core_iteBool ha hb (core_const [false])).of_eq fun x => by cases a x <;> rfl

/-- Canonical `CNF-SAT` decision language (`SATCertificate.satWord`). -/
def satLang : Lang := SATCertificate.satWord

/-- `satLang` belongs unconditionally to `InNP`. -/
theorem satLang_in_np : InNP satLang :=
  UniversalMachineNKt.inBM_NP_satWord

/-- Constructive Cook–Levin NP-completeness of `satLang` under `PolyWordFn` reductions. -/
theorem satLang_np_complete {L : Lang} (hL : InNP L) :
    ∃ f : Word → Word, PolyWordFn f ∧ ∀ x : Word, L x = satLang (f x) := by
  obtain ⟨f, hf, hcorr⟩ := inBM_NP_cookLevin_reduction hL
  exact ⟨f, (polyWordFn_iff_corePolyTimeFn f).mpr hf, hcorr⟩

/-- `UniversalMachineNKt.satAssignOnInput` is decidable in `InP` via `satAssignVerifierBM`. -/
theorem satAssignOnInput_inP : InP UniversalMachineNKt.satAssignOnInput := by
  rw [inP_iff_satInP]
  refine ⟨UniversalMachineNKt.satAssignVerifierBM,
    1000 * UniversalMachineNKt.satAssignVerifierCost + 10, 3, fun z => ?_⟩
  have hev := UniversalMachineNKt.satAssignVerifierBM_eval z
  have h10 : z.length + 10 ≤ 10 * (z.length + 1) := by omega
  have hp3 : (z.length + 10) ^ 3 ≤ 1000 * (z.length + 1) ^ 3 := by
    calc (z.length + 10) ^ 3 ≤ (10 * (z.length + 1)) ^ 3 := Nat.pow_le_pow_left h10 3
      _ = 1000 * (z.length + 1) ^ 3 := by rw [Nat.mul_pow]
  have h1 : 1 ≤ (z.length + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
  have hle : 1 + (UniversalMachineNKt.satAssignVerifierCost * (z.length + 10) ^ 3 + 1) ≤
      (1000 * UniversalMachineNKt.satAssignVerifierCost + 10) * (z.length + 1) ^ 3 := by
    have hm := Nat.mul_le_mul_left UniversalMachineNKt.satAssignVerifierCost hp3
    nlinarith
  exact OptimalProofSystems.evaluate_mono_fuel hle hev

/-- `UniversalMachineNKt.isSatAssignment` is a `CorePolyTimeFn` predicate on paired `(F, y)`. -/
theorem core_isSatAssignment :
    CorePolyTimeFn (fun p => [UniversalMachineNKt.isSatAssignment (fstWord p) (sndWord p)]) := by
  have hS : CorePolyTimeFn (fun z => [UniversalMachineNKt.satAssignOnInput z]) :=
    (polyWordFn_iff_corePolyTimeFn _).mp satAssignOnInput_inP
  refine (core_comp hS (core_pair core_fst (core_pair core_snd
    (core_const (pairWord [] []))))).of_eq fun p => ?_
  have hvi : pairWord (fstWord p) (pairWord (sndWord p) (pairWord [] [])) =
      UniversalMachineNKt.verifInput (fstWord p) [] (sndWord p) [] := rfl
  rw [hvi, UniversalMachineNKt.satAssignOnInput_verifInput]

/-! ### Fixed-Width Little-Endian Bit Words and Binary Arithmetic Helpers -/

/-- Exact `m`-bit little-endian binary encoding of `j : Nat` (LSB first). -/
def bitsOfNat : Nat → Nat → Word
  | 0, _ => []
  | m + 1, j => decide (j % 2 = 1) :: bitsOfNat m (j / 2)

/-- Length of `bitsOfNat m j` is always `m`. -/
@[simp] theorem bitsOfNat_length (m j : Nat) : (bitsOfNat m j).length = m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp [bitsOfNat, ih]

/-- `decodeNatB` of any word `w` is strictly less than `2 ^ w.length`. -/
theorem decodeNatB_lt_two_pow : ∀ (w : Word), decodeNatB w < 2 ^ w.length
  | [] => by simp
  | b :: ws => by
      have ih := decodeNatB_lt_two_pow ws
      simp only [decodeNatB_cons, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `decodeNatB (bitsOfNat m j) = j % 2 ^ m`. -/
theorem decodeNatB_bitsOfNat_mod (m j : Nat) :
    decodeNatB (bitsOfNat m j) = j % 2 ^ m := by
  induction m generalizing j with
  | zero => simp [bitsOfNat, Nat.mod_one]
  | succ m ih =>
      simp only [bitsOfNat, decodeNatB_cons, ih]
      have hdiv : j % 2 ^ (m + 1) = 2 * ((j / 2) % 2 ^ m) + j % 2 := by
        have h1 := Nat.div_add_mod j 2
        have h2 := Nat.div_add_mod (j / 2) (2 ^ m)
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ']
        have hlt : 2 * ((j / 2) % 2 ^ m) + j % 2 < 2 * 2 ^ m := by
          have := Nat.mod_lt (j / 2) (Nat.pow_pos (by decide : 0 < 2) (n := m))
          have := Nat.mod_lt j (by decide : 0 < 2)
          omega
        have heq : j = 2 * 2 ^ m * (j / 2 / 2 ^ m) + (2 * ((j / 2) % 2 ^ m) + j % 2) := by
          nlinarith
        rw [hpow]
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- For `j < 2 ^ m`, `decodeNatB (bitsOfNat m j) = j`. -/
theorem decodeNatB_bitsOfNat {m j : Nat} (hj : j < 2 ^ m) :
    decodeNatB (bitsOfNat m j) = j := by
  rw [decodeNatB_bitsOfNat_mod, Nat.mod_eq_of_lt hj]

/-- `bitsOfNat w.length (decodeNatB w) = w`. -/
theorem bitsOfNat_decodeNatB (w : Word) : bitsOfNat w.length (decodeNatB w) = w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
      simp only [List.length_cons, decodeNatB_cons, bitsOfNat]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hm : (2 * decodeNatB ws) % 2 = 0 := by omega
        have hd : (2 * decodeNatB ws) / 2 = decodeNatB ws := by omega
        simp [hm, hd, ih]
      · simp only [↓reduceIte]
        have hm : (2 * decodeNatB ws + 1) % 2 = 1 := by omega
        have hd : (2 * decodeNatB ws + 1) / 2 = decodeNatB ws := by omega
        simp [hm, hd, ih]

/-- `decodeNatB` on a concatenation `a ++ b` equals `decodeNatB a + 2 ^ a.length * decodeNatB b`. -/
theorem decodeNatB_append (a b : Word) :
    decodeNatB (a ++ b) = decodeNatB a + 2 ^ a.length * decodeNatB b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.cons_append, decodeNatB_cons, ih, List.length_cons, Nat.pow_succ]
      ring

/-- `decodeNatB` of a word of `false` bits is `0`. -/
@[simp] theorem decodeNatB_replicate_false (k : Nat) :
    decodeNatB (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- `decodeNatB (w.take s) = decodeNatB w % 2 ^ s` and `decodeNatB (w.drop s) = decodeNatB w / 2 ^ s`. -/
theorem decodeNatB_take_drop (w : Word) (s : Nat) :
    decodeNatB (w.take s) = decodeNatB w % 2 ^ s ∧
    decodeNatB (w.drop s) = decodeNatB w / 2 ^ s := by
  have happ : decodeNatB w = decodeNatB (w.take s) + 2 ^ (w.take s).length * decodeNatB (w.drop s) := by
    conv_lhs => rw [← List.take_append_drop s w]
    exact decodeNatB_append _ _
  by_cases hs : s ≤ w.length
  · have hlen : (w.take s).length = s := by simp [Nat.min_eq_left hs]
    rw [hlen] at happ
    have hlt : decodeNatB (w.take s) < 2 ^ s := by
      have := decodeNatB_lt_two_pow (w.take s); rwa [hlen] at this
    have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide)
    constructor
    · rw [happ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · rw [happ, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · have hlt_w : w.length < s := Nat.lt_of_not_le hs
    have htake : w.take s = w := List.take_of_length_le (Nat.le_of_lt hlt_w)
    have hdrop : w.drop s = [] := List.drop_eq_nil_of_le (Nat.le_of_lt hlt_w)
    have hlt : decodeNatB w < 2 ^ s :=
      Nat.lt_of_lt_of_le (decodeNatB_lt_two_pow w) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlt_w))
    rw [htake, hdrop, decodeNatB_nil, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    exact ⟨rfl, rfl⟩

/-- `trimZerosW w` equals the canonical encoding `encodeNatB (decodeNatB w)`. -/
theorem trimZerosW_eq_encodeNatB (w : Word) :
    trimZerosW w = encodeNatB (decodeNatB w) := by
  have ⟨hc, hd, _⟩ := trimZerosW_spec w
  rw [← hd]
  exact (encodeNatB_decodeNatB hc).symm

/-- For every `n > 0`, `encodeNatB n` has length `L ≥ 1` with `2 ^ (L - 1) ≤ n < 2 ^ L`. -/
theorem encodeNatB_length_bounds {n : Nat} (hn : 0 < n) :
    1 ≤ (encodeNatB n).length ∧
    2 ^ ((encodeNatB n).length - 1) ≤ n ∧
    n < 2 ^ (encodeNatB n).length := by
  have hlt : n < 2 ^ (encodeNatB n).length := by
    have := decodeNatB_lt_two_pow (encodeNatB n)
    rwa [decodeNatB_encodeNatB] at this
  have hne : encodeNatB n ≠ [] := by
    intro h
    have := decodeNatB_encodeNatB n
    rw [h] at this
    simp at this
    omega
  have hpos : 1 ≤ (encodeNatB n).length := by
    cases h : encodeNatB n with
    | nil => exact False.elim (hne h)
    | cons _ _ => simp
  have hcanon : isCanonNatB (encodeNatB n) = true := isCanonNatB_encodeNatB n
  have hlast : (encodeNatB n).reverse.headD false = true := by
    unfold isCanonNatB at hcanon
    have hem : (encodeNatB n).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    simpa [hem] using hcanon
  have hsplit : (encodeNatB n).dropLast ++ [(encodeNatB n).getLast hne] = encodeNatB n :=
    List.dropLast_append_getLast hne
  have hb : (encodeNatB n).getLast hne = true := by
    rw [← hsplit, List.reverse_append, List.reverse_singleton] at hlast
    simpa using hlast
  have hdec := decodeNatB_encodeNatB n
  rw [← hsplit, hb, decodeNatB_append] at hdec
  have hlen : (encodeNatB n).length = (encodeNatB n).dropLast.length + 1 := by
    conv_lhs => rw [← hsplit]
    simp
  refine ⟨hpos, ?_, hlt⟩
  rw [hlen, Nat.add_sub_cancel]
  simp only [decodeNatB_cons, decodeNatB_nil, ↓reduceIte, Nat.mul_zero, Nat.zero_add,
    Nat.mul_one] at hdec
  omega

/-- Canonical little-endian encoding of `2 ^ s`: `s` zeros followed by `[true]`. -/
def pow2NatB (s : Nat) : Word :=
  List.replicate s false ++ [true]

/-- `decodeNatB (pow2NatB s) = 2 ^ s`. -/
@[simp] theorem decodeNatB_pow2NatB (s : Nat) : decodeNatB (pow2NatB s) = 2 ^ s := by
  simp [pow2NatB, decodeNatB_append]

/-- `pow2NatB s = encodeNatB (2 ^ s)`. -/
theorem pow2NatB_eq_encodeNatB (s : Nat) : pow2NatB s = encodeNatB (2 ^ s) := by
  have hc : isCanonNatB (pow2NatB s) = true := by
    simp [isCanonNatB, pow2NatB]
  rw [← decodeNatB_pow2NatB s]
  exact (encodeNatB_decodeNatB hc).symm

/-- `CorePolyTimeFn` closure for `pow2NatB (f u).length`. -/
theorem core_pow2NatB_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => pow2NatB (f u).length) :=
  (core_append (core_zeroRep hf) (core_const [true])).of_eq fun _ => rfl

/-- Exact bit-word sentinel stripper: trims trailing `false` bits and drops the trailing `true`. -/
def stripSentinel (w : Word) : Word :=
  (trimZerosW w).reverse.tail.reverse

/-- `CorePolyTimeFn` closure for `stripSentinel`. -/
theorem core_stripSentinel_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => stripSentinel (f x)) :=
  core_revW_of (core_tailW_of (core_revW_of (core_trimZerosW_of hf)))

/-- `trimZerosW (y ++ [true] ++ List.replicate k false) = y ++ [true]`. -/
theorem trimZerosW_sentinel (y : Word) (k : Nat) :
    trimZerosW (y ++ [true] ++ List.replicate k false) = y ++ [true] := by
  have hdec : decodeNatB (y ++ [true] ++ List.replicate k false) = decodeNatB (y ++ [true]) := by
    rw [decodeNatB_append, decodeNatB_replicate_false, Nat.mul_zero, Nat.add_zero]
  have hc : isCanonNatB (y ++ [true]) = true := by simp [isCanonNatB]
  rw [trimZerosW_eq_encodeNatB, hdec]
  exact encodeNatB_decodeNatB hc

/-- `stripSentinel (y ++ [true] ++ List.replicate k false) = y`. -/
theorem stripSentinel_sentinel (y : Word) (k : Nat) :
    stripSentinel (y ++ [true] ++ List.replicate k false) = y := by
  unfold stripSentinel
  rw [trimZerosW_sentinel, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.tail_cons, List.reverse_reverse]

/-- Exact verifier characterization of `InNP` via `PolyWordFn` verifiers and exact polynomial
witness lengths `cw * (x.length + 1) ^ kw`. -/
theorem inNP_iff_poly_verifier (L : Lang) :
    InNP L ↔
      ∃ (ver : Word → Word → Bool) (cw kw : Nat),
        PolyWordFn (fun p => [ver (fstWord p) (sndWord p)]) ∧
        ∀ x : Word, L x = true ↔
          ∃ w : Word, w.length = cw * (x.length + 1) ^ kw ∧ ver x w = true := by
  constructor
  · intro hL
    obtain ⟨f, hf, hcorr⟩ := inBM_NP_cookLevin_reduction hL
    obtain ⟨Cf, Df, _, hCf⟩ := core_out_bound hf
    let ver : Word → Word → Bool := fun x w =>
      !(trimZerosW w).isEmpty && UniversalMachineNKt.isSatAssignment (f x) (stripSentinel w)
    have hver : CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]) :=
      core_andBool (core_notW (core_isNil_of (core_trimZerosW_of core_snd)))
        ((core_comp core_isSatAssignment (core_pair (core_comp hf core_fst)
          (core_stripSentinel_of core_snd))).of_eq fun p => by
          rw [fstWord_pairWord, sndWord_pairWord])
    refine ⟨ver, Cf + 1, Df, (polyWordFn_iff_corePolyTimeFn _).mpr hver, fun x => ?_⟩
    rw [hcorr x]
    have h1 : 1 ≤ (x.length + 1) ^ Df := Nat.one_le_pow Df _ (Nat.succ_pos _)
    have hfx_le : (f x).length + 1 ≤ (Cf + 1) * (x.length + 1) ^ Df := by
      have := hCf x; nlinarith
    constructor
    · intro hsat
      rcases hd : SATCertificate.decodeFormula (f x) with _ | ⟨n, φ⟩
      · simp [SATCertificate.satWord, hd] at hsat
      · have hF := SATCertificate.decodeFormula_sound hd
        have hsat_enc : SATCertificate.satWord (SATCertificate.encodeFormula φ) = true := hF ▸ hsat
        obtain ⟨α, hα⟩ := (SATCertificate.satWord_encodeFormula_iff φ).mp hsat_enc
        let y : Word := List.ofFn α
        have hy_len : y.length = n := List.length_ofFn
        have hn_le : n ≤ (f x).length := by
          rw [hF, SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]
          omega
        let pad := (Cf + 1) * (x.length + 1) ^ Df - (n + 1)
        refine ⟨y ++ [true] ++ List.replicate pad false, ?_, ?_⟩
        · simp [hy_len, pad]; omega
        · dsimp only [ver]
          rw [trimZerosW_sentinel, stripSentinel_sentinel]
          have hne : (y ++ [true]).isEmpty = false := by simp
          rw [hne, Bool.not_false, Bool.true_and]
          refine (UniversalMachineNKt.isSatAssignment_eq_true_iff _ _).mpr ⟨n, φ, hF, hy_len, ?_⟩
          have hev : (fun i : Fin n => y.getD i.val false) = α := by
            funext i
            rw [List.getD_eq_getElem _ _ (by omega)]
            simp [y]
          rwa [hev]
    · rintro ⟨w, _, hw⟩
      dsimp only [ver] at hw
      simp only [Bool.and_eq_true] at hw
      exact UniversalMachineNKt.satWord_eq_true_of_isSatAssignment hw.2
  · rintro ⟨ver, cw, kw, hverP, hspec⟩
    have hver : CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]) :=
      (polyWordFn_iff_corePolyTimeFn _).mp hverP
    let pad (x : Word) : Word := pairWord x (List.replicate (cw * (x.length + 1) ^ kw) true)
    have hpad : CorePolyTimeFn pad :=
      core_pair core_id (core_unaryPolyPlusOne cw kw core_id)
    let verPad (z w : Word) : Bool := ver (fstWord z) (takeUnary (sndWord z) w)
    have hverPad : CorePolyTimeFn (fun p => [verPad (fstWord p) (sndWord p)]) :=
      (core_comp hver (core_pair (core_fst_of core_fst)
        (core_takeUnary (core_snd_of core_fst) core_snd))).of_eq fun p => by
        dsimp only [verPad]; rw [fstWord_pairWord, sndWord_pairWord]
    let Lpad : Lang := fun z =>
      (wordsOfLen (z.length + 1)).any (fun w => verPad z w)
    have hLpad_spec : ∀ z : Word, Lpad z = true ↔
        ∃ w : Word, w.length = z.length + 1 ∧ verPad z w = true := by
      intro z
      simp only [Lpad, List.any_eq_true, mem_wordsOfLen_iff]
    have hLpad_NP : InNP Lpad := core_verifier_implies_inNP verPad hverPad hLpad_spec
    refine inBM_NP_of_corePolyTimeReduces pad hpad (fun x => ?_) hLpad_NP
    apply Bool.eq_iff_iff.mpr
    rw [hspec x, hLpad_spec (pad x)]
    have hplen : cw * (x.length + 1) ^ kw ≤ (pad x).length + 1 := by
      simp [pad, pairWord_length]; omega
    constructor
    · rintro ⟨w, hw, hv⟩
      refine ⟨w ++ List.replicate ((pad x).length + 1 - w.length) false, ?_, ?_⟩
      · simp [hw]; omega
      · dsimp only [verPad, pad]
        rw [fstWord_pairWord, sndWord_pairWord, takeUnary_eq, List.length_replicate, ← hw,
          List.take_left]
        exact hv
    · rintro ⟨w, hw, hv⟩
      dsimp only [verPad, pad] at hv
      rw [fstWord_pairWord, sndWord_pairWord, takeUnary_eq, List.length_replicate] at hv
      refine ⟨w.take (cw * (x.length + 1) ^ kw), ?_, hv⟩
      simp [Nat.min_eq_left (by omega : cw * (x.length + 1) ^ kw ≤ w.length)]

/-! ### Function Classes `InFP` and `InSharpP`, `#SAT`, and Weighted-Sum Closure -/

/-- Concrete polynomial-time natural-number function class (`FP`): `g : Word → Nat` belongs to
`InFP` iff `x ↦ encodeNatB (g x)` is computable by a clocked `WordProg` in polynomial time. -/
def InFP (g : Word → Nat) : Prop :=
  PolyWordFn (fun x => encodeNatB (g x))

/-- Concrete counting class `#P` (`InSharpP`): `g : Word → Nat` belongs to `InSharpP` iff there
exist polynomial witness-length parameters `cw kw` and a `PolyWordFn` verifier `ver` such that
`g x = |{w ∈ {0,1}^{cw · (|x| + 1)^kw} | ver x w = true}|` for all `x`. -/
def InSharpP (g : Word → Nat) : Prop :=
  ∃ (ver : Word → Word → Bool) (cw kw : Nat),
    PolyWordFn (fun p => [ver (fstWord p) (sndWord p)]) ∧
    ∀ x : Word,
      g x = ((wordsOfLen (cw * (x.length + 1) ^ kw)).filter (fun w => ver x w)).length

/-- Exact cardinality of `{w ∈ wordsOfLen m | decodeNatB w < k}` equals `min k (2 ^ m)`. -/
theorem filter_wordsOfLen_decodeNatB_lt (m k : Nat) :
    ((wordsOfLen m).filter (fun w => decide (decodeNatB w < k))).length = min k (2 ^ m) := by
  have hbij : ((wordsOfLen m).filter (fun w => decide (decodeNatB w < k))).length =
      ((List.range (2 ^ m)).filter (fun j => decide (j < k))).length := by
    have hnd1 : ((wordsOfLen m).filter (fun w => decide (decodeNatB w < k))).Nodup :=
      (wordsOfLen_nodup m).filter _
    have hnd2 : ((List.range (2 ^ m)).filter (fun j => decide (j < k))).Nodup :=
      List.nodup_range.filter _
    have hle1 : ((wordsOfLen m).filter (fun w => decide (decodeNatB w < k))).length ≤
        ((List.range (2 ^ m)).filter (fun j => decide (j < k))).length := by
      have hsub : ((wordsOfLen m).filter (fun w => decide (decodeNatB w < k))).map decodeNatB ⊆
          (List.range (2 ^ m)).filter (fun j => decide (j < k)) := by
        intro j hj
        rcases List.mem_map.mp hj with ⟨w, hw, rfl⟩
        rw [List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq] at hw
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hw.1 ▸ decodeNatB_lt_two_pow w, hw.2⟩
      have hinj : (((wordsOfLen m).filter (fun w => decide (decodeNatB w < k))).map decodeNatB).Nodup := by
        refine List.Nodup.map_on (fun w₁ hw₁ w₂ hw₂ heq => ?_) hnd1
        rw [List.mem_filter, mem_wordsOfLen_iff] at hw₁ hw₂
        have h1 := bitsOfNat_decodeNatB w₁
        have h2 := bitsOfNat_decodeNatB w₂
        rw [hw₁.1] at h1; rw [hw₂.1] at h2
        rw [← h1, ← h2, heq]
      calc ((wordsOfLen m).filter (fun w => decide (decodeNatB w < k))).length
          = (((wordsOfLen m).filter (fun w => decide (decodeNatB w < k))).map decodeNatB).length :=
            (List.length_map _).symm
        _ ≤ ((List.range (2 ^ m)).filter (fun j => decide (j < k))).length :=
            hinj.length_le_of_subset hsub
    have hle2 : ((List.range (2 ^ m)).filter (fun j => decide (j < k))).length ≤
        ((wordsOfLen m).filter (fun w => decide (decodeNatB w < k))).length := by
      have hsub : ((List.range (2 ^ m)).filter (fun j => decide (j < k))).map (bitsOfNat m) ⊆
          (wordsOfLen m).filter (fun w => decide (decodeNatB w < k)) := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        rw [List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq]
        exact ⟨bitsOfNat_length m j, by rw [decodeNatB_bitsOfNat hj.1]; exact hj.2⟩
      have hinj : (((List.range (2 ^ m)).filter (fun j => decide (j < k))).map (bitsOfNat m)).Nodup := by
        refine List.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ heq => ?_) hnd2
        rw [List.mem_filter, List.mem_range] at hj₁ hj₂
        have := congrArg decodeNatB heq
        rwa [decodeNatB_bitsOfNat hj₁.1, decodeNatB_bitsOfNat hj₂.1] at this
      calc ((List.range (2 ^ m)).filter (fun j => decide (j < k))).length
          = (((List.range (2 ^ m)).filter (fun j => decide (j < k))).map (bitsOfNat m)).length :=
            (List.length_map _).symm
        _ ≤ ((wordsOfLen m).filter (fun w => decide (decodeNatB w < k))).length :=
            hinj.length_le_of_subset hsub
    omega
  rw [hbij]
  have hrange : ∀ N : Nat, ((List.range N).filter (fun j => decide (j < k))).length = min k N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        by_cases h : N < k
        · simp [h]; omega
        · simp [h]; omega
  exact hrange (2 ^ m)

/-- Every `InFP` function belongs to `InSharpP` (`FP ⊆ #P`). -/
theorem inFP_subset_inSharpP {g : Word → Nat} (hg : InFP g) : InSharpP g := by
  have hgC : CorePolyTimeFn (fun x => encodeNatB (g x)) := (polyWordFn_iff_corePolyTimeFn _).mp hg
  obtain ⟨C, D, _, hlen⟩ := core_out_bound hgC
  let ver : Word → Word → Bool := fun x w => ltNatB w (encodeNatB (g x))
  have hver : CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]) :=
    core_ltNatB_of core_snd (core_comp hgC core_fst)
  refine ⟨ver, C, D, (polyWordFn_iff_corePolyTimeFn _).mpr hver, fun x => ?_⟩
  have hgx_lt : g x < 2 ^ (C * (x.length + 1) ^ D) := by
    have h1 := decodeNatB_lt_two_pow (encodeNatB (g x))
    rw [decodeNatB_encodeNatB] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (hlen x))
  have hfilt : (wordsOfLen (C * (x.length + 1) ^ D)).filter (fun w => ver x w) =
      (wordsOfLen (C * (x.length + 1) ^ D)).filter (fun w => decide (decodeNatB w < g x)) := by
    congr 1; funext w
    apply Bool.eq_iff_iff.mpr
    dsimp only [ver]
    rw [ltNatB_iff, decodeNatB_encodeNatB, decide_eq_true_eq]
  rw [hfilt, filter_wordsOfLen_decodeNatB_lt, Nat.min_eq_left (Nat.le_of_lt hgx_lt)]

/-- Canonical `#SAT` counting function: number of satisfying assignments of an encoded formula `F`. -/
def sharpSat (F : Word) : Nat :=
  ((wordsOfLen (F.length + 1)).filter fun w =>
    !(trimZerosW w).isEmpty && UniversalMachineNKt.isSatAssignment F (stripSentinel w)).length

/-- `sharpSat` belongs unconditionally to `InSharpP`. -/
theorem sharpSat_in_sharpP : InSharpP sharpSat := by
  let ver : Word → Word → Bool := fun F w =>
    !(trimZerosW w).isEmpty && UniversalMachineNKt.isSatAssignment F (stripSentinel w)
  have hver : CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]) :=
    core_andBool (core_notW (core_isNil_of (core_trimZerosW_of core_snd)))
      ((core_comp core_isSatAssignment (core_pair core_fst (core_stripSentinel_of core_snd))).of_eq
        fun p => by rw [fstWord_pairWord, sndWord_pairWord])
  refine ⟨ver, 1, 1, (polyWordFn_iff_corePolyTimeFn _).mpr hver, fun F => ?_⟩
  simp [sharpSat, ver]

/-- `sharpSat F > 0 ↔ satLang F = true`. -/
theorem sharpSat_pos_iff_satLang (F : Word) : 0 < sharpSat F ↔ satLang F = true := by
  unfold sharpSat
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨w, hw⟩
    rw [List.mem_filter, Bool.and_eq_true] at hw
    exact UniversalMachineNKt.satWord_eq_true_of_isSatAssignment hw.2.2
  · intro hsat
    rcases hd : SATCertificate.decodeFormula F with _ | ⟨n, φ⟩
    · simp [satLang, SATCertificate.satWord, hd] at hsat
    · have hF := SATCertificate.decodeFormula_sound hd
      have hsat_enc : SATCertificate.satWord (SATCertificate.encodeFormula φ) = true := hF ▸ hsat
      obtain ⟨α, hα⟩ := (SATCertificate.satWord_encodeFormula_iff φ).mp hsat_enc
      let y : Word := List.ofFn α
      have hy_len : y.length = n := List.length_ofFn
      have hn_le : n ≤ F.length := by
        rw [hF, SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]
        omega
      refine ⟨y ++ [true] ++ List.replicate (F.length - n) false, ?_⟩
      rw [List.mem_filter, mem_wordsOfLen_iff, trimZerosW_sentinel, stripSentinel_sentinel]
      refine ⟨by simp [hy_len]; omega, ?_⟩
      have hne : (y ++ [true]).isEmpty = false := by simp
      rw [hne, Bool.not_false, Bool.true_and]
      refine (UniversalMachineNKt.isSatAssignment_eq_true_iff _ _).mpr ⟨n, φ, hF, hy_len, ?_⟩
      have hev : (fun i : Fin n => y.getD i.val false) = α := by
        funext i; rw [List.getD_eq_getElem _ _ (by omega)]; simp [y]
      rwa [hev]

/-- `FP = #P` implies `P = NP`. -/
theorem fp_eq_sharpP_implies_p_eq_np
    (hFP : ∀ g : Word → Nat, InSharpP g → InFP g) :
    ∀ L : Lang, InNP L → InP L := by
  intro L hL
  obtain ⟨ver, cw, kw, hver, hspec⟩ := (inNP_iff_poly_verifier L).mp hL
  let g : Word → Nat := fun x =>
    ((wordsOfLen (cw * (x.length + 1) ^ kw)).filter (fun w => ver x w)).length
  have hg_sharp : InSharpP g := ⟨ver, cw, kw, hver, fun _ => rfl⟩
  have hg_fp : CorePolyTimeFn (fun x => encodeNatB (g x)) :=
    (polyWordFn_iff_corePolyTimeFn _).mp (hFP g hg_sharp)
  refine (polyWordFn_iff_corePolyTimeFn _).mpr ((core_notW (core_isNil_of hg_fp)).of_eq fun x => ?_)
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [hspec x, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · intro hne
    have hpos : 0 < g x := by
      cases hg0 : g x with
      | zero => rw [hg0] at hne; exact False.elim (hne (by simp [encodeNatB]))
      | succ _ => exact Nat.succ_pos _
    obtain ⟨w, hw⟩ := List.length_pos_iff_exists_mem.mp hpos
    rw [List.mem_filter, mem_wordsOfLen_iff] at hw
    exact ⟨w, hw.1, hw.2⟩
  · rintro ⟨w, hw, hv⟩
    have hmem : w ∈ (wordsOfLen (cw * (x.length + 1) ^ kw)).filter (fun w => ver x w) := by
      rw [List.mem_filter, mem_wordsOfLen_iff]; exact ⟨hw, hv⟩
    have hpos : 0 < g x := List.length_pos_iff_exists_mem.mpr ⟨w, hmem⟩
    intro heq
    have hd := decodeNatB_encodeNatB (g x)
    rw [heq] at hd
    simp at hd
    omega

/-- Exact factorization of `wordsOfLen (m + q)` into prefix/suffix concatenations. -/
theorem wordsOfLen_add (m q : Nat) :
    wordsOfLen (m + q) = (wordsOfLen m).flatMap (fun w => (wordsOfLen q).map (w ++ ·)) := by
  induction m with
  | zero => simp [wordsOfLen]
  | succ m ih =>
      rw [Nat.succ_add]
      simp only [wordsOfLen, ih, List.map_flatMap, List.flatMap_append, List.flatMap_map,
        List.map_map, Function.comp_def, List.cons_append]

/-- Counting lemma over `wordsOfLen (m + q)` split at `m`: equals the sum over `w ∈ wordsOfLen m`
of the counts over `r ∈ wordsOfLen q`. -/
theorem wordsOfLen_add_count (m q : Nat) (P : Word → Word → Bool) :
    ((wordsOfLen (m + q)).filter (fun u => P (u.take m) (u.drop m))).length =
    ((wordsOfLen m).map fun w => ((wordsOfLen q).filter (fun r => P w r)).length).sum := by
  rw [wordsOfLen_add, List.filter_flatMap, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  have hlen : w.length = m := (mem_wordsOfLen_iff m w).mp hw
  rw [List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun r _ => ?_
  simp only [Function.comp_def]
  rw [← hlen, List.take_left, List.drop_left]

/-- Exact sum bijection between `wordsOfLen m` and `List.range (2 ^ m)` via `decodeNatB`. -/
theorem sum_wordsOfLen_eq_sum_range (m : Nat) (f : Nat → Nat) :
    ((wordsOfLen m).map (fun w => f (decodeNatB w))).sum =
    ((List.range (2 ^ m)).map f).sum := by
  induction m generalizing f with
  | zero => simp [wordsOfLen]
  | succ m ih =>
      simp only [wordsOfLen, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        decodeNatB_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih (fun j => f (2 * j)), ih (fun j => f (2 * j + 1))]
      have hsplit : ∀ N : Nat,
          ((List.range N).map (fun j => f (2 * j))).sum +
          ((List.range N).map (fun j => f (2 * j + 1))).sum =
          ((List.range (2 * N)).map f).sum := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
            rw [List.range_succ, List.map_append, List.sum_append,
              List.map_append, List.sum_append,
              show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
              List.range_succ, List.map_append, List.sum_append,
              List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            omega
      rw [Nat.pow_succ']
      exact hsplit (2 ^ m)

/-- Exact rational sum bijection between `wordsOfLen m` and `List.range (2 ^ m)` via `decodeNatB`. -/
theorem sum_wordsOfLen_eq_sum_range_rat (m : Nat) (f : Nat → ℚ) :
    ((wordsOfLen m).map (fun w => f (decodeNatB w))).sum =
    ((List.range (2 ^ m)).map f).sum := by
  induction m generalizing f with
  | zero => simp [wordsOfLen]
  | succ m ih =>
      simp only [wordsOfLen, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        decodeNatB_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih (fun j => f (2 * j)), ih (fun j => f (2 * j + 1))]
      have hsplit : ∀ N : Nat,
          ((List.range N).map (fun j => f (2 * j))).sum +
          ((List.range N).map (fun j => f (2 * j + 1))).sum =
          ((List.range (2 * N)).map f).sum := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
            rw [List.range_succ, List.map_append, List.sum_append,
              List.map_append, List.sum_append,
              show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
              List.range_succ, List.map_append, List.sum_append,
              List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            linarith
      rw [Nat.pow_succ']
      exact hsplit (2 ^ m)

/-- General weighted-sum closure of `InSharpP`: if `val : Word → Word → Nat` is computable in
`PolyWordFn` with `val x w ≤ 2 ^ (q x)` for a `CorePolyTimeFn`-unary-computable `q`, and
`m x` is `CorePolyTimeFn`-unary-computable with `m x + q x ≤ C * (|x| + 1) ^ K`, then
`x ↦ ∑_{w ∈ wordsOfLen (m x)} val x w` lies in `InSharpP`. -/
theorem inSharpP_weighted_sum
    (val : Word → Word → Nat) (m q : Word → Nat) (C K : Nat)
    (hval : PolyWordFn (fun p => encodeNatB (val (fstWord p) (sndWord p))))
    (hm : CorePolyTimeFn (fun x => List.replicate (m x) true))
    (hq : CorePolyTimeFn (fun x => List.replicate (q x) true))
    (hbound : ∀ x w, w.length = m x → val x w ≤ 2 ^ (q x))
    (hsum_len : ∀ x, m x + q x ≤ C * (x.length + 1) ^ K) :
    InSharpP (fun x => ((wordsOfLen (m x)).map (fun w => val x w)).sum) := by
  have hvalC : CorePolyTimeFn (fun p => encodeNatB (val (fstWord p) (sndWord p))) :=
    (polyWordFn_iff_corePolyTimeFn _).mp hval
  let ver : Word → Word → Bool := fun x u =>
    let w := takeUnary (List.replicate (m x) true) u
    let rest := dropUnary (List.replicate (m x) true) u
    let r := takeUnary (List.replicate (q x) true) rest
    let tail := dropUnary (List.replicate (q x) true) rest
    (trimZerosW tail).isEmpty && ltNatB r (encodeNatB (val x w))
  have hwFn : CorePolyTimeFn (fun p => takeUnary (List.replicate (m (fstWord p)) true) (sndWord p)) :=
    core_takeUnary (core_comp hm core_fst) core_snd
  have hrestFn : CorePolyTimeFn (fun p => dropUnary (List.replicate (m (fstWord p)) true) (sndWord p)) :=
    core_dropUnary (core_comp hm core_fst) core_snd
  have hrFn : CorePolyTimeFn (fun p =>
      takeUnary (List.replicate (q (fstWord p)) true)
        (dropUnary (List.replicate (m (fstWord p)) true) (sndWord p))) :=
    core_takeUnary (core_comp hq core_fst) hrestFn
  have htailFn : CorePolyTimeFn (fun p =>
      dropUnary (List.replicate (q (fstWord p)) true)
        (dropUnary (List.replicate (m (fstWord p)) true) (sndWord p))) :=
    core_dropUnary (core_comp hq core_fst) hrestFn
  have hver : CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]) :=
    core_andBool (core_isNil_of (core_trimZerosW_of htailFn))
      (core_ltNatB_of hrFn ((core_comp hvalC (core_pair core_fst hwFn)).of_eq fun p => by
        rw [fstWord_pairWord, sndWord_pairWord]))
  refine ⟨ver, C, K, (polyWordFn_iff_corePolyTimeFn _).mpr hver, fun x => ?_⟩
  set M := C * (x.length + 1) ^ K
  set pad := M - (m x + q x)
  have hM : M = (m x + q x) + pad := by have := hsum_len x; omega
  rw [hM]
  have houter := wordsOfLen_add_count (m x + q x) pad (fun a b =>
    (trimZerosW b).isEmpty && ltNatB (a.drop (m x)) (encodeNatB (val x (a.take (m x)))))
  have hfilt_eq :
      (wordsOfLen ((m x + q x) + pad)).filter (fun u => ver x u) =
      (wordsOfLen ((m x + q x) + pad)).filter (fun u =>
        (trimZerosW (u.drop (m x + q x))).isEmpty &&
        ltNatB ((u.take (m x + q x)).drop (m x)) (encodeNatB (val x ((u.take (m x + q x)).take (m x))))) := by
    refine List.filter_congr fun u hu => ?_
    have hulen : u.length = (m x + q x) + pad := (mem_wordsOfLen_iff _ _).mp hu
    dsimp only [ver]
    rw [takeUnary_eq, dropUnary_eq, takeUnary_eq, dropUnary_eq,
      List.length_replicate, List.length_replicate, List.drop_drop]
    have h1 : (u.take (m x + q x)).take (m x) = u.take (m x) := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    have h2 : (u.take (m x + q x)).drop (m x) = (u.drop (m x)).take (q x) := by
      rw [List.drop_take]
      congr 1; omega
    rw [h1, h2]
  rw [hfilt_eq, houter]
  -- For every `a ∈ wordsOfLen (m x + q x)`, there is exactly ONE `b ∈ wordsOfLen pad` with `trimZerosW b = []`
  -- (namely `List.replicate pad false`).
  have hpad_one : ∀ c : Bool,
      ((wordsOfLen pad).filter (fun b => (trimZerosW b).isEmpty && c)).length = if c then 1 else 0 := by
    intro c
    cases c
    · simp
    · simp only [Bool.and_true, ↓reduceIte]
      have hiff : ∀ b, (trimZerosW b).isEmpty = true ↔ decodeNatB b = 0 := by
        intro b
        rw [List.isEmpty_iff, trimZerosW_eq_encodeNatB]
        constructor
        · intro h; have := decodeNatB_encodeNatB (decodeNatB b); rw [h] at this; exact this.symm
        · intro h; rw [h]; simp [encodeNatB]
      have hf : (wordsOfLen pad).filter (fun b => (trimZerosW b).isEmpty) =
          (wordsOfLen pad).filter (fun b => decide (decodeNatB b < 1)) := by
        congr 1; funext b; apply Bool.eq_iff_iff.mpr
        rw [hiff, decide_eq_true_eq]; omega
      rw [hf, filter_wordsOfLen_decodeNatB_lt]
      have h1 : 1 ≤ 2 ^ pad := Nat.one_le_pow _ _ (by decide)
      exact Nat.min_eq_left h1
  have hsum_step :
      ((wordsOfLen (m x + q x)).map fun a =>
        ((wordsOfLen pad).filter (fun b =>
          (trimZerosW b).isEmpty &&
          ltNatB (a.drop (m x)) (encodeNatB (val x (a.take (m x)))))).length).sum =
      ((wordsOfLen (m x + q x)).filter (fun a =>
        ltNatB (a.drop (m x)) (encodeNatB (val x (a.take (m x)))))).length := by
    have hmap :
        ((wordsOfLen (m x + q x)).map fun a =>
          ((wordsOfLen pad).filter (fun b =>
            (trimZerosW b).isEmpty &&
            ltNatB (a.drop (m x)) (encodeNatB (val x (a.take (m x)))))).length) =
        ((wordsOfLen (m x + q x)).map fun a =>
          if ltNatB (a.drop (m x)) (encodeNatB (val x (a.take (m x)))) then 1 else 0) :=
      List.map_congr_left fun a _ => hpad_one _
    rw [hmap]
    clear hmap
    induction (wordsOfLen (m x + q x)) with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
        cases ltNatB (a.drop (m x)) (encodeNatB (val x (a.take (m x)))) <;> simp [Nat.add_comm]
  rw [hsum_step]
  have hinner := wordsOfLen_add_count (m x) (q x) (fun w r => ltNatB r (encodeNatB (val x w)))
  rw [hinner]
  dsimp only
  congr 1
  refine List.map_congr_left fun w hw => ?_
  have hwlen : w.length = m x := (mem_wordsOfLen_iff _ _).mp hw
  have hf : (wordsOfLen (q x)).filter (fun r => ltNatB r (encodeNatB (val x w))) =
      (wordsOfLen (q x)).filter (fun r => decide (decodeNatB r < val x w)) := by
    congr 1; funext r; apply Bool.eq_iff_iff.mpr
    rw [ltNatB_iff, decodeNatB_encodeNatB, decide_eq_true_eq]
  rw [hf, filter_wordsOfLen_decodeNatB_lt, Nat.min_eq_left (hbound x w hwlen)]

/-! ## Section 2: Pure-`ℤ`/`ℚ` Dyadic Rationals, Cauchy Reals, and Polynomial-Time Real Functions -/

/-- Exact dyadic rational `d = num / 2 ^ prec`. -/
structure Dyadic where
  -- Signed integer numerator.
  num : Int
  -- Nonnegative binary fractional precision `prec` (denominator `2 ^ prec`).
  prec : Nat
  deriving DecidableEq, Repr

/-- Exact rational value of a dyadic number `d = d.num / 2 ^ d.prec`. -/
def Dyadic.toRat (d : Dyadic) : ℚ :=
  (d.num : ℚ) / ((2 : ℚ) ^ d.prec)

/-- Dyadic zero `0 / 2^0`. -/
def Dyadic.zero : Dyadic := ⟨0, 0⟩

/-- Dyadic one `1 / 2^0`. -/
def Dyadic.one : Dyadic := ⟨1, 0⟩

/-- Dyadic one-half `1 / 2^1`. -/
def Dyadic.half : Dyadic := ⟨1, 1⟩

/-- Nonnegative dyadic `j / 2^m`. -/
def Dyadic.ofNatPow2 (j m : Nat) : Dyadic := ⟨(j : Int), m⟩

/-- Negation of a dyadic rational. -/
def Dyadic.neg (d : Dyadic) : Dyadic := ⟨-d.num, d.prec⟩

/-- Exact sum of two dyadic rationals at common precision `max d₁.prec d₂.prec`. -/
def Dyadic.add (d₁ d₂ : Dyadic) : Dyadic :=
  if d₁.prec ≤ d₂.prec then
    ⟨d₁.num * ((2 : Int) ^ (d₂.prec - d₁.prec)) + d₂.num, d₂.prec⟩
  else
    ⟨d₁.num + d₂.num * ((2 : Int) ^ (d₁.prec - d₂.prec)), d₁.prec⟩

/-- Exact difference of two dyadic rationals. -/
def Dyadic.sub (d₁ d₂ : Dyadic) : Dyadic := d₁.add d₂.neg

/-- Exact product of two dyadic rationals. -/
def Dyadic.mul (d₁ d₂ : Dyadic) : Dyadic := ⟨d₁.num * d₂.num, d₁.prec + d₂.prec⟩

/-- Exact midpoint `(d₁ + d₂) / 2` of two dyadic rationals. -/
def Dyadic.midpoint (d₁ d₂ : Dyadic) : Dyadic :=
  let s := d₁.add d₂
  ⟨s.num, s.prec + 1⟩

/-- Exact absolute value of a dyadic rational. -/
def Dyadic.abs (d : Dyadic) : Dyadic := ⟨(d.num.natAbs : Int), d.prec⟩

/-- Positivity of `(2 : ℚ) ^ k`. -/
theorem two_pow_rat_pos (k : Nat) : (0 : ℚ) < (2 : ℚ) ^ k :=
  pow_pos (by norm_num : (0 : ℚ) < 2) k

/-- Nonzero lemma for `(2 : ℚ) ^ k`. -/
theorem two_pow_rat_ne_zero (k : Nat) : ((2 : ℚ) ^ k) ≠ 0 :=
  ne_of_gt (two_pow_rat_pos k)

/-- `Dyadic.zero.toRat = 0`. -/
@[simp] theorem Dyadic.toRat_zero : Dyadic.zero.toRat = 0 := by simp [Dyadic.toRat, Dyadic.zero]

/-- `Dyadic.one.toRat = 1`. -/
@[simp] theorem Dyadic.toRat_one : Dyadic.one.toRat = 1 := by simp [Dyadic.toRat, Dyadic.one]

/-- `Dyadic.half.toRat = 1 / 2`. -/
@[simp] theorem Dyadic.toRat_half : Dyadic.half.toRat = 1 / 2 := by simp [Dyadic.toRat, Dyadic.half]

/-- `Dyadic.toRat` of `ofNatPow2 j m`. -/
@[simp] theorem Dyadic.toRat_ofNatPow2 (j m : Nat) :
    (Dyadic.ofNatPow2 j m).toRat = (j : ℚ) / (2 : ℚ) ^ m := by
  simp [Dyadic.toRat, Dyadic.ofNatPow2]

/-- `Dyadic.toRat` preserves negation. -/
@[simp] theorem Dyadic.toRat_neg (d : Dyadic) : d.neg.toRat = -d.toRat := by
  simp [Dyadic.toRat, Dyadic.neg, neg_div]

/-- `Dyadic.toRat` preserves addition. -/
@[simp] theorem Dyadic.toRat_add (d₁ d₂ : Dyadic) :
    (d₁.add d₂).toRat = d₁.toRat + d₂.toRat := by
  unfold Dyadic.add Dyadic.toRat
  split_ifs with h
  · push_cast
    rw [add_div]
    congr 1
    have hpow : (2 : ℚ) ^ d₂.prec = (2 : ℚ) ^ d₁.prec * (2 : ℚ) ^ (d₂.prec - d₁.prec) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [hpow]
    have h1 := two_pow_rat_ne_zero d₁.prec
    have h2 := two_pow_rat_ne_zero (d₂.prec - d₁.prec)
    field_simp [h1, h2]
  · have hlt : d₂.prec ≤ d₁.prec := Nat.le_of_not_le h
    push_cast
    rw [add_div]
    congr 1
    have hpow : (2 : ℚ) ^ d₁.prec = (2 : ℚ) ^ d₂.prec * (2 : ℚ) ^ (d₁.prec - d₂.prec) := by
      rw [← pow_add, Nat.add_sub_of_le hlt]
    rw [hpow]
    have h1 := two_pow_rat_ne_zero d₂.prec
    have h2 := two_pow_rat_ne_zero (d₁.prec - d₂.prec)
    field_simp [h1, h2]

/-- `Dyadic.toRat` preserves subtraction. -/
@[simp] theorem Dyadic.toRat_sub (d₁ d₂ : Dyadic) :
    (d₁.sub d₂).toRat = d₁.toRat - d₂.toRat := by
  simp [Dyadic.sub, sub_eq_add_neg]

/-- `Dyadic.toRat` preserves multiplication. -/
@[simp] theorem Dyadic.toRat_mul (d₁ d₂ : Dyadic) :
    (d₁.mul d₂).toRat = d₁.toRat * d₂.toRat := by
  unfold Dyadic.mul Dyadic.toRat
  push_cast
  rw [pow_add, div_mul_div_comm]

/-- `Dyadic.toRat` of `midpoint d₁ d₂` equals `(d₁.toRat + d₂.toRat) / 2`. -/
@[simp] theorem Dyadic.toRat_midpoint (d₁ d₂ : Dyadic) :
    (d₁.midpoint d₂).toRat = (d₁.toRat + d₂.toRat) / 2 := by
  unfold Dyadic.midpoint
  have h := Dyadic.toRat_add d₁ d₂
  rw [← h]
  unfold Dyadic.toRat
  rw [pow_succ, div_div]

/-- Fixed-point binary word encoding of a `Dyadic`: `pairWord (encodeIntB d.num) (1^{d.prec})`. -/
def encodeDyadic (d : Dyadic) : Word :=
  pairWord (encodeIntB d.num) (List.replicate d.prec true)

/-- Decode a binary word back to a `Dyadic`. -/
def decodeDyadic (w : Word) : Dyadic :=
  ⟨decodeIntB (fstWord w), (sndWord w).length⟩

/-- Exact round-trip `decodeDyadic (encodeDyadic d) = d`. -/
@[simp] theorem decodeDyadic_encodeDyadic (d : Dyadic) :
    decodeDyadic (encodeDyadic d) = d := by
  cases d with
  | mk num prec =>
      simp [decodeDyadic, encodeDyadic, fstWord_pairWord, sndWord_pairWord,
        (encodeIntB_spec num).2]

/-- Shift a canonical little-endian binary `Nat` word left by `s` bits (multiply by `2 ^ s`). -/
def shiftLeftNatB (w : Word) (s : Nat) : Word :=
  trimZerosW (List.replicate s false ++ w)

/-- Exact specification of `shiftLeftNatB`. -/
theorem shiftLeftNatB_spec (w : Word) (s : Nat) :
    shiftLeftNatB w s = encodeNatB (decodeNatB w * 2 ^ s) := by
  unfold shiftLeftNatB
  rw [trimZerosW_eq_encodeNatB, decodeNatB_append, decodeNatB_replicate_false, List.length_replicate,
    Nat.zero_add, Nat.mul_comm]

/-- `CorePolyTimeFn` closure for `shiftLeftNatB`. -/
theorem core_shiftLeftNatB_of {wFn sFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hs : CorePolyTimeFn sFn) :
    CorePolyTimeFn (fun u => shiftLeftNatB (wFn u) (sFn u).length) :=
  core_trimZerosW_of (core_append (core_zeroRep hs) hw)

/-- Shift a little-endian binary `Nat` word right by `s` bits (floor-divide by `2 ^ s`). -/
def shiftRightNatB (w : Word) (s : Nat) : Word :=
  trimZerosW (dropUnary (List.replicate s true) w)

/-- Exact specification of `shiftRightNatB`. -/
theorem shiftRightNatB_spec (w : Word) (s : Nat) :
    shiftRightNatB w s = encodeNatB (decodeNatB w / 2 ^ s) := by
  unfold shiftRightNatB
  rw [trimZerosW_eq_encodeNatB, dropUnary_eq, List.length_replicate, (decodeNatB_take_drop w s).2]

/-- `CorePolyTimeFn` closure for `shiftRightNatB`. -/
theorem core_shiftRightNatB_of {wFn sFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hs : CorePolyTimeFn sFn) :
    CorePolyTimeFn (fun u => shiftRightNatB (wFn u) (sFn u).length) :=
  (core_trimZerosW_of (core_dropUnary (core_unaryId hs) hw)).of_eq fun _ => rfl

/-- Exact floor `⌊2 ^ k · d.toRat⌋` for a nonnegative dyadic `d` (returning `0` if `d.num ≤ 0`). -/
def floorDyadicScaled (d : Dyadic) (k : Nat) : Nat :=
  if d.num ≤ 0 then 0
  else if d.prec ≤ k then d.num.toNat * 2 ^ (k - d.prec)
  else d.num.toNat / 2 ^ (d.prec - k)

/-- Exact approximation inequality for `floorDyadicScaled`: when `0 ≤ d.toRat`,
`floorDyadicScaled d k / 2^k ≤ d.toRat < (floorDyadicScaled d k + 1) / 2^k`. -/
theorem floorDyadicScaled_spec {d : Dyadic} (hd : 0 ≤ d.toRat) (k : Nat) :
    ((floorDyadicScaled d k : ℚ) / (2 : ℚ) ^ k ≤ d.toRat) ∧
    (d.toRat < ((floorDyadicScaled d k + 1 : Nat) : ℚ) / (2 : ℚ) ^ k) := by
  have hnum0 : 0 ≤ d.num := by
    unfold Dyadic.toRat at hd
    have hp := two_pow_rat_pos d.prec
    have hmul : (0 : ℚ) ≤ (d.num : ℚ) := by
      have := mul_nonneg hd (le_of_lt hp)
      rwa [div_mul_cancel₀ _ (ne_of_gt hp)] at this
    exact_mod_cast hmul
  unfold floorDyadicScaled
  by_cases h0 : d.num ≤ 0
  · have hze : d.num = 0 := by omega
    simp only [h0, ↓reduceIte, Nat.cast_zero, zero_div, Nat.zero_add, Nat.cast_one]
    rw [Dyadic.toRat, hze, Int.cast_zero, zero_div]
    exact ⟨le_rfl, div_pos zero_lt_one (two_pow_rat_pos k)⟩
  · simp only [h0, ↓reduceIte]
    have hnum_eq : (d.num.toNat : Int) = d.num := Int.toNat_of_nonneg hnum0
    have hnum_rat : (d.num.toNat : ℚ) = (d.num : ℚ) := by exact_mod_cast hnum_eq
    by_cases hpk : d.prec ≤ k
    · simp only [hpk, ↓reduceIte]
      have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ d.prec * (2 : ℚ) ^ (k - d.prec) := by
        rw [← pow_add, Nat.add_sub_of_le hpk]
      have hval : ((d.num.toNat * 2 ^ (k - d.prec) : Nat) : ℚ) / (2 : ℚ) ^ k = d.toRat := by
        unfold Dyadic.toRat
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hnum_rat, hpow]
        have h1 := two_pow_rat_ne_zero d.prec
        have h2 := two_pow_rat_ne_zero (k - d.prec)
        field_simp [h1, h2]
      refine ⟨le_of_eq hval, ?_⟩
      rw [← hval]
      push_cast
      rw [add_div]
      linarith [div_pos zero_lt_one (two_pow_rat_pos k)]
    · simp only [hpk, ↓reduceIte]
      have hkp : k ≤ d.prec := Nat.le_of_not_le hpk
      set s := d.prec - k
      have hpow : (2 : ℚ) ^ d.prec = (2 : ℚ) ^ k * (2 : ℚ) ^ s := by
        rw [← pow_add, Nat.add_sub_of_le hkp]
      have hdiv_le : d.num.toNat / 2 ^ s * 2 ^ s ≤ d.num.toNat := Nat.div_mul_le_self _ _
      have hdiv_lt : d.num.toNat < (d.num.toNat / 2 ^ s + 1) * 2 ^ s := by
        have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide)
        have hmod := Nat.div_add_mod d.num.toNat (2 ^ s)
        have hlt := Nat.mod_lt d.num.toNat hpos
        nlinarith
      have hle_q : ((d.num.toNat / 2 ^ s : Nat) : ℚ) * (2 : ℚ) ^ s ≤ (d.num.toNat : ℚ) := by
        exact_mod_cast hdiv_le
      have hlt_q : (d.num.toNat : ℚ) < ((d.num.toNat / 2 ^ s + 1 : Nat) : ℚ) * (2 : ℚ) ^ s := by
        exact_mod_cast hdiv_lt
      have hkpos := two_pow_rat_pos k
      have hspos := two_pow_rat_pos s
      unfold Dyadic.toRat
      rw [← hnum_rat, hpow]
      constructor
      · rw [div_le_div_iff₀ hkpos (mul_pos hkpos hspos)]
        nlinarith
      · rw [div_lt_div_iff₀ (mul_pos hkpos hspos) hkpos]
        nlinarith

/-- `CorePolyTimeFn` word evaluator for `floorDyadicScaled`: given `encodeDyadic d` and `1^k`,
returns `encodeNatB (floorDyadicScaled d k)`. -/
def floorDyadicScaledW (dW kW : Word) : Word :=
  let numW := fstWord dW
  let precW := sndWord dW
  let isNeg := (fstWord numW == [true])
  let magW := sndWord numW
  if isNeg || magW.isEmpty then []
  else if unaryLe precW kW then
    shiftLeftNatB magW (dropUnary precW kW).length
  else
    shiftRightNatB magW (dropUnary kW precW).length

/-- Exact specification of `floorDyadicScaledW` on valid encoded inputs. -/
theorem floorDyadicScaledW_spec (d : Dyadic) (k : Nat) :
    floorDyadicScaledW (encodeDyadic d) (List.replicate k true) =
      encodeNatB (floorDyadicScaled d k) := by
  dsimp only [floorDyadicScaledW, encodeDyadic, encodeIntB]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  unfold floorDyadicScaled
  by_cases hneg : d.num ≤ 0
  · simp only [hneg, ↓reduceIte]
    by_cases h0 : d.num = 0
    · simp [h0, encodeNatB]
    · have hlt : d.num < 0 := by omega
      simp [hlt, encodeNatB]
  · have hpos : 0 < d.num := by omega
    have hnlt : ¬(d.num < 0) := by omega
    have hne : encodeNatB d.num.natAbs ≠ [] := by
      intro h; have := decodeNatB_encodeNatB d.num.natAbs; rw [h] at this; simp at this; omega
    have hem : (encodeNatB d.num.natAbs).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    have hna : d.num.natAbs = d.num.toNat := by omega
    simp only [hneg, hnlt, decide_false, show ([false] == [true]) = false from rfl, hem,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, unaryLe_eq, List.length_replicate]
    by_cases hpk : d.prec ≤ k
    · simp only [hpk, decide_true, ↓reduceIte]
      rw [shiftLeftNatB_spec, dropUnary_eq, List.length_drop, List.length_replicate,
        List.length_replicate, decodeNatB_encodeNatB, hna]
    · simp only [hpk, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [shiftRightNatB_spec, dropUnary_eq, List.length_drop, List.length_replicate,
        List.length_replicate, decodeNatB_encodeNatB, hna]

/-- `CorePolyTimeFn` closure for `floorDyadicScaledW`. -/
theorem core_floorDyadicScaledW_of {dFn kFn : Word → Word}
    (hd : CorePolyTimeFn dFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => floorDyadicScaledW (dFn u) (kFn u)) := by
  have hnum := core_fst_of hd
  have hprec := core_snd_of hd
  have hneg : CorePolyTimeFn (fun u => [fstWord (fstWord (dFn u)) == [true]]) :=
    core_eq (core_fst_of hnum) (core_const [true])
  have hmag := core_snd_of hnum
  have hcond := core_orW hneg (core_isNil_of hmag)
  have hle := core_unaryLe hprec hk
  have hL := core_shiftLeftNatB_of hmag (core_dropUnary hprec hk)
  have hR := core_shiftRightNatB_of hmag (core_dropUnary hk hprec)
  exact (core_iteBool hcond (core_const []) (core_iteBool hle hL hR)).of_eq fun _ => rfl

/-- Exact dyadic grid point `a + (j / 2^m) * (b - a)` on `[a, b]`. -/
def dyadicGridPt (a b : Dyadic) (m j : Nat) : Dyadic :=
  a.add ((Dyadic.ofNatPow2 j m).mul (b.sub a))

/-- Rational value of `dyadicGridPt a b m j`. -/
theorem dyadicGridPt_toRat (a b : Dyadic) (m j : Nat) :
    (dyadicGridPt a b m j).toRat =
      a.toRat + ((j : ℚ) / (2 : ℚ) ^ m) * (b.toRat - a.toRat) := by
  simp [dyadicGridPt]

/-- If `0 ≤ a ≤ b ≤ 1` and `j ≤ 2 ^ m`, then `a ≤ dyadicGridPt a b m j ≤ b` and hence in `[0, 1]`. -/
theorem dyadicGridPt_mem_Icc {a b : Dyadic} {m j : Nat}
    (hab : a.toRat ≤ b.toRat) (hj : j ≤ 2 ^ m) :
    a.toRat ≤ (dyadicGridPt a b m j).toRat ∧ (dyadicGridPt a b m j).toRat ≤ b.toRat := by
  rw [dyadicGridPt_toRat]
  have hpos := two_pow_rat_pos m
  have hj0 : (0 : ℚ) ≤ (j : ℚ) / (2 : ℚ) ^ m := div_nonneg (Nat.cast_nonneg j) (le_of_lt hpos)
  have hj1 : (j : ℚ) / (2 : ℚ) ^ m ≤ 1 := by
    rw [div_le_one hpos]; exact_mod_cast hj
  have hdiff : 0 ≤ b.toRat - a.toRat := sub_nonneg.mpr hab
  constructor
  · nlinarith
  · nlinarith

/-- `CorePolyTimeFn` word implementation of `Dyadic.add` on canonical encoded dyadics. -/
def addDyadicW (aW bW : Word) : Word :=
  let na := fstWord aW; let pa := sndWord aW
  let nb := fstWord bW; let pb := sndWord bW
  if unaryLe pa pb then
    let diff := dropUnary pa pb
    let naShift := mkIntB (fstWord na == [true]) (shiftLeftNatB (sndWord na) diff.length)
    pairWord (CuttingPlanesWordArith.addIntB naShift nb) pb
  else
    let diff := dropUnary pb pa
    let nbShift := mkIntB (fstWord nb == [true]) (shiftLeftNatB (sndWord nb) diff.length)
    pairWord (CuttingPlanesWordArith.addIntB na nbShift) pa

/-- Exact specification of `addDyadicW` on valid encoded dyadics. -/
theorem addDyadicW_spec (a b : Dyadic) :
    addDyadicW (encodeDyadic a) (encodeDyadic b) = encodeDyadic (a.add b) := by
  dsimp only [addDyadicW, Dyadic.add, encodeDyadic]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    unaryLe_eq, List.length_replicate, List.length_replicate]
  have hshift_int : ∀ (z : Int) (s : Nat),
      mkIntB (fstWord (encodeIntB z) == [true])
        (shiftLeftNatB (sndWord (encodeIntB z)) s) = encodeIntB (z * (2 : Int) ^ s) := by
    intro z s
    dsimp only [encodeIntB]
    rw [fstWord_pairWord, sndWord_pairWord, shiftLeftNatB_spec, decodeNatB_encodeNatB,
      CuttingPlanesWordArith.mkIntB_spec, decodeNatB_encodeNatB]
    congr 1
    have hmul_cast : ((z.natAbs * 2 ^ s : Nat) : Int) = (z.natAbs : Int) * (2 : Int) ^ s := by
      rw [Nat.cast_mul, Nat.cast_pow]; simp
    by_cases hz : z < 0
    · simp only [hz, decide_true, show ([true] == [true]) = true from rfl, ↓reduceIte, hmul_cast]
      have h1 : -((z.natAbs : Int)) = z := by omega
      calc -((z.natAbs : Int) * (2 : Int) ^ s) = (-((z.natAbs : Int))) * (2 : Int) ^ s := by ring
        _ = z * (2 : Int) ^ s := by rw [h1]
    · simp only [hz, decide_false, show ([false] == [true]) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, hmul_cast]
      have h1 : (z.natAbs : Int) = z := by omega
      rw [h1]
  by_cases h : a.prec ≤ b.prec
  · simp only [h, decide_true, ↓reduceIte]
    rw [dropUnary_eq, List.length_drop, List.length_replicate, List.length_replicate, hshift_int]
    have hadd := CuttingPlanesWordArith.addIntB_eq (encodeIntB (a.num * (2 : Int) ^ (b.prec - a.prec)))
      (encodeIntB b.num)
    rw [(encodeIntB_spec _).2, (encodeIntB_spec _).2] at hadd
    rw [hadd]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [dropUnary_eq, List.length_drop, List.length_replicate, List.length_replicate, hshift_int]
    have hadd := CuttingPlanesWordArith.addIntB_eq (encodeIntB a.num)
      (encodeIntB (b.num * (2 : Int) ^ (a.prec - b.prec)))
    rw [(encodeIntB_spec _).2, (encodeIntB_spec _).2] at hadd
    rw [hadd]

/-- `CorePolyTimeFn` closure for `addDyadicW`. -/
theorem core_addDyadicW_of {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => addDyadicW (aFn u) (bFn u)) := by
  have hna := core_fst_of ha; have hpa := core_snd_of ha
  have hnb := core_fst_of hb; have hpb := core_snd_of hb
  have hL : CorePolyTimeFn (fun u =>
      pairWord (CuttingPlanesWordArith.addIntB
        (mkIntB (fstWord (fstWord (aFn u)) == [true])
          (shiftLeftNatB (sndWord (fstWord (aFn u))) (dropUnary (sndWord (aFn u)) (sndWord (bFn u))).length))
        (fstWord (bFn u))) (sndWord (bFn u))) :=
    core_pair (core_addIntB_of
      (core_mkIntB_of (core_eq (core_fst_of hna) (core_const [true]))
        (core_shiftLeftNatB_of (core_snd_of hna) (core_dropUnary hpa hpb))) hnb) hpb
  have hR : CorePolyTimeFn (fun u =>
      pairWord (CuttingPlanesWordArith.addIntB
        (fstWord (aFn u))
        (mkIntB (fstWord (fstWord (bFn u)) == [true])
          (shiftLeftNatB (sndWord (fstWord (bFn u))) (dropUnary (sndWord (bFn u)) (sndWord (aFn u))).length)))
        (sndWord (aFn u))) :=
    core_pair (core_addIntB_of hna
      (core_mkIntB_of (core_eq (core_fst_of hnb) (core_const [true]))
        (core_shiftLeftNatB_of (core_snd_of hnb) (core_dropUnary hpb hpa)))) hpa
  exact (core_iteBool (core_unaryLe hpa hpb) hL hR).of_eq fun _ => rfl

/-- `CorePolyTimeFn` word implementation of `Dyadic.neg`. -/
def negDyadicW (aW : Word) : Word :=
  pairWord (CuttingPlanesWordArith.negIntB (fstWord aW)) (sndWord aW)

/-- Exact specification of `negDyadicW`. -/
theorem negDyadicW_spec (a : Dyadic) :
    negDyadicW (encodeDyadic a) = encodeDyadic a.neg := by
  dsimp only [negDyadicW, Dyadic.neg, encodeDyadic]
  rw [fstWord_pairWord, sndWord_pairWord, CuttingPlanesWordArith.negIntB_eq, (encodeIntB_spec _).2]

/-- `CorePolyTimeFn` closure for `negDyadicW`. -/
theorem core_negDyadicW_of {aFn : Word → Word} (ha : CorePolyTimeFn aFn) :
    CorePolyTimeFn (fun u => negDyadicW (aFn u)) :=
  core_pair (core_negIntB_of (core_fst_of ha)) (core_snd_of ha)

/-- `CorePolyTimeFn` word implementation of `Dyadic.sub`. -/
def subDyadicW (aW bW : Word) : Word :=
  addDyadicW aW (negDyadicW bW)

/-- Exact specification of `subDyadicW`. -/
theorem subDyadicW_spec (a b : Dyadic) :
    subDyadicW (encodeDyadic a) (encodeDyadic b) = encodeDyadic (a.sub b) := by
  dsimp only [subDyadicW, Dyadic.sub]
  rw [negDyadicW_spec, addDyadicW_spec]

/-- `CorePolyTimeFn` closure for `subDyadicW`. -/
theorem core_subDyadicW_of {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => subDyadicW (aFn u) (bFn u)) :=
  core_addDyadicW_of ha (core_negDyadicW_of hb)

/-- `CorePolyTimeFn` word implementation of `Dyadic.mul`. -/
def mulDyadicW (aW bW : Word) : Word :=
  pairWord (CuttingPlanesWordArith.mulIntB (fstWord aW) (fstWord bW)) (sndWord aW ++ sndWord bW)

/-- Exact specification of `mulDyadicW`. -/
theorem mulDyadicW_spec (a b : Dyadic) :
    mulDyadicW (encodeDyadic a) (encodeDyadic b) = encodeDyadic (a.mul b) := by
  dsimp only [mulDyadicW, Dyadic.mul, encodeDyadic]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    CuttingPlanesWordArith.mulIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2,
    List.replicate_add]

/-- `CorePolyTimeFn` closure for `mulDyadicW`. -/
theorem core_mulDyadicW_of {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => mulDyadicW (aFn u) (bFn u)) :=
  core_pair (core_mulIntB_of (core_fst_of ha) (core_fst_of hb)) (core_append (core_snd_of ha) (core_snd_of hb))

/-- `CorePolyTimeFn` word implementation of `Dyadic.midpoint`. -/
def midpointDyadicW (aW bW : Word) : Word :=
  let s := addDyadicW aW bW
  pairWord (fstWord s) (true :: sndWord s)

/-- Exact specification of `midpointDyadicW`. -/
theorem midpointDyadicW_spec (a b : Dyadic) :
    midpointDyadicW (encodeDyadic a) (encodeDyadic b) = encodeDyadic (a.midpoint b) := by
  dsimp only [midpointDyadicW, Dyadic.midpoint]
  rw [addDyadicW_spec]
  dsimp only [encodeDyadic]
  rw [fstWord_pairWord, sndWord_pairWord, List.replicate_succ]

/-- `CorePolyTimeFn` closure for `midpointDyadicW`. -/
theorem core_midpointDyadicW_of {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => midpointDyadicW (aFn u) (bFn u)) :=
  core_pair (core_fst_of (core_addDyadicW_of ha hb))
    (core_consBit_of (core_snd_of (core_addDyadicW_of ha hb)) true)

/-- `CorePolyTimeFn` word implementation of `dyadicGridPt`: given `encodeDyadic a`,
`encodeDyadic b`, unary `1^m`, and little-endian bit string `jW` (representing `j = decodeNatB jW`),
returns `encodeDyadic (dyadicGridPt a b m (decodeNatB jW))`. -/
def dyadicGridPtW (aW bW mW jW : Word) : Word :=
  let jDyad := pairWord (mkIntB false jW) (List.replicate mW.length true)
  addDyadicW aW (mulDyadicW jDyad (subDyadicW bW aW))

/-- Exact specification of `dyadicGridPtW`. -/
theorem dyadicGridPtW_spec (a b : Dyadic) (m : Nat) (jW : Word) :
    dyadicGridPtW (encodeDyadic a) (encodeDyadic b) (List.replicate m true) jW =
      encodeDyadic (dyadicGridPt a b m (decodeNatB jW)) := by
  dsimp only [dyadicGridPtW, dyadicGridPt]
  have hmk : mkIntB false jW = encodeIntB (decodeNatB jW : Int) := by
    rw [CuttingPlanesWordArith.mkIntB_spec]; simp
  rw [hmk, List.length_replicate, subDyadicW_spec]
  change addDyadicW (encodeDyadic a)
    (mulDyadicW (encodeDyadic (Dyadic.ofNatPow2 (decodeNatB jW) m)) (encodeDyadic (b.sub a))) = _
  rw [mulDyadicW_spec, addDyadicW_spec]

/-- `CorePolyTimeFn` closure for `dyadicGridPtW`. -/
theorem core_dyadicGridPtW_of {aFn bFn mFn jFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn)
    (hm : CorePolyTimeFn mFn) (hj : CorePolyTimeFn jFn) :
    CorePolyTimeFn (fun u => dyadicGridPtW (aFn u) (bFn u) (mFn u) (jFn u)) :=
  core_addDyadicW_of ha
    (core_mulDyadicW_of (core_pair (core_mkIntB_of (core_const [false]) hj) (core_unaryId hm))
      (core_subDyadicW_of hb ha))

/-! ### Pure-Dyadic Cauchy Reals (`DyadicReal`), `PolyTimeReal`, and `PolyTimeRealFn` -/

/-- A pure-dyadic Cauchy real number: a sequence `approx : Nat → Dyadic` with explicit dyadic
Cauchy convergence `|approx n - approx m| ≤ 2^{-min(n, m)}`. -/
structure DyadicReal where
  -- Rational dyadic approximation at precision index `n`.
  approx : Nat → Dyadic
  -- Explicit dyadic Cauchy modulus.
  cauchy : ∀ n m : Nat,
    |(approx n).toRat - (approx m).toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ (min n m)

/-- Equivalence of two dyadic Cauchy reals (`|x(n) - y(n)| → 0`). -/
def DyadicReal.Equiv (x y : DyadicReal) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n ≥ N,
    |(x.approx n).toRat - (y.approx n).toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ k

/-- Reflexivity of `DyadicReal.Equiv`. -/
theorem DyadicReal.equiv_refl (x : DyadicReal) : x.Equiv x := fun k =>
  ⟨0, fun _ _ => by rw [sub_self, abs_zero]; exact div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos k))⟩

/-- Symmetry of `DyadicReal.Equiv`. -/
theorem DyadicReal.equiv_symm {x y : DyadicReal} (h : x.Equiv y) : y.Equiv x := fun k => by
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [abs_sub_comm]; exact hN n hn⟩

/-- Transitivity of `DyadicReal.Equiv`. -/
theorem DyadicReal.equiv_trans {x y z : DyadicReal} (h1 : x.Equiv y) (h2 : y.Equiv z) :
    x.Equiv z := fun k => by
  obtain ⟨N₁, hN₁⟩ := h1 (k + 1)
  obtain ⟨N₂, hN₂⟩ := h2 (k + 1)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have ha := hN₁ n (le_trans (le_max_left _ _) hn)
  have hb := hN₂ n (le_trans (le_max_right _ _) hn)
  have htri : |(x.approx n).toRat - (z.approx n).toRat| ≤
      |(x.approx n).toRat - (y.approx n).toRat| + |(y.approx n).toRat - (z.approx n).toRat| := by
    simpa [sub_add_sub_cancel] using abs_add_le ((x.approx n).toRat - (y.approx n).toRat)
      ((y.approx n).toRat - (z.approx n).toRat)
  have hsum : (1 : ℚ) / (2 : ℚ) ^ (k + 1) + (1 : ℚ) / (2 : ℚ) ^ (k + 1) = (1 : ℚ) / (2 : ℚ) ^ k := by
    rw [pow_succ]; ring
  linarith

/-- Predicate asserting a `DyadicReal` stays inside `[0, 1]` at every approximation index. -/
def DyadicReal.InUnitInterval (x : DyadicReal) : Prop :=
  ∀ n : Nat, 0 ≤ (x.approx n).toRat ∧ (x.approx n).toRat ≤ 1

/-- Predicate asserting a `DyadicReal` represents an exact rational `q : ℚ` with error `≤ 2^{-n}`. -/
def DyadicReal.ApproxEqRat (x : DyadicReal) (q : ℚ) : Prop :=
  ∀ n : Nat, |(x.approx n).toRat - q| ≤ (1 : ℚ) / (2 : ℚ) ^ n

/-- Constant `DyadicReal` for a dyadic rational `d`. -/
def DyadicReal.ofDyadic (d : Dyadic) : DyadicReal where
  approx _ := d
  cauchy n m := by rw [sub_self, abs_zero]; exact div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))

/-- A `DyadicReal` is polynomial-time computable (`PolyTimeReal`) iff there exists a `PolyWordFn`
producing `encodeDyadic (x.approx n)` on unary precision `1^n`. -/
def PolyTimeReal (x : DyadicReal) : Prop :=
  ∃ f : Word → Word, PolyWordFn f ∧
    ∀ n : Nat, f (List.replicate n true) = encodeDyadic (x.approx n)

/-- Every fixed dyadic rational `d` gives a `PolyTimeReal`. -/
theorem polyTimeReal_ofDyadic (d : Dyadic) : PolyTimeReal (DyadicReal.ofDyadic d) :=
  ⟨fun _ => encodeDyadic d, (polyWordFn_iff_corePolyTimeFn _).mpr (core_const _), fun _ => rfl⟩

/-- A polynomial-time computable real function `f : [0, 1] → [0, 1]` in the sense of Ko & Friedman
(1982, Theorem 2.5):
- an explicit polynomial modulus of continuity `modulus n = modC * (n + 1) ^ modK`,
- a polynomial-time dyadic approximation algorithm `approxEval : Dyadic → Nat → Dyadic`
  staying in `[0, 1]`, Cauchy-consistent at each dyadic, and uniformly continuous with modulus
  `modulus` (`|d₁ - d₂| ≤ 2^{-modulus n} ⇒ |approxEval d₁ k - approxEval d₂ k| ≤ 2^{-n} + 2^{-k}`). -/
structure PolyTimeRealFn where
  -- Dyadic evaluation algorithm at precision parameter `n`.
  approxEval : Dyadic → Nat → Dyadic
  -- Coefficient of the polynomial modulus of continuity.
  modC : Nat
  -- Degree of the polynomial modulus of continuity.
  modK : Nat
  -- Range stays inside `[0, 1]`.
  inRange : ∀ (d : Dyadic) (n : Nat), 0 ≤ (approxEval d n).toRat ∧ (approxEval d n).toRat ≤ 1
  -- Cauchy consistency across precisions at every dyadic `d ∈ [0, 1]`.
  selfConsistent : ∀ (d : Dyadic) (n₁ n₂ : Nat), 0 ≤ d.toRat → d.toRat ≤ 1 →
    |(approxEval d n₁).toRat - (approxEval d n₂).toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂)
  -- Uniform continuity with polynomial modulus `modC * (n + 1) ^ modK`.
  uniformCont : ∀ (d₁ d₂ : Dyadic) (n k : Nat),
    0 ≤ d₁.toRat → d₁.toRat ≤ 1 → 0 ≤ d₂.toRat → d₂.toRat ≤ 1 →
    |d₁.toRat - d₂.toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ (modC * (n + 1) ^ modK) →
    |(approxEval d₁ k).toRat - (approxEval d₂ k).toRat| ≤
      (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ k
  -- Polynomial-time computability of `(encodeDyadic d, 1^n) ↦ encodeDyadic (approxEval d n)`.
  polyComputable : ∃ evalW : Word → Word, PolyWordFn evalW ∧
    ∀ (d : Dyadic) (n : Nat),
      evalW (pairWord (encodeDyadic d) (List.replicate n true)) = encodeDyadic (approxEval d n)

/-- Polynomial modulus of continuity `m(n) = modC * (n + 1) ^ modK` of a `PolyTimeRealFn`. -/
def PolyTimeRealFn.modulus (f : PolyTimeRealFn) (n : Nat) : Nat :=
  f.modC * (n + 1) ^ f.modK

/-- Monotonicity of `PolyTimeRealFn.modulus`. -/
theorem PolyTimeRealFn.modulus_mono (f : PolyTimeRealFn) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    f.modulus n₁ ≤ f.modulus n₂ :=
  Nat.mul_le_mul_left f.modC (Nat.pow_le_pow_left (by omega) f.modK)

/-- Evaluate a `PolyTimeRealFn` at any `DyadicReal` `x` in `[0, 1]`, producing a `DyadicReal` in
`[0, 1]`. -/
def PolyTimeRealFn.evalAt (f : PolyTimeRealFn) (x : DyadicReal) (hx : x.InUnitInterval) :
    DyadicReal where
  approx n := f.approxEval (x.approx (f.modulus (n + 2))) (n + 2)
  cauchy n₁ n₂ := by
    wlog hle : n₁ ≤ n₂ generalizing n₁ n₂
    · rw [abs_sub_comm, min_comm]; exact this n₂ n₁ (Nat.le_of_not_le hle)
    rw [min_eq_left hle]
    set d₁ := x.approx (f.modulus (n₁ + 2))
    set d₂ := x.approx (f.modulus (n₂ + 2))
    have hm : f.modulus (n₁ + 2) ≤ f.modulus (n₂ + 2) := f.modulus_mono (by omega)
    have hdist : |d₁.toRat - d₂.toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ (f.modulus (n₁ + 2)) := by
      have hc := x.cauchy (f.modulus (n₁ + 2)) (f.modulus (n₂ + 2))
      rwa [min_eq_left hm] at hc
    have huc := f.uniformCont d₁ d₂ (n₁ + 2) (n₁ + 2)
      (hx _).1 (hx _).2 (hx _).1 (hx _).2 hdist
    have hsc := f.selfConsistent d₂ (n₁ + 2) (n₂ + 2) (hx _).1 (hx _).2
    rw [min_eq_left (by omega : n₁ + 2 ≤ n₂ + 2)] at hsc
    have htri : |(f.approxEval d₁ (n₁ + 2)).toRat - (f.approxEval d₂ (n₂ + 2)).toRat| ≤
        |(f.approxEval d₁ (n₁ + 2)).toRat - (f.approxEval d₂ (n₁ + 2)).toRat| +
        |(f.approxEval d₂ (n₁ + 2)).toRat - (f.approxEval d₂ (n₂ + 2)).toRat| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        ((f.approxEval d₁ (n₁ + 2)).toRat - (f.approxEval d₂ (n₁ + 2)).toRat)
        ((f.approxEval d₂ (n₁ + 2)).toRat - (f.approxEval d₂ (n₂ + 2)).toRat)
    have hq : (1 : ℚ) / (2 : ℚ) ^ (n₁ + 2) + (1 : ℚ) / (2 : ℚ) ^ (n₁ + 2) +
        (1 : ℚ) / (2 : ℚ) ^ (n₁ + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ n₁ := by
      have hp := two_pow_rat_pos n₁
      rw [pow_add]
      have h4 : (2 : ℚ) ^ 2 = 4 := by norm_num
      rw [h4]
      have : (1 : ℚ) / ((2 : ℚ) ^ n₁ * 4) + (1 : ℚ) / ((2 : ℚ) ^ n₁ * 4) +
          (1 : ℚ) / ((2 : ℚ) ^ n₁ * 4) = 3 / 4 * ((1 : ℚ) / (2 : ℚ) ^ n₁) := by ring
      rw [this]
      have hpos1 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ n₁ := div_pos zero_lt_one hp
      linarith
    linarith

/-- Evaluation of a `PolyTimeRealFn` on a `PolyTimeReal` in `[0, 1]` yields a `PolyTimeReal`. -/
theorem polyTimeRealFn_eval_polyTimeReal (f : PolyTimeRealFn) (x : DyadicReal)
    (hx : x.InUnitInterval) (hxP : PolyTimeReal x) :
    PolyTimeReal (f.evalAt x hx) := by
  obtain ⟨evalW, hevalP, hevalSpec⟩ := f.polyComputable
  obtain ⟨xW, hxWP, hxWSpec⟩ := hxP
  have hevalC : CorePolyTimeFn evalW := (polyWordFn_iff_corePolyTimeFn _).mp hevalP
  have hxWC : CorePolyTimeFn xW := (polyWordFn_iff_corePolyTimeFn _).mp hxWP
  let u2 : Word → Word := fun u => true :: true :: u
  have hu2 : CorePolyTimeFn u2 := core_consBit_of (core_consBit_of core_id true) true
  have hmod : CorePolyTimeFn (fun u => List.replicate (f.modC * ((u2 u).length + 1) ^ f.modK) true) :=
    core_unaryPolyPlusOne f.modC f.modK hu2
  let compW : Word → Word := fun u =>
    evalW (pairWord (xW (List.replicate (f.modC * ((u2 u).length + 1) ^ f.modK) true)) (u2 u))
  have hcomp : CorePolyTimeFn compW :=
    core_comp hevalC (core_pair (core_comp hxWC hmod) hu2)
  refine ⟨compW, (polyWordFn_iff_corePolyTimeFn _).mpr hcomp, fun n => ?_⟩
  dsimp only [compW, u2, PolyTimeRealFn.evalAt, PolyTimeRealFn.modulus]
  have hlen : (true :: true :: List.replicate n true).length = n + 2 := by simp
  have hrep : true :: true :: List.replicate n true = List.replicate (n + 2) true := by
    simp [List.replicate_succ]
  rw [hlen, hxWSpec, hrep, hevalSpec]

/-- Signed polynomial-time computable real function `f : [0, 1] → [-1, 1]` (used for bisection
root-finding `f(0) ≤ 0 ≤ f(1)`). -/
structure SignedPolyTimeRealFn where
  -- Dyadic evaluation algorithm at precision `n`.
  approxEval : Dyadic → Nat → Dyadic
  -- Coefficient of the polynomial modulus of continuity.
  modC : Nat
  -- Degree of the polynomial modulus of continuity.
  modK : Nat
  -- Range stays inside `[-1, 1]`.
  inRange : ∀ (d : Dyadic) (n : Nat), -1 ≤ (approxEval d n).toRat ∧ (approxEval d n).toRat ≤ 1
  -- Cauchy consistency across precisions at every dyadic `d ∈ [0, 1]`.
  selfConsistent : ∀ (d : Dyadic) (n₁ n₂ : Nat), 0 ≤ d.toRat → d.toRat ≤ 1 →
    |(approxEval d n₁).toRat - (approxEval d n₂).toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂)
  -- Uniform continuity with polynomial modulus `modC * (n + 1) ^ modK`.
  uniformCont : ∀ (d₁ d₂ : Dyadic) (n k : Nat),
    0 ≤ d₁.toRat → d₁.toRat ≤ 1 → 0 ≤ d₂.toRat → d₂.toRat ≤ 1 →
    |d₁.toRat - d₂.toRat| ≤ (1 : ℚ) / (2 : ℚ) ^ (modC * (n + 1) ^ modK) →
    |(approxEval d₁ k).toRat - (approxEval d₂ k).toRat| ≤
      (1 : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ k
  -- Polynomial-time computability of `(encodeDyadic d, 1^n) ↦ encodeDyadic (approxEval d n)`.
  polyComputable : ∃ evalW : Word → Word, PolyWordFn evalW ∧
    ∀ (d : Dyadic) (n : Nat),
      evalW (pairWord (encodeDyadic d) (List.replicate n true)) = encodeDyadic (approxEval d n)

/-- Polynomial modulus of continuity of a `SignedPolyTimeRealFn`. -/
def SignedPolyTimeRealFn.modulus (f : SignedPolyTimeRealFn) (n : Nat) : Nat :=
  f.modC * (n + 1) ^ f.modK

/-- Monotonicity of `SignedPolyTimeRealFn.modulus`. -/
theorem SignedPolyTimeRealFn.modulus_mono (f : SignedPolyTimeRealFn) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    f.modulus n₁ ≤ f.modulus n₂ :=
  Nat.mul_le_mul_left f.modC (Nat.pow_le_pow_left (by omega) f.modK)

/-- Left-endpoint `2^m`-panel dyadic Riemann sum of `f : PolyTimeRealFn` on `[a, b]` evaluated
at precision `k`. -/
def riemannSumRat (f : PolyTimeRealFn) (a b : Dyadic) (m k : Nat) : ℚ :=
  ((b.toRat - a.toRat) / (2 : ℚ) ^ m) *
    ((List.range (2 ^ m)).map fun j => (f.approxEval (dyadicGridPt a b m j) k).toRat).sum

/-! ## Section 3: Constructive Piecewise-Linear Tent-Bump Embedding Engine (`tentFnVal`, `tentRealFn`) -/

/-- Left dyadic endpoint `a_u = (2^n + decodeNatB u) / 2^{2n + 1}` of input interval `I_u`
(`n = u.length`). -/
def wordIntervalLeft (u : Word) : Dyadic :=
  Dyadic.ofNatPow2 (2 ^ u.length + decodeNatB u) (2 * u.length + 1)

/-- Right dyadic endpoint `b_u = (2^n + decodeNatB u + 1) / 2^{2n + 1}` of input interval `I_u`
(`n = u.length`). -/
def wordIntervalRight (u : Word) : Dyadic :=
  Dyadic.ofNatPow2 (2 ^ u.length + decodeNatB u + 1) (2 * u.length + 1)

/-- Width of `I_u` is exactly `1 / 2^(2 * u.length + 1)`. -/
theorem wordInterval_width (u : Word) :
    (wordIntervalRight u).toRat - (wordIntervalLeft u).toRat =
      (1 : ℚ) / (2 : ℚ) ^ (2 * u.length + 1) := by
  simp only [wordIntervalRight, wordIntervalLeft, Dyadic.toRat_ofNatPow2]
  rw [← sub_div]
  push_cast
  ring

/-- `I_u` lies inside `[1 / 2^(u.length + 1), 1 / 2^u.length] ⊆ [0, 1]`. -/
theorem wordInterval_bounds (u : Word) :
    (1 : ℚ) / (2 : ℚ) ^ (u.length + 1) ≤ (wordIntervalLeft u).toRat ∧
    (wordIntervalLeft u).toRat < (wordIntervalRight u).toRat ∧
    (wordIntervalRight u).toRat ≤ (1 : ℚ) / (2 : ℚ) ^ u.length ∧
    0 ≤ (wordIntervalLeft u).toRat ∧
    (wordIntervalRight u).toRat ≤ 1 := by
  have hlt := decodeNatB_lt_two_pow u
  have hp1 := two_pow_rat_pos (2 * u.length + 1)
  have hpn := two_pow_rat_pos u.length
  have hpn1 := two_pow_rat_pos (u.length + 1)
  have h2n : (2 : ℚ) ^ (2 * u.length + 1) = (2 : ℚ) ^ u.length * (2 : ℚ) ^ (u.length + 1) := by
    rw [← pow_add]; congr 1; omega
  have h2n' : (2 : ℚ) ^ (2 * u.length + 1) = (2 : ℚ) ^ (u.length + 1) * (2 : ℚ) ^ u.length := by
    rw [h2n, mul_comm]
  have hle_left : (1 : ℚ) / (2 : ℚ) ^ (u.length + 1) ≤ (wordIntervalLeft u).toRat := by
    simp only [wordIntervalLeft, Dyadic.toRat_ofNatPow2]
    rw [div_le_div_iff₀ hpn1 hp1, h2n']
    push_cast
    have h0 : (0 : ℚ) ≤ (decodeNatB u : ℚ) := Nat.cast_nonneg _
    nlinarith
  have hlt_lr : (wordIntervalLeft u).toRat < (wordIntervalRight u).toRat := by
    have hw := wordInterval_width u
    have hpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ (2 * u.length + 1) := div_pos zero_lt_one hp1
    linarith
  have hle_right : (wordIntervalRight u).toRat ≤ (1 : ℚ) / (2 : ℚ) ^ u.length := by
    simp only [wordIntervalRight, Dyadic.toRat_ofNatPow2]
    rw [div_le_div_iff₀ hp1 hpn, h2n]
    have hnat : 2 ^ u.length + decodeNatB u + 1 ≤ 2 ^ (u.length + 1) := by
      rw [Nat.pow_succ]; omega
    have hq : ((2 ^ u.length + decodeNatB u + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ (u.length + 1) := by
      exact_mod_cast hnat
    nlinarith
  have h1 : (1 : ℚ) / (2 : ℚ) ^ u.length ≤ 1 := by
    rw [div_le_one hpn]
    have : (1 : Nat) ≤ 2 ^ u.length := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast this
  exact ⟨hle_left, hlt_lr, hle_right,
    le_trans (div_nonneg zero_le_one (le_of_lt hpn1)) hle_left, le_trans hle_right h1⟩

/-- `CorePolyTimeFn` computing `encodeDyadic (wordIntervalLeft u)` from `u`. -/
theorem core_wordIntervalLeft :
    CorePolyTimeFn (fun u => encodeDyadic (wordIntervalLeft u)) := by
  have hnum : CorePolyTimeFn (fun u => encodeIntB ((2 ^ u.length + decodeNatB u : Nat) : Int)) := by
    have hbits : CorePolyTimeFn (fun u => u ++ [true]) :=
      core_append core_id (core_const [true])
    refine (core_mkIntB_of (core_const [false]) hbits).of_eq fun u => ?_
    rw [CuttingPlanesWordArith.mkIntB_spec, decodeNatB_append]
    simp only [Bool.false_eq_true, ↓reduceIte, decodeNatB_cons, decodeNatB_nil, Nat.mul_zero,
      Nat.zero_add, Nat.mul_one, Nat.add_comm]
  have hprec : CorePolyTimeFn (fun u => List.replicate (2 * u.length + 1) true) :=
    (core_consBit_of (core_append (core_unaryId core_id) (core_unaryId core_id)) true).of_eq fun u => by
      rw [← List.replicate_add, show u.length + u.length = 2 * u.length by omega, List.replicate_succ]
  exact (core_pair hnum hprec).of_eq fun u => rfl

/-- `CorePolyTimeFn` computing `encodeDyadic (wordIntervalRight u)` from `u`. -/
theorem core_wordIntervalRight :
    CorePolyTimeFn (fun u => encodeDyadic (wordIntervalRight u)) := by
  have hnum : CorePolyTimeFn (fun u => encodeIntB ((2 ^ u.length + decodeNatB u + 1 : Nat) : Int)) := by
    have hbase : CorePolyTimeFn (fun u => u ++ [true]) := core_append core_id (core_const [true])
    have hadd := core_addNatB_of hbase (core_const [true])
    refine (core_mkIntB_of (core_const [false]) hadd).of_eq fun u => ?_
    rw [CuttingPlanesWordArith.mkIntB_spec, (addNatB_spec _ _).2.1, decodeNatB_append]
    simp only [Bool.false_eq_true, ↓reduceIte, decodeNatB_cons, decodeNatB_nil, Nat.mul_zero,
      Nat.zero_add, Nat.mul_one, Nat.add_comm (decodeNatB u) (2 ^ u.length)]
  have hprec : CorePolyTimeFn (fun u => List.replicate (2 * u.length + 1) true) :=
    (core_consBit_of (core_append (core_unaryId core_id) (core_unaryId core_id)) true).of_eq fun u => by
      rw [← List.replicate_add, show u.length + u.length = 2 * u.length by omega, List.replicate_succ]
  exact (core_pair hnum hprec).of_eq fun u => rfl

/-- Scale band index `n` of a rational `x ∈ (0, 1)`: unique `n : Nat` with
`2^{-(n+1)} ≤ x < 2^{-n}`, computed directly as `Nat.log2 ((x.den - 1) / x.num.toNat)`. -/
def scaleBand (x : ℚ) : Nat :=
  Nat.log2 ((x.den - 1) / x.num.toNat)

/-- Exact characterization of `scaleBand x` for `0 < x < 1`:
`1 / 2^(scaleBand x + 1) ≤ x < 1 / 2^(scaleBand x)`. -/
theorem scaleBand_bounds {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    (1 : ℚ) / (2 : ℚ) ^ (scaleBand x + 1) ≤ x ∧ x < (1 : ℚ) / (2 : ℚ) ^ (scaleBand x) := by
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx0
  have hp : 0 < x.num.toNat := by omega
  have hnum_eq : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hnum_lt_den : x.num.toNat < x.den := by
    have hxq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    rw [hxq, div_lt_one (by exact_mod_cast x.pos)] at hx1
    have : x.num < (x.den : Int) := by exact_mod_cast hx1
    omega
  set q := (x.den - 1) / x.num.toNat
  have hq_pos : 0 < q := Nat.div_pos (by omega) hp
  have hq_ne : q ≠ 0 := Nat.ne_of_gt hq_pos
  have hlog_le : 2 ^ Nat.log2 q ≤ q := (Nat.le_log2 hq_ne).mp le_rfl
  have hlog_lt : q < 2 ^ (Nat.log2 q + 1) := (Nat.log2_lt hq_ne).mp (Nat.lt_succ_self _)
  have hmul_le : 2 ^ Nat.log2 q * x.num.toNat ≤ x.den - 1 := by
    calc 2 ^ Nat.log2 q * x.num.toNat ≤ q * x.num.toNat := Nat.mul_le_mul_right _ hlog_le
      _ ≤ x.den - 1 := Nat.div_mul_le_self _ _
  have hmul_lt : x.den ≤ 2 ^ (Nat.log2 q + 1) * x.num.toNat := by
    have hdm := Nat.div_add_mod (x.den - 1) x.num.toNat
    have hrm := Nat.mod_lt (x.den - 1) hp
    have hden1 : 1 ≤ x.den := x.pos
    have hle1 : q + 1 ≤ 2 ^ (Nat.log2 q + 1) := hlog_lt
    have hm2 := Nat.mul_le_mul_right x.num.toNat hle1
    have hmul_q : x.num.toNat * q + (x.den - 1) % x.num.toNat = x.den - 1 := hdm
    have hcomm : q * x.num.toNat = x.num.toNat * q := Nat.mul_comm _ _
    have hstep : x.den ≤ (q + 1) * x.num.toNat := by
      have : (q + 1) * x.num.toNat = q * x.num.toNat + x.num.toNat := by ring
      omega
    exact Nat.le_trans hstep hm2
  have hxq : x = (x.num.toNat : ℚ) / (x.den : ℚ) := by
    have := (Rat.num_div_den x).symm
    have hcast : (x.num : ℚ) = (x.num.toNat : ℚ) := by exact_mod_cast hnum_eq.symm
    rwa [hcast] at this
  have hden_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
  unfold scaleBand
  change (1 : ℚ) / (2 : ℚ) ^ (Nat.log2 q + 1) ≤ x ∧ x < (1 : ℚ) / (2 : ℚ) ^ (Nat.log2 q)
  rw [hxq]
  constructor
  · rw [div_le_div_iff₀ (two_pow_rat_pos _) hden_pos]
    have hcast : (x.den : ℚ) ≤ (2 : ℚ) ^ (Nat.log2 q + 1) * (x.num.toNat : ℚ) := by
      exact_mod_cast hmul_lt
    linarith
  · rw [div_lt_div_iff₀ hden_pos (two_pow_rat_pos _)]
    have hstrict : 2 ^ Nat.log2 q * x.num.toNat < x.den := by omega
    have hcast : (2 : ℚ) ^ (Nat.log2 q) * (x.num.toNat : ℚ) < (x.den : ℚ) := by
      exact_mod_cast hstrict
    linarith

/-- Uniqueness of the scale band `n` containing `x`: if `1 / 2^(n + 1) ≤ x < 1 / 2^n`, then
`scaleBand x = n`. -/
theorem scaleBand_eq_of_bounds {x : ℚ} {n : Nat}
    (hlo : (1 : ℚ) / (2 : ℚ) ^ (n + 1) ≤ x) (hhi : x < (1 : ℚ) / (2 : ℚ) ^ n) :
    scaleBand x = n := by
  have hx0 : 0 < x := lt_of_lt_of_le (div_pos zero_lt_one (two_pow_rat_pos _)) hlo
  have h1 : (1 : ℚ) / (2 : ℚ) ^ n ≤ 1 := by
    rw [div_le_one (two_pow_rat_pos n)]
    have : (1 : Nat) ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast this
  have hx1 : x < 1 := lt_of_lt_of_le hhi h1
  have ⟨hb_lo, hb_hi⟩ := scaleBand_bounds hx0 hx1
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : scaleBand x + 1 ≤ n := hlt
    have hpow : (2 : ℚ) ^ (scaleBand x + 1) ≤ (2 : ℚ) ^ n := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
    have hdiv : (1 : ℚ) / (2 : ℚ) ^ n ≤ (1 : ℚ) / (2 : ℚ) ^ (scaleBand x + 1) :=
      one_div_le_one_div_of_le (two_pow_rat_pos _) hpow
    linarith
  · have hle : n + 1 ≤ scaleBand x := hgt
    have hpow : (2 : ℚ) ^ (n + 1) ≤ (2 : ℚ) ^ (scaleBand x) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
    have hdiv : (1 : ℚ) / (2 : ℚ) ^ (scaleBand x) ≤ (1 : ℚ) / (2 : ℚ) ^ (n + 1) :=
      one_div_le_one_div_of_le (two_pow_rat_pos _) hpow
    linarith

/-- Exact rational tent-bump embedding `f_R(x)` for a verifier relation `R : Word → Word → Bool`
with polynomial witness length `p(n) = cw * (n + 1) ^ kw`.
On each micro-interval `J_{u, w} = [N / 2^Q, (N + 1) / 2^Q]` (`Q = 2n + 1 + p(n)`),
`f_R(x) = 2^{p(n)} · min(x - L, R - x)` if `R u w = true` and `0` otherwise. -/
def tentFnVal (R : Word → Word → Bool) (cw kw : Nat) (x : ℚ) : ℚ :=
  if 0 < x ∧ x < 1 then
    let n := scaleBand x
    let pn := cw * (n + 1) ^ kw
    let Q := 2 * n + 1 + pn
    let N := (x.num.toNat * 2 ^ Q) / x.den
    let Nbits := bitsOfNat (pn + n + 1) N
    let w := Nbits.take pn
    let u := (Nbits.drop pn).take n
    if R u w then
      let L : ℚ := (N : ℚ) / (2 : ℚ) ^ Q
      let R_end : ℚ := ((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q
      (2 : ℚ) ^ pn * min (x - L) (R_end - x)
    else 0
  else 0

/-- Exact dyadic evaluator `tentApproxEval R cw kw d k` for the tent-bump function `f_R`:
returns `0` whenever `d ≤ 0`, `d ≥ 1`, `d < 2^{-k}`, or `d` is an endpoint of precision `≤ Q`,
and returns the exact dyadic tent value otherwise using at most ONE evaluation of `R`. -/
def tentApproxEval (R : Word → Word → Bool) (cw kw : Nat) (d : Dyadic) (k : Nat) : Dyadic :=
  if d.num ≤ 0 then Dyadic.zero
  else
    let numBits := encodeNatB d.num.toNat
    let L := numBits.length
    if d.prec < L then Dyadic.zero
    else
      let n := d.prec - L
      if k ≤ n then Dyadic.zero
      else
        let pn := cw * (n + 1) ^ kw
        let Q := 2 * n + 1 + pn
        if d.prec ≤ Q then Dyadic.zero
        else
          let s := d.prec - Q
          let Nbits := numBits.drop s
          let w := Nbits.take pn
          let u := (Nbits.drop pn).take n
          if R u w then
            let rem := decodeNatB (numBits.take s)
            let comp := 2 ^ s - rem
            ⟨((min rem comp : Nat) : Int), d.prec - pn⟩
          else Dyadic.zero

/-- Exact micro-interval bounds for `N = (x.num.toNat * 2^Q) / x.den` when `0 < x < 1`. -/
theorem tent_micro_bounds {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) (cw kw : Nat) :
    let n := scaleBand x
    let pn := cw * (n + 1) ^ kw
    let Q := 2 * n + 1 + pn
    let N := (x.num.toNat * 2 ^ Q) / x.den
    (N : ℚ) / (2 : ℚ) ^ Q ≤ x ∧
    x < ((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q ∧
    2 ^ (pn + n) ≤ N ∧
    N < 2 ^ (pn + n + 1) := by
  intro n pn Q N
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx0
  have hnum_eq : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hxq : x = (x.num.toNat : ℚ) / (x.den : ℚ) := by
    have := (Rat.num_div_den x).symm
    have hc : (x.num : ℚ) = (x.num.toNat : ℚ) := by exact_mod_cast hnum_eq.symm
    rwa [hc] at this
  have hden_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
  have hQ_pos := two_pow_rat_pos Q
  have hle_nat : N * x.den ≤ x.num.toNat * 2 ^ Q := Nat.div_mul_le_self _ _
  have hlt_nat : x.num.toNat * 2 ^ Q < (N + 1) * x.den := by
    have hdm := Nat.div_add_mod (x.num.toNat * 2 ^ Q) x.den
    have hrm := Nat.mod_lt (x.num.toNat * 2 ^ Q) x.pos
    have hcomm : N * x.den = x.den * N := Nat.mul_comm _ _
    have hexp : (N + 1) * x.den = N * x.den + x.den := by ring
    dsimp only [N] at hcomm hexp ⊢
    omega
  have hL : (N : ℚ) / (2 : ℚ) ^ Q ≤ x := by
    rw [hxq, div_le_div_iff₀ hQ_pos hden_pos]
    exact_mod_cast hle_nat
  have hR : x < ((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q := by
    rw [hxq, div_lt_div_iff₀ hden_pos hQ_pos]
    exact_mod_cast hlt_nat
  have ⟨hblo, hbhi⟩ := scaleBand_bounds hx0 hx1
  change (1 : ℚ) / (2 : ℚ) ^ (n + 1) ≤ x at hblo
  change x < (1 : ℚ) / (2 : ℚ) ^ n at hbhi
  have hpowQ1 : (2 : ℚ) ^ Q = (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (pn + n) := by
    rw [← pow_add]; congr 1; omega
  have hpowQ2 : (2 : ℚ) ^ Q = (2 : ℚ) ^ n * (2 : ℚ) ^ (pn + n + 1) := by
    rw [← pow_add]; congr 1; omega
  have hNlo : 2 ^ (pn + n) ≤ N := by
    have h1 : (2 : ℚ) ^ (pn + n) ≤ (x.num.toNat : ℚ) * (2 : ℚ) ^ Q / (x.den : ℚ) := by
      have hmul := mul_le_mul_of_nonneg_right hblo (le_of_lt hQ_pos)
      rw [hxq, div_mul_eq_mul_div, div_mul_eq_mul_div, hpowQ1] at hmul
      have hpos1 := two_pow_rat_ne_zero (n + 1)
      have hsimp : (1 : ℚ) * ((2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (pn + n)) / (2 : ℚ) ^ (n + 1) =
          (2 : ℚ) ^ (pn + n) := by field_simp [hpos1]
      rw [hsimp] at hmul
      rwa [← hpowQ1] at hmul
    rw [le_div_iff₀ hden_pos] at h1
    have h1n : 2 ^ (pn + n) * x.den ≤ x.num.toNat * 2 ^ Q := by exact_mod_cast h1
    exact (Nat.le_div_iff_mul_le x.pos).mpr h1n
  have hNhi : N < 2 ^ (pn + n + 1) := by
    have h1 : (x.num.toNat : ℚ) * (2 : ℚ) ^ Q / (x.den : ℚ) < (2 : ℚ) ^ (pn + n + 1) := by
      have hmul := mul_lt_mul_of_pos_right hbhi hQ_pos
      rw [hxq, div_mul_eq_mul_div, div_mul_eq_mul_div, hpowQ2] at hmul
      have hposn := two_pow_rat_ne_zero n
      have hsimp : (1 : ℚ) * ((2 : ℚ) ^ n * (2 : ℚ) ^ (pn + n + 1)) / (2 : ℚ) ^ n =
          (2 : ℚ) ^ (pn + n + 1) := by field_simp [hposn]
      rw [hsimp] at hmul
      rwa [← hpowQ2] at hmul
    rw [div_lt_iff₀ hden_pos] at h1
    have h1n : x.num.toNat * 2 ^ Q < 2 ^ (pn + n + 1) * x.den := by exact_mod_cast h1
    exact (Nat.div_lt_iff_lt_mul x.pos).mpr h1n
  exact ⟨hL, hR, hNlo, hNhi⟩

/-- Range bound on `tentFnVal`: for every `x : ℚ`, `0 ≤ tentFnVal R cw kw x ≤ 1 / 2^(2 * scaleBand x + 2)`
when `0 < x < 1` (and `= 0` otherwise), so in particular `0 ≤ tentFnVal R cw kw x ≤ 1`. -/
theorem tentFnVal_bounds (R : Word → Word → Bool) (cw kw : Nat) (x : ℚ) :
    0 ≤ tentFnVal R cw kw x ∧
    (0 < x → x < 1 → tentFnVal R cw kw x ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * scaleBand x + 2)) ∧
    tentFnVal R cw kw x ≤ 1 := by
  unfold tentFnVal
  by_cases h : 0 < x ∧ x < 1
  · simp only [h]
    have ⟨hL, hR_end, _, _⟩ := tent_micro_bounds h.1 h.2 cw kw
    set n := scaleBand x
    set pn := cw * (n + 1) ^ kw
    set Q := 2 * n + 1 + pn
    set N := (x.num.toNat * 2 ^ Q) / x.den
    set Nbits := bitsOfNat (pn + n + 1) N
    set w := Nbits.take pn
    set u := (Nbits.drop pn).take n
    by_cases hR : R u w = true
    · simp only [hR, ↓reduceIte]
      have hmin0 : 0 ≤ min (x - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - x) :=
        le_min (sub_nonneg.mpr hL) (sub_nonneg.mpr (le_of_lt hR_end))
      have hmin_le : min (x - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - x) ≤
          (1 : ℚ) / (2 : ℚ) ^ (Q + 1) := by
        have hsum : (x - (N : ℚ) / (2 : ℚ) ^ Q) + (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - x) =
            (1 : ℚ) / (2 : ℚ) ^ Q := by
          push_cast; ring
        have h2m : 2 * min (x - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - x) ≤
            (1 : ℚ) / (2 : ℚ) ^ Q := by
          linarith [min_le_left (x - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - x),
            min_le_right (x - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - x)]
        rw [pow_succ, ← div_div]; linarith
      have hval_le : (2 : ℚ) ^ pn * min (x - (N : ℚ) / (2 : ℚ) ^ Q)
          (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - x) ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * n + 2) := by
        have h1 := mul_le_mul_of_nonneg_left hmin_le (le_of_lt (two_pow_rat_pos pn))
        have hpow : (2 : ℚ) ^ (Q + 1) = (2 : ℚ) ^ pn * (2 : ℚ) ^ (2 * n + 2) := by
          rw [← pow_add]; congr 1; omega
        have hsimp : (2 : ℚ) ^ pn * ((1 : ℚ) / (2 : ℚ) ^ (Q + 1)) = (1 : ℚ) / (2 : ℚ) ^ (2 * n + 2) := by
          rw [hpow]; have hpn := two_pow_rat_ne_zero pn; field_simp [hpn]
        linarith
      have hle1 : (1 : ℚ) / (2 : ℚ) ^ (2 * n + 2) ≤ 1 := by
        rw [div_le_one (two_pow_rat_pos _)]
        have : (1 : Nat) ≤ 2 ^ (2 * n + 2) := Nat.one_le_pow _ _ (by decide)
        exact_mod_cast this
      exact ⟨mul_nonneg (le_of_lt (two_pow_rat_pos pn)) hmin0, fun _ _ => hval_le, le_trans hval_le hle1⟩
    · simp only [hR]
      exact ⟨le_rfl, fun _ _ => div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _)), zero_le_one⟩
  · simp only [h, ↓reduceIte]
    exact ⟨le_rfl, fun hx0 hx1 => False.elim (h ⟨hx0, hx1⟩), zero_le_one⟩

/-- Whenever `x = (M : ℚ) / (2 : ℚ) ^ P` with `P ≤ 2 * scaleBand x + 1 + cw * (scaleBand x + 1) ^ kw`
(for `0 < x < 1`), `tentFnVal R cw kw x = 0` because `x` sits on a micro-interval endpoint. -/
theorem tentFnVal_eq_zero_of_dyadic_endpoint (R : Word → Word → Bool) (cw kw : Nat) {x : ℚ}
    (hx0 : 0 < x) (hx1 : x < 1) {M P : Nat}
    (hx : x = (M : ℚ) / (2 : ℚ) ^ P)
    (hP : P ≤ 2 * scaleBand x + 1 + cw * (scaleBand x + 1) ^ kw) :
    tentFnVal R cw kw x = 0 := by
  unfold tentFnVal
  simp only [hx0, hx1, and_self, ↓reduceIte]
  set n := scaleBand x
  set pn := cw * (n + 1) ^ kw
  set Q := 2 * n + 1 + pn
  have hQ_eq : (x.num.toNat * 2 ^ Q) / x.den = M * 2 ^ (Q - P) := by
    have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx0
    have hnum_eq : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    have hxq : x = (x.num.toNat : ℚ) / (x.den : ℚ) := by
      have := (Rat.num_div_den x).symm
      have hc : (x.num : ℚ) = (x.num.toNat : ℚ) := by exact_mod_cast hnum_eq.symm
      rwa [hc] at this
    have hden_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
    have hpow : (2 : ℚ) ^ Q = (2 : ℚ) ^ P * (2 : ℚ) ^ (Q - P) := by
      rw [← pow_add, Nat.add_sub_of_le hP]
    have hcross : (x.num.toNat : ℚ) * (2 : ℚ) ^ Q = ((M * 2 ^ (Q - P) : Nat) : ℚ) * (x.den : ℚ) := by
      have h1 : (x.num.toNat : ℚ) / (x.den : ℚ) = (M : ℚ) / (2 : ℚ) ^ P := hxq.symm.trans hx
      have h2 := (div_eq_div_iff (ne_of_gt hden_pos) (two_pow_rat_ne_zero P)).mp h1
      calc (x.num.toNat : ℚ) * (2 : ℚ) ^ Q
          = ((x.num.toNat : ℚ) * (2 : ℚ) ^ P) * (2 : ℚ) ^ (Q - P) := by rw [hpow]; ring
        _ = ((M : ℚ) * (x.den : ℚ)) * (2 : ℚ) ^ (Q - P) := by rw [h2]
        _ = ((M * 2 ^ (Q - P) : Nat) : ℚ) * (x.den : ℚ) := by push_cast; ring
    have hnat : x.num.toNat * 2 ^ Q = (M * 2 ^ (Q - P)) * x.den := by exact_mod_cast hcross
    rw [hnat, Nat.mul_div_cancel _ x.pos]
  split_ifs with hR
  · rw [hQ_eq]
    have hL_eq : ((M * 2 ^ (Q - P) : Nat) : ℚ) / (2 : ℚ) ^ Q = x := by
      rw [hx]
      have hpow : (2 : ℚ) ^ Q = (2 : ℚ) ^ P * (2 : ℚ) ^ (Q - P) := by
        rw [← pow_add, Nat.add_sub_of_le hP]
      push_cast
      rw [hpow]
      have h1 := two_pow_rat_ne_zero P
      have h2 := two_pow_rat_ne_zero (Q - P)
      field_simp [h1, h2]
    rw [hL_eq, sub_self]
    have hpos : (0 : ℚ) ≤ (((M * 2 ^ (Q - P) + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - x) := by
      rw [← hL_eq, ← sub_div]
      have hsub1 : ((((M * 2 ^ (Q - P) + 1 : Nat) : ℚ) - ((M * 2 ^ (Q - P) : Nat) : ℚ)) / (2 : ℚ) ^ Q) =
          (1 : ℚ) / (2 : ℚ) ^ Q := by push_cast; ring
      rw [hsub1]
      exact div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos Q))
    rw [min_eq_left hpos, mul_zero]
  · rfl

/-- At every inverse power of two `1 / 2^k`, `tentFnVal R cw kw (1 / 2^k) = 0`. -/
theorem tentFnVal_inv_two_pow (R : Word → Word → Bool) (cw kw k : Nat) :
    tentFnVal R cw kw ((1 : ℚ) / (2 : ℚ) ^ k) = 0 := by
  cases k with
  | zero => simp [tentFnVal]
  | succ m =>
      have hx0 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ (m + 1) := div_pos zero_lt_one (two_pow_rat_pos _)
      have hx1 : (1 : ℚ) / (2 : ℚ) ^ (m + 1) < 1 := by
        rw [div_lt_one (two_pow_rat_pos _)]
        have : 1 < 2 ^ (m + 1) := Nat.one_lt_two_pow (by omega)
        exact_mod_cast this
      have hsb : scaleBand ((1 : ℚ) / (2 : ℚ) ^ (m + 1)) = m := by
        refine scaleBand_eq_of_bounds le_rfl ?_
        rw [div_lt_div_iff₀ (two_pow_rat_pos _) (two_pow_rat_pos _), pow_succ]
        linarith [two_pow_rat_pos m]
      refine tentFnVal_eq_zero_of_dyadic_endpoint R cw kw hx0 hx1 (M := 1) (P := m + 1) (by simp) ?_
      rw [hsb]; omega

/-- Tail height bound: whenever `0 ≤ x ≤ 1 / 2 ^ k`, `tentFnVal R cw kw x ≤ 1 / 2 ^ (2 * k + 2)`. -/
theorem tentFnVal_le_of_le_pow (R : Word → Word → Bool) (cw kw k : Nat) {x : ℚ}
    (hx0 : 0 ≤ x) (hxk : x ≤ (1 : ℚ) / (2 : ℚ) ^ k) :
    tentFnVal R cw kw x ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) := by
  by_cases h0 : x = 0
  · subst h0; simp [tentFnVal]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    by_cases h1 : x = (1 : ℚ) / (2 : ℚ) ^ k
    · rw [h1, tentFnVal_inv_two_pow]; exact div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))
    · have hx_lt : x < (1 : ℚ) / (2 : ℚ) ^ k := lt_of_le_of_ne hxk h1
      have h1k : (1 : ℚ) / (2 : ℚ) ^ k ≤ 1 := by
        rw [div_le_one (two_pow_rat_pos k)]
        have : (1 : Nat) ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        exact_mod_cast this
      have hxlt1 : x < 1 := lt_of_lt_of_le hx_lt h1k
      have hsb_ge : k ≤ scaleBand x := by
        by_contra hlt
        have hle : scaleBand x + 1 ≤ k := Nat.lt_of_not_le hlt
        have ⟨hlo, _⟩ := scaleBand_bounds hx_pos hxlt1
        have hpow : (2 : ℚ) ^ (scaleBand x + 1) ≤ (2 : ℚ) ^ k := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
        have hdiv : (1 : ℚ) / (2 : ℚ) ^ k ≤ (1 : ℚ) / (2 : ℚ) ^ (scaleBand x + 1) :=
          one_div_le_one_div_of_le (two_pow_rat_pos _) hpow
        linarith
      have hbd := (tentFnVal_bounds R cw kw x).2.1 hx_pos hxlt1
      have hpow : (2 : ℚ) ^ (2 * k + 2) ≤ (2 : ℚ) ^ (2 * scaleBand x + 2) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      exact le_trans hbd (one_div_le_one_div_of_le (two_pow_rat_pos _) hpow)

/-- Explicit polynomial modulus parameters for `tentRealFn`. -/
def tentModC (cw : Nat) : Nat := cw + 2

/-- Explicit polynomial modulus degree for `tentRealFn`. -/
def tentModK (kw : Nat) : Nat := max kw 1

/-- Lipschitz bound of `tentFnVal` on `[1 / 2^(k + 1), 1]` with constant `2 ^ (cw * (k + 1) ^ kw)`. -/
theorem tentFnVal_lipschitz_above (R : Word → Word → Bool) (cw kw k : Nat) {x y : ℚ}
    (hxlo : (1 : ℚ) / (2 : ℚ) ^ (k + 1) ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    |tentFnVal R cw kw y - tentFnVal R cw kw x| ≤ (2 : ℚ) ^ (cw * (k + 1) ^ kw) * (y - x) := by
  set S := cw * (k + 1) ^ kw
  have hSpos : (0 : ℚ) ≤ (2 : ℚ) ^ S := le_of_lt (two_pow_rat_pos S)
  have hx0 : 0 < x := lt_of_lt_of_le (div_pos zero_lt_one (two_pow_rat_pos _)) hxlo
  have hband_le : ∀ z : ℚ, (1 : ℚ) / (2 : ℚ) ^ (k + 1) ≤ z → z < 1 → scaleBand z ≤ k := by
    intro z hzlo hz1
    have hz0 : 0 < z := lt_of_lt_of_le (div_pos zero_lt_one (two_pow_rat_pos _)) hzlo
    have ⟨_, hbhi⟩ := scaleBand_bounds hz0 hz1
    by_contra hgt
    have hle : k + 1 ≤ scaleBand z := Nat.lt_of_not_le hgt
    have hpow : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ scaleBand z := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
    have hdiv : (1 : ℚ) / (2 : ℚ) ^ scaleBand z ≤ (1 : ℚ) / (2 : ℚ) ^ (k + 1) :=
      one_div_le_one_div_of_le (two_pow_rat_pos _) hpow
    linarith
  have hside : ∀ z : ℚ, (1 : ℚ) / (2 : ℚ) ^ (k + 1) ≤ z → z < 1 →
      let n := scaleBand z
      let pn := cw * (n + 1) ^ kw
      let Q := 2 * n + 1 + pn
      let N := (z.num.toNat * 2 ^ Q) / z.den
      tentFnVal R cw kw z ≤ (2 : ℚ) ^ S * (z - (N : ℚ) / (2 : ℚ) ^ Q) ∧
      tentFnVal R cw kw z ≤ (2 : ℚ) ^ S * (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - z) := by
    intro z hzlo hz1 n pn Q N
    have hz0 : 0 < z := lt_of_lt_of_le (div_pos zero_lt_one (two_pow_rat_pos _)) hzlo
    have ⟨hL, hR_end, _, _⟩ := tent_micro_bounds hz0 hz1 cw kw
    have hnle : n ≤ k := hband_le z hzlo hz1
    have hpn_le : pn ≤ S := Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) kw)
    have hpow_le : (2 : ℚ) ^ pn ≤ (2 : ℚ) ^ S := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpn_le
    unfold tentFnVal
    simp only [hz0, hz1, and_self, ↓reduceIte]
    split_ifs
    · have hmin0 : 0 ≤ min (z - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - z) :=
        le_min (sub_nonneg.mpr hL) (sub_nonneg.mpr (le_of_lt hR_end))
      constructor
      · calc (2 : ℚ) ^ pn * min (z - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - z)
            ≤ (2 : ℚ) ^ S * min (z - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - z) :=
              mul_le_mul_of_nonneg_right hpow_le hmin0
          _ ≤ (2 : ℚ) ^ S * (z - (N : ℚ) / (2 : ℚ) ^ Q) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hSpos
      · calc (2 : ℚ) ^ pn * min (z - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - z)
            ≤ (2 : ℚ) ^ S * min (z - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - z) :=
              mul_le_mul_of_nonneg_right hpow_le hmin0
          _ ≤ (2 : ℚ) ^ S * (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - z) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hSpos
    · exact ⟨mul_nonneg hSpos (sub_nonneg.mpr hL), mul_nonneg hSpos (sub_nonneg.mpr (le_of_lt hR_end))⟩
  by_cases hy_eq1 : y = 1
  · subst hy_eq1
    have hfy : tentFnVal R cw kw 1 = 0 := by simp [tentFnVal]
    rw [hfy, zero_sub, abs_neg, abs_of_nonneg (tentFnVal_bounds R cw kw x).1]
    by_cases hx_eq1 : x = 1
    · subst hx_eq1; simp [tentFnVal]
    · have hx1 : x < 1 := lt_of_le_of_ne hxy hx_eq1
      have ⟨_, _, _, hNhi⟩ := tent_micro_bounds hx0 hx1 cw kw
      set nx := scaleBand x
      set pnx := cw * (nx + 1) ^ kw
      set Qx := 2 * nx + 1 + pnx
      set Nx := (x.num.toNat * 2 ^ Qx) / x.den
      have hRx_le : ((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx ≤ 1 := by
        rw [div_le_one (two_pow_rat_pos Qx)]
        have h1 : Nx + 1 ≤ 2 ^ (pnx + nx + 1) := hNhi
        have h2 : 2 ^ (pnx + nx + 1) ≤ 2 ^ Qx := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast Nat.le_trans h1 h2
      have hxR := (hside x hxlo hx1).2
      have hmono : (2 : ℚ) ^ S * (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - x) ≤ (2 : ℚ) ^ S * (1 - x) :=
        mul_le_mul_of_nonneg_left (by linarith) hSpos
      exact le_trans hxR hmono
  · have hy1_lt : y < 1 := lt_of_le_of_ne hy1 hy_eq1
    have hx1_lt : x < 1 := lt_of_le_of_lt hxy hy1_lt
    have hylo : (1 : ℚ) / (2 : ℚ) ^ (k + 1) ≤ y := le_trans hxlo hxy
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    set nx := scaleBand x; set pnx := cw * (nx + 1) ^ kw
    set Qx := 2 * nx + 1 + pnx; set Nx := (x.num.toNat * 2 ^ Qx) / x.den
    set ny := scaleBand y; set pny := cw * (ny + 1) ^ kw
    set Qy := 2 * ny + 1 + pny; set Ny := (y.num.toNat * 2 ^ Qy) / y.den
    have ⟨hLx, hRx, hNxlo, hNxhi⟩ := tent_micro_bounds hx0 hx1_lt cw kw
    have ⟨hLy, hRy, hNylo, hNyhi⟩ := tent_micro_bounds hy0 hy1_lt cw kw
    by_cases hsame : nx = ny ∧ Nx = Ny
    · rcases hsame with ⟨hn_eq, hN_eq⟩
      have hnx_le : nx ≤ k := hband_le x hxlo hx1_lt
      have hpn_le : pnx ≤ S := Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega : nx + 1 ≤ k + 1) kw)
      have hpow_le : (2 : ℚ) ^ pnx ≤ (2 : ℚ) ^ S := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpn_le
      unfold tentFnVal
      simp only [hx0, hx1_lt, hy0, hy1_lt, and_self, ↓reduceIte]
      change |((if R ((bitsOfNat (pny + ny + 1) Ny).drop pny |>.take ny) ((bitsOfNat (pny + ny + 1) Ny).take pny)
          then (2 : ℚ) ^ pny * min (y - (Ny : ℚ) / (2 : ℚ) ^ Qy) (((Ny + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qy - y) else 0) -
        (if R ((bitsOfNat (pnx + nx + 1) Nx).drop pnx |>.take nx) ((bitsOfNat (pnx + nx + 1) Nx).take pnx)
          then (2 : ℚ) ^ pnx * min (x - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - x) else 0))| ≤ _
      have hpny_eq : pny = pnx := by dsimp only [pny, pnx]; rw [hn_eq]
      have hQy_eq : Qy = Qx := by dsimp only [Qy, Qx]; rw [hn_eq, hpny_eq]
      rw [← hn_eq, hpny_eq, hQy_eq, ← hN_eq]
      split_ifs
      · rw [← mul_sub, abs_mul, abs_of_pos (two_pow_rat_pos pnx)]
        have hmin_diff : |min (y - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - y) -
            min (x - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - x)| ≤ y - x := by
          rw [abs_le]
          constructor
          · have h1 : min (x - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - x) - (y - x) ≤
                y - (Nx : ℚ) / (2 : ℚ) ^ Qx := by
              linarith [min_le_left (x - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - x)]
            have h2 : min (x - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - x) - (y - x) ≤
                ((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - y := by
              linarith [min_le_right (x - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - x)]
            linarith [le_min h1 h2]
          · have h1 : min (y - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - y) - (y - x) ≤
                x - (Nx : ℚ) / (2 : ℚ) ^ Qx := by
              linarith [min_le_left (y - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - y)]
            have h2 : min (y - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - y) - (y - x) ≤
                ((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - x := by
              linarith [min_le_right (y - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - y)]
            linarith [le_min h1 h2]
        calc (2 : ℚ) ^ pnx * |min (y - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - y) -
              min (x - (Nx : ℚ) / (2 : ℚ) ^ Qx) (((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx - x)|
            ≤ (2 : ℚ) ^ pnx * (y - x) := mul_le_mul_of_nonneg_left hmin_diff (le_of_lt (two_pow_rat_pos pnx))
          _ ≤ (2 : ℚ) ^ S * (y - x) := mul_le_mul_of_nonneg_right hpow_le (sub_nonneg.mpr hxy)
      · rw [sub_self, abs_zero]; exact mul_nonneg hSpos (sub_nonneg.mpr hxy)
    · -- Different micro-intervals: prove `R_x ≤ L_y` so `0 ≤ f(x), f(y) ≤ 2^S * (y - x)`.
      have hRx_le_Ly : ((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx ≤ (Ny : ℚ) / (2 : ℚ) ^ Qy := by
        by_cases hneq : nx = ny
        · have hNne : Nx ≠ Ny := fun h => hsame ⟨hneq, h⟩
          have hpny_eq : pny = pnx := by dsimp only [pny, pnx]; rw [hneq]
          have hQy_eq : Qy = Qx := by dsimp only [Qy, Qx]; rw [hneq, hpny_eq]
          have hNle : Nx ≤ Ny := by
            have h1 : (Nx : ℚ) / (2 : ℚ) ^ Qx < ((Ny + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx :=
              calc (Nx : ℚ) / (2 : ℚ) ^ Qx ≤ x := hLx
                _ ≤ y := hxy
                _ < ((Ny + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qy := hRy
                _ = ((Ny + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx := by rw [hQy_eq]
            rw [div_lt_div_iff_of_pos_right (two_pow_rat_pos Qx)] at h1
            have : Nx < Ny + 1 := by exact_mod_cast h1
            omega
          have hNlt : Nx + 1 ≤ Ny := by omega
          rw [hQy_eq, div_le_div_iff_of_pos_right (two_pow_rat_pos Qx)]
          exact_mod_cast hNlt
        · have hny_lt : ny < nx := by
            have ⟨hx_lo, hx_hi⟩ := scaleBand_bounds hx0 hx1_lt
            have ⟨hy_lo, hy_hi⟩ := scaleBand_bounds hy0 hy1_lt
            by_contra hge
            have hle : nx + 1 ≤ ny := by omega
            have hpow : (2 : ℚ) ^ (nx + 1) ≤ (2 : ℚ) ^ ny := by
              exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
            have hdiv : (1 : ℚ) / (2 : ℚ) ^ ny ≤ (1 : ℚ) / (2 : ℚ) ^ (nx + 1) :=
              one_div_le_one_div_of_le (two_pow_rat_pos _) hpow
            linarith
          have hRx_band : ((Nx + 1 : Nat) : ℚ) / (2 : ℚ) ^ Qx ≤ (1 : ℚ) / (2 : ℚ) ^ nx := by
            rw [div_le_div_iff₀ (two_pow_rat_pos Qx) (two_pow_rat_pos nx)]
            have hpow : (2 : ℚ) ^ Qx = (2 : ℚ) ^ nx * (2 : ℚ) ^ (pnx + nx + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]
            have h1 : ((Nx + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ (pnx + nx + 1) := by exact_mod_cast hNxhi
            nlinarith [two_pow_rat_pos nx]
          have hband_sep : (1 : ℚ) / (2 : ℚ) ^ nx ≤ (1 : ℚ) / (2 : ℚ) ^ (ny + 1) := by
            have hpow : (2 : ℚ) ^ (ny + 1) ≤ (2 : ℚ) ^ nx := by
              exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
            exact one_div_le_one_div_of_le (two_pow_rat_pos _) hpow
          have hband_Ly : (1 : ℚ) / (2 : ℚ) ^ (ny + 1) ≤ (Ny : ℚ) / (2 : ℚ) ^ Qy := by
            rw [div_le_div_iff₀ (two_pow_rat_pos _) (two_pow_rat_pos Qy)]
            have hpow : (2 : ℚ) ^ Qy = (2 : ℚ) ^ (ny + 1) * (2 : ℚ) ^ (pny + ny) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]
            have h1 : (2 : ℚ) ^ (pny + ny) ≤ (Ny : ℚ) := by exact_mod_cast hNylo
            nlinarith [two_pow_rat_pos (ny + 1)]
          exact le_trans hRx_band (le_trans hband_sep hband_Ly)
      have hfx0 := (tentFnVal_bounds R cw kw x).1
      have hfy0 := (tentFnVal_bounds R cw kw y).1
      have hfx_le : tentFnVal R cw kw x ≤ (2 : ℚ) ^ S * (y - x) :=
        le_trans (hside x hxlo hx1_lt).2 (mul_le_mul_of_nonneg_left (by linarith) hSpos)
      have hfy_le : tentFnVal R cw kw y ≤ (2 : ℚ) ^ S * (y - x) :=
        le_trans (hside y hylo hy1_lt).1 (mul_le_mul_of_nonneg_left (by linarith) hSpos)
      rw [abs_le]
      constructor <;> linarith

/-- Global uniform continuity of `tentFnVal` on `[0, 1]` with explicit polynomial modulus
`tentModC cw * (k + 1) ^ tentModK kw`. -/
theorem tentFnVal_uniformCont (R : Word → Word → Bool) (cw kw k : Nat) {x y : ℚ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hdist : |x - y| ≤ (1 : ℚ) / (2 : ℚ) ^ (tentModC cw * (k + 1) ^ tentModK kw)) :
    |tentFnVal R cw kw x - tentFnVal R cw kw y| ≤ (1 : ℚ) / (2 : ℚ) ^ k := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm]; rw [abs_sub_comm] at hdist
    exact this hy0 hy1 hx0 hx1 hdist (le_of_not_ge hxy)
  set M := tentModC cw * (k + 1) ^ tentModK kw
  set S := cw * (k + 1) ^ kw
  have hM_ge : S + k + 1 ≤ M := by
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hp1 : (k + 1) ^ kw ≤ (k + 1) ^ tentModK kw :=
      Nat.pow_le_pow_right hk1 (le_max_left kw 1)
    have hp2 : k + 1 ≤ (k + 1) ^ tentModK kw := by
      dsimp only [tentModK]
      simpa [Nat.pow_one] using Nat.pow_le_pow_right hk1 (le_max_right kw 1)
    have h1 : S ≤ cw * (k + 1) ^ tentModK kw := Nat.mul_le_mul_left cw hp1
    dsimp only [M, tentModC]
    nlinarith
  have hdist_sub : y - x ≤ (1 : ℚ) / (2 : ℚ) ^ M := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    exact hdist
  by_cases hyk : y ≤ (1 : ℚ) / (2 : ℚ) ^ k
  · have hxk : x ≤ (1 : ℚ) / (2 : ℚ) ^ k := le_trans hxy hyk
    have hfx := tentFnVal_le_of_le_pow R cw kw k hx0 hxk
    have hfy := tentFnVal_le_of_le_pow R cw kw k hy0 hyk
    have hfx0 := (tentFnVal_bounds R cw kw x).1
    have hfy0 := (tentFnVal_bounds R cw kw y).1
    have hpow : (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ k :=
      one_div_le_one_div_of_le (two_pow_rat_pos k)
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    rw [abs_le]
    constructor <;> linarith
  · have hy_gt : (1 : ℚ) / (2 : ℚ) ^ k < y := lt_of_not_ge hyk
    have hM_k1 : k + 1 ≤ M := by omega
    have hstep : (1 : ℚ) / (2 : ℚ) ^ M ≤ (1 : ℚ) / (2 : ℚ) ^ (k + 1) :=
      one_div_le_one_div_of_le (two_pow_rat_pos _)
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hM_k1)
    have hxlo : (1 : ℚ) / (2 : ℚ) ^ (k + 1) ≤ x := by
      have hhalf : (1 : ℚ) / (2 : ℚ) ^ k = (1 : ℚ) / (2 : ℚ) ^ (k + 1) + (1 : ℚ) / (2 : ℚ) ^ (k + 1) := by
        rw [pow_succ]; ring
      linarith
    have hlip := tentFnVal_lipschitz_above R cw kw k hxlo hxy hy1
    rw [abs_sub_comm] at hlip
    have hpow : (2 : ℚ) ^ S * ((1 : ℚ) / (2 : ℚ) ^ M) ≤ (1 : ℚ) / (2 : ℚ) ^ k := by
      have h1 : (2 : ℚ) ^ (S + k + 1) ≤ (2 : ℚ) ^ M := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hM_ge
      have h2 : (1 : ℚ) / (2 : ℚ) ^ M ≤ (1 : ℚ) / (2 : ℚ) ^ (S + k + 1) :=
        one_div_le_one_div_of_le (two_pow_rat_pos _) h1
      have h3 : (2 : ℚ) ^ S * ((1 : ℚ) / (2 : ℚ) ^ (S + k + 1)) = (1 : ℚ) / (2 : ℚ) ^ (k + 1) := by
        have hp : (2 : ℚ) ^ (S + k + 1) = (2 : ℚ) ^ S * (2 : ℚ) ^ (k + 1) := by
          rw [← pow_add, Nat.add_assoc]
        rw [hp]; have hSnz := two_pow_rat_ne_zero S; field_simp [hSnz]
      have h4 : (1 : ℚ) / (2 : ℚ) ^ (k + 1) ≤ (1 : ℚ) / (2 : ℚ) ^ k :=
        one_div_le_one_div_of_le (two_pow_rat_pos k) (by rw [pow_succ]; linarith [two_pow_rat_pos k])
      calc (2 : ℚ) ^ S * ((1 : ℚ) / (2 : ℚ) ^ M)
          ≤ (2 : ℚ) ^ S * ((1 : ℚ) / (2 : ℚ) ^ (S + k + 1)) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt (two_pow_rat_pos S))
        _ = (1 : ℚ) / (2 : ℚ) ^ (k + 1) := h3
        _ ≤ (1 : ℚ) / (2 : ℚ) ^ k := h4
    exact le_trans hlip (le_trans (mul_le_mul_of_nonneg_left hdist_sub (le_of_lt (two_pow_rat_pos S))) hpow)

/-- Interior exactness helper for `tentApproxEval_spec`. -/
private theorem tentApproxEval_interior_eq (R : Word → Word → Bool) (cw kw : Nat) (d : Dyadic)
    (hd0 : 0 < d.toRat) (hd1 : d.toRat < 1)
    (hdto : d.toRat = (d.num.toNat : ℚ) / (2 : ℚ) ^ d.prec)
    (hL_le : (encodeNatB d.num.toNat).length ≤ d.prec)
    (hsb : scaleBand d.toRat = d.prec - (encodeNatB d.num.toNat).length)
    (hpQ : ¬ d.prec ≤ 2 * (d.prec - (encodeNatB d.num.toNat).length) + 1 +
      cw * (d.prec - (encodeNatB d.num.toNat).length + 1) ^ kw) :
    let numBits := encodeNatB d.num.toNat
    let L := numBits.length
    let n := d.prec - L
    let pn := cw * (n + 1) ^ kw
    let Q := 2 * n + 1 + pn
    let s := d.prec - Q
    let Nbits := numBits.drop s
    let w := Nbits.take pn
    let u := (Nbits.drop pn).take n
    (if R u w = true then
      ({ num := ((min (decodeNatB (numBits.take s))
          (2 ^ s - decodeNatB (numBits.take s)) : Nat) : Int),
         prec := d.prec - pn } : Dyadic) else Dyadic.zero).toRat = tentFnVal R cw kw d.toRat := by
  intro numBits L n pn Q s Nbits w u
  have hL_le' : L ≤ d.prec := hL_le
  have hQ_lt : Q < d.prec := Nat.lt_of_not_le hpQ
  have hN_len : Nbits.length = pn + n + 1 := by
    dsimp only [Nbits]; rw [List.length_drop]; omega
  have ⟨hrem_eq, hN_eq⟩ := decodeNatB_take_drop numBits s
  rw [decodeNatB_encodeNatB] at hrem_eq hN_eq
  have hN_rat : (d.toRat.num.toNat * 2 ^ Q) / d.toRat.den = d.num.toNat / 2 ^ s := by
    have hnum_p : 0 < d.toRat.num := Rat.num_pos.mpr hd0
    have hnum_e : (d.toRat.num.toNat : Int) = d.toRat.num := Int.toNat_of_nonneg (le_of_lt hnum_p)
    have hxq : d.toRat = (d.toRat.num.toNat : ℚ) / (d.toRat.den : ℚ) := by
      have := (Rat.num_div_den d.toRat).symm
      have hc : (d.toRat.num : ℚ) = (d.toRat.num.toNat : ℚ) := by exact_mod_cast hnum_e.symm
      rwa [hc] at this
    have hcross : (d.toRat.num.toNat : ℚ) / (d.toRat.den : ℚ) =
        (d.num.toNat : ℚ) / (2 : ℚ) ^ d.prec := hxq.symm.trans hdto
    have hden_pos : (0 : ℚ) < (d.toRat.den : ℚ) := by exact_mod_cast d.toRat.pos
    have h2 := (div_eq_div_iff (ne_of_gt hden_pos) (two_pow_rat_ne_zero d.prec)).mp hcross
    have hpow : (2 : ℚ) ^ d.prec = (2 : ℚ) ^ Q * (2 : ℚ) ^ s := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at h2
    have hmul : (d.toRat.num.toNat * 2 ^ Q) * 2 ^ s = d.num.toNat * d.toRat.den := by
      have : ((d.toRat.num.toNat * 2 ^ Q * 2 ^ s : Nat) : ℚ) =
          ((d.num.toNat * d.toRat.den : Nat) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have hpos_s : 0 < 2 ^ s := Nat.pow_pos (by decide)
    calc (d.toRat.num.toNat * 2 ^ Q) / d.toRat.den
        = ((d.toRat.num.toNat * 2 ^ Q) * 2 ^ s) / (d.toRat.den * 2 ^ s) :=
          (Nat.mul_div_mul_right _ _ hpos_s).symm
      _ = (d.num.toNat * d.toRat.den) / (d.toRat.den * 2 ^ s) := by rw [hmul]
      _ = (d.num.toNat * d.toRat.den) / (2 ^ s * d.toRat.den) := by rw [Nat.mul_comm d.toRat.den]
      _ = d.num.toNat / 2 ^ s := Nat.mul_div_mul_right _ _ d.toRat.pos
  have hNbits_eq : Nbits = bitsOfNat (pn + n + 1) ((d.toRat.num.toNat * 2 ^ Q) / d.toRat.den) := by
    rw [hN_rat, ← hN_eq, ← hN_len, bitsOfNat_decodeNatB]
  unfold tentFnVal
  simp only [hd0, hd1, and_self, ↓reduceIte, hsb]
  change Dyadic.toRat (if R u w = true then
      ({ num := ((min (decodeNatB (numBits.take s))
          (2 ^ s - decodeNatB (numBits.take s)) : Nat) : Int),
         prec := d.prec - pn } : Dyadic) else Dyadic.zero) =
    if R (((bitsOfNat (pn + n + 1) ((d.toRat.num.toNat * 2 ^ Q) / d.toRat.den)).drop pn).take n)
         ((bitsOfNat (pn + n + 1) ((d.toRat.num.toNat * 2 ^ Q) / d.toRat.den)).take pn) = true
    then _ else 0
  rw [← hNbits_eq]
  split_ifs with hR
  · rw [hN_rat, hrem_eq]
    set N := d.num.toNat / 2 ^ s
    set rem := d.num.toNat % 2 ^ s
    have hdiv_mod : d.num.toNat = N * 2 ^ s + rem := by
      have hdm := Nat.div_add_mod d.num.toNat (2 ^ s)
      dsimp only [N, rem]
      rw [Nat.mul_comm] at hdm
      exact hdm.symm
    have hrem_le : rem ≤ 2 ^ s := Nat.le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    have hpow_p : (2 : ℚ) ^ d.prec = (2 : ℚ) ^ Q * (2 : ℚ) ^ s := by
      rw [← pow_add]; congr 1; omega
    have hpow_pn : (2 : ℚ) ^ d.prec = (2 : ℚ) ^ pn * (2 : ℚ) ^ (d.prec - pn) := by
      rw [← pow_add]; congr 1; omega
    have hsubL : d.toRat - (N : ℚ) / (2 : ℚ) ^ Q = (rem : ℚ) / (2 : ℚ) ^ d.prec := by
      rw [hdto, hdiv_mod, hpow_p]
      push_cast
      have h1 := two_pow_rat_ne_zero Q; have h2 := two_pow_rat_ne_zero s
      field_simp [h1, h2]; ring
    have hsubR : ((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - d.toRat =
        ((2 ^ s - rem : Nat) : ℚ) / (2 : ℚ) ^ d.prec := by
      rw [hdto, hdiv_mod, hpow_p, Nat.cast_sub hrem_le]
      push_cast
      have h1 := two_pow_rat_ne_zero Q; have h2 := two_pow_rat_ne_zero s
      field_simp [h1, h2]; ring
    have hmin_div : min ((rem : ℚ) / (2 : ℚ) ^ d.prec)
        (((2 ^ s - rem : Nat) : ℚ) / (2 : ℚ) ^ d.prec) =
        ((min rem (2 ^ s - rem) : Nat) : ℚ) / (2 : ℚ) ^ d.prec := by
      rcases le_total rem (2 ^ s - rem) with h | h
      · rw [Nat.min_eq_left h, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h)
          (le_of_lt (two_pow_rat_pos d.prec)))]
      · rw [Nat.min_eq_right h, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h)
          (le_of_lt (two_pow_rat_pos d.prec)))]
    rw [hsubL, hsubR, hmin_div]
    unfold Dyadic.toRat
    push_cast
    rw [hpow_pn]
    have h1 := two_pow_rat_ne_zero pn; have h2 := two_pow_rat_ne_zero (d.prec - pn)
    field_simp [h1, h2]
    dsimp only [pn]
  · simp

/-- Exact agreement between `tentApproxEval R cw kw d k` and `tentFnVal R cw kw d.toRat`:
- whenever `d.toRat ≥ 1 / 2^k` (or `d.toRat ≤ 0` or `d.toRat ≥ 1`), they agree **identically**;
- for ALL dyadics `d`,
  `|(tentApproxEval R cw kw d k).toRat - tentFnVal R cw kw d.toRat| ≤ 1 / 2^(2k + 2)`. -/
theorem tentApproxEval_spec (R : Word → Word → Bool) (cw kw : Nat) (d : Dyadic) (k : Nat) :
    ((1 : ℚ) / (2 : ℚ) ^ k ≤ d.toRat →
      (tentApproxEval R cw kw d k).toRat = tentFnVal R cw kw d.toRat) ∧
    (0 ≤ (tentApproxEval R cw kw d k).toRat ∧ (tentApproxEval R cw kw d k).toRat ≤ 1) ∧
    |(tentApproxEval R cw kw d k).toRat - tentFnVal R cw kw d.toRat| ≤
      (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) := by
  unfold tentApproxEval
  by_cases hneg : d.num ≤ 0
  · simp only [hneg, ↓reduceIte, Dyadic.toRat_zero]
    have hdle : d.toRat ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg) (le_of_lt (two_pow_rat_pos _))
    have hfz : tentFnVal R cw kw d.toRat = 0 := by
      unfold tentFnVal; simp [show ¬(0 < d.toRat ∧ d.toRat < 1) by intro h; linarith]
    rw [hfz, sub_self, abs_zero]
    exact ⟨fun _ => rfl, ⟨le_rfl, zero_le_one⟩,
      div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))⟩
  · simp only [hneg, ↓reduceIte]
    have hnum_pos : 0 < d.num := by omega
    have hm_pos : 0 < d.num.toNat := by omega
    have hm_eq : (d.num.toNat : Int) = d.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    have hdto : d.toRat = (d.num.toNat : ℚ) / (2 : ℚ) ^ d.prec := by
      unfold Dyadic.toRat; congr 1; exact_mod_cast hm_eq.symm
    set numBits := encodeNatB d.num.toNat
    set L := numBits.length
    have ⟨hL_pos, hlo_m, hhi_m⟩ := encodeNatB_length_bounds hm_pos
    by_cases hpL : d.prec < L
    · simp only [hpL, ↓reduceIte, Dyadic.toRat_zero]
      have hdge1 : 1 ≤ d.toRat := by
        rw [hdto, one_le_div (two_pow_rat_pos d.prec)]
        have h1 : 2 ^ d.prec ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast Nat.le_trans h1 hlo_m
      have hfz : tentFnVal R cw kw d.toRat = 0 := by
        unfold tentFnVal; simp [show ¬(0 < d.toRat ∧ d.toRat < 1) by intro h; linarith]
      rw [hfz, sub_self, abs_zero]
      exact ⟨fun _ => rfl, ⟨le_rfl, zero_le_one⟩,
        div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))⟩
    · simp only [hpL, ↓reduceIte]
      set n := d.prec - L
      have hprec_eq : d.prec = n + L := by omega
      have hd0 : 0 < d.toRat := by
        rw [hdto]; exact div_pos (by exact_mod_cast hm_pos) (two_pow_rat_pos _)
      have hblo : (1 : ℚ) / (2 : ℚ) ^ (n + 1) ≤ d.toRat := by
        rw [hdto, div_le_div_iff₀ (two_pow_rat_pos _) (two_pow_rat_pos _)]
        have hL1 : 1 ≤ L := hL_pos
        have hpow : (2 : ℚ) ^ d.prec = (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (L - 1) := by
          rw [← pow_add, show (n + 1) + (L - 1) = d.prec by omega]
        rw [hpow]
        have h1 : (2 : ℚ) ^ (L - 1) ≤ (d.num.toNat : ℚ) := by exact_mod_cast hlo_m
        nlinarith [two_pow_rat_pos (n + 1)]
      have hbhi : d.toRat < (1 : ℚ) / (2 : ℚ) ^ n := by
        rw [hdto, div_lt_div_iff₀ (two_pow_rat_pos _) (two_pow_rat_pos _)]
        have hpow : (2 : ℚ) ^ d.prec = (2 : ℚ) ^ n * (2 : ℚ) ^ L := by
          rw [← pow_add, ← hprec_eq]
        rw [hpow]
        have h1 : (d.num.toNat : ℚ) < (2 : ℚ) ^ L := by exact_mod_cast hhi_m
        nlinarith [two_pow_rat_pos n]
      have hd1 : d.toRat < 1 := by
        have hle1 : (1 : ℚ) / (2 : ℚ) ^ n ≤ 1 := by
          rw [div_le_one (two_pow_rat_pos n)]
          exact_mod_cast Nat.one_le_pow n 2 (by decide)
        exact lt_of_lt_of_le hbhi hle1
      have hsb : scaleBand d.toRat = n := scaleBand_eq_of_bounds hblo hbhi
      by_cases hkn : k ≤ n
      · simp only [hkn, ↓reduceIte, Dyadic.toRat_zero]
        have hdk : d.toRat < (1 : ℚ) / (2 : ℚ) ^ k :=
          lt_of_lt_of_le hbhi (one_div_le_one_div_of_le (two_pow_rat_pos k)
            (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hkn))
        have hle_tail := tentFnVal_le_of_le_pow R cw kw k (le_of_lt hd0) (le_of_lt hdk)
        have hnonneg := (tentFnVal_bounds R cw kw d.toRat).1
        refine ⟨fun hge => False.elim (by linarith), ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [zero_sub, abs_neg, abs_of_nonneg hnonneg]
        exact hle_tail
      · simp only [hkn, ↓reduceIte]
        set pn := cw * (n + 1) ^ kw
        set Q := 2 * n + 1 + pn
        by_cases hpQ : d.prec ≤ Q
        · simp only [hpQ, ↓reduceIte, Dyadic.toRat_zero]
          have hfz : tentFnVal R cw kw d.toRat = 0 :=
            tentFnVal_eq_zero_of_dyadic_endpoint R cw kw hd0 hd1 hdto (by rwa [hsb])
          rw [hfz, sub_self, abs_zero]
          exact ⟨fun _ => rfl, ⟨le_rfl, zero_le_one⟩,
            div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))⟩
        · simp only [hpQ, ↓reduceIte]
          have hExact := tentApproxEval_interior_eq R cw kw d hd0 hd1 hdto
            (Nat.le_of_not_lt hpL) hsb hpQ
          dsimp only at hExact
          rw [hExact, sub_self, abs_zero]
          have hbd := tentFnVal_bounds R cw kw d.toRat
          exact ⟨fun _ => rfl, ⟨hbd.1, hbd.2.2⟩,
            div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))⟩

/-- Word-level micro-tent peak formula for the active branch of `core_tentApproxEval`. -/
private def tentPeakWord (sW pnW magW precW : Word) : Word :=
  let remW := trimZerosW (takeUnary sW magW)
  let compW := subNatB (pow2NatB sW.length) remW
  let minW := if ltNatB remW compW then remW else compW
  pairWord (mkIntB false minW) (dropUnary pnW precW)

/-- Exact specification of `tentPeakWord` on unary `sW`, `pnW`, `precW`. -/
private theorem tentPeakWord_spec (s pn prec : Nat) (mag : Word) :
    tentPeakWord (List.replicate s true) (List.replicate pn true) mag (List.replicate prec true) =
      encodeDyadic
        ⟨((min (decodeNatB (mag.take s)) (2 ^ s - decodeNatB (mag.take s)) : Nat) : Int),
          prec - pn⟩ := by
  dsimp only [tentPeakWord]
  rw [takeUnary_eq, List.length_replicate, dropUnary_eq, List.drop_replicate]
  set rem := decodeNatB (mag.take s)
  have hrem_lt : rem < 2 ^ s := by
    have hlt := decodeNatB_lt_two_pow (mag.take s)
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  have hremW : trimZerosW (mag.take s) = encodeNatB rem := trimZerosW_eq_encodeNatB _
  have hcompW : subNatB (pow2NatB s) (encodeNatB rem) = encodeNatB (2 ^ s - rem) := by
    have ⟨hc, hd, _⟩ := subNatB_spec (a := pow2NatB s) (b := encodeNatB rem)
      (by rw [decodeNatB_pow2NatB, decodeNatB_encodeNatB]; omega)
    rw [decodeNatB_pow2NatB, decodeNatB_encodeNatB] at hd
    have h := encodeNatB_decodeNatB hc
    rw [hd] at h
    exact h.symm
  rw [hremW, hcompW]
  have hmin_eq : (if ltNatB (encodeNatB rem) (encodeNatB (2 ^ s - rem)) = true
      then encodeNatB rem else encodeNatB (2 ^ s - rem)) =
      encodeNatB (min rem (2 ^ s - rem)) := by
    by_cases hlt : rem < 2 ^ s - rem
    · have h1 : ltNatB (encodeNatB rem) (encodeNatB (2 ^ s - rem)) = true := by
        rw [ltNatB_iff, decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact hlt
      simp [h1, Nat.min_eq_left (Nat.le_of_lt hlt)]
    · have h1 : ltNatB (encodeNatB rem) (encodeNatB (2 ^ s - rem)) = false := by
        cases hb : ltNatB (encodeNatB rem) (encodeNatB (2 ^ s - rem))
        · rfl
        · exfalso; rw [ltNatB_iff, decodeNatB_encodeNatB, decodeNatB_encodeNatB] at hb; omega
      simp [h1, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
  rw [hmin_eq, CuttingPlanesWordArith.mkIntB_spec, decodeNatB_encodeNatB]
  simp [encodeDyadic]

/-- `CorePolyTimeFn` word evaluator for `tentApproxEval R cw kw`. -/
theorem core_tentApproxEval {R : Word → Word → Bool} {cw kw : Nat}
    (hR : PolyWordFn (fun p => [R (fstWord p) (sndWord p)])) :
    ∃ evalW : Word → Word, PolyWordFn evalW ∧
      ∀ (d : Dyadic) (k : Nat),
        evalW (pairWord (encodeDyadic d) (List.replicate k true)) =
          encodeDyadic (tentApproxEval R cw kw d k) := by
  have hRC : CorePolyTimeFn (fun p => [R (fstWord p) (sndWord p)]) :=
    (polyWordFn_iff_corePolyTimeFn _).mp hR
  let evalW : Word → Word := fun p =>
    let dW := fstWord p
    let kW := sndWord p
    let numW := fstWord dW
    let precW := sndWord dW
    let magW := sndWord numW
    if (fstWord numW == [true]) || magW.isEmpty then encodeDyadic Dyadic.zero
    else if !unaryLe magW precW then encodeDyadic Dyadic.zero
    else
      let nW := dropUnary magW precW
      if unaryLe kW nW then encodeDyadic Dyadic.zero
      else
        let pnW := List.replicate (cw * (nW.length + 1) ^ kw) true
        let qW := true :: (nW ++ nW ++ pnW)
        if unaryLe precW qW then encodeDyadic Dyadic.zero
        else
          let sW := dropUnary qW precW
          let nBits := dropUnary sW magW
          let w := takeUnary pnW nBits
          let u := takeUnary nW (dropUnary pnW nBits)
          if R u w then tentPeakWord sW pnW magW precW else encodeDyadic Dyadic.zero
  have hdW : CorePolyTimeFn (fun p => fstWord p) := core_fst
  have hkW : CorePolyTimeFn (fun p => sndWord p) := core_snd
  have hnumW := core_fst_of hdW
  have hprecW := core_snd_of hdW
  have hmagW := core_snd_of hnumW
  have hnW := core_dropUnary hmagW hprecW
  have hpnW := core_unaryPolyPlusOne cw kw hnW
  have hqW := core_consBit_of (core_append (core_append hnW hnW) hpnW) true
  have hsW := core_dropUnary hqW hprecW
  have hNBits := core_dropUnary hsW hmagW
  have hwW := core_takeUnary hpnW hNBits
  have huW := core_takeUnary hnW (core_dropUnary hpnW hNBits)
  have hRuw : CorePolyTimeFn (fun p =>
      let nW := dropUnary (sndWord (fstWord (fstWord p))) (sndWord (fstWord p))
      let pnW := List.replicate (cw * (nW.length + 1) ^ kw) true
      let qW := true :: (nW ++ nW ++ pnW)
      let nBits := dropUnary (dropUnary qW (sndWord (fstWord p))) (sndWord (fstWord (fstWord p)))
      [R (takeUnary nW (dropUnary pnW nBits)) (takeUnary pnW nBits)]) :=
    (core_comp hRC (core_pair huW hwW)).of_eq fun p => by
      dsimp only; rw [fstWord_pairWord, sndWord_pairWord]
  have hremW := core_trimZerosW_of (core_takeUnary hsW hmagW)
  have hcompW := core_subNatB_of (core_pow2NatB_of hsW) hremW
  have hminW := core_iteBool (core_ltNatB_of hremW hcompW) hremW hcompW
  have hprecOut := core_dropUnary hpnW hprecW
  have houtTrue := (core_pair (core_mkIntB_of (core_const [false]) hminW) hprecOut).of_eq
    fun _ => rfl
  have hzero := core_const (encodeDyadic Dyadic.zero)
  have hevalC : CorePolyTimeFn evalW :=
    (core_iteBool (core_orW (core_eq (core_fst_of hnumW) (core_const [true]))
        (core_isNil_of hmagW)) hzero
      (core_iteBool (core_notW (core_unaryLe hmagW hprecW)) hzero
        (core_iteBool (core_unaryLe hkW hnW) hzero
          (core_iteBool (core_unaryLe hprecW hqW) hzero
            (core_iteBool hRuw houtTrue hzero))))).of_eq fun _ => rfl
  refine ⟨evalW, (polyWordFn_iff_corePolyTimeFn _).mpr hevalC, fun d k => ?_⟩
  dsimp only [evalW, tentApproxEval]
  simp only [fstWord_pairWord, sndWord_pairWord]
  dsimp only [encodeDyadic, encodeIntB]
  simp only [fstWord_pairWord, sndWord_pairWord]
  by_cases hneg : d.num ≤ 0
  · simp only [hneg, ↓reduceIte]
    by_cases h0 : d.num = 0
    · simp [h0, encodeNatB]
    · have hlt : d.num < 0 := by omega
      simp [hlt]
  · have hpos : 0 < d.num := by omega
    have hnlt : ¬(d.num < 0) := by omega
    have hna : d.num.natAbs = d.num.toNat := by omega
    have hne : encodeNatB d.num.toNat ≠ [] := by
      intro h; have := decodeNatB_encodeNatB d.num.toNat; rw [h] at this; simp at this; omega
    have hem : (encodeNatB d.num.toNat).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    simp only [hneg, hnlt, decide_false, show ([false] == [true]) = false from rfl, hna, hem,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, unaryLe_eq, List.length_replicate]
    by_cases hpL : d.prec < (encodeNatB d.num.toNat).length
    · have hnot : ¬((encodeNatB d.num.toNat).length ≤ d.prec) := by omega
      simp [hpL, hnot]
    · have hle : (encodeNatB d.num.toNat).length ≤ d.prec := by omega
      simp only [hpL, hle, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hn_eq : dropUnary (encodeNatB d.num.toNat) (List.replicate d.prec true) =
          List.replicate (d.prec - (encodeNatB d.num.toNat).length) true := by
        rw [dropUnary_eq, List.drop_replicate]
      simp only [hn_eq, List.length_replicate]
      set n := d.prec - (encodeNatB d.num.toNat).length
      by_cases hkn : k ≤ n
      · simp [hkn]
      · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte]
        set pn := cw * (n + 1) ^ kw
        have hqlen : (true :: (List.replicate n true ++ List.replicate n true ++
            List.replicate pn true)).length = 2 * n + 1 + pn := by simp; omega
        rw [hqlen]
        set Q := 2 * n + 1 + pn
        by_cases hpQ : d.prec ≤ Q
        · simp [hpQ]
        · simp only [hpQ, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hs_rep : dropUnary
              (true :: (List.replicate n true ++ List.replicate n true ++ List.replicate pn true))
              (List.replicate d.prec true) = List.replicate (d.prec - Q) true := by
            rw [dropUnary_eq, hqlen, List.drop_replicate]
          rw [hs_rep, dropUnary_eq, takeUnary_eq, dropUnary_eq, takeUnary_eq,
            List.length_replicate, List.length_replicate, List.length_replicate]
          split_ifs with hR
          · rw [tentPeakWord_spec]
            rfl
          · rfl

/-- Constructive packaging of `tentFnVal R cw kw` as a full `PolyTimeRealFn` on `[0, 1]`. -/
def tentRealFn (R : Word → Word → Bool) (cw kw : Nat)
    (hR : PolyWordFn (fun p => [R (fstWord p) (sndWord p)])) : PolyTimeRealFn where
  approxEval := tentApproxEval R cw kw
  modC := tentModC cw
  modK := tentModK kw
  inRange d n := (tentApproxEval_spec R cw kw d n).2.1
  selfConsistent d n₁ n₂ _ _ := by
    have h1 := (tentApproxEval_spec R cw kw d n₁).2.2
    have h2 := (tentApproxEval_spec R cw kw d n₂).2.2
    have htri : |(tentApproxEval R cw kw d n₁).toRat - (tentApproxEval R cw kw d n₂).toRat| ≤
        |(tentApproxEval R cw kw d n₁).toRat - tentFnVal R cw kw d.toRat| +
        |(tentApproxEval R cw kw d n₂).toRat - tentFnVal R cw kw d.toRat| := by
      have heq : (tentApproxEval R cw kw d n₁).toRat - (tentApproxEval R cw kw d n₂).toRat =
          ((tentApproxEval R cw kw d n₁).toRat - tentFnVal R cw kw d.toRat) +
          (tentFnVal R cw kw d.toRat - (tentApproxEval R cw kw d n₂).toRat) := by ring
      rw [heq]
      have t := abs_add_le ((tentApproxEval R cw kw d n₁).toRat - tentFnVal R cw kw d.toRat)
        (tentFnVal R cw kw d.toRat - (tentApproxEval R cw kw d n₂).toRat)
      rw [abs_sub_comm (tentFnVal R cw kw d.toRat)] at t
      exact t
    have hp1 : (1 : ℚ) / (2 : ℚ) ^ (2 * n₁ + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂ + 1) :=
      one_div_le_one_div_of_le (two_pow_rat_pos _)
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have hp2 : (1 : ℚ) / (2 : ℚ) ^ (2 * n₂ + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂ + 1) :=
      one_div_le_one_div_of_le (two_pow_rat_pos _)
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have hsum : (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂ + 1) + (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂ + 1) =
        (1 : ℚ) / (2 : ℚ) ^ (min n₁ n₂) := by rw [pow_succ]; ring
    linarith
  uniformCont d₁ d₂ n k hd₁0 hd₁1 hd₂0 hd₂1 hdist := by
    have h1 := (tentApproxEval_spec R cw kw d₁ k).2.2
    have h2 := (tentApproxEval_spec R cw kw d₂ k).2.2
    have huc := tentFnVal_uniformCont R cw kw n hd₁0 hd₁1 hd₂0 hd₂1 hdist
    have htri : |(tentApproxEval R cw kw d₁ k).toRat - (tentApproxEval R cw kw d₂ k).toRat| ≤
        |(tentApproxEval R cw kw d₁ k).toRat - tentFnVal R cw kw d₁.toRat| +
        |tentFnVal R cw kw d₁.toRat - tentFnVal R cw kw d₂.toRat| +
        |(tentApproxEval R cw kw d₂ k).toRat - tentFnVal R cw kw d₂.toRat| := by
      have heq : (tentApproxEval R cw kw d₁ k).toRat - (tentApproxEval R cw kw d₂ k).toRat =
          ((tentApproxEval R cw kw d₁ k).toRat - tentFnVal R cw kw d₁.toRat) +
          ((tentFnVal R cw kw d₁.toRat - tentFnVal R cw kw d₂.toRat) +
           (tentFnVal R cw kw d₂.toRat - (tentApproxEval R cw kw d₂ k).toRat)) := by ring
      rw [heq]
      have t1 := abs_add_le ((tentApproxEval R cw kw d₁ k).toRat - tentFnVal R cw kw d₁.toRat)
        ((tentFnVal R cw kw d₁.toRat - tentFnVal R cw kw d₂.toRat) +
         (tentFnVal R cw kw d₂.toRat - (tentApproxEval R cw kw d₂ k).toRat))
      have t2 := abs_add_le (tentFnVal R cw kw d₁.toRat - tentFnVal R cw kw d₂.toRat)
        (tentFnVal R cw kw d₂.toRat - (tentApproxEval R cw kw d₂ k).toRat)
      rw [abs_sub_comm (tentFnVal R cw kw d₂.toRat)] at t2
      linarith
    have htail : (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) + (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) ≤
        (1 : ℚ) / (2 : ℚ) ^ k := by
      have hp : (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ (k + 1) :=
        one_div_le_one_div_of_le (two_pow_rat_pos _)
          (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
      have hsum : (1 : ℚ) / (2 : ℚ) ^ (k + 1) + (1 : ℚ) / (2 : ℚ) ^ (k + 1) = (1 : ℚ) / (2 : ℚ) ^ k := by
        rw [pow_succ]; ring
      linarith
    linarith
  polyComputable := core_tentApproxEval hR

/-! ### Exact Interval Maximum and Exact Riemann-Sum Integral of `tentFnVal` on `I_u` -/

/-- Micro-interval characterization on `I_u`: if `x ∈ [a_u, b_u)` and `N = (x.num.toNat * 2^Q) / x.den`
(`n = u.length`, `pn = cw * (n + 1) ^ kw`, `Q = 2 * n + 1 + pn`), then `scaleBand x = n` and
`tentFnVal R cw kw x` evaluates `R u w` on `w = bitsOfNat pn (N - (2^n + decodeNatB u) * 2^pn)`. -/
theorem tentFnVal_on_wordInterval (R : Word → Word → Bool) (cw kw : Nat) (u : Word) {x : ℚ}
    (hxlo : (wordIntervalLeft u).toRat ≤ x) (hxhi : x < (wordIntervalRight u).toRat) :
    let n := u.length
    let pn := cw * (n + 1) ^ kw
    let Q := 2 * n + 1 + pn
    let N := (x.num.toNat * 2 ^ Q) / x.den
    let base := (2 ^ n + decodeNatB u) * 2 ^ pn
    scaleBand x = n ∧
    base ≤ N ∧ N < base + 2 ^ pn ∧
    tentFnVal R cw kw x =
      if R u (bitsOfNat pn (N - base)) then
        (2 : ℚ) ^ pn * min (x - (N : ℚ) / (2 : ℚ) ^ Q) (((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - x)
      else 0 := by
  intro n pn Q N base
  have ⟨hbl, _, hbr, _, hb1⟩ := wordInterval_bounds u
  have hx0 : 0 < x := lt_of_lt_of_le (div_pos zero_lt_one (two_pow_rat_pos _)) (le_trans hbl hxlo)
  have hx_lt_band : x < (1 : ℚ) / (2 : ℚ) ^ n := lt_of_lt_of_le hxhi hbr
  have hx1 : x < 1 := lt_of_lt_of_le hxhi hb1
  have hsb : scaleBand x = n := scaleBand_eq_of_bounds (le_trans hbl hxlo) hx_lt_band
  have ⟨hL, hR_end, _, _⟩ := tent_micro_bounds hx0 hx1 cw kw
  rw [hsb] at hL hR_end
  have hpowQ : (2 : ℚ) ^ Q = (2 : ℚ) ^ (2 * n + 1) * (2 : ℚ) ^ pn := by
    rw [← pow_add]
  have hbase_left : (wordIntervalLeft u).toRat = (base : ℚ) / (2 : ℚ) ^ Q := by
    simp only [wordIntervalLeft, Dyadic.toRat_ofNatPow2, base, hpowQ]
    push_cast
    have h1 := two_pow_rat_ne_zero (2 * n + 1)
    have h2 := two_pow_rat_ne_zero pn
    field_simp [h1, h2]
    dsimp only [n]; ring
  have hbase_right : (wordIntervalRight u).toRat = ((base + 2 ^ pn : Nat) : ℚ) / (2 : ℚ) ^ Q := by
    simp only [wordIntervalRight, Dyadic.toRat_ofNatPow2, base, hpowQ]
    push_cast
    have h1 := two_pow_rat_ne_zero (2 * n + 1)
    have h2 := two_pow_rat_ne_zero pn
    field_simp [h1, h2]
    dsimp only [n]; ring
  have hbase_le : base ≤ N := by
    have h1 : (base : ℚ) / (2 : ℚ) ^ Q < ((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q := by
      rw [← hbase_left]; exact lt_of_le_of_lt hxlo hR_end
    rw [div_lt_div_iff_of_pos_right (two_pow_rat_pos Q)] at h1
    have : base < N + 1 := by exact_mod_cast h1
    omega
  have hN_lt : N < base + 2 ^ pn := by
    have h1 : (N : ℚ) / (2 : ℚ) ^ Q < ((base + 2 ^ pn : Nat) : ℚ) / (2 : ℚ) ^ Q := by
      rw [← hbase_right]; exact lt_of_le_of_lt hL hxhi
    rw [div_lt_div_iff_of_pos_right (two_pow_rat_pos Q)] at h1
    exact_mod_cast h1
  set j := N - base
  have hj : j < 2 ^ pn := by omega
  have hbits : bitsOfNat (pn + n + 1) N = bitsOfNat pn j ++ u ++ [true] := by
    have hdec : decodeNatB (bitsOfNat pn j ++ u ++ [true]) = N := by
      rw [decodeNatB_append, decodeNatB_append, decodeNatB_bitsOfNat hj, bitsOfNat_length]
      simp only [List.length_append, bitsOfNat_length, decodeNatB_cons, decodeNatB_nil,
        ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
      have hpow : 2 ^ (pn + n) = 2 ^ pn * 2 ^ n := Nat.pow_add 2 pn n
      dsimp only [base, j] at *
      rw [hpow]
      have : j + 2 ^ pn * decodeNatB u + 2 ^ pn * 2 ^ n = (2 ^ n + decodeNatB u) * 2 ^ pn + j := by ring
      omega
    have hlen : (bitsOfNat pn j ++ u ++ [true]).length = pn + n + 1 := by simp [n]; omega
    rw [← hdec, ← hlen, bitsOfNat_decodeNatB]
  have hw_eq : (bitsOfNat (pn + n + 1) N).take pn = bitsOfNat pn j := by
    rw [hbits, List.append_assoc]
    have h := List.take_left (l₁ := bitsOfNat pn j) (l₂ := u ++ [true])
    rwa [bitsOfNat_length] at h
  have hu_eq : ((bitsOfNat (pn + n + 1) N).drop pn).take n = u := by
    rw [hbits, List.append_assoc]
    have hd : (bitsOfNat pn j ++ (u ++ [true])).drop pn = u ++ [true] := by
      have h := List.drop_left (l₁ := bitsOfNat pn j) (l₂ := u ++ [true])
      rwa [bitsOfNat_length] at h
    rw [hd]
    exact List.take_left
  refine ⟨hsb, hbase_le, hN_lt, ?_⟩
  unfold tentFnVal
  simp only [hx0, hx1, and_self, ↓reduceIte, hsb]
  change (if R (((bitsOfNat (pn + n + 1) N).drop pn).take n) ((bitsOfNat (pn + n + 1) N).take pn) = true
      then _ else 0) = _
  rw [hw_eq, hu_eq]

/-- Exact maximum property of `tentFnVal` on `I_u`:
- Upper bound: `∀ x ∈ [a_u, b_u]`, `tentFnVal R cw kw x ≤ 1 / 2^(2 * u.length + 2)`.
- If `∃ w, w.length = cw * (u.length + 1)^kw ∧ R u w = true`, there is an explicit dyadic peak
  `d* ∈ [a_u, b_u]` with `tentFnVal R cw kw d*.toRat = 1 / 2^(2 * u.length + 2)`.
- If no such witness `w` exists, `tentFnVal R cw kw x = 0` identically on `[a_u, b_u]`. -/
theorem tentFnVal_max_on_wordInterval (R : Word → Word → Bool) (cw kw : Nat) (u : Word) :
    (∀ x : ℚ, (wordIntervalLeft u).toRat ≤ x → x ≤ (wordIntervalRight u).toRat →
      tentFnVal R cw kw x ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * u.length + 2)) ∧
    ((∃ w : Word, w.length = cw * (u.length + 1) ^ kw ∧ R u w = true) →
      ∃ d : Dyadic, (wordIntervalLeft u).toRat ≤ d.toRat ∧ d.toRat ≤ (wordIntervalRight u).toRat ∧
        tentFnVal R cw kw d.toRat = (1 : ℚ) / (2 : ℚ) ^ (2 * u.length + 2)) ∧
    ((∀ w : Word, w.length = cw * (u.length + 1) ^ kw → R u w = false) →
      ∀ x : ℚ, (wordIntervalLeft u).toRat ≤ x → x ≤ (wordIntervalRight u).toRat →
        tentFnVal R cw kw x = 0) := by
  set n := u.length
  set pn := cw * (n + 1) ^ kw
  set Q := 2 * n + 1 + pn
  set base := (2 ^ n + decodeNatB u) * 2 ^ pn
  have hright_zero : tentFnVal R cw kw (wordIntervalRight u).toRat = 0 := by
    have ⟨hbl, hlr, hbr, _, hb1⟩ := wordInterval_bounds u
    by_cases h1 : (wordIntervalRight u).toRat = 1
    · rw [h1]; simp [tentFnVal]
    · have hr0 : 0 < (wordIntervalRight u).toRat :=
        lt_of_lt_of_le (div_pos zero_lt_one (two_pow_rat_pos _)) (le_trans hbl (le_of_lt hlr))
      have hr1 : (wordIntervalRight u).toRat < 1 := lt_of_le_of_ne hb1 h1
      by_cases hband_end : (wordIntervalRight u).toRat = (1 : ℚ) / (2 : ℚ) ^ n
      · rw [hband_end, tentFnVal_inv_two_pow]
      · have hsb : scaleBand (wordIntervalRight u).toRat = n :=
          scaleBand_eq_of_bounds (le_trans hbl (le_of_lt hlr)) (lt_of_le_of_ne hbr hband_end)
        refine tentFnVal_eq_zero_of_dyadic_endpoint R cw kw hr0 hr1
          (M := 2 ^ n + decodeNatB u + 1) (P := 2 * n + 1) (by simp [wordIntervalRight, n]) ?_
        rw [hsb]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hlo hhi
    by_cases heq : x = (wordIntervalRight u).toRat
    · rw [heq, hright_zero]; exact div_nonneg zero_le_one (le_of_lt (two_pow_rat_pos _))
    · have hlt := lt_of_le_of_ne hhi heq
      have ⟨hbl, _, _, _, hb1⟩ := wordInterval_bounds u
      have hx0 : 0 < x := lt_of_lt_of_le (div_pos zero_lt_one (two_pow_rat_pos _)) (le_trans hbl hlo)
      have hx1 : x < 1 := lt_of_lt_of_le hlt hb1
      have ⟨hsb, _, _, _⟩ := tentFnVal_on_wordInterval R cw kw u hlo hlt
      have hbd := (tentFnVal_bounds R cw kw x).2.1 hx0 hx1
      rwa [hsb] at hbd
  · rintro ⟨w, hwlen, hRw⟩
    set j := decodeNatB w
    have hj : j < 2 ^ pn := hwlen ▸ decodeNatB_lt_two_pow w
    set N := base + j
    let d : Dyadic := Dyadic.ofNatPow2 (2 * N + 1) (Q + 1)
    have hpowQ : (2 : ℚ) ^ Q = (2 : ℚ) ^ (2 * n + 1) * (2 : ℚ) ^ pn := by rw [← pow_add]
    have hd_lo : (wordIntervalLeft u).toRat ≤ d.toRat := by
      simp only [wordIntervalLeft, d, Dyadic.toRat_ofNatPow2]
      rw [div_le_div_iff₀ (two_pow_rat_pos _) (two_pow_rat_pos _),
        show (2 : ℚ) ^ (Q + 1) = (2 : ℚ) ^ Q * 2 from pow_succ _ _, hpowQ]
      have hnat : (2 ^ n + decodeNatB u) * (2 ^ pn * 2) ≤ 2 * N + 1 := by
        have hmul_eq : (2 ^ n + decodeNatB u) * (2 ^ pn * 2) = 2 * base := by dsimp only [base]; ring
        rw [hmul_eq]; dsimp only [N]; omega
      have hq : ((2 ^ n + decodeNatB u : Nat) : ℚ) * ((2 : ℚ) ^ pn * 2) ≤ ((2 * N + 1 : Nat) : ℚ) := by
        exact_mod_cast hnat
      nlinarith [two_pow_rat_pos (2 * n + 1)]
    have hd_lt : d.toRat < (wordIntervalRight u).toRat := by
      simp only [wordIntervalRight, d, Dyadic.toRat_ofNatPow2]
      rw [div_lt_div_iff₀ (two_pow_rat_pos _) (two_pow_rat_pos _),
        show (2 : ℚ) ^ (Q + 1) = (2 : ℚ) ^ Q * 2 from pow_succ _ _, hpowQ]
      have hnat : 2 * N + 1 < (2 ^ n + decodeNatB u + 1) * (2 ^ pn * 2) := by
        have hmul_eq : (2 ^ n + decodeNatB u + 1) * (2 ^ pn * 2) = 2 * base + 2 * 2 ^ pn := by
          dsimp only [base]; ring
        rw [hmul_eq]; dsimp only [N]; omega
      have hq : ((2 * N + 1 : Nat) : ℚ) < ((2 ^ n + decodeNatB u + 1 : Nat) : ℚ) * ((2 : ℚ) ^ pn * 2) := by
        exact_mod_cast hnat
      nlinarith [two_pow_rat_pos (2 * n + 1)]
    refine ⟨d, hd_lo, le_of_lt hd_lt, ?_⟩
    have ⟨_, _, _, heval⟩ := tentFnVal_on_wordInterval R cw kw u hd_lo hd_lt
    have hN_eq : (d.toRat.num.toNat * 2 ^ Q) / d.toRat.den = N := by
      have hd0 : 0 < d.toRat := by
        simp only [d, Dyadic.toRat_ofNatPow2]; exact div_pos (by positivity) (two_pow_rat_pos _)
      have hnum_p : 0 < d.toRat.num := Rat.num_pos.mpr hd0
      have hnum_e : (d.toRat.num.toNat : Int) = d.toRat.num := Int.toNat_of_nonneg (le_of_lt hnum_p)
      have hxq : d.toRat = (d.toRat.num.toNat : ℚ) / (d.toRat.den : ℚ) := by
        have := (Rat.num_div_den d.toRat).symm
        have hc : (d.toRat.num : ℚ) = (d.toRat.num.toNat : ℚ) := by exact_mod_cast hnum_e.symm
        rwa [hc] at this
      have hcross : (d.toRat.num.toNat : ℚ) / (d.toRat.den : ℚ) = ((2 * N + 1 : Nat) : ℚ) / (2 : ℚ) ^ (Q + 1) :=
        hxq.symm.trans (by simp [d])
      have hden_pos : (0 : ℚ) < (d.toRat.den : ℚ) := by exact_mod_cast d.toRat.pos
      have h2 := (div_eq_div_iff (ne_of_gt hden_pos) (two_pow_rat_ne_zero (Q + 1))).mp hcross
      rw [pow_succ] at h2
      have hmul : (d.toRat.num.toNat * 2 ^ Q) * 2 = (2 * N + 1) * d.toRat.den := by
        have : ((d.toRat.num.toNat * 2 ^ Q * 2 : Nat) : ℚ) = (((2 * N + 1) * d.toRat.den : Nat) : ℚ) := by
          push_cast at h2 ⊢; linarith
        exact_mod_cast this
      calc (d.toRat.num.toNat * 2 ^ Q) / d.toRat.den
          = ((d.toRat.num.toNat * 2 ^ Q) * 2) / (d.toRat.den * 2) := (Nat.mul_div_mul_right _ _ (by decide)).symm
        _ = ((2 * N + 1) * d.toRat.den) / (2 * d.toRat.den) := by rw [hmul, Nat.mul_comm d.toRat.den 2]
        _ = (2 * N + 1) / 2 := Nat.mul_div_mul_right _ _ d.toRat.pos
        _ = N := by omega
    rw [heval, hN_eq]
    have hsub : N - base = j := by dsimp only [N]; omega
    have hw_rec : bitsOfNat pn (N - base) = w := by
      rw [hsub]; dsimp only [j]; rw [← hwlen, bitsOfNat_decodeNatB]
    have hRw' : R u (bitsOfNat (cw * (u.length + 1) ^ kw)
        (N - (2 ^ u.length + decodeNatB u) * 2 ^ (cw * (u.length + 1) ^ kw))) = true := by
      change R u (bitsOfNat pn (N - base)) = true
      rw [hw_rec, hRw]
    simp only [hRw', ↓reduceIte]
    have hdiffL : d.toRat - (N : ℚ) / (2 : ℚ) ^ Q = (1 : ℚ) / (2 : ℚ) ^ (Q + 1) := by
      simp only [d, Dyadic.toRat_ofNatPow2, pow_succ]
      have hnz := two_pow_rat_ne_zero Q
      push_cast; field_simp [hnz]; ring
    have hdiffR : ((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - d.toRat = (1 : ℚ) / (2 : ℚ) ^ (Q + 1) := by
      simp only [d, Dyadic.toRat_ofNatPow2, pow_succ]
      have hnz := two_pow_rat_ne_zero Q
      push_cast; field_simp [hnz]; ring
    rw [hdiffL, hdiffR, min_self]
    have hpow : (2 : ℚ) ^ (Q + 1) = (2 : ℚ) ^ pn * (2 : ℚ) ^ (2 * n + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hpn_nz := two_pow_rat_ne_zero pn
    field_simp [hpn_nz]
    dsimp only [pn, n]
  · intro hnone x hlo hhi
    by_cases heq : x = (wordIntervalRight u).toRat
    · rw [heq, hright_zero]
    · have hlt := lt_of_le_of_ne hhi heq
      have ⟨_, _, _, heval⟩ := tentFnVal_on_wordInterval R cw kw u hlo hlt
      rw [heval, hnone _ (bitsOfNat_length _ _)]
      rfl

/-- Exact triangle-wave grid sum identity: for `r ≥ 1`, `∑_{i < 2^r} min(i, 2^r - i) = 2^(2r - 2)`. -/
theorem sum_min_triangle_pow2 (r : Nat) (hr : 1 ≤ r) :
    ((List.range (2 ^ r)).map fun i => min i (2 ^ r - i)).sum = 2 ^ (2 * r - 2) := by
  set H := 2 ^ (r - 1)
  have h2H : 2 ^ r = 2 * H := by
    dsimp only [H]
    rw [← Nat.pow_succ', show (r - 1).succ = r by omega]
  have hHsq : H * H = 2 ^ (2 * r - 2) := by
    dsimp only [H]
    rw [← Nat.pow_add]
    congr 1; omega
  rw [h2H, ← hHsq]
  have hgen : ∀ M : Nat, ((List.range (2 * M)).map fun i => min i (2 * M - i)).sum = M * M := by
    intro M
    have hsplit : List.range (2 * M) = List.range M ++ (List.range M).map (· + M) := by
      rw [show 2 * M = M + M by omega, List.range_add]
      congr 1; refine List.map_congr_left fun i _ => by omega
    rw [hsplit, List.map_append, List.sum_append, List.map_map]
    have hleft : ((List.range M).map fun i => min i (2 * M - i)) = List.range M := by
      conv_rhs => rw [← List.map_id (List.range M)]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      exact Nat.min_eq_left (by omega)
    have hright : ((List.range M).map ((fun i => min i (2 * M - i)) ∘ (· + M))) =
        (List.range M).map (fun i => M - i) := by
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [Function.comp_def]
      rw [Nat.min_eq_right (by omega)]
      omega
    rw [hleft, hright]
    clear hleft hright hsplit
    induction M with
    | zero => simp
    | succ M ih =>
        have hshift : ((List.range (M + 1)).map fun i => M + 1 - i).sum =
            (M + 1) + ((List.range M).map fun i => M - i).sum := by
          rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          congr 1
          congr 1
          exact List.map_congr_left fun i _ => by simp only [Function.comp_def]; omega
        rw [hshift, List.range_succ, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        have : (List.range M).sum + M + (M + 1 + ((List.range M).map fun i => M - i).sum) =
            ((List.range M).sum + ((List.range M).map fun i => M - i).sum) + (2 * M + 1) := by ring
        rw [this, ih]
        ring
  exact hgen H

/-- Exact `2^m`-panel Riemann sum of `tentRealFn` on `I_u`:
for every `m ≥ cw * (u.length + 1) ^ kw + 1` and precision `k ≥ u.length + 1`,
`riemannSumRat (tentRealFn R cw kw hR) (wordIntervalLeft u) (wordIntervalRight u) m k`
equals `|{w ∈ {0,1}^{p(n)} | R u w = true}| / 2^(4 * n + 4 + p(n))` **identically**. -/
theorem tentRealFn_riemannSum_exact (R : Word → Word → Bool) (cw kw : Nat)
    (hR : PolyWordFn (fun p => [R (fstWord p) (sndWord p)])) (u : Word)
    {m k : Nat} (hm : cw * (u.length + 1) ^ kw + 1 ≤ m) (hk : u.length + 1 ≤ k) :
    riemannSumRat (tentRealFn R cw kw hR) (wordIntervalLeft u) (wordIntervalRight u) m k =
      (((wordsOfLen (cw * (u.length + 1) ^ kw)).filter (fun w => R u w)).length : ℚ) /
        (2 : ℚ) ^ (4 * u.length + 4 + cw * (u.length + 1) ^ kw) := by
  set n := u.length
  set pn := cw * (n + 1) ^ kw
  set r := m - pn
  have hr : 1 ≤ r := by omega
  have hm_eq : m = pn + r := by omega
  set Q := 2 * n + 1 + pn
  set base := (2 ^ n + decodeNatB u) * 2 ^ pn
  have ⟨hbl, hlr, _, _, _⟩ := wordInterval_bounds u
  have h1k : (1 : ℚ) / (2 : ℚ) ^ k ≤ (wordIntervalLeft u).toRat :=
    le_trans (one_div_le_one_div_of_le (two_pow_rat_pos _)
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)) hbl
  unfold riemannSumRat
  rw [wordInterval_width u]
  -- Evaluate each grid point `t < 2^m` exactly!
  have hpt : ∀ t : Nat, t < 2 ^ m →
      ((tentRealFn R cw kw hR).approxEval (dyadicGridPt (wordIntervalLeft u) (wordIntervalRight u) m t) k).toRat =
        if R u (bitsOfNat pn (t / 2 ^ r)) then
          ((min (t % 2 ^ r) (2 ^ r - t % 2 ^ r) : Nat) : ℚ) / (2 : ℚ) ^ (2 * n + 1 + r)
        else 0 := by
    intro t ht
    set pt := dyadicGridPt (wordIntervalLeft u) (wordIntervalRight u) m t
    have hpt_rat : pt.toRat = ((base * 2 ^ r + t : Nat) : ℚ) / (2 : ℚ) ^ (Q + r) := by
      dsimp only [pt]
      rw [dyadicGridPt_toRat, wordInterval_width u]
      simp only [wordIntervalLeft, Dyadic.toRat_ofNatPow2]
      have hpow1 : (2 : ℚ) ^ (Q + r) = (2 : ℚ) ^ (2 * n + 1) * ((2 : ℚ) ^ pn * (2 : ℚ) ^ r) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hpow2 : (2 : ℚ) ^ (Q + r) = (2 : ℚ) ^ m * (2 : ℚ) ^ (2 * n + 1) := by
        rw [← pow_add]; congr 1; omega
      push_cast
      dsimp only [base]
      push_cast
      have h1 := two_pow_rat_ne_zero (2 * n + 1)
      have h2 := two_pow_rat_ne_zero pn
      have h3 := two_pow_rat_ne_zero r
      have h4 := two_pow_rat_ne_zero m
      rw [hpow1]
      have hm_pow : (2 : ℚ) ^ m = (2 : ℚ) ^ pn * (2 : ℚ) ^ r := by rw [← pow_add, hm_eq]
      rw [hm_pow]
      field_simp [h1, h2, h3]
      ring
    have hpt_lo : (wordIntervalLeft u).toRat ≤ pt.toRat := (dyadicGridPt_mem_Icc (le_of_lt hlr) (Nat.le_of_lt ht)).1
    have hpt_lt : pt.toRat < (wordIntervalRight u).toRat := by
      dsimp only [pt]
      rw [dyadicGridPt_toRat]
      have h1 : (t : ℚ) / (2 : ℚ) ^ m < 1 := by
        rw [div_lt_one (two_pow_rat_pos m)]; exact_mod_cast ht
      have hdiff : 0 < (wordIntervalRight u).toRat - (wordIntervalLeft u).toRat := sub_pos.mpr hlr
      nlinarith
    have happrox : ((tentRealFn R cw kw hR).approxEval pt k).toRat = tentFnVal R cw kw pt.toRat :=
      (tentApproxEval_spec R cw kw pt k).1 (le_trans h1k hpt_lo)
    rw [happrox]
    have ⟨_, _, _, heval⟩ := tentFnVal_on_wordInterval R cw kw u hpt_lo hpt_lt
    set j := t / 2 ^ r
    set i := t % 2 ^ r
    have hti : t = j * 2 ^ r + i := by
      have hdm := Nat.div_add_mod t (2 ^ r)
      dsimp only [j, i]
      rw [Nat.mul_comm] at hdm
      exact hdm.symm
    have hi_lt : i < 2 ^ r := Nat.mod_lt t (Nat.pow_pos (by decide))
    have hN_eq : (pt.toRat.num.toNat * 2 ^ Q) / pt.toRat.den = base + j := by
      have hpt0 : 0 < pt.toRat := lt_of_lt_of_le (div_pos zero_lt_one (two_pow_rat_pos _)) (le_trans hbl hpt_lo)
      have hnum_p : 0 < pt.toRat.num := Rat.num_pos.mpr hpt0
      have hnum_e : (pt.toRat.num.toNat : Int) = pt.toRat.num := Int.toNat_of_nonneg (le_of_lt hnum_p)
      have hxq : pt.toRat = (pt.toRat.num.toNat : ℚ) / (pt.toRat.den : ℚ) := by
        have := (Rat.num_div_den pt.toRat).symm
        have hc : (pt.toRat.num : ℚ) = (pt.toRat.num.toNat : ℚ) := by exact_mod_cast hnum_e.symm
        rwa [hc] at this
      have hcross : (pt.toRat.num.toNat : ℚ) / (pt.toRat.den : ℚ) =
          ((base * 2 ^ r + t : Nat) : ℚ) / (2 : ℚ) ^ (Q + r) := hxq.symm.trans hpt_rat
      have hden_pos : (0 : ℚ) < (pt.toRat.den : ℚ) := by exact_mod_cast pt.toRat.pos
      have h2 := (div_eq_div_iff (ne_of_gt hden_pos) (two_pow_rat_ne_zero (Q + r))).mp hcross
      rw [pow_add] at h2
      have hmul : (pt.toRat.num.toNat * 2 ^ Q) * 2 ^ r = (base * 2 ^ r + t) * pt.toRat.den := by
        have : ((pt.toRat.num.toNat * 2 ^ Q * 2 ^ r : Nat) : ℚ) =
            (((base * 2 ^ r + t) * pt.toRat.den : Nat) : ℚ) := by
          push_cast at h2 ⊢; linarith
        exact_mod_cast this
      have hpos_r : 0 < 2 ^ r := Nat.pow_pos (by decide)
      calc (pt.toRat.num.toNat * 2 ^ Q) / pt.toRat.den
          = ((pt.toRat.num.toNat * 2 ^ Q) * 2 ^ r) / (pt.toRat.den * 2 ^ r) :=
            (Nat.mul_div_mul_right _ _ hpos_r).symm
        _ = ((base * 2 ^ r + t) * pt.toRat.den) / (2 ^ r * pt.toRat.den) := by
            rw [hmul, Nat.mul_comm pt.toRat.den (2 ^ r)]
        _ = (base * 2 ^ r + t) / 2 ^ r := Nat.mul_div_mul_right _ _ pt.toRat.pos
        _ = ((base + j) * 2 ^ r + i) / 2 ^ r := by congr 1; rw [hti]; ring
        _ = base + j := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos_r, Nat.div_eq_of_lt hi_lt, Nat.zero_add]
    rw [heval, hN_eq, Nat.add_sub_cancel_left]
    split_ifs with hRuj
    · have hpowQr : (2 : ℚ) ^ (Q + r) = (2 : ℚ) ^ Q * (2 : ℚ) ^ r := by rw [pow_add]
      have hpowPn : (2 : ℚ) ^ (Q + r) = (2 : ℚ) ^ pn * (2 : ℚ) ^ (2 * n + 1 + r) := by
        rw [← pow_add]; congr 1; omega
      have hdiffL : pt.toRat - ((base + j : Nat) : ℚ) / (2 : ℚ) ^ Q =
          (i : ℚ) / (2 : ℚ) ^ (Q + r) := by
        rw [hpt_rat, hti, hpowQr]
        push_cast
        have h1 := two_pow_rat_ne_zero Q; have h2 := two_pow_rat_ne_zero r
        field_simp [h1, h2]; ring
      have hdiffR : ((base + j + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q - pt.toRat =
          ((2 ^ r - i : Nat) : ℚ) / (2 : ℚ) ^ (Q + r) := by
        rw [hpt_rat, hti, hpowQr, Nat.cast_sub (Nat.le_of_lt hi_lt)]
        push_cast
        have h1 := two_pow_rat_ne_zero Q; have h2 := two_pow_rat_ne_zero r
        field_simp [h1, h2]; ring
      have hmin_div : min ((i : ℚ) / (2 : ℚ) ^ (Q + r))
          (((2 ^ r - i : Nat) : ℚ) / (2 : ℚ) ^ (Q + r)) =
          ((min i (2 ^ r - i) : Nat) : ℚ) / (2 : ℚ) ^ (Q + r) := by
        rcases le_total i (2 ^ r - i) with h | h
        · rw [Nat.min_eq_left h, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h)
            (le_of_lt (two_pow_rat_pos (Q + r))))]
        · rw [Nat.min_eq_right h, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h)
            (le_of_lt (two_pow_rat_pos (Q + r))))]
      rw [hdiffL, hdiffR, hmin_div, hpowPn]
      have h1 := two_pow_rat_ne_zero pn; have h2 := two_pow_rat_ne_zero (2 * n + 1 + r)
      field_simp [h1, h2]
      dsimp only [pn, n]; ring
    · rfl
  have hmap_eq :
      ((List.range (2 ^ m)).map fun t =>
        ((tentRealFn R cw kw hR).approxEval (dyadicGridPt (wordIntervalLeft u) (wordIntervalRight u) m t) k).toRat) =
      ((List.range (2 ^ m)).map fun t =>
        if R u (bitsOfNat pn (t / 2 ^ r)) then
          ((min (t % 2 ^ r) (2 ^ r - t % 2 ^ r) : Nat) : ℚ) / (2 : ℚ) ^ (2 * n + 1 + r)
        else 0) :=
    List.map_congr_left fun t ht => hpt t (List.mem_range.mp ht)
  rw [hmap_eq]
  -- Factor `List.range (2 ^ m) = List.range (2 ^ pn * 2 ^ r)` into outer `j < 2 ^ pn` and inner `i < 2 ^ r`.
  have hrange_prod : ∀ A B : Nat, ∀ g : Nat → ℚ,
      ((List.range (A * B)).map g).sum =
      ((List.range A).map fun j => ((List.range B).map fun i => g (j * B + i)).sum).sum := by
    intro A B g
    induction A with
    | zero => simp
    | succ A ih =>
        rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, ih,
          List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, List.map_map]
        rfl
  rw [hm_eq, Nat.pow_add, hrange_prod]
  have hinner : ∀ j : Nat, j < 2 ^ pn →
      ((List.range (2 ^ r)).map fun i =>
        if R u (bitsOfNat pn ((j * 2 ^ r + i) / 2 ^ r)) then
          ((min ((j * 2 ^ r + i) % 2 ^ r) (2 ^ r - (j * 2 ^ r + i) % 2 ^ r) : Nat) : ℚ) /
            (2 : ℚ) ^ (2 * n + 1 + r)
        else 0).sum =
      if R u (bitsOfNat pn j) then (2 : ℚ) ^ (2 * r - 2) / (2 : ℚ) ^ (2 * n + 1 + r) else 0 := by
    intro j _
    have hpos_r : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hcong :
        ((List.range (2 ^ r)).map fun i =>
          if R u (bitsOfNat pn ((j * 2 ^ r + i) / 2 ^ r)) then
            ((min ((j * 2 ^ r + i) % 2 ^ r) (2 ^ r - (j * 2 ^ r + i) % 2 ^ r) : Nat) : ℚ) /
              (2 : ℚ) ^ (2 * n + 1 + r)
          else 0) =
        ((List.range (2 ^ r)).map fun i =>
          if R u (bitsOfNat pn j) then
            ((min i (2 ^ r - i) : Nat) : ℚ) / (2 : ℚ) ^ (2 * n + 1 + r)
          else 0) := by
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      have hdiv : (j * 2 ^ r + i) / 2 ^ r = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos_r, Nat.div_eq_of_lt hi, Nat.zero_add]
      have hmod : (j * 2 ^ r + i) % 2 ^ r = i := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      rw [hdiv, hmod]
    rw [hcong]
    by_cases hRuj : R u (bitsOfNat pn j) = true
    · simp only [hRuj, ↓reduceIte]
      have hpull : ∀ (xs : List Nat) (d : ℚ),
          (xs.map fun i : Nat => (i : ℚ) / d).sum = ((xs.sum : Nat) : ℚ) / d := by
        intro xs d
        induction xs with
        | nil => simp
        | cons a as ih => simp [ih, add_div]
      have hmap_nat :
          ((List.range (2 ^ r)).map fun i =>
            ((min i (2 ^ r - i) : Nat) : ℚ) / (2 : ℚ) ^ (2 * n + 1 + r)) =
          (((List.range (2 ^ r)).map fun i => min i (2 ^ r - i)).map fun v : Nat =>
            (v : ℚ) / (2 : ℚ) ^ (2 * n + 1 + r)) := by
        rw [List.map_map]; rfl
      rw [hmap_nat, hpull, sum_min_triangle_pow2 r hr]
      push_cast; rfl
    · simp only [hRuj]
      have hzero : ∀ xs : List Nat, (xs.map fun _ => (0 : ℚ)).sum = 0 := by
        intro xs; induction xs with | nil => rfl | cons _ _ _ => simp
      exact hzero _
  have houter_eq :
      ((List.range (2 ^ pn)).map fun j =>
        ((List.range (2 ^ r)).map fun i =>
          if R u (bitsOfNat pn ((j * 2 ^ r + i) / 2 ^ r)) then
            ((min ((j * 2 ^ r + i) % 2 ^ r) (2 ^ r - (j * 2 ^ r + i) % 2 ^ r) : Nat) : ℚ) /
              (2 : ℚ) ^ (2 * n + 1 + r)
          else 0).sum) =
      ((List.range (2 ^ pn)).map fun j =>
        if R u (bitsOfNat pn j) then (2 : ℚ) ^ (2 * r - 2) / (2 : ℚ) ^ (2 * n + 1 + r) else 0) :=
    List.map_congr_left fun j hj => hinner j (List.mem_range.mp hj)
  rw [houter_eq, ← sum_wordsOfLen_eq_sum_range_rat pn]
  have hwords_eq :
      ((wordsOfLen pn).map fun w =>
        if R u (bitsOfNat pn (decodeNatB w)) then (2 : ℚ) ^ (2 * r - 2) / (2 : ℚ) ^ (2 * n + 1 + r) else 0) =
      ((wordsOfLen pn).map fun w =>
        if R u w then (2 : ℚ) ^ (2 * r - 2) / (2 : ℚ) ^ (2 * n + 1 + r) else 0) := by
    refine List.map_congr_left fun w hw => ?_
    have hlen : w.length = pn := (mem_wordsOfLen_iff pn w).mp hw
    rw [← hlen, bitsOfNat_decodeNatB]
  rw [hwords_eq]
  have hsum_const : ∀ (xs : List Word) (c : ℚ),
      (xs.map fun w => if R u w then c else 0).sum = ((xs.filter (fun w => R u w)).length : ℚ) * c := by
    intro xs c
    induction xs with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
        cases R u a
        · simp
        · simp; ring
  rw [hsum_const]
  have hpow_tot : (2 : ℚ) ^ (2 * n + 1) * (2 : ℚ) ^ (pn + r) * (2 : ℚ) ^ (2 * n + 1 + r) =
      (2 : ℚ) ^ (2 * r - 2) * (2 : ℚ) ^ (4 * n + 4 + pn) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have h1 := two_pow_rat_ne_zero (2 * n + 1)
  have h2 := two_pow_rat_ne_zero (pn + r)
  have h3 := two_pow_rat_ne_zero (2 * n + 1 + r)
  have h5 := two_pow_rat_ne_zero (4 * n + 4 + pn)
  field_simp [h1, h2, h3, h5]
  have hstep :
      (2 : ℚ) ^ (2 * n + 1) * (2 : ℚ) ^ (pn + r) *
          ↑(List.filter (fun w => R u w) (wordsOfLen pn)).length * (2 : ℚ) ^ (2 * n + 1 + r) =
      ↑(List.filter (fun w => R u w) (wordsOfLen pn)).length *
          ((2 : ℚ) ^ (2 * n + 1) * (2 : ℚ) ^ (pn + r) * (2 : ℚ) ^ (2 * n + 1 + r)) := by ring
  rw [hstep, hpow_tot]
  ring

end PNP.KF82DyadicRealAndPolyFnCore
