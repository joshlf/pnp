/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OgiwaraWatanabeLeftSetCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Watanabe (1992) Core: Concrete Clocked Word Machine, `1-tt` Query Signs, Sparse Sets, and `Left(SAT)`

This module establishes the foundational complexity-theoretic and executable word-machine
machinery for Osamu Watanabe, *"On polynomial time one-truth-table reducibility to a sparse set"*,
*Journal of Computer and System Sciences* **44**(3):500–516 (1992),
`doi:10.1016/0022-0000(92)90015-b`:

1. **Concrete Clocked Word Machine (`WordProg`, `evalWordProg`, `PolyWordFn`, `InP`, `InNP`,
   `InCoNP`, `InEXP`):**
   - `WordProg` packages 1-closed programs in the pure functional `WordExpr` fragment
     (`IsCoreWordExpr`) with explicit bit-charged step budgets (`evalWordProg`), bridged
     bijectively to physical clocked `BinaryMachine` transducers (`corePolyTimeFn_iff_bmPolyTimeFn`)
     and `UniversalMachineNKt.InBM_NP`.
   - `InEXP` defines deterministic exponential time `⋃_k DTIME(2^{(|x|+2)^k})` over step-charged
     `WordExpr` (which includes universal step-bounded self-simulation `callBounded` for
     unconditional diagonalization).
   - Proves `InP ⊆ InNP`, `InP ⊆ InCoNP`, `InP ⊆ InEXP`, complement closure of `InP` and `InEXP`,
     and exact equivalences to `ImpagliazzoFiveWorldsCore.InP`, `SATCertificate.InP`, and
     `UniversalMachineNKt.InBM_NP`.
2. **Sparsity (`IsSparse`, `IsTally`, `SparseCensus`) and Reducibility Lattice (`PolyManyOneRed`,
   `Poly1TTRed`, `Poly2TTRed`):**
   - `IsSparse S` requires an explicit polynomial census bound `cs * (n + 1) ^ ks` on
     `((wordsUpTo n).filter S).length`, with duplicate-free list counting
     (`sparseCensus_nodup_le`), tally inclusion (`isTally_implies_isSparse`), and empty/singleton
     sparsity.
   - `OneTTType := const0 | const1 | pos | neg` classifies every 1-bit Boolean truth table, with
     exact evaluation (`OneTTType.eval`), output negation (`OneTTType.negate`), oracle-bit flip
     (`OneTTType.flipOracle`), sequential composition (`OneTTType.comp`), canonical 2-bit word
     codec (`encodeOneTTType` / `decodeOneTTType`), and `PolyWordFn`-computable `Poly1TTRed`
     (`≤_{1-tt}^p`), alongside `PolyManyOneRed` (`≤_m^p`) and `Poly2TTRed` (`≤_{2-tt}^p`).
   - Proves exact closure and structural laws: `PolyManyOneRed → Poly1TTRed → Poly2TTRed`,
     complement invariance on both sides (`A ≤_{1-tt}^p B ↔ Aᶜ ≤_{1-tt}^p B` and
     `A ≤_{1-tt}^p B ↔ A ≤_{1-tt}^p Bᶜ`), reflexivity and transitivity of `PolyManyOneRed` and
     `Poly1TTRed`, left-composition `≤_m^p ∘ ≤_{1-tt}^p ⊆ ≤_{1-tt}^p`, and downward closure of
     `InP` under `Poly1TTRed`.
3. **Watanabe's Canonical Left Set (`LeftSet`, `leftSatLang`):**
   - Defines both the generic witness-ordered left-set operator `LeftSet` (with general downward
     closure `leftSet_downward_closed`) and the canonical propositional left set `leftSatLang`
     paired with `satLang := SATCertificate.satWord`.
   - Proves `leftSatLang ∈ InNP`, `leftSatLang` is `≤_m^p`-complete for `InNP` (hence reduces via
     `≤_{1-tt}^p` to any `≤_{1-tt}^p`-hard set for `NP`), and the exact downward-closed initial-segment
     monotonicity theorem `wat92_leftSet_monotone_interval`.
-/

set_option autoImplicit false

namespace PNP.Wat92OneTTSparseAndLeftSetCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord
    sndWord_pairWord isPairWord_pairWord fstWord_length_le sndWord_length_le encodeWordList
    WordExpr encodeExpr decodeExpr evalExpr evalExpr_mono evalExpr_ge_rem evalExpr_length_le
    evalExpr_closed1 IsClosed PolyWitness PolyTimeFn)
open PNP.HeytingFPBinaryBridge
  (IsCoreWordExpr CorePolyWitness CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_id core_const core_comp core_pair core_fst core_snd core_fst_of core_snd_of
    core_ite core_iteBool core_eq core_consBit core_consBit_of core_headBit core_tailW
    core_tailW_of core_isNil core_append core_polyBudget core_loopBits_bounded)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup wordsUpTo mem_wordsUpTo_iff)
open PNP.PolyTimeTransducerBridge
  (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_satInP inBM_NP_cookLevin_reduction
    inBM_NP_of_corePolyTimeReduces)
open PNP.ImpagliazzoFiveWorldsCore (satInP_iff_inP core_unaryLe)
open PNP.SecondOrderPHHierarchy (core_notBool core_andBool core_orBool core_lenEq)
open PNP.OgiwaraWatanabeLeftSetCore
  (SparseWitness sparseWitness_nodup_length_le
    natToWordLsb wordToNat_natToWordLsb wordToNat_lt_two_pow natToWordLsb_wordToNat
    bvLe bvLe_iff bvMid bvMid_length wordToNat_bvMid bvSucc wordToNat_bvSucc
    leadingTrues core_leadingTrues core_bvLe core_bvMid core_bvSucc
    leftSatWord leftSatWord_encodeFormula_iff leftSatWord_malformed_formula
    leftSatWord_antitone leftSatWord_zero_iff_satWord inBM_NP_leftSatWord)
open PNP.YapThirdLevelCollapseCore (wordToNat wordToNat_testBit evalFormulaWord)

/-! ## Section 1: Concrete Clocked Word Machine (`WordProg`) and Complexity Classes -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Binary decision language `Word → Bool`. -/
abbrev Lang := Word → Bool

/-- Complement of a binary decision language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Double complement cancels pointwise. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- Concrete syntactic clocked word program: a 1-closed `WordExpr` in the pure functional
fragment (`IsCoreWordExpr`) compiling bijectively to clocked `BinaryMachine` transducers. -/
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
  rw [evalExpr_mono hle hev]
  rfl

/-- Output length bound for any halted `evalWordProg` computation. -/
theorem evalWordProg_length_le {p : WordProg} {fuel : Nat} {x out : Word}
    (h : evalWordProg p fuel x = some out) :
    out.length ≤ x.length + fuel := by
  unfold evalWordProg at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, r⟩, hev, rfl⟩
  have hlen := evalExpr_length_le hev
  dsimp only at hlen ⊢
  omega

/-- Concrete polynomial-time `WordProg` witness computing `f : Word → Word`. -/
structure PolyWordWitness (f : Word → Word) where
  -- Syntactic clocked word program.
  prog : WordProg
  -- Polynomial clock leading coefficient.
  coeff : Nat
  -- Polynomial clock degree.
  deg : Nat
  -- Exact step-counted correctness within `coeff * (|x| + 1) ^ deg` steps.
  spec : ∀ x : Word, evalWordProg prog (coeff * (x.length + 1) ^ deg) x = some (f x)

/-- Uniform deterministic polynomial-time word computability over `WordProg`. -/
def PolyWordFn (f : Word → Word) : Prop := Nonempty (PolyWordWitness f)

/-- Exact equivalence between `PolyWordFn` and `CorePolyTimeFn`. -/
theorem polyWordFn_iff_corePolyTimeFn (f : Word → Word) :
    PolyWordFn f ↔ CorePolyTimeFn f := by
  constructor
  · rintro ⟨w⟩
    refine ⟨⟨⟨w.prog.expr, w.prog.closed, w.coeff, w.deg, fun x => ?_⟩, w.prog.core⟩⟩
    have hx := w.spec x
    unfold evalWordProg at hx
    rcases Option.map_eq_some_iff.mp hx with ⟨⟨v, r⟩, hev, hv⟩
    dsimp only at hv; subst hv
    exact ⟨r, hev⟩
  · rintro ⟨w⟩
    refine ⟨⟨⟨w.prog, w.closed, w.core⟩, w.coeff, w.deg, fun x => ?_⟩⟩
    obtain ⟨r, hr⟩ := w.spec x
    simp [evalWordProg, hr]

/-- Extensionality for `PolyWordFn`. -/
theorem PolyWordFn.of_eq {f g : Word → Word} (hf : PolyWordFn f) (heq : ∀ x, f x = g x) :
    PolyWordFn g :=
  (polyWordFn_iff_corePolyTimeFn g).mpr
    (((polyWordFn_iff_corePolyTimeFn f).mp hf).of_eq heq)

/-- Every `PolyWordFn` has an explicit polynomial output-length bound. -/
theorem PolyWordFn.len_bound {f : Word → Word} (hf : PolyWordFn f) :
    ∃ c d : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ d := by
  rcases hf with ⟨w⟩
  refine ⟨w.coeff + 1, max w.deg 1, fun x => ?_⟩
  have hlen := evalWordProg_length_le (w.spec x)
  have h1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hpow1 : x.length + 1 ≤ (x.length + 1) ^ max w.deg 1 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (le_max_right w.deg 1)
  have hpowd : (x.length + 1) ^ w.deg ≤ (x.length + 1) ^ max w.deg 1 :=
    Nat.pow_le_pow_right h1 (le_max_left w.deg 1)
  have hmul : w.coeff * (x.length + 1) ^ w.deg ≤ w.coeff * (x.length + 1) ^ max w.deg 1 :=
    Nat.mul_le_mul_left _ hpowd
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Concrete deterministic polynomial time `P` over `WordProg`. -/
def InP (L : Lang) : Prop := PolyWordFn (fun x => [L x])

/-- Exact equivalence between `InP` and `ImpagliazzoFiveWorldsCore.InP`. -/
theorem inP_iff_public_inP (L : Lang) :
    InP L ↔ PNP.ImpagliazzoFiveWorldsCore.InP L := by
  rw [InP, polyWordFn_iff_corePolyTimeFn, ← inBM_P_iff_corePolyTimeFn_singleton,
    inBM_P_iff_satInP, satInP_iff_inP]

/-- Exact equivalence between `InP` and `SATCertificate.InP`. -/
theorem inP_iff_satInP (L : Lang) : InP L ↔ SATCertificate.InP L := by
  rw [inP_iff_public_inP, satInP_iff_inP]

/-- Concrete nondeterministic polynomial time `NP`: existence of a polynomial-time `WordProg`
verifier checking polynomial-length witnesses `w` paired via `pairWord x w`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Lang) (cw kw : Nat), InP V ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧ V (pairWord x w) = true

/-- Concrete co-nondeterministic polynomial time `coNP`: languages whose complement lies in `InNP`. -/
def InCoNP (L : Lang) : Prop := InNP (complLang L)

/-- Concrete deterministic exponential time `EXP = ⋃_k DTIME(2^{(|x|+2)^k})` over step-charged
`WordExpr` programs. -/
structure ExpWordWitness (L : Lang) where
  -- Single-input closed `WordExpr` decider.
  prog : WordExpr
  -- Single-input closedness certificate.
  closed : IsClosed 1 prog = true
  -- Exponential clock exponent `k` in budget `2 ^ ((|x| + 2) ^ k)`.
  expDeg : Nat
  -- Exact step-counted decision within `2 ^ ((|x| + 2) ^ expDeg)` steps.
  spec : ∀ x : Word, ∃ r, evalExpr (2 ^ ((x.length + 2) ^ expDeg)) [x] prog = some ([L x], r)

/-- Uniform deterministic exponential time `EXP`. -/
def InEXP (L : Lang) : Prop := Nonempty (ExpWordWitness L)

/-- `PolyWordFn` identity combinator. -/
theorem polyWord_id : PolyWordFn (fun x => x) :=
  (polyWordFn_iff_corePolyTimeFn _).mpr core_id

/-- `PolyWordFn` constant combinator. -/
theorem polyWord_const (w : Word) : PolyWordFn (fun _ => w) :=
  (polyWordFn_iff_corePolyTimeFn _).mpr (core_const w)

/-- `PolyWordFn` composition combinator. -/
theorem polyWord_comp {f g : Word → Word} (hg : PolyWordFn g) (hf : PolyWordFn f) :
    PolyWordFn (fun x => g (f x)) :=
  (polyWordFn_iff_corePolyTimeFn _).mpr
    (core_comp ((polyWordFn_iff_corePolyTimeFn g).mp hg) ((polyWordFn_iff_corePolyTimeFn f).mp hf))

/-- `PolyWordFn` pairing combinator. -/
theorem polyWord_pair {f g : Word → Word} (hf : PolyWordFn f) (hg : PolyWordFn g) :
    PolyWordFn (fun x => pairWord (f x) (g x)) :=
  (polyWordFn_iff_corePolyTimeFn _).mpr
    (core_pair ((polyWordFn_iff_corePolyTimeFn f).mp hf) ((polyWordFn_iff_corePolyTimeFn g).mp hg))

/-- `PolyWordFn` conditional on an `InP` Boolean predicate. -/
theorem polyWord_iteBool {p : Word → Bool} {t f : Word → Word}
    (hp : InP p) (ht : PolyWordFn t) (hf : PolyWordFn f) :
    PolyWordFn (fun x => if p x then t x else f x) :=
  (polyWordFn_iff_corePolyTimeFn _).mpr
    (core_iteBool ((polyWordFn_iff_corePolyTimeFn _).mp hp)
      ((polyWordFn_iff_corePolyTimeFn t).mp ht) ((polyWordFn_iff_corePolyTimeFn f).mp hf))

/-- `InP` is closed under Boolean complementation. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := by
  refine (polyWord_iteBool hL (polyWord_const [false]) (polyWord_const [true])).of_eq fun x => ?_
  cases h : L x <;> simp [complLang, h]

/-- `InP` is closed under pointwise equality. -/
theorem inP_of_eq {L₁ L₂ : Lang} (h : InP L₁) (heq : ∀ x, L₁ x = L₂ x) : InP L₂ :=
  h.of_eq fun x => congrArg (fun b => [b]) (heq x)

/-- Every constant Boolean language lies in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  polyWord_const [b]

/-- `InP ⊆ InNP`: any polynomial-time decider ignores an empty witness. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  refine ⟨fun z => L (fstWord z), 0, 0, ?_, fun x => ?_⟩
  · exact polyWord_comp hL ((polyWordFn_iff_corePolyTimeFn _).mpr core_fst)
  · constructor
    · intro hx; exact ⟨[], by simp, by simpa [fstWord_pairWord] using hx⟩
    · rintro ⟨w, _, hw⟩; simpa [fstWord_pairWord] using hw

/-- `InP ⊆ InCoNP`. -/
theorem inP_subset_inCoNP {L : Lang} (hL : InP L) : InCoNP L :=
  inP_subset_inNP (inP_compl hL)

/-- `InNP L ↔ InCoNP (complLang L)`. -/
theorem inNP_iff_inCoNP_compl (L : Lang) : InNP L ↔ InCoNP (complLang L) := by
  simp [InCoNP]

/-- Polynomial-to-exponential clock domination: `c * (n + 1) ^ d ≤ 2 ^ ((n + 2) ^ (c + d + 2))`. -/
theorem poly_le_two_pow_shifted (c d n : Nat) :
    c * (n + 1) ^ d ≤ 2 ^ ((n + 2) ^ (c + d + 2)) := by
  have h2pow : ∀ k : Nat, k ≤ 2 ^ k := fun k => Nat.le_of_lt Nat.lt_two_pow_self
  have hc : c ≤ 2 ^ c := h2pow c
  have hn : n + 1 ≤ 2 ^ (n + 1) := h2pow (n + 1)
  have hnd : (n + 1) ^ d ≤ 2 ^ (d * (n + 1)) := by
    calc (n + 1) ^ d ≤ (2 ^ (n + 1)) ^ d := Nat.pow_le_pow_left hn d
      _ = 2 ^ ((n + 1) * d) := (Nat.pow_mul 2 (n + 1) d).symm
      _ = 2 ^ (d * (n + 1)) := by rw [Nat.mul_comm]
  have hprod : c * (n + 1) ^ d ≤ 2 ^ (c + d * (n + 1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hc hnd
  have hexp : c + d * (n + 1) ≤ (n + 2) ^ (c + d + 2) := by
    have hge2 : 2 ≤ n + 2 := by omega
    have hpow_ge : ∀ m : Nat, m + 1 ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => decide
      | succ m ih => rw [Nat.pow_succ]; omega
    have h1 : c + d + 1 ≤ (n + 2) ^ (c + d + 1) := by
      calc c + d + 1 ≤ 2 ^ (c + d) := hpow_ge (c + d)
        _ ≤ (n + 2) ^ (c + d) := Nat.pow_le_pow_left hge2 _
        _ ≤ (n + 2) ^ (c + d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hmul : (c + d + 1) * (n + 2) ≤ (n + 2) ^ (c + d + 2) := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_right (n + 2) h1
    have hlin : c + d * (n + 1) ≤ (c + d + 1) * (n + 2) := by nlinarith
    exact Nat.le_trans hlin hmul
  exact Nat.le_trans hprod (Nat.pow_le_pow_right (by decide) hexp)

/-- `InP ⊆ InEXP`: every polynomial-time `WordProg` runs within exponential budget. -/
theorem inP_subset_inEXP {L : Lang} (hL : InP L) : InEXP L := by
  rcases hL with ⟨w⟩
  refine ⟨⟨w.prog.expr, w.prog.closed, w.coeff + w.deg + 2, fun x => ?_⟩⟩
  have hx := w.spec x
  unfold evalWordProg at hx
  rcases Option.map_eq_some_iff.mp hx with ⟨⟨v, r⟩, hev, hv⟩
  dsimp only at hv; subst hv
  exact ⟨_, evalExpr_mono (poly_le_two_pow_shifted w.coeff w.deg x.length) hev⟩

/-- `InEXP` is closed under Boolean complementation. -/
theorem inEXP_compl {L : Lang} (hL : InEXP L) : InEXP (complLang L) := by
  rcases hL with ⟨w⟩
  refine ⟨⟨.ite w.prog (.const [false]) (.const [true]), ?_, w.expDeg + 2, fun x => ?_⟩⟩
  · simp [IsClosed, w.closed]
  · obtain ⟨r₀, hr₀⟩ := w.spec x
    set B₀ := 2 ^ ((x.length + 2) ^ w.expDeg)
    set B := 2 ^ ((x.length + 2) ^ (w.expDeg + 2))
    have hpow_ge : (x.length + 2) ^ w.expDeg + 3 ≤ (x.length + 2) ^ (w.expDeg + 2) := by
      have ha : 1 ≤ (x.length + 2) ^ w.expDeg := Nat.pow_pos (by omega)
      have hb : 4 ≤ (x.length + 2) ^ 2 := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ (x.length + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [Nat.pow_add]
      nlinarith
    have h1 : 1 ≤ B₀ := Nat.pow_pos (by decide)
    have h2 : 8 * B₀ ≤ B := by
      calc 8 * B₀ = B₀ * 2 ^ 3 := by omega
        _ = 2 ^ ((x.length + 2) ^ w.expDeg + 3) := (Nat.pow_add 2 _ 3).symm
        _ ≤ B := Nat.pow_le_pow_right (by decide) hpow_ge
    have hB : B₀ + 5 ≤ B := by omega
    obtain ⟨B', hB'⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    obtain ⟨r, hr, hrm, _⟩ := evalExpr_ge_rem (margin := 4) (fuel := B') (by omega) hr₀
    have hr1 : 1 ≤ min r B' := Nat.le_min.mpr ⟨by omega, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, min r B' = k + 1 := ⟨min r B' - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    rw [hB']
    refine ⟨k - 1, ?_⟩
    simp only [evalExpr, hr, hk]
    cases hLx : L x with
    | true =>
        simp only [complLang, hLx, Bool.not_true, List.head?_cons, beq_self_eq_true, ↓reduceIte,
          List.length_singleton, hk1]
    | false =>
        simp only [complLang, hLx, Bool.not_false, List.head?_cons,
          show (some false == some true) = false by rfl, Bool.false_eq_true, ↓reduceIte,
          List.length_singleton, hk1]

/-- `InEXP` is closed under pointwise equality. -/
theorem inEXP_of_eq {L₁ L₂ : Lang} (h : InEXP L₁) (heq : ∀ x, L₁ x = L₂ x) : InEXP L₂ := by
  rcases h with ⟨w⟩
  exact ⟨⟨w.prog, w.closed, w.expDeg, fun x => by simpa [heq x] using w.spec x⟩⟩

/-- Exact equivalence between `InNP` and `UniversalMachineNKt.InBM_NP`. -/
theorem inNP_iff_inBM_NP (L : Lang) :
    InNP L ↔ UniversalMachineNKt.InBM_NP L := by
  constructor
  · rintro ⟨V, cw, kw, hVP, hspec⟩
    have hVcore : CorePolyTimeFn (fun z => [V z]) := (polyWordFn_iff_corePolyTimeFn _).mp hVP
    let V' : Lang := fun z =>
      decide ((sndWord z).length ≤ cw * ((fstWord z).length + 1) ^ kw) && V z
    have hlenCore : CorePolyTimeFn (fun z =>
        [decide ((sndWord z).length ≤ cw * ((fstWord z).length + 1) ^ kw)]) :=
      (core_unaryLe core_snd (core_comp (core_polyBudget cw kw) core_fst)).of_eq fun z => by
        simp [ImpagliazzoFiveWorldsCore.unaryLe_eq, List.length_replicate]
    have hV'BM : PNP.SecondOrderBoundedArith.InBM_P V' :=
      (inBM_P_iff_corePolyTimeFn_singleton V').mpr (core_andBool hlenCore hVcore)
    have hSig : PNP.SecondOrderPHHierarchy.InBM_SigmaP 1 L := by
      refine ⟨fun _ => cw + kw + 1, V', hV'BM, fun x => ?_⟩
      rw [hspec x]
      have hbd : cw * (x.length + 1) ^ kw ≤ (x.length + 2) ^ (cw + kw + 1) := by
        have h2 : cw ≤ (x.length + 2) ^ cw := by
          calc cw ≤ 2 ^ cw := Nat.le_of_lt Nat.lt_two_pow_self
            _ ≤ (x.length + 2) ^ cw := Nat.pow_le_pow_left (by omega) cw
        have h1 : (x.length + 1) ^ kw ≤ (x.length + 2) ^ kw :=
          Nat.pow_le_pow_left (by omega) kw
        calc cw * (x.length + 1) ^ kw
            ≤ (x.length + 2) ^ cw * (x.length + 2) ^ kw := Nat.mul_le_mul h2 h1
          _ = (x.length + 2) ^ (cw + kw) := (Nat.pow_add _ _ _).symm
          _ ≤ (x.length + 2) ^ (cw + kw + 1) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      simp only [PNP.SecondOrderPHHierarchy.altQuantSat]
      constructor
      · rintro ⟨w, hw, hVw⟩
        refine ⟨w, Nat.le_trans hw hbd, ?_⟩
        simp [V', fstWord_pairWord, sndWord_pairWord, hw, hVw]
      · rintro ⟨w, _, hV'w⟩
        change V' (pairWord x w) = true at hV'w
        simp only [V', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
          decide_eq_true_eq] at hV'w
        exact ⟨w, hV'w.1, hV'w.2⟩
    exact (UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mpr
      ((PNP.ProofSystemsWithAdvice.inBM_SigmaP1_iff_inNP L).mp hSig)
  · intro hL
    have hSig := (PNP.ProofSystemsWithAdvice.inBM_SigmaP1_iff_inNP L).mpr
      ((UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mp hL)
    obtain ⟨degs, V, hVBM, hspec⟩ := hSig
    let d := degs 0
    have hVcore : CorePolyTimeFn (fun z => [V z]) :=
      (inBM_P_iff_corePolyTimeFn_singleton V).mp hVBM
    let V' : Lang := fun z =>
      decide ((sndWord z).length ≤ ((fstWord z).length + 2) ^ d) && V z
    have hbud : CorePolyTimeFn (fun z => List.replicate (((fstWord z).length + 2) ^ d) true) :=
      (core_comp (core_polyBudget 1 d) (core_consBit_of core_fst true)).of_eq fun z => by
        simp only [List.length_cons, Nat.one_mul]
    have hlenCore : CorePolyTimeFn (fun z =>
        [decide ((sndWord z).length ≤ ((fstWord z).length + 2) ^ d)]) :=
      (core_unaryLe core_snd hbud).of_eq fun z => by
        simp [ImpagliazzoFiveWorldsCore.unaryLe_eq, List.length_replicate]
    have hV'P : InP V' :=
      (polyWordFn_iff_corePolyTimeFn _).mpr (core_andBool hlenCore hVcore)
    refine ⟨V', 2 ^ d, d, hV'P, fun x => ?_⟩
    rw [hspec x]
    have hbd : (x.length + 2) ^ d ≤ 2 ^ d * (x.length + 1) ^ d := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) d
    simp only [PNP.SecondOrderPHHierarchy.altQuantSat]
    constructor
    · rintro ⟨w, hw, hVw⟩
      have hwd : w.length ≤ (x.length + 2) ^ d := hw
      refine ⟨w, Nat.le_trans hwd hbd, ?_⟩
      simp [V', fstWord_pairWord, sndWord_pairWord, hwd, hVw]
    · rintro ⟨w, _, hV'w⟩
      simp only [V', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq] at hV'w
      exact ⟨w, hV'w.1, hV'w.2⟩

/-! ## Section 2: Sparsity, Tally Sets, `OneTTType`, and Polynomial Reducibilities -/

/-- Polynomial census bound for a sparse set `S`: at every length `n`, at most `cs * (n + 1) ^ ks`
words of length `≤ n` belong to `S`. -/
abbrev SparseCensus (S : Lang) (cs ks : Nat) : Prop := SparseWitness S cs ks

/-- A binary language `S` is sparse (`IsSparse S`) iff its census up to length `n` is bounded by
some polynomial `cs * (n + 1) ^ ks`. -/
def IsSparse (S : Lang) : Prop := ∃ cs ks : Nat, SparseCensus S cs ks

/-- A binary language `T` is tally (`IsTally T`) iff every accepted word consists exclusively of
`true` bits (`T ⊆ 1*`). -/
def IsTally (T : Lang) : Prop := ∀ w : Word, T w = true → ∀ b ∈ w, b = true

/-- Duplicate-free list census bound: under `SparseCensus S cs ks`, any duplicate-free list `qs`
of accepted words of length `≤ n` has length `≤ cs * (n + 1) ^ ks`. -/
theorem sparseCensus_nodup_le {S : Lang} {cs ks n : Nat} (hS : SparseCensus S cs ks)
    {qs : List Word} (hnodup : qs.Nodup) (hmem : ∀ q ∈ qs, q.length ≤ n ∧ S q = true) :
    qs.length ≤ cs * (n + 1) ^ ks :=
  sparseWitness_nodup_length_le hS hnodup hmem

/-- Every tally language is sparse (with linear census bound `1 * (n + 1) ^ 1`). -/
theorem isTally_implies_isSparse {T : Lang} (hT : IsTally T) : IsSparse T :=
  PNP.OgiwaraWatanabeLeftSetCore.isTally_implies_isSparse hT

/-- The empty language is tally and sparse with census `0`. -/
theorem isSparse_empty : IsSparse (fun _ => false) := by
  refine ⟨0, 0, fun n => ?_⟩
  simp

/-- Every singleton language `{w₀}` is sparse with constant census `1`. -/
theorem isSparse_singleton (w₀ : Word) : IsSparse (fun w => decide (w = w₀)) := by
  refine ⟨1, 0, fun n => ?_⟩
  have hle : ((wordsUpTo n).filter (fun w => decide (w = w₀))).length ≤ 1 := by
    have hnodup : ((wordsUpTo n).filter (fun w => decide (w = w₀))).Nodup := by
      have hup : ∀ m : Nat, (wordsUpTo m).Nodup := by
        intro m
        induction m with
        | zero => simp [wordsUpTo]
        | succ m ih =>
            simp only [wordsUpTo, List.nodup_append]
            refine ⟨ih, wordsOfLen_nodup (m + 1), fun u hu v hv heq => ?_⟩
            subst heq
            have h1 := (mem_wordsUpTo_iff m u).mp hu
            have h2 := (mem_wordsOfLen_iff (m + 1) u).mp hv
            omega
      exact (hup n).filter _
    cases hf : (wordsUpTo n).filter (fun w => decide (w = w₀)) with
    | nil => simp
    | cons a rest =>
        cases rest with
        | nil => simp
        | cons b tl =>
            rw [hf] at hnodup
            have ha : a = w₀ := by
              have hmem : a ∈ (wordsUpTo n).filter (fun w => decide (w = w₀)) := by rw [hf]; simp
              exact of_decide_eq_true (List.mem_filter.mp hmem).2
            have hb : b = w₀ := by
              have hmem : b ∈ (wordsUpTo n).filter (fun w => decide (w = w₀)) := by rw [hf]; simp
              exact of_decide_eq_true (List.mem_filter.mp hmem).2
            have hne : a ≠ b := (List.nodup_cons.mp hnodup).1 ∘ (by intro h; subst h; simp)
            exact False.elim (hne (ha.trans hb.symm))
  simpa using hle

/-- Exact classification of all four 1-bit Boolean truth-table operations in `≤_{1-tt}^p`:
constant `false` (`const0`), constant `true` (`const1`), positive identity (`pos`), and
logical negation (`neg`). -/
inductive OneTTType : Type where
  | const0
  | const1
  | pos
  | neg
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `OneTTType` truth table on a single oracle answer bit `b`. -/
def OneTTType.eval : OneTTType → Bool → Bool
  | .const0, _ => false
  | .const1, _ => true
  | .pos, b => b
  | .neg, b => !b

/-- Output negation of a `OneTTType` (`(op.negate).eval b = !(op.eval b)`). -/
def OneTTType.negate : OneTTType → OneTTType
  | .const0 => .const1
  | .const1 => .const0
  | .pos => .neg
  | .neg => .pos

/-- Oracle-bit negation of a `OneTTType` (`(op.flipOracle).eval (!b) = op.eval b`). -/
def OneTTType.flipOracle : OneTTType → OneTTType
  | .const0 => .const0
  | .const1 => .const1
  | .pos => .neg
  | .neg => .pos

/-- Sequential composition of two 1-bit Boolean operations (`(op₁.comp op₂).eval b = op₁.eval (op₂.eval b)`). -/
def OneTTType.comp : OneTTType → OneTTType → OneTTType
  | .const0, _ => .const0
  | .const1, _ => .const1
  | .pos, op₂ => op₂
  | .neg, op₂ => op₂.negate

/-- `OneTTType.negate` negates the output bit. -/
@[simp] theorem OneTTType.eval_negate (op : OneTTType) (b : Bool) :
    op.negate.eval b = !op.eval b := by
  cases op <;> cases b <;> rfl

/-- `OneTTType.flipOracle` compensates for complementing the oracle answer bit. -/
@[simp] theorem OneTTType.eval_flipOracle (op : OneTTType) (b : Bool) :
    op.flipOracle.eval (!b) = op.eval b := by
  cases op <;> cases b <;> rfl

/-- `OneTTType.comp` composes 1-bit Boolean operations. -/
@[simp] theorem OneTTType.eval_comp (op₁ op₂ : OneTTType) (b : Bool) :
    (op₁.comp op₂).eval b = op₁.eval (op₂.eval b) := by
  cases op₁ <;> cases op₂ <;> cases b <;> rfl

/-- Exhaustiveness of `OneTTType`: every Boolean function `f : Bool → Bool` equals `op.eval`
for a unique `op : OneTTType`. -/
def OneTTType.ofBoolFn (f : Bool → Bool) : OneTTType :=
  match f false, f true with
  | false, false => .const0
  | true, true => .const1
  | false, true => .pos
  | true, false => .neg

/-- `OneTTType.ofBoolFn f` evaluates identically to `f`. -/
@[simp] theorem OneTTType.eval_ofBoolFn (f : Bool → Bool) (b : Bool) :
    (OneTTType.ofBoolFn f).eval b = f b := by
  unfold OneTTType.ofBoolFn
  cases h0 : f false <;> cases h1 : f true <;> cases b <;> simp [OneTTType.eval, h0, h1]

/-- Canonical 2-bit word encoding of `OneTTType`:
`const0 ↦ [false, false]`, `const1 ↦ [true, true]`, `pos ↦ [false, true]`, `neg ↦ [true, false]`
(matching `[op.eval false, op.eval true]`). -/
def encodeOneTTType : OneTTType → Word
  | .const0 => [false, false]
  | .const1 => [true, true]
  | .pos => [false, true]
  | .neg => [true, false]

/-- Decoder inverting `encodeOneTTType` (defaulting malformed words to `const0`). -/
def decodeOneTTType : Word → OneTTType
  | [false, false] => .const0
  | [true, true] => .const1
  | [false, true] => .pos
  | [true, false] => .neg
  | _ => .const0

/-- Exact round-trip law `decodeOneTTType (encodeOneTTType op) = op`. -/
@[simp] theorem decodeOneTTType_encodeOneTTType (op : OneTTType) :
    decodeOneTTType (encodeOneTTType op) = op := by
  cases op <;> rfl

/-- Exact 2-bit encoding equals `[op.eval false, op.eval true]`. -/
theorem encodeOneTTType_eq_evals (op : OneTTType) :
    encodeOneTTType op = [op.eval false, op.eval true] := by
  cases op <;> rfl

/-- `encodeOneTTType` always has length `2`. -/
@[simp] theorem encodeOneTTType_length (op : OneTTType) :
    (encodeOneTTType op).length = 2 := by
  cases op <;> rfl

/-- `encodeOneTTType` is injective. -/
theorem encodeOneTTType_inj {op₁ op₂ : OneTTType}
    (h : encodeOneTTType op₁ = encodeOneTTType op₂) : op₁ = op₂ := by
  have := congrArg decodeOneTTType h
  simpa using this

/-- Concrete polynomial-time many-one reduction witness (`L₁ ≤_m^p L₂`). -/
structure PolyManyOneWitness (L₁ L₂ : Lang) where
  -- Reduction map `f : Word → Word`.
  f : Word → Word
  -- Polynomial-time computability of `f` in `WordProg`.
  f_poly : PolyWordFn f
  -- Exact preservation of membership.
  spec : ∀ x : Word, L₁ x = L₂ (f x)

/-- Polynomial-time many-one reducibility `L₁ ≤_m^p L₂`. -/
def PolyManyOneRed (L₁ L₂ : Lang) : Prop := Nonempty (PolyManyOneWitness L₁ L₂)

/-- Concrete polynomial-time one-truth-table reduction witness (`L ≤_{1-tt}^p S`) exposing the
query generator `query` and the explicit `OneTTType` sign classification `op`. -/
structure Poly1TTWitness (L S : Lang) where
  -- Single-query generator `q(x)`.
  query : Word → Word
  -- 1-bit truth-table selector `op(x) ∈ {const0, const1, pos, neg}`.
  op : Word → OneTTType
  -- Polynomial-time computability of `query` in `WordProg`.
  query_poly : PolyWordFn query
  -- Polynomial-time computability of `encodeOneTTType ∘ op` in `WordProg`.
  op_poly : PolyWordFn (fun x => encodeOneTTType (op x))
  -- Exact 1-truth-table evaluation correctness.
  spec : ∀ x : Word, L x = (op x).eval (S (query x))

/-- Polynomial-time one-truth-table reducibility `L ≤_{1-tt}^p S`. -/
def Poly1TTRed (L S : Lang) : Prop := Nonempty (Poly1TTWitness L S)

/-- Concrete polynomial-time two-truth-table reduction witness (`L ≤_{2-tt}^p S`). -/
structure Poly2TTWitness (L S : Lang) where
  -- First query generator.
  query₁ : Word → Word
  -- Second query generator.
  query₂ : Word → Word
  -- Two-input Boolean truth-table evaluator `tt(x, b₁, b₂)`.
  tt : Word → Bool → Bool → Bool
  -- Polynomial-time computability of `query₁`.
  query₁_poly : PolyWordFn query₁
  -- Polynomial-time computability of `query₂`.
  query₂_poly : PolyWordFn query₂
  -- Polynomial-time computability of each of the 4 truth-table entries.
  tt_poly : ∀ b₁ b₂ : Bool, InP (fun x => tt x b₁ b₂)
  -- Exact 2-truth-table evaluation correctness.
  spec : ∀ x : Word, L x = tt x (S (query₁ x)) (S (query₂ x))

/-- Polynomial-time two-truth-table reducibility `L ≤_{2-tt}^p S`. -/
def Poly2TTRed (L S : Lang) : Prop := Nonempty (Poly2TTWitness L S)

/-- Reflexivity of `≤_m^p`. -/
theorem polyManyOneRed_refl (L : Lang) : PolyManyOneRed L L :=
  ⟨⟨fun x => x, polyWord_id, fun _ => rfl⟩⟩

/-- Transitivity of `≤_m^p`. -/
theorem polyManyOneRed_trans {L₁ L₂ L₃ : Lang}
    (h₁ : PolyManyOneRed L₁ L₂) (h₂ : PolyManyOneRed L₂ L₃) : PolyManyOneRed L₁ L₃ := by
  rcases h₁ with ⟨w₁⟩; rcases h₂ with ⟨w₂⟩
  exact ⟨⟨fun x => w₂.f (w₁.f x), polyWord_comp w₂.f_poly w₁.f_poly,
    fun x => (w₁.spec x).trans (w₂.spec (w₁.f x))⟩⟩

/-- Downward closure of `InP` under `≤_m^p`. -/
theorem polyManyOneRed_inP_of_target {L₁ L₂ : Lang}
    (hred : PolyManyOneRed L₁ L₂) (h₂ : InP L₂) : InP L₁ := by
  rcases hred with ⟨w⟩
  exact (polyWord_comp h₂ w.f_poly).of_eq fun x => congrArg (fun b => [b]) (w.spec x).symm

/-- Downward closure of `InNP` under `≤_m^p`. -/
theorem polyManyOneRed_inNP_of_target {L₁ L₂ : Lang}
    (hred : PolyManyOneRed L₁ L₂) (h₂ : InNP L₂) : InNP L₁ := by
  rcases hred with ⟨w⟩
  rw [inNP_iff_inBM_NP] at h₂ ⊢
  exact inBM_NP_of_corePolyTimeReduces w.f ((polyWordFn_iff_corePolyTimeFn _).mp w.f_poly) w.spec h₂

/-- Every `≤_m^p` reduction is a positive `≤_{1-tt}^p` reduction (`op = pos`). -/
theorem polyManyOneRed_implies_poly1TTRed {L S : Lang} (h : PolyManyOneRed L S) :
    Poly1TTRed L S := by
  rcases h with ⟨w⟩
  exact ⟨⟨w.f, fun _ => .pos, w.f_poly, polyWord_const (encodeOneTTType .pos), w.spec⟩⟩

/-- Reflexivity of `≤_{1-tt}^p`. -/
theorem poly1TTRed_refl (L : Lang) : Poly1TTRed L L :=
  polyManyOneRed_implies_poly1TTRed (polyManyOneRed_refl L)

/-- Helper: word-level `OneTTType.negate` on canonical 2-bit encodings. -/
def negateOneTTWord (w : Word) : Word :=
  if w == [false, false] then [true, true]
  else if w == [true, true] then [false, false]
  else if w == [false, true] then [true, false]
  else [false, true]

/-- `negateOneTTWord` realizes `OneTTType.negate` on canonical 2-bit encodings. -/
theorem negateOneTTWord_encode (op : OneTTType) :
    negateOneTTWord (encodeOneTTType op) = encodeOneTTType op.negate := by
  cases op <;> rfl

/-- `negateOneTTWord` is computable in `PolyWordFn`. -/
theorem polyWord_negateOneTTWord : PolyWordFn negateOneTTWord := by
  refine (polyWordFn_iff_corePolyTimeFn _).mpr ?_
  have h1 := core_eq core_id (core_const [false, false])
  have h2 := core_eq core_id (core_const [true, true])
  have h3 := core_eq core_id (core_const [false, true])
  exact (core_iteBool h1 (core_const [true, true])
    (core_iteBool h2 (core_const [false, false])
      (core_iteBool h3 (core_const [true, false]) (core_const [false, true])))).of_eq fun _ => rfl

/-- Helper: word-level `OneTTType.flipOracle` on canonical 2-bit encodings. -/
def flipOracleOneTTWord (w : Word) : Word :=
  if w == [false, true] then [true, false]
  else if w == [true, false] then [false, true]
  else w

/-- `flipOracleOneTTWord` realizes `OneTTType.flipOracle` on canonical 2-bit encodings. -/
theorem flipOracleOneTTWord_encode (op : OneTTType) :
    flipOracleOneTTWord (encodeOneTTType op) = encodeOneTTType op.flipOracle := by
  cases op <;> rfl

/-- `flipOracleOneTTWord` is computable in `PolyWordFn`. -/
theorem polyWord_flipOracleOneTTWord : PolyWordFn flipOracleOneTTWord := by
  refine (polyWordFn_iff_corePolyTimeFn _).mpr ?_
  have h1 := core_eq core_id (core_const [false, true])
  have h2 := core_eq core_id (core_const [true, false])
  exact (core_iteBool h1 (core_const [true, false])
    (core_iteBool h2 (core_const [false, true]) core_id)).of_eq fun _ => rfl

/-- Helper: word-level `OneTTType.comp` on paired canonical 2-bit encodings. -/
def compOneTTWord (z : Word) : Word :=
  let w₁ := fstWord z
  let w₂ := sndWord z
  if w₁ == [false, false] then [false, false]
  else if w₁ == [true, true] then [true, true]
  else if w₁ == [false, true] then w₂
  else negateOneTTWord w₂

/-- `compOneTTWord` realizes `OneTTType.comp` on canonical 2-bit encodings. -/
theorem compOneTTWord_encode (op₁ op₂ : OneTTType) :
    compOneTTWord (pairWord (encodeOneTTType op₁) (encodeOneTTType op₂)) =
      encodeOneTTType (op₁.comp op₂) := by
  cases op₁ <;> cases op₂ <;> rfl

/-- `compOneTTWord` is computable in `PolyWordFn`. -/
theorem polyWord_compOneTTWord : PolyWordFn compOneTTWord := by
  refine (polyWordFn_iff_corePolyTimeFn _).mpr ?_
  have h1 := core_eq core_fst (core_const [false, false])
  have h2 := core_eq core_fst (core_const [true, true])
  have h3 := core_eq core_fst (core_const [false, true])
  have hneg := core_comp ((polyWordFn_iff_corePolyTimeFn _).mp polyWord_negateOneTTWord) core_snd
  exact (core_iteBool h1 (core_const [false, false])
    (core_iteBool h2 (core_const [true, true])
      (core_iteBool h3 core_snd hneg))).of_eq fun _ => rfl

/-- Exact left-complement invariance of `≤_{1-tt}^p`: `A ≤_{1-tt}^p B ↔ Aᶜ ≤_{1-tt}^p B`. -/
theorem poly1TTRed_compl_left_iff (A B : Lang) :
    Poly1TTRed A B ↔ Poly1TTRed (complLang A) B := by
  have hdir : ∀ X Y : Lang, Poly1TTRed X Y → Poly1TTRed (complLang X) Y := by
    intro X Y ⟨w⟩
    refine ⟨⟨w.query, fun x => (w.op x).negate, w.query_poly, ?_, fun x => ?_⟩⟩
    · exact (polyWord_comp polyWord_negateOneTTWord w.op_poly).of_eq fun x =>
        negateOneTTWord_encode (w.op x)
    · simp [complLang, w.spec x]
  exact ⟨hdir A B, fun h => by simpa [complLang_complLang] using hdir (complLang A) B h⟩

/-- Exact right-complement invariance of `≤_{1-tt}^p`: `A ≤_{1-tt}^p B ↔ A ≤_{1-tt}^p Bᶜ`. -/
theorem poly1TTRed_compl_right_iff (A B : Lang) :
    Poly1TTRed A B ↔ Poly1TTRed A (complLang B) := by
  have hdir : ∀ X Y : Lang, Poly1TTRed X Y → Poly1TTRed X (complLang Y) := by
    intro X Y ⟨w⟩
    refine ⟨⟨w.query, fun x => (w.op x).flipOracle, w.query_poly, ?_, fun x => ?_⟩⟩
    · exact (polyWord_comp polyWord_flipOracleOneTTWord w.op_poly).of_eq fun x =>
        flipOracleOneTTWord_encode (w.op x)
    · simp [complLang, w.spec x]
  exact ⟨hdir A B, fun h => by simpa [complLang_complLang] using hdir A (complLang B) h⟩

/-- Every language reduces via `≤_{1-tt}^p` to its own complement (`Aᶜ ≤_{1-tt}^p A`). -/
theorem complLang_poly1TTRed_self (A : Lang) : Poly1TTRed (complLang A) A :=
  (poly1TTRed_compl_left_iff A A).mp (poly1TTRed_refl A)

/-- Left-composition: `A ≤_m^p B` and `B ≤_{1-tt}^p C` imply `A ≤_{1-tt}^p C`. -/
theorem polyManyOne_comp_poly1TT {A B C : Lang}
    (h₁ : PolyManyOneRed A B) (h₂ : Poly1TTRed B C) : Poly1TTRed A C := by
  rcases h₁ with ⟨w₁⟩; rcases h₂ with ⟨w₂⟩
  exact ⟨⟨fun x => w₂.query (w₁.f x), fun x => w₂.op (w₁.f x),
    polyWord_comp w₂.query_poly w₁.f_poly, polyWord_comp w₂.op_poly w₁.f_poly,
    fun x => (w₁.spec x).trans (w₂.spec (w₁.f x))⟩⟩

/-- Transitivity of `≤_{1-tt}^p`: `A ≤_{1-tt}^p B` and `B ≤_{1-tt}^p C` imply `A ≤_{1-tt}^p C`. -/
theorem poly1TTRed_trans {A B C : Lang}
    (h₁ : Poly1TTRed A B) (h₂ : Poly1TTRed B C) : Poly1TTRed A C := by
  rcases h₁ with ⟨w₁⟩; rcases h₂ with ⟨w₂⟩
  refine ⟨⟨fun x => w₂.query (w₁.query x), fun x => (w₁.op x).comp (w₂.op (w₁.query x)),
    polyWord_comp w₂.query_poly w₁.query_poly, ?_, fun x => ?_⟩⟩
  · have hop₂ := polyWord_comp w₂.op_poly w₁.query_poly
    exact (polyWord_comp polyWord_compOneTTWord (polyWord_pair w₁.op_poly hop₂)).of_eq fun x =>
      compOneTTWord_encode (w₁.op x) (w₂.op (w₁.query x))
  · rw [w₁.spec x, w₂.spec (w₁.query x), OneTTType.eval_comp]

/-- Downward closure of `InP` under `≤_{1-tt}^p`: if `A ≤_{1-tt}^p B` and `B ∈ P`, then `A ∈ P`. -/
theorem poly1TTRed_inP_of_target {A B : Lang}
    (hred : Poly1TTRed A B) (hB : InP B) : InP A := by
  rcases hred with ⟨w⟩
  have hBq : InP (fun x => B (w.query x)) := polyWord_comp hB w.query_poly
  have hnotBq : InP (fun x => !B (w.query x)) := inP_compl hBq
  have his0 : InP (fun x => encodeOneTTType (w.op x) == [false, false]) :=
    (polyWordFn_iff_corePolyTimeFn _).mpr
      (core_eq ((polyWordFn_iff_corePolyTimeFn _).mp w.op_poly) (core_const [false, false]))
  have his1 : InP (fun x => encodeOneTTType (w.op x) == [true, true]) :=
    (polyWordFn_iff_corePolyTimeFn _).mpr
      (core_eq ((polyWordFn_iff_corePolyTimeFn _).mp w.op_poly) (core_const [true, true]))
  have hisP : InP (fun x => encodeOneTTType (w.op x) == [false, true]) :=
    (polyWordFn_iff_corePolyTimeFn _).mpr
      (core_eq ((polyWordFn_iff_corePolyTimeFn _).mp w.op_poly) (core_const [false, true]))
  refine (polyWord_iteBool his0 (polyWord_const [false])
    (polyWord_iteBool his1 (polyWord_const [true])
      (polyWord_iteBool hisP hBq hnotBq))).of_eq fun x => ?_
  rw [w.spec x]
  cases hop : w.op x <;> simp [encodeOneTTType, OneTTType.eval]

/-- Every `InP` language reduces via `≤_{1-tt}^p` to any language `S` (using only `const0`/`const1`). -/
theorem inP_poly1TTRed_any {A : Lang} (hA : InP A) (S : Lang) : Poly1TTRed A S := by
  refine ⟨⟨fun _ => [], fun x => if A x then .const1 else .const0, polyWord_const [], ?_, fun x => ?_⟩⟩
  · exact (polyWord_iteBool hA (polyWord_const [true, true]) (polyWord_const [false, false])).of_eq
      fun x => by cases A x <;> rfl
  · cases A x <;> rfl

/-- Every `≤_{1-tt}^p` reduction embeds into `≤_{2-tt}^p` (ignoring the second query). -/
theorem poly1TTRed_implies_poly2TTRed {L S : Lang} (h : Poly1TTRed L S) : Poly2TTRed L S := by
  rcases h with ⟨w⟩
  refine ⟨⟨w.query, fun _ => [], fun x b₁ _ => (w.op x).eval b₁, w.query_poly, polyWord_const [],
    fun b₁ _ => ?_, w.spec⟩⟩
  have h1 : CorePolyTimeFn (fun x => encodeOneTTType (w.op x)) :=
    (polyWordFn_iff_corePolyTimeFn _).mp w.op_poly
  cases b₁ with
  | false =>
      exact (polyWordFn_iff_corePolyTimeFn _).mpr
        ((core_comp core_headBit h1).of_eq fun x => by
          cases hop : w.op x <;> simp [hop, encodeOneTTType, OneTTType.eval])
  | true =>
      exact (polyWordFn_iff_corePolyTimeFn _).mpr
        ((core_comp core_headBit (core_tailW_of h1)).of_eq fun x => by
          cases hop : w.op x <;> simp [hop, encodeOneTTType, OneTTType.eval])

/-! ## Section 3: Generic Left-Set Operator and Watanabe's Canonical `Left(SAT)` -/

/-- Generic left-set operator for a witness-checked relation `V` with witness length bound
`B(|x|)`: `(x, w) ∈ LeftSet V B` iff `|w| = B(|x|)` and some witness `w'` of length `B(|x|)`
with `wordToNat w ≤ wordToNat w'` satisfies `V (pairWord x w') = true`. -/
def LeftSet (V : Lang) (B : Nat → Nat) (z : Word) : Bool :=
  if isPairWord z then
    let x := fstWord z
    let w := sndWord z
    let m := B x.length
    (w.length == m) &&
      (wordsOfLen m).any fun w' => bvLe w w' && V (pairWord x w')
  else false

/-- Exact downward-closure (antitone initial-segment property) for the generic `LeftSet` operator:
if `u` and `v` have equal length, `wordToNat u ≤ wordToNat v`, and `(x, v) ∈ LeftSet V B`, then
`(x, u) ∈ LeftSet V B`. -/
theorem leftSet_downward_closed (V : Lang) (B : Nat → Nat) (x : Word)
    {u v : Word} (hlen : u.length = v.length) (hle : wordToNat u ≤ wordToNat v)
    (hv : LeftSet V B (pairWord x v) = true) :
    LeftSet V B (pairWord x u) = true := by
  simp only [LeftSet, isPairWord_pairWord, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
    Bool.and_eq_true, beq_iff_eq, List.any_eq_true, mem_wordsOfLen_iff] at hv ⊢
  rcases hv with ⟨hvlen, w', hw'len, hv_le, hVw'⟩
  have hu_le : bvLe u w' = true :=
    (bvLe_iff (by omega)).mpr (Nat.le_trans hle ((bvLe_iff (by omega)).mp hv_le))
  exact ⟨by omega, w', hw'len, hu_le, hVw'⟩

/-- Canonical propositional `SAT` language (`SATCertificate.satWord`). -/
abbrev satLang : Lang := SATCertificate.satWord

/-- Canonical Watanabe / Ogiwara–Watanabe left set `Left(SAT)` over encoded formulas:
`(encodeFormula φ, w) ∈ leftSatLang` iff `|w| = m` and there exists a satisfying assignment
`w'` of length `m` with `wordToNat w ≤ wordToNat w'`. -/
abbrev leftSatLang : Lang := leftSatWord

/-- `satLang` belongs to `InNP`. -/
theorem satLang_inNP : InNP satLang := by
  have hdec : CorePolyTimeFn (fun z => [(decodeFormula (fstWord z)).isSome]) :=
    core_comp ((inBM_P_iff_corePolyTimeFn_singleton _).mp
      PNP.ProofSystemsWithAdvice.inBM_P_decodeFormula_isSome) core_fst
  have hev : CorePolyTimeFn (fun z => [evalFormulaWord (fstWord z) (sndWord z) == [true]]) :=
    core_eq (PNP.YapThirdLevelCollapseCore.core_evalFormulaWord core_fst core_snd) (core_const [true])
  have hlen : CorePolyTimeFn (fun z => [(sndWord z).length == (leadingTrues (fstWord z)).length]) :=
    core_lenEq core_snd (core_leadingTrues core_fst)
  let V : Lang := fun z =>
    (decodeFormula (fstWord z)).isSome &&
      ((sndWord z).length == (leadingTrues (fstWord z)).length) &&
      (evalFormulaWord (fstWord z) (sndWord z) == [true])
  have hVP : InP V :=
    (polyWordFn_iff_corePolyTimeFn _).mpr (core_andBool (core_andBool hdec hlen) hev)
  refine ⟨V, 1, 1, hVP, fun x => ?_⟩
  cases hd : decodeFormula x with
  | none =>
      simp only [satLang, satWord, hd, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _ hVw
      simp [V, fstWord_pairWord, hd] at hVw
  | some nf =>
      rcases nf with ⟨m, f⟩
      have hx : x = encodeFormula f := decodeFormula_sound hd
      subst hx
      rw [SATCertificate.satWord_encodeFormula_iff]
      constructor
      · rintro ⟨α, hα⟩
        let w : Word := (List.range m).map fun j => if hj : j < m then α ⟨j, hj⟩ else false
        have hwlen : w.length = m := by simp [w]
        have hm_le : m ≤ (encodeFormula f).length := by
          simp [encodeFormula, unary]
        refine ⟨w, by rw [hwlen, Nat.one_mul, Nat.pow_one]; omega, ?_⟩
        have hbit : ∀ i : Fin m, w.getD i.val false = α i := by
          intro ⟨i, hi⟩; simp [w, List.getD_eq_getElem?_getD, hi]
        have hevw := PNP.YapThirdLevelCollapseCore.evalFormulaWord_encodeFormula f w α hbit
        simp [V, fstWord_pairWord, sndWord_pairWord,
          OgiwaraWatanabeLeftSetCore.leadingTrues_encodeFormula, hwlen, hevw, hα]
      · rintro ⟨w, _, hVw⟩
        simp only [V, fstWord_pairWord, sndWord_pairWord,
          SATCertificate.decodeFormula_encodeFormula, Option.isSome_some, Bool.true_and,
          OgiwaraWatanabeLeftSetCore.leadingTrues_encodeFormula, List.length_replicate,
          Bool.and_eq_true, beq_iff_eq] at hVw
        have hbit : ∀ i : Fin m, w.getD i.val false = (wordToNat w).testBit i.val :=
          fun i => (wordToNat_testBit w i.val).symm
        have hevw := PNP.YapThirdLevelCollapseCore.evalFormulaWord_encodeFormula f w
          (fun i => (wordToNat w).testBit i.val) hbit
        rw [hevw] at hVw
        exact ⟨fun i => (wordToNat w).testBit i.val, (List.cons.inj hVw.2).1⟩

/-- Cook–Levin `≤_m^p`-completeness of `satLang` for `InNP`. -/
theorem satLang_np_complete {L : Lang} (hL : InNP L) : PolyManyOneRed L satLang := by
  obtain ⟨f, hf, hspec⟩ := inBM_NP_cookLevin_reduction ((inNP_iff_inBM_NP L).mp hL)
  exact ⟨⟨f, (polyWordFn_iff_corePolyTimeFn f).mpr hf, hspec⟩⟩

/-- `leftSatLang` belongs to `InNP`. -/
theorem leftSatLang_inNP : InNP leftSatLang :=
  (inNP_iff_inBM_NP leftSatLang).mpr inBM_NP_leftSatWord

/-- `leftSatLang ≤_m^p satLang` via Cook–Levin. -/
theorem leftSatLang_manyOneRed_satLang : PolyManyOneRed leftSatLang satLang :=
  satLang_np_complete leftSatLang_inNP

/-- Helper: replace every bit in a word by `false`, preserving length (`List.replicate w.length false`). -/
def zeroOutBits (w : Word) : Word :=
  w.foldl (fun acc _ => false :: acc) []

private theorem zeroOutBits_eq : ∀ (w acc : Word),
    w.foldl (fun a _ => false :: a) acc = List.replicate w.length false ++ acc
  | [], _ => rfl
  | _ :: bs, acc => by
      simp only [List.foldl_cons, List.length_cons, List.replicate_succ]
      rw [zeroOutBits_eq bs (false :: acc)]
      have h : ∀ k : Nat, List.replicate k false ++ (false :: acc) =
          false :: (List.replicate k false ++ acc) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, ih]
      exact h bs.length

/-- `zeroOutBits w = List.replicate w.length false`. -/
theorem zeroOutBits_eq_replicate (w : Word) : zeroOutBits w = List.replicate w.length false := by
  rw [zeroOutBits, zeroOutBits_eq, List.append_nil]

/-- `fun x => List.replicate (f x).length false` is computable in `CorePolyTimeFn`. -/
theorem core_zeroOutBits {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (f x).length false) := by
  rcases hf with ⟨wf⟩
  let stepFn : Bool → Word → Word → Word := fun _ st _ =>
    let rem := fstWord st
    let acc := sndWord st
    if rem.isEmpty then st else pairWord rem.tail (false :: acc)
  have hst : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hacc := core_snd_of hst
  have hnil : CorePolyTimeFn (fun p : Word => [(fstWord (fstWord (sndWord p))).isEmpty]) :=
    core_comp core_isNil hrem
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hnil hst
      (core_pair (core_tailW_of hrem) (core_consBit_of hacc false))).of_eq fun p => by
      rfl
  let Inv : Word → Word → Prop := fun u st =>
    ∃ rem acc, st = pairWord rem acc ∧ rem.length + acc.length ≤ (f u).length
  have hloop := core_loopBits_bounded ⟨wf⟩ (core_pair ⟨wf⟩ (core_const [])) hstep Inv
    (3 * wf.coeff + 1) wf.deg
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ st ⟨rem, acc, hst_eq, hsum⟩ => by
      subst hst_eq
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.pow_pos (Nat.succ_pos _)
      have hbd := wf.toPolyWitness.len_le u
      have hlen : (pairWord rem acc).length ≤ (3 * wf.coeff + 1) * (u.length + 1) ^ wf.deg := by
        rw [pairWord_length, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      refine ⟨hlen, ?_⟩
      cases rem with
      | nil => exact ⟨[], acc, by simp [stepFn], hsum⟩
      | cons b bs =>
          exact ⟨bs, false :: acc, by simp [stepFn], by simp at hsum ⊢; omega⟩)
  have hfold : ∀ (ks rem acc u : Word), rem.length ≤ ks.length →
      ks.foldl (fun st b => stepFn b st u) (pairWord rem acc) =
        pairWord [] (List.replicate rem.length false ++ acc) := by
    intro ks
    induction ks with
    | nil =>
        intro rem acc u hle
        cases rem with
        | nil => simp
        | cons _ _ => simp at hle
    | cons k ks ih =>
        intro rem acc u hle
        cases rem with
        | nil =>
            have hs : stepFn k (pairWord [] acc) u = pairWord [] acc := by
              simp [stepFn]
            rw [List.foldl_cons, hs]
            exact ih [] acc u (Nat.zero_le _)
        | cons b bs =>
            have hs : stepFn k (pairWord (b :: bs) acc) u = pairWord bs (false :: acc) := by
              simp [stepFn]
            rw [List.foldl_cons, hs, ih bs (false :: acc) u (by simp at hle; omega)]
            simp only [List.length_cons, List.replicate_succ]
            have hrep : ∀ n : Nat, List.replicate n false ++ (false :: acc) =
                false :: (List.replicate n false ++ acc) := by
              intro n; induction n with
              | zero => rfl
              | succ n ihn => simp [List.replicate_succ, ihn]
            rw [hrep]
            rfl
  exact (core_snd_of hloop).of_eq fun x => by
    have hf' := hfold (f x) (f x) [] x (Nat.le_refl _)
    simp [hf']

/-- Direct `≤_m^p` reduction from `satLang` to `leftSatLang` sending `x` to `(x, 0^m)` where
`m = (leadingTrues x).length`. -/
theorem satLang_manyOneRed_leftSatLang : PolyManyOneRed satLang leftSatLang := by
  have hzeroCore : CorePolyTimeFn (fun x => List.replicate (leadingTrues x).length false) :=
    core_zeroOutBits (core_leadingTrues core_id)
  have hfPoly : PolyWordFn (fun x => pairWord x (List.replicate (leadingTrues x).length false)) :=
    (polyWordFn_iff_corePolyTimeFn _).mpr (core_pair core_id hzeroCore)
  refine ⟨⟨fun x => pairWord x (List.replicate (leadingTrues x).length false), hfPoly, fun x => ?_⟩⟩
  cases hdec : decodeFormula x with
  | none =>
      show satWord x = leftSatWord (pairWord x (List.replicate (leadingTrues x).length false))
      rw [leftSatWord_malformed_formula hdec]
      simp [satWord, hdec]
  | some nf =>
      rcases nf with ⟨m, f⟩
      have hx : x = encodeFormula f := decodeFormula_sound hdec
      subst hx
      have hlt_len : (leadingTrues (encodeFormula f)).length = m := by
        simp [OgiwaraWatanabeLeftSetCore.leadingTrues_encodeFormula]
      show satWord (encodeFormula f) =
        leftSatWord (pairWord (encodeFormula f) (List.replicate (leadingTrues (encodeFormula f)).length false))
      rw [hlt_len, leftSatWord_zero_iff_satWord f]

/-- **Completeness of `Left(SAT)` (`leftSatLang_np_complete`):** `leftSatLang` is `≤_m^p`-complete
for `InNP` (every `L ∈ InNP` reduces to `leftSatLang` via `PolyManyOneRed`). -/
theorem leftSatLang_np_complete {L : Lang} (hL : InNP L) : PolyManyOneRed L leftSatLang :=
  polyManyOneRed_trans (satLang_np_complete hL) satLang_manyOneRed_leftSatLang

/-- If any set `S` is `≤_{1-tt}^p`-hard for `InNP`, then `leftSatLang ≤_{1-tt}^p S`. -/
theorem leftSatLang_poly1TTRed_of_np_hard {S : Lang}
    (hhard : ∀ L : Lang, InNP L → Poly1TTRed L S) : Poly1TTRed leftSatLang S :=
  hhard leftSatLang leftSatLang_inNP

/-- If `satLang ≤_{1-tt}^p S`, then `leftSatLang ≤_{1-tt}^p S`. -/
theorem leftSatLang_poly1TTRed_of_satLang {S : Lang} (h : Poly1TTRed satLang S) :
    Poly1TTRed leftSatLang S :=
  polyManyOne_comp_poly1TT leftSatLang_manyOneRed_satLang h

/-- Existence of a maximum witness `kMax < 2 ^ m` whenever some witness `< 2 ^ m` satisfies `p`. -/
theorem exists_max_witness : ∀ (N : Nat) (p : Nat → Bool),
    (∃ k, k < N ∧ p k = true) →
    ∃ kMax, kMax < N ∧ p kMax = true ∧ ∀ k, kMax < k → k < N → p k = false
  | 0, _, ⟨_, hk, _⟩ => False.elim (Nat.not_lt_zero _ hk)
  | N + 1, p, ⟨k, hk, hpk⟩ => by
      by_cases htop : p N = true
      · exact ⟨N, Nat.lt_succ_self N, htop, fun j hj1 hj2 => False.elim (by omega)⟩
      · have htopF : p N = false := Bool.eq_false_iff.mpr htop
        have hlt : k < N := by
          by_contra hge
          have heq : k = N := by omega
          subst heq; exact htop hpk
        obtain ⟨kMax, hkMax, hpkMax, hall⟩ := exists_max_witness N p ⟨k, hlt, hpk⟩
        refine ⟨kMax, Nat.lt_succ_of_lt hkMax, hpkMax, fun j hj1 hj2 => ?_⟩
        by_cases hjN : j = N
        · subst hjN; exact htopF
        · exact hall j hj1 (by omega)

/-- **Exact Linear-Order & Initial-Segment Monotonicity Law (`wat92_leftSet_monotone_interval`):**
For every propositional formula `φ : Formula m`:
1. `(φ, w) ∈ Left(SAT)` is downward-closed along the linear order `wordToNat` on `m`-bit words:
   `wordToNat w₁ ≤ wordToNat w₂ ∧ leftSatLang (pairWord (encodeFormula φ) w₂) = true →
    leftSatLang (pairWord (encodeFormula φ) w₁) = true`;
2. If `φ` is satisfiable (`satLang (encodeFormula φ) = true`), there exists a unique maximum
   satisfying assignment `kMax < 2 ^ m` such that for EVERY `m`-bit word `w`:
   `leftSatLang (pairWord (encodeFormula φ) w) = true ↔ wordToNat w ≤ kMax`, and
   `evalFormulaWord (encodeFormula φ) (natToWordLsb m kMax) = [true]`;
3. If `φ` is unsatisfiable (`satLang (encodeFormula φ) = false`), then
   `leftSatLang (pairWord (encodeFormula φ) w) = false` for EVERY word `w`. -/
theorem wat92_leftSet_monotone_interval {m : Nat} (φ : Formula m) :
    (∀ u v : Word, u.length = m → v.length = m → wordToNat u ≤ wordToNat v →
      leftSatLang (pairWord (encodeFormula φ) v) = true →
      leftSatLang (pairWord (encodeFormula φ) u) = true) ∧
    (satLang (encodeFormula φ) = true →
      ∃ kMax : Nat, kMax < 2 ^ m ∧
        evalFormulaWord (encodeFormula φ) (natToWordLsb m kMax) = [true] ∧
        ∀ w : Word, w.length = m →
          (leftSatLang (pairWord (encodeFormula φ) w) = true ↔ wordToNat w ≤ kMax)) ∧
    (satLang (encodeFormula φ) = false →
      ∀ w : Word, leftSatLang (pairWord (encodeFormula φ) w) = false) := by
  refine ⟨fun u v hu hv hle hsat => leftSatWord_antitone (encodeFormula φ) (by omega) hle hsat,
    fun hsat => ?_, fun hunsat w => ?_⟩
  · have hsat' : Satisfiable φ := (SATCertificate.satWord_encodeFormula_iff φ).mp hsat
    obtain ⟨α, hα⟩ := hsat'
    let w₀ : Word := (List.range m).map fun j => if hj : j < m then α ⟨j, hj⟩ else false
    have hw₀_len : w₀.length = m := by simp [w₀]
    have hα_eq : (fun i : Fin m => (wordToNat w₀).testBit i.val) = α := by
      funext ⟨i, hi⟩
      rw [wordToNat_testBit]
      simp [w₀, List.getD_eq_getElem?_getD, hi]
    let pred : Nat → Bool := fun k => φ.eval (fun i => k.testBit i.val)
    have hex : ∃ k, k < 2 ^ m ∧ pred k = true :=
      ⟨wordToNat w₀, hw₀_len ▸ wordToNat_lt_two_pow w₀, by simpa [pred, hα_eq] using hα⟩
    obtain ⟨kMax, hkMax_lt, hkMax_sat, hkMax_max⟩ := exists_max_witness (2 ^ m) pred hex
    refine ⟨kMax, hkMax_lt, ?_, fun w hwlen => ?_⟩
    · have hw_nat : wordToNat (natToWordLsb m kMax) = kMax := wordToNat_natToWordLsb m kMax hkMax_lt
      have hbit : ∀ i : Fin m, (natToWordLsb m kMax).getD i.val false = kMax.testBit i.val := by
        intro i
        have h1 := (wordToNat_testBit (natToWordLsb m kMax) i.val).symm
        rw [hw_nat] at h1
        exact h1
      rw [PNP.YapThirdLevelCollapseCore.evalFormulaWord_encodeFormula φ (natToWordLsb m kMax)
        (fun i => kMax.testBit i.val) hbit]
      simp [pred] at hkMax_sat
      simp [hkMax_sat]
    · rw [leftSatWord_encodeFormula_iff]
      simp only [hwlen, true_and]
      constructor
      · rintro ⟨w', hw'len, hle, hev'⟩
        by_contra hgt
        have hlt_k : kMax < wordToNat w' := by omega
        have hw'_lt : wordToNat w' < 2 ^ m := hw'len ▸ wordToNat_lt_two_pow w'
        have hf := hkMax_max (wordToNat w') hlt_k hw'_lt
        simp [pred, hev'] at hf
      · intro hle
        refine ⟨natToWordLsb m kMax, ?_, ?_, ?_⟩
        · exact PNP.OgiwaraWatanabeLeftSetCore.natToWordLsb_length m kMax
        · rw [wordToNat_natToWordLsb m kMax hkMax_lt]; exact hle
        · rw [wordToNat_natToWordLsb m kMax hkMax_lt]; exact hkMax_sat
  · cases hl : leftSatLang (pairWord (encodeFormula φ) w) with
    | false => rfl
    | true =>
        obtain ⟨_, w', _, _, hev'⟩ := (leftSatWord_encodeFormula_iff φ w).mp hl
        have hs : satLang (encodeFormula φ) = true :=
          (SATCertificate.satWord_encodeFormula_iff φ).mpr ⟨_, hev'⟩
        rw [hs] at hunsat
        cases hunsat

end PNP.Wat92OneTTSparseAndLeftSetCore
