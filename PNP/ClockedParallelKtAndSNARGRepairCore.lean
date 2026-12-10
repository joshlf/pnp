/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ParallelKtAndWeakProofBarrier
import PNP.OptimalProofSystems
import PNP.BinaryCrossingLowerBound
import PNP.ClockedAlternationCore
import PNP.HeytingFPBinaryBridge

/-!
# Clocked Repair of Parallel `Kt`, Refutation Verifiers, and SNARG Barriers

Clean-room Type 0 soundness repair of the refutation-verifier, bounded-proof-language, and
generator-coupled succinct non-interactive refutation argument (`SNARG`) interfaces in
`PNP.ParallelKtAndWeakProofBarrier`:

1. **Formal Refutations of Legacy Unclocked Interfaces & Prefix-Length Erratum (`Section 1`):**
   - Refutes `ParallelKtAndWeakProofBarrier.RefutationVerifier` and `BoundedProofLang` via
     `oracleRefutationVerifier`, showing `BoundedProofLang oracleRefutationVerifier (fun _ => 0) x ↔
     unSatWord x = true` without any complexity bound.
   - Refutes unconstrained `SuccinctRefutationArgument.argBound` via `deadArgBoundVerifier`
     (`argBound _ := 0`, accepting length-`25` witnesses) and `emptyZeroBoundVerifier` (vacuously
     `SoundAgainstTProvableAdversaries` for all `(T, S, B)`).
   - Formally clarifies `[P2-P1-ERRATUM-ENC]`: `encodeNatPF` is already prefix-free
     (`parseNatPF_encodeNatPF`), while `generatorSuccinctArg` sets `argBound n := B n + 1` and
     fails to enforce `|π| ≤ argBound |x|`; `encodeNatPF` has exact odd length `2 * bLen + 1`,
     for `B = fun _ => 0` some index `k < 4` has `5 ≤ (encodeNatPF k).length` exceeding
     `argBound (G.inst k).length = 1`, and `encodeNatPF` is unbounded in length (`∀ M, ∃ k,
     M < (encodeNatPF k).length`).
2. **Clocked `CookReckhowSystem` Verifier & Length-Enforced `ClockedSuccinctRefutationArgument`
   (`Section 2`):**
   - `ClockedRefutationVerifier` wraps `OptimalProofSystems.CookReckhowSystem` (`ClockedVerifierFor
     unSatWord`), preserving the Cook–Reckhow equivalence (`1979`,
     `https://doi.org/10.2307/2273702`) with `SATCertificate.InNP unSatWord`.
   - `ClockedSuccinctRefutationArgument` binds verification to a physical total `BinaryMachine.Program`
     running within `ct * |pairProof x π| ^ kt + ct` steps, enforces a polynomial `argBound n ≤
     cArg * (n + 2) ^ kArg` directly inside `verify`, and proves `verify_rejects_overlong`.
3. **Constructive Clocked Generator SNARG, Equivalence, & Two-Layer Anti-Collapse (`Section 3`):**
   - Compiles the generator-coupled SNARG `clockedGeneratorSuccinctArg` on `StackBlock 13 2` using
     universal simulation (`ClockedAlternationCore.sbSimBM`), proving completeness, bounded
     `O(log k)` succinctness, overlong rejection, and exact equivalence with bounded-arithmetic
     unprovability of proof-length lower bounds (`1989`, `https://doi.org/10.2307/2274765`;
     `1991`, `https://doi.org/10.1016/0168-0072(91)90043-L`).
   - Establishes two-layer Type 0 anti-collapse: prefix-blind `k = 0` impossibility
     `not_constant_time_unSatWord` (`BinaryCrossingLowerBound`) and enforced length-bound +
     Cook–Reckhow collapse link (connected to Razborov–Rudich natural proofs, `1997`,
     `https://doi.org/10.1006/jcss.1997.1494`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedParallelKtAndSNARGRepairCore

open PNP.BinaryMachine
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.BinaryCrossingLowerBound
open PNP.ParallelKtAndWeakProofBarrier
open PNP.ClockedAlternationCore

/-- Canonical binary word type (`List Bool`) shared with `ParallelKtAndWeakProofBarrier`. -/
abbrev TTWord : Type := ParallelKtAndWeakProofBarrier.TTWord

/-! ## Section 1: Refutations of Legacy Unclocked Verifiers, Dead `argBound`, and `[P2-P1-ERRATUM-ENC]` -/

section LegacyRefutations

/-- Unclocked oracle refutation verifier directly computing `unSatWord` in `accepts`. -/
def oracleRefutationVerifier : RefutationVerifier where
  accepts x _ := unSatWord x
  sound _ _ h := h

/-- Legacy `RefutationVerifier` permits direct evaluation of `unSatWord` without any machine or
time bound. -/
theorem parallelKt_legacy_refutationVerifier_unclocked_oracle :
    (∀ x pf : TTWord, oracleRefutationVerifier.accepts x pf = unSatWord x) ∧
    (∀ x : TTWord, oracleRefutationVerifier.accepts x [] = true ↔ unSatWord x = true) :=
  ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩

/-- Legacy `BoundedProofLang` collapses all of `unSatWord` to zero-length proofs (`B = fun _ => 0`)
when instantiated with `oracleRefutationVerifier`. -/
theorem parallelKt_legacy_boundedProofLang_zero_collapse :
    ∀ x : TTWord, BoundedProofLang oracleRefutationVerifier (fun _ => 0) x ↔ unSatWord x = true := by
  intro x
  constructor
  · rintro ⟨_, _, hacc⟩; exact hacc
  · intro hx; exact ⟨[], le_rfl, hx⟩

/-- Explicit unsatisfiable closed formula encoding `encodeFormula .falsum`. -/
def unSatFalsumWord : TTWord :=
  encodeFormula (.falsum : Formula 0)

/-- `unSatFalsumWord` satisfies `unSatWord unSatFalsumWord = true`. -/
theorem unSatFalsumWord_unsat : unSatWord unSatFalsumWord = true := by
  simp only [unSatFalsumWord, unSatWord_encodeFormula, FiniteSearch.sat, Formula.eval,
    Bool.false_eq_true, Bool.not_eq_true']

/-- Legacy `SuccinctRefutationArgument` whose `argBound` is identically `0` while `verify` accepts
only length-`25` arguments. -/
def deadArgBoundVerifier : SuccinctRefutationArgument where
  verify x π := unSatWord x && decide (π.length = 25)
  argBound _ := 0
  unSatSound _ _ h := ((Bool.and_eq_true _ _).mp h).1

/-- Legacy `SuccinctRefutationArgument` fails to enforce `|π| ≤ argBound |x|`: `deadArgBoundVerifier`
declares `argBound _ = 0` yet accepts a length-`25` witness on `unSatFalsumWord`. -/
theorem parallelKt_legacy_argBound_dead_overlong :
    ∃ (V : SuccinctRefutationArgument) (x π : TTWord),
      (∀ n : Nat, V.argBound n = 0) ∧ V.argBound x.length < π.length ∧ V.verify x π = true := by
  refine ⟨deadArgBoundVerifier, unSatFalsumWord, List.replicate 25 true,
    fun _ => rfl, by simp [deadArgBoundVerifier], ?_⟩
  simp [deadArgBoundVerifier, unSatFalsumWord_unsat]

/-- Vacuous reject-all `SuccinctRefutationArgument`. -/
def emptyZeroBoundVerifier : SuccinctRefutationArgument where
  verify _ _ := false
  argBound _ := 0
  unSatSound _ _ h := absurd h Bool.false_ne_true

/-- Without completeness or boundedness requirements, `SoundAgainstTProvableAdversaries` holds
vacuously for `emptyZeroBoundVerifier` on every `(T, S, B)`. -/
theorem parallelKt_legacy_trivial_snarg_always_sound
    (T : BoundedArithmeticTheory) (S : RefutationVerifier) (B : Nat → Nat) :
    SoundAgainstTProvableAdversaries T S B emptyZeroBoundVerifier :=
  ⟨fun adv => absurd adv.accepted Bool.false_ne_true⟩

/-- Public prefix-freeness re-export: `encodeNatPF` is already self-delimiting via `parseNatPF`. -/
theorem encodeNatPF_self_delimiting (k : Nat) (rest : TTWord) :
    parseNatPF (encodeNatPF k ++ rest) = some (k, rest) :=
  parseNatPF_encodeNatPF k rest

/-- Injectivity of `encodeNatPF : Nat → TTWord` derived directly from `parseNatPF_encodeNatPF`. -/
theorem encodeNatPF_injective : Function.Injective encodeNatPF := by
  intro a b hab
  have h1 := parseNatPF_encodeNatPF a []
  have h2 := parseNatPF_encodeNatPF b []
  simp only [List.append_nil] at h1 h2
  rw [hab, h2] at h1
  injection h1 with hp
  exact (congrArg Prod.fst hp).symm

/-- Exact odd-length representation of `encodeNatPF k` (`2 * bLen + 1` bits). -/
theorem encodeNatPF_length_odd (k : Nat) :
    ∃ bLen : Nat, (encodeNatPF k).length = 2 * bLen + 1 := by
  simp only [encodeNatPF, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  exact ⟨_, by rw [Nat.add_right_comm, ← Nat.two_mul]⟩

private def wordsLe : Nat → List TTWord
  | 0 => [[]]
  | n + 1 =>
      let prev := wordsLe n
      [] :: (prev.map (false :: ·) ++ prev.map (true :: ·))

private theorem wordsLe_length (n : Nat) : (wordsLe n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
      simp only [wordsLe, List.length_cons, List.length_append, List.length_map, ih]
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
      rw [Nat.pow_succ]
      omega

private theorem mem_wordsLe : ∀ (n : Nat) (xs : TTWord), xs.length ≤ n → xs ∈ wordsLe n
  | 0, [], _ => by simp [wordsLe]
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => by simp [wordsLe]
  | n + 1, false :: xs, h => by
      simp only [wordsLe, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl ⟨xs, mem_wordsLe n xs (by simp at h; omega), rfl⟩)
  | n + 1, true :: xs, h => by
      simp only [wordsLe, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr ⟨xs, mem_wordsLe n xs (by simp at h; omega), rfl⟩)

private theorem no_inj_prefix_into_wordsLe :
    ∀ (N : Nat) (f : Nat → TTWord) (enum : List TTWord),
      Function.Injective f → (∀ k < N, f k ∈ enum) → N ≤ enum.length := by
  intro N
  induction N with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ N ih =>
      intro f enum hinj hmem
      have h0 : f N ∈ enum := hmem N (Nat.lt_succ_self N)
      have hih : N ≤ (enum.erase (f N)).length := by
        apply ih f (enum.erase (f N)) hinj
        intro k hk
        have hkne : f k ≠ f N := fun heq => absurd (hinj heq) (Nat.ne_of_lt hk)
        exact (List.mem_erase_of_ne hkne).mpr (hmem k (Nat.lt_succ_of_lt hk))
      have hpos : 0 < enum.length := List.length_pos_of_mem h0
      have herase := List.length_erase_of_mem h0
      omega

/-- Choice-free length growth of `encodeNatPF`: for every threshold `M`, some index `k < 2 ^ (M + 1)`
satisfies `M < (encodeNatPF k).length` (hence no bounded function `argBound |G.inst k|` can contain
`encodeNatPF k` for all `k` unless `G.inst` grows). -/
theorem encodeNatPF_unbounded_length (M : Nat) :
    ∃ k : Nat, k < 2 ^ (M + 1) ∧ M < (encodeNatPF k).length := by
  by_contra hnone
  have hle : ∀ k < 2 ^ (M + 1), (encodeNatPF k).length ≤ M := fun k hk => by
    by_contra hgt
    exact hnone ⟨k, hk, Nat.lt_of_not_le hgt⟩
  have hmem : ∀ k < 2 ^ (M + 1), encodeNatPF k ∈ wordsLe M :=
    fun k hk => mem_wordsLe M (encodeNatPF k) (hle k hk)
  have hcard := no_inj_prefix_into_wordsLe (2 ^ (M + 1)) encodeNatPF (wordsLe M)
    encodeNatPF_injective hmem
  rw [wordsLe_length] at hcard
  have hpos : 1 ≤ 2 ^ (M + 1) := Nat.one_le_pow (M + 1) 2 (by omega)
  omega

/-- Every `encodeNatPF k` of length `≤ 1` collapses to `[false]`. -/
theorem encodeNatPF_len_le_one_eq_false {k : Nat} (h : (encodeNatPF k).length ≤ 1) :
    encodeNatPF k = [false] := by
  unfold encodeNatPF at h ⊢
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at h
  have hb0 : ∀ b : TTWord, b.length + 1 + b.length ≤ 1 → b = [] := fun b hb =>
    List.eq_nil_of_length_eq_zero (by omega)
  have hnil := hb0 _ h
  simp [hnil]

/-- At most one natural number `k` can satisfy `(encodeNatPF k).length ≤ 1`. -/
theorem encodeNatPF_len_gt_one_pair {a b : Nat} (hne : a ≠ b) :
    1 < (encodeNatPF a).length ∨ 1 < (encodeNatPF b).length := by
  by_contra hboth
  have ha : (encodeNatPF a).length ≤ 1 := Nat.le_of_not_lt fun h => hboth (Or.inl h)
  have hb : (encodeNatPF b).length ≤ 1 := Nat.le_of_not_lt fun h => hboth (Or.inr h)
  exact hne (encodeNatPF_injective
    ((encodeNatPF_len_le_one_eq_false ha).trans (encodeNatPF_len_le_one_eq_false hb).symm))

private theorem encodeNatPF_len_le_three_mem {k : Nat} (h : (encodeNatPF k).length ≤ 3) :
    encodeNatPF k ∈ ([[false], [true, false, false], [true, false, true]] : List TTWord) := by
  unfold encodeNatPF at h ⊢
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at h
  have hlen : ∀ b : TTWord, b.length + 1 + b.length ≤ 3 →
      List.replicate b.length true ++ [false] ++ b ∈
        ([[false], [true, false, false], [true, false, true]] : List TTWord) := by
    intro b hb
    cases b with
    | nil => simp
    | cons x tl =>
        cases tl with
        | nil => cases x <;> simp
        | cons _ _ => simp at hb; omega
  exact hlen _ h

/-- At most three natural numbers have `encodeNatPF k` of length `≤ 3`, so some `k < 4` must satisfy
`5 ≤ (encodeNatPF k).length` (since lengths of `encodeNatPF k` are odd). -/
theorem encodeNatPF_small_exceeds_four :
    ∃ k : Nat, k < 4 ∧ 5 ≤ (encodeNatPF k).length := by
  have hkgt : ∃ k : Nat, k < 4 ∧ 3 < (encodeNatPF k).length := by
    by_contra hnone
    have hle : ∀ k < 4, (encodeNatPF k).length ≤ 3 := fun k hk => by
      by_contra hgt
      exact hnone ⟨k, hk, Nat.lt_of_not_le hgt⟩
    have hmem : ∀ k < 4, encodeNatPF k ∈
        ([[false], [true, false, false], [true, false, true]] : List TTWord) :=
      fun k hk => encodeNatPF_len_le_three_mem (hle k hk)
    have hcard := no_inj_prefix_into_wordsLe 4 encodeNatPF _ encodeNatPF_injective hmem
    simp at hcard
  obtain ⟨k, hk4, hk3⟩ := hkgt
  obtain ⟨bLen, hodd⟩ := encodeNatPF_length_odd k
  exact ⟨k, hk4, by omega⟩

/-- **`[P2-P1-ERRATUM-ENC]` Formal Falsification:**
Even though `encodeNatPF` is cleanly prefix-free (`encodeNatPF_self_delimiting`), legacy
`generatorSuccinctArg S (fun _ => 0) G` claims `argBound n = 1` yet verifies an index `k < 4`
whose prefix-free proof `encodeNatPF k` has length `≥ 5 > 1 = argBound (G.inst k).length`. -/
theorem parallelKt_erratum_generatorSuccinctArg_bound_violated
    (S : RefutationVerifier) (G : TautologyGenerator) :
    ∃ k : Nat, k < 4 ∧
      (generatorSuccinctArg S (fun _ => 0) G).argBound (G.inst k).length = 1 ∧
      1 < (encodeNatPF k).length ∧
      5 ≤ (encodeNatPF k).length ∧
      (generatorSuccinctArg S (fun _ => 0) G).verify (G.inst k) (encodeNatPF k) = true := by
  obtain ⟨k, hk4, hk5⟩ := encodeNatPF_small_exceeds_four
  exact ⟨k, hk4, rfl, by omega, hk5,
    (generatorSuccinctArg_complete_and_succinct S (fun _ => 0) G).2 k⟩

end LegacyRefutations

/-! ## Section 2: Clocked `RefutationVerifier` and Length-Enforced `ClockedSuccinctRefutationArgument` -/

section ClockedDefinitions

/-- Clocked propositional refutation verifier wrapping a physical `OptimalProofSystems.CookReckhowSystem`
(`ClockedVerifierFor unSatWord`). -/
structure ClockedRefutationVerifier where
  sys : CookReckhowSystem

/-- Acceptance predicate of a `ClockedRefutationVerifier` on `(x, pf)`. -/
def ClockedRefutationVerifier.accepts (S : ClockedRefutationVerifier) (x pf : TTWord) : Bool :=
  S.sys.accepts x pf

/-- Soundness of `ClockedRefutationVerifier`: acceptance implies `unSatWord x = true`. -/
theorem ClockedRefutationVerifier.sound (S : ClockedRefutationVerifier) {x pf : TTWord}
    (h : S.accepts x pf = true) : unSatWord x = true :=
  S.sys.accepts_sound h

/-- Completeness of `ClockedRefutationVerifier`: every `unSatWord` formula has an accepted proof. -/
theorem ClockedRefutationVerifier.complete (S : ClockedRefutationVerifier) {x : TTWord}
    (h : unSatWord x = true) : ∃ pf : TTWord, S.accepts x pf = true :=
  S.sys.accepts_complete h

/-- Embeds a `ClockedRefutationVerifier` into the legacy `RefutationVerifier` view. -/
def ClockedRefutationVerifier.toLegacy (S : ClockedRefutationVerifier) : RefutationVerifier :=
  cookReckhowToRefutationVerifier S.sys

/-- Construct a `ClockedRefutationVerifier` from any `CookReckhowSystem`. -/
def ClockedRefutationVerifier.ofCookReckhow (sys : CookReckhowSystem) : ClockedRefutationVerifier :=
  ⟨sys⟩

/-- Language of formulas admitting an `S`-refutation of length at most `B x.length` on a
clocked `CookReckhowSystem`. -/
def BoundedProofLangClocked (S : ClockedRefutationVerifier) (B : Nat → Nat) (x : TTWord) : Prop :=
  ∃ pf : TTWord, pf.length ≤ B x.length ∧ S.accepts x pf = true

/-- Every word in `BoundedProofLangClocked S B` is unsatisfiable (`unSatWord x = true`). -/
theorem BoundedProofLangClocked.sound {S : ClockedRefutationVerifier} {B : Nat → Nat} {x : TTWord}
    (h : BoundedProofLangClocked S B x) : unSatWord x = true := by
  obtain ⟨_, _, hacc⟩ := h
  exact S.sound hacc

/-- **Cook–Reckhow Equivalence for `ClockedRefutationVerifier` (`1979`,
`https://doi.org/10.2307/2273702`):**
A polynomially bounded `ClockedRefutationVerifier` captures `unSatWord` if and only if
`unSatWord ∈ SATCertificate.InNP`. -/
theorem boundedProofLangClocked_polyBounded_iff_inNP_unSatWord :
    (∃ (S : ClockedRefutationVerifier) (cp kp : Nat),
      ∀ x : TTWord, BoundedProofLangClocked S (fun m => cp * (m + 1) ^ kp) x ↔
        unSatWord x = true) ↔
      SATCertificate.InNP unSatWord := by
  constructor
  · rintro ⟨S, cp, kp, hiff⟩
    refine exists_polyBounded_verifier_imp_inNP ⟨S.sys, cp, kp, fun x hx => ?_⟩
    exact (hiff x).mpr hx
  · intro hinp
    obtain ⟨sys, cp, kp, hpoly⟩ := (inNP_unSatWord_iff_polyBounded_proofSystem).mp hinp
    refine ⟨⟨sys⟩, cp, kp, fun x => ⟨fun ⟨_, _, hacc⟩ => sys.accepts_sound hacc, hpoly x⟩⟩

/-- Direct collapse implication: a polynomially bounded `ClockedRefutationVerifier` places
`unSatWord` in `SATCertificate.InNP`. -/
theorem boundedProofLangClocked_polyBounded_imp_inNP
    (S : ClockedRefutationVerifier) (cp kp : Nat)
    (hcomp : ∀ x : TTWord, unSatWord x = true →
      BoundedProofLangClocked S (fun m => cp * (m + 1) ^ kp) x) :
    SATCertificate.InNP unSatWord :=
  exists_polyBounded_verifier_imp_inNP ⟨S.sys, cp, kp, hcomp⟩

/-- **Clocked Succinct Non-Interactive Refutation Argument (`ClockedSuccinctRefutationArgument`):**
A physical total polynomial-time `BinaryMachine.Program` evaluating `pairProof x π` within
`ct * (pairProof x π).length ^ kt + ct` steps, coupled with a polynomial `argBound` enforced
inside `verify`. -/
structure ClockedSuccinctRefutationArgument where
  prog : BinaryMachine.Program
  ct : Nat
  kt : Nat
  cArg : Nat
  kArg : Nat
  argBound : Nat → Nat
  argBound_poly : ∀ n : Nat, argBound n ≤ cArg * (n + 2) ^ kArg
  total : ∀ x π : TTWord, ∃ b : Bool,
    BinaryMachine.evaluate prog (pairProof x π)
      (ct * (pairProof x π).length ^ kt + ct) = some b
  unSatSound : ∀ x π : TTWord,
    (decide (π.length ≤ argBound x.length) &&
      match BinaryMachine.evaluate prog (pairProof x π)
          (ct * (pairProof x π).length ^ kt + ct) with
      | some b => b
      | none => false) = true →
    unSatWord x = true

/-- Verified succinct-argument acceptance predicate, strictly enforcing `|π| ≤ argBound |x|`
before accepting the clocked `BinaryMachine.evaluate` outcome. -/
def ClockedSuccinctRefutationArgument.verify
    (V : ClockedSuccinctRefutationArgument) (x π : TTWord) : Bool :=
  decide (π.length ≤ V.argBound x.length) &&
    match BinaryMachine.evaluate V.prog (pairProof x π)
        (V.ct * (pairProof x π).length ^ V.kt + V.ct) with
    | some b => b
    | none => false

/-- Any argument accepted by `V.verify` satisfies `|π| ≤ V.argBound |x|`. -/
theorem ClockedSuccinctRefutationArgument.verify_len_le
    (V : ClockedSuccinctRefutationArgument) {x π : TTWord}
    (h : V.verify x π = true) : π.length ≤ V.argBound x.length := by
  unfold ClockedSuccinctRefutationArgument.verify at h
  exact decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp h).1

/-- Any argument accepted by `V.verify` witnesses `unSatWord x = true`. -/
theorem ClockedSuccinctRefutationArgument.sound
    (V : ClockedSuccinctRefutationArgument) {x π : TTWord}
    (h : V.verify x π = true) : unSatWord x = true :=
  V.unSatSound x π h

/-- Enforced succinctness rejection: every overlong argument (`V.argBound x.length < π.length`)
is unconditionally rejected by `V.verify`. -/
theorem ClockedSuccinctRefutationArgument.verify_rejects_overlong
    (V : ClockedSuccinctRefutationArgument) {x π : TTWord}
    (hlong : V.argBound x.length < π.length) : V.verify x π = false := by
  have hnot : ¬ π.length ≤ V.argBound x.length := Nat.not_le_of_gt hlong
  simp only [ClockedSuccinctRefutationArgument.verify, decide_eq_false hnot, Bool.false_and]

end ClockedDefinitions

/-! ## Section 3: Constructive `StackBlock` Combiner, Clocked SNARG Equivalence, & Anti-Collapse -/

section StackBlockCompiler

private def r0 : Fin 13 := ⟨0, by decide⟩
private def r1 : Fin 13 := ⟨1, by decide⟩
private def r2 : Fin 13 := ⟨2, by decide⟩
private def r3 : Fin 13 := ⟨3, by decide⟩
private def r4 : Fin 13 := ⟨4, by decide⟩
private def r5 : Fin 13 := ⟨5, by decide⟩
private def r6 : Fin 13 := ⟨6, by decide⟩
private def r7 : Fin 13 := ⟨7, by decide⟩
private def r8 : Fin 13 := ⟨8, by decide⟩
private def r9 : Fin 13 := ⟨9, by decide⟩
private def r10 : Fin 13 := ⟨10, by decide⟩
private def r11 : Fin 13 := ⟨11, by decide⟩
private def r12 : Fin 13 := ⟨12, by decide⟩

private theorem regsTotalLen_append_local (a b : List TTWord) :
    regsTotalLen (a ++ b) = regsTotalLen a + regsTotalLen b := by
  induction a with
  | nil => simp [regsTotalLen]
  | cons x xs ih => simp [regsTotalLen, ih, Nat.add_assoc]

private theorem regsTotalLen_set_cons_local (regs : List TTWord) (i : Nat) (b : Bool) (tl : TTWord)
    (hi : i < regs.length) (hreg : regs[i]'hi = b :: tl) :
    regsTotalLen (regs.set i tl) ≤ regsTotalLen regs := by
  have hsp1 : regs = regs.take i ++ (b :: tl) :: regs.drop (i + 1) := by
    have h1 := List.take_append_drop i regs
    have hd := List.drop_eq_getElem_cons hi
    rw [hreg] at hd
    rw [hd] at h1
    exact h1.symm
  have hsp2 : regs.set i tl = regs.take i ++ tl :: regs.drop (i + 1) := by
    simp only [List.set_eq_take_append_cons_drop, hi, ↓reduceIte]
  rw [hsp2, regsTotalLen_append_local]
  conv_rhs => rw [hsp1, regsTotalLen_append_local]
  simp only [regsTotalLen, List.length_cons]
  omega

private theorem regsTotalLen_set_push_local (regs : List TTWord) (i : Nat) (b : Bool)
    (hi : i < regs.length) :
    regsTotalLen (regs.set i (b :: regs[i]'hi)) ≤ regsTotalLen regs + 1 := by
  have hsp1 : regs = regs.take i ++ (regs[i]'hi) :: regs.drop (i + 1) := by
    have h1 := List.take_append_drop i regs
    rw [List.drop_eq_getElem_cons hi] at h1
    exact h1.symm
  have hsp2 : regs.set i (b :: regs[i]'hi) =
      regs.take i ++ (b :: regs[i]'hi) :: regs.drop (i + 1) := by
    simp only [List.set_eq_take_append_cons_drop, hi, ↓reduceIte]
  rw [hsp2, regsTotalLen_append_local]
  conv_rhs => rw [hsp1, regsTotalLen_append_local]
  simp only [regsTotalLen, List.length_cons]
  omega

private theorem stackExec_total_le {k m : Nat} {B : StackBlock k m}
    {regs : List TTWord} {q : Fin m} {regs' : List TTWord} {s pk : Nat}
    (h : StackExec k B regs q regs' s pk) (hlen : regs.length = k) :
    regs'.length = k ∧ regsTotalLen regs' ≤ regsTotalLen regs + s := by
  induction h with
  | nop regs => exact ⟨hlen, by omega⟩
  | push r b regs hlen' =>
      refine ⟨by simp [hlen'], ?_⟩
      exact regsTotalLen_set_push_local regs r.val b (hlen'.symm ▸ r.isLt)
  | pop_empty r regs hlen' _ => exact ⟨hlen', by omega⟩
  | pop_cons r regs hlen' c tl hcons =>
      refine ⟨by simp [hlen'], ?_⟩
      exact Nat.le_trans
        (regsTotalLen_set_cons_local regs r.val c tl (hlen'.symm ▸ r.isLt) hcons) (by omega)
  | retarget _ _ _ _ _ _ _ _ ih => exact ih hlen
  | seq _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨h1, ht1⟩ := ih₁ hlen
      obtain ⟨h2, ht2⟩ := ih₂ h1
      exact ⟨h2, by omega⟩
  | loop_exit _ _ _ _ _ _ ih => exact ih hlen
  | loop_step _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨h1, ht1⟩ := ih₁ hlen
      obtain ⟨h2, ht2⟩ := ih₂ h1
      exact ⟨h2, by omega⟩

private theorem mem_le_regsTotalLen (w : TTWord) (ws : List TTWord) (hw : w ∈ ws) :
    w.length ≤ regsTotalLen ws := by
  induction ws with
  | nil => simp at hw
  | cons u us ih =>
      simp only [List.mem_cons] at hw
      simp only [regsTotalLen]
      rcases hw with rfl | hw
      · omega
      · exact Nat.le_trans (ih hw) (by omega)

private theorem reg_len_le_regsTotalLen
    (k : Nat) (st : SBState k) (r : Fin k) : (st r).length ≤ regsTotalLen (List.ofFn st) :=
  mem_le_regsTotalLen (st r) (List.ofFn st) (List.mem_ofFn.mpr ⟨r, rfl⟩)

private theorem sb_len_bound {k m : Nat} {B : StackBlock k m} {st st' : SBState k}
    {q : Fin m} {bd : Nat} (h : SB B st q st' bd) (r : Fin k) :
    (st' r).length ≤ regsTotalLen (List.ofFn st) + bd := by
  obtain ⟨s, _, hs, hex⟩ := h
  have htot := (stackExec_total_le hex List.length_ofFn).2
  exact Nat.le_trans (reg_len_le_regsTotalLen k st' r) (Nat.le_trans htot (by omega))

private def sbClear06 : StackBlock 13 1 :=
  sbSeq1 (sbClear 13 r0)
    (sbSeq1 (sbClear 13 r1)
      (sbSeq1 (sbClear 13 r2)
        (sbSeq1 (sbClear 13 r3)
          (sbSeq1 (sbClear 13 r4)
            (sbSeq1 (sbClear 13 r5) (sbClear 13 r6))))))

private theorem sb_clear06 (st : SBState 13) (M : Nat)
    (hm : ∀ i : Fin 13, i.val ≤ 6 → (st i).length ≤ M) :
    ∃ st', SB sbClear06 st 0 st' (14 * M + 14) ∧
      (∀ i : Fin 13, i.val ≤ 6 → st' i = []) ∧
      (∀ i : Fin 13, 7 ≤ i.val → st' i = st i) := by
  have c0 := sb_clear r0 st
  set s1 := sbUpd st r0 []
  have c1 := sb_clear r1 s1
  set s2 := sbUpd s1 r1 []
  have c2 := sb_clear r2 s2
  set s3 := sbUpd s2 r2 []
  have c3 := sb_clear r3 s3
  set s4 := sbUpd s3 r3 []
  have c4 := sb_clear r4 s4
  set s5 := sbUpd s4 r4 []
  have c5 := sb_clear r5 s5
  set s6 := sbUpd s5 r5 []
  have c6 := sb_clear r6 s6
  set s7 := sbUpd s6 r6 []
  have hcomb := sb_seq1 c0 (sb_seq1 c1 (sb_seq1 c2 (sb_seq1 c3 (sb_seq1 c4 (sb_seq1 c5 c6)))))
  have hl0 : (st r0).length ≤ M := hm r0 (by decide)
  have hl1 : (s1 r1).length ≤ M := by simp [s1, r0, r1]; exact hm r1 (by decide)
  have hl2 : (s2 r2).length ≤ M := by simp [s2, s1, r0, r1, r2]; exact hm r2 (by decide)
  have hl3 : (s3 r3).length ≤ M := by simp [s3, s2, s1, r0, r1, r2, r3]; exact hm r3 (by decide)
  have hl4 : (s4 r4).length ≤ M := by simp [s4, s3, s2, s1, r0, r1, r2, r3, r4]; exact hm r4 (by decide)
  have hl5 : (s5 r5).length ≤ M := by
    simp [s5, s4, s3, s2, s1, r0, r1, r2, r3, r4, r5]; exact hm r5 (by decide)
  have hl6 : (s6 r6).length ≤ M := by
    simp [s6, s5, s4, s3, s2, s1, r0, r1, r2, r3, r4, r5, r6]; exact hm r6 (by decide)
  refine ⟨s7, sb_weaken hcomb (by omega), fun i hi => ?_, fun i hi => ?_⟩
  · rcases i with ⟨v, hv⟩
    rcases v with _ | _ | _ | _ | _ | _ | _ | v'
    · simp [s7, s6, s5, s4, s3, s2, s1, sbUpd, r0, r1, r2, r3, r4, r5, r6]
    · simp [s7, s6, s5, s4, s3, s2, sbUpd, r1, r2, r3, r4, r5, r6]
    · simp [s7, s6, s5, s4, s3, sbUpd, r2, r3, r4, r5, r6]
    · simp [s7, s6, s5, s4, sbUpd, r3, r4, r5, r6]
    · simp [s7, s6, s5, sbUpd, r4, r5, r6]
    · simp [s7, s6, sbUpd, r5, r6]
    · simp [s7, sbUpd, r6]
    · exfalso; change v' + 7 ≤ 6 at hi; omega
  · have hne : ∀ j : Fin 13, j.val ≤ 6 → i ≠ j := fun j hj heq => by
      have hv : i.val = j.val := congrArg Fin.val heq
      omega
    simp [s7, s6, s5, s4, s3, s2, s1, sbUpd,
      hne r0 (by decide), hne r1 (by decide), hne r2 (by decide), hne r3 (by decide),
      hne r4 (by decide), hne r5 (by decide), hne r6 (by decide)]

private def sbRunSimClean (p : Program) (c k : Nat) : StackBlock 13 2 :=
  sbSeq1 (sbCopyWord 13 r7 r0 r8)
    (sbSeq1 (sbPushLenOnes 13 r7 r10 r8)
      (sbSeq1 (.push r10 true)
        (sbSeq1 (sbUnaryPowConst 13 k r10 r9 r8 r11)
          (sbSeq1 (sbUnaryScaleConst 13 c r9 r1 r8)
            (sbSeq1 (sbClear 13 r9)
              (sbSeq1 (sbClear 13 r10)
                (sbSeq3 (sbSimBM p 6)
                  (sbSeq1 sbClear06 (sbRet 0))
                  (sbSeq1 sbClear06 (sbRet 1))
                  (sbSeq1 sbClear06 (sbRet 1)))))))))

private theorem regsTotalLen_only_r7 (st : SBState 13) (z : TTWord)
    (hz : st r7 = z) (hother : ∀ i : Fin 13, i ≠ r7 → st i = []) :
    regsTotalLen (List.ofFn st) = z.length := by
  have hof : List.ofFn st =
      [st r0, st r1, st r2, st r3, st r4, st r5, st r6, st r7,
       st r8, st r9, st r10, st r11, st r12] := by
    simp only [List.ofFn_succ, List.ofFn_zero]; rfl
  rw [hof, hother r0 (by decide), hother r1 (by decide), hother r2 (by decide),
    hother r3 (by decide), hother r4 (by decide), hother r5 (by decide), hother r6 (by decide),
    hz, hother r8 (by decide), hother r9 (by decide), hother r10 (by decide),
    hother r11 (by decide), hother r12 (by decide)]
  simp [regsTotalLen]

private theorem sbUpd_of_val_ne {k : Nat} (st : SBState k) {r i : Fin k} (w : TTWord)
    (h : i.val ≠ r.val) : sbUpd st r w i = st i :=
  sbUpd_ne st (fun heq => h (congrArg Fin.val heq)) w

private def runPreCoeff (c k : Nat) : Nat :=
  30 * (k + 1) + 15 * c + 40

private def runSimAllCoeff (p : Program) (c k : Nat) : Nat :=
  runPreCoeff c k + (c + 1) * (2 * p.length + 18) + 35

private def runSimCleanCoeff (p : Program) (c k : Nat) : Nat :=
  15 * runSimAllCoeff p c k + 35

private theorem sb_runSimClean (p : Program) (c k : Nat) (z : TTWord) (st : SBState 13)
    (hz : st r7 = z) (hother : ∀ i : Fin 13, i ≠ r7 → st i = []) :
    ∃ st',
      SB (sbRunSimClean p c k) st
        (if evaluate p z (c * (z.length + 1) ^ k) == some true then 0 else 1)
        st' (runSimCleanCoeff p c k * (z.length + 1) ^ (k + 1)) ∧
      st' r7 = z ∧ ∀ i : Fin 13, i ≠ r7 → st' i = [] := by
  have n70 : r7 ≠ r0 := by decide
  have n78 : r7 ≠ r8 := by decide
  have n08 : r0 ≠ r8 := by decide
  have n710 : r7 ≠ r10 := by decide
  have n108 : r10 ≠ r8 := by decide
  have n109 : r10 ≠ r9 := by decide
  have n1011 : r10 ≠ r11 := by decide
  have n98 : r9 ≠ r8 := by decide
  have n911 : r9 ≠ r11 := by decide
  have n811 : r8 ≠ r11 := by decide
  have n91 : r9 ≠ r1 := by decide
  have n18 : r1 ≠ r8 := by decide
  have e1 := sb_copyWord n70 n78 n08 st (hother r8 (by decide))
  set s1 := sbUpd st r0 (st r7 ++ st r0)
  have hs1r0 : s1 r0 = z := by simp [s1, hz, hother r0 (by decide)]
  have hs1r7 : s1 r7 = z := by simp [s1, n70, hz]
  have hs1oth : ∀ i : Fin 13, i ≠ r7 → i ≠ r0 → s1 i = [] := fun i h7 h0 => by
    simp [s1, h0, hother i h7]
  have e2 := sb_pushLenOnes n710 n78 n108 s1 (hs1oth r8 (by decide) (by decide))
  set s2 := sbUpd s1 r10 (List.replicate (s1 r7).length true ++ s1 r10)
  have hs2r10 : s2 r10 = List.replicate z.length true := by
    simp [s2, hs1r7, hs1oth r10 (by decide) (by decide)]
  have e3 := sb_push r10 true s2
  set s3 := sbUpd s2 r10 (true :: s2 r10)
  have hs3r10 : s3 r10 = List.replicate (z.length + 1) true := by
    simp [s3, hs2r10, List.replicate_succ]
  have hs3len : 1 ≤ (s3 r10).length := by simp [hs3r10]
  have hs3r9 : s3 r9 = [] := by
    dsimp only [s3, s2]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide)]
    exact hs1oth r9 (by decide) (by decide)
  have hs3r8 : s3 r8 = [] := by
    dsimp only [s3, s2]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide)]
    exact hs1oth r8 (by decide) (by decide)
  have hs3r11 : s3 r11 = [] := by
    dsimp only [s3, s2]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide)]
    exact hs1oth r11 (by decide) (by decide)
  have e4 := sb_unaryPowConst k n109 n108 n1011 n98 n911 n811 s3 hs3r9 hs3r8 hs3r11 hs3len
  set s4 := sbUpd s3 r9 (List.replicate ((s3 r10).length ^ k) true)
  have hs4r9 : s4 r9 = List.replicate ((z.length + 1) ^ k) true := by simp [s4, hs3r10]
  have hs4r8 : s4 r8 = [] := by
    dsimp only [s4]
    rw [sbUpd_of_val_ne _ _ (by decide)]
    exact hs3r8
  have e5 := sb_unaryScaleConst c n91 n98 n18 s4 hs4r8
  set s5 := sbUpd s4 r1 (List.replicate (c * (s4 r9).length) true ++ s4 r1)
  have hs5r1 : s5 r1 = List.replicate (c * (z.length + 1) ^ k) true := by
    have hs4r1 : s4 r1 = [] := by
      dsimp only [s4, s3, s2]
      rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
        sbUpd_of_val_ne _ _ (by decide)]
      exact hs1oth r1 (by decide) (by decide)
    simp [s5, hs4r9, hs4r1]
  have e6 := sb_clear r9 s5
  set s6 := sbUpd s5 r9 []
  have e7 := sb_clear r10 s6
  set s7 := sbUpd s6 r10 []
  have hs7r0 : s7 r0 = z := by
    dsimp only [s7, s6, s5, s4, s3, s2]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide)]
    exact hs1r0
  have hs7r1 : s7 r1 = List.replicate (c * (z.length + 1) ^ k) true := by
    dsimp only [s7, s6]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide)]
    exact hs5r1
  have hs7r7 : s7 r7 = z := by
    dsimp only [s7, s6, s5, s4, s3, s2]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide)]
    exact hs1r7
  have hs7oth : ∀ i : Fin 13, i ≠ r0 → i ≠ r1 → i ≠ r7 → s7 i = [] := fun i h0 h1 h7 => by
    by_cases hi10 : i = r10
    · subst hi10; simp [s7]
    · by_cases hi9 : i = r9
      · subst hi9
        dsimp only [s7]
        rw [sbUpd_of_val_ne _ _ (by decide)]
        simp [s6]
      · simp [s7, s6, s5, s4, s3, s2, s1, hi10, hi9, h0, h1, hother i h7]
  have hpre := sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 e7)))))
  set Tsim := c * (z.length + 1) ^ k
  have ⟨s8, e8, hpres8⟩ := sb_simBM p 6 Tsim z s7 hs7r0 hs7r1
    (hs7oth r2 (by decide) (by decide) (by decide))
    (hs7oth r3 (by decide) (by decide) (by decide))
    (hs7oth r4 (by decide) (by decide) (by decide))
    (hs7oth r5 (by decide) (by decide) (by decide))
    (hs7oth r6 (by decide) (by decide) (by decide))
  set S := z.length + 1
  set P := S ^ (k + 1)
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hP1 : 1 ≤ P := Nat.one_le_pow (k + 1) S hS1
  have hS_le_P : S ≤ P := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ (k + 1) := Nat.pow_le_pow_right hS1 (by omega)
  have hSk_le_P : S ^ k ≤ P := Nat.pow_le_pow_right hS1 (by omega)
  have hpre_bd :
      (7 * (st r7).length + 5) +
      ((7 * (s1 r7).length + 7) +
      (1 +
      ((k + 1) * ((s3 r10).length ^ k * (7 * (s3 r10).length + 14) + 5) +
      (c * (7 * (s4 r9).length + 7) + 1 +
      ((2 * (s5 r9).length + 2) + (2 * (s6 r10).length + 2)))))) ≤
      runPreCoeff c k * P := by
    have hzlen : (st r7).length ≤ P := by rw [hz]; omega
    have hs1len : (s1 r7).length ≤ P := by rw [hs1r7]; omega
    have hs3len' : (s3 r10).length = S := by simp [hs3r10, S]
    have hs4len : (s4 r9).length = S ^ k := by simp [hs4r9, S]
    have hs5len : (s5 r9).length = S ^ k := by
      have h59 : s5 r9 = s4 r9 := by dsimp only [s5]; rw [sbUpd_of_val_ne _ _ (by decide)]
      rw [h59, hs4r9]; simp [S]
    have hs6len : (s6 r10).length = S := by
      have h610 : s6 r10 = s3 r10 := by
        dsimp only [s6, s5, s4]
        rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
          sbUpd_of_val_ne _ _ (by decide)]
      rw [h610, hs3r10]; simp [S]
    have hmul_pow : (s3 r10).length ^ k * (7 * (s3 r10).length + 14) ≤ 21 * P := by
      rw [hs3len']
      have h14 : 7 * S + 14 ≤ 21 * S := by omega
      calc S ^ k * (7 * S + 14) ≤ S ^ k * (21 * S) := Nat.mul_le_mul_left _ h14
        _ = 21 * (S ^ k * S) := by rw [Nat.mul_left_comm]
        _ = 21 * P := by rw [← Nat.pow_succ]
    have hpow_term : (k + 1) * ((s3 r10).length ^ k * (7 * (s3 r10).length + 14) + 5) ≤
        26 * ((k + 1) * P) := by
      have h5 : (s3 r10).length ^ k * (7 * (s3 r10).length + 14) + 5 ≤ 26 * P := by omega
      calc (k + 1) * ((s3 r10).length ^ k * (7 * (s3 r10).length + 14) + 5)
        _ ≤ (k + 1) * (26 * P) := Nat.mul_le_mul_left _ h5
        _ = 26 * ((k + 1) * P) := Nat.mul_left_comm (k + 1) 26 P
    have hc_term : c * (7 * (s4 r9).length + 7) ≤ 14 * (c * P) := by
      rw [hs4len]
      have h7 : 7 * S ^ k + 7 ≤ 14 * P := by omega
      calc c * (7 * S ^ k + 7) ≤ c * (14 * P) := Nat.mul_le_mul_left _ h7
        _ = 14 * (c * P) := Nat.mul_left_comm c 14 P
    rw [hs5len, hs6len]
    have hsplit : runPreCoeff c k * P =
        30 * ((k + 1) * P) + 15 * (c * P) + 40 * P := by
      unfold runPreCoeff
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 30, Nat.mul_assoc 15]
    rw [hsplit]
    omega
  have wrapPre : ∀ {m : Nat} {B8 : StackBlock 13 m} {sFinal : SBState 13} {q : Fin m} {bd : Nat},
      SB B8 s7 q sFinal bd →
      SB (sbSeq1 (sbCopyWord 13 r7 r0 r8)
          (sbSeq1 (sbPushLenOnes 13 r7 r10 r8)
            (sbSeq1 (.push r10 true)
              (sbSeq1 (sbUnaryPowConst 13 k r10 r9 r8 r11)
                (sbSeq1 (sbUnaryScaleConst 13 c r9 r1 r8)
                  (sbSeq1 (sbClear 13 r9)
                    (sbSeq1 (sbClear 13 r10) B8))))))) st q sFinal
        (runPreCoeff c k * P + bd) := fun {m B8 sFinal q bd} h8 =>
    sb_weaken
      (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 (sb_seq1 e7 h8)))))))
      (by have _ := hpre_bd; omega)
  have hsim_bd :
      8 * z.length + (Tsim + 1) * (2 * p.length + 18) + 20 ≤
        ((c + 1) * (2 * p.length + 18) + 35) * P := by
    have hz_P : z.length ≤ P := by dsimp only [S] at hS_le_P; omega
    have hT : Tsim + 1 ≤ (c + 1) * P := by
      dsimp only [Tsim]
      change c * S ^ k + 1 ≤ (c + 1) * P
      have h1 := Nat.mul_le_mul_left c hSk_le_P
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hm := Nat.mul_le_mul_right (2 * p.length + 18) hT
    rw [Nat.mul_right_comm] at hm
    conv_rhs => rw [Nat.add_mul]
    omega
  have htot_s8 :
      runPreCoeff c k * P + (8 * z.length + (Tsim + 1) * (2 * p.length + 18) + 20) ≤
        runSimAllCoeff p c k * P := by
    have htot1 := Nat.add_le_add_left hsim_bd (runPreCoeff c k * P)
    have hcoeff : runPreCoeff c k * P + ((c + 1) * (2 * p.length + 18) + 35) * P =
        runSimAllCoeff p c k * P := by
      conv_rhs => unfold runSimAllCoeff; rw [Nat.add_assoc (runPreCoeff c k), Nat.add_mul]
    omega
  have hs8_comb := sb_weaken (wrapPre e8) htot_s8
  have hm_s8 : ∀ i : Fin 13, i.val ≤ 6 → (s8 i).length ≤ (runSimAllCoeff p c k + 1) * P := by
    intro i _
    have hb := sb_len_bound hs8_comb i
    rw [regsTotalLen_only_r7 st z hz hother] at hb
    rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨st', hc06, h06, h712⟩ := sb_clear06 s8 ((runSimAllCoeff p c k + 1) * P) hm_s8
  have hst'_r7 : st' r7 = z := by
    rw [h712 r7 (by decide), hpres8 r7 (by decide), hs7r7]
  have hst'_oth : ∀ i : Fin 13, i ≠ r7 → st' i = [] := by
    intro i hi
    rcases Nat.lt_or_ge i.val 7 with hlt | hge
    · exact h06 i (by omega)
    · have hi8 : 8 ≤ i.val := by
        have hne7 : i.val ≠ 7 := fun hv => hi (Fin.ext hv)
        omega
      rw [h712 i hge, hpres8 i hge]
      exact hs7oth i (by intro h; subst h; simp [r0] at hi8)
        (by intro h; subst h; simp [r1] at hi8) hi
  have htot_final :
      runPreCoeff c k * P +
        ((8 * z.length + (Tsim + 1) * (2 * p.length + 18) + 20) +
          (14 * ((runSimAllCoeff p c k + 1) * P) + 14 + 1)) ≤
        runSimCleanCoeff p c k * P := by
    have hA :
        runSimAllCoeff p c k * P + (14 * ((runSimAllCoeff p c k + 1) * P) + 14 + 1) ≤
          runSimCleanCoeff p c k * P := by
      have h1 : (runSimAllCoeff p c k + 1) * P = runSimAllCoeff p c k * P + P := by
        rw [Nat.add_mul, Nat.one_mul]
      have h2 : runSimCleanCoeff p c k * P = 15 * (runSimAllCoeff p c k * P) + 35 * P := by
        unfold runSimCleanCoeff
        rw [Nat.add_mul, Nat.mul_assoc]
      rw [h1, h2]
      omega
    omega
  have hfin_seq :
      SB (sbSeq1 sbClear06 (sbRet 0)) s8 0 st'
        (14 * ((runSimAllCoeff p c k + 1) * P) + 14 + 1) :=
    sb_seq1 hc06 (sb_ret (0 : Fin 2) st')
  have hfin_seq1 :
      SB (sbSeq1 sbClear06 (sbRet 1)) s8 1 st'
        (14 * ((runSimAllCoeff p c k + 1) * P) + 14 + 1) :=
    sb_seq1 hc06 (sb_ret (1 : Fin 2) st')
  refine ⟨st', ?_, hst'_r7, hst'_oth⟩
  have hbe : bmEvaluate p z Tsim = evaluate p z Tsim := bmEvaluate_eq_evaluate p z Tsim
  cases hev : evaluate p z Tsim with
  | none =>
      have hbm : bmEvaluate p z Tsim = none := hbe.trans hev
      have hbeq : ((none : Option Bool) == some true) = false := rfl
      rw [hbm] at e8
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact sb_weaken (wrapPre (sb_seq3_2 e8 hfin_seq1)) htot_final
  | some b =>
      have hbm : bmEvaluate p z Tsim = some b := hbe.trans hev
      rw [hbm] at e8
      cases b
      · have hbeq : ((some false : Option Bool) == some true) = false := rfl
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact sb_weaken (wrapPre (sb_seq3_1 e8 hfin_seq1)) htot_final
      · have hbeq : ((some true : Option Bool) == some true) = true := rfl
        rw [hbeq]
        simp only [↓reduceIte]
        exact sb_weaken (wrapPre (sb_seq3_0 e8 hfin_seq)) htot_final

private def sbUnaryLe (k : Nat) (a b scr : Fin k) : StackBlock k 2 :=
  let loopBody : StackBlock k 2 :=
    sbIfPop a (sbRet 0)
      (sbIfPop b (sbSeq1 (.push scr true) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop b (sbSeq1 (.push scr true) (sbRet 0)) (sbRet 1) (sbRet 1))
  sbSeq1 (.loop loopBody) (sbIfPop scr (sbRet 0) (sbRet 1) (sbRet 1))

private theorem sb_unaryLe {k : Nat} {a b scr : Fin k}
    (h12 : a ≠ b) (h13 : a ≠ scr) (h23 : b ≠ scr)
    (st : SBState k) (hscr : st scr = []) :
    ∃ st',
      SB (sbUnaryLe k a b scr) st (if (st a).length ≤ (st b).length then 0 else 1) st'
        (3 * (st a).length + 4) := by
  let loopBody : StackBlock k 2 :=
    sbIfPop a (sbRet 0)
      (sbIfPop b (sbSeq1 (.push scr true) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop b (sbSeq1 (.push scr true) (sbRet 0)) (sbRet 1) (sbRet 1))
  have hloop : ∀ (ua ub : TTWord) (s0 : SBState k),
      s0 a = ua → s0 b = ub → s0 scr = [] →
      ∃ s1, SB (.loop loopBody) s0 0 s1 (3 * ua.length + 2) ∧
        s1 scr = (if ua.length ≤ ub.length then [] else [true]) := by
    intro ua
    induction ua with
    | nil =>
        intro ub s0 ha hb hsc
        refine ⟨s0, sb_weaken (sb_loop_exit (sb_ifPop_empty ha (sb_ret 0 s0))) (by omega), ?_⟩
        simp [hsc]
    | cons ba uas ih =>
        intro ub s0 ha hb hsc
        set s1 := sbUpd s0 a uas
        have hs1b : s1 b = ub := by simp [s1, h12, hb]
        have hs1c : s1 scr = [] := by simp [s1, h13, hsc]
        cases ub with
        | nil =>
            set s2 := sbUpd s1 scr (true :: s1 scr)
            have hstep : SB loopBody s0 0 s2 4 := by
              have hpopb :
                  SB (sbIfPop b (sbSeq1 (.push scr true) (sbRet 0)) (sbRet 1) (sbRet 1))
                    s1 0 s2 3 :=
                sb_ifPop_empty hs1b (sb_seq1 (sb_push scr true s1) (sb_ret (0 : Fin 2) s2))
              cases ba
              · exact sb_ifPop_false ha hpopb
              · exact sb_ifPop_true ha hpopb
            refine ⟨s2, sb_weaken (sb_loop_exit hstep) (by simp; omega), ?_⟩
            simp [s2, hs1c]
        | cons bb ubs =>
            set s2 := sbUpd s1 b ubs
            have hs2a : s2 a = uas := by simp [s2, s1, h12]
            have hs2b : s2 b = ubs := by simp [s2]
            have hs2c : s2 scr = [] := by simp [s2, h23, hs1c]
            obtain ⟨sf, hsf, hsfc⟩ := ih ubs s2 hs2a hs2b hs2c
            have hstep : SB loopBody s0 1 s2 3 := by
              cases ba <;> cases bb
              · exact sb_ifPop_false ha (sb_ifPop_false hs1b (sb_ret 1 s2))
              · exact sb_ifPop_false ha (sb_ifPop_true hs1b (sb_ret 1 s2))
              · exact sb_ifPop_true ha (sb_ifPop_false hs1b (sb_ret 1 s2))
              · exact sb_ifPop_true ha (sb_ifPop_true hs1b (sb_ret 1 s2))
            refine ⟨sf, sb_weaken (sb_loop_step hstep hsf) (by simp; omega), ?_⟩
            rw [hsfc]
            simp
  obtain ⟨s1, hs1, hsc1⟩ := hloop (st a) (st b) st rfl rfl hscr
  by_cases hle : (st a).length ≤ (st b).length
  · simp only [hle, ↓reduceIte] at hsc1 ⊢
    exact ⟨s1, sb_weaken (sb_seq1 hs1 (sb_ifPop_empty hsc1 (sb_ret 0 s1))) (by omega)⟩
  · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hsc1 ⊢
    exact ⟨sbUpd s1 scr [], sb_weaken (sb_seq1 hs1 (sb_ifPop_true hsc1 (sb_ret 1 _))) (by omega)⟩

private def polyLenCheckBlock (cp kp : Nat) : StackBlock 13 2 :=
  sbSeq2 (sbUnpackPair 13 r0 r7 r8 r9)
    (sbSeq1 (sbPushLenOnes 13 r8 r10 r9)
      (sbSeq1 (sbPushLenOnes 13 r7 r11 r9)
        (sbSeq1 (.push r11 true)
          (sbSeq1 (sbUnaryPowConst 13 kp r11 r12 r9 r0)
            (sbSeq1 (sbUnaryScaleConst 13 cp r12 r1 r9)
              (sbSeq2 (sbUnaryLe 13 r10 r1 r9) (sbRet 1) (sbRet 0)))))))
    (sbRet 0)

private def polyLenCheckCoeff (cp kp : Nat) : Nat :=
  30 * (kp + 1) + 15 * cp + 60

private theorem polyLenCheckBlock_exec (cp kp : Nat) (x π : TTWord) :
    ∃ st' s pk,
      s ≤ polyLenCheckCoeff cp kp * ((pairProof x π).length + 1) ^ (kp + 1) ∧
      StackExec 13 (polyLenCheckBlock cp kp)
        (pairProof x π :: List.replicate 12 [])
        (if decide (π.length ≤ cp * (x.length + 1) ^ kp) then 1 else 0) st' s pk := by
  let st0 : SBState 13 := fun i => if i.val = 0 then pairProof x π else []
  have hlen_of : (pairProof x π :: List.replicate 12 []).length = (List.ofFn st0).length := by simp
  have hof : (pairProof x π :: List.replicate 12 []) = List.ofFn st0 := by
    apply List.ext_getElem hlen_of
    intro i hi1 _
    have hi13 : i < 13 := by simp at hi1; exact hi1
    rcases i with _ | i <;> simp [st0, hi13]
  have e0 := sb_unpackPair_some (k := 13) (pkt := r0) (u := r7) (v := r8) (scr := r9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    x π st0 rfl rfl rfl rfl
  set s1 := sbUpd (sbUpd (sbUpd st0 r0 []) r7 x) r8 π
  have hs1_r7 : s1 r7 = x := by
    dsimp only [s1]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_self]
  have hs1_r8 : s1 r8 = π := by simp [s1]
  have hs1_r9 : s1 r9 = [] := by
    dsimp only [s1]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide)]
    rfl
  have hs1_r10 : s1 r10 = [] := by
    dsimp only [s1]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide)]
    rfl
  have hs1_r11 : s1 r11 = [] := by
    dsimp only [s1]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide)]
    rfl
  have hs1_r12 : s1 r12 = [] := by
    dsimp only [s1]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide)]
    rfl
  have hs1_r0 : s1 r0 = [] := by
    dsimp only [s1]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide), sbUpd_self]
  have hs1_r1 : s1 r1 = [] := by
    dsimp only [s1]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide)]
    rfl
  have e1 := sb_pushLenOnes (k := 13) (src := r8) (dst := r10) (scr := r9)
    (by decide) (by decide) (by decide) s1 hs1_r9
  set s2 := sbUpd s1 r10 (List.replicate (s1 r8).length true ++ s1 r10)
  have hs2_r10 : s2 r10 = List.replicate π.length true := by simp [s2, hs1_r8, hs1_r10]
  have hs2_r7 : s2 r7 = x := by
    dsimp only [s2]; rw [sbUpd_of_val_ne _ _ (by decide)]; exact hs1_r7
  have hs2_r9 : s2 r9 = [] := by
    dsimp only [s2]; rw [sbUpd_of_val_ne _ _ (by decide)]; exact hs1_r9
  have hs2_r11 : s2 r11 = [] := by
    dsimp only [s2]; rw [sbUpd_of_val_ne _ _ (by decide)]; exact hs1_r11
  have e2 := sb_pushLenOnes (k := 13) (src := r7) (dst := r11) (scr := r9)
    (by decide) (by decide) (by decide) s2 hs2_r9
  set s3 := sbUpd s2 r11 (List.replicate (s2 r7).length true ++ s2 r11)
  have hs3_r11 : s3 r11 = List.replicate x.length true := by simp [s3, hs2_r7, hs2_r11]
  have e3 := sb_push r11 true s3
  set s4 := sbUpd s3 r11 (true :: s3 r11)
  have hs4_r11 : s4 r11 = List.replicate (x.length + 1) true := by
    simp [s4, hs3_r11, List.replicate_succ]
  have hs4_len : 1 ≤ (s4 r11).length := by simp [hs4_r11]
  have hs4_r12 : s4 r12 = [] := by
    dsimp only [s4, s3, s2]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide)]
    exact hs1_r12
  have hs4_r9 : s4 r9 = [] := by
    dsimp only [s4, s3]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide)]
    exact hs2_r9
  have hs4_r0 : s4 r0 = [] := by
    dsimp only [s4, s3, s2]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide)]
    exact hs1_r0
  have e4 := sb_unaryPowConst (k := 13) kp (rN := r11) (rOut := r12) (scr1 := r9) (scr2 := r0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s4 hs4_r12 hs4_r9 hs4_r0 hs4_len
  set s5 := sbUpd s4 r12 (List.replicate ((s4 r11).length ^ kp) true)
  have hs5_r12 : s5 r12 = List.replicate ((x.length + 1) ^ kp) true := by simp [s5, hs4_r11]
  have hs5_r9 : s5 r9 = [] := by
    dsimp only [s5]; rw [sbUpd_of_val_ne _ _ (by decide)]; exact hs4_r9
  have e5 := sb_unaryScaleConst (k := 13) cp (rN := r12) (rOut := r1) (scr := r9)
    (by decide) (by decide) (by decide) s5 hs5_r9
  set s6 := sbUpd s5 r1 (List.replicate (cp * (s5 r12).length) true ++ s5 r1)
  have hs6_r1 : s6 r1 = List.replicate (cp * (x.length + 1) ^ kp) true := by
    have hs5_r1 : s5 r1 = [] := by
      dsimp only [s5, s4, s3, s2]
      rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
        sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide)]
      exact hs1_r1
    simp [s6, hs5_r12, hs5_r1]
  have hs6_r10 : s6 r10 = List.replicate π.length true := by
    dsimp only [s6, s5, s4, s3]
    rw [sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide),
      sbUpd_of_val_ne _ _ (by decide), sbUpd_of_val_ne _ _ (by decide)]
    exact hs2_r10
  have hs6_r9 : s6 r9 = [] := by
    dsimp only [s6]; rw [sbUpd_of_val_ne _ _ (by decide)]; exact hs5_r9
  obtain ⟨s7, e6⟩ := sb_unaryLe (k := 13) (a := r10) (b := r1) (scr := r9)
    (by decide) (by decide) (by decide) s6 hs6_r9
  have hle_eq : ((s6 r10).length ≤ (s6 r1).length) ↔ π.length ≤ cp * (x.length + 1) ^ kp := by
    simp [hs6_r10, hs6_r1]
  have hcomb : SB (polyLenCheckBlock cp kp) st0
      (if decide (π.length ≤ cp * (x.length + 1) ^ kp) then 1 else 0)
      s7
      ((6 * (pairProof x π).length + 10) +
       ((7 * (s1 r8).length + 7) +
       ((7 * (s2 r7).length + 7) +
       (1 +
       ((kp + 1) * ((s4 r11).length ^ kp * (7 * (s4 r11).length + 14) + 5) +
       (cp * (7 * (s5 r12).length + 7) + 1 +
       (3 * (s6 r10).length + 4 + 1))))))) := by
    have hr1 : SB (sbRet 1 : StackBlock 13 2) s7 1 s7 1 := sb_ret 1 s7
    have hr0 : SB (sbRet 0 : StackBlock 13 2) s7 0 s7 1 := sb_ret 0 s7
    by_cases hdec : π.length ≤ cp * (x.length + 1) ^ kp
    · have hs6le : (s6 r10).length ≤ (s6 r1).length := hle_eq.mpr hdec
      simp only [hdec, decide_true, ↓reduceIte]
      simp only [hs6le, ↓reduceIte] at e6
      exact sb_seq2_0 e0 (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5
        (sb_seq2_0 e6 hr1))))))
    · have hs6not : ¬ (s6 r10).length ≤ (s6 r1).length := fun h => hdec (hle_eq.mp h)
      simp only [hdec, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [hs6not, ↓reduceIte] at e6
      exact sb_seq2_0 e0 (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5
        (sb_seq2_1 e6 hr0))))))
  set Z := (pairProof x π).length + 1
  set Sx := x.length + 1
  set P := Z ^ (kp + 1)
  have hZ1 : 1 ≤ Z := Nat.succ_pos _
  have hP1 : 1 ≤ P := Nat.one_le_pow (kp + 1) Z hZ1
  have hxz : x.length + 1 ≤ Z := by simp [Z, pairProof_length]; omega
  have hpz : π.length + 1 ≤ Z := by simp [Z, pairProof_length]; omega
  have hZ_P : Z ≤ P := by
    calc Z = Z ^ 1 := (Nat.pow_one Z).symm
      _ ≤ Z ^ (kp + 1) := Nat.pow_le_pow_right hZ1 (by omega)
  have hSxk_le : Sx ^ kp ≤ P :=
    Nat.le_trans (Nat.pow_le_pow_left hxz kp) (Nat.pow_le_pow_right hZ1 (by omega))
  have hbd :
      (6 * (pairProof x π).length + 10) +
       ((7 * (s1 r8).length + 7) +
       ((7 * (s2 r7).length + 7) +
       (1 +
       ((kp + 1) * ((s4 r11).length ^ kp * (7 * (s4 r11).length + 14) + 5) +
       (cp * (7 * (s5 r12).length + 7) + 1 +
       (3 * (s6 r10).length + 4 + 1)))))) ≤
      polyLenCheckCoeff cp kp * P := by
    rw [hs1_r8, hs2_r7]
    have hs5len' : (s5 r12).length = Sx ^ kp := by simp [hs5_r12, Sx]
    have hs4len' : (s4 r11).length = Sx := by simp [hs4_r11, Sx]
    have hs6len' : (s6 r10).length = π.length := by simp [hs6_r10]
    rw [hs5len', hs4len', hs6len']
    have hmul_pow : Sx ^ kp * (7 * Sx + 14) ≤ 21 * P := by
      have h14 : 7 * Sx + 14 ≤ 21 * Z := by omega
      have hSxkp : Sx ^ kp ≤ Z ^ kp := Nat.pow_le_pow_left hxz kp
      calc Sx ^ kp * (7 * Sx + 14) ≤ Z ^ kp * (21 * Z) := Nat.mul_le_mul hSxkp h14
        _ = 21 * (Z ^ kp * Z) := by rw [Nat.mul_left_comm]
        _ = 21 * P := by rw [← Nat.pow_succ]
    have hpow_term : (kp + 1) * (Sx ^ kp * (7 * Sx + 14) + 5) ≤ 26 * ((kp + 1) * P) := by
      have h5 : Sx ^ kp * (7 * Sx + 14) + 5 ≤ 26 * P := by omega
      calc (kp + 1) * (Sx ^ kp * (7 * Sx + 14) + 5)
        _ ≤ (kp + 1) * (26 * P) := Nat.mul_le_mul_left _ h5
        _ = 26 * ((kp + 1) * P) := Nat.mul_left_comm (kp + 1) 26 P
    have hc_term : cp * (7 * Sx ^ kp + 7) ≤ 14 * (cp * P) := by
      have h7 : 7 * Sx ^ kp + 7 ≤ 14 * P := by omega
      calc cp * (7 * Sx ^ kp + 7) ≤ cp * (14 * P) := Nat.mul_le_mul_left _ h7
        _ = 14 * (cp * P) := Nat.mul_left_comm cp 14 P
    have hx_le : x.length ≤ P := by omega
    have hpi_le : π.length ≤ P := by omega
    have hz_le : (pairProof x π).length ≤ P := by omega
    have hsplit : polyLenCheckCoeff cp kp * P =
        30 * ((kp + 1) * P) + 15 * (cp * P) + 60 * P := by
      unfold polyLenCheckCoeff
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 30, Nat.mul_assoc 15]
    rw [hsplit]
    omega
  obtain ⟨s, pk, hs, hex⟩ := sb_weaken hcomb hbd
  rw [← hof] at hex
  exact ⟨List.ofFn s7, s, pk, hs, hex⟩

private def polyLenCheckProg (cp kp : Nat) : Program :=
  compileStackProgram 13 (polyLenCheckBlock cp kp)

private def polyLenCheckKt (kp : Nat) : Nat :=
  2 * (kp + 1)

private def polyLenCheckCt (cp kp : Nat) : Nat :=
  let C₁ := max (polyLenCheckCoeff cp kp) 1
  C₁ * (8 * C₁ + 20 * 13 + 23) + 15 * 13 + 34

private theorem polyLenCheckProg_eval (cp kp : Nat) (x π : TTWord) :
    let z := pairProof x π
    BinaryMachine.evaluate (polyLenCheckProg cp kp) z
      (polyLenCheckCt cp kp * (z.length + 1) ^ polyLenCheckKt kp) =
      some (decide (π.length ≤ cp * (x.length + 1) ^ kp)) := by
  dsimp only [polyLenCheckProg, polyLenCheckCt, polyLenCheckKt]
  set C₁ := max (polyLenCheckCoeff cp kp) 1
  set D := kp + 1
  set c := C₁ * (8 * C₁ + 20 * 13 + 23) + 15 * 13 + 34
  set kt := 2 * D
  set z := pairProof x π
  obtain ⟨st', s, pk, hs, hex⟩ := polyLenCheckBlock_exec cp kp x π
  set m := z.length + 1
  have hm1 : 1 ≤ m := Nat.succ_pos _
  have h1D : 1 ≤ D := Nat.succ_pos kp
  have hD_le : D ≤ kt := by dsimp only [kt]; omega
  have hz_D : z.length ≤ m ^ D := by
    calc z.length ≤ m := by omega
      _ = m ^ 1 := (Nat.pow_one m).symm
      _ ≤ m ^ D := Nat.pow_le_pow_right hm1 h1D
  have hC1 : polyLenCheckCoeff cp kp ≤ C₁ := le_max_left _ _
  have hs_D : s ≤ C₁ * m ^ D := Nat.le_trans hs (Nat.mul_le_mul_right _ hC1)
  have h1_D : 1 ≤ m ^ D := Nat.one_le_pow D m hm1
  have h1_kt : 1 ≤ m ^ kt := Nat.one_le_pow kt m hm1
  have hxs : z.length + s ≤ (C₁ + 1) * m ^ D := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hlin : 8 * (z.length + s) + (20 * 13 + 15) ≤ (8 * C₁ + 20 * 13 + 23) * m ^ D := by
    have h8 := Nat.mul_le_mul_left 8 hxs
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add] at h8
    have h20 : (20 * 13 + 15 : Nat) ≤ (20 * 13 + 15) * m ^ D := Nat.le_mul_of_pos_right _ h1_D
    have hR : (8 * C₁ + 20 * 13 + 23) * m ^ D =
        (8 * C₁) * m ^ D + (20 * 13) * m ^ D + 23 * m ^ D := by
      rw [Nat.add_mul, Nat.add_mul]
    have h8m : (8 * C₁) * m ^ D = 8 * (C₁ * m ^ D) := Nat.mul_assoc 8 C₁ (m ^ D)
    have h20m : (20 * 13 + 15) * m ^ D = (20 * 13) * m ^ D + 15 * m ^ D := Nat.add_mul _ _ _
    omega
  have hmul : s * (8 * (z.length + s) + 20 * 13 + 15) ≤
      C₁ * (8 * C₁ + 20 * 13 + 23) * m ^ kt := by
    have hpow_m : m ^ D * m ^ D = m ^ kt := by
      rw [← Nat.pow_add]; dsimp only [kt]; rw [Nat.two_mul]
    calc s * (8 * (z.length + s) + 20 * 13 + 15)
      _ ≤ (C₁ * m ^ D) * ((8 * C₁ + 20 * 13 + 23) * m ^ D) := Nat.mul_le_mul hs_D hlin
      _ = C₁ * (8 * C₁ + 20 * 13 + 23) * (m ^ D * m ^ D) := by
          rw [Nat.mul_assoc C₁, Nat.mul_left_comm (m ^ D), ← Nat.mul_assoc]
      _ = C₁ * (8 * C₁ + 20 * 13 + 23) * m ^ kt := by rw [hpow_m]
  have hz_kt : z.length ≤ m ^ kt := Nat.le_trans hz_D (Nat.pow_le_pow_right hm1 hD_le)
  have hpref : 6 * z.length + 15 * 13 + 26 + 1 ≤ (15 * 13) * m ^ kt + 33 * m ^ kt := by
    have h6 := Nat.mul_le_mul_left 6 hz_kt
    have hconst : (15 * 13 + 27 : Nat) ≤ (15 * 13 + 27) * m ^ kt := Nat.le_mul_of_pos_right _ h1_kt
    rw [Nat.add_mul] at hconst
    omega
  have htot_le : 6 * z.length + 15 * 13 + 26 + s * (8 * (z.length + s) + 20 * 13 + 15) ≤
      c * m ^ kt - 1 := by
    have hc_eq : c * m ^ kt =
        C₁ * (8 * C₁ + 20 * 13 + 23) * m ^ kt + (15 * 13) * m ^ kt + 34 * m ^ kt := by
      dsimp only [c]; rw [Nat.add_mul, Nat.add_mul]
    omega
  have hfuel_pos : 0 < c * m ^ kt := Nat.mul_pos (by dsimp only [c]; omega) h1_kt
  have hev := compileStackProgram_eval (k := 13) (by decide) (polyLenCheckBlock cp kp)
    hex htot_le
  rw [Nat.sub_add_cancel hfuel_pos, bmEvaluate_eq_evaluate] at hev
  exact hev

attribute [irreducible] polyLenCheckProg polyLenCheckCt polyLenCheckKt

/-- Clocked polynomial-time length-bound checker interface for `B : Nat → Nat` on
`pairProof x π` inputs. -/
structure ClockedLenBoundChecker (B : Nat → Nat) where
  cBound : Nat
  kBound : Nat
  bound_poly : ∀ n : Nat, B n ≤ cBound * (n + 2) ^ kBound
  prog : BinaryMachine.Program
  c : Nat
  k : Nat
  spec : ∀ x π : TTWord,
    BinaryMachine.evaluate prog (pairProof x π)
      (c * ((pairProof x π).length + 1) ^ k) =
    some (decide (π.length ≤ B x.length))

/-- Constructive `ClockedLenBoundChecker` for every concrete polynomial length bound
`fun n => cp * (n + 1) ^ kp`. -/
def polyClockedLenBoundChecker (cp kp : Nat) :
    ClockedLenBoundChecker (fun n => cp * (n + 1) ^ kp) where
  cBound := cp
  kBound := kp
  bound_poly := fun n => Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) kp)
  prog := polyLenCheckProg cp kp
  c := polyLenCheckCt cp kp
  k := polyLenCheckKt kp
  spec := polyLenCheckProg_eval cp kp

private def combineGenSysBlock
    (p₁ : Program) (c₁ k₁ : Nat)
    (p₂ : Program) (c₂ k₂ : Nat)
    (p₃ : Program) (c₃ k₃ : Nat) : StackBlock 13 2 :=
  sbSeq1 (sbCopyWord 13 r0 r7 r8)
    (sbSeq1 (sbClear 13 r0)
      (sbSeq2 (sbRunSimClean p₁ c₁ k₁)
        (sbRet 1)
        (sbSeq2 (sbRunSimClean p₂ c₂ k₂)
          (sbSeq2 (sbRunSimClean p₃ c₃ k₃) (sbRet 1) (sbRet 0))
          (sbRet 0))))

private def combineGenSysCoeff
    (p₁ : Program) (c₁ k₁ : Nat)
    (p₂ : Program) (c₂ k₂ : Nat)
    (p₃ : Program) (c₃ k₃ : Nat) : Nat :=
  runSimCleanCoeff p₁ c₁ k₁ + runSimCleanCoeff p₂ c₂ k₂ + runSimCleanCoeff p₃ c₃ k₃ + 20

private theorem combineGenSysBlock_exec
    (p₁ : Program) (c₁ k₁ : Nat)
    (p₂ : Program) (c₂ k₂ : Nat)
    (p₃ : Program) (c₃ k₃ : Nat)
    (z : TTWord) :
    let b₁ := evaluate p₁ z (c₁ * (z.length + 1) ^ k₁) == some true
    let b₂ := evaluate p₂ z (c₂ * (z.length + 1) ^ k₂) == some true
    let b₃ := evaluate p₃ z (c₃ * (z.length + 1) ^ k₃) == some true
    let ans := b₁ || (b₂ && b₃)
    let D := max (k₁ + 1) (max (k₂ + 1) (k₃ + 1))
    ∃ st' s pk,
      s ≤ combineGenSysCoeff p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃ * (z.length + 1) ^ D ∧
      StackExec 13 (combineGenSysBlock p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃)
        (z :: List.replicate 12 []) (if ans then 1 else 0) st' s pk := by
  dsimp only
  set D := max (k₁ + 1) (max (k₂ + 1) (k₃ + 1))
  set S := z.length + 1
  set P := S ^ D
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hP1 : 1 ≤ P := Nat.one_le_pow D S hS1
  have hk1_le : S ^ (k₁ + 1) ≤ P := Nat.pow_le_pow_right hS1 (le_max_left _ _)
  have hk2_le : S ^ (k₂ + 1) ≤ P :=
    Nat.pow_le_pow_right hS1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hk3_le : S ^ (k₃ + 1) ≤ P :=
    Nat.pow_le_pow_right hS1 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hS_le_P : S ≤ P := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ D := Nat.pow_le_pow_right hS1 (by omega)
  let st0 : SBState 13 := fun i => if i.val = 0 then z else []
  have hlen_of : (z :: List.replicate 12 []).length = (List.ofFn st0).length := by simp
  have hof : (z :: List.replicate 12 []) = List.ofFn st0 := by
    apply List.ext_getElem hlen_of
    intro i hi1 _
    have hi13 : i < 13 := by simp at hi1; exact hi1
    rcases i with _ | i <;> simp [st0, hi13]
  have eCopy := sb_copyWord (k := 13) (src := r0) (dst := r7) (scr := r8)
    (by decide) (by decide) (by decide) st0 rfl
  set s1 := sbUpd st0 r7 (st0 r0 ++ st0 r7)
  have eClr := sb_clear r0 s1
  set s2 := sbUpd s1 r0 []
  have hs2r7 : s2 r7 = z := by
    dsimp only [s2]
    rw [sbUpd_of_val_ne _ _ (by decide)]
    simp [s1, st0, r0, r7]
  have hs2oth : ∀ i : Fin 13, i ≠ r7 → s2 i = [] := fun i hi => by
    by_cases hi0 : i = r0
    · subst hi0; simp [s2]
    · have hne0 : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
      dsimp only [s2]
      rw [sbUpd_ne _ (fun h => hi0 h) []]
      dsimp only [s1]
      rw [sbUpd_ne _ (fun h => hi h) _]
      dsimp only [st0]
      split_ifs with h0
      · exact absurd h0 hne0
      · rfl
  obtain ⟨s3, e3, hs3r7, hs3oth⟩ := sb_runSimClean p₁ c₁ k₁ z s2 hs2r7 hs2oth
  obtain ⟨s4, e4, hs4r7, hs4oth⟩ := sb_runSimClean p₂ c₂ k₂ z s3 hs3r7 hs3oth
  obtain ⟨s5, e5, _, _⟩ := sb_runSimClean p₃ c₃ k₃ z s4 hs4r7 hs4oth
  have hb0 : (7 * (st0 r0).length + 5) + (2 * (s1 r0).length + 2) ≤ 9 * P + 7 := by
    have h0 : (st0 r0).length = z.length := rfl
    have h1 : (s1 r0).length = z.length := by
      dsimp only [s1]
      rw [sbUpd_of_val_ne _ _ (by decide)]
      rfl
    omega
  have hb1 : runSimCleanCoeff p₁ c₁ k₁ * S ^ (k₁ + 1) ≤ runSimCleanCoeff p₁ c₁ k₁ * P :=
    Nat.mul_le_mul_left _ hk1_le
  have hb2 : runSimCleanCoeff p₂ c₂ k₂ * S ^ (k₂ + 1) ≤ runSimCleanCoeff p₂ c₂ k₂ * P :=
    Nat.mul_le_mul_left _ hk2_le
  have hb3 : runSimCleanCoeff p₃ c₃ k₃ * S ^ (k₃ + 1) ≤ runSimCleanCoeff p₃ c₃ k₃ * P :=
    Nat.mul_le_mul_left _ hk3_le
  have hsum_all :
      (9 * P + 7) +
      (runSimCleanCoeff p₁ c₁ k₁ * P +
       (runSimCleanCoeff p₂ c₂ k₂ * P +
        (runSimCleanCoeff p₃ c₃ k₃ * P + 1))) ≤
      combineGenSysCoeff p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃ * P := by
    unfold combineGenSysCoeff
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  set b₁ := evaluate p₁ z (c₁ * (z.length + 1) ^ k₁) == some true
  set b₂ := evaluate p₂ z (c₂ * (z.length + 1) ^ k₂) == some true
  set b₃ := evaluate p₃ z (c₃ * (z.length + 1) ^ k₃) == some true
  have hfin : ∃ stf : SBState 13,
      SB (combineGenSysBlock p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃) st0
        (if b₁ || (b₂ && b₃) then 1 else 0) stf
        (combineGenSysCoeff p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃ * P) := by
    have wrapGen : ∀ {B2 : StackBlock 13 2} {stf : SBState 13} {q : Fin 2} {bd : Nat},
        SB B2 s2 q stf bd →
        (9 * P + 7) + bd ≤ combineGenSysCoeff p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃ * P →
        SB (sbSeq1 (sbCopyWord 13 r0 r7 r8) (sbSeq1 (sbClear 13 r0) B2)) st0 q stf
          (combineGenSysCoeff p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃ * P) := fun h2 hbd =>
      sb_weaken (sb_seq1 eCopy (sb_seq1 eClr h2)) (by have _ := hb0; omega)
    cases hb₁ : b₁
    · simp only [hb₁, Bool.false_eq_true, ↓reduceIte] at e3
      cases hb₂ : b₂
      · simp only [hb₂, Bool.false_eq_true, ↓reduceIte] at e4
        simp only [hb₁, hb₂, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact ⟨s4, wrapGen (sb_seq2_1 (sb_weaken e3 hb1)
          (sb_seq2_1 (sb_weaken e4 hb2) (sb_ret 0 s4))) (by omega)⟩
      · simp only [hb₂, ↓reduceIte] at e4
        cases hb₃ : b₃
        · simp only [hb₃, Bool.false_eq_true, ↓reduceIte] at e5
          simp only [hb₁, hb₂, hb₃, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          exact ⟨s5, wrapGen (sb_seq2_1 (sb_weaken e3 hb1)
            (sb_seq2_0 (sb_weaken e4 hb2) (sb_seq2_1 (sb_weaken e5 hb3) (sb_ret 0 s5)))) (by omega)⟩
        · simp only [hb₃, ↓reduceIte] at e5
          simp only [hb₁, hb₂, hb₃, Bool.true_and, Bool.false_or, ↓reduceIte]
          exact ⟨s5, wrapGen (sb_seq2_1 (sb_weaken e3 hb1)
            (sb_seq2_0 (sb_weaken e4 hb2) (sb_seq2_0 (sb_weaken e5 hb3) (sb_ret 1 s5)))) (by omega)⟩
    · simp only [hb₁, ↓reduceIte] at e3
      simp only [hb₁, Bool.true_or, ↓reduceIte]
      exact ⟨s3, wrapGen (sb_seq2_0 (sb_weaken e3 hb1) (sb_ret 1 s3)) (by omega)⟩
  obtain ⟨stf, s, pk, hs, hex⟩ := hfin
  rw [← hof] at hex
  exact ⟨List.ofFn stf, s, pk, hs, hex⟩

private def combineGenSysProg
    (p₁ : Program) (c₁ k₁ : Nat) (p₂ : Program) (c₂ k₂ : Nat) (p₃ : Program) (c₃ k₃ : Nat) :
    Program :=
  compileStackProgram 13 (combineGenSysBlock p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃)

private def combineGenSysKt (k₁ k₂ k₃ : Nat) : Nat :=
  2 * max (k₁ + 1) (max (k₂ + 1) (k₃ + 1))

private def combineGenSysCt
    (p₁ : Program) (c₁ k₁ : Nat) (p₂ : Program) (c₂ k₂ : Nat) (p₃ : Program) (c₃ k₃ : Nat) :
    Nat :=
  let C₁ := max (combineGenSysCoeff p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃) 1
  let kt := combineGenSysKt k₁ k₂ k₃
  let cRaw := C₁ * (8 * C₁ + 20 * 13 + 23) + 15 * 13 + 34
  cRaw * 2 ^ kt + cRaw + 1

private theorem combineGenSysProg_eval
    (p₁ : Program) (c₁ k₁ : Nat)
    (p₂ : Program) (c₂ k₂ : Nat)
    (p₃ : Program) (c₃ k₃ : Nat)
    (x π : TTWord) :
    let z := pairProof x π
    let b₁ := evaluate p₁ z (c₁ * (z.length + 1) ^ k₁) == some true
    let b₂ := evaluate p₂ z (c₂ * (z.length + 1) ^ k₂) == some true
    let b₃ := evaluate p₃ z (c₃ * (z.length + 1) ^ k₃) == some true
    BinaryMachine.evaluate (combineGenSysProg p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃) z
      (combineGenSysCt p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃ * z.length ^ combineGenSysKt k₁ k₂ k₃ +
        combineGenSysCt p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃) =
      some (b₁ || (b₂ && b₃)) := by
  dsimp only [combineGenSysProg, combineGenSysCt, combineGenSysKt]
  set C₀ := combineGenSysCoeff p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃
  set C₁ := max C₀ 1
  set D := max (k₁ + 1) (max (k₂ + 1) (k₃ + 1))
  set kt := 2 * D
  set cRaw := C₁ * (8 * C₁ + 20 * 13 + 23) + 15 * 13 + 34
  set ct := cRaw * 2 ^ kt + cRaw + 1
  set z := pairProof x π
  obtain ⟨st', s, pk, hs, hex⟩ := combineGenSysBlock_exec p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃ z
  set m := z.length + 1
  have hz1 : 1 ≤ z.length := by simp [z, pairProof_length]
  have hm1 : 1 ≤ m := Nat.succ_pos _
  have hm_le : m ≤ 2 * z.length := by simp [m]; omega
  have hD1 : 1 ≤ D := Nat.le_trans (Nat.succ_pos k₁) (le_max_left _ _)
  have hD_le : D ≤ kt := by dsimp only [kt]; omega
  have hz_D : z.length ≤ m ^ D := by
    calc z.length ≤ m := by omega
      _ = m ^ 1 := (Nat.pow_one m).symm
      _ ≤ m ^ D := Nat.pow_le_pow_right hm1 hD1
  have hC1 : C₀ ≤ C₁ := le_max_left _ _
  have hs_D : s ≤ C₁ * m ^ D := Nat.le_trans hs (Nat.mul_le_mul_right _ hC1)
  have h1_D : 1 ≤ m ^ D := Nat.one_le_pow D m hm1
  have h1_kt : 1 ≤ m ^ kt := Nat.one_le_pow kt m hm1
  have hxs : z.length + s ≤ (C₁ + 1) * m ^ D := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hlin : 8 * (z.length + s) + (20 * 13 + 15) ≤ (8 * C₁ + 20 * 13 + 23) * m ^ D := by
    have h8 := Nat.mul_le_mul_left 8 hxs
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add] at h8
    have h20 : (20 * 13 + 15 : Nat) ≤ (20 * 13 + 15) * m ^ D := Nat.le_mul_of_pos_right _ h1_D
    have hR : (8 * C₁ + 20 * 13 + 23) * m ^ D =
        (8 * C₁) * m ^ D + (20 * 13) * m ^ D + 23 * m ^ D := by
      rw [Nat.add_mul, Nat.add_mul]
    have h8m : (8 * C₁) * m ^ D = 8 * (C₁ * m ^ D) := Nat.mul_assoc 8 C₁ (m ^ D)
    have h20m : (20 * 13 + 15) * m ^ D = (20 * 13) * m ^ D + 15 * m ^ D := Nat.add_mul _ _ _
    omega
  have hmul : s * (8 * (z.length + s) + 20 * 13 + 15) ≤
      C₁ * (8 * C₁ + 20 * 13 + 23) * m ^ kt := by
    have hpow_m : m ^ D * m ^ D = m ^ kt := by
      rw [← Nat.pow_add]; dsimp only [kt]; rw [Nat.two_mul]
    calc s * (8 * (z.length + s) + 20 * 13 + 15)
      _ ≤ (C₁ * m ^ D) * ((8 * C₁ + 20 * 13 + 23) * m ^ D) := Nat.mul_le_mul hs_D hlin
      _ = C₁ * (8 * C₁ + 20 * 13 + 23) * (m ^ D * m ^ D) := by
          rw [Nat.mul_assoc C₁, Nat.mul_left_comm (m ^ D), ← Nat.mul_assoc]
      _ = C₁ * (8 * C₁ + 20 * 13 + 23) * m ^ kt := by rw [hpow_m]
  have hz_kt : z.length ≤ m ^ kt := Nat.le_trans hz_D (Nat.pow_le_pow_right hm1 hD_le)
  have hpref : 6 * z.length + 15 * 13 + 26 + 1 ≤ (15 * 13) * m ^ kt + 33 * m ^ kt := by
    have h6 := Nat.mul_le_mul_left 6 hz_kt
    have hconst : (15 * 13 + 27 : Nat) ≤ (15 * 13 + 27) * m ^ kt := Nat.le_mul_of_pos_right _ h1_kt
    rw [Nat.add_mul] at hconst
    omega
  have hraw : 6 * z.length + 15 * 13 + 26 + s * (8 * (z.length + s) + 20 * 13 + 15) + 1 ≤
      cRaw * m ^ kt := by
    have hcr_eq : cRaw * m ^ kt =
        C₁ * (8 * C₁ + 20 * 13 + 23) * m ^ kt + (15 * 13) * m ^ kt + 34 * m ^ kt := by
      dsimp only [cRaw]; rw [Nat.add_mul, Nat.add_mul]
    omega
  have hct_bound : cRaw * m ^ kt ≤ ct * z.length ^ kt + ct := by
    have hp := Nat.pow_le_pow_left hm_le kt
    rw [Nat.mul_pow] at hp
    have hm1' := Nat.mul_le_mul_left cRaw hp
    rw [← Nat.mul_assoc] at hm1'
    have hpow_pos : 1 ≤ z.length ^ kt := Nat.one_le_pow kt _ hz1
    have hct_split : ct * z.length ^ kt =
        cRaw * 2 ^ kt * z.length ^ kt + cRaw * z.length ^ kt + z.length ^ kt := by
      dsimp only [ct]
      rw [Nat.add_mul (cRaw * 2 ^ kt + cRaw) 1, Nat.add_mul (cRaw * 2 ^ kt) cRaw, Nat.one_mul]
    omega
  have hfuel_pos : 0 < ct * z.length ^ kt + ct := by dsimp only [ct]; omega
  have hfuel_bd : 6 * z.length + 15 * 13 + 26 + s * (8 * (z.length + s) + 20 * 13 + 15) ≤
      ct * z.length ^ kt + ct - 1 := by
    have _ := Nat.le_trans hraw hct_bound
    omega
  have hev := compileStackProgram_eval (k := 13) (by decide)
    (combineGenSysBlock p₁ c₁ k₁ p₂ c₂ k₂ p₃ c₃ k₃) hex hfuel_bd
  rw [Nat.sub_add_cancel hfuel_pos, bmEvaluate_eq_evaluate] at hev
  exact hev

attribute [irreducible] combineGenSysProg combineGenSysCt combineGenSysKt

/-- Clocked polynomial-time pair recognizer attached to a `TautologyGenerator` (`G.inst idx` and
canonical prefix-free witness `π = encodeNatPF idx`). -/
structure ClockedTautologyGenRecognizer (G : TautologyGenerator) where
  prog : BinaryMachine.Program
  c : Nat
  k : Nat
  spec : ∀ x π : TTWord,
    BinaryMachine.evaluate prog (pairProof x π)
      (c * ((pairProof x π).length + 1) ^ k) =
    some (match parseNatPF π with
      | some (idx, []) => decide (x = G.inst idx) && decide (π = encodeNatPF idx)
      | _ => false)

/-- Parameterized clocked bounded-arithmetic theory supporting unsatisfiability claims and
proof-length lower-bound claims against `ClockedRefutationVerifier`. -/
structure ClockedBoundedArithmeticTheory where
  Sent : Type
  Provable : Sent → Prop
  Consistent : Prop
  unsatClaim : TTWord → Sent
  noShortProofClaim : ClockedRefutationVerifier → TTWord → Nat → Sent
  eq_transfer : ∀ (S : ClockedRefutationVerifier) {x y : TTWord} {b : Nat},
    x = y → Provable (noShortProofClaim S x b) → Provable (noShortProofClaim S y b)

/-- Unprovability of `S`-proof-size lower bounds on `G.inst k` for all `k` satisfying `|encodeNatPF k|
≤ argBound |G.inst k|`. -/
def ClockedTheoryCannotCertifyBoundedHardTautologies
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (G : TautologyGenerator) (B argBound : Nat → Nat) : Prop :=
  ∀ k : Nat, (encodeNatPF k).length ≤ argBound (G.inst k).length →
    ¬ (T.Provable (T.unsatClaim (G.inst k)) ∧
       T.Provable (T.noShortProofClaim S (G.inst k) (B (G.inst k).length)))

/-- Unrestricted unprovability of `S`-proof-size lower bounds across all `k : Nat`. -/
def ClockedTheoryCannotCertifyHardTautologies
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (G : TautologyGenerator) (B : Nat → Nat) : Prop :=
  ∀ k : Nat, ¬ (T.Provable (T.unsatClaim (G.inst k)) ∧
    T.Provable (T.noShortProofClaim S (G.inst k) (B (G.inst k).length)))

/-- A `T`-provable adversary witnessing an accepted succinct argument `(claimX, claimPi)` whose
claim `claimX` theory `T` simultaneously certifies UNSAT and without short `S`-refutations. -/
structure ClockedTProvableRefutationAdversary
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (V : ClockedSuccinctRefutationArgument) where
  claimX : TTWord
  claimPi : TTWord
  accepted : V.verify claimX claimPi = true
  t_proves_unsat : T.Provable (T.unsatClaim claimX)
  t_proves_no_short_proof : T.Provable (T.noShortProofClaim S claimX (B claimX.length))

/-- Computational soundness of `V` against all `T`-provable adversaries. -/
def SoundAgainstTProvableAdversaries_Clocked
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (V : ClockedSuccinctRefutationArgument) : Prop :=
  IsEmpty (ClockedTProvableRefutationAdversary T S B V)

private theorem parseNatPF_match_inst_eq {G : TautologyGenerator} {x π : TTWord}
    (hl : (match parseNatPF π with
      | some (idx, []) => decide (x = G.inst idx) && decide (π = encodeNatPF idx)
      | _ => false) = true) :
    ∃ idx : Nat, x = G.inst idx ∧ π = encodeNatPF idx := by
  cases hp : parseNatPF π with
  | none => rw [hp] at hl; cases hl
  | some res =>
      rcases res with ⟨idx, rest⟩
      cases rest with
      | nil =>
          rw [hp] at hl
          have hpair := (Bool.and_eq_true _ _).mp hl
          exact ⟨idx, decide_eq_true_eq.mp hpair.1, decide_eq_true_eq.mp hpair.2⟩
      | cons _ _ => rw [hp] at hl; cases hl

private theorem clockedGeneratorSuccinctArg_eval
    (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (R_B : ClockedLenBoundChecker B)
    (G : TautologyGenerator) (R_G : ClockedTautologyGenRecognizer G) (x π : TTWord) :
    BinaryMachine.evaluate
      (combineGenSysProg R_G.prog R_G.c R_G.k R_B.prog R_B.c R_B.k S.sys.prog S.sys.c S.sys.k)
      (pairProof x π)
      (combineGenSysCt R_G.prog R_G.c R_G.k R_B.prog R_B.c R_B.k S.sys.prog S.sys.c S.sys.k *
          (pairProof x π).length ^ combineGenSysKt R_G.k R_B.k S.sys.k +
        combineGenSysCt R_G.prog R_G.c R_G.k R_B.prog R_B.c R_B.k S.sys.prog S.sys.c S.sys.k) =
      some
        ((match parseNatPF π with
          | some (idx, []) => decide (x = G.inst idx) && decide (π = encodeNatPF idx)
          | _ => false) ||
         (decide (π.length ≤ B x.length) && S.accepts x π)) := by
  have hev := combineGenSysProg_eval
    R_G.prog R_G.c R_G.k R_B.prog R_B.c R_B.k S.sys.prog S.sys.c S.sys.k x π
  dsimp only at hev
  rw [R_G.spec x π, R_B.spec x π] at hev
  have hG : (some (match parseNatPF π with
        | some (idx, []) => decide (x = G.inst idx) && decide (π = encodeNatPF idx)
        | _ => false) == some true) =
      (match parseNatPF π with
        | some (idx, []) => decide (x = G.inst idx) && decide (π = encodeNatPF idx)
        | _ => false) := by
    cases (match parseNatPF π with
      | some (idx, []) => decide (x = G.inst idx) && decide (π = encodeNatPF idx)
      | _ => false) <;> rfl
  have hB : (some (decide (π.length ≤ B x.length)) == some true) =
      decide (π.length ≤ B x.length) := by
    cases decide (π.length ≤ B x.length) <;> rfl
  have hS : (evaluate S.sys.prog (pairProof x π)
      (S.sys.c * ((pairProof x π).length + 1) ^ S.sys.k) == some true) = S.accepts x π := rfl
  rw [hG, hB, hS] at hev
  exact hev

/-- Constructive generator-coupled clocked succinct refutation argument `clockedGeneratorSuccinctArg`
compiling `(R_G, R_B, S.sys)` into a single `ClockedSuccinctRefutationArgument` via `StackBlock 13 2`
while enforcing `|π| ≤ argBound |x|`. -/
def clockedGeneratorSuccinctArg
    (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (R_B : ClockedLenBoundChecker B)
    (G : TautologyGenerator) (R_G : ClockedTautologyGenRecognizer G)
    (argBound : Nat → Nat) (cArg kArg : Nat)
    (hArgPoly : ∀ n : Nat, argBound n ≤ cArg * (n + 2) ^ kArg) :
    ClockedSuccinctRefutationArgument where
  prog := combineGenSysProg R_G.prog R_G.c R_G.k R_B.prog R_B.c R_B.k S.sys.prog S.sys.c S.sys.k
  ct := combineGenSysCt R_G.prog R_G.c R_G.k R_B.prog R_B.c R_B.k S.sys.prog S.sys.c S.sys.k
  kt := combineGenSysKt R_G.k R_B.k S.sys.k
  cArg := cArg
  kArg := kArg
  argBound := argBound
  argBound_poly := hArgPoly
  total := fun x π => ⟨_, clockedGeneratorSuccinctArg_eval S B R_B G R_G x π⟩
  unSatSound := fun x π h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [clockedGeneratorSuccinctArg_eval S B R_B G R_G x π] at h
    rcases Bool.or_eq_true_iff.mp h.2 with hl | hr
    · obtain ⟨idx, hEq, _⟩ := parseNatPF_match_inst_eq hl
      exact hEq ▸ G.inst_unsat idx
    · exact S.sound ((Bool.and_eq_true _ _).mp hr).2

/-- Exact evaluation formula for `(clockedGeneratorSuccinctArg ...).verify x π`. -/
theorem clockedGeneratorSuccinctArg_verify_eq
    (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (R_B : ClockedLenBoundChecker B)
    (G : TautologyGenerator) (R_G : ClockedTautologyGenRecognizer G)
    (argBound : Nat → Nat) (cArg kArg : Nat)
    (hArgPoly : ∀ n : Nat, argBound n ≤ cArg * (n + 2) ^ kArg) (x π : TTWord) :
    (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly).verify x π =
      (decide (π.length ≤ argBound x.length) &&
        ((match parseNatPF π with
          | some (idx, []) => decide (x = G.inst idx) && decide (π = encodeNatPF idx)
          | _ => false) ||
         (decide (π.length ≤ B x.length) && S.accepts x π))) := by
  have hV_arg :
      (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly).argBound = argBound := rfl
  have hV_prog :
      (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly).prog =
        combineGenSysProg R_G.prog R_G.c R_G.k R_B.prog R_B.c R_B.k S.sys.prog S.sys.c S.sys.k :=
    rfl
  have hV_ct :
      (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly).ct =
        combineGenSysCt R_G.prog R_G.c R_G.k R_B.prog R_B.c R_B.k S.sys.prog S.sys.c S.sys.k :=
    rfl
  have hV_kt :
      (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly).kt =
        combineGenSysKt R_G.k R_B.k S.sys.k :=
    rfl
  unfold ClockedSuccinctRefutationArgument.verify
  rw [hV_arg, hV_prog, hV_ct, hV_kt, clockedGeneratorSuccinctArg_eval S B R_B G R_G x π]

/-- Completeness, bounded `O(log k)` succinctness (`[P2-P1-ERRATUM-ENC]`-compliant), and
overlong-argument rejection for `clockedGeneratorSuccinctArg`. -/
theorem clockedGeneratorSuccinctArg_complete_and_succinct
    (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (R_B : ClockedLenBoundChecker B)
    (G : TautologyGenerator) (R_G : ClockedTautologyGenRecognizer G)
    (argBound : Nat → Nat) (cArg kArg : Nat)
    (hArgPoly : ∀ n : Nat, argBound n ≤ cArg * (n + 2) ^ kArg)
    (hBDom : ∀ n : Nat, B n ≤ argBound n) :
    let V := clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly
    (∀ x : TTWord, BoundedProofLangClocked S B x →
      ∃ π : TTWord, π.length ≤ B x.length ∧ π.length ≤ V.argBound x.length ∧ V.verify x π = true) ∧
    (∀ k : Nat, (encodeNatPF k).length ≤ V.argBound (G.inst k).length →
      V.verify (G.inst k) (encodeNatPF k) = true) ∧
    (∀ x π : TTWord, V.argBound x.length < π.length → V.verify x π = false) := by
  intro V
  refine ⟨?_, ?_, fun x π hlong => V.verify_rejects_overlong hlong⟩
  · intro x ⟨pf, hlen, hacc⟩
    refine ⟨pf, hlen, Nat.le_trans hlen (hBDom x.length), ?_⟩
    rw [clockedGeneratorSuccinctArg_verify_eq]
    simp [Nat.le_trans hlen (hBDom x.length), hlen, hacc]
  · intro k hklen
    have harg : V.argBound = argBound := rfl
    rw [harg] at hklen
    rw [clockedGeneratorSuccinctArg_verify_eq]
    have hp : parseNatPF (encodeNatPF k) = some (k, []) := by
      simpa only [List.append_nil] using parseNatPF_encodeNatPF k []
    simp [hklen, hp]

/-- Reduction property for clocked SNARGs: every accepted `(x, π)` either has a short `S`-refutation
(`BoundedProofLangClocked S B x`) or comes from a valid-length generator index `k` (`x = G.inst k`
and `|encodeNatPF k| ≤ argBound |G.inst k|`), while `T` respects short `S`-refutations. -/
def ClockedShortSProofsReduction
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (G : TautologyGenerator) (V : ClockedSuccinctRefutationArgument) : Prop :=
  (∀ x π : TTWord, V.verify x π = true →
    BoundedProofLangClocked S B x ∨
      ∃ k : Nat, x = G.inst k ∧ (encodeNatPF k).length ≤ V.argBound (G.inst k).length) ∧
  (∀ x : TTWord, BoundedProofLangClocked S B x →
    ¬ T.Provable (T.noShortProofClaim S x (B x.length)))

/-- Whenever `T` respects `BoundedProofLangClocked S B`, `clockedGeneratorSuccinctArg` satisfies
`ClockedShortSProofsReduction`. -/
theorem clockedGeneratorSuccinctArg_has_reduction
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (R_B : ClockedLenBoundChecker B)
    (G : TautologyGenerator) (R_G : ClockedTautologyGenRecognizer G)
    (argBound : Nat → Nat) (cArg kArg : Nat)
    (hArgPoly : ∀ n : Nat, argBound n ≤ cArg * (n + 2) ^ kArg)
    (hSoundT : ∀ x : TTWord, BoundedProofLangClocked S B x →
      ¬ T.Provable (T.noShortProofClaim S x (B x.length))) :
    ClockedShortSProofsReduction T S B G
      (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly) := by
  refine ⟨fun x π h => ?_, hSoundT⟩
  rw [clockedGeneratorSuccinctArg_verify_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases Bool.or_eq_true_iff.mp h.2 with hl | hr
  · obtain ⟨k, hEq, hpi⟩ := parseNatPF_match_inst_eq hl
    have hlen : (encodeNatPF k).length ≤ argBound (G.inst k).length := by
      have h1 := h.1
      rw [hEq, hpi] at h1
      exact h1
    exact Or.inr ⟨k, hEq, hlen⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact Or.inl ⟨π, hr.1, hr.2⟩

/-- **Forward Clocked SNARG Barrier (`1989`, `https://doi.org/10.2307/2274765`):**
If `V` satisfies `ClockedShortSProofsReduction` and `T` cannot certify lower bounds against `G` on
indices admitted by `V.argBound`, then `V` is computationally sound against all `T`-provable
adversaries. -/
theorem clocked_unprovability_of_lb_yields_sound_argument
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (G : TautologyGenerator) (V : ClockedSuccinctRefutationArgument)
    (hRed : ClockedShortSProofsReduction T S B G V)
    (hUnprov : ClockedTheoryCannotCertifyBoundedHardTautologies T S G B V.argBound) :
    SoundAgainstTProvableAdversaries_Clocked T S B V := by
  refine ⟨fun A => ?_⟩
  rcases hRed.1 A.claimX A.claimPi A.accepted with hShort | ⟨k, hEq, hklen⟩
  · exact hRed.2 A.claimX hShort A.t_proves_no_short_proof
  · refine hUnprov k hklen ⟨?_, ?_⟩
    · rw [← hEq]; exact A.t_proves_unsat
    · have htr := T.eq_transfer S hEq A.t_proves_no_short_proof
      simpa [hEq] using htr

/-- **Converse Clocked SNARG Barrier:**
Breaking `clockedGeneratorSuccinctArg` against `T`-provable adversaries yields a `T`-certified
proof-length lower bound for an admitted generator instance `G.inst k`. -/
theorem breaking_clocked_succinct_arguments_yields_provable_lb
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (R_B : ClockedLenBoundChecker B)
    (G : TautologyGenerator) (R_G : ClockedTautologyGenRecognizer G)
    (argBound : Nat → Nat) (cArg kArg : Nat)
    (hArgPoly : ∀ n : Nat, argBound n ≤ cArg * (n + 2) ^ kArg)
    (hSoundT : ∀ x : TTWord, BoundedProofLangClocked S B x →
      ¬ T.Provable (T.noShortProofClaim S x (B x.length)))
    (hBreak : ¬ SoundAgainstTProvableAdversaries_Clocked T S B
      (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly)) :
    ¬ ClockedTheoryCannotCertifyBoundedHardTautologies T S G B argBound := by
  intro hUnprov
  exact hBreak (clocked_unprovability_of_lb_yields_sound_argument T S B G
    (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly)
    (clockedGeneratorSuccinctArg_has_reduction T S B R_B G R_G argBound cArg kArg hArgPoly hSoundT)
    hUnprov)

/-- **Exact Clocked SNARG Equivalence (`clocked_succinct_argument_iff_unprovable_lb`):**
Under `S`-soundness of `T`, theory `T` cannot certify `S`-lower bounds on `G.inst k` (for all
indices `k` within `argBound |G.inst k|`) if and only if `clockedGeneratorSuccinctArg` is
computationally sound against all `T`-provable adversaries. -/
theorem clocked_succinct_argument_iff_unprovable_lb
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (R_B : ClockedLenBoundChecker B)
    (G : TautologyGenerator) (R_G : ClockedTautologyGenRecognizer G)
    (argBound : Nat → Nat) (cArg kArg : Nat)
    (hArgPoly : ∀ n : Nat, argBound n ≤ cArg * (n + 2) ^ kArg)
    (hSoundT : ∀ x : TTWord, BoundedProofLangClocked S B x →
      ¬ T.Provable (T.noShortProofClaim S x (B x.length))) :
    ClockedTheoryCannotCertifyBoundedHardTautologies T S G B argBound ↔
      SoundAgainstTProvableAdversaries_Clocked T S B
        (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly) := by
  constructor
  · intro hUnprov
    exact clocked_unprovability_of_lb_yields_sound_argument T S B G
      (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly)
      (clockedGeneratorSuccinctArg_has_reduction T S B R_B G R_G argBound cArg kArg hArgPoly hSoundT)
      hUnprov
  · intro hSound k hklen ⟨hunsat, hnolb⟩
    let V := clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly
    have hacc : V.verify (G.inst k) (encodeNatPF k) = true := by
      dsimp only [V]
      rw [clockedGeneratorSuccinctArg_verify_eq]
      have hp : parseNatPF (encodeNatPF k) = some (k, []) := by
        simpa only [List.append_nil] using parseNatPF_encodeNatPF k []
      simp [hklen, hp]
    exact hSound.false
      { claimX := G.inst k
        claimPi := encodeNatPF k
        accepted := hacc
        t_proves_unsat := hunsat
        t_proves_no_short_proof := hnolb }

/-- Unrestricted biconditional when `argBound |G.inst k|` dominates `|encodeNatPF k|` for every `k`
(`1991`, `https://doi.org/10.1016/0168-0072(91)90043-L`). -/
theorem clocked_succinct_argument_iff_unprovable_lb_unrestricted
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (B : Nat → Nat) (R_B : ClockedLenBoundChecker B)
    (G : TautologyGenerator) (R_G : ClockedTautologyGenRecognizer G)
    (argBound : Nat → Nat) (cArg kArg : Nat)
    (hArgPoly : ∀ n : Nat, argBound n ≤ cArg * (n + 2) ^ kArg)
    (hDom : ∀ k : Nat, (encodeNatPF k).length ≤ argBound (G.inst k).length)
    (hSoundT : ∀ x : TTWord, BoundedProofLangClocked S B x →
      ¬ T.Provable (T.noShortProofClaim S x (B x.length))) :
    ClockedTheoryCannotCertifyHardTautologies T S G B ↔
      SoundAgainstTProvableAdversaries_Clocked T S B
        (clockedGeneratorSuccinctArg S B R_B G R_G argBound cArg kArg hArgPoly) := by
  have hBnd : ClockedTheoryCannotCertifyHardTautologies T S G B ↔
      ClockedTheoryCannotCertifyBoundedHardTautologies T S G B argBound :=
    ⟨fun h k _ => h k, fun h k => h k (hDom k)⟩
  exact hBnd.trans (clocked_succinct_argument_iff_unprovable_lb
    T S B R_B G R_G argBound cArg kArg hArgPoly hSoundT)

/-- Choice-free existential bridge from `SATCertificate.InP` recognizability of `(x, π)` generator
pairs to a sound and complete `ClockedSuccinctRefutationArgument` realizing the same barrier. -/
theorem exists_clocked_succinct_argument_iff_unprovable_of_inP
    (T : ClockedBoundedArithmeticTheory) (S : ClockedRefutationVerifier)
    (cp kp : Nat) (G : TautologyGenerator)
    (hG : SATCertificate.InP (fun z : TTWord =>
      match unpackPairProof z with
      | some (x, π) => match parseNatPF π with
          | some (idx, []) => decide (x = G.inst idx) && decide (π = encodeNatPF idx)
          | _ => false
      | none => false))
    (argBound : Nat → Nat) (cArg kArg : Nat)
    (hArgPoly : ∀ n : Nat, argBound n ≤ cArg * (n + 2) ^ kArg)
    (hBDom : ∀ n : Nat, cp * (n + 1) ^ kp ≤ argBound n)
    (hSoundT : ∀ x : TTWord, BoundedProofLangClocked S (fun m => cp * (m + 1) ^ kp) x →
      ¬ T.Provable (T.noShortProofClaim S x (cp * (x.length + 1) ^ kp))) :
    ∃ V : ClockedSuccinctRefutationArgument,
      V.argBound = argBound ∧
      (∀ x : TTWord, BoundedProofLangClocked S (fun m => cp * (m + 1) ^ kp) x →
        ∃ π : TTWord, π.length ≤ cp * (x.length + 1) ^ kp ∧
          π.length ≤ V.argBound x.length ∧ V.verify x π = true) ∧
      (∀ k : Nat, (encodeNatPF k).length ≤ V.argBound (G.inst k).length →
        V.verify (G.inst k) (encodeNatPF k) = true) ∧
      (∀ x π : TTWord, V.argBound x.length < π.length → V.verify x π = false) ∧
      (ClockedTheoryCannotCertifyBoundedHardTautologies T S G
        (fun m => cp * (m + 1) ^ kp) argBound ↔
        SoundAgainstTProvableAdversaries_Clocked T S (fun m => cp * (m + 1) ^ kp) V) := by
  obtain ⟨pG, cG, kG, hpG⟩ := hG
  let R_G : ClockedTautologyGenRecognizer G :=
    { prog := pG
      c := cG
      k := kG
      spec := fun x π => by
        have hsp := hpG (pairProof x π)
        dsimp only at hsp
        rwa [unpackPairProof_pairProof] at hsp }
  let R_B := polyClockedLenBoundChecker cp kp
  let V := clockedGeneratorSuccinctArg S (fun m => cp * (m + 1) ^ kp) R_B G R_G
    argBound cArg kArg hArgPoly
  have hcs := clockedGeneratorSuccinctArg_complete_and_succinct S (fun m => cp * (m + 1) ^ kp) R_B
    G R_G argBound cArg kArg hArgPoly hBDom
  exact ⟨V, rfl, hcs.1, hcs.2.1, hcs.2.2,
    clocked_succinct_argument_iff_unprovable_lb T S (fun m => cp * (m + 1) ^ kp) R_B
      G R_G argBound cArg kArg hArgPoly hSoundT⟩

/-! ### Two-Layer Anti-Collapse (`k = 0` Prefix-Blindness + Length-Bound & Cook–Reckhow) -/

/-- **Anti-Collapse Layer 1 (`BinaryCrossingLowerBound`):**
No `k = 0` (constant-time) `BinaryMachine.Program` can decide `unSatWord` across all formulas. -/
theorem not_constant_time_unSatWord :
    ¬ ∃ (p : BinaryMachine.Program) (c : Nat),
      ∀ x : TTWord, BinaryMachine.evaluate p x (c * (x.length + 1) ^ 0) = some (unSatWord x) := by
  rintro ⟨p, c, hp⟩
  let pref := false :: (List.replicate (2 * c) [false, true]).flatten
  let f₀ : Formula 0 := iterNeg (2 * c) .falsum
  let f₁ : Formula 0 := iterNeg (2 * c) (.neg .falsum)
  let x₀ := encodeFormula f₀
  let x₁ := encodeFormula f₁
  have hpref_len : c + 1 ≤ pref.length := by
    have hfl : (List.replicate (2 * c) [false, true]).flatten.length = 2 * (2 * c) := by
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, List.length_cons,
        List.length_nil, Nat.nsmul_eq_mul, Nat.mul_comm]
    simp only [pref, List.length_cons, hfl]
    omega
  have hx₀ : x₀ = pref ++ encodeBody (.falsum : Formula 0) := by
    simp only [x₀, f₀, pref, encodeFormula, unary, List.replicate_zero, List.nil_append,
      encodeBody_iterNeg, List.cons_append]
  have hx₁ : x₁ = pref ++ encodeBody (.neg .falsum : Formula 0) := by
    simp only [x₁, f₁, pref, encodeFormula, unary, List.replicate_zero, List.nil_append,
      encodeBody_iterNeg, List.cons_append]
  have htake : x₀.take (c + 1) = x₁.take (c + 1) := by
    rw [hx₀, hx₁, List.take_append_of_le_length hpref_len, List.take_append_of_le_length hpref_len]
  have heval_eq : BinaryMachine.evaluate p x₀ c = BinaryMachine.evaluate p x₁ c :=
    evaluate_eq_of_take_eq p htake
  have hp₀ := hp x₀
  rw [Nat.pow_zero, Nat.mul_one] at hp₀
  have hp₁ := hp x₁
  rw [Nat.pow_zero, Nat.mul_one] at hp₁
  have hmod : (2 * c) % 2 = 0 := Nat.mul_mod_right 2 c
  have hsat₀ : unSatWord x₀ = true := by
    simp only [x₀, f₀, unSatWord_encodeFormula, sat, eval_iterNeg, hmod, Formula.eval]
    rfl
  have hsat₁ : unSatWord x₁ = false := by
    simp only [x₁, f₁, unSatWord_encodeFormula, sat, eval_iterNeg, hmod, Formula.eval]
    rfl
  rw [hp₀, hp₁, hsat₀, hsat₁] at heval_eq
  cases heval_eq

/-- **Two-Layer Anti-Collapse Synthesis:**
1. No `k = 0` `BinaryMachine` decides `unSatWord` (`not_constant_time_unSatWord`);
2. Every `ClockedSuccinctRefutationArgument` rejects overlong arguments (`verify_rejects_overlong`),
   and every polynomially bounded `ClockedRefutationVerifier` places `unSatWord` in
   `SATCertificate.InNP` (`boundedProofLangClocked_polyBounded_iff_inNP_unSatWord`), preserving the
   natural-proof / `KP` interface (`1997`, `https://doi.org/10.1006/jcss.1997.1494`). -/
theorem parallelKt_and_snarg_two_layer_anti_collapse :
    (¬ ∃ (p : BinaryMachine.Program) (c : Nat),
      ∀ x : TTWord, BinaryMachine.evaluate p x (c * (x.length + 1) ^ 0) = some (unSatWord x)) ∧
    (∀ (V : ClockedSuccinctRefutationArgument) (x π : TTWord),
      V.argBound x.length < π.length → V.verify x π = false) ∧
    ((∃ (S : ClockedRefutationVerifier) (cp kp : Nat),
      ∀ x : TTWord, BoundedProofLangClocked S (fun m => cp * (m + 1) ^ kp) x ↔
        unSatWord x = true) ↔ SATCertificate.InNP unSatWord) :=
  ⟨not_constant_time_unSatWord,
   fun V _ _ hlong => V.verify_rejects_overlong hlong,
   boundedProofLangClocked_polyBounded_iff_inNP_unSatWord⟩

end StackBlockCompiler

end PNP.ClockedParallelKtAndSNARGRepairCore
