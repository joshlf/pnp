/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GodelProofLengthAndSkeletonCore
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Nat.Log

/-!
# Gödel's Speed-Up Theorem for Symbols and for Lines (Gödel 1936, Buss 1994)

Gödel's 1936 note *Über die Länge von Beweisen* asserts that passing from a theory `T` to a
stronger theory `T'` (for example from order `i` to order `i + 1` arithmetic, or from `T` to
`T + Con(T)`) shortens the proofs of infinitely many `T`-theorems by more than any computable
function, whether proof length is measured in symbols or in lines. Buss (*On Gödel's theorems on
lengths of proofs I*, J. Symbolic Logic 59(3):737–756, 1994) gave the first proof of the
number-of-lines version; its key ingredient is that `k`-line provability is decidable for fixed
`k`, which makes the diagonal sentence "I have no `T`-proof with at most `g(k)` lines" a decidable
statement.

This module isolates the argument and instantiates it in two ways.

## Main definitions

* `ArithProofSystem Fm`: proofs, a proof relation, and a length measure (symbols, lines, or any
  other count) over a formula type `Fm`.
* `HasProofLe T φ n`, `Thm T φ`, `SpeedupAt T T' f φ q`: bounded provability, provability, and
  the statement that the `T'`-proof `q` of `φ` beats every `T`-proof of `φ` by more than `f`.
* `DiagonalSpeedupData T T' Truth g`: the hypotheses of Gödel's argument, factored as a
  structure: a soundness predicate, a diagonal family `δ k` that is true iff it has no `T`-proof of
  length `≤ g k`, `Σ₁`-completeness of `T` for the diagonal family, and short `T'`-proofs of the
  diagonal family (the role of reflection / `Con(T)` in `T'`).
* `hilbertLines H`, `hilbertSymbols H`: the schematic Hilbert systems of
  `PNP.GodelProofLengthAndSkeletonCore` with line and symbol measures.
* `haltSys`, `reflSys`: an explicit concrete pair of sound proof systems for halting statements
  about `Nat.Partrec.Code`, where `reflSys` adds a reflection rule for diagonal programs built by
  Kleene's recursion theorem (`Nat.Partrec.Code.fixed_point₂`).

## Main results

1. **Abstract speed-up (`godel_speedup`, `godel_speedup_infinite`):** under
   `DiagonalSpeedupData`, for every `f` dominated by the bound `g`, infinitely many `T`-theorems
   `δ k` have a `T'`-proof `q` with `f (len q) < len p` for every `T`-proof `p`; the set of such
   theorems is infinite.
2. **Buss's line-count ingredient (`hasProofLe_lines_iff`, `hasProofLe_lines_decidable`):** for
   schematic Hilbert systems, bounded-line provability of ground formulas is decidable, so the
   line-count diagonal predicate is decidable (`diagPredicate_lines_decidable`).
3. **Lines versus symbols (`symbols_le_imp_lines_le`, `lines_symbols_exp_gap`,
   `lines_symbols_double_exp_gap`):** a proof with at most `n` symbols has at most `n` lines, while
   the Łukasiewicz–Frege system proves `dbl n` in `5 + 2n` lines but needs `3 * 2 ^ n` symbols,
   and Substitution Frege proves `sq m` in `7 + m` lines but needs `2 ^ (2 ^ (m + 1))` symbols.
4. **Concrete unconditional instance (`concrete_godel_speedup`,
   `concrete_godel_speedup_infinite`):** for every computable `f : ℕ → ℕ`, infinitely many halting
   statements provable in the sound system `haltSys` have proofs in the sound extension `reflSys`
   whose length `n` satisfies `f n < len p` for every `haltSys`-proof `p`. The diagonal programs
   come from Kleene's recursion theorem; no hypothesis is left open.

## Scope

The abstract theorem takes the diagonal lemma, `Σ₁`-completeness, and the short reflection
proofs as explicit structure fields. The concrete instance discharges all of them for a
computation-based proof system (`haltSys` proofs are step budgets for `Nat.Partrec.Code.evaln`),
not for Peano arithmetic, and its reflection rule is a primitive rule of `reflSys` (sound by the
argument proved here) rather than a derivation from `Con(T)` inside an arithmetic theory.
-/

namespace PNP.BussLineCountAndSpeedupTheorem

open PNP.GodelProofLengthAndSkeletonCore

/-! ## Section 1: Abstract proof systems with a length measure -/

/-- A proof system over formulas `Fm` with a length measure on proofs. -/
structure ArithProofSystem (Fm : Type) where
  -- The type of proofs.
  Proof : Type
  -- `proves p φ`: `p` is a proof of `φ`.
  proves : Proof → Fm → Prop
  -- The length of a proof (symbols, lines, or another measure).
  len : Proof → Nat

variable {Fm : Type}

/-- `φ` has a `T`-proof of length at most `n`. -/
def HasProofLe (T : ArithProofSystem Fm) (φ : Fm) (n : Nat) : Prop :=
  ∃ p : T.Proof, T.proves p φ ∧ T.len p ≤ n

/-- `φ` is a theorem of `T`. -/
def Thm (T : ArithProofSystem Fm) (φ : Fm) : Prop :=
  ∃ p : T.Proof, T.proves p φ

/-- **Speed-up at `φ`:** `φ` is a `T`-theorem, `q` is a `T'`-proof of `φ`, and every `T`-proof of
`φ` is longer than `f` applied to the length of `q`. -/
def SpeedupAt (T T' : ArithProofSystem Fm) (f : Nat → Nat) (φ : Fm) (q : T'.Proof) : Prop :=
  T'.proves q φ ∧ Thm T φ ∧ ∀ p : T.Proof, T.proves p φ → f (T'.len q) < T.len p

/-- Bounded provability is monotone in the bound. -/
theorem HasProofLe.mono {T : ArithProofSystem Fm} {φ : Fm} {n n' : Nat} (h : n ≤ n')
    (hp : HasProofLe T φ n) : HasProofLe T φ n' :=
  let ⟨p, hp, hl⟩ := hp
  ⟨p, hp, Nat.le_trans hl h⟩

/-! ## Section 2: The diagonal argument -/

/-- **Hypotheses of Gödel's speed-up argument**, for a bound `g`:
* `T` is sound for the predicate `Truth`;
* the diagonal sentence `δ k` is true iff it has no `T`-proof of length at most `g k` (the
  diagonal lemma applied to the bounded-provability predicate);
* `T` proves every true diagonal sentence (`Σ₁`-completeness, for example by exhaustive check);
* `T'` has proofs `short k` of `δ k` whose length is at most `k` for infinitely many `k` (in
  Gödel's setting `T'` proves `δ k` from reflection for `T` in length logarithmic in `k`). -/
structure DiagonalSpeedupData (T T' : ArithProofSystem Fm) (Truth : Fm → Prop)
    (g : Nat → Nat) where
  -- The diagonal family.
  δ : Nat → Fm
  -- Soundness of `T`.
  sound : ∀ (p : T.Proof) (φ : Fm), T.proves p φ → Truth φ
  -- The diagonal property.
  diag : ∀ k : Nat, Truth (δ k) ↔ ¬ HasProofLe T (δ k) (g k)
  -- `Σ₁`-completeness of `T` for the diagonal family.
  complete : ∀ k : Nat, Truth (δ k) → Thm T (δ k)
  -- The short `T'`-proofs.
  short : Nat → T'.Proof
  -- The short proofs prove the diagonal sentences.
  short_proves : ∀ k : Nat, T'.proves (short k) (δ k)
  -- The short proofs have length at most `k` infinitely often.
  short_len : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ T'.len (short k) ≤ k

namespace DiagonalSpeedupData

variable {T T' : ArithProofSystem Fm} {Truth : Fm → Prop} {g : Nat → Nat}

/-- The diagonal sentences have no short `T`-proofs (constructively). -/
theorem no_short (D : DiagonalSpeedupData T T' Truth g) (k : Nat) :
    ¬ HasProofLe T (D.δ k) (g k) := fun h =>
  let ⟨p, hp, _⟩ := h
  (D.diag k).mp (D.sound p _ hp) h

/-- The diagonal sentences are true. -/
theorem true_diag (D : DiagonalSpeedupData T T' Truth g) (k : Nat) : Truth (D.δ k) :=
  (D.diag k).mpr (D.no_short k)

/-- The diagonal sentences are `T`-theorems. -/
theorem thm_diag (D : DiagonalSpeedupData T T' Truth g) (k : Nat) : Thm T (D.δ k) :=
  D.complete k (D.true_diag k)

/-- Every `T`-proof of `δ k` is longer than `g k`. -/
theorem len_gt (D : DiagonalSpeedupData T T' Truth g) {k : Nat} {p : T.Proof}
    (hp : T.proves p (D.δ k)) : g k < T.len p :=
  Nat.lt_of_not_le fun hle => D.no_short k ⟨p, hp, hle⟩

end DiagonalSpeedupData

/-- **Gödel's speed-up theorem (abstract form):** if `g k` dominates `f j` for all `j ≤ k`, then
for every `N` there is `k ≥ N` such that the short `T'`-proof of the `T`-theorem `δ k` beats every
`T`-proof of `δ k` by more than `f`. -/
theorem godel_speedup {T T' : ArithProofSystem Fm} {Truth : Fm → Prop} {g : Nat → Nat}
    (D : DiagonalSpeedupData T T' Truth g) (f : Nat → Nat) (hg : ∀ j k : Nat, j ≤ k → f j ≤ g k) :
    ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ SpeedupAt T T' f (D.δ k) (D.short k) := by
  intro N
  obtain ⟨k, hNk, hlen⟩ := D.short_len N
  refine ⟨k, hNk, D.short_proves k, D.thm_diag k, fun p hp => ?_⟩
  exact Nat.lt_of_le_of_lt (hg _ _ hlen) (D.len_gt hp)

/-- **Infinitely many sped-up theorems:** under the hypotheses of `godel_speedup` and `k ≤ g k`,
the set of formulas at which `T'` speeds up `T` by more than `f` is infinite. -/
theorem godel_speedup_infinite {T T' : ArithProofSystem Fm} {Truth : Fm → Prop} {g : Nat → Nat}
    (D : DiagonalSpeedupData T T' Truth g) (f : Nat → Nat) (hg : ∀ j k : Nat, j ≤ k → f j ≤ g k)
    (hgk : ∀ k : Nat, k ≤ g k) :
    Set.Infinite {φ : Fm | ∃ q : T'.Proof, SpeedupAt T T' f φ q} := by
  intro hfin
  classical
  let L : Fm → Nat := fun φ => if h : Thm T φ then T.len (Classical.choose h) else 0
  let M := hfin.toFinset.sup L
  obtain ⟨k, hk, hsp⟩ := godel_speedup D f hg M
  have hmem : D.δ k ∈ {φ : Fm | ∃ q : T'.Proof, SpeedupAt T T' f φ q} := ⟨_, hsp⟩
  have hLM : L (D.δ k) ≤ M := Finset.le_sup (hfin.mem_toFinset.mpr hmem)
  have hthm := D.thm_diag k
  have hL : L (D.δ k) = T.len (Classical.choose hthm) := by simp [L, hthm]
  have hgt := D.len_gt (Classical.choose_spec hthm)
  have := hgk k
  omega

/-- The diagonal sentences have unboundedly long minimal `T`-proofs when `g` is unbounded. -/
theorem diag_unbounded {T T' : ArithProofSystem Fm} {Truth : Fm → Prop} {g : Nat → Nat}
    (D : DiagonalSpeedupData T T' Truth g) (hgk : ∀ k : Nat, k ≤ g k) (M : Nat) :
    ∀ p : T.Proof, T.proves p (D.δ M) → M < T.len p := fun _ hp =>
  Nat.lt_of_le_of_lt (hgk M) (D.len_gt hp)

/-! ## Section 3: Lines and symbols of schematic Hilbert proofs -/

/-- Proof objects of a schematic Hilbert system: skeleton, lines, and instance substitutions. -/
abbrev HProof : Type := List Just × (Nat → Tm) × (Nat → Subst)

/-- A schematic Hilbert system measured by the number of lines. -/
def hilbertLines (H : HilbertSystem) : ArithProofSystem Tm where
  Proof := HProof
  proves := fun π φ => Proves H π.1 π.2.1 π.2.2 φ
  len := fun π => lines π.1

/-- A schematic Hilbert system measured by the number of symbols. -/
def hilbertSymbols (H : HilbertSystem) : ArithProofSystem Tm where
  Proof := HProof
  proves := fun π φ => Proves H π.1 π.2.1 π.2.2 φ
  len := fun π => symLen π.1 π.2.1

/-- Bounded-line provability is provability with some number `k ≤ n` of lines. -/
theorem hasProofLe_lines_iff (H : HilbertSystem) (φ : Tm) (n : Nat) :
    HasProofLe (hilbertLines H) φ n ↔ ∃ k : Nat, k ≤ n ∧ KLineProvable H k φ := by
  constructor
  · rintro ⟨⟨S, fs, τs⟩, hp, hl⟩
    exact ⟨S.length, hl, S, rfl, fs, τs, hp⟩
  · rintro ⟨k, hk, S, hS, fs, τs, hp⟩
    exact ⟨⟨S, fs, τs⟩, hp, by show S.length ≤ n; omega⟩

/-- **Buss's key lemma, in decision-procedure form:** for ground formulas, bounded-line
provability in a schematic Hilbert system is decided by `decideLinesLe`. -/
theorem hasProofLe_lines_decide (H : HilbertSystem) {φ : Tm} (hφ : φ.Ground) (n : Nat) :
    HasProofLe (hilbertLines H) φ n ↔ decideLinesLe H n φ = true := by
  rw [hasProofLe_lines_iff, linesLe_iff_decide H n hφ]

/-- Bounded-line provability of ground formulas is decidable. -/
def hasProofLe_lines_decidable (H : HilbertSystem) {φ : Tm} (hφ : φ.Ground) (n : Nat) :
    Decidable (HasProofLe (hilbertLines H) φ n) :=
  decidable_of_iff _ (hasProofLe_lines_decide H hφ n).symm

/-- **The line-count diagonal predicate is decidable:** for any family of ground formulas `δ`
and any bound `g`, the predicate "`δ k` has no proof with at most `g k` lines" is decidable. This
is what makes the diagonal sentence of the number-of-lines speed-up a decidable (hence
arithmetically expressible and `T`-provable when true) statement. -/
def diagPredicate_lines_decidable (H : HilbertSystem) (δ : Nat → Tm)
    (hδ : ∀ k : Nat, (δ k).Ground) (g : Nat → Nat) (k : Nat) :
    Decidable (¬ HasProofLe (hilbertLines H) (δ k) (g k)) :=
  @instDecidableNot _ (hasProofLe_lines_decidable H (hδ k) (g k))

/-- **Symbols bound lines:** a proof with at most `n` symbols has at most `n` lines. -/
theorem symbols_le_imp_lines_le (H : HilbertSystem) {φ : Tm} {n : Nat}
    (h : HasProofLe (hilbertSymbols H) φ n) : HasProofLe (hilbertLines H) φ n :=
  let ⟨π, hp, hl⟩ := h
  ⟨π, hp, Nat.le_trans (lines_le_symLen π.1 π.2.1) hl⟩

/-- **Exponential line/symbol gap (Frege):** `dbl n` has a `luk` proof with `5 + 2n` lines but no
`luk` proof with fewer than `3 * 2 ^ n` symbols. -/
theorem lines_symbols_exp_gap (n : Nat) :
    HasProofLe (hilbertLines luk) (dbl n) (5 + 2 * n) ∧
      ¬ HasProofLe (hilbertSymbols luk) (dbl n) (3 * 2 ^ n - 1) := by
  obtain ⟨⟨S, hS, fs, τs, hp⟩, _, hlow⟩ := luk_exp_gap n
  refine ⟨⟨⟨S, fs, τs⟩, hp, by show S.length ≤ 5 + 2 * n; omega⟩, ?_⟩
  rintro ⟨⟨S', fs', τs'⟩, hp', hl'⟩
  have h1 := hlow S' fs' τs' hp'
  have h2 : symLen S' fs' ≤ 3 * 2 ^ n - 1 := hl'
  have h3 : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

/-- A Substitution Frege system over a Hilbert system, measured by the number of lines. -/
def sfLines (H : HilbertSystem) : ArithProofSystem Tm where
  Proof := List SFJust × (Nat → Tm) × (Nat → Subst)
  proves := fun π φ => SFProves H π.1 π.2.1 π.2.2 φ
  len := fun π => lines π.1

/-- A Substitution Frege system over a Hilbert system, measured by the number of symbols. -/
def sfSymbols (H : HilbertSystem) : ArithProofSystem Tm where
  Proof := List SFJust × (Nat → Tm) × (Nat → Subst)
  proves := fun π φ => SFProves H π.1 π.2.1 π.2.2 φ
  len := fun π => symLen π.1 π.2.1

/-- **Double-exponential line/symbol gap (Substitution Frege):** `sq m` has a proof with `7 + m`
lines but no proof with fewer than `2 ^ (2 ^ (m + 1))` symbols. -/
theorem lines_symbols_double_exp_gap (m : Nat) :
    HasProofLe (sfLines luk) (sq m) (7 + m) ∧
      ¬ HasProofLe (sfSymbols luk) (sq m) (2 ^ (2 ^ (m + 1)) - 1) := by
  obtain ⟨⟨S, fs, τs, hS, hp⟩, _, hlow⟩ := sf_double_exp_gap m
  refine ⟨⟨⟨S, fs, τs⟩, hp, by show S.length ≤ 7 + m; omega⟩, ?_⟩
  rintro ⟨⟨S', fs', τs'⟩, hp', hl'⟩
  have h1 := hlow S' fs' τs' hp'
  have h2 : symLen S' fs' ≤ 2 ^ (2 ^ (m + 1)) - 1 := hl'
  have h3 : 0 < 2 ^ (2 ^ (m + 1)) := Nat.two_pow_pos _
  omega

/-! ## Section 4: A concrete pair of sound proof systems via Kleene's recursion theorem -/

open Nat.Partrec

/-- Truth of a halting statement: the program `c` halts on input `0`. -/
def Halts (c : Code) : Prop := (Code.eval c 0).Dom

/-- The base system: a proof of "`c` halts" is a step budget `s` within which `c` halts on `0`
(checked by `Nat.Partrec.Code.evaln`); its length is `s`. -/
def haltSys : ArithProofSystem Code where
  Proof := Nat
  proves := fun s c => (Code.evaln s c 0).isSome = true
  len := fun s => s

/-- Soundness of the base system. -/
theorem haltSys_sound (s : Nat) (c : Code) (h : haltSys.proves s c) : Halts c := by
  change (Code.evaln s c 0).isSome = true at h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩

/-- `Σ₁`-completeness of the base system: every true halting statement has a proof. -/
theorem haltSys_complete (c : Code) (h : Halts c) : Thm haltSys c := by
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
  obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
  exact ⟨k, Option.isSome_iff_exists.mpr ⟨x, hk⟩⟩

/-- The diagonal template with bound `b`: on any input, program `c` diverges if it halts on `0`
within `b` steps, and returns `0` otherwise. -/
def template (b : Nat) (c : Code) (_n : Nat) : Part Nat :=
  ((cond (Code.evaln b c 0).isSome Option.none (Option.some 0) : Option Nat) : Part Nat)

/-- The template is partial recursive. -/
theorem template_partrec (b : Nat) : Partrec₂ (template b) := by
  have he : Computable (fun p : Code × Nat => (Code.evaln b p.1 0).isSome) :=
    (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair (Primrec.const b) Primrec.fst) (Primrec.const 0)))).to_comp
  have hc : Computable (fun p : Code × Nat =>
      cond (Code.evaln b p.1 0).isSome (Option.none : Option Nat) (Option.some 0)) :=
    Computable.cond he (Computable.const Option.none) (Computable.const (Option.some 0))
  exact hc.ofOption

/-- **Diagonal program (Kleene's recursion theorem):** a program `diagCode b` whose semantics is
the template applied to its own code. -/
noncomputable def diagCode (b : Nat) : Code :=
  Classical.choose (Code.fixed_point₂ (template_partrec b))

/-- The defining property of the diagonal program. -/
theorem diagCode_spec (b : Nat) : Code.eval (diagCode b) = template b (diagCode b) :=
  Classical.choose_spec (Code.fixed_point₂ (template_partrec b))

/-- The diagonal program does not halt within `b` steps. -/
theorem diagCode_slow (b : Nat) : Code.evaln b (diagCode b) 0 = Option.none := by
  cases h : Code.evaln b (diagCode b) 0 with
  | none => rfl
  | some x =>
    have hx : x ∈ Code.eval (diagCode b) 0 := Code.evaln_sound (by rw [h]; exact rfl)
    rw [diagCode_spec] at hx
    simp [template, h] at hx

/-- The diagonal program halts (in more than `b` steps). -/
theorem diagCode_halts (b : Nat) : Halts (diagCode b) := by
  show (Code.eval (diagCode b) 0).Dom
  rw [diagCode_spec]
  simp [template, diagCode_slow]

/-- Bounded provability in the base system, unfolded. -/
theorem haltSys_hasProofLe_iff (c : Code) (n : Nat) :
    HasProofLe haltSys c n ↔ ∃ s : Nat, s ≤ n ∧ (Code.evaln s c 0).isSome = true :=
  ⟨fun ⟨s, hs, hl⟩ => ⟨s, hl, hs⟩, fun ⟨s, hl, hs⟩ => ⟨s, hs, hl⟩⟩

/-- The diagonal program has no base-system proof of length at most `b`. -/
theorem diagCode_no_short (b : Nat) : ¬ HasProofLe haltSys (diagCode b) b := by
  rw [haltSys_hasProofLe_iff]
  rintro ⟨s, hl, hs⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  have := Code.evaln_mono hl hx
  rw [diagCode_slow] at this
  cases this

/-- The binary length of a natural number. -/
def bitLen (n : Nat) : Nat := Nat.log 2 n + 1

/-- **The reflection extension:** besides base proofs, a proof `(e, k)` proves the halting of the
diagonal program `diagCode b` whenever the program `e` returns `b` on input `k`; it has length
`encode e + bitLen k`. This rule expresses the soundness of `haltSys` on its diagonal programs
(the role of reflection or `Con(haltSys)` in Gödel's argument). -/
def reflSys : ArithProofSystem Code where
  Proof := Nat ⊕ (Code × Nat)
  proves := fun q c => match q with
    | Sum.inl s => haltSys.proves s c
    | Sum.inr (e, k) => ∃ b : Nat, b ∈ Code.eval e k ∧ c = diagCode b
  len := fun q => match q with
    | Sum.inl s => s
    | Sum.inr (e, k) => Encodable.encode e + bitLen k

/-- Soundness of the reflection extension. -/
theorem reflSys_sound (q : reflSys.Proof) (c : Code) (h : reflSys.proves q c) : Halts c := by
  cases q with
  | inl s => exact haltSys_sound s c h
  | inr ek =>
    obtain ⟨b, _, rfl⟩ := h
    exact diagCode_halts b

/-- The reflection extension contains the base system with the same lengths. -/
theorem reflSys_extends (s : Nat) (c : Code) :
    reflSys.proves (Sum.inl s) c ↔ haltSys.proves s c ∧ reflSys.len (Sum.inl s) = haltSys.len s :=
  ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩

/-- Running sums `f 0 + ⋯ + f k`, a monotone majorant of `f`. -/
def runSum (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k + 1 => runSum f k + f (k + 1)

/-- The running sum dominates every earlier value. -/
theorem le_runSum (f : Nat → Nat) : ∀ j k : Nat, j ≤ k → f j ≤ runSum f k := by
  intro j k hjk
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hjk with h | h
    · have := ih (by omega)
      simp only [runSum]
      omega
    · subst h
      simp only [runSum]
      omega

/-- Running sums of a computable function are computable. -/
theorem runSum_computable {f : Nat → Nat} (hf : Computable f) : Computable (runSum f) := by
  have hadd : Computable₂ (fun a b : Nat => a + b) := Primrec.nat_add.to_comp
  have hh : Computable₂ (fun (_ : Nat) (p : Nat × Nat) => p.2 + f (p.1 + 1)) :=
    (hadd.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine (Computable.nat_rec Computable.id (Computable.const (f 0)) hh).of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp only [runSum, ← ih]; rfl

/-- `2 * m ≤ 2 ^ m` for `m ≥ 1`. -/
theorem two_mul_le_two_pow {m : Nat} (hm : 1 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hm with h | h
    · have := ih (by omega)
      rw [Nat.pow_succ]
      omega
    · have : m = 0 := by omega
      subst this
      decide

/-- The reflection proofs are short infinitely often: for `k = 2 ^ m` with `m` large, the length
`encode e + bitLen k` is at most `k`. -/
theorem refl_short_often (e : Code) (N : Nat) :
    ∃ k : Nat, N ≤ k ∧ Encodable.encode e + bitLen k ≤ k := by
  let m := N + Encodable.encode e + 1
  refine ⟨2 ^ m, ?_, ?_⟩
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N)
      (Nat.le_trans (by omega) (Nat.lt_two_pow_self (n := m)).le))
  · have hlog : bitLen (2 ^ m) = m + 1 := by
      simp [bitLen, Nat.log_pow (by decide : 1 < 2)]
    rw [hlog]
    have := two_mul_le_two_pow (m := m) (by omega)
    omega

/-- The diagonal-speed-up data for the concrete pair `haltSys`, `reflSys`, with the bound given by
a program `e` computing the total function `g`. -/
noncomputable def concreteData (g : Nat → Nat) (e : Code) (he : ∀ k, Code.eval e k = Part.some (g k)) :
    DiagonalSpeedupData haltSys reflSys Halts g where
  δ := fun k => diagCode (g k)
  sound := haltSys_sound
  diag := fun k => ⟨fun _ => diagCode_no_short (g k), fun _ => diagCode_halts (g k)⟩
  complete := fun k h => haltSys_complete _ h
  short := fun k => Sum.inr (e, k)
  short_proves := fun k => ⟨g k, by rw [he]; exact Part.mem_some _, rfl⟩
  short_len := refl_short_often e

/-- A total computable function has a program computing it. -/
theorem exists_code_of_computable {g : Nat → Nat} (hg : Computable g) :
    ∃ e : Code, ∀ k, Code.eval e k = Part.some (g k) := by
  obtain ⟨e, he⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg)
  exact ⟨e, fun k => by rw [he]; rfl⟩

/-- The padded running sum `runSum (f + id)`: a computable bound dominating both `f` and the
identity. -/
def padBound (f : Nat → Nat) : Nat → Nat := runSum (fun n => f n + n)

/-- The padded bound is computable. -/
theorem padBound_computable {f : Nat → Nat} (hf : Computable f) : Computable (padBound f) :=
  runSum_computable ((Primrec.nat_add.to_comp.comp hf Computable.id : Computable fun n => f n + n))

/-- The padded bound dominates `f` on initial segments. -/
theorem le_padBound (f : Nat → Nat) : ∀ j k : Nat, j ≤ k → f j ≤ padBound f k := fun j k hjk =>
  Nat.le_trans (Nat.le_add_right _ _) (le_runSum (fun n => f n + n) j k hjk)

/-- The padded bound dominates the identity. -/
theorem self_le_padBound (f : Nat → Nat) (k : Nat) : k ≤ padBound f k :=
  Nat.le_trans (Nat.le_add_left _ _) (le_runSum (fun n => f n + n) k k (Nat.le_refl k))

/-- **Gödel's speed-up theorem, concrete and unconditional:** for every computable `f`, for every
`N` there is a halting statement `c` that is a theorem of the sound system `haltSys` and has a
proof `q` in its sound reflection extension `reflSys` such that every `haltSys`-proof of `c` is
longer than `f (len q)`; moreover `c` has no `haltSys`-proof of length at most `N`. -/
theorem concrete_godel_speedup (f : Nat → Nat) (hf : Computable f) (N : Nat) :
    ∃ (c : Code) (q : reflSys.Proof), SpeedupAt haltSys reflSys f c q ∧ Halts c ∧
      ¬ HasProofLe haltSys c N := by
  obtain ⟨e, he⟩ := exists_code_of_computable (padBound_computable hf)
  let D := concreteData (padBound f) e he
  obtain ⟨k, hk, hsp⟩ := godel_speedup D f (le_padBound f) N
  refine ⟨D.δ k, D.short k, hsp, D.true_diag k, fun hle => ?_⟩
  exact D.no_short k (hle.mono (Nat.le_trans hk (self_le_padBound f k)))

/-- **Infinitely many sped-up halting theorems:** for every computable `f`, the set of halting
statements at which `reflSys` speeds up `haltSys` by more than `f` is infinite. -/
theorem concrete_godel_speedup_infinite (f : Nat → Nat) (hf : Computable f) :
    Set.Infinite {c : Code | ∃ q : reflSys.Proof, SpeedupAt haltSys reflSys f c q} := by
  obtain ⟨e, he⟩ := exists_code_of_computable (padBound_computable hf)
  exact godel_speedup_infinite (concreteData (padBound f) e he) f (le_padBound f)
    (self_le_padBound f)

end PNP.BussLineCountAndSpeedupTheorem
