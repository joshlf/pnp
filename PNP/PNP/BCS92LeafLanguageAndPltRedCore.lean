/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bovet–Crescenzi–Silvestri (1992): Balanced Leaf Languages & Polylog-Time Reducibility Core

Foundational formalization for Daniel P. Bovet, Pierluigi Crescenzi, and Riccardo Silvestri,
*"A uniform approach to define complexity classes"*, *Theoretical Computer Science*
**104**(2):263–283, 1992 (`doi:10.1016/0304-3975(92)90125-y`).

## Architecture of This Module

1. **Bit-Index Codecs, Polynomial Clocks, and Composable Depth Expressions (`Section 1`):**
   - Binary words `Word := List Bool`, oracles `Oracle := Word → Bool`, languages
     `Lang := Word → Bool`, LSB-first `d`-bit word-index bijection `natToBits` / `bitsToNat`,
     and random-access word oracle `wordOracle d w`.
   - Concrete polynomial bounds `PolyBound` (`coeff * n ^ deg + const`), closed under sum,
     product, composition, and dominated asymptotically by `2 ^ d` (`exp_dominates_poly_scaled`).
   - Countable, composition-closed polynomial depth expressions `DepthExpr` (`const`, `var`,
     `add`, `mul`, `patch`, `comp`) with explicit polynomial upper bounds.
2. **Concrete Clocked Syntactic Oracle Program Machine (`Section 2`):**
   - Countable structured AST `OracleProg` with explicit charged step fuel, unary word ops
     (`UnOp`: `cons`, `tail`, `headBit`, `isNil`), charged binary word ops (`BinOp`: `append`,
     `eqWord`), bounded iteration `iter`, subroutine call `subCall`, and stack-scoped oracle
     handler substitution `substOracle`.
   - Six structural invariants proved by well-founded induction: fuel and query-count charging
     (`eval_queries_add_rem_le`), exact query-trace locality (`eval_eq_of_oracle_agree`), exact
     additive fuel monotonicity (`eval_mono_fuel`), charged output/query length bounds
     (`eval_val_length_le`, `eval_queries_length_le_bound`), and the universal oracle-substitution
     theorem (`eval_substOracle_eq`).
   - Constructive `Encodable` / `Countable` instances for `PolyBound`, `DepthExpr`, `OracleProg`,
     and `LeafTreeOracleProg`.
3. **Verified Zero-Query `OracleProg` Subroutines (`Section 3`):**
   - Verified zero-query polynomial-time subroutines for Boolean negation (`progBoolNot`), unary
     length projection (`progToUnary`), word length equality (`progEqLen`), all-false check
     (`progAllFalseCore`), and `DepthExpr` unary compilation (`progCompileUnaryDepth`).
4. **Balanced Computation-Tree Oracle Machines, `LeafSym3`, and `LeafP` (`Section 4`):**
   - Concrete polynomial-time balanced computation-tree oracle machines (`LeafTreeOracleProg`),
     leaf-word evaluation `leafString M O x` of exact length `2 ^ (M.depthExpr.eval x.length)`,
     promise and total leaf languages (`LeafLangPair`, `LeafLangPair.ofTotal`), 3-symbol leaf
     alphabet encoding (`LeafSym3`), and balanced leaf-language classes `LeafP` / `BalancedLeafP`.
5. **Exact Relativized Characterizations of Standard Complexity Classes (`Section 5`):**
   - Concrete leaf languages `L_NP`, `L_coNP`, `L_ParityP`, `L_PP`, `L_US`, `L_UP`, `L_BPP` and
     exact relativized class equalities for every oracle `O` (`bcs92_standard_class_characterizations`):
     `LeafP L_NP O = NP^O`, `LeafP L_coNP O = co-NP^O`, `LeafP L_ParityP O = ⊕P^O`,
     `LeafP L_PP O = PP^O`, `LeafP L_US O = US^O`, `LeafP L_UP O = UP^O`, `LeafP L_BPP O = BPP^O`.
6. **Polylog-Time Bit-String Reducibility (`Section 6`):**
   - Concrete polylog-time bit-indexed reductions `PltReduction` and `PltRed A B` (`≤_m^{plt}`),
     where each output bit of a `2 ^ outDepth(d)`-bit string is computed in `poly(d) = poly(log₂ |w|)`
     steps and queries on a `2 ^ d`-bit input `w`.
   - Reflexivity (`pltRed_refl`), transitivity (`pltRed_trans`), and exact closure under
     polylog-time composition (`PltReduction.comp`).
-/

set_option autoImplicit false

namespace PNP.BCS92

/-! ## Section 1: Words, Bit-Index Codecs, Polynomial Bounds, and Depth Expressions -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle is a total Boolean predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- The canonical unary word `1^n` of length `n`. -/
def unaryWord (n : Nat) : Word := List.replicate n true

/-- Length of `unaryWord n`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n :=
  List.length_replicate

/-- LSB-first `d`-bit binary representation of a natural number `i`. -/
def natToBits : Nat → Nat → Word
  | 0, _ => []
  | d + 1, i => (i % 2 == 1) :: natToBits d (i / 2)

/-- Decode an LSB-first binary word into its natural-number value. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `natToBits d i` always has exact length `d`. -/
@[simp] theorem natToBits_length (d i : Nat) : (natToBits d i).length = d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp [natToBits, ih]

/-- `bitsToNat w` is strictly below `2 ^ w.length`. -/
theorem bitsToNat_lt (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Round-trip modulo `2 ^ d`: `bitsToNat (natToBits d i) = i % 2 ^ d`. -/
theorem bitsToNat_natToBits_mod (d i : Nat) : bitsToNat (natToBits d i) = i % 2 ^ d := by
  induction d generalizing i with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ d ih =>
      simp only [natToBits, bitsToNat, ih]
      have h1 : i = 2 * (i / 2) + i % 2 := (Nat.div_add_mod i 2).symm
      have h2 : i / 2 = 2 ^ d * ((i / 2) / 2 ^ d) + (i / 2) % 2 ^ d :=
        (Nat.div_add_mod (i / 2) (2 ^ d)).symm
      have hlt : i % 2 + 2 * ((i / 2) % 2 ^ d) < 2 ^ (d + 1) := by
        have ha : i % 2 < 2 := Nat.mod_lt i (by omega)
        have hb : (i / 2) % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
        rw [Nat.pow_succ']; omega
      have heq : i = (i % 2 + 2 * ((i / 2) % 2 ^ d)) + 2 ^ (d + 1) * ((i / 2) / 2 ^ d) := by
        rw [Nat.pow_succ']
        have h3 : 2 * (2 ^ d * ((i / 2) / 2 ^ d)) = 2 * 2 ^ d * ((i / 2) / 2 ^ d) :=
          (Nat.mul_assoc _ _ _).symm
        omega
      have hmod : i % 2 ^ (d + 1) = i % 2 + 2 * ((i / 2) % 2 ^ d) := by
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h, hmod]

/-- Exact round-trip for `i < 2 ^ d`: `bitsToNat (natToBits d i) = i`. -/
theorem bitsToNat_natToBits {d i : Nat} (hi : i < 2 ^ d) :
    bitsToNat (natToBits d i) = i := by
  rw [bitsToNat_natToBits_mod, Nat.mod_eq_of_lt hi]

/-- Exact left inverse: `natToBits w.length (bitsToNat w) = w`. -/
theorem natToBits_bitsToNat (w : Word) : natToBits w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, natToBits, bitsToNat]
      have hbit : (((if b then 1 else 0) + 2 * bitsToNat bs) % 2 == 1) = b := by
        cases b <;> simp [Nat.add_mul_mod_self_left]
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs := by
        cases b
        · simp
        · simp; omega
      rw [hbit, hdiv, ih]

/-- Injectivity of `natToBits d` on `{0, ..., 2 ^ d - 1}`. -/
theorem natToBits_inj {d i j : Nat} (hi : i < 2 ^ d) (hj : j < 2 ^ d)
    (h : natToBits d i = natToBits d j) : i = j := by
  have h1 := congrArg bitsToNat h
  rw [bitsToNat_natToBits hi, bitsToNat_natToBits hj] at h1
  exact h1

/-- Random-access oracle interface to a `2 ^ d`-bit string `w`: queries of length `d` return
`w[bitsToNat q]`, and queries of any other length return `false`. -/
def wordOracle (d : Nat) (w : Word) : Oracle :=
  fun q => if q.length = d then (w[bitsToNat q]?).getD false else false

/-- `wordOracle d w` on a canonical `d`-bit index `natToBits d i` (`i < 2 ^ d`, `i < w.length`)
returns `w[i]`. -/
theorem wordOracle_natToBits {d i : Nat} {w : Word} (hi : i < 2 ^ d) (hw : i < w.length) :
    wordOracle d w (natToBits d i) = w[i] := by
  simp [wordOracle, natToBits_length, bitsToNat_natToBits hi, hw]

/-- Explicit polynomial bound `n ↦ coeff * n ^ deg + const`. -/
structure PolyBound where
  coeff : Nat -- Leading polynomial coefficient.
  deg : Nat -- Polynomial degree.
  const : Nat -- Additive constant term.
  deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at `n`: `coeff * n ^ deg + const`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * n ^ p.deg + p.const

/-- Constant polynomial `c`. -/
def PolyBound.ofConst (c : Nat) : PolyBound := ⟨0, 0, c⟩

/-- Identity polynomial `n`. -/
def PolyBound.id : PolyBound := ⟨1, 1, 0⟩

/-- Linear polynomial `a * n + b`. -/
def PolyBound.linear (a b : Nat) : PolyBound := ⟨a, 1, b⟩

/-- Add a constant `k` to a `PolyBound`. -/
def PolyBound.addConst (p : PolyBound) (k : Nat) : PolyBound :=
  ⟨p.coeff, p.deg, p.const + k⟩

/-- Scale a `PolyBound` by a constant factor `k`. -/
def PolyBound.scale (k : Nat) (p : PolyBound) : PolyBound :=
  ⟨k * p.coeff, p.deg, k * p.const⟩

/-- Sum-dominating polynomial bound: `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg, p.coeff + q.coeff + p.const + q.const⟩

/-- Product-dominating polynomial bound: `p.eval n * q.eval n ≤ (p.mul q).eval n`. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨(p.coeff + p.const) * (q.coeff + q.const), p.deg + q.deg,
    (p.coeff + p.const) * (q.coeff + q.const)⟩

/-- Composition-dominating polynomial bound: `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + q.const) ^ p.deg, p.deg * q.deg,
    p.coeff * (q.coeff + q.const) ^ p.deg + p.const⟩

/-- Monotonicity of `PolyBound.eval`. -/
theorem PolyBound.eval_mono (p : PolyBound) {m n : Nat} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  unfold PolyBound.eval
  exact Nat.add_le_add_right (Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left h p.deg)) p.const

/-- `PolyBound.eval` of `ofConst`. -/
@[simp] theorem PolyBound.eval_ofConst (c n : Nat) : (PolyBound.ofConst c).eval n = c := by
  simp [PolyBound.ofConst, PolyBound.eval]

/-- `PolyBound.eval` of `addConst`. -/
@[simp] theorem PolyBound.eval_addConst (p : PolyBound) (k n : Nat) :
    (p.addConst k).eval n = p.eval n + k := by
  simp [PolyBound.addConst, PolyBound.eval]; omega

/-- `PolyBound.eval` of `scale`. -/
@[simp] theorem PolyBound.eval_scale (k : Nat) (p : PolyBound) (n : Nat) :
    (p.scale k).eval n = k * p.eval n := by
  simp [PolyBound.scale, PolyBound.eval, Nat.mul_add, Nat.mul_assoc]

/-- `PolyBound.add` dominates pointwise sum. -/
theorem PolyBound.le_eval_add (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  dsimp only
  cases n with
  | zero =>
      have hp0 : 0 ^ p.deg ≤ 1 := by cases p.deg <;> simp
      have hq0 : 0 ^ q.deg ≤ 1 := by cases q.deg <;> simp
      have hp : p.coeff * 0 ^ p.deg ≤ p.coeff := by simpa using Nat.mul_le_mul_left p.coeff hp0
      have hq : q.coeff * 0 ^ q.deg ≤ q.coeff := by simpa using Nat.mul_le_mul_left q.coeff hq0
      omega
  | succ m =>
      have h1 : (m + 1) ^ p.deg ≤ (m + 1) ^ max p.deg q.deg :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left _ _)
      have h2 : (m + 1) ^ q.deg ≤ (m + 1) ^ max p.deg q.deg :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_right _ _)
      have hm1 := Nat.mul_le_mul_left p.coeff h1
      have hm2 := Nat.mul_le_mul_left q.coeff h2
      rw [Nat.add_mul]
      omega

/-- `PolyBound.mul` dominates pointwise product. -/
theorem PolyBound.le_eval_mul (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  unfold PolyBound.mul PolyBound.eval
  dsimp only
  cases n with
  | zero =>
      have hp0 : 0 ^ p.deg ≤ 1 := by cases p.deg <;> simp
      have hq0 : 0 ^ q.deg ≤ 1 := by cases q.deg <;> simp
      have hp : p.coeff * 0 ^ p.deg + p.const ≤ p.coeff + p.const := by
        have := Nat.mul_le_mul_left p.coeff hp0; simp at this; omega
      have hq : q.coeff * 0 ^ q.deg + q.const ≤ q.coeff + q.const := by
        have := Nat.mul_le_mul_left q.coeff hq0; simp at this; omega
      have hmul := Nat.mul_le_mul hp hq
      omega
  | succ m =>
      have hp1 : 1 ≤ (m + 1) ^ p.deg := Nat.one_le_pow _ _ (Nat.succ_pos m)
      have hq1 : 1 ≤ (m + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos m)
      have hp : p.coeff * (m + 1) ^ p.deg + p.const ≤ (p.coeff + p.const) * (m + 1) ^ p.deg := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left p.const hp1) _
      have hq : q.coeff * (m + 1) ^ q.deg + q.const ≤ (q.coeff + q.const) * (m + 1) ^ q.deg := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left q.const hq1) _
      have hmul := Nat.mul_le_mul hp hq
      have hre : ((p.coeff + p.const) * (m + 1) ^ p.deg) *
          ((q.coeff + q.const) * (m + 1) ^ q.deg) =
          (p.coeff + p.const) * (q.coeff + q.const) * (m + 1) ^ (p.deg + q.deg) := by
        simp only [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm]
      rw [hre] at hmul
      omega

/-- `PolyBound.comp` dominates pointwise composition `p.eval (q.eval n)`. -/
theorem PolyBound.le_eval_comp (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.comp PolyBound.eval
  dsimp only
  cases n with
  | zero =>
      have hq0 : 0 ^ q.deg ≤ 1 := by cases q.deg <;> simp
      have hq : q.coeff * 0 ^ q.deg + q.const ≤ q.coeff + q.const := by
        have := Nat.mul_le_mul_left q.coeff hq0; simp at this; omega
      have hpow : (q.coeff * 0 ^ q.deg + q.const) ^ p.deg ≤ (q.coeff + q.const) ^ p.deg :=
        Nat.pow_le_pow_left hq p.deg
      have hmul := Nat.mul_le_mul_left p.coeff hpow
      omega
  | succ m =>
      have h1 : 1 ≤ (m + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos m)
      have hq : q.coeff * (m + 1) ^ q.deg + q.const ≤ (q.coeff + q.const) * (m + 1) ^ q.deg := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left q.const h1) _
      have hpow : (q.coeff * (m + 1) ^ q.deg + q.const) ^ p.deg ≤
          ((q.coeff + q.const) * (m + 1) ^ q.deg) ^ p.deg :=
        Nat.pow_le_pow_left hq p.deg
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q.deg p.deg] at hpow
      have hmul : p.coeff * (q.coeff * (m + 1) ^ q.deg + q.const) ^ p.deg ≤
          p.coeff * (q.coeff + q.const) ^ p.deg * (m + 1) ^ (p.deg * q.deg) := by
        calc _ ≤ p.coeff * ((q.coeff + q.const) ^ p.deg * (m + 1) ^ (p.deg * q.deg)) :=
              Nat.mul_le_mul_left p.coeff hpow
          _ = _ := (Nat.mul_assoc _ _ _).symm
      omega

-- Helper: for `4 * k ≤ M`, `(M + 2) ^ k ≤ 2 * M ^ k`.
private theorem pow_add_two_le_two_mul_pow (k M : Nat) (hM : 4 * k ≤ M) :
    (M + 2) ^ k ≤ 2 * M ^ k := by
  have hinv : ∀ j : Nat, 4 * j ≤ M → (M + 2) ^ j * (M - 2 * j) ≤ M ^ (j + 1) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hmul : (M + 2) * (M - 2 * (j + 1)) ≤ M * (M - 2 * j) := by
          have hd : M - 2 * (j + 1) + 2 = M - 2 * j := by omega
          calc (M + 2) * (M - 2 * (j + 1))
              = M * (M - 2 * (j + 1)) + 2 * (M - 2 * (j + 1)) := Nat.add_mul _ _ _
            _ ≤ M * (M - 2 * (j + 1)) + 2 * M :=
                Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _
            _ = M * (M - 2 * (j + 1) + 2) := by rw [Nat.mul_comm 2 M, ← Nat.mul_add]
            _ = M * (M - 2 * j) := by rw [hd]
        calc (M + 2) ^ (j + 1) * (M - 2 * (j + 1))
            = (M + 2) ^ j * ((M + 2) * (M - 2 * (j + 1))) := by
                rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ (M + 2) ^ j * (M * (M - 2 * j)) := Nat.mul_le_mul_left _ hmul
          _ = M * ((M + 2) ^ j * (M - 2 * j)) := Nat.mul_left_comm _ _ _
          _ ≤ M * M ^ (j + 1) := Nat.mul_le_mul_left _ hprev
          _ = M ^ (j + 1) * M := Nat.mul_comm _ _
          _ = M ^ (j + 2) := (Nat.pow_succ _ _).symm
  cases M with
  | zero =>
      have hk : k = 0 := by omega
      subst hk; simp
  | succ m =>
      have h1 := hinv k hM
      have h2 : m + 1 ≤ 2 * (m + 1 - 2 * k) := by omega
      have h3 : (m + 1 + 2) ^ k * (m + 1) ≤ 2 * (m + 1) ^ k * (m + 1) := by
        calc (m + 1 + 2) ^ k * (m + 1)
            ≤ (m + 1 + 2) ^ k * (2 * (m + 1 - 2 * k)) := Nat.mul_le_mul_left _ h2
          _ = 2 * ((m + 1 + 2) ^ k * (m + 1 - 2 * k)) := Nat.mul_left_comm _ _ _
          _ ≤ 2 * (m + 1) ^ (k + 1) := Nat.mul_le_mul_left 2 h1
          _ = 2 * (m + 1) ^ k * (m + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos m)

/-- Exponential `2 ^ d` strictly dominates any polynomial `p.eval d` for all sufficiently large `d`. -/
theorem exp_dominates_poly (p : PolyBound) : ∃ d₀ : Nat, ∀ d : Nat, d₀ ≤ d → p.eval d < 2 ^ d := by
  let dBase := 4 * p.deg
  let T := (p.coeff + 1) * (dBase + 1) ^ p.deg + p.const + 1
  refine ⟨dBase + 2 * T + 2, fun d hd => ?_⟩
  have hstep : ∀ t : Nat, (dBase + 2 * t) ^ p.deg ≤ 2 ^ t * (dBase + 1) ^ p.deg := by
    intro t
    induction t with
    | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.one_mul]
        exact Nat.pow_le_pow_left (Nat.le_succ _) p.deg
    | succ t ih =>
        have hr : (dBase + 2 * t + 2) ^ p.deg ≤ 2 * (dBase + 2 * t) ^ p.deg :=
          pow_add_two_le_two_mul_pow p.deg (dBase + 2 * t) (by omega)
        calc (dBase + 2 * (t + 1)) ^ p.deg
            = (dBase + 2 * t + 2) ^ p.deg := by congr 1
          _ ≤ 2 * (dBase + 2 * t) ^ p.deg := hr
          _ ≤ 2 * (2 ^ t * (dBase + 1) ^ p.deg) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (t + 1) * (dBase + 1) ^ p.deg := by rw [Nat.pow_succ]; ring
  set s := d - dBase
  set t := (s + 1) / 2
  have hdle : d ≤ dBase + 2 * t := by omega
  have htge : T + 1 ≤ t := by omega
  have h2tle : 2 * t - 1 ≤ d := by omega
  have hpow_d : d ^ p.deg ≤ 2 ^ t * (dBase + 1) ^ p.deg :=
    le_trans (Nat.pow_le_pow_left hdle p.deg) (hstep t)
  have h2tpos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  have heval : p.eval d < T * 2 ^ t := by
    unfold PolyBound.eval
    have hmul : p.coeff * d ^ p.deg ≤ p.coeff * (2 ^ t * (dBase + 1) ^ p.deg) :=
      Nat.mul_le_mul_left p.coeff hpow_d
    have hre : p.coeff * (2 ^ t * (dBase + 1) ^ p.deg) = (p.coeff * (dBase + 1) ^ p.deg) * 2 ^ t := by
      rw [Nat.mul_comm (2 ^ t) _, ← Nat.mul_assoc]
    have hT : (p.coeff * (dBase + 1) ^ p.deg) + p.const < T := by
      dsimp only [T]
      have h1 : 1 ≤ (dBase + 1) ^ p.deg := Nat.one_le_pow _ _ (Nat.succ_pos dBase)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hc : p.const ≤ p.const * 2 ^ t := by simpa using Nat.mul_le_mul_left p.const h2tpos
    calc p.coeff * d ^ p.deg + p.const
        ≤ (p.coeff * (dBase + 1) ^ p.deg) * 2 ^ t + p.const * 2 ^ t := by omega
      _ = ((p.coeff * (dBase + 1) ^ p.deg) + p.const) * 2 ^ t := (Nat.add_mul _ _ _).symm
      _ < T * 2 ^ t := Nat.mul_lt_mul_of_pos_right hT h2tpos
  have hTpow : T ≤ 2 ^ (t - 1) :=
    le_trans (by omega : T ≤ t - 1) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hfin : T * 2 ^ t ≤ 2 ^ d := by
    calc T * 2 ^ t ≤ 2 ^ (t - 1) * 2 ^ t := Nat.mul_le_mul_right _ hTpow
      _ = 2 ^ (t - 1 + t) := (Nat.pow_add 2 (t - 1) t).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Scaled exponential dominance: for every polynomial `p` and scale `k`, there exists `d₀` such
that `k * p.eval d + k < 2 ^ d` for all `d ≥ d₀`. -/
theorem exp_dominates_poly_scaled (p : PolyBound) (k : Nat) :
    ∃ d₀ : Nat, ∀ d : Nat, d₀ ≤ d → k * p.eval d + k < 2 ^ d := by
  obtain ⟨d₀, hd₀⟩ := exp_dominates_poly ((p.scale k).addConst k)
  refine ⟨d₀, fun d hd => ?_⟩
  simpa using hd₀ d hd

/-- Countable, composition-closed syntax for polynomially bounded tree-depth functions `Nat → Nat`. -/
inductive DepthExpr where
  | const (c : Nat) -- Constant depth `c`.
  | var -- Linear identity depth `n ↦ n`.
  | add (a b : DepthExpr) -- Pointwise sum `a(n) + b(n)`.
  | mul (a b : DepthExpr) -- Pointwise product `a(n) * b(n)`.
  | patch (tbl : List Nat) (rest : DepthExpr) -- Finite-prefix override at `n < tbl.length`.
  | comp (outer inner : DepthExpr) -- Exact functional composition `outer(inner(n))`.
  deriving DecidableEq, Repr

/-- Evaluate a `DepthExpr` at input length `n`. -/
def DepthExpr.eval : DepthExpr → Nat → Nat
  | .const c, _ => c
  | .var, n => n
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n
  | .patch tbl rest, n => (tbl[n]?).getD (rest.eval n)
  | .comp outer inner, n => outer.eval (inner.eval n)

/-- Maximum entry of a finite `List Nat` (returns `0` on `[]`). -/
def listNatMax : List Nat → Nat
  | [] => 0
  | a :: as => max a (listNatMax as)

/-- Every element of `xs` is bounded by `listNatMax xs`. -/
theorem le_listNatMax {xs : List Nat} {a : Nat} (h : a ∈ xs) : a ≤ listNatMax xs := by
  induction xs with
  | nil => cases h
  | cons b bs ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)

/-- Explicit polynomial upper bound for any `DepthExpr`. -/
def DepthExpr.polyUpperBound : DepthExpr → PolyBound
  | .const c => PolyBound.ofConst c
  | .var => PolyBound.id
  | .add a b => a.polyUpperBound.add b.polyUpperBound
  | .mul a b => a.polyUpperBound.mul b.polyUpperBound
  | .patch tbl rest => rest.polyUpperBound.addConst (listNatMax tbl)
  | .comp outer inner => outer.polyUpperBound.comp inner.polyUpperBound

/-- Every `DepthExpr` is dominated pointwise by its explicit `PolyBound`. -/
theorem DepthExpr.eval_le_polyUpperBound (d : DepthExpr) (n : Nat) :
    d.eval n ≤ d.polyUpperBound.eval n := by
  induction d generalizing n with
  | const c => simp [DepthExpr.eval, DepthExpr.polyUpperBound]
  | var => simp [DepthExpr.eval, DepthExpr.polyUpperBound, PolyBound.id, PolyBound.eval]
  | add a b iha ihb =>
      exact le_trans (Nat.add_le_add (iha n) (ihb n)) (PolyBound.le_eval_add _ _ n)
  | mul a b iha ihb =>
      exact le_trans (Nat.mul_le_mul (iha n) (ihb n)) (PolyBound.le_eval_mul _ _ n)
  | patch tbl rest ihr =>
      simp only [DepthExpr.eval, DepthExpr.polyUpperBound, PolyBound.eval_addConst]
      cases h : tbl[n]? with
      | none =>
          simp only [Option.getD_none]
          exact le_trans (ihr n) (Nat.le_add_right _ _)
      | some v =>
          simp only [Option.getD_some]
          have hmem : v ∈ tbl := List.mem_of_getElem? h
          exact le_trans (le_listNatMax hmem) (Nat.le_add_left _ _)
  | comp outer inner iho ihi =>
      simp only [DepthExpr.eval, DepthExpr.polyUpperBound]
      exact le_trans (iho (inner.eval n))
        (le_trans (outer.polyUpperBound.eval_mono (ihi n)) (PolyBound.le_eval_comp _ _ n))

/-! ## Section 2: Concrete Clocked Syntactic Oracle Program Machine (`OracleProg`) -/

/-- Elementary `O(1)` unary bit-word operations. -/
inductive UnOp where
  | cons (b : Bool) -- Prepend bit `b` to the word.
  | tail -- Drop the leading bit (`[]` on empty).
  | headBit -- Extract `[head]` (default `[false]` on empty).
  | isNil -- Test emptiness (`[true]` iff `[]`).
  deriving DecidableEq, Repr

/-- Semantics of a unary bit-word operation. -/
def UnOp.apply : UnOp → Word → Word
  | .cons b, w => b :: w
  | .tail, w => w.tail
  | .headBit, w => [w.head?.getD false]
  | .isNil, w => [w.isEmpty]

/-- Every unary operation increases word length by at most `1`. -/
theorem UnOp.apply_length_le (op : UnOp) (w : Word) : (op.apply w).length ≤ w.length + 1 := by
  cases op with
  | cons b => simp [UnOp.apply]
  | tail => cases w <;> simp [UnOp.apply]; omega
  | headBit => simp [UnOp.apply]
  | isNil => simp [UnOp.apply]

/-- Elementary binary bit-word operations charged `|v₁| + 1` steps. -/
inductive BinOp where
  | append -- Concatenate `v₁ ++ v₂`.
  | eqWord -- Exact word equality test `[decide (v₁ = v₂)]`.
  deriving DecidableEq, Repr

/-- Semantics of a binary bit-word operation. -/
def BinOp.apply : BinOp → Word → Word → Word
  | .append, v₁, v₂ => v₁ ++ v₂
  | .eqWord, v₁, v₂ => [decide (v₁ = v₂)]

/-- Every binary operation produces a word of length at most `v₁.length + v₂.length + 1`. -/
theorem BinOp.apply_length_le (op : BinOp) (v₁ v₂ : Word) :
    (op.apply v₁ v₂).length ≤ v₁.length + v₂.length + 1 := by
  cases op with
  | append => simp [BinOp.apply]
  | eqWord => simp [BinOp.apply]

/-- Concrete, countable, step-counted deterministic oracle program AST operating on binary words,
with charged word-length operations, bounded iteration, subroutine calls, and stack-scoped oracle
handler substitution (`substOracle`). -/
inductive OracleProg where
  | var (k : Nat) -- De Bruijn variable `k` (`[]` if out of range).
  | inputX -- Primary input word `x`.
  | inputIdx -- Path/leaf index word `idx`.
  | constWord (w : Word) -- Literal word `w` (charged `w.length + 1` steps).
  | unOp (op : UnOp) (e : OracleProg) -- `O(1)` unary op (`cons`, `tail`, `headBit`, `isNil`).
  | binOp (op : BinOp) (e₁ e₂ : OracleProg) -- Binary op (`append`, `eqWord`; `|e₁| + 1` steps).
  | ite (c t f : OracleProg) -- Conditional branch on the leading bit of `c`.
  | letIn (e body : OracleProg) -- Bind `e` as variable `0` inside `body`.
  | iter (bound init step : OracleProg) -- Bounded `|bound|`-step loop over accumulator.
  | query (q : OracleProg) -- Query active oracle or top handler on `q`, returning `[bit]`.
  | subCall (sub argX argIdx : OracleProg) -- Subroutine call with fresh env on `(argX, argIdx)`.
  | substOracle (body handler : OracleProg) -- Run `body` with `(handler, x, idx, env)` on stack.
  deriving DecidableEq, Repr

/-- Convenience constructor for prepending a bit `b`. -/
abbrev OracleProg.cons (b : Bool) (e : OracleProg) : OracleProg := .unOp (.cons b) e

/-- Convenience constructor for `List.tail`. -/
abbrev OracleProg.tail (e : OracleProg) : OracleProg := .unOp .tail e

/-- Convenience constructor for `[head]`. -/
abbrev OracleProg.headBit (e : OracleProg) : OracleProg := .unOp .headBit e

/-- Convenience constructor for emptiness check. -/
abbrev OracleProg.isNil (e : OracleProg) : OracleProg := .unOp .isNil e

/-- Convenience constructor for word concatenation. -/
abbrev OracleProg.append (e₁ e₂ : OracleProg) : OracleProg := .binOp .append e₁ e₂

/-- Convenience constructor for word equality test. -/
abbrev OracleProg.eqWord (e₁ e₂ : OracleProg) : OracleProg := .binOp .eqWord e₁ e₂

/-- Result of clocked `OracleProg` evaluation: optional output word (`none` on timeout),
remaining fuel, and chronological list of external oracle queries issued. -/
structure EvalRes where
  val : Option Word -- Output word, or `none` if the fuel clock expired.
  rem : Nat -- Remaining step budget after evaluation.
  queries : List Word -- Chronological list of queries made to the external oracle `O`.
  deriving DecidableEq, Repr

/-- Captured closure frame for `substOracle`: `(handler, savedX, savedIdx, savedEnv)`. -/
abbrev HandlerFrame := OracleProg × Word × Word × List Word

mutual
  /-- Fueled operational semantics of `OracleProg` relative to external oracle `O`, inputs `(x, idx)`,
  local environment `env`, oracle handler stack `hs`, and step budget `fuel`. -/
  def eval (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
      (hs : List HandlerFrame) (fuel : Nat) : EvalRes :=
    match fuel with
    | 0 => ⟨none, 0, []⟩
    | fuel + 1 =>
        match p with
        | .var k => ⟨some (env.getD k []), fuel, []⟩
        | .inputX => ⟨some x, fuel, []⟩
        | .inputIdx => ⟨some idx, fuel, []⟩
        | .constWord w =>
            if w.length ≤ fuel then ⟨some w, fuel - w.length, []⟩ else ⟨none, 0, []⟩
        | .unOp op e =>
            let r := eval e O x idx env hs fuel
            ⟨r.val.map op.apply, r.rem, r.queries⟩
        | .binOp op e₁ e₂ =>
            let r₁ := eval e₁ O x idx env hs fuel
            match r₁.val with
            | none => ⟨none, r₁.rem, r₁.queries⟩
            | some v₁ =>
                let r₂ := eval e₂ O x idx env hs (min r₁.rem fuel)
                match r₂.val with
                | none => ⟨none, r₂.rem, r₁.queries ++ r₂.queries⟩
                | some v₂ =>
                    if v₁.length ≤ r₂.rem then
                      ⟨some (op.apply v₁ v₂), r₂.rem - v₁.length, r₁.queries ++ r₂.queries⟩
                    else ⟨none, 0, r₁.queries ++ r₂.queries⟩
        | .ite c t f =>
            let rc := eval c O x idx env hs fuel
            match rc.val with
            | none => ⟨none, rc.rem, rc.queries⟩
            | some vc =>
                let rb := eval (if vc.head?.getD false then t else f) O x idx env hs
                  (min rc.rem fuel)
                ⟨rb.val, rb.rem, rc.queries ++ rb.queries⟩
        | .letIn e body =>
            let re := eval e O x idx env hs fuel
            match re.val with
            | none => ⟨none, re.rem, re.queries⟩
            | some ve =>
                let rb := eval body O x idx (ve :: env) hs (min re.rem fuel)
                ⟨rb.val, rb.rem, re.queries ++ rb.queries⟩
        | .iter bound init step =>
            let rb := eval bound O x idx env hs fuel
            match rb.val with
            | none => ⟨none, rb.rem, rb.queries⟩
            | some vb =>
                let ri := eval init O x idx env hs (min rb.rem fuel)
                match ri.val with
                | none => ⟨none, ri.rem, rb.queries ++ ri.queries⟩
                | some vi =>
                    let rl := evalIter step O x idx env hs vb.length vi (min ri.rem fuel)
                    ⟨rl.val, rl.rem, rb.queries ++ ri.queries ++ rl.queries⟩
        | .query q =>
            let rq := eval q O x idx env hs fuel
            match rq.val with
            | none => ⟨none, rq.rem, rq.queries⟩
            | some vq =>
                match hs with
                | [] => ⟨some [O vq], rq.rem, rq.queries ++ [vq]⟩
                | (h, hx, hidx, henv) :: rest =>
                    let rh := eval h O hx vq (hidx :: henv) rest (min rq.rem fuel)
                    ⟨rh.val.map (fun v => [v.head?.getD false]), rh.rem, rq.queries ++ rh.queries⟩
        | .subCall sub argX argIdx =>
            let rx := eval argX O x idx env hs fuel
            match rx.val with
            | none => ⟨none, rx.rem, rx.queries⟩
            | some vx =>
                let ri := eval argIdx O x idx env hs (min rx.rem fuel)
                match ri.val with
                | none => ⟨none, ri.rem, rx.queries ++ ri.queries⟩
                | some vi =>
                    let rs := eval sub O vx vi [] hs (min ri.rem fuel)
                    ⟨rs.val, rs.rem, rx.queries ++ ri.queries ++ rs.queries⟩
        | .substOracle body handler =>
            eval body O x idx env ((handler, x, idx, env) :: hs) fuel
  termination_by (fuel, 0)
  decreasing_by all_goals (simp_wf; exact Prod.Lex.left _ _ (by omega))

  /-- Fueled iteration helper for `OracleProg.iter`, executing `step` `k` times on accumulator `acc`. -/
  def evalIter (step : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
      (hs : List HandlerFrame) (k : Nat) (acc : Word) (rem : Nat) : EvalRes :=
    match k with
    | 0 => ⟨some acc, rem, []⟩
    | k + 1 =>
        let r := eval step O x idx (acc :: env) hs rem
        match r.val with
        | none => ⟨none, r.rem, r.queries⟩
        | some acc' =>
            let rest := evalIter step O x idx env hs k acc' (min r.rem rem)
            ⟨rest.val, rest.rem, r.queries ++ rest.queries⟩
  termination_by (rem, k + 1)
  decreasing_by
    · simp_wf; exact Prod.Lex.right _ (by omega)
    · simp_wf
      by_cases h : min r.rem rem < rem
      · exact Prod.Lex.left _ _ h
      · have heq : min r.rem rem = rem := by omega
        rw [heq]; exact Prod.Lex.right _ (by omega)
end

-- Combined fuel & query-count invariant proved by induction on fuel bound `N`.
private theorem eval_queries_add_rem_le_aux :
    ∀ (N : Nat),
      (∀ (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
         (fuel : Nat), fuel ≤ N →
         (eval p O x idx env hs fuel).queries.length + (eval p O x idx env hs fuel).rem ≤ fuel) ∧
      (∀ (step : OracleProg) (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
         (k : Nat) (acc : Word) (rem : Nat), rem ≤ N →
         (evalIter step O x idx env hs k acc rem).queries.length +
           (evalIter step O x idx env hs k acc rem).rem ≤ rem) := by
  intro N
  induction N with
  | zero =>
      refine ⟨fun p O x idx env hs fuel hf => ?_, fun step O x idx env hs k acc rem hr => ?_⟩
      · cases fuel with | zero => simp [eval] | succ _ => omega
      · have : rem = 0 := by omega
        subst this; cases k <;> simp [evalIter, eval]
  | succ N ih =>
      have hev : ∀ p O x idx env hs (fuel : Nat), fuel ≤ N + 1 →
          (eval p O x idx env hs fuel).queries.length + (eval p O x idx env hs fuel).rem ≤ fuel := by
        intro p O x idx env hs fuel hfuel
        cases fuel with
        | zero => simp [eval]
        | succ f =>
            have hf : f ≤ N := by omega
            cases p with
            | var _ | inputX | inputIdx => simp [eval]
            | constWord w => simp only [eval]; split_ifs <;> simp; omega
            | unOp _ e => have h1 := ih.1 e O x idx env hs f hf; simp only [eval]; omega
            | binOp _ e₁ e₂ =>
                have h1 := ih.1 e₁ O x idx env hs f hf; simp only [eval]
                cases (eval e₁ O x idx env hs f).val with
                | none => simp; omega
                | some _ =>
                    have h2 := ih.1 e₂ O x idx env hs _
                      (le_trans (Nat.min_le_right (eval e₁ O x idx env hs f).rem f) hf)
                    cases (eval e₂ O x idx env hs (min (eval e₁ O x idx env hs f).rem f)).val with
                    | none => simp only [List.length_append]; omega
                    | some _ => dsimp only; split_ifs <;> (simp only [List.length_append]; omega)
            | ite c t fbr =>
                have h1 := ih.1 c O x idx env hs f hf; simp only [eval]
                cases hvc : (eval c O x idx env hs f).val with
                | none => simp; omega
                | some vc =>
                    have h2 := ih.1 (if vc.head?.getD false then t else fbr) O x idx env hs _
                      (le_trans (Nat.min_le_right (eval c O x idx env hs f).rem f) hf)
                    simp only [List.length_append]; omega
            | letIn e body =>
                have h1 := ih.1 e O x idx env hs f hf; simp only [eval]
                cases (eval e O x idx env hs f).val with
                | none => simp; omega
                | some ve =>
                    have h2 := ih.1 body O x idx (ve :: env) hs _
                      (le_trans (Nat.min_le_right (eval e O x idx env hs f).rem f) hf)
                    simp only [List.length_append]; omega
            | iter bound init step =>
                have h1 := ih.1 bound O x idx env hs f hf; simp only [eval]
                cases (eval bound O x idx env hs f).val with
                | none => simp; omega
                | some vb =>
                    have h2 := ih.1 init O x idx env hs _
                      (le_trans (Nat.min_le_right (eval bound O x idx env hs f).rem f) hf)
                    cases (eval init O x idx env hs (min (eval bound O x idx env hs f).rem f)).val with
                    | none => simp only [List.length_append]; omega
                    | some vi =>
                        have h3 := ih.2 step O x idx env hs vb.length vi _
                          (le_trans (Nat.min_le_right
                            (eval init O x idx env hs (min (eval bound O x idx env hs f).rem f)).rem f) hf)
                        simp only [List.length_append]; omega
            | query q =>
                have h1 := ih.1 q O x idx env hs f hf; simp only [eval]
                cases (eval q O x idx env hs f).val with
                | none => simp; omega
                | some vq =>
                    cases hs with
                    | nil => simp only [List.length_append, List.length_singleton]; omega
                    | cons fr rest =>
                        rcases fr with ⟨h, hx, hidx, henv⟩
                        have h2 := ih.1 h O hx vq (hidx :: henv) rest _
                          (le_trans (Nat.min_le_right
                            (eval q O x idx env (⟨h, hx, hidx, henv⟩ :: rest) f).rem f) hf)
                        simp only [List.length_append]; omega
            | subCall sub argX argIdx =>
                have h1 := ih.1 argX O x idx env hs f hf; simp only [eval]
                cases (eval argX O x idx env hs f).val with
                | none => simp; omega
                | some vx =>
                    have h2 := ih.1 argIdx O x idx env hs _
                      (le_trans (Nat.min_le_right (eval argX O x idx env hs f).rem f) hf)
                    cases (eval argIdx O x idx env hs (min (eval argX O x idx env hs f).rem f)).val with
                    | none => simp only [List.length_append]; omega
                    | some vi =>
                        have h3 := ih.1 sub O vx vi [] hs _
                          (le_trans (Nat.min_le_right
                            (eval argIdx O x idx env hs (min (eval argX O x idx env hs f).rem f)).rem f) hf)
                        simp only [List.length_append]; omega
            | substOracle body handler =>
                have h1 := ih.1 body O x idx env ((handler, x, idx, env) :: hs) f hf
                simp only [eval]; omega
      refine ⟨hev, fun step O x idx env hs k acc rem hr => ?_⟩
      induction k generalizing acc rem with
      | zero => simp [evalIter]
      | succ k ihk =>
          have h1 := hev step O x idx (acc :: env) hs rem hr; simp only [evalIter]
          cases (eval step O x idx (acc :: env) hs rem).val with
          | none => exact h1
          | some acc' =>
              have h2 := ihk acc' _ (le_trans (Nat.min_le_right (eval step O x idx (acc :: env) hs rem).rem rem) hr)
              simp only [List.length_append]; omega

/-- Golden Invariant 1 & 2 (Fuel & Query Accounting): `queries.length + rem ≤ fuel` for every
`OracleProg` run. -/
theorem eval_queries_add_rem_le (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) (fuel : Nat) :
    (eval p O x idx env hs fuel).queries.length + (eval p O x idx env hs fuel).rem ≤ fuel :=
  (eval_queries_add_rem_le_aux fuel).1 p O x idx env hs fuel (le_refl fuel)

/-- Remaining fuel never exceeds initial fuel. -/
theorem eval_rem_le (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) (fuel : Nat) :
    (eval p O x idx env hs fuel).rem ≤ fuel := by
  have := eval_queries_add_rem_le p O x idx env hs fuel; omega

/-- Every `fuel`-step execution issues at most `fuel` external oracle queries. -/
theorem eval_queries_length_le (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) (fuel : Nat) :
    (eval p O x idx env hs fuel).queries.length ≤ fuel := by
  have := eval_queries_add_rem_le p O x idx env hs fuel; omega

/-- Remaining fuel of `evalIter` never exceeds initial fuel `rem`. -/
theorem evalIter_rem_le (step : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) (k : Nat) (acc : Word) (rem : Nat) :
    (evalIter step O x idx env hs k acc rem).rem ≤ rem := by
  have := (eval_queries_add_rem_le_aux rem).2 step O x idx env hs k acc rem (le_refl rem); omega

/-- Simplification helper: `min (eval ... fuel).rem fuel = (eval ... fuel).rem`. -/
@[simp] theorem min_eval_rem_fuel (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) (fuel : Nat) :
    min (eval p O x idx env hs fuel).rem fuel = (eval p O x idx env hs fuel).rem :=
  Nat.min_eq_left (eval_rem_le p O x idx env hs fuel)

-- Query-trace locality proved mutually on fuel bound `N`.
private theorem eval_rem_le_N (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) {f N : Nat} (hf : f ≤ N) :
    (eval p O x idx env hs f).rem ≤ N :=
  Nat.le_trans (eval_rem_le p O x idx env hs f) hf

private theorem eval_eq_of_oracle_agree_aux :
    ∀ (N : Nat),
      (∀ (p : OracleProg) (O O' : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
         (fuel : Nat), fuel ≤ N →
         (∀ q ∈ (eval p O x idx env hs fuel).queries, O' q = O q) →
         eval p O' x idx env hs fuel = eval p O x idx env hs fuel) ∧
      (∀ (step : OracleProg) (O O' : Oracle) (x idx : Word) (env : List Word)
         (hs : List HandlerFrame) (k : Nat) (acc : Word) (rem : Nat), rem ≤ N →
         (∀ q ∈ (evalIter step O x idx env hs k acc rem).queries, O' q = O q) →
         evalIter step O' x idx env hs k acc rem = evalIter step O x idx env hs k acc rem) := by
  intro N
  induction N with
  | zero =>
      refine ⟨fun p O O' x idx env hs fuel hf _ => ?_, fun step O O' x idx env hs k acc rem hr _ => ?_⟩
      · have : fuel = 0 := by omega
        subst this; simp [eval]
      · have : rem = 0 := by omega
        subst this; cases k <;> simp [evalIter, eval]
  | succ N ih =>
      have hev : ∀ p O O' x idx env hs (fuel : Nat), fuel ≤ N + 1 →
          (∀ q ∈ (eval p O x idx env hs fuel).queries, O' q = O q) →
          eval p O' x idx env hs fuel = eval p O x idx env hs fuel := by
        intro p O O' x idx env hs fuel hfuel hag
        cases fuel with
        | zero => simp [eval]
        | succ f =>
            have hf : f ≤ N := by omega
            cases p with
            | var _ | inputX | inputIdx | constWord _ => simp [eval]
            | unOp op e =>
                simp only [eval] at hag ⊢
                rw [ih.1 e O O' x idx env hs f hf hag]
            | binOp op e₁ e₂ =>
                simp only [eval, min_eval_rem_fuel] at hag ⊢
                rw [ih.1 e₁ O O' x idx env hs f hf fun q hq => hag q (by
                  cases h1 : (eval e₁ O x idx env hs f).val with
                  | none => simpa [h1] using hq
                  | some v₁ =>
                      cases h2 : (eval e₂ O x idx env hs (eval e₁ O x idx env hs f).rem).val with
                      | none => simp [hq]
                      | some v₂ => dsimp only; split_ifs <;> simp [hq])]
                cases h1 : (eval e₁ O x idx env hs f).val with
                | none => rfl
                | some v₁ =>
                    dsimp only; simp only [h1] at hag
                    rw [ih.1 e₂ O O' x idx env hs _ (eval_rem_le_N _ _ _ _ _ _ hf) fun q hq => hag q (by
                      cases h2 : (eval e₂ O x idx env hs (eval e₁ O x idx env hs f).rem).val with
                      | none => simp [hq]
                      | some v₂ => dsimp only; split_ifs <;> simp [hq])]
            | ite c t fbr =>
                simp only [eval, min_eval_rem_fuel] at hag ⊢
                rw [ih.1 c O O' x idx env hs f hf fun q hq => hag q (by
                  cases h1 : (eval c O x idx env hs f).val with
                  | none => simpa [h1] using hq | some _ => simp [hq])]
                cases h1 : (eval c O x idx env hs f).val with
                | none => rfl
                | some vc =>
                    dsimp only; simp only [h1] at hag
                    rw [ih.1 (if vc.head?.getD false then t else fbr) O O' x idx env hs _
                      (eval_rem_le_N _ _ _ _ _ _ hf) (fun q hq => hag q (List.mem_append_right _ hq))]
            | letIn e body =>
                simp only [eval, min_eval_rem_fuel] at hag ⊢
                rw [ih.1 e O O' x idx env hs f hf fun q hq => hag q (by
                  cases h1 : (eval e O x idx env hs f).val with
                  | none => simpa [h1] using hq | some _ => simp [hq])]
                cases h1 : (eval e O x idx env hs f).val with
                | none => rfl
                | some ve =>
                    dsimp only; simp only [h1] at hag
                    rw [ih.1 body O O' x idx (ve :: env) hs _ (eval_rem_le_N _ _ _ _ _ _ hf)
                      (fun q hq => hag q (List.mem_append_right _ hq))]
            | iter bound init step =>
                simp only [eval, min_eval_rem_fuel] at hag ⊢
                rw [ih.1 bound O O' x idx env hs f hf fun q hq => hag q (by
                  cases h1 : (eval bound O x idx env hs f).val with
                  | none => simpa [h1] using hq
                  | some vb =>
                      cases (eval init O x idx env hs (eval bound O x idx env hs f).rem).val <;> simp [hq])]
                cases h1 : (eval bound O x idx env hs f).val with
                | none => rfl
                | some vb =>
                    dsimp only; simp only [h1] at hag
                    have hrem1 := eval_rem_le_N bound O x idx env hs hf
                    rw [ih.1 init O O' x idx env hs _ hrem1 fun q hq => hag q (by
                      cases (eval init O x idx env hs (eval bound O x idx env hs f).rem).val <;> simp [hq])]
                    cases h2 : (eval init O x idx env hs (eval bound O x idx env hs f).rem).val with
                    | none => rfl
                    | some vi =>
                        dsimp only; simp only [h2] at hag
                        have hmin2 : min (eval init O x idx env hs
                            (eval bound O x idx env hs f).rem).rem f =
                            (eval init O x idx env hs (eval bound O x idx env hs f).rem).rem :=
                          min_eq_left (Nat.le_trans (eval_rem_le _ _ _ _ _ _ _) (eval_rem_le _ _ _ _ _ _ _))
                        rw [hmin2] at hag ⊢
                        rw [ih.2 step O O' x idx env hs vb.length vi _ (eval_rem_le_N _ _ _ _ _ _ hrem1)
                          (fun q hq => hag q (List.mem_append_right _ hq))]
            | query q =>
                simp only [eval, min_eval_rem_fuel] at hag ⊢
                rw [ih.1 q O O' x idx env hs f hf fun w hw => hag w (by
                  cases h1 : (eval q O x idx env hs f).val with
                  | none => simpa [h1] using hw
                  | some _ => cases hs with | nil => simp [hw] | cons fr _ => rcases fr with ⟨_⟩; simp [hw])]
                cases h1 : (eval q O x idx env hs f).val with
                | none => rfl
                | some vq =>
                    dsimp only; simp only [h1] at hag
                    cases hs with
                    | nil => rw [hag vq (by simp)]
                    | cons fr rest =>
                        rcases fr with ⟨h, hx, hidx, henv⟩; dsimp only
                        rw [ih.1 h O O' hx vq (hidx :: henv) rest _ (eval_rem_le_N _ _ _ _ _ _ hf)
                          (fun w hw => hag w (List.mem_append_right _ hw))]
            | subCall sub argX argIdx =>
                simp only [eval, min_eval_rem_fuel] at hag ⊢
                rw [ih.1 argX O O' x idx env hs f hf fun q hq => hag q (by
                  cases h1 : (eval argX O x idx env hs f).val with
                  | none => simpa [h1] using hq
                  | some vx =>
                      cases (eval argIdx O x idx env hs (eval argX O x idx env hs f).rem).val <;> simp [hq])]
                cases h1 : (eval argX O x idx env hs f).val with
                | none => rfl
                | some vx =>
                    dsimp only; simp only [h1] at hag
                    have hrem1 := eval_rem_le_N argX O x idx env hs hf
                    rw [ih.1 argIdx O O' x idx env hs _ hrem1 fun q hq => hag q (by
                      cases (eval argIdx O x idx env hs (eval argX O x idx env hs f).rem).val <;> simp [hq])]
                    cases h2 : (eval argIdx O x idx env hs (eval argX O x idx env hs f).rem).val with
                    | none => rfl
                    | some vi =>
                        dsimp only; simp only [h2] at hag
                        have hmin2 : min (eval argIdx O x idx env hs
                            (eval argX O x idx env hs f).rem).rem f =
                            (eval argIdx O x idx env hs (eval argX O x idx env hs f).rem).rem :=
                          min_eq_left (Nat.le_trans (eval_rem_le _ _ _ _ _ _ _) (eval_rem_le _ _ _ _ _ _ _))
                        rw [hmin2] at hag ⊢
                        rw [ih.1 sub O O' vx vi [] hs _ (eval_rem_le_N _ _ _ _ _ _ hrem1)
                          (fun q hq => hag q (List.mem_append_right _ hq))]
            | substOracle body handler =>
                simp only [eval] at hag ⊢
                exact ih.1 body O O' x idx env ((handler, x, idx, env) :: hs) f hf hag
      refine ⟨hev, fun step O O' x idx env hs k acc rem hr hag => ?_⟩
      induction k generalizing acc rem with
      | zero => simp [evalIter]
      | succ k ihk =>
          simp only [evalIter, min_eval_rem_fuel] at hag ⊢
          rw [hev step O O' x idx (acc :: env) hs rem hr fun q hq => hag q (by
            cases h1 : (eval step O x idx (acc :: env) hs rem).val with
            | none => simpa [h1] using hq | some _ => simp [hq])]
          cases h1 : (eval step O x idx (acc :: env) hs rem).val with
          | none => rfl
          | some acc' =>
              dsimp only; simp only [h1] at hag
              rw [ihk acc' _ (eval_rem_le_N _ _ _ _ _ _ hr)
                (fun q hq => hag q (List.mem_append_right _ hq))]

/-- Golden Invariant 3 (Exact Query-Trace Locality): if two oracles `O` and `O'` agree on every
query issued by `eval p O x idx env hs fuel`, then `eval` returns the exact same value, remaining
fuel, and query trace on `O'`. -/
theorem eval_eq_of_oracle_agree (p : OracleProg) (O O' : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) (fuel : Nat)
    (h : ∀ q ∈ (eval p O x idx env hs fuel).queries, O' q = O q) :
    eval p O' x idx env hs fuel = eval p O x idx env hs fuel :=
  (eval_eq_of_oracle_agree_aux fuel).1 p O O' x idx env hs fuel (le_refl fuel) h

-- Exact additive fuel monotonicity proved mutually on fuel bound `N`.
private theorem eval_mono_fuel_aux :
    ∀ (N : Nat),
      (∀ (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
         (fuel Δ : Nat) (v : Word), fuel ≤ N →
         (eval p O x idx env hs fuel).val = some v →
         eval p O x idx env hs (fuel + Δ) =
           ⟨some v, (eval p O x idx env hs fuel).rem + Δ, (eval p O x idx env hs fuel).queries⟩) ∧
      (∀ (step : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
         (hs : List HandlerFrame) (k : Nat) (acc : Word) (rem Δ : Nat) (v : Word), rem ≤ N →
         (evalIter step O x idx env hs k acc rem).val = some v →
         evalIter step O x idx env hs k acc (rem + Δ) =
           ⟨some v, (evalIter step O x idx env hs k acc rem).rem + Δ,
             (evalIter step O x idx env hs k acc rem).queries⟩) := by
  intro N
  induction N with
  | zero =>
      refine ⟨fun p O x idx env hs fuel Δ v hf hval => ?_, fun step O x idx env hs k acc rem Δ v hr hval => ?_⟩
      · have : fuel = 0 := by omega
        subst this; simp [eval] at hval
      · have : rem = 0 := by omega
        subst this
        cases k with
        | zero => simp only [evalIter, Option.some.injEq] at hval ⊢; subst hval; simp
        | succ k => simp [evalIter, eval] at hval
  | succ N ih =>
      have hev : ∀ p O x idx env hs (fuel Δ : Nat) v, fuel ≤ N + 1 →
          (eval p O x idx env hs fuel).val = some v →
          eval p O x idx env hs (fuel + Δ) =
            ⟨some v, (eval p O x idx env hs fuel).rem + Δ, (eval p O x idx env hs fuel).queries⟩ := by
        intro p O x idx env hs fuel Δ v hfuel hval
        cases fuel with
        | zero => simp [eval] at hval
        | succ f =>
            have hf : f ≤ N := by omega
            have hadd : f + 1 + Δ = (f + Δ) + 1 := by omega
            rw [hadd]
            cases p with
            | var _ | inputX | inputIdx => simp [eval] at hval ⊢; exact hval
            | constWord w =>
                simp only [eval] at hval ⊢
                by_cases hle : w.length ≤ f
                · simp only [hle, ite_true, Option.some.injEq] at hval
                  subst hval
                  have hle' : w.length ≤ f + Δ := by omega
                  simp only [hle, hle', ite_true]
                  congr 1; omega
                · simp [hle] at hval
            | unOp op e =>
                simp only [eval, Option.map_eq_some_iff] at hval ⊢
                rcases hval with ⟨u, hu, rfl⟩
                rw [ih.1 e O x idx env hs f Δ u hf hu]; rfl
            | binOp op e₁ e₂ =>
                simp only [eval, min_eval_rem_fuel] at hval ⊢
                cases h1 : (eval e₁ O x idx env hs f).val with
                | none => simp [h1] at hval
                | some v₁ =>
                    simp only [h1] at hval
                    have hrem1 := eval_rem_le e₁ O x idx env hs f
                    rw [ih.1 e₁ O x idx env hs f Δ v₁ hf h1]; dsimp only
                    cases h2 : (eval e₂ O x idx env hs (eval e₁ O x idx env hs f).rem).val with
                    | none => simp [h2] at hval
                    | some v₂ =>
                        simp only [h2] at hval
                        rw [ih.1 e₂ O x idx env hs (eval e₁ O x idx env hs f).rem Δ v₂ (by omega) h2]
                        dsimp only
                        by_cases hle : v₁.length ≤ (eval e₂ O x idx env hs (eval e₁ O x idx env hs f).rem).rem
                        · simp only [hle, ite_true, Option.some.injEq] at hval; subst hval
                          have hle' : v₁.length ≤ (eval e₂ O x idx env hs
                              (eval e₁ O x idx env hs f).rem).rem + Δ := by omega
                          simp only [hle, hle', ite_true]; congr 1; omega
                        · simp [hle] at hval
            | ite c t fbr =>
                simp only [eval, min_eval_rem_fuel] at hval ⊢
                cases h1 : (eval c O x idx env hs f).val with
                | none => simp [h1] at hval
                | some vc =>
                    simp only [h1] at hval
                    have hrem1 := eval_rem_le c O x idx env hs f
                    rw [ih.1 c O x idx env hs f Δ vc hf h1]; dsimp only
                    rw [ih.1 (if vc.head?.getD false then t else fbr) O x idx env hs
                      (eval c O x idx env hs f).rem Δ v (by omega) hval]
            | letIn e body =>
                simp only [eval, min_eval_rem_fuel] at hval ⊢
                cases h1 : (eval e O x idx env hs f).val with
                | none => simp [h1] at hval
                | some ve =>
                    simp only [h1] at hval
                    have hrem1 := eval_rem_le e O x idx env hs f
                    rw [ih.1 e O x idx env hs f Δ ve hf h1]; dsimp only
                    rw [ih.1 body O x idx (ve :: env) hs (eval e O x idx env hs f).rem Δ v (by omega) hval]
            | iter bound init step =>
                simp only [eval, min_eval_rem_fuel] at hval ⊢
                cases h1 : (eval bound O x idx env hs f).val with
                | none => simp [h1] at hval
                | some vb =>
                    simp only [h1] at hval
                    have hrem1 := eval_rem_le_N bound O x idx env hs hf
                    rw [ih.1 bound O x idx env hs f Δ vb hf h1]; dsimp only
                    cases h2 : (eval init O x idx env hs (eval bound O x idx env hs f).rem).val with
                    | none => simp [h2] at hval
                    | some vi =>
                        simp only [h2] at hval
                        have hrem2 := eval_rem_le init O x idx env hs (eval bound O x idx env hs f).rem
                        rw [ih.1 init O x idx env hs _ Δ vi hrem1 h2]; dsimp only
                        have hle2 : (eval init O x idx env hs (eval bound O x idx env hs f).rem).rem ≤ f :=
                          Nat.le_trans hrem2 (eval_rem_le _ _ _ _ _ _ _)
                        rw [min_eq_left (Nat.add_le_add_right hle2 Δ)]
                        rw [min_eq_left hle2] at hval ⊢
                        rw [ih.2 step O x idx env hs vb.length vi _ Δ v (Nat.le_trans hrem2 hrem1) hval]
            | query q =>
                simp only [eval, min_eval_rem_fuel] at hval ⊢
                cases h1 : (eval q O x idx env hs f).val with
                | none => simp [h1] at hval
                | some vq =>
                    simp only [h1] at hval
                    rw [ih.1 q O x idx env hs f Δ vq hf h1]; dsimp only
                    cases hs with
                    | nil => simp only [Option.some.injEq] at hval; subst hval; rfl
                    | cons fr rest =>
                        rcases fr with ⟨h, hx, hidx, henv⟩; dsimp only
                        simp only [Option.map_eq_some_iff] at hval
                        rcases hval with ⟨vh, hvh, rfl⟩
                        rw [ih.1 h O hx vq (hidx :: henv) rest _ Δ vh (eval_rem_le_N _ _ _ _ _ _ hf) hvh]; rfl
            | subCall sub argX argIdx =>
                simp only [eval, min_eval_rem_fuel] at hval ⊢
                cases h1 : (eval argX O x idx env hs f).val with
                | none => simp [h1] at hval
                | some vx =>
                    simp only [h1] at hval
                    have hrem1 := eval_rem_le_N argX O x idx env hs hf
                    rw [ih.1 argX O x idx env hs f Δ vx hf h1]; dsimp only
                    cases h2 : (eval argIdx O x idx env hs (eval argX O x idx env hs f).rem).val with
                    | none => simp [h2] at hval
                    | some vi =>
                        simp only [h2] at hval
                        have hrem2 := eval_rem_le argIdx O x idx env hs (eval argX O x idx env hs f).rem
                        rw [ih.1 argIdx O x idx env hs _ Δ vi hrem1 h2]; dsimp only
                        have hle2 : (eval argIdx O x idx env hs (eval argX O x idx env hs f).rem).rem ≤ f :=
                          Nat.le_trans hrem2 (eval_rem_le _ _ _ _ _ _ _)
                        rw [min_eq_left (Nat.add_le_add_right hle2 Δ)]
                        rw [min_eq_left hle2] at hval ⊢
                        rw [ih.1 sub O vx vi [] hs _ Δ v (Nat.le_trans hrem2 hrem1) hval]
            | substOracle body handler =>
                simp only [eval] at hval ⊢
                exact ih.1 body O x idx env ((handler, x, idx, env) :: hs) f Δ v hf hval
      refine ⟨hev, fun step O x idx env hs k acc rem Δ v hr hval => ?_⟩
      induction k generalizing acc rem with
      | zero => simp only [evalIter, Option.some.injEq] at hval ⊢; subst hval; rfl
      | succ k ihk =>
          simp only [evalIter, min_eval_rem_fuel] at hval ⊢
          cases h1 : (eval step O x idx (acc :: env) hs rem).val with
          | none => simp [h1] at hval
          | some acc' =>
              simp only [h1] at hval
              have hrem1 := eval_rem_le step O x idx (acc :: env) hs rem
              rw [hev step O x idx (acc :: env) hs rem Δ acc' hr h1]; dsimp only
              rw [ihk acc' (eval step O x idx (acc :: env) hs rem).rem (by omega) hval]

/-- Golden Invariant 4 (Exact Additive Fuel Monotonicity): adding `Δ` extra fuel to a halting run
preserves the output word and query trace identically and increases remaining fuel by `Δ`. -/
theorem eval_mono_fuel {p : OracleProg} {O : Oracle} {x idx : Word} {env : List Word}
    {hs : List HandlerFrame} {fuel : Nat} {v : Word}
    (h : (eval p O x idx env hs fuel).val = some v) (Δ : Nat) :
    eval p O x idx env hs (fuel + Δ) =
      ⟨some v, (eval p O x idx env hs fuel).rem + Δ, (eval p O x idx env hs fuel).queries⟩ :=
  (eval_mono_fuel_aux fuel).1 p O x idx env hs fuel Δ v (le_refl fuel) h

/-- Corollary of fuel monotonicity for any `fuel' ≥ fuel`. -/
theorem eval_mono_fuel_le {p : OracleProg} {O : Oracle} {x idx : Word} {env : List Word}
    {hs : List HandlerFrame} {fuel fuel' : Nat} {v : Word}
    (h : (eval p O x idx env hs fuel).val = some v) (hle : fuel ≤ fuel') :
    (eval p O x idx env hs fuel').val = some v ∧
      (eval p O x idx env hs fuel').queries = (eval p O x idx env hs fuel).queries ∧
      (eval p O x idx env hs fuel').rem = (eval p O x idx env hs fuel).rem + (fuel' - fuel) := by
  have hm := eval_mono_fuel h (fuel' - fuel)
  rw [Nat.add_sub_of_le hle] at hm
  rw [hm]
  exact ⟨rfl, rfl, rfl⟩

/-- Maximum word length occurring in a list of words. -/
def maxWordLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxWordLen ws)

/-- Every word in `ws` has length at most `maxWordLen ws`. -/
theorem length_le_maxWordLen {ws : List Word} {w : Word} (h : w ∈ ws) :
    w.length ≤ maxWordLen ws := by
  induction ws with
  | nil => cases h
  | cons u us ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)

/-- `env.getD k []` has length at most `maxWordLen env`. -/
theorem getD_length_le_maxWordLen (env : List Word) (k : Nat) :
    (env.getD k []).length ≤ maxWordLen env := by
  by_cases hk : k < env.length
  · have heq : env.getD k [] = env[k] := by simp [hk]
    rw [heq]
    exact length_le_maxWordLen (List.getElem_mem hk)
  · have heq : env.getD k [] = [] := by simp [hk]
    rw [heq]; simp

/-- Maximum word length stored across a handler stack `hs`. -/
def maxHandlerLen : List HandlerFrame → Nat
  | [] => 0
  | (_, hx, hidx, henv) :: rest =>
      max (max hx.length hidx.length) (max (maxWordLen henv) (maxHandlerLen rest))

/-- Initial word-length envelope `M(x, idx, env, hs)` bounding all inputs and closures. -/
def stateMaxLen (x idx : Word) (env : List Word) (hs : List HandlerFrame) : Nat :=
  max (max x.length idx.length) (max (maxWordLen env) (maxHandlerLen hs))

private theorem len_bound_lift {a m1 m2 f r1 r2 : Nat}
    (h1 : a ≤ m2 + (r1 - r2)) (hm : m2 ≤ m1 + (f - r1)) (hr1 : r1 ≤ f) (hr2 : r2 ≤ r1) :
    a ≤ m1 + (f - r2) := by omega

private theorem len_bound_lift_succ {a m1 m2 f r1 r2 : Nat}
    (h1 : a ≤ m2 + (r1 - r2)) (hm : m2 ≤ m1 + (f - r1)) (hr1 : r1 ≤ f) (hr2 : r2 ≤ r1) :
    a ≤ m1 + (f + 1 - r2) := by omega

private theorem len_bound_mono {a m f r1 r2 : Nat}
    (h1 : a ≤ m + (r1 - r2)) (hr1 : r1 ≤ f) (hr2 : r2 ≤ r1) :
    a ≤ m + (f - r2) := by omega

private theorem len_bound_mono_succ {a m f r1 r2 : Nat}
    (h1 : a ≤ m + (f - r1)) (h2 : r2 ≤ r1) :
    a ≤ m + (f + 1 - r2) := by omega

private theorem len_bound_shift {a m f r1 r2 : Nat}
    (h1 : a ≤ m + (f - r1)) (h2 : r2 ≤ r1) :
    a ≤ m + (f - r2) := by omega

private theorem stateMaxLen_cons_le {x idx ve : Word} {env : List Word}
    {hs : List HandlerFrame} {d : Nat} (h : ve.length ≤ stateMaxLen x idx env hs + d) :
    stateMaxLen x idx (ve :: env) hs ≤ stateMaxLen x idx env hs + d := by
  refine max_le (le_trans (le_max_left _ _) (Nat.le_add_right _ _)) (max_le (max_le h ?_) ?_)
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_add_right _ _)
  · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_add_right _ _)

private theorem stateMaxLen_handler_body_le {h : OracleProg} {hx idx hidx x vq : Word}
    {env henv : List Word} {rest : List HandlerFrame} {d : Nat}
    (hvq : vq.length ≤ stateMaxLen x idx env ((h, hx, hidx, henv) :: rest) + d) :
    stateMaxLen hx vq (hidx :: henv) rest ≤
      stateMaxLen x idx env ((h, hx, hidx, henv) :: rest) + d := by
  let M := stateMaxLen x idx env ((h, hx, hidx, henv) :: rest)
  have htop : max (max hx.length hidx.length) (max (maxWordLen henv) (maxHandlerLen rest)) ≤ M :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hxLe : hx.length ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) htop
  have hiLe : hidx.length ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) htop
  have heLe : maxWordLen henv ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htop
  have hrLe : maxHandlerLen rest ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htop
  exact max_le (max_le (le_trans hxLe (Nat.le_add_right _ _)) hvq)
    (max_le (max_le (le_trans hiLe (Nat.le_add_right _ _))
      (le_trans heLe (Nat.le_add_right _ _))) (le_trans hrLe (Nat.le_add_right _ _)))

private theorem stateMaxLen_subCall_le {x idx vx vi : Word} {env : List Word}
    {hs : List HandlerFrame} {d : Nat}
    (hx : vx.length ≤ stateMaxLen x idx env hs + d)
    (hi : vi.length ≤ stateMaxLen x idx env hs + d) :
    stateMaxLen vx vi [] hs ≤ stateMaxLen x idx env hs + d := by
  refine max_le (max_le hx hi) (max_le (Nat.zero_le _) ?_)
  exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_add_right _ _)

private theorem stateMaxLen_pushHandler (x idx : Word) (env : List Word)
    (handler : OracleProg) (hs : List HandlerFrame) :
    stateMaxLen x idx env ((handler, x, idx, env) :: hs) = stateMaxLen x idx env hs := by
  refine le_antisymm ?_ ?_
  · refine max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _)) ?_)
    exact max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  · refine max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _)) ?_)
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem stateMaxLen_iter_cons (x idx acc : Word) (env : List Word)
    (hs : List HandlerFrame) :
    stateMaxLen x idx (acc :: env) hs = max acc.length (stateMaxLen x idx env hs) := by
  refine le_antisymm ?_ ?_
  · exact max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (max_le (max_le (le_max_left _ _) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)))
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)))
  · exact max_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (max_le (le_max_left _ _) (max_le (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
        (le_trans (le_max_right _ _) (le_max_right _ _))))

-- Word-length and query-length bound proved mutually on fuel bound `N`.
private theorem eval_length_bound_aux :
    ∀ (N : Nat),
      (∀ (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
         (fuel : Nat), fuel ≤ N →
         (∀ v, (eval p O x idx env hs fuel).val = some v →
           v.length ≤ stateMaxLen x idx env hs + (fuel - (eval p O x idx env hs fuel).rem)) ∧
         (∀ q ∈ (eval p O x idx env hs fuel).queries,
           q.length ≤ stateMaxLen x idx env hs + (fuel - (eval p O x idx env hs fuel).rem))) ∧
      (∀ (step : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
         (hs : List HandlerFrame) (k : Nat) (acc : Word) (rem : Nat), rem ≤ N →
         (∀ v, (evalIter step O x idx env hs k acc rem).val = some v →
           v.length ≤ max acc.length (stateMaxLen x idx env hs) +
             (rem - (evalIter step O x idx env hs k acc rem).rem)) ∧
         (∀ q ∈ (evalIter step O x idx env hs k acc rem).queries,
           q.length ≤ max acc.length (stateMaxLen x idx env hs) +
             (rem - (evalIter step O x idx env hs k acc rem).rem))) := by
  intro N
  induction N with
  | zero =>
      refine ⟨fun p O x idx env hs fuel hf => ?_, fun step O x idx env hs k acc rem hr => ?_⟩
      · obtain rfl : fuel = 0 := Nat.le_zero.mp hf; simp [eval]
      · obtain rfl : rem = 0 := Nat.le_zero.mp hr
        cases k with
        | zero =>
            simp only [evalIter, Option.some.injEq, Nat.sub_self, Nat.add_zero, List.not_mem_nil,
              IsEmpty.forall_iff, implies_true, and_true]
            rintro v rfl; exact le_max_left _ _
        | succ k => simp [evalIter, eval]
  | succ N ih =>
      have hev : ∀ p O x idx env hs (fuel : Nat), fuel ≤ N + 1 →
          (∀ v, (eval p O x idx env hs fuel).val = some v →
            v.length ≤ stateMaxLen x idx env hs + (fuel - (eval p O x idx env hs fuel).rem)) ∧
          (∀ q ∈ (eval p O x idx env hs fuel).queries,
            q.length ≤ stateMaxLen x idx env hs + (fuel - (eval p O x idx env hs fuel).rem)) := by
        intro p O x idx env hs fuel hfuel
        cases fuel with
        | zero => simp [eval]
        | succ f =>
            have hf : f ≤ N := by omega
            cases p with
            | var k =>
                simp only [eval, Option.some.injEq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
                rintro v rfl; have := getD_length_le_maxWordLen env k; unfold stateMaxLen; omega
            | inputX | inputIdx =>
                simp only [eval, Option.some.injEq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
                rintro v rfl; unfold stateMaxLen; omega
            | constWord w =>
                simp only [eval]
                split_ifs with hle
                · simp only [Option.some.injEq, List.not_mem_nil, IsEmpty.forall_iff,
                    implies_true, and_true]
                  intro v hv; subst hv; omega
                · simp
            | unOp op e =>
                have h1 := ih.1 e O x idx env hs f hf
                have hrem := eval_rem_le e O x idx env hs f
                simp only [eval, Option.map_eq_some_iff]
                refine ⟨fun v hv => ?_, fun q hq => ?_⟩
                · rcases hv with ⟨u, hu, rfl⟩
                  have := h1.1 u hu; have := op.apply_length_le u; omega
                · have := h1.2 q hq; omega
            | binOp op e₁ e₂ =>
                have h1 := ih.1 e₁ O x idx env hs f hf; have hrem1 := eval_rem_le e₁ O x idx env hs f
                simp only [eval, min_eval_rem_fuel]
                cases hv1 : (eval e₁ O x idx env hs f).val with
                | none => dsimp only; exact ⟨(fun _ hv => nomatch hv), fun q hq => by have := h1.2 q hq; omega⟩
                | some v₁ =>
                    dsimp only
                    have h2 := ih.1 e₂ O x idx env hs (eval e₁ O x idx env hs f).rem (Nat.le_trans hrem1 hf)
                    have hrem2 := eval_rem_le e₂ O x idx env hs (eval e₁ O x idx env hs f).rem
                    cases hv2 : (eval e₂ O x idx env hs (eval e₁ O x idx env hs f).rem).val with
                    | none =>
                        dsimp only; refine ⟨(fun _ hv => nomatch hv), fun q hq => ?_⟩
                        rcases List.mem_append.mp hq with hq | hq <;>
                          [have := h1.2 q hq; have := h2.2 q hq] <;> omega
                    | some v₂ =>
                        dsimp only; split_ifs with hle
                        · dsimp only; refine ⟨fun v hv => ?_, fun q hq => ?_⟩
                          · simp only [Option.some.injEq] at hv; subst hv
                            have := h2.1 v₂ hv2; have := op.apply_length_le v₁ v₂; omega
                          · rcases List.mem_append.mp hq with hq | hq <;>
                              [have := h1.2 q hq; have := h2.2 q hq] <;> omega
                        · dsimp only; refine ⟨(fun _ hv => nomatch hv), fun q hq => ?_⟩
                          rcases List.mem_append.mp hq with hq | hq <;>
                            [have := h1.2 q hq; have := h2.2 q hq] <;> omega
            | ite c t fbr =>
                have h1 := ih.1 c O x idx env hs f hf; have hrem1 := eval_rem_le c O x idx env hs f
                simp only [eval, min_eval_rem_fuel]
                cases hvc : (eval c O x idx env hs f).val with
                | none => dsimp only; exact ⟨(fun _ hv => nomatch hv), fun q hq => by have := h1.2 q hq; omega⟩
                | some vc =>
                    dsimp only
                    have h2 := ih.1 (if vc.head?.getD false then t else fbr) O x idx env hs
                      (eval c O x idx env hs f).rem (by omega)
                    have hrem2 := eval_rem_le (if vc.head?.getD false then t else fbr) O x idx env hs
                      (eval c O x idx env hs f).rem
                    refine ⟨fun v hv => by have := h2.1 v hv; omega, fun q hq => ?_⟩
                    rcases List.mem_append.mp hq with hq | hq
                    · have := h1.2 q hq; omega
                    · have := h2.2 q hq; omega
            | letIn e body =>
                have h1 := ih.1 e O x idx env hs f hf; have hrem1 := eval_rem_le e O x idx env hs f
                simp only [eval, min_eval_rem_fuel]
                cases hve : (eval e O x idx env hs f).val with
                | none => dsimp only; exact ⟨(fun _ hv => nomatch hv), fun q hq => by have := h1.2 q hq; omega⟩
                | some ve =>
                    dsimp only
                    have h2 := ih.1 body O x idx (ve :: env) hs (eval e O x idx env hs f).rem
                      (Nat.le_trans hrem1 hf)
                    have hrem2 := eval_rem_le body O x idx (ve :: env) hs (eval e O x idx env hs f).rem
                    have hst := stateMaxLen_cons_le (h1.1 ve hve)
                    refine ⟨fun v hv => len_bound_lift_succ (h2.1 v hv) hst hrem1 hrem2, fun q hq => ?_⟩
                    rcases List.mem_append.mp hq with hq | hq
                    · exact len_bound_mono_succ (h1.2 q hq) hrem2
                    · exact len_bound_lift_succ (h2.2 q hq) hst hrem1 hrem2
            | iter bound init step =>
                have h1 := ih.1 bound O x idx env hs f hf; have hrem1 := eval_rem_le bound O x idx env hs f
                simp only [eval, min_eval_rem_fuel]
                cases hvb : (eval bound O x idx env hs f).val with
                | none => dsimp only; exact ⟨(fun _ hv => nomatch hv), fun q hq => by have := h1.2 q hq; omega⟩
                | some vb =>
                    dsimp only
                    have h2 := ih.1 init O x idx env hs (eval bound O x idx env hs f).rem (by omega)
                    have hrem2 := eval_rem_le init O x idx env hs (eval bound O x idx env hs f).rem
                    cases hvi : (eval init O x idx env hs (eval bound O x idx env hs f).rem).val with
                    | none =>
                        dsimp only
                        refine ⟨(fun _ hv => nomatch hv), fun q hq => ?_⟩
                        rcases List.mem_append.mp hq with hq | hq
                        · have := h1.2 q hq; omega
                        · have := h2.2 q hq; omega
                    | some vi =>
                        dsimp only
                        have hmin2 : min (eval init O x idx env hs
                            (eval bound O x idx env hs f).rem).rem f =
                            (eval init O x idx env hs (eval bound O x idx env hs f).rem).rem := by omega
                        rw [hmin2]
                        have h3 := ih.2 step O x idx env hs vb.length vi
                          (eval init O x idx env hs (eval bound O x idx env hs f).rem).rem (by omega)
                        have hrem3 := evalIter_rem_le step O x idx env hs vb.length vi
                          (eval init O x idx env hs (eval bound O x idx env hs f).rem).rem
                        have hviLen := h2.1 vi hvi
                        refine ⟨fun v hv => by have := h3.1 v hv; omega, fun q hq => ?_⟩
                        simp only [List.mem_append] at hq
                        rcases hq with (hq | hq) | hq
                        · have := h1.2 q hq; omega
                        · have := h2.2 q hq; omega
                        · have := h3.2 q hq; omega
            | query q =>
                have h1 := ih.1 q O x idx env hs f hf; have hrem1 := eval_rem_le q O x idx env hs f
                simp only [eval, min_eval_rem_fuel]
                cases hvq : (eval q O x idx env hs f).val with
                | none => dsimp only; exact ⟨(fun _ hv => nomatch hv), fun w hw => by have := h1.2 w hw; omega⟩
                | some vq =>
                    dsimp only
                    cases hs with
                    | nil =>
                        dsimp only
                        refine ⟨fun v hv => by simp only [Option.some.injEq] at hv; subst hv; simp; omega,
                          fun w hw => ?_⟩
                        simp only [List.mem_append, List.mem_singleton] at hw
                        rcases hw with hw | rfl
                        · have := h1.2 w hw; omega
                        · have := h1.1 w hvq; omega
                    | cons fr rest =>
                        rcases fr with ⟨h, hx, hidx, henv⟩; dsimp only
                        have h2 := ih.1 h O hx vq (hidx :: henv) rest
                          (eval q O x idx env ((h, hx, hidx, henv) :: rest) f).rem (Nat.le_trans hrem1 hf)
                        have hrem2 := eval_rem_le h O hx vq (hidx :: henv) rest
                          (eval q O x idx env ((h, hx, hidx, henv) :: rest) f).rem
                        have hst := stateMaxLen_handler_body_le (h1.1 vq hvq)
                        refine ⟨fun v hv => by
                            simp only [Option.map_eq_some_iff] at hv
                            rcases hv with ⟨vh, _, rfl⟩
                            exact le_trans (by simp : [vh.head?.getD false].length ≤ 1) (by omega),
                          fun w hw => ?_⟩
                        rcases List.mem_append.mp hw with hw | hw
                        · have := h1.2 w hw; omega
                        · exact len_bound_lift_succ (h2.2 w hw) hst hrem1 hrem2
            | subCall sub argX argIdx =>
                have h1 := ih.1 argX O x idx env hs f hf; have hrem1 := eval_rem_le argX O x idx env hs f
                simp only [eval, min_eval_rem_fuel]
                cases hvx : (eval argX O x idx env hs f).val with
                | none => dsimp only; exact ⟨(fun _ hv => nomatch hv), fun q hq => by have := h1.2 q hq; omega⟩
                | some vx =>
                    dsimp only
                    have h2 := ih.1 argIdx O x idx env hs (eval argX O x idx env hs f).rem
                      (Nat.le_trans hrem1 hf)
                    have hrem2 := eval_rem_le argIdx O x idx env hs (eval argX O x idx env hs f).rem
                    cases hvi : (eval argIdx O x idx env hs (eval argX O x idx env hs f).rem).val with
                    | none =>
                        dsimp only
                        refine ⟨(fun _ hv => nomatch hv), fun q hq => ?_⟩
                        rcases List.mem_append.mp hq with hq | hq
                        · have := h1.2 q hq; omega
                        · exact len_bound_lift_succ (h2.2 q hq) (Nat.le_add_right _ _) hrem1 hrem2
                    | some vi =>
                        dsimp only
                        have hmin2 : min (eval argIdx O x idx env hs
                            (eval argX O x idx env hs f).rem).rem f =
                            (eval argIdx O x idx env hs (eval argX O x idx env hs f).rem).rem :=
                          min_eq_left (Nat.le_trans hrem2 hrem1)
                        rw [hmin2]
                        have hr2f := Nat.le_trans hrem2 hrem1
                        have h3 := ih.1 sub O vx vi [] hs
                          (eval argIdx O x idx env hs (eval argX O x idx env hs f).rem).rem
                          (Nat.le_trans hr2f hf)
                        have hrem3 := eval_rem_le sub O vx vi [] hs
                          (eval argIdx O x idx env hs (eval argX O x idx env hs f).rem).rem
                        have hvxLen := len_bound_shift (h1.1 vx hvx) hrem2
                        have hviLen := len_bound_mono (h2.1 vi hvi) hrem1 hrem2
                        have hst := stateMaxLen_subCall_le hvxLen hviLen
                        refine ⟨fun v hv => len_bound_lift_succ (h3.1 v hv) hst hr2f hrem3, fun q hq => ?_⟩
                        simp only [List.mem_append] at hq
                        rcases hq with (hq | hq) | hq
                        · have := h1.2 q hq; omega
                        · exact len_bound_mono_succ (len_bound_mono (h2.2 q hq) hrem1 hrem2) hrem3
                        · exact len_bound_lift_succ (h3.2 q hq) hst hr2f hrem3
            | substOracle body handler =>
                have h1 := ih.1 body O x idx env ((handler, x, idx, env) :: hs) f hf
                have hrem1 := eval_rem_le body O x idx env ((handler, x, idx, env) :: hs) f
                have hst := stateMaxLen_pushHandler x idx env handler hs
                simp only [eval]
                exact ⟨fun v hv => by have := h1.1 v hv; rw [hst] at this; omega,
                  fun q hq => by have := h1.2 q hq; rw [hst] at this; omega⟩
      refine ⟨hev, fun step O x idx env hs k acc rem hr => ?_⟩
      induction k generalizing acc rem with
      | zero =>
          simp only [evalIter, Option.some.injEq, Nat.sub_self, Nat.add_zero, List.not_mem_nil,
            IsEmpty.forall_iff, implies_true, and_true]
          intro v hv; subst hv; exact le_max_left _ _
      | succ k ihk =>
          have h1 := hev step O x idx (acc :: env) hs rem hr
          have hrem1 := eval_rem_le step O x idx (acc :: env) hs rem
          have hst1 := stateMaxLen_iter_cons x idx acc env hs
          simp only [evalIter, min_eval_rem_fuel]
          cases hvs : (eval step O x idx (acc :: env) hs rem).val with
          | none =>
              dsimp only
              exact ⟨(fun _ hv => nomatch hv), fun q hq => by have := h1.2 q hq; rw [hst1] at this; exact this⟩
          | some acc' =>
              dsimp only
              have h2 := ihk acc' (eval step O x idx (acc :: env) hs rem).rem (Nat.le_trans hrem1 hr)
              have hrem2 := evalIter_rem_le step O x idx env hs k acc' (eval step O x idx (acc :: env) hs rem).rem
              have hacc1 := h1.1 acc' hvs; rw [hst1] at hacc1
              have hacc' := max_le hacc1 (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
              refine ⟨fun v hv => len_bound_lift (h2.1 v hv) hacc' hrem1 hrem2, fun q hq => ?_⟩
              rcases List.mem_append.mp hq with hq | hq
              · have := h1.2 q hq; rw [hst1] at this; omega
              · exact len_bound_lift (h2.2 q hq) hacc' hrem1 hrem2

/-- Golden Invariant 5a (Charged Output Word-Length Bound): any output word produced in `fuel`
steps has length at most `max |x| |idx| + fuel`. -/
theorem eval_val_length_le {p : OracleProg} {O : Oracle} {x idx : Word} {fuel : Nat} {v : Word}
    (h : (eval p O x idx [] [] fuel).val = some v) :
    v.length ≤ max x.length idx.length + fuel := by
  have hv := ((eval_length_bound_aux fuel).1 p O x idx [] [] fuel (le_refl fuel)).1 v h
  simp only [stateMaxLen, maxWordLen, maxHandlerLen, Nat.max_zero] at hv; omega

/-- Golden Invariant 5b (Charged Query-Length Bound): every external oracle query issued during a
`fuel`-step run has length at most `max |x| |idx| + fuel`. -/
theorem eval_queries_length_le_bound {p : OracleProg} {O : Oracle} {x idx : Word} {fuel : Nat}
    {q : Word} (hq : q ∈ (eval p O x idx [] [] fuel).queries) :
    q.length ≤ max x.length idx.length + fuel := by
  have hq' := ((eval_length_bound_aux fuel).1 p O x idx [] [] fuel (le_refl fuel)).2 q hq
  simp only [stateMaxLen, maxWordLen, maxHandlerLen, Nat.max_zero] at hq'; omega

-- Every `eval ... (fb + 1)` uses at least `1` unit of fuel (`rem ≤ fb`).
private theorem eval_rem_le_pred (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) (fb : Nat) :
    (eval p O x idx env hs (fb + 1)).rem ≤ fb := by
  cases p with
  | var _ | inputX | inputIdx => simp [eval]
  | constWord w => simp only [eval]; split_ifs <;> simp
  | unOp _ e => simp only [eval]; exact eval_rem_le e O x idx env hs fb
  | binOp _ e₁ e₂ =>
      simp only [eval, min_eval_rem_fuel]
      have h1 := eval_rem_le e₁ O x idx env hs fb
      cases (eval e₁ O x idx env hs fb).val with
      | none => exact h1
      | some _ =>
          have h2 := le_trans (eval_rem_le e₂ O x idx env hs (eval e₁ O x idx env hs fb).rem) h1
          cases (eval e₂ O x idx env hs (eval e₁ O x idx env hs fb).rem).val with
          | none => exact h2
          | some _ => dsimp only; split_ifs <;> first | exact le_trans (Nat.sub_le _ _) h2 | exact Nat.zero_le _
  | ite c t fbr =>
      simp only [eval, min_eval_rem_fuel]; have h1 := eval_rem_le c O x idx env hs fb
      cases (eval c O x idx env hs fb).val with
      | none => exact h1 | some _ => exact le_trans (eval_rem_le _ O x idx env hs _) h1
  | letIn e body =>
      simp only [eval, min_eval_rem_fuel]; have h1 := eval_rem_le e O x idx env hs fb
      cases (eval e O x idx env hs fb).val with
      | none => exact h1 | some ve => exact le_trans (eval_rem_le body O x idx (ve :: env) hs _) h1
  | iter bound init step =>
      simp only [eval, min_eval_rem_fuel]; have h1 := eval_rem_le bound O x idx env hs fb
      cases (eval bound O x idx env hs fb).val with
      | none => exact h1
      | some vb =>
          have h2 := le_trans (eval_rem_le init O x idx env hs _) h1
          cases (eval init O x idx env hs (eval bound O x idx env hs fb).rem).val with
          | none => exact h2
          | some vi =>
              exact le_trans (evalIter_rem_le step O x idx env hs vb.length vi _) (min_le_right _ fb)
  | query q =>
      simp only [eval, min_eval_rem_fuel]; have h1 := eval_rem_le q O x idx env hs fb
      cases (eval q O x idx env hs fb).val with
      | none => exact h1
      | some vq =>
          cases hs with
          | nil => exact h1
          | cons fr rest =>
              rcases fr with ⟨h, hx, hidx, henv⟩; exact le_trans (eval_rem_le h O hx vq (hidx :: henv) rest _) h1
  | subCall sub argX argIdx =>
      simp only [eval, min_eval_rem_fuel]; have h1 := eval_rem_le argX O x idx env hs fb
      cases (eval argX O x idx env hs fb).val with
      | none => exact h1
      | some vx =>
          have h2 := le_trans (eval_rem_le argIdx O x idx env hs _) h1
          cases (eval argIdx O x idx env hs (eval argX O x idx env hs fb).rem).val with
          | none => exact h2
          | some vi => exact le_trans (eval_rem_le sub O vx vi [] hs _) (min_le_right _ fb)
  | substOracle body handler =>
      simp only [eval]; exact eval_rem_le body O x idx env ((handler, x, idx, env) :: hs) fb

private theorem subst_rem_budget {fb rb1 rb2 fc rc1 qb q2 : Nat}
    (hrb1 : rb1 ≤ fb) (hrb2 : rb2 ≤ rb1) (hrc1 : rc1 ≤ fc)
    (h1 : fc - rc1 ≤ (fb - rb1) + qb) (hb : (fb - rb2) + (qb + q2) ≤ fc) :
    (rb1 - rb2) + q2 ≤ rc1 := by omega

private theorem subst_rem_budget_succ {fb rb1 rb2 fc rc1 qb q2 : Nat}
    (hrb1 : rb1 ≤ fb) (hrb2 : rb2 ≤ rb1) (hrc1 : rc1 ≤ fc)
    (h1 : fc - rc1 ≤ (fb - rb1) + qb) (hb : (fb + 1 - rb2) + (qb + q2) ≤ fc + 1) :
    (rb1 - rb2) + q2 ≤ rc1 := by omega

private theorem subst_total_rem {fb rb1 rb2 fc rc1 rc2 q1 q2 : Nat}
    (hrb1 : rb1 ≤ fb) (hrb2 : rb2 ≤ rb1) (hrc1 : rc1 ≤ fc) (hrc2 : rc2 ≤ rc1)
    (h1 : rc1 - rc2 ≤ (rb1 - rb2) + q2) (h2 : fc - rc1 ≤ (fb - rb1) + q1) :
    fc - rc2 ≤ (fb - rb2) + (q1 + q2) := by omega

private theorem subst_total_rem_succ {fb rb1 rb2 fc rc1 rc2 q1 q2 : Nat}
    (hrb1 : rb1 ≤ fb) (hrb2 : rb2 ≤ rb1) (hrc1 : rc1 ≤ fc) (hrc2 : rc2 ≤ rc1)
    (h1 : rc1 - rc2 ≤ (rb1 - rb2) + q2) (h2 : fc - rc1 ≤ (fb - rb1) + q1) :
    fc + 1 - rc2 ≤ (fb + 1 - rb2) + (q1 + q2) := by omega

private theorem subst_binOp_succ {vlen fb rb1 rb2 fc rc1 rc2 qb q2 : Nat}
    (hv : vlen ≤ rb2) (hrb1 : rb1 ≤ fb) (hrb2 : rb2 ≤ rb1)
    (hrc1 : rc1 ≤ fc) (hrc2 : rc2 ≤ rc1)
    (h1 : fc - rc1 ≤ (fb - rb1) + qb) (h2 : rc1 - rc2 ≤ (rb1 - rb2) + q2)
    (hb : (fb + 1 - (rb2 - vlen)) + (qb + q2) ≤ fc + 1) :
    vlen ≤ rc2 ∧ fc + 1 - (rc2 - vlen) ≤ (fb + 1 - (rb2 - vlen)) + (qb + q2) := by omega

private theorem subst_sub1_budget {fb r1 r2 q1 q2 fc : Nat}
    (hr2 : r2 ≤ r1) (hb : (fb - r2) + (q1 + q2) ≤ fc) : (fb - r1) + q1 ≤ fc := by omega

private theorem subst_sub1_succ {fb r1 r2 q1 q2 fc : Nat}
    (hr1 : r1 ≤ fb) (hr2 : r2 ≤ r1) (hb : (fb + 1 - r2) + (q1 + q2) ≤ fc + 1) :
    (fb - r1) + q1 ≤ fc := by omega

private theorem subst_sub1_succ3 {fb r1 r3 q1 q2 q3 fc : Nat}
    (hr1 : r1 ≤ fb) (hr3 : r3 ≤ r1) (hb : (fb + 1 - r3) + (q1 + q2 + q3) ≤ fc + 1) :
    (fb - r1) + q1 ≤ fc := by omega

private theorem subst_binOp_sub2 {vlen fb rb1 rb2 fc rc1 qb q2 : Nat}
    (hrb1 : rb1 ≤ fb) (hrb2 : rb2 ≤ rb1) (hrc1 : rc1 ≤ fc)
    (h1 : fc - rc1 ≤ (fb - rb1) + qb) (hb : (fb + 1 - (rb2 - vlen)) + (qb + q2) ≤ fc + 1) :
    (rb1 - rb2) + q2 ≤ rc1 := by omega

private theorem subst_sub2_succ3 {fb rb1 rb2 rb3 fc rc1 q1 q2 q3 : Nat}
    (hrb1 : rb1 ≤ fb) (hrb2 : rb2 ≤ rb1) (hrb3 : rb3 ≤ rb2) (hrc1 : rc1 ≤ fc)
    (h1 : fc - rc1 ≤ (fb - rb1) + q1)
    (hb : (fb + 1 - rb3) + (q1 + q2 + q3) ≤ fc + 1) :
    (rb1 - rb2) + q2 ≤ rc1 := by omega

-- Universal Oracle-Substitution Simulation Theorem proved mutually on `fuel_b` bound `N`.
private theorem eval_substOracle_eq_aux (O O_virt : Oracle) (frame : HandlerFrame) (H : Nat)
    (Q : Word → Prop)
    (hFrame : ∀ q : Word, Q q →
      ∃ vh, (eval frame.1 O frame.2.1 q (frame.2.2.1 :: frame.2.2.2) [] H).val = some vh ∧
        vh.head?.getD false = O_virt q) :
    ∀ (N : Nat),
      (∀ (p : OracleProg) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
         (fuel_b fuel_c : Nat) (v : Word), fuel_b ≤ N →
         (eval p O_virt x idx env hs fuel_b).val = some v →
         (∀ q ∈ (eval p O_virt x idx env hs fuel_b).queries, Q q) →
         (fuel_b - (eval p O_virt x idx env hs fuel_b).rem) +
           (eval p O_virt x idx env hs fuel_b).queries.length * H ≤ fuel_c →
         (eval p O x idx env (hs ++ [frame]) fuel_c).val = some v ∧
         fuel_c - (eval p O x idx env (hs ++ [frame]) fuel_c).rem ≤
           (fuel_b - (eval p O_virt x idx env hs fuel_b).rem) +
             (eval p O_virt x idx env hs fuel_b).queries.length * H) ∧
      (∀ (step : OracleProg) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
         (k : Nat) (acc : Word) (rem_b rem_c : Nat) (v : Word), rem_b ≤ N →
         (evalIter step O_virt x idx env hs k acc rem_b).val = some v →
         (∀ q ∈ (evalIter step O_virt x idx env hs k acc rem_b).queries, Q q) →
         (rem_b - (evalIter step O_virt x idx env hs k acc rem_b).rem) +
           (evalIter step O_virt x idx env hs k acc rem_b).queries.length * H ≤ rem_c →
         (evalIter step O x idx env (hs ++ [frame]) k acc rem_c).val = some v ∧
         rem_c - (evalIter step O x idx env (hs ++ [frame]) k acc rem_c).rem ≤
           (rem_b - (evalIter step O_virt x idx env hs k acc rem_b).rem) +
             (evalIter step O_virt x idx env hs k acc rem_b).queries.length * H) := by
  intro N
  induction N with
  | zero =>
      refine ⟨fun p x idx env hs fuel_b fuel_c v hf hval _ _ => ?_,
        fun step x idx env hs k acc rem_b rem_c v hr hval _ _ => ?_⟩
      · obtain rfl : fuel_b = 0 := Nat.le_zero.mp hf; simp [eval] at hval
      · obtain rfl : rem_b = 0 := Nat.le_zero.mp hr
        cases k with
        | zero => simp only [evalIter, Option.some.injEq] at hval ⊢; subst hval; simp
        | succ k => simp [evalIter, eval] at hval
  | succ N ih =>
      have hev : ∀ p x idx env hs (fuel_b fuel_c : Nat) v, fuel_b ≤ N + 1 →
          (eval p O_virt x idx env hs fuel_b).val = some v →
          (∀ q ∈ (eval p O_virt x idx env hs fuel_b).queries, Q q) →
          (fuel_b - (eval p O_virt x idx env hs fuel_b).rem) +
            (eval p O_virt x idx env hs fuel_b).queries.length * H ≤ fuel_c →
          (eval p O x idx env (hs ++ [frame]) fuel_c).val = some v ∧
          fuel_c - (eval p O x idx env (hs ++ [frame]) fuel_c).rem ≤
            (fuel_b - (eval p O_virt x idx env hs fuel_b).rem) +
              (eval p O_virt x idx env hs fuel_b).queries.length * H := by
        intro p x idx env hs fuel_b fuel_c v hfb hval hQ hbudget
        cases fuel_b with
        | zero => simp [eval] at hval
        | succ fb =>
            have hfbN : fb ≤ N := by omega
            have hle1 := eval_rem_le_pred p O_virt x idx env hs fb
            have hpos : 1 ≤ fuel_c := by omega
            obtain ⟨fc, rfl⟩ : ∃ fc, fuel_c = fc + 1 := ⟨fuel_c - 1, by omega⟩
            cases p with
            | var _ | inputX | inputIdx => simp only [eval] at hval hbudget ⊢; exact ⟨hval, by omega⟩
            | constWord w =>
                simp only [eval] at hval hbudget ⊢
                by_cases hle : w.length ≤ fb
                · simp only [hle, ite_true, List.length_nil, Nat.zero_mul, Nat.add_zero] at hval hbudget ⊢
                  have hle' : w.length ≤ fc := by omega
                  simp only [hle', ite_true]
                  exact ⟨hval, by omega⟩
                · simp [hle] at hval
            | unOp op e =>
                simp only [eval, Option.map_eq_some_iff] at hval hQ hbudget ⊢
                rcases hval with ⟨u, hu, rfl⟩
                have hrem := eval_rem_le e O_virt x idx env hs fb
                have hsub := ih.1 e x idx env hs fb fc u hfbN hu hQ (by omega)
                rw [hsub.1]
                exact ⟨⟨u, rfl, rfl⟩, by have := eval_rem_le e O x idx env (hs ++ [frame]) fc; omega⟩
            | binOp op e₁ e₂ =>
                simp only [eval, min_eval_rem_fuel] at hval hQ hbudget ⊢
                cases hv1 : (eval e₁ O_virt x idx env hs fb).val with
                | none => simp [hv1] at hval
                | some v₁ =>
                    simp only [hv1] at hval hQ hbudget ⊢
                    have hrem1 := eval_rem_le e₁ O_virt x idx env hs fb
                    cases hv2 : (eval e₂ O_virt x idx env hs (eval e₁ O_virt x idx env hs fb).rem).val with
                    | none => simp [hv2] at hval
                    | some v₂ =>
                        simp only [hv2] at hval hQ hbudget ⊢
                        have hrem2 := eval_rem_le e₂ O_virt x idx env hs
                          (eval e₁ O_virt x idx env hs fb).rem
                        by_cases hle : v₁.length ≤ (eval e₂ O_virt x idx env hs
                            (eval e₁ O_virt x idx env hs fb).rem).rem
                        · simp only [hle, ite_true, List.length_append, Nat.add_mul,
                            Option.some.injEq] at hval hQ hbudget ⊢
                          subst hval
                          have hsub1 := ih.1 e₁ x idx env hs fb fc v₁ hfbN hv1
                            (fun _ hq => hQ _ (List.mem_append_left _ hq))
                            (subst_sub1_succ hrem1 (Nat.le_trans (Nat.sub_le _ v₁.length) hrem2) hbudget)
                          have hremc1 := eval_rem_le e₁ O x idx env (hs ++ [frame]) fc
                          rw [hsub1.1]; dsimp only
                          have hsub2 := ih.1 e₂ x idx env hs (eval e₁ O_virt x idx env hs fb).rem
                            (eval e₁ O x idx env (hs ++ [frame]) fc).rem v₂
                            (Nat.le_trans hrem1 hfbN) hv2
                            (fun _ hq => hQ _ (List.mem_append_right _ hq))
                            (subst_binOp_sub2 hrem1 hrem2 hremc1 hsub1.2 hbudget)
                          have hremc2 := eval_rem_le e₂ O x idx env (hs ++ [frame])
                            (eval e₁ O x idx env (hs ++ [frame]) fc).rem
                          rw [hsub2.1]; dsimp only
                          have hfin := subst_binOp_succ hle hrem1 hrem2 hremc1 hremc2 hsub1.2 hsub2.2
                            hbudget
                          simp only [hfin.1, ite_true]
                          exact ⟨trivial, hfin.2⟩
                        · simp [hle] at hval
            | ite c t fbr =>
                simp only [eval, min_eval_rem_fuel] at hval hQ hbudget ⊢
                cases hvc : (eval c O_virt x idx env hs fb).val with
                | none => simp [hvc] at hval
                | some vc =>
                    simp only [hvc, List.length_append, Nat.add_mul] at hval hQ hbudget ⊢
                    have hrem1 := eval_rem_le c O_virt x idx env hs fb
                    have hrem2 := eval_rem_le (if vc.head?.getD false then t else fbr) O_virt x idx
                      env hs (eval c O_virt x idx env hs fb).rem
                    have hsub1 := ih.1 c x idx env hs fb fc vc hfbN hvc
                      (fun _ hq => hQ _ (List.mem_append_left _ hq))
                      (subst_sub1_succ hrem1 hrem2 hbudget)
                    have hremc1 := eval_rem_le c O x idx env (hs ++ [frame]) fc
                    rw [hsub1.1]; dsimp only
                    have hsub2 := ih.1 (if vc.head?.getD false then t else fbr) x idx env hs
                      (eval c O_virt x idx env hs fb).rem
                      (eval c O x idx env (hs ++ [frame]) fc).rem v (Nat.le_trans hrem1 hfbN) hval
                      (fun _ hq => hQ _ (List.mem_append_right _ hq))
                      (subst_rem_budget_succ hrem1 hrem2 hremc1 hsub1.2 hbudget)
                    have hremc2 := eval_rem_le (if vc.head?.getD false then t else fbr) O x idx env
                      (hs ++ [frame]) (eval c O x idx env (hs ++ [frame]) fc).rem
                    exact ⟨hsub2.1, subst_total_rem_succ hrem1 hrem2 hremc1 hremc2 hsub2.2 hsub1.2⟩
            | letIn e body =>
                simp only [eval, min_eval_rem_fuel] at hval hQ hbudget ⊢
                cases hve : (eval e O_virt x idx env hs fb).val with
                | none => simp [hve] at hval
                | some ve =>
                    simp only [hve, List.length_append, Nat.add_mul] at hval hQ hbudget ⊢
                    have hrem1 := eval_rem_le e O_virt x idx env hs fb
                    have hrem2 := eval_rem_le body O_virt x idx (ve :: env) hs
                      (eval e O_virt x idx env hs fb).rem
                    have hsub1 := ih.1 e x idx env hs fb fc ve hfbN hve
                      (fun _ hq => hQ _ (List.mem_append_left _ hq))
                      (subst_sub1_succ hrem1 hrem2 hbudget)
                    have hremc1 := eval_rem_le e O x idx env (hs ++ [frame]) fc
                    rw [hsub1.1]; dsimp only
                    have hsub2 := ih.1 body x idx (ve :: env) hs (eval e O_virt x idx env hs fb).rem
                      (eval e O x idx env (hs ++ [frame]) fc).rem v (Nat.le_trans hrem1 hfbN) hval
                      (fun _ hq => hQ _ (List.mem_append_right _ hq))
                      (subst_rem_budget_succ hrem1 hrem2 hremc1 hsub1.2 hbudget)
                    have hremc2 := eval_rem_le body O x idx (ve :: env) (hs ++ [frame])
                      (eval e O x idx env (hs ++ [frame]) fc).rem
                    exact ⟨hsub2.1, subst_total_rem_succ hrem1 hrem2 hremc1 hremc2 hsub2.2 hsub1.2⟩
            | iter bound init step =>
                simp only [eval, min_eval_rem_fuel] at hval hQ hbudget ⊢
                cases hvb : (eval bound O_virt x idx env hs fb).val with
                | none => simp [hvb] at hval
                | some vb =>
                    simp only [hvb] at hval hQ hbudget ⊢
                    have hrem1 := eval_rem_le bound O_virt x idx env hs fb
                    cases hvi : (eval init O_virt x idx env hs (eval bound O_virt x idx env hs fb).rem).val with
                    | none => simp [hvi] at hval
                    | some vi =>
                        simp only [hvi, List.length_append, Nat.add_mul] at hval hQ hbudget ⊢
                        have hrem2 := eval_rem_le init O_virt x idx env hs
                          (eval bound O_virt x idx env hs fb).rem
                        have hmin2b : min (eval init O_virt x idx env hs
                            (eval bound O_virt x idx env hs fb).rem).rem fb =
                            (eval init O_virt x idx env hs (eval bound O_virt x idx env hs fb).rem).rem := by omega
                        rw [hmin2b] at hval hQ hbudget ⊢
                        have hrem3 := evalIter_rem_le step O_virt x idx env hs vb.length vi
                          (eval init O_virt x idx env hs (eval bound O_virt x idx env hs fb).rem).rem
                        have hsub1 := ih.1 bound x idx env hs fb fc vb hfbN hvb
                          (fun _ hq => hQ _ (List.mem_append_left _ (List.mem_append_left _ hq)))
                          (subst_sub1_succ3 hrem1 (Nat.le_trans hrem3 hrem2) hbudget)
                        have hremc1 := eval_rem_le bound O x idx env (hs ++ [frame]) fc
                        rw [hsub1.1]; dsimp only
                        have hsub2 := ih.1 init x idx env hs (eval bound O_virt x idx env hs fb).rem
                          (eval bound O x idx env (hs ++ [frame]) fc).rem vi
                          (Nat.le_trans hrem1 hfbN) hvi
                          (fun _ hq => hQ _ (List.mem_append_left _ (List.mem_append_right _ hq)))
                          (subst_sub2_succ3 hrem1 hrem2 hrem3 hremc1 hsub1.2 hbudget)
                        have hremc2 := eval_rem_le init O x idx env (hs ++ [frame])
                          (eval bound O x idx env (hs ++ [frame]) fc).rem
                        rw [hsub2.1]; dsimp only
                        have hmin2c : min (eval init O x idx env (hs ++ [frame])
                            (eval bound O x idx env (hs ++ [frame]) fc).rem).rem fc =
                            (eval init O x idx env (hs ++ [frame])
                              (eval bound O x idx env (hs ++ [frame]) fc).rem).rem :=
                          min_eq_left (Nat.le_trans hremc2 hremc1)
                        rw [hmin2c]
                        have h12 := subst_total_rem hrem1 hrem2 hremc1 hremc2 hsub2.2 hsub1.2
                        have hsub3 := ih.2 step x idx env hs vb.length vi
                          (eval init O_virt x idx env hs (eval bound O_virt x idx env hs fb).rem).rem
                          (eval init O x idx env (hs ++ [frame])
                            (eval bound O x idx env (hs ++ [frame]) fc).rem).rem v
                          (Nat.le_trans (Nat.le_trans hrem2 hrem1) hfbN) hval
                          (fun _ hq => hQ _ (List.mem_append_right _ hq))
                          (subst_rem_budget_succ (Nat.le_trans hrem2 hrem1) hrem3
                            (Nat.le_trans hremc2 hremc1) h12 (by simpa only [Nat.add_assoc] using hbudget))
                        have hremc3 := evalIter_rem_le step O x idx env (hs ++ [frame]) vb.length vi
                          (eval init O x idx env (hs ++ [frame])
                            (eval bound O x idx env (hs ++ [frame]) fc).rem).rem
                        exact ⟨hsub3.1, (by
                          simpa only [Nat.add_assoc] using subst_total_rem_succ
                            (Nat.le_trans hrem2 hrem1) hrem3 (Nat.le_trans hremc2 hremc1) hremc3
                            hsub3.2 h12)⟩
            | query q =>
                simp only [eval, min_eval_rem_fuel] at hval hQ hbudget ⊢
                cases hvq : (eval q O_virt x idx env hs fb).val with
                | none => simp [hvq] at hval
                | some vq =>
                    simp only [hvq] at hval hQ hbudget ⊢
                    have hrem1 := eval_rem_le q O_virt x idx env hs fb
                    cases hs with
                    | nil =>
                        simp only [List.length_append, List.length_singleton, Nat.add_mul,
                          Nat.one_mul, Option.some.injEq] at hval hQ hbudget ⊢
                        subst hval
                        rcases frame with ⟨fh, fhx, fhidx, fhenv⟩
                        have hsub1 := ih.1 q x idx env [] fb fc vq hfbN hvq
                          (fun _ hw => hQ _ (List.mem_append_left _ hw)) (by omega)
                        have hremc1 := eval_rem_le q O x idx env [(fh, fhx, fhidx, fhenv)] fc
                        simp only [List.nil_append] at hsub1 ⊢
                        rw [hsub1.1]; dsimp only
                        obtain ⟨vh, hvh, hbit⟩ := hFrame vq (hQ vq (by simp))
                        have hHle : H ≤ (eval q O x idx env [(fh, fhx, fhidx, fhenv)] fc).rem := by omega
                        have hmono := eval_mono_fuel_le hvh hHle
                        have hremH := eval_rem_le fh O fhx vq (fhidx :: fhenv) [] H
                        simp only [hmono.1, Option.map_some, hbit, true_and]
                        rw [hmono.2.2]; omega
                    | cons fr rest =>
                        rcases fr with ⟨h, hx, hidx, henv⟩
                        simp only [List.length_append, Nat.add_mul, Option.map_eq_some_iff] at hval hQ hbudget ⊢
                        rcases hval with ⟨vh, hvh, rfl⟩
                        have hrem2 := eval_rem_le h O_virt hx vq (hidx :: henv) rest
                          (eval q O_virt x idx env ((h, hx, hidx, henv) :: rest) fb).rem
                        have hsub1 := ih.1 q x idx env ((h, hx, hidx, henv) :: rest) fb fc vq hfbN hvq
                          (fun _ hw => hQ _ (List.mem_append_left _ hw)) (by omega)
                        have hremc1 := eval_rem_le q O x idx env
                          (((h, hx, hidx, henv) :: rest) ++ [frame]) fc
                        rw [hsub1.1]; dsimp only
                        have hsub2 := ih.1 h hx vq (hidx :: henv) rest
                          (eval q O_virt x idx env ((h, hx, hidx, henv) :: rest) fb).rem
                          (eval q O x idx env (((h, hx, hidx, henv) :: rest) ++ [frame]) fc).rem
                          vh (by omega) hvh (fun _ hw => hQ _ (List.mem_append_right _ hw)) (by omega)
                        have hremc2 := eval_rem_le h O hx vq (hidx :: henv) (rest ++ [frame])
                          (eval q O x idx env (((h, hx, hidx, henv) :: rest) ++ [frame]) fc).rem
                        simp only [List.cons_append] at hsub1 hremc1 hsub2 hremc2 ⊢
                        rw [hsub2.1]
                        exact ⟨rfl, by omega⟩
            | subCall sub argX argIdx =>
                simp only [eval, min_eval_rem_fuel] at hval hQ hbudget ⊢
                cases hvx : (eval argX O_virt x idx env hs fb).val with
                | none => simp [hvx] at hval
                | some vx =>
                    simp only [hvx] at hval hQ hbudget ⊢
                    have hrem1 := eval_rem_le argX O_virt x idx env hs fb
                    cases hvi : (eval argIdx O_virt x idx env hs (eval argX O_virt x idx env hs fb).rem).val with
                    | none => simp [hvi] at hval
                    | some vi =>
                        simp only [hvi, List.length_append, Nat.add_mul] at hval hQ hbudget ⊢
                        have hrem2 := eval_rem_le argIdx O_virt x idx env hs
                          (eval argX O_virt x idx env hs fb).rem
                        have hmin2b : min (eval argIdx O_virt x idx env hs
                            (eval argX O_virt x idx env hs fb).rem).rem fb =
                            (eval argIdx O_virt x idx env hs (eval argX O_virt x idx env hs fb).rem).rem := by omega
                        rw [hmin2b] at hval hQ hbudget ⊢
                        have hrem3 := eval_rem_le sub O_virt vx vi [] hs
                          (eval argIdx O_virt x idx env hs (eval argX O_virt x idx env hs fb).rem).rem
                        have hsub1 := ih.1 argX x idx env hs fb fc vx hfbN hvx
                          (fun _ hq => hQ _ (List.mem_append_left _ (List.mem_append_left _ hq)))
                          (subst_sub1_succ3 hrem1 (Nat.le_trans hrem3 hrem2) hbudget)
                        have hremc1 := eval_rem_le argX O x idx env (hs ++ [frame]) fc
                        rw [hsub1.1]; dsimp only
                        have hsub2 := ih.1 argIdx x idx env hs (eval argX O_virt x idx env hs fb).rem
                          (eval argX O x idx env (hs ++ [frame]) fc).rem vi
                          (Nat.le_trans hrem1 hfbN) hvi
                          (fun _ hq => hQ _ (List.mem_append_left _ (List.mem_append_right _ hq)))
                          (subst_sub2_succ3 hrem1 hrem2 hrem3 hremc1 hsub1.2 hbudget)
                        have hremc2 := eval_rem_le argIdx O x idx env (hs ++ [frame])
                          (eval argX O x idx env (hs ++ [frame]) fc).rem
                        rw [hsub2.1]; dsimp only
                        have hmin2c : min (eval argIdx O x idx env (hs ++ [frame])
                            (eval argX O x idx env (hs ++ [frame]) fc).rem).rem fc =
                            (eval argIdx O x idx env (hs ++ [frame])
                              (eval argX O x idx env (hs ++ [frame]) fc).rem).rem :=
                          min_eq_left (Nat.le_trans hremc2 hremc1)
                        rw [hmin2c]
                        have h12 := subst_total_rem hrem1 hrem2 hremc1 hremc2 hsub2.2 hsub1.2
                        have hsub3 := ih.1 sub vx vi [] hs
                          (eval argIdx O_virt x idx env hs (eval argX O_virt x idx env hs fb).rem).rem
                          (eval argIdx O x idx env (hs ++ [frame])
                            (eval argX O x idx env (hs ++ [frame]) fc).rem).rem v
                          (Nat.le_trans (Nat.le_trans hrem2 hrem1) hfbN) hval
                          (fun _ hq => hQ _ (List.mem_append_right _ hq))
                          (subst_rem_budget_succ (Nat.le_trans hrem2 hrem1) hrem3
                            (Nat.le_trans hremc2 hremc1) h12 (by simpa only [Nat.add_assoc] using hbudget))
                        have hremc3 := eval_rem_le sub O vx vi [] (hs ++ [frame])
                          (eval argIdx O x idx env (hs ++ [frame])
                            (eval argX O x idx env (hs ++ [frame]) fc).rem).rem
                        exact ⟨hsub3.1, (by
                          simpa only [Nat.add_assoc] using subst_total_rem_succ
                            (Nat.le_trans hrem2 hrem1) hrem3 (Nat.le_trans hremc2 hremc1) hremc3
                            hsub3.2 h12)⟩
            | substOracle body handler =>
                simp only [eval] at hval hQ hbudget ⊢
                have hrem1 := eval_rem_le body O_virt x idx env ((handler, x, idx, env) :: hs) fb
                have hsub := ih.1 body x idx env ((handler, x, idx, env) :: hs) fb fc v hfbN hval
                  hQ (by omega)
                have hremc := eval_rem_le body O x idx env
                  (((handler, x, idx, env) :: hs) ++ [frame]) fc
                exact ⟨hsub.1, by simp only [List.cons_append] at hsub hremc ⊢; omega⟩
      refine ⟨hev, fun step x idx env hs k acc rem_b rem_c v hr hval hQ hbudget => ?_⟩
      induction k generalizing acc rem_b rem_c with
      | zero => simp only [evalIter, Option.some.injEq] at hval ⊢; subst hval; simp
      | succ k ihk =>
          simp only [evalIter, min_eval_rem_fuel] at hval hQ hbudget ⊢
          cases hvs : (eval step O_virt x idx (acc :: env) hs rem_b).val with
          | none => simp [hvs] at hval
          | some acc' =>
              simp only [hvs, List.length_append, Nat.add_mul] at hval hQ hbudget ⊢
              have hrem1 := eval_rem_le step O_virt x idx (acc :: env) hs rem_b
              have hrem2 := evalIter_rem_le step O_virt x idx env hs k acc'
                (eval step O_virt x idx (acc :: env) hs rem_b).rem
              have hsub1 := hev step x idx (acc :: env) hs rem_b rem_c acc' hr hvs
                (fun _ hq => hQ _ (List.mem_append_left _ hq))
                (subst_sub1_budget hrem2 hbudget)
              have hremc1 := eval_rem_le step O x idx (acc :: env) (hs ++ [frame]) rem_c
              rw [hsub1.1]; dsimp only
              have hsub2 := ihk acc' (eval step O_virt x idx (acc :: env) hs rem_b).rem
                (eval step O x idx (acc :: env) (hs ++ [frame]) rem_c).rem
                (Nat.le_trans hrem1 hr) hval
                (fun _ hq => hQ _ (List.mem_append_right _ hq))
                (subst_rem_budget hrem1 hrem2 hremc1 hsub1.2 hbudget)
              have hremc2 := evalIter_rem_le step O x idx env (hs ++ [frame]) k acc'
                (eval step O x idx (acc :: env) (hs ++ [frame]) rem_c).rem
              exact ⟨hsub2.1, subst_total_rem hrem1 hrem2 hremc1 hremc2 hsub2.2 hsub1.2⟩

/-- Golden Invariant 6 (Universal Oracle-Substitution Theorem): if `handler` faithfully computes
`O_virt q` on every query `q` satisfying `Q q` (including every query issued by `body`) in at most
`H` steps under external oracle `O`, then `substOracle body handler` faithfully simulates `body`
running against `O_virt` in at most `fuel_b * (H + 1) + 1` steps. -/
theorem eval_substOracle_eq {body handler : OracleProg} {O O_virt : Oracle}
    {x idx : Word} {env : List Word} {fuel_b H fuel_c : Nat} {v : Word} {Q : Word → Prop}
    (hBody : (eval body O_virt x idx env [] fuel_b).val = some v)
    (hQ : ∀ q ∈ (eval body O_virt x idx env [] fuel_b).queries, Q q)
    (hHandler : ∀ q : Word, Q q →
      ∃ vh, (eval handler O x q (idx :: env) [] H).val = some vh ∧
        vh.head?.getD false = O_virt q)
    (hFuel : fuel_b * (H + 1) + 1 ≤ fuel_c) :
    (eval (.substOracle body handler) O x idx env [] fuel_c).val = some v := by
  obtain ⟨fc, rfl⟩ : ∃ fc, fuel_c = fc + 1 := ⟨fuel_c - 1, by omega⟩
  simp only [eval]
  have hq := eval_queries_length_le body O_virt x idx env [] fuel_b
  have hsub : fuel_b - (eval body O_virt x idx env [] fuel_b).rem ≤ fuel_b := Nat.sub_le _ _
  have hbud : (fuel_b - (eval body O_virt x idx env [] fuel_b).rem) +
      (eval body O_virt x idx env [] fuel_b).queries.length * H ≤ fc := by
    have hmul : (eval body O_virt x idx env [] fuel_b).queries.length * H ≤ fuel_b * H :=
      Nat.mul_le_mul_right H hq
    have hexp : fuel_b * (H + 1) = fuel_b * H + fuel_b := Nat.mul_succ fuel_b H
    omega
  exact ((eval_substOracle_eq_aux O O_virt (handler, x, idx, env) H Q hHandler fuel_b).1
    body x idx env [] fuel_b fc v (le_refl fuel_b) hBody hQ hbud).1

/-! ### Constructive Countability of `PolyBound`, `DepthExpr`, and `OracleProg` -/

/-- Constructive encoding of `PolyBound` into `Nat`. -/
def encodePolyBound (p : PolyBound) : Nat :=
  Nat.pair p.coeff (Nat.pair p.deg p.const)

/-- Constructive decoding of `PolyBound` from `Nat`. -/
def decodePolyBound (n : Nat) : PolyBound :=
  let (c, rest) := Nat.unpair n
  let (d, k) := Nat.unpair rest
  ⟨c, d, k⟩

/-- Round-trip law for `PolyBound` encoding. -/
theorem decodePolyBound_encodePolyBound (p : PolyBound) :
    decodePolyBound (encodePolyBound p) = p := by
  cases p; simp [encodePolyBound, decodePolyBound]

/-- `PolyBound` is constructively `Encodable` (hence `Countable`). -/
instance : Encodable PolyBound where
  encode := encodePolyBound
  decode n := some (decodePolyBound n)
  encodek p := by simp [decodePolyBound_encodePolyBound]

/-- Constructive Cantor-pairing encoding of `List Nat` into `Nat`. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | a :: as => Nat.pair a (encodeNatList as) + 1

/-- Injectivity of `encodeNatList`. -/
theorem encodeNatList_injective : Function.Injective encodeNatList := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp [encodeNatList] at h; rfl
  | cons a as ih =>
      intro ys h
      cases ys with
      | nil => simp [encodeNatList] at h
      | cons b bs =>
          simp only [encodeNatList, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
          rw [h.1, ih h.2]

/-- Constructive encoding of `Word` into `Nat`. -/
def encodeWord (w : Word) : Nat := encodeNatList (w.map fun b => if b then 1 else 0)

/-- Injectivity of `encodeWord`. -/
theorem encodeWord_injective : Function.Injective encodeWord := by
  intro u v h
  have hmap := encodeNatList_injective h
  clear h
  induction u generalizing v with
  | nil => cases v <;> simp at hmap; rfl
  | cons a as ih =>
      cases v with
      | nil => simp at hmap
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          have hab : a = b := by cases a <;> cases b <;> simp at hmap ⊢
          rw [hab, ih hmap.2]

/-- Constructive encoding of `DepthExpr` into `Nat` via Cantor pairing. -/
def encodeDepthExpr : DepthExpr → Nat
  | .const c => Nat.pair 0 c
  | .var => Nat.pair 1 0
  | .add a b => Nat.pair 2 (Nat.pair (encodeDepthExpr a) (encodeDepthExpr b))
  | .mul a b => Nat.pair 3 (Nat.pair (encodeDepthExpr a) (encodeDepthExpr b))
  | .patch tbl rest => Nat.pair 4 (Nat.pair (encodeNatList tbl) (encodeDepthExpr rest))
  | .comp o i => Nat.pair 5 (Nat.pair (encodeDepthExpr o) (encodeDepthExpr i))

/-- Constructive injectivity of `encodeDepthExpr`. -/
theorem encodeDepthExpr_injective : Function.Injective encodeDepthExpr := by
  intro d₁
  induction d₁ with
  | const c₁ =>
      intro d₂ h; cases d₂ <;> simp [encodeDepthExpr, Nat.pair_eq_pair] at h; subst h; rfl
  | var =>
      intro d₂ h; cases d₂ <;> simp [encodeDepthExpr, Nat.pair_eq_pair] at h; rfl
  | add a₁ b₁ iha ihb =>
      intro d₂ h; cases d₂ <;> simp [encodeDepthExpr, Nat.pair_eq_pair] at h
      rw [iha h.1, ihb h.2]
  | mul a₁ b₁ iha ihb =>
      intro d₂ h; cases d₂ <;> simp [encodeDepthExpr, Nat.pair_eq_pair] at h
      rw [iha h.1, ihb h.2]
  | patch t₁ r₁ ihr =>
      intro d₂ h; cases d₂ <;> simp [encodeDepthExpr, Nat.pair_eq_pair] at h
      rw [encodeNatList_injective h.1, ihr h.2]
  | comp o₁ i₁ iho ihi =>
      intro d₂ h; cases d₂ <;> simp [encodeDepthExpr, Nat.pair_eq_pair] at h
      rw [iho h.1, ihi h.2]

/-- `DepthExpr` is `Countable`. -/
instance : Countable DepthExpr :=
  Function.Injective.countable encodeDepthExpr_injective

/-- Constructive encoding of `UnOp` into `Nat`. -/
def encodeUnOp : UnOp → Nat
  | .cons false => 0
  | .cons true => 1
  | .tail => 2
  | .headBit => 3
  | .isNil => 4

/-- Injectivity of `encodeUnOp`. -/
theorem encodeUnOp_injective : Function.Injective encodeUnOp := by
  have hdec : ∀ op : UnOp,
      (match encodeUnOp op with
       | 0 => UnOp.cons false | 1 => .cons true | 2 => .tail | 3 => .headBit | _ => .isNil) = op := by
    rintro (_ | _ | _ | _)
    · rename_i b; cases b <;> rfl
    · rfl
    · rfl
    · rfl
  intro a b h
  rw [← hdec a, ← hdec b, h]

/-- Constructive encoding of `BinOp` into `Nat`. -/
def encodeBinOp : BinOp → Nat
  | .append => 0
  | .eqWord => 1

/-- Injectivity of `encodeBinOp`. -/
theorem encodeBinOp_injective : Function.Injective encodeBinOp := by
  intro a b h; cases a <;> cases b <;> simp [encodeBinOp] at h ⊢

/-- Constructive encoding of `OracleProg` into `Nat` via Cantor pairing. -/
def encodeOracleProg : OracleProg → Nat
  | .var k => Nat.pair 0 k
  | .inputX => Nat.pair 1 0
  | .inputIdx => Nat.pair 2 0
  | .constWord w => Nat.pair 3 (encodeWord w)
  | .unOp op e => Nat.pair 4 (Nat.pair (encodeUnOp op) (encodeOracleProg e))
  | .binOp op e₁ e₂ => Nat.pair 5 (Nat.pair (encodeBinOp op)
      (Nat.pair (encodeOracleProg e₁) (encodeOracleProg e₂)))
  | .ite c t f => Nat.pair 6 (Nat.pair (encodeOracleProg c)
      (Nat.pair (encodeOracleProg t) (encodeOracleProg f)))
  | .letIn e b => Nat.pair 7 (Nat.pair (encodeOracleProg e) (encodeOracleProg b))
  | .iter b i s => Nat.pair 8 (Nat.pair (encodeOracleProg b)
      (Nat.pair (encodeOracleProg i) (encodeOracleProg s)))
  | .query q => Nat.pair 9 (encodeOracleProg q)
  | .subCall s ax ai => Nat.pair 10 (Nat.pair (encodeOracleProg s)
      (Nat.pair (encodeOracleProg ax) (encodeOracleProg ai)))
  | .substOracle b h => Nat.pair 11 (Nat.pair (encodeOracleProg b) (encodeOracleProg h))

/-- Constructive injectivity of `encodeOracleProg`. -/
theorem encodeOracleProg_injective : Function.Injective encodeOracleProg := by
  intro p₁
  induction p₁ with
  | var k =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h; subst h; rfl
  | inputX =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h; rfl
  | inputIdx =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h; rfl
  | constWord w =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h
      exact congrArg OracleProg.constWord (encodeWord_injective h)
  | unOp op e ihe =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h
      rw [encodeUnOp_injective h.1, ihe h.2]
  | binOp op e₁ e₂ ih1 ih2 =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h
      rw [encodeBinOp_injective h.1, ih1 h.2.1, ih2 h.2.2]
  | ite c t f ihc iht ihf =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h
      rw [ihc h.1, iht h.2.1, ihf h.2.2]
  | letIn e b ihe ihb =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h
      rw [ihe h.1, ihb h.2]
  | iter b i s ihb ihi ihs =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h
      rw [ihb h.1, ihi h.2.1, ihs h.2.2]
  | query q ihq =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h; rw [ihq h]
  | subCall s ax ai ihs ihx ihi =>
      intro p₂ h; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h
      rw [ihs h.1, ihx h.2.1, ihi h.2.2]
  | substOracle b h ihb ihh =>
      intro p₂ h0; cases p₂ <;> simp [encodeOracleProg, Nat.pair_eq_pair] at h0
      rw [ihb h0.1, ihh h0.2]

/-- `OracleProg` is `Countable`. -/
instance : Countable OracleProg :=
  Function.Injective.countable encodeOracleProg_injective

/-! ## Section 3: Verified Zero-Query `OracleProg` Subroutines -/

/-- Boolean negation on the head bit of `e`: returns `[!(head e)]`. -/
def progBoolNot (e : OracleProg) : OracleProg :=
  .ite e (.constWord [false]) (.constWord [true])

/-- Exact evaluation of `progBoolNot` on a halting subexpression `e`. -/
theorem eval_progBoolNot {e : OracleProg} {O : Oracle} {x idx : Word} {env : List Word}
    {hs : List HandlerFrame} {fuel_e fuel : Nat} {v : Word}
    (he : (eval e O x idx env hs fuel_e).val = some v) (hf : fuel_e + 3 ≤ fuel) :
    (eval (progBoolNot e) O x idx env hs fuel).val = some [!v.head?.getD false] := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  simp only [progBoolNot, eval, min_eval_rem_fuel]
  have hmono := eval_mono_fuel_le he (by omega : fuel_e ≤ f)
  rw [hmono.1]
  have hrem : 2 ≤ (eval e O x idx env hs f).rem := by rw [hmono.2.2]; omega
  obtain ⟨r, hr⟩ : ∃ r, (eval e O x idx env hs f).rem = r + 2 :=
    ⟨(eval e O x idx env hs f).rem - 2, by omega⟩
  rw [hr]
  cases hb : v.head?.getD false <;> simp [hb, eval]

/-- Pure subroutine `progToUnary`: given `inputX = w`, returns `unaryWord w.length` (`true^{|w|}`)
in `2 * |w| + 4` steps with zero oracle queries. -/
def progToUnary : OracleProg :=
  .iter .inputX (.constWord []) (.cons true (.var 0))

-- Loop invariant for `progToUnary`.
private theorem evalIter_cons_true (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) :
    ∀ (k : Nat) (acc : Word) (rem : Nat), 2 * k ≤ rem →
      (evalIter (.cons true (.var 0)) O x idx env hs k acc rem).val =
        some (List.replicate k true ++ acc) := by
  intro k
  induction k with
  | zero => intro acc rem _; simp [evalIter]
  | succ k ih =>
      intro acc rem hrem
      obtain ⟨r, rfl⟩ : ∃ r, rem = r + 2 := ⟨rem - 2, by omega⟩
      simp only [evalIter, OracleProg.cons, eval, UnOp.apply, List.getD_cons_zero, Option.map_some]
      have hmin : min r (r + 2) = r := by omega
      rw [hmin, ih (true :: acc) r (by omega)]
      congr 1
      rw [List.replicate_succ', List.append_assoc]; rfl

/-- Exact specification of `progToUnary`: returns `unaryWord x.length` in `2 * x.length + 4` steps. -/
theorem eval_progToUnary (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
    (fuel : Nat) (hf : 2 * x.length + 4 ≤ fuel) :
    (eval progToUnary O x idx env hs fuel).val = some (unaryWord x.length) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, by omega⟩
  obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
  simp only [progToUnary, eval]
  have hmin1 : min (f2 + 1) (f2 + 2) = f2 + 1 := by omega
  have hmin2 : min f2 (f2 + 2) = f2 := by omega
  rw [hmin1]
  simp only [eval, List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero]
  rw [hmin2]
  simpa [unaryWord] using evalIter_cons_true O x idx env hs x.length [] f2 (by omega)

/-- Pure subroutine `progEqLenCore`: compares `(inputX).length = (inputIdx).length` by converting
both to unary (`true^{|x|}`, `true^{|idx|}`) and applying `eqWord`. -/
def progEqLenCore : OracleProg :=
  .eqWord progToUnary (.subCall progToUnary .inputIdx (.constWord []))

/-- Exact specification of `progEqLenCore`: returns `[decide (x.length = idx.length)]` in
`3 * x.length + 2 * idx.length + 14` steps. -/
theorem eval_progEqLenCore (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
    (fuel : Nat) (hf : 3 * x.length + 2 * idx.length + 14 ≤ fuel) :
    (eval progEqLenCore O x idx env hs fuel).val = some [decide (x.length = idx.length)] := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  simp only [progEqLenCore, OracleProg.eqWord, eval, min_eval_rem_fuel]
  have h1 := eval_progToUnary O x idx env hs (2 * x.length + 4) (le_refl _)
  have hmono1 := eval_mono_fuel_le h1 (by omega : 2 * x.length + 4 ≤ f)
  rw [hmono1.1]
  have hrem1 : 2 * idx.length + 7 + x.length ≤ (eval progToUnary O x idx env hs f).rem := by
    rw [hmono1.2.2]; omega
  have hsub : (eval (.subCall progToUnary .inputIdx (.constWord [])) O x idx env hs
      (2 * idx.length + 7)).val = some (unaryWord idx.length) := by
    simp only [eval]
    have hm1 : min (2 * idx.length + 5) (2 * idx.length + 6) = 2 * idx.length + 5 := by omega
    have hm2 : min (2 * idx.length + 4) (2 * idx.length + 6) = 2 * idx.length + 4 := by omega
    rw [hm1]
    simp only [eval, List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero]
    rw [hm2]
    exact eval_progToUnary O idx [] [] hs (2 * idx.length + 4) (le_refl _)
  have hmono2 := eval_mono_fuel_le hsub (by omega : 2 * idx.length + 7 ≤
    (eval progToUnary O x idx env hs f).rem)
  rw [hmono2.1]
  have hrem2 : (unaryWord x.length).length ≤
      (eval (.subCall progToUnary .inputIdx (.constWord [])) O x idx env hs
        (eval progToUnary O x idx env hs f).rem).rem := by
    rw [hmono2.2.2, unaryWord_length]; omega
  simp only [hrem2, ite_true, BinOp.apply, Option.some.injEq, List.cons.injEq, and_true,
    decide_eq_decide]
  constructor
  · intro h; simpa [unaryWord] using congrArg List.length h
  · intro h; simp [unaryWord, h]

/-- Helper calling `progEqLenCore` on two arbitrary subexpressions `e₁, e₂`. -/
def progEqLen (e₁ e₂ : OracleProg) : OracleProg :=
  .subCall progEqLenCore e₁ e₂

/-- Exact specification of `progEqLen e₁ e₂`. -/
theorem eval_progEqLen {e₁ e₂ : OracleProg} {O : Oracle} {x idx : Word} {env : List Word}
    {hs : List HandlerFrame} {f₁ f₂ fuel : Nat} {v₁ v₂ : Word}
    (h1 : (eval e₁ O x idx env hs f₁).val = some v₁)
    (h2 : (eval e₂ O x idx env hs f₂).val = some v₂)
    (hf : f₁ + f₂ + 3 * v₁.length + 2 * v₂.length + 15 ≤ fuel) :
    (eval (progEqLen e₁ e₂) O x idx env hs fuel).val = some [decide (v₁.length = v₂.length)] := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  simp only [progEqLen, eval, min_eval_rem_fuel]
  have hm1 := eval_mono_fuel_le h1 (by omega : f₁ ≤ f)
  rw [hm1.1]
  have hr1 : f₂ + 3 * v₁.length + 2 * v₂.length + 14 ≤ (eval e₁ O x idx env hs f).rem := by
    rw [hm1.2.2]; omega
  have hm2 := eval_mono_fuel_le h2 (by omega : f₂ ≤ (eval e₁ O x idx env hs f).rem)
  rw [hm2.1]
  have hmin : min (eval e₂ O x idx env hs (eval e₁ O x idx env hs f).rem).rem f =
      (eval e₂ O x idx env hs (eval e₁ O x idx env hs f).rem).rem := by
    have := eval_rem_le e₁ O x idx env hs f
    have := eval_rem_le e₂ O x idx env hs (eval e₁ O x idx env hs f).rem
    omega
  rw [hmin]
  have hr2 : 3 * v₁.length + 2 * v₂.length + 14 ≤
      (eval e₂ O x idx env hs (eval e₁ O x idx env hs f).rem).rem := by
    rw [hm2.2.2]; omega
  exact eval_progEqLenCore O v₁ v₂ [] hs _ hr2

/-- Pure subroutine `progAllFalseCore`: given `inputX = w`, returns
`[decide (w = List.replicate w.length false)]` by checking `w = false^{|w|}` via `iter`. -/
def progAllFalseCore : OracleProg :=
  .eqWord .inputX (.iter .inputX (.constWord []) (.cons false (.var 0)))

-- Loop invariant for `cons false`.
private theorem evalIter_cons_false (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) :
    ∀ (k : Nat) (acc : Word) (rem : Nat), 2 * k ≤ rem →
      (evalIter (.cons false (.var 0)) O x idx env hs k acc rem).val =
        some (List.replicate k false ++ acc) := by
  intro k
  induction k with
  | zero => intro acc rem _; simp [evalIter]
  | succ k ih =>
      intro acc rem hrem
      obtain ⟨r, rfl⟩ : ∃ r, rem = r + 2 := ⟨rem - 2, by omega⟩
      simp only [evalIter, OracleProg.cons, eval, UnOp.apply, List.getD_cons_zero, Option.map_some]
      have hmin : min r (r + 2) = r := by omega
      rw [hmin, ih (false :: acc) r (by omega)]
      congr 1
      rw [List.replicate_succ', List.append_assoc]; rfl

/-- Exact specification of `progAllFalseCore`: returns `[decide (x = List.replicate x.length false)]`
in `3 * x.length + 7` steps. -/
theorem eval_progAllFalseCore (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
    (fuel : Nat) (hf : 3 * x.length + 7 ≤ fuel) :
    (eval progAllFalseCore O x idx env hs fuel).val =
      some [decide (x = List.replicate x.length false)] := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, by omega⟩
  simp only [progAllFalseCore, OracleProg.eqWord, eval]
  have hmin1 : min f1 (f1 + 1) = f1 := by omega
  rw [hmin1]
  have hiter : (eval (.iter .inputX (.constWord []) (.cons false (.var 0))) O x idx env hs
      (2 * x.length + 4)).val = some (List.replicate x.length false) := by
    simp only [eval]
    have hm1 : min (2 * x.length + 2) (2 * x.length + 3) = 2 * x.length + 2 := by omega
    have hm2 : min (2 * x.length + 1) (2 * x.length + 3) = 2 * x.length + 1 := by omega
    rw [hm1]
    simp only [eval, List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero]
    rw [hm2]
    simpa using evalIter_cons_false O x idx env hs x.length [] (2 * x.length + 1) (by omega)
  have hmono := eval_mono_fuel_le hiter (by omega : 2 * x.length + 4 ≤ f1)
  rw [hmono.1]
  have hrem : x.length ≤ (eval (.iter .inputX (.constWord []) (.cons false (.var 0))) O x idx env hs
      f1).rem := by rw [hmono.2.2]; omega
  simp [hrem, BinOp.apply]

/-- Exact length test for a fixed constant `k`: returns `[decide (x.length = k)]`. -/
def progHasLenConst (k : Nat) : OracleProg :=
  progEqLen .inputX (.constWord (unaryWord k))

/-- Exact specification of `progHasLenConst k`. -/
theorem eval_progHasLenConst (k : Nat) (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) (fuel : Nat) (hf : 3 * x.length + 3 * k + 18 ≤ fuel) :
    (eval (progHasLenConst k) O x idx env hs fuel).val = some [decide (x.length = k)] := by
  have h1 : (eval .inputX O x idx env hs 1).val = some x := by simp [eval]
  have h2 : (eval (.constWord (unaryWord k)) O x idx env hs (k + 1)).val = some (unaryWord k) := by
    simp [eval]
  have h := eval_progEqLen h1 h2 (fuel := fuel) (by simp; omega)
  simpa [progHasLenConst] using h

/-- Finite-prefix lookup compiler for `DepthExpr.patch`: checks `|x| = idx0, idx0 + 1, ...` and emits
`unaryWord tbl[m]`, falling through to `restProg` when `|x| ≥ idx0 + tbl.length`. -/
def compilePatchChain (idx0 : Nat) : List Nat → OracleProg → OracleProg
  | [], restProg => restProg
  | c :: cs, restProg =>
      .ite (progHasLenConst idx0) (.constWord (unaryWord c))
        (compilePatchChain (idx0 + 1) cs restProg)

/-- Compile any `DepthExpr` into a pure zero-query `OracleProg` computing `unaryWord (d.eval x.length)`. -/
def progCompileUnaryDepth : DepthExpr → OracleProg
  | .const c => .constWord (unaryWord c)
  | .var => progToUnary
  | .add a b => .append (progCompileUnaryDepth a) (progCompileUnaryDepth b)
  | .mul a b =>
      .letIn (progCompileUnaryDepth b)
        (.iter (progCompileUnaryDepth a) (.constWord []) (.append (.var 0) (.var 1)))
  | .patch tbl rest => compilePatchChain 0 tbl (progCompileUnaryDepth rest)
  | .comp outer inner =>
      .subCall (progCompileUnaryDepth outer) (progCompileUnaryDepth inner) (.constWord [])

-- Loop invariant for `mul` in `progCompileUnaryDepth`: `acc ++ unaryWord (k * b)`.
private theorem evalIter_append_unary (O : Oracle) (x idx : Word) (b : Nat) (env : List Word)
    (hs : List HandlerFrame) :
    ∀ (k : Nat) (acc : Word) (rem : Nat), k * (acc.length + k * b + 4) ≤ rem →
      (evalIter (.append (.var 0) (.var 1)) O x idx (unaryWord b :: env) hs k acc rem).val =
        some (acc ++ unaryWord (k * b)) := by
  intro k
  induction k with
  | zero =>
      intro acc rem _
      simp [evalIter, unaryWord]
  | succ k ih =>
      intro acc rem hrem
      have hstep_need : acc.length + 3 ≤ rem := by
        have hkb : 1 * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (Nat.succ_pos k)
        have : 1 * (acc.length + 1 * b + 4) ≤ (k + 1) * (acc.length + (k + 1) * b + 4) :=
          Nat.mul_le_mul (Nat.succ_pos k) (by omega)
        omega
      obtain ⟨r, rfl⟩ : ∃ r, rem = r + 3 := ⟨rem - 3, by omega⟩
      simp only [evalIter, OracleProg.append, eval, List.getD_cons_zero]
      have hmin1 : min (r + 1) (r + 2) = r + 1 := by omega
      rw [hmin1]
      simp only [eval, List.getD_cons_succ, List.getD_cons_zero]
      have hle : acc.length ≤ r := by omega
      simp only [hle, ite_true, BinOp.apply]
      have hmin2 : min (r - acc.length) (r + 3) = r - acc.length := by omega
      rw [hmin2]
      have hnext : k * ((acc ++ unaryWord b).length + k * b + 4) ≤ r - acc.length := by
        simp only [List.length_append, unaryWord_length]
        have hm1 : (k + 1) * (acc.length + (k + 1) * b + 4) =
            k * (acc.length + (k + 1) * b + 4) + (acc.length + (k + 1) * b + 4) := Nat.succ_mul _ _
        have hm2 : (k + 1) * b = b + k * b := by rw [Nat.succ_mul, Nat.add_comm]
        have hkpos : k * (acc.length + b + k * b + 4) ≤ k * (acc.length + (k + 1) * b + 4) :=
          Nat.mul_le_mul_left k (by rw [hm2]; omega)
        omega
      rw [ih (acc ++ unaryWord b) (r - acc.length) hnext]
      congr 1
      rw [List.append_assoc]
      congr 1
      simp only [unaryWord, ← List.replicate_add]
      congr 1; rw [Nat.add_comm, Nat.succ_mul]

/-- Every `DepthExpr` compiles via `progCompileUnaryDepth` to a polynomial-time zero-query
`OracleProg` returning `unaryWord (d.eval x.length)`. -/
theorem exists_poly_progCompileUnaryDepth (d : DepthExpr) :
    ∃ p : PolyBound, ∀ (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
      (fuel : Nat), p.eval x.length ≤ fuel →
        (eval (progCompileUnaryDepth d) O x idx env hs fuel).val = some (unaryWord (d.eval x.length)) := by
  induction d with
  | const c =>
      refine ⟨PolyBound.ofConst (c + 1), fun O x idx env hs fuel hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
      simp only [progCompileUnaryDepth, DepthExpr.eval, eval, unaryWord_length]
      have : c ≤ f := by simp at hf; omega
      simp [this]
  | var =>
      refine ⟨PolyBound.linear 2 4, fun O x idx env hs fuel hf => ?_⟩
      exact eval_progToUnary O x idx env hs fuel (by simpa [PolyBound.linear, PolyBound.eval] using hf)
  | add a b iha ihb =>
      rcases iha with ⟨pa, hpa⟩
      rcases ihb with ⟨pb, hpb⟩
      let p := ((pa.add pb).add a.polyUpperBound).addConst 2
      refine ⟨p, fun O x idx env hs fuel hf => ?_⟩
      have hsum : pa.eval x.length + pb.eval x.length + a.eval x.length + 2 ≤ fuel := by
        have h1 := PolyBound.le_eval_add pa pb x.length
        have h2 := PolyBound.le_eval_add (pa.add pb) a.polyUpperBound x.length
        have h3 := a.eval_le_polyUpperBound x.length
        dsimp only [p] at hf; simp only [PolyBound.eval_addConst] at hf; omega
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      simp only [progCompileUnaryDepth, OracleProg.append, DepthExpr.eval, eval, min_eval_rem_fuel]
      have ha := hpa O x idx env hs (pa.eval x.length) (le_refl _)
      have hm1 := eval_mono_fuel_le ha (by omega : pa.eval x.length ≤ f)
      rw [hm1.1]
      have hb := hpb O x idx env hs (pb.eval x.length) (le_refl _)
      have hm2 := eval_mono_fuel_le hb (fuel' := (eval (progCompileUnaryDepth a) O x idx env hs f).rem)
        (by rw [hm1.2.2]; omega)
      rw [hm2.1]
      have hlen : (unaryWord (a.eval x.length)).length ≤
          (eval (progCompileUnaryDepth b) O x idx env hs
            (eval (progCompileUnaryDepth a) O x idx env hs f).rem).rem := by
        rw [hm2.2.2, hm1.2.2, unaryWord_length]; omega
      simp only [hlen, ite_true, BinOp.apply, Option.some.injEq]
      simp only [unaryWord, ← List.replicate_add]
  | mul a b iha ihb =>
      rcases iha with ⟨pa, hpa⟩
      rcases ihb with ⟨pb, hpb⟩
      let pLoop := a.polyUpperBound.mul ((a.polyUpperBound.mul b.polyUpperBound).addConst 4)
      let p := ((pb.add pa).add pLoop).addConst 4
      refine ⟨p, fun O x idx env hs fuel hf => ?_⟩
      have hneed : pb.eval x.length + pa.eval x.length +
          a.eval x.length * (a.eval x.length * b.eval x.length + 4) + 4 ≤ fuel := by
        have h1 := PolyBound.le_eval_add pb pa x.length
        have h2 := PolyBound.le_eval_add (pb.add pa) pLoop x.length
        have ha_le := a.eval_le_polyUpperBound x.length
        have hb_le := b.eval_le_polyUpperBound x.length
        have hprod1 : a.eval x.length * b.eval x.length ≤
            (a.polyUpperBound.mul b.polyUpperBound).eval x.length :=
          le_trans (Nat.mul_le_mul ha_le hb_le) (PolyBound.le_eval_mul _ _ x.length)
        have hprod2 : a.eval x.length * (a.eval x.length * b.eval x.length + 4) ≤ pLoop.eval x.length := by
          dsimp only [pLoop]
          exact le_trans (Nat.mul_le_mul ha_le (by simpa using Nat.add_le_add_right hprod1 4))
            (PolyBound.le_eval_mul _ _ x.length)
        dsimp only [p] at hf; simp only [PolyBound.eval_addConst] at hf; omega
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      simp only [progCompileUnaryDepth, DepthExpr.eval, eval, min_eval_rem_fuel]
      have hb := hpb O x idx env hs (pb.eval x.length) (le_refl _)
      have hm1 := eval_mono_fuel_le hb (by omega : pb.eval x.length ≤ f)
      rw [hm1.1]
      have hr1 : pa.eval x.length + a.eval x.length * (a.eval x.length * b.eval x.length + 4) + 3 ≤
          (eval (progCompileUnaryDepth b) O x idx env hs f).rem := by rw [hm1.2.2]; omega
      obtain ⟨r1, hr1eq⟩ : ∃ r1, (eval (progCompileUnaryDepth b) O x idx env hs f).rem = r1 + 1 :=
        ⟨(eval (progCompileUnaryDepth b) O x idx env hs f).rem - 1, by omega⟩
      rw [hr1eq]
      simp only [eval, min_eval_rem_fuel]
      have ha := hpa O x idx (unaryWord (b.eval x.length) :: env) hs (pa.eval x.length) (le_refl _)
      have hm2 := eval_mono_fuel_le ha (by omega : pa.eval x.length ≤ r1)
      rw [hm2.1]
      have hr2 : a.eval x.length * (a.eval x.length * b.eval x.length + 4) + 2 ≤
          (eval (progCompileUnaryDepth a) O x idx (unaryWord (b.eval x.length) :: env) hs r1).rem := by
        rw [hm2.2.2]; omega
      obtain ⟨r2, hr2eq⟩ : ∃ r2, (eval (progCompileUnaryDepth a) O x idx
          (unaryWord (b.eval x.length) :: env) hs r1).rem = r2 + 1 :=
        ⟨(eval (progCompileUnaryDepth a) O x idx
          (unaryWord (b.eval x.length) :: env) hs r1).rem - 1, by omega⟩
      rw [hr2eq]
      simp only [eval, List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero]
      have hmin : min r2 r1 = r2 := by
        have := eval_rem_le (progCompileUnaryDepth a) O x idx (unaryWord (b.eval x.length) :: env) hs r1
        omega
      rw [hmin, unaryWord_length]
      simpa using evalIter_append_unary O x idx (b.eval x.length) env hs (a.eval x.length) [] r2
        (by simp; omega)
  | patch tbl rest ihr =>
      rcases ihr with ⟨pr, hpr⟩
      have hchain : ∀ (idx0 : Nat) (cs : List Nat),
          ∃ pc : PolyBound, ∀ (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
            (fuel : Nat), pc.eval x.length ≤ fuel →
              (eval (compilePatchChain idx0 cs (progCompileUnaryDepth rest)) O x idx env hs fuel).val =
                some (unaryWord (if x.length < idx0 then rest.eval x.length
                  else (cs[x.length - idx0]?).getD (rest.eval x.length))) := by
        intro idx0 cs
        induction cs generalizing idx0 with
        | nil =>
            refine ⟨pr, fun O x idx env hs fuel hf => ?_⟩
            simp only [compilePatchChain, List.getElem?_nil, Option.getD_none, ite_self]
            exact hpr O x idx env hs fuel hf
        | cons c cs ihc =>
            rcases ihc (idx0 + 1) with ⟨pcs, hpcs⟩
            let pStep := PolyBound.linear 3 (3 * idx0 + 18)
            let pHere := (pStep.add (pcs.add (PolyBound.ofConst (c + 1)))).addConst 2
            refine ⟨pHere, fun O x idx env hs fuel hf => ?_⟩
            have hneed : (3 * x.length + 3 * idx0 + 18) + (pcs.eval x.length + (c + 1)) + 2 ≤ fuel := by
              have h1 := PolyBound.le_eval_add pcs (PolyBound.ofConst (c + 1)) x.length
              have h2 := PolyBound.le_eval_add pStep (pcs.add (PolyBound.ofConst (c + 1))) x.length
              have hstep_ev : pStep.eval x.length = 3 * x.length + (3 * idx0 + 18) := by
                simp [pStep, PolyBound.linear, PolyBound.eval]
              dsimp only [pHere] at hf
              simp only [PolyBound.eval_addConst] at hf
              simp only [PolyBound.eval_ofConst] at h1
              omega
            obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
            simp only [compilePatchChain, eval, min_eval_rem_fuel]
            have hlen := eval_progHasLenConst idx0 O x idx env hs (3 * x.length + 3 * idx0 + 18)
              (le_refl _)
            have hm1 := eval_mono_fuel_le hlen (fuel' := f) (by omega)
            rw [hm1.1]
            have hrem1 : pcs.eval x.length + (c + 1) + 1 ≤
                (eval (progHasLenConst idx0) O x idx env hs f).rem := by rw [hm1.2.2]; omega
            by_cases hxeq : x.length = idx0
            · simp only [hxeq, decide_true, Option.getD_some, List.head?_cons, ite_true]
              obtain ⟨r, hr⟩ : ∃ r, (eval (progHasLenConst idx0) O x idx env hs f).rem = r + 1 :=
                ⟨(eval (progHasLenConst idx0) O x idx env hs f).rem - 1, by omega⟩
              rw [hr]
              simp only [eval, unaryWord_length]
              have hc : c ≤ r := by omega
              simp only [hc, ite_true, Nat.lt_irrefl, ite_false, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            · simp only [hxeq, decide_false, Option.getD_some, List.head?_cons, Bool.false_eq_true,
                ite_false]
              rw [hpcs O x idx env hs _ (by omega)]
              congr 2
              by_cases hlt : x.length < idx0
              · have hlt' : x.length < idx0 + 1 := by omega
                simp [hlt, hlt']
              · have hgt : ¬ (x.length < idx0 + 1) := by omega
                have hsub : x.length - idx0 = (x.length - (idx0 + 1)) + 1 := by omega
                simp [hlt, hgt, hsub]
      rcases hchain 0 tbl with ⟨pc, hpc⟩
      refine ⟨pc, fun O x idx env hs fuel hf => ?_⟩
      simpa [progCompileUnaryDepth, DepthExpr.eval] using hpc O x idx env hs fuel hf
  | comp outer inner iho ihi =>
      rcases iho with ⟨po, hpo⟩
      rcases ihi with ⟨pi, hpi⟩
      let p := (pi.add (po.comp inner.polyUpperBound)).addConst 3
      refine ⟨p, fun O x idx env hs fuel hf => ?_⟩
      have hneed : pi.eval x.length + po.eval (inner.eval x.length) + 3 ≤ fuel := by
        have h1 := PolyBound.le_eval_add pi (po.comp inner.polyUpperBound) x.length
        have h2 := po.eval_mono (inner.eval_le_polyUpperBound x.length)
        have h3 := PolyBound.le_eval_comp po inner.polyUpperBound x.length
        dsimp only [p] at hf; simp only [PolyBound.eval_addConst] at hf; omega
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      simp only [progCompileUnaryDepth, DepthExpr.eval, eval, min_eval_rem_fuel]
      have hi := hpi O x idx env hs (pi.eval x.length) (le_refl _)
      have hm1 := eval_mono_fuel_le hi (by omega : pi.eval x.length ≤ f)
      rw [hm1.1]
      have hr1 : po.eval (inner.eval x.length) + 2 ≤
          (eval (progCompileUnaryDepth inner) O x idx env hs f).rem := by rw [hm1.2.2]; omega
      obtain ⟨r1, hr1eq⟩ : ∃ r1, (eval (progCompileUnaryDepth inner) O x idx env hs f).rem = r1 + 1 :=
        ⟨(eval (progCompileUnaryDepth inner) O x idx env hs f).rem - 1, by omega⟩
      rw [hr1eq]
      simp only [eval, List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero]
      have hmin : min r1 f = r1 := by
        have := eval_rem_le (progCompileUnaryDepth inner) O x idx env hs f; omega
      rw [hmin]
      simpa using hpo O (unaryWord (inner.eval x.length)) [] [] hs r1 (by simp; omega)

/-! ## Section 4: Balanced Computation-Tree Oracle Machines, `LeafSym3`, and `LeafP` -/

/-- A concrete clocked polynomial-time balanced computation-tree oracle machine:
on input `x`, it defines a balanced binary tree of depth `depthExpr.eval x.length` (`2 ^ depth`
leaves) and evaluates each root-to-leaf path `path` of length `depth` by running `prog` with
oracle `O` under the polynomial step clock `timeBound.eval x.length`. -/
structure LeafTreeOracleProg where
  prog : OracleProg -- Syntactic clocked oracle program computing each leaf bit from `(x, path)`.
  depthExpr : DepthExpr -- Polynomial-bounded tree depth `n ↦ depthExpr.eval n`.
  timeBound : PolyBound -- Polynomial per-path step clock `n ↦ timeBound.eval n`.
  deriving DecidableEq, Repr

/-- Constructive encoding of `LeafTreeOracleProg` into `Nat`. -/
def encodeLeafTreeOracleProg (M : LeafTreeOracleProg) : Nat :=
  Nat.pair (encodeOracleProg M.prog) (Nat.pair (encodeDepthExpr M.depthExpr) (encodePolyBound M.timeBound))

/-- Injectivity of `encodeLeafTreeOracleProg`. -/
theorem encodeLeafTreeOracleProg_injective : Function.Injective encodeLeafTreeOracleProg := by
  rintro ⟨p₁, d₁, t₁⟩ ⟨p₂, d₂, t₂⟩ h
  simp only [encodeLeafTreeOracleProg, Nat.pair_eq_pair] at h
  have hp := encodeOracleProg_injective h.1
  have hd := encodeDepthExpr_injective h.2.1
  have ht : t₁ = t₂ := by
    have := congrArg decodePolyBound h.2.2
    simpa [decodePolyBound_encodePolyBound] using this
  subst hp; subst hd; subst ht; rfl

/-- `LeafTreeOracleProg` is `Countable` (enabling `ω`-stage diagonalization over all balanced
polynomial-time oracle machines). -/
instance : Countable LeafTreeOracleProg :=
  Function.Injective.countable encodeLeafTreeOracleProg_injective

/-- `M` halts cleanly on every leaf path of input `x` relative to oracle `O` within its polynomial
step clock `M.timeBound.eval x.length`. -/
def LeafTreeOracleProg.HaltsOn (M : LeafTreeOracleProg) (O : Oracle) (x : Word) : Prop :=
  ∀ path : Word, path.length = M.depthExpr.eval x.length →
    (eval M.prog O x path [] [] (M.timeBound.eval x.length)).val.isSome

/-- Leaf bit output by `M` on root-to-leaf path `path` relative to oracle `O` (`false` on timeout). -/
def LeafTreeOracleProg.leafBit (M : LeafTreeOracleProg) (O : Oracle) (x path : Word) : Bool :=
  ((eval M.prog O x path [] [] (M.timeBound.eval x.length)).val.getD []).head?.getD false

/-- The balanced leaf string of `M` on input `x` relative to oracle `O`: exact length
`2 ^ (M.depthExpr.eval x.length)`, ordered lexicographically by `i = 0, ..., 2 ^ d - 1`. -/
def LeafTreeOracleProg.leafString (M : LeafTreeOracleProg) (O : Oracle) (x : Word) : Word :=
  let d := M.depthExpr.eval x.length
  (List.range (2 ^ d)).map (fun i => M.leafBit O x (natToBits d i))

/-- Exact length of `M.leafString O x`. -/
@[simp] theorem LeafTreeOracleProg.leafString_length (M : LeafTreeOracleProg) (O : Oracle)
    (x : Word) :
    (M.leafString O x).length = 2 ^ (M.depthExpr.eval x.length) := by
  simp [LeafTreeOracleProg.leafString]

/-- Exact entry lookup in `M.leafString O x`. -/
theorem LeafTreeOracleProg.leafString_getElem (M : LeafTreeOracleProg) (O : Oracle) (x : Word)
    {i : Nat} (hi : i < 2 ^ (M.depthExpr.eval x.length)) :
    (M.leafString O x)[i]'(by simpa using hi) = M.leafBit O x (natToBits (M.depthExpr.eval x.length) i) := by
  simp [LeafTreeOracleProg.leafString]

/-- `wordOracle d (M.leafString O x)` equals `M.leafBit O x` on every path of length `d`. -/
theorem wordOracle_leafString (M : LeafTreeOracleProg) (O : Oracle) (x q : Word) :
    wordOracle (M.depthExpr.eval x.length) (M.leafString O x) q =
      if q.length = M.depthExpr.eval x.length then M.leafBit O x q else false := by
  unfold wordOracle
  split_ifs with hq
  · have hlt : bitsToNat q < 2 ^ (M.depthExpr.eval x.length) := hq ▸ bitsToNat_lt q
    have hlt' : bitsToNat q < (M.leafString O x).length := by simpa using hlt
    rw [List.getElem?_eq_getElem hlt', Option.getD_some, M.leafString_getElem O x hlt]
    rw [← hq, natToBits_bitsToNat]
  · rfl

/-- Exact number of accepting (`true`) leaves of `M` on input `x` relative to oracle `O`. -/
def LeafTreeOracleProg.acceptingCount (M : LeafTreeOracleProg) (O : Oracle) (x : Word) : Nat :=
  (M.leafString O x).count true

/-- All external oracle queries issued across every leaf path of `M` on input `x` (a finite list). -/
def LeafTreeOracleProg.allQueries (M : LeafTreeOracleProg) (O : Oracle) (x : Word) : List Word :=
  let d := M.depthExpr.eval x.length
  ((List.range (2 ^ d)).map (fun i =>
    (eval M.prog O x (natToBits d i) [] [] (M.timeBound.eval x.length)).queries)).flatten

/-- If two oracles agree on `M.allQueries O x`, then `M` has the exact same halting behavior and
leaf string on `O'` as on `O`. -/
theorem LeafTreeOracleProg.agree_on_allQueries (M : LeafTreeOracleProg) (O O' : Oracle) (x : Word)
    (h : ∀ q ∈ M.allQueries O x, O' q = O q) :
    (M.HaltsOn O' x ↔ M.HaltsOn O x) ∧ M.leafString O' x = M.leafString O x := by
  have hpath : ∀ path : Word, path.length = M.depthExpr.eval x.length →
      eval M.prog O' x path [] [] (M.timeBound.eval x.length) =
        eval M.prog O x path [] [] (M.timeBound.eval x.length) := by
    intro path hlen
    apply eval_eq_of_oracle_agree
    intro q hq
    apply h q
    unfold LeafTreeOracleProg.allQueries
    rw [List.mem_flatten]
    refine ⟨(eval M.prog O x path [] [] (M.timeBound.eval x.length)).queries, ?_, hq⟩
    rw [List.mem_map]
    refine ⟨bitsToNat path, ?_, ?_⟩
    · rw [List.mem_range, ← hlen]; exact bitsToNat_lt path
    · rw [← hlen, natToBits_bitsToNat]
  constructor
  · constructor
    · intro h' path hlen; rw [← hpath path hlen]; exact h' path hlen
    · intro h' path hlen; rw [hpath path hlen]; exact h' path hlen
  · unfold LeafTreeOracleProg.leafString
    apply List.map_congr_left
    intro i _
    unfold LeafTreeOracleProg.leafBit
    rw [hpath (natToBits (M.depthExpr.eval x.length) i) (natToBits_length _ _)]

/-- A promise leaf language over binary leaf strings (`Word`): disjoint sets of accepting (`yes`)
and rejecting (`no`) leaf strings. -/
structure LeafLangPair where
  yes : Word → Prop -- Accepting leaf strings.
  no : Word → Prop -- Rejecting leaf strings.
  disjoint : ∀ w : Word, ¬ (yes w ∧ no w) -- Disjointness of accepting and rejecting sets.

/-- Embed any total Boolean leaf language `L : Word → Bool` as a `LeafLangPair`. -/
def LeafLangPair.ofTotal (L : Word → Bool) : LeafLangPair where
  yes w := L w = true
  no w := L w = false
  disjoint w := by cases L w <;> simp

/-- `B` is balanced-nontrivial when some common power-of-two leaf length `2 ^ d₀` admits both a
`B.yes` string and a `B.no` string. -/
def LeafLangPair.NontrivialBalanced (B : LeafLangPair) : Prop :=
  ∃ (d₀ : Nat) (y₁ y₀ : Word),
    y₁.length = 2 ^ d₀ ∧ y₀.length = 2 ^ d₀ ∧ B.yes y₁ ∧ B.no y₀

/-- `A` admits a uniform constant default leaf bit (`false` or `true`) keeping every power-of-two
constant leaf string inside the promise `A.yes ∪ A.no`. Every total leaf language, `L_UP`, and
`L_BPP` satisfy this automatically. -/
def LeafLangPair.BalancedBaseValid (A : LeafLangPair) : Prop :=
  ∃ b : Bool, ∀ d : Nat, A.yes (List.replicate (2 ^ d) b) ∨ A.no (List.replicate (2 ^ d) b)

/-- Every total leaf language automatically satisfies `BalancedBaseValid`. -/
theorem LeafLangPair.ofTotal_balancedBaseValid (L : Word → Bool) :
    (LeafLangPair.ofTotal L).BalancedBaseValid := by
  refine ⟨false, fun d => ?_⟩
  cases h : L (List.replicate (2 ^ d) false)
  · exact Or.inr h
  · exact Or.inl h

/-- Three-symbol leaf alphabet `{0, 1, 2}` (accept / reject / abstain) illustrating how multi-symbol
balanced leaf alphabets embed faithfully into binary balanced leaf strings via 2-bit blocks. -/
inductive LeafSym3 where
  | sym0 -- Rejecting leaf symbol (`0`).
  | sym1 -- Accepting leaf symbol (`1`).
  | sym2 -- Neutral / auxiliary leaf symbol (`2`).
  deriving DecidableEq, Repr

/-- Prefix-free 2-bit binary encoding of a `LeafSym3` symbol. -/
def encodeLeafSym3 : LeafSym3 → Word
  | .sym0 => [false, false]
  | .sym1 => [false, true]
  | .sym2 => [true, false]

/-- Encode a `2 ^ d`-symbol ternary leaf string as a `2 ^ (d + 1)`-bit binary leaf string. -/
def encodeLeafWord3 (ws : List LeafSym3) : Word :=
  (ws.map encodeLeafSym3).flatten

/-- `encodeLeafWord3` doubles length (`2 ^ d ↦ 2 ^ (d + 1)`). -/
theorem encodeLeafWord3_length (ws : List LeafSym3) :
    (encodeLeafWord3 ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons a as ih =>
      cases a <;> simp [encodeLeafWord3, encodeLeafSym3] at ih ⊢ <;> omega

/-- `encodeLeafWord3` is injective, preserving arbitrary 3-symbol leaf languages over power-of-2
binary leaf trees. -/
theorem encodeLeafWord3_injective : Function.Injective encodeLeafWord3 := by
  intro u
  induction u with
  | nil =>
      intro v h; cases v with
      | nil => rfl
      | cons a as => cases a <;> simp [encodeLeafWord3, encodeLeafSym3] at h
  | cons a as ih =>
      intro v h
      cases v with
      | nil => cases a <;> simp [encodeLeafWord3, encodeLeafSym3] at h
      | cons b bs =>
          cases a <;> cases b <;> simp [encodeLeafWord3, encodeLeafSym3] at h
          · rw [ih h]
          · rw [ih h]
          · rw [ih h]

/-- The balanced leaf-language complexity class `Leaf^P(A)^O` (Bovet–Crescenzi–Silvestri 1992):
`L ∈ LeafP A O` iff some clocked polynomial-time balanced computation-tree oracle machine `M`
halts on every path of every input `x` and outputs a leaf string in `A.yes` iff `L x = true`
(and in `A.no` iff `L x = false`). -/
def LeafP (A : LeafLangPair) (O : Oracle) (L : Lang) : Prop :=
  ∃ M : LeafTreeOracleProg, ∀ x : Word,
    M.HaltsOn O x ∧
    (L x = true → A.yes (M.leafString O x)) ∧
    (L x = false → A.no (M.leafString O x))

/-- Alias emphasizing balanced power-of-two leaf trees (`BalancedLeafP = LeafP`). -/
abbrev BalancedLeafP := LeafP

/-- Specialized notation for total Boolean leaf languages `A : Word → Bool`. -/
def LeafPTotal (A : Word → Bool) (O : Oracle) (L : Lang) : Prop :=
  LeafP (LeafLangPair.ofTotal A) O L

/-! ## Section 5: Exact Leaf-Language Characterizations of Standard Complexity Classes -/

/-- Concrete leaf language for `NP`: at least one `true` leaf (`∃ i, w[i] = true`). -/
def L_NP_bool (w : Word) : Bool := w.any id

/-- Concrete leaf language for `co-NP`: every leaf is `true` (`∀ i, w[i] = true`). -/
def L_coNP_bool (w : Word) : Bool := w.all id

/-- Concrete leaf language for `⊕P`: odd number of `true` leaves. -/
def L_ParityP_bool (w : Word) : Bool := decide (w.count true % 2 = 1)

/-- Concrete leaf language for `PP`: strictly more `true` leaves than `false` leaves. -/
def L_PP_bool (w : Word) : Bool := decide (w.length < 2 * w.count true)

/-- Concrete leaf language for `US`: uniquely one `true` leaf. -/
def L_US_bool (w : Word) : Bool := decide (w.count true = 1)

/-- Total leaf-language pair for `NP`. -/
def L_NP : LeafLangPair := LeafLangPair.ofTotal L_NP_bool

/-- Total leaf-language pair for `co-NP`. -/
def L_coNP : LeafLangPair := LeafLangPair.ofTotal L_coNP_bool

/-- Total leaf-language pair for `⊕P`. -/
def L_ParityP : LeafLangPair := LeafLangPair.ofTotal L_ParityP_bool

/-- Total leaf-language pair for `PP`. -/
def L_PP : LeafLangPair := LeafLangPair.ofTotal L_PP_bool

/-- Total leaf-language pair for `US`. -/
def L_US : LeafLangPair := LeafLangPair.ofTotal L_US_bool

/-- Promise leaf-language pair for `UP`: `yes` = uniquely one `true` leaf, `no` = zero `true` leaves. -/
def L_UP : LeafLangPair where
  yes w := w.count true = 1
  no w := w.count true = 0
  disjoint w := by omega

/-- Promise leaf-language pair for `BPP`: `yes` = at least `3/4` `true` leaves, `no` = at most `1/4`
`true` leaves (for non-empty leaf strings). -/
def L_BPP : LeafLangPair where
  yes w := 0 < w.length ∧ 3 * w.length ≤ 4 * w.count true
  no w := 0 < w.length ∧ 4 * w.count true ≤ w.length
  disjoint w := by omega

/-- `L_NP` is balanced-nontrivial at depth `2` (length `4`). -/
theorem L_NP_nontrivial : L_NP.NontrivialBalanced :=
  ⟨2, [true, false, false, false], [false, false, false, false], rfl, rfl,
   by simp [L_NP, LeafLangPair.ofTotal, L_NP_bool], by simp [L_NP, LeafLangPair.ofTotal, L_NP_bool]⟩

/-- `L_coNP` is balanced-nontrivial at depth `2` (length `4`). -/
theorem L_coNP_nontrivial : L_coNP.NontrivialBalanced :=
  ⟨2, [true, true, true, true], [false, false, false, false], rfl, rfl,
   by simp [L_coNP, LeafLangPair.ofTotal, L_coNP_bool], by simp [L_coNP, LeafLangPair.ofTotal, L_coNP_bool]⟩

/-- `L_ParityP` is balanced-nontrivial at depth `2` (length `4`). -/
theorem L_ParityP_nontrivial : L_ParityP.NontrivialBalanced :=
  ⟨2, [true, false, false, false], [false, false, false, false], rfl, rfl,
   by simp [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool],
   by simp [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool]⟩

/-- `L_PP` is balanced-nontrivial at depth `2` (length `4`). -/
theorem L_PP_nontrivial : L_PP.NontrivialBalanced :=
  ⟨2, [true, true, true, false], [false, false, false, false], rfl, rfl,
   by simp [L_PP, LeafLangPair.ofTotal, L_PP_bool], by simp [L_PP, LeafLangPair.ofTotal, L_PP_bool]⟩

/-- `L_US` is balanced-nontrivial at depth `2` (length `4`). -/
theorem L_US_nontrivial : L_US.NontrivialBalanced :=
  ⟨2, [true, false, false, false], [false, false, false, false], rfl, rfl,
   by simp [L_US, LeafLangPair.ofTotal, L_US_bool], by simp [L_US, LeafLangPair.ofTotal, L_US_bool]⟩

/-- `L_UP` is balanced-nontrivial at depth `2` (length `4`). -/
theorem L_UP_nontrivial : L_UP.NontrivialBalanced :=
  ⟨2, [true, false, false, false], [false, false, false, false], rfl, rfl,
   by simp [L_UP], by simp [L_UP]⟩

/-- `L_BPP` is balanced-nontrivial at depth `2` (length `4`). -/
theorem L_BPP_nontrivial : L_BPP.NontrivialBalanced :=
  ⟨2, [true, true, true, false], [false, false, false, false], rfl, rfl,
   by simp [L_BPP], by simp [L_BPP]⟩

/-- `L_UP` satisfies `BalancedBaseValid` with default leaf bit `false`. -/
theorem L_UP_balancedBaseValid : L_UP.BalancedBaseValid := by
  refine ⟨false, fun d => Or.inr ?_⟩
  simp [L_UP, List.count_replicate]

/-- `L_BPP` satisfies `BalancedBaseValid` with default leaf bit `false`. -/
theorem L_BPP_balancedBaseValid : L_BPP.BalancedBaseValid := by
  refine ⟨false, fun d => Or.inr ?_⟩
  simp [L_BPP, List.count_replicate, Nat.two_pow_pos d]

/-- Relativized `NP^O` over concrete clocked polynomial-time balanced witness verifiers. -/
def NP_O (O : Oracle) (L : Lang) : Prop :=
  ∃ M : LeafTreeOracleProg, ∀ x : Word,
    M.HaltsOn O x ∧
    (L x = true ↔ ∃ w : Word, w.length = M.depthExpr.eval x.length ∧ M.leafBit O x w = true)

/-- Relativized `co-NP^O` over concrete clocked polynomial-time balanced witness verifiers. -/
def coNP_O (O : Oracle) (L : Lang) : Prop :=
  ∃ M : LeafTreeOracleProg, ∀ x : Word,
    M.HaltsOn O x ∧
    (L x = true ↔ ∀ w : Word, w.length = M.depthExpr.eval x.length → M.leafBit O x w = true)

/-- Relativized `⊕P^O` (odd accepting path count). -/
def ParityP_O (O : Oracle) (L : Lang) : Prop :=
  ∃ M : LeafTreeOracleProg, ∀ x : Word,
    M.HaltsOn O x ∧ (L x = true ↔ M.acceptingCount O x % 2 = 1)

/-- Relativized `PP^O` (strict majority of accepting paths). -/
def PP_O (O : Oracle) (L : Lang) : Prop :=
  ∃ M : LeafTreeOracleProg, ∀ x : Word,
    M.HaltsOn O x ∧ (L x = true ↔ 2 ^ (M.depthExpr.eval x.length) < 2 * M.acceptingCount O x)

/-- Relativized `US^O` (uniquely one accepting path). -/
def US_O (O : Oracle) (L : Lang) : Prop :=
  ∃ M : LeafTreeOracleProg, ∀ x : Word,
    M.HaltsOn O x ∧ (L x = true ↔ M.acceptingCount O x = 1)

/-- Relativized `UP^O` (unambiguous nondeterministic polynomial time: at most one accepting path). -/
def UP_O (O : Oracle) (L : Lang) : Prop :=
  ∃ M : LeafTreeOracleProg, ∀ x : Word,
    M.HaltsOn O x ∧
    (M.acceptingCount O x = 1 ∨ M.acceptingCount O x = 0) ∧
    (L x = true ↔ M.acceptingCount O x = 1)

/-- Relativized `BPP^O` (bounded-error probabilistic polynomial time with `3/4` vs. `1/4` gap). -/
def BPP_O (O : Oracle) (L : Lang) : Prop :=
  ∃ M : LeafTreeOracleProg, ∀ x : Word,
    M.HaltsOn O x ∧
    (L x = true → 3 * 2 ^ (M.depthExpr.eval x.length) ≤ 4 * M.acceptingCount O x) ∧
    (L x = false → 4 * M.acceptingCount O x ≤ 2 ^ (M.depthExpr.eval x.length))

-- Helper: `L_NP_bool (M.leafString O x) = true` iff some path of length `d` accepts.
private theorem L_NP_leafString_iff (M : LeafTreeOracleProg) (O : Oracle) (x : Word) :
    L_NP_bool (M.leafString O x) = true ↔
      ∃ w : Word, w.length = M.depthExpr.eval x.length ∧ M.leafBit O x w = true := by
  simp only [L_NP_bool, LeafTreeOracleProg.leafString, List.any_map, List.any_eq_true,
    List.mem_range, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, hbit⟩
    exact ⟨natToBits (M.depthExpr.eval x.length) i, natToBits_length _ _, hbit⟩
  · rintro ⟨w, hlen, hbit⟩
    refine ⟨bitsToNat w, hlen ▸ bitsToNat_lt w, ?_⟩
    rwa [← hlen, natToBits_bitsToNat]

-- Helper: `L_coNP_bool (M.leafString O x) = true` iff every path of length `d` accepts.
private theorem L_coNP_leafString_iff (M : LeafTreeOracleProg) (O : Oracle) (x : Word) :
    L_coNP_bool (M.leafString O x) = true ↔
      ∀ w : Word, w.length = M.depthExpr.eval x.length → M.leafBit O x w = true := by
  simp only [L_coNP_bool, LeafTreeOracleProg.leafString, List.all_map, List.all_eq_true,
    List.mem_range, Function.comp_apply, id_eq]
  constructor
  · intro hall w hlen
    have := hall (bitsToNat w) (hlen ▸ bitsToNat_lt w)
    rwa [← hlen, natToBits_bitsToNat] at this
  · intro hall i _
    exact hall (natToBits (M.depthExpr.eval x.length) i) (natToBits_length _ _)

/-- Exact characterization `LeafP L_NP O L ↔ NP_O O L` for every oracle `O`. -/
theorem leafP_L_NP_iff (O : Oracle) (L : Lang) : LeafP L_NP O L ↔ NP_O O L := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hy, hn⟩
    refine ⟨hH, ?_⟩
    rw [← L_NP_leafString_iff]
    cases hLx : L x
    · simp only [Bool.false_eq_true, false_iff]
      have := hn hLx; simp [L_NP, LeafLangPair.ofTotal] at this; simp [this]
    · simp only [true_iff]; exact hy hLx
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hiff⟩
    rw [← L_NP_leafString_iff] at hiff
    refine ⟨hH, fun ht => hiff.mp ht, fun hf => ?_⟩
    simp only [L_NP, LeafLangPair.ofTotal]
    cases h : L_NP_bool (M.leafString O x)
    · rfl
    · have := hiff.mpr h; rw [hf] at this; cases this

/-- Exact characterization `LeafP L_coNP O L ↔ coNP_O O L` for every oracle `O`. -/
theorem leafP_L_coNP_iff (O : Oracle) (L : Lang) : LeafP L_coNP O L ↔ coNP_O O L := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hy, hn⟩
    refine ⟨hH, ?_⟩
    rw [← L_coNP_leafString_iff]
    cases hLx : L x
    · simp only [Bool.false_eq_true, false_iff]
      have := hn hLx; simp [L_coNP, LeafLangPair.ofTotal] at this; simp [this]
    · simp only [true_iff]; exact hy hLx
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hiff⟩
    rw [← L_coNP_leafString_iff] at hiff
    refine ⟨hH, fun ht => hiff.mp ht, fun hf => ?_⟩
    simp only [L_coNP, LeafLangPair.ofTotal]
    cases h : L_coNP_bool (M.leafString O x)
    · rfl
    · have := hiff.mpr h; rw [hf] at this; cases this

/-- Exact characterization `LeafP L_ParityP O L ↔ ParityP_O O L` for every oracle `O`. -/
theorem leafP_L_ParityP_iff (O : Oracle) (L : Lang) : LeafP L_ParityP O L ↔ ParityP_O O L := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hy, hn⟩
    refine ⟨hH, ?_⟩
    cases hLx : L x
    · have := hn hLx
      simp [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool, LeafTreeOracleProg.acceptingCount] at this ⊢
      exact this
    · have := hy hLx
      simpa [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool, LeafTreeOracleProg.acceptingCount] using this
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hiff⟩
    refine ⟨hH, fun ht => ?_, fun hf => ?_⟩
    · have h := hiff.mp ht
      simp only [LeafTreeOracleProg.acceptingCount] at h
      simp [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool, h]
    · simp only [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool, decide_eq_false_iff_not]
      intro hodd; have := hiff.mpr hodd; rw [hf] at this; cases this

/-- Exact characterization `LeafP L_PP O L ↔ PP_O O L` for every oracle `O`. -/
theorem leafP_L_PP_iff (O : Oracle) (L : Lang) : LeafP L_PP O L ↔ PP_O O L := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hy, hn⟩
    refine ⟨hH, ?_⟩
    cases hLx : L x
    · have := hn hLx
      simp [L_PP, LeafLangPair.ofTotal, L_PP_bool, LeafTreeOracleProg.acceptingCount] at this ⊢
      exact this
    · have := hy hLx
      simpa [L_PP, LeafLangPair.ofTotal, L_PP_bool, LeafTreeOracleProg.acceptingCount] using this
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hiff⟩
    refine ⟨hH, fun ht => ?_, fun hf => ?_⟩
    · have h := hiff.mp ht
      simp only [LeafTreeOracleProg.acceptingCount] at h
      simp [L_PP, LeafLangPair.ofTotal, L_PP_bool, h]
    · simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, LeafTreeOracleProg.leafString_length,
        decide_eq_false_iff_not]
      intro hmaj; have := hiff.mpr hmaj; rw [hf] at this; cases this

/-- Exact characterization `LeafP L_US O L ↔ US_O O L` for every oracle `O`. -/
theorem leafP_L_US_iff (O : Oracle) (L : Lang) : LeafP L_US O L ↔ US_O O L := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hy, hn⟩
    refine ⟨hH, ?_⟩
    cases hLx : L x
    · have := hn hLx
      simp [L_US, LeafLangPair.ofTotal, L_US_bool, LeafTreeOracleProg.acceptingCount] at this ⊢
      exact this
    · have := hy hLx
      simpa [L_US, LeafLangPair.ofTotal, L_US_bool, LeafTreeOracleProg.acceptingCount] using this
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hiff⟩
    refine ⟨hH, fun ht => ?_, fun hf => ?_⟩
    · have h := hiff.mp ht
      simp only [LeafTreeOracleProg.acceptingCount] at h
      simp [L_US, LeafLangPair.ofTotal, L_US_bool, h]
    · simp only [L_US, LeafLangPair.ofTotal, L_US_bool, decide_eq_false_iff_not]
      intro h1; have := hiff.mpr h1; rw [hf] at this; cases this

/-- Exact characterization `LeafP L_UP O L ↔ UP_O O L` for every oracle `O`. -/
theorem leafP_L_UP_iff (O : Oracle) (L : Lang) : LeafP L_UP O L ↔ UP_O O L := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hy, hn⟩
    cases hLx : L x
    · have h0 := hn hLx; simp only [L_UP] at h0
      refine ⟨hH, Or.inr h0, ?_⟩; simp [LeafTreeOracleProg.acceptingCount, h0]
    · have h1 := hy hLx; simp only [L_UP] at h1
      refine ⟨hH, Or.inl h1, ?_⟩; simp [LeafTreeOracleProg.acceptingCount, h1]
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hprom, hiff⟩
    refine ⟨hH, fun ht => hiff.mp ht, fun hf => ?_⟩
    rcases hprom with h1 | h0
    · have := hiff.mpr h1; rw [hf] at this; cases this
    · exact h0

/-- Exact characterization `LeafP L_BPP O L ↔ BPP_O O L` for every oracle `O`. -/
theorem leafP_L_BPP_iff (O : Oracle) (L : Lang) : LeafP L_BPP O L ↔ BPP_O O L := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hy, hn⟩
    refine ⟨hH, fun ht => ?_, fun hf => ?_⟩
    · have h := (hy ht).2; simpa [LeafTreeOracleProg.acceptingCount] using h
    · have h := (hn hf).2; simpa [LeafTreeOracleProg.acceptingCount] using h
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rcases hM x with ⟨hH, hy, hn⟩
    refine ⟨hH, fun ht => ⟨by simp, ?_⟩, fun hf => ⟨by simp, ?_⟩⟩
    · simpa [LeafTreeOracleProg.acceptingCount] using hy ht
    · simpa [LeafTreeOracleProg.acceptingCount] using hn hf

/-- **Exact Leaf-Language Characterization of Standard Complexity Classes (BCS92 Section 2):**
For EVERY oracle `O` and language `L`, the seven standard relativized complexity classes
`NP^O`, `co-NP^O`, `⊕P^O`, `PP^O`, `US^O`, `UP^O`, and `BPP^O` coincide identically with the
balanced leaf-language classes `LeafP L_* O`. -/
theorem bcs92_standard_class_characterizations (O : Oracle) (L : Lang) :
    (LeafP L_NP O L ↔ NP_O O L) ∧
    (LeafP L_coNP O L ↔ coNP_O O L) ∧
    (LeafP L_ParityP O L ↔ ParityP_O O L) ∧
    (LeafP L_PP O L ↔ PP_O O L) ∧
    (LeafP L_US O L ↔ US_O O L) ∧
    (LeafP L_UP O L ↔ UP_O O L) ∧
    (LeafP L_BPP O L ↔ BPP_O O L) :=
  ⟨leafP_L_NP_iff O L, leafP_L_coNP_iff O L, leafP_L_ParityP_iff O L,
   leafP_L_PP_iff O L, leafP_L_US_iff O L, leafP_L_UP_iff O L, leafP_L_BPP_iff O L⟩

/-! ## Section 6: Polylog-Time Bit-String Reducibility (`PltRed`, `≤_m^{plt}`) -/

/-- A concrete polylog-time bit-string reduction (`≤_m^{plt}`): on a `2 ^ d`-bit input word `w`
(so `d = log₂ |w|`), it specifies an output depth `outDepth.eval d` (`2 ^ outDepth(d)` output bits)
and computes each output bit `j` (given `(unaryWord d, j)`) in `timeBound.eval d = poly(log₂ |w|)`
steps and queries against the random-access oracle `wordOracle d w`. -/
structure PltReduction where
  prog : OracleProg -- Clocked oracle program computing output bit `j` from `(unaryWord d, j)`.
  outDepth : DepthExpr -- Polynomial output depth `d ↦ outDepth.eval d`.
  timeBound : PolyBound -- Polylog-time step clock `d ↦ timeBound.eval d`.
  deriving DecidableEq, Repr

/-- `R` halts cleanly on every output bit index `j` of length `R.outDepth.eval d` when given
random-access oracle `wordOracle d w`. -/
def PltReduction.HaltsOn (R : PltReduction) (d : Nat) (w : Word) : Prop :=
  ∀ j : Word, j.length = R.outDepth.eval d →
    (eval R.prog (wordOracle d w) (unaryWord d) j [] [] (R.timeBound.eval d)).val.isSome

/-- Output bit at index `j` produced by `R` on `2 ^ d`-bit word `w`. -/
def PltReduction.evalBit (R : PltReduction) (d : Nat) (w j : Word) : Bool :=
  ((eval R.prog (wordOracle d w) (unaryWord d) j [] [] (R.timeBound.eval d)).val.getD []).head?.getD false

/-- Full `2 ^ (R.outDepth.eval d)`-bit output string produced by `R` on `2 ^ d`-bit input `w`. -/
def PltReduction.evalWord (R : PltReduction) (d : Nat) (w : Word) : Word :=
  let d' := R.outDepth.eval d
  (List.range (2 ^ d')).map (fun i => R.evalBit d w (natToBits d' i))

/-- Exact output length of `R.evalWord d w`. -/
@[simp] theorem PltReduction.evalWord_length (R : PltReduction) (d : Nat) (w : Word) :
    (R.evalWord d w).length = 2 ^ (R.outDepth.eval d) := by
  simp [PltReduction.evalWord]

/-- Exact entry lookup in `R.evalWord d w`. -/
theorem PltReduction.evalWord_getElem (R : PltReduction) (d : Nat) (w : Word)
    {i : Nat} (hi : i < 2 ^ (R.outDepth.eval d)) :
    (R.evalWord d w)[i]'(by simpa using hi) =
      R.evalBit d w (natToBits (R.outDepth.eval d) i) := by
  simp [PltReduction.evalWord]

/-- `wordOracle (R.outDepth.eval d) (R.evalWord d w)` agrees with `R.evalBit d w` on every index
of length `R.outDepth.eval d`. -/
theorem wordOracle_evalWord (R : PltReduction) (d : Nat) (w q : Word) :
    wordOracle (R.outDepth.eval d) (R.evalWord d w) q =
      if q.length = R.outDepth.eval d then R.evalBit d w q else false := by
  unfold wordOracle
  split_ifs with hq
  · have hlt : bitsToNat q < 2 ^ (R.outDepth.eval d) := hq ▸ bitsToNat_lt q
    have hlt' : bitsToNat q < (R.evalWord d w).length := by simpa using hlt
    rw [List.getElem?_eq_getElem hlt', Option.getD_some, R.evalWord_getElem d w hlt]
    rw [← hq, natToBits_bitsToNat]
  · rfl

/-- Polylog-time query bound: computing any output bit `j` of `R` on a `2 ^ d`-bit input `w`
makes at most `R.timeBound.eval d` (`poly(log₂ |w|)`) queries to `w`. -/
theorem pltRed_query_bound (R : PltReduction) (d : Nat) (w j : Word) :
    (eval R.prog (wordOracle d w) (unaryWord d) j [] [] (R.timeBound.eval d)).queries.length ≤
      R.timeBound.eval d :=
  eval_queries_length_le R.prog (wordOracle d w) (unaryWord d) j [] [] (R.timeBound.eval d)

/-- Polylog-time bit-string reducibility `A ≤_m^{plt} B` (Bovet–Crescenzi–Silvestri 1992):
some polylog-time reduction `R` halts on every balanced power-of-two input string `w` (`|w| = 2 ^ d`)
and maps `A.yes` into `B.yes` and `A.no` into `B.no`. -/
def PltRed (A B : LeafLangPair) : Prop :=
  ∃ R : PltReduction, ∀ (d : Nat) (w : Word), w.length = 2 ^ d →
    R.HaltsOn d w ∧
    (A.yes w → B.yes (R.evalWord d w)) ∧
    (A.no w → B.no (R.evalWord d w))

/-- Identity polylog-time reduction (`1` query, `2` steps). -/
def PltReduction.id : PltReduction where
  prog := .query .inputIdx
  outDepth := .var
  timeBound := PolyBound.ofConst 2

/-- `PltReduction.id` reproduces every `2 ^ d`-bit word verbatim. -/
theorem PltReduction.id_evalWord (d : Nat) (w : Word) (hw : w.length = 2 ^ d) :
    PltReduction.id.HaltsOn d w ∧ PltReduction.id.evalWord d w = w := by
  refine ⟨fun j _ => by simp [PltReduction.id, eval], ?_⟩
  apply List.ext_getElem
  · simp [PltReduction.id, DepthExpr.eval, hw]
  · intro i h1 h2
    have hi : i < 2 ^ d := by simpa [hw] using h2
    rw [PltReduction.id.evalWord_getElem d w hi]
    simp only [PltReduction.id, PltReduction.evalBit, DepthExpr.eval, eval, Option.getD_some,
      List.head?_cons, PolyBound.eval_ofConst]
    exact wordOracle_natToBits hi h2

/-- Reflexivity of `≤_m^{plt}`: `PltRed A A` for every `LeafLangPair A`. -/
theorem pltRed_refl (A : LeafLangPair) : PltRed A A := by
  refine ⟨PltReduction.id, fun d w hw => ?_⟩
  rcases PltReduction.id_evalWord d w hw with ⟨hH, heq⟩
  exact ⟨hH, fun hy => heq.symm ▸ hy, fun hn => heq.symm ▸ hn⟩

/-- Syntactic oracle-subroutine composition: replaces every oracle query `q` of outer program `outer`
(running on `(unaryWord (innerDepth.eval |x|), idx)`) by checking `|q| = innerDepth.eval |x|` and
calling inner program `inner` on `(x, q)`. -/
def composeOracleProg (outer inner : OracleProg) (innerDepth : DepthExpr) : OracleProg :=
  .letIn (progCompileUnaryDepth innerDepth)
    (.substOracle
      (.subCall outer (.var 0) .inputIdx)
      (.ite (progEqLen .inputIdx (.var 1))
        (.headBit (.subCall inner .inputX .inputIdx))
        (.constWord [false])))

/-- Master composition theorem for `composeOracleProg`: given any polynomial-time inner tree or
reduction program `inner` (depth `innerDepth`, clock `innerTime`) and outer polylog-time program
`outer` (output depth `outerDepth`, clock `outerTime`), `composeOracleProg outer inner innerDepth`
runs in a uniform polynomial step clock `compTime` on every `(x, j)` with
`j.length = outerDepth.eval (innerDepth.eval x.length)` and returns the exact same output as running
`outer` against the virtual leaf-word oracle `O_virt`. -/
theorem exists_poly_composeOracleProg (outer inner : OracleProg) (innerDepth outerDepth : DepthExpr)
    (outerTime innerTime : PolyBound) :
    ∃ compTime : PolyBound, ∀ (O : Oracle) (x j : Word),
      let d := innerDepth.eval x.length
      j.length = outerDepth.eval d →
      (∀ path : Word, path.length = d →
        (eval inner O x path [] [] (innerTime.eval x.length)).val.isSome) →
      let O_virt : Oracle := fun q =>
        if q.length = d then
          ((eval inner O x q [] [] (innerTime.eval x.length)).val.getD []).head?.getD false
        else false
      ∀ v : Word,
        (eval outer O_virt (unaryWord d) j [] [] (outerTime.eval d)).val = some v →
        (eval (composeOracleProg outer inner innerDepth) O x j [] []
          (compTime.eval x.length)).val = some v := by
  obtain ⟨pDepth, hpDepth⟩ := exists_poly_progCompileUnaryDepth innerDepth
  let pD := innerDepth.polyUpperBound
  let pJ := outerDepth.polyUpperBound.comp pD
  let pOut := outerTime.comp pD
  let pQMax := ((pD.add pJ).add pOut).addConst 3
  let pH := (((pQMax.scale 3).add (pD.scale 2)).add innerTime).addConst 25
  let compTime := (pDepth.add ((pOut.addConst 3).mul (pH.addConst 1))).addConst 4
  refine ⟨compTime, fun O x j hj hInner v hOuter => ?_⟩
  set d := innerDepth.eval x.length
  set O_virt : Oracle := fun q =>
    if q.length = d then
      ((eval inner O x q [] [] (innerTime.eval x.length)).val.getD []).head?.getD false
    else false
  have hdLe : d ≤ pD.eval x.length := innerDepth.eval_le_polyUpperBound x.length
  have hjLe : j.length ≤ pJ.eval x.length := by
    rw [hj]
    exact le_trans (outerDepth.eval_le_polyUpperBound d)
      (le_trans (outerDepth.polyUpperBound.eval_mono hdLe) (PolyBound.le_eval_comp _ _ x.length))
  have houtLe : outerTime.eval d ≤ pOut.eval x.length :=
    le_trans (outerTime.eval_mono hdLe) (PolyBound.le_eval_comp _ _ x.length)
  have hQMax_ge : max d j.length + (outerTime.eval d + 3) ≤ pQMax.eval x.length := by
    have h1 := PolyBound.le_eval_add pD pJ x.length
    have h2 := PolyBound.le_eval_add (pD.add pJ) pOut x.length
    dsimp only [pQMax]; simp only [PolyBound.eval_addConst]; omega
  have hH_ge : 3 * pQMax.eval x.length + 2 * d + innerTime.eval x.length + 25 ≤ pH.eval x.length := by
    have h1 := PolyBound.le_eval_add (pQMax.scale 3) (pD.scale 2) x.length
    have h2 := PolyBound.le_eval_add ((pQMax.scale 3).add (pD.scale 2)) innerTime x.length
    dsimp only [pH]
    simp only [PolyBound.eval_addConst, PolyBound.eval_scale] at h1 h2 ⊢
    omega
  have hTotal : pDepth.eval x.length + (outerTime.eval d + 3) * (pH.eval x.length + 1) + 4 ≤
      compTime.eval x.length := by
    have h1 := PolyBound.le_eval_mul (pOut.addConst 3) (pH.addConst 1) x.length
    have h2 := PolyBound.le_eval_add pDepth ((pOut.addConst 3).mul (pH.addConst 1)) x.length
    have hmul : (outerTime.eval d + 3) * (pH.eval x.length + 1) ≤
        (pOut.eval x.length + 3) * (pH.eval x.length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [compTime]
    simp only [PolyBound.eval_addConst] at h1 h2 ⊢
    omega
  obtain ⟨f0, hf0⟩ : ∃ f0, compTime.eval x.length = f0 + 1 := ⟨compTime.eval x.length - 1, by omega⟩
  rw [hf0]
  simp only [composeOracleProg, eval, min_eval_rem_fuel]
  have hdep := hpDepth O x j [] [] (pDepth.eval x.length) (le_refl _)
  have hmDep := eval_mono_fuel_le hdep (by omega : pDepth.eval x.length ≤ f0)
  rw [hmDep.1]
  have hremDep : (outerTime.eval d + 3) * (pH.eval x.length + 1) + 1 ≤
      (eval (progCompileUnaryDepth innerDepth) O x j [] [] f0).rem := by
    rw [hmDep.2.2]; omega
  have hsubEq : ∀ m, eval (.subCall outer (.var 0) .inputIdx) O_virt x j [unaryWord d] [] (m + 3) =
      eval outer O_virt (unaryWord d) j [] [] m := by
    intro m; simp only [eval, List.getD_cons_zero]
    rw [min_eq_left (Nat.le_add_right _ 1 : m + 1 ≤ m + 2)]
    simp only [eval, min_eq_left (Nat.le_add_right m 2)]; rfl
  have hBody : (eval (.subCall outer (.var 0) .inputIdx) O_virt x j [unaryWord d] []
      (outerTime.eval d + 3)).val = some v := by rw [hsubEq]; exact hOuter
  have hQBody : ∀ q ∈ (eval (.subCall outer (.var 0) .inputIdx) O_virt x j [unaryWord d] []
      (outerTime.eval d + 3)).queries, q.length ≤ pQMax.eval x.length := by
    intro q hq; rw [hsubEq] at hq
    have hlen := eval_queries_length_le_bound hq
    simp only [unaryWord_length] at hlen; omega
  have hHandler : ∀ q : Word, q.length ≤ pQMax.eval x.length →
      ∃ vh, (eval (.ite (progEqLen .inputIdx (.var 1))
        (.headBit (.subCall inner .inputX .inputIdx)) (.constWord [false]))
        O x q (j :: [unaryWord d]) [] (pH.eval x.length)).val = some vh ∧
        vh.head?.getD false = O_virt q := by
    intro q hqLen
    obtain ⟨fh, hfh⟩ : ∃ fh, pH.eval x.length = fh + 1 := ⟨pH.eval x.length - 1, by omega⟩
    rw [hfh]
    simp only [eval, min_eval_rem_fuel]
    have hq1 : (eval .inputIdx O x q (j :: [unaryWord d]) [] 1).val = some q := by simp [eval]
    have hq2 : (eval (.var 1) O x q (j :: [unaryWord d]) [] 1).val = some (unaryWord d) := by
      simp [eval]
    have heqLen := eval_progEqLen hq1 hq2 (fuel := 3 * q.length + 2 * d + 17)
      (by simp only [unaryWord_length]; omega)
    have hmEq := eval_mono_fuel_le heqLen (by omega : 3 * q.length + 2 * d + 17 ≤ fh)
    rw [hmEq.1]
    have hremEq : innerTime.eval x.length + 6 ≤
        (eval (progEqLen .inputIdx (.var 1)) O x q (j :: [unaryWord d]) [] fh).rem := by
      rw [hmEq.2.2]; omega
    simp only [unaryWord_length, List.head?_cons, Option.getD_some]
    by_cases hqd : q.length = d
    · simp only [hqd, decide_true, ite_true]
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp (hInner q hqd)
      have hsub : (eval (.headBit (.subCall inner .inputX .inputIdx)) O x q (j :: [unaryWord d]) []
          (innerTime.eval x.length + 4)).val = some [vi.head?.getD false] := by
        simp only [OracleProg.headBit, eval]
        have hm1 : min (innerTime.eval x.length + 1) (innerTime.eval x.length + 2) =
            innerTime.eval x.length + 1 := by omega
        have hm2 : min (innerTime.eval x.length) (innerTime.eval x.length + 2) =
            innerTime.eval x.length := by omega
        rw [hm1]; simp only [eval]; rw [hm2, hvi]; rfl
      have hmSub := eval_mono_fuel_le hsub
        (fuel' := (eval (progEqLen .inputIdx (.var 1)) O x q (j :: [unaryWord d]) [] fh).rem)
        (by omega)
      refine ⟨[vi.head?.getD false], hmSub.1, ?_⟩
      simp [O_virt, hqd, hvi]
    · simp only [hqd, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨r, hr⟩ : ∃ r, (eval (progEqLen .inputIdx (.var 1)) O x q (j :: [unaryWord d]) [] fh).rem =
          r + 2 := ⟨(eval (progEqLen .inputIdx (.var 1)) O x q (j :: [unaryWord d]) [] fh).rem - 2, by omega⟩
      rw [hr]
      refine ⟨[false], by simp [eval], ?_⟩
      simp [O_virt, hqd]
  exact eval_substOracle_eq hBody hQBody hHandler hremDep

/-- Exact polylog-time composition of two `PltReduction`s `R₂ ∘ R₁` (`PltRed A B → PltRed B C → PltRed A C`). -/
noncomputable def PltReduction.comp (R₂ R₁ : PltReduction) : PltReduction where
  prog := composeOracleProg R₂.prog R₁.prog R₁.outDepth
  outDepth := .comp R₂.outDepth R₁.outDepth
  timeBound := Classical.choose (exists_poly_composeOracleProg R₂.prog R₁.prog R₁.outDepth
    R₂.outDepth R₂.timeBound R₁.timeBound)

/-- Exact functional composition law for `PltReduction.comp`: when `R₁` halts on `(d, w)` and `R₂`
halts on `(R₁.outDepth.eval d, R₁.evalWord d w)`, `R₂.comp R₁` halts on `(d, w)` and produces the
exact composite output word `R₂.evalWord (R₁.outDepth.eval d) (R₁.evalWord d w)`. -/
theorem PltReduction.comp_spec (R₂ R₁ : PltReduction) (d : Nat) (w : Word)
    (h1 : R₁.HaltsOn d w) (h2 : R₂.HaltsOn (R₁.outDepth.eval d) (R₁.evalWord d w)) :
    (R₂.comp R₁).HaltsOn d w ∧
      (R₂.comp R₁).evalWord d w = R₂.evalWord (R₁.outDepth.eval d) (R₁.evalWord d w) := by
  have hspec := Classical.choose_spec (exists_poly_composeOracleProg R₂.prog R₁.prog R₁.outDepth
    R₂.outDepth R₂.timeBound R₁.timeBound)
  have hbit : ∀ j : Word, j.length = R₂.outDepth.eval (R₁.outDepth.eval d) →
      ∃ v, (eval (R₂.comp R₁).prog (wordOracle d w) (unaryWord d) j [] []
        ((R₂.comp R₁).timeBound.eval d)).val = some v ∧
        v.head?.getD false = R₂.evalBit (R₁.outDepth.eval d) (R₁.evalWord d w) j := by
    intro j hj
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h2 j hj)
    have hOeq : (fun q => if q.length = R₁.outDepth.eval (unaryWord d).length then
        ((eval R₁.prog (wordOracle d w) (unaryWord d) q [] []
          (R₁.timeBound.eval (unaryWord d).length)).val.getD []).head?.getD false else false) =
        wordOracle (R₁.outDepth.eval d) (R₁.evalWord d w) := by
      funext q
      simp only [unaryWord_length, wordOracle_evalWord, PltReduction.evalBit]
    have hcomp := hspec (wordOracle d w) (unaryWord d) j
      (by simpa [unaryWord_length] using hj)
      (fun path hp => by simpa [unaryWord_length] using h1 path (by simpa [unaryWord_length] using hp))
      v (by rw [hOeq]; simpa [unaryWord_length] using hv)
    refine ⟨v, ?_, ?_⟩
    · simpa [PltReduction.comp, unaryWord_length] using hcomp
    · simp [PltReduction.evalBit, hv]
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨v, hv, _⟩ := hbit j hj
    simp [hv]
  · apply List.ext_getElem
    · simp [PltReduction.comp, DepthExpr.eval]
    · intro i h1len h2len
      have hi : i < 2 ^ (R₂.outDepth.eval (R₁.outDepth.eval d)) := by simpa using h2len
      rw [(R₂.comp R₁).evalWord_getElem d w hi, R₂.evalWord_getElem (R₁.outDepth.eval d) _ hi]
      obtain ⟨v, hv, hvb⟩ := hbit (natToBits (R₂.outDepth.eval (R₁.outDepth.eval d)) i)
        (natToBits_length _ _)
      simp only [PltReduction.evalBit, PltReduction.comp, DepthExpr.eval] at hv ⊢
      rw [hv]
      exact hvb

/-- Transitivity of `≤_m^{plt}` (`A ≤_m^{plt} B → B ≤_m^{plt} C → A ≤_m^{plt} C`), closed under
exact polylog-time reduction composition. -/
theorem pltRed_trans {A B C : LeafLangPair} (hAB : PltRed A B) (hBC : PltRed B C) :
    PltRed A C := by
  rcases hAB with ⟨R₁, hR₁⟩
  rcases hBC with ⟨R₂, hR₂⟩
  refine ⟨R₂.comp R₁, fun d w hw => ?_⟩
  rcases hR₁ d w hw with ⟨hH1, hy1, hn1⟩
  rcases hR₂ (R₁.outDepth.eval d) (R₁.evalWord d w) (R₁.evalWord_length d w) with ⟨hH2, hy2, hn2⟩
  rcases PltReduction.comp_spec R₂ R₁ d w hH1 hH2 with ⟨hHc, hEq⟩
  exact ⟨hHc, fun hy => hEq ▸ hy2 (hy1 hy), fun hn => hEq ▸ hn2 (hn1 hn)⟩

end PNP.BCS92
