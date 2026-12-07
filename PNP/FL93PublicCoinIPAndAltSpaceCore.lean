/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fortnow–Lund (1993) Core: Space-Time Public-Coin IP, Alternating Time-Space, and Sumcheck Primitives

This module establishes the computational models and algebraic primitives for formalizing
Lance Fortnow and Carsten Lund, *Interactive proof systems and alternating time–space complexity*,
*Theoretical Computer Science* 113(1):55–73, 1993 (`doi:10.1016/0304-3975(93)90210-k`).

## Main Definitions & Results

1. **Concrete Alternating Time-Space Model (`BinaryAltMachine`, `ATISP`, `NC_ATISP`, `P_ATISP`, `PSPACE_ATISP`):**
   - `BinaryAltMachine m D` models an alternating computation on `m`-coordinate `D`-ary
     configurations `Cfg m D := Fin m → Fin D` with existential, universal, accepting, and
     rejecting modes and binary branching (`leftSucc`, `rightSucc`).
   - `ATISP T S L` is the concrete alternating time-space class on `S(|x|)`-bit configurations
     (`D = 2`) clocked to depth `T(|x|)`; complement closure (`atisp_compl`) follows directly
     from mode dualization (`BinaryAltMachine.dual`).
   - `NC_ATISP`, `P_ATISP`, and `PSPACE_ATISP` instantiate `ATISP` at polylogarithmic time /
     logarithmic space, polynomial time / logarithmic space, and exponential time / polynomial space.
   - `packBits` / `unpackBits` and `packedMachine` losslessly pack `S`-bit binary configurations
     into `m = max 1 ((S + k - 1) / k)` coordinates over `Fin (2 ^ k)` while preserving exact
     alternating evaluation (`packedMachine_val`).

2. **Concrete Space-and-Time-Bounded Public-Coin IP (`StreamingPublicCoinVerifier`, `IPTimeSpace`):**
   - `StreamingPublicCoinVerifier State Msg Coin` models a streaming public-coin verifier that
     retains only its finite workspace state `State` across rounds (`Fintype.card State ≤ 2 ^ spaceBits`),
     processing one prover message and one uniform public coin per round.
   - `accNum` and `accProb` compute exact rational acceptance probabilities over all coin histories
     with `0 ≤ accProb ≤ 1` (`accProb_nonneg`, `accProb_le_one`).
   - `IPTimeSpace T S L` and `PerfectCompletenessIPTimeSpace T S L` define clocked time-space
     public-coin interactive proofs with completeness `≥ 2/3` (or `= 1`) and soundness `≤ 1/3`.

3. **Pure-`ZMod p` Low-Degree Extensions, Schwartz–Zippel, and Streaming Sumcheck:**
   - `zmod_poly_agree_card_le` and `zmod_schwartz_zippel_prob`: distinct univariate polynomials
     of degree `≤ d` over a prime field `ZMod p` agree on at most `d` points (fraction `≤ d / p`).
   - `lagrange1D`, `lagrangeVec`, `lde`, and product-form `eqLDE` provide computable grid
     interpolation on `(Fin m → Fin D) ↪ (Fin m → ZMod p)` with exact polynomial degree bounds
     along single coordinates (`≤ D - 1`) and along affine lines `linePt` (`≤ m * (D - 1)`).
   - `sumcheckRoundCheck` and `sumcheckRound_sound` establish the exact 1-variable streaming
     sumcheck round verifier and its `≤ d / p` per-round soundness bound.
-/

set_option autoImplicit false

namespace PNP.FL93PublicCoinIPAndAltSpaceCore

open scoped BigOperators
open Polynomial Finset

/-! ## Section 1: Concrete Alternating Time-Space Model (`ATISP`) -/

/-- The four configuration modes of an alternating machine: existential, universal, accepting,
and rejecting. -/
inductive AltMode where
  -- Existential branching configuration.
  | exist
  -- Universal branching configuration.
  | univ
  -- Halting accepting configuration.
  | acc
  -- Halting rejecting configuration.
  | rej
  deriving DecidableEq, Repr

namespace AltMode

/-- Dualizes an alternating mode by swapping `exist ↔ univ` and `acc ↔ rej`. -/
def dual : AltMode → AltMode
  | exist => univ
  | univ => exist
  | acc => rej
  | rej => acc

/-- Applying `dual` twice is the identity. -/
@[simp] theorem dual_dual (m : AltMode) : m.dual.dual = m := by
  cases m <;> rfl

end AltMode

/-- Fixed-width `m`-coordinate `D`-ary configuration vector `Fin m → Fin D`. -/
abbrev Cfg (m D : ℕ) := Fin m → Fin D

/-- A concrete binary-branching alternating machine operating on `m`-coordinate `D`-ary
configurations. For `D = 2`, configurations are literally `m`-bit strings. -/
structure BinaryAltMachine (m D : ℕ) where
  -- Mode of each configuration.
  mode : Cfg m D → AltMode
  -- Left successor configuration.
  leftSucc : Cfg m D → Cfg m D
  -- Right successor configuration.
  rightSucc : Cfg m D → Cfg m D
  -- Initial configuration.
  init : Cfg m D

namespace BinaryAltMachine

/-- Depth-`t` alternating game-tree value `M.val t c` of configuration `c`.
At depth `0`, only accepting configurations evaluate to `true`. -/
def val {m D : ℕ} (M : BinaryAltMachine m D) : ℕ → Cfg m D → Bool
  | 0, c => decide (M.mode c = .acc)
  | t + 1, c =>
    match M.mode c with
    | .acc => true
    | .rej => false
    | .exist => M.val t (M.leftSucc c) || M.val t (M.rightSucc c)
    | .univ => M.val t (M.leftSucc c) && M.val t (M.rightSucc c)

/-- Dual alternating machine obtained by swapping `∃ ↔ ∀` and `acc ↔ rej`. -/
def dual {m D : ℕ} (M : BinaryAltMachine m D) : BinaryAltMachine m D where
  mode c := (M.mode c).dual
  leftSucc := M.leftSucc
  rightSucc := M.rightSucc
  init := M.init

/-- Halting predicate: every computation path of `M` from `c` reaches `.acc` or `.rej` within
at most `t` steps. -/
def HaltsIn {m D : ℕ} (M : BinaryAltMachine m D) : ℕ → Cfg m D → Prop
  | 0, c => M.mode c = .acc ∨ M.mode c = .rej
  | t + 1, c =>
    M.mode c = .acc ∨ M.mode c = .rej ∨
      (M.HaltsIn t (M.leftSucc c) ∧ M.HaltsIn t (M.rightSucc c))

/-- On halting alternating computations, dualizing the machine complements its depth-`t` value. -/
theorem val_dual {m D : ℕ} (M : BinaryAltMachine m D) :
    ∀ {t : ℕ} {c : Cfg m D}, M.HaltsIn t c → M.dual.val t c = !M.val t c
  | 0, c, h => by
    rcases h with h | h <;> simp [val, dual, AltMode.dual, h]
  | t + 1, c, h => by
    cases hm : M.mode c with
    | acc => simp [val, dual, AltMode.dual, hm]
    | rej => simp [val, dual, AltMode.dual, hm]
    | exist =>
      rcases h with h | h | ⟨hL, hR⟩
      · simp [hm] at h
      · simp [hm] at h
      · have hmode : M.dual.mode c = .univ := by simp [dual, AltMode.dual, hm]
        have hLs : M.dual.leftSucc c = M.leftSucc c := rfl
        have hRs : M.dual.rightSucc c = M.rightSucc c := rfl
        simp only [val, hm, hmode, hLs, hRs, val_dual M hL, val_dual M hR, Bool.not_or]
    | univ =>
      rcases h with h | h | ⟨hL, hR⟩
      · simp [hm] at h
      · simp [hm] at h
      · have hmode : M.dual.mode c = .exist := by simp [dual, AltMode.dual, hm]
        have hLs : M.dual.leftSucc c = M.leftSucc c := rfl
        have hRs : M.dual.rightSucc c = M.rightSucc c := rfl
        simp only [val, hm, hmode, hLs, hRs, val_dual M hL, val_dual M hR, Bool.not_and]

/-- Dualizing preserves the halting predicate. -/
theorem haltsIn_dual {m D : ℕ} (M : BinaryAltMachine m D) :
    ∀ {t : ℕ} {c : Cfg m D}, M.HaltsIn t c → M.dual.HaltsIn t c
  | 0, c, h => by
    rcases h with h | h <;> simp [HaltsIn, dual, AltMode.dual, h]
  | t + 1, c, h => by
    rcases h with h | h | ⟨hL, hR⟩
    · simp [HaltsIn, dual, AltMode.dual, h]
    · simp [HaltsIn, dual, AltMode.dual, h]
    · exact Or.inr (Or.inr ⟨haltsIn_dual M hL, haltsIn_dual M hR⟩)

end BinaryAltMachine

/-- Concrete clocked alternating time-space class `ATISP T S`: a language `L` is in `ATISP T S`
when every input `x` has a binary alternating machine on `S(|x|)`-bit configurations whose
depth-`T(|x|)` computation tree halts and evaluates to `L x`. -/
def ATISP (T S : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∀ x : List Bool,
    ∃ M : BinaryAltMachine (S x.length) 2,
      M.HaltsIn (T x.length) M.init ∧ M.val (T x.length) M.init = L x

/-- `ATISP T S` is closed under complement via machine dualization. -/
theorem atisp_compl {T S : ℕ → ℕ} {L : List Bool → Bool} (h : ATISP T S L) :
    ATISP T S (fun x => !L x) := fun x => by
  obtain ⟨M, hH, hV⟩ := h x
  refine ⟨M.dual, M.haltsIn_dual hH, ?_⟩
  change M.dual.val (T x.length) M.init = !L x
  rw [M.val_dual hH, hV]

/-- Uniform `NC` via alternating polylogarithmic time and logarithmic space:
`NC = ATISP(polylog n, O(log n))`. -/
def NC_ATISP (L : List Bool → Bool) : Prop :=
  ∃ k c : ℕ, ATISP (fun n => (Nat.log 2 (n + 2)) ^ k + k) (fun n => c * Nat.log 2 (n + 2) + c) L

/-- `P` via alternating polynomial time and logarithmic space:
`P = ATISP(poly n, O(log n))`. -/
def P_ATISP (L : List Bool → Bool) : Prop :=
  ∃ k c : ℕ, ATISP (fun n => (n + 1) ^ k + k) (fun n => c * Nat.log 2 (n + 2) + c) L

/-- `PSPACE` via alternating exponential time and polynomial space:
`PSPACE = ATISP(2^{poly n}, poly n)`. -/
def PSPACE_ATISP (L : List Bool → Bool) : Prop :=
  ∃ k c : ℕ, ATISP (fun n => 2 ^ ((n + 1) ^ k + k)) (fun n => c * (n + 1) ^ k + c) L

/-- `NC_ATISP` is closed under complement. -/
theorem nc_atisp_compl {L : List Bool → Bool} (h : NC_ATISP L) : NC_ATISP (fun x => !L x) :=
  let ⟨k, c, hA⟩ := h; ⟨k, c, atisp_compl hA⟩

/-- `P_ATISP` is closed under complement. -/
theorem p_atisp_compl {L : List Bool → Bool} (h : P_ATISP L) : P_ATISP (fun x => !L x) :=
  let ⟨k, c, hA⟩ := h; ⟨k, c, atisp_compl hA⟩

/-- `PSPACE_ATISP` is closed under complement. -/
theorem pspace_atisp_compl {L : List Bool → Bool} (h : PSPACE_ATISP L) :
    PSPACE_ATISP (fun x => !L x) :=
  let ⟨k, c, hA⟩ := h; ⟨k, c, atisp_compl hA⟩

/-! ### Bit-Block Packing for `O(S + log T)` Space Compression -/

/-- Number of `k`-bit blocks needed to pack `S` bits (at least `1`). -/
def blockCount (S k : ℕ) : ℕ :=
  max 1 ((S + k - 1) / k)

/-- `blockCount S k` is always positive. -/
theorem blockCount_pos (S k : ℕ) : 1 ≤ blockCount S k :=
  le_max_left 1 _

/-- `blockCount S k * k` covers at least `S` bits whenever `1 ≤ k`. -/
theorem le_blockCount_mul (S k : ℕ) (hk : 1 ≤ k) : S ≤ blockCount S k * k := by
  have h1 : (S + k - 1) / k ≤ blockCount S k := le_max_right 1 _
  have h2 : S ≤ ((S + k - 1) / k) * k := by
    have hdiv := Nat.div_add_mod (S + k - 1) k
    have hmod : (S + k - 1) % k < k := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm] at hdiv
    omega
  exact le_trans h2 (Nat.mul_le_mul_right k h1)

/-- `blockCount S k ≤ S / k + 1` whenever `1 ≤ k`. -/
theorem blockCount_le_div_add_one (S k : ℕ) (hk : 1 ≤ k) : blockCount S k ≤ S / k + 1 := by
  unfold blockCount
  refine max_le (Nat.succ_le_succ (Nat.zero_le _)) ?_
  have h1 : S + k - 1 ≤ S + k := by omega
  calc (S + k - 1) / k ≤ (S + k) / k := Nat.div_le_div_right h1
    _ = S / k + 1 := Nat.add_div_right S (by omega)

/-- Value of a `k`-bit block of binary digits `f : Fin k → ℕ` (each `< 2`). -/
def bitsToNat : ∀ k : ℕ, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => f 0 + 2 * bitsToNat k (fun j => f j.succ)

/-- A `k`-bit block value is strictly below `2 ^ k`. -/
theorem bitsToNat_lt : ∀ (k : ℕ) (f : Fin k → ℕ), (∀ j, f j < 2) → bitsToNat k f < 2 ^ k
  | 0, _, _ => by simp [bitsToNat]
  | k + 1, f, hf => by
    have h0 := hf 0
    have hrec := bitsToNat_lt k (fun j => f j.succ) (fun j => hf j.succ)
    simp only [bitsToNat, pow_succ']
    omega

/-- Binary bit extraction recovers bit `j` from `bitsToNat k f`. -/
theorem bitsToNat_div_mod :
    ∀ (k : ℕ) (f : Fin k → ℕ), (∀ j, f j < 2) →
      ∀ j : Fin k, (bitsToNat k f / 2 ^ j.val) % 2 = f j
  | 0, _, _, j => Fin.elim0 j
  | k + 1, f, hf, j => by
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, bitsToNat]
      have h0 := hf 0
      omega
    · intro j'
      simp only [Fin.val_succ, pow_succ', bitsToNat]
      have h0 := hf 0
      have hdiv : (f 0 + 2 * bitsToNat k (fun i => f i.succ)) / (2 * 2 ^ j'.val) =
          bitsToNat k (fun i => f i.succ) / 2 ^ j'.val := by
        rw [← Nat.div_div_eq_div_mul]
        have hstep : (f 0 + 2 * bitsToNat k (fun i => f i.succ)) / 2 =
            bitsToNat k (fun i => f i.succ) := by omega
        rw [hstep]
      rw [hdiv]
      exact bitsToNat_div_mod k (fun i => f i.succ) (fun i => hf i.succ) j'

/-- Packs an `S`-bit binary configuration into `blockCount S k` coordinates over `Fin (2 ^ k)`. -/
def packBits (S k : ℕ) (c : Cfg S 2) : Cfg (blockCount S k) (2 ^ k) :=
  fun i =>
    ⟨bitsToNat k (fun j => if h : i.val * k + j.val < S then (c ⟨i.val * k + j.val, h⟩).val else 0),
     bitsToNat_lt k _ (fun j => by
       split_ifs with h
       · exact (c ⟨i.val * k + j.val, h⟩).isLt
       · omega)⟩

/-- Unpacks a `blockCount S k`-coordinate `2 ^ k`-ary configuration back to `S` bits. -/
def unpackBits (S k : ℕ) (hk : 1 ≤ k) (u : Cfg (blockCount S k) (2 ^ k)) : Cfg S 2 :=
  fun idx =>
    have hi : idx.val / k < blockCount S k := by
      have hcov := le_blockCount_mul S k hk
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (lt_of_lt_of_le idx.isLt hcov)
    ⟨((u ⟨idx.val / k, hi⟩).val / 2 ^ (idx.val % k)) % 2, Nat.mod_lt _ (by omega)⟩

/-- Unpacking a packed `S`-bit configuration recovers the original configuration identically. -/
theorem unpackBits_packBits (S k : ℕ) (hk : 1 ≤ k) (c : Cfg S 2) :
    unpackBits S k hk (packBits S k c) = c := by
  funext idx
  apply Fin.ext
  simp only [unpackBits, packBits]
  have hmod_lt : idx.val % k < k := Nat.mod_lt _ (by omega)
  have hbit := bitsToNat_div_mod k
    (fun j : Fin k =>
      if h : (idx.val / k) * k + j.val < S then (c ⟨(idx.val / k) * k + j.val, h⟩).val else 0)
    (fun j => by
      split_ifs with h
      · exact (c ⟨(idx.val / k) * k + j.val, h⟩).isLt
      · omega)
    ⟨idx.val % k, hmod_lt⟩
  rw [hbit]
  have heq : (idx.val / k) * k + idx.val % k = idx.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val k
  have hlt : (idx.val / k) * k + idx.val % k < S := by rw [heq]; exact idx.isLt
  simp only [hlt, dite_true]
  exact congrArg (fun idx' : Fin S => (c idx').val) (Fin.ext heq)

/-- Compiles a binary `S`-bit alternating machine into a `2 ^ k`-ary `blockCount S k`-coordinate
alternating machine via lossless bit-block packing. -/
def packedMachine {S : ℕ} (M : BinaryAltMachine S 2) (k : ℕ) (hk : 1 ≤ k) :
    BinaryAltMachine (blockCount S k) (2 ^ k) where
  mode u := M.mode (unpackBits S k hk u)
  leftSucc u := packBits S k (M.leftSucc (unpackBits S k hk u))
  rightSucc u := packBits S k (M.rightSucc (unpackBits S k hk u))
  init := packBits S k M.init

/-- Depth-`t` evaluation of `packedMachine M k` on packed configurations equals `M.val`. -/
theorem packedMachine_val {S : ℕ} (M : BinaryAltMachine S 2) (k : ℕ) (hk : 1 ≤ k) :
    ∀ (t : ℕ) (c : Cfg S 2), (packedMachine M k hk).val t (packBits S k c) = M.val t c
  | 0, c => by
    simp [BinaryAltMachine.val, packedMachine, unpackBits_packBits]
  | t + 1, c => by
    have hmode : (packedMachine M k hk).mode (packBits S k c) = M.mode c := by
      simp [packedMachine, unpackBits_packBits]
    have hL : (packedMachine M k hk).leftSucc (packBits S k c) = packBits S k (M.leftSucc c) := by
      simp [packedMachine, unpackBits_packBits]
    have hR : (packedMachine M k hk).rightSucc (packBits S k c) = packBits S k (M.rightSucc c) := by
      simp [packedMachine, unpackBits_packBits]
    simp only [BinaryAltMachine.val, hmode, hL, hR]
    cases M.mode c <;> simp [packedMachine_val M k hk t]

/-! ## Section 2: Concrete Space-and-Time-Bounded Public-Coin Interactive Proofs -/

/-- A concrete streaming public-coin verifier that maintains only a bounded finite workspace
state `State` across `rounds` interactive rounds. -/
structure StreamingPublicCoinVerifier (State Msg Coin : Type) where
  -- Number of interactive rounds.
  rounds : ℕ
  -- Initial verifier workspace state.
  initState : State
  -- Per-round state transition `(roundIdx, state, proverMsg, publicCoin) ↦ nextState`.
  step : ℕ → State → Msg → Coin → State
  -- Final acceptance predicate on the terminal workspace state.
  finalAccept : State → Bool
  -- Workspace bit-size budget (`Fintype.card State ≤ 2 ^ spaceBits`).
  spaceBits : ℕ
  -- Total verifier time budget (`rounds ≤ timeSteps`).
  timeSteps : ℕ

/-- A deterministic adaptive prover strategy mapping the prior verifier public coins to the
next prover message. -/
abbrev Prover (Msg Coin : Type) := List Coin → Msg

section PublicCoinSemantics

variable {State Msg Coin : Type} [Fintype Coin] [Nonempty Coin]

/-- Exact integer count of coin sequences of length `rem` accepted by `V` against prover `P`,
starting from round `V.rounds - rem`, coin history `hist`, and workspace state `s`. -/
def accNumFrom (V : StreamingPublicCoinVerifier State Msg Coin)
    (P : Prover Msg Coin) : ℕ → List Coin → State → ℕ
  | 0, _, s => if V.finalAccept s then 1 else 0
  | rem + 1, hist, s =>
    let rIdx := V.rounds - (rem + 1)
    let m := P hist
    ∑ c : Coin, accNumFrom V P rem (hist ++ [c]) (V.step rIdx s m c)

/-- Exact integer count of accepting coin transcripts of length `V.rounds`. -/
def accNum (V : StreamingPublicCoinVerifier State Msg Coin) (P : Prover Msg Coin) : ℕ :=
  accNumFrom V P V.rounds [] V.initState

omit [Nonempty Coin] in
/-- `accNumFrom` is bounded by `|Coin| ^ rem`. -/
theorem accNumFrom_le_pow (V : StreamingPublicCoinVerifier State Msg Coin) (P : Prover Msg Coin) :
    ∀ (rem : ℕ) (hist : List Coin) (s : State),
      accNumFrom V P rem hist s ≤ (Fintype.card Coin) ^ rem
  | 0, _, s => by
    simp only [accNumFrom, pow_zero]
    split_ifs <;> omega
  | rem + 1, hist, s => by
    simp only [accNumFrom]
    calc ∑ c : Coin, accNumFrom V P rem (hist ++ [c]) (V.step (V.rounds - (rem + 1)) s (P hist) c)
        ≤ ∑ _c : Coin, (Fintype.card Coin) ^ rem :=
          Finset.sum_le_sum fun c _ => accNumFrom_le_pow V P rem (hist ++ [c]) _
      _ = Fintype.card Coin * (Fintype.card Coin) ^ rem := by simp
      _ = (Fintype.card Coin) ^ (rem + 1) := by rw [pow_succ']

/-- Exact rational acceptance probability from remaining rounds `rem`, history `hist`, and state `s`. -/
def accProbFrom (V : StreamingPublicCoinVerifier State Msg Coin)
    (P : Prover Msg Coin) : ℕ → List Coin → State → ℚ
  | 0, _, s => if V.finalAccept s then 1 else 0
  | rem + 1, hist, s =>
    let rIdx := V.rounds - (rem + 1)
    let m := P hist
    (∑ c : Coin, accProbFrom V P rem (hist ++ [c]) (V.step rIdx s m c)) /
      (Fintype.card Coin : ℚ)

/-- Exact rational acceptance probability of prover `P` interacting with verifier `V`. -/
def accProb (V : StreamingPublicCoinVerifier State Msg Coin) (P : Prover Msg Coin) : ℚ :=
  accProbFrom V P V.rounds [] V.initState

/-- `accProbFrom` equals the exact rational ratio `accNumFrom / |Coin| ^ rem`. -/
theorem accProbFrom_eq_div (V : StreamingPublicCoinVerifier State Msg Coin) (P : Prover Msg Coin) :
    ∀ (rem : ℕ) (hist : List Coin) (s : State),
      accProbFrom V P rem hist s =
        (accNumFrom V P rem hist s : ℚ) / (Fintype.card Coin : ℚ) ^ rem
  | 0, _, s => by
    simp only [accProbFrom, accNumFrom, pow_zero, div_one]
    split_ifs <;> simp
  | rem + 1, hist, s => by
    have hpos : (Fintype.card Coin : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    simp only [accProbFrom, accNumFrom, Nat.cast_sum]
    conv_lhs =>
      arg 1; arg 2; ext c
      rw [accProbFrom_eq_div V P rem (hist ++ [c])]
    rw [← Finset.sum_div, div_div, ← pow_succ]

/-- `accProb` equals `accNum / |Coin| ^ rounds`. -/
theorem accProb_eq_div (V : StreamingPublicCoinVerifier State Msg Coin) (P : Prover Msg Coin) :
    accProb V P = (accNum V P : ℚ) / (Fintype.card Coin : ℚ) ^ V.rounds :=
  accProbFrom_eq_div V P V.rounds [] V.initState

/-- Acceptance probabilities are always nonnegative. -/
theorem accProb_nonneg (V : StreamingPublicCoinVerifier State Msg Coin) (P : Prover Msg Coin) :
    (0 : ℚ) ≤ accProb V P := by
  rw [accProb_eq_div]
  positivity

/-- Acceptance probabilities never exceed `1`. -/
theorem accProb_le_one (V : StreamingPublicCoinVerifier State Msg Coin) (P : Prover Msg Coin) :
    accProb V P ≤ 1 := by
  rw [accProb_eq_div]
  have hden : (0 : ℚ) < (Fintype.card Coin : ℚ) ^ V.rounds := by
    have hc : 0 < Fintype.card Coin := Fintype.card_pos
    positivity
  rw [div_le_one hden]
  exact_mod_cast accNumFrom_le_pow V P V.rounds [] V.initState

end PublicCoinSemantics

/-- Concrete clocked time-space public-coin interactive proof class `IP(T, S)`:
every input `x` has a streaming finite-state public-coin verifier with `rounds ≤ timeSteps ≤ T |x|`,
state cardinality `≤ 2 ^ spaceBits` with `spaceBits ≤ S |x|`, completeness `≥ 2/3` on `L x = true`,
and soundness `≤ 1/3` against all provers on `L x = false`. -/
def IPTimeSpace (T S : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∀ x : List Bool,
    ∃ (State Msg Coin : Type)
      (_ : Fintype State) (_ : Fintype Msg) (_ : Nonempty Msg)
      (_ : Fintype Coin) (_ : Nonempty Coin)
      (V : StreamingPublicCoinVerifier State Msg Coin),
      V.rounds ≤ V.timeSteps ∧
      V.timeSteps ≤ T x.length ∧
      Fintype.card State ≤ 2 ^ V.spaceBits ∧
      V.spaceBits ≤ S x.length ∧
      (L x = true → ∃ P : Prover Msg Coin, (2 : ℚ) / 3 ≤ accProb V P) ∧
      (L x = false → ∀ P : Prover Msg Coin, accProb V P ≤ (1 : ℚ) / 3)

/-- Perfect-completeness refinement of `IPTimeSpace T S`: completeness is exact (`= 1`) while
soundness remains `≤ 1/3`. -/
def PerfectCompletenessIPTimeSpace (T S : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∀ x : List Bool,
    ∃ (State Msg Coin : Type)
      (_ : Fintype State) (_ : Fintype Msg) (_ : Nonempty Msg)
      (_ : Fintype Coin) (_ : Nonempty Coin)
      (V : StreamingPublicCoinVerifier State Msg Coin),
      V.rounds ≤ V.timeSteps ∧
      V.timeSteps ≤ T x.length ∧
      Fintype.card State ≤ 2 ^ V.spaceBits ∧
      V.spaceBits ≤ S x.length ∧
      (L x = true → ∃ P : Prover Msg Coin, accProb V P = 1) ∧
      (L x = false → ∀ P : Prover Msg Coin, accProb V P ≤ (1 : ℚ) / 3)

/-- Every perfect-completeness `IP(T, S)` language belongs to `IPTimeSpace T S`. -/
theorem perfectCompleteness_subset_ipTimeSpace {T S : ℕ → ℕ} {L : List Bool → Bool}
    (h : PerfectCompletenessIPTimeSpace T S L) : IPTimeSpace T S L := fun x => by
  obtain ⟨State, Msg, Coin, hSt, hM, hMn, hC, hCn, V, h1, h2, h3, h4, hComp, hSnd⟩ := h x
  exact ⟨State, Msg, Coin, hSt, hM, hMn, hC, hCn, V, h1, h2, h3, h4,
    fun hx => let ⟨P, hP⟩ := hComp hx; ⟨P, by linarith⟩, hSnd⟩

/-! ## Section 3: Pure-`ZMod p` Polynomials, Schwartz–Zippel, and Low-Degree Extensions -/

section ZModAlgebra

variable {p : ℕ} [hp : Fact p.Prime]

/-- Embeds a Boolean value into `ZMod p` as `0` or `1`. -/
def boolToZMod (p : ℕ) (b : Bool) : ZMod p :=
  if b then 1 else 0

/-- Arithmetization of Boolean OR on `{0, 1}`: `a + b - a * b`. -/
def arithOr {p : ℕ} (a b : ZMod p) : ZMod p :=
  a + b - a * b

/-- Arithmetization of Boolean AND on `{0, 1}`: `a * b`. -/
def arithAnd {p : ℕ} (a b : ZMod p) : ZMod p :=
  a * b

/-- `arithOr` agrees with `Bool.or` under `boolToZMod`. -/
@[simp] theorem arithOr_boolToZMod (p : ℕ) (a b : Bool) :
    arithOr (boolToZMod p a) (boolToZMod p b) = boolToZMod p (a || b) := by
  cases a <;> cases b <;> simp [arithOr, boolToZMod]

/-- `arithAnd` agrees with `Bool.and` under `boolToZMod`. -/
@[simp] theorem arithAnd_boolToZMod (p : ℕ) (a b : Bool) :
    arithAnd (boolToZMod p a) (boolToZMod p b) = boolToZMod p (a && b) := by
  cases a <;> cases b <;> simp [arithAnd, boolToZMod]

/-- `boolToZMod p true ≠ boolToZMod p false` for every prime `p`. -/
theorem boolToZMod_true_ne_false : boolToZMod p true ≠ boolToZMod p false := by
  simp [boolToZMod]

/-- Evaluates a coefficient vector `q : Fin (d + 1) → ZMod p` at `x : ZMod p`. -/
def evalCoeffs {p d : ℕ} (q : Fin (d + 1) → ZMod p) (x : ZMod p) : ZMod p :=
  ∑ i : Fin (d + 1), q i * x ^ i.val

/-- Converts a degree-`≤ d` coefficient vector to a formal univariate polynomial over `ZMod p`. -/
noncomputable def coeffsToPoly {p d : ℕ} (q : Fin (d + 1) → ZMod p) : Polynomial (ZMod p) :=
  ∑ i : Fin (d + 1), Polynomial.C (q i) * Polynomial.X ^ i.val

/-- Evaluating `coeffsToPoly q` at `x` equals `evalCoeffs q x`. -/
@[simp] theorem eval_coeffsToPoly {p d : ℕ} (q : Fin (d + 1) → ZMod p) (x : ZMod p) :
    (coeffsToPoly q).eval x = evalCoeffs q x := by
  simp [coeffsToPoly, evalCoeffs, Polynomial.eval_finsetSum]

/-- `coeffsToPoly q` has degree at most `d`. -/
theorem natDegree_coeffsToPoly_le {p d : ℕ} (q : Fin (d + 1) → ZMod p) :
    (coeffsToPoly q).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact le_trans (Polynomial.natDegree_X_pow_le i.val) (Nat.lt_succ_iff.mp i.isLt)

/-- Extracts the coefficient vector `Fin (d + 1) → ZMod p` of a formal polynomial `f`. -/
noncomputable def polyToCoeffs {p : ℕ} (d : ℕ) (f : Polynomial (ZMod p)) : Fin (d + 1) → ZMod p :=
  fun i => f.coeff i.val

/-- If `f.natDegree ≤ d`, then `coeffsToPoly (polyToCoeffs d f) = f`. -/
theorem coeffsToPoly_polyToCoeffs {p d : ℕ} {f : Polynomial (ZMod p)} (hdeg : f.natDegree ≤ d) :
    coeffsToPoly (polyToCoeffs d f) = f := by
  ext n
  simp only [coeffsToPoly, polyToCoeffs, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n < d + 1
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro i _ hne
      have hval : n ≠ i.val := fun h => hne (Fin.ext h.symm)
      simp [hval]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hgt : f.natDegree < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hval : n ≠ i.val := by omega
    simp [hval]

/-- If `f.natDegree ≤ d`, then `evalCoeffs (polyToCoeffs d f) x = f.eval x`. -/
@[simp] theorem evalCoeffs_polyToCoeffs {p d : ℕ} {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree ≤ d) (x : ZMod p) :
    evalCoeffs (polyToCoeffs d f) x = f.eval x := by
  rw [← eval_coeffsToPoly, coeffsToPoly_polyToCoeffs hdeg]

/-- **Univariate Root Bound over `ZMod p`:** a nonzero polynomial `f : Polynomial (ZMod p)`
vanishes at most `f.natDegree` times in `ZMod p`. -/
theorem zmod_poly_root_card_le {f : Polynomial (ZMod p)} (hf : f ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => f.eval x = 0).card ≤ f.natDegree := by
  have hsub : (Finset.univ.filter fun x : ZMod p => f.eval x = 0) ⊆ f.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact hx.2
  calc (Finset.univ.filter fun x : ZMod p => f.eval x = 0).card
      ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    _ ≤ f.natDegree := Polynomial.card_roots' f

/-- **Univariate Schwartz–Zippel Counting Bound over `ZMod p`:** distinct polynomials of degree
`≤ d` agree on at most `d` elements of `ZMod p`. -/
theorem zmod_poly_agree_card_le {d : ℕ} {f g : Polynomial (ZMod p)}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (hne : f ≠ g) :
    (Finset.univ.filter fun x : ZMod p => f.eval x = g.eval x).card ≤ d := by
  have hne' : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (f - g).natDegree ≤ d := le_trans (Polynomial.natDegree_sub_le f g) (max_le hf hg)
  have hfilt : (Finset.univ.filter fun x : ZMod p => f.eval x = g.eval x) =
      (Finset.univ.filter fun x : ZMod p => (f - g).eval x = 0) := by
    ext x
    simp [Polynomial.eval_sub, sub_eq_zero]
  rw [hfilt]
  exact le_trans (zmod_poly_root_card_le hne') hdeg

/-- **Univariate Schwartz–Zippel Probability Bound over `ZMod p`:** two distinct polynomials of
degree `≤ d` agree at a uniform random `r : ZMod p` with probability at most `d / p`. -/
theorem zmod_schwartz_zippel_prob {d : ℕ} {f g : Polynomial (ZMod p)}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (hne : f ≠ g) :
    ((Finset.univ.filter fun x : ZMod p => f.eval x = g.eval x).card : ℚ) / (p : ℚ) ≤
      (d : ℚ) / (p : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.out.pos
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (zmod_poly_agree_card_le hf hg hne)) hp_pos.le

/-! ### Low-Degree Grid Interpolation (`lagrange1D`, `lde`, `eqLDE`, `linePt`) -/

/-- Embeds a `D`-ary coordinate `a : Fin D` into `ZMod p`. -/
def embedDigit (p : ℕ) {D : ℕ} (a : Fin D) : ZMod p :=
  (a.val : ZMod p)

/-- Embeds a `D`-ary configuration vector `b : Cfg m D` into `Fin m → ZMod p`. -/
def embedVec (p : ℕ) {m D : ℕ} (b : Cfg m D) : Fin m → ZMod p :=
  fun i => embedDigit p (b i)

omit hp in
/-- When `D ≤ p`, `embedDigit p` is injective on `Fin D`. -/
theorem embedDigit_injective {D : ℕ} (hDp : D ≤ p) {a b : Fin D}
    (h : embedDigit p a = embedDigit p b) : a = b := by
  have ha : a.val < p := lt_of_lt_of_le a.isLt hDp
  have hb : b.val < p := lt_of_lt_of_le b.isLt hDp
  have hval : a.val = b.val := by
    have := congrArg ZMod.val h
    simp only [embedDigit, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  exact Fin.ext hval

/-- Computable 1D Lagrange basis evaluation `L_a(x)` on `{0, ..., D - 1} ⊆ ZMod p`. -/
def lagrange1D (p D : ℕ) (a : Fin D) (x : ZMod p) : ZMod p :=
  ∏ b ∈ Finset.univ.erase a, (x - (b.val : ZMod p)) * ((a.val : ZMod p) - (b.val : ZMod p))⁻¹

/-- Formal univariate Lagrange basis polynomial `L_a(X) ∈ (ZMod p)[X]`. -/
noncomputable def lagrange1DPoly (p D : ℕ) (a : Fin D) : Polynomial (ZMod p) :=
  ∏ b ∈ Finset.univ.erase a,
    Polynomial.C (((a.val : ZMod p) - (b.val : ZMod p))⁻¹) *
      (Polynomial.X - Polynomial.C (b.val : ZMod p))

/-- Evaluating `lagrange1DPoly p D a` at `x` equals `lagrange1D p D a x`. -/
@[simp] theorem eval_lagrange1DPoly (p D : ℕ) (a : Fin D) (x : ZMod p) :
    (lagrange1DPoly p D a).eval x = lagrange1D p D a x := by
  simp only [lagrange1DPoly, lagrange1D, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, mul_comm]

/-- Degree bound for the 1D Lagrange basis polynomial: `natDegree ≤ D - 1`. -/
theorem natDegree_lagrange1DPoly_le (p D : ℕ) (a : Fin D) :
    (lagrange1DPoly p D a).natDegree ≤ D - 1 := by
  unfold lagrange1DPoly
  calc (∏ b ∈ Finset.univ.erase a,
          Polynomial.C (((a.val : ZMod p) - (b.val : ZMod p))⁻¹) *
            (Polynomial.X - Polynomial.C (b.val : ZMod p))).natDegree
      ≤ ∑ b ∈ Finset.univ.erase a,
          (Polynomial.C (((a.val : ZMod p) - (b.val : ZMod p))⁻¹) *
            (Polynomial.X - Polynomial.C (b.val : ZMod p))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _b ∈ Finset.univ.erase a, 1 := by
        refine Finset.sum_le_sum fun b _ => ?_
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
    _ = (Finset.univ.erase a).card := by simp
    _ = D - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ a)]

/-- Kronecker delta property of `lagrange1D` on grid points `Fin D` when `D ≤ p`. -/
theorem lagrange1D_grid {D : ℕ} (hDp : D ≤ p) (a b : Fin D) :
    lagrange1D p D a (embedDigit p b) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, lagrange1D, embedDigit]
    refine Finset.prod_eq_one fun c hc => ?_
    have hne : c ≠ a := (Finset.mem_erase.mp hc).1
    have hdiff : (a.val : ZMod p) - (c.val : ZMod p) ≠ 0 := by
      intro h0
      have heq : embedDigit p a = embedDigit p c := sub_eq_zero.mp h0
      exact hne (embedDigit_injective hDp heq).symm
    exact mul_inv_cancel₀ hdiff
  · simp only [hab, ite_false, lagrange1D, embedDigit]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) ?_
    simp

/-- Multivariate Lagrange basis product `∏ i, L_{c i}(x i)` over `Fin m → ZMod p`. -/
def lagrangeVec (p : ℕ) {m D : ℕ} (c : Cfg m D) (x : Fin m → ZMod p) : ZMod p :=
  ∏ i : Fin m, lagrange1D p D (c i) (x i)

/-- Kronecker delta property of `lagrangeVec` on grid points `embedVec p b`. -/
theorem lagrangeVec_grid {m D : ℕ} (hDp : D ≤ p) (c b : Cfg m D) :
    lagrangeVec p c (embedVec p b) = if c = b then 1 else 0 := by
  by_cases hcb : c = b
  · subst hcb
    simp only [ite_true, lagrangeVec, embedVec]
    exact Finset.prod_eq_one fun i _ => by simp [lagrange1D_grid hDp]
  · simp only [hcb, ite_false, lagrangeVec, embedVec]
    have hex : ∃ i : Fin m, c i ≠ b i := by
      by_contra hall
      push Not at hall
      exact hcb (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [lagrange1D_grid hDp, hi]

/-- Low-degree extension of any grid function `f : Cfg m D → ZMod p` to `Fin m → ZMod p`. -/
def lde {p m D : ℕ} (f : Cfg m D → ZMod p) (x : Fin m → ZMod p) : ZMod p :=
  ∑ c : Cfg m D, f c * lagrangeVec p c x

/-- `lde f` agrees with `f` at every grid point `embedVec p b`. -/
theorem lde_embedVec {m D : ℕ} (hDp : D ≤ p) (f : Cfg m D → ZMod p) (b : Cfg m D) :
    lde f (embedVec p b) = f b := by
  simp only [lde]
  rw [Finset.sum_eq_single b]
  · simp [lagrangeVec_grid hDp]
  · intro c _ hne
    simp [lagrangeVec_grid hDp, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Product-form equality polynomial `eqLDE x y = ∏ i, ∑ a, L_a(x i) * L_a(y i)` evaluable
in `O(m · D²)` field operations and `O(log p)` auxiliary space. -/
def eqLDE (p : ℕ) {m : ℕ} (D : ℕ) (x y : Fin m → ZMod p) : ZMod p :=
  ∏ i : Fin m, ∑ a : Fin D, lagrange1D p D a (x i) * lagrange1D p D a (y i)

/-- At any grid point `y = embedVec p b`, `eqLDE p D x (embedVec p b) = lagrangeVec p b x`. -/
theorem eqLDE_embedVec {m D : ℕ} (hDp : D ≤ p) (x : Fin m → ZMod p) (b : Cfg m D) :
    eqLDE p D x (embedVec p b) = lagrangeVec p b x := by
  simp only [eqLDE, lagrangeVec, embedVec]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (b i)]
  · simp [lagrange1D_grid hDp]
  · intro a _ hne
    simp [lagrange1D_grid hDp, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Fundamental LDE sum identity: `lde f x = ∑ b, eqLDE p D x (embedVec p b) * f b`. -/
theorem lde_eq_sum_eqLDE {m D : ℕ} (hDp : D ≤ p) (f : Cfg m D → ZMod p) (x : Fin m → ZMod p) :
    lde f x = ∑ b : Cfg m D, eqLDE p D x (embedVec p b) * f b := by
  simp only [lde]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eqLDE_embedVec hDp, mul_comm]

/-- Single-coordinate polynomial slice of `lagrangeVec p c` with coordinate `i` left free. -/
noncomputable def lagrangeVecCoordPoly (p : ℕ) {m D : ℕ} (c : Cfg m D)
    (x : Fin m → ZMod p) (i : Fin m) : Polynomial (ZMod p) :=
  Polynomial.C (∏ j ∈ Finset.univ.erase i, lagrange1D p D (c j) (x j)) *
    lagrange1DPoly p D (c i)

/-- Evaluating `lagrangeVecCoordPoly` at `u` equals `lagrangeVec p c (Function.update x i u)`. -/
theorem eval_lagrangeVecCoordPoly (p : ℕ) {m D : ℕ} (c : Cfg m D)
    (x : Fin m → ZMod p) (i : Fin m) (u : ZMod p) :
    (lagrangeVecCoordPoly p c x i).eval u = lagrangeVec p c (Function.update x i u) := by
  simp only [lagrangeVecCoordPoly, lagrangeVec, Polynomial.eval_mul, Polynomial.eval_C,
    eval_lagrange1DPoly]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
  congr 1
  · simp [Function.update_self]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hne]

/-- Single-coordinate polynomial slice of `lde f` in coordinate `i`. -/
noncomputable def ldeCoordPoly {p m D : ℕ} (f : Cfg m D → ZMod p)
    (x : Fin m → ZMod p) (i : Fin m) : Polynomial (ZMod p) :=
  ∑ c : Cfg m D, Polynomial.C (f c) * lagrangeVecCoordPoly p c x i

/-- Evaluating `ldeCoordPoly` at `u` equals `lde f (Function.update x i u)`. -/
theorem eval_ldeCoordPoly {p m D : ℕ} (f : Cfg m D → ZMod p)
    (x : Fin m → ZMod p) (i : Fin m) (u : ZMod p) :
    (ldeCoordPoly f x i).eval u = lde f (Function.update x i u) := by
  simp only [ldeCoordPoly, lde, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, eval_lagrangeVecCoordPoly]

/-- `ldeCoordPoly` has degree at most `D - 1` in each coordinate `i`. -/
theorem natDegree_ldeCoordPoly_le {p m D : ℕ} (f : Cfg m D → ZMod p)
    (x : Fin m → ZMod p) (i : Fin m) :
    (ldeCoordPoly f x i).natDegree ≤ D - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ => ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact natDegree_lagrange1DPoly_le p D (c i)

/-- Single-coordinate polynomial slice of `eqLDE p D x y` in coordinate `i` of `y`. -/
noncomputable def eqLDECoordPoly (p : ℕ) {m : ℕ} (D : ℕ)
    (x y : Fin m → ZMod p) (i : Fin m) : Polynomial (ZMod p) :=
  Polynomial.C (∏ j ∈ Finset.univ.erase i,
      ∑ a : Fin D, lagrange1D p D a (x j) * lagrange1D p D a (y j)) *
    ∑ a : Fin D, Polynomial.C (lagrange1D p D a (x i)) * lagrange1DPoly p D a

/-- Evaluating `eqLDECoordPoly` at `u` equals `eqLDE p D x (Function.update y i u)`. -/
theorem eval_eqLDECoordPoly (p : ℕ) {m : ℕ} (D : ℕ)
    (x y : Fin m → ZMod p) (i : Fin m) (u : ZMod p) :
    (eqLDECoordPoly p D x y i).eval u = eqLDE p D x (Function.update y i u) := by
  simp only [eqLDECoordPoly, eqLDE, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, eval_lagrange1DPoly]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
  congr 1
  · simp [Function.update_self]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hne]

/-- `eqLDECoordPoly` has degree at most `D - 1`. -/
theorem natDegree_eqLDECoordPoly_le (p : ℕ) {m : ℕ} (D : ℕ)
    (x y : Fin m → ZMod p) (i : Fin m) :
    (eqLDECoordPoly p D x y i).natDegree ≤ D - 1 := by
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact natDegree_lagrange1DPoly_le p D a

/-! ### Affine Random-Line Combination `linePt` -/

/-- Affine random line combining two `m`-coordinate field points:
`linePt xL xR u = (1 - u) • xL + u • xR`. -/
def linePt {p m : ℕ} (xL xR : Fin m → ZMod p) (u : ZMod p) : Fin m → ZMod p :=
  fun i => (1 - u) * xL i + u * xR i

/-- At `u = 0`, `linePt xL xR 0 = xL`. -/
@[simp] theorem linePt_zero {p m : ℕ} (xL xR : Fin m → ZMod p) :
    linePt xL xR (0 : ZMod p) = xL := by
  funext i; simp [linePt]

/-- At `u = 1`, `linePt xL xR 1 = xR`. -/
@[simp] theorem linePt_one {p m : ℕ} (xL xR : Fin m → ZMod p) :
    linePt xL xR (1 : ZMod p) = xR := by
  funext i; simp [linePt]

/-- Formal affine line polynomial for coordinate `i`: `(1 - X) * xL i + X * xR i`. -/
noncomputable def lineCoordPoly {p m : ℕ} (xL xR : Fin m → ZMod p) (i : Fin m) :
    Polynomial (ZMod p) :=
  (1 - Polynomial.X) * Polynomial.C (xL i) + Polynomial.X * Polynomial.C (xR i)

/-- Evaluating `lineCoordPoly` at `u` equals `linePt xL xR u i`. -/
@[simp] theorem eval_lineCoordPoly {p m : ℕ} (xL xR : Fin m → ZMod p) (i : Fin m) (u : ZMod p) :
    (lineCoordPoly xL xR i).eval u = linePt xL xR u i := by
  simp [lineCoordPoly, linePt]; ring

/-- `lineCoordPoly` has degree at most `1`. -/
theorem natDegree_lineCoordPoly_le {p m : ℕ} (xL xR : Fin m → ZMod p) (i : Fin m) :
    (lineCoordPoly xL xR i).natDegree ≤ 1 := by
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, add_zero]
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) Polynomial.natDegree_X_le)
  · refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, add_zero]
    exact Polynomial.natDegree_X_le

/-- Formal univariate polynomial restricting `lde f` to the affine line `linePt xL xR`. -/
noncomputable def ldeLinePoly {p m D : ℕ} (f : Cfg m D → ZMod p)
    (xL xR : Fin m → ZMod p) : Polynomial (ZMod p) :=
  ∑ c : Cfg m D,
    Polynomial.C (f c) * ∏ i : Fin m, (lagrange1DPoly p D (c i)).comp (lineCoordPoly xL xR i)

/-- Evaluating `ldeLinePoly` at `u` equals `lde f (linePt xL xR u)`. -/
@[simp] theorem eval_ldeLinePoly {p m D : ℕ} (f : Cfg m D → ZMod p)
    (xL xR : Fin m → ZMod p) (u : ZMod p) :
    (ldeLinePoly f xL xR).eval u = lde f (linePt xL xR u) := by
  simp only [ldeLinePoly, lde, lagrangeVec, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_comp, eval_lineCoordPoly,
    eval_lagrange1DPoly]

/-- **Random-Line Degree Bound:** restricting `lde f` to any affine line has univariate degree
at most `m * (D - 1)`. -/
theorem natDegree_ldeLinePoly_le {p m D : ℕ} (f : Cfg m D → ZMod p)
    (xL xR : Fin m → ZMod p) :
    (ldeLinePoly f xL xR).natDegree ≤ m * (D - 1) := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ => ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  calc (∏ i : Fin m, (lagrange1DPoly p D (c i)).comp (lineCoordPoly xL xR i)).natDegree
      ≤ ∑ i : Fin m, ((lagrange1DPoly p D (c i)).comp (lineCoordPoly xL xR i)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin m, (D - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc ((lagrange1DPoly p D (c i)).comp (lineCoordPoly xL xR i)).natDegree
            ≤ (lagrange1DPoly p D (c i)).natDegree * (lineCoordPoly xL xR i).natDegree :=
              Polynomial.natDegree_comp_le
          _ ≤ (D - 1) * 1 :=
              Nat.mul_le_mul (natDegree_lagrange1DPoly_le p D (c i))
                (natDegree_lineCoordPoly_le xL xR i)
          _ = D - 1 := Nat.mul_one _
    _ = m * (D - 1) := by simp

/-! ### 1-Variable Streaming Sumcheck Round Verifier -/

/-- Evaluates the grid sum `∑ h : Fin D, evalCoeffs q (h.val : ZMod p)` of a univariate
degree-`≤ d` polynomial sent by the prover. -/
def sumOverGrid {p d : ℕ} (D : ℕ) (q : Fin (d + 1) → ZMod p) : ZMod p :=
  ∑ h : Fin D, evalCoeffs q (h.val : ZMod p)

/-- Checks the 1-variable sumcheck round equation `∑_{h ∈ Fin D} q(h) = claim`. -/
def sumcheckRoundCheck {p d : ℕ} (D : ℕ) (claim : ZMod p) (q : Fin (d + 1) → ZMod p) : Bool :=
  decide (sumOverGrid D q = claim)

/-- **1-Variable Sumcheck Completeness:** if `truePoly` has degree `≤ d` and its grid sum equals
`claim`, then sending `polyToCoeffs d truePoly` passes `sumcheckRoundCheck` and yields exact
agreement at every challenge `r : ZMod p`. -/
theorem sumcheckRound_complete {d D : ℕ} {truePoly : Polynomial (ZMod p)}
    (hdeg : truePoly.natDegree ≤ d) {claim : ZMod p}
    (hsum : ∑ h : Fin D, truePoly.eval (h.val : ZMod p) = claim) :
    sumcheckRoundCheck D claim (polyToCoeffs d truePoly) = true ∧
      ∀ r : ZMod p, evalCoeffs (polyToCoeffs d truePoly) r = truePoly.eval r := by
  refine ⟨?_, fun r => evalCoeffs_polyToCoeffs hdeg r⟩
  simp only [sumcheckRoundCheck, sumOverGrid]
  exact decide_eq_true (by simpa [evalCoeffs_polyToCoeffs hdeg] using hsum)

/-- **1-Variable Sumcheck Soundness:** if `claim ≠ ∑_{h ∈ Fin D} truePoly.eval h`, then for
ANY degree-`≤ d` prover message `q` that passes `sumcheckRoundCheck D claim q`, the number of
random coins `r : ZMod p` where `evalCoeffs q r = truePoly.eval r` is at most `d`. -/
theorem sumcheckRound_sound {d D : ℕ} {truePoly : Polynomial (ZMod p)}
    (hdeg : truePoly.natDegree ≤ d) {claim : ZMod p}
    (hfalse : ∑ h : Fin D, truePoly.eval (h.val : ZMod p) ≠ claim)
    (q : Fin (d + 1) → ZMod p) (hpass : sumcheckRoundCheck D claim q = true) :
    (Finset.univ.filter fun r : ZMod p => evalCoeffs q r = truePoly.eval r).card ≤ d := by
  have hsum_q : sumOverGrid D q = claim := decide_eq_true_eq.mp hpass
  have hne : coeffsToPoly q ≠ truePoly := by
    intro heq
    apply hfalse
    rw [← hsum_q]
    simp only [sumOverGrid]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← heq, eval_coeffsToPoly]
  have hfilt :
      (Finset.univ.filter fun r : ZMod p => evalCoeffs q r = truePoly.eval r) =
        (Finset.univ.filter fun r : ZMod p => (coeffsToPoly q).eval r = truePoly.eval r) := by
    ext r; simp
  rw [hfilt]
  exact zmod_poly_agree_card_le (natDegree_coeffsToPoly_le q) hdeg hne

end ZModAlgebra

end PNP.FL93PublicCoinIPAndAltSpaceCore
