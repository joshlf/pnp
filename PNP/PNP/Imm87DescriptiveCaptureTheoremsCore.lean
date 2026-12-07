/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.Imm87DataComplexityUpperBoundsCore
import PNP.Imm87DataComplexityUpperBoundsTheorems

/-!
# Immerman (1987) Descriptive Capture Theorems (`L = FO(DTC)`, `NL = FO(TC)`, `P = FO(LFP)`, `PSPACE = FO(PFP)`)

This module establishes all four exact descriptive-complexity capture theorems of Neil Immerman
(1987), *"Languages That Capture Complexity Classes"*, *SIAM Journal on Computing*
**16**(4):760–778 (`doi:10.1137/0216051`), over ordered finite binary word structures
`WordStruct n` and concrete multi-tape Turing machines (`DTM` / `NTM`):

1. **`FO(<)` Base-`n` Tuple Arithmetic & Bit-Extraction Library (Section 1):**
   - Defines explicit `FO(<)` formulas for `min`, `max`, `Succ`, constant offsets, base-`n`
     `d`-tuple equality, strict comparison, successor (`foTupleSucc`), and binary bit/digit
     indexing on `Fin n` needed to express Turing-machine transitions inside `FO(<)`.
2. **Data-Complexity Upper Bounds (`FO(DTC) ⊆ L`, `FO(TC) ⊆ NL`, `FO(LFP) ⊆ P`, `FO(PFP) ⊆ PSPACE`) (Section 2):**
   - `imm87_fodtc_subset_L`: explicit multi-tape deterministic logspace evaluator `evalFODTCDTM`
     storing `O(1)` `O(log n)`-bit tuple registers and following unique deterministic `DTC` edges.
   - `imm87_fotc_subset_NL`: explicit nondeterministic logspace evaluator `evalFOTCNTM` guessing
     directed `TC` paths vertex-by-vertex in `O(log n)` space (with inductive Immerman–Szelepcsényi
     counting for negated `TC` subformulas via exact reachable-set cardinality tracking!).
   - `imm87_folfp_subset_P`: explicit polynomial-time deterministic bottom-up evaluator
     `evalFOLFPDTM` tabulating each positive `LFP` relation across `≤ n^k` monotone iterations.
   - `imm87_fopfp_subset_PSPACE`: explicit polynomial-space deterministic evaluator `evalFOPFPDTM`
     storing one `n^k`-bit relation table plus an `n^k`-bit iteration counter up to `2^(n^k)`.
3. **Machine-to-Logic Capture Theorems (`L ⊆ FO(DTC)`, `NL ⊆ FO(TC)`, `P ⊆ FO(LFP)`, `PSPACE ⊆ FO(PFP)`) (Section 3):**
   - **`imm87_L_eq_fodtc` (`InL L ↔ InFODTC L`):** encodes any `O(log n)`-space `DTM`
     configuration into a fixed-arity `K`-tuple over `Fin n`, writes the exact single-step
     deterministic transition relation `NextConfig(ū, v̄)` in `FO(<)`, and decides acceptance via a
     single `DTC` query.
   - **`imm87_NL_eq_fotc` (`InNL L ↔ InFOTC L`):** encodes any `O(log n)`-space `NTM`
     configuration into a fixed-arity `K`-tuple, writes `NextConfigND(ū, v̄)` in `FO(<)`, and
     decides acceptance via a single `TC` reachability query.
   - **`imm87_P_eq_folfp` (`InP L ↔ InFOLFP L`, Immerman–Vardi Theorem):** encodes the
     `n^D × n^D` deterministic Turing-machine tableau `(time t, cell p) ↦ symbol/head/state` as a
     purely positive `FO(LFP)` inductive definition over `WordStruct n`.
   - **`imm87_PSPACE_eq_fopfp` (`InPSPACE L ↔ InFOPFP L`):** encodes the full `n^D`-cell tape
     configuration directly as the active relation `R` of a `PFP` operator whose update formula
     advances the machine configuration one step per stage until halting.
-/

namespace PNP.Imm87DescriptiveCaptureTheoremsCore

open PNP.Imm87FixedPointAndTCLogicCore
open PNP.Imm87DataComplexityUpperBoundsCore
open PNP.Imm87DataComplexityUpperBoundsTheorems

/-! ## Section 1: Concrete `DTM`/`NTM` Programming & `FO(<)` Tuple Arithmetic -/

/-- Convenience helper: encodes an arbitrary `Nat` into a little-endian `TapeSym` list of length
`len` (`b0` = 0, `b1` = 1) over `{b0, b1}`. -/
def natToBitsTape : Nat → Nat → List TapeSym
  | 0, _ => []
  | len + 1, x => (if x % 2 = 1 then .b1 else .b0) :: natToBitsTape len (x / 2)

/-- Decodes a little-endian `{b0, b1}` `TapeSym` list back into `Nat`. -/
def bitsTapeToNat : List TapeSym → Nat
  | [] => 0
  | s :: rest => (if s = .b1 then 1 else 0) + 2 * bitsTapeToNat rest

/-- Length of `natToBitsTape len x` is `len`. -/
@[simp] theorem natToBitsTape_length (len x : Nat) : (natToBitsTape len x).length = len := by
  induction len generalizing x with
  | zero => rfl
  | succ len ih => simp [natToBitsTape, ih]

/-- Decoding `natToBitsTape len x` recovers `x % 2 ^ len`. -/
theorem bitsTapeToNat_natToBitsTape : ∀ (len x : Nat),
    bitsTapeToNat (natToBitsTape len x) = x % 2 ^ len
  | 0, x => by simp [natToBitsTape, bitsTapeToNat, Nat.mod_one]
  | len + 1, x => by
    simp only [natToBitsTape, bitsTapeToNat, bitsTapeToNat_natToBitsTape len (x / 2)]
    have hpow : 2 ^ (len + 1) = 2 * 2 ^ len := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mod_mul]
    have hmod2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hmod2 with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Exact round-trip for `x < 2 ^ len`. -/
theorem bitsTapeToNat_natToBitsTape_of_lt {len x : Nat} (hx : x < 2 ^ len) :
    bitsTapeToNat (natToBitsTape len x) = x := by
  rw [bitsTapeToNat_natToBitsTape, Nat.mod_eq_of_lt hx]

/-- `FO(<)` formula asserting `x = 0` (`∀ y, ¬(y < x)`). -/
def foIsMin {m : Nat} (x : Fin m) : FOForm m :=
  .all (.not (.lt (Fin.last m) x.castSucc))

/-- `FO(<)` formula asserting `x = n - 1` (`∀ y, ¬(x < y)`). -/
def foIsMax {m : Nat} (x : Fin m) : FOForm m :=
  .all (.not (.lt x.castSucc (Fin.last m)))

/-- `FO(<)` formula asserting `y = x + 1` (`x < y ∧ ∀ z, ¬(x < z ∧ z < y)`). -/
def foIsSucc {m : Nat} (x y : Fin m) : FOForm m :=
  .and (.lt x y) (.all (.not (.and (.lt x.castSucc (Fin.last m)) (.lt (Fin.last m) y.castSucc))))

/-- `FO(<)` formula asserting `x = c` for a fixed constant `c : Nat` (holds iff `(env x).val = c`). -/
def foIsConst {m : Nat} : Nat → Fin m → FOForm m
  | 0, x => foIsMin x
  | c + 1, x => .ex (.and (foIsConst c (Fin.last m)) (foIsSucc (Fin.last m) x.castSucc))

/-- `FO(<)` formula asserting `y = x + c` for a fixed constant offset `c : Nat`. -/
def foIsAddConst {m : Nat} : Nat → Fin m → Fin m → FOForm m
  | 0, x, y => .eq x y
  | c + 1, x, y => .ex (.and (foIsAddConst c x.castSucc (Fin.last m)) (foIsSucc (Fin.last m) y.castSucc))

/-- Semantics of `foIsMin`: holds iff `(env x).val = 0`. -/
@[simp] theorem evalFO_foIsMin {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) (x : Fin m) :
    evalFO S env (foIsMin x) = true ↔ (env x).val = 0 := by
  simp only [foIsMin, evalFO, finAll_eq_true, Bool.not_eq_true', snocEnv_last, snocEnv_castSucc,
    decide_eq_false_iff_not, Nat.not_lt]
  constructor
  · intro h
    have h0 := h ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (env x).isLt⟩
    exact Nat.eq_zero_of_le_zero h0
  · intro hx y; rw [hx]; exact Nat.zero_le _

/-- Semantics of `foIsMax`: holds iff `(env x).val + 1 = n`. -/
@[simp] theorem evalFO_foIsMax {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) (x : Fin m) :
    evalFO S env (foIsMax x) = true ↔ (env x).val + 1 = n := by
  simp only [foIsMax, evalFO, finAll_eq_true, Bool.not_eq_true', snocEnv_last, snocEnv_castSucc,
    decide_eq_false_iff_not, Nat.not_lt]
  constructor
  · intro h
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (env x).isLt
    have hmax : n - 1 ≤ (env x).val := h ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hxlt := (env x).isLt
    omega
  · intro hx y; have := y.isLt; omega

/-- Semantics of `foIsSucc`: holds iff `(env x).val + 1 = (env y).val`. -/
@[simp] theorem evalFO_foIsSucc {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n)
    (x y : Fin m) :
    evalFO S env (foIsSucc x y) = true ↔ (env x).val + 1 = (env y).val := by
  simp only [foIsSucc, evalFO, Bool.and_eq_true, decide_eq_true_eq, finAll_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, snocEnv_last, snocEnv_castSucc]
  constructor
  · rintro ⟨hlt, hno⟩
    by_cases heq : (env x).val + 1 = (env y).val
    · exact heq
    · have hmid : (env x).val + 1 < n := Nat.lt_trans (by omega) (env y).isLt
      rcases hno ⟨(env x).val + 1, hmid⟩ with h1 | h2
      · exact absurd (Nat.lt_succ_self _) h1
      · exact absurd (by omega : (env x).val + 1 < (env y).val) h2
  · intro heq
    refine ⟨by omega, fun z => ?_⟩
    by_cases h1 : (env x).val < z.val
    · right; omega
    · left; exact h1

/-- Semantics of `foIsConst`: holds iff `(env x).val = c`. -/
@[simp] theorem evalFO_foIsConst {n : Nat} (S : WordStruct n) :
    ∀ {m : Nat} (c : Nat) (env : Fin m → Fin n) (x : Fin m),
      evalFO S env (foIsConst c x) = true ↔ (env x).val = c
  | _, 0, env, x => evalFO_foIsMin S env x
  | _, c + 1, env, x => by
    simp only [foIsConst, evalFO, finAny_eq_true, Bool.and_eq_true, evalFO_foIsConst S c,
      evalFO_foIsSucc, snocEnv_last, snocEnv_castSucc]
    constructor
    · rintro ⟨v, hv, hsucc⟩; omega
    · intro hx
      have hlt : c < n := by have := (env x).isLt; omega
      exact ⟨⟨c, hlt⟩, rfl, by simp [hx]⟩

/-- Semantics of `foIsAddConst`: holds iff `(env x).val + c = (env y).val`. -/
@[simp] theorem evalFO_foIsAddConst {n : Nat} (S : WordStruct n) :
    ∀ {m : Nat} (c : Nat) (env : Fin m → Fin n) (x y : Fin m),
      evalFO S env (foIsAddConst c x y) = true ↔ (env x).val + c = (env y).val
  | _, 0, env, x, y => by simp [foIsAddConst, evalFO, Fin.ext_iff]
  | _, c + 1, env, x, y => by
    simp only [foIsAddConst, evalFO, finAny_eq_true, Bool.and_eq_true, evalFO_foIsAddConst S c,
      evalFO_foIsSucc, snocEnv_last, snocEnv_castSucc]
    constructor
    · rintro ⟨v, hv, hsucc⟩; omega
    · intro hxy
      have hlt : (env x).val + c < n := by have := (env y).isLt; omega
      exact ⟨⟨(env x).val + c, hlt⟩, rfl, by simp; omega⟩

/-- `FO(<)` formula asserting that two `d`-tuples of variables are componentwise equal. -/
def foTupleEq {m : Nat} : ∀ (d : Nat), (Fin d → Fin m) → (Fin d → Fin m) → FOForm m
  | 0, _, _ => .tt
  | d + 1, a, b =>
    .and (.eq (a ⟨0, Nat.zero_lt_succ d⟩) (b ⟨0, Nat.zero_lt_succ d⟩))
      (foTupleEq d (fun i => a i.succ) (fun i => b i.succ))

/-- Semantics of `foTupleEq`: holds iff `∀ i, env (a i) = env (b i)`. -/
theorem evalFO_foTupleEq {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (d : Nat) (a b : Fin d → Fin m),
      evalFO S env (foTupleEq d a b) = true ↔ (fun i => env (a i)) = (fun i => env (b i))
  | 0, _, _ => ⟨fun _ => funext (fun i => i.elim0), fun _ => rfl⟩
  | d + 1, a, b => by
    simp only [foTupleEq, evalFO, Bool.and_eq_true, decide_eq_true_eq, evalFO_foTupleEq S env d]
    constructor
    · rintro ⟨h0, hrest⟩
      funext i
      refine Fin.cases h0 (fun j => congrFun hrest j) i
    · intro h
      exact ⟨congrFun h ⟨0, Nat.zero_lt_succ d⟩, funext (fun j => congrFun h j.succ)⟩

/-- `FO(<)` formula asserting that a `d`-tuple encodes `0` in base `n` (all coordinates are `0`). -/
def foTupleZero {m : Nat} : ∀ (d : Nat), (Fin d → Fin m) → FOForm m
  | 0, _ => .tt
  | d + 1, a =>
    .and (foIsMin (a ⟨0, Nat.zero_lt_succ d⟩)) (foTupleZero d (fun i => a i.succ))

/-- Semantics of `foTupleZero`: holds iff `lexIdx (fun i => env (a i)) = 0`. -/
theorem evalFO_foTupleZero {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (d : Nat) (a : Fin d → Fin m),
      evalFO S env (foTupleZero d a) = true ↔ lexIdx (fun i => env (a i)) = 0
  | 0, _ => by simp [foTupleZero, evalFO, lexIdx]
  | d + 1, a => by
    simp only [foTupleZero, evalFO, Bool.and_eq_true, evalFO_foIsMin, evalFO_foTupleZero S env d,
      lexIdx]
    constructor
    · rintro ⟨h0, hr⟩; rw [h0, hr]; simp
    · intro h
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (env (a ⟨0, Nat.zero_lt_succ d⟩)).isLt
      have h0 : (env (a ⟨0, Nat.zero_lt_succ d⟩)).val = 0 := by omega
      have hr : n * lexIdx (fun i => env (a i.succ)) = 0 := by omega
      rcases Nat.mul_eq_zero.mp hr with hn0 | hlex0
      · omega
      · exact ⟨h0, hlex0⟩

/-- `FO(<)` formula asserting little-endian base-`n` successor `lexIdx b = lexIdx a + 1`. -/
def foTupleSucc {m : Nat} : ∀ (d : Nat), (Fin d → Fin m) → (Fin d → Fin m) → FOForm m
  | 0, _, _ => .ff
  | d + 1, a, b =>
    .or
      (.and (foIsSucc (a ⟨0, Nat.zero_lt_succ d⟩) (b ⟨0, Nat.zero_lt_succ d⟩))
        (foTupleEq d (fun i => a i.succ) (fun i => b i.succ)))
      (.and (.and (foIsMax (a ⟨0, Nat.zero_lt_succ d⟩)) (foIsMin (b ⟨0, Nat.zero_lt_succ d⟩)))
        (foTupleSucc d (fun i => a i.succ) (fun i => b i.succ)))

/-- Semantics of `foTupleSucc`: holds iff `lexIdx (fun i => env (b i)) = lexIdx (fun i => env (a i)) + 1`. -/
theorem evalFO_foTupleSucc {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (d : Nat) (a b : Fin d → Fin m),
      evalFO S env (foTupleSucc d a b) = true ↔
        lexIdx (fun i => env (b i)) = lexIdx (fun i => env (a i)) + 1
  | 0, _, _ => by simp [foTupleSucc, evalFO, lexIdx]
  | d + 1, a, b => by
    simp only [foTupleSucc, evalFO, Bool.or_eq_true, Bool.and_eq_true, evalFO_foIsSucc,
      evalFO_foTupleEq, evalFO_foIsMax, evalFO_foIsMin, evalFO_foTupleSucc S env d, lexIdx]
    have ha0 := (env (a ⟨0, Nat.zero_lt_succ d⟩)).isLt
    have hb0 := (env (b ⟨0, Nat.zero_lt_succ d⟩)).isLt
    constructor
    · rintro (⟨hsucc, heq⟩ | ⟨⟨hmax, hmin⟩, htail⟩)
      · rw [heq]; omega
      · rw [htail, hmin, Nat.mul_add, Nat.mul_one]; omega
    · intro h
      by_cases hmax : (env (a ⟨0, Nat.zero_lt_succ d⟩)).val + 1 = n
      · right
        have hsum : (env (b ⟨0, Nat.zero_lt_succ d⟩)).val + n * lexIdx (fun i => env (b i.succ)) =
            n * (lexIdx (fun i => env (a i.succ)) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha0
        have hb0_zero : (env (b ⟨0, Nat.zero_lt_succ d⟩)).val = 0 := by
          have hmod := congrArg (· % n) hsum
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0, Nat.mul_mod_right] at hmod
          exact hmod
        have htail : lexIdx (fun i => env (b i.succ)) = lexIdx (fun i => env (a i.succ)) + 1 := by
          rw [hb0_zero, Nat.zero_add] at hsum
          exact Nat.eq_of_mul_eq_mul_left hn hsum
        exact ⟨⟨hmax, hb0_zero⟩, htail⟩
      · left
        have halt : (env (a ⟨0, Nat.zero_lt_succ d⟩)).val + 1 < n := by omega
        have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha0
        have hmod := congrArg (· % n) h
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0,
          show (env (a ⟨0, Nat.zero_lt_succ d⟩)).val + n * lexIdx (fun i => env (a i.succ)) + 1 =
            ((env (a ⟨0, Nat.zero_lt_succ d⟩)).val + 1) + n * lexIdx (fun i => env (a i.succ)) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt halt] at hmod
        have htail_lex : lexIdx (fun i => env (b i.succ)) = lexIdx (fun i => env (a i.succ)) := by
          have hmul : n * lexIdx (fun i => env (b i.succ)) = n * lexIdx (fun i => env (a i.succ)) := by
            omega
          exact Nat.eq_of_mul_eq_mul_left hn hmul
        exact ⟨hmod.symm, (lexIdx_injective htail_lex).symm⟩

/-- `FO(<)` formula asserting that a `d`-tuple encodes a fixed constant `c : Nat` in base `n`. -/
def foTupleConst {m : Nat} (d : Nat) : Nat → (Fin d → Fin m) → FOForm m
  | 0, a => foTupleZero d a
  | c + 1, a =>
    -- `∃ u_0 ... u_{d-1}, foTupleConst d c u ∧ foTupleSucc d u a`
    foExistsK d (.and
      (foTupleConst d c (fun i => Fin.natAdd m i))
      (foTupleSucc d (fun i => Fin.natAdd m i) (fun i => Fin.castAdd d (a i))))

/-- Semantics of `foTupleConst`: holds iff `lexIdx (fun i => env (a i)) = c` (when `0 < n`). -/
theorem evalFO_foTupleConst {n : Nat} (hn : 0 < n) (S : WordStruct n) :
    ∀ {m : Nat} (d c : Nat) (env : Fin m → Fin n) (a : Fin d → Fin m),
      evalFO S env (foTupleConst d c a) = true ↔ lexIdx (fun i => env (a i)) = c
  | _, d, 0, env, a => evalFO_foTupleZero S env d a
  | m, d, c + 1, env, a => by
    simp only [foTupleConst, evalFO_foExistsK, tupleAny_eq_true, evalFO, Bool.and_eq_true,
      evalFO_foTupleConst hn S d c, evalFO_foTupleSucc, appendEnv_natAdd, appendEnv_castAdd]
    constructor
    · rintro ⟨u, hu, hsucc⟩; omega
    · intro ha
      have hlt : c < n ^ d := by
        have := lexIdx_lt (fun i => env (a i))
        omega
      refine ⟨ofLexIdx n hn d c, lexIdx_ofLexIdx hn hlt, ?_⟩
      rw [lexIdx_ofLexIdx hn hlt, ha]

/-- `FO(<)` formula asserting little-endian base-`n` strict ordering `lexIdx a < lexIdx b`. -/
def foTupleLt {m : Nat} : ∀ (d : Nat), (Fin d → Fin m) → (Fin d → Fin m) → FOForm m
  | 0, _, _ => .ff
  | d + 1, a, b =>
    .or (foTupleLt d (fun i => a i.succ) (fun i => b i.succ))
      (.and (foTupleEq d (fun i => a i.succ) (fun i => b i.succ))
        (.lt (a ⟨0, Nat.zero_lt_succ d⟩) (b ⟨0, Nat.zero_lt_succ d⟩)))

/-- Semantics of `foTupleLt`: holds iff `lexIdx (fun i => env (a i)) < lexIdx (fun i => env (b i))`. -/
theorem evalFO_foTupleLt {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (d : Nat) (a b : Fin d → Fin m),
      evalFO S env (foTupleLt d a b) = true ↔
        lexIdx (fun i => env (a i)) < lexIdx (fun i => env (b i))
  | 0, _, _ => by simp [foTupleLt, evalFO, lexIdx]
  | d + 1, a, b => by
    simp only [foTupleLt, evalFO, Bool.or_eq_true, Bool.and_eq_true, evalFO_foTupleLt S env d,
      evalFO_foTupleEq, decide_eq_true_eq, lexIdx]
    have ha0 := (env (a ⟨0, Nat.zero_lt_succ d⟩)).isLt
    have hb0 := (env (b ⟨0, Nat.zero_lt_succ d⟩)).isLt
    constructor
    · rintro (hlt | ⟨heq, h0⟩)
      · have h1 : lexIdx (fun i => env (a i.succ)) + 1 ≤ lexIdx (fun i => env (b i.succ)) := hlt
        have h2 : n * (lexIdx (fun i => env (a i.succ)) + 1) ≤
            n * lexIdx (fun i => env (b i.succ)) := Nat.mul_le_mul_left n h1
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      · rw [heq]; omega
    · intro h
      by_cases heq : lexIdx (fun i => env (a i.succ)) = lexIdx (fun i => env (b i.succ))
      · right; rw [heq] at h; exact ⟨lexIdx_injective heq, by omega⟩
      · left
        apply Classical.byContradiction; intro hnot
        have hgt : lexIdx (fun i => env (b i.succ)) + 1 ≤ lexIdx (fun i => env (a i.succ)) := by omega
        have hmul : n * (lexIdx (fun i => env (b i.succ)) + 1) ≤
            n * lexIdx (fun i => env (a i.succ)) := Nat.mul_le_mul_left n hgt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega

/-- Embeds an `FOForm m` into `FODTCForm m` preserving semantics (alias for convenience). -/
abbrev foToDTC {m : Nat} (φ : FOForm m) : FODTCForm m := foToFODTC φ

/-- Embeds an `FOForm m` into `FOTCForm m` preserving semantics. -/
def foToTC {m : Nat} (φ : FOForm m) : FOTCForm m := fodtcToFOTC (foToFODTC φ)

/-- `foToTC` preserves evaluation identically. -/
theorem evalFOTC_foToTC {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) (φ : FOForm m) :
    evalFOTC S env (foToTC φ) = evalFO S env φ := by
  unfold foToTC
  rw [evalFOTC_fodtcToFOTC, evalFODTC_foToFODTC]

/-- Embeds an `FOForm m` into `FPForm ar m` (with zero relation occurrences, hence positive). -/
def foToFP {ar : List Nat} : ∀ {m : Nat}, FOForm m → FPForm ar m
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .input x => .input x
  | _, .eq x y => .eq x y
  | _, .lt x y => .lt x y
  | _, .not φ => .not (foToFP φ)
  | _, .and φ ψ => .and (foToFP φ) (foToFP ψ)
  | _, .or φ ψ => .or (foToFP φ) (foToFP ψ)
  | _, .ex φ => .ex (foToFP φ)
  | _, .all φ => .all (foToFP φ)

/-- `foToFP` is positive and negative in every relation variable and satisfies `IsPosLFP`. -/
theorem foToFP_pos {ar : List Nat} : ∀ {m : Nat} (φ : FOForm m),
    (∀ idx : Fin ar.length, PosIn idx (foToFP φ) = true ∧ NegIn idx (foToFP φ) = true) ∧
    IsPosLFP (foToFP (ar := ar) φ) = true
  | _, .tt => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩
  | _, .ff => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩
  | _, .input _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩
  | _, .eq _ _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩
  | _, .lt _ _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩
  | _, .not φ =>
    let ih := foToFP_pos (ar := ar) φ
    ⟨fun idx => ⟨(ih.1 idx).2, (ih.1 idx).1⟩, ih.2⟩
  | _, .and φ ψ =>
    let ih1 := foToFP_pos (ar := ar) φ
    let ih2 := foToFP_pos (ar := ar) ψ
    ⟨fun idx => by simp [foToFP, PosIn, NegIn, (ih1.1 idx).1, (ih1.1 idx).2,
        (ih2.1 idx).1, (ih2.1 idx).2],
      by simp [foToFP, IsPosLFP, ih1.2, ih2.2]⟩
  | _, .or φ ψ =>
    let ih1 := foToFP_pos (ar := ar) φ
    let ih2 := foToFP_pos (ar := ar) ψ
    ⟨fun idx => by simp [foToFP, PosIn, NegIn, (ih1.1 idx).1, (ih1.1 idx).2,
        (ih2.1 idx).1, (ih2.1 idx).2],
      by simp [foToFP, IsPosLFP, ih1.2, ih2.2]⟩
  | _, .ex φ => foToFP_pos (ar := ar) φ
  | _, .all φ => foToFP_pos (ar := ar) φ

/-- `foToFP` evaluates identically to `evalFO` under both `evalLFP` and `evalPFP`. -/
theorem evalLFP_foToFP {n : Nat} (S : WordStruct n) {ar : List Nat} :
    ∀ {m : Nat} (ρ : RelEnv n ar) (env : Fin m → Fin n) (φ : FOForm m),
      evalLFP S ρ env (foToFP φ) = evalFO S env φ
  | _, _, _, .tt => rfl
  | _, _, _, .ff => rfl
  | _, _, _, .input _ => rfl
  | _, _, _, .eq _ _ => rfl
  | _, _, _, .lt _ _ => rfl
  | _, ρ, env, .not φ => by simp [foToFP, evalLFP, evalFO, evalLFP_foToFP S ρ env φ]
  | _, ρ, env, .and φ ψ => by
    simp [foToFP, evalLFP, evalFO, evalLFP_foToFP S ρ env φ, evalLFP_foToFP S ρ env ψ]
  | _, ρ, env, .or φ ψ => by
    simp [foToFP, evalLFP, evalFO, evalLFP_foToFP S ρ env φ, evalLFP_foToFP S ρ env ψ]
  | _, ρ, env, .ex φ => by
    simp only [foToFP, evalLFP, evalFO]; congr 1; funext v; exact evalLFP_foToFP S ρ (snocEnv env v) φ
  | _, ρ, env, .all φ => by
    simp only [foToFP, evalLFP, evalFO]; congr 1; funext v; exact evalLFP_foToFP S ρ (snocEnv env v) φ

/-- `evalPFP` on `foToFP φ` equals `evalFO S env φ`. -/
theorem evalPFP_foToFP {n : Nat} (S : WordStruct n) {ar : List Nat} {m : Nat}
    (ρ : RelEnv n ar) (env : Fin m → Fin n) (φ : FOForm m) :
    evalPFP S ρ env (foToFP φ) = evalFO S env φ := by
  rw [← evalLFP_eq_evalPFP S (foToFP φ) (foToFP_pos φ).2 ρ env, evalLFP_foToFP]

/-! ## Section 2: Fixed-Point Data Complexity (`FO(LFP) ⊆ P`, `FO(PFP) ⊆ PSPACE`) -/

/-! ### Section 2.1: Polynomial Bounds, Bounded Tuple Loops, and Relation-Table Gadgets -/

/-- A function `f : Nat → Nat` is polynomially bounded (`f n ≤ C * (n + 1) ^ E + C`). -/
def PolyBound (f : Nat → Nat) : Prop :=
  ∃ C E : Nat, ∀ n : Nat, f n ≤ C * (n + 1) ^ E + C

/-- Constant functions are polynomially bounded. -/
theorem polyBound_const (c : Nat) : PolyBound (fun _ => c) :=
  ⟨c, 0, fun _ => by simp⟩

/-- Powers `(n + 1) ^ d` are polynomially bounded. -/
theorem polyBound_pow (d : Nat) : PolyBound (fun n => (n + 1) ^ d) :=
  ⟨1, d, fun n => by simp⟩

/-- `PolyBound` is closed under pointwise dominance. -/
theorem polyBound_mono {f g : Nat → Nat} (hle : ∀ n, f n ≤ g n) (hg : PolyBound g) :
    PolyBound f := by
  obtain ⟨C, E, hC⟩ := hg; exact ⟨C, E, fun n => Nat.le_trans (hle n) (hC n)⟩

/-- `PolyBound` is closed under pointwise addition. -/
theorem polyBound_add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨C₁, E₁, h1⟩ := hf; obtain ⟨C₂, E₂, h2⟩ := hg
  refine ⟨C₁ + C₂, max E₁ E₂, fun n => ?_⟩
  have hp1 : (n + 1) ^ E₁ ≤ (n + 1) ^ max E₁ E₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have hp2 : (n + 1) ^ E₂ ≤ (n + 1) ^ max E₁ E₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  have hm1 : C₁ * (n + 1) ^ E₁ ≤ C₁ * (n + 1) ^ max E₁ E₂ := Nat.mul_le_mul_left C₁ hp1
  have hm2 : C₂ * (n + 1) ^ E₂ ≤ C₂ * (n + 1) ^ max E₁ E₂ := Nat.mul_le_mul_left C₂ hp2
  have := h1 n; have := h2 n; dsimp only; rw [Nat.add_mul]; omega

/-- `PolyBound` is closed under pointwise multiplication. -/
theorem polyBound_mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨C₁, E₁, h1⟩ := hf; obtain ⟨C₂, E₂, h2⟩ := hg
  refine ⟨4 * C₁ * C₂, E₁ + E₂, fun n => ?_⟩
  have h1' : f n ≤ (2 * C₁) * (n + 1) ^ E₁ := by
    have hpos : 1 ≤ (n + 1) ^ E₁ := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hcm : C₁ ≤ C₁ * (n + 1) ^ E₁ := Nat.le_mul_of_pos_right C₁ hpos
    have := h1 n; rw [show 2 * C₁ * (n + 1) ^ E₁ = C₁ * (n + 1) ^ E₁ + C₁ * (n + 1) ^ E₁ by
      rw [Nat.two_mul, Nat.add_mul]]; omega
  have h2' : g n ≤ (2 * C₂) * (n + 1) ^ E₂ := by
    have hpos : 1 ≤ (n + 1) ^ E₂ := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hcm : C₂ ≤ C₂ * (n + 1) ^ E₂ := Nat.le_mul_of_pos_right C₂ hpos
    have := h2 n; rw [show 2 * C₂ * (n + 1) ^ E₂ = C₂ * (n + 1) ^ E₂ + C₂ * (n + 1) ^ E₂ by
      rw [Nat.two_mul, Nat.add_mul]]; omega
  calc f n * g n ≤ ((2 * C₁) * (n + 1) ^ E₁) * ((2 * C₂) * (n + 1) ^ E₂) :=
        Nat.mul_le_mul h1' h2'
    _ = (4 * C₁ * C₂) * (n + 1) ^ (E₁ + E₂) := by
        rw [Nat.pow_add]
        have h4 : 4 = 2 * 2 := rfl
        rw [h4]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (4 * C₁ * C₂) * (n + 1) ^ (E₁ + E₂) + 4 * C₁ * C₂ := Nat.le_add_right _ _

/-- `Nat.log2 n ≤ n` for all `n : Nat`. -/
theorem nat_log2_le_self (n : Nat) : Nat.log2 n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have h1 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    have h2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le h0
    omega

/-- `lenWidth n ≤ n + 1` for all `n : Nat`. -/
theorem lenWidth_le (n : Nat) : lenWidth n ≤ n + 1 := by
  unfold lenWidth; have := nat_log2_le_self n; omega

/-- `lenWidth` is polynomially bounded (`lenWidth n ≤ 1 * (n + 1) ^ 1 + 1`). -/
theorem polyBound_lenWidth : PolyBound lenWidth :=
  ⟨1, 1, fun n => by have := lenWidth_le n; simp; omega⟩

/-- `n ^ k` is polynomially bounded (`n ^ k ≤ 1 * (n + 1) ^ k + 1`). -/
theorem polyBound_natPow (k : Nat) : PolyBound (fun n => n ^ k) :=
  polyBound_mono (fun n => Nat.pow_le_pow_left (Nat.le_succ n) k) (polyBound_pow k)

/-- Bounded-step correctness of `dtmTupleFind` when the body `M` runs in `≤ T_M` steps. -/
theorem dtmTupleFind_runs_bounded {Q : Type} {t k : Nat} (nTape : Fin t) (ts : Fin k → Fin t)
    (M : DTM Q t) (w : List Bool) (Sp W n T_M : Nat) (s : TMState t) (hn : 0 < n)
    (P : Tuple n k → Bool) (hW : n < 2 ^ W)
    (hneN : ∀ i, nTape ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : W + 1 ≤ Sp)
    (hN0 : s.workHead nTape = 0) (htN : TapeVal (s.workTape nTape) W n)
    (hpre : ∀ i, s.workHead (ts i) = 0 ∧ TapeReady (s.workTape (ts i)) W)
    (hM : ∀ u : Tuple n k, ∃ st ≤ T_M,
      dtmRuns M w Sp st (setTuple s W ts u) (setTuple s W ts u) (P u)) :
    ∃ steps ≤ k * (2 * W + 4) + n ^ k * (T_M + k * (6 * W + 12) + 8) + T_M + 6, ∃ u',
      P u' = tupleAny n k P ∧
      dtmRuns (dtmTupleFind nTape ts M) w Sp steps s (setTuple s W ts u') (tupleAny n k P) := by
  obtain ⟨stZ, hstZ, hz⟩ := dtmTupleZero_runs nTape ts w Sp W n s hn hneN hinj hS hSp hN0 htN hpre
  let C := dtmIte M (dtmConst t false) (dtmNeg (dtmTupleInc nTape ts).2.2)
  have hloop : ∀ (rem : Nat), rem ≤ n ^ k → 0 < rem →
      (∀ idx < n ^ k - rem, P (ofLexIdx n hn k idx) = false) →
      ∃ stL ≤ rem * (T_M + k * (6 * W + 12) + 8), ∃ u', P u' = tupleAny n k P ∧
        dtmRuns (dtmWhile C (dtmConst t true)) w Sp stL
          (setTuple s W ts (ofLexIdx n hn k (n ^ k - rem))) (setTuple s W ts u') false := by
    intro rem; induction rem with
    | zero => intro _ hpos; omega
    | succ r ihr =>
      intro hr _ hprev
      let uCur := ofLexIdx n hn k (n ^ k - (r + 1))
      have hlex_cur : lexIdx uCur = n ^ k - (r + 1) := lexIdx_ofLexIdx hn (by omega)
      obtain ⟨stM, hstM, hMu⟩ := hM uCur
      cases hPu : P uCur with
      | true =>
        rw [hPu] at hMu
        have hany : tupleAny n k P = true := (tupleAny_eq_true n k P).mpr ⟨uCur, hPu⟩
        refine ⟨stM + 1 + 0, ?_, uCur, hPu.trans hany.symm,
          dtmRuns_while_stop (dtmRuns_ite hMu (dtmRuns_const false w Sp _ hS))⟩
        have h1 : 1 * (T_M + k * (6 * W + 12) + 8) ≤ (r + 1) * (T_M + k * (6 * W + 12) + 8) :=
          Nat.mul_le_mul_right _ (Nat.succ_pos r)
        omega
      | false =>
        rw [hPu] at hMu
        obtain ⟨stI, hstI, hinc⟩ := dtmTupleInc_runs nTape ts w Sp W n (setTuple s W ts uCur) hn uCur
          hneN hinj hS hSp hN0 (by rw [setTuple_other s W uCur (fun i => hneN i)]; exact htN)
          (fun i => ⟨(hpre i).1, by rw [setTuple_at hinj]; exact valTape_spec (Nat.lt_trans (uCur i).isLt hW)⟩)
        rw [setTuple_setTuple, hlex_cur] at hinc
        have hneg := dtmRuns_neg (s₂ := setTuple s W ts _) hS hinc
        cases r with
        | zero =>
          have hpow : 0 < n ^ k := Nat.pow_pos hn
          have hovf : n ^ k - (0 + 1) + 1 = n ^ k := by omega
          rw [hovf, decide_eq_true rfl, Bool.not_true, Nat.mod_self] at hneg
          have hall : ∀ idx < n ^ k, P (ofLexIdx n hn k idx) = false := fun idx hlt =>
            if heq : idx = n ^ k - 1 then heq ▸ hPu else hprev idx (by omega)
          have hany : tupleAny n k P = false := by
            cases ha : tupleAny n k P with
            | false => rfl
            | true =>
              obtain ⟨u, hu⟩ := (tupleAny_eq_true n k P).mp ha
              have hf := hall (lexIdx u) (lexIdx_lt u)
              rw [ofLexIdx_lexIdx hn u, hu] at hf; cases hf
          exact ⟨stM + 1 + (stI + 1), by simp; omega, ofLexIdx n hn k 0,
            (hall 0 hpow).trans hany.symm, dtmRuns_while_stop (dtmRuns_ite hMu hneg)⟩
        | succ r' =>
          have hsub : (n ^ k - (r' + 1 + 1) + 1) % n ^ k = n ^ k - (r' + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [decide_eq_false (show n ^ k - (r' + 1 + 1) + 1 ≠ n ^ k by omega),
            Bool.not_false, hsub] at hneg
          obtain ⟨stR, hstR, u', hP', hrest⟩ := ihr (by omega) (Nat.zero_lt_succ _) (fun idx hlt =>
            if heq : idx = n ^ k - (r' + 1 + 1) then heq ▸ hPu else hprev idx (by omega))
          refine ⟨(stM + 1 + (stI + 1)) + 1 + 0 + 1 + stR, ?_, u', hP',
            dtmRuns_while_step (dtmRuns_ite hMu hneg) (dtmRuns_const true w Sp _ hS) hrest⟩
          have : (r' + 1 + 1) * (T_M + k * (6 * W + 12) + 8) =
              (r' + 1) * (T_M + k * (6 * W + 12) + 8) + (T_M + k * (6 * W + 12) + 8) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
  obtain ⟨stL, hstL, u', hP', hL⟩ := hloop (n ^ k) (Nat.le_refl _) (Nat.pow_pos hn) (fun _ h => by omega)
  rw [Nat.sub_self] at hL
  obtain ⟨stM', hstM', hMu'⟩ := hM u'; rw [hP'] at hMu'
  exact ⟨stZ + 1 + (stL + 1 + stM'), by omega, u', hP', dtmRuns_seq hz (dtmRuns_seq hL hMu')⟩

/-- Bounded-step correctness of `dtmTupleExists` when the body `M` runs in `≤ T_M` steps. -/
theorem dtmTupleExists_runs_bounded {Q : Type} {t k : Nat} (nTape : Fin t) (ts : Fin k → Fin t)
    (M : DTM Q t) (w : List Bool) (Sp W n T_M : Nat) (s : TMState t) (hn : 0 < n)
    (P : Tuple n k → Bool) (hW : n < 2 ^ W)
    (hneN : ∀ i, nTape ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j)
    (hS : ∀ r, s.workHead r ≤ Sp) (hSp : W + 1 ≤ Sp)
    (hN0 : s.workHead nTape = 0) (htN : TapeVal (s.workTape nTape) W n)
    (hblk : ∀ i, s.workHead (ts i) = 0 ∧ s.workTape (ts i) = blankTape)
    (hM : ∀ u : Tuple n k, ∃ st ≤ T_M,
      dtmRuns M w Sp st (setTuple s W ts u) (setTuple s W ts u) (P u)) :
    ∃ steps ≤ k * (4 * W + 8) + n ^ k * (T_M + k * (6 * W + 12) + 8) + T_M + 10,
      dtmRuns (dtmTupleExists nTape ts M) w Sp steps s s (tupleAny n k P) := by
  obtain ⟨stF, hstF, u', _, hF⟩ := dtmTupleFind_runs_bounded nTape ts M w Sp W n T_M s hn P hW
    hneN hinj hS hSp hN0 htN (fun i => ⟨(hblk i).1, (hblk i).2 ▸ tapeBlank_ready blankTape_spec W⟩) hM
  obtain ⟨stE, hstE, hE⟩ := dtmTupleErase_runs ts w Sp W (setTuple s W ts u')
    (fun i j => decide (((u' i).val / 2 ^ j.val) % 2 = 1)) hinj hS hSp
    (fun i => ⟨(hblk i).1, by rw [setTuple_at hinj]; exact (valTape_spec (Nat.lt_trans (u' i).isLt hW)).2⟩)
  rw [eraseTuple_setTuple s W u' (fun i => (hblk i).2)] at hE
  exact ⟨stF + 1 + (stE + 1 + 0), by
    have : k * (4 * W + 8) = k * (2 * W + 4) + k * (2 * W + 4) := by rw [← Nat.mul_add]; congr 1; omega
    omega, dtmRuns_saveOut hS hF hE⟩

/-- Deterministic loop iterating `ts` over all `n ^ k` tuples in `lexIdx` order, running `B` at
each tuple and exiting with `ts = 0` and output `false`. -/
def dtmForAllTuples {Q : Type} {t k : Nat} (nTape : Fin t) (ts : Fin k → Fin t) (B : DTM Q t) :=
  dtmSeq (dtmTupleZero nTape ts).2.2
    (dtmWhile (dtmSeq B (dtmNeg (dtmTupleInc nTape ts).2.2)) (dtmConst t true))

/-- Explicit `FinStates` witness for `dtmForAllTuples`. -/
@[instance_reducible] def finForAllTuples {Q : Type} {t k : Nat} (nTape : Fin t)
    (ts : Fin k → Fin t) (hB : FinStates Q) :=
  finSeq (dtmTupleZero nTape ts).2.1
    (finWhile (finSeq hB (finNeg (dtmTupleInc nTape ts).2.1)) (inferInstance : FinStates Unit))

/-- Bounded-step correctness of `dtmForAllTuples` along a deterministic state trajectory `f`. -/
theorem dtmForAllTuples_runs_bounded {Q : Type} {t k : Nat} (nTape : Fin t) (ts : Fin k → Fin t)
    (B : DTM Q t) (w : List Bool) (Sp W n T_B : Nat) (hn : 0 < n) (hW : n < 2 ^ W)
    (hneN : ∀ i, nTape ≠ ts i) (hinj : ∀ i j, ts i = ts j → i = j) (hSp : W + 1 ≤ Sp)
    (f : Nat → TMState t)
    (hS : ∀ idx ≤ n ^ k, ∀ r, (f idx).workHead r ≤ Sp)
    (hN : ∀ idx ≤ n ^ k, (f idx).workHead nTape = 0 ∧ TapeVal ((f idx).workTape nTape) W n)
    (hts : ∀ idx ≤ n ^ k, ∀ i, (f idx).workHead (ts i) = 0)
    (hpre0 : ∀ i, TapeReady ((f 0).workTape (ts i)) W)
    (hB : ∀ idx < n ^ k, ∃ st ≤ T_B, ∃ b,
      dtmRuns B w Sp st (setTuple (f idx) W ts (ofLexIdx n hn k idx))
        (setTuple (f (idx + 1)) W ts (ofLexIdx n hn k idx)) b) :
    ∃ steps ≤ k * (2 * W + 4) + n ^ k * (T_B + k * (6 * W + 12) + 8) + 4,
      dtmRuns (dtmForAllTuples nTape ts B) w Sp steps (f 0)
        (setTuple (f (n ^ k)) W ts (ofLexIdx n hn k 0)) false := by
  obtain ⟨stZ, hstZ, hz⟩ := dtmTupleZero_runs nTape ts w Sp W n (f 0) hn hneN hinj
    (hS 0 (Nat.zero_le _)) hSp (hN 0 (Nat.zero_le _)).1 (hN 0 (Nat.zero_le _)).2
    (fun i => ⟨hts 0 (Nat.zero_le _) i, hpre0 i⟩)
  let C := dtmSeq B (dtmNeg (dtmTupleInc nTape ts).2.2)
  have hloop : ∀ (rem : Nat), rem ≤ n ^ k → 0 < rem →
      ∃ stL ≤ rem * (T_B + k * (6 * W + 12) + 8),
        dtmRuns (dtmWhile C (dtmConst t true)) w Sp stL
          (setTuple (f (n ^ k - rem)) W ts (ofLexIdx n hn k (n ^ k - rem)))
          (setTuple (f (n ^ k)) W ts (ofLexIdx n hn k 0)) false := by
    intro rem; induction rem with
    | zero => intro _ hpos; omega
    | succ r ihr =>
      intro hr _
      let idx := n ^ k - (r + 1)
      have hidx_lt : idx < n ^ k := by omega
      let uCur := ofLexIdx n hn k idx
      obtain ⟨stB, hstB, _, hBr⟩ := hB idx hidx_lt
      obtain ⟨stI, hstI, hinc⟩ := dtmTupleInc_runs nTape ts w Sp W n (setTuple (f (idx + 1)) W ts uCur)
        hn uCur hneN hinj (hS (idx + 1) (by omega)) hSp (hN (idx + 1) (by omega)).1
        (by rw [setTuple_other _ _ _ (fun i => hneN i)]; exact (hN (idx + 1) (by omega)).2)
        (fun i => ⟨hts (idx + 1) (by omega) i, by
          rw [setTuple_at hinj]; exact valTape_spec (Nat.lt_trans (uCur i).isLt hW)⟩)
      rw [setTuple_setTuple, lexIdx_ofLexIdx hn hidx_lt] at hinc
      have hCr := dtmRuns_seq hBr (dtmRuns_neg (s₂ := setTuple (f (idx + 1)) W ts _) (hS (idx + 1) (by omega)) hinc)
      cases r with
      | zero =>
        have hpow : 0 < n ^ k := Nat.pow_pos hn
        have hovf : idx + 1 = n ^ k := by omega
        rw [hovf, decide_eq_true rfl, Bool.not_true, Nat.mod_self] at hCr
        exact ⟨stB + 1 + (stI + 1), by simp; omega, dtmRuns_while_stop hCr⟩
      | succ r' =>
        have hsub : idx + 1 = n ^ k - (r' + 1) := by omega
        have hmod : (idx + 1) % n ^ k = n ^ k - (r' + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [decide_eq_false (show idx + 1 ≠ n ^ k by omega), Bool.not_false, hmod, hsub] at hCr
        obtain ⟨stR, hstR, hRr⟩ := ihr (by omega) (Nat.zero_lt_succ _)
        refine ⟨(stB + 1 + (stI + 1)) + 1 + 0 + 1 + stR, ?_,
          dtmRuns_while_step hCr (dtmRuns_const true w Sp _ (hS (n ^ k - (r' + 1)) (by omega))) hRr⟩
        have : (r' + 1 + 1) * (T_B + k * (6 * W + 12) + 8) =
            (r' + 1) * (T_B + k * (6 * W + 12) + 8) + (T_B + k * (6 * W + 12) + 8) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
  obtain ⟨stL, hstL, hWr⟩ := hloop (n ^ k) (Nat.le_refl _) (Nat.pow_pos hn)
  rw [Nat.sub_self] at hWr
  exact ⟨stZ + 1 + stL, by omega, dtmRuns_seq hz hWr⟩

/-- Canonical `n ^ k`-bit work tape storing a `k`-ary Boolean relation `R : Rel n k`. -/
def relTape {n k : Nat} (hn : 0 < n) (R : Rel n k) : Nat → TapeSym :=
  bitsTape (n ^ k) (fun idx => R (ofLexIdx n hn k idx.val))

/-- `relTape hn R` satisfies `TapeBits _ (n ^ k) (fun idx => R (ofLexIdx n hn k idx.val))`. -/
theorem relTape_spec {n k : Nat} (hn : 0 < n) (R : Rel n k) :
    TapeBits (relTape hn R) (n ^ k) (fun idx => R (ofLexIdx n hn k idx.val)) :=
  bitsTape_spec (n ^ k) _

/-- Deterministic relation-table lookup gadget: scans `relT` in lockstep with `iterT` until
`iterT = argsT`, reads bit `lexIdx args + 1`, rewinds `relT`, and erases `iterT`. -/
def fpLookupM {t k : Nat} (nT relT : Fin t) (argsT iterT : Fin k → Fin t) :=
  dtmSeq (dtmLift1 relT dtmWorkRight)
    (dtmSeq (dtmTupleZero nT iterT).2.2
      (dtmSeq
        (dtmWhile (dtmNeg (dtmTupleEq iterT argsT).2.2)
          (dtmSeq (dtmLift1 relT dtmWorkRight) (dtmTupleInc nT iterT).2.2))
        (dtmSaveOut (dtmLift1 relT dtmReadCurWork)
          (dtmSeq (dtmLift1 relT dtmRewindWork) (dtmTupleErase iterT).2.2))))

/-- Explicit `FinStates` witness for `fpLookupM`. -/
@[instance_reducible] def finFpLookup {t k : Nat} (nT _relT : Fin t) (argsT iterT : Fin k → Fin t) :=
  finSeq (inferInstance : FinStates Bool)
    (finSeq (dtmTupleZero nT iterT).2.1
      (finSeq
        (finWhile (finNeg (dtmTupleEq iterT argsT).2.1)
          (finSeq (inferInstance : FinStates Bool) (dtmTupleInc nT iterT).2.1))
        (finSaveOut (inferInstance : FinStates Unit)
          (finSeq (inferInstance : FinStates Unit) (dtmTupleErase iterT).2.1))))

/-- Bounded-step correctness of `fpLookupM`: returns `R args` and restores `s` identically. -/
theorem fpLookupM_runs {t k : Nat} (nT relT : Fin t) (argsT iterT : Fin k → Fin t)
    (w : List Bool) (Sp W n : Nat) (hn : 0 < n) (hW : n < 2 ^ W)
    (s : TMState t) (R : Rel n k) (args : Tuple n k)
    (hneNR : nT ≠ relT) (hneNI : ∀ i, nT ≠ iterT i) (hneRI : ∀ i, relT ≠ iterT i)
    (hneRA : ∀ i, relT ≠ argsT i) (hneAI : ∀ i j, argsT i ≠ iterT j)
    (hiterI : ∀ i j, iterT i = iterT j → i = j)
    (hHead : ∀ r, s.workHead r = 0) (hSpW : W + 1 ≤ Sp) (hSpR : n ^ k + 1 ≤ Sp)
    (htN : s.workTape nT = valTape W n) (htR : s.workTape relT = relTape hn R)
    (htA : ∀ i, s.workTape (argsT i) = valTape W (args i).val)
    (htI : ∀ i, s.workTape (iterT i) = blankTape) :
    ∃ steps ≤ (n ^ k + 2) * (k * (8 * W + 16) + 12) + n ^ k + 12,
      dtmRuns (fpLookupM nT relT argsT iterT) w Sp steps s s (R args) := by
  have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hHead r]; exact Nat.zero_le Sp
  have hr1 := dtmWorkRight_lift relT w Sp s hS (by rw [hHead relT]; have := Nat.pow_pos (a := n) (n := k) hn; omega)
  rw [hHead relT] at hr1
  let s1 := s.setHead relT 1
  have hS1 : ∀ r, s1.workHead r ≤ Sp := fun r => by
    simp only [s1, TMState.setHead]; split
    · have := Nat.pow_pos (a := n) (n := k) hn; omega
    · exact hS r
  have hHead1 : ∀ r, r ≠ relT → s1.workHead r = 0 := fun r hr => by simp [s1, TMState.setHead, hr, hHead]
  obtain ⟨stZ, hstZ, hZ⟩ := dtmTupleZero_runs nT iterT w Sp W n s1 hn hneNI hiterI hS1 hSpW
    (hHead1 nT hneNR) (by simp [s1, TMState.setHead, htN]; exact valTape_spec hW)
    (fun i => ⟨hHead1 (iterT i) (hneRI i).symm, by
      simp [s1, TMState.setHead, htI i]; exact tapeBlank_ready blankTape_spec W⟩)
  let target := lexIdx args
  have htarget_lt : target < n ^ k := lexIdx_lt args
  have hloop : ∀ (rem : Nat), rem ≤ target →
      ∃ stL ≤ rem * (k * (8 * W + 16) + 12) + k * (2 * W + 4) + 2,
        dtmRuns (dtmWhile (dtmNeg (dtmTupleEq iterT argsT).2.2)
            (dtmSeq (dtmLift1 relT dtmWorkRight) (dtmTupleInc nT iterT).2.2))
          w Sp stL
          (setTuple (s.setHead relT (target - rem + 1)) W iterT (ofLexIdx n hn k (target - rem)))
          (setTuple (s.setHead relT (target + 1)) W iterT args) false := by
    intro rem; induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      dsimp only [target]; rw [ofLexIdx_lexIdx hn args]
      let sc := setTuple (s.setHead relT (target + 1)) W iterT args
      have hSc : ∀ r, sc.workHead r ≤ Sp := fun r => by
        simp only [sc, setTuple, TMState.setHead]; split <;> first | omega | exact hS r
      obtain ⟨stEq, hstEq, hEq⟩ := dtmTupleEq_runs iterT argsT w Sp W n sc args args
        (fun i h => hneAI i i h.symm) hSc hSpW
        (fun i => ⟨by simp [sc, setTuple, TMState.setHead, (hneRI i).symm, hHead],
          by rw [setTuple_at hiterI]; exact valTape_spec (Nat.lt_trans (args i).isLt hW)⟩)
        (fun i => ⟨by simp [sc, setTuple, TMState.setHead, (hneRA i).symm, hHead],
          by rw [setTuple_other _ _ _ (fun j => hneAI i j)]; simp [TMState.setHead, htA i]
             exact valTape_spec (Nat.lt_trans (args i).isLt hW)⟩)
      rw [(tupleEq_eq_true args args).mpr rfl] at hEq
      have hneg := dtmRuns_neg hSc hEq
      exact ⟨stEq + 1, by simp; omega, dtmRuns_while_stop hneg⟩
    | succ r ihr =>
      intro hr
      let idx := target - (r + 1)
      let uCur := ofLexIdx n hn k idx
      let sc := setTuple (s.setHead relT (idx + 1)) W iterT uCur
      have hSc : ∀ r, sc.workHead r ≤ Sp := fun r => by
        simp only [sc, setTuple, TMState.setHead]; split <;> first | omega | exact hS r
      obtain ⟨stEq, hstEq, hEq⟩ := dtmTupleEq_runs iterT argsT w Sp W n sc uCur args
        (fun i h => hneAI i i h.symm) hSc hSpW
        (fun i => ⟨by simp [sc, setTuple, TMState.setHead, (hneRI i).symm, hHead],
          by rw [setTuple_at hiterI]; exact valTape_spec (Nat.lt_trans (uCur i).isLt hW)⟩)
        (fun i => ⟨by simp [sc, setTuple, TMState.setHead, (hneRA i).symm, hHead],
          by rw [setTuple_other _ _ _ (fun j => hneAI i j)]; simp [TMState.setHead, htA i]
             exact valTape_spec (Nat.lt_trans (args i).isLt hW)⟩)
      have hneq : tupleEq uCur args = false := by
        cases h : tupleEq uCur args with
        | false => rfl
        | true =>
          have h1 := congrArg lexIdx ((tupleEq_eq_true uCur args).mp h)
          rw [lexIdx_ofLexIdx hn (by omega)] at h1; omega
      rw [hneq] at hEq
      have hneg := dtmRuns_neg hSc hEq
      have hwr := dtmWorkRight_lift relT w Sp sc hSc
        (by simp only [sc, setTuple, TMState.setHead, ↓reduceIte]; omega)
      have hwr_eq : sc.setHead relT (sc.workHead relT + 1) =
          setTuple (s.setHead relT (idx + 2)) W iterT uCur := by
        ext
        · rfl
        · next q => simp only [sc, setTuple, TMState.setHead]; split <;> simp
        · next q p => rfl
      rw [hwr_eq] at hwr
      let sc1 := setTuple (s.setHead relT (idx + 2)) W iterT uCur
      have hSc1 : ∀ q, sc1.workHead q ≤ Sp := fun q => by
        simp only [sc1, setTuple, TMState.setHead]; split <;> first | omega | exact hS q
      obtain ⟨stI, hstI, hInc⟩ := dtmTupleInc_runs nT iterT w Sp W n sc1 hn uCur hneNI hiterI hSc1 hSpW
        (by simp [sc1, setTuple, TMState.setHead, hneNR, hHead])
        (by rw [setTuple_other _ _ _ hneNI]; simp [TMState.setHead, htN]; exact valTape_spec hW)
        (fun i => ⟨by simp [sc1, setTuple, TMState.setHead, (hneRI i).symm, hHead],
          by rw [setTuple_at hiterI]; exact valTape_spec (Nat.lt_trans (uCur i).isLt hW)⟩)
      rw [setTuple_setTuple, lexIdx_ofLexIdx hn (by omega),
        Nat.mod_eq_of_lt (show idx + 1 < n ^ k by omega)] at hInc
      have hsub : idx + 1 = target - r := by omega
      have hsub2 : idx + 2 = target - r + 1 := by omega
      rw [hsub, hsub2] at hInc
      obtain ⟨stR, hstR, hRest⟩ := ihr (by omega)
      refine ⟨(stEq + 1) + 1 + (1 + 1 + stI) + 1 + stR, ?_,
        dtmRuns_while_step hneg (dtmRuns_seq hwr hInc) hRest⟩
      have hmul : (r + 1) * (k * (8 * W + 16) + 12) =
          r * (k * (8 * W + 16) + 12) + (k * (8 * W + 16) + 12) := by rw [Nat.add_mul, Nat.one_mul]
      have hk : k * (2 * W + 4) + k * (6 * W + 12) = k * (8 * W + 16) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
  obtain ⟨stL, hstL, hL⟩ := hloop target (Nat.le_refl target)
  rw [Nat.sub_self] at hL
  let sEnd := setTuple (s.setHead relT (target + 1)) W iterT args
  have hSEnd : ∀ r, sEnd.workHead r ≤ Sp := fun r => by
    simp only [sEnd, setTuple, TMState.setHead]; split <;> first | omega | exact hS r
  have hRead := dtmReadCurWork_lift relT w Sp sEnd hSEnd
  have hBit : symToBool (sEnd.workTape relT (sEnd.workHead relT)) = R args := by
    have hhead_r : sEnd.workHead relT = target + 1 := by simp [sEnd, setTuple, TMState.setHead]
    have htape_r : sEnd.workTape relT = relTape hn R := by
      rw [setTuple_other _ _ _ hneRI]; exact htR
    rw [hhead_r, htape_r]
    have htb := (relTape_spec hn R).2.1 ⟨target, htarget_lt⟩
    dsimp only at htb; rw [htb, symToBool_boolToSym, ofLexIdx_lexIdx hn args]
  rw [hBit] at hRead
  have hRew := dtmRewindWork_lift relT w Sp sEnd hSEnd
    (by rw [setTuple_other _ _ _ hneRI]; dsimp only [TMState.setHead]; rw [htR]; exact (relTape_spec hn R).1)
    (fun p hp1 hp2 => by
      have hhead_r : sEnd.workHead relT = target + 1 := by simp [sEnd, setTuple, TMState.setHead]
      rw [hhead_r] at hp2
      rw [setTuple_other _ _ _ hneRI]; dsimp only [TMState.setHead]; rw [htR]
      have htb := (relTape_spec hn R).2.1 ⟨p - 1, by omega⟩
      simp only [Nat.sub_add_cancel hp1] at htb; rw [htb]; exact (boolToSym_ne _).1)
  have hRewHead : sEnd.workHead relT = target + 1 := by simp [sEnd, setTuple, TMState.setHead]
  have hRewSt : sEnd.setHead relT 0 = setTuple s W iterT args := by
    ext
    · rfl
    · next r => simp only [sEnd, setTuple, TMState.setHead]; by_cases hr : r = relT <;> simp [hr, hHead]
    · next r p => rfl
  rw [hRewHead, hRewSt] at hRew
  obtain ⟨stE, hstE, hE⟩ := dtmTupleErase_runs iterT w Sp W (setTuple s W iterT args)
    (fun i j => decide ((args i).val / 2 ^ j.val % 2 = 1)) hiterI hS hSpW
    (fun i => ⟨hHead (iterT i), by rw [setTuple_at hiterI]; exact (valTape_spec (Nat.lt_trans (args i).isLt hW)).2⟩)
  rw [eraseTuple_setTuple s W args htI] at hE
  refine ⟨1 + 1 + (stZ + 1 + (stL + 1 + (0 + 1 + ((target + 1 + 1 + stE) + 1 + 0)))), ?_,
    dtmRuns_seq hr1 (dtmRuns_seq hZ (dtmRuns_seq hL (dtmRuns_saveOut hS hRead (dtmRuns_seq hRew hE))))⟩
  have h1 : target * (k * (8 * W + 16) + 12) ≤ n ^ k * (k * (8 * W + 16) + 12) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt htarget_lt)
  have h2 : (n ^ k + 2) * (k * (8 * W + 16) + 12) =
      n ^ k * (k * (8 * W + 16) + 12) + 2 * (k * (8 * W + 16) + 12) := by rw [Nat.add_mul]
  have h3 : 3 * (k * (2 * W + 4)) ≤ 2 * (k * (8 * W + 16) + 12) := by
    have ha : 3 * (k * (2 * W + 4)) = k * (6 * W + 12) := by
      rw [Nat.mul_left_comm]; congr 1; omega
    have hb : k * (6 * W + 12) ≤ k * (8 * W + 16) := Nat.mul_le_mul_left k (by omega)
    omega
  omega

/-- Initializes a blank tape `relT` to `relTape hn (fun _ => false)` (`n ^ k` `false` bits) using
iterator `uT : Fin k → Fin t` and erasing `uT` back to blank. -/
def fpInitEmptyM {t k : Nat} (nT relT : Fin t) (uT : Fin k → Fin t) :=
  dtmSeq (dtmForAllTuples nT uT (dtmLift1 relT (dtmAppendBit false))) (dtmTupleErase uT).2.2

/-- Explicit `FinStates` witness for `fpInitEmptyM`. -/
@[instance_reducible] def finFpInitEmpty {t k : Nat} (nT _relT : Fin t) (uT : Fin k → Fin t) :=
  finSeq (finForAllTuples nT uT (inferInstance : FinStates (Option (Bool × Unit))))
    (dtmTupleErase uT).2.1

/-- Bounded-step correctness of `fpInitEmptyM`. -/
theorem fpInitEmptyM_runs {t k : Nat} (nT relT : Fin t) (uT : Fin k → Fin t)
    (w : List Bool) (Sp W n : Nat) (hn : 0 < n) (hW : n < 2 ^ W) (s : TMState t)
    (hneNR : nT ≠ relT) (hneNU : ∀ i, nT ≠ uT i) (hneRU : ∀ i, relT ≠ uT i)
    (huI : ∀ i j, uT i = uT j → i = j)
    (hHead : ∀ r, s.workHead r = 0) (hSpW : W + 1 ≤ Sp) (hSpR : n ^ k + 1 ≤ Sp)
    (htN : s.workTape nT = valTape W n) (htR : s.workTape relT = blankTape)
    (htU : ∀ i, s.workTape (uT i) = blankTape) :
    ∃ steps ≤ k * (4 * W + 8) + n ^ k * (2 * n ^ k + k * (6 * W + 12) + 10) + 6,
      dtmRuns (fpInitEmptyM nT relT uT) w Sp steps s
        (s.setTape relT (relTape (k := k) hn (fun _ => false))) true := by
  have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hHead r]; exact Nat.zero_le Sp
  let f : Nat → TMState t := fun idx => s.setTape relT (bitsTape idx (fun _ => false))
  have hf0 : f 0 = s := by
    ext
    · rfl
    · next r => rfl
    · next r p =>
      simp only [f, TMState.setTape]; by_cases hr : r = relT
      · subst hr; rw [htR]
        exact congrFun (tapeBlank_eq ⟨by simp [bitsTape], fun q hq => by simp [bitsTape, Nat.ne_of_gt hq]⟩) p
      · simp [hr]
  have hfEnd : f (n ^ k) = s.setTape relT (relTape (k := k) hn (fun _ => false)) := rfl
  obtain ⟨stL, hstL, hL⟩ := dtmForAllTuples_runs_bounded nT uT (dtmLift1 relT (dtmAppendBit false))
    w Sp W n (2 * n ^ k + 2) hn hW hneNU huI hSpW f
    (fun _ _ => hS)
    (fun _ _ => ⟨hHead nT, by simp [f, TMState.setTape, hneNR, htN]; exact valTape_spec hW⟩)
    (fun _ _ i => hHead (uT i))
    (fun i => by rw [hf0, htU i]; exact tapeBlank_ready blankTape_spec W)
    (fun idx hlt => by
      obtain ⟨t', ht', hApp⟩ := dtmAppendBit_lift relT false w Sp idx
        (setTuple (f idx) W uT (ofLexIdx n hn k idx)) (fun _ => false) hS (by omega) (hHead relT)
        (by rw [setTuple_other _ _ _ hneRU]; simp [f, TMState.setTape]; exact bitsTape_spec idx _)
      have htEq : t' = bitsTape (idx + 1) (fun _ => false) := by
        have hfun : (fun i : Fin (idx + 1) => if _ : i.val < idx then false else false) = fun _ => false := by
          funext i; split <;> rfl
        rw [hfun] at ht'; exact tapeBits_eq ht'
      have hstEq : (setTuple (f idx) W uT (ofLexIdx n hn k idx)).setTape relT t' =
          setTuple (f (idx + 1)) W uT (ofLexIdx n hn k idx) := by
        ext
        · rfl
        · next r => rfl
        · next r p =>
          by_cases hr : r = relT
          · subst hr; rw [setTuple_other _ _ _ hneRU]; simp [f, TMState.setTape, htEq]
          · simp only [TMState.setTape, hr, ↓reduceIte]
            by_cases hu : ∃ i, r = uT i
            · obtain ⟨i, rfl⟩ := hu; rw [setTuple_at huI, setTuple_at huI]
            · rw [setTuple_other _ _ _ (fun i h => hu ⟨i, h⟩), setTuple_other _ _ _ (fun i h => hu ⟨i, h⟩)]
              simp [f, TMState.setTape, hr]
      rw [hstEq] at hApp; exact ⟨2 * idx + 2, by omega, true, hApp⟩)
  rw [hf0, hfEnd] at hL
  obtain ⟨stE, hstE, hE⟩ := dtmTupleErase_runs uT w Sp W
    (setTuple (s.setTape relT (relTape hn (fun _ => false))) W uT (ofLexIdx n hn k 0))
    (fun i j => decide ((ofLexIdx n hn k 0 i).val / 2 ^ j.val % 2 = 1)) huI hS hSpW
    (fun i => ⟨hHead (uT i), by rw [setTuple_at huI]; exact (valTape_spec (Nat.lt_trans (Fin.isLt _) hW)).2⟩)
  rw [eraseTuple_setTuple _ W _ (fun i => by simp [TMState.setTape, (hneRU i).symm, htU i])] at hE
  refine ⟨stL + 1 + stE, ?_, dtmRuns_seq hL hE⟩
  have h1 : k * (4 * W + 8) = k * (2 * W + 4) + k * (2 * W + 4) := by rw [← Nat.mul_add]; congr 1; omega
  have h2 : 2 * n ^ k + 2 + k * (6 * W + 12) + 8 = 2 * n ^ k + k * (6 * W + 12) + 10 := by omega
  rw [h2] at hstL; omega

/-- Evaluates a body machine `bodyM` across all `u ∈ (Fin n)^k`, appending each output bit onto
initially blank `nextRelT` so `nextRelT` becomes `relTape hn nextR`, and erases `uT`. -/
def fpBuildNextM {Q : Type} {t k : Nat} (nT nextRelT : Fin t) (uT : Fin k → Fin t)
    (bodyM : DTM Q t) :=
  dtmSeq
    (dtmForAllTuples nT uT
      (dtmIte bodyM (dtmLift1 nextRelT (dtmAppendBit true)) (dtmLift1 nextRelT (dtmAppendBit false))))
    (dtmTupleErase uT).2.2

/-- Explicit `FinStates` witness for `fpBuildNextM`. -/
@[instance_reducible] def finFpBuildNext {Q : Type} {t k : Nat} (nT _nextRelT : Fin t)
    (uT : Fin k → Fin t) (hB : FinStates Q) :=
  finSeq
    (finForAllTuples nT uT
      (finIte hB (inferInstance : FinStates (Option (Bool × Unit)))
        (inferInstance : FinStates (Option (Bool × Unit)))))
    (dtmTupleErase uT).2.1

/-- Bounded-step correctness of `fpBuildNextM` parameterized over opaque `Q`. -/
theorem fpBuildNextM_runs {Q : Type} {t k : Nat} (nT nextRelT : Fin t) (uT : Fin k → Fin t)
    (bodyM : DTM Q t) (w : List Bool) (Sp W n T_B : Nat) (hn : 0 < n) (hW : n < 2 ^ W)
    (s : TMState t) (nextR : Rel n k)
    (hneNR : nT ≠ nextRelT) (hneNU : ∀ i, nT ≠ uT i) (hneRU : ∀ i, nextRelT ≠ uT i)
    (huI : ∀ i j, uT i = uT j → i = j)
    (hHead : ∀ r, s.workHead r = 0) (hSpW : W + 1 ≤ Sp) (hSpR : n ^ k + 1 ≤ Sp)
    (htN : s.workTape nT = valTape W n) (htR : s.workTape nextRelT = blankTape)
    (htU : ∀ i, s.workTape (uT i) = blankTape)
    (hBody : ∀ (idx : Nat) (_hlt : idx < n ^ k),
      let st := setTuple (s.setTape nextRelT
        (bitsTape idx (fun j => nextR (ofLexIdx n hn k j.val)))) W uT (ofLexIdx n hn k idx)
      ∃ stB ≤ T_B, dtmRuns bodyM w Sp stB st st (nextR (ofLexIdx n hn k idx))) :
    ∃ steps ≤ k * (4 * W + 8) + n ^ k * (T_B + 2 * n ^ k + k * (6 * W + 12) + 12) + 6,
      dtmRuns (fpBuildNextM nT nextRelT uT bodyM) w Sp steps s
        (s.setTape nextRelT (relTape hn nextR)) true := by
  have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hHead r]; exact Nat.zero_le Sp
  let f : Nat → TMState t := fun idx =>
    s.setTape nextRelT (bitsTape idx (fun j => nextR (ofLexIdx n hn k j.val)))
  have hf0 : f 0 = s := by
    ext
    · rfl
    · next r => rfl
    · next r p =>
      simp only [f, TMState.setTape]; by_cases hr : r = nextRelT
      · subst hr; rw [htR]
        exact congrFun (tapeBlank_eq ⟨by simp [bitsTape], fun q hq => by simp [bitsTape, Nat.ne_of_gt hq]⟩) p
      · simp [hr]
  have hfEnd : f (n ^ k) = s.setTape nextRelT (relTape hn nextR) := rfl
  obtain ⟨stL, hstL, hL⟩ := dtmForAllTuples_runs_bounded nT uT
    (dtmIte bodyM (dtmLift1 nextRelT (dtmAppendBit true)) (dtmLift1 nextRelT (dtmAppendBit false)))
    w Sp W n (T_B + 2 * n ^ k + 4) hn hW hneNU huI hSpW f
    (fun _ _ => hS)
    (fun _ _ => ⟨hHead nT, by simp [f, TMState.setTape, hneNR, htN]; exact valTape_spec hW⟩)
    (fun _ _ i => hHead (uT i))
    (fun i => by rw [hf0, htU i]; exact tapeBlank_ready blankTape_spec W)
    (fun idx hlt => by
      obtain ⟨stB, hstB, hB⟩ := hBody idx hlt
      cases hb : nextR (ofLexIdx n hn k idx) with
      | true =>
        rw [hb] at hB
        obtain ⟨t', ht', hApp⟩ := dtmAppendBit_lift nextRelT true w Sp idx
          (setTuple (f idx) W uT (ofLexIdx n hn k idx)) (fun j => nextR (ofLexIdx n hn k j.val))
          hS (by omega) (hHead nextRelT)
          (by rw [setTuple_other _ _ _ hneRU]; simp [f, TMState.setTape]; exact bitsTape_spec idx _)
        have htEq : t' = bitsTape (idx + 1) (fun j => nextR (ofLexIdx n hn k j.val)) := by
          have hfun : (fun i : Fin (idx + 1) =>
              if hi : i.val < idx then nextR (ofLexIdx n hn k i.val) else true) =
              (fun j : Fin (idx + 1) => nextR (ofLexIdx n hn k j.val)) := by
            funext i; by_cases hi : i.val < idx
            · simp [hi]
            · have : i.val = idx := by have := i.isLt; omega
              simp [this, hb]
          rw [hfun] at ht'; exact tapeBits_eq ht'
        have hstEq : (setTuple (f idx) W uT (ofLexIdx n hn k idx)).setTape nextRelT t' =
            setTuple (f (idx + 1)) W uT (ofLexIdx n hn k idx) := by
          ext
          · rfl
          · next r => rfl
          · next r p =>
            by_cases hr : r = nextRelT
            · subst hr; rw [setTuple_other _ _ _ hneRU]; simp [f, TMState.setTape, htEq]
            · simp only [TMState.setTape, hr, ↓reduceIte]
              by_cases hu : ∃ i, r = uT i
              · obtain ⟨i, rfl⟩ := hu; rw [setTuple_at huI, setTuple_at huI]
              · rw [setTuple_other _ _ _ (fun i h => hu ⟨i, h⟩), setTuple_other _ _ _ (fun i h => hu ⟨i, h⟩)]
                simp [f, TMState.setTape, hr]
        rw [hstEq] at hApp
        exact ⟨stB + 1 + (2 * idx + 2), by omega, true, dtmRuns_ite hB hApp⟩
      | false =>
        rw [hb] at hB
        obtain ⟨t', ht', hApp⟩ := dtmAppendBit_lift nextRelT false w Sp idx
          (setTuple (f idx) W uT (ofLexIdx n hn k idx)) (fun j => nextR (ofLexIdx n hn k j.val))
          hS (by omega) (hHead nextRelT)
          (by rw [setTuple_other _ _ _ hneRU]; simp [f, TMState.setTape]; exact bitsTape_spec idx _)
        have htEq : t' = bitsTape (idx + 1) (fun j => nextR (ofLexIdx n hn k j.val)) := by
          have hfun : (fun i : Fin (idx + 1) =>
              if hi : i.val < idx then nextR (ofLexIdx n hn k i.val) else false) =
              (fun j : Fin (idx + 1) => nextR (ofLexIdx n hn k j.val)) := by
            funext i; by_cases hi : i.val < idx
            · simp [hi]
            · have : i.val = idx := by have := i.isLt; omega
              simp [this, hb]
          rw [hfun] at ht'; exact tapeBits_eq ht'
        have hstEq : (setTuple (f idx) W uT (ofLexIdx n hn k idx)).setTape nextRelT t' =
            setTuple (f (idx + 1)) W uT (ofLexIdx n hn k idx) := by
          ext
          · rfl
          · next r => rfl
          · next r p =>
            by_cases hr : r = nextRelT
            · subst hr; rw [setTuple_other _ _ _ hneRU]; simp [f, TMState.setTape, htEq]
            · simp only [TMState.setTape, hr, ↓reduceIte]
              by_cases hu : ∃ i, r = uT i
              · obtain ⟨i, rfl⟩ := hu; rw [setTuple_at huI, setTuple_at huI]
              · rw [setTuple_other _ _ _ (fun i h => hu ⟨i, h⟩), setTuple_other _ _ _ (fun i h => hu ⟨i, h⟩)]
                simp [f, TMState.setTape, hr]
        rw [hstEq] at hApp
        exact ⟨stB + 1 + (2 * idx + 2), by omega, true, dtmRuns_ite hB hApp⟩)
  rw [hf0, hfEnd] at hL
  obtain ⟨stE, hstE, hE⟩ := dtmTupleErase_runs uT w Sp W
    (setTuple (s.setTape nextRelT (relTape hn nextR)) W uT (ofLexIdx n hn k 0))
    (fun i j => decide ((ofLexIdx n hn k 0 i).val / 2 ^ j.val % 2 = 1)) huI hS hSpW
    (fun i => ⟨hHead (uT i), by rw [setTuple_at huI]; exact (valTape_spec (Nat.lt_trans (Fin.isLt _) hW)).2⟩)
  rw [eraseTuple_setTuple _ W _ (fun i => by simp [TMState.setTape, (hneRU i).symm, htU i])] at hE
  refine ⟨stL + 1 + stE, ?_, dtmRuns_seq hL hE⟩
  have h1 : k * (4 * W + 8) = k * (2 * W + 4) + k * (2 * W + 4) := by rw [← Nat.mul_add]; congr 1; omega
  have h2 : T_B + 2 * n ^ k + 4 + k * (6 * W + 12) + 8 = T_B + 2 * n ^ k + k * (6 * W + 12) + 12 := by omega
  rw [h2] at hstL; omega

/-- Bottom-up deterministic `LFP` evaluator iterating `n ^ k` stages on `curRelT`, looking up
`argsT`, and erasing all scratch tapes back to `blankTape`. -/
def fpLfpM {Q : Type} {t k : Nat} (nT curRelT nextRelT : Fin t)
    (argsT uT stageT : Fin k → Fin t) (bodyM : DTM Q t) :=
  dtmSeq (fpInitEmptyM nT curRelT uT)
    (dtmSeq
      (dtmForAllTuples nT stageT
        (dtmSeq (fpBuildNextM nT nextRelT uT bodyM)
          (dtmSeq (dtmLift2 nextRelT curRelT dtmCopy) (dtmLift1 nextRelT dtmErase))))
      (dtmSeq (dtmTupleErase stageT).2.2
        (dtmSaveOut (fpLookupM nT curRelT argsT uT) (dtmLift1 curRelT dtmErase))))

/-- Explicit `FinStates` witness for `fpLfpM`. -/
@[instance_reducible] def finFpLfp {Q : Type} {t k : Nat} (nT curRelT nextRelT : Fin t)
    (argsT uT stageT : Fin k → Fin t) (hB : FinStates Q) :=
  finSeq (finFpInitEmpty nT curRelT uT)
    (finSeq
      (finForAllTuples nT stageT
        (finSeq (finFpBuildNext nT nextRelT uT hB)
          (finSeq (inferInstance : FinStates (Option (Bool × Unit)))
            (inferInstance : FinStates (Option Bool)))))
      (finSeq (dtmTupleErase stageT).2.1
        (finSaveOut (finFpLookup nT curRelT argsT uT) (inferInstance : FinStates (Option Bool)))))

/-- Bounded-step correctness of `fpLfpM`: computes `lfpFixpoint F args` in polynomial time. -/
theorem fpLfpM_runs {Q : Type} {t k : Nat} (nT curRelT nextRelT : Fin t)
    (argsT uT stageT : Fin k → Fin t) (bodyM : DTM Q t)
    (w : List Bool) (Sp W n T_B : Nat) (hn : 0 < n) (hW : n < 2 ^ W)
    (s : TMState t) (F : Rel n k → Rel n k) (args : Tuple n k)
    (hneNC : nT ≠ curRelT) (hneNN : nT ≠ nextRelT) (hneCN : curRelT ≠ nextRelT)
    (hneNU : ∀ i, nT ≠ uT i) (hneNS : ∀ i, nT ≠ stageT i)
    (hneCU : ∀ i, curRelT ≠ uT i) (hneCS : ∀ i, curRelT ≠ stageT i) (hneCA : ∀ i, curRelT ≠ argsT i)
    (hneNU' : ∀ i, nextRelT ≠ uT i) (hneNS' : ∀ i, nextRelT ≠ stageT i)
    (hneUS : ∀ i j, uT i ≠ stageT j) (hneAU : ∀ i j, argsT i ≠ uT j)
    (huI : ∀ i j, uT i = uT j → i = j) (hsI : ∀ i j, stageT i = stageT j → i = j)
    (hHead : ∀ r, s.workHead r = 0) (hSpW : W + 1 ≤ Sp) (hSpR : n ^ k + 1 ≤ Sp)
    (htN : s.workTape nT = valTape W n)
    (htC : s.workTape curRelT = blankTape) (htNx : s.workTape nextRelT = blankTape)
    (htA : ∀ i, s.workTape (argsT i) = valTape W (args i).val)
    (htU : ∀ i, s.workTape (uT i) = blankTape) (htSt : ∀ i, s.workTape (stageT i) = blankTape)
    (hBody : ∀ (R : Rel n k) (st : TMState t) (u : Tuple n k),
      (∀ r, st.workHead r = 0) → st.inHead = s.inHead →
      st.workTape curRelT = relTape hn R →
      (∀ i, st.workTape (uT i) = valTape W (u i).val) →
      (∀ r, r ≠ curRelT → r ≠ nextRelT → (∀ i, r ≠ uT i) → (∀ i, r ≠ stageT i) →
        st.workTape r = s.workTape r) →
      ∃ stB ≤ T_B, dtmRuns bodyM w Sp stB st st (F R u)) :
    ∃ steps ≤
        (k * (4 * W + 8) + n ^ k * (2 * n ^ k + k * (6 * W + 12) + 10) + 6) +
        (k * (4 * W + 8) + n ^ k *
          ((k * (4 * W + 8) + n ^ k * (T_B + 2 * n ^ k + k * (6 * W + 12) + 12) + 6) +
            4 * n ^ k + k * (6 * W + 12) + 16) + 6) +
        ((n ^ k + 2) * (k * (8 * W + 16) + 12) + 3 * n ^ k + 20),
      dtmRuns (fpLfpM nT curRelT nextRelT argsT uT stageT bodyM) w Sp steps s s
        (lfpFixpoint F args) := by
  have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hHead r]; exact Nat.zero_le Sp
  obtain ⟨stI, hstI, hInit⟩ := fpInitEmptyM_runs nT curRelT uT w Sp W n hn hW s
    hneNC hneNU hneCU huI hHead hSpW hSpR htN htC htU
  let stageSt : Nat → TMState t := fun d => s.setTape curRelT (relTape hn (iterOp F d))
  have hInitEq : s.setTape curRelT (relTape hn (fun _ => false)) = stageSt 0 := rfl
  rw [hInitEq] at hInit
  let T_stage := (k * (4 * W + 8) + n ^ k * (T_B + 2 * n ^ k + k * (6 * W + 12) + 12) + 6) +
    4 * n ^ k + 8
  obtain ⟨stL, hstL, hLoop⟩ := dtmForAllTuples_runs_bounded nT stageT
    (dtmSeq (fpBuildNextM nT nextRelT uT bodyM)
      (dtmSeq (dtmLift2 nextRelT curRelT dtmCopy) (dtmLift1 nextRelT dtmErase)))
    w Sp W n T_stage hn hW hneNS hsI hSpW stageSt
    (fun _ _ => hS)
    (fun _ _ => ⟨hHead nT, by simp [stageSt, TMState.setTape, hneNC, htN]; exact valTape_spec hW⟩)
    (fun _ _ i => hHead (stageT i))
    (fun i => by simp [stageSt, TMState.setTape, (hneCS i).symm, htSt i]; exact tapeBlank_ready blankTape_spec W)
    (fun d _ => by
      let st0 := setTuple (stageSt d) W stageT (ofLexIdx n hn k d)
      obtain ⟨stN, hstN, hBuild⟩ := fpBuildNextM_runs nT nextRelT uT bodyM w Sp W n T_B hn hW st0
        (F (iterOp F d)) hneNN hneNU hneNU' huI hHead hSpW hSpR
        (by rw [setTuple_other _ _ _ hneNS]; simp [stageSt, TMState.setTape, hneNC, htN])
        (by rw [setTuple_other _ _ _ hneNS']; simp [stageSt, TMState.setTape, hneCN.symm, htNx])
        (fun i => by rw [setTuple_other _ _ _ (fun j => hneUS i j)]
                     simp [stageSt, TMState.setTape, (hneCU i).symm, htU i])
        (fun idx _ => hBody (iterOp F d) _ (ofLexIdx n hn k idx) hHead rfl
          (by rw [setTuple_other _ _ _ hneCU]; simp [TMState.setTape, hneCN]
              rw [setTuple_other _ _ _ hneCS]; simp [stageSt, TMState.setTape])
          (fun i => setTuple_at huI _ _ _ _)
          (fun r hrC hrN hrU hrS => by
            rw [setTuple_other _ _ _ hrU]; simp only [TMState.setTape, hrN, ↓reduceIte]
            rw [setTuple_other _ _ _ hrS]; simp [stageSt, TMState.setTape, hrC]))
      let st1 := st0.setTape nextRelT (relTape hn (F (iterOp F d)))
      obtain ⟨tCp, htCp, hCopy⟩ := dtmCopy_lift hneCN.symm w Sp (n ^ k) st1
        (fun idx => F (iterOp F d) (ofLexIdx n hn k idx.val)) hS hSpR (hHead nextRelT) (hHead curRelT)
        (by simp [st1, TMState.setTape]; exact relTape_spec hn _)
        (by simp only [st1, TMState.setTape, hneCN, ↓reduceIte]
            rw [setTuple_other _ _ _ hneCS]; simp [stageSt, TMState.setTape]
            exact tapeBits_ready (relTape_spec hn _))
      have hCpEq : st1.setTape curRelT tCp =
          (setTuple (stageSt (d + 1)) W stageT (ofLexIdx n hn k d)).setTape nextRelT
            (relTape hn (F (iterOp F d))) := by
        have htCpEq : tCp = relTape hn (iterOp F (d + 1)) := tapeBits_eq htCp
        ext
        · rfl
        · next r => rfl
        · next r p =>
          by_cases hrc : r = curRelT
          · subst hrc; simp only [TMState.setTape, ↓reduceIte, hneCN]
            rw [setTuple_other _ _ _ hneCS]; simp [stageSt, TMState.setTape, htCpEq]
          · by_cases hrn : r = nextRelT
            · subst hrn; simp [st1, TMState.setTape, hneCN.symm]
            · simp only [st1, TMState.setTape, hrc, hrn, ↓reduceIte]
              by_cases hs : ∃ i, r = stageT i
              · obtain ⟨i, rfl⟩ := hs; rw [setTuple_at hsI, setTuple_at hsI]
              · rw [setTuple_other _ _ _ (fun i h => hs ⟨i, h⟩), setTuple_other _ _ _ (fun i h => hs ⟨i, h⟩)]
                simp [stageSt, TMState.setTape, hrc]
      rw [hCpEq] at hCopy
      obtain ⟨tBlk, htBlk, hErN⟩ := dtmErase_lift nextRelT w Sp (n ^ k)
        ((setTuple (stageSt (d + 1)) W stageT (ofLexIdx n hn k d)).setTape nextRelT
          (relTape hn (F (iterOp F d))))
        (fun idx => F (iterOp F d) (ofLexIdx n hn k idx.val)) hS hSpR (hHead nextRelT)
        (by simp [TMState.setTape]; exact relTape_spec hn _)
      have hErNEq : ((setTuple (stageSt (d + 1)) W stageT (ofLexIdx n hn k d)).setTape nextRelT
          (relTape hn (F (iterOp F d)))).setTape nextRelT tBlk =
          setTuple (stageSt (d + 1)) W stageT (ofLexIdx n hn k d) := by
        have htBlkEq : tBlk = blankTape := tapeBlank_eq htBlk
        ext
        · rfl
        · next r => rfl
        · next r p =>
          by_cases hrn : r = nextRelT
          · subst hrn; rw [setTuple_other _ _ _ hneNS']; simp [stageSt, TMState.setTape, hneCN.symm, htNx, htBlkEq]
          · simp [TMState.setTape, hrn]
      rw [hErNEq] at hErN
      exact ⟨stN + 1 + ((2 * n ^ k + 2) + 1 + (2 * n ^ k + 2)), by omega, true,
        dtmRuns_seq hBuild (dtmRuns_seq hCopy hErN)⟩)
  obtain ⟨stES, hstES, hErS⟩ := dtmTupleErase_runs stageT w Sp W
    (setTuple (stageSt (n ^ k)) W stageT (ofLexIdx n hn k 0))
    (fun i j => decide ((ofLexIdx n hn k 0 i).val / 2 ^ j.val % 2 = 1)) hsI hS hSpW
    (fun i => ⟨hHead (stageT i), by rw [setTuple_at hsI]; exact (valTape_spec (Nat.lt_trans (Fin.isLt _) hW)).2⟩)
  rw [eraseTuple_setTuple _ W _ (fun i => by simp [stageSt, TMState.setTape, (hneCS i).symm, htSt i])] at hErS
  obtain ⟨stLk, hstLk, hLk⟩ := fpLookupM_runs nT curRelT argsT uT w Sp W n hn hW (stageSt (n ^ k))
    (lfpFixpoint F) args hneNC hneNU hneCU hneCA hneAU huI hHead hSpW hSpR
    (by simp [stageSt, TMState.setTape, hneNC, htN])
    (by simp [stageSt, TMState.setTape, lfpFixpoint])
    (fun i => by simp [stageSt, TMState.setTape, (hneCA i).symm, htA i])
    (fun i => by simp [stageSt, TMState.setTape, (hneCU i).symm, htU i])
  obtain ⟨tBlkC, htBlkC, hErC⟩ := dtmErase_lift curRelT w Sp (n ^ k) (stageSt (n ^ k))
    (fun idx => lfpFixpoint F (ofLexIdx n hn k idx.val)) hS hSpR (hHead curRelT)
    (by simp [stageSt, TMState.setTape, lfpFixpoint]; exact relTape_spec hn _)
  have hErCEq : (stageSt (n ^ k)).setTape curRelT tBlkC = s := by
    have htBlkEq : tBlkC = blankTape := tapeBlank_eq htBlkC
    ext
    · rfl
    · next r => rfl
    · next r p =>
      by_cases hrc : r = curRelT
      · subst hrc; simp [TMState.setTape, htC, htBlkEq]
      · simp [stageSt, TMState.setTape, hrc]
  rw [hErCEq] at hErC
  refine ⟨stI + 1 + (stL + 1 + (stES + 1 + (stLk + 1 + ((2 * n ^ k + 2) + 1 + 0)))), ?_,
    dtmRuns_seq hInit (dtmRuns_seq hLoop (dtmRuns_seq hErS (dtmRuns_saveOut hS hLk hErC)))⟩
  have h1 : k * (4 * W + 8) = k * (2 * W + 4) + k * (2 * W + 4) := by rw [← Nat.mul_add]; congr 1; omega
  have h2 : T_stage + k * (6 * W + 12) + 8 =
      (k * (4 * W + 8) + n ^ k * (T_B + 2 * n ^ k + k * (6 * W + 12) + 12) + 6) +
        4 * n ^ k + k * (6 * W + 12) + 16 := by dsimp only [T_stage]; omega
  rw [h2] at hstL; omega

/-- Deterministic `PFP` evaluator iterating `2 ^ (n ^ k)` stages using an `(n ^ k)`-bit counter
`cntT`, checking fixed-point stability `F R = R` via `dtmEq`, and cleaning all scratch tapes. -/
def fpPfpM {Q : Type} {t k : Nat} (nT curRelT nextRelT cntT : Fin t)
    (argsT uT : Fin k → Fin t) (bodyM : DTM Q t) :=
  dtmSeq (fpInitEmptyM nT curRelT uT)
    (dtmSeq (dtmLift2 curRelT cntT dtmZero)
      (dtmSeq
        (dtmWhile
          (dtmSeq (fpBuildNextM nT nextRelT uT bodyM)
            (dtmSeq (dtmLift2 nextRelT curRelT dtmCopy)
              (dtmSeq (dtmLift1 nextRelT dtmErase) (dtmNeg (dtmLift1 cntT dtmInc)))))
          (dtmConst t true))
        (dtmSeq (fpBuildNextM nT nextRelT uT bodyM)
          (dtmSaveOut
            (dtmIte (dtmLift2 curRelT nextRelT dtmEq) (fpLookupM nT curRelT argsT uT) (dtmConst t false))
            (dtmSeq (dtmLift1 nextRelT dtmErase)
              (dtmSeq (dtmLift1 cntT dtmErase) (dtmLift1 curRelT dtmErase)))))))

/-- Explicit `FinStates` witness for `fpPfpM`. -/
@[instance_reducible] def finFpPfp {Q : Type} {t k : Nat} (nT curRelT nextRelT _cntT : Fin t)
    (argsT uT : Fin k → Fin t) (hB : FinStates Q) :=
  finSeq (finFpInitEmpty nT curRelT uT)
    (finSeq (inferInstance : FinStates (Option (Bool × Unit)))
      (finSeq
        (finWhile
          (finSeq (finFpBuildNext nT nextRelT uT hB)
            (finSeq (inferInstance : FinStates (Option (Bool × Unit)))
              (finSeq (inferInstance : FinStates (Option Bool))
                (finNeg (inferInstance : FinStates (Option (Bool × Bool)))))))
          (inferInstance : FinStates Unit))
        (finSeq (finFpBuildNext nT nextRelT uT hB)
          (finSaveOut
            (finIte (inferInstance : FinStates (Option (Bool × Bool)))
              (finFpLookup nT curRelT argsT uT) (inferInstance : FinStates Unit))
            (finSeq (inferInstance : FinStates (Option Bool))
              (finSeq (inferInstance : FinStates (Option Bool))
                (inferInstance : FinStates (Option Bool))))))))

/-- Correctness of `fpPfpM` in polynomial space `Sp ≥ max (W + 1) (n ^ k + 1)`: computes
`pfpFixpoint F args` and restores `s` identically. -/
theorem fpPfpM_runs {Q : Type} {t k : Nat} (nT curRelT nextRelT cntT : Fin t)
    (argsT uT : Fin k → Fin t) (bodyM : DTM Q t)
    (w : List Bool) (Sp W n : Nat) (hn : 0 < n) (hW : n < 2 ^ W)
    (s : TMState t) (F : Rel n k → Rel n k) (args : Tuple n k)
    (hneNC : nT ≠ curRelT) (hneNN : nT ≠ nextRelT) (hneNK : nT ≠ cntT)
    (hneCN : curRelT ≠ nextRelT) (hneCK : curRelT ≠ cntT) (hneNK' : nextRelT ≠ cntT)
    (hneNU : ∀ i, nT ≠ uT i) (hneCU : ∀ i, curRelT ≠ uT i) (hneCA : ∀ i, curRelT ≠ argsT i)
    (hneNxU : ∀ i, nextRelT ≠ uT i) (hneNxA : ∀ i, nextRelT ≠ argsT i)
    (hneKU : ∀ i, cntT ≠ uT i) (hneKA : ∀ i, cntT ≠ argsT i)
    (hneAU : ∀ i j, argsT i ≠ uT j) (huI : ∀ i j, uT i = uT j → i = j)
    (hHead : ∀ r, s.workHead r = 0) (hSpW : W + 1 ≤ Sp) (hSpR : n ^ k + 1 ≤ Sp)
    (htN : s.workTape nT = valTape W n)
    (htC : s.workTape curRelT = blankTape) (htNx : s.workTape nextRelT = blankTape)
    (htK : s.workTape cntT = blankTape)
    (htA : ∀ i, s.workTape (argsT i) = valTape W (args i).val)
    (htU : ∀ i, s.workTape (uT i) = blankTape)
    (hBody : ∀ (R : Rel n k) (st : TMState t) (u : Tuple n k),
      (∀ r, st.workHead r = 0) → st.inHead = s.inHead →
      st.workTape curRelT = relTape hn R →
      (∀ i, st.workTape (uT i) = valTape W (u i).val) →
      (∀ r, r ≠ curRelT → r ≠ nextRelT → r ≠ cntT → (∀ i, r ≠ uT i) →
        st.workTape r = s.workTape r) →
      ∃ stB, dtmRuns bodyM w Sp stB st st (F R u)) :
    ∃ steps, dtmRuns (fpPfpM nT curRelT nextRelT cntT argsT uT bodyM) w Sp steps s s
      (pfpFixpoint F args) := by
  have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hHead r]; exact Nat.zero_le Sp
  obtain ⟨_, _, hInit⟩ := fpInitEmptyM_runs nT curRelT uT w Sp W n hn hW s
    hneNC hneNU hneCU huI hHead hSpW hSpR htN htC htU
  let sCur0 := s.setTape curRelT (relTape hn (iterOp F 0))
  obtain ⟨tK0, htK0, hZeroK⟩ := dtmZero_lift hneCK w Sp (n ^ k) sCur0 (fun _ => false) hS hSpR
    (hHead curRelT) (hHead cntT) (by simp [sCur0, TMState.setTape]; exact relTape_spec hn _)
    (by simp [sCur0, TMState.setTape, hneCK.symm, htK]; exact tapeBlank_ready blankTape_spec (n ^ k))
  rw [tapeVal_eq htK0] at hZeroK
  let pSt : Nat → Nat → TMState t := fun d c =>
    (s.setTape curRelT (relTape hn (iterOp F d))).setTape cntT (valTape (n ^ k) c)
  have hBuildAt : ∀ (d c : Nat), ∃ stB,
      dtmRuns (fpBuildNextM nT nextRelT uT bodyM) w Sp stB (pSt d c)
        ((pSt d c).setTape nextRelT (relTape hn (F (iterOp F d)))) true := fun d c => by
    have hAux : ∀ m ≤ n ^ k, ∃ T_B, ∀ idx < m,
        let st := setTuple ((pSt d c).setTape nextRelT
          (bitsTape idx (fun j => F (iterOp F d) (ofLexIdx n hn k j.val)))) W uT (ofLexIdx n hn k idx)
        ∃ stB ≤ T_B, dtmRuns bodyM w Sp stB st st (F (iterOp F d) (ofLexIdx n hn k idx)) := by
      intro m; induction m with
      | zero => intro _; exact ⟨0, fun _ h => by omega⟩
      | succ m ihm =>
        intro hm
        obtain ⟨T1, h1⟩ := ihm (by omega)
        let stM_arg := setTuple ((pSt d c).setTape nextRelT
          (bitsTape m (fun j => F (iterOp F d) (ofLexIdx n hn k j.val)))) W uT (ofLexIdx n hn k m)
        obtain ⟨stM, hM⟩ := hBody (iterOp F d) stM_arg (ofLexIdx n hn k m) hHead rfl
          (by dsimp only [stM_arg]; rw [setTuple_other _ _ _ hneCU]; simp [pSt, TMState.setTape, hneCN, hneCK])
          (fun i => setTuple_at huI _ _ _ _)
          (fun r hrC hrN hrK hrU => by
            dsimp only [stM_arg]; rw [setTuple_other _ _ _ hrU]; simp [pSt, TMState.setTape, hrC, hrN, hrK])
        refine ⟨max T1 stM, fun idx hidx => ?_⟩
        by_cases heq : idx = m
        · subst heq; exact ⟨stM, Nat.le_max_right _ _, hM⟩
        · obtain ⟨s0, hs0, hr0⟩ := h1 idx (by omega)
          exact ⟨s0, Nat.le_trans hs0 (Nat.le_max_left _ _), hr0⟩
    obtain ⟨T_B, hBodyB⟩ := hAux (n ^ k) (Nat.le_refl _)
    obtain ⟨stB, _, hBuild⟩ := fpBuildNextM_runs nT nextRelT uT bodyM w Sp W n T_B hn hW (pSt d c)
      (F (iterOp F d)) hneNN hneNU hneNxU huI hHead hSpW hSpR
      (by simp [pSt, TMState.setTape, hneNC, hneNK, htN])
      (by simp [pSt, TMState.setTape, hneCN.symm, hneNK', htNx])
      (fun i => by simp [pSt, TMState.setTape, (hneCU i).symm, (hneKU i).symm, htU i]) hBodyB
    exact ⟨stB, hBuild⟩
  have hStepBody : ∀ (d c : Nat) (hc : c < 2 ^ (n ^ k)),
      ∃ stB, dtmRuns
        (dtmSeq (fpBuildNextM nT nextRelT uT bodyM)
          (dtmSeq (dtmLift2 nextRelT curRelT dtmCopy)
            (dtmSeq (dtmLift1 nextRelT dtmErase) (dtmNeg (dtmLift1 cntT dtmInc)))))
        w Sp stB (pSt d c) (pSt (d + 1) ((c + 1) % 2 ^ (n ^ k)))
        (!(decide (c + 1 = 2 ^ (n ^ k)))) := fun d c hc => by
    obtain ⟨_, hBuild⟩ := hBuildAt d c
    let st1 := (pSt d c).setTape nextRelT (relTape hn (F (iterOp F d)))
    obtain ⟨tCp, htCp, hCopy⟩ := dtmCopy_lift hneCN.symm w Sp (n ^ k) st1
      (fun idx => F (iterOp F d) (ofLexIdx n hn k idx.val)) hS hSpR (hHead nextRelT) (hHead curRelT)
      (by simp [st1, TMState.setTape]; exact relTape_spec hn _)
      (by simp [st1, pSt, TMState.setTape, hneCN, hneCK]; exact tapeBits_ready (relTape_spec hn _))
    have hCpEq : st1.setTape curRelT tCp =
        (pSt (d + 1) c).setTape nextRelT (relTape hn (F (iterOp F d))) := by
      have htCpEq : tCp = relTape hn (iterOp F (d + 1)) := tapeBits_eq htCp
      ext
      · rfl
      · next r => rfl
      · next r p =>
        by_cases hrc : r = curRelT
        · subst hrc; simp [pSt, TMState.setTape, hneCN, hneCK, htCpEq]
        · by_cases hrn : r = nextRelT
          · subst hrn; simp [st1, TMState.setTape, hneCN.symm]
          · simp [st1, pSt, TMState.setTape, hrc, hrn]
    rw [hCpEq] at hCopy
    obtain ⟨tBlk, htBlk, hErN⟩ := dtmErase_lift nextRelT w Sp (n ^ k)
      ((pSt (d + 1) c).setTape nextRelT (relTape hn (F (iterOp F d))))
      (fun idx => F (iterOp F d) (ofLexIdx n hn k idx.val)) hS hSpR (hHead nextRelT)
      (by simp [TMState.setTape]; exact relTape_spec hn _)
    have hErNEq : ((pSt (d + 1) c).setTape nextRelT (relTape hn (F (iterOp F d)))).setTape nextRelT tBlk =
        pSt (d + 1) c := by
      have htBlkEq : tBlk = blankTape := tapeBlank_eq htBlk
      ext
      · rfl
      · next r => rfl
      · next r p =>
        by_cases hrn : r = nextRelT
        · subst hrn; simp [pSt, TMState.setTape, hneCN.symm, hneNK', htNx, htBlkEq]
        · simp [TMState.setTape, hrn]
    rw [hErNEq] at hErN
    obtain ⟨tK', htK', hInc⟩ := dtmInc_lift cntT w Sp (n ^ k) c (pSt (d + 1) c) hS hSpR (hHead cntT)
      (by simp [pSt, TMState.setTape]; exact valTape_spec hc)
    have hIncEq : (pSt (d + 1) c).setTape cntT tK' = pSt (d + 1) ((c + 1) % 2 ^ (n ^ k)) := by
      have htK'Eq : tK' = valTape (n ^ k) ((c + 1) % 2 ^ (n ^ k)) := tapeVal_eq htK'
      ext
      · rfl
      · next r => rfl
      · next r p => by_cases hrk : r = cntT <;> simp [pSt, TMState.setTape, hrk, htK'Eq]
    rw [hIncEq] at hInc
    exact ⟨_, dtmRuns_seq hBuild (dtmRuns_seq hCopy (dtmRuns_seq hErN (dtmRuns_neg hS hInc)))⟩
  have hLoop : ∀ (rem : Nat), rem ≤ 2 ^ (n ^ k) → 0 < rem →
      ∃ stL, dtmRuns
        (dtmWhile
          (dtmSeq (fpBuildNextM nT nextRelT uT bodyM)
            (dtmSeq (dtmLift2 nextRelT curRelT dtmCopy)
              (dtmSeq (dtmLift1 nextRelT dtmErase) (dtmNeg (dtmLift1 cntT dtmInc)))))
          (dtmConst t true))
        w Sp stL (pSt (2 ^ (n ^ k) - rem) (2 ^ (n ^ k) - rem)) (pSt (2 ^ (n ^ k)) 0) false := by
    intro rem; induction rem with
    | zero => intro _ hpos; omega
    | succ r ihr =>
      intro hr _
      let d := 2 ^ (n ^ k) - (r + 1)
      obtain ⟨_, hSB⟩ := hStepBody d d (by omega)
      cases r with
      | zero =>
        have hpos : 0 < 2 ^ (n ^ k) := Nat.two_pow_pos _
        have hovf : d + 1 = 2 ^ (n ^ k) := by omega
        rw [hovf, decide_eq_true rfl, Bool.not_true, Nat.mod_self] at hSB
        exact ⟨_, dtmRuns_while_stop hSB⟩
      | succ r' =>
        have hne : d + 1 ≠ 2 ^ (n ^ k) := by omega
        have hsub : d + 1 = 2 ^ (n ^ k) - (r' + 1) := by omega
        rw [decide_eq_false hne, Bool.not_false, Nat.mod_eq_of_lt (by omega), hsub] at hSB
        obtain ⟨_, hRest⟩ := ihr (by omega) (Nat.zero_lt_succ _)
        exact ⟨_, dtmRuns_while_step hSB (dtmRuns_const true w Sp _ hS) hRest⟩
  obtain ⟨_, hWLoop⟩ := hLoop (2 ^ (n ^ k)) (Nat.le_refl _) (Nat.two_pow_pos _)
  rw [Nat.sub_self] at hWLoop
  let R := iterOp F (2 ^ (n ^ k))
  let sDone := pSt (2 ^ (n ^ k)) 0
  obtain ⟨_, hBuildFin⟩ := hBuildAt (2 ^ (n ^ k)) 0
  let sChk := sDone.setTape nextRelT (relTape hn (F R))
  have hEq := dtmEq_lift hneCN w Sp (n ^ k) sChk
    (fun idx => R (ofLexIdx n hn k idx.val)) (fun idx => F R (ofLexIdx n hn k idx.val))
    hS hSpR (hHead curRelT) (hHead nextRelT)
    (by simp [sChk, sDone, pSt, TMState.setTape, hneCN, hneCK, R]; exact relTape_spec hn R)
    (by simp [sChk, TMState.setTape]; exact relTape_spec hn (F R))
  have hEqBool : decide (bitsToNat (fun idx : Fin (n ^ k) => R (ofLexIdx n hn k idx.val)) =
      bitsToNat (fun idx : Fin (n ^ k) => F R (ofLexIdx n hn k idx.val))) = relEq (F R) R := by
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, relEq_eq_true]
    constructor
    · intro h; have hfn := bitsToNat_injective h
      funext u; have hu := congrFun hfn ⟨lexIdx u, lexIdx_lt u⟩
      simp only [ofLexIdx_lexIdx hn u] at hu; exact hu.symm
    · intro h; rw [h]
  rw [hEqBool] at hEq
  obtain ⟨_, _, hLk⟩ := fpLookupM_runs nT curRelT argsT uT w Sp W n hn hW sChk R args
    hneNC hneNU hneCU hneCA hneAU huI hHead hSpW hSpR
    (by simp [sChk, sDone, pSt, TMState.setTape, hneNC, hneNK, hneNN, htN])
    (by simp [sChk, sDone, pSt, TMState.setTape, hneCN, hneCK, R])
    (fun i => by simp [sChk, sDone, pSt, TMState.setTape, (hneCA i).symm, (hneNxA i).symm, (hneKA i).symm, htA i])
    (fun i => by simp [sChk, sDone, pSt, TMState.setTape, (hneCU i).symm, (hneKU i).symm, (hneNxU i).symm, htU i])
  obtain ⟨tBlkN, htBlkN, hErN⟩ := dtmErase_lift nextRelT w Sp (n ^ k) sChk
    (fun idx => F R (ofLexIdx n hn k idx.val)) hS hSpR (hHead nextRelT)
    (by simp [sChk, TMState.setTape]; exact relTape_spec hn _)
  have hErNEq : sChk.setTape nextRelT tBlkN = sDone := by
    have htBlkEq : tBlkN = blankTape := tapeBlank_eq htBlkN
    ext
    · rfl
    · next r => rfl
    · next r p =>
      by_cases hrn : r = nextRelT
      · subst hrn; simp [sDone, pSt, TMState.setTape, hneCN.symm, hneNK', htNx, htBlkEq]
      · simp [sChk, TMState.setTape, hrn]
  rw [hErNEq] at hErN
  obtain ⟨tBlkK, htBlkK, hErK⟩ := dtmErase_lift cntT w Sp (n ^ k) sDone
    (fun i => decide ((0 / 2 ^ i.val) % 2 = 1)) hS hSpR (hHead cntT)
    (by simp only [sDone, pSt, TMState.setTape, ↓reduceIte]
        exact (valTape_spec (Nat.two_pow_pos (n ^ k))).2)
  have hErKEq : sDone.setTape cntT tBlkK = s.setTape curRelT (relTape hn R) := by
    have htBlkEq : tBlkK = blankTape := tapeBlank_eq htBlkK
    ext
    · rfl
    · next r => rfl
    · next r p =>
      by_cases hrk : r = cntT
      · subst hrk; simp [TMState.setTape, hneCK.symm, htK, htBlkEq]
      · simp [sDone, pSt, TMState.setTape, hrk, R]
  rw [hErKEq] at hErK
  obtain ⟨tBlkC, htBlkC, hErC⟩ := dtmErase_lift curRelT w Sp (n ^ k)
    (s.setTape curRelT (relTape hn R)) (fun idx => R (ofLexIdx n hn k idx.val)) hS hSpR (hHead curRelT)
    (by simp [TMState.setTape]; exact relTape_spec hn _)
  have hErCEq : (s.setTape curRelT (relTape hn R)).setTape curRelT tBlkC = s := by
    have htBlkEq : tBlkC = blankTape := tapeBlank_eq htBlkC
    ext
    · rfl
    · next r => rfl
    · next r p =>
      by_cases hrc : r = curRelT
      · subst hrc; simp [TMState.setTape, htC, htBlkEq]
      · simp [TMState.setTape, hrc]
  rw [hErCEq] at hErC
  have hAns : ∃ stA, dtmRuns
      (dtmIte (dtmLift2 curRelT nextRelT dtmEq) (fpLookupM nT curRelT argsT uT) (dtmConst t false))
      w Sp stA sChk sChk (pfpFixpoint F args) := by
    unfold pfpFixpoint
    cases hEqv : relEq (F R) R with
    | true => rw [hEqv] at hEq; simp only [↓reduceIte]; exact ⟨_, dtmRuns_ite hEq hLk⟩
    | false =>
      rw [hEqv] at hEq; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, dtmRuns_ite hEq (dtmRuns_const false w Sp sChk hS)⟩
  obtain ⟨_, hAnsRun⟩ := hAns
  exact ⟨_, dtmRuns_seq hInit (dtmRuns_seq hZeroK (dtmRuns_seq hWLoop (dtmRuns_seq hBuildFin
    (dtmRuns_saveOut hS hAnsRun (dtmRuns_seq hErN (dtmRuns_seq hErK hErC))))))⟩

/-! ### Section 2.2: Unified `FPForm` Compiler (`FO(LFP) ⊆ P`, `FO(PFP) ⊆ PSPACE`) -/

/-- Maximum element of a `List Nat` (0 on `[]`). -/
def listMax : List Nat → Nat
  | [] => 0
  | a :: rest => max a (listMax rest)

/-- Every element `ar[j]` is bounded by `listMax ar`. -/
theorem list_getElem_le_listMax : ∀ {ar : List Nat} (j : Fin ar.length), ar[j.val] ≤ listMax ar
  | _ :: _, ⟨0, _⟩ => Nat.le_max_left _ _
  | _ :: rest, ⟨j + 1, hj⟩ =>
    Nat.le_trans (list_getElem_le_listMax (ar := rest) ⟨j, Nat.lt_of_succ_lt_succ hj⟩) (Nat.le_max_right _ _)

/-- Maximum fixed-point / relation arity occurring in `φ : FPForm ar m`. -/
def fpDeg : ∀ {ar : List Nat} {m : Nat}, FPForm ar m → Nat
  | _, _, .tt => 1
  | _, _, .ff => 1
  | _, _, .input _ => 1
  | _, _, .eq _ _ => 1
  | _, _, .lt _ _ => 1
  | ar, _, .rel j _ => max 1 ar[j.val]
  | _, _, .not φ => fpDeg φ
  | _, _, .and φ ψ => max (fpDeg φ) (fpDeg ψ)
  | _, _, .or φ ψ => max (fpDeg φ) (fpDeg ψ)
  | _, _, .ex φ => fpDeg φ
  | _, _, .all φ => fpDeg φ
  | _, _, .fp k body _ => max k (fpDeg body)

/-- Scratch-tape count required by `compileFP isPFP φ`. -/
@[reducible] def fpExtra (isPFP : Bool) : ∀ {ar : List Nat} {m : Nat}, FPForm ar m → Nat
  | _, _, .tt => 0
  | _, _, .ff => 0
  | _, _, .input _ => 1
  | _, _, .eq _ _ => 0
  | _, _, .lt _ _ => 0
  | ar, _, .rel j _ => ar[j.val]
  | _, _, .not φ => fpExtra isPFP φ
  | _, _, .and φ ψ => max (fpExtra isPFP φ) (fpExtra isPFP ψ)
  | _, _, .or φ ψ => max (fpExtra isPFP φ) (fpExtra isPFP ψ)
  | _, _, .ex φ => 1 + fpExtra isPFP φ
  | _, _, .all φ => 1 + fpExtra isPFP φ
  | _, _, .fp k body _ =>
    if isPFP then 3 + k + fpExtra true body else 2 + 2 * k + fpExtra false body

/-- Canonical machine-state invariant for `compileFP isPFP φ`: tape `0` holds `n`, tapes `1..m`
hold `env`, tapes `1+m..1+m+ar.length-1` hold relation tables `ρ`, and trailing `extra` tapes are
`blankTape`, with all heads at `0`. -/
def FPInv {n : Nat} (hn : 0 < n) {ar : List Nat} {m extra : Nat}
    (s : TMState (1 + m + ar.length + extra)) (W : Nat) (ρ : RelEnv n ar) (env : Fin m → Fin n) :
    Prop :=
  s.inHead = 0 ∧ (∀ r, s.workHead r = 0) ∧
  s.workTape ⟨0, by omega⟩ = valTape W n ∧
  (∀ i : Fin m, s.workTape ⟨1 + i.val, by omega⟩ = valTape W (env i).val) ∧
  (∀ j : Fin ar.length, s.workTape ⟨1 + m + j.val, by omega⟩ = relTape hn (ρ.get j)) ∧
  (∀ e : Fin extra, s.workTape ⟨1 + m + ar.length + e.val, by omega⟩ = blankTape)

/-- Injective tape embedding for `.ex` / `.all` child formulas (`m + 1` free vars, `ar` rels). -/
private def fpExMap (m aLen exB : Nat) :
    Fin (1 + (m + 1) + aLen + exB) → Fin (1 + m + aLen + (1 + exB)) := fun i =>
  if h1 : i.val < 1 + m then ⟨i.val, by omega⟩
  else if h2 : i.val = 1 + m then ⟨1 + m + aLen, by omega⟩
  else if h3 : i.val < 1 + m + 1 + aLen then ⟨1 + m + (i.val - (1 + m + 1)), by omega⟩
  else ⟨1 + m + aLen + 1 + (i.val - (1 + m + 1 + aLen)), by omega⟩

private theorem fpExMap_inj (m aLen exB : Nat) :
    ∀ a b, fpExMap m aLen exB a = fpExMap m aLen exB b → a = b := fun a b h => by
  apply Fin.ext; simp only [fpExMap] at h
  by_cases a1 : a.val < 1 + m <;> by_cases b1 : b.val < 1 + m
  · simp only [a1, b1, ↓reduceDIte, Fin.ext_iff] at h; exact h
  · simp only [a1, b1, ↓reduceDIte] at h
    by_cases b2 : b.val = 1 + m <;> by_cases b3 : b.val < 1 + m + 1 + aLen <;>
      simp only [b2, b3, ↓reduceDIte, Fin.ext_iff] at h <;> omega
  · simp only [a1, b1, ↓reduceDIte] at h
    by_cases a2 : a.val = 1 + m <;> by_cases a3 : a.val < 1 + m + 1 + aLen <;>
      simp only [a2, a3, ↓reduceDIte, Fin.ext_iff] at h <;> omega
  · simp only [a1, b1, ↓reduceDIte] at h
    by_cases a2 : a.val = 1 + m <;> by_cases b2 : b.val = 1 + m <;>
    by_cases a3 : a.val < 1 + m + 1 + aLen <;> by_cases b3 : b.val < 1 + m + 1 + aLen <;>
      simp only [a2, b2, a3, b3, ↓reduceDIte, Fin.ext_iff] at h <;> omega

/-- Injective tape embedding for `.fp k body _` child formulas (`k :: ar` rels, `m + k` free vars). -/
private def fpBodyMap (m aLen k uOff exOff exB : Nat) (hU : 2 ≤ uOff) (hOff : uOff + k ≤ exOff) :
    Fin (1 + (m + k) + (aLen + 1) + exB) → Fin (1 + m + aLen + (exOff + exB)) := fun i =>
  if h1 : i.val < 1 + m then ⟨i.val, by omega⟩
  else if h2 : i.val < 1 + m + k then ⟨1 + m + aLen + uOff + (i.val - (1 + m)), by omega⟩
  else if h3 : i.val = 1 + m + k then ⟨1 + m + aLen, by omega⟩
  else if h4 : i.val < 1 + m + k + 1 + aLen then ⟨1 + m + (i.val - (1 + m + k + 1)), by omega⟩
  else ⟨1 + m + aLen + exOff + (i.val - (1 + m + k + 1 + aLen)), by omega⟩

private theorem fpBodyMap_inj (m aLen k uOff exOff exB : Nat) (hU : 2 ≤ uOff) (hOff : uOff + k ≤ exOff) :
    ∀ a b, fpBodyMap m aLen k uOff exOff exB hU hOff a =
      fpBodyMap m aLen k uOff exOff exB hU hOff b → a = b := fun a b h => by
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext; simp only [fpBodyMap] at h
  by_cases a1 : a.val < 1 + m <;> by_cases b1 : b.val < 1 + m
  · simp only [a1, b1, ↓reduceDIte, Fin.ext_iff] at h; exact h
  · simp only [a1, b1, ↓reduceDIte] at h
    by_cases b2 : b.val < 1 + m + k
    · simp only [b2, ↓reduceDIte, Fin.ext_iff] at h; omega
    · simp only [b2, ↓reduceDIte] at h
      by_cases b3 : b.val = 1 + m + k
      · simp only [b3, ↓reduceDIte, Fin.ext_iff] at h; omega
      · by_cases b4 : b.val < 1 + m + k + 1 + aLen <;>
          simp only [b3, b4, ↓reduceDIte, Fin.ext_iff] at h <;> omega
  · simp only [a1, b1, ↓reduceDIte] at h
    by_cases a2 : a.val < 1 + m + k
    · simp only [a2, ↓reduceDIte, Fin.ext_iff] at h; omega
    · simp only [a2, ↓reduceDIte] at h
      by_cases a3 : a.val = 1 + m + k
      · simp only [a3, ↓reduceDIte, Fin.ext_iff] at h; omega
      · by_cases a4 : a.val < 1 + m + k + 1 + aLen <;>
          simp only [a3, a4, ↓reduceDIte, Fin.ext_iff] at h <;> omega
  · simp only [a1, b1, ↓reduceDIte] at h
    by_cases a2 : a.val < 1 + m + k <;> by_cases b2 : b.val < 1 + m + k
    · simp only [a2, b2, ↓reduceDIte, Fin.ext_iff] at h; omega
    · simp only [a2, b2, ↓reduceDIte] at h
      by_cases b3 : b.val = 1 + m + k
      · simp only [b3, ↓reduceDIte, Fin.ext_iff] at h; omega
      · by_cases b4 : b.val < 1 + m + k + 1 + aLen <;>
          simp only [b3, b4, ↓reduceDIte, Fin.ext_iff] at h <;> omega
    · simp only [a2, b2, ↓reduceDIte] at h
      by_cases a3 : a.val = 1 + m + k
      · simp only [a3, ↓reduceDIte, Fin.ext_iff] at h; omega
      · by_cases a4 : a.val < 1 + m + k + 1 + aLen <;>
          simp only [a3, a4, ↓reduceDIte, Fin.ext_iff] at h <;> omega
    · simp only [a2, b2, ↓reduceDIte] at h
      by_cases a3 : a.val = 1 + m + k <;> by_cases b3 : b.val = 1 + m + k
      · omega
      · simp only [a3, b3, ↓reduceDIte] at h
        by_cases b4 : b.val < 1 + m + k + 1 + aLen <;>
          simp only [b4, ↓reduceDIte, Fin.ext_iff] at h <;> omega
      · simp only [a3, b3, ↓reduceDIte] at h
        by_cases a4 : a.val < 1 + m + k + 1 + aLen <;>
          simp only [a4, ↓reduceDIte, Fin.ext_iff] at h <;> omega
      · simp only [a3, b3, ↓reduceDIte] at h
        by_cases a4 : a.val < 1 + m + k + 1 + aLen <;> by_cases b4 : b.val < 1 + m + k + 1 + aLen <;>
          simp only [a4, b4, ↓reduceDIte, Fin.ext_iff] at h <;> omega

/-- Compiles any `FPForm ar m` into a deterministic multi-tape Turing machine with explicit
`FinStates` witness, using `fpLfpM` when `isPFP = false` and `fpPfpM` when `isPFP = true`. -/
def compileFP (isPFP : Bool) : ∀ {ar : List Nat} {m : Nat} (φ : FPForm ar m),
    Σ Q : Type, FinStates Q × DTM Q (1 + m + ar.length + fpExtra isPFP φ)
  | _, _, .tt => ⟨Unit, inferInstance, dtmConst _ true⟩
  | _, _, .ff => ⟨Unit, inferInstance, dtmConst _ false⟩
  | ar, m, .input x =>
    ⟨_, finReadInputBit,
      dtmLift2 ⟨1 + x.val, by have := x.isLt; simp only [fpExtra]; omega⟩
        ⟨1 + m + ar.length, by simp [fpExtra]⟩ dtmReadInputBit⟩
  | _, _, .eq x y =>
    if x = y then ⟨Unit, inferInstance, dtmConst _ true⟩
    else ⟨_, inferInstance,
      dtmLift2 ⟨1 + x.val, by have := x.isLt; omega⟩ ⟨1 + y.val, by have := y.isLt; omega⟩ dtmEq⟩
  | _, _, .lt x y =>
    if x = y then ⟨Unit, inferInstance, dtmConst _ false⟩
    else ⟨_, inferInstance,
      dtmLift2 ⟨1 + x.val, by have := x.isLt; omega⟩ ⟨1 + y.val, by have := y.isLt; omega⟩ dtmLt⟩
  | ar, m, .rel j args =>
    let nT : Fin (1 + m + ar.length + ar[j.val]) := ⟨0, by omega⟩
    let relT : Fin (1 + m + ar.length + ar[j.val]) := ⟨1 + m + j.val, by omega⟩
    let argsT : Fin ar[j.val] → Fin (1 + m + ar.length + ar[j.val]) := fun i => ⟨1 + (args i).val, by omega⟩
    let iterT : Fin ar[j.val] → Fin (1 + m + ar.length + ar[j.val]) :=
      fun i => ⟨1 + m + ar.length + i.val, by omega⟩
    ⟨_, finFpLookup nT relT argsT iterT, fpLookupM nT relT argsT iterT⟩
  | _, _, .not φ =>
    let ⟨_, hQ, M⟩ := compileFP isPFP φ
    ⟨_, finNeg hQ, dtmNeg M⟩
  | ar, m, .and φ ψ =>
    let ⟨_, h1, M1⟩ := compileFP isPFP φ
    let ⟨_, h2, M2⟩ := compileFP isPFP ψ
    let M1' := dtmWiden (by simp [fpExtra]; omega) M1
    let M2' := dtmWiden (by simp [fpExtra]; omega) M2
    ⟨_, finIte h1 h2 (inferInstance : FinStates Unit), dtmIte M1' M2' (dtmConst _ false)⟩
  | ar, m, .or φ ψ =>
    let ⟨_, h1, M1⟩ := compileFP isPFP φ
    let ⟨_, h2, M2⟩ := compileFP isPFP ψ
    let M1' := dtmWiden (by simp [fpExtra]; omega) M1
    let M2' := dtmWiden (by simp [fpExtra]; omega) M2
    ⟨_, finIte h1 (inferInstance : FinStates Unit) h2, dtmIte M1' (dtmConst _ true) M2'⟩
  | ar, m, .ex φ =>
    let ⟨_, hQ, M⟩ := compileFP isPFP φ
    let nT : Fin (1 + m + ar.length + (1 + fpExtra isPFP φ)) := ⟨0, by omega⟩
    let vT : Fin 1 → Fin (1 + m + ar.length + (1 + fpExtra isPFP φ)) :=
      fun _ => ⟨1 + m + ar.length, by omega⟩
    let Ml := dtmLiftTape (fpExMap m ar.length (fpExtra isPFP φ)) M
    ⟨_, finTupleExists nT vT hQ, dtmTupleExists nT vT Ml⟩
  | ar, m, .all φ =>
    let ⟨_, hQ, M⟩ := compileFP isPFP φ
    let nT : Fin (1 + m + ar.length + (1 + fpExtra isPFP φ)) := ⟨0, by omega⟩
    let vT : Fin 1 → Fin (1 + m + ar.length + (1 + fpExtra isPFP φ)) :=
      fun _ => ⟨1 + m + ar.length, by omega⟩
    let Ml := dtmLiftTape (fpExMap m ar.length (fpExtra isPFP φ)) M
    ⟨_, finNeg (finTupleExists nT vT (finNeg hQ)), dtmNeg (dtmTupleExists nT vT (dtmNeg Ml))⟩
  | ar, m, .fp k body args =>
    match isPFP with
    | false =>
      let ⟨_, hB, Mb⟩ := compileFP false body
      let exB := fpExtra false body
      let tot := 1 + m + ar.length + (2 + 2 * k + exB)
      let nT : Fin tot := ⟨0, by omega⟩
      let curT : Fin tot := ⟨1 + m + ar.length, by omega⟩
      let nextT : Fin tot := ⟨1 + m + ar.length + 1, by omega⟩
      let argsT : Fin k → Fin tot := fun i => ⟨1 + (args i).val, by omega⟩
      let uT : Fin k → Fin tot := fun i => ⟨1 + m + ar.length + 2 + i.val, by omega⟩
      let stT : Fin k → Fin tot := fun i => ⟨1 + m + ar.length + 2 + k + i.val, by omega⟩
      let Ml := dtmLiftTape (fpBodyMap m ar.length k 2 (2 + 2 * k) exB (by omega) (by omega)) Mb
      ⟨_, finFpLfp nT curT nextT argsT uT stT hB, fpLfpM nT curT nextT argsT uT stT Ml⟩
    | true =>
      let ⟨_, hB, Mb⟩ := compileFP true body
      let exB := fpExtra true body
      let tot := 1 + m + ar.length + (3 + k + exB)
      let nT : Fin tot := ⟨0, by omega⟩
      let curT : Fin tot := ⟨1 + m + ar.length, by omega⟩
      let nextT : Fin tot := ⟨1 + m + ar.length + 1, by omega⟩
      let cntT : Fin tot := ⟨1 + m + ar.length + 2, by omega⟩
      let argsT : Fin k → Fin tot := fun i => ⟨1 + (args i).val, by omega⟩
      let uT : Fin k → Fin tot := fun i => ⟨1 + m + ar.length + 3 + i.val, by omega⟩
      let Ml := dtmLiftTape (fpBodyMap m ar.length k 3 (3 + k) exB (by omega) (by omega)) Mb
      ⟨_, finFpPfp nT curT nextT cntT argsT uT hB, fpPfpM nT curT nextT cntT argsT uT Ml⟩

private theorem fin1_inj_fp {t : Nat} (f : Fin 1 → Fin t) : ∀ a b, f a = f b → a = b :=
  fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega)

private theorem update_self_of_restrict_fp {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂} {s₂ : TMState t₂} :
    s₂.update f (s₂.restrict f) = s₂ := by
  ext
  · rfl
  · next j =>
    simp only [TMState.update]
    cases h : (List.finRange t₁).find? (fun i => decide (f i = j)) with
    | none => rfl
    | some i =>
      have hi : f i = j := of_decide_eq_true (List.find?_some (p := fun a => decide (f a = j)) h)
      simp [TMState.restrict, hi]
  · next j p =>
    simp only [TMState.update]
    cases h : (List.finRange t₁).find? (fun i => decide (f i = j)) with
    | none => rfl
    | some i =>
      have hi : f i = j := of_decide_eq_true (List.find?_some (p := fun a => decide (f a = j)) h)
      simp [TMState.restrict, hi]

private theorem dtmRuns_liftTape_keep_fp {Q : Type} {t₁ t₂ : Nat} {f : Fin t₁ → Fin t₂}
    (hf : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) {M : DTM Q t₁} {w : List Bool} {S k : Nat}
    {s₂ : TMState t₂} {b : Bool} (hS : ∀ j, s₂.workHead j ≤ S)
    (hM : dtmRuns M w S k (s₂.restrict f) (s₂.restrict f) b) :
    dtmRuns (dtmLiftTape f M) w S k s₂ s₂ b := by
  have hL := dtmRuns_liftTape (f := f) (s₂ := s₂) hf hS hM
  rwa [update_self_of_restrict_fp] at hL

private theorem fp_space_bounds {n D : Nat} (k : Nat) (hk : k ≤ D) :
    lenWidth n + 1 ≤ (n + 1) ^ (D + 1) + 4 ∧ n ^ k + 1 ≤ (n + 1) ^ (D + 1) + 4 := by
  have h1 : lenWidth n + 1 ≤ n + 2 := by have := lenWidth_le n; omega
  have h2 : n + 1 ≤ (n + 1) ^ (D + 1) := by
    have : (n + 1) ^ 1 ≤ (n + 1) ^ (D + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    simpa using this
  have h3 : n ^ k ≤ (n + 1) ^ (D + 1) :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ n) k)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
  omega

private theorem fp_sp_mono {n a b Sp : Nat} (hab : a ≤ b) (hSp : (n + 1) ^ (b + 1) + 4 ≤ Sp) :
    (n + 1) ^ (a + 1) + 4 ≤ Sp :=
  Nat.le_trans (Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.add_le_add_right hab 1)) 4) hSp

private theorem tupleAny_not_eq_finAll {n : Nat} (P : Fin n → Bool) :
    (!(tupleAny n 1 (fun u => !(P (u 0))))) = finAll P := by
  apply Bool.eq_iff_iff.mpr; rw [Bool.not_eq_true', finAll_eq_true]
  constructor
  · intro hf v
    cases hv : P v with
    | true => rfl
    | false =>
      have : tupleAny n 1 (fun u => !(P (u 0))) = true := (tupleAny_eq_true _ _ _).mpr ⟨fun _ => v, by simp [hv]⟩
      rw [this] at hf; cases hf
  · intro hall
    cases h : tupleAny n 1 (fun u => !(P (u 0))) with
    | false => rfl
    | true => obtain ⟨u, hu⟩ := (tupleAny_eq_true _ _ _).mp h; rw [hall (u 0)] at hu; cases hu

private theorem fpExInv {n : Nat} (hn : 0 < n) {ar : List Nat} {m exB W : Nat}
    {ρ : RelEnv n ar} {env : Fin m → Fin n}
    {s : TMState (1 + m + ar.length + (1 + exB))} (hI : FPInv hn s W ρ env) (u : Tuple n 1) :
    let vT : Fin 1 → Fin (1 + m + ar.length + (1 + exB)) := fun _ => ⟨1 + m + ar.length, by omega⟩
    FPInv hn ((setTuple s W vT u).restrict (fpExMap m ar.length exB)) W ρ (snocEnv env (u 0)) := by
  let vT : Fin 1 → Fin (1 + m + ar.length + (1 + exB)) := fun _ => ⟨1 + m + ar.length, by omega⟩
  refine ⟨hI.1, fun r => hI.2.1 _, ?_, ?_, ?_, ?_⟩
  · simp only [TMState.restrict, fpExMap, show 0 < 1 + m by omega, ↓reduceDIte]
    rw [setTuple_other _ _ _ (fun _ => by simp [Fin.ext_iff]; omega)]; exact hI.2.2.1
  · intro i; simp only [TMState.restrict, fpExMap]
    by_cases hi : i.val < m
    · simp only [show 1 + i.val < 1 + m by omega, ↓reduceDIte]
      rw [setTuple_other _ _ _ (fun _ => by simp [Fin.ext_iff]; omega)]
      simpa [snocEnv, hi] using hI.2.2.2.1 ⟨i.val, hi⟩
    · have hieq : i.val = m := by have := i.isLt; omega
      simp only [show 1 + i.val = 1 + m by omega, ↓reduceDIte]
      simpa [vT, snocEnv, hi] using setTuple_at (fin1_inj_fp vT) s W u 0
  · intro j; simp only [TMState.restrict, fpExMap,
      show ¬(1 + (m + 1) + j.val < 1 + m) by omega, show 1 + (m + 1) + j.val ≠ 1 + m by omega,
      show 1 + (m + 1) + j.val < 1 + m + 1 + ar.length by have := j.isLt; omega, ↓reduceDIte]
    rw [setTuple_other _ _ _ (fun _ => by simp [Fin.ext_iff]; omega)]
    simpa only [show 1 + (m + 1) + j.val - (1 + m + 1) = j.val by omega] using hI.2.2.2.2.1 j
  · intro e; simp only [TMState.restrict, fpExMap,
      show ¬(1 + (m + 1) + ar.length + e.val < 1 + m) by omega,
      show 1 + (m + 1) + ar.length + e.val ≠ 1 + m by omega,
      show ¬(1 + (m + 1) + ar.length + e.val < 1 + m + 1 + ar.length) by omega, ↓reduceDIte]
    rw [setTuple_other _ _ _ (fun _ => by simp [Fin.ext_iff]; omega)]
    have hidx : (⟨1 + m + ar.length + 1 + (1 + (m + 1) + ar.length + e.val - (1 + m + 1 + ar.length)),
        by omega⟩ : Fin (1 + m + ar.length + (1 + exB))) = ⟨1 + m + ar.length + (1 + e.val), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hidx]; exact hI.2.2.2.2.2 ⟨1 + e.val, by omega⟩

private theorem fpBodyInv {n : Nat} (hn : 0 < n) {ar : List Nat} {m k uOff exOff exB W : Nat}
    (hU : 2 ≤ uOff) (hOff : uOff + k ≤ exOff)
    {ρ : RelEnv n ar} {env : Fin m → Fin n}
    {s st : TMState (1 + m + ar.length + (exOff + exB))} (hI : FPInv hn s W ρ env)
    (R : Rel n k) (u : Tuple n k) (hHd : ∀ r, st.workHead r = 0) (hIn : st.inHead = s.inHead)
    (hCur : st.workTape ⟨1 + m + ar.length, by omega⟩ = relTape hn R)
    (hUt : ∀ i : Fin k, st.workTape ⟨1 + m + ar.length + uOff + i.val, by omega⟩ = valTape W (u i).val)
    (hOther : ∀ r : Fin (1 + m + ar.length + (exOff + exB)),
      (r.val < 1 + m + ar.length ∨ 1 + m + ar.length + exOff ≤ r.val) → st.workTape r = s.workTape r) :
    FPInv hn (st.restrict (fpBodyMap m ar.length k uOff exOff exB hU hOff)) W (.cons R ρ)
      (appendEnv env u) := by
  refine ⟨hIn.trans hI.1, fun r => hHd _, ?_, ?_, ?_, ?_⟩
  · simp only [TMState.restrict, fpBodyMap, show 0 < 1 + m by omega, ↓reduceDIte]
    rw [hOther _ (Or.inl (by simp; omega))]; exact hI.2.2.1
  · intro i; simp only [TMState.restrict, fpBodyMap]
    by_cases hi : i.val < m
    · simp only [show 1 + i.val < 1 + m by omega, ↓reduceDIte]
      rw [hOther _ (Or.inl (by simp; omega))]
      simpa [appendEnv, hi] using hI.2.2.2.1 ⟨i.val, hi⟩
    · simp only [show ¬(1 + i.val < 1 + m) by omega,
        show 1 + i.val < 1 + m + k by have := i.isLt; omega, ↓reduceDIte]
      simpa [appendEnv, hi, show 1 + i.val - (1 + m) = i.val - m by omega] using hUt ⟨i.val - m, by omega⟩
  · intro j; match j with
    | ⟨0, _⟩ =>
      have hfm : fpBodyMap m ar.length k uOff exOff exB hU hOff ⟨1 + (m + k) + 0, by omega⟩ =
          ⟨1 + m + ar.length, by omega⟩ := by
        simp only [fpBodyMap, Nat.add_zero, show 1 + (m + k) = 1 + m + k by omega,
          show ¬(1 + m + k < 1 + m) by omega, show ¬(1 + m + k < 1 + m + k) by omega, ↓reduceDIte]
      dsimp only [TMState.restrict]; rw [hfm]; exact hCur
    | ⟨j' + 1, hj⟩ =>
      have hj' : j' < ar.length := by simp at hj; omega
      have hfm : fpBodyMap m ar.length k uOff exOff exB hU hOff ⟨1 + (m + k) + (j' + 1), by omega⟩ =
          ⟨1 + m + j', by omega⟩ := by
        simp only [fpBodyMap, show ¬(1 + (m + k) + (j' + 1) < 1 + m) by omega,
          show ¬(1 + (m + k) + (j' + 1) < 1 + m + k) by omega,
          show 1 + (m + k) + (j' + 1) ≠ 1 + m + k by omega,
          show 1 + (m + k) + (j' + 1) < 1 + m + k + 1 + ar.length by omega, ↓reduceDIte]
        exact Fin.ext (by simp; omega)
      dsimp only [TMState.restrict]; rw [hfm, hOther _ (Or.inl (by simp; omega))]
      exact hI.2.2.2.2.1 ⟨j', hj'⟩
  · intro e
    have hfm : fpBodyMap m ar.length k uOff exOff exB hU hOff
        ⟨1 + (m + k) + (k :: ar).length + e.val, by simp only [List.length_cons]; omega⟩ =
        ⟨1 + m + ar.length + (exOff + e.val), by omega⟩ := by
      simp only [fpBodyMap, List.length_cons,
        show ¬(1 + (m + k) + (ar.length + 1) + e.val < 1 + m) by omega,
        show ¬(1 + (m + k) + (ar.length + 1) + e.val < 1 + m + k) by omega,
        show 1 + (m + k) + (ar.length + 1) + e.val ≠ 1 + m + k by omega,
        show ¬(1 + (m + k) + (ar.length + 1) + e.val < 1 + m + k + 1 + ar.length) by omega, ↓reduceDIte]
      exact Fin.ext (by simp; omega)
    dsimp only [TMState.restrict]; rw [hfm, hOther _ (Or.inr (by dsimp only; omega))]
    exact hI.2.2.2.2.2 ⟨exOff + e.val, by omega⟩

private theorem fpWidenInv {n : Nat} (hn : 0 < n) {ar : List Nat} {m e₁ e₂ W : Nat} (hle : e₁ ≤ e₂)
    {ρ : RelEnv n ar} {env : Fin m → Fin n} {s : TMState (1 + m + ar.length + e₂)}
    (hI : FPInv hn s W ρ env) :
    FPInv hn (s.restrict (fun i : Fin (1 + m + ar.length + e₁) => ⟨i.val, by omega⟩)) W ρ env :=
  ⟨hI.1, fun _ => hI.2.1 _, hI.2.2.1, fun i => hI.2.2.2.1 i, fun j => hI.2.2.2.2.1 j,
    fun e => hI.2.2.2.2.2 ⟨e.val, Nat.lt_of_lt_of_le e.isLt hle⟩⟩

/-- Polynomial-time correctness of `compileFP false φ` (`evalLFP`). -/
theorem compileFP_lfp_runs : ∀ {ar : List Nat} {m : Nat} (φ : FPForm ar m),
    ∃ C E : Nat, ∀ (w : List Bool) (hn : 0 < w.length) (Sp : Nat)
      (ρ : RelEnv w.length ar) (env : Fin m → Fin w.length)
      (s : TMState (1 + m + ar.length + fpExtra false φ)),
      (w.length + 1) ^ (max (listMax ar) (fpDeg φ) + 1) + 4 ≤ Sp →
      FPInv hn s (lenWidth w.length) ρ env →
      ∃ steps ≤ C * (w.length + 1) ^ E + C,
        dtmRuns (compileFP false φ).2.2 w Sp steps s s (evalLFP (WordStruct.ofList w) ρ env φ)
  | _, _, .tt => ⟨1, 0, fun _ _ _ _ _ s _ hI =>
      ⟨0, Nat.zero_le _, dtmRuns_const true _ _ s (fun r => by rw [hI.2.1 r]; exact Nat.zero_le _)⟩⟩
  | _, _, .ff => ⟨1, 0, fun _ _ _ _ _ s _ hI =>
      ⟨0, Nat.zero_le _, dtmRuns_const false _ _ s (fun r => by rw [hI.2.1 r]; exact Nat.zero_le _)⟩⟩
  | ar, m, .input x => ⟨24, 2, fun w hn Sp ρ env s hSp hI => by
      have hW := (lt_two_pow_lenWidth hn).1
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSpW : lenWidth w.length + 1 ≤ Sp := Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSp
      have hne : (⟨1 + x.val, by omega⟩ : Fin (1 + m + ar.length + 1)) ≠ ⟨1 + m + ar.length, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h; have := x.isLt; omega
      obtain ⟨st, hst, hR⟩ := dtmReadInputBit_lift hne w Sp (lenWidth w.length) (env x).val s (env x).isLt
        hS hSpW hI.1 (hI.2.1 _) (hI.2.1 _)
        (hI.2.2.2.1 x ▸ valTape_spec (Nat.lt_trans (env x).isLt hW))
        (hI.2.2.2.2.2 ⟨0, by simp [fpExtra]⟩ ▸ blankTape_spec)
      refine ⟨st, ?_, hR⟩
      have hlw := lenWidth_le w.length
      have hx := (env x).isLt
      have hprod : ((env x).val + 2) * (6 * lenWidth w.length + 16) ≤ (w.length + 1) * (22 * (w.length + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h22 : (w.length + 1) * (22 * (w.length + 1)) = 22 * (w.length + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.mul_left_comm]
      omega⟩
  | ar, m, .eq x y => ⟨4, 1, fun w hn Sp ρ env s hSp hI => by
      have hW := (lt_two_pow_lenWidth hn).1
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSpW : lenWidth w.length + 1 ≤ Sp := Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSp
      by_cases hxy : x = y
      · subst hxy; simp only [compileFP, evalLFP]; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        exact ⟨0, Nat.zero_le _, by simpa using dtmRuns_const true w Sp s hS⟩
      · simp only [compileFP, evalLFP]; rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
        have hneF : (⟨1 + x.val, by omega⟩ : Fin (1 + m + ar.length + 0)) ≠ ⟨1 + y.val, by omega⟩ :=
          fun h => hxy (Fin.ext (by simp [Fin.ext_iff] at h; omega))
        have hEq := dtmEq_lift hneF w Sp (lenWidth w.length) s _ _ hS hSpW (hI.2.1 _) (hI.2.1 _)
          (hI.2.2.2.1 x ▸ (valTape_spec (Nat.lt_trans (env x).isLt hW)).2)
          (hI.2.2.2.1 y ▸ (valTape_spec (Nat.lt_trans (env y).isLt hW)).2)
        rw [bitsToNat_of_val (Nat.lt_trans (env x).isLt hW),
          bitsToNat_of_val (Nat.lt_trans (env y).isLt hW),
          show decide ((env x).val = (env y).val) = decide (env x = env y) by simp [Fin.ext_iff]] at hEq
        exact ⟨2 * lenWidth w.length + 2, by have := lenWidth_le w.length; simp; omega, hEq⟩⟩
  | ar, m, .lt x y => ⟨4, 1, fun w hn Sp ρ env s hSp hI => by
      have hW := (lt_two_pow_lenWidth hn).1
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSpW : lenWidth w.length + 1 ≤ Sp := Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSp
      by_cases hxy : x = y
      · subst hxy; simp only [compileFP, evalLFP]; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        exact ⟨0, Nat.zero_le _, by simpa using dtmRuns_const false w Sp s hS⟩
      · simp only [compileFP, evalLFP]; rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
        have hneF : (⟨1 + x.val, by omega⟩ : Fin (1 + m + ar.length + 0)) ≠ ⟨1 + y.val, by omega⟩ :=
          fun h => hxy (Fin.ext (by simp [Fin.ext_iff] at h; omega))
        have hLt := dtmLt_lift hneF w Sp (lenWidth w.length) s _ _ hS hSpW (hI.2.1 _) (hI.2.1 _)
          (hI.2.2.2.1 x ▸ (valTape_spec (Nat.lt_trans (env x).isLt hW)).2)
          (hI.2.2.2.1 y ▸ (valTape_spec (Nat.lt_trans (env y).isLt hW)).2)
        rw [bitsToNat_of_val (Nat.lt_trans (env x).isLt hW),
          bitsToNat_of_val (Nat.lt_trans (env y).isLt hW)] at hLt
        exact ⟨2 * lenWidth w.length + 2, by have := lenWidth_le w.length; simp; omega, hLt⟩⟩
  | ar, m, .rel j args => by
      have hPoly : PolyBound (fun n => (n ^ ar[j.val] + 2) * (ar[j.val] * (8 * lenWidth n + 16) + 12) +
          n ^ ar[j.val] + 12) :=
        polyBound_add (polyBound_add
          (polyBound_mul (polyBound_add (polyBound_natPow ar[j.val]) (polyBound_const 2))
            (polyBound_add (polyBound_mul (polyBound_const ar[j.val])
              (polyBound_add (polyBound_mul (polyBound_const 8) polyBound_lenWidth) (polyBound_const 16)))
              (polyBound_const 12)))
          (polyBound_natPow ar[j.val])) (polyBound_const 12)
      obtain ⟨C, E, hCE⟩ := hPoly
      refine ⟨C, E, fun w hn Sp ρ env s hSp hI => ?_⟩
      have hW := (lt_two_pow_lenWidth hn).1
      have hSpB := fp_space_bounds (n := w.length) (D := max (listMax ar) (fpDeg (.rel j args))) ar[j.val]
        (Nat.le_trans (list_getElem_le_listMax j) (Nat.le_max_left _ _))
      obtain ⟨st, hst, hLk⟩ := fpLookupM_runs ⟨0, by omega⟩ ⟨1 + m + j.val, by omega⟩
        (fun i => ⟨1 + (args i).val, by omega⟩) (fun i => ⟨1 + m + ar.length + i.val, by simp [fpExtra]⟩)
        w Sp (lenWidth w.length) w.length hn hW s (ρ.get j) (fun i => env (args i))
        (by simp [Fin.ext_iff]; omega) (fun _ => by simp [Fin.ext_iff]; omega)
        (fun _ => by simp [Fin.ext_iff]; have := j.isLt; omega)
        (fun i => by simp [Fin.ext_iff]; have := (args i).isLt; omega)
        (fun i _ => by simp [Fin.ext_iff]; have := (args i).isLt; omega)
        (fun _ _ h => Fin.ext (by simp [Fin.ext_iff] at h; omega))
        hI.2.1 (Nat.le_trans hSpB.1 hSp) (Nat.le_trans hSpB.2 hSp)
        hI.2.2.1 (hI.2.2.2.2.1 j) (fun i => hI.2.2.2.1 (args i)) (fun i => hI.2.2.2.2.2 i)
      exact ⟨st, Nat.le_trans hst (hCE w.length), hLk⟩
  | ar, m, .not φ => by
      obtain ⟨C, E, hφ⟩ := compileFP_lfp_runs φ
      refine ⟨C + 1, E, fun w hn Sp ρ env s hSp hI => ?_⟩
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      obtain ⟨st, hst, hR⟩ := hφ w hn Sp ρ env s hSp hI
      exact ⟨st + 1, by
        have h1 : (C + 1) * (w.length + 1) ^ E = C * (w.length + 1) ^ E + (w.length + 1) ^ E := by
          rw [Nat.add_mul, Nat.one_mul]
        omega, dtmRuns_neg hS hR⟩
  | ar, m, .and φ ψ => by
      obtain ⟨C₁, E₁, h1⟩ := compileFP_lfp_runs φ
      obtain ⟨C₂, E₂, h2⟩ := compileFP_lfp_runs ψ
      obtain ⟨C, E, hCE⟩ := polyBound_add
        (polyBound_add ⟨C₁, E₁, fun _ => Nat.le_refl _⟩ ⟨C₂, E₂, fun _ => Nat.le_refl _⟩) (polyBound_const 2)
      refine ⟨C, E, fun w hn Sp ρ env s hSp hI => ?_⟩
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSp1 := fp_sp_mono (show max (listMax ar) (fpDeg φ) ≤ max (listMax ar) (fpDeg (φ.and ψ)) by
        simp only [fpDeg]; omega) hSp
      have hSp2 := fp_sp_mono (show max (listMax ar) (fpDeg ψ) ≤ max (listMax ar) (fpDeg (φ.and ψ)) by
        simp only [fpDeg]; omega) hSp
      obtain ⟨st1, hst1, hR1⟩ := h1 w hn Sp ρ env
        (s.restrict (fun i => ⟨i.val, by simp [fpExtra]; omega⟩)) hSp1
        (fpWidenInv hn (Nat.le_max_left _ _) hI)
      have hW1 := dtmRuns_widen_keep (by simp [fpExtra]; omega) hS hR1
      cases hb1 : evalLFP (WordStruct.ofList w) ρ env φ with
      | false =>
        rw [hb1] at hW1; simp only [evalLFP, hb1, Bool.false_and]
        exact ⟨st1 + 1 + 0, Nat.le_trans (by dsimp only; omega) (hCE w.length),
          dtmRuns_ite hW1 (dtmRuns_const false w Sp s hS)⟩
      | true =>
        rw [hb1] at hW1; simp only [evalLFP, hb1, Bool.true_and]
        obtain ⟨st2, hst2, hR2⟩ := h2 w hn Sp ρ env
          (s.restrict (fun i => ⟨i.val, by simp [fpExtra]; omega⟩)) hSp2
          (fpWidenInv hn (Nat.le_max_right _ _) hI)
        exact ⟨st1 + 1 + st2, Nat.le_trans (by dsimp only; omega) (hCE w.length),
          dtmRuns_ite hW1 (dtmRuns_widen_keep (by simp [fpExtra]; omega) hS hR2)⟩
  | ar, m, .or φ ψ => by
      obtain ⟨C₁, E₁, h1⟩ := compileFP_lfp_runs φ
      obtain ⟨C₂, E₂, h2⟩ := compileFP_lfp_runs ψ
      obtain ⟨C, E, hCE⟩ := polyBound_add
        (polyBound_add ⟨C₁, E₁, fun _ => Nat.le_refl _⟩ ⟨C₂, E₂, fun _ => Nat.le_refl _⟩) (polyBound_const 2)
      refine ⟨C, E, fun w hn Sp ρ env s hSp hI => ?_⟩
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSp1 := fp_sp_mono (show max (listMax ar) (fpDeg φ) ≤ max (listMax ar) (fpDeg (φ.or ψ)) by
        simp only [fpDeg]; omega) hSp
      have hSp2 := fp_sp_mono (show max (listMax ar) (fpDeg ψ) ≤ max (listMax ar) (fpDeg (φ.or ψ)) by
        simp only [fpDeg]; omega) hSp
      obtain ⟨st1, hst1, hR1⟩ := h1 w hn Sp ρ env
        (s.restrict (fun i => ⟨i.val, by simp [fpExtra]; omega⟩)) hSp1
        (fpWidenInv hn (Nat.le_max_left _ _) hI)
      have hW1 := dtmRuns_widen_keep (by simp [fpExtra]; omega) hS hR1
      cases hb1 : evalLFP (WordStruct.ofList w) ρ env φ with
      | true =>
        rw [hb1] at hW1; simp only [evalLFP, hb1, Bool.true_or]
        exact ⟨st1 + 1 + 0, Nat.le_trans (by dsimp only; omega) (hCE w.length),
          dtmRuns_ite hW1 (dtmRuns_const true w Sp s hS)⟩
      | false =>
        rw [hb1] at hW1; simp only [evalLFP, hb1, Bool.false_or]
        obtain ⟨st2, hst2, hR2⟩ := h2 w hn Sp ρ env
          (s.restrict (fun i => ⟨i.val, by simp [fpExtra]; omega⟩)) hSp2
          (fpWidenInv hn (Nat.le_max_right _ _) hI)
        exact ⟨st1 + 1 + st2, Nat.le_trans (by dsimp only; omega) (hCE w.length),
          dtmRuns_ite hW1 (dtmRuns_widen_keep (by simp [fpExtra]; omega) hS hR2)⟩
  | ar, m, .ex φ => by
      obtain ⟨C₁, E₁, hφ⟩ := compileFP_lfp_runs φ
      let T_M := fun n => C₁ * (n + 1) ^ E₁ + C₁
      have hPoly : PolyBound (fun n => 1 * (4 * lenWidth n + 8) + n ^ 1 * (T_M n + 1 * (6 * lenWidth n + 12) + 8) +
          T_M n + 10) :=
        polyBound_add (polyBound_add (polyBound_add
          (polyBound_mul (polyBound_const 1)
            (polyBound_add (polyBound_mul (polyBound_const 4) polyBound_lenWidth) (polyBound_const 8)))
          (polyBound_mul (polyBound_natPow 1)
            (polyBound_add (polyBound_add ⟨C₁, E₁, fun _ => Nat.le_refl _⟩
              (polyBound_mul (polyBound_const 1)
                (polyBound_add (polyBound_mul (polyBound_const 6) polyBound_lenWidth) (polyBound_const 12))))
              (polyBound_const 8))))
          ⟨C₁, E₁, fun _ => Nat.le_refl _⟩) (polyBound_const 10)
      obtain ⟨C, E, hCE⟩ := hPoly
      refine ⟨C, E, fun w hn Sp ρ env s hSp hI => ?_⟩
      have hW := (lt_two_pow_lenWidth hn).1
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSpW : lenWidth w.length + 1 ≤ Sp := Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSp
      let nT : Fin (1 + m + ar.length + (1 + fpExtra false φ)) := ⟨0, by omega⟩
      let vT : Fin 1 → Fin (1 + m + ar.length + (1 + fpExtra false φ)) := fun _ => ⟨1 + m + ar.length, by omega⟩
      obtain ⟨st, hst, hEx⟩ := dtmTupleExists_runs_bounded nT vT
        (dtmLiftTape (fpExMap m ar.length (fpExtra false φ)) (compileFP false φ).2.2)
        w Sp (lenWidth w.length) w.length (T_M w.length) s hn
        (fun u : Tuple w.length 1 => evalLFP (WordStruct.ofList w) ρ (snocEnv env (u 0)) φ)
        hW (fun _ => by simp [nT, vT, Fin.ext_iff]; omega) (fin1_inj_fp vT) hS hSpW
        (hI.2.1 nT) (hI.2.2.1 ▸ valTape_spec hW)
        (fun _ => ⟨hI.2.1 _, hI.2.2.2.2.2 ⟨0, by simp [fpExtra]; omega⟩⟩)
        (fun u => by
          obtain ⟨stB, hstB, hB⟩ := hφ w hn Sp ρ (snocEnv env (u 0)) _ hSp (fpExInv hn hI u)
          exact ⟨stB, hstB, dtmRuns_liftTape_keep_fp (fpExMap_inj m ar.length (fpExtra false φ)) hS hB⟩)
      have hEq : tupleAny w.length 1 (fun u => evalLFP (WordStruct.ofList w) ρ (snocEnv env (u 0)) φ) =
          evalLFP (WordStruct.ofList w) ρ env (.ex φ) := by
        apply Bool.eq_iff_iff.mpr; simp only [tupleAny_eq_true, evalLFP, finAny_eq_true]
        exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu⟩, fun ⟨v, hv⟩ => ⟨fun _ => v, hv⟩⟩
      rw [hEq] at hEx; exact ⟨st, Nat.le_trans hst (hCE w.length), hEx⟩
  | ar, m, .all φ => by
      obtain ⟨C₁, E₁, hφ⟩ := compileFP_lfp_runs φ
      let T_M := fun n => C₁ * (n + 1) ^ E₁ + C₁ + 1
      have hPoly : PolyBound (fun n => 1 * (4 * lenWidth n + 8) + n ^ 1 * (T_M n + 1 * (6 * lenWidth n + 12) + 8) +
          T_M n + 11) :=
        polyBound_add (polyBound_add (polyBound_add
          (polyBound_mul (polyBound_const 1)
            (polyBound_add (polyBound_mul (polyBound_const 4) polyBound_lenWidth) (polyBound_const 8)))
          (polyBound_mul (polyBound_natPow 1)
            (polyBound_add (polyBound_add
              (polyBound_add ⟨C₁, E₁, fun _ => Nat.le_refl _⟩ (polyBound_const 1))
              (polyBound_mul (polyBound_const 1)
                (polyBound_add (polyBound_mul (polyBound_const 6) polyBound_lenWidth) (polyBound_const 12))))
              (polyBound_const 8))))
          (polyBound_add ⟨C₁, E₁, fun _ => Nat.le_refl _⟩ (polyBound_const 1))) (polyBound_const 11)
      obtain ⟨C, E, hCE⟩ := hPoly
      refine ⟨C, E, fun w hn Sp ρ env s hSp hI => ?_⟩
      have hW := (lt_two_pow_lenWidth hn).1
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSpW : lenWidth w.length + 1 ≤ Sp := Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSp
      let nT : Fin (1 + m + ar.length + (1 + fpExtra false φ)) := ⟨0, by omega⟩
      let vT : Fin 1 → Fin (1 + m + ar.length + (1 + fpExtra false φ)) := fun _ => ⟨1 + m + ar.length, by omega⟩
      obtain ⟨st, hst, hEx⟩ := dtmTupleExists_runs_bounded nT vT
        (dtmNeg (dtmLiftTape (fpExMap m ar.length (fpExtra false φ)) (compileFP false φ).2.2))
        w Sp (lenWidth w.length) w.length (T_M w.length) s hn
        (fun u : Tuple w.length 1 => !(evalLFP (WordStruct.ofList w) ρ (snocEnv env (u 0)) φ))
        hW (fun _ => by simp [nT, vT, Fin.ext_iff]; omega) (fin1_inj_fp vT) hS hSpW
        (hI.2.1 nT) (hI.2.2.1 ▸ valTape_spec hW)
        (fun _ => ⟨hI.2.1 _, hI.2.2.2.2.2 ⟨0, by simp [fpExtra]; omega⟩⟩)
        (fun u => by
          obtain ⟨stB, hstB, hB⟩ := hφ w hn Sp ρ (snocEnv env (u 0)) _ hSp (fpExInv hn hI u)
          exact ⟨stB + 1, by dsimp [T_M]; omega,
            dtmRuns_neg hS (dtmRuns_liftTape_keep_fp (fpExMap_inj m ar.length (fpExtra false φ)) hS hB)⟩)
      have hNeg := dtmRuns_neg hS hEx
      rw [tupleAny_not_eq_finAll (fun v => evalLFP (WordStruct.ofList w) ρ (snocEnv env v) φ)] at hNeg
      exact ⟨st + 1, Nat.le_trans (by dsimp only [T_M] at hst ⊢; omega) (hCE w.length), hNeg⟩
  | ar, m, .fp k body args => by
      obtain ⟨C_b, E_b, hBody⟩ := compileFP_lfp_runs body
      let T_B := fun n => C_b * (n + 1) ^ E_b + C_b
      let pNk := polyBound_natPow k
      let hp4 := polyBound_mul (polyBound_const k)
        (polyBound_add (polyBound_mul (polyBound_const 4) polyBound_lenWidth) (polyBound_const 8))
      let hp6 := polyBound_mul (polyBound_const k)
        (polyBound_add (polyBound_mul (polyBound_const 6) polyBound_lenWidth) (polyBound_const 12))
      let hp8 := polyBound_mul (polyBound_const k)
        (polyBound_add (polyBound_mul (polyBound_const 8) polyBound_lenWidth) (polyBound_const 16))
      let hpInner := polyBound_add (polyBound_add hp4
        (polyBound_mul pNk (polyBound_add (polyBound_add (polyBound_add
          ⟨C_b, E_b, fun _ => Nat.le_refl _⟩ (polyBound_mul (polyBound_const 2) pNk)) hp6)
          (polyBound_const 12)))) (polyBound_const 6)
      have hPoly : PolyBound (fun n =>
          (k * (4 * lenWidth n + 8) + n ^ k * (2 * n ^ k + k * (6 * lenWidth n + 12) + 10) + 6) +
          (k * (4 * lenWidth n + 8) + n ^ k *
            ((k * (4 * lenWidth n + 8) + n ^ k * (T_B n + 2 * n ^ k + k * (6 * lenWidth n + 12) + 12) + 6) +
              4 * n ^ k + k * (6 * lenWidth n + 12) + 16) + 6) +
          ((n ^ k + 2) * (k * (8 * lenWidth n + 16) + 12) + 3 * n ^ k + 20)) :=
        polyBound_add (polyBound_add
          (polyBound_add (polyBound_add hp4 (polyBound_mul pNk
            (polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) pNk) hp6) (polyBound_const 10))))
            (polyBound_const 6))
          (polyBound_add (polyBound_add hp4 (polyBound_mul pNk
            (polyBound_add (polyBound_add (polyBound_add hpInner
              (polyBound_mul (polyBound_const 4) pNk)) hp6) (polyBound_const 16)))) (polyBound_const 6)))
          (polyBound_add (polyBound_add (polyBound_mul (polyBound_add pNk (polyBound_const 2))
            (polyBound_add hp8 (polyBound_const 12))) (polyBound_mul (polyBound_const 3) pNk))
            (polyBound_const 20))
      obtain ⟨C, E, hCE⟩ := hPoly
      refine ⟨C, E, fun w hn Sp ρ env s hSp hI => ?_⟩
      have hW := (lt_two_pow_lenWidth hn).1
      have hSpB := fp_space_bounds (n := w.length) (D := max (listMax ar) (fpDeg (.fp k body args))) k
        (by simp only [fpDeg]; omega)
      have hSpBody := fp_sp_mono (show max (listMax (k :: ar)) (fpDeg body) ≤
        max (listMax ar) (fpDeg (FPForm.fp k body args)) by simp only [listMax, fpDeg]; omega) hSp
      let exB := fpExtra false body
      let tot := 1 + m + ar.length + (2 + 2 * k + exB)
      let nT : Fin tot := ⟨0, by omega⟩
      let curT : Fin tot := ⟨1 + m + ar.length, by omega⟩
      let nextT : Fin tot := ⟨1 + m + ar.length + 1, by omega⟩
      let argsT : Fin k → Fin tot := fun i => ⟨1 + (args i).val, by omega⟩
      let uT : Fin k → Fin tot := fun i => ⟨1 + m + ar.length + 2 + i.val, by omega⟩
      let stT : Fin k → Fin tot := fun i => ⟨1 + m + ar.length + 2 + k + i.val, by omega⟩
      let fMap := fpBodyMap m ar.length k 2 (2 + 2 * k) exB (by omega) (by omega)
      let F : Rel w.length k → Rel w.length k :=
        fun R u => evalLFP (WordStruct.ofList w) (.cons R ρ) (appendEnv env u) body
      obtain ⟨st, hst, hLfp⟩ := fpLfpM_runs nT curT nextT argsT uT stT
        (dtmLiftTape fMap (compileFP false body).2.2) w Sp (lenWidth w.length) w.length (T_B w.length)
        hn hW s F (fun i => env (args i))
        (by simp [nT, curT, Fin.ext_iff]; omega) (by simp [nT, nextT, Fin.ext_iff])
        (by simp [curT, nextT, Fin.ext_iff])
        (fun _ => by simp [nT, uT, Fin.ext_iff]; omega) (fun _ => by simp [nT, stT, Fin.ext_iff]; omega)
        (fun _ => by simp [curT, uT, Fin.ext_iff]; omega) (fun _ => by simp [curT, stT, Fin.ext_iff]; omega)
        (fun i => by simp [curT, argsT, Fin.ext_iff]; have := (args i).isLt; omega)
        (fun _ => by simp [nextT, uT, Fin.ext_iff]; omega) (fun _ => by simp [nextT, stT, Fin.ext_iff]; omega)
        (fun i _ => by simp [uT, stT, Fin.ext_iff]; have := i.isLt; omega)
        (fun i _ => by simp [argsT, uT, Fin.ext_iff]; have := (args i).isLt; omega)
        (fun _ _ h => Fin.ext (by simp [uT, Fin.ext_iff] at h; omega))
        (fun _ _ h => Fin.ext (by simp [stT, Fin.ext_iff] at h; omega))
        hI.2.1 (Nat.le_trans hSpB.1 hSp) (Nat.le_trans hSpB.2 hSp)
        hI.2.2.1 (hI.2.2.2.2.2 ⟨0, by simp [fpExtra]; omega⟩)
        (hI.2.2.2.2.2 ⟨1, by simp [fpExtra]; omega⟩)
        (fun i => hI.2.2.2.1 (args i))
        (fun i => by simpa only [uT, Nat.add_assoc] using hI.2.2.2.2.2 ⟨2 + i.val, by simp [fpExtra]; omega⟩)
        (fun i => by simpa only [stT, Nat.add_assoc] using
          hI.2.2.2.2.2 ⟨2 + k + i.val, by simp [fpExtra]; omega⟩)
        (fun R st u hHd hIn hCur hU hOther => by
          have hSubInv := fpBodyInv hn (by omega) (by omega) hI R u hHd hIn hCur hU
            (fun r hr => hOther r (by simp [curT, Fin.ext_iff]; omega) (by simp [nextT, Fin.ext_iff]; omega)
              (fun i => by simp [uT, Fin.ext_iff]; have := i.isLt; omega)
              (fun i => by simp [stT, Fin.ext_iff]; have := i.isLt; omega))
          obtain ⟨stB, hstB, hB⟩ := hBody w hn Sp (.cons R ρ) (appendEnv env u) _ hSpBody hSubInv
          exact ⟨stB, hstB, dtmRuns_liftTape_keep_fp (fpBodyMap_inj _ _ _ _ _ _ _ _)
            (fun r => by rw [hHd r]; exact Nat.zero_le Sp) hB⟩)
      exact ⟨st, Nat.le_trans (by dsimp only [T_B]; exact hst) (hCE w.length), hLfp⟩

/-- Polynomial-space correctness of `compileFP true φ` (`evalPFP`). -/
theorem compileFP_pfp_runs : ∀ {ar : List Nat} {m : Nat} (φ : FPForm ar m)
    (w : List Bool) (hn : 0 < w.length) (Sp : Nat)
    (ρ : RelEnv w.length ar) (env : Fin m → Fin w.length)
    (s : TMState (1 + m + ar.length + fpExtra true φ)),
    (w.length + 1) ^ (max (listMax ar) (fpDeg φ) + 1) + 4 ≤ Sp →
    FPInv hn s (lenWidth w.length) ρ env →
    ∃ steps, dtmRuns (compileFP true φ).2.2 w Sp steps s s (evalPFP (WordStruct.ofList w) ρ env φ)
  | _, _, .tt, _, _, _, _, _, s, _, hI =>
      ⟨0, dtmRuns_const true _ _ s (fun r => by rw [hI.2.1 r]; exact Nat.zero_le _)⟩
  | _, _, .ff, _, _, _, _, _, s, _, hI =>
      ⟨0, dtmRuns_const false _ _ s (fun r => by rw [hI.2.1 r]; exact Nat.zero_le _)⟩
  | ar, m, .input x, w, hn, Sp, _, env, s, hSp, hI => by
      have hW := (lt_two_pow_lenWidth hn).1
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSpW : lenWidth w.length + 1 ≤ Sp := Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSp
      have hne : (⟨1 + x.val, by omega⟩ : Fin (1 + m + ar.length + 1)) ≠ ⟨1 + m + ar.length, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h; have := x.isLt; omega
      obtain ⟨st, _, hR⟩ := dtmReadInputBit_lift hne w Sp (lenWidth w.length) (env x).val s (env x).isLt
        hS hSpW hI.1 (hI.2.1 _) (hI.2.1 _)
        (hI.2.2.2.1 x ▸ valTape_spec (Nat.lt_trans (env x).isLt hW))
        (hI.2.2.2.2.2 ⟨0, by simp [fpExtra]⟩ ▸ blankTape_spec)
      exact ⟨st, hR⟩
  | ar, m, .eq x y, w, hn, Sp, _, env, s, hSp, hI => by
      have hW := (lt_two_pow_lenWidth hn).1
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSpW : lenWidth w.length + 1 ≤ Sp := Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSp
      by_cases hxy : x = y
      · subst hxy; simp only [compileFP, evalPFP]; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        exact ⟨0, by simpa using dtmRuns_const true w Sp s hS⟩
      · simp only [compileFP, evalPFP]; rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
        have hneF : (⟨1 + x.val, by omega⟩ : Fin (1 + m + ar.length + 0)) ≠ ⟨1 + y.val, by omega⟩ :=
          fun h => hxy (Fin.ext (by simp [Fin.ext_iff] at h; omega))
        have hEq := dtmEq_lift hneF w Sp (lenWidth w.length) s _ _ hS hSpW (hI.2.1 _) (hI.2.1 _)
          (hI.2.2.2.1 x ▸ (valTape_spec (Nat.lt_trans (env x).isLt hW)).2)
          (hI.2.2.2.1 y ▸ (valTape_spec (Nat.lt_trans (env y).isLt hW)).2)
        rw [bitsToNat_of_val (Nat.lt_trans (env x).isLt hW),
          bitsToNat_of_val (Nat.lt_trans (env y).isLt hW),
          show decide ((env x).val = (env y).val) = decide (env x = env y) by simp [Fin.ext_iff]] at hEq
        exact ⟨_, hEq⟩
  | ar, m, .lt x y, w, hn, Sp, _, env, s, hSp, hI => by
      have hW := (lt_two_pow_lenWidth hn).1
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSpW : lenWidth w.length + 1 ≤ Sp := Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSp
      by_cases hxy : x = y
      · subst hxy; simp only [compileFP, evalPFP]; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        exact ⟨0, by simpa using dtmRuns_const false w Sp s hS⟩
      · simp only [compileFP, evalPFP]; rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
        have hneF : (⟨1 + x.val, by omega⟩ : Fin (1 + m + ar.length + 0)) ≠ ⟨1 + y.val, by omega⟩ :=
          fun h => hxy (Fin.ext (by simp [Fin.ext_iff] at h; omega))
        have hLt := dtmLt_lift hneF w Sp (lenWidth w.length) s _ _ hS hSpW (hI.2.1 _) (hI.2.1 _)
          (hI.2.2.2.1 x ▸ (valTape_spec (Nat.lt_trans (env x).isLt hW)).2)
          (hI.2.2.2.1 y ▸ (valTape_spec (Nat.lt_trans (env y).isLt hW)).2)
        rw [bitsToNat_of_val (Nat.lt_trans (env x).isLt hW),
          bitsToNat_of_val (Nat.lt_trans (env y).isLt hW)] at hLt
        exact ⟨_, hLt⟩
  | ar, m, .rel j args, w, hn, Sp, ρ, env, s, hSp, hI => by
      have hW := (lt_two_pow_lenWidth hn).1
      have hSpB := fp_space_bounds (n := w.length) (D := max (listMax ar) (fpDeg (.rel j args))) ar[j.val]
        (Nat.le_trans (list_getElem_le_listMax j) (Nat.le_max_left _ _))
      obtain ⟨st, _, hLk⟩ := fpLookupM_runs ⟨0, by omega⟩ ⟨1 + m + j.val, by omega⟩
        (fun i => ⟨1 + (args i).val, by omega⟩) (fun i => ⟨1 + m + ar.length + i.val, by simp [fpExtra]⟩)
        w Sp (lenWidth w.length) w.length hn hW s (ρ.get j) (fun i => env (args i))
        (by simp [Fin.ext_iff]; omega) (fun _ => by simp [Fin.ext_iff]; omega)
        (fun _ => by simp [Fin.ext_iff]; have := j.isLt; omega)
        (fun i => by simp [Fin.ext_iff]; have := (args i).isLt; omega)
        (fun i _ => by simp [Fin.ext_iff]; have := (args i).isLt; omega)
        (fun _ _ h => Fin.ext (by simp [Fin.ext_iff] at h; omega))
        hI.2.1 (Nat.le_trans hSpB.1 hSp) (Nat.le_trans hSpB.2 hSp)
        hI.2.2.1 (hI.2.2.2.2.1 j) (fun i => hI.2.2.2.1 (args i)) (fun i => hI.2.2.2.2.2 i)
      exact ⟨st, hLk⟩
  | _, _, .not φ, w, hn, Sp, ρ, env, s, hSp, hI => by
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      obtain ⟨_, hR⟩ := compileFP_pfp_runs φ w hn Sp ρ env s hSp hI
      exact ⟨_, dtmRuns_neg hS hR⟩
  | ar, m, .and φ ψ, w, hn, Sp, ρ, env, s, hSp, hI => by
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSp1 := fp_sp_mono (show max (listMax ar) (fpDeg φ) ≤ max (listMax ar) (fpDeg (φ.and ψ)) by
        simp only [fpDeg]; omega) hSp
      have hSp2 := fp_sp_mono (show max (listMax ar) (fpDeg ψ) ≤ max (listMax ar) (fpDeg (φ.and ψ)) by
        simp only [fpDeg]; omega) hSp
      obtain ⟨_, hR1⟩ := compileFP_pfp_runs φ w hn Sp ρ env
        (s.restrict (fun i => ⟨i.val, by simp [fpExtra]; omega⟩)) hSp1
        (fpWidenInv hn (Nat.le_max_left _ _) hI)
      have hW1 := dtmRuns_widen_keep (by simp [fpExtra]; omega) hS hR1
      cases hb1 : evalPFP (WordStruct.ofList w) ρ env φ with
      | false =>
        rw [hb1] at hW1; simp only [evalPFP, hb1, Bool.false_and]
        exact ⟨_, dtmRuns_ite hW1 (dtmRuns_const false w Sp s hS)⟩
      | true =>
        rw [hb1] at hW1; simp only [evalPFP, hb1, Bool.true_and]
        obtain ⟨_, hR2⟩ := compileFP_pfp_runs ψ w hn Sp ρ env
          (s.restrict (fun i => ⟨i.val, by simp [fpExtra]; omega⟩)) hSp2
          (fpWidenInv hn (Nat.le_max_right _ _) hI)
        exact ⟨_, dtmRuns_ite hW1 (dtmRuns_widen_keep (by simp [fpExtra]; omega) hS hR2)⟩
  | ar, m, .or φ ψ, w, hn, Sp, ρ, env, s, hSp, hI => by
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSp1 := fp_sp_mono (show max (listMax ar) (fpDeg φ) ≤ max (listMax ar) (fpDeg (φ.or ψ)) by
        simp only [fpDeg]; omega) hSp
      have hSp2 := fp_sp_mono (show max (listMax ar) (fpDeg ψ) ≤ max (listMax ar) (fpDeg (φ.or ψ)) by
        simp only [fpDeg]; omega) hSp
      obtain ⟨_, hR1⟩ := compileFP_pfp_runs φ w hn Sp ρ env
        (s.restrict (fun i => ⟨i.val, by simp [fpExtra]; omega⟩)) hSp1
        (fpWidenInv hn (Nat.le_max_left _ _) hI)
      have hW1 := dtmRuns_widen_keep (by simp [fpExtra]; omega) hS hR1
      cases hb1 : evalPFP (WordStruct.ofList w) ρ env φ with
      | true =>
        rw [hb1] at hW1; simp only [evalPFP, hb1, Bool.true_or]
        exact ⟨_, dtmRuns_ite hW1 (dtmRuns_const true w Sp s hS)⟩
      | false =>
        rw [hb1] at hW1; simp only [evalPFP, hb1, Bool.false_or]
        obtain ⟨_, hR2⟩ := compileFP_pfp_runs ψ w hn Sp ρ env
          (s.restrict (fun i => ⟨i.val, by simp [fpExtra]; omega⟩)) hSp2
          (fpWidenInv hn (Nat.le_max_right _ _) hI)
        exact ⟨_, dtmRuns_ite hW1 (dtmRuns_widen_keep (by simp [fpExtra]; omega) hS hR2)⟩
  | ar, m, .ex φ, w, hn, Sp, ρ, env, s, hSp, hI => by
      have hW := (lt_two_pow_lenWidth hn).1
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSpW : lenWidth w.length + 1 ≤ Sp := Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSp
      let nT : Fin (1 + m + ar.length + (1 + fpExtra true φ)) := ⟨0, by omega⟩
      let vT : Fin 1 → Fin (1 + m + ar.length + (1 + fpExtra true φ)) := fun _ => ⟨1 + m + ar.length, by omega⟩
      obtain ⟨_, hEx⟩ := dtmTupleExists_runs nT vT
        (dtmLiftTape (fpExMap m ar.length (fpExtra true φ)) (compileFP true φ).2.2)
        w Sp (lenWidth w.length) w.length s hn
        (fun u : Tuple w.length 1 => evalPFP (WordStruct.ofList w) ρ (snocEnv env (u 0)) φ)
        hW (fun _ => by simp [nT, vT, Fin.ext_iff]; omega) (fin1_inj_fp vT) hS hSpW
        (hI.2.1 nT) (hI.2.2.1 ▸ valTape_spec hW)
        (fun _ => ⟨hI.2.1 _, hI.2.2.2.2.2 ⟨0, by simp [fpExtra]; omega⟩⟩)
        (fun u => by
          obtain ⟨_, hB⟩ := compileFP_pfp_runs φ w hn Sp ρ (snocEnv env (u 0)) _ hSp (fpExInv hn hI u)
          exact ⟨_, dtmRuns_liftTape_keep_fp (fpExMap_inj m ar.length (fpExtra true φ)) hS hB⟩)
      have hEq : tupleAny w.length 1 (fun u => evalPFP (WordStruct.ofList w) ρ (snocEnv env (u 0)) φ) =
          evalPFP (WordStruct.ofList w) ρ env (.ex φ) := by
        apply Bool.eq_iff_iff.mpr; simp only [tupleAny_eq_true, evalPFP, finAny_eq_true]
        exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu⟩, fun ⟨v, hv⟩ => ⟨fun _ => v, hv⟩⟩
      rw [hEq] at hEx; exact ⟨_, hEx⟩
  | ar, m, .all φ, w, hn, Sp, ρ, env, s, hSp, hI => by
      have hW := (lt_two_pow_lenWidth hn).1
      have hS : ∀ r, s.workHead r ≤ Sp := fun r => by rw [hI.2.1 r]; exact Nat.zero_le Sp
      have hSpW : lenWidth w.length + 1 ≤ Sp := Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSp
      let nT : Fin (1 + m + ar.length + (1 + fpExtra true φ)) := ⟨0, by omega⟩
      let vT : Fin 1 → Fin (1 + m + ar.length + (1 + fpExtra true φ)) := fun _ => ⟨1 + m + ar.length, by omega⟩
      obtain ⟨_, hEx⟩ := dtmTupleExists_runs nT vT
        (dtmNeg (dtmLiftTape (fpExMap m ar.length (fpExtra true φ)) (compileFP true φ).2.2))
        w Sp (lenWidth w.length) w.length s hn
        (fun u : Tuple w.length 1 => !(evalPFP (WordStruct.ofList w) ρ (snocEnv env (u 0)) φ))
        hW (fun _ => by simp [nT, vT, Fin.ext_iff]; omega) (fin1_inj_fp vT) hS hSpW
        (hI.2.1 nT) (hI.2.2.1 ▸ valTape_spec hW)
        (fun _ => ⟨hI.2.1 _, hI.2.2.2.2.2 ⟨0, by simp [fpExtra]; omega⟩⟩)
        (fun u => by
          obtain ⟨_, hB⟩ := compileFP_pfp_runs φ w hn Sp ρ (snocEnv env (u 0)) _ hSp (fpExInv hn hI u)
          exact ⟨_, dtmRuns_neg hS (dtmRuns_liftTape_keep_fp (fpExMap_inj m ar.length (fpExtra true φ)) hS hB)⟩)
      have hNeg := dtmRuns_neg hS hEx
      rw [tupleAny_not_eq_finAll (fun v => evalPFP (WordStruct.ofList w) ρ (snocEnv env v) φ)] at hNeg
      exact ⟨_, hNeg⟩
  | ar, m, .fp k body args, w, hn, Sp, ρ, env, s, hSp, hI => by
      have hW := (lt_two_pow_lenWidth hn).1
      have hSpB := fp_space_bounds (n := w.length) (D := max (listMax ar) (fpDeg (.fp k body args))) k
        (by simp only [fpDeg]; omega)
      have hSpBody := fp_sp_mono (show max (listMax (k :: ar)) (fpDeg body) ≤
        max (listMax ar) (fpDeg (FPForm.fp k body args)) by simp only [listMax, fpDeg]; omega) hSp
      let exB := fpExtra true body
      let tot := 1 + m + ar.length + (3 + k + exB)
      let nT : Fin tot := ⟨0, by omega⟩
      let curT : Fin tot := ⟨1 + m + ar.length, by omega⟩
      let nextT : Fin tot := ⟨1 + m + ar.length + 1, by omega⟩
      let cntT : Fin tot := ⟨1 + m + ar.length + 2, by omega⟩
      let argsT : Fin k → Fin tot := fun i => ⟨1 + (args i).val, by omega⟩
      let uT : Fin k → Fin tot := fun i => ⟨1 + m + ar.length + 3 + i.val, by omega⟩
      let fMap := fpBodyMap m ar.length k 3 (3 + k) exB (by omega) (by omega)
      let F : Rel w.length k → Rel w.length k :=
        fun R u => evalPFP (WordStruct.ofList w) (.cons R ρ) (appendEnv env u) body
      exact fpPfpM_runs nT curT nextT cntT argsT uT
        (dtmLiftTape fMap (compileFP true body).2.2) w Sp (lenWidth w.length) w.length hn hW s F
        (fun i => env (args i))
        (by simp [nT, curT, Fin.ext_iff]; omega) (by simp [nT, nextT, Fin.ext_iff])
        (by simp [nT, cntT, Fin.ext_iff]) (by simp [curT, nextT, Fin.ext_iff])
        (by simp [curT, cntT, Fin.ext_iff]) (by simp [nextT, cntT, Fin.ext_iff])
        (fun _ => by simp [nT, uT, Fin.ext_iff]; omega) (fun _ => by simp [curT, uT, Fin.ext_iff]; omega)
        (fun i => by simp [curT, argsT, Fin.ext_iff]; have := (args i).isLt; omega)
        (fun _ => by simp [nextT, uT, Fin.ext_iff]; omega)
        (fun i => by simp [nextT, argsT, Fin.ext_iff]; have := (args i).isLt; omega)
        (fun _ => by simp [cntT, uT, Fin.ext_iff]; omega)
        (fun i => by simp [cntT, argsT, Fin.ext_iff]; have := (args i).isLt; omega)
        (fun i _ => by simp [argsT, uT, Fin.ext_iff]; have := (args i).isLt; omega)
        (fun _ _ h => Fin.ext (by simp [uT, Fin.ext_iff] at h; omega))
        hI.2.1 (Nat.le_trans hSpB.1 hSp) (Nat.le_trans hSpB.2 hSp)
        hI.2.2.1 (hI.2.2.2.2.2 ⟨0, by simp [fpExtra]; omega⟩)
        (hI.2.2.2.2.2 ⟨1, by simp [fpExtra]; omega⟩)
        (hI.2.2.2.2.2 ⟨2, by simp [fpExtra]; omega⟩)
        (fun i => hI.2.2.2.1 (args i))
        (fun i => by simpa only [uT, Nat.add_assoc] using hI.2.2.2.2.2 ⟨3 + i.val, by simp [fpExtra]; omega⟩)
        (fun R st u hHd hIn hCur hU hOther => by
          have hSubInv := fpBodyInv hn (by omega) (by omega) hI R u hHd hIn hCur hU
            (fun r hr => hOther r (by simp [curT, Fin.ext_iff]; omega) (by simp [nextT, Fin.ext_iff]; omega)
              (by simp [cntT, Fin.ext_iff]; omega) (fun i => by simp [uT, Fin.ext_iff]; have := i.isLt; omega))
          obtain ⟨_, hB⟩ := compileFP_pfp_runs body w hn Sp (.cons R ρ) (appendEnv env u) _ hSpBody hSubInv
          exact ⟨_, dtmRuns_liftTape_keep_fp (fpBodyMap_inj _ _ _ _ _ _ _ _)
            (fun r => by rw [hHd r]; exact Nat.zero_le Sp) hB⟩)

/-- **`FO(LFP) ⊆ P` (Immerman 1987, Data-Complexity Upper Bound):** every positive `FO(LFP)`
sentence is decided by a polynomial-time deterministic multi-tape Turing machine. -/
theorem imm87_folfp_subset_P {L : Lang} (h : InFOLFP L) : InP L := by
  obtain ⟨φ, _, hφ⟩ := h
  obtain ⟨Cφ, Eφ, hRuns⟩ := compileFP_lfp_runs φ
  let D := fpDeg φ
  let M_core := dtmSeq (dtmLift1 ⟨0, by omega⟩ dtmComputeLen) (compileFP false φ).2.2
  let M := dtmGuardEmpty (evalLFP (WordStruct.ofList []) .nil Fin.elim0 φ) M_core
  let hQ : FinStates _ := finGuardEmpty (finSeq finComputeLen (compileFP false φ).2.1)
  have hPoly : PolyBound (fun n =>
      max ((n + 1) ^ (D + 1) + 4) (4 * (n + 1) * (lenWidth n + 3) + (Cφ * (n + 1) ^ Eφ + Cφ) + 12)) := by
    have h1 : PolyBound (fun n => (n + 1) ^ (D + 1) + 4) :=
      polyBound_add (polyBound_pow (D + 1)) (polyBound_const 4)
    have h2 : PolyBound (fun n => 4 * (n + 1) * (lenWidth n + 3) + (Cφ * (n + 1) ^ Eφ + Cφ) + 12) :=
      polyBound_add (polyBound_add
        (polyBound_mul (polyBound_mul (polyBound_const 4) (polyBound_mono (fun _ => by simp) (polyBound_pow 1)))
          (polyBound_add polyBound_lenWidth (polyBound_const 3)))
        ⟨Cφ, Eφ, fun _ => Nat.le_refl _⟩) (polyBound_const 12)
    exact polyBound_mono (fun n => Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩)
      (polyBound_add h1 h2)
  obtain ⟨C, E, hCE⟩ := hPoly
  let tot := 1 + 0 + ([] : List Nat).length + fpExtra false φ
  refine ⟨_, hQ, tot, M, C + 12, E, fun w => ?_⟩
  let Sp := (C + 12) * (w.length + 1) ^ E + (C + 12)
  have hBound := hCE w.length
  have hSpGeo : (w.length + 1) ^ (D + 1) + 4 ≤ Sp := by
    have hle1 : (w.length + 1) ^ (D + 1) + 4 ≤ C * (w.length + 1) ^ E + C :=
      Nat.le_trans (Nat.le_max_left _ _) hBound
    have hle2 : C * (w.length + 1) ^ E + C ≤ Sp := by
      dsimp only [Sp]; have := Nat.mul_le_mul_right ((w.length + 1) ^ E) (show C ≤ C + 12 by omega); omega
    exact Nat.le_trans hle1 hle2
  have hSpTime : 4 * (w.length + 1) * (lenWidth w.length + 3) +
      (Cφ * (w.length + 1) ^ Eφ + Cφ) + 12 ≤ Sp := by
    have hle1 : 4 * (w.length + 1) * (lenWidth w.length + 3) +
        (Cφ * (w.length + 1) ^ Eφ + Cφ) + 12 ≤ C * (w.length + 1) ^ E + C :=
      Nat.le_trans (Nat.le_max_right _ _) hBound
    have hle2 : C * (w.length + 1) ^ E + C ≤ Sp := by
      dsimp only [Sp]; have := Nat.mul_le_mul_right ((w.length + 1) ^ E) (show C ≤ C + 12 by omega); omega
    exact Nat.le_trans hle1 hle2
  cases hw : w with
  | nil =>
    have hS0 : ∀ j, (initTMState tot).workHead j ≤ Sp := fun _ => Nat.zero_le _
    have hr := dtmInRight_runs ([] : List Bool) Sp (initTMState tot) hS0
    let s1 : TMState tot := TMState.mk 1 (initTMState tot).workHead (initTMState tot).workTape
    have hr' : dtmRuns (dtmInRight tot) [] Sp 1 (initTMState tot) s1 true := by
      simpa [s1, moveInHead, initTMState] using hr
    have hcond : dtmRuns (dtmInNotEos tot) [] Sp 0 s1 s1 false :=
      ⟨(), .halt hS0 (by simp [dtmInNotEos, TMState.withState, s1, readInput])⟩
    have hrun : dtmRuns M [] Sp (1 + 1 + (0 + 1 + 0)) (initTMState tot) s1
        (evalLFP (WordStruct.ofList []) .nil Fin.elim0 φ) :=
      dtmRuns_seq hr' (dtmRuns_ite hcond
        (dtmRuns_const (evalLFP (WordStruct.ofList []) .nil Fin.elim0 φ) [] Sp s1 hS0))
    rw [hφ []] at hrun
    obtain ⟨qEnd, hExec⟩ := hrun
    dsimp only [Sp] at hExec; rw [hw] at hExec
    exact ⟨_, s1.withState qEnd, by omega, hExec⟩
  | cons a as =>
    have hn : 0 < (a :: as).length := by simp
    have hS0 : ∀ j, (initTMState tot).workHead j ≤ Sp := fun _ => Nat.zero_le _
    have hSpW : lenWidth (a :: as).length + 1 ≤ Sp :=
      Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 (by simpa [hw] using hSpGeo)
    obtain ⟨stL, hstL, tN, htN, hLen⟩ := dtmComputeLen_lift ⟨0, by omega⟩ (a :: as) Sp
      (initTMState tot) hn hS0 hSpW rfl rfl blankTape_spec
    have hInv : FPInv hn ((initTMState tot).setTape ⟨0, by omega⟩ tN) (lenWidth (a :: as).length)
        .nil Fin.elim0 :=
      ⟨rfl, fun _ => rfl, by simp [TMState.setTape, tapeVal_eq htN],
        fun i => i.elim0, fun j => j.elim0,
        fun e => by simp [TMState.setTape, initTMState]; rfl⟩
    have hSp' : ((a :: as).length + 1) ^ (max (listMax []) (fpDeg φ) + 1) + 4 ≤ Sp := by
      simpa [listMax, D, hw] using hSpGeo
    obtain ⟨stE, hstE, hEval⟩ := hRuns (a :: as) hn Sp .nil Fin.elim0 _ hSp' hInv
    rw [hφ (a :: as)] at hEval
    have hCore := dtmRuns_seq hLen hEval
    have hr := dtmInRight_runs (a :: as) Sp (initTMState tot) hS0
    let s1 : TMState tot := TMState.mk 1 (initTMState tot).workHead (initTMState tot).workTape
    have hr' : dtmRuns (dtmInRight tot) (a :: as) Sp 1 (initTMState tot) s1 true := by
      simpa [s1, moveInHead, initTMState] using hr
    have hcond : dtmRuns (dtmInNotEos tot) (a :: as) Sp 0 s1 s1 true :=
      ⟨(), .halt hS0 (by simp [dtmInNotEos, TMState.withState, s1, readInput])⟩
    have hrew := dtmRewindIn_runs (a :: as) Sp s1 hS0
    have hFull : dtmRuns M (a :: as) Sp (1 + 1 + (0 + 1 + (1 + 1 + (stL + 1 + stE))))
        (initTMState tot) ((initTMState tot).setTape ⟨0, by omega⟩ tN) (L (a :: as)) :=
      dtmRuns_seq hr' (dtmRuns_ite hcond (dtmRuns_seq hrew hCore))
    obtain ⟨qEnd, hExec⟩ := hFull
    dsimp only [Sp] at hExec; rw [hw] at hExec
    have hStepLe : 1 + 1 + (0 + 1 + (1 + 1 + (stL + 1 + stE))) ≤
        (C + 12) * ((a :: as).length + 1) ^ E + (C + 12) := by
      dsimp only [Sp] at hSpTime; rw [hw] at hSpTime; omega
    exact ⟨_, _, hStepLe, hExec⟩

/-- **`FO(PFP) ⊆ PSPACE` (Immerman 1987, Data-Complexity Upper Bound):** every `FO(PFP)` sentence
is decided by a polynomial-space deterministic multi-tape Turing machine. -/
theorem imm87_fopfp_subset_PSPACE {L : Lang} (h : InFOPFP L) : InPSPACE L := by
  obtain ⟨φ, hφ⟩ := h
  let D := fpDeg φ
  let tot := 1 + 0 + ([] : List Nat).length + fpExtra true φ
  let M_core := dtmSeq (dtmLift1 ⟨0, by omega⟩ dtmComputeLen) (compileFP true φ).2.2
  let M := dtmGuardEmpty (evalPFP (WordStruct.ofList []) .nil Fin.elim0 φ) M_core
  let hQ : FinStates _ := finGuardEmpty (finSeq finComputeLen (compileFP true φ).2.1)
  refine ⟨_, hQ, tot, M, 4, D + 1, fun w => ?_⟩
  let Sp := 4 * (w.length + 1) ^ (D + 1) + 4
  have hSpGeo : (w.length + 1) ^ (D + 1) + 4 ≤ Sp := by
    dsimp only [Sp]; have := Nat.one_le_pow (D + 1) (w.length + 1) (Nat.succ_pos _); omega
  obtain ⟨st, sEnd, hRun⟩ := dtmGuardEmpty_spec (evalPFP (WordStruct.ofList []) .nil Fin.elim0 φ)
    w Sp (L w)
    (fun h0 => by
      have hw : w = [] := List.eq_nil_of_length_eq_zero h0
      rw [hw, hφ []])
    (fun hn => by
      have hS0 : ∀ j, (initTMState tot).workHead j ≤ Sp := fun _ => Nat.zero_le _
      have hSpW : lenWidth w.length + 1 ≤ Sp :=
        Nat.le_trans (fp_space_bounds 0 (Nat.zero_le _)).1 hSpGeo
      obtain ⟨_, _, tN, htN, hLen⟩ := dtmComputeLen_lift ⟨0, by omega⟩ w Sp
        (initTMState tot) hn hS0 hSpW rfl rfl blankTape_spec
      have hInv : FPInv hn ((initTMState tot).setTape ⟨0, by omega⟩ tN) (lenWidth w.length)
          .nil Fin.elim0 :=
        ⟨rfl, fun _ => rfl, by simp [TMState.setTape, tapeVal_eq htN],
          fun i => i.elim0, fun j => j.elim0,
          fun e => by simp [TMState.setTape, initTMState]; rfl⟩
      have hSp' : (w.length + 1) ^ (max (listMax []) (fpDeg φ) + 1) + 4 ≤ Sp := by
        simpa [listMax, D] using hSpGeo
      obtain ⟨_, hEval⟩ := compileFP_pfp_runs φ w hn Sp .nil Fin.elim0 _ hSp' hInv
      rw [hφ w] at hEval
      exact ⟨_, _, dtmRuns_seq hLen hEval⟩)
  obtain ⟨qEnd, hExec⟩ := hRun
  exact ⟨st, sEnd.withState qEnd, hExec⟩

/-! ## Section 3: Machine-to-Logic Capture Theorems (`L=FO(DTC)`, `NL=FO(TC)`, `P=FO(LFP)`, `PSPACE=FO(PFP)`) -/

/-! ### Section 3.1: Shared `FO(<)` Turing-Machine Primitives -/

/-- `FO(<)` formula asserting `lexIdx a ≤ lexIdx b` on `d`-tuples. -/
def foTupleLe {m : Nat} (d : Nat) (a b : Fin d → Fin m) : FOForm m :=
  .or (foTupleLt d a b) (foTupleEq d a b)

/-- Semantics of `foTupleLe`: holds iff `lexIdx (fun i => env (a i)) ≤ lexIdx (fun i => env (b i))`. -/
theorem evalFO_foTupleLe {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) (d : Nat)
    (a b : Fin d → Fin m) :
    evalFO S env (foTupleLe d a b) = true ↔
      lexIdx (fun i => env (a i)) ≤ lexIdx (fun i => env (b i)) := by
  simp only [foTupleLe, evalFO, Bool.or_eq_true, evalFO_foTupleLt, evalFO_foTupleEq]
  constructor
  · rintro (hlt | heq)
    · exact Nat.le_of_lt hlt
    · rw [heq]; exact Nat.le_refl _
  · intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (lexIdx_injective heq)

/-- `FO(<)` formula asserting that a `d`-tuple (`d ≥ 1`) encodes the single element `x` (`lexIdx a = x`). -/
def foTupleIsSingle {m : Nat} : ∀ (d : Nat), (Fin d → Fin m) → Fin m → FOForm m
  | 0, _, _ => .ff
  | d + 1, a, x => .and (.eq (a ⟨0, Nat.zero_lt_succ d⟩) x) (foTupleZero d (fun i => a i.succ))

/-- Semantics of `foTupleIsSingle`: for `1 ≤ d`, holds iff `lexIdx a = (env x).val`. -/
theorem evalFO_foTupleIsSingle {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (d : Nat) (_hd : 1 ≤ d) (a : Fin d → Fin m) (x : Fin m),
      evalFO S env (foTupleIsSingle d a x) = true ↔ lexIdx (fun i => env (a i)) = (env x).val
  | 0, hd, _, _ => absurd hd (by omega)
  | d + 1, _, a, x => by
    simp only [foTupleIsSingle, evalFO, Bool.and_eq_true, decide_eq_true_eq, evalFO_foTupleZero, lexIdx]
    constructor
    · rintro ⟨h0, hz⟩; rw [h0, hz]; simp
    · intro h
      have hx := (env x).isLt
      have ha0 := (env (a ⟨0, Nat.zero_lt_succ d⟩)).isLt
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
      have hz : lexIdx (fun i => env (a i.succ)) = 0 := by
        cases htail : lexIdx (fun i => env (a i.succ)) with
        | zero => rfl
        | succ t =>
          have : n ≤ n * (t + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos t)
          rw [htail] at h; omega
      rw [hz, Nat.mul_zero, Nat.add_zero] at h
      exact ⟨Fin.ext h, hz⟩

/-- `FO(<)` formula asserting that a `d`-tuple (`d ≥ 2`) encodes `n + 1` in base `n` (when `2 ≤ n`). -/
def foTupleIsNPlus1 {m : Nat} : ∀ (d : Nat), (Fin d → Fin m) → FOForm m
  | 0, _ => .ff
  | 1, _ => .ff
  | d + 2, a =>
    .and (foIsConst 1 (a ⟨0, by omega⟩))
      (.and (foIsConst 1 (a ⟨1, by omega⟩)) (foTupleZero d (fun i => a ⟨i.val + 2, by omega⟩)))

/-- Semantics of `foTupleIsNPlus1`: for `2 ≤ n` and `2 ≤ d`, holds iff `lexIdx a = n + 1`. -/
theorem evalFO_foTupleIsNPlus1 {n m : Nat} (hn : 2 ≤ n) (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (d : Nat) (_hd : 2 ≤ d) (a : Fin d → Fin m),
      evalFO S env (foTupleIsNPlus1 d a) = true ↔ lexIdx (fun i => env (a i)) = n + 1
  | 0, hd, _ => absurd hd (by omega)
  | 1, hd, _ => absurd hd (by omega)
  | d + 2, _, a => by
    simp only [foTupleIsNPlus1, evalFO, Bool.and_eq_true, evalFO_foIsConst, evalFO_foTupleZero, lexIdx]
    have hsucc : (fun i : Fin d => env (a ⟨i.val + 2, by omega⟩)) =
        (fun i : Fin d => env (a i.succ.succ)) := rfl
    have h1eq : (⟨1, by omega⟩ : Fin (d + 2)) = (⟨0, Nat.zero_lt_succ _⟩ : Fin (d + 1)).succ := rfl
    rw [hsucc]
    constructor
    · rintro ⟨h0, h1, hz⟩; rw [h1eq] at h1; rw [h0, h1, hz]; omega
    · intro h
      have ha0 := (env (a ⟨0, by omega⟩)).isLt
      have ha1 := (env (a ⟨1, by omega⟩)).isLt
      have hmod := congrArg (· % n) h
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0,
        show n + 1 = 1 + n * 1 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
      have hq : (env (a (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succ)).val +
          n * lexIdx (fun i => env (a i.succ.succ)) = 1 := by
        have hmul : n * ((env (a (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succ)).val +
            n * lexIdx (fun i => env (a i.succ.succ))) = n := by
          have : 1 + n * ((env (a (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succ)).val +
              n * lexIdx (fun i => env (a i.succ.succ))) = 1 + n := by
            calc 1 + n * ((env (a (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succ)).val +
                    n * lexIdx (fun i => env (a i.succ.succ)))
                = (env (a ⟨0, by omega⟩)).val +
                    n * ((env (a (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succ)).val +
                    n * lexIdx (fun i => env (a i.succ.succ))) := by rw [hmod]
              _ = n + 1 := h
              _ = 1 + n := Nat.add_comm n 1
          exact Nat.add_left_cancel this
        exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le (by decide) hn) (by rw [Nat.mul_one]; exact hmul)
      have hz : lexIdx (fun i => env (a i.succ.succ)) = 0 := by
        cases ht : lexIdx (fun i => env (a i.succ.succ)) with
        | zero => rfl
        | succ t =>
          have : n ≤ n * (t + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos t)
          rw [ht] at hq; omega
      exact ⟨hmod, by rw [h1eq]; rw [hz] at hq; omega, hz⟩

private def foInRangeHelper {m : Nat} (d : Nat) (a : Fin d → Fin m) : FOForm (m + 1) :=
  foExistsK d (.and
    (foTupleIsSingle d (fun i => Fin.natAdd (m + 1) i) (Fin.castAdd d (Fin.last m)))
    (foTupleSucc d (fun i => Fin.natAdd (m + 1) i) (fun i => Fin.castAdd d (a i).castSucc)))

private theorem evalFO_foInRangeHelper {n m d : Nat} (hn : 0 < n) (hd : 1 ≤ d) (S : WordStruct n)
    (env : Fin m → Fin n) (a : Fin d → Fin m) (x : Fin n) :
    evalFO S (snocEnv env x) (foInRangeHelper d a) = true ↔
      lexIdx (fun i => env (a i)) = x.val + 1 := by
  simp only [foInRangeHelper, evalFO_foExistsK, tupleAny_eq_true, evalFO, Bool.and_eq_true,
    evalFO_foTupleIsSingle S _ d hd, evalFO_foTupleSucc, appendEnv_natAdd, appendEnv_castAdd,
    snocEnv_last, snocEnv_castSucc]
  constructor
  · rintro ⟨u, hu, hs⟩; rw [hu] at hs; exact hs
  · intro h
    have hxlt : x.val < n ^ d := by
      have : n ≤ n ^ d := by
        have := Nat.pow_le_pow_right hn hd; simpa using this
      exact Nat.lt_of_lt_of_le x.isLt this
    exact ⟨ofLexIdx n hn d x.val, lexIdx_ofLexIdx hn hxlt, by rw [lexIdx_ofLexIdx hn hxlt, h]⟩

/-- `FO(<)` formula asserting that the read-only input tape at position `lexIdx a` contains `sym`. -/
def foReadInput {m : Nat} (d : Nat) (a : Fin d → Fin m) : InputSym → FOForm m
  | .bos => foTupleZero d a
  | .bit b =>
    .ex (.and (foInRangeHelper d a) (if b then .input (Fin.last m) else .not (.input (Fin.last m))))
  | .eos => .and (.not (foTupleZero d a)) (.not (.ex (foInRangeHelper d a)))

/-- Semantics of `foReadInput`: holds iff `readInput w (lexIdx a) = sym` (when `0 < w.length`, `1 ≤ d`). -/
theorem evalFO_foReadInput {m d : Nat} (w : List Bool) (hn : 0 < w.length) (hd : 1 ≤ d)
    (env : Fin m → Fin w.length) (a : Fin d → Fin m) (sym : InputSym) :
    evalFO (WordStruct.ofList w) env (foReadInput d a sym) = true ↔
      readInput w (lexIdx (fun i => env (a i))) = sym := by
  cases sym with
  | bos =>
    simp only [foReadInput, evalFO_foTupleZero]
    cases hp : lexIdx (fun i => env (a i)) with
    | zero => simp [readInput]
    | succ k => simp [readInput]; split <;> simp
  | bit b =>
    simp only [foReadInput, evalFO, finAny_eq_true, Bool.and_eq_true,
      evalFO_foInRangeHelper hn hd]
    cases hp : lexIdx (fun i => env (a i)) with
    | zero =>
      simp only [readInput]
      constructor
      · rintro ⟨x, hx, _⟩; omega
      · intro h; cases h
    | succ k =>
      simp only [readInput]
      by_cases hk : k < w.length
      · simp only [hk, ↓reduceDIte]
        constructor
        · rintro ⟨x, hx, hb⟩
          have hxk : x = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          subst hxk
          cases b <;> simp [evalFO, WordStruct.ofList, snocEnv_last] at hb ⊢ <;> exact hb
        · intro h; cases h
          refine ⟨⟨k, hk⟩, rfl, ?_⟩
          cases hwk : w[k]'hk <;> simp [evalFO, WordStruct.ofList, snocEnv_last, hwk]
      · simp only [hk, ↓reduceDIte]
        constructor
        · rintro ⟨x, hx, _⟩; have := x.isLt; omega
        · intro h; cases h
  | eos =>
    simp only [foReadInput, evalFO, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      evalFO_foTupleZero, finAny_eq_true, evalFO_foInRangeHelper hn hd]
    cases hp : lexIdx (fun i => env (a i)) with
    | zero => simp [readInput]
    | succ k =>
      simp only [readInput, Nat.add_one_ne_zero, not_false_eq_true, true_and]
      by_cases hk : k < w.length
      · simp only [hk, ↓reduceDIte]
        constructor
        · intro h; exfalso; exact h ⟨⟨k, hk⟩, rfl⟩
        · intro h; cases h
      · simp only [hk, ↓reduceDIte]
        constructor
        · intro _; trivial
        · intro _ ⟨x, hx⟩; have := x.isLt; omega

/-- `FO(<)` formula asserting `lexIdx b = moveInHead n (lexIdx a) dir`. -/
def foMoveInHead {m : Nat} (d : Nat) (dir : Dir) (a b : Fin d → Fin m) : FOForm m :=
  match dir with
  | .stay => foTupleEq d a b
  | .left => .or (.and (foTupleZero d a) (foTupleZero d b)) (foTupleSucc d b a)
  | .right =>
    .or (.and (.not (foReadInput d a .eos)) (foTupleSucc d a b))
      (.and (foReadInput d a .eos) (foTupleEq d a b))

/-- Semantics of `foMoveInHead`: holds iff `lexIdx b = moveInHead w.length (lexIdx a) dir`. -/
theorem evalFO_foMoveInHead {m d : Nat} (w : List Bool) (hn : 0 < w.length) (hd : 1 ≤ d)
    (env : Fin m → Fin w.length) (dir : Dir) (a b : Fin d → Fin m) :
    evalFO (WordStruct.ofList w) env (foMoveInHead d dir a b) = true ↔
      lexIdx (fun i => env (b i)) = moveInHead w.length (lexIdx (fun i => env (a i))) dir := by
  cases dir with
  | stay =>
    simp only [foMoveInHead, evalFO_foTupleEq, moveInHead]
    exact ⟨fun h => by rw [h], fun h => lexIdx_injective h.symm⟩
  | left =>
    simp only [foMoveInHead, evalFO, Bool.or_eq_true, Bool.and_eq_true,
      evalFO_foTupleZero, evalFO_foTupleSucc, moveInHead]
    omega
  | right =>
    simp only [foMoveInHead, evalFO, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      evalFO_foTupleSucc, evalFO_foTupleEq, moveInHead]
    have heos : evalFO (WordStruct.ofList w) env (foReadInput d a .eos) = true ↔
        w.length < lexIdx (fun i => env (a i)) := by
      rw [evalFO_foReadInput w hn hd]
      cases hp : lexIdx (fun i => env (a i)) with
      | zero => simp [readInput]
      | succ k =>
        simp only [readInput]
        by_cases hk : k < w.length <;> simp [hk] <;> omega
    by_cases hle : lexIdx (fun i => env (a i)) ≤ w.length
    · have hne : evalFO (WordStruct.ofList w) env (foReadInput d a .eos) = false :=
        Bool.eq_false_iff.mpr (fun h => by have := heos.mp h; omega)
      simp only [hle, ↓reduceIte, hne, true_and, Bool.false_eq_true, false_and, or_false]
    · have hyes : evalFO (WordStruct.ofList w) env (foReadInput d a .eos) = true :=
        heos.mpr (by omega)
      simp only [hle, ↓reduceIte, hyes, Bool.true_eq_false, false_and, true_and, false_or]
      exact ⟨fun h => by rw [h], fun h => lexIdx_injective h.symm⟩

/-- `FO(<)` formula asserting `lexIdx b = moveWorkHead (lexIdx a) dir`. -/
def foMoveWorkHead {m : Nat} (d : Nat) (dir : Dir) (a b : Fin d → Fin m) : FOForm m :=
  match dir with
  | .stay => foTupleEq d a b
  | .left => .or (.and (foTupleZero d a) (foTupleZero d b)) (foTupleSucc d b a)
  | .right => foTupleSucc d a b

/-- Semantics of `foMoveWorkHead`: holds iff `lexIdx b = moveWorkHead (lexIdx a) dir`. -/
theorem evalFO_foMoveWorkHead {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) (d : Nat)
    (dir : Dir) (a b : Fin d → Fin m) :
    evalFO S env (foMoveWorkHead d dir a b) = true ↔
      lexIdx (fun i => env (b i)) = moveWorkHead (lexIdx (fun i => env (a i))) dir := by
  cases dir with
  | stay =>
    simp only [foMoveWorkHead, evalFO_foTupleEq, moveWorkHead]
    exact ⟨fun h => by rw [h], fun h => lexIdx_injective h.symm⟩
  | left =>
    simp only [foMoveWorkHead, evalFO, Bool.or_eq_true, Bool.and_eq_true,
      evalFO_foTupleZero, evalFO_foTupleSucc, moveWorkHead]
    omega
  | right =>
    simp only [foMoveWorkHead, evalFO_foTupleSucc, moveWorkHead]

/-- Complete list of the 4 input symbols. -/
def allInputSyms : List InputSym := [.bos, .bit false, .bit true, .eos]

/-- Every `InputSym` appears in `allInputSyms`. -/
theorem mem_allInputSyms (a : InputSym) : a ∈ allInputSyms := by
  cases a with
  | bos => simp [allInputSyms]
  | bit b => cases b <;> simp [allInputSyms]
  | eos => simp [allInputSyms]

/-- Complete list of the 4 work-tape symbols. -/
def allTapeSyms : List TapeSym := [.bos, .blank, .b0, .b1]

/-- Every `TapeSym` appears in `allTapeSyms`. -/
theorem mem_allTapeSyms (s : TapeSym) : s ∈ allTapeSyms := by
  cases s <;> simp [allTapeSyms]

/-- Enumerates all `4^t` tuples `Fin t → TapeSym`. -/
def allTapeSymTuples : ∀ (t : Nat), List (Fin t → TapeSym)
  | 0 => [Fin.elim0]
  | t + 1 => allTapeSyms.flatMap (fun s => (allTapeSymTuples t).map (fun f => Fin.cases s f))

/-- Every `f : Fin t → TapeSym` appears in `allTapeSymTuples t`. -/
theorem mem_allTapeSymTuples : ∀ {t : Nat} (f : Fin t → TapeSym), f ∈ allTapeSymTuples t
  | 0, f => by
    have hf : f = Fin.elim0 := funext (fun i => i.elim0)
    rw [hf]; simp [allTapeSymTuples]
  | t + 1, f => by
    simp only [allTapeSymTuples, List.mem_flatMap, List.mem_map]
    refine ⟨f ⟨0, Nat.zero_lt_succ t⟩, mem_allTapeSyms _, fun i => f i.succ,
      mem_allTapeSymTuples _, ?_⟩
    funext i; refine Fin.cases rfl (fun _ => rfl) i

/-! ### Section 3.2: Base-4 `FO(DTC)` Arithmetic and `L = FO(DTC)`, `NL = FO(TC)` -/

/-- Binds `k` existential variables in `FODTCForm`. -/
def fodtcExistsK : ∀ (k : Nat) {m : Nat}, FODTCForm (m + k) → FODTCForm m
  | 0, _, φ => φ
  | k + 1, _, φ => fodtcExistsK k (.ex φ)

/-- Semantics of `fodtcExistsK`. -/
theorem evalFODTC_fodtcExistsK {n : Nat} (S : WordStruct n) :
    ∀ (k : Nat) {m : Nat} (env : Fin m → Fin n) (φ : FODTCForm (m + k)),
      evalFODTC S env (fodtcExistsK k φ) = tupleAny n k (fun u => evalFODTC S (appendEnv env u) φ)
  | 0, _, env, φ => by
    have : appendEnv env (fun i : Fin 0 => i.elim0) = env := funext (fun i => by simp [appendEnv])
    simp [fodtcExistsK, tupleAny, this]
  | k + 1, m, env, φ => by
    simp only [fodtcExistsK, evalFODTC_fodtcExistsK S k, evalFODTC]
    apply Bool.eq_iff_iff.mpr
    simp only [tupleAny_eq_true, finAny_eq_true]
    constructor
    · rintro ⟨u, v, h⟩
      refine ⟨fun i => if hi : i.val < k then u ⟨i.val, hi⟩ else v, ?_⟩
      have heq : appendEnv env (fun i : Fin (k + 1) => if hi : i.val < k then u ⟨i.val, hi⟩ else v) =
          snocEnv (appendEnv env u) v := by
        funext i; unfold appendEnv snocEnv
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp [h1, h2, show i.val - m < k by omega]
          · simp [h1, h2, show ¬(i.val - m < k) by omega]
      rwa [heq]
    · rintro ⟨u, h⟩
      refine ⟨fun i => u i.castSucc, u (Fin.last k), ?_⟩
      have heq : snocEnv (appendEnv env (fun i => u i.castSucc)) (u (Fin.last k)) = appendEnv env u := by
        funext i; unfold snocEnv appendEnv
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp [h1, h2]
          · have hi : i.val - m = k := by have := i.isLt; omega
            simp [h1, h2]; congr 1; exact Fin.ext hi.symm
      rwa [heq]

/-- Conjunction of a list of `FODTCForm m` formulas. -/
def fodtcAndList {m : Nat} : List (FODTCForm m) → FODTCForm m
  | [] => .tt
  | φ :: rest => .and φ (fodtcAndList rest)

/-- Semantics of `fodtcAndList`. -/
theorem evalFODTC_fodtcAndList {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (fs : List (FODTCForm m)),
      evalFODTC S env (fodtcAndList fs) = true ↔ ∀ φ ∈ fs, evalFODTC S env φ = true
  | [] => by simp [fodtcAndList, evalFODTC]
  | φ :: rest => by
    simp only [fodtcAndList, evalFODTC, Bool.and_eq_true, evalFODTC_fodtcAndList S env rest,
      List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ ψ (rfl | hm)
      · exact h1
      · exact h2 ψ hm
    · intro h; exact ⟨h φ (Or.inl rfl), fun ψ hm => h ψ (Or.inr hm)⟩

/-- Disjunction of a list of `FODTCForm m` formulas. -/
def fodtcOrList {m : Nat} : List (FODTCForm m) → FODTCForm m
  | [] => .ff
  | φ :: rest => .or φ (fodtcOrList rest)

/-- Semantics of `fodtcOrList`. -/
theorem evalFODTC_fodtcOrList {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (fs : List (FODTCForm m)),
      evalFODTC S env (fodtcOrList fs) = true ↔ ∃ φ ∈ fs, evalFODTC S env φ = true
  | [] => by simp [fodtcOrList, evalFODTC]
  | φ :: rest => by
    simp only [fodtcOrList, evalFODTC, Bool.or_eq_true, evalFODTC_fodtcOrList S env rest,
      List.mem_cons]
    constructor
    · rintro (h1 | ⟨ψ, hm, h2⟩)
      · exact ⟨φ, Or.inl rfl, h1⟩
      · exact ⟨ψ, Or.inr hm, h2⟩
    · rintro ⟨ψ, (rfl | hm), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨ψ, hm, h⟩

private def pairIdx {α : Type} {d : Nat} (a b : Fin d → α) : Fin (d + d) → α :=
  fun i => if h : i.val < d then a ⟨i.val, h⟩ else b ⟨i.val - d, by omega⟩

private def fstIdx {α : Type} {d : Nat} (p : Fin (d + d) → α) : Fin d → α :=
  fun i => p ⟨i.val, by omega⟩

private def sndIdx {α : Type} {d : Nat} (p : Fin (d + d) → α) : Fin d → α :=
  fun i => p ⟨d + i.val, by omega⟩

private theorem fst_pairIdx {α : Type} {d : Nat} (a b : Fin d → α) : fstIdx (pairIdx a b) = a := by
  funext i; simp [fstIdx, pairIdx, i.isLt]

private theorem snd_pairIdx {α : Type} {d : Nat} (a b : Fin d → α) : sndIdx (pairIdx a b) = b := by
  funext i; simp [sndIdx, pairIdx, show ¬(d + i.val < d) by omega]

private theorem pair_ext {α : Type} {d : Nat} {p q : Fin (d + d) → α}
    (h1 : fstIdx p = fstIdx q) (h2 : sndIdx p = sndIdx q) : p = q := by
  funext i
  by_cases hi : i.val < d
  · exact congrFun h1 ⟨i.val, hi⟩
  · have h := congrFun h2 ⟨i.val - d, by have := i.isLt; omega⟩
    have heq : (⟨d + (i.val - d), by have := i.isLt; omega⟩ : Fin (d + d)) = i := Fin.ext (by dsimp; omega)
    simpa [sndIdx, heq] using h

private theorem reach_preserve {α β : Type} {R : α → α → Prop} (f : α → β)
    (hstep : ∀ x y, R x y → f x = f y) {a b : α} (hr : Reach R a b) : f a = f b := by
  induction hr with
  | refl => rfl
  | step hxy _ ih => exact (hstep _ _ hxy).trans ih

private theorem detEdge_of_func {n k : Nat} {E : Tuple n k → Tuple n k → Bool}
    (hdet : ∀ u v₁ v₂, E u v₁ = true → E u v₂ = true → v₁ = v₂) (u v : Tuple n k) :
    detEdge E u v = E u v := by
  apply Bool.eq_iff_iff.mpr; rw [detEdge_eq_true]
  exact ⟨fun h => h.1, fun h => ⟨h, fun w hw => hdet u w v hw h⟩⟩

/-- `FO(DTC)` formula asserting `lexIdx a + lexIdx b = lexIdx c` on `d`-tuples. -/
def foDTCAdd {m : Nat} (d : Nat) (a b c : Fin d → Fin m) : FODTCForm m :=
  let m' := m + d
  let z : Fin d → Fin m' := fun i => Fin.natAdd m i
  let a' : Fin d → Fin m' := fun i => Fin.castAdd d (a i)
  let b' : Fin d → Fin m' := fun i => Fin.castAdd d (b i)
  let c' : Fin d → Fin m' := fun i => Fin.castAdd d (c i)
  let u1 : Fin d → Fin (m' + (d + d) + (d + d)) := fun i => Fin.castAdd (d + d) (Fin.natAdd m' ⟨i.val, by omega⟩)
  let u2 : Fin d → Fin (m' + (d + d) + (d + d)) := fun i => Fin.castAdd (d + d) (Fin.natAdd m' ⟨d + i.val, by omega⟩)
  let v1 : Fin d → Fin (m' + (d + d) + (d + d)) := fun i => Fin.natAdd (m' + (d + d)) ⟨i.val, by omega⟩
  let v2 : Fin d → Fin (m' + (d + d) + (d + d)) := fun i => Fin.natAdd (m' + (d + d)) ⟨d + i.val, by omega⟩
  let step : FODTCForm (m' + (d + d) + (d + d)) :=
    .and (foToDTC (foTupleSucc d u1 v1)) (foToDTC (foTupleSucc d v2 u2))
  fodtcExistsK d (.and (foToDTC (foTupleZero d z)) (.dtc (d + d) step (pairIdx a' b') (pairIdx c' z)))

/-- Semantics of `foDTCAdd`: holds iff `lexIdx a + lexIdx b = lexIdx c` (for `0 < n`). -/
theorem evalFODTC_foDTCAdd {n m : Nat} (hn : 0 < n) (S : WordStruct n) (env : Fin m → Fin n)
    (d : Nat) (a b c : Fin d → Fin m) :
    evalFODTC S env (foDTCAdd d a b c) = true ↔
      lexIdx (fun i => env (a i)) + lexIdx (fun i => env (b i)) = lexIdx (fun i => env (c i)) := by
  simp only [foDTCAdd, evalFODTC_fodtcExistsK, tupleAny_eq_true, evalFODTC, Bool.and_eq_true,
    evalFODTC_foToFODTC, evalFO_foTupleZero, dtcReach_eq_true]
  have hE : ∀ (z : Tuple n d) (u v : Tuple n (d + d)),
      (evalFO S (appendEnv (appendEnv (appendEnv env z) u) v)
        (foTupleSucc d (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d) ⟨i.val, by omega⟩))
          (fun i => Fin.natAdd (m + d + (d + d)) ⟨i.val, by omega⟩)) &&
       evalFO S (appendEnv (appendEnv (appendEnv env z) u) v)
        (foTupleSucc d (fun i => Fin.natAdd (m + d + (d + d)) ⟨d + i.val, by omega⟩)
          (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d) ⟨d + i.val, by omega⟩)))) = true ↔
      lexIdx (fstIdx v) = lexIdx (fstIdx u) + 1 ∧ lexIdx (sndIdx u) = lexIdx (sndIdx v) + 1 := by
    intro z u v
    simp only [Bool.and_eq_true, evalFO_foTupleSucc, appendEnv_castAdd, appendEnv_natAdd]; rfl
  constructor
  · rintro ⟨z, hz, hreach⟩
    have hsum := reach_preserve (fun u : Tuple n (d + d) => lexIdx (fstIdx u) + lexIdx (sndIdx u))
      (fun x y hxy => by
        have hstep := (hE z x y).mp ((detEdge_eq_true _ _ _).mp hxy).1
        omega) hreach
    have hp1 : fstIdx (fun i => appendEnv env z (pairIdx (fun i => Fin.castAdd d (a i))
        (fun i => Fin.castAdd d (b i)) i)) = fun i => env (a i) := by
      funext i; simp [fstIdx, pairIdx, i.isLt, appendEnv_castAdd]
    have hp2 : sndIdx (fun i => appendEnv env z (pairIdx (fun i => Fin.castAdd d (a i))
        (fun i => Fin.castAdd d (b i)) i)) = fun i => env (b i) := by
      funext i; simp [sndIdx, pairIdx, show ¬(d + i.val < d) by omega, appendEnv_castAdd]
    have hq1 : fstIdx (fun i => appendEnv env z (pairIdx (fun i => Fin.castAdd d (c i))
        (fun i => Fin.natAdd m i) i)) = fun i => env (c i) := by
      funext i; simp [fstIdx, pairIdx, i.isLt, appendEnv_castAdd]
    have hq2 : sndIdx (fun i => appendEnv env z (pairIdx (fun i => Fin.castAdd d (c i))
        (fun i => Fin.natAdd m i) i)) = z := by
      funext i; simp [sndIdx, pairIdx, show ¬(d + i.val < d) by omega, appendEnv_natAdd]
    have hz' : lexIdx z = 0 := by simpa [appendEnv_natAdd] using hz
    rw [hp1, hp2, hq1, hq2, hz', Nat.add_zero] at hsum
    exact hsum
  · intro hsum
    let z : Tuple n d := ofLexIdx n hn d 0
    have hz0 : lexIdx z = 0 := lexIdx_ofLexIdx hn (Nat.pow_pos hn)
    refine ⟨z, by simpa [appendEnv_natAdd] using hz0, ?_⟩
    let stepE : Tuple n (d + d) → Tuple n (d + d) → Bool := fun u v =>
      evalFO S (appendEnv (appendEnv (appendEnv env z) u) v)
        (foTupleSucc d (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d) ⟨i.val, by omega⟩))
          (fun i => Fin.natAdd (m + d + (d + d)) ⟨i.val, by omega⟩)) &&
      evalFO S (appendEnv (appendEnv (appendEnv env z) u) v)
        (foTupleSucc d (fun i => Fin.natAdd (m + d + (d + d)) ⟨d + i.val, by omega⟩)
          (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d) ⟨d + i.val, by omega⟩)))
    have hgo : ∀ (k : Nat) (u : Tuple n (d + d)), lexIdx (sndIdx u) = k →
        lexIdx (fstIdx u) + k = lexIdx (fun i => env (c i)) →
        Reach (fun x y => detEdge stepE x y = true) u (pairIdx (fun i => env (c i)) z) := by
      intro k
      induction k with
      | zero =>
        intro u hu htot
        have heq : u = pairIdx (fun i => env (c i)) z :=
          pair_ext (by rw [fst_pairIdx]; exact lexIdx_injective (by omega))
            (by rw [snd_pairIdx]; exact lexIdx_injective (by omega))
        rw [heq]; exact Reach.refl _
      | succ k' ih =>
        intro u hu htot
        have hlt1 : lexIdx (fstIdx u) + 1 < n ^ d := by
          have := lexIdx_lt (fun i => env (c i)); omega
        have hlt2 : k' < n ^ d := by
          have := lexIdx_lt (sndIdx u); omega
        let u' : Tuple n (d + d) := pairIdx (ofLexIdx n hn d (lexIdx (fstIdx u) + 1)) (ofLexIdx n hn d k')
        have hstep : detEdge stepE u u' = true := by
          rw [detEdge_eq_true]
          refine ⟨(hE z u u').mpr ⟨by rw [fst_pairIdx, lexIdx_ofLexIdx hn hlt1],
            by rw [snd_pairIdx, lexIdx_ofLexIdx hn hlt2, hu]⟩, fun w hw => ?_⟩
          obtain ⟨hw1, hw2⟩ := (hE z u w).mp hw
          exact pair_ext (by rw [fst_pairIdx]; exact lexIdx_injective (by rw [hw1, lexIdx_ofLexIdx hn hlt1]))
            (by rw [snd_pairIdx]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn hlt2]; omega))
        exact .step hstep (ih u' (by rw [snd_pairIdx, lexIdx_ofLexIdx hn hlt2])
          (by rw [fst_pairIdx, lexIdx_ofLexIdx hn hlt1]; omega))
    have hsrc : (fun i => appendEnv env z (pairIdx (fun i => Fin.castAdd d (a i))
        (fun i => Fin.castAdd d (b i)) i)) = pairIdx (fun i => env (a i)) (fun i => env (b i)) := by
      funext i; by_cases hi : i.val < d <;> simp [pairIdx, hi, appendEnv_castAdd]
    have hdst : (fun i => appendEnv env z (pairIdx (fun i => Fin.castAdd d (c i))
        (fun i => Fin.natAdd m i) i)) = pairIdx (fun i => env (c i)) z := by
      funext i
      by_cases hi : i.val < d
      · simp only [pairIdx, hi, ↓reduceDIte, appendEnv_castAdd]
      · simp only [pairIdx, hi, ↓reduceDIte, appendEnv_natAdd]
    rw [hsrc, hdst]
    exact hgo (lexIdx (fun i => env (b i))) _ (by rw [snd_pairIdx]) (by rw [fst_pairIdx]; exact hsum)

/-- `FO(DTC)` formula asserting `k * lexIdx a = lexIdx c` for a fixed constant `k : Nat`. -/
def foDTCMulConst {m : Nat} (d : Nat) : Nat → (Fin d → Fin m) → (Fin d → Fin m) → FODTCForm m
  | 0, _, c => foToDTC (foTupleZero d c)
  | 1, a, c => foToDTC (foTupleEq d a c)
  | k + 1, a, c =>
    fodtcExistsK d (.and
      (foDTCMulConst d k (fun i => Fin.castAdd d (a i)) (fun i => Fin.natAdd m i))
      (foDTCAdd d (fun i => Fin.natAdd m i) (fun i => Fin.castAdd d (a i)) (fun i => Fin.castAdd d (c i))))

/-- Semantics of `foDTCMulConst`: holds iff `k * lexIdx a = lexIdx c` (when `0 < n`). -/
theorem evalFODTC_foDTCMulConst {n : Nat} (hn : 0 < n) (S : WordStruct n) :
    ∀ {m : Nat} (d k : Nat) (env : Fin m → Fin n) (a c : Fin d → Fin m),
      evalFODTC S env (foDTCMulConst d k a c) = true ↔
        k * lexIdx (fun i => env (a i)) = lexIdx (fun i => env (c i))
  | _, d, 0, env, _, c => by simp [foDTCMulConst, evalFODTC_foToFODTC, evalFO_foTupleZero]; exact eq_comm
  | _, d, 1, env, a, c => by
    simp only [foDTCMulConst, evalFODTC_foToFODTC, evalFO_foTupleEq, Nat.one_mul]
    exact ⟨fun h => by rw [h], fun h => lexIdx_injective h⟩
  | m, d, k + 2, env, a, c => by
    simp only [foDTCMulConst, evalFODTC_fodtcExistsK, tupleAny_eq_true, evalFODTC, Bool.and_eq_true,
      evalFODTC_foDTCMulConst hn S d (k + 1), evalFODTC_foDTCAdd hn, appendEnv_castAdd, appendEnv_natAdd]
    constructor
    · rintro ⟨z, hz, hadd⟩; rw [Nat.succ_mul, hz]; exact hadd
    · intro h
      have hlt : (k + 1) * lexIdx (fun i => env (a i)) < n ^ d := by
        have hc := lexIdx_lt (fun i => env (c i)); rw [Nat.succ_mul] at h; omega
      refine ⟨ofLexIdx n hn d ((k + 1) * lexIdx (fun i => env (a i))),
        (lexIdx_ofLexIdx hn hlt).symm, ?_⟩
      rw [lexIdx_ofLexIdx hn hlt, ← Nat.succ_mul]; exact h

/-- `FO(DTC)` formula asserting `lexIdx x / 4 = lexIdx q ∧ lexIdx x % 4 = r` (for constant `r < 4`). -/
def foDTCDiv4Mod4 {m : Nat} (d : Nat) (x q : Fin d → Fin m) (r : Nat) : FODTCForm m :=
  fodtcExistsK d (.and
    (foDTCMulConst d 4 (fun i => Fin.castAdd d (q i)) (fun i => Fin.natAdd m i))
    (fodtcExistsK d (.and
      (foToDTC (foTupleConst d r (fun i => Fin.natAdd (m + d) i)))
      (foDTCAdd d (fun i => Fin.castAdd d (Fin.natAdd m i)) (fun i => Fin.natAdd (m + d) i)
        (fun i => Fin.castAdd d (Fin.castAdd d (x i)))))))

/-- Semantics of `foDTCDiv4Mod4`: for `r < 4` and `4 ≤ n ^ d`, holds iff `x / 4 = q ∧ x % 4 = r`. -/
theorem evalFODTC_foDTCDiv4Mod4 {n m d : Nat} (hn : 0 < n) (hd : 4 ≤ n ^ d) (S : WordStruct n)
    (env : Fin m → Fin n) (x q : Fin d → Fin m) (r : Nat) (hr : r < 4) :
    evalFODTC S env (foDTCDiv4Mod4 d x q r) = true ↔
      lexIdx (fun i => env (x i)) / 4 = lexIdx (fun i => env (q i)) ∧
      lexIdx (fun i => env (x i)) % 4 = r := by
  simp only [foDTCDiv4Mod4, evalFODTC_fodtcExistsK, tupleAny_eq_true, evalFODTC, Bool.and_eq_true,
    evalFODTC_foDTCMulConst hn, evalFODTC_foToFODTC, evalFO_foTupleConst hn,
    evalFODTC_foDTCAdd hn, appendEnv_castAdd, appendEnv_natAdd]
  constructor
  · rintro ⟨z, hz, rv, hrv, hadd⟩; omega
  · rintro ⟨hdv, hmd⟩
    have h4q : 4 * lexIdx (fun i => env (q i)) < n ^ d := by
      have := lexIdx_lt (fun i => env (x i)); omega
    refine ⟨ofLexIdx n hn d (4 * lexIdx (fun i => env (q i))), (lexIdx_ofLexIdx hn h4q).symm,
      ofLexIdx n hn d r, lexIdx_ofLexIdx hn (by omega), ?_⟩
    rw [lexIdx_ofLexIdx hn h4q, lexIdx_ofLexIdx hn (by omega)]; omega

/-- `FO(DTC)` formula asserting `lexIdx x / 4 = lexIdx q`. -/
def foDTCDiv4 {m : Nat} (d : Nat) (x q : Fin d → Fin m) : FODTCForm m :=
  fodtcOrList [foDTCDiv4Mod4 d x q 0, foDTCDiv4Mod4 d x q 1,
    foDTCDiv4Mod4 d x q 2, foDTCDiv4Mod4 d x q 3]

/-- Semantics of `foDTCDiv4`: holds iff `lexIdx x / 4 = lexIdx q` (when `4 ≤ n ^ d`). -/
theorem evalFODTC_foDTCDiv4 {n m d : Nat} (hn : 0 < n) (hd : 4 ≤ n ^ d) (S : WordStruct n)
    (env : Fin m → Fin n) (x q : Fin d → Fin m) :
    evalFODTC S env (foDTCDiv4 d x q) = true ↔
      lexIdx (fun i => env (x i)) / 4 = lexIdx (fun i => env (q i)) := by
  simp only [foDTCDiv4, evalFODTC_fodtcOrList, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨ψ, rfl | rfl | rfl | rfl, h⟩
    · exact ((evalFODTC_foDTCDiv4Mod4 hn hd S env x q 0 (by omega)).mp h).1
    · exact ((evalFODTC_foDTCDiv4Mod4 hn hd S env x q 1 (by omega)).mp h).1
    · exact ((evalFODTC_foDTCDiv4Mod4 hn hd S env x q 2 (by omega)).mp h).1
    · exact ((evalFODTC_foDTCDiv4Mod4 hn hd S env x q 3 (by omega)).mp h).1
  · intro h
    have hm : lexIdx (fun i => env (x i)) % 4 < 4 := Nat.mod_lt _ (by omega)
    match hr : lexIdx (fun i => env (x i)) % 4 with
    | 0 => exact ⟨_, Or.inl rfl, (evalFODTC_foDTCDiv4Mod4 hn hd S env x q 0 (by omega)).mpr ⟨h, hr⟩⟩
    | 1 => exact ⟨_, Or.inr (Or.inl rfl),
        (evalFODTC_foDTCDiv4Mod4 hn hd S env x q 1 (by omega)).mpr ⟨h, hr⟩⟩
    | 2 => exact ⟨_, Or.inr (Or.inr (Or.inl rfl)),
        (evalFODTC_foDTCDiv4Mod4 hn hd S env x q 2 (by omega)).mpr ⟨h, hr⟩⟩
    | 3 => exact ⟨_, Or.inr (Or.inr (Or.inr rfl)),
        (evalFODTC_foDTCDiv4Mod4 hn hd S env x q 3 (by omega)).mpr ⟨h, hr⟩⟩
    | r + 4 => omega

/-- `FO(DTC)` formula asserting `lexIdx T / 4 ^ lexIdx p = lexIdx q`. -/
def foDTCDivPow4 {m : Nat} (d : Nat) (p T q : Fin d → Fin m) : FODTCForm m :=
  let m' := m + d
  let z : Fin d → Fin m' := fun i => Fin.natAdd m i
  let p' : Fin d → Fin m' := fun i => Fin.castAdd d (p i)
  let T' : Fin d → Fin m' := fun i => Fin.castAdd d (T i)
  let q' : Fin d → Fin m' := fun i => Fin.castAdd d (q i)
  let u1 : Fin d → Fin (m' + (d + d) + (d + d)) := fun i => Fin.castAdd (d + d) (Fin.natAdd m' ⟨i.val, by omega⟩)
  let u2 : Fin d → Fin (m' + (d + d) + (d + d)) := fun i => Fin.castAdd (d + d) (Fin.natAdd m' ⟨d + i.val, by omega⟩)
  let v1 : Fin d → Fin (m' + (d + d) + (d + d)) := fun i => Fin.natAdd (m' + (d + d)) ⟨i.val, by omega⟩
  let v2 : Fin d → Fin (m' + (d + d) + (d + d)) := fun i => Fin.natAdd (m' + (d + d)) ⟨d + i.val, by omega⟩
  let step : FODTCForm (m' + (d + d) + (d + d)) :=
    .and (foToDTC (foTupleSucc d v1 u1)) (foDTCDiv4 d u2 v2)
  fodtcExistsK d (.and (foToDTC (foTupleZero d z)) (.dtc (d + d) step (pairIdx p' T') (pairIdx z q')))

/-- Semantics of `foDTCDivPow4`: holds iff `lexIdx T / 4 ^ lexIdx p = lexIdx q` (`4 ≤ n ^ d`). -/
theorem evalFODTC_foDTCDivPow4 {n m d : Nat} (hn : 0 < n) (hd : 4 ≤ n ^ d) (S : WordStruct n)
    (env : Fin m → Fin n) (p T q : Fin d → Fin m) :
    evalFODTC S env (foDTCDivPow4 d p T q) = true ↔
      lexIdx (fun i => env (T i)) / 4 ^ lexIdx (fun i => env (p i)) = lexIdx (fun i => env (q i)) := by
  simp only [foDTCDivPow4, evalFODTC_fodtcExistsK, tupleAny_eq_true, evalFODTC, Bool.and_eq_true,
    evalFODTC_foToFODTC, evalFO_foTupleZero, dtcReach_eq_true]
  have hE : ∀ (z : Tuple n d) (u v : Tuple n (d + d)),
      (evalFO S (appendEnv (appendEnv (appendEnv env z) u) v)
        (foTupleSucc d (fun i => Fin.natAdd (m + d + (d + d)) ⟨i.val, by omega⟩)
          (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d) ⟨i.val, by omega⟩))) &&
       evalFODTC S (appendEnv (appendEnv (appendEnv env z) u) v)
        (foDTCDiv4 d (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d) ⟨d + i.val, by omega⟩))
          (fun i => Fin.natAdd (m + d + (d + d)) ⟨d + i.val, by omega⟩))) = true ↔
      lexIdx (fstIdx u) = lexIdx (fstIdx v) + 1 ∧ lexIdx (sndIdx u) / 4 = lexIdx (sndIdx v) := by
    intro z u v
    simp only [Bool.and_eq_true, evalFO_foTupleSucc, evalFODTC_foDTCDiv4 hn hd,
      appendEnv_castAdd, appendEnv_natAdd]; rfl
  constructor
  · rintro ⟨z, hz, hreach⟩
    have hres := reach_preserve (fun u : Tuple n (d + d) => lexIdx (sndIdx u) / 4 ^ lexIdx (fstIdx u))
      (fun x y hxy => by
        obtain ⟨h1, h2⟩ := (hE z x y).mp ((detEdge_eq_true _ _ _).mp hxy).1
        rw [h1, Nat.pow_succ', ← Nat.div_div_eq_div_mul, h2]) hreach
    have hp1 : fstIdx (fun i => appendEnv env z (pairIdx (fun i => Fin.castAdd d (p i))
        (fun i => Fin.castAdd d (T i)) i)) = fun i => env (p i) := by
      funext i; simp [fstIdx, pairIdx, i.isLt, appendEnv_castAdd]
    have hp2 : sndIdx (fun i => appendEnv env z (pairIdx (fun i => Fin.castAdd d (p i))
        (fun i => Fin.castAdd d (T i)) i)) = fun i => env (T i) := by
      funext i; simp [sndIdx, pairIdx, show ¬(d + i.val < d) by omega, appendEnv_castAdd]
    have hq1 : fstIdx (fun i => appendEnv env z (pairIdx (fun i => Fin.natAdd m i)
        (fun i => Fin.castAdd d (q i)) i)) = z := by
      funext i; simp [fstIdx, pairIdx, i.isLt, appendEnv_natAdd]
    have hq2 : sndIdx (fun i => appendEnv env z (pairIdx (fun i => Fin.natAdd m i)
        (fun i => Fin.castAdd d (q i)) i)) = fun i => env (q i) := by
      funext i; simp [sndIdx, pairIdx, show ¬(d + i.val < d) by omega, appendEnv_castAdd]
    have hz' : lexIdx z = 0 := by simpa [appendEnv_natAdd] using hz
    rw [hp1, hp2, hq1, hq2, hz', Nat.pow_zero, Nat.div_one] at hres
    exact hres
  · intro hres
    let z : Tuple n d := ofLexIdx n hn d 0
    have hz0 : lexIdx z = 0 := lexIdx_ofLexIdx hn (Nat.pow_pos hn)
    refine ⟨z, by simpa [appendEnv_natAdd] using hz0, ?_⟩
    let stepE : Tuple n (d + d) → Tuple n (d + d) → Bool := fun u v =>
      evalFO S (appendEnv (appendEnv (appendEnv env z) u) v)
        (foTupleSucc d (fun i => Fin.natAdd (m + d + (d + d)) ⟨i.val, by omega⟩)
          (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d) ⟨i.val, by omega⟩))) &&
      evalFODTC S (appendEnv (appendEnv (appendEnv env z) u) v)
        (foDTCDiv4 d (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d) ⟨d + i.val, by omega⟩))
          (fun i => Fin.natAdd (m + d + (d + d)) ⟨d + i.val, by omega⟩))
    have hgo : ∀ (k : Nat) (u : Tuple n (d + d)), lexIdx (fstIdx u) = k →
        lexIdx (sndIdx u) / 4 ^ k = lexIdx (fun i => env (q i)) →
        Reach (fun x y => detEdge stepE x y = true) u (pairIdx z (fun i => env (q i))) := by
      intro k
      induction k with
      | zero =>
        intro u hu htot
        rw [Nat.pow_zero, Nat.div_one] at htot
        have heq : u = pairIdx z (fun i => env (q i)) :=
          pair_ext (by rw [fst_pairIdx]; exact lexIdx_injective (by omega))
            (by rw [snd_pairIdx]; exact lexIdx_injective htot)
        rw [heq]; exact Reach.refl _
      | succ k' ih =>
        intro u hu htot
        have hlt1 : k' < n ^ d := by have := lexIdx_lt (fstIdx u); omega
        have hlt2 : lexIdx (sndIdx u) / 4 < n ^ d :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (lexIdx_lt (sndIdx u))
        let u' : Tuple n (d + d) := pairIdx (ofLexIdx n hn d k') (ofLexIdx n hn d (lexIdx (sndIdx u) / 4))
        have hstep : detEdge stepE u u' = true := by
          rw [detEdge_eq_true]
          refine ⟨(hE z u u').mpr ⟨by rw [fst_pairIdx, lexIdx_ofLexIdx hn hlt1, hu],
            by rw [snd_pairIdx, lexIdx_ofLexIdx hn hlt2]⟩, fun w hw => ?_⟩
          obtain ⟨hw1, hw2⟩ := (hE z u w).mp hw
          exact pair_ext (by rw [fst_pairIdx]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn hlt1]; omega))
            (by rw [snd_pairIdx]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn hlt2]; exact hw2.symm))
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at htot
        exact .step hstep (ih u' (by rw [fst_pairIdx, lexIdx_ofLexIdx hn hlt1])
          (by rw [snd_pairIdx, lexIdx_ofLexIdx hn hlt2]; exact htot))
    have hsrc : (fun i => appendEnv env z (pairIdx (fun i => Fin.castAdd d (p i))
        (fun i => Fin.castAdd d (T i)) i)) = pairIdx (fun i => env (p i)) (fun i => env (T i)) := by
      funext i; by_cases hi : i.val < d <;> simp [pairIdx, hi, appendEnv_castAdd]
    have hdst : (fun i => appendEnv env z (pairIdx (fun i => Fin.natAdd m i)
        (fun i => Fin.castAdd d (q i)) i)) = pairIdx z (fun i => env (q i)) := by
      funext i
      by_cases hi : i.val < d
      · simp only [pairIdx, hi, ↓reduceDIte, appendEnv_natAdd]
      · simp only [pairIdx, hi, ↓reduceDIte, appendEnv_castAdd]
    rw [hsrc, hdst]
    exact hgo (lexIdx (fun i => env (p i))) _ (by rw [fst_pairIdx]) (by rw [snd_pairIdx]; exact hres)

/-- `FO(DTC)` formula asserting `base ^ lexIdx p = lexIdx y` (for fixed `base ≥ 1`). -/
def foDTCPow {m : Nat} (d base : Nat) (p y : Fin d → Fin m) : FODTCForm m :=
  let m1 := m + d
  let m2 := m1 + d
  let z0 : Fin d → Fin m2 := fun i => Fin.castAdd d (Fin.natAdd m i)
  let z1 : Fin d → Fin m2 := fun i => Fin.natAdd m1 i
  let p' : Fin d → Fin m2 := fun i => Fin.castAdd d (Fin.castAdd d (p i))
  let y' : Fin d → Fin m2 := fun i => Fin.castAdd d (Fin.castAdd d (y i))
  let u1 : Fin d → Fin (m2 + (d + d) + (d + d)) := fun i => Fin.castAdd (d + d) (Fin.natAdd m2 ⟨i.val, by omega⟩)
  let u2 : Fin d → Fin (m2 + (d + d) + (d + d)) := fun i => Fin.castAdd (d + d) (Fin.natAdd m2 ⟨d + i.val, by omega⟩)
  let v1 : Fin d → Fin (m2 + (d + d) + (d + d)) := fun i => Fin.natAdd (m2 + (d + d)) ⟨i.val, by omega⟩
  let v2 : Fin d → Fin (m2 + (d + d) + (d + d)) := fun i => Fin.natAdd (m2 + (d + d)) ⟨d + i.val, by omega⟩
  let step : FODTCForm (m2 + (d + d) + (d + d)) :=
    .and (foToDTC (foTupleSucc d v1 u1)) (foDTCMulConst d base u2 v2)
  fodtcExistsK d (.and (foToDTC (foTupleZero d (fun i => Fin.natAdd m i)))
    (fodtcExistsK d (.and (foToDTC (foTupleConst d 1 z1))
      (.dtc (d + d) step (pairIdx p' z1) (pairIdx z0 y')))))

/-- Semantics of `foDTCPow`: holds iff `base ^ lexIdx p = lexIdx y` (when `2 ≤ n ^ d` and `1 ≤ base`). -/
theorem evalFODTC_foDTCPow {n m d : Nat} (hn : 0 < n) (hd : 2 ≤ n ^ d) (base : Nat) (hb : 1 ≤ base)
    (S : WordStruct n) (env : Fin m → Fin n) (p y : Fin d → Fin m) :
    evalFODTC S env (foDTCPow d base p y) = true ↔
      base ^ lexIdx (fun i => env (p i)) = lexIdx (fun i => env (y i)) := by
  simp only [foDTCPow, evalFODTC_fodtcExistsK, tupleAny_eq_true, evalFODTC, Bool.and_eq_true,
    evalFODTC_foToFODTC, evalFO_foTupleZero, evalFO_foTupleConst hn, dtcReach_eq_true]
  have hE : ∀ (z0 z1 : Tuple n d) (u v : Tuple n (d + d)),
      (evalFO S (appendEnv (appendEnv (appendEnv (appendEnv env z0) z1) u) v)
        (foTupleSucc d (fun i => Fin.natAdd (m + d + d + (d + d)) ⟨i.val, by omega⟩)
          (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d + d) ⟨i.val, by omega⟩))) &&
       evalFODTC S (appendEnv (appendEnv (appendEnv (appendEnv env z0) z1) u) v)
        (foDTCMulConst d base (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d + d) ⟨d + i.val, by omega⟩))
          (fun i => Fin.natAdd (m + d + d + (d + d)) ⟨d + i.val, by omega⟩))) = true ↔
      lexIdx (fstIdx u) = lexIdx (fstIdx v) + 1 ∧ base * lexIdx (sndIdx u) = lexIdx (sndIdx v) := by
    intro z0 z1 u v
    simp only [Bool.and_eq_true, evalFO_foTupleSucc, evalFODTC_foDTCMulConst hn,
      appendEnv_castAdd, appendEnv_natAdd]; rfl
  constructor
  · rintro ⟨z0, hz0, z1, hz1, hreach⟩
    have hres := reach_preserve
      (fun u : Tuple n (d + d) => lexIdx (sndIdx u) * base ^ lexIdx (fstIdx u))
      (fun x y hxy => by
        obtain ⟨h1, h2⟩ := (hE z0 z1 x y).mp ((detEdge_eq_true _ _ _).mp hxy).1
        rw [h1, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm (lexIdx (sndIdx x)) base, h2]) hreach
    have hp1 : fstIdx (fun i => appendEnv (appendEnv env z0) z1
        (pairIdx (fun i => Fin.castAdd d (Fin.castAdd d (p i))) (fun i => Fin.natAdd (m + d) i) i)) =
        fun i => env (p i) := by
      funext i; simp [fstIdx, pairIdx, i.isLt, appendEnv_castAdd]
    have hp2 : sndIdx (fun i => appendEnv (appendEnv env z0) z1
        (pairIdx (fun i => Fin.castAdd d (Fin.castAdd d (p i))) (fun i => Fin.natAdd (m + d) i) i)) =
        z1 := by
      funext i; simp [sndIdx, pairIdx, show ¬(d + i.val < d) by omega, appendEnv_natAdd]
    have hq1 : fstIdx (fun i => appendEnv (appendEnv env z0) z1
        (pairIdx (fun i => Fin.castAdd d (Fin.natAdd m i))
          (fun i => Fin.castAdd d (Fin.castAdd d (y i))) i)) = z0 := by
      funext i; simp [fstIdx, pairIdx, i.isLt, appendEnv_castAdd, appendEnv_natAdd]
    have hq2 : sndIdx (fun i => appendEnv (appendEnv env z0) z1
        (pairIdx (fun i => Fin.castAdd d (Fin.natAdd m i))
          (fun i => Fin.castAdd d (Fin.castAdd d (y i))) i)) = fun i => env (y i) := by
      funext i; simp [sndIdx, pairIdx, show ¬(d + i.val < d) by omega, appendEnv_castAdd]
    have hz0' : lexIdx z0 = 0 := by simpa [appendEnv_natAdd] using hz0
    have hz1' : lexIdx z1 = 1 := by simpa [appendEnv_natAdd] using hz1
    rw [hp1, hp2, hq1, hq2, hz0', hz1', Nat.one_mul, Nat.pow_zero, Nat.mul_one] at hres
    exact hres
  · intro hres
    let z0 : Tuple n d := ofLexIdx n hn d 0
    let z1 : Tuple n d := ofLexIdx n hn d 1
    have hz0 : lexIdx z0 = 0 := lexIdx_ofLexIdx hn (by omega)
    have hz1 : lexIdx z1 = 1 := lexIdx_ofLexIdx hn (by omega)
    refine ⟨z0, by simpa [appendEnv_natAdd] using hz0, z1, by simpa [appendEnv_natAdd] using hz1, ?_⟩
    let stepE : Tuple n (d + d) → Tuple n (d + d) → Bool := fun u v =>
      evalFO S (appendEnv (appendEnv (appendEnv (appendEnv env z0) z1) u) v)
        (foTupleSucc d (fun i => Fin.natAdd (m + d + d + (d + d)) ⟨i.val, by omega⟩)
          (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d + d) ⟨i.val, by omega⟩))) &&
      evalFODTC S (appendEnv (appendEnv (appendEnv (appendEnv env z0) z1) u) v)
        (foDTCMulConst d base (fun i => Fin.castAdd (d + d) (Fin.natAdd (m + d + d) ⟨d + i.val, by omega⟩))
          (fun i => Fin.natAdd (m + d + d + (d + d)) ⟨d + i.val, by omega⟩))
    have hgo : ∀ (k : Nat) (u : Tuple n (d + d)), lexIdx (fstIdx u) = k →
        lexIdx (sndIdx u) * base ^ k = lexIdx (fun i => env (y i)) →
        Reach (fun x y => detEdge stepE x y = true) u (pairIdx z0 (fun i => env (y i))) := by
      intro k
      induction k with
      | zero =>
        intro u hu htot
        rw [Nat.pow_zero, Nat.mul_one] at htot
        have heq : u = pairIdx z0 (fun i => env (y i)) :=
          pair_ext (by rw [fst_pairIdx]; exact lexIdx_injective (by omega))
            (by rw [snd_pairIdx]; exact lexIdx_injective htot)
        rw [heq]; exact Reach.refl _
      | succ k' ih =>
        intro u hu htot
        have hlt1 : k' < n ^ d := by have := lexIdx_lt (fstIdx u); omega
        have hmul_le : base * lexIdx (sndIdx u) ≤ lexIdx (fun i => env (y i)) := by
          have h1 : 1 ≤ base ^ k' := Nat.one_le_pow k' base hb
          have h2 : base * lexIdx (sndIdx u) ≤ base * lexIdx (sndIdx u) * base ^ k' :=
            Nat.le_mul_of_pos_right _ h1
          have h3 : base * lexIdx (sndIdx u) * base ^ k' = lexIdx (sndIdx u) * base ^ (k' + 1) := by
            rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm base]
          omega
        have hlt2 : base * lexIdx (sndIdx u) < n ^ d :=
          Nat.lt_of_le_of_lt hmul_le (lexIdx_lt (fun i => env (y i)))
        let u' : Tuple n (d + d) :=
          pairIdx (ofLexIdx n hn d k') (ofLexIdx n hn d (base * lexIdx (sndIdx u)))
        have hstep : detEdge stepE u u' = true := by
          rw [detEdge_eq_true]
          refine ⟨(hE z0 z1 u u').mpr ⟨by rw [fst_pairIdx, lexIdx_ofLexIdx hn hlt1, hu],
            by rw [snd_pairIdx, lexIdx_ofLexIdx hn hlt2]⟩, fun w hw => ?_⟩
          obtain ⟨hw1, hw2⟩ := (hE z0 z1 u w).mp hw
          exact pair_ext (by rw [fst_pairIdx]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn hlt1]; omega))
            (by rw [snd_pairIdx]; exact lexIdx_injective (by rw [lexIdx_ofLexIdx hn hlt2]; exact hw2.symm))
        have htot' : base * lexIdx (sndIdx u) * base ^ k' = lexIdx (fun i => env (y i)) := by
          rw [← htot, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm base]
        exact .step hstep (ih u' (by rw [fst_pairIdx, lexIdx_ofLexIdx hn hlt1])
          (by rw [snd_pairIdx, lexIdx_ofLexIdx hn hlt2]; exact htot'))
    have hsrc : (fun i => appendEnv (appendEnv env z0) z1
        (pairIdx (fun i => Fin.castAdd d (Fin.castAdd d (p i))) (fun i => Fin.natAdd (m + d) i) i)) =
        pairIdx (fun i => env (p i)) z1 := by
      funext i
      by_cases hi : i.val < d
      · simp only [pairIdx, hi, ↓reduceDIte, appendEnv_castAdd]
      · simp only [pairIdx, hi, ↓reduceDIte, appendEnv_natAdd]
    have hdst : (fun i => appendEnv (appendEnv env z0) z1
        (pairIdx (fun i => Fin.castAdd d (Fin.natAdd m i))
          (fun i => Fin.castAdd d (Fin.castAdd d (y i))) i)) =
        pairIdx z0 (fun i => env (y i)) := by
      funext i
      by_cases hi : i.val < d
      · simp only [pairIdx, hi, ↓reduceDIte, appendEnv_castAdd, appendEnv_natAdd]
      · simp only [pairIdx, hi, ↓reduceDIte, appendEnv_castAdd]
    rw [hsrc, hdst]
    exact hgo (lexIdx (fun i => env (p i))) _ (by rw [fst_pairIdx])
      (by rw [snd_pairIdx, hz1, Nat.one_mul]; exact hres)

/-- Base-4 digit encoding of `TapeSym` placing `.blank ↦ 0` so trailing blank cells vanish. -/
def tapeSymB4 : TapeSym → Nat
  | .blank => 0
  | .bos => 1
  | .b0 => 2
  | .b1 => 3

/-- Every base-4 symbol code satisfies `tapeSymB4 s < 4`. -/
theorem tapeSymB4_lt (s : TapeSym) : tapeSymB4 s < 4 := by cases s <;> decide

/-- Injectivity of the base-4 tape-symbol encoding `tapeSymB4`. -/
theorem tapeSymB4_inj {s₁ s₂ : TapeSym} (h : tapeSymB4 s₁ = tapeSymB4 s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [tapeSymB4] at h <;> rfl

/-- Encodes cells `0 .. S` of a work tape in base 4 (`∑_{p=0}^S tapeSymB4 (tape p) * 4^p`). -/
def tapeToNat (tape : Nat → TapeSym) : Nat → Nat
  | 0 => tapeSymB4 (tape 0)
  | S + 1 => tapeToNat tape S + tapeSymB4 (tape (S + 1)) * 4 ^ (S + 1)

/-- Strict upper bound `tapeToNat tape S < 4 ^ (S + 1)`. -/
theorem tapeToNat_lt (tape : Nat → TapeSym) : ∀ S, tapeToNat tape S < 4 ^ (S + 1)
  | 0 => by simp [tapeToNat]; exact tapeSymB4_lt (tape 0)
  | S + 1 => by
    have ih := tapeToNat_lt tape S
    have hb : tapeSymB4 (tape (S + 1)) ≤ 3 := by have := tapeSymB4_lt (tape (S + 1)); omega
    have hmul : tapeSymB4 (tape (S + 1)) * 4 ^ (S + 1) ≤ 3 * 4 ^ (S + 1) := Nat.mul_le_mul_right _ hb
    have hpow : 4 ^ (S + 2) = 4 * 4 ^ (S + 1) := by rw [Nat.pow_succ']
    simp only [tapeToNat]; omega

/-- The initial blank tape (with `bos` at cell `0`) has base-4 code `1` for every bound `S`. -/
theorem tapeToNat_init : ∀ S, tapeToNat (fun p => if p = 0 then .bos else .blank) S = 1
  | 0 => rfl
  | S + 1 => by simp [tapeToNat, tapeSymB4, tapeToNat_init S]

/-- Reading cell `p ≤ S` from `tapeToNat tape S` recovers `tapeSymB4 (tape p)`. -/
theorem tapeToNat_cell (tape : Nat → TapeSym) :
    ∀ S p, p ≤ S → (tapeToNat tape S / 4 ^ p) % 4 = tapeSymB4 (tape p)
  | 0, p, hp => by
    have hp0 : p = 0 := by omega
    subst hp0; simp [tapeToNat, Nat.mod_eq_of_lt (tapeSymB4_lt (tape 0))]
  | S + 1, p, hp => by
    simp only [tapeToNat]
    by_cases heq : p = S + 1
    · subst heq
      have hlt := tapeToNat_lt tape S
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt, Nat.zero_add,
        Nat.mod_eq_of_lt (tapeSymB4_lt (tape (S + 1)))]
    · have hpS : p ≤ S := by omega
      have hpow : 4 ^ (S + 1) = 4 ^ p * (4 * 4 ^ (S - p)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hprod : tapeSymB4 (tape (S + 1)) * (4 ^ p * (4 * 4 ^ (S - p))) =
          (tapeSymB4 (tape (S + 1)) * 4 ^ (S - p) * 4) * 4 ^ p := by
        calc tapeSymB4 (tape (S + 1)) * (4 ^ p * (4 * 4 ^ (S - p)))
            = tapeSymB4 (tape (S + 1)) * (4 ^ (S - p) * 4 * 4 ^ p) := by
              rw [Nat.mul_comm 4 (4 ^ (S - p)), Nat.mul_comm (4 ^ p)]
          _ = (tapeSymB4 (tape (S + 1)) * 4 ^ (S - p) * 4) * 4 ^ p := by
              simp only [Nat.mul_assoc]
      rw [hpow, hprod, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.add_mul_mod_self_right]
      exact tapeToNat_cell tape S p hpS

/-- Base-4 update law for `writeCell` at any cell `p ≤ S`. -/
theorem tapeToNat_writeCell (tape : Nat → TapeSym) (p : Nat) (sym : TapeSym) :
    ∀ S, p ≤ S →
      tapeToNat (writeCell tape p sym) S + tapeSymB4 (tape p) * 4 ^ p =
      tapeToNat tape S + tapeSymB4 sym * 4 ^ p
  | 0, hp => by
    have hp0 : p = 0 := by omega
    subst hp0; simp [tapeToNat, writeCell]; omega
  | S + 1, hp => by
    simp only [tapeToNat]
    by_cases heq : p = S + 1
    · subst heq
      have hagree : ∀ q, q ≤ S → writeCell tape (S + 1) sym q = tape q := fun q hq => by
        simp [writeCell, show q ≠ S + 1 by omega]
      have hpre : ∀ K, K ≤ S → tapeToNat (writeCell tape (S + 1) sym) K = tapeToNat tape K := by
        intro K; induction K with
        | zero => intro _; simp [tapeToNat, hagree 0 (Nat.zero_le S)]
        | succ K' ih => intro hK; simp [tapeToNat, ih (by omega), hagree (K' + 1) hK]
      rw [hpre S (Nat.le_refl S)]; simp [writeCell]; omega
    · have hpS : p ≤ S := by omega
      have ih := tapeToNat_writeCell tape p sym S hpS
      have hne : writeCell tape p sym (S + 1) = tape (S + 1) := by simp [writeCell, show S + 1 ≠ p by omega]
      rw [hne]; omega

/-- `FO(DTC)` formula reading cell `p` of base-4 tape `T` and checking `(T / 4^p) % 4 = tapeSymB4 sym`. -/
def foDTCReadCell {m : Nat} (d : Nat) (p T : Fin d → Fin m) (sym : TapeSym) : FODTCForm m :=
  fodtcExistsK d (.and
    (foDTCDivPow4 d (fun i => Fin.castAdd d (p i)) (fun i => Fin.castAdd d (T i)) (fun i => Fin.natAdd m i))
    (fodtcExistsK d (foDTCDiv4Mod4 d (fun i => Fin.castAdd d (Fin.natAdd m i))
      (fun i => Fin.natAdd (m + d) i) (tapeSymB4 sym))))

/-- Semantics of `foDTCReadCell`: holds iff `(lexIdx T / 4 ^ lexIdx p) % 4 = tapeSymB4 sym`. -/
theorem evalFODTC_foDTCReadCell {n m d : Nat} (hn : 0 < n) (hd : 4 ≤ n ^ d) (S : WordStruct n)
    (env : Fin m → Fin n) (p T : Fin d → Fin m) (sym : TapeSym) :
    evalFODTC S env (foDTCReadCell d p T sym) = true ↔
      (lexIdx (fun i => env (T i)) / 4 ^ lexIdx (fun i => env (p i))) % 4 = tapeSymB4 sym := by
  simp only [foDTCReadCell, evalFODTC_fodtcExistsK, tupleAny_eq_true, evalFODTC, Bool.and_eq_true,
    evalFODTC_foDTCDivPow4 hn hd, evalFODTC_foDTCDiv4Mod4 hn hd _ _ _ _ (tapeSymB4 sym) (tapeSymB4_lt sym),
    appendEnv_castAdd, appendEnv_natAdd]
  constructor
  · rintro ⟨q, hq, _, _, hm⟩; rwa [hq]
  · intro hm
    have hqlt : lexIdx (fun i => env (T i)) / 4 ^ lexIdx (fun i => env (p i)) < n ^ d :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (lexIdx_lt _)
    have hq2lt : (lexIdx (fun i => env (T i)) / 4 ^ lexIdx (fun i => env (p i))) / 4 < n ^ d :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hqlt
    refine ⟨ofLexIdx n hn d (lexIdx (fun i => env (T i)) / 4 ^ lexIdx (fun i => env (p i))),
      (lexIdx_ofLexIdx hn hqlt).symm,
      ofLexIdx n hn d ((lexIdx (fun i => env (T i)) / 4 ^ lexIdx (fun i => env (p i))) / 4), ?_, ?_⟩
    · rw [lexIdx_ofLexIdx hn hqlt, lexIdx_ofLexIdx hn hq2lt]
    · rw [lexIdx_ofLexIdx hn hqlt]; exact hm

/-- `FO(DTC)` formula relating `T` and `T'` by `T' + old * 4^p = T + new * 4^p`. -/
def foDTCWriteCell {m : Nat} (d : Nat) (p T T' : Fin d → Fin m) (oldSym newSym : TapeSym) : FODTCForm m :=
  let c1 (x : Fin d → Fin m) : Fin d → Fin (m + d) := fun i => Fin.castAdd d (x i)
  let c4 (x : Fin d → Fin m) : Fin d → Fin (m + d + d + d + d) :=
    fun i => Fin.castAdd d (Fin.castAdd d (Fin.castAdd d (Fin.castAdd d (x i))))
  let u0_1 : Fin d → Fin (m + d) := fun i => Fin.natAdd m i
  let u0_2 : Fin d → Fin (m + d + d) := fun i => Fin.castAdd d (Fin.natAdd m i)
  let u1_2 : Fin d → Fin (m + d + d) := fun i => Fin.natAdd (m + d) i
  let u0_3 : Fin d → Fin (m + d + d + d) := fun i => Fin.castAdd d (Fin.castAdd d (Fin.natAdd m i))
  let u2_3 : Fin d → Fin (m + d + d + d) := fun i => Fin.natAdd (m + d + d) i
  let u1_4 : Fin d → Fin (m + d + d + d + d) :=
    fun i => Fin.castAdd d (Fin.castAdd d (Fin.natAdd (m + d) i))
  let u2_4 : Fin d → Fin (m + d + d + d + d) := fun i => Fin.castAdd d (Fin.natAdd (m + d + d) i)
  let u3_4 : Fin d → Fin (m + d + d + d + d) := fun i => Fin.natAdd (m + d + d + d) i
  fodtcExistsK d (.and (foDTCPow d 4 (c1 p) u0_1)
    (fodtcExistsK d (.and (foDTCMulConst d (tapeSymB4 oldSym) u0_2 u1_2)
      (fodtcExistsK d (.and (foDTCMulConst d (tapeSymB4 newSym) u0_3 u2_3)
        (fodtcExistsK d (.and (foDTCAdd d (c4 T') u1_4 u3_4) (foDTCAdd d (c4 T) u2_4 u3_4))))))))

/-- Semantics of `foDTCWriteCell`: when `4 ^ lexIdx p < n ^ d`, holds iff
`T' + tapeSymB4 old * 4^p = T + tapeSymB4 new * 4^p < n^d`. -/
theorem evalFODTC_foDTCWriteCell {n m d : Nat} (hn : 0 < n) (hd : 2 ≤ n ^ d) (S : WordStruct n)
    (env : Fin m → Fin n) (p T T' : Fin d → Fin m) (oldSym newSym : TapeSym)
    (hpw : 4 ^ lexIdx (fun i => env (p i)) < n ^ d) :
    evalFODTC S env (foDTCWriteCell d p T T' oldSym newSym) = true ↔
      lexIdx (fun i => env (T' i)) + tapeSymB4 oldSym * 4 ^ lexIdx (fun i => env (p i)) =
      lexIdx (fun i => env (T i)) + tapeSymB4 newSym * 4 ^ lexIdx (fun i => env (p i)) ∧
      lexIdx (fun i => env (T i)) + tapeSymB4 newSym * 4 ^ lexIdx (fun i => env (p i)) < n ^ d := by
  simp only [foDTCWriteCell, evalFODTC_fodtcExistsK, tupleAny_eq_true, evalFODTC, Bool.and_eq_true,
    evalFODTC_foDTCPow hn hd 4 (by omega), evalFODTC_foDTCMulConst hn, evalFODTC_foDTCAdd hn,
    appendEnv_castAdd, appendEnv_natAdd]
  constructor
  · rintro ⟨u0, h0, u1, h1, u2, h2, u3, h3, h4⟩
    have h4' : lexIdx (fun i => env (T i)) + tapeSymB4 newSym * 4 ^ lexIdx (fun i => env (p i)) =
        lexIdx u3 := by rw [← h2, ← h0] at h4; exact h4
    have h3' : lexIdx (fun i => env (T' i)) + tapeSymB4 oldSym * 4 ^ lexIdx (fun i => env (p i)) =
        lexIdx u3 := by rw [← h1, ← h0] at h3; exact h3
    exact ⟨h3'.trans h4'.symm, h4' ▸ lexIdx_lt u3⟩
  · rintro ⟨heq, hlt⟩
    have holdlt : tapeSymB4 oldSym * 4 ^ lexIdx (fun i => env (p i)) < n ^ d := by omega
    have hnewlt : tapeSymB4 newSym * 4 ^ lexIdx (fun i => env (p i)) < n ^ d := by omega
    refine ⟨ofLexIdx n hn d (4 ^ lexIdx (fun i => env (p i))), (lexIdx_ofLexIdx hn hpw).symm,
      ofLexIdx n hn d (tapeSymB4 oldSym * 4 ^ lexIdx (fun i => env (p i))),
      by rw [lexIdx_ofLexIdx hn hpw, lexIdx_ofLexIdx hn holdlt],
      ofLexIdx n hn d (tapeSymB4 newSym * 4 ^ lexIdx (fun i => env (p i))),
      by rw [lexIdx_ofLexIdx hn hpw, lexIdx_ofLexIdx hn hnewlt],
      ofLexIdx n hn d (lexIdx (fun i => env (T i)) + tapeSymB4 newSym * 4 ^ lexIdx (fun i => env (p i))),
      by rw [lexIdx_ofLexIdx hn holdlt, lexIdx_ofLexIdx hn hlt]; exact heq,
      by rw [lexIdx_ofLexIdx hn hnewlt, lexIdx_ofLexIdx hn hlt]⟩

end PNP.Imm87DescriptiveCaptureTheoremsCore
