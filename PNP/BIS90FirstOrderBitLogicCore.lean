/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.BIS90DlogtimeUniformityCore

/-!
# First-Order Logic with `Bit`, Arithmetic Completeness, and Logic-to-Circuit Compilers
This module formalizes the descriptive-complexity side of Barrington, Immerman, and Straubing
(1990), *"On uniformity within `NC¹`"* (*JCSS* 41(3):274–306, `doi:10.1016/0022-0000(90)90022-d`;
*SCT '88*, `doi:10.1109/sct.1988.5262`):
1. **First-Order Logics over Finite Binary Words (`FO[<, Bit]`, `FOM`, `FO + MOD_m`):**
   - Defines `FOForm k` (`input`, `=`, `<`, `Bit`, Boolean connectives, `∃`, `∀`), `FOMForm k`
     (extending `FO[<, Bit]` with BIS vector majority quantifiers `M (r)`), and `FOModForm m k`
     (extending `FO[<, Bit]` with modular counting quantifiers `MOD_m (r)`), together with a
     unified internal representation `GenForm m k`, exact quantifier rank (`qrank`), nesting depth
     (`depth`), formula size (`formSize`), and semantics (`evalFO`, `evalFOM`, `evalFOMod`).
   - Uses De Bruijn levels (`snocEnv` / `appendEnv`), so outer variable indices remain fixed under
     quantifier introduction.
2. **Immerman–BIS Arithmetic Completeness inside `FO[<, Bit]`:**
   - Constructs explicit `FO[<, Bit]` definitions of `0`, `max`, successor, constants, `2 ^ p`,
     `⌊log₂(n - 1)⌋`, binary addition `PLUS(x, y, z)` (`foPlus_spec`), bit-shifts and bit-slices,
     bounded sequence recurrences (`foSmallSeqExists`, combining a 10-bit-plane encoding for
     `⌊log₂(n - 1)⌋ < 528` with a two-level block-array encoding for `⌊log₂(n - 1)⌋ ≥ 528`),
     binary popcount (`foPopcount_spec`), and binary multiplication `TIMES(x, y, z)`
     (`foTimes_spec`), exact for every `n ≥ 1`.
3. **Unified Logic-to-Circuit Compiler (`FO[<, Bit] → AC⁰`, `FOM → TC⁰`, `FO + MOD_m → AC⁰[m]`):**
   - Compiles any `GenForm m 0` sentence `φ` into a `DLOGTIME`-uniform `BISCircuit` family of
     constant depth `≤ φ.depth` and polynomial size `n ^ (bitLen (formSize φ) + φ.qrank)`.
   - Proves `foBit_subset_dlogtimeAC0`, `foM_subset_dlogtimeTC0`, and `foMod_subset_dlogtimeAC0Mod`.
-/

namespace PNP.BIS90FirstOrderBitLogicCore
open PNP.BIS90DlogtimeUniformityCore

/-! ## Section 1: First-Order Word Logics (`FO[<, Bit]`, `FOM`, `FO + MOD_m`) -/
/-- Extends a `k`-variable assignment `env : Fin k → Fin n` with one fresh level-`k` value `v`. -/
def snocEnv {n k : Nat} (env : Fin k → Fin n) (v : Fin n) : Fin (k + 1) → Fin n :=
  fun i => if h : i.val < k then env ⟨i.val, h⟩ else v
/-- Extends a `k`-variable assignment `env : Fin k → Fin n` with `r` fresh values `vs`. -/
def appendEnv {n k r : Nat} (env : Fin k → Fin n) (vs : Fin r → Fin n) : Fin (k + r) → Fin n :=
  fun i => if h : i.val < k then env ⟨i.val, h⟩ else vs ⟨i.val - k, by omega⟩
/-- Lookup on an outer index `i < k` in `snocEnv env v` returns `env i`. -/
theorem snocEnv_lt {n k : Nat} (env : Fin k → Fin n) (v : Fin n) (i : Fin (k + 1)) (h : i.val < k) :
    snocEnv env v i = env ⟨i.val, h⟩ := by
  unfold snocEnv; simp [h]
/-- Lookup at the fresh top index `k` in `snocEnv env v` returns `v`. -/
@[simp] theorem snocEnv_last {n k : Nat} (env : Fin k → Fin n) (v : Fin n) :
    snocEnv env v ⟨k, Nat.lt_succ_self k⟩ = v := by
  unfold snocEnv; simp
/-- Lookup on a `castSucc` index `i.castSucc` in `snocEnv env v` returns `env i`. -/
@[simp] theorem snocEnv_castSucc {n k : Nat} (env : Fin k → Fin n) (v : Fin n) (i : Fin k) :
    snocEnv env v i.castSucc = env i := by
  unfold snocEnv; simp [i.isLt]
/-- Lookup at `Fin.last k` in `snocEnv env v` returns `v`. -/
@[simp] theorem snocEnv_finLast {n k : Nat} (env : Fin k → Fin n) (v : Fin n) :
    snocEnv env v (Fin.last k) = v := snocEnv_last env v
/-- Lookup on an outer index `i < k` in `appendEnv env vs` returns `env i`. -/
@[simp] theorem appendEnv_lt {n k r : Nat} (env : Fin k → Fin n) (vs : Fin r → Fin n)
    (i : Fin (k + r)) (h : i.val < k) :
    appendEnv env vs i = env ⟨i.val, h⟩ := by
  unfold appendEnv; simp [h]
/-- Lookup on a `castAdd` index in `appendEnv env vs` returns `env i`. -/
@[simp] theorem appendEnv_castAdd {n k r : Nat} (env : Fin k → Fin n) (vs : Fin r → Fin n)
    (i : Fin k) : appendEnv env vs (Fin.castAdd r i) = env i := by
  unfold appendEnv; simp [i.isLt]
/-- Lookup on a `natAdd` index in `appendEnv env vs` returns `vs t`. -/
@[simp] theorem appendEnv_natAdd {n k r : Nat} (env : Fin k → Fin n) (vs : Fin r → Fin n)
    (t : Fin r) : appendEnv env vs (Fin.natAdd k t) = vs t := by
  unfold appendEnv; have hnot : ¬ k + t.val < k := by omega
  simp only [Fin.natAdd, hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)
/-- Lookup at a fresh index `k + t` in `appendEnv env vs` returns `vs t`. -/
@[simp] theorem appendEnv_add {n k r : Nat} (env : Fin k → Fin n) (vs : Fin r → Fin n) (t : Fin r) :
    appendEnv env vs ⟨k + t.val, by have := t.isLt; omega⟩ = vs t := by
  unfold appendEnv; have hnot : ¬ k + t.val < k := by omega
  simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)
/-- Non-reducing left injection `Fin a → Fin (a + b)` for clean `appendEnv` simplification. -/
def finL {a b : Nat} (i : Fin a) : Fin (a + b) := Fin.castAdd b i
/-- Non-reducing right injection `Fin b → Fin (a + b)` for clean `appendEnv` simplification. -/
def finR (a : Nat) {b : Nat} (i : Fin b) : Fin (a + b) := Fin.natAdd a i
/-- Lookup on `finL i` in `appendEnv env vs` returns `env i`. -/
@[simp] theorem appendEnv_finL {n a b : Nat} (env : Fin a → Fin n) (vs : Fin b → Fin n) (i : Fin a) :
    appendEnv env vs (finL i) = env i := appendEnv_castAdd env vs i
/-- Lookup on `finR a i` in `appendEnv env vs` returns `vs i`. -/
@[simp] theorem appendEnv_finR {n a b : Nat} (env : Fin a → Fin n) (vs : Fin b → Fin n) (i : Fin b) :
    appendEnv env vs (finR a i) = vs i := appendEnv_natAdd env vs i
/-- `snocEnv` on top of `appendEnv` equals `appendEnv` with `snocEnv` on the suffix tuple. -/
theorem snocEnv_appendEnv {n k m : Nat} (env : Fin k → Fin n) (vs : Fin m → Fin n) (v : Fin n) :
    snocEnv (appendEnv env vs) v = appendEnv env (snocEnv vs v) := by
  funext i; unfold snocEnv appendEnv
  by_cases h1 : i.val < k
  · simp [h1, show i.val < k + m by omega]
  · by_cases h2 : i.val < k + m
    · simp [h1, h2, show i.val - k < m by omega]
    · simp [h1, h2, show ¬ i.val - k < m by omega]
/-- First-order logic `FO[<, Bit]` formula with `k` free variables (`0 .. k - 1`) over finite
binary words `w : Fin n → Bool`. -/
inductive FOForm : Nat → Type where
  | input {k : Nat} (x : Fin k) : FOForm k
  | eq {k : Nat} (x y : Fin k) : FOForm k
  | lt {k : Nat} (x y : Fin k) : FOForm k
  | bit {k : Nat} (x y : Fin k) : FOForm k
  | const {k : Nat} (b : Bool) : FOForm k
  | not {k : Nat} (φ : FOForm k) : FOForm k
  | and {k : Nat} (φ ψ : FOForm k) : FOForm k
  | or {k : Nat} (φ ψ : FOForm k) : FOForm k
  | ex {k : Nat} (φ : FOForm (k + 1)) : FOForm k
  | all {k : Nat} (φ : FOForm (k + 1)) : FOForm k
  deriving DecidableEq, Repr
/-- First-order logic with vector majority quantifiers `FOM` (`FO[<, Bit] + M`), corresponding to
`DLOGTIME`-uniform `TC⁰`. `maj r φ` binds `r` variables simultaneously and holds iff strictly more
than half (`2 * count > n ^ r`) of tuples `vs : Fin r → Fin n` satisfy `φ`. -/
inductive FOMForm : Nat → Type where
  | input {k : Nat} (x : Fin k) : FOMForm k
  | eq {k : Nat} (x y : Fin k) : FOMForm k
  | lt {k : Nat} (x y : Fin k) : FOMForm k
  | bit {k : Nat} (x y : Fin k) : FOMForm k
  | const {k : Nat} (b : Bool) : FOMForm k
  | not {k : Nat} (φ : FOMForm k) : FOMForm k
  | and {k : Nat} (φ ψ : FOMForm k) : FOMForm k
  | or {k : Nat} (φ ψ : FOMForm k) : FOMForm k
  | ex {k : Nat} (φ : FOMForm (k + 1)) : FOMForm k
  | all {k : Nat} (φ : FOMForm (k + 1)) : FOMForm k
  | maj {k : Nat} (r : Nat) (φ : FOMForm (k + r)) : FOMForm k
  deriving DecidableEq, Repr
/-- First-order logic with modular counting quantifiers `FO[<, Bit] + MOD_m`, corresponding to
`DLOGTIME`-uniform `AC⁰[m]`. `modQ r φ` holds iff the number of `r`-tuples satisfying `φ` is not
divisible by `m`. -/
inductive FOModForm (m : Nat) : Nat → Type where
  | input {k : Nat} (x : Fin k) : FOModForm m k
  | eq {k : Nat} (x y : Fin k) : FOModForm m k
  | lt {k : Nat} (x y : Fin k) : FOModForm m k
  | bit {k : Nat} (x y : Fin k) : FOModForm m k
  | const {k : Nat} (b : Bool) : FOModForm m k
  | not {k : Nat} (φ : FOModForm m k) : FOModForm m k
  | and {k : Nat} (φ ψ : FOModForm m k) : FOModForm m k
  | or {k : Nat} (φ ψ : FOModForm m k) : FOModForm m k
  | ex {k : Nat} (φ : FOModForm m (k + 1)) : FOModForm m k
  | all {k : Nat} (φ : FOModForm m (k + 1)) : FOModForm m k
  | modQ {k : Nat} (r : Nat) (φ : FOModForm m (k + r)) : FOModForm m k
  deriving DecidableEq, Repr
/-- Unified generalized first-order formula supporting `FO[<, Bit]`, `FOM`, and `FO + MOD_m`
for the unified logic-to-circuit compiler. -/
inductive GenForm (m : Nat) : Nat → Type where
  | input {k : Nat} (x : Fin k) : GenForm m k
  | eq {k : Nat} (x y : Fin k) : GenForm m k
  | lt {k : Nat} (x y : Fin k) : GenForm m k
  | bit {k : Nat} (x y : Fin k) : GenForm m k
  | const {k : Nat} (b : Bool) : GenForm m k
  | not {k : Nat} (φ : GenForm m k) : GenForm m k
  | and {k : Nat} (φ ψ : GenForm m k) : GenForm m k
  | or {k : Nat} (φ ψ : GenForm m k) : GenForm m k
  | ex {k : Nat} (φ : GenForm m (k + 1)) : GenForm m k
  | all {k : Nat} (φ : GenForm m (k + 1)) : GenForm m k
  | maj {k : Nat} (r : Nat) (φ : GenForm m (k + r)) : GenForm m k
  | modQ {k : Nat} (r : Nat) (φ : GenForm m (k + r)) : GenForm m k
  deriving DecidableEq, Repr
/-- Counts the number of `r`-tuples `vs : Fin r → Fin n` satisfying `P vs = true`, via
`encodeTuple`/`decodeTuple` over `Fin (n ^ r)`. -/
def countTuples {n r : Nat} (P : (Fin r → Fin n) → Bool) : Nat :=
  countFin (fun g : Fin (n ^ r) => P (decodeTuple g))
/-- Semantic evaluation of `FOForm k` on input word `w : Fin n → Bool` and assignment `env`. -/
def evalFO {n : Nat} (w : BitWord n) : {k : Nat} → (Fin k → Fin n) → FOForm k → Bool
  | _, env, .input x => w (env x)
  | _, env, .eq x y => decide (env x = env y)
  | _, env, .lt x y => decide ((env x).val < (env y).val)
  | _, env, .bit x y => bitPred (env x).val (env y).val
  | _, _, .const b => b
  | _, env, .not φ => !(evalFO w env φ)
  | _, env, .and φ ψ => evalFO w env φ && evalFO w env ψ
  | _, env, .or φ ψ => evalFO w env φ || evalFO w env ψ
  | _, env, .ex φ => finAnyBool (fun v : Fin n => evalFO w (snocEnv env v) φ)
  | _, env, .all φ => finAllBool (fun v : Fin n => evalFO w (snocEnv env v) φ)
/-- Semantic evaluation of `FOMForm k` on input word `w : Fin n → Bool` and assignment `env`. -/
def evalFOM {n : Nat} (w : BitWord n) : {k : Nat} → (Fin k → Fin n) → FOMForm k → Bool
  | _, env, .input x => w (env x)
  | _, env, .eq x y => decide (env x = env y)
  | _, env, .lt x y => decide ((env x).val < (env y).val)
  | _, env, .bit x y => bitPred (env x).val (env y).val
  | _, _, .const b => b
  | _, env, .not φ => !(evalFOM w env φ)
  | _, env, .and φ ψ => evalFOM w env φ && evalFOM w env ψ
  | _, env, .or φ ψ => evalFOM w env φ || evalFOM w env ψ
  | _, env, .ex φ => finAnyBool (fun v : Fin n => evalFOM w (snocEnv env v) φ)
  | _, env, .all φ => finAllBool (fun v : Fin n => evalFOM w (snocEnv env v) φ)
  | _, env, .maj r φ =>
      let trues := countTuples (n := n) (r := r) (fun vs => evalFOM w (appendEnv env vs) φ)
      decide (n ^ r + 1 ≤ 2 * trues)
/-- Semantic evaluation of `FOModForm m k` on input word `w : Fin n → Bool` and assignment `env`. -/
def evalFOMod {n m : Nat} (w : BitWord n) : {k : Nat} → (Fin k → Fin n) → FOModForm m k → Bool
  | _, env, .input x => w (env x)
  | _, env, .eq x y => decide (env x = env y)
  | _, env, .lt x y => decide ((env x).val < (env y).val)
  | _, env, .bit x y => bitPred (env x).val (env y).val
  | _, _, .const b => b
  | _, env, .not φ => !(evalFOMod w env φ)
  | _, env, .and φ ψ => evalFOMod w env φ && evalFOMod w env ψ
  | _, env, .or φ ψ => evalFOMod w env φ || evalFOMod w env ψ
  | _, env, .ex φ => finAnyBool (fun v : Fin n => evalFOMod w (snocEnv env v) φ)
  | _, env, .all φ => finAllBool (fun v : Fin n => evalFOMod w (snocEnv env v) φ)
  | _, env, .modQ r φ =>
      let trues := countTuples (n := n) (r := r) (fun vs => evalFOMod w (appendEnv env vs) φ)
      decide (trues % m ≠ 0)
/-- Semantic evaluation of `GenForm m k` on input word `w : Fin n → Bool` and assignment `env`. -/
def evalGen {n m : Nat} (w : BitWord n) : {k : Nat} → (Fin k → Fin n) → GenForm m k → Bool
  | _, env, .input x => w (env x)
  | _, env, .eq x y => decide (env x = env y)
  | _, env, .lt x y => decide ((env x).val < (env y).val)
  | _, env, .bit x y => bitPred (env x).val (env y).val
  | _, _, .const b => b
  | _, env, .not φ => !(evalGen w env φ)
  | _, env, .and φ ψ => evalGen w env φ && evalGen w env ψ
  | _, env, .or φ ψ => evalGen w env φ || evalGen w env ψ
  | _, env, .ex φ => finAnyBool (fun v : Fin n => evalGen w (snocEnv env v) φ)
  | _, env, .all φ => finAllBool (fun v : Fin n => evalGen w (snocEnv env v) φ)
  | _, env, .maj r φ =>
      let trues := countTuples (n := n) (r := r) (fun vs => evalGen w (appendEnv env vs) φ)
      decide (n ^ r + 1 ≤ 2 * trues)
  | _, env, .modQ r φ =>
      let trues := countTuples (n := n) (r := r) (fun vs => evalGen w (appendEnv env vs) φ)
      decide (trues % m ≠ 0)
/-- Quantifier rank (maximum total bound variables nested along any branch) of `FOForm`. -/
def FOForm.qrank : {k : Nat} → FOForm k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 0
  | _, .not φ => φ.qrank
  | _, .and φ ψ | _, .or φ ψ => max φ.qrank ψ.qrank
  | _, .ex φ | _, .all φ => 1 + φ.qrank
/-- Operator depth of `FOForm` (exact upper bound on compiled circuit depth). -/
def FOForm.depth : {k : Nat} → FOForm k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 0
  | _, .not φ | _, .ex φ | _, .all φ => 1 + φ.depth
  | _, .and φ ψ | _, .or φ ψ => 1 + max φ.depth ψ.depth
/-- Formula AST size (total number of subformula occurrences) of `FOForm`. -/
def FOForm.formSize : {k : Nat} → FOForm k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 1
  | _, .not φ | _, .ex φ | _, .all φ => 1 + φ.formSize
  | _, .and φ ψ | _, .or φ ψ => 1 + φ.formSize + ψ.formSize
/-- Quantifier rank of `FOMForm`. -/
def FOMForm.qrank : {k : Nat} → FOMForm k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 0
  | _, .not φ => φ.qrank
  | _, .and φ ψ | _, .or φ ψ => max φ.qrank ψ.qrank
  | _, .ex φ | _, .all φ => 1 + φ.qrank
  | _, .maj r φ => r + φ.qrank
/-- Operator depth of `FOMForm`. -/
def FOMForm.depth : {k : Nat} → FOMForm k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 0
  | _, .not φ | _, .ex φ | _, .all φ | _, .maj _ φ => 1 + φ.depth
  | _, .and φ ψ | _, .or φ ψ => 1 + max φ.depth ψ.depth
/-- Formula AST size of `FOMForm`. -/
def FOMForm.formSize : {k : Nat} → FOMForm k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 1
  | _, .not φ | _, .ex φ | _, .all φ | _, .maj _ φ => 1 + φ.formSize
  | _, .and φ ψ | _, .or φ ψ => 1 + φ.formSize + ψ.formSize
/-- Quantifier rank of `FOModForm m`. -/
def FOModForm.qrank {m : Nat} : {k : Nat} → FOModForm m k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 0
  | _, .not φ => φ.qrank
  | _, .and φ ψ | _, .or φ ψ => max φ.qrank ψ.qrank
  | _, .ex φ | _, .all φ => 1 + φ.qrank
  | _, .modQ r φ => r + φ.qrank
/-- Operator depth of `FOModForm m`. -/
def FOModForm.depth {m : Nat} : {k : Nat} → FOModForm m k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 0
  | _, .not φ | _, .ex φ | _, .all φ | _, .modQ _ φ => 1 + φ.depth
  | _, .and φ ψ | _, .or φ ψ => 1 + max φ.depth ψ.depth
/-- Formula AST size of `FOModForm m`. -/
def FOModForm.formSize {m : Nat} : {k : Nat} → FOModForm m k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 1
  | _, .not φ | _, .ex φ | _, .all φ | _, .modQ _ φ => 1 + φ.formSize
  | _, .and φ ψ | _, .or φ ψ => 1 + φ.formSize + ψ.formSize
/-- Quantifier rank of `GenForm m`. -/
def GenForm.qrank {m : Nat} : {k : Nat} → GenForm m k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 0
  | _, .not φ => φ.qrank
  | _, .and φ ψ | _, .or φ ψ => max φ.qrank ψ.qrank
  | _, .ex φ | _, .all φ => 1 + φ.qrank
  | _, .maj r φ | _, .modQ r φ => r + φ.qrank
/-- Operator depth of `GenForm m`. -/
def GenForm.depth {m : Nat} : {k : Nat} → GenForm m k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 0
  | _, .not φ | _, .ex φ | _, .all φ | _, .maj _ φ | _, .modQ _ φ => 1 + φ.depth
  | _, .and φ ψ | _, .or φ ψ => 1 + max φ.depth ψ.depth
/-- Formula AST size of `GenForm m`. -/
def GenForm.formSize {m : Nat} : {k : Nat} → GenForm m k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => 1
  | _, .not φ | _, .ex φ | _, .all φ | _, .maj _ φ | _, .modQ _ φ => 1 + φ.formSize
  | _, .and φ ψ | _, .or φ ψ => 1 + φ.formSize + ψ.formSize
/-- `GenForm.formSize` is always strictly positive (`≥ 1`). -/
theorem GenForm.formSize_pos {m : Nat} : ∀ {k : Nat} (φ : GenForm m k), 0 < φ.formSize
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .bit _ _ | _, .const _ => Nat.zero_lt_one
  | _, .not _ | _, .ex _ | _, .all _ | _, .maj _ _ | _, .modQ _ _ => by unfold GenForm.formSize; omega
  | _, .and _ _ | _, .or _ _ => by unfold GenForm.formSize; omega
/-- Embeds `FOForm` into `FOMForm`. -/
def FOForm.toFOM : {k : Nat} → FOForm k → FOMForm k
  | _, .input x => .input x | _, .eq x y => .eq x y | _, .lt x y => .lt x y
  | _, .bit x y => .bit x y | _, .const b => .const b | _, .not φ => .not φ.toFOM
  | _, .and φ ψ => .and φ.toFOM ψ.toFOM | _, .or φ ψ => .or φ.toFOM ψ.toFOM
  | _, .ex φ => .ex φ.toFOM | _, .all φ => .all φ.toFOM
/-- Embeds `FOForm` into `FOModForm m`. -/
def FOForm.toFOMod (m : Nat) : {k : Nat} → FOForm k → FOModForm m k
  | _, .input x => .input x | _, .eq x y => .eq x y | _, .lt x y => .lt x y
  | _, .bit x y => .bit x y | _, .const b => .const b | _, .not φ => .not (φ.toFOMod m)
  | _, .and φ ψ => .and (φ.toFOMod m) (ψ.toFOMod m) | _, .or φ ψ => .or (φ.toFOMod m) (ψ.toFOMod m)
  | _, .ex φ => .ex (φ.toFOMod m) | _, .all φ => .all (φ.toFOMod m)
/-- Embeds `FOForm` into `GenForm 2`. -/
def FOForm.toGen : {k : Nat} → FOForm k → GenForm 2 k
  | _, .input x => .input x | _, .eq x y => .eq x y | _, .lt x y => .lt x y
  | _, .bit x y => .bit x y | _, .const b => .const b | _, .not φ => .not φ.toGen
  | _, .and φ ψ => .and φ.toGen ψ.toGen | _, .or φ ψ => .or φ.toGen ψ.toGen
  | _, .ex φ => .ex φ.toGen | _, .all φ => .all φ.toGen
/-- Embeds `FOMForm` into `GenForm 2`. -/
def FOMForm.toGen : {k : Nat} → FOMForm k → GenForm 2 k
  | _, .input x => .input x | _, .eq x y => .eq x y | _, .lt x y => .lt x y
  | _, .bit x y => .bit x y | _, .const b => .const b | _, .not φ => .not φ.toGen
  | _, .and φ ψ => .and φ.toGen ψ.toGen | _, .or φ ψ => .or φ.toGen ψ.toGen
  | _, .ex φ => .ex φ.toGen | _, .all φ => .all φ.toGen | _, .maj r φ => .maj r φ.toGen
/-- Embeds `FOModForm m` into `GenForm m`. -/
def FOModForm.toGen {m : Nat} : {k : Nat} → FOModForm m k → GenForm m k
  | _, .input x => .input x | _, .eq x y => .eq x y | _, .lt x y => .lt x y
  | _, .bit x y => .bit x y | _, .const b => .const b | _, .not φ => .not φ.toGen
  | _, .and φ ψ => .and φ.toGen ψ.toGen | _, .or φ ψ => .or φ.toGen ψ.toGen
  | _, .ex φ => .ex φ.toGen | _, .all φ => .all φ.toGen | _, .modQ r φ => .modQ r φ.toGen
/-- `FOForm.toFOM` preserves semantics. -/
theorem evalFOM_toFOM {n : Nat} (w : BitWord n) :
    ∀ {k : Nat} (env : Fin k → Fin n) (φ : FOForm k), evalFOM w env φ.toFOM = evalFO w env φ
  | _, _, .input _ | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .bit _ _ | _, _, .const _ => rfl
  | _, env, .not φ => congrArg (!·) (evalFOM_toFOM w env φ)
  | _, env, .and φ ψ => congr (congrArg (· && ·) (evalFOM_toFOM w env φ)) (evalFOM_toFOM w env ψ)
  | _, env, .or φ ψ => congr (congrArg (· || ·) (evalFOM_toFOM w env φ)) (evalFOM_toFOM w env ψ)
  | _, env, .ex φ => congrArg finAnyBool (funext fun v => evalFOM_toFOM w (snocEnv env v) φ)
  | _, env, .all φ => congrArg finAllBool (funext fun v => evalFOM_toFOM w (snocEnv env v) φ)
/-- `FOForm.toFOMod` preserves semantics. -/
theorem evalFOMod_toFOMod {n m : Nat} (w : BitWord n) :
    ∀ {k : Nat} (env : Fin k → Fin n) (φ : FOForm k),
      evalFOMod w env (φ.toFOMod m) = evalFO w env φ
  | _, _, .input _ | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .bit _ _ | _, _, .const _ => rfl
  | _, env, .not φ => congrArg (!·) (evalFOMod_toFOMod w env φ)
  | _, env, .and φ ψ =>
      congr (congrArg (· && ·) (evalFOMod_toFOMod w env φ)) (evalFOMod_toFOMod w env ψ)
  | _, env, .or φ ψ =>
      congr (congrArg (· || ·) (evalFOMod_toFOMod w env φ)) (evalFOMod_toFOMod w env ψ)
  | _, env, .ex φ => congrArg finAnyBool (funext fun v => evalFOMod_toFOMod w (snocEnv env v) φ)
  | _, env, .all φ => congrArg finAllBool (funext fun v => evalFOMod_toFOMod w (snocEnv env v) φ)
/-- `FOForm.toGen` preserves semantics, quantifier rank, depth, and formula size. -/
theorem evalGen_toGen_FO {n : Nat} (w : BitWord n) :
    ∀ {k : Nat} (env : Fin k → Fin n) (φ : FOForm k), evalGen w env φ.toGen = evalFO w env φ
  | _, _, .input _ | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .bit _ _ | _, _, .const _ => rfl
  | _, env, .not φ => congrArg (!·) (evalGen_toGen_FO w env φ)
  | _, env, .and φ ψ => congr (congrArg (· && ·) (evalGen_toGen_FO w env φ)) (evalGen_toGen_FO w env ψ)
  | _, env, .or φ ψ => congr (congrArg (· || ·) (evalGen_toGen_FO w env φ)) (evalGen_toGen_FO w env ψ)
  | _, env, .ex φ => congrArg finAnyBool (funext fun v => evalGen_toGen_FO w (snocEnv env v) φ)
  | _, env, .all φ => congrArg finAllBool (funext fun v => evalGen_toGen_FO w (snocEnv env v) φ)
/-- `FOMForm.toGen` preserves semantics. -/
theorem evalGen_toGen_FOM {n : Nat} (w : BitWord n) :
    ∀ {k : Nat} (env : Fin k → Fin n) (φ : FOMForm k), evalGen w env φ.toGen = evalFOM w env φ
  | _, _, .input _ | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .bit _ _ | _, _, .const _ => rfl
  | _, env, .not φ => congrArg (!·) (evalGen_toGen_FOM w env φ)
  | _, env, .and φ ψ => congr (congrArg (· && ·) (evalGen_toGen_FOM w env φ)) (evalGen_toGen_FOM w env ψ)
  | _, env, .or φ ψ => congr (congrArg (· || ·) (evalGen_toGen_FOM w env φ)) (evalGen_toGen_FOM w env ψ)
  | _, env, .ex φ => congrArg finAnyBool (funext fun v => evalGen_toGen_FOM w (snocEnv env v) φ)
  | _, env, .all φ => congrArg finAllBool (funext fun v => evalGen_toGen_FOM w (snocEnv env v) φ)
  | _, env, .maj r φ => by
      unfold FOMForm.toGen evalGen evalFOM countTuples; dsimp only
      rw [countFin_congr (fun g => evalGen_toGen_FOM w (appendEnv env (decodeTuple g)) φ)]
/-- `FOModForm.toGen` preserves semantics. -/
theorem evalGen_toGen_FOMod {n m : Nat} (w : BitWord n) :
    ∀ {k : Nat} (env : Fin k → Fin n) (φ : FOModForm m k), evalGen w env φ.toGen = evalFOMod w env φ
  | _, _, .input _ | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .bit _ _ | _, _, .const _ => rfl
  | _, env, .not φ => congrArg (!·) (evalGen_toGen_FOMod w env φ)
  | _, env, .and φ ψ =>
      congr (congrArg (· && ·) (evalGen_toGen_FOMod w env φ)) (evalGen_toGen_FOMod w env ψ)
  | _, env, .or φ ψ =>
      congr (congrArg (· || ·) (evalGen_toGen_FOMod w env φ)) (evalGen_toGen_FOMod w env ψ)
  | _, env, .ex φ => congrArg finAnyBool (funext fun v => evalGen_toGen_FOMod w (snocEnv env v) φ)
  | _, env, .all φ => congrArg finAllBool (funext fun v => evalGen_toGen_FOMod w (snocEnv env v) φ)
  | _, env, .modQ r φ => by
      unfold FOModForm.toGen evalGen evalFOMod countTuples; dsimp only
      rw [countFin_congr (fun g => evalGen_toGen_FOMod w (appendEnv env (decodeTuple g)) φ)]
/-- Empty variable assignment `Fin 0 → Fin n` for evaluating closed sentences. -/
def emptyEnv (n : Nat) : Fin 0 → Fin n := Fin.elim0
/-- Language class `FO[<, Bit]`: word languages decided on all `n ≥ 2` by a closed `FOForm 0`. -/
def InFOBit (L : WordLang) : Prop :=
  ∃ φ : FOForm 0, ∀ n, 2 ≤ n → ∀ w : BitWord n, evalFO w (emptyEnv n) φ = L n w
/-- Language class `FOM` (`FO[<, Bit] + M`): word languages decided on `n ≥ 2` by `FOMForm 0`. -/
def InFOM (L : WordLang) : Prop :=
  ∃ φ : FOMForm 0, ∀ n, 2 ≤ n → ∀ w : BitWord n, evalFOM w (emptyEnv n) φ = L n w
/-- Language class `FO + MOD_m`: word languages decided on `n ≥ 2` by `FOModForm m 0`. -/
def InFOMod (m : Nat) (L : WordLang) : Prop :=
  ∃ φ : FOModForm m 0, ∀ n, 2 ≤ n → ∀ w : BitWord n, evalFOMod w (emptyEnv n) φ = L n w
/-- Every `FO[<, Bit]` language belongs to `FOM`. -/
theorem foBit_subset_foM {L : WordLang} (h : InFOBit L) : InFOM L := by
  rcases h with ⟨φ, hφ⟩; exact ⟨φ.toFOM, fun n hn w => (evalFOM_toFOM w (emptyEnv n) φ).trans (hφ n hn w)⟩
/-- Every `FO[<, Bit]` language belongs to `FO + MOD_m`. -/
theorem foBit_subset_foMod {m : Nat} {L : WordLang} (h : InFOBit L) : InFOMod m L := by
  rcases h with ⟨φ, hφ⟩; exact ⟨φ.toFOMod m, fun n hn w => (evalFOMod_toFOMod w (emptyEnv n) φ).trans (hφ n hn w)⟩
/-- Substitution of free variables along `σ : Fin k → Fin k'` in `FOForm k`. -/
def FOForm.subst : {k k' : Nat} → (Fin k → Fin k') → FOForm k → FOForm k'
  | _, _, σ, .input x => .input (σ x)
  | _, _, σ, .eq x y => .eq (σ x) (σ y)
  | _, _, σ, .lt x y => .lt (σ x) (σ y)
  | _, _, σ, .bit x y => .bit (σ x) (σ y)
  | _, _, _, .const b => .const b
  | _, _, σ, .not φ => .not (φ.subst σ)
  | _, _, σ, .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | k, k', σ, .ex φ =>
      .ex (φ.subst (fun i => if h : i.val < k then (σ ⟨i.val, h⟩).castSucc else Fin.last k'))
  | k, k', σ, .all φ =>
      .all (φ.subst (fun i => if h : i.val < k then (σ ⟨i.val, h⟩).castSucc else Fin.last k'))
/-- Substitution commutes with `evalFO`. -/
theorem evalFO_subst {n : Nat} (w : BitWord n) :
    ∀ {k k' : Nat} (σ : Fin k → Fin k') (env : Fin k' → Fin n) (φ : FOForm k),
      evalFO w env (φ.subst σ) = evalFO w (fun i => env (σ i)) φ
  | _, _, _, _, .input _ | _, _, _, _, .eq _ _ | _, _, _, _, .lt _ _
  | _, _, _, _, .bit _ _ | _, _, _, _, .const _ => rfl
  | _, _, σ, env, .not φ => congrArg (!·) (evalFO_subst w σ env φ)
  | _, _, σ, env, .and φ ψ =>
      congr (congrArg (· && ·) (evalFO_subst w σ env φ)) (evalFO_subst w σ env ψ)
  | _, _, σ, env, .or φ ψ =>
      congr (congrArg (· || ·) (evalFO_subst w σ env φ)) (evalFO_subst w σ env ψ)
  | k, k', σ, env, .ex φ => by
      unfold FOForm.subst evalFO; congr 1; funext v; rw [evalFO_subst w _ (snocEnv env v) φ]; congr 1; funext i
      by_cases hi : i.val < k
      · simp [hi, snocEnv, (σ ⟨i.val, hi⟩).isLt]
      · simp [hi, snocEnv, Fin.last]
  | k, k', σ, env, .all φ => by
      unfold FOForm.subst evalFO; congr 1; funext v; rw [evalFO_subst w _ (snocEnv env v) φ]; congr 1; funext i
      by_cases hi : i.val < k
      · simp [hi, snocEnv, (σ ⟨i.val, hi⟩).isLt]
      · simp [hi, snocEnv, Fin.last]
/-- Substitution of free variables along `σ : Fin k → Fin k'` in `FOMForm k`. -/
def FOMForm.subst : {k k' : Nat} → (Fin k → Fin k') → FOMForm k → FOMForm k'
  | _, _, σ, .input x => .input (σ x)
  | _, _, σ, .eq x y => .eq (σ x) (σ y)
  | _, _, σ, .lt x y => .lt (σ x) (σ y)
  | _, _, σ, .bit x y => .bit (σ x) (σ y)
  | _, _, _, .const b => .const b
  | _, _, σ, .not φ => .not (φ.subst σ)
  | _, _, σ, .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | k, k', σ, .ex φ =>
      .ex (φ.subst (fun i => if h : i.val < k then (σ ⟨i.val, h⟩).castSucc else Fin.last k'))
  | k, k', σ, .all φ =>
      .all (φ.subst (fun i => if h : i.val < k then (σ ⟨i.val, h⟩).castSucc else Fin.last k'))
  | k, k', σ, .maj r φ =>
      .maj r (φ.subst (fun i =>
        if h : i.val < k then ⟨(σ ⟨i.val, h⟩).val, by have := (σ ⟨i.val, h⟩).isLt; omega⟩
        else ⟨k' + (i.val - k), by omega⟩))
/-- Substitution commutes with `evalFOM`. -/
theorem evalFOM_subst {n : Nat} (w : BitWord n) :
    ∀ {k k' : Nat} (σ : Fin k → Fin k') (env : Fin k' → Fin n) (φ : FOMForm k),
      evalFOM w env (φ.subst σ) = evalFOM w (fun i => env (σ i)) φ
  | _, _, _, _, .input _ | _, _, _, _, .eq _ _ | _, _, _, _, .lt _ _
  | _, _, _, _, .bit _ _ | _, _, _, _, .const _ => rfl
  | _, _, σ, env, .not φ => congrArg (!·) (evalFOM_subst w σ env φ)
  | _, _, σ, env, .and φ ψ =>
      congr (congrArg (· && ·) (evalFOM_subst w σ env φ)) (evalFOM_subst w σ env ψ)
  | _, _, σ, env, .or φ ψ =>
      congr (congrArg (· || ·) (evalFOM_subst w σ env φ)) (evalFOM_subst w σ env ψ)
  | k, k', σ, env, .ex φ => by
      unfold FOMForm.subst evalFOM; congr 1; funext v; rw [evalFOM_subst w _ (snocEnv env v) φ]; congr 1; funext i
      by_cases hi : i.val < k
      · simp [hi, snocEnv, (σ ⟨i.val, hi⟩).isLt]
      · simp [hi, snocEnv, Fin.last]
  | k, k', σ, env, .all φ => by
      unfold FOMForm.subst evalFOM; congr 1; funext v; rw [evalFOM_subst w _ (snocEnv env v) φ]; congr 1; funext i
      by_cases hi : i.val < k
      · simp [hi, snocEnv, (σ ⟨i.val, hi⟩).isLt]
      · simp [hi, snocEnv, Fin.last]
  | k, k', σ, env, .maj r φ => by
      unfold FOMForm.subst evalFOM countTuples; dsimp only; rw [countFin_congr (fun g => ?_)]
      rw [evalFOM_subst w _ (appendEnv env (decodeTuple g)) φ]; congr 1; funext i
      by_cases hi : i.val < k
      · simp [hi, appendEnv, (σ ⟨i.val, hi⟩).isLt]
      · have hnot : ¬ k' + (i.val - k) < k' := by omega
        simp only [hi, ↓reduceDIte, appendEnv, hnot]; congr 1; exact Fin.ext (by simp)
/-- Substitution of free variables along `σ : Fin k → Fin k'` in `FOModForm m k`. -/
def FOModForm.subst {m : Nat} : {k k' : Nat} → (Fin k → Fin k') → FOModForm m k → FOModForm m k'
  | _, _, σ, .input x => .input (σ x)
  | _, _, σ, .eq x y => .eq (σ x) (σ y)
  | _, _, σ, .lt x y => .lt (σ x) (σ y)
  | _, _, σ, .bit x y => .bit (σ x) (σ y)
  | _, _, _, .const b => .const b
  | _, _, σ, .not φ => .not (φ.subst σ)
  | _, _, σ, .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | k, k', σ, .ex φ =>
      .ex (φ.subst (fun i => if h : i.val < k then (σ ⟨i.val, h⟩).castSucc else Fin.last k'))
  | k, k', σ, .all φ =>
      .all (φ.subst (fun i => if h : i.val < k then (σ ⟨i.val, h⟩).castSucc else Fin.last k'))
  | k, k', σ, .modQ r φ =>
      .modQ r (φ.subst (fun i =>
        if h : i.val < k then ⟨(σ ⟨i.val, h⟩).val, by have := (σ ⟨i.val, h⟩).isLt; omega⟩
        else ⟨k' + (i.val - k), by omega⟩))
/-- Substitution commutes with `evalFOMod`. -/
theorem evalFOMod_subst {n m : Nat} (w : BitWord n) :
    ∀ {k k' : Nat} (σ : Fin k → Fin k') (env : Fin k' → Fin n) (φ : FOModForm m k),
      evalFOMod w env (φ.subst σ) = evalFOMod w (fun i => env (σ i)) φ
  | _, _, _, _, .input _ | _, _, _, _, .eq _ _ | _, _, _, _, .lt _ _
  | _, _, _, _, .bit _ _ | _, _, _, _, .const _ => rfl
  | _, _, σ, env, .not φ => congrArg (!·) (evalFOMod_subst w σ env φ)
  | _, _, σ, env, .and φ ψ =>
      congr (congrArg (· && ·) (evalFOMod_subst w σ env φ)) (evalFOMod_subst w σ env ψ)
  | _, _, σ, env, .or φ ψ =>
      congr (congrArg (· || ·) (evalFOMod_subst w σ env φ)) (evalFOMod_subst w σ env ψ)
  | k, k', σ, env, .ex φ => by
      unfold FOModForm.subst evalFOMod; congr 1; funext v; rw [evalFOMod_subst w _ (snocEnv env v) φ]; congr 1; funext i
      by_cases hi : i.val < k
      · simp [hi, snocEnv, (σ ⟨i.val, hi⟩).isLt]
      · simp [hi, snocEnv, Fin.last]
  | k, k', σ, env, .all φ => by
      unfold FOModForm.subst evalFOMod; congr 1; funext v; rw [evalFOMod_subst w _ (snocEnv env v) φ]; congr 1; funext i
      by_cases hi : i.val < k
      · simp [hi, snocEnv, (σ ⟨i.val, hi⟩).isLt]
      · simp [hi, snocEnv, Fin.last]
  | k, k', σ, env, .modQ r φ => by
      unfold FOModForm.subst evalFOMod countTuples; dsimp only; rw [countFin_congr (fun g => ?_)]
      rw [evalFOMod_subst w _ (appendEnv env (decodeTuple g)) φ]; congr 1; funext i
      by_cases hi : i.val < k
      · simp [hi, appendEnv, (σ ⟨i.val, hi⟩).isLt]
      · have hnot : ¬ k' + (i.val - k) < k' := by omega
        simp only [hi, ↓reduceDIte, appendEnv, hnot]; congr 1; exact Fin.ext (by simp)
/-- Compositional `FO[<, Bit]` definability of a `k`-ary word-dependent predicate on all `n ≥ 1`. -/
def FODef {k : Nat} (P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop) : Prop :=
  ∃ φ : FOForm k, ∀ (n : Nat) (w : BitWord n) (env : Fin k → Fin n),
    evalFO w env φ = true ↔ P n w env
/-- Pure arithmetic `FO[<, Bit]` definability (independent of the input word `w`). -/
def FOArithDef {k : Nat} (P : (n : Nat) → (Fin k → Fin n) → Prop) : Prop :=
  FODef (fun n _ env => P n env)
/-- Compositional `FOM` definability of a `k`-ary predicate on all `n ≥ 1`. -/
def FOMDef {k : Nat} (P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop) : Prop :=
  ∃ φ : FOMForm k, ∀ (n : Nat) (w : BitWord n) (env : Fin k → Fin n),
    evalFOM w env φ = true ↔ P n w env
/-- Compositional `FO + MOD_m` definability of a `k`-ary predicate on all `n ≥ 1`. -/
def FOModDef (m : Nat) {k : Nat} (P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop) : Prop :=
  ∃ φ : FOModForm m k, ∀ (n : Nat) (w : BitWord n) (env : Fin k → Fin n),
    evalFOMod w env φ = true ↔ P n w env
/-- Every `FODef` predicate is `FOMDef`. -/
theorem FODef.toFOM {k : Nat} {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (h : FODef P) : FOMDef P := by
  rcases h with ⟨φ, hφ⟩; exact ⟨φ.toFOM, fun n w env => by rw [evalFOM_toFOM]; exact hφ n w env⟩
/-- Every `FODef` predicate is `FOModDef m`. -/
theorem FODef.toFOMod (m : Nat) {k : Nat} {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (h : FODef P) : FOModDef m P := by
  rcases h with ⟨φ, hφ⟩; exact ⟨φ.toFOMod m, fun n w env => by rw [evalFOMod_toFOMod]; exact hφ n w env⟩
/-- Equivalence transport for `FODef`. -/
theorem FODef.ofIff {k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FODef P) (h : ∀ n w env, P n w env ↔ Q n w env) : FODef Q := by
  rcases hP with ⟨φ, hφ⟩; exact ⟨φ, fun n w env => (hφ n w env).trans (h n w env)⟩
/-- Variable substitution for `FODef`. -/
theorem FODef.comp {k k' : Nat} {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FODef P) (σ : Fin k → Fin k') :
    FODef (fun n w env => P n w (fun i => env (σ i))) := by
  rcases hP with ⟨φ, hφ⟩; exact ⟨φ.subst σ, fun n w env => by rw [evalFO_subst]; exact hφ n w _⟩
/-- Input-bit atom `w (env x) = true` is `FODef`. -/
theorem FODef.input {k : Nat} (x : Fin k) : FODef (fun _ w env => w (env x) = true) :=
  ⟨.input x, fun _ _ _ => Iff.rfl⟩
/-- Equality atom `env x = env y` is `FODef`. -/
theorem FODef.eq {k : Nat} (x y : Fin k) : FODef (fun _ _ env => env x = env y) :=
  ⟨.eq x y, fun _ _ _ => decide_eq_true_iff⟩
/-- Order atom `(env x).val < (env y).val` is `FODef`. -/
theorem FODef.lt {k : Nat} (x y : Fin k) : FODef (fun _ _ env => (env x).val < (env y).val) :=
  ⟨.lt x y, fun _ _ _ => decide_eq_true_iff⟩
/-- Bit atom `bitPred (env x).val (env y).val = true` is `FODef`. -/
theorem FODef.bit {k : Nat} (x y : Fin k) :
    FODef (fun _ _ env => bitPred (env x).val (env y).val = true) :=
  ⟨.bit x y, fun _ _ _ => Iff.rfl⟩
/-- Constant `True` is `FODef`. -/
theorem FODef.true {k : Nat} : FODef (k := k) (fun _ _ _ => True) :=
  ⟨.const Bool.true, fun _ _ _ => by simp [evalFO]⟩
/-- Constant `False` is `FODef`. -/
theorem FODef.false {k : Nat} : FODef (k := k) (fun _ _ _ => False) :=
  ⟨.const Bool.false, fun _ _ _ => by simp [evalFO]⟩
/-- Negation preserves `FODef`. -/
theorem FODef.not {k : Nat} {P : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FODef P) : FODef (fun n w env => ¬ P n w env) := by
  rcases hP with ⟨φ, hφ⟩; refine ⟨.not φ, fun n w env => ?_⟩; simp only [evalFO, Bool.not_eq_true', ← hφ n w env]
  cases evalFO w env φ <;> simp
/-- Conjunction preserves `FODef`. -/
theorem FODef.and {k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FODef P) (hQ : FODef Q) : FODef (fun n w env => P n w env ∧ Q n w env) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩
  exact ⟨.and φ ψ, fun n w env => by simp [evalFO, hφ n w env, hψ n w env]⟩
/-- Disjunction preserves `FODef`. -/
theorem FODef.or {k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FODef P) (hQ : FODef Q) : FODef (fun n w env => P n w env ∨ Q n w env) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩
  exact ⟨.or φ ψ, fun n w env => by simp [evalFO, hφ n w env, hψ n w env]⟩
/-- Implication preserves `FODef`. -/
theorem FODef.imp {k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FODef P) (hQ : FODef Q) : FODef (fun n w env => P n w env → Q n w env) :=
  (hP.not.or hQ).ofIff (fun _ _ _ => ⟨fun h hp => h.elim (fun hn => absurd hp hn) id,
    fun h => Classical.em _ |>.elim (fun hp => Or.inr (h hp)) Or.inl⟩)
/-- Bi-implication preserves `FODef`. -/
theorem FODef.iff {k : Nat} {P Q : (n : Nat) → BitWord n → (Fin k → Fin n) → Prop}
    (hP : FODef P) (hQ : FODef Q) : FODef (fun n w env => P n w env ↔ Q n w env) :=
  ((hP.imp hQ).and (hQ.imp hP)).ofIff (fun _ _ _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩)
/-- Existential quantification over `Fin n` preserves `FODef`. -/
theorem FODef.ex {k : Nat} {P : (n : Nat) → BitWord n → (Fin (k + 1) → Fin n) → Prop}
    (hP : FODef P) : FODef (fun n w env => ∃ v : Fin n, P n w (snocEnv env v)) := by
  rcases hP with ⟨φ, hφ⟩; exact ⟨.ex φ, fun n w env => by simp [evalFO, finAnyBool_iff, hφ]⟩
/-- Universal quantification over `Fin n` preserves `FODef`. -/
theorem FODef.all {k : Nat} {P : (n : Nat) → BitWord n → (Fin (k + 1) → Fin n) → Prop}
    (hP : FODef P) : FODef (fun n w env => ∀ v : Fin n, P n w (snocEnv env v)) := by
  rcases hP with ⟨φ, hφ⟩; exact ⟨.all φ, fun n w env => by simp [evalFO, finAllBool_iff, hφ]⟩
/-- Finite conjunction over `Fin m` preserves `FODef`. -/
theorem FODef.finAll {k m : Nat}
    (Ps : Fin m → (n : Nat) → BitWord n → (Fin k → Fin n) → Prop)
    (hPs : ∀ i, FODef (Ps i)) :
    FODef (fun n w env => ∀ i : Fin m, Ps i n w env) := by
  induction m with
  | zero => exact FODef.true.ofIff (fun _ _ _ => ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩)
  | succ m ih =>
      refine ((ih (fun i => Ps i.castSucc) (fun i => hPs i.castSucc)).and (hPs (Fin.last m))).ofIff ?_
      intro n w env; constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hlt : i.val < m
        · exact h1 ⟨i.val, hlt⟩
        · have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; have := i.isLt; omega)
          exact heq ▸ h2
      · intro hall; exact ⟨fun i => hall i.castSucc, hall (Fin.last m)⟩
/-- Finite disjunction over `Fin m` preserves `FODef`. -/
theorem FODef.finAny {k m : Nat}
    (Ps : Fin m → (n : Nat) → BitWord n → (Fin k → Fin n) → Prop)
    (hPs : ∀ i, FODef (Ps i)) :
    FODef (fun n w env => ∃ i : Fin m, Ps i n w env) := by
  induction m with
  | zero => exact FODef.false.ofIff (fun _ _ _ => ⟨False.elim, fun ⟨i, _⟩ => Fin.elim0 i⟩)
  | succ m ih =>
      refine ((ih (fun i => Ps i.castSucc) (fun i => hPs i.castSucc)).or (hPs (Fin.last m))).ofIff ?_
      intro n w env; constructor
      · rintro (⟨i, hi⟩ | hlast)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last m, hlast⟩
      · rintro ⟨i, hi⟩
        by_cases hlt : i.val < m
        · exact Or.inl ⟨⟨i.val, hlt⟩, hi⟩
        · have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; have := i.isLt; omega); exact Or.inr (heq ▸ hi)
/-- Existential quantification over a tuple `vs : Fin m → Fin n` preserves `FODef`. -/
theorem FODef.exTuple {k : Nat} : ∀ {m : Nat}
    {P : (n : Nat) → BitWord n → (Fin (k + m) → Fin n) → Prop},
    FODef P → FODef (fun n w env => ∃ vs : Fin m → Fin n, P n w (appendEnv env vs))
  | 0, P, hP => hP.ofIff (fun n w env => by
      have heq : appendEnv env (Fin.elim0 : Fin 0 → Fin n) = env :=
        funext fun i => by simp [appendEnv]
      exact ⟨fun h => ⟨Fin.elim0, heq.symm ▸ h⟩, fun ⟨vs, h⟩ => by
        have hvs : vs = Fin.elim0 := funext fun i => Fin.elim0 i; rw [hvs, heq] at h; exact h⟩)
  | m + 1, P, hP => by
      refine (FODef.exTuple (m := m) hP.ex).ofIff (fun n w env => ?_)
      constructor
      · rintro ⟨vs, v, h⟩
        exact ⟨snocEnv vs v, by rw [← snocEnv_appendEnv]; exact h⟩
      · rintro ⟨vs, h⟩
        refine ⟨fun i => vs i.castSucc, vs ⟨m, Nat.lt_succ_self m⟩, ?_⟩; rw [snocEnv_appendEnv]
        have hvs : snocEnv (fun i : Fin m => vs i.castSucc) (vs ⟨m, Nat.lt_succ_self m⟩) = vs :=
          funext fun i => by
            unfold snocEnv; by_cases hi : i.val < m
            · simp [hi]
            · simp only [hi, ↓reduceDIte]; congr 1; have hilt := i.isLt; exact Fin.ext (by change m = i.val; omega)
        rw [hvs]; exact h
/-- Converts a closed (`k = 0`) `FODef` predicate deciding `L n w = true` into `InFOBit L`. -/
theorem FODef.toInFOBit {L : WordLang}
    (h : FODef (k := 0) (fun n w _ => L n w = Bool.true)) : InFOBit L := by
  rcases h with ⟨φ, hφ⟩; refine ⟨φ, fun n _ w => ?_⟩; have hiff := hφ n w (emptyEnv n); dsimp only at hiff
  cases hv : evalFO w (emptyEnv n) φ <;> cases hl : L n w
  · rfl
  · exact absurd (hiff.mpr hl) (by rw [hv]; decide)
  · exact absurd (hiff.mp hv) (by rw [hl]; decide)
  · rfl

/-! ## Section 2: Immerman–BIS Arithmetic Completeness inside `FO[<, Bit]` -/
/-- Convenience: `env x ≤ env y` is `FO[<, Bit]`-definable. -/
theorem foLe_def {k : Nat} (x y : Fin k) :
    FOArithDef (fun _ env => (env x).val ≤ (env y).val) :=
  (FODef.lt y x).not.ofIff (fun _ _ _ => by omega)
/-- Zero predicate `(env x).val = 0` is `FO[<, Bit]`-definable. -/
theorem foZero_def {k : Nat} (x : Fin k) : FOArithDef (fun _ env => (env x).val = 0) := by
  have h := (FODef.lt (k := k + 1) ⟨k, Nat.lt_succ_self k⟩ x.castSucc).not.all; refine h.ofIff (fun n _ env => ?_)
  constructor
  · intro hall; have h0 := hall ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (env x).isLt⟩
    simp at h0; omega
  · intro hz v; simp; omega
/-- Maximum-element predicate `(env x).val + 1 = n` is `FO[<, Bit]`-definable. -/
theorem foMax_def {k : Nat} (x : Fin k) : FOArithDef (fun n env => (env x).val + 1 = n) := by
  have h := (FODef.lt (k := k + 1) x.castSucc ⟨k, Nat.lt_succ_self k⟩).not.all; refine h.ofIff (fun n _ env => ?_)
  constructor
  · intro hall; have hlt := (env x).isLt
    have hm := hall ⟨n - 1, by omega⟩; simp at hm; omega
  · intro hm v; simp; have := v.isLt; omega
/-- Successor predicate `(env x).val + 1 = (env y).val` is `FO[<, Bit]`-definable. -/
theorem foSucc_def {k : Nat} (x y : Fin k) :
    FOArithDef (fun _ env => (env x).val + 1 = (env y).val) := by
  let x' : Fin (k + 1) := x.castSucc; let y' : Fin (k + 1) := y.castSucc
  let z' : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have h := (FODef.lt x y).and (((FODef.lt x' z').and (FODef.lt z' y')).not.all); refine h.ofIff (fun n _ env => ?_)
  constructor
  · rintro ⟨hlt, hall⟩
    by_cases heq : (env x).val + 1 = (env y).val
    · exact heq
    · have hmid := hall ⟨(env x).val + 1, by have := (env y).isLt; omega⟩
      simp only [x', y', z', snocEnv_last, snocEnv_castSucc] at hmid; exact absurd ⟨by omega, by omega⟩ hmid
  · intro hs; refine ⟨by omega, fun v => ?_⟩; simp only [x', y', z', snocEnv_last, snocEnv_castSucc]
    intro ⟨h1, h2⟩; omega
/-- Every fixed constant `(env x).val = c` is `FO[<, Bit]`-definable. -/
theorem foConst_def : ∀ {k : Nat} (x : Fin k) (c : Nat),
    FOArithDef (fun _ env => (env x).val = c)
  | _, x, 0 => foZero_def x
  | k, x, c + 1 => by
      have ih := foConst_def (k := k + 1) ⟨k, Nat.lt_succ_self k⟩ c
      have h := (ih.and (foSucc_def ⟨k, Nat.lt_succ_self k⟩ x.castSucc)).ex; refine h.ofIff (fun n _ env => ?_)
      constructor
      · rintro ⟨v, hv, hs⟩; simp at hv hs; omega
      · intro hx; refine ⟨⟨c, by have := (env x).isLt; omega⟩, ?_, ?_⟩ <;> simp [hx]
/-- Power-of-two relation `(env u).val = 2 ^ (env p).val` is `FO[<, Bit]`-definable via `Bit`:
`Bit(u, p) ∧ ∀ q, Bit(u, q) → q = p`. -/
theorem foPow2_def {k : Nat} (p u : Fin k) :
    FOArithDef (fun _ env => (env u).val = 2 ^ (env p).val) := by
  let p' : Fin (k + 1) := p.castSucc; let u' : Fin (k + 1) := u.castSucc
  let q' : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have h := (FODef.bit u p).and (((FODef.bit u' q').imp (FODef.eq q' p')).all); refine h.ofIff (fun n _ env => ?_)
  constructor
  · rintro ⟨hb, hall⟩
    have hu_lt : (env u).val < 2 ^ n := Nat.lt_trans (env u).isLt (nat_lt_two_pow_self n)
    have hp_lt : 2 ^ (env p).val < 2 ^ n := Nat.pow_lt_pow_right (by decide) (env p).isLt
    apply nat_ext_bitPred hu_lt hp_lt; intro i hi; rw [bitPred_two_pow]
    by_cases hip : i = (env p).val
    · subst hip; simpa using hb
    · rw [decide_eq_false hip]
      cases hbi : bitPred (env u).val i
      · rfl
      · have hq := hall ⟨i, hi⟩; simp only [p', u', q', snocEnv_last, snocEnv_castSucc] at hq
        exact absurd (congrArg Fin.val (hq hbi)) hip
  · intro heq; refine ⟨by rw [heq, bitPred_two_pow]; simp, fun q hbq => ?_⟩
    simp only [p', u', q', snocEnv_last, snocEnv_castSucc] at hbq ⊢; rw [heq, bitPred_two_pow] at hbq
    exact Fin.ext (of_decide_eq_true hbq)
/-- Binary addition `PLUS(x, y, z)` (`x + y = z`) is definable in `FO[<, Bit]` for all `n ≥ 1`,
directly via `BIS90DlogtimeUniformityCore.add_iff_carry_chain` (carry-out word `c : Fin n`). -/
theorem foPlus_def {k : Nat} (x y z : Fin k) :
    FOArithDef (fun _ env => (env x).val + (env y).val = (env z).val) := by
  let x1 : Fin (k + 1) := x.castSucc; let y1 : Fin (k + 1) := y.castSucc
  let z1 : Fin (k + 1) := z.castSucc; let c1 : Fin (k + 1) := Fin.last k
  let x2 : Fin (k + 2) := x1.castSucc; let y2 : Fin (k + 2) := y1.castSucc
  let z2 : Fin (k + 2) := z1.castSucc; let c2 : Fin (k + 2) := c1.castSucc; let j2 : Fin (k + 2) := Fin.last (k + 1)
  let c3 : Fin (k + 3) := c2.castSucc; let j3 : Fin (k + 3) := j2.castSucc; let q3 : Fin (k + 3) := Fin.last (k + 2)
  have hCin : FOArithDef (k := k + 2) (fun _ env =>
      (if (env j2).val = 0 then false else bitPred (env c2).val ((env j2).val - 1)) = true) := by
    refine ((foSucc_def q3 j3).and (FODef.bit c3 q3)).ex.ofIff (fun n _ env => ?_)
    constructor
    · rintro ⟨q, hq, hbc⟩
      simp only [q3, j3, c3, snocEnv_finLast, snocEnv_castSucc] at hq hbc; have hne : (env j2).val ≠ 0 := by omega
      simp only [hne, ↓reduceIte, show (env j2).val - 1 = q.val by omega, hbc]
    · intro h
      by_cases hj0 : (env j2).val = 0
      · simp [hj0] at h
      · simp only [hj0, ↓reduceIte] at h; refine ⟨⟨(env j2).val - 1, by have := (env j2).isLt; omega⟩, ?_⟩
        simp [q3, j3, c3, h, show (env j2).val - 1 + 1 = (env j2).val by omega]
  have hLocal : FOArithDef (k := k + 2) (fun _ env =>
      let cin := if (env j2).val = 0 then false else bitPred (env c2).val ((env j2).val - 1)
      bitPred (env z2).val (env j2).val =
        xor (xor (bitPred (env x2).val (env j2).val) (bitPred (env y2).val (env j2).val)) cin ∧
      bitPred (env c2).val (env j2).val =
        maj3 (bitPred (env x2).val (env j2).val) (bitPred (env y2).val (env j2).val) cin) := by
    let bx := FODef.bit x2 j2; let by_ := FODef.bit y2 j2; let bz := FODef.bit z2 j2; let bc := FODef.bit c2 j2
    let xxy := (bx.and by_.not).or (bx.not.and by_); let sumF := bz.iff ((xxy.and hCin.not).or (xxy.not.and hCin))
    let majF := bc.iff ((bx.and by_).or ((bx.and hCin).or (by_.and hCin)))
    refine (sumF.and majF).ofIff (fun _ _ env => ?_)
    dsimp only
    cases hz : bitPred (env z2).val (env j2).val <;> cases hx : bitPred (env x2).val (env j2).val <;>
      cases hy : bitPred (env y2).val (env j2).val <;> cases hc : bitPred (env c2).val (env j2).val <;>
      cases hci : (if (env j2).val = 0 then false else bitPred (env c2).val ((env j2).val - 1)) <;>
      simp [maj3]
  refine (hLocal.all).ex.ofIff (fun n _ env => ?_)
  dsimp only; rw [add_iff_carry_chain (env x).isLt (env y).isLt (env z).isLt]
  constructor
  · rintro ⟨c, hall⟩
    refine ⟨c.val, c.isLt, fun j hj => ?_⟩; have h1 := hall ⟨j, hj⟩; simpa [x2, y2, z2, c2, j2, x1, y1, z1, c1] using h1
  · rintro ⟨cv, hcv, hall⟩
    refine ⟨⟨cv, hcv⟩, fun j => ?_⟩; simpa [x2, y2, z2, c2, j2, x1, y1, z1, c1] using hall j.val j.isLt
/-- Explicit closed-form `FOForm 3` defining binary addition `PLUS(x, y, z)`. -/
theorem foPlus_exists :
    ∃ φ : FOForm 3, ∀ (n : Nat) (w : BitWord n) (x y z : Fin n),
      evalFO w (fun i => match i.val with | 0 => x | 1 => y | _ => z) φ = true ↔
        x.val + y.val = z.val := by
  rcases foPlus_def (k := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ with ⟨φ, hφ⟩
  exact ⟨φ, fun n w x y z => hφ n w _⟩
/-- Left bit-shift `(env y).val = (env x).val * 2 ^ (env q).val` is `FO[<, Bit]`-definable. -/
theorem foShiftLeft_def {k : Nat} (x q y : Fin k) :
    FOArithDef (fun _ env => (env y).val = (env x).val * 2 ^ (env q).val) := by
  let x1 : Fin (k + 1) := x.castSucc; let q1 : Fin (k + 1) := q.castSucc
  let y1 : Fin (k + 1) := y.castSucc; let p1 : Fin (k + 1) := Fin.last k
  let x2 : Fin (k + 2) := x1.castSucc; let q2 : Fin (k + 2) := q1.castSucc
  let y2 : Fin (k + 2) := y1.castSucc; let p2 : Fin (k + 2) := p1.castSucc; let r2 : Fin (k + 2) := Fin.last (k + 1)
  have hLow := ((FODef.lt p1 q1).imp (FODef.bit y1 p1).not).all
  have hMid := (((foPlus_def r2 q2 p2).imp ((FODef.bit y2 p2).iff (FODef.bit x2 r2))).all).all
  have hHigh := ((((foPlus_def p2 q2 r2).ex).not).imp (FODef.bit x1 p1).not).all
  refine (hLow.and (hMid.and hHigh)).ofIff (fun n _ env => ?_)
  constructor
  · rintro ⟨hL, hM, hH⟩
    let xv := (env x).val; let qv := (env q).val; let yv := (env y).val; let B := max n (qv + n)
    have hyB : yv < 2 ^ B :=
      Nat.lt_of_lt_of_le (Nat.lt_trans (env y).isLt (nat_lt_two_pow_self n))
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
    have hxqB : xv * 2 ^ qv < 2 ^ B := by
      have hxlt : xv < 2 ^ n := Nat.lt_trans (env x).isLt (nat_lt_two_pow_self n)
      calc xv * 2 ^ qv < 2 ^ n * 2 ^ qv := Nat.mul_lt_mul_of_pos_right hxlt (Nat.two_pow_pos qv)
        _ = 2 ^ (n + qv) := (Nat.pow_add 2 n qv).symm
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
    apply nat_ext_bitPred hyB hxqB; intro i _; rw [bitPred_mul_two_pow]
    by_cases hi : i < n
    · by_cases hiq : i < qv
      · have h1 := hL ⟨i, hi⟩; simp only [q1, y1, p1, snocEnv_finLast, snocEnv_castSucc] at h1
        have hnot : ¬ qv ≤ i := by omega
        simp only [hnot, decide_false, Bool.false_and]
        cases hb : bitPred (env y).val i
        · rfl
        · exact absurd hb (h1 hiq)
      · have hge : qv ≤ i := by omega
        simp only [hge, decide_true, Bool.true_and]
        have h2 := hM ⟨i, hi⟩ ⟨i - qv, by omega⟩
        simp only [x2, q2, y2, p2, r2, x1, q1, y1, p1, snocEnv_finLast, snocEnv_castSucc] at h2
        have hiff := h2 (by omega)
        cases h1 : bitPred (env y).val i <;> cases h2' : bitPred (env x).val (i - qv) <;> simp_all [xv, yv]
    · have hyf : bitPred yv i = false :=
        bitPred_eq_false_of_lt_pow (Nat.lt_trans (env y).isLt (nat_lt_two_pow_self n)) (by omega)
      rw [hyf]
      by_cases hge : qv ≤ i
      · simp only [hge, decide_true, Bool.true_and]
        by_cases hr : i - qv < n
        · have h3 := hH ⟨i - qv, hr⟩; simp only [q2, p2, r2, x1, q1, p1, snocEnv_finLast, snocEnv_castSucc] at h3
          have hnex : ¬ ∃ v : Fin n, i - qv + qv = v.val := fun ⟨v, hv⟩ => by have := v.isLt; omega
          cases hb : bitPred (env x).val (i - qv)
          · rfl
          · exact absurd hb (h3 hnex)
        · exact (bitPred_eq_false_of_lt_pow (Nat.lt_trans (env x).isLt (nat_lt_two_pow_self n)) (by omega)).symm
      · simp only [hge, decide_false, Bool.false_and]
  · intro heq
    refine ⟨fun p hlt hb => ?_, fun p r hsum => ?_, fun r hnex hb => ?_⟩
    · simp only [q1, y1, p1, snocEnv_finLast, snocEnv_castSucc] at hlt hb; have hnot : ¬ (env q).val ≤ p.val := by omega
      rw [heq, bitPred_mul_two_pow] at hb
      simp only [hnot, decide_false, Bool.false_and] at hb; exact absurd hb (by decide)
    · simp only [x2, q2, y2, p2, r2, x1, q1, y1, p1, snocEnv_finLast, snocEnv_castSucc] at hsum ⊢
      have hge : (env q).val ≤ p.val := by omega
      rw [heq, bitPred_mul_two_pow]
      simp only [hge, decide_true, Bool.true_and, show p.val - (env q).val = r.val by omega]
    · simp only [q2, p2, r2, x1, q1, p1, snocEnv_finLast, snocEnv_castSucc] at hnex hb
      have hge : n ≤ r.val + (env q).val := by
        by_cases hlt : r.val + (env q).val < n
        · exact absurd ⟨⟨r.val + (env q).val, hlt⟩, rfl⟩ hnex
        · omega
      have hpow : 2 ^ r.val ≤ (env x).val := by
        rw [bitPred_eq_div_mod] at hb; have hpos : 0 < (env x).val / 2 ^ r.val := by
          cases h0 : (env x).val / 2 ^ r.val
          · rw [h0] at hb; exact absurd hb (by decide)
          · exact Nat.succ_pos _
        have := Nat.mul_le_mul_right (2 ^ r.val) hpos; rw [Nat.one_mul] at this
        exact Nat.le_trans this (Nat.div_mul_le_self _ _)
      have hbig : 2 ^ n ≤ (env y).val := by
        rw [heq]
        calc 2 ^ n ≤ 2 ^ (r.val + (env q).val) := Nat.pow_le_pow_right (by decide) hge
          _ = 2 ^ r.val * 2 ^ (env q).val := Nat.pow_add 2 _ _
          _ ≤ (env x).val * 2 ^ (env q).val := Nat.mul_le_mul_right _ hpow
      have := nat_lt_two_pow_self n; have := (env y).isLt; omega
/-- Right bit-shift `(env y).val = (env x).val / 2 ^ (env q).val` is `FO[<, Bit]`-definable. -/
theorem foDivPow2_def {k : Nat} (x q y : Fin k) :
    FOArithDef (fun _ env => (env y).val = (env x).val / 2 ^ (env q).val) := by
  let x1 : Fin (k + 1) := x.castSucc; let q1 : Fin (k + 1) := q.castSucc
  let y1 : Fin (k + 1) := y.castSucc; let r1 : Fin (k + 1) := Fin.last k
  let x2 : Fin (k + 2) := x1.castSucc; let q2 : Fin (k + 2) := q1.castSucc
  let y2 : Fin (k + 2) := y1.castSucc; let r2 : Fin (k + 2) := r1.castSucc; let p2 : Fin (k + 2) := Fin.last (k + 1)
  have hIn := (((foPlus_def r2 q2 p2).imp ((FODef.bit y2 r2).iff (FODef.bit x2 p2))).all).all
  have hOut := ((((foPlus_def r2 q2 p2).ex).not).imp (FODef.bit y1 r1).not).all
  refine (hIn.and hOut).ofIff (fun n _ env => ?_)
  have hbit_div : ∀ i : Nat, bitPred ((env x).val / 2 ^ (env q).val) i =
      bitPred (env x).val (i + (env q).val) := fun i => by
    rw [bitPred_eq_div_mod, bitPred_eq_div_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm]
  constructor
  · rintro ⟨hI, hO⟩
    have hyB : (env y).val < 2 ^ n := Nat.lt_trans (env y).isLt (nat_lt_two_pow_self n)
    have hqB : (env x).val / 2 ^ (env q).val < 2 ^ n :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans (env x).isLt (nat_lt_two_pow_self n))
    apply nat_ext_bitPred hyB hqB; intro i hi; rw [hbit_div i]
    by_cases hsum : i + (env q).val < n
    · have h1 := hI ⟨i, hi⟩ ⟨i + (env q).val, hsum⟩
      simp only [x2, q2, y2, r2, p2, x1, q1, y1, r1, snocEnv_finLast, snocEnv_castSucc] at h1; have hiff := h1 trivial
      cases a : bitPred (env y).val i <;> cases b : bitPred (env x).val (i + (env q).val) <;> simp_all
    · have hxf : bitPred (env x).val (i + (env q).val) = false :=
        bitPred_eq_false_of_lt_pow (Nat.lt_trans (env x).isLt (nat_lt_two_pow_self n)) (by omega)
      rw [hxf]; have h2 := hO ⟨i, hi⟩; simp only [q2, r2, p2, y1, q1, r1, snocEnv_finLast, snocEnv_castSucc] at h2
      have hnex : ¬ ∃ p : Fin n, i + (env q).val = p.val := fun ⟨p, hp⟩ => by have := p.isLt; omega
      cases hb : bitPred (env y).val i
      · rfl
      · exact absurd hb (h2 hnex)
  · intro heq
    refine ⟨fun r p hsum => ?_, fun r hnex hb => ?_⟩
    · simp only [x2, q2, y2, r2, p2, x1, q1, y1, r1, snocEnv_finLast, snocEnv_castSucc] at hsum ⊢
      rw [heq, hbit_div, hsum]
    · simp only [q2, r2, p2, y1, q1, r1, snocEnv_finLast, snocEnv_castSucc] at hnex hb
      have hge : n ≤ r.val + (env q).val := by
        by_cases hlt : r.val + (env q).val < n
        · exact absurd ⟨⟨r.val + (env q).val, hlt⟩, rfl⟩ hnex
        · omega
      rw [heq, hbit_div, bitPred_eq_false_of_lt_pow (Nat.lt_trans (env x).isLt (nat_lt_two_pow_self n)) hge] at hb
      exact absurd hb (by decide)
/-- Bit-masking `(env y).val = (env x).val % 2 ^ (env q).val` is `FO[<, Bit]`-definable. -/
theorem foModPow2_def {k : Nat} (x q y : Fin k) :
    FOArithDef (fun _ env => (env y).val = (env x).val % 2 ^ (env q).val) := by
  let x1 : Fin (k + 1) := x.castSucc; let q1 : Fin (k + 1) := q.castSucc
  let y1 : Fin (k + 1) := y.castSucc; let p1 : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have h := ((FODef.bit y1 p1).iff ((FODef.lt p1 q1).and (FODef.bit x1 p1))).all; refine h.ofIff (fun n _ env => ?_)
  have hbit_mod : ∀ i : Nat, bitPred ((env x).val % 2 ^ (env q).val) i =
      (decide (i < (env q).val) && bitPred (env x).val i) := fun i => by
    by_cases hi : i < (env q).val
    · simp only [hi, decide_true, Bool.true_and, bitPred_eq_div_mod]
      have hdvd : 2 ^ (i + 1) ∣ 2 ^ (env q).val := by
        have hq : 2 ^ (env q).val = 2 ^ (i + 1) * 2 ^ ((env q).val - (i + 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hq]; exact Nat.dvd_mul_right _ _
      have hdiv : ((env x).val % 2 ^ (env q).val) / 2 ^ i % 2 = (env x).val / 2 ^ i % 2 := by
        have hmod : ((env x).val % 2 ^ (env q).val) % 2 ^ (i + 1) = (env x).val % 2 ^ (i + 1) :=
          Nat.mod_mod_of_dvd _ hdvd
        have hstep : ∀ a : Nat, a / 2 ^ i % 2 = (a % 2 ^ (i + 1)) / 2 ^ i := fun a => by
          rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
        rw [hstep, hstep, hmod]
      exact congrArg (· == 1) hdiv
    · simp only [hi, decide_false, Bool.false_and]
      exact bitPred_eq_false_of_lt_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega)
  constructor
  · intro hall
    apply nat_ext_bitPred (Nat.lt_trans (env y).isLt (nat_lt_two_pow_self n))
      (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_trans (env x).isLt (nat_lt_two_pow_self n)))
    intro i hi; rw [hbit_mod i]; have hiff := hall ⟨i, hi⟩
    simp only [x1, q1, y1, p1, snocEnv_last, snocEnv_castSucc] at hiff
    by_cases hiq : i < (env q).val
    · simp only [hiq, decide_true, Bool.true_and]
      cases a : bitPred (env y).val i <;> cases b : bitPred (env x).val i <;> simp_all
    · simp only [hiq, decide_false, Bool.false_and]
      cases a : bitPred (env y).val i
      · rfl
      · exact absurd (hiff.mp a).1 hiq
  · intro heq p; simp only [x1, q1, y1, p1, snocEnv_last, snocEnv_castSucc]; rw [heq, hbit_mod p.val]
    by_cases hp : p.val < (env q).val <;> simp [hp]
/-- Bit-slice extraction `(env v).val = ((env w).val / 2 ^ (env off).val) % 2 ^ (env len).val` is
`FO[<, Bit]`-definable. -/
theorem foBitSlice_def {k : Nat} (w off len v : Fin k) :
    FOArithDef (fun _ env =>
      (env v).val = ((env w).val / 2 ^ (env off).val) % 2 ^ (env len).val) := by
  let tmp : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩; have h := ((foDivPow2_def w.castSucc off.castSucc tmp).and
    (foModPow2_def tmp len.castSucc v.castSucc)).ex
  refine h.ofIff (fun n _ env => ?_)
  constructor
  · rintro ⟨t, ht1, ht2⟩; simp only [tmp, snocEnv_last, snocEnv_castSucc] at ht1 ht2; rw [ht2, ht1]
  · intro hv
    refine ⟨⟨(env w).val / 2 ^ (env off).val, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (env w).isLt⟩,
      ?_, ?_⟩ <;> simp [tmp, hv]
/-- Helper: `Nat.log2 (n - 1)` is the largest `l : Fin n` such that `2 ^ l < n` (for `n ≥ 2`),
and satisfies `l + 1 < n` and `2 ^ l < n ≤ 2 ^ (l + 1)`. -/
theorem log2_pred_bounds {n : Nat} (hn : 2 ≤ n) :
    let L := Nat.log2 (n - 1)
    2 ^ L < n ∧ n ≤ 2 ^ (L + 1) ∧ L + 1 < n := by
  intro L; have hpos : n - 1 ≠ 0 := by omega
  have hle : 2 ^ L ≤ n - 1 := Nat.log2_self_le hpos; have hlt : n - 1 < 2 ^ (L + 1) := Nat.lt_log2_self
  have hLle : L + 1 ≤ 2 ^ L := by
    clear hpos hle hlt
    induction L with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ, Nat.mul_two]; omega
  exact ⟨by omega, by omega, by omega⟩
/-- The threshold `L = Nat.log2 (n - 1)` (for `n ≥ 2`, and `0` for `n = 1`) is `FO[<, Bit]`-definable. -/
theorem foLog2Pred_def {k : Nat} (l : Fin k) :
    FOArithDef (fun n env => (env l).val = Nat.log2 (n - 1)) := by
  let l1 : Fin (k + 1) := l.castSucc; let u1 : Fin (k + 1) := Fin.last k
  let lp2 : Fin (k + 2) := u1.castSucc; let u2 : Fin (k + 2) := Fin.last (k + 1)
  have hHasPow : FOArithDef (k := k) (fun n env => 2 ^ (env l).val < n) := by
    refine (foPow2_def l1 u1).ex.ofIff (fun n _ env => ?_)
    constructor
    · rintro ⟨u, hu⟩; simp only [l1, u1, snocEnv_finLast, snocEnv_castSucc] at hu; rw [← hu]; exact u.isLt
    · intro hlt; exact ⟨⟨2 ^ (env l).val, hlt⟩, by simp [l1, u1]⟩
  have hMaxPow : FOArithDef (k := k) (fun n env => ∀ l' : Fin n, (env l).val < l'.val → n ≤ 2 ^ l'.val) := by
    have h := ((FODef.lt l1 u1).imp ((foPow2_def lp2 u2).ex).not).all; refine h.ofIff (fun n _ env => ?_)
    constructor
    · intro hall l' hlt
      by_cases hpow : 2 ^ l'.val < n
      · have h1 := hall l'; simp only [lp2, u2, l1, u1, snocEnv_finLast, snocEnv_castSucc] at h1
        exact absurd ⟨⟨2 ^ l'.val, hpow⟩, rfl⟩ (h1 hlt)
      · omega
    · intro hall l' hlt ⟨u, hu⟩; simp only [lp2, u2, l1, u1, snocEnv_finLast, snocEnv_castSucc] at hlt hu
      have := hall l' hlt; have := u.isLt; omega
  refine ((hHasPow.or (foZero_def l)).and hMaxPow).ofIff (fun n _ env => ?_)
  dsimp only
  by_cases hn1 : n = 1
  · subst hn1; have hl0 : (env l).val = 0 := by have := (env l).isLt; omega
    constructor
    · intro _; exact hl0
    · intro _; refine ⟨Or.inr hl0, fun l' hlt => by have := l'.isLt; omega⟩
  · have hn2 : 2 ≤ n := by have := (env l).isLt; omega
    have ⟨hLlt, hLle, hL1⟩ := log2_pred_bounds hn2
    constructor
    · rintro ⟨hlt0, hmax⟩
      have hlt : 2 ^ (env l).val < n := hlt0.elim id (fun h0 => by rw [h0]; omega)
      by_cases h1 : (env l).val < Nat.log2 (n - 1)
      · have h2 := hmax ⟨Nat.log2 (n - 1), by omega⟩ h1; dsimp only at h2; omega
      · by_cases h2 : Nat.log2 (n - 1) < (env l).val
        · have : 2 ^ (Nat.log2 (n - 1) + 1) ≤ 2 ^ (env l).val := Nat.pow_le_pow_right (by decide) h2
          omega
        · omega
    · intro heq; rw [heq]; refine ⟨Or.inl hLlt, fun l' hlt => ?_⟩
      have : 2 ^ (Nat.log2 (n - 1) + 1) ≤ 2 ^ l'.val := Nat.pow_le_pow_right (by decide) hlt; omega
/-- Helper: `2 ^ q` minimal with `L + 1 < 2 ^ (2 ^ q)` and `q ≥ 4` satisfies the block-packing
bounds `(2 * s + 1) * s ≤ L` and `(L + 1) / (2 * s) * s + s ≤ L` whenever `528 ≤ L`. -/
theorem block_width_bounds {L q : Nat} (hL : 528 ≤ L) (hq : 4 ≤ q)
    (hfit : L + 1 < 2 ^ (2 ^ q))
    (hmin : 5 ≤ q → 2 ^ (2 ^ (q - 1)) ≤ L + 1) :
    let s := 2 ^ q
    (2 * s + 1) * s ≤ L ∧ ((L + 1) / (2 * s) + 1) * s ≤ L ∧ 2 * s < L := by
  intro s; have hs_bound : (2 * s + 1) * s ≤ L := by
    by_cases hq4 : q = 4
    · subst hq4; simp only [s]; omega
    · have hq5 : 5 ≤ q := by omega
      have hge := hmin hq5
      have hkey : ∀ m : Nat, 4 ≤ m → (2 * 2 ^ (m + 1) + 1) * 2 ^ (m + 1) + 1 ≤ 2 ^ (2 ^ m) := by
        intro m; induction m with
        | zero => intro h; omega
        | succ m ih =>
            intro hm
            by_cases hm4 : m = 3
            · subst hm4; decide
            · have hm' : 4 ≤ m := by omega
              have ih' := ih hm'
              have hpow_ge : 16 ≤ 2 ^ (2 ^ m) := by
                have : 4 ≤ 2 ^ m := by
                  have : m < 2 ^ m := nat_lt_two_pow_self m; omega
                exact Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) this)
              have hsq : 2 ^ (2 ^ (m + 1)) = 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := by
                rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
              have h1 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              rw [hsq, h1]
              have h4 : (2 * (2 * 2 ^ (m + 1)) + 1) * (2 * 2 ^ (m + 1)) + 1 ≤
                  8 * ((2 * 2 ^ (m + 1) + 1) * 2 ^ (m + 1) + 1) := by
                let t := 2 ^ (m + 1)
                change (2 * (2 * t) + 1) * (2 * t) + 1 ≤ 8 * ((2 * t + 1) * t + 1)
                have hA : (2 * (2 * t) + 1) * (2 * t) = 8 * (t * t) + 2 * t := by
                  rw [Nat.add_mul, Nat.one_mul]; have hmul : 2 * (2 * t) * (2 * t) = 8 * (t * t) := by
                    calc 2 * (2 * t) * (2 * t) = (4 * t) * (2 * t) := by
                          congr 1; rw [← Nat.mul_assoc]
                      _ = 4 * (t * (2 * t)) := Nat.mul_assoc 4 t (2 * t)
                      _ = 4 * (2 * (t * t)) := by rw [Nat.mul_left_comm t 2 t]
                      _ = 8 * (t * t) := by rw [← Nat.mul_assoc]
                  omega
                have hB : 8 * ((2 * t + 1) * t + 1) = 16 * (t * t) + 8 * t + 8 := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 2 t t,
                      ← Nat.mul_assoc 8 2 (t * t)]
                omega
              have h8 : 8 * ((2 * 2 ^ (m + 1) + 1) * 2 ^ (m + 1) + 1) ≤ 8 * 2 ^ (2 ^ m) :=
                Nat.mul_le_mul_left 8 ih'
              have h16 : 8 * 2 ^ (2 ^ m) ≤ 2 ^ (2 ^ m) * 2 ^ (2 ^ m) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
      have hm := hkey (q - 1) (by omega); rw [show q - 1 + 1 = q by omega] at hm
      change (2 * 2 ^ q + 1) * 2 ^ q ≤ L; omega
  have hs16 : 16 ≤ s := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hq)
  have h2s_lt : 2 * s < L := by
    have : (2 * s + 1) * 16 ≤ (2 * s + 1) * s := Nat.mul_le_mul_left _ hs16; omega
  have hdiv : ((L + 1) / (2 * s) + 1) * s ≤ L := by
    have h1 : (L + 1) / (2 * s) * (2 * s) ≤ L + 1 := Nat.div_mul_le_self (L + 1) (2 * s)
    have h2 : 2 * ((L + 1) / (2 * s) * s) ≤ L + 1 := by
      have : (L + 1) / (2 * s) * (2 * s) = 2 * ((L + 1) / (2 * s) * s) := by
        rw [← Nat.mul_assoc, Nat.mul_comm ((L + 1) / (2 * s)) 2, Nat.mul_assoc]
      omega
    have : ((L + 1) / (2 * s) + 1) * s = (L + 1) / (2 * s) * s + s := by rw [Nat.add_mul, Nat.one_mul]
    omega
  exact ⟨hs_bound, hdiv, h2s_lt⟩
/-- Helper: packs `cnt` values `f 0, ..., f (cnt - 1) < 2 ^ s` into a single `Nat` (`< 2 ^ (cnt * s)`). -/
def packSlots (s : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | cnt + 1 => packSlots s f cnt + f cnt * 2 ^ (cnt * s)
/-- Upper bound: `packSlots s f cnt < 2 ^ (cnt * s)` whenever `∀ i < cnt, f i < 2 ^ s`. -/
theorem packSlots_lt (s : Nat) (f : Nat → Nat) :
    ∀ cnt, (∀ i < cnt, f i < 2 ^ s) → packSlots s f cnt < 2 ^ (cnt * s)
  | 0, _ => by simp [packSlots]
  | cnt + 1, hf => by
      unfold packSlots; have ih := packSlots_lt s f cnt (fun i hi => hf i (by omega))
      have hlast : f cnt + 1 ≤ 2 ^ s := hf cnt (Nat.lt_succ_self cnt)
      have hmul : (f cnt + 1) * 2 ^ (cnt * s) ≤ 2 ^ s * 2 ^ (cnt * s) :=
        Nat.mul_le_mul_right _ hlast
      rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm s] at hmul; rw [Nat.add_mul, Nat.one_mul]; omega
/-- Exact slot extraction: `(packSlots s f cnt / 2 ^ (i * s)) % 2 ^ s = f i` for `i < cnt`. -/
theorem packSlots_get (s : Nat) (f : Nat → Nat) :
    ∀ cnt, (∀ j < cnt, f j < 2 ^ s) → ∀ i < cnt,
      (packSlots s f cnt / 2 ^ (i * s)) % 2 ^ s = f i := by
  intro cnt; induction cnt with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ cnt ih =>
      intro hf i hi; unfold packSlots
      by_cases hic : i = cnt
      · subst hic; have hlt := packSlots_lt s f i (fun j hj => hf j (by omega))
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt,
            Nat.zero_add, Nat.mod_eq_of_lt (hf i (Nat.lt_succ_self i))]
      · have hilt : i < cnt := by omega
        have hsplit : cnt * s = (i * s + s) + (cnt - i - 1) * s := by
          calc cnt * s = (i + 1 + (cnt - i - 1)) * s := congrArg (· * s) (by omega)
            _ = (i * s + s) + (cnt - i - 1) * s := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have hpow : 2 ^ (cnt * s) = 2 ^ (i * s) * (2 ^ s * 2 ^ ((cnt - i - 1) * s)) := by
          rw [hsplit, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (f cnt) (2 ^ (i * s)), Nat.mul_assoc,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), ← Nat.mul_assoc,
            Nat.mul_comm (f cnt) (2 ^ s), Nat.mul_assoc, Nat.add_mul_mod_self_left]
        exact ih (fun j hj => hf j (by omega)) i hilt
/-- Helper: packs 1 bit-plane `b` of `f 0, ..., f (L - 1)` into a `Nat < 2 ^ L`. -/
def packBitPlane (f : Nat → Nat) (b : Nat) (L : Nat) : Nat :=
  bitsVal (fun i => bitPred (f i) b) L
/-- Exact bit lookup in `packBitPlane`: `bitPred (packBitPlane f b L) i = bitPred (f i) b` for `i < L`. -/
theorem bitPred_packBitPlane (f : Nat → Nat) (b L i : Nat) (hi : i < L) :
    bitPred (packBitPlane f b L) i = bitPred (f i) b := by
  unfold packBitPlane; rw [bitPred_bitsVal]; simp [hi]
/-- Upper bound: `packBitPlane f b L < 2 ^ L`. -/
theorem packBitPlane_lt (f : Nat → Nat) (b L : Nat) : packBitPlane f b L < 2 ^ L := by
  unfold packBitPlane
  induction L with
  | zero => simp [bitsVal]
  | succ L ih =>
      unfold bitsVal; rw [Nat.pow_succ, Nat.mul_two]
      cases bitPred (f L) b <;> simp [boolNat] <;> omega
/-- Helper: `FO[<, Bit]` definability of `x < 528` (and `2 ≤ n`). -/
theorem foLt528_def {k : Nat} (x : Fin k) :
    FOArithDef (fun _ env => (env x).val < 528) := by
  have hBitC : ∀ c : Nat, FOArithDef (k := k) (fun _ env => bitPred (env x).val c = true) := fun c =>
    (((foConst_def (k := k + 1) (Fin.last k) c).and (FODef.bit x.castSucc (Fin.last k))).ex).ofIff
      (fun n _ env => by
        dsimp only; constructor
        · rintro ⟨u, hu, hb⟩; simp only [snocEnv_finLast, snocEnv_castSucc] at hu hb; rw [← hu]; exact hb
        · intro hb
          have hcn : c < n := by
            by_cases h : c < n; · exact h
            · rw [bitPred_eq_false_of_lt_pow (Nat.lt_trans (env x).isLt (nat_lt_two_pow_self n)) (by omega)] at hb
              exact absurd hb (by decide)
          exact ⟨⟨c, hcn⟩, by simp [hb]⟩)
  have hLt1024 : FOArithDef (k := k) (fun _ env => (env x).val < 1024) := by
    have hLt10 : FOArithDef (k := k + 1) (fun _ env => (env (Fin.last k)).val < 10) :=
      (FODef.finAny (fun t : Fin 10 => fun _ _ env => (env (Fin.last k)).val = t.val)
        (fun t => foConst_def (Fin.last k) t.val)).ofIff (fun _ _ env => by
          dsimp only; exact ⟨fun ⟨t, ht⟩ => by rw [ht]; exact t.isLt, fun hlt => ⟨⟨_, hlt⟩, rfl⟩⟩)
    refine (((FODef.bit x.castSucc (Fin.last k)).imp hLt10).all).ofIff (fun n _ env => ?_)
    dsimp only; constructor
    · intro hall
      have hall0 : ∀ i, 10 ≤ i → bitPred (env x).val i = false := fun i hi => by
        by_cases hin : i < n
        · cases hb : bitPred (env x).val i
          · rfl
          · have h1 := hall ⟨i, hin⟩; simp only [snocEnv_finLast, snocEnv_castSucc] at h1
            have := h1 hb; omega
        · exact bitPred_eq_false_of_lt_pow (Nat.lt_trans (env x).isLt (nat_lt_two_pow_self n)) (by omega)
      by_cases hlt : (env x).val < 1024
      · exact hlt
      · have hpos : (env x).val / 1024 ≠ 0 := by omega
        let j := Nat.log2 ((env x).val / 1024)
        have hle : 2 ^ j ≤ (env x).val / 1024 := Nat.log2_self_le hpos
        have hlt2 : (env x).val / 1024 < 2 ^ (j + 1) := Nat.lt_log2_self; rw [Nat.pow_succ, Nat.mul_two] at hlt2
        have hq1 : 1 ≤ ((env x).val / 1024) / 2 ^ j :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by rw [Nat.one_mul]; exact hle)
        have hq2 : ((env x).val / 1024) / 2 ^ j < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr (by omega)
        have hbit : bitPred (env x).val (10 + j) = true := by
          rw [bitPred_eq_div_mod, Nat.pow_add, ← Nat.div_div_eq_div_mul,
              show ((env x).val / 1024) / 2 ^ j = 1 by omega]; decide
        rw [hall0 (10 + j) (by omega)] at hbit; exact absurd hbit (by decide)
    · intro hlt t hbt; simp only [snocEnv_finLast, snocEnv_castSucc] at hbt ⊢
      by_cases h10 : t.val < 10; · exact h10
      · have hlt2 : (env x).val < 2 ^ 10 := hlt
        rw [bitPred_eq_false_of_lt_pow hlt2 (by omega)] at hbt; exact absurd hbt (by decide)
  have hMid0 := (hBitC 9).imp (((hBitC 8).not).and (((hBitC 7).not).and (((hBitC 6).not).and
    (((hBitC 5).not).and ((hBitC 4).not)))))
  refine (hLt1024.and hMid0).ofIff (fun _ _ env => ?_)
  dsimp only; constructor
  · rintro ⟨h1024, h9⟩
    by_cases hx512 : (env x).val < 512
    · omega
    · have hb9 : bitPred (env x).val 9 = true := by
        rw [bitPred_eq_div_mod, show (env x).val / 2 ^ 9 = 1 by omega]; decide
      rcases h9 hb9 with ⟨hb8, hb7, hb6, hb5, hb4⟩
      have hdiv : ∀ c, 4 ≤ c → c ≤ 8 → ((env x).val - 512) / 2 ^ c % 2 = 0 := fun c hc1 hc2 => by
        have hbc : bitPred (env x).val c = false := by
          cases hc : bitPred (env x).val c
          · rfl
          · have : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl <;> contradiction
        rw [bitPred_eq_div_mod] at hbc
        have h512 : 512 = 2 ^ (9 - c) * 2 ^ c := by rw [← Nat.pow_add, show 9 - c + c = 9 by omega]
        have h2 : 2 ∣ 2 ^ (9 - c) := by
          rw [show 9 - c = (8 - c) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        have hq : (env x).val / 2 ^ c = ((env x).val - 512) / 2 ^ c + 2 ^ (9 - c) := by
          have hsplit : (env x).val = ((env x).val - 512) + 2 ^ (9 - c) * 2 ^ c := by omega
          calc (env x).val / 2 ^ c = (((env x).val - 512) + 2 ^ (9 - c) * 2 ^ c) / 2 ^ c := congrArg (· / _) hsplit
            _ = ((env x).val - 512) / 2 ^ c + 2 ^ (9 - c) := Nat.add_mul_div_right _ _ (Nat.two_pow_pos c)
        rw [hq, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, Nat.add_zero, Nat.mod_mod] at hbc
        have : ((env x).val - 512) / 2 ^ c % 2 < 2 := Nat.mod_lt _ (by decide)
        cases hm : ((env x).val - 512) / 2 ^ c % 2
        · rfl
        · rw [hm] at hbc; simp at hbc; omega
      have := hdiv 8 (by omega) (by omega); have := hdiv 7 (by omega) (by omega)
      have := hdiv 6 (by omega) (by omega); have := hdiv 5 (by omega) (by omega)
      have := hdiv 4 (by omega) (by omega); omega
  · intro hx; refine ⟨by omega, fun hb9 => ?_⟩
    have h512 : 512 ≤ (env x).val := by
      by_cases hlt : (env x).val < 512
      · rw [bitPred_eq_false_of_lt_pow hlt (Nat.le_refl 9)] at hb9; exact absurd hb9 (by decide)
      · omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro hb; rw [bitPred_eq_div_mod] at hb; simp at hb; omega)
/-- Helper: `2 ≤ n` is `FO[<, Bit]`-definable in any context `k`. -/
theorem foGe2_def {k : Nat} : FOArithDef (k := k) (fun n _ => 2 ≤ n) :=
  ((foZero_def (k := k + 1) (Fin.last k)).not.ex).ofIff (fun n _ _ =>
    ⟨fun ⟨v, hv⟩ => by have := v.isLt; simp at hv; omega, fun hn => ⟨⟨1, by omega⟩, by simp⟩⟩)
/-- Helper: slot extraction `∃ off, off = idx * 2^q ∧ v = (W / 2^off) % 2^s` is `FO[<, Bit]`-definable. -/
theorem foGetSlot_def {m : Nat} (W idx q s v : Fin m) :
    FOArithDef (fun n env =>
      ∃ off : Fin n, off.val = (env idx).val * 2 ^ (env q).val ∧
        (env v).val = ((env W).val / 2 ^ off.val) % 2 ^ (env s).val) := by
  let off1 : Fin (m + 1) := Fin.last m; refine ((foShiftLeft_def idx.castSucc q.castSucc off1).and
    (foBitSlice_def W.castSucc off1 s.castSucc v.castSucc)).ex.ofIff (fun n _ env => ?_)
  dsimp only; constructor
  · rintro ⟨off, h1, h2⟩; simp only [off1, snocEnv_finLast, snocEnv_castSucc] at h1 h2; exact ⟨off, h1, h2⟩
  · rintro ⟨off, h1, h2⟩; exact ⟨off, by simp [off1, h1], by simp [off1, h2]⟩
/-- Helper: `a ≤ b + 1` is `FO[<, Bit]`-definable. -/
theorem foLeSucc_def {m : Nat} (a b : Fin m) :
    FOArithDef (fun _ env => (env a).val ≤ (env b).val + 1) :=
  ((foLe_def a b).or (foSucc_def b a)).ofIff (fun _ _ _ => by omega)
/-- Master `FO[<, Bit]` bounded sequence-existence combinator (for `n ≥ 2` and `L = Nat.log2 (n - 1)`):
given any `FO[<, Bit]`-definable local step relation `R(env, i, a, b)` on `i ≤ L`, the existence of
a sequence `f : Nat → Nat` with `f 0 = 0`, `f (L + 1) = target`, `∀ i ≤ L, f i ≤ L + 1`, and
`∀ i ≤ L, R(env, i, f i, f (i + 1))` is `FO[<, Bit]`-definable.
Combines a 10-bit-plane witness for `L < 528` with a 2-level power-of-two block array for `L ≥ 528`. -/
theorem foSmallSeqExists_def {k : Nat}
    (R : (n : Nat) → (Fin (k + 3) → Fin n) → Prop)
    (hR : FOArithDef R) (target : Fin k) :
    FOArithDef (fun n env =>
      2 ≤ n →
        ∃ f : Nat → Nat, f 0 = 0 ∧ f (Nat.log2 (n - 1) + 1) = (env target).val ∧
          (∀ i ≤ Nat.log2 (n - 1), f i ≤ Nat.log2 (n - 1) + 1) ∧
          (∀ i ≤ Nat.log2 (n - 1),
            ∃ (hi : i < n) (ha : f i < n) (hb : f (i + 1) < n),
              R n (snocEnv (snocEnv (snocEnv env ⟨i, hi⟩) ⟨f i, ha⟩) ⟨f (i + 1), hb⟩))) := by
  -- Pullback of `R` into any extended environment given indices `(orig, i, a, b)`
  have hRAt : ∀ {m : Nat} (orig : Fin k → Fin m) (iv av bv : Fin m),
      FOArithDef (k := m) (fun n env =>
        R n (snocEnv (snocEnv (snocEnv (fun j => env (orig j)) (env iv)) (env av)) (env bv))) := by
    intro m orig iv av bv; refine (hR.comp (fun j : Fin (k + 3) =>
      if h1 : j.val < k then orig ⟨j.val, h1⟩
      else if j.val = k then iv else if j.val = k + 1 then av else bv)).ofIff ?_
    intro n _ env; dsimp only; apply Iff.of_eq; congr 1; funext j
    by_cases h1 : j.val < k
    · simp only [h1, ↓reduceDIte, snocEnv, show j.val < k + 2 by omega, show j.val < k + 1 by omega]
    · by_cases h2 : j.val = k
      · simp only [h2, ↓reduceDIte, ↓reduceIte, snocEnv, show k < k + 2 by omega,
          show k < k + 1 by omega, show ¬ k < k by omega]
      · by_cases h3 : j.val = k + 1
        · simp only [h3, ↓reduceDIte, ↓reduceIte, snocEnv, show k + 1 < k + 2 by omega,
            show ¬ k + 1 < k by omega, show ¬ k + 1 = k by omega, show ¬ k + 1 < k + 1 by omega]
        · have h4 : j.val = k + 2 := by have := j.isLt; omega
          simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, snocEnv, show ¬ j.val < k + 2 by omega]
  -- 10-bit plane decoder over `Fin m`
  have hDec10 : ∀ {m : Nat} (ps : Fin 10 → Fin m) (pos val : Fin m),
      FOArithDef (fun _ env =>
        (∀ t : Fin 10, bitPred (env val).val t.val = bitPred (env (ps t)).val (env pos).val) ∧
        (env val).val < 1024) := by
    intro m ps pos val; have hBits := FODef.finAll (fun t : Fin 10 => fun _ _ env =>
        bitPred (env val).val t.val = bitPred (env (ps t)).val (env pos).val) (fun t =>
      ((((foConst_def (k := m + 1) (Fin.last m) t.val).and
        (FODef.bit val.castSucc (Fin.last m))).ex).iff (FODef.bit (ps t) pos)).ofIff (fun n _ env => by
          dsimp only; constructor
          · intro hiff
            cases ha : bitPred (env val).val t.val <;> cases hb : bitPred (env (ps t)).val (env pos).val
            · rfl
            · rcases hiff.mpr hb with ⟨u, hu, hbu⟩; simp only [snocEnv_finLast, snocEnv_castSucc] at hu hbu
              rw [hu, ha] at hbu; exact absurd hbu (by decide)
            · have htn : t.val < n := by
                by_cases h : t.val < n; · exact h
                · rw [bitPred_eq_false_of_lt_pow (Nat.lt_trans (env val).isLt (nat_lt_two_pow_self n)) (by omega)] at ha
                  exact absurd ha (by decide)
              have := hiff.mp ⟨⟨t.val, htn⟩, by simp [ha]⟩; rw [hb] at this; exact absurd this (by decide)
            · rfl
          · intro heq; rw [← heq]; constructor
            · rintro ⟨u, hu, hbu⟩; simp only [snocEnv_finLast, snocEnv_castSucc] at hu hbu; rw [← hu]; exact hbu
            · intro ha
              have htn : t.val < n := by
                by_cases h : t.val < n; · exact h
                · rw [bitPred_eq_false_of_lt_pow (Nat.lt_trans (env val).isLt (nat_lt_two_pow_self n)) (by omega)] at ha
                  exact absurd ha (by decide)
              exact ⟨⟨t.val, htn⟩, by simp [ha]⟩))
    have hLt1024 : FOArithDef (k := m) (fun _ env => (env val).val < 1024) := by
      have hLt10 : FOArithDef (k := m + 1) (fun _ env => (env (Fin.last m)).val < 10) :=
        (FODef.finAny (fun t : Fin 10 => fun _ _ env => (env (Fin.last m)).val = t.val)
          (fun t => foConst_def (Fin.last m) t.val)).ofIff (fun _ _ env => by
            dsimp only; exact ⟨fun ⟨t, ht⟩ => by rw [ht]; exact t.isLt, fun hlt => ⟨⟨_, hlt⟩, rfl⟩⟩)
      refine (((FODef.bit val.castSucc (Fin.last m)).imp hLt10).all).ofIff (fun n _ env => ?_)
      dsimp only; constructor
      · intro hall
        by_cases hlt : (env val).val < 1024; · exact hlt
        · have hpos : (env val).val / 1024 ≠ 0 := by omega
          let j := Nat.log2 ((env val).val / 1024)
          have hle : 2 ^ j ≤ (env val).val / 1024 := Nat.log2_self_le hpos
          have hlt2 : (env val).val / 1024 < 2 ^ (j + 1) := Nat.lt_log2_self; rw [Nat.pow_succ, Nat.mul_two] at hlt2
          have hq1 : 1 ≤ ((env val).val / 1024) / 2 ^ j :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by rw [Nat.one_mul]; exact hle)
          have hq2 : ((env val).val / 1024) / 2 ^ j < 2 :=
            (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr (by omega)
          have hbit : bitPred (env val).val (10 + j) = true := by
            rw [bitPred_eq_div_mod, Nat.pow_add, ← Nat.div_div_eq_div_mul,
                show ((env val).val / 1024) / 2 ^ j = 1 by omega]; decide
          have hjn : 10 + j < n := by
            by_cases h : 10 + j < n; · exact h
            · rw [bitPred_eq_false_of_lt_pow (Nat.lt_trans (env val).isLt (nat_lt_two_pow_self n)) (by omega)] at hbit
              exact absurd hbit (by decide)
          have h1 := hall ⟨10 + j, hjn⟩; simp only [snocEnv_finLast, snocEnv_castSucc] at h1; have := h1 hbit; omega
      · intro hlt t hbt; simp only [snocEnv_finLast, snocEnv_castSucc] at hbt ⊢
        by_cases h10 : t.val < 10; · exact h10
        · have hlt2 : (env val).val < 2 ^ 10 := hlt
          rw [bitPred_eq_false_of_lt_pow hlt2 (by omega)] at hbt; exact absurd hbt (by decide)
    exact hBits.and hLt1024
  -- Work over `Fin (k + 1)` where `Fin.last k` is `L = Nat.log2 (n - 1)`
  let base := k + 1; let L0 : Fin base := Fin.last k; let tgt0 : Fin base := target.castSucc
  -- Branch 1 (`L < 528`): `∃ vs : Fin 11 → Fin n` (`vs 0..9` = bit planes, `vs 10` = `vL`)
  have hSmall : FOArithDef (k := base) (fun n env =>
      (2 ≤ n ∧ (env L0).val = Nat.log2 (n - 1) ∧ (env L0).val < 528) →
        ∃ f : Nat → Nat, f 0 = 0 ∧ f ((env L0).val + 1) = (env tgt0).val ∧
          (∀ i ≤ (env L0).val, f i ≤ (env L0).val + 1) ∧
          (∀ i ≤ (env L0).val, ∃ (hi : i < n) (ha : f i < n) (hb : f (i + 1) < n),
            R n (snocEnv (snocEnv (snocEnv (fun j : Fin k => env j.castSucc) ⟨i, hi⟩)
              ⟨f i, ha⟩) ⟨f (i + 1), hb⟩))) := by
    let origS : Fin k → Fin (base + 11) := fun j => Fin.castAdd 11 j.castSucc
    let LS : Fin (base + 11) := Fin.castAdd 11 L0; let tgtS : Fin (base + 11) := Fin.castAdd 11 tgt0
    let psS : Fin 10 → Fin (base + 11) := fun t => Fin.natAdd base ⟨t.val, by omega⟩
    let vLS : Fin (base + 11) := Fin.natAdd base ⟨10, by decide⟩; have hS1 := (foZero_def LS).imp (foZero_def vLS)
    have hS2 := (foZero_def LS).not.imp (FODef.finAll
      (fun t : Fin 10 => fun _ _ env => bitPred (env (psS t)).val 0 = false)
      (fun t => (((foZero_def (k := base + 12) (Fin.last (base + 11))).and
        (FODef.bit (psS t).castSucc (Fin.last (base + 11)))).not.all).ofIff (fun n _ env => by
          dsimp only; constructor
          · intro hall; cases hb : bitPred (env (psS t)).val 0
            · rfl
            · have h0 := hall ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (env (psS t)).isLt⟩
              simp only [snocEnv_finLast, snocEnv_castSucc] at h0; exact absurd ⟨trivial, hb⟩ h0
          · intro hf v ⟨hv, hbv⟩; simp only [snocEnv_finLast, snocEnv_castSucc] at hv hbv
            rw [hv, hf] at hbv; exact absurd hbv (by decide))))
    -- Step over `i < L`: bind `(i, a, b)` via `all` + `exTuple (m := 2)`
    let iS : Fin (base + 12) := Fin.last (base + 11)
    let aS : Fin (base + 12 + 2) := Fin.natAdd (base + 12) ⟨0, by decide⟩
    let bS : Fin (base + 12 + 2) := Fin.natAdd (base + 12) ⟨1, by decide⟩
    let iS2 : Fin (base + 12 + 2) := Fin.castAdd 2 iS; let LS2 : Fin (base + 12 + 2) := Fin.castAdd 2 LS.castSucc
    let vLS2 : Fin (base + 12 + 2) := Fin.castAdd 2 vLS.castSucc
    let psS2 : Fin 10 → Fin (base + 12 + 2) := fun t => Fin.castAdd 2 (psS t).castSucc
    let ipS3 : Fin (base + 12 + 2 + 1) := Fin.last (base + 12 + 2)
    have hBNext := (((foSucc_def iS2.castSucc ipS3).and ((FODef.lt ipS3 LS2.castSucc).and
      (hDec10 (fun t => (psS2 t).castSucc) ipS3 bS.castSucc))).ex).or
      ((foSucc_def iS2 LS2).and (FODef.eq bS vLS2))
    have hS3 := ((FODef.lt iS LS.castSucc).imp
      (((hDec10 psS2 iS2 aS).and ((foLeSucc_def aS LS2).and
        (hBNext.and (hRAt (fun j => Fin.castAdd 2 (origS j).castSucc) iS2 aS bS)))).exTuple)).all
    have hS4 := (foLeSucc_def vLS LS).and (hRAt origS LS vLS tgtS)
    have hExS := (hS1.and (hS2.and (hS3.and hS4))).exTuple
    have hPremS := foGe2_def.and ((foLog2Pred_def L0).and (foLt528_def L0))
    refine (hPremS.imp hExS).ofIff (fun n _ env => ?_)
    dsimp only; let L := (env L0).val; let orig : Fin k → Fin n := fun j => env j.castSucc
    constructor
    · intro himp ⟨hn2, hLeq, hL528⟩; rcases himp ⟨hn2, hLeq, hL528⟩ with ⟨vs, hs1, hs2, hs3, hs4a, hs4b⟩
      simp only [LS, vLS, psS, tgtS, origS, appendEnv_castAdd, appendEnv_natAdd] at hs1 hs2 hs3 hs4a hs4b
      let ps : Fin 10 → Fin n := fun t => vs ⟨t.val, by omega⟩; let vL : Fin n := vs ⟨10, by decide⟩
      let f : Nat → Nat := fun i =>
        if i < L then bitsVal (fun t => if ht : t < 10 then bitPred (ps ⟨t, ht⟩).val i else false) 10
        else if i = L then vL.val else (env tgt0).val
      have hf_eq : ∀ i < L, ∀ a : Fin n,
          (∀ t : Fin 10, bitPred a.val t.val = bitPred (ps t).val i) → a.val < 1024 → f i = a.val := by
        intro i hi a hdec h1024; simp only [f, hi, ↓reduceIte]
        have hc : ∀ r ≤ 10, bitsVal (fun t => if ht : t < 10 then bitPred (ps ⟨t, ht⟩).val i else false) r =
            bitsVal (bitPred a.val) r := by
          intro r hr; induction r with
          | zero => rfl
          | succ r ih =>
              unfold bitsVal; have hrt : r < 10 := by omega
              rw [ih (by omega)]; simp only [hrt, ↓reduceDIte, ← hdec ⟨r, hrt⟩]
        rw [hc 10 (Nat.le_refl 10), bitsVal_bitPred_eq h1024]
      have ⟨_, _, hL1n⟩ := log2_pred_bounds hn2; refine ⟨f, ?_, ?_, ?_, ?_⟩
      · by_cases hL0 : L = 0
        · simp only [f, hL0, Nat.not_lt_zero, ↓reduceIte]; exact hs1 hL0
        · have hLp : 0 < L := by omega
          simp only [f, hLp, ↓reduceIte]
          have hz : ∀ r ≤ 10, bitsVal (fun t => if ht : t < 10 then bitPred (ps ⟨t, ht⟩).val 0 else false) r = 0 := by
            intro r hr; induction r with
            | zero => rfl
            | succ r ih =>
                unfold bitsVal; have hrt : r < 10 := by omega
                rw [ih (by omega)]; simp [hrt, ps, hs2 hL0 ⟨r, hrt⟩, boolNat]
          exact hz 10 (Nat.le_refl 10)
      · change f (L + 1) = (env tgt0).val; have h1 : ¬ (L + 1 < L) := by omega
        have h2 : ¬ (L + 1 = L) := by omega
        simp only [f, h1, h2, ↓reduceIte]
      · intro i hi
        by_cases hilt : i < L
        · have h3 := hs3 ⟨i, by omega⟩ (by simpa [iS] using hilt); rcases h3 with ⟨ab, hda, hale, _, _⟩
          simp only [psS2, iS2, aS, LS2, iS, appendEnv_castAdd, appendEnv_natAdd, snocEnv_finLast,
            snocEnv_castSucc, LS, psS] at hda hale
          rw [hf_eq i hilt (ab ⟨0, by decide⟩) hda.1 hda.2]; exact hale
        · have hieq : i = L := by omega
          subst hieq; simp only [f, Nat.lt_irrefl, ↓reduceIte]; exact hs4a
      · intro i hi
        by_cases hilt : i < L
        · have h3 := hs3 ⟨i, by omega⟩ (by simpa [iS] using hilt); rcases h3 with ⟨ab, hda, _, hbs, hrv⟩
          simp only [psS2, iS2, aS, bS, LS2, vLS2, ipS3, iS, appendEnv_castAdd, appendEnv_natAdd,
            snocEnv_finLast, snocEnv_castSucc, LS, vLS, psS] at hda hbs hrv
          have hfa := hf_eq i hilt (ab ⟨0, by decide⟩) hda.1 hda.2; have hfb : f (i + 1) = (ab ⟨1, by decide⟩).val := by
            rcases hbs with ⟨ip, hsu, hipl, hdb, hb1024⟩ | ⟨hsu, hbe⟩
            · rw [← hsu] at hipl hdb; exact hf_eq (i + 1) hipl (ab ⟨1, by decide⟩) hdb hb1024
            · have hfl : f L = vL.val := by simp [f]
              rw [hsu, hfl]; exact congrArg Fin.val hbe.symm
          refine ⟨by omega, by rw [hfa]; exact (ab ⟨0, by decide⟩).isLt,
            by rw [hfb]; exact (ab ⟨1, by decide⟩).isLt, ?_⟩
          have h1 : (⟨f i, by rw [hfa]; exact (ab ⟨0, by decide⟩).isLt⟩ : Fin n) =
              ab ⟨0, by decide⟩ := Fin.ext hfa
          have h2 : (⟨f (i + 1), by rw [hfb]; exact (ab ⟨1, by decide⟩).isLt⟩ : Fin n) =
              ab ⟨1, by decide⟩ := Fin.ext hfb
          rw [h1, h2]; exact hrv
        · have hieq : i = L := by omega
          subst hieq
          have hfa : f L = vL.val := by simp [f]
          have hfb : f (L + 1) = (env tgt0).val := by
            simp only [f, show ¬ (L + 1 < L) by omega, show ¬ (L + 1 = L) by omega, ↓reduceIte]
          refine ⟨by omega, by rw [hfa]; exact vL.isLt, by rw [hfb]; exact (env tgt0).isLt, ?_⟩
          have h1 : (⟨L, by omega⟩ : Fin n) = env L0 := Fin.ext rfl
          have h2 : (⟨f L, by rw [hfa]; exact vL.isLt⟩ : Fin n) = vL := Fin.ext hfa
          have h3 : (⟨f (L + 1), by rw [hfb]; exact (env tgt0).isLt⟩ : Fin n) = env tgt0 := Fin.ext hfb
          rw [h1, h2, h3]; exact hs4b
    · intro himp ⟨hn2, hLeq, hL528⟩; rcases himp ⟨hn2, hLeq, hL528⟩ with ⟨f, hf0, hftgt, hfle, hfstep⟩
      have ⟨h2Llt, _, hL1n⟩ := log2_pred_bounds hn2; rw [← hLeq] at h2Llt hL1n; let vs : Fin 11 → Fin n := fun t =>
        if ht : t.val < 10 then ⟨packBitPlane f t.val L, Nat.lt_trans (packBitPlane_lt f t.val L) h2Llt⟩
        else ⟨f L, Nat.lt_of_le_of_lt (hfle L (Nat.le_refl L)) hL1n⟩
      refine ⟨vs, ?_, ?_, ?_, ?_, ?_⟩
      · intro hL0; simp only [LS, vLS, appendEnv_castAdd, appendEnv_natAdd] at hL0 ⊢
        dsimp only [vs]; simp only [show ¬ (10 < 10) by decide, ↓reduceDIte]; dsimp only [L]; rw [hL0]; exact hf0
      · intro hLne t; simp only [LS, psS, appendEnv_castAdd, appendEnv_natAdd] at hLne ⊢; have ht : t.val < 10 := t.isLt
        simp only [vs, ht, ↓reduceDIte]; rw [bitPred_packBitPlane f t.val L 0 (by omega), hf0, bitPred_eq_div_mod]; simp
      · intro i hi; simp only [iS, LS, appendEnv_castAdd, snocEnv_finLast, snocEnv_castSucc] at hi
        rcases hfstep i.val (Nat.le_of_lt hi) with ⟨_, ha', hb', hrv⟩
        let ab : Fin 2 → Fin n := fun t => if t.val = 0 then ⟨f i.val, ha'⟩ else ⟨f (i.val + 1), hb'⟩
        refine ⟨ab, ?_, ?_, ?_, ?_⟩
        · simp only [psS2, iS2, aS, iS, psS, appendEnv_castAdd, appendEnv_natAdd, snocEnv_finLast, snocEnv_castSucc]
          refine ⟨fun t => ?_, by
            have := hfle i.val (Nat.le_of_lt hi); simp only [ab, ↓reduceIte]; dsimp only [L] at *; omega⟩
          simp only [ab, vs, t.isLt, ↓reduceDIte, ↓reduceIte]; exact (bitPred_packBitPlane f t.val L i.val hi).symm
        · simp only [aS, LS2, LS, appendEnv_castAdd, appendEnv_natAdd, snocEnv_castSucc]
          exact hfle i.val (Nat.le_of_lt hi)
        · simp only [iS2, LS2, bS, vLS2, psS2, ipS3, iS, LS, vLS, psS, appendEnv_castAdd, appendEnv_natAdd,
            snocEnv_finLast, snocEnv_castSucc]
          by_cases hi1 : i.val + 1 < L
          · left; refine ⟨⟨i.val + 1, by omega⟩, rfl, hi1, fun t => ?_, by
              have := hfle (i.val + 1) (Nat.le_of_lt hi1)
              simp only [ab, show ¬ (1 = 0) by decide, ↓reduceIte]; dsimp only [L] at *; omega⟩
            simp only [ab, vs, t.isLt, ↓reduceDIte, show ¬ (1 = 0) by decide, ↓reduceIte]
            exact (bitPred_packBitPlane f t.val L (i.val + 1) hi1).symm
          · right; have heq : i.val + 1 = L := by omega
            refine ⟨heq, Fin.ext ?_⟩; dsimp only [ab, vs]; simp [heq]
        · simp only [origS, iS2, aS, bS, iS, appendEnv_castAdd, appendEnv_natAdd, snocEnv_finLast, snocEnv_castSucc]
          exact hrv
      · simp only [vLS, LS, appendEnv_castAdd, appendEnv_natAdd]
        exact hfle L (Nat.le_refl L)
      · simp only [origS, LS, vLS, tgtS, appendEnv_castAdd, appendEnv_natAdd]
        rcases hfstep L (Nat.le_refl L) with ⟨_, ha', hb', hrv⟩
        have h1 : (⟨L, by omega⟩ : Fin n) = env L0 := Fin.ext rfl
        have h2 : (⟨f L, ha'⟩ : Fin n) = vs ⟨10, by decide⟩ := Fin.ext (by dsimp only [vs]; simp)
        have h3 : (⟨f (L + 1), hb'⟩ : Fin n) = env tgt0 := Fin.ext hftgt; rw [h1, h2, h3] at hrv; exact hrv
  -- Branch 2 (`528 ≤ L`): `∃ vs : Fin 6 → Fin n` (`q, q1, s, w, M, T`) + `∀ b ≤ M, ∃ B`
  have hLarge : FOArithDef (k := base) (fun n env =>
      (2 ≤ n ∧ (env L0).val = Nat.log2 (n - 1) ∧ ¬ (env L0).val < 528) →
        ∃ f : Nat → Nat, f 0 = 0 ∧ f ((env L0).val + 1) = (env tgt0).val ∧
          (∀ i ≤ (env L0).val, f i ≤ (env L0).val + 1) ∧
          (∀ i ≤ (env L0).val, ∃ (hi : i < n) (ha : f i < n) (hb : f (i + 1) < n),
            R n (snocEnv (snocEnv (snocEnv (fun j : Fin k => env j.castSucc) ⟨i, hi⟩)
              ⟨f i, ha⟩) ⟨f (i + 1), hb⟩))) := by
    let m6 := base + 6; let orig6 : Fin k → Fin m6 := fun j => finL (b := 6) j.castSucc
    let L6 : Fin m6 := finL (b := 6) L0; let tgt6 : Fin m6 := finL (b := 6) tgt0
    let q6 : Fin m6 := finR base ⟨0, by decide⟩; let q16 : Fin m6 := finR base ⟨1, by decide⟩
    let s6 : Fin m6 := finR base ⟨2, by decide⟩; let w6 : Fin m6 := finR base ⟨3, by decide⟩
    let M6 : Fin m6 := finR base ⟨4, by decide⟩; let T6 : Fin m6 := finR base ⟨5, by decide⟩
    have hT0 := ((foZero_def (k := m6 + 1) (Fin.last m6)).and
      (foModPow2_def T6.castSucc s6.castSucc (Fin.last m6))).ex
    -- Per-block `(b, B)` over `Fin (m6 + 2)` (via `all` for `b`, `ex` for `B`)
    let m8 := m6 + 2; let b8 : Fin m8 := (Fin.last m6).castSucc; let B8 : Fin m8 := Fin.last (m6 + 1)
    let L8 : Fin m8 := L6.castSucc.castSucc; let tgt8 : Fin m8 := tgt6.castSucc.castSucc
    let q8 : Fin m8 := q6.castSucc.castSucc; let q18 : Fin m8 := q16.castSucc.castSucc
    let s8 : Fin m8 := s6.castSucc.castSucc; let w8 : Fin m8 := w6.castSucc.castSucc
    let M8 : Fin m8 := M6.castSucc.castSucc; let T8 : Fin m8 := T6.castSucc.castSucc
    let orig8 : Fin k → Fin m8 := fun j => (orig6 j).castSucc.castSucc
    have hBStart := ((foGetSlot_def T8.castSucc b8.castSucc q8.castSucc s8.castSucc (Fin.last m8)).and
      (foModPow2_def B8.castSucc s8.castSucc (Fin.last m8))).ex
    let bp2 : Fin (m8 + 2) := finR m8 ⟨0, by decide⟩; let t12 : Fin (m8 + 2) := finR m8 ⟨1, by decide⟩
    have hBEnd := (FODef.lt b8 M8).imp (((foSucc_def (finL (b := 2) b8) bp2).and
      ((foGetSlot_def (finL (b := 2) T8) bp2 (finL (b := 2) q8) (finL (b := 2) s8) t12).and
       (foGetSlot_def (finL (b := 2) B8) (finL (b := 2) w8) (finL (b := 2) q8) (finL (b := 2) s8) t12))).exTuple)
    -- Per-step `∀ r < w` over `Fin (m8 + 1)` + `∃ bw idx` via `exTuple (m := 2)`
    let r9 : Fin (m8 + 1) := Fin.last m8; let m11 := (m8 + 1) + 2
    let r11 : Fin m11 := finL (b := 2) r9; let bw11 : Fin m11 := finR (m8 + 1) ⟨0, by decide⟩
    let idx11 : Fin m11 := finR (m8 + 1) ⟨1, by decide⟩
    let L11 : Fin m11 := finL (b := 2) L8.castSucc; let tgt11 : Fin m11 := finL (b := 2) tgt8.castSucc
    let q11 : Fin m11 := finL (b := 2) q8.castSucc; let q111 : Fin m11 := finL (b := 2) q18.castSucc
    let s11 : Fin m11 := finL (b := 2) s8.castSucc; let b11 : Fin m11 := finL (b := 2) b8.castSucc
    let B11 : Fin m11 := finL (b := 2) B8.castSucc
    let orig11 : Fin k → Fin m11 := fun j => finL (b := 2) (orig8 j).castSucc
    let rp14 : Fin (m11 + 3) := finR m11 ⟨0, by decide⟩; let a14 : Fin (m11 + 3) := finR m11 ⟨1, by decide⟩
    let ap14 : Fin (m11 + 3) := finR m11 ⟨2, by decide⟩
    have hLtIdx := (FODef.lt idx11 L11).imp (((foSucc_def (finL (b := 3) r11) rp14).and
      ((foGetSlot_def (finL (b := 3) B11) (finL (b := 3) r11) (finL (b := 3) q11) (finL (b := 3) s11) a14).and
       ((foGetSlot_def (finL (b := 3) B11) rp14 (finL (b := 3) q11) (finL (b := 3) s11) ap14).and
        ((foLeSucc_def a14 (finL (b := 3) L11)).and
         (hRAt (fun j => finL (b := 3) (orig11 j)) (finL (b := 3) idx11) a14 ap14))))).exTuple)
    have hEqIdx := (FODef.eq idx11 L11).imp (((foGetSlot_def B11.castSucc r11.castSucc q11.castSucc
      s11.castSucc (Fin.last m11)).and ((foLeSucc_def (Fin.last m11) L11.castSucc).and
      (hRAt (fun j => (orig11 j).castSucc) idx11.castSucc (Fin.last m11) tgt11.castSucc))).ex)
    have hBSteps := ((FODef.lt r9 w8.castSucc).imp (((foShiftLeft_def b11 q111 bw11).and
      ((foPlus_def bw11 r11 idx11).and (hLtIdx.and hEqIdx))).exTuple)).all
    have hAllB := ((foLe_def (Fin.last m6) M6.castSucc).imp ((hBStart.and (hBEnd.and hBSteps)).ex)).all
    have hEx6 := (((foSucc_def q6 q16).and ((foPow2_def q6 s6).and ((foPow2_def q16 w6).and
      ((foDivPow2_def L6 q16 M6).and (hT0.and hAllB)))))).exTuple
    have hPremL := foGe2_def.and ((foLog2Pred_def L0).and (foLt528_def L0).not)
    refine (hPremL.imp hEx6).ofIff (fun n _ env => ?_)
    dsimp only; let L := (env L0).val; let orig : Fin k → Fin n := fun j => env j.castSucc
    constructor
    · intro himp ⟨hn2, hLeq, hL528⟩; rcases himp ⟨hn2, hLeq, hL528⟩ with ⟨vs, hq1, hs, hw, hM, ⟨z0, hz0, hT0v⟩, hblks⟩
      simp only [q6, q16, s6, w6, M6, T6, L6, appendEnv_finL, appendEnv_finR,
        snocEnv_finLast, snocEnv_castSucc] at hq1 hs hw hM hz0 hT0v hblks
      let q := vs ⟨0, by decide⟩; let q1 := vs ⟨1, by decide⟩; let s := vs ⟨2, by decide⟩
      let w := vs ⟨3, by decide⟩; let M := vs ⟨4, by decide⟩; let T := vs ⟨5, by decide⟩
      have hMval : M.val = L / w.val := by rw [hM, hw]
      have hWpos : 0 < w.val := by rw [hw]; exact Nat.two_pow_pos _
      have hT0eq : T.val % 2 ^ s.val = 0 := by rw [← hT0v, hz0]
      have hBlkEx : ∀ b : Nat, b ≤ M.val → ∃ B : Fin n,
          (∃ t0 : Fin n, (∃ off : Fin n, off.val = b * 2 ^ q.val ∧ t0.val = (T.val / 2 ^ off.val) % 2 ^ s.val) ∧
            t0.val = B.val % 2 ^ s.val) ∧
          (b < M.val → ∃ bp t1 : Fin n, b + 1 = bp.val ∧
            (∃ off : Fin n, off.val = bp.val * 2 ^ q.val ∧ t1.val = (T.val / 2 ^ off.val) % 2 ^ s.val) ∧
            (∃ off : Fin n, off.val = w.val * 2 ^ q.val ∧ t1.val = (B.val / 2 ^ off.val) % 2 ^ s.val)) ∧
          (∀ r : Fin n, r.val < w.val → ∃ bw idx : Fin n, bw.val = b * 2 ^ q1.val ∧ idx.val = bw.val + r.val ∧
            (idx.val < L → ∃ rp a a' : Fin n, r.val + 1 = rp.val ∧
              (∃ off : Fin n, off.val = r.val * 2 ^ q.val ∧ a.val = (B.val / 2 ^ off.val) % 2 ^ s.val) ∧
              (∃ off : Fin n, off.val = rp.val * 2 ^ q.val ∧ a'.val = (B.val / 2 ^ off.val) % 2 ^ s.val) ∧
              a.val ≤ L + 1 ∧ R n (snocEnv (snocEnv (snocEnv orig idx) a) a')) ∧
            (idx.val = L → ∃ a : Fin n,
              (∃ off : Fin n, off.val = r.val * 2 ^ q.val ∧ a.val = (B.val / 2 ^ off.val) % 2 ^ s.val) ∧
              a.val ≤ L + 1 ∧ R n (snocEnv (snocEnv (snocEnv orig idx) a) (env tgt0)))) := by
        intro b hb; have hbn : b < n := Nat.lt_of_le_of_lt hb M.isLt
        rcases hblks ⟨b, hbn⟩ (by simpa [M] using hb) with ⟨B, hst, hend, hsteps⟩; refine ⟨B, ?_, ?_, ?_⟩
        · simpa [T8, b8, q8, s8, B8, T6, q6, s6, q, s, T] using hst
        · intro hlt; rcases hend (by simpa [b8, M8, M6, M] using hlt) with ⟨u, hu1, hu2, hu3⟩
          exact ⟨u ⟨0, by decide⟩, u ⟨1, by decide⟩,
            by simpa [b8, bp2] using hu1,
            by simpa [T8, bp2, q8, s8, t12, T6, q6, s6, q, s, T] using hu2,
            by simpa [B8, w8, q8, s8, t12, w6, q6, s6, q, s, w] using hu3⟩
        · intro r hr; rcases hsteps r (by simpa [r9, w8, w6, w] using hr) with ⟨u, hbw, hidx, hlt, heq⟩
          refine ⟨u ⟨0, by decide⟩, u ⟨1, by decide⟩,
            by simpa [b11, q111, bw11, b8, q18, q16, q1] using hbw,
            by simpa [bw11, r11, idx11, r9] using hidx.symm, ?_, ?_⟩
          · intro hi; rcases hlt (by simpa [idx11, L11, L8, L6, L] using hi) with ⟨v, hsr, ha, ha', hale, hrv⟩
            exact ⟨v ⟨0, by decide⟩, v ⟨1, by decide⟩, v ⟨2, by decide⟩,
              by simpa [r11, rp14, r9] using hsr,
              by simpa [B11, r11, q11, s11, a14, r9, B8, q8, s8, q6, s6, q, s] using ha,
              by simpa [B11, rp14, q11, s11, ap14, B8, q8, s8, q6, s6, q, s] using ha',
              by simpa [a14, L11, L8, L6, L] using hale,
              by simpa [orig11, idx11, a14, ap14, orig8, orig6, orig] using hrv⟩
          · intro hi; rcases heq (Fin.ext (by simpa [idx11, L11, L8, L6, L] using hi)) with ⟨a, ha, hale, hrv⟩
            exact ⟨a, by simpa [B11, r11, q11, s11, r9, B8, q8, s8, q6, s6, q, s] using ha,
              by simpa [L11, L8, L6, L] using hale,
              by simpa [orig11, idx11, tgt11, orig8, tgt8, orig6, tgt6, orig] using hrv⟩
      let Bfn : (b : Nat) → b ≤ M.val → Fin n := fun b hb => Classical.choose (hBlkEx b hb)
      have hBfn : ∀ (b : Nat) (hb : b ≤ M.val), _ := fun b hb => Classical.choose_spec (hBlkEx b hb)
      let f : Nat → Nat := fun i =>
        if hi : i ≤ L then
          ((Bfn (i / w.val) (by rw [hMval]; exact Nat.div_le_div_right hi)).val /
            2 ^ ((i % w.val) * 2 ^ q.val)) % 2 ^ s.val
        else (env tgt0).val
      have hB0_T : ∀ (b : Nat) (hb : b ≤ M.val),
          (Bfn b hb).val % 2 ^ s.val = (T.val / 2 ^ (b * 2 ^ q.val)) % 2 ^ s.val := fun b hb => by
        rcases (hBfn b hb).1 with ⟨t0, ⟨off, ho1, ho2⟩, hm⟩; rw [← hm, ho2, ho1]
      have hBw_T : ∀ (b : Nat) (hb : b < M.val),
          ((Bfn b (Nat.le_of_lt hb)).val / 2 ^ (w.val * 2 ^ q.val)) % 2 ^ s.val =
          (T.val / 2 ^ ((b + 1) * 2 ^ q.val)) % 2 ^ s.val := fun b hb => by
        rcases (hBfn b (Nat.le_of_lt hb)).2.1 hb with ⟨bp, t1, hbp, ⟨o1, ho1a, ho1b⟩, ⟨o2, ho2a, ho2b⟩⟩
        rw [← ho2a, ← ho2b, ho1b, ho1a, ← hbp]
      have ⟨_, _, hL1n⟩ := log2_pred_bounds hn2; rw [← hLeq] at hL1n; refine ⟨f, ?_, ?_, ?_, ?_⟩
      · have h0L : 0 ≤ L := Nat.zero_le L
        simp only [f, h0L, ↓reduceDIte, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
        rw [hB0_T 0 (Nat.zero_le _)]; simp [hT0eq]
      · change f (L + 1) = (env tgt0).val; have hnot : ¬ L + 1 ≤ L := by omega
        simp only [f, hnot, ↓reduceDIte]
      · intro i hi; change i ≤ L at hi; let b := i / w.val; let r := i % w.val
        have hb : b ≤ M.val := by rw [hMval]; exact Nat.div_le_div_right hi
        have hrw : r < w.val := Nat.mod_lt i hWpos
        rcases (hBfn b hb).2.2 ⟨r, Nat.lt_trans hrw w.isLt⟩ hrw with ⟨bw, idx, hbw, hidx, hlt, heq⟩
        have hidx_i : idx.val = i := by rw [hidx, hbw, ← hw, Nat.mul_comm b w.val]; exact Nat.div_add_mod i w.val
        have hfi : f i = ((Bfn b hb).val / 2 ^ (r * 2 ^ q.val)) % 2 ^ s.val := by
          simp only [f, hi, ↓reduceDIte]; rfl
        rw [hfi]
        by_cases hilt : i < L
        · rcases hlt (by omega) with ⟨_, a, _, _, ⟨off, ho1, ho2⟩, _, hale, _⟩; rw [← ho1, ← ho2]; exact hale
        · rcases heq (by omega) with ⟨a, ⟨off, ho1, ho2⟩, hale, _⟩; rw [← ho1, ← ho2]; exact hale
      · intro i hi; change i ≤ L at hi; let b := i / w.val; let r := i % w.val
        have hb : b ≤ M.val := by rw [hMval]; exact Nat.div_le_div_right hi
        have hrw : r < w.val := Nat.mod_lt i hWpos
        rcases (hBfn b hb).2.2 ⟨r, Nat.lt_trans hrw w.isLt⟩ hrw with ⟨bw, idx, hbw, hidx, hlt, heq⟩
        have hidx_i : idx.val = i := by rw [hidx, hbw, ← hw, Nat.mul_comm b w.val]; exact Nat.div_add_mod i w.val
        have hfi : f i = ((Bfn b hb).val / 2 ^ (r * 2 ^ q.val)) % 2 ^ s.val := by
          simp only [f, hi, ↓reduceDIte]; rfl
        by_cases hilt : i < L
        · rcases hlt (by omega) with ⟨rp, a, a', hsr, ⟨o1, ho1a, ho1b⟩, ⟨o2, ho2a, ho2b⟩, _, hrv⟩
          have hfa : f i = a.val := by rw [hfi, ← ho1a, ← ho1b]
          have hfb : f (i + 1) = a'.val := by
            have hi1L : i + 1 ≤ L := by omega
            simp only [f, hi1L, ↓reduceDIte]
            by_cases hr1w : r + 1 < w.val
            · have hsplit : i + 1 = w.val * b + (r + 1) := by have := Nat.div_add_mod i w.val; dsimp only [b, r]; omega
              have hdiv1 : (i + 1) / w.val = b := by
                rw [hsplit, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hr1w, Nat.add_zero]
              have hmod1 : (i + 1) % w.val = r + 1 := by
                rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1w]
              simp only [hdiv1, hmod1]; rw [hsr, ← ho2a, ← ho2b]
            · have hr1eq : r + 1 = w.val := by omega
              have hi1eq : i + 1 = w.val * (b + 1) := by
                have := Nat.div_add_mod i w.val; rw [Nat.mul_succ]; dsimp only [b, r]; omega
              have hdiv1 : (i + 1) / w.val = b + 1 := by rw [hi1eq, Nat.mul_div_right _ hWpos]
              have hmod1 : (i + 1) % w.val = 0 := by rw [hi1eq, Nat.mul_mod_right]
              have hbM : b < M.val := by
                have hle : b + 1 ≤ M.val := by rw [hMval, ← hdiv1]; exact Nat.div_le_div_right hi1L
                omega
              simp only [hdiv1, hmod1, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
              rw [hB0_T (b + 1) hbM, ← hBw_T b hbM, ← hr1eq, hsr, ← ho2a, ← ho2b]
          refine ⟨by omega, by rw [hfa]; exact a.isLt, by rw [hfb]; exact a'.isLt, ?_⟩
          have h1 : (⟨i, by omega⟩ : Fin n) = idx := Fin.ext hidx_i.symm
          have h2 : (⟨f i, by rw [hfa]; exact a.isLt⟩ : Fin n) = a := Fin.ext hfa
          have h3 : (⟨f (i + 1), by rw [hfb]; exact a'.isLt⟩ : Fin n) = a' := Fin.ext hfb; rw [h1, h2, h3]; exact hrv
        · rcases heq (by omega) with ⟨a, ⟨o1, ho1a, ho1b⟩, _, hrv⟩
          have hfa : f i = a.val := by rw [hfi, ← ho1a, ← ho1b]
          have hfb : f (i + 1) = (env tgt0).val := by
            have hnot : ¬ i + 1 ≤ L := by omega
            simp only [f, hnot, ↓reduceDIte]
          refine ⟨by omega, by rw [hfa]; exact a.isLt, by rw [hfb]; exact (env tgt0).isLt, ?_⟩
          have h1 : (⟨i, by omega⟩ : Fin n) = idx := Fin.ext hidx_i.symm
          have h2 : (⟨f i, by rw [hfa]; exact a.isLt⟩ : Fin n) = a := Fin.ext hfa
          have h3 : (⟨f (i + 1), by rw [hfb]; exact (env tgt0).isLt⟩ : Fin n) = env tgt0 := Fin.ext hfb
          rw [h1, h2, h3]; exact hrv
    · intro himp ⟨hn2, hLeq, hL528⟩; rcases himp ⟨hn2, hLeq, hL528⟩ with ⟨f, hf0, hftgt, hfle, hfstep⟩
      have hLge : 528 ≤ L := by omega
      have ⟨h2Llt, _, hL1n⟩ := log2_pred_bounds hn2
      rw [← hLeq] at h2Llt hL1n; have hFindMin : ∀ fuel start : Nat, 4 ≤ start →
          (∀ j, 4 ≤ j → j < start → 2 ^ (2 ^ j) ≤ L + 1) →
          L + 1 < 2 ^ (2 ^ (start + fuel)) →
          ∃ q, 4 ≤ q ∧ L + 1 < 2 ^ (2 ^ q) ∧ (5 ≤ q → 2 ^ (2 ^ (q - 1)) ≤ L + 1) := by
        intro fuel; induction fuel with
        | zero =>
            intro start hs hprev hfit
            exact ⟨start, hs, by simpa using hfit, fun h5 => hprev (start - 1) (by omega) (by omega)⟩
        | succ fuel ih =>
            intro start hs hprev hfit
            by_cases hnow : L + 1 < 2 ^ (2 ^ start)
            · exact ⟨start, hs, hnow, fun h5 => hprev (start - 1) (by omega) (by omega)⟩
            · refine ih (start + 1) (by omega) (fun j hj1 hj2 => ?_)
                (by rw [show start + 1 + fuel = start + (fuel + 1) by omega]; exact hfit)
              by_cases hjs : j < start
              · exact hprev j hj1 hjs
              · rw [show j = start by omega]; omega
      have hTopFit : L + 1 < 2 ^ (2 ^ (4 + L)) :=
        Nat.lt_of_lt_of_le (nat_lt_two_pow_self (L + 1))
          (Nat.pow_le_pow_right (by decide)
            (Nat.le_trans (Nat.le_of_lt (nat_lt_two_pow_self (L + 1)))
              (Nat.pow_le_pow_right (by decide) (by omega))))
      rcases hFindMin L 4 (Nat.le_refl 4) (fun j h1 h2 => by omega) hTopFit with ⟨qv, hq4, hqfit, hqmin⟩
      have ⟨hb1, hb2, hb3⟩ := block_width_bounds hLge hq4 hqfit hqmin
      let sv := 2 ^ qv; let wv := 2 * sv; let Mv := L / wv; have hhb1 : (wv + 1) * sv ≤ L := hb1
      have hhb3 : wv < L := hb3; have hsv_pos : 0 < sv := Nat.two_pow_pos qv
      have hwPow : wv = 2 ^ (qv + 1) := by dsimp only [wv, sv]; rw [Nat.pow_succ, Nat.mul_comm]
      have hqv_lt_sv : qv < sv := nat_lt_two_pow_self qv
      have hMv_le : Mv ≤ (L + 1) / wv := Nat.div_le_div_right (Nat.le_succ L)
      have hT_bits : (Mv + 1) * sv ≤ L := Nat.le_trans (Nat.mul_le_mul_right sv (Nat.succ_le_succ hMv_le)) hb2
      let Tv := packSlots sv (fun b => if b * wv ≤ L then f (b * wv) else 0) (Mv + 1)
      have hT_sl : ∀ b < Mv + 1, (if b * wv ≤ L then f (b * wv) else 0) < 2 ^ sv := fun b _ => by
        by_cases hle : b * wv ≤ L
        · simp only [hle, ↓reduceIte]; exact Nat.lt_of_le_of_lt (hfle _ hle) hqfit
        · simp only [hle, ↓reduceIte]; exact Nat.two_pow_pos sv
      have hTv_lt : Tv < n :=
        Nat.lt_trans (Nat.lt_of_lt_of_le (packSlots_lt sv _ (Mv + 1) hT_sl)
          (Nat.pow_le_pow_right (by decide) hT_bits)) h2Llt
      have hTv_get : ∀ b ≤ Mv, (Tv / 2 ^ (b * sv)) % 2 ^ sv = f (b * wv) := fun b hb => by
        have hbwL : b * wv ≤ L := Nat.le_trans (Nat.mul_le_mul_right wv hb) (Nat.div_mul_le_self L wv)
        simpa [Tv, hbwL] using packSlots_get sv _ (Mv + 1) hT_sl b (Nat.lt_succ_of_le hb)
      let vs : Fin 6 → Fin n := fun t => match t.val with
        | 0 => ⟨qv, by omega⟩ | 1 => ⟨qv + 1, by omega⟩ | 2 => ⟨sv, by omega⟩
        | 3 => ⟨wv, by omega⟩ | 4 => ⟨Mv, Nat.lt_of_le_of_lt (Nat.div_le_self L wv) (by omega)⟩
        | _ => ⟨Tv, hTv_lt⟩
      refine ⟨vs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [q6, q16, vs]
      · simp [q6, s6, vs, sv]
      · simp only [q16, w6, appendEnv_finR, vs]; exact hwPow
      · simp only [L6, q16, M6, appendEnv_finL, appendEnv_finR, vs]; exact congrArg (L / ·) hwPow
      · refine ⟨⟨0, by omega⟩, by simp, ?_⟩
        have h0 := hTv_get 0 (Nat.zero_le Mv); simpa [T6, s6, vs, hf0] using h0.symm
      · intro b hb; simp only [M6, appendEnv_finR, snocEnv_finLast, snocEnv_castSucc] at hb
        change b.val ≤ Mv at hb
        let Bv := packSlots sv (fun r => if b.val * wv + r ≤ L then f (b.val * wv + r) else 0) (wv + 1)
        have hB_sl : ∀ r < wv + 1, (if b.val * wv + r ≤ L then f (b.val * wv + r) else 0) < 2 ^ sv := fun r _ => by
          by_cases hle : b.val * wv + r ≤ L
          · simp only [hle, ↓reduceIte]; exact Nat.lt_of_le_of_lt (hfle _ hle) hqfit
          · simp only [hle, ↓reduceIte]; exact Nat.two_pow_pos sv
        have hBv_lt : Bv < n :=
          Nat.lt_trans (Nat.lt_of_lt_of_le (packSlots_lt sv _ (wv + 1) hB_sl)
            (Nat.pow_le_pow_right (by decide) hb1)) h2Llt
        have hBv_get : ∀ r ≤ wv, b.val * wv + r ≤ L → (Bv / 2 ^ (r * sv)) % 2 ^ sv = f (b.val * wv + r) :=
          fun r hr hle => by simpa [Bv, hle] using packSlots_get sv _ (wv + 1) hB_sl r (Nat.lt_succ_of_le hr)
        have hbwL : b.val * wv ≤ L := Nat.le_trans (Nat.mul_le_mul_right wv hb) (Nat.div_mul_le_self L wv)
        have hbs_lt : b.val * sv < n := by
          have : b.val * sv < (Mv + 1) * sv := by
            rw [Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_right sv hb; omega
          omega
        refine ⟨⟨Bv, hBv_lt⟩, ?_, ?_, ?_⟩
        · refine ⟨⟨f (b.val * wv), Nat.lt_of_le_of_lt (hfle _ hbwL) hL1n⟩,
            ⟨⟨b.val * sv, hbs_lt⟩, by simp [b8, q8, q6, vs, sv],
              by simpa [T8, s8, T6, s6, vs] using (hTv_get b.val hb).symm⟩, ?_⟩
          have hg0 := hBv_get 0 (Nat.zero_le wv) (by omega); simpa [B8, s8, s6, vs] using hg0.symm
        · intro hblt; simp only [b8, M8, M6, appendEnv_finR, snocEnv_finLast, snocEnv_castSucc] at hblt
          change b.val < Mv at hblt; have hbpL : (b.val + 1) * wv ≤ L :=
            Nat.le_trans (Nat.mul_le_mul_right wv hblt) (Nat.div_mul_le_self L wv)
          have hbps_lt : (b.val + 1) * sv < n := by
            have := Nat.mul_le_mul_right sv (show b.val + 1 ≤ Mv + 1 by omega); omega
          have hws_lt : wv * sv < n := by
            have : wv * sv < (wv + 1) * sv := by rw [Nat.add_mul, Nat.one_mul]; omega
            omega
          have hbp_lt_n : b.val + 1 < n := by
            have hMvL : Mv ≤ L := Nat.div_le_self L wv; omega
          let u : Fin 2 → Fin n := fun t => if t.val = 0 then ⟨b.val + 1, hbp_lt_n⟩
            else ⟨f ((b.val + 1) * wv), Nat.lt_of_le_of_lt (hfle _ hbpL) hL1n⟩
          refine ⟨u, by simp [b8, bp2, u],
            ⟨⟨(b.val + 1) * sv, hbps_lt⟩, by simp [bp2, q8, q6, vs, sv, u],
              by simpa [T8, s8, t12, T6, s6, vs, u] using (hTv_get (b.val + 1) hblt).symm⟩,
            ⟨⟨wv * sv, hws_lt⟩, by simp only [w8, q8, w6, q6, appendEnv_finL, appendEnv_finR,
              snocEnv_castSucc, vs]; rfl, ?_⟩⟩
          have hgw := hBv_get wv (Nat.le_refl wv) (by rw [Nat.add_mul, Nat.one_mul] at hbpL; exact hbpL)
          have hbw_eq : (b.val + 1) * wv = b.val * wv + wv := by rw [Nat.add_mul, Nat.one_mul]
          simpa [B8, s8, t12, s6, vs, u, hbw_eq] using hgw.symm
        · intro r hr; simp only [r9, w8, w6, appendEnv_finR, snocEnv_finLast, snocEnv_castSucc] at hr
          change r.val < wv at hr; have h2Lm : ∀ m, 3 ≤ m → 2 * m < 2 ^ m := fun m => by
            induction m with
            | zero => intro h; omega
            | succ m ih =>
                intro hm
                by_cases hm2 : m = 2
                · subst hm2; decide
                · rw [Nat.pow_succ, Nat.mul_two]; have := ih (by omega); omega
          have h2L : 2 * L < 2 ^ L := h2Lm L (by omega)
          have hidx_lt : b.val * wv + r.val < n := by dsimp only [L] at h2L hbwL hhb3; omega
          have hrs_lt : r.val * sv < n := by
            have : r.val * sv ≤ wv * sv := Nat.mul_le_mul_right sv (Nat.le_of_lt hr)
            have : wv * sv < (wv + 1) * sv := by rw [Nat.add_mul, Nat.one_mul]; omega
            omega
          have hr1s_lt : (r.val + 1) * sv < n := by
            have : (r.val + 1) * sv ≤ wv * sv := Nat.mul_le_mul_right sv hr
            have : wv * sv < (wv + 1) * sv := by rw [Nat.add_mul, Nat.one_mul]; omega
            omega
          let u : Fin 2 → Fin n := fun t => if t.val = 0 then ⟨b.val * wv, by omega⟩
            else ⟨b.val * wv + r.val, hidx_lt⟩
          refine ⟨u, by simp [b11, q111, bw11, b8, q18, q16, vs, u]; rw [← hwPow],
            by simp [bw11, r11, idx11, r9, u], ?_, ?_⟩
          · intro hilt; simp only [idx11, L11, L8, L6, appendEnv_finL, appendEnv_finR, snocEnv_castSucc] at hilt
            change b.val * wv + r.val < L at hilt
            rcases hfstep (b.val * wv + r.val) (Nat.le_of_lt hilt) with ⟨_, ha', hb', hrv⟩
            let v : Fin 3 → Fin n := fun t => match t.val with
              | 0 => ⟨r.val + 1, by omega⟩ | 1 => ⟨f (b.val * wv + r.val), ha'⟩
              | _ => ⟨f (b.val * wv + r.val + 1), hb'⟩
            refine ⟨v, by simp [r11, rp14, r9, v],
              ⟨⟨r.val * sv, hrs_lt⟩, by simp [r11, q11, r9, q8, q6, vs, sv],
                by simpa [B11, s11, a14, B8, s8, s6, vs, v] using
                  (hBv_get r.val (Nat.le_of_lt hr) (Nat.le_of_lt hilt)).symm⟩,
              ⟨⟨(r.val + 1) * sv, hr1s_lt⟩, by simp [rp14, q11, q8, q6, vs, sv, v], ?_⟩,
              by simpa [a14, L11, L8, L6, v] using hfle _ (Nat.le_of_lt hilt),
              by simpa [orig11, idx11, a14, ap14, orig8, orig6, u, v] using hrv⟩
            have hle1 : b.val * wv + (r.val + 1) ≤ L := by omega
            have hg := hBv_get (r.val + 1) hr hle1
            rw [show b.val * wv + (r.val + 1) = b.val * wv + r.val + 1 by omega] at hg
            simpa [B11, s11, ap14, B8, s8, s6, vs, v] using hg.symm
          · intro hieq
            have hi : b.val * wv + r.val = L := by
              have := congrArg Fin.val hieq; simpa [idx11, L11, L8, L6, u, L] using this
            rcases hfstep (b.val * wv + r.val) (Nat.le_of_eq hi) with ⟨_, ha', hb', hrv⟩
            refine ⟨⟨f (b.val * wv + r.val), ha'⟩,
              ⟨⟨r.val * sv, hrs_lt⟩, by simp [r11, q11, r9, q8, q6, vs, sv],
                by simpa [B11, s11, B8, s8, s6, vs] using
                  (hBv_get r.val (Nat.le_of_lt hr) (Nat.le_of_eq hi)).symm⟩,
              by simpa [L11, L8, L6] using hfle _ (Nat.le_of_eq hi), ?_⟩
            have hft_val : f (b.val * wv + r.val + 1) = (env tgt0).val := by rw [hi, hftgt]
            have hft : (⟨f (b.val * wv + r.val + 1), hb'⟩ : Fin n) = env tgt0 := Fin.ext hft_val
            simpa [orig11, idx11, tgt11, orig8, tgt8, orig6, tgt6, u, ← hft] using hrv
  -- Combine Small-L and Large-L by binding `L = Nat.log2 (n - 1)`
  refine (((foLog2Pred_def L0).imp (hSmall.and hLarge)).all).ofIff (fun n _ env => ?_)
  dsimp only; constructor
  · intro hall hn2; have ⟨_, _, hL1n⟩ := log2_pred_bounds hn2
    have h1 := hall ⟨Nat.log2 (n - 1), by omega⟩ (by simp [L0])
    simp only [L0, tgt0, snocEnv_finLast, snocEnv_castSucc] at h1
    by_cases h528 : Nat.log2 (n - 1) < 528
    · exact h1.1 ⟨hn2, trivial, h528⟩
    · exact h1.2 ⟨hn2, trivial, h528⟩
  · intro h v hv; simp only [L0, tgt0, snocEnv_finLast, snocEnv_castSucc] at hv ⊢
    exact ⟨fun ⟨hn2, _, _⟩ => by rw [hv]; exact h hn2, fun ⟨hn2, _, _⟩ => by rw [hv]; exact h hn2⟩
/-- Helper: `popcountAux x m` stabilizes at `min m b` whenever `x < 2 ^ b`. -/
theorem popcountAux_eq_min {x b : Nat} (hx : x < 2 ^ b) :
    ∀ m : Nat, popcountAux x m = popcountAux x (min m b) := by
  intro m; induction m with
  | zero => simp [popcountAux]
  | succ m ih =>
      by_cases hmb : m < b
      · rw [Nat.min_eq_left (by omega : m + 1 ≤ b), popcountAux, ih, Nat.min_eq_left (by omega : m ≤ b)]
      · rw [Nat.min_eq_right (by omega : b ≤ m + 1), popcountAux, ih,
            Nat.min_eq_right (by omega : b ≤ m), bitPred_eq_false_of_lt_pow hx (by omega)]; simp [boolNat]
/-- Binary popcount `c = popcountAux x m` (number of set bits of `x` below position `m`) is
`FO[<, Bit]`-definable for all `n ≥ 1`. -/
theorem foPopcount_def {k : Nat} (x m c : Fin k) :
    FOArithDef (fun _ env => (env c).val = popcountAux (env x).val (env m).val) := by
  let x3 : Fin (k + 3) := x.castSucc.castSucc.castSucc; let m3 : Fin (k + 3) := m.castSucc.castSucc.castSucc
  let i3 : Fin (k + 3) := (Fin.last k).castSucc.castSucc; let a3 : Fin (k + 3) := (Fin.last (k + 1)).castSucc
  let b3 : Fin (k + 3) := Fin.last (k + 2); have hInc : FOArithDef (k := k + 3) (fun _ env =>
      (env b3).val = (env a3).val +
        if (env i3).val < (env m3).val ∧ bitPred (env x3).val (env i3).val = true then 1 else 0) := by
    let cond := (FODef.lt i3 m3).and (FODef.bit x3 i3)
    refine ((cond.and (foSucc_def a3 b3)).or (cond.not.and (FODef.eq a3 b3))).ofIff (fun _ _ env => ?_)
    dsimp only
    by_cases h : (env i3).val < (env m3).val ∧ bitPred (env x3).val (env i3).val = true
    · simp only [h, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]; omega
    · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, Fin.ext_iff]; omega
  refine (foSmallSeqExists_def _ hInc c).ofIff (fun n _ env => ?_)
  dsimp only
  by_cases hn1 : n = 1
  · subst hn1; simp [popcountAux]
  · have hn2 : 2 ≤ n := by have := (env x).isLt; omega
    have ⟨_, hLle, hL1n⟩ := log2_pred_bounds hn2
    let L := Nat.log2 (n - 1); have hstep_eq : ∀ f : Nat → Nat, f 0 = 0 →
        (∀ i ≤ L, f (i + 1) = f i +
          if i < (env m).val ∧ bitPred (env x).val i = true then 1 else 0) →
        ∀ j ≤ L + 1, f j = popcountAux (env x).val (min j (env m).val) := by
      intro f hf0 hst j; induction j with
      | zero => intro _; simp [hf0, popcountAux]
      | succ j ih =>
          intro hj; rw [hst j (by omega), ih (by omega)]
          by_cases hjm : j < (env m).val
          · rw [Nat.min_eq_left hjm, Nat.min_eq_left (Nat.le_of_lt hjm), popcountAux]
            cases bitPred (env x).val j <;> simp [hjm, boolNat]
          · rw [Nat.min_eq_right (by omega : (env m).val ≤ j + 1),
                Nat.min_eq_right (by omega : (env m).val ≤ j)]; simp [hjm]
    constructor
    · intro h; rcases h hn2 with ⟨f, hf0, hfc, _, hst⟩
      have hst' : ∀ i ≤ L, f (i + 1) = f i +
          if i < (env m).val ∧ bitPred (env x).val i = true then 1 else 0 := fun i hi => by
        rcases hst i hi with ⟨_, _, _, hr⟩; simpa [x3, m3, i3, a3, b3] using hr
      rw [← hfc, hstep_eq f hf0 hst' (L + 1) (Nat.le_refl _), Nat.min_comm]
      exact (popcountAux_eq_min (Nat.lt_of_lt_of_le (env x).isLt hLle) (env m).val).symm
    · intro heq _; let f : Nat → Nat := fun j => popcountAux (env x).val (min j (env m).val)
      have hfle : ∀ j ≤ L + 1, f j ≤ j := fun j _ => Nat.le_trans (popcountAux_le _ _) (Nat.min_le_left _ _)
      refine ⟨f, by simp [f, popcountAux], ?_, fun i hi => Nat.le_trans (hfle i (by omega)) (by omega),
        fun i hi => ?_⟩
      · change popcountAux (env x).val (min (L + 1) (env m).val) = (env c).val
        rw [Nat.min_comm, ← popcountAux_eq_min (Nat.lt_of_lt_of_le (env x).isLt hLle), heq]
      · refine ⟨by omega, Nat.lt_of_le_of_lt (Nat.le_trans (hfle i (by omega)) (by omega)) hL1n,
          Nat.lt_of_le_of_lt (Nat.le_trans (hfle (i + 1) (by omega)) (by omega)) hL1n, ?_⟩
        simp only [x3, m3, i3, a3, b3, snocEnv_finLast, snocEnv_castSucc]
        by_cases him : i < (env m).val
        · simp only [f, Nat.min_eq_left him, Nat.min_eq_left (Nat.le_of_lt him)]
          rw [popcountAux]; cases bitPred (env x).val i <;> simp [him, boolNat]
        · simp only [f, Nat.min_eq_right (by omega : (env m).val ≤ i + 1),
            Nat.min_eq_right (by omega : (env m).val ≤ i), him, false_and, ↓reduceIte, Nat.add_zero]
/-- Helper: column sum `c = mulColSum x y m` is `FO[<, Bit]`-definable whenever `m ≤ Nat.log2 (n - 1)`
and `n ≥ 2`. -/
theorem foColSum_def {k : Nat} (x y m c : Fin k) :
    FOArithDef (fun n env =>
      (2 ≤ n ∧ (env m).val ≤ Nat.log2 (n - 1)) →
        (env c).val = mulColSum (env x).val (env y).val (env m).val) := by
  let x3 : Fin (k + 3) := x.castSucc.castSucc.castSucc; let y3 : Fin (k + 3) := y.castSucc.castSucc.castSucc
  let m3 : Fin (k + 3) := m.castSucc.castSucc.castSucc; let i3 : Fin (k + 3) := (Fin.last k).castSucc.castSucc
  let a3 : Fin (k + 3) := (Fin.last (k + 1)).castSucc; let b3 : Fin (k + 3) := Fin.last (k + 2)
  have hCond : FOArithDef (k := k + 3) (fun _ env =>
      (env i3).val ≤ (env m3).val ∧ bitPred (env x3).val (env i3).val = true ∧
        bitPred (env y3).val ((env m3).val - (env i3).val) = true) := by
    let j4 : Fin (k + 4) := Fin.last (k + 3); refine ((foPlus_def i3.castSucc j4 m3.castSucc).and
      ((FODef.bit x3.castSucc i3.castSucc).and (FODef.bit y3.castSucc j4))).ex.ofIff (fun n _ env => ?_)
    dsimp only; constructor
    · rintro ⟨j, hsum, hx, hy⟩
      simp only [j4, snocEnv_finLast, snocEnv_castSucc] at hsum hx hy
      exact ⟨by omega, hx, by rw [show (env m3).val - (env i3).val = j.val by omega]; exact hy⟩
    · rintro ⟨hle, hx, hy⟩
      refine ⟨⟨(env m3).val - (env i3).val, by have := (env m3).isLt; omega⟩, ?_⟩
      simp [j4, show (env i3).val + ((env m3).val - (env i3).val) = (env m3).val by omega, hx, hy]
  have hInc : FOArithDef (k := k + 3) (fun _ env =>
      (env b3).val = (env a3).val +
        if (env i3).val ≤ (env m3).val ∧ bitPred (env x3).val (env i3).val = true ∧
          bitPred (env y3).val ((env m3).val - (env i3).val) = true then 1 else 0) := by
    refine ((hCond.and (foSucc_def a3 b3)).or (hCond.not.and (FODef.eq a3 b3))).ofIff (fun _ _ env => ?_)
    dsimp only
    by_cases h : (env i3).val ≤ (env m3).val ∧ bitPred (env x3).val (env i3).val = true ∧
        bitPred (env y3).val ((env m3).val - (env i3).val) = true
    · simp only [h, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]; omega
    · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, Fin.ext_iff]; omega
  have hPrem : FOArithDef (k := k) (fun n env => 2 ≤ n ∧ (env m).val ≤ Nat.log2 (n - 1)) := by
    have hLeL : FOArithDef (k := k) (fun n env => (env m).val ≤ Nat.log2 (n - 1)) := by
      refine ((foLog2Pred_def (k := k + 1) (Fin.last k)).and
        (foLe_def m.castSucc (Fin.last k))).ex.ofIff (fun n _ env => ?_)
      dsimp only; constructor
      · rintro ⟨l, hl, hle⟩; simp only [snocEnv_finLast, snocEnv_castSucc] at hl hle; omega
      · intro hle
        by_cases hn1 : n = 1
        · subst hn1; exact ⟨⟨0, by decide⟩, by simp, by simp⟩
        · have ⟨_, _, hL1⟩ := log2_pred_bounds (n := n) (by have := (env m).isLt; omega)
          exact ⟨⟨Nat.log2 (n - 1), by omega⟩, by simp, by simp [hle]⟩
    exact foGe2_def.and hLeL
  refine (hPrem.imp (foSmallSeqExists_def _ hInc c)).ofIff (fun n _ env => ?_)
  dsimp only; have hPref : ∀ (xv yv mv j : Nat),
      let g := fun r => (List.range (min r (mv + 1))).foldl
        (fun acc i => acc + boolNat (bitPred xv i && bitPred yv (mv - i))) 0
      g (j + 1) = g j + if j ≤ mv ∧ bitPred xv j = true ∧ bitPred yv (mv - j) = true then 1 else 0 := by
    intro xv yv mv j g
    by_cases hjm : j ≤ mv
    · simp only [g, Nat.min_eq_left (by omega : j + 1 ≤ mv + 1), Nat.min_eq_left (by omega : j ≤ mv + 1),
        List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases bitPred xv j <;> cases bitPred yv (mv - j) <;> simp [hjm, boolNat]
    · simp only [g, Nat.min_eq_right (by omega : mv + 1 ≤ j + 1), Nat.min_eq_right (by omega : mv + 1 ≤ j),
        hjm, false_and, ↓reduceIte, Nat.add_zero]
  have hLeIdx : ∀ (xv yv mv r : Nat),
      (List.range (min r (mv + 1))).foldl
        (fun acc i => acc + boolNat (bitPred xv i && bitPred yv (mv - i))) 0 ≤ r := by
    intro xv yv mv r; induction r with
    | zero => simp
    | succ r ih => have hp := hPref xv yv mv r; dsimp only at hp; split at hp <;> omega
  constructor
  · intro himp ⟨hn2, hmL⟩; rcases himp ⟨hn2, hmL⟩ hn2 with ⟨f, hf0, hfc, _, hst⟩
    let L := Nat.log2 (n - 1); have huniq : ∀ j ≤ L + 1, f j = (List.range (min j ((env m).val + 1))).foldl
        (fun acc i => acc + boolNat (bitPred (env x).val i && bitPred (env y).val ((env m).val - i))) 0 := by
      intro j; induction j with
      | zero => intro _; simp [hf0]
      | succ j ih =>
          intro hj; rcases hst j (by omega) with ⟨_, _, _, hr⟩
          simp only [x3, y3, m3, i3, a3, b3, snocEnv_finLast, snocEnv_castSucc] at hr
          have hp := hPref (env x).val (env y).val (env m).val j; dsimp only at hp; rw [hr, ih (by omega), ← hp]
    rw [mulColSum_eq_nat, mulColSumNat, ← hfc, huniq (L + 1) (Nat.le_refl _),
        Nat.min_eq_right (by omega)]
  · intro himp ⟨hn2, hmL⟩ _; have ⟨_, _, hL1n⟩ := log2_pred_bounds hn2
    let L := Nat.log2 (n - 1); let f : Nat → Nat := fun r => (List.range (min r ((env m).val + 1))).foldl
      (fun acc i => acc + boolNat (bitPred (env x).val i && bitPred (env y).val ((env m).val - i))) 0
    refine ⟨f, by simp [f], ?_, fun i hi => Nat.le_trans (hLeIdx _ _ _ i) (by omega), fun i hi => ?_⟩
    · dsimp only [f]; rw [Nat.min_eq_right (show (env m).val + 1 ≤ L + 1 by omega)]
      change mulColSumNat (env x).val (env y).val (env m).val = (env c).val; rw [← mulColSum_eq_nat, ← himp ⟨hn2, hmL⟩]
    · refine ⟨by omega, Nat.lt_of_le_of_lt (Nat.le_trans (hLeIdx _ _ _ i) (by omega)) hL1n,
        Nat.lt_of_le_of_lt (Nat.le_trans (hLeIdx _ _ _ (i + 1)) (by omega)) hL1n, ?_⟩
      simp only [x3, y3, m3, i3, a3, b3, snocEnv_finLast, snocEnv_castSucc]
      exact hPref (env x).val (env y).val (env m).val i
/-- Binary multiplication `TIMES(x, y, z)` (`x * y = z`) is definable in `FO[<, Bit]` for all
`n ≥ 1`, via `BIS90DlogtimeUniformityCore.mul_iff_col_carry_chain` and `foSmallSeqExists_def`. -/
theorem foTimes_def {k : Nat} (x y z : Fin k) :
    FOArithDef (fun _ env => (env x).val * (env y).val = (env z).val) := by
  have hSmall8 : FOArithDef (k := k) (fun _ env =>
      (env x).val < 8 ∧ (env y).val < 8 ∧ (env x).val * (env y).val = (env z).val) := by
    refine (FODef.finAny (fun a : Fin 8 => fun _ _ env =>
        ∃ b : Fin 8, (env x).val = a.val ∧ (env y).val = b.val ∧ (env z).val = a.val * b.val)
      (fun a => FODef.finAny (fun b : Fin 8 => fun _ _ env =>
          (env x).val = a.val ∧ (env y).val = b.val ∧ (env z).val = a.val * b.val)
        (fun b => (foConst_def x a.val).and ((foConst_def y b.val).and (foConst_def z (a.val * b.val)))))).ofIff
      (fun _ _ env => ?_)
    dsimp only; constructor
    · rintro ⟨a, b, hx, hy, hz⟩; exact ⟨by omega, by omega, by rw [hx, hy, hz]⟩
    · rintro ⟨hx, hy, hmul⟩; exact ⟨⟨_, hx⟩, ⟨_, hy⟩, rfl, rfl, hmul.symm⟩
  have hGe9 : FOArithDef (k := k) (fun n _ => 9 ≤ n) := by
    have hGe3 : FOArithDef (k := k + 1) (fun _ env => 3 ≤ (env (Fin.last k)).val) :=
      ((foConst_def (Fin.last k) 0).not.and ((foConst_def (Fin.last k) 1).not.and
        (foConst_def (Fin.last k) 2).not)).ofIff (fun _ _ _ => by omega)
    refine ((foLog2Pred_def (k := k + 1) (Fin.last k)).and hGe3).ex.ofIff (fun n _ env => ?_)
    dsimp only; constructor
    · rintro ⟨l, hl, h3⟩; simp only [snocEnv_finLast] at hl h3
      have hpos : n - 1 ≠ 0 := by intro h0; rw [h0] at hl; simp at hl; omega
      have h2 := Nat.log2_self_le hpos
      have h8 : 8 ≤ 2 ^ Nat.log2 (n - 1) :=
        Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    · intro h9; have ⟨_, _, hL1n⟩ := log2_pred_bounds (n := n) (by omega)
      have hL3 : 3 ≤ Nat.log2 (n - 1) := by
        have hlt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := Nat.lt_log2_self
        by_cases h : Nat.log2 (n - 1) < 3
        · have : 2 ^ (Nat.log2 (n - 1) + 1) ≤ 8 := Nat.pow_le_pow_right (by decide) h; omega
        · omega
      exact ⟨⟨Nat.log2 (n - 1), by omega⟩, by simp, by simp [hL3]⟩
  have h2Ln : ∀ n, 9 ≤ n → 2 * (Nat.log2 (n - 1) + 1) ≤ 2 ^ Nat.log2 (n - 1) := fun n h9 => by
    have hL3 : 3 ≤ Nat.log2 (n - 1) := by
      have hlt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := Nat.lt_log2_self
      by_cases h : Nat.log2 (n - 1) < 3
      · have : 2 ^ (Nat.log2 (n - 1) + 1) ≤ 8 := Nat.pow_le_pow_right (by decide) h; omega
      · omega
    generalize Nat.log2 (n - 1) = m at hL3
    induction m with
    | zero => omega
    | succ m ih =>
        by_cases hm2 : m = 2; · subst hm2; decide
        · rw [Nat.pow_succ, Nat.mul_two]; have := ih (by omega); omega
  have hNoOv : FOArithDef (k := k) (fun n env =>
      9 ≤ n → ∀ i j : Nat, Nat.log2 (n - 1) + 1 ≤ i + j →
        ¬ (bitPred (env x).val i = true ∧ bitPred (env y).val j = true)) := by
    let l1 : Fin (k + 1) := Fin.last k; let l3 : Fin (k + 3) := l1.castSucc.castSucc
    let i3 : Fin (k + 3) := (Fin.last (k + 1)).castSucc; let j3 : Fin (k + 3) := Fin.last (k + 2)
    let x3 : Fin (k + 3) := x.castSucc.castSucc.castSucc; let y3 : Fin (k + 3) := y.castSucc.castSucc.castSucc
    let s4 : Fin (k + 4) := Fin.last (k + 3)
    have hGtL := ((foPlus_def i3.castSucc j3.castSucc s4).and (FODef.lt l3.castSucc s4)).ex
    have hAll := ((foLog2Pred_def l1).imp (((FODef.bit x3 i3).and (FODef.bit y3 j3)).imp hGtL.not).all.all).all
    refine (hGe9.imp hAll).ofIff (fun n _ env => ?_)
    dsimp only; constructor
    · intro himp h9 i j hge ⟨hxi, hyj⟩; have ⟨h2L, hLle, hL1n⟩ := log2_pred_bounds (n := n) (by omega)
      have h2L' := h2Ln n h9; have hiL : i ≤ Nat.log2 (n - 1) := by
        by_cases h : i ≤ Nat.log2 (n - 1); · exact h
        · rw [bitPred_eq_false_of_lt_pow (Nat.lt_of_lt_of_le (env x).isLt hLle) (by omega)] at hxi
          exact absurd hxi (by decide)
      have hjL : j ≤ Nat.log2 (n - 1) := by
        by_cases h : j ≤ Nat.log2 (n - 1); · exact h
        · rw [bitPred_eq_false_of_lt_pow (Nat.lt_of_lt_of_le (env y).isLt hLle) (by omega)] at hyj
          exact absurd hyj (by decide)
      have hnot := himp h9 ⟨Nat.log2 (n - 1), by omega⟩ (by simp [l1]) ⟨i, by omega⟩ ⟨j, by omega⟩
      simp only [x3, y3, i3, j3, l3, l1, s4, snocEnv_finLast, snocEnv_castSucc] at hnot
      exact hnot ⟨hxi, hyj⟩ ⟨⟨i + j, by omega⟩, rfl, by show Nat.log2 (n - 1) < i + j; omega⟩
    · intro h h9 l hl i j ⟨hxi, hyj⟩ ⟨s, hsum, hlt⟩
      simp only [x3, y3, i3, j3, l3, l1, s4, snocEnv_finLast, snocEnv_castSucc] at hl hxi hyj hsum hlt
      exact h h9 i.val j.val (by omega) ⟨hxi, hyj⟩
  let tgt0 : Fin (k + 1) := Fin.last k; let x4 : Fin (k + 4) := x.castSucc.castSucc.castSucc.castSucc
  let y4 : Fin (k + 4) := y.castSucc.castSucc.castSucc.castSucc
  let z4 : Fin (k + 4) := z.castSucc.castSucc.castSucc.castSucc
  let i4 : Fin (k + 4) := (Fin.last (k + 1)).castSucc.castSucc; let a4 : Fin (k + 4) := (Fin.last (k + 2)).castSucc
  let b4 : Fin (k + 4) := Fin.last (k + 3); let c7 : Fin (k + 4 + 3) := finR (k + 4) ⟨0, by decide⟩
  let s17 : Fin (k + 4 + 3) := finR (k + 4) ⟨1, by decide⟩; let s27 : Fin (k + 4 + 3) := finR (k + 4) ⟨2, by decide⟩
  have hBitZ := ((FODef.bit (finL (b := 3) z4) (finL (b := 3) i4)).and (foSucc_def s27 s17)).or
    ((FODef.bit (finL (b := 3) z4) (finL (b := 3) i4)).not.and (FODef.eq s27 s17))
  have hStep4 := ((foColSum_def (finL (b := 3) x4) (finL (b := 3) y4) (finL (b := 3) i4) c7).and
    ((foPlus_def c7 (finL (b := 3) a4) s17).and
     ((foPlus_def (finL (b := 3) b4) (finL (b := 3) b4) s27).and hBitZ))).exTuple
  have hCarry := ((foZero_def tgt0).and (foSmallSeqExists_def _ hStep4 tgt0)).ex
  have hLarge9 : FOArithDef (k := k) (fun n env => 9 ≤ n → (env x).val * (env y).val = (env z).val) := by
    refine (hGe9.imp (hNoOv.and hCarry)).ofIff (fun n _ env => ?_)
    dsimp only; constructor
    · intro himp h9; rcases himp h9 with ⟨hno, z0, hz0, hseq⟩
      simp only [tgt0, snocEnv_finLast] at hz0; have ⟨_, hLle, _⟩ := log2_pred_bounds (n := n) (by omega)
      let L := Nat.log2 (n - 1); rw [mul_iff_col_carry_chain (Nat.lt_of_lt_of_le (env x).isLt hLle)
        (Nat.lt_of_lt_of_le (env y).isLt hLle) (Nat.lt_of_lt_of_le (env z).isLt hLle)]
      refine ⟨hno h9, ?_⟩; rcases hseq (by omega) with ⟨K, hK0, hKL1, hKle, hKst⟩
      simp only [tgt0, snocEnv_finLast] at hKL1; refine ⟨K, hK0, by rw [hKL1, hz0], fun j hj => by
        by_cases h : j ≤ L; · exact hKle j h
        · rw [show j = L + 1 by omega, hKL1, hz0]; exact Nat.zero_le _, fun i hi => ?_⟩
      rcases hKst i (by omega) with ⟨_, _, _, u, hcs, hs1, hs2, hbz⟩
      simp only [x4, y4, z4, i4, a4, b4, c7, s17, s27, appendEnv_finL, appendEnv_finR,
        snocEnv_finLast, snocEnv_castSucc] at hcs hs1 hs2 hbz
      have hcs' := hcs ⟨by omega, by omega⟩
      cases hbit : bitPred (env z).val i
      · rcases hbz with ⟨hb1, _⟩ | ⟨_, heq⟩
        · rw [hbit] at hb1; exact absurd hb1 (by decide)
        · have := congrArg Fin.val heq; simp [boolNat]; omega
      · rcases hbz with ⟨_, hsc⟩ | ⟨hb0, _⟩
        · simp [boolNat]; omega
        · exact absurd hbit hb0
    · intro hmul h9; have ⟨h2L, hLle, hL1n⟩ := log2_pred_bounds (n := n) (by omega)
      have h2L' := h2Ln n h9; let L := Nat.log2 (n - 1)
      rcases (mul_iff_col_carry_chain (Nat.lt_of_lt_of_le (env x).isLt hLle)
        (Nat.lt_of_lt_of_le (env y).isLt hLle) (Nat.lt_of_lt_of_le (env z).isLt hLle)).mp (hmul h9)
        with ⟨hno, K, hK0, hKL1, hKle, hKst⟩
      refine ⟨fun _ => hno, ⟨0, by omega⟩, by simp [tgt0], fun _ => ?_⟩
      refine ⟨K, hK0, by simp [tgt0, hKL1], fun i hi => hKle i (by omega), fun i hi => ?_⟩
      have hci_le : mulColSum (env x).val (env y).val i ≤ L + 1 := Nat.le_trans (mulColSum_le _ _ i) (by omega)
      have hst_i := hKst i (by omega); have hKi_le := hKle i (by omega); have hKi1_le := hKle (i + 1) (by omega)
      let u : Fin 3 → Fin n := fun t => match t.val with
        | 0 => ⟨mulColSum (env x).val (env y).val i, by omega⟩
        | 1 => ⟨mulColSum (env x).val (env y).val i + K i, by omega⟩
        | _ => ⟨K (i + 1) + K (i + 1), by omega⟩
      refine ⟨by omega, Nat.lt_of_le_of_lt hKi_le hL1n, Nat.lt_of_le_of_lt hKi1_le hL1n, u, ?_, ?_, ?_, ?_⟩
      · intro _; simp [x4, y4, i4, c7, u]
      · simp [c7, a4, s17, u]
      · simp [b4, s27, u]
      · simp only [z4, i4, s27, s17, appendEnv_finL, appendEnv_finR, snocEnv_finLast, snocEnv_castSucc]
        cases hbit : bitPred (env z).val i
        · right; refine ⟨by decide, Fin.ext ?_⟩; simp [hbit, boolNat] at hst_i; simp [u]; omega
        · left; refine ⟨rfl, ?_⟩; simp [hbit, boolNat] at hst_i; simp [u]; omega
  refine ((hGe9.not.and hSmall8).or (hGe9.and hLarge9)).ofIff (fun n _ env => ?_)
  dsimp only; constructor
  · rintro (⟨_, _, _, hmul⟩ | ⟨h9, hL⟩)
    · exact hmul
    · exact hL h9
  · intro hmul; by_cases h9 : 9 ≤ n
    · exact Or.inr ⟨h9, fun _ => hmul⟩
    · exact Or.inl ⟨h9, by have := (env x).isLt; omega, by have := (env y).isLt; omega, hmul⟩
/-- Explicit closed-form `FOForm 3` defining binary multiplication `TIMES(x, y, z)`. -/
theorem foTimes_exists :
    ∃ φ : FOForm 3, ∀ (n : Nat) (w : BitWord n) (x y z : Fin n),
      evalFO w (fun i => match i.val with | 0 => x | 1 => y | _ => z) φ = true ↔
        x.val * y.val = z.val := by
  rcases foTimes_def (k := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ with ⟨φ, hφ⟩
  exact ⟨φ, fun n w x y z => hφ n w _⟩

/-! ## Section 3: Unified Logic-to-Circuit Compiler (`GenForm → BISCircuit`) -/
/-- `countFin p = 0` iff `p i = false` for every index `i : Fin N`. -/
theorem countFin_eq_zero_iff {N : Nat} (p : Fin N → Bool) :
    countFin p = 0 ↔ ∀ i : Fin N, p i = false := by
  induction N with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ N ih =>
      unfold countFin; rw [Nat.add_eq_zero_iff]
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i.val < N
        · exact (ih (fun j => p j.castSucc)).mp h1 ⟨i.val, hi⟩
        · have heq : i = Fin.last N := Fin.ext (by simp [Fin.last]; have := i.isLt; omega)
          rw [heq]; cases hp : p (Fin.last N)
          · rfl
          · rw [hp] at h2; simp [boolNat] at h2
      · intro hall; exact ⟨(ih _).mpr (fun j => hall j.castSucc), by rw [hall (Fin.last N)]; rfl⟩
/-- If `0 < countFin p`, then there exists an index `i : Fin N` with `p i = true`. -/
theorem countFin_pos_exists {N : Nat} (p : Fin N → Bool) (h : 0 < countFin p) :
    ∃ i : Fin N, p i = true := by
  induction N with
  | zero => simp [countFin] at h
  | succ N ih =>
      unfold countFin at h
      cases hp : p (Fin.last N)
      · rw [hp] at h; simp only [boolNat] at h; rcases ih (fun j => p j.castSucc) h with ⟨j, hj⟩
        exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last N, hp⟩
/-- Turning one `true` entry `a` to `false` decrements `countFin` by exactly `1`. -/
theorem countFin_update_false {N : Nat} (p : Fin N → Bool) (a : Fin N) (ha : p a = true) :
    countFin p = countFin (fun i => if i = a then false else p i) + 1 := by
  induction N with
  | zero => exact Fin.elim0 a
  | succ N ih =>
      unfold countFin
      by_cases haN : a.val < N
      · have hne : Fin.last N ≠ a := fun heq => by
          have := congrArg Fin.val heq; simp [Fin.last] at this; omega
        have hih := ih (fun j => p j.castSucc) ⟨a.val, haN⟩ ha
        have hcongr : countFin (fun j : Fin N => if j.castSucc = a then false else p j.castSucc) =
            countFin (fun j : Fin N => if j = ⟨a.val, haN⟩ then false else p j.castSucc) :=
          countFin_congr fun j => by
            by_cases hj : j = ⟨a.val, haN⟩
            · have h1 : j.castSucc = a := Fin.ext (by rw [Fin.val_castSucc, hj])
              rw [h1, hj]; simp
            · have h1 : j.castSucc ≠ a := fun heq => hj (Fin.ext (by simpa using congrArg Fin.val heq))
              simp only [hj, h1, ↓reduceIte]
        rw [hcongr]; simp only [hne, ↓reduceIte]; omega
      · have haEq : a = Fin.last N := Fin.ext (by simp [Fin.last]; have := a.isLt; omega); subst haEq
        have hcongr : countFin (fun j : Fin N => if j.castSucc = Fin.last N then false else p j.castSucc) =
            countFin (fun j : Fin N => p j.castSucc) :=
          countFin_congr fun j => by
            have hne : j.castSucc ≠ Fin.last N := fun heq => by
              have := congrArg Fin.val heq; simp [Fin.last] at this; have := j.isLt; omega
            simp only [hne, ↓reduceIte]
        rw [hcongr, ha]; simp [boolNat]
/-- Counting invariance under an injection `f : Fin A → Fin B` mapping `p`-trues onto `q`-trues. -/
theorem countFin_eq_of_inj_surj {A B : Nat} (f : Fin A → Fin B) (p : Fin A → Bool) (q : Fin B → Bool)
    (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂)
    (himg : ∀ a, q (f a) = p a)
    (hsurj : ∀ b, q b = true → ∃ a, f a = b) :
    countFin p = countFin q := by
  suffices ∀ k : Nat, ∀ (p : Fin A → Bool) (q : Fin B → Bool),
      countFin p = k → (∀ a, q (f a) = p a) → (∀ b, q b = true → ∃ a, f a = b) →
      countFin q = k from (this (countFin p) p q rfl himg hsurj).symm
  intro k; induction k with
  | zero =>
      intro p q hp0 himg hsurj; have hpF := (countFin_eq_zero_iff p).mp hp0
      refine (countFin_eq_zero_iff q).mpr fun b => ?_
      cases hb : q b
      · rfl
      · rcases hsurj b hb with ⟨a, rfl⟩; rw [himg a, hpF a] at hb; exact absurd hb (by decide)
  | succ k ih =>
      intro p q hpk himg hsurj; rcases countFin_pos_exists p (by omega) with ⟨a, ha⟩
      let p' : Fin A → Bool := fun x => if x = a then false else p x
      let q' : Fin B → Bool := fun y => if y = f a then false else q y; have hupd := countFin_update_false p a ha
      have hp' : countFin p' = k := by change countFin p = countFin p' + 1 at hupd; omega
      have hq' := countFin_update_false q (f a) (by rw [himg a, ha]); have himg' : ∀ x, q' (f x) = p' x := fun x => by
        dsimp only [p', q']
        by_cases hxa : x = a
        · subst hxa; simp
        · have hne : f x ≠ f a := fun heq => hxa (hinj x a heq); simp [hxa, hne, himg x]
      have hsurj' : ∀ b, q' b = true → ∃ x, f x = b := fun b hb => by
        dsimp only [q'] at hb
        by_cases hbfa : b = f a
        · simp [hbfa] at hb
        · simp only [hbfa, ↓reduceIte] at hb; exact hsurj b hb
      rw [hq', ih p' q' hp' himg' hsurj']
/-- Tuple-counting version of `countFin_eq_of_inj_surj` relating `countFin` on circuit gates to
`countTuples` on `r`-tuples `Fin r → Fin n`. -/
theorem countFin_eq_countTuples {n r N : Nat} (f : (Fin r → Fin n) → Fin N)
    (p : (Fin r → Fin n) → Bool) (q : Fin N → Bool)
    (hinj : ∀ v₁ v₂, f v₁ = f v₂ → v₁ = v₂)
    (himg : ∀ vs, q (f vs) = p vs)
    (hsurj : ∀ g, q g = true → ∃ vs, f vs = g) :
    countFin q = countTuples p := by
  unfold countTuples; refine (countFin_eq_of_inj_surj (fun g : Fin (n ^ r) => f (decodeTuple g))
    (fun g => p (decodeTuple g)) q ?_ (fun g => himg (decodeTuple g)) ?_).symm
  · intro g₁ g₂ heq; have := congrArg encodeTuple (hinj _ _ heq)
    rwa [encodeTuple_decodeTuple, encodeTuple_decodeTuple] at this
  · intro g hg; rcases hsurj g hg with ⟨vs, rfl⟩; exact ⟨encodeTuple vs, by rw [decodeTuple_encodeTuple]⟩
/-- Flattened AST node operation for the unified logic-to-circuit compiler. -/
inductive GenNodeOp (m : Nat) where
  | input (x : Nat) | eq (x y : Nat) | lt (x y : Nat) | bit (x y : Nat) | const (b : Bool)
  | not (c : Nat) | and (c₁ c₂ : Nat) | or (c₁ c₂ : Nat)
  | ex (c : Nat) | all (c : Nat) | maj (r c : Nat) | modQ (r c : Nat)
  deriving DecidableEq, Repr
/-- Shifts child node indices inside a `GenNodeOp` by `off`. -/
def GenNodeOp.shift {m : Nat} (off : Nat) : GenNodeOp m → GenNodeOp m
  | .input x => .input x | .eq x y => .eq x y | .lt x y => .lt x y | .bit x y => .bit x y
  | .const b => .const b | .not c => .not (off + c)
  | .and c₁ c₂ => .and (off + c₁) (off + c₂) | .or c₁ c₂ => .or (off + c₁) (off + c₂)
  | .ex c => .ex (off + c) | .all c => .all (off + c)
  | .maj r c => .maj r (off + c) | .modQ r c => .modQ r (off + c)
/-- Flattened AST node recording free-variable arity, circuit layer, and node operation. -/
structure GenNode (m : Nat) where
  -- Number of active bound variables at this subformula node.
  arity : Nat
  -- Circuit layer (`≤ φ.depth`) of this subformula node.
  layer : Nat
  -- Gate/quantifier operation at this subformula node.
  op : GenNodeOp m
  deriving DecidableEq, Repr
/-- Shifts child node indices inside a `GenNode` by `off`. -/
def GenNode.shift {m : Nat} (off : Nat) (nd : GenNode m) : GenNode m :=
  { nd with op := nd.op.shift off }
/-- Flattens a `GenForm m k` AST into indexed `GenNode m` entries (`0 .. φ.formSize - 1`)
without intermediate list allocations (`idx = 0` is the root node). -/
def genNodeAt {m : Nat} : ∀ {k : Nat} (φ : GenForm m k) (idx : Nat), idx < φ.formSize → GenNode m
  | k, .input x, _, _ => ⟨k, 0, .input x.val⟩
  | k, .eq x y, _, _ => ⟨k, 0, .eq x.val y.val⟩
  | k, .lt x y, _, _ => ⟨k, 0, .lt x.val y.val⟩
  | k, .bit x y, _, _ => ⟨k, 0, .bit x.val y.val⟩
  | k, .const b, _, _ => ⟨k, 0, .const b⟩
  | k, .not φ, 0, _ => ⟨k, 1 + φ.depth, .not 1⟩
  | _, .not φ, idx + 1, h => (genNodeAt φ idx (by unfold GenForm.formSize at h; omega)).shift 1
  | k, .and φ ψ, 0, _ => ⟨k, 1 + max φ.depth ψ.depth, .and 1 (1 + φ.formSize)⟩
  | _, .and φ ψ, idx + 1, h =>
      if h1 : idx < φ.formSize then (genNodeAt φ idx h1).shift 1
      else (genNodeAt ψ (idx - φ.formSize) (by unfold GenForm.formSize at h; omega)).shift (1 + φ.formSize)
  | k, .or φ ψ, 0, _ => ⟨k, 1 + max φ.depth ψ.depth, .or 1 (1 + φ.formSize)⟩
  | _, .or φ ψ, idx + 1, h =>
      if h1 : idx < φ.formSize then (genNodeAt φ idx h1).shift 1
      else (genNodeAt ψ (idx - φ.formSize) (by unfold GenForm.formSize at h; omega)).shift (1 + φ.formSize)
  | k, .ex φ, 0, _ => ⟨k, 1 + φ.depth, .ex 1⟩
  | _, .ex φ, idx + 1, h => (genNodeAt φ idx (by unfold GenForm.formSize at h; omega)).shift 1
  | k, .all φ, 0, _ => ⟨k, 1 + φ.depth, .all 1⟩
  | _, .all φ, idx + 1, h => (genNodeAt φ idx (by unfold GenForm.formSize at h; omega)).shift 1
  | k, .maj r φ, 0, _ => ⟨k, 1 + φ.depth, .maj r 1⟩
  | _, .maj _ φ, idx + 1, h => (genNodeAt φ idx (by unfold GenForm.formSize at h; omega)).shift 1
  | k, .modQ r φ, 0, _ => ⟨k, 1 + φ.depth, .modQ r 1⟩
  | _, .modQ _ φ, idx + 1, h => (genNodeAt φ idx (by unfold GenForm.formSize at h; omega)).shift 1
/-- Child-pointer layer-descent and arity invariant predicate for a flattened AST table `f`. -/
def GenNodeOpInv {m sz : Nat} (f : (i : Nat) → i < sz → GenNode m) (nd : GenNode m) : Prop :=
  match nd.op with
  | .input x => x < nd.arity
  | .eq x y | .lt x y | .bit x y => x < nd.arity ∧ y < nd.arity
  | .const _ => True
  | .not c => ∃ hc : c < sz, (f c hc).layer < nd.layer ∧ (f c hc).arity = nd.arity
  | .and c₁ c₂ | .or c₁ c₂ =>
      ∃ (h1 : c₁ < sz) (h2 : c₂ < sz), c₁ ≠ c₂ ∧
        (f c₁ h1).layer < nd.layer ∧ (f c₂ h2).layer < nd.layer ∧
        (f c₁ h1).arity = nd.arity ∧ (f c₂ h2).arity = nd.arity
  | .ex c | .all c => ∃ hc : c < sz, (f c hc).layer < nd.layer ∧ (f c hc).arity = nd.arity + 1
  | .maj r c | .modQ r c => ∃ hc : c < sz, (f c hc).layer < nd.layer ∧ (f c hc).arity = nd.arity + r
private theorem genNodeOpInv_shift {m sz1 sz2 : Nat} (off : Nat) (hoff : off + sz1 ≤ sz2)
    (f : (i : Nat) → i < sz1 → GenNode m) (g : (i : Nat) → i < sz2 → GenNode m)
    (hmatch : ∀ c (hc : c < sz1), (g (off + c) (by omega)).layer = (f c hc).layer ∧
      (g (off + c) (by omega)).arity = (f c hc).arity)
    (nd : GenNode m) (h : GenNodeOpInv f nd) :
    GenNodeOpInv g (nd.shift off) := by
  unfold GenNodeOpInv at h ⊢; unfold GenNode.shift
  cases hop : nd.op with
  | input x => rw [hop] at h; simpa [GenNodeOp.shift] using h
  | eq x y | lt x y | bit x y => rw [hop] at h; simpa [GenNodeOp.shift] using h
  | const b => trivial
  | not c | ex c | all c | maj r c | modQ r c =>
      rw [hop] at h; rcases h with ⟨hc, hl, ha⟩; have hm := hmatch c hc
      exact ⟨by omega, by rw [hm.1]; exact hl, by rw [hm.2]; exact ha⟩
  | and c₁ c₂ | or c₁ c₂ =>
      rw [hop] at h; rcases h with ⟨h1, h2, hne, hl1, hl2, ha1, ha2⟩; have hm1 := hmatch c₁ h1; have hm2 := hmatch c₂ h2
      exact ⟨by omega, by omega, by omega, by rw [hm1.1]; exact hl1, by rw [hm2.1]; exact hl2,
        by rw [hm1.2]; exact ha1, by rw [hm2.2]; exact ha2⟩
/-- Structural invariants of `genNodeAt`: arity bound, layer bound, root values, and `GenNodeOpInv`. -/
theorem genNodeAt_inv {m : Nat} : ∀ {k : Nat} (φ : GenForm m k) (idx : Nat) (h : idx < φ.formSize),
    let nd := genNodeAt φ idx h
    nd.arity ≤ k + φ.qrank ∧ nd.layer ≤ φ.depth ∧
    (idx = 0 → nd.arity = k ∧ nd.layer = φ.depth) ∧ GenNodeOpInv (genNodeAt φ) nd := by
  intro k φ; induction φ with
  | input x => intro idx h; exact ⟨by simp [genNodeAt, GenForm.qrank], by simp [genNodeAt, GenForm.depth],
      fun _ => ⟨rfl, rfl⟩, x.isLt⟩
  | eq x y | lt x y | bit x y => intro idx h; exact ⟨by simp [genNodeAt, GenForm.qrank],
      by simp [genNodeAt, GenForm.depth], fun _ => ⟨rfl, rfl⟩, ⟨x.isLt, y.isLt⟩⟩
  | const b => intro idx h; exact ⟨by simp [genNodeAt, GenForm.qrank], by simp [genNodeAt, GenForm.depth],
      fun _ => ⟨rfl, rfl⟩, trivial⟩
  | not φ ih =>
      intro idx h; cases idx with
      | zero =>
          have h0 := ih 0 φ.formSize_pos
          refine ⟨by simp [genNodeAt, GenForm.qrank], by simp [genNodeAt, GenForm.depth], fun _ => ⟨rfl, rfl⟩,
            by unfold GenNodeOpInv; refine ⟨by unfold GenForm.formSize; have := φ.formSize_pos; omega, ?_, ?_⟩
               · simp [genNodeAt, GenNode.shift, (h0.2.2.1 rfl).2]
               · simp [genNodeAt, GenNode.shift, (h0.2.2.1 rfl).1]⟩
      | succ idx =>
          have hlt : idx < φ.formSize := by unfold GenForm.formSize at h; omega
          have hi := ih idx hlt
          refine ⟨by simpa [genNodeAt, GenNode.shift, GenForm.qrank] using hi.1,
            by simp only [genNodeAt, GenNode.shift, GenForm.depth]; have := hi.2.1; omega,
            fun h0 => by omega,
            genNodeOpInv_shift 1 (by simp [GenForm.formSize]) (genNodeAt φ) (genNodeAt φ.not)
              (fun c hc => by simp [Nat.add_comm 1 c, genNodeAt, GenNode.shift]) _ hi.2.2.2⟩
  | ex φ ih | all φ ih =>
      intro idx h; cases idx with
      | zero =>
          have h0 := ih 0 φ.formSize_pos
          refine ⟨by simp [genNodeAt, GenForm.qrank], by simp [genNodeAt, GenForm.depth], fun _ => ⟨rfl, rfl⟩,
            by unfold GenNodeOpInv; refine ⟨by unfold GenForm.formSize; have := φ.formSize_pos; omega, ?_, ?_⟩
               · simp [genNodeAt, GenNode.shift, (h0.2.2.1 rfl).2]
               · simp [genNodeAt, GenNode.shift, (h0.2.2.1 rfl).1]⟩
      | succ idx =>
          have hlt : idx < φ.formSize := by unfold GenForm.formSize at h; omega
          have hi := ih idx hlt
          refine ⟨by simp only [genNodeAt, GenNode.shift, GenForm.qrank]; have := hi.1; omega,
            by simp only [genNodeAt, GenNode.shift, GenForm.depth]; have := hi.2.1; omega,
            fun h0 => by omega,
            genNodeOpInv_shift 1 (by simp [GenForm.formSize]) (genNodeAt φ) (genNodeAt _)
              (fun c hc => by simp [Nat.add_comm 1 c, genNodeAt, GenNode.shift]) _ hi.2.2.2⟩
  | maj r φ ih | modQ r φ ih =>
      intro idx h; cases idx with
      | zero =>
          have h0 := ih 0 φ.formSize_pos
          refine ⟨by simp [genNodeAt, GenForm.qrank], by simp [genNodeAt, GenForm.depth], fun _ => ⟨rfl, rfl⟩,
            by unfold GenNodeOpInv; refine ⟨by unfold GenForm.formSize; have := φ.formSize_pos; omega, ?_, ?_⟩
               · simp [genNodeAt, GenNode.shift, (h0.2.2.1 rfl).2]
               · simp [genNodeAt, GenNode.shift, (h0.2.2.1 rfl).1]⟩
      | succ idx =>
          have hlt : idx < φ.formSize := by unfold GenForm.formSize at h; omega
          have hi := ih idx hlt
          refine ⟨by simp only [genNodeAt, GenNode.shift, GenForm.qrank]; have := hi.1; omega,
            by simp only [genNodeAt, GenNode.shift, GenForm.depth]; have := hi.2.1; omega,
            fun h0 => by omega,
            genNodeOpInv_shift 1 (by simp [GenForm.formSize]) (genNodeAt φ) (genNodeAt _)
              (fun c hc => by simp [Nat.add_comm 1 c, genNodeAt, GenNode.shift]) _ hi.2.2.2⟩
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
      intro idx h; cases idx with
      | zero =>
          have h0φ := ihφ 0 φ.formSize_pos; have h0ψ := ihψ 0 ψ.formSize_pos
          refine ⟨by simp [genNodeAt, GenForm.qrank], by simp [genNodeAt, GenForm.depth], fun _ => ⟨rfl, rfl⟩, ?_⟩
          unfold GenNodeOpInv; have hs1 : 1 < 1 + φ.formSize + ψ.formSize := by have := φ.formSize_pos; omega
          have hs2 : 1 + φ.formSize < 1 + φ.formSize + ψ.formSize := by have := ψ.formSize_pos; omega
          refine ⟨hs1, hs2, by have := φ.formSize_pos; omega, ?_, ?_, ?_, ?_⟩
          · simp [genNodeAt, GenNode.shift, φ.formSize_pos, (h0φ.2.2.1 rfl).2]; omega
          · have hnot : ¬ φ.formSize < φ.formSize := Nat.lt_irrefl _
            simp only [show 1 + φ.formSize = φ.formSize + 1 by omega, genNodeAt, hnot, ↓reduceDIte,
              Nat.sub_self, GenNode.shift, (h0ψ.2.2.1 rfl).2]; omega
          · simp [genNodeAt, GenNode.shift, φ.formSize_pos, (h0φ.2.2.1 rfl).1]
          · have hnot : ¬ φ.formSize < φ.formSize := Nat.lt_irrefl _
            simp only [show 1 + φ.formSize = φ.formSize + 1 by omega, genNodeAt, hnot, ↓reduceDIte,
              Nat.sub_self, GenNode.shift, (h0ψ.2.2.1 rfl).1]
      | succ idx =>
          by_cases h1 : idx < φ.formSize
          · have hi := ihφ idx h1
            refine ⟨by simp only [genNodeAt, h1, ↓reduceDIte, GenNode.shift, GenForm.qrank]; have := hi.1; omega,
              by simp only [genNodeAt, h1, ↓reduceDIte, GenNode.shift, GenForm.depth]; have := hi.2.1; omega,
              fun h0 => by omega, ?_⟩
            simp only [genNodeAt, h1, ↓reduceDIte]
            exact genNodeOpInv_shift 1 (by simp [GenForm.formSize]) (genNodeAt φ) (genNodeAt _)
              (fun c hc => by simp [Nat.add_comm 1 c, genNodeAt, hc, GenNode.shift]) _ hi.2.2.2
          · have h2 : idx - φ.formSize < ψ.formSize := by unfold GenForm.formSize at h; omega
            have hi := ihψ (idx - φ.formSize) h2
            refine ⟨by simp only [genNodeAt, h1, ↓reduceDIte, GenNode.shift, GenForm.qrank]; have := hi.1; omega,
              by simp only [genNodeAt, h1, ↓reduceDIte, GenNode.shift, GenForm.depth]; have := hi.2.1; omega,
              fun h0 => by omega, ?_⟩
            simp only [genNodeAt, h1, ↓reduceDIte]
            exact genNodeOpInv_shift (1 + φ.formSize) (by simp [GenForm.formSize])
              (genNodeAt ψ) (genNodeAt _)
              (fun c hc => by
                have hnot : ¬ (φ.formSize + c < φ.formSize) := by omega
                simp [show 1 + φ.formSize + c = (φ.formSize + c) + 1 by omega, genNodeAt, hnot, GenNode.shift])
              _ hi.2.2.2
/-- Encodes a node index `s < M` as a binary `0`/`1`-valued `Fin (bitLen M) → Fin n` tag (`n ≥ 2`). -/
def encodeNodeTag (M n : Nat) (hn : 2 ≤ n) (s : Nat) : Fin (bitLen M) → Fin n :=
  fun t => ⟨if bitPred s t.val then 1 else 0, by split <;> omega⟩
/-- Decodes a `Fin (bitLen M) → Fin n` tag back to `Option (Fin M)`. -/
def decodeNodeTag (M n : Nat) (tag : Fin (bitLen M) → Fin n) : Option (Fin M) :=
  if finAllBool (fun t => decide ((tag t).val < 2)) then
    let v := bitsVal (fun t => if ht : t < bitLen M then decide ((tag ⟨t, ht⟩).val = 1) else false) (bitLen M)
    if hv : v < M then some ⟨v, hv⟩ else none
  else none
/-- Exact round-trip `decodeNodeTag M n (encodeNodeTag M n hn s) = some ⟨s, hs⟩` for `s < M`. -/
theorem decodeNodeTag_encodeNodeTag {M n : Nat} (hn : 2 ≤ n) {s : Nat} (hs : s < M) :
    decodeNodeTag M n (encodeNodeTag M n hn s) = some ⟨s, hs⟩ := by
  unfold decodeNodeTag; have hall : finAllBool (fun t => decide ((encodeNodeTag M n hn s t).val < 2)) = true :=
    (finAllBool_iff _).mpr fun t => decide_eq_true (by
      unfold encodeNodeTag; by_cases hb : bitPred s t.val = true <;> simp [hb])
  simp only [hall, ↓reduceIte]; have hc : ∀ r ≤ bitLen M, bitsVal (fun t => if ht : t < bitLen M then
      decide ((encodeNodeTag M n hn s ⟨t, ht⟩).val = 1) else false) r = bitsVal (bitPred s) r := by
    intro r hr; induction r with
    | zero => rfl
    | succ r ih =>
        unfold bitsVal; have hrt : r < bitLen M := by omega
        rw [ih (by omega)]; simp only [hrt, ↓reduceDIte, encodeNodeTag]
        by_cases hb : bitPred s r = true <;> simp [hb]
  have hbits : bitsVal (fun t => if ht : t < bitLen M then
      decide ((encodeNodeTag M n hn s ⟨t, ht⟩).val = 1) else false) (bitLen M) = s := by
    rw [hc (bitLen M) (Nat.le_refl _), bitsVal_bitPred_eq (Nat.lt_trans hs (lt_two_pow_bitLen M))]
  simp only [hbits, hs, ↓reduceDIte]
/-- Exact characterization: `decodeNodeTag M n tag = some s` iff `tag = encodeNodeTag M n hn s.val`. -/
theorem decodeNodeTag_eq_some_iff {M n : Nat} (hn : 2 ≤ n) (tag : Fin (bitLen M) → Fin n) (s : Fin M) :
    decodeNodeTag M n tag = some s ↔ tag = encodeNodeTag M n hn s.val := by
  constructor
  · intro h; unfold decodeNodeTag at h
    cases hall : finAllBool (fun t => decide ((tag t).val < 2))
    · rw [hall] at h; simp at h
    · simp only [hall, ↓reduceIte] at h
      split at h
      · injection h with hs; subst hs
        funext t
        have hlt2 : (tag t).val < 2 := of_decide_eq_true ((finAllBool_iff _).mp hall t)
        have hbt := bitPred_bitsVal (f := fun j => if hj : j < bitLen M then
          decide ((tag ⟨j, hj⟩).val = 1) else false) t.isLt
        simp only [t.isLt, ↓reduceDIte] at hbt; apply Fin.ext; let v := bitsVal (fun j => if hj : j < bitLen M then
          decide ((tag ⟨j, hj⟩).val = 1) else false) (bitLen M)
        have hval : (encodeNodeTag M n hn v t).val = if bitPred v t.val then 1 else 0 := by
          unfold encodeNodeTag; by_cases hb : bitPred v t.val = true <;> simp [hb]
        rw [hval, hbt]
        cases h1 : decide ((tag t).val = 1)
        · have hne : (tag t).val ≠ 1 := of_decide_eq_false h1; simp; omega
        · have heq : (tag t).val = 1 := of_decide_eq_true h1; simp [heq]
      · simp at h
  · intro heq; rw [heq]; exact decodeNodeTag_encodeNodeTag hn s.isLt
/-- Combines a node index `s < φ.formSize` and a padded variable vector `vars : Fin φ.qrank → Fin n`
into a gate index in `Fin (n ^ (bitLen φ.formSize + φ.qrank))`. -/
def compileGateIdx {m : Nat} (φ : GenForm m 0) (n : Nat) (hn : 2 ≤ n)
    (s : Nat) (vars : Fin φ.qrank → Fin n) : Fin (n ^ (bitLen φ.formSize + φ.qrank)) :=
  encodeTuple (fun i : Fin (bitLen φ.formSize + φ.qrank) =>
    if h : i.val < bitLen φ.formSize then encodeNodeTag φ.formSize n hn s ⟨i.val, h⟩
    else vars ⟨i.val - bitLen φ.formSize, by omega⟩)
/-- Pads an assignment `env : Fin k → Fin n` (`k ≤ R`) with trailing zeros to `Fin R → Fin n`. -/
def padVars {n k R : Nat} (hn : 0 < n) (env : Fin k → Fin n) : Fin R → Fin n :=
  fun j => if h : j.val < k then env ⟨j.val, h⟩ else ⟨0, hn⟩
/-- Evaluates the compiled gate operation at node `nd` given active variable vector `vars`. -/
def compiledGateKind {m R n : Nat} (nd : GenNode m) (vars : Fin R → Fin n) : BISGateKind :=
  match nd.op with
  | .input _ => .input
  | .eq x y =>
      if h : x < R ∧ y < R then (if vars ⟨x, h.1⟩ = vars ⟨y, h.2⟩ then .constT else .constF)
      else .constF
  | .lt x y =>
      if h : x < R ∧ y < R then (if (vars ⟨x, h.1⟩).val < (vars ⟨y, h.2⟩).val then .constT else .constF)
      else .constF
  | .bit x y =>
      if h : x < R ∧ y < R then (if bitPred (vars ⟨x, h.1⟩).val (vars ⟨y, h.2⟩).val then .constT else .constF)
      else .constF
  | .const b => if b then .constT else .constF
  | .not _ => .neg
  | .and _ _ | .all _ => .andG
  | .or _ _ | .ex _ => .orG
  | .maj _ _ => .majG
  | .modQ _ _ => .modG m
/-- Evaluates the compiled wire predicate between active node `(nd, varsG)` and child `(sh, varsH)`. -/
def compiledWireRel {m R n : Nat} (nd : GenNode m) (varsG : Fin R → Fin n)
    (sh : Nat) (varsH : Fin R → Fin n) : Bool :=
  let eqBelow := fun a => finAllBool (fun j : Fin R => if j.val < a then decide (varsG j = varsH j) else true)
  match nd.op with
  | .not c => decide (sh = c) && eqBelow nd.arity
  | .and c₁ c₂ | .or c₁ c₂ => (decide (sh = c₁) || decide (sh = c₂)) && eqBelow nd.arity
  | .ex c | .all c | .maj _ c | .modQ _ c => decide (sh = c) && eqBelow nd.arity
  | .input _ | .eq _ _ | .lt _ _ | .bit _ _ | .const _ => false
/-- Decodes a compiled gate index `g` into an active node `(s, vars)` if its tag decodes to a valid
subformula index `s < φ.formSize` and all trailing variable slots `j ≥ (genNodeAt φ s).arity` are `0`. -/
def compileGenActive {m : Nat} (φ : GenForm m 0) (n : Nat)
    (g : Fin (n ^ (bitLen φ.formSize + φ.qrank))) :
    Option (Fin φ.formSize × (Fin φ.qrank → Fin n)) :=
  let tup := decodeTuple g
  let tag : Fin (bitLen φ.formSize) → Fin n :=
    fun t => tup ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩
  let vars : Fin φ.qrank → Fin n :=
    fun j => tup ⟨bitLen φ.formSize + j.val, Nat.add_lt_add_left j.isLt _⟩
  match decodeNodeTag φ.formSize n tag with
  | none => none
  | some s =>
      if finAllBool (fun j : Fin φ.qrank =>
          if (genNodeAt φ s.val s.isLt).arity ≤ j.val then decide ((vars j).val = 0) else true) then
        some (s, vars)
      else none
/-- Decoding a compiled gate index `compileGateIdx φ n hn s vars` recovers the exact tag and vars. -/
private theorem decodeTuple_compileGateIdx {m : Nat} (φ : GenForm m 0) {n : Nat} (hn : 2 ≤ n)
    (s : Nat) (vars : Fin φ.qrank → Fin n) :
    (fun t : Fin (bitLen φ.formSize) =>
      decodeTuple (compileGateIdx φ n hn s vars) ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩) =
        encodeNodeTag φ.formSize n hn s ∧
    (fun j : Fin φ.qrank =>
      decodeTuple (compileGateIdx φ n hn s vars) ⟨bitLen φ.formSize + j.val, Nat.add_lt_add_left j.isLt _⟩) =
        vars := by
  dsimp only [compileGateIdx]; rw [decodeTuple_encodeTuple]
  refine ⟨funext fun t => by simp [t.isLt], funext fun j => ?_⟩
  have hnot : ¬ bitLen φ.formSize + j.val < bitLen φ.formSize := by omega
  simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)
private theorem compileGateIdx_inj_vars {m : Nat} (φ : GenForm m 0) {n : Nat} (hn : 2 ≤ n)
    (s : Nat) (v₁ v₂ : Fin φ.qrank → Fin n)
    (heq : compileGateIdx φ n hn s v₁ = compileGateIdx φ n hn s v₂) : v₁ = v₂ := by
  have h1 := (decodeTuple_compileGateIdx φ hn s v₁).2; have h2 := (decodeTuple_compileGateIdx φ hn s v₂).2
  rw [heq] at h1; exact h1.symm.trans h2
private theorem compileGenActive_compileGateIdx {m : Nat} (φ : GenForm m 0) {n : Nat} (hn : 2 ≤ n)
    (s : Fin φ.formSize) (vars : Fin φ.qrank → Fin n)
    (hzero : ∀ j : Fin φ.qrank, (genNodeAt φ s.val s.isLt).arity ≤ j.val → (vars j).val = 0) :
    compileGenActive φ n (compileGateIdx φ n hn s.val vars) = some (s, vars) := by
  have hdec := decodeTuple_compileGateIdx φ hn s.val vars; unfold compileGenActive; dsimp only
  simp only [hdec.1, hdec.2, decodeNodeTag_encodeNodeTag hn s.isLt]; have hall : finAllBool (fun j : Fin φ.qrank =>
      if (genNodeAt φ s.val s.isLt).arity ≤ j.val then
        decide ((decodeTuple (compileGateIdx φ n hn s.val vars)
          ⟨bitLen φ.formSize + j.val, Nat.add_lt_add_left j.isLt _⟩).val = 0)
      else true) = true :=
    (finAllBool_iff _).mpr fun j => by
      have hjv := congrFun hdec.2 j
      by_cases hj : (genNodeAt φ s.val s.isLt).arity ≤ j.val
      · simp [hj, hjv, hzero j hj]
      · simp [hj]
  rw [hall]; rfl
private theorem compileGenActive_eq_some_iff {m : Nat} (φ : GenForm m 0) {n : Nat} (hn : 2 ≤ n)
    (g : Fin (n ^ (bitLen φ.formSize + φ.qrank))) (s : Fin φ.formSize) (vars : Fin φ.qrank → Fin n) :
    compileGenActive φ n g = some (s, vars) ↔
      g = compileGateIdx φ n hn s.val vars ∧
      (∀ j : Fin φ.qrank, (genNodeAt φ s.val s.isLt).arity ≤ j.val → (vars j).val = 0) := by
  constructor
  · intro h; unfold compileGenActive at h; dsimp only at h
    cases hd : decodeNodeTag φ.formSize n (fun t =>
        decodeTuple g ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩) with
    | none => rw [hd] at h; cases h
    | some s' =>
        rw [hd] at h; dsimp only at h
        cases hz : finAllBool (fun j : Fin φ.qrank => if (genNodeAt φ s'.val s'.isLt).arity ≤ j.val then
            decide ((decodeTuple g ⟨bitLen φ.formSize + j.val, Nat.add_lt_add_left j.isLt _⟩).val = 0) else true)
        · rw [hz] at h; simp at h
        · rw [hz] at h; simp only [↓reduceIte] at h; injection h with hp; have hs : s' = s := congrArg Prod.fst hp
          have hv : (fun j : Fin φ.qrank =>
              decodeTuple g ⟨bitLen φ.formSize + j.val, Nat.add_lt_add_left j.isLt _⟩) = vars :=
            congrArg Prod.snd hp
          subst hs; have htag := (decodeNodeTag_eq_some_iff hn _ s').mp hd; refine ⟨?_, fun j hj => ?_⟩
          · rw [← encodeTuple_decodeTuple g]; unfold compileGateIdx; congr 1; funext i
            by_cases hi : i.val < bitLen φ.formSize
            · simp only [hi, ↓reduceDIte]; exact congrFun htag ⟨i.val, hi⟩
            · simp only [hi, ↓reduceDIte]; have h1 := congrFun hv ⟨i.val - bitLen φ.formSize, by have := i.isLt; omega⟩
              rw [← h1]; congr 1; exact Fin.ext (by dsimp only; omega)
          · have h1 := (finAllBool_iff _).mp hz j; simp only [hj, ↓reduceIte, decide_eq_true_iff] at h1
            rw [← congrFun hv j]; exact h1
  · rintro ⟨rfl, hz⟩; exact compileGenActive_compileGateIdx φ hn s vars hz
/-- Unified Logic-to-Circuit Compiler: compiles any closed `GenForm m 0` sentence `φ` into a
layered `BISCircuit` of depth `φ.depth` and gate arity `bitLen φ.formSize + φ.qrank`. -/
def compileGenCircuit {m : Nat} (φ : GenForm m 0) (n : Nat) (hn : 2 ≤ n) :
    BISCircuit n φ.depth (bitLen φ.formSize + φ.qrank) :=
  { kind := fun g => match compileGenActive φ n g with
      | none => .constF
      | some (s, vars) => compiledGateKind (genNodeAt φ s.val s.isLt) vars
    wire := fun g h => match compileGenActive φ n g, compileGenActive φ n h with
      | some (sg, vg), some (sh, vh) => compiledWireRel (genNodeAt φ sg.val sg.isLt) vg sh.val vh
      | _, _ => false
    inputIdx := fun g => match compileGenActive φ n g with
      | some (s, vars) =>
          match (genNodeAt φ s.val s.isLt).op with
          | .input x => if hx : x < φ.qrank then vars ⟨x, hx⟩ else ⟨0, by omega⟩
          | _ => ⟨0, by omega⟩
      | none => ⟨0, by omega⟩
    output := ⟨0, Nat.pow_pos (by omega)⟩
    layer := fun g => match compileGenActive φ n g with
      | none => ⟨0, Nat.zero_lt_succ _⟩
      | some (s, _) => ⟨(genNodeAt φ s.val s.isLt).layer,
          Nat.lt_succ_of_le (genNodeAt_inv φ s.val s.isLt).2.1⟩
    hLayer := fun g h hw => by
      cases hg : compileGenActive φ n g with
      | none => rw [hg] at hw; cases hh : compileGenActive φ n h <;> rw [hh] at hw <;> simp at hw
      | some pg =>
          cases hh : compileGenActive φ n h with
          | none => rw [hg, hh] at hw; simp at hw
          | some ph =>
              rcases pg with ⟨sg, vg⟩; rcases ph with ⟨sh, vh⟩
              rw [hg, hh] at hw; dsimp only at hw ⊢
              have hinv := (genNodeAt_inv φ sg.val sg.isLt).2.2.2
              unfold GenNodeOpInv at hinv; unfold compiledWireRel at hw
              cases hop : (genNodeAt φ sg.val sg.isLt).op <;> rw [hop] at hw hinv
              · simp at hw
              · simp at hw
              · simp at hw
              · simp at hw
              · simp at hw
              · rcases hinv with ⟨_, hl, _⟩
                simpa [of_decide_eq_true ((Bool.and_eq_true _ _).mp hw).1] using hl
              · rcases hinv with ⟨_, _, _, hl1, hl2, _, _⟩
                rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hw).1 with he | he
                · simpa [of_decide_eq_true he] using hl1
                · simpa [of_decide_eq_true he] using hl2
              · rcases hinv with ⟨_, _, _, hl1, hl2, _, _⟩
                rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hw).1 with he | he
                · simpa [of_decide_eq_true he] using hl1
                · simpa [of_decide_eq_true he] using hl2
              · rcases hinv with ⟨_, hl, _⟩
                simpa [of_decide_eq_true ((Bool.and_eq_true _ _).mp hw).1] using hl
              · rcases hinv with ⟨_, hl, _⟩
                simpa [of_decide_eq_true ((Bool.and_eq_true _ _).mp hw).1] using hl
              · rcases hinv with ⟨_, hl, _⟩
                simpa [of_decide_eq_true ((Bool.and_eq_true _ _).mp hw).1] using hl
              · rcases hinv with ⟨_, hl, _⟩
                simpa [of_decide_eq_true ((Bool.and_eq_true _ _).mp hw).1] using hl }
/-- Subformula embedding predicate: `ψ` sits at node offset `off` inside closed sentence `φ`. -/
def SubformAt {m : Nat} (φ : GenForm m 0) : {k : Nat} → Nat → GenForm m k → Prop
  | _, off, ψ =>
      ∃ hle : off + ψ.formSize ≤ φ.formSize,
      ∀ (i : Nat) (hi : i < ψ.formSize),
        genNodeAt φ (off + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hle) =
          (genNodeAt ψ i hi).shift off
/-- Exact evaluation theorem for `compileGenCircuit`: for any subformula `ψ` embedded at `off` in
`φ` and any assignment `env : Fin k → Fin n`, the gate `compileGateIdx φ n hn off (padVars _ env)`
evaluates to `evalGen w env ψ`. -/
theorem compileGenCircuit_eval_sub {m : Nat} (φ : GenForm m 0) (n : Nat) (hn : 2 ≤ n)
    (w : BitWord n) :
    ∀ {k : Nat} (off : Nat) (ψ : GenForm m k), SubformAt φ off ψ →
      ∀ (env : Fin k → Fin n) (fuel : Nat),
      ψ.depth ≤ fuel →
      (compileGenCircuit φ n hn).evalFuel w fuel
        (compileGateIdx φ n hn off (padVars (by omega) env)) = evalGen w env ψ := by
  let C := compileGenCircuit φ n hn
  have hActive : ∀ {k off} {ψ : GenForm m k} (hsub : SubformAt φ off ψ) (env : Fin k → Fin n),
      let s : Fin φ.formSize := ⟨off, by have := ψ.formSize_pos; have := hsub.1; omega⟩
      let v : Fin φ.qrank → Fin n := padVars (by omega) env
      genNodeAt φ off s.isLt = (genNodeAt ψ 0 ψ.formSize_pos).shift off ∧
      (genNodeAt φ off s.isLt).arity = k ∧
      compileGenActive φ n (compileGateIdx φ n hn off v) = some (s, v) ∧
      C.kind (compileGateIdx φ n hn off v) = compiledGateKind (genNodeAt φ off s.isLt) v ∧
      (∀ h, C.wire (compileGateIdx φ n hn off v) h = true ↔
        ∃ (sh : Fin φ.formSize) (vh : Fin φ.qrank → Fin n),
          h = compileGateIdx φ n hn sh.val vh ∧
          (∀ j : Fin φ.qrank, (genNodeAt φ sh.val sh.isLt).arity ≤ j.val → (vh j).val = 0) ∧
          compiledWireRel (genNodeAt φ off s.isLt) v sh.val vh = true) := by
    intro k off ψ hsub env s v
    have hnd : genNodeAt φ off s.isLt = (genNodeAt ψ 0 ψ.formSize_pos).shift off := hsub.2 0 ψ.formSize_pos
    have har : (genNodeAt φ off s.isLt).arity = k := by
      rw [hnd, GenNode.shift]; exact ((genNodeAt_inv ψ 0 ψ.formSize_pos).2.2.1 rfl).1
    have hact : compileGenActive φ n (compileGateIdx φ n hn off v) = some (s, v) :=
      compileGenActive_compileGateIdx φ hn s v (fun j hj => by
        rw [har] at hj; simp [v, padVars, show ¬ j.val < k by omega])
    have hkd : C.kind (compileGateIdx φ n hn off v) = compiledGateKind (genNodeAt φ off s.isLt) v := by
      show (match compileGenActive φ n (compileGateIdx φ n hn off v) with
        | none => BISGateKind.constF | some (s', vars) => compiledGateKind (genNodeAt φ s'.val s'.isLt) vars) = _
      rw [hact]
    refine ⟨hnd, har, hact, hkd, fun h => ?_⟩
    show (match compileGenActive φ n (compileGateIdx φ n hn off v), compileGenActive φ n h with
      | some (sg, vg), some (sh, vh) => compiledWireRel (genNodeAt φ sg.val sg.isLt) vg sh.val vh
      | _, _ => false) = true ↔ _
    rw [hact]; constructor
    · intro hw; cases hh : compileGenActive φ n h with
      | none => rw [hh] at hw; simp at hw
      | some ph =>
          rcases ph with ⟨sh, vh⟩; rw [hh] at hw; dsimp only at hw
          rcases (compileGenActive_eq_some_iff φ hn h sh vh).mp hh with ⟨rfl, hz⟩; exact ⟨sh, vh, rfl, hz, hw⟩
    · rintro ⟨sh, vh, rfl, hz, hwr⟩
      rw [compileGenActive_compileGateIdx φ hn sh vh hz]; exact hwr
  have hShiftSub : ∀ {k₁ k₂ off off'} {ψ₁ : GenForm m k₁} {ψ₂ : GenForm m k₂},
      SubformAt φ off ψ₁ → (hsz : off' + ψ₂.formSize ≤ ψ₁.formSize) →
      (∀ i (hi : i < ψ₂.formSize),
        genNodeAt ψ₁ (off' + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off') hsz) =
          (genNodeAt ψ₂ i hi).shift off') →
      SubformAt φ (off + off') ψ₂ := by
    intro k₁ k₂ off off' ψ₁ ψ₂ ⟨hb, hn'⟩ hb' hm; refine ⟨by omega, fun i hi => ?_⟩
    have h1 := hn' (off' + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off') hb')
    have heq : off + off' + i = off + (off' + i) := Nat.add_assoc off off' i; simp only [heq, h1, hm i hi]
    rcases genNodeAt ψ₂ i hi with ⟨ar, ly, op⟩
    cases op <;> simp [GenNode.shift, GenNodeOp.shift, Nat.add_assoc]
  have hBinPair : ∀ {k off} {ψ₁ ψ₂ : GenForm m k} (isAnd : Bool)
      (hsub : SubformAt φ off (if isAnd then .and ψ₁ ψ₂ else .or ψ₁ ψ₂)) (env : Fin k → Fin n),
      let g1 := compileGateIdx φ n hn (off + 1) (padVars (by omega) env)
      let g2 := compileGateIdx φ n hn (off + 1 + ψ₁.formSize) (padVars (by omega) env)
      ∀ h, C.wire (compileGateIdx φ n hn off (padVars (by omega) env)) h = true ↔ h = g1 ∨ h = g2 := by
    intro k off ψ₁ ψ₂ isAnd hsub env g1 g2 h; have ⟨hnd, _, _, _, hwire⟩ := hActive hsub env
    have hs1 : SubformAt φ (off + 1) ψ₁ := hShiftSub hsub
      (by cases isAnd <;> simp [GenForm.formSize])
      (fun i hi => by cases isAnd <;> simp [Nat.add_comm 1 i, genNodeAt, hi])
    have hs2 : SubformAt φ (off + (1 + ψ₁.formSize)) ψ₂ := hShiftSub hsub
      (by cases isAnd <;> simp [GenForm.formSize])
      (fun i hi => by
        have hnot : ¬ (ψ₁.formSize + i < ψ₁.formSize) := by omega
        cases isAnd <;> simp [show 1 + ψ₁.formSize + i = (ψ₁.formSize + i) + 1 by omega, genNodeAt, hnot])
    have har1 := (hActive hs1 env).2.1; have har2 := (hActive hs2 env).2.1; rw [hwire h]; constructor
    · rintro ⟨sh, vh, rfl, hvh0, hwr⟩
      have hwr' : (sh.val = off + 1 ∨ sh.val = off + (1 + ψ₁.formSize)) ∧
          ∀ j : Fin φ.qrank, (if j.val < k then decide (padVars (by omega) env j = vh j) else true) = true := by
        cases isAnd <;> simpa [hnd, genNodeAt, GenNode.shift, GenNodeOp.shift, compiledWireRel,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, finAllBool_iff] using hwr
      have hEq : (genNodeAt φ sh.val sh.isLt).arity = k → vh = padVars (by omega) env := fun harS =>
        funext fun j => by
          by_cases hjk : j.val < k
          · have hj := hwr'.2 j; simp only [hjk, ↓reduceIte, decide_eq_true_iff] at hj; exact hj.symm
          · apply Fin.ext; simp [padVars, hjk, hvh0 j (by rw [harS]; omega)]
      rcases hwr'.1 with hsh | hsh
      · left; have := hEq (by simpa [hsh] using har1); simp only [g1, hsh, this]
      · right; have := hEq (by simpa [hsh] using har2); simp only [g2, hsh, ← Nat.add_assoc, this]
    · rintro (rfl | rfl)
      · refine ⟨⟨off + 1, by have := ψ₁.formSize_pos; have := hs1.1; omega⟩, padVars (by omega) env, rfl,
          fun j hj => by rw [har1] at hj; simp [padVars, show ¬ j.val < k by omega], ?_⟩
        cases isAnd <;> simp [hnd, genNodeAt, GenNode.shift, GenNodeOp.shift, compiledWireRel, finAllBool_iff]
      · refine ⟨⟨off + (1 + ψ₁.formSize), by have := ψ₂.formSize_pos; have := hs2.1; omega⟩,
          padVars (by omega) env, congrArg (fun x => compileGateIdx φ n hn x _) (Nat.add_assoc off 1 ψ₁.formSize),
          fun j hj => by rw [har2] at hj; simp [padVars, show ¬ j.val < k by omega], ?_⟩
        cases isAnd <;> simp [hnd, genNodeAt, GenNode.shift, GenNodeOp.shift, compiledWireRel, finAllBool_iff]
  have hQuantWire : ∀ {k r off} {ψ : GenForm m (k + r)} (hs' : SubformAt φ (off + 1) ψ)
      {ψ0 : GenForm m k} (hsub : SubformAt φ off ψ0) (env : Fin k → Fin n),
      (∀ sh vh, compiledWireRel (genNodeAt φ off (by have := ψ0.formSize_pos; have := hsub.1; omega))
          (padVars (by omega) env) sh vh =
        (decide (sh = off + 1) && finAllBool (fun j : Fin φ.qrank =>
          if j.val < k then decide (padVars (by omega) env j = vh j) else true))) →
      let fChild : (Fin r → Fin n) → Fin (n ^ (bitLen φ.formSize + φ.qrank)) := fun vs =>
        compileGateIdx φ n hn (off + 1) (padVars (by omega) (appendEnv env vs))
      (∀ v₁ v₂, fChild v₁ = fChild v₂ → v₁ = v₂) ∧
      (∀ h, C.wire (compileGateIdx φ n hn off (padVars (by omega) env)) h = true ↔ ∃ vs, h = fChild vs) := by
    intro k r off ψ hs' ψ0 hsub env hrel fChild; have ⟨_, _, _, _, hwire⟩ := hActive hsub env
    have har' := (hActive hs' (appendEnv env (fun _ => ⟨0, by omega⟩))).2.1; have hkrR : k + r ≤ φ.qrank := by
      have h1 := (genNodeAt_inv φ (off + 1) (by have := ψ.formSize_pos; have := hs'.1; omega)).1; omega
    refine ⟨fun v₁ v₂ heq => by
      have hp := compileGateIdx_inj_vars φ hn (off + 1) _ _ heq
      funext t; have := congrFun hp ⟨k + t.val, by have := t.isLt; omega⟩
      simpa [padVars, show k + t.val < k + r by have := t.isLt; omega, appendEnv_add] using this, fun h => ?_⟩
    rw [hwire h]; constructor
    · rintro ⟨sh, vh, rfl, hvh0, hwr⟩
      rw [hrel] at hwr; simp only [Bool.and_eq_true, decide_eq_true_iff, finAllBool_iff] at hwr
      rcases sh with ⟨shv, shlt⟩; dsimp only at hwr hvh0 ⊢; have hshv : shv = off + 1 := hwr.1
      subst hshv; refine ⟨fun t => vh ⟨k + t.val, by have := t.isLt; omega⟩, ?_⟩; dsimp only [fChild]; congr 1; funext j
      by_cases hjk : j.val < k
      · have hj := hwr.2 j; simp only [hjk, ↓reduceIte, decide_eq_true_iff] at hj
        rw [← hj]; simp [padVars, hjk, show j.val < k + r by omega, appendEnv]
      · by_cases hjr : j.val < k + r
        · simp only [padVars, hjr, ↓reduceDIte, appendEnv, hjk]; congr 1; exact Fin.ext (by dsimp only; omega)
        · apply Fin.ext; simp [padVars, hjr, hvh0 j (by rw [har']; omega)]
    · rintro ⟨vs, rfl⟩
      refine ⟨⟨off + 1, by have := ψ.formSize_pos; have := hs'.1; omega⟩,
        padVars (by omega) (appendEnv env vs), rfl,
        fun j hj => by rw [har'] at hj; simp [padVars, show ¬ j.val < k + r by omega], ?_⟩
      rw [hrel]; simp only [decide_true, Bool.true_and, finAllBool_iff]; intro j; by_cases hjk : j.val < k
      · simp [hjk, padVars, show j.val < k + r by omega, appendEnv]
      · simp [hjk]
  intro k off ψ; induction ψ generalizing off with
  | input x =>
      intro hsub env fuel _; have ⟨hnd, har, hact, _, _⟩ := hActive hsub env; have hxR : x.val < φ.qrank := by
        have h1 := (genNodeAt_inv φ off (by have := hsub.1; simp [GenForm.formSize] at this; omega)).1
        rw [har] at h1; have := x.isLt; omega
      cases fuel <;>
        simp [BISCircuit.evalFuel, compileGenCircuit, hact, hnd, genNodeAt, GenNode.shift,
          GenNodeOp.shift, compiledGateKind, hxR, padVars, x.isLt, evalGen]
  | eq x y =>
      intro hsub env fuel _; have ⟨hnd, har, hact, _, _⟩ := hActive hsub env
      have hxyR : x.val < φ.qrank ∧ y.val < φ.qrank := by
        have h1 := (genNodeAt_inv φ off (by have := hsub.1; simp [GenForm.formSize] at this; omega)).1
        rw [har] at h1; have := x.isLt; have := y.isLt; omega
      cases fuel <;> (
        unfold BISCircuit.evalFuel; dsimp only [compileGenCircuit]
        rw [hact]; dsimp only; rw [hnd]; dsimp only [genNodeAt, GenNode.shift, GenNodeOp.shift, compiledGateKind]
        simp only [hxyR, ↓reduceDIte, padVars, x.isLt, y.isLt, evalGen]
        by_cases hcmp : env x = env y <;> simp [hcmp])
  | lt x y =>
      intro hsub env fuel _; have ⟨hnd, har, hact, _, _⟩ := hActive hsub env
      have hxyR : x.val < φ.qrank ∧ y.val < φ.qrank := by
        have h1 := (genNodeAt_inv φ off (by have := hsub.1; simp [GenForm.formSize] at this; omega)).1
        rw [har] at h1; have := x.isLt; have := y.isLt; omega
      cases fuel <;> (
        unfold BISCircuit.evalFuel; dsimp only [compileGenCircuit]
        rw [hact]; dsimp only; rw [hnd]; dsimp only [genNodeAt, GenNode.shift, GenNodeOp.shift, compiledGateKind]
        simp only [hxyR, ↓reduceDIte, padVars, x.isLt, y.isLt, evalGen]
        by_cases hcmp : (env x).val < (env y).val <;> simp [hcmp])
  | bit x y =>
      intro hsub env fuel _; have ⟨hnd, har, hact, _, _⟩ := hActive hsub env
      have hxyR : x.val < φ.qrank ∧ y.val < φ.qrank := by
        have h1 := (genNodeAt_inv φ off (by have := hsub.1; simp [GenForm.formSize] at this; omega)).1
        rw [har] at h1; have := x.isLt; have := y.isLt; omega
      cases fuel <;> (
        unfold BISCircuit.evalFuel; dsimp only [compileGenCircuit]
        rw [hact]; dsimp only; rw [hnd]; dsimp only [genNodeAt, GenNode.shift, GenNodeOp.shift, compiledGateKind]
        simp only [hxyR, ↓reduceDIte, padVars, x.isLt, y.isLt, evalGen]
        cases hcmp : bitPred (env x).val (env y).val <;> simp [hcmp])
  | const b =>
      intro hsub env fuel _; have ⟨hnd, _, hact, _, _⟩ := hActive hsub env
      cases fuel <;> cases b <;>
        simp [BISCircuit.evalFuel, compileGenCircuit, hact, hnd, genNodeAt, GenNode.shift,
          GenNodeOp.shift, compiledGateKind, evalGen]
  | not ψ ih =>
      intro hsub env fuel hfuel
      cases fuel with
      | zero => simp [GenForm.depth] at hfuel
      | succ fuel =>
          have ⟨hnd, _, _, hkind, _⟩ := hActive hsub env
          have hs' : SubformAt φ (off + 1) ψ := hShiftSub hsub (by simp [GenForm.formSize])
            (fun i hi => by simp [Nat.add_comm 1 i, genNodeAt])
          have ⟨_, hcw⟩ := hQuantWire (r := 0) hs' hsub env (fun sh vh => by
            simp [hnd, genNodeAt, GenNode.shift, GenNodeOp.shift, compiledWireRel])
          have h0eq : ∀ vs : Fin 0 → Fin n, appendEnv env vs = env := fun vs =>
            funext fun i => by simp [appendEnv]
          have hih := ih (off + 1) hs' env fuel (by simp [GenForm.depth] at hfuel; omega)
          change C.evalFuel w (fuel + 1) _ = !(evalGen w env ψ); unfold BISCircuit.evalFuel; rw [hkind, hnd]
          dsimp only [genNodeAt, GenNode.shift, GenNodeOp.shift, compiledGateKind]; congr 1; rw [← hih]
          cases hv : C.evalFuel w fuel (compileGateIdx φ n hn (off + 1) (padVars (by omega) env))
          · cases ha : finAnyBool (fun h => C.wire _ h && C.evalFuel w fuel h)
            · rfl
            · rcases (finAnyBool_iff _).mp ha with ⟨h, hh⟩; rcases (Bool.and_eq_true _ _).mp hh with ⟨hw, hev⟩
              rcases (hcw h).mp hw with ⟨vs, rfl⟩
              dsimp only at hev; rw [h0eq vs, hv] at hev; exact absurd hev (by decide)
          · refine (finAnyBool_iff _).mpr
              ⟨compileGateIdx φ n hn (off + 1) (padVars (by omega) env), ?_⟩
            rw [(hcw _).mpr ⟨Fin.elim0, by dsimp only; rw [h0eq]⟩, hv]; rfl
  | and ψ₁ ψ₂ ih1 ih2 =>
      intro hsub env fuel hfuel
      cases fuel with
      | zero => simp [GenForm.depth] at hfuel
      | succ fuel =>
          have ⟨hnd, _, _, hkind, _⟩ := hActive hsub env
          have hs1 : SubformAt φ (off + 1) ψ₁ := hShiftSub hsub (by simp [GenForm.formSize])
            (fun i hi => by simp [Nat.add_comm 1 i, genNodeAt, hi])
          have hs2 : SubformAt φ (off + 1 + ψ₁.formSize) ψ₂ := by
            rw [Nat.add_assoc]; exact hShiftSub hsub (by simp [GenForm.formSize]) (fun i hi => by
              have hnot : ¬ (ψ₁.formSize + i < ψ₁.formSize) := by omega
              simp [show 1 + ψ₁.formSize + i = (ψ₁.formSize + i) + 1 by omega, genNodeAt, hnot])
          have h1 := ih1 (off + 1) hs1 env fuel (by simp [GenForm.depth] at hfuel; omega)
          have h2 := ih2 (off + 1 + ψ₁.formSize) hs2 env fuel (by simp [GenForm.depth] at hfuel; omega)
          have hpair := hBinPair true hsub env; let g1 := compileGateIdx φ n hn (off + 1) (padVars (by omega) env)
          let g2 := compileGateIdx φ n hn (off + 1 + ψ₁.formSize) (padVars (by omega) env)
          change C.evalFuel w (fuel + 1) _ = (evalGen w env ψ₁ && evalGen w env ψ₂)
          unfold BISCircuit.evalFuel; rw [hkind, hnd]
          dsimp only [genNodeAt, GenNode.shift, GenNodeOp.shift, compiledGateKind]; rw [← h1, ← h2]
          cases hv1 : C.evalFuel w fuel g1 <;> cases hv2 : C.evalFuel w fuel g2
          · cases ha : finAllBool (fun h => !C.wire _ h || C.evalFuel w fuel h)
            · rfl
            · have := (finAllBool_iff _).mp ha g1
              rw [(hpair g1).mpr (Or.inl rfl), hv1] at this; exact absurd this (by decide)
          · cases ha : finAllBool (fun h => !C.wire _ h || C.evalFuel w fuel h)
            · rfl
            · have := (finAllBool_iff _).mp ha g1
              rw [(hpair g1).mpr (Or.inl rfl), hv1] at this; exact absurd this (by decide)
          · cases ha : finAllBool (fun h => !C.wire _ h || C.evalFuel w fuel h)
            · rfl
            · have := (finAllBool_iff _).mp ha g2
              rw [(hpair g2).mpr (Or.inr rfl), hv2] at this; exact absurd this (by decide)
          · exact (finAllBool_iff _).mpr fun h => by
              cases hw : C.wire _ h
              · rfl
              · rcases (hpair h).mp hw with rfl | rfl
                · rw [hv1]; rfl
                · rw [hv2]; rfl
  | or ψ₁ ψ₂ ih1 ih2 =>
      intro hsub env fuel hfuel
      cases fuel with
      | zero => simp [GenForm.depth] at hfuel
      | succ fuel =>
          have ⟨hnd, _, _, hkind, _⟩ := hActive hsub env
          have hs1 : SubformAt φ (off + 1) ψ₁ := hShiftSub hsub (by simp [GenForm.formSize])
            (fun i hi => by simp [Nat.add_comm 1 i, genNodeAt, hi])
          have hs2 : SubformAt φ (off + 1 + ψ₁.formSize) ψ₂ := by
            rw [Nat.add_assoc]; exact hShiftSub hsub (by simp [GenForm.formSize]) (fun i hi => by
              have hnot : ¬ (ψ₁.formSize + i < ψ₁.formSize) := by omega
              simp [show 1 + ψ₁.formSize + i = (ψ₁.formSize + i) + 1 by omega, genNodeAt, hnot])
          have h1 := ih1 (off + 1) hs1 env fuel (by simp [GenForm.depth] at hfuel; omega)
          have h2 := ih2 (off + 1 + ψ₁.formSize) hs2 env fuel (by simp [GenForm.depth] at hfuel; omega)
          have hpair := hBinPair false hsub env; let g1 := compileGateIdx φ n hn (off + 1) (padVars (by omega) env)
          let g2 := compileGateIdx φ n hn (off + 1 + ψ₁.formSize) (padVars (by omega) env)
          change C.evalFuel w (fuel + 1) _ = (evalGen w env ψ₁ || evalGen w env ψ₂)
          unfold BISCircuit.evalFuel; rw [hkind, hnd]
          dsimp only [genNodeAt, GenNode.shift, GenNodeOp.shift, compiledGateKind]; rw [← h1, ← h2]
          cases hv1 : C.evalFuel w fuel g1 <;> cases hv2 : C.evalFuel w fuel g2
          · cases ha : finAnyBool (fun h => C.wire _ h && C.evalFuel w fuel h)
            · rfl
            · rcases (finAnyBool_iff _).mp ha with ⟨h, hh⟩; rcases (Bool.and_eq_true _ _).mp hh with ⟨hw, hev⟩
              rcases (hpair h).mp hw with rfl | rfl
              · rw [hv1] at hev; exact absurd hev (by decide)
              · rw [hv2] at hev; exact absurd hev (by decide)
          · exact (finAnyBool_iff _).mpr ⟨g2, by rw [(hpair g2).mpr (Or.inr rfl), hv2]; rfl⟩
          · exact (finAnyBool_iff _).mpr ⟨g1, by rw [(hpair g1).mpr (Or.inl rfl), hv1]; rfl⟩
          · exact (finAnyBool_iff _).mpr ⟨g1, by rw [(hpair g1).mpr (Or.inl rfl), hv1]; rfl⟩
  | ex ψ ih =>
      intro hsub env fuel hfuel
      cases fuel with
      | zero => simp [GenForm.depth] at hfuel
      | succ fuel =>
          have ⟨hnd, _, _, hkind, _⟩ := hActive hsub env
          have hs' : SubformAt φ (off + 1) ψ := hShiftSub hsub (by simp [GenForm.formSize])
            (fun i hi => by simp [Nat.add_comm 1 i, genNodeAt])
          have ⟨_, hcw⟩ := hQuantWire (r := 1) hs' hsub env (fun sh vh => by
            simp [hnd, genNodeAt, GenNode.shift, GenNodeOp.shift, compiledWireRel])
          have h1eq : ∀ {k' : Nat} (e : Fin k' → Fin n) (vs : Fin 1 → Fin n),
              appendEnv e vs = snocEnv e (vs ⟨0, by decide⟩) := fun {k'} e vs =>
            funext fun i => by
              unfold appendEnv snocEnv; by_cases hi : i.val < k'
              · simp [hi]
              · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by have := i.isLt; omega)
          change C.evalFuel w (fuel + 1) _ = finAnyBool (fun v => evalGen w (snocEnv env v) ψ)
          unfold BISCircuit.evalFuel; rw [hkind, hnd]
          dsimp only [genNodeAt, GenNode.shift, GenNodeOp.shift, compiledGateKind]
          cases hres : finAnyBool (fun v => evalGen w (snocEnv env v) ψ)
          · cases ha : finAnyBool (fun h => C.wire _ h && C.evalFuel w fuel h)
            · rfl
            · rcases (finAnyBool_iff _).mp ha with ⟨h, hh⟩; rcases (Bool.and_eq_true _ _).mp hh with ⟨hw, hev⟩
              rcases (hcw h).mp hw with ⟨vs, rfl⟩; dsimp only at hev
              rw [h1eq env vs, ih (off + 1) hs' (snocEnv env (vs ⟨0, by decide⟩)) fuel
                (by simp [GenForm.depth] at hfuel; omega)] at hev
              have := (finAnyBool_iff (fun v => evalGen w (snocEnv env v) ψ)).mpr ⟨vs ⟨0, by decide⟩, hev⟩
              rw [hres] at this; exact absurd this (by decide)
          · rcases (finAnyBool_iff _).mp hres with ⟨v, hv⟩
            refine (finAnyBool_iff _).mpr ⟨compileGateIdx φ n hn (off + 1) (padVars (by omega) (snocEnv env v)), ?_⟩
            rw [(hcw _).mpr ⟨fun _ => v, by dsimp only; rw [h1eq env]⟩,
                ih (off + 1) hs' (snocEnv env v) fuel (by simp [GenForm.depth] at hfuel; omega), hv]; rfl
  | all ψ ih =>
      intro hsub env fuel hfuel
      cases fuel with
      | zero => simp [GenForm.depth] at hfuel
      | succ fuel =>
          have ⟨hnd, _, _, hkind, _⟩ := hActive hsub env
          have hs' : SubformAt φ (off + 1) ψ := hShiftSub hsub (by simp [GenForm.formSize])
            (fun i hi => by simp [Nat.add_comm 1 i, genNodeAt])
          have ⟨_, hcw⟩ := hQuantWire (r := 1) hs' hsub env (fun sh vh => by
            simp [hnd, genNodeAt, GenNode.shift, GenNodeOp.shift, compiledWireRel])
          have h1eq : ∀ {k' : Nat} (e : Fin k' → Fin n) (vs : Fin 1 → Fin n),
              appendEnv e vs = snocEnv e (vs ⟨0, by decide⟩) := fun {k'} e vs =>
            funext fun i => by
              unfold appendEnv snocEnv; by_cases hi : i.val < k'
              · simp [hi]
              · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by have := i.isLt; omega)
          change C.evalFuel w (fuel + 1) _ = finAllBool (fun v => evalGen w (snocEnv env v) ψ)
          unfold BISCircuit.evalFuel; rw [hkind, hnd]
          dsimp only [genNodeAt, GenNode.shift, GenNodeOp.shift, compiledGateKind]
          cases hres : finAllBool (fun v => evalGen w (snocEnv env v) ψ)
          · cases ha : finAllBool (fun h => !C.wire _ h || C.evalFuel w fuel h)
            · rfl
            · have hall : ∀ v, evalGen w (snocEnv env v) ψ = true := fun v => by
                have h1 := (finAllBool_iff _).mp ha
                  (compileGateIdx φ n hn (off + 1) (padVars (by omega) (snocEnv env v)))
                rw [(hcw _).mpr ⟨fun _ => v, by dsimp only; rw [h1eq env]⟩,
                    ih (off + 1) hs' (snocEnv env v) fuel (by simp [GenForm.depth] at hfuel; omega)] at h1
                simpa using h1
              have := (finAllBool_iff _).mpr hall; rw [hres] at this; exact absurd this (by decide)
          · exact (finAllBool_iff _).mpr fun h => by
              cases hw : C.wire _ h
              · rfl
              · rcases (hcw h).mp hw with ⟨vs, rfl⟩; dsimp only
                rw [h1eq env vs, ih (off + 1) hs' (snocEnv env (vs ⟨0, by decide⟩)) fuel
                  (by simp [GenForm.depth] at hfuel; omega), (finAllBool_iff _).mp hres _]; rfl
  | maj r ψ ih =>
      intro hsub env fuel hfuel
      cases fuel with
      | zero => simp [GenForm.depth] at hfuel
      | succ fuel =>
          have ⟨hnd, _, _, hkind, _⟩ := hActive hsub env
          have hs' : SubformAt φ (off + 1) ψ := hShiftSub hsub (by simp [GenForm.formSize])
            (fun i hi => by simp [Nat.add_comm 1 i, genNodeAt])
          have ⟨hfInj, hcw⟩ := hQuantWire (r := r) hs' hsub env (fun sh vh => by
            simp [hnd, genNodeAt, GenNode.shift, GenNodeOp.shift, compiledWireRel])
          let fChild : (Fin r → Fin n) → Fin (n ^ (bitLen φ.formSize + φ.qrank)) := fun vs =>
            compileGateIdx φ n hn (off + 1) (padVars (by omega) (appendEnv env vs))
          change C.evalFuel w (fuel + 1) _ = evalGen w env (.maj r ψ)
          unfold BISCircuit.evalFuel evalGen; rw [hkind, hnd]
          dsimp only [genNodeAt, GenNode.shift, GenNodeOp.shift, compiledGateKind]
          have hTot : countFin (fun h => C.wire (compileGateIdx φ n hn off (padVars (by omega) env)) h) = n ^ r := by
            rw [countFin_eq_countTuples fChild (fun _ => true) _ hfInj
              (fun vs => (hcw (fChild vs)).mpr ⟨vs, rfl⟩)
              (fun g hg => by rcases (hcw g).mp hg with ⟨vs, rfl⟩; exact ⟨vs, rfl⟩)]
            unfold countTuples; exact countFin_true (n ^ r)
          have hTrues : countFin (fun h => C.wire (compileGateIdx φ n hn off (padVars (by omega) env)) h &&
              C.evalFuel w fuel h) = countTuples (fun vs => evalGen w (appendEnv env vs) ψ) :=
            countFin_eq_countTuples fChild (fun vs => evalGen w (appendEnv env vs) ψ) _ hfInj
              (fun vs => by
                rw [(hcw (fChild vs)).mpr ⟨vs, rfl⟩, Bool.true_and]
                exact ih (off + 1) hs' (appendEnv env vs) fuel (by simp [GenForm.depth] at hfuel; omega))
              (fun g hg => by
                rcases (hcw g).mp ((Bool.and_eq_true _ _).mp hg).1 with ⟨vs, rfl⟩; exact ⟨vs, rfl⟩)
          rw [hTot, hTrues]
  | modQ r ψ ih =>
      intro hsub env fuel hfuel
      cases fuel with
      | zero => simp [GenForm.depth] at hfuel
      | succ fuel =>
          have ⟨hnd, _, _, hkind, _⟩ := hActive hsub env
          have hs' : SubformAt φ (off + 1) ψ := hShiftSub hsub (by simp [GenForm.formSize])
            (fun i hi => by simp [Nat.add_comm 1 i, genNodeAt])
          have ⟨hfInj, hcw⟩ := hQuantWire (r := r) hs' hsub env (fun sh vh => by
            simp [hnd, genNodeAt, GenNode.shift, GenNodeOp.shift, compiledWireRel])
          let fChild : (Fin r → Fin n) → Fin (n ^ (bitLen φ.formSize + φ.qrank)) := fun vs =>
            compileGateIdx φ n hn (off + 1) (padVars (by omega) (appendEnv env vs))
          change C.evalFuel w (fuel + 1) _ = evalGen w env (.modQ r ψ)
          unfold BISCircuit.evalFuel evalGen; rw [hkind, hnd]
          dsimp only [genNodeAt, GenNode.shift, GenNodeOp.shift, compiledGateKind]
          have hTrues : countFin (fun h => C.wire (compileGateIdx φ n hn off (padVars (by omega) env)) h &&
              C.evalFuel w fuel h) = countTuples (fun vs => evalGen w (appendEnv env vs) ψ) :=
            countFin_eq_countTuples fChild (fun vs => evalGen w (appendEnv env vs) ψ) _ hfInj
              (fun vs => by
                rw [(hcw (fChild vs)).mpr ⟨vs, rfl⟩, Bool.true_and]
                exact ih (off + 1) hs' (appendEnv env vs) fuel (by simp [GenForm.depth] at hfuel; omega))
              (fun g hg => by
                rcases (hcw g).mp ((Bool.and_eq_true _ _).mp hg).1 with ⟨vs, rfl⟩; exact ⟨vs, rfl⟩)
          rw [hTrues]
/-- Top-level semantic correctness: `(compileGenCircuit φ n hn).eval w = evalGen w (emptyEnv n) φ`. -/
theorem compileGenCircuit_eval {m : Nat} (φ : GenForm m 0) (n : Nat) (hn : 2 ≤ n) (w : BitWord n) :
    (compileGenCircuit φ n hn).eval w = evalGen w (emptyEnv n) φ := by
  have hsub : SubformAt φ 0 φ := ⟨by omega, fun i hi => by
    simp only [Nat.zero_add]; rcases genNodeAt φ i hi with ⟨ar, ly, op⟩
    cases op <;> simp [GenNode.shift, GenNodeOp.shift]⟩
  have hev := compileGenCircuit_eval_sub φ n hn w 0 φ hsub (emptyEnv n) φ.depth (Nat.le_refl _)
  have h0 : compileGateIdx φ n hn 0 (padVars (by omega) (emptyEnv n)) = ⟨0, Nat.pow_pos (by omega)⟩ := by
    apply Fin.ext; unfold compileGateIdx; dsimp only; have hz : ∀ i : Fin (bitLen φ.formSize + φ.qrank),
        (if h : i.val < bitLen φ.formSize then encodeNodeTag φ.formSize n hn 0 ⟨i.val, h⟩
         else padVars (R := φ.qrank) (by omega) (emptyEnv n)
           ⟨i.val - bitLen φ.formSize, by have := i.isLt; omega⟩).val = 0 :=
      fun i => by
        by_cases h : i.val < bitLen φ.formSize
        · simp only [h, ↓reduceDIte, encodeNodeTag, bitPred_eq_div_mod]; simp
        · simp only [h, ↓reduceDIte, padVars]; simp
    exact (allZeroPred_iff_encodeTuple_zero (by omega) _).mp
      ((finAllBool_iff _).mpr fun i => decide_eq_true (hz i))
  unfold BISCircuit.eval compileGenCircuit; dsimp only; rwa [h0] at hev
private theorem finAnyBool_eq_listAny {N : Nat} (p : Fin N → Bool) :
    finAnyBool p = (List.finRange N).any p := by
  cases h : finAnyBool p
  · cases h2 : (List.finRange N).any p
    · rfl
    · rcases List.any_eq_true.mp h2 with ⟨i, _, hi⟩
      have := (finAnyBool_iff p).mpr ⟨i, hi⟩; rw [h] at this; exact absurd this (by decide)
  · rcases (finAnyBool_iff p).mp h with ⟨i, hi⟩; exact (List.any_eq_true.mpr ⟨i, List.mem_finRange i, hi⟩).symm
private theorem finAny_unique_opt {M : Nat} (opt : Option (Fin M)) (sel P : Fin M → Bool)
    (hsel : ∀ s : Fin M, sel s = true ↔ opt = some s) :
    finAnyBool (fun s => sel s && P s) = opt.elim false P := by
  cases opt with
  | none =>
      cases hb : finAnyBool (fun s => sel s && P s)
      · rfl
      · rcases (finAnyBool_iff _).mp hb with ⟨s, hs⟩; have h := (hsel s).mp ((Bool.and_eq_true _ _).mp hs).1; cases h
  | some s =>
      dsimp only [Option.elim]
      cases hps : P s
      · cases hb : finAnyBool (fun s' => sel s' && P s')
        · rfl
        · rcases (finAnyBool_iff _).mp hb with ⟨s', hs'⟩; rcases (Bool.and_eq_true _ _).mp hs' with ⟨h1, h2⟩
          have heq := (hsel s').mp h1; injection heq with hss; subst hss; rw [hps] at h2; exact absurd h2 (by decide)
      · exact (finAnyBool_iff _).mpr ⟨s, by rw [(hsel s).mpr rfl, hps]; rfl⟩
private theorem finAnyBool_const_false (M : Nat) : finAnyBool (fun _ : Fin M => false) = false := by
  cases hb : finAnyBool (fun _ : Fin M => false)
  · rfl
  · rcases (finAnyBool_iff _).mp hb with ⟨_, h⟩; exact absurd h (by decide)
/-- `DLOGTIME`-uniformity of the compiled circuit family `compileGenCircuit φ`. -/
theorem compileGenCircuit_uniform {m : Nat} (φ : GenForm m 0) :
    IsDlogtimeUniformFamily (fun n hn => compileGenCircuit φ n hn) := by
  have hFinAny : ∀ {K N : Nat} (Ps : Fin N → (n : Nat) → (Fin K → Fin n) → Bool),
      (∀ i, InDlogtimePredGe2 (Ps i)) →
      InDlogtimePredGe2 (fun n args => finAnyBool (fun i => Ps i n args)) := fun Ps hPs =>
    (InDlogtimePredGe2.finAny Ps hPs).ofEq (fun _ _ _ => (finAnyBool_eq_listAny _).symm)
  have hFinAll : ∀ {K N : Nat} (Ps : Fin N → (n : Nat) → (Fin K → Fin n) → Bool),
      (∀ i, InDlogtimePredGe2 (Ps i)) →
      InDlogtimePredGe2 (fun n args => finAllBool (fun i => Ps i n args)) := fun Ps hPs =>
    (hFinAny (fun i n args => !(Ps i n args)) (fun i => (hPs i).not)).not.ofEq (fun n _ args => by
      cases hall : finAllBool (fun i => Ps i n args)
      · cases hany : finAnyBool (fun i => !(Ps i n args))
        · have htr : ∀ i, Ps i n args = true := fun i => by
            cases hp : Ps i n args
            · have := (finAnyBool_iff (fun i => !(Ps i n args))).mpr ⟨i, by rw [hp]; rfl⟩
              rw [hany] at this; exact absurd this (by decide)
            · rfl
          have := (finAllBool_iff _).mpr htr; rw [hall] at this; exact absurd this (by decide)
        · rfl
      · cases hany : finAnyBool (fun i => !(Ps i n args))
        · rfl
        · rcases (finAnyBool_iff _).mp hany with ⟨i, hi⟩
          rw [(finAllBool_iff _).mp hall i] at hi; exact absurd hi (by decide))
  let T := bitLen φ.formSize; let R := φ.qrank
  have hTagEq : ∀ {K : Nat} (off : Nat) (hoff : off + T ≤ K) (s : Fin φ.formSize),
      InDlogtimePredGe2 (k := K) (fun _ args =>
        finAllBool (fun t : Fin T => decide ((args ⟨off + t.val, by omega⟩).val =
          if bitPred s.val t.val then 1 else 0))) := fun off hoff s =>
    hFinAll _ (fun t => (constEq_inDlogtime ⟨off + t.val, by omega⟩ (if bitPred s.val t.val then 1 else 0)).toGe2)
  have hTail0 : ∀ {K : Nat} (off : Nat) (hoff : off + R ≤ K) (a : Nat),
      InDlogtimePredGe2 (k := K) (fun _ args =>
        finAllBool (fun j : Fin R => if a ≤ j.val then decide ((args ⟨off + j.val, by omega⟩).val = 0) else true)) :=
    fun off hoff a => hFinAll _ (fun j => by
      by_cases hj : a ≤ j.val
      · simp only [hj, ↓reduceIte]; exact (constEq_inDlogtime ⟨off + j.val, by omega⟩ 0).toGe2
      · simp only [hj, ↓reduceIte]; exact (InDlogtimePred.const true).toGe2)
  have hIsNode : ∀ {K : Nat} (off : Nat) (hoff : off + (T + R) ≤ K) (s : Fin φ.formSize),
      InDlogtimePredGe2 (k := K) (fun _ args =>
        finAllBool (fun t : Fin T => decide ((args ⟨off + t.val, by omega⟩).val =
          if bitPred s.val t.val then 1 else 0)) &&
        finAllBool (fun j : Fin R => if (genNodeAt φ s.val s.isLt).arity ≤ j.val then
          decide ((args ⟨off + T + j.val, by omega⟩).val = 0) else true)) := fun off hoff s =>
    (hTagEq off (by omega) s).and (hTail0 (off + T) (by omega) (genNodeAt φ s.val s.isLt).arity)
  have hVarsEq : ∀ {K : Nat} (o1 o2 : Nat) (h1 : o1 + R ≤ K) (h2 : o2 + R ≤ K) (a : Nat),
      InDlogtimePredGe2 (k := K) (fun _ args =>
        finAllBool (fun j : Fin R => if j.val < a then
          decide (args ⟨o1 + j.val, by omega⟩ = args ⟨o2 + j.val, by omega⟩) else true)) :=
    fun o1 o2 h1 h2 a => hFinAll _ (fun j => by
      by_cases hj : j.val < a
      · simp only [hj, ↓reduceIte]
        exact (eqPred_inDlogtime ⟨o1 + j.val, by omega⟩ ⟨o2 + j.val, by omega⟩).toGe2
      · simp only [hj, ↓reduceIte]; exact (InDlogtimePred.const true).toGe2)
  have hActSel : ∀ {K n : Nat} (hn : 2 ≤ n) (off : Nat) (hoff : off + (T + R) ≤ K)
      (args : Fin K → Fin n) (s : Fin φ.formSize),
      let g : Fin (n ^ (T + R)) := encodeTuple (fun i => args ⟨off + i.val, by have := i.isLt; omega⟩)
      (finAllBool (fun t : Fin T => decide ((args ⟨off + t.val, by omega⟩).val =
          if bitPred s.val t.val then 1 else 0)) &&
       finAllBool (fun j : Fin R => if (genNodeAt φ s.val s.isLt).arity ≤ j.val then
          decide ((args ⟨off + T + j.val, by omega⟩).val = 0) else true)) = true ↔
      (compileGenActive φ n g).map Prod.fst = some s := fun {K n} hn off hoff args s => by
    dsimp only [T, R]; unfold compileGenActive; simp only [decodeTuple_encodeTuple]
    have hts : finAllBool (fun t : Fin (bitLen φ.formSize) => decide ((args ⟨off + t.val, by omega⟩).val =
        if bitPred s.val t.val then 1 else 0)) = true ↔
        decodeNodeTag φ.formSize n (fun t : Fin (bitLen φ.formSize) => args ⟨off + t.val, by omega⟩) = some s := by
      rw [decodeNodeTag_eq_some_iff hn, finAllBool_iff]; constructor
      · intro h; funext t; apply Fin.ext; simpa [encodeNodeTag] using of_decide_eq_true (h t)
      · intro h t; exact decide_eq_true (by
          have := congrArg Fin.val (congrFun h t); simpa [encodeNodeTag] using this)
    have hvarEq : ∀ j : Fin φ.qrank, (⟨off + bitLen φ.formSize + j.val, by omega⟩ : Fin K) =
        ⟨off + (bitLen φ.formSize + j.val), by have := j.isLt; omega⟩ :=
      fun j => Fin.ext (Nat.add_assoc off (bitLen φ.formSize) j.val)
    simp only [Bool.and_eq_true, hts, hvarEq]
    cases hd : decodeNodeTag φ.formSize n (fun t : Fin (bitLen φ.formSize) => args ⟨off + t.val, by omega⟩) with
    | none => simp
    | some s' =>
        dsimp only; constructor
        · rintro ⟨heq, hz⟩; injection heq with hs; subst hs; simp only [hz, ↓reduceIte, Option.map_some]
        · intro h; cases hz : finAllBool (fun j : Fin φ.qrank => if (genNodeAt φ s'.val s'.isLt).arity ≤ j.val then
              decide ((args ⟨off + (bitLen φ.formSize + j.val), by have := j.isLt; omega⟩).val = 0) else true)
          · rw [hz] at h; simp at h
          · rw [hz] at h; simp at h; subst h; exact ⟨rfl, hz⟩
  have hConstB : ∀ {K : Nat} (b : Bool), InDlogtimePredGe2 (k := K) (fun _ _ => b) :=
    fun b => (InDlogtimePred.const b).toGe2
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · -- `type_dlogtime`
    intro gk; have hNodeGk : ∀ s : Fin φ.formSize, InDlogtimePredGe2 (k := T + R) (fun _ args =>
        decide (compiledGateKind (genNodeAt φ s.val s.isLt) (fun j : Fin R => args ⟨T + j.val, by omega⟩) = gk)) := by
      intro s; unfold compiledGateKind
      cases (genNodeAt φ s.val s.isLt).op with
      | input _ | const _ | not _ | and _ _ | or _ _ | ex _ | all _ | maj _ _ | modQ _ _ =>
          dsimp only; exact hConstB (decide (_ = gk))
      | eq x y =>
          dsimp only; by_cases hxy : x < R ∧ y < R
          · simp only [hxy]; have h0 := (eqPred_inDlogtime (k := T + R) ⟨T + x, by omega⟩ ⟨T + y, by omega⟩).toGe2
            cases gk with
            | constT => exact h0.ofEq (fun _ _ args => by
                by_cases hc : args ⟨T + x, by omega⟩ = args ⟨T + y, by omega⟩ <;> simp [hc])
            | constF => exact h0.not.ofEq (fun _ _ args => by
                by_cases hc : args ⟨T + x, by omega⟩ = args ⟨T + y, by omega⟩ <;> simp [hc])
            | _ => exact (hConstB false).ofEq (fun _ _ args => by
                by_cases hc : args ⟨T + x, by omega⟩ = args ⟨T + y, by omega⟩ <;>
                  simp only [hc, ↓reduceIte] <;> exact (decide_eq_false (by intro h; cases h)).symm)
          · simp only [hxy, ↓reduceDIte]; exact hConstB (decide (_ = gk))
      | lt x y =>
          dsimp only; by_cases hxy : x < R ∧ y < R
          · simp only [hxy]; have h0 := (ltPred_inDlogtime (k := T + R) ⟨T + x, by omega⟩ ⟨T + y, by omega⟩).toGe2
            cases gk with
            | constT => exact h0.ofEq (fun _ _ args => by
                by_cases hc : (args ⟨T + x, by omega⟩).val < (args ⟨T + y, by omega⟩).val <;> simp [hc])
            | constF => exact h0.not.ofEq (fun _ _ args => by
                by_cases hc : (args ⟨T + x, by omega⟩).val < (args ⟨T + y, by omega⟩).val <;> simp [hc])
            | _ => exact (hConstB false).ofEq (fun _ _ args => by
                by_cases hc : (args ⟨T + x, by omega⟩).val < (args ⟨T + y, by omega⟩).val <;>
                  simp only [hc, ↓reduceIte] <;> exact (decide_eq_false (by intro h; cases h)).symm)
          · simp only [hxy, ↓reduceDIte]; exact hConstB (decide (_ = gk))
      | bit x y =>
          dsimp only; by_cases hxy : x < R ∧ y < R
          · simp only [hxy]; have h0 := (bitPred_inDlogtime (k := T + R) ⟨T + x, by omega⟩ ⟨T + y, by omega⟩).toGe2
            cases gk with
            | constT => exact h0.ofEq (fun _ _ args => by
                cases hc : bitPred (args ⟨T + x, by omega⟩).val (args ⟨T + y, by omega⟩).val <;> simp [hc])
            | constF => exact h0.not.ofEq (fun _ _ args => by
                cases hc : bitPred (args ⟨T + x, by omega⟩).val (args ⟨T + y, by omega⟩).val <;> simp [hc])
            | _ => exact (hConstB false).ofEq (fun _ _ args => by
                cases hc : bitPred (args ⟨T + x, by omega⟩).val (args ⟨T + y, by omega⟩).val <;>
                  simp only [hc, ↓reduceIte] <;> exact (decide_eq_false (by intro h; cases h)).symm)
          · simp only [hxy, ↓reduceDIte]; exact hConstB (decide (_ = gk))
    have hAnyAct := hFinAny _ (fun s => hIsNode (K := T + R) 0 (by omega) s)
    have hAnyGk := hFinAny _ (fun s => (hIsNode (K := T + R) 0 (by omega) s).and (hNodeGk s))
    refine (hAnyGk.or (hAnyAct.not.and (hConstB (decide (BISGateKind.constF = gk))))).ofEq
      (fun n hn args => ?_)
    unfold directConnType compileGenCircuit; simp only [hn, ↓reduceDIte]
    have hargs : (fun i : Fin (T + R) => args ⟨0 + i.val, by have := i.isLt; omega⟩) = args :=
      funext fun i => by congr 1; exact Fin.ext (Nat.zero_add i.val)
    have hsel := hActSel hn 0 (by omega) args; rw [hargs] at hsel
    have h1 := finAny_unique_opt ((compileGenActive φ n (encodeTuple args)).map Prod.fst) _ (fun _ => true) hsel
    have h2 := finAny_unique_opt ((compileGenActive φ n (encodeTuple args)).map Prod.fst) _
      (fun s => decide (compiledGateKind (genNodeAt φ s.val s.isLt)
        (fun j : Fin R => args ⟨T + j.val, by omega⟩) = gk)) hsel
    have h1' : finAnyBool (fun s => finAllBool (fun t : Fin T => decide ((args ⟨0 + t.val, by omega⟩).val =
        if bitPred s.val t.val then 1 else 0)) && finAllBool (fun j : Fin R =>
        if (genNodeAt φ s.val s.isLt).arity ≤ j.val then decide ((args ⟨0 + T + j.val, by omega⟩).val = 0)
        else true)) = ((compileGenActive φ n (encodeTuple args)).map Prod.fst).elim false (fun _ => true) := by
      simpa [Bool.and_true] using h1
    rw [h2, h1']; have hcases : compileGenActive φ n (encodeTuple args) = none ∨
        ∃ s vars, compileGenActive φ n (encodeTuple args) = some (s, vars) := by
      cases compileGenActive φ n (encodeTuple args) with
      | none => exact Or.inl rfl | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
    rcases hcases with hact | ⟨s, vars, hact⟩
    · simp only [hact, Option.map_none, Option.elim, Bool.false_or, Bool.not_false, Bool.true_and]
    · have hveq : vars = (fun j : Fin R => args ⟨T + j.val, by omega⟩) := by
        rcases (compileGenActive_eq_some_iff φ hn (encodeTuple args) s vars).mp hact with ⟨hg, _⟩
        have hdec := (decodeTuple_compileGateIdx φ hn s.val vars).2
        rw [← hg, decodeTuple_encodeTuple] at hdec; exact hdec.symm
      simp only [hact, Option.map_some, Option.elim, Bool.not_true, Bool.false_and, Bool.or_false, hveq]
  · -- `wire_dlogtime`
    let K := T + R; have hRel : ∀ (sg sh : Fin φ.formSize), InDlogtimePredGe2 (k := K + K) (fun _ args =>
        compiledWireRel (genNodeAt φ sg.val sg.isLt) (fun j : Fin R => args ⟨T + j.val, by omega⟩)
          sh.val (fun j : Fin R => args ⟨K + T + j.val, by omega⟩)) := fun sg sh => by
      unfold compiledWireRel
      cases (genNodeAt φ sg.val sg.isLt).op with
      | input _ | eq _ _ | lt _ _ | bit _ _ | const _ => exact hConstB false
      | not c | ex c | all c | maj _ c | modQ _ c =>
          exact (hConstB (decide (sh.val = c))).and
            (hVarsEq T (K + T) (by omega) (by omega) (genNodeAt φ sg.val sg.isLt).arity)
      | and c₁ c₂ | or c₁ c₂ =>
          exact (hConstB (decide (sh.val = c₁) || decide (sh.val = c₂))).and
            (hVarsEq T (K + T) (by omega) (by omega) (genNodeAt φ sg.val sg.isLt).arity)
    have hAll := hFinAny _ (fun sg : Fin φ.formSize => hFinAny _ (fun sh : Fin φ.formSize =>
      (hIsNode (K := K + K) 0 (by omega) sg).and ((hIsNode (K := K + K) K (by omega) sh).and (hRel sg sh))))
    refine hAll.ofEq (fun n hn args => ?_)
    unfold directConnWire splitPairArgs compileGenCircuit; simp only [hn, ↓reduceDIte]
    let g := encodeTuple (fun i : Fin K => args ⟨0 + i.val, by have := i.isLt; omega⟩)
    let h := encodeTuple (fun i : Fin K => args ⟨K + i.val, by have := i.isLt; omega⟩)
    have hselG := hActSel hn 0 (by omega) args; have hselH := hActSel hn K (by omega) args
    have hpull : ∀ sg : Fin φ.formSize,
        finAnyBool (fun sh =>
          (finAllBool (fun t : Fin T => decide ((args ⟨0 + t.val, by omega⟩).val =
            if bitPred sg.val t.val then 1 else 0)) &&
           finAllBool (fun j : Fin R => if (genNodeAt φ sg.val sg.isLt).arity ≤ j.val then
            decide ((args ⟨0 + T + j.val, by omega⟩).val = 0) else true)) &&
          ((finAllBool (fun t : Fin T => decide ((args ⟨K + t.val, by omega⟩).val =
            if bitPred sh.val t.val then 1 else 0)) &&
           finAllBool (fun j : Fin R => if (genNodeAt φ sh.val sh.isLt).arity ≤ j.val then
            decide ((args ⟨K + T + j.val, by omega⟩).val = 0) else true)) &&
           compiledWireRel (genNodeAt φ sg.val sg.isLt) (fun j : Fin R => args ⟨T + j.val, by omega⟩)
             sh.val (fun j : Fin R => args ⟨K + T + j.val, by omega⟩))) =
        ((finAllBool (fun t : Fin T => decide ((args ⟨0 + t.val, by omega⟩).val =
          if bitPred sg.val t.val then 1 else 0)) &&
         finAllBool (fun j : Fin R => if (genNodeAt φ sg.val sg.isLt).arity ≤ j.val then
          decide ((args ⟨0 + T + j.val, by omega⟩).val = 0) else true)) &&
        ((compileGenActive φ n h).map Prod.fst).elim false (fun sh =>
          compiledWireRel (genNodeAt φ sg.val sg.isLt) (fun j : Fin R => args ⟨T + j.val, by omega⟩)
            sh.val (fun j : Fin R => args ⟨K + T + j.val, by omega⟩))) := fun sg => by
      have hin := finAny_unique_opt ((compileGenActive φ n h).map Prod.fst) _
        (fun sh => compiledWireRel (genNodeAt φ sg.val sg.isLt) (fun j : Fin R => args ⟨T + j.val, by omega⟩)
          sh.val (fun j : Fin R => args ⟨K + T + j.val, by omega⟩)) hselH
      cases hb : (finAllBool (fun t : Fin T => decide ((args ⟨0 + t.val, by omega⟩).val =
          if bitPred sg.val t.val then 1 else 0)) &&
          finAllBool (fun j : Fin R => if (genNodeAt φ sg.val sg.isLt).arity ≤ j.val then
            decide ((args ⟨0 + T + j.val, by omega⟩).val = 0) else true))
      · exact (congrArg finAnyBool (funext fun _ => Bool.false_and _)).trans (finAnyBool_const_false _)
      · exact (congrArg finAnyBool (funext fun _ => Bool.true_and _)).trans hin
    rw [congrArg finAnyBool (funext hpull),
      finAny_unique_opt ((compileGenActive φ n g).map Prod.fst) _ _ hselG]
    have hgEq : encodeTuple (fun i : Fin K => args ⟨i.val, by have := i.isLt; omega⟩) = g := by
      congr 1; funext i; congr 1; exact Fin.ext (Nat.zero_add i.val).symm
    rw [hgEq]; have hcg : compileGenActive φ n g = none ∨ ∃ sg vg, compileGenActive φ n g = some (sg, vg) := by
      cases compileGenActive φ n g with | none => exact Or.inl rfl | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
    rcases hcg with hag | ⟨sg, vg, hag⟩
    · rw [hag]; simp [Option.elim]
    · have hvG : vg = (fun j : Fin R => args ⟨T + j.val, by omega⟩) := by
        rcases (compileGenActive_eq_some_iff φ hn g sg vg).mp hag with ⟨heq, _⟩
        have hdec := (decodeTuple_compileGateIdx φ hn sg.val vg).2
        rw [← heq] at hdec; simp only [g, decodeTuple_encodeTuple] at hdec
        rw [← hdec]; funext j; congr 1; exact Fin.ext (Nat.zero_add _)
      have hch : compileGenActive φ n h = none ∨ ∃ sh vh, compileGenActive φ n h = some (sh, vh) := by
        cases compileGenActive φ n h with | none => exact Or.inl rfl | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
      rcases hch with hah | ⟨sh, vh, hah⟩
      · rw [hag, hah]; simp [Option.elim]
      · have hvH : vh = (fun j : Fin R => args ⟨K + T + j.val, by omega⟩) := by
          rcases (compileGenActive_eq_some_iff φ hn h sh vh).mp hah with ⟨heq, _⟩
          have hdec := (decodeTuple_compileGateIdx φ hn sh.val vh).2
          rw [← heq] at hdec; simp only [h, decodeTuple_encodeTuple] at hdec
          rw [← hdec]; funext j; congr 1; exact Fin.ext (Nat.add_assoc K T j.val).symm
        rw [hag, hah]; simp [Option.elim, hvG, hvH]
  · -- `input_dlogtime`
    let K := T + R; have hNodeInp : ∀ s : Fin φ.formSize, InDlogtimePredGe2 (k := K + 1) (fun _ args =>
        match (genNodeAt φ s.val s.isLt).op with
        | .input x => if hx : x < R then decide (args ⟨T + x, by omega⟩ = args ⟨K, Nat.lt_succ_self K⟩)
            else decide ((args ⟨K, Nat.lt_succ_self K⟩).val = 0)
        | _ => decide ((args ⟨K, Nat.lt_succ_self K⟩).val = 0)) := fun s => by
      cases (genNodeAt φ s.val s.isLt).op with
      | input x =>
          by_cases hx : x < R
          · simp only [hx, ↓reduceDIte]
            exact (eqPred_inDlogtime (k := K + 1) ⟨T + x, by omega⟩ ⟨K, Nat.lt_succ_self K⟩).toGe2
          · simp only [hx, ↓reduceDIte]; exact (constEq_inDlogtime (k := K + 1) ⟨K, Nat.lt_succ_self K⟩ 0).toGe2
      | _ => exact (constEq_inDlogtime (k := K + 1) ⟨K, Nat.lt_succ_self K⟩ 0).toGe2
    have hAnyAct := hFinAny _ (fun s => hIsNode (K := K + 1) 0 (by omega) s)
    have hAnyI := hFinAny _ (fun s => (hIsNode (K := K + 1) 0 (by omega) s).and (hNodeInp s))
    have hIdx0 : InDlogtimePredGe2 (k := K + 1) (fun _ args => decide ((args ⟨K, Nat.lt_succ_self K⟩).val = 0)) :=
      (constEq_inDlogtime (k := K + 1) ⟨K, Nat.lt_succ_self K⟩ 0).toGe2
    refine (hAnyI.or (hAnyAct.not.and hIdx0)).ofEq (fun n hn args => ?_)
    unfold directConnInput compileGenCircuit; simp only [hn, ↓reduceDIte]
    let g := encodeTuple (fun i : Fin K => args ⟨0 + i.val, by have := i.isLt; omega⟩)
    have hsel := hActSel hn 0 (by omega) args
    have h1 := finAny_unique_opt ((compileGenActive φ n g).map Prod.fst) _ (fun _ => true) hsel
    have h2 := finAny_unique_opt ((compileGenActive φ n g).map Prod.fst) _ (fun s =>
      match (genNodeAt φ s.val s.isLt).op with
      | .input x => if hx : x < R then decide (args ⟨T + x, by omega⟩ = args ⟨K, Nat.lt_succ_self K⟩)
          else decide ((args ⟨K, Nat.lt_succ_self K⟩).val = 0)
      | _ => decide ((args ⟨K, Nat.lt_succ_self K⟩).val = 0)) hsel
    have h1' : finAnyBool (fun s => finAllBool (fun t : Fin T => decide ((args ⟨0 + t.val, by omega⟩).val =
        if bitPred s.val t.val then 1 else 0)) && finAllBool (fun j : Fin R =>
        if (genNodeAt φ s.val s.isLt).arity ≤ j.val then decide ((args ⟨0 + T + j.val, by omega⟩).val = 0)
        else true)) = ((compileGenActive φ n g).map Prod.fst).elim false (fun _ => true) := by
      simpa [Bool.and_true] using h1
    have hgEq : encodeTuple (fun i : Fin K => args ⟨i.val, by have := i.isLt; omega⟩) = g := by
      congr 1; funext i; congr 1; exact Fin.ext (Nat.zero_add i.val).symm
    have hEq0 : ∀ a : Fin n, decide ((⟨0, by omega⟩ : Fin n) = a) = decide (a.val = 0) := fun a => by
      by_cases h : a.val = 0
      · have ha : (⟨0, by omega⟩ : Fin n) = a := Fin.ext h.symm; simp [h, ha]
      · have ha : (⟨0, by omega⟩ : Fin n) ≠ a := fun heq => h (congrArg Fin.val heq).symm; simp [h, ha]
    rw [h2, h1', hgEq]
    have hcases : compileGenActive φ n g = none ∨ ∃ s vars, compileGenActive φ n g = some (s, vars) := by
      cases compileGenActive φ n g with | none => exact Or.inl rfl | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
    rcases hcases with hact | ⟨s, vars, hact⟩
    · simp only [hact, Option.map_none, Option.elim, Bool.false_or, Bool.not_false, Bool.true_and, hEq0]; rfl
    · have hveq : vars = (fun j : Fin R => args ⟨T + j.val, by omega⟩) := by
        rcases (compileGenActive_eq_some_iff φ hn g s vars).mp hact with ⟨heq, _⟩
        have hdec := (decodeTuple_compileGateIdx φ hn s.val vars).2
        rw [← heq] at hdec; simp only [g, decodeTuple_encodeTuple] at hdec
        rw [← hdec]; funext j; congr 1; exact Fin.ext (Nat.zero_add _)
      simp only [hact, Option.map_some, Option.elim, Bool.not_true, Bool.false_and, Bool.or_false, hveq]
      cases (genNodeAt φ s.val s.isLt).op with
      | input x => by_cases hx : x < R <;> simp [hx, hEq0, K, T, R]
      | _ => simp [hEq0, K, T, R]

/-! ## Section 4: Logic-to-Circuit Inclusions (`FO[<, Bit] ⊆ AC⁰`, `FOM ⊆ TC⁰`, `FO + MOD_m ⊆ AC⁰[m]`) -/
private theorem genNodeOp_shift_noMaj {m : Nat} {op : GenNodeOp m} {d : Nat}
    (h : ∀ r c, op ≠ .maj r c) : ∀ r c, op.shift d ≠ .maj r c := by
  cases op with | maj r c => exact absurd rfl (h r c) | _ => intro r c; simp [GenNodeOp.shift]
private theorem genNodeOp_shift_noModQ {m : Nat} {op : GenNodeOp m} {d : Nat}
    (h : ∀ r c, op ≠ .modQ r c) : ∀ r c, op.shift d ≠ .modQ r c := by
  cases op with | modQ r c => exact absurd rfl (h r c) | _ => intro r c; simp [GenNodeOp.shift]
/-- Every node produced by `genNodeAt φ.toGen` for `φ : FOForm k` avoids `.maj` and `.modQ`. -/
theorem genNodeAt_FO_isAC0 : ∀ {k : Nat} (φ : FOForm k) (idx : Nat) (h : idx < φ.toGen.formSize),
    ∀ (r c : Nat), (genNodeAt φ.toGen idx h).op ≠ .maj r c ∧ (genNodeAt φ.toGen idx h).op ≠ .modQ r c := by
  intro k φ; induction φ with
  | input _ | eq _ _ | lt _ _ | bit _ _ | const _ => intro _ _ _ _; simp [FOForm.toGen, genNodeAt]
  | not φ ih | ex φ ih | all φ ih =>
      intro idx h r c; cases idx with
      | zero => simp [FOForm.toGen, genNodeAt]
      | succ idx =>
          have hi := ih idx (by simp [FOForm.toGen, GenForm.formSize] at h; omega)
          exact ⟨genNodeOp_shift_noMaj (fun r' c' => (hi r' c').1) r c,
            genNodeOp_shift_noModQ (fun r' c' => (hi r' c').2) r c⟩
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      intro idx h r c; cases idx with
      | zero => simp [FOForm.toGen, genNodeAt]
      | succ idx =>
          simp only [FOForm.toGen, genNodeAt]; by_cases h1 : idx < φ.toGen.formSize
          · simp only [h1, ↓reduceDIte]; have hi := ih1 idx h1
            exact ⟨genNodeOp_shift_noMaj (fun r' c' => (hi r' c').1) r c,
              genNodeOp_shift_noModQ (fun r' c' => (hi r' c').2) r c⟩
          · simp only [h1, ↓reduceDIte]
            have hi := ih2 (idx - φ.toGen.formSize) (by simp [FOForm.toGen, GenForm.formSize] at h; omega)
            exact ⟨genNodeOp_shift_noMaj (fun r' c' => (hi r' c').1) r c,
              genNodeOp_shift_noModQ (fun r' c' => (hi r' c').2) r c⟩
/-- Every node produced by `genNodeAt φ.toGen` for `φ : FOMForm k` avoids `.modQ`. -/
theorem genNodeAt_FOM_isTC0 : ∀ {k : Nat} (φ : FOMForm k) (idx : Nat) (h : idx < φ.toGen.formSize),
    ∀ (r c : Nat), (genNodeAt φ.toGen idx h).op ≠ .modQ r c := by
  intro k φ; induction φ with
  | input _ | eq _ _ | lt _ _ | bit _ _ | const _ => intro _ _ _ _; simp [FOMForm.toGen, genNodeAt]
  | not φ ih | ex φ ih | all φ ih | maj _ φ ih =>
      intro idx h r c; cases idx with
      | zero => simp [FOMForm.toGen, genNodeAt]
      | succ idx =>
          exact genNodeOp_shift_noModQ (ih idx (by simp [FOMForm.toGen, GenForm.formSize] at h; omega)) r c
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      intro idx h r c; cases idx with
      | zero => simp [FOMForm.toGen, genNodeAt]
      | succ idx =>
          simp only [FOMForm.toGen, genNodeAt]; by_cases h1 : idx < φ.toGen.formSize
          · simp only [h1, ↓reduceDIte]; exact genNodeOp_shift_noModQ (ih1 idx h1) r c
          · simp only [h1, ↓reduceDIte]
            exact genNodeOp_shift_noModQ (ih2 _ (by simp [FOMForm.toGen, GenForm.formSize] at h; omega)) r c
/-- Every node produced by `genNodeAt φ.toGen` for `φ : FOModForm m k` avoids `.maj`. -/
theorem genNodeAt_FOMod_isAC0Mod {m : Nat} : ∀ {k : Nat} (φ : FOModForm m k) (idx : Nat)
    (h : idx < φ.toGen.formSize), ∀ (r c : Nat), (genNodeAt φ.toGen idx h).op ≠ .maj r c := by
  intro k φ; induction φ with
  | input _ | eq _ _ | lt _ _ | bit _ _ | const _ => intro _ _ _ _; simp [FOModForm.toGen, genNodeAt]
  | not φ ih | ex φ ih | all φ ih | modQ _ φ ih =>
      intro idx h r c; cases idx with
      | zero => simp [FOModForm.toGen, genNodeAt]
      | succ idx =>
          exact genNodeOp_shift_noMaj (ih idx (by simp [FOModForm.toGen, GenForm.formSize] at h; omega)) r c
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      intro idx h r c; cases idx with
      | zero => simp [FOModForm.toGen, genNodeAt]
      | succ idx =>
          simp only [FOModForm.toGen, genNodeAt]; by_cases h1 : idx < φ.toGen.formSize
          · simp only [h1, ↓reduceDIte]; exact genNodeOp_shift_noMaj (ih1 idx h1) r c
          · simp only [h1, ↓reduceDIte]
            exact genNodeOp_shift_noMaj (ih2 _ (by simp [FOModForm.toGen, GenForm.formSize] at h; omega)) r c
/-- **Logic-to-Circuit Compiler Theorem 1 (`FO[<, Bit] ⊆ DLOGTIME-uniform AC⁰`):**
Every `FO[<, Bit]`-definable word language is decided by a `DLOGTIME`-uniform `AC⁰` circuit
family of constant depth `φ.depth` and polynomial size `n ^ (bitLen φ.formSize + φ.qrank)`. -/
theorem foBit_subset_dlogtimeAC0 {L : WordLang} (h : InFOBit L) : InDlogtimeAC0 L := by
  rcases h with ⟨φ, hφ⟩; refine ⟨φ.toGen.depth, bitLen φ.toGen.formSize + φ.toGen.qrank,
    fun n hn => compileGenCircuit φ.toGen n hn, compileGenCircuit_uniform φ.toGen, ?_, ?_⟩
  · intro n hn g; unfold compileGenCircuit; dsimp only
    cases compileGenActive φ.toGen n g with
    | none => trivial
    | some p =>
        rcases p with ⟨s, vars⟩; dsimp only; unfold compiledGateKind; have hno := genNodeAt_FO_isAC0 φ s.val s.isLt
        cases hop : (genNodeAt φ.toGen s.val s.isLt).op with
        | maj r c => exact absurd hop (hno r c).1
        | modQ r c => exact absurd hop (hno r c).2
        | eq x y =>
            dsimp only; by_cases h1 : x < φ.toGen.qrank ∧ y < φ.toGen.qrank
            · simp only [h1]; by_cases h2 : vars ⟨x, h1.1⟩ = vars ⟨y, h1.2⟩ <;> simp [h2]
            · simp [h1]
        | lt x y =>
            dsimp only; by_cases h1 : x < φ.toGen.qrank ∧ y < φ.toGen.qrank
            · simp only [h1]; by_cases h2 : (vars ⟨x, h1.1⟩).val < (vars ⟨y, h1.2⟩).val <;> simp [h2]
            · simp [h1]
        | bit x y =>
            dsimp only; by_cases h1 : x < φ.toGen.qrank ∧ y < φ.toGen.qrank
            · simp only [h1]; cases h2 : bitPred (vars ⟨x, h1.1⟩).val (vars ⟨y, h1.2⟩).val <;> simp [h2]
            · simp [h1]
        | const b => cases b <;> trivial
        | _ => trivial
  · intro n hn w; rw [compileGenCircuit_eval, evalGen_toGen_FO]; exact hφ n hn w
/-- **Logic-to-Circuit Compiler Theorem 2 (`FOM ⊆ DLOGTIME-uniform TC⁰`):**
Every `FOM`-definable word language is decided by a `DLOGTIME`-uniform `TC⁰` circuit family. -/
theorem foM_subset_dlogtimeTC0 {L : WordLang} (h : InFOM L) : InDlogtimeTC0 L := by
  rcases h with ⟨φ, hφ⟩; refine ⟨φ.toGen.depth, bitLen φ.toGen.formSize + φ.toGen.qrank,
    fun n hn => compileGenCircuit φ.toGen n hn, compileGenCircuit_uniform φ.toGen, ?_, ?_⟩
  · intro n hn g; unfold compileGenCircuit; dsimp only
    cases compileGenActive φ.toGen n g with
    | none => trivial
    | some p =>
        rcases p with ⟨s, vars⟩; dsimp only; unfold compiledGateKind; have hno := genNodeAt_FOM_isTC0 φ s.val s.isLt
        cases hop : (genNodeAt φ.toGen s.val s.isLt).op with
        | modQ r c => exact absurd hop (hno r c)
        | eq x y =>
            dsimp only; by_cases h1 : x < φ.toGen.qrank ∧ y < φ.toGen.qrank
            · simp only [h1]; by_cases h2 : vars ⟨x, h1.1⟩ = vars ⟨y, h1.2⟩ <;> simp [h2]
            · simp [h1]
        | lt x y =>
            dsimp only; by_cases h1 : x < φ.toGen.qrank ∧ y < φ.toGen.qrank
            · simp only [h1]; by_cases h2 : (vars ⟨x, h1.1⟩).val < (vars ⟨y, h1.2⟩).val <;> simp [h2]
            · simp [h1]
        | bit x y =>
            dsimp only; by_cases h1 : x < φ.toGen.qrank ∧ y < φ.toGen.qrank
            · simp only [h1]; cases h2 : bitPred (vars ⟨x, h1.1⟩).val (vars ⟨y, h1.2⟩).val <;> simp [h2]
            · simp [h1]
        | const b => cases b <;> trivial
        | _ => trivial
  · intro n hn w; rw [compileGenCircuit_eval, evalGen_toGen_FOM]; exact hφ n hn w
/-- **Logic-to-Circuit Compiler Theorem 3 (`FO + MOD_m ⊆ DLOGTIME-uniform AC⁰[m]`):**
Every `FO + MOD_m`-definable word language is decided by a `DLOGTIME`-uniform `AC⁰[m]` family. -/
theorem foMod_subset_dlogtimeAC0Mod {m : Nat} {L : WordLang} (h : InFOMod m L) : InDlogtimeAC0Mod m L := by
  rcases h with ⟨φ, hφ⟩; refine ⟨φ.toGen.depth, bitLen φ.toGen.formSize + φ.toGen.qrank,
    fun n hn => compileGenCircuit φ.toGen n hn, compileGenCircuit_uniform φ.toGen, ?_, ?_⟩
  · intro n hn g; unfold compileGenCircuit; dsimp only
    cases compileGenActive φ.toGen n g with
    | none => trivial
    | some p =>
        rcases p with ⟨s, vars⟩; dsimp only; unfold compiledGateKind
        have hno := genNodeAt_FOMod_isAC0Mod φ s.val s.isLt
        cases hop : (genNodeAt φ.toGen s.val s.isLt).op with
        | maj r c => exact absurd hop (hno r c)
        | eq x y =>
            dsimp only; by_cases h1 : x < φ.toGen.qrank ∧ y < φ.toGen.qrank
            · simp only [h1]; by_cases h2 : vars ⟨x, h1.1⟩ = vars ⟨y, h1.2⟩ <;> simp [h2]
            · simp [h1]
        | lt x y =>
            dsimp only; by_cases h1 : x < φ.toGen.qrank ∧ y < φ.toGen.qrank
            · simp only [h1]; by_cases h2 : (vars ⟨x, h1.1⟩).val < (vars ⟨y, h1.2⟩).val <;> simp [h2]
            · simp [h1]
        | bit x y =>
            dsimp only; by_cases h1 : x < φ.toGen.qrank ∧ y < φ.toGen.qrank
            · simp only [h1]; cases h2 : bitPred (vars ⟨x, h1.1⟩).val (vars ⟨y, h1.2⟩).val <;> simp [h2]
            · simp [h1]
        | const b => cases b <;> trivial
        | _ => simp
  · intro n hn w; rw [compileGenCircuit_eval, evalGen_toGen_FOMod]; exact hφ n hn w

end PNP.BIS90FirstOrderBitLogicCore
