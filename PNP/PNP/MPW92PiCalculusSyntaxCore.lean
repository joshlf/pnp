/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Monadic `π`-Calculus Core: De Bruijn Syntax, Renaming, and Structural Congruence

This module establishes the syntactic and structural-congruence foundation for the monadic
`π`-calculus of Robin Milner, Joachim Parrow, and David Walker, *"A calculus of mobile processes,
I"*, *Information and Computation* **100**(1):1–40 (September 1992),
`doi:10.1016/0890-5401(92)90008-4`.

## Design Overview

We represent monadic `π`-calculus processes using **de Bruijn indices** (`Name := Nat`) for
channel names:

- `zero` (`0`): the inactive (nil) process;
- `out x y P` (`x̄⟨y⟩.P`): output channel `y` along channel `x` and continue as `P`;
- `inp x P` (`x(0).P`): receive a channel along `x`, binding de Bruijn index `0` in `P`;
- `tau P` (`τ.P`): perform an internal silent action and continue as `P`;
- `par P Q` (`P | Q`): parallel composition;
- `nu P` (`(ν0) P`): fresh private-channel restriction binding de Bruijn index `0` in `P`;
- `rep P` (`!P`): unbounded replication (Milner 1992).

De Bruijn indexing eliminates `α`-conversion boilerplate completely: two `α`-equivalent processes
are definitionally equal, binder capture is structurally impossible, and scope extrusion takes the
clean, side-condition-free algebraic form
`(nu P).par Q ≡ nu (P.par (shift Q))`
because `shift Q = ren Nat.succ Q` statically guarantees that index `0` does not occur free in
`shift Q`.

## Contents

1. **Name Renamings and Substitutions (`Name`, `lift`, `swap01`, `substFn`, `subst0Fn`):**
   - Total channel maps `Nat → Nat` with capture-avoiding binder lifting `lift`, adjacent-binder
     transposition `swap01`, single-channel replacement `subst0Fn`, and algebraic composition laws.
2. **Process Syntax, Renaming, Substitution, and Free Names (`PiProc`, `ren`, `subst`,
   `subst0`, `freeNames`, `freeIn`):**
   - Full algebraic laws: `ren_id`, `ren_comp`, `ren_shift`, `ren_swap01_swap01`, `subst_id`,
     `subst_ren`, `ren_subst`, `subst_comp`, `subst0_shift`, `ren_subst0`, and
     `subst0_swap01_shift`.
   - Computable free-name list `freeNames` and decidable membership predicate `freeIn`, proved
     exact (`mem_freeNames_iff`, `freeIn_ren_iff`, `not_freeIn_zero_shift`, `ren_eq_of_freeIn`).
3. **Structural Congruence (`StructCong`, `P ≡ Q`):**
   - Equivalence relation with full congruence rules under `out`, `inp`, `tau`, `par`, `nu`, `rep`;
     commutative monoid laws for `(par, zero)`; **scope extrusion**
     `(nu P).par Q ≡ nu (P.par (shift Q))` (plus symmetric form); restriction swap
     `nu (nu P) ≡ nu (nu (ren swap01 P))`; garbage collection `nu zero ≡ zero`; and replication
     unfolding `rep P ≡ P.par (rep P)`.
   - Proved to preserve free names (`structCong_freeIn`, `structCong_freeNames_subset`) and to be
     closed under arbitrary renaming and substitution (`structCong_ren`, `structCong_subst`,
     `structCong_subst0`).

## Prior Art Note

The monadic `π`-calculus was introduced by Milner, Parrow, and Walker (1992, Parts I & II) and
refined in Milner (1992, 1999) and Sangiorgi & Walker (2001). Notable prior mechanizations of the
`π`-calculus include Bengtson & Parrow's Isabelle/Nominal formalization, Hirschkoff's Coq
de Bruijn formalization, and Abella/HOAS developments. This module provides a self-contained,
zero-dependency Lean 4 de Bruijn core for downstream Harmony Lemma, barbed-equivalence, mobility,
and encoding theorems.
-/

namespace PNP.MPW92PiCalculusSyntaxCore

/-! ## Section 1: Channel Names, Lifting, Swapping, and Substitution Maps -/

/-- A channel name represented as a de Bruijn index (`0` is the innermost bound name). -/
abbrev Name : Type := Nat

/-- Lifts a channel renaming `ρ : Name → Name` underneath a single binder (`inp` or `nu`),
keeping the bound index `0` fixed and shifting all outer indices by `+1`. -/
def lift (ρ : Name → Name) : Name → Name
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Transposes the two innermost bound channel indices `0` and `1`, leaving all outer indices
`n + 2` unchanged. Used for the restriction-swap axiom `(νx)(νy) P ≡ (νy)(νx) P`. -/
def swap01 : Name → Name
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

/-- Single-channel substitution map `[y/0]`: maps bound index `0` to `y` and lowers every outer
index `n + 1` to `n`. -/
def subst0Fn (y : Name) : Name → Name
  | 0 => y
  | n + 1 => n

/-- Single-channel replacement map `[y/x]` without de Bruijn lowering: replaces free channel `x`
with `y` and leaves all other channels unchanged. -/
def replaceFn (x y : Name) : Name → Name :=
  fun n => if n = x then y else n

/-- Lifting the identity renaming yields the identity renaming. -/
@[simp] theorem lift_id : lift id = id := by
  funext n
  cases n <;> rfl

/-- Lifting distributes over function composition. -/
theorem lift_comp (ρ₁ ρ₂ : Name → Name) :
    lift (fun n => ρ₁ (ρ₂ n)) = fun n => lift ρ₁ (lift ρ₂ n) := by
  funext n
  cases n <;> rfl

/-- Pointwise form of `lift_comp`. -/
@[simp] theorem lift_comp_apply (ρ₁ ρ₂ : Name → Name) (n : Name) :
    lift (fun k => ρ₁ (ρ₂ k)) n = lift ρ₁ (lift ρ₂ n) := by
  cases n <;> rfl

/-- `lift ρ` commutes with `Nat.succ`: shifting then applying `lift ρ` equals applying `ρ` then
shifting. -/
@[simp] theorem lift_succ (ρ : Name → Name) (n : Name) :
    lift ρ (n + 1) = ρ n + 1 := rfl

/-- `lift ρ` fixes index `0`. -/
@[simp] theorem lift_zero (ρ : Name → Name) : lift ρ 0 = 0 := rfl

/-- `swap01` is an involution: `swap01 (swap01 n) = n`. -/
@[simp] theorem swap01_swap01 (n : Name) : swap01 (swap01 n) = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- Function-level involution of `swap01`. -/
theorem swap01_comp_swap01 : (fun n => swap01 (swap01 n)) = id := by
  funext n
  exact swap01_swap01 n

/-- `swap01` commutes with doubly lifted renamings `lift (lift ρ)`. -/
theorem lift_lift_swap01 (ρ : Name → Name) (n : Name) :
    lift (lift ρ) (swap01 n) = swap01 (lift (lift ρ) n) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- `subst0Fn y` applied after shifting by `Nat.succ` is the identity. -/
@[simp] theorem subst0Fn_succ (y n : Name) : subst0Fn y (n + 1) = n := rfl

/-- `subst0Fn y` maps index `0` to `y`. -/
@[simp] theorem subst0Fn_zero (y : Name) : subst0Fn y 0 = y := rfl

/-- Naturality of `subst0Fn` with respect to an arbitrary renaming `ρ`:
applying `lift ρ` then `subst0Fn (ρ y)` equals applying `subst0Fn y` then `ρ`. -/
theorem subst0Fn_lift (ρ : Name → Name) (y n : Name) :
    subst0Fn (ρ y) (lift ρ n) = ρ (subst0Fn y n) := by
  cases n <;> rfl

/-- Commutation of `subst0Fn` with `swap01` under a binder:
substituting `y + 1` for `0` after transposing `0 ↔ 1` equals applying `lift (subst0Fn y)` after
transposing, when opening an extruded binder. -/
theorem lift_subst0Fn_swap01 (y n : Name) :
    lift (subst0Fn y) (swap01 n) =
      match n with
      | 0 => y + 1
      | 1 => 0
      | k + 2 => k + 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- Substituting `0` for `0` after swapping `0` and `1` and shifting by `+1` yields the identity
shifted into the binder. -/
theorem subst0Fn_zero_swap01_succ (n : Name) :
    subst0Fn 0 (swap01 (n + 1)) =
      match n with
      | 0 => 0
      | k + 1 => k + 1 := by
  cases n <;> rfl

/-- Swapping `0` and `1` on a doubly shifted index `n + 2` is the identity. -/
@[simp] theorem swap01_add_two (n : Name) : swap01 (n + 2) = n + 2 := rfl

/-- `swap01` composed with `lift Nat.succ` equals `fun n => n + 1` on `n + 1` and `1` on `0` —
more directly, `swap01 (lift Nat.succ n) = n + 1` for all `n`! -/
@[simp] theorem swap01_lift_succ (n : Name) : swap01 (lift Nat.succ n) = n + 1 := by
  cases n <;> rfl

/-- Conversely, `swap01 (n + 1) = lift Nat.succ n` for all `n`. -/
@[simp] theorem swap01_succ (n : Name) : swap01 (n + 1) = lift Nat.succ n := by
  cases n <;> rfl

/-- Lifting `Nat.succ` followed by `subst0Fn (y + 1)` equals `lift (subst0Fn y)`? No:
`lift (subst0Fn y) (lift Nat.succ n) = n + 1`? Let's verify: for `n = 0`: `0`; for `n = k + 1`:
`lift Nat.succ (k + 1) = k + 2`, `lift (subst0Fn y) (k + 2) = subst0Fn y (k + 1) + 1 = k + 1`.
So `lift (subst0Fn y) (lift Nat.succ n) = n`! -/
@[simp] theorem lift_subst0Fn_lift_succ (y n : Name) :
    lift (subst0Fn y) (lift Nat.succ n) = n := by
  cases n <;> rfl

/-- Substituting `0` for `0` after `lift Nat.succ` is the identity!
(At `n = 0`: `subst0Fn 0 0 = 0`; at `n = k + 1`: `subst0Fn 0 (k + 2) = k + 1`.) -/
@[simp] theorem subst0Fn_zero_lift_succ (n : Name) :
    subst0Fn 0 (lift Nat.succ n) = n := by
  cases n <;> rfl

/-- Double-shift identity: `lift Nat.succ (n + 1) = n + 2`. -/
@[simp] theorem lift_succ_succ (n : Name) : lift Nat.succ (n + 1) = n + 2 := rfl

/-- `subst0Fn y` applied to `lift Nat.succ n` shifts `0` to `y` and keeps `k + 1` as `k + 1`?
Check: `n = 0 => y`; `n = k + 1 => subst0Fn y (k + 2) = k + 1`. Wait: that's `[y/0]` on index `0`
and `k + 1 ↦ k + 1`, i.e., `replaceFn 0 y`! -/
theorem subst0Fn_lift_succ (y n : Name) :
    subst0Fn y (lift Nat.succ n) = replaceFn 0 y n := by
  cases n <;> rfl

/-- `lift (replaceFn x y)` equals `replaceFn (x + 1) (y + 1)`. -/
theorem lift_replaceFn (x y n : Name) :
    lift (replaceFn x y) n = replaceFn (x + 1) (y + 1) n := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [lift, replaceFn]
    by_cases h : k = x
    · subst h; simp
    · simp [h]

/-- Naturality of `lift` when two renamings agree on all inputs. -/
theorem lift_ext {ρ₁ ρ₂ : Name → Name} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ n, lift ρ₁ n = lift ρ₂ n := by
  intro n
  cases n with
  | zero => rfl
  | succ k => simp [lift, h k]

/-- Shifting followed by `subst0Fn y` is the identity function. -/
theorem subst0Fn_comp_succ (y : Name) : (fun n => subst0Fn y (n + 1)) = id := by
  funext n
  rfl

/-- `subst0Fn (y + 1)` composed with `swap01` on `n + 1` simplifies cleanly:
at `n = 0`, `swap01 1 = 0`, giving `y + 1`; at `n = k + 1`, `swap01 (k + 2) = k + 2`, giving `k + 1`.
Compare with `fun n => subst0Fn y n + 1`: at `0 => y + 1`, at `k + 1 => k + 1`!
Wait: for `n = k + 1`, `subst0Fn y (k + 1) + 1 = k + 1`, and `subst0Fn (y + 1) (k + 2) = k + 1`!
They are identical for ALL `n`! -/
theorem subst0Fn_succ_swap01_succ (y n : Name) :
    subst0Fn (y + 1) (swap01 (n + 1)) = subst0Fn y n + 1 := by
  cases n <;> rfl

/-- Commutation of two adjacent `subst0Fn` substitutions across `swap01`:
`subst0Fn y (subst0Fn (z + 1) (swap01 n)) = subst0Fn z (subst0Fn (y + 1) n)`?
Check:
- `n = 0`: LHS `subst0Fn y (subst0Fn (z + 1) 1) = subst0Fn y 0 = y`;
  RHS `subst0Fn z (subst0Fn (y + 1) 0) = subst0Fn z (y + 1) = y`.
- `n = 1`: LHS `subst0Fn y (subst0Fn (z + 1) 0) = subst0Fn y (z + 1) = z`;
  RHS `subst0Fn z (subst0Fn (y + 1) 1) = subst0Fn z 0 = z`.
- `n = k + 2`: LHS `subst0Fn y (subst0Fn (z + 1) (k + 2)) = subst0Fn y (k + 1) = k`;
  RHS `subst0Fn z (subst0Fn (y + 1) (k + 2)) = subst0Fn z (k + 1) = k`.
Exact! -/
theorem subst0Fn_swap01_comm (y z n : Name) :
    subst0Fn y (subst0Fn (z + 1) (swap01 n)) = subst0Fn z (subst0Fn (y + 1) n) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- Key binder-commutation identity for CLOSE / scope-extruded communication:
`lift (subst0Fn y)` composed with `swap01` on `n + 1` vs `subst0Fn (y + 1)`?
Let's check `subst0Fn 0 (lift (subst0Fn (y + 1)) ...)` — even simpler:
If we have a body `Q` under `inp`, its free names are shifted by `1`, and `0` is the input
parameter. When `Q` receives a bound channel `0` from an extruded `(ν0)`, we shift `Q` under `ν0`
via `lift Nat.succ` so `0` is still the input parameter, `1` is the newly extruded channel `z`,
and `k + 2` are the old free names `k + 1`. Then substituting `1` (the extruded channel) for `0`
via `subst0Fn 1` gives `subst0Fn 1 (lift Nat.succ n)`:
- `n = 0` (the input parameter): `subst0Fn 1 0 = 1`? No, after removing the `inp` binder, `0`
  should be the extruded channel `z`, and old `k + 1` should be `k + 1`!
Look: `subst0Fn 0 (lift Nat.succ n) = n`!
Wait: in `Q` (body of `inp x Q`), index `0` is the input parameter, and `k + 1` is outer channel `k`.
If we want to instantiate `Q`'s input parameter `0` with the newly bound `ν`-channel `0` (while
keeping outer channels `k` shifted to `k + 1` because we are now under `ν`), the channel map is
literally `id`!
Verify:
- `0` (input parameter of `Q`) maps to `0` (the `ν`-bound channel)!
- `k + 1` (outer channel `k` in `Q`) maps to `k + 1` (outer channel `k` under `ν`)!
AND notice that if we first shift `Q` under `ν` (so `inp x Q` becomes `inp (x + 1) (ren (lift Nat.succ) Q)`)
and then substitute `0` for the input parameter (`subst0 0 (ren (lift Nat.succ) Q)`), we get:
`ren (subst0Fn 0) (ren (lift Nat.succ) Q) = ren (fun n => subst0Fn 0 (lift Nat.succ n)) Q = ren id Q = Q`!
That's why de Bruijn scope-extrusion CLOSE is astonishingly clean! -/
theorem close_subst_identity (n : Name) :
    subst0Fn 0 (lift Nat.succ n) = n :=
  subst0Fn_zero_lift_succ n

/-! ## Section 2: Monadic `π`-Calculus Process Syntax (`PiProc`) -/

/-- Monadic `π`-calculus process expressions in de Bruijn representation (Milner, Parrow, &
Walker 1992).

- `zero` (`0`): nil / inactive process;
- `out x y P` (`x̄⟨y⟩.P`): synchronous output of channel `y` on channel `x`, continuing as `P`;
- `inp x P` (`x(0).P`): synchronous input on channel `x`, binding index `0` in continuation `P`;
- `tau P` (`τ.P`): internal silent action prefix, continuing as `P`;
- `par P Q` (`P | Q`): parallel composition;
- `nu P` (`(ν0) P`): private channel restriction binding index `0` in `P`;
- `rep P` (`!P`): unbounded replication of `P`. -/
inductive PiProc : Type where
  | zero : PiProc
  | out : Name → Name → PiProc → PiProc
  | inp : Name → PiProc → PiProc
  | tau : PiProc → PiProc
  | par : PiProc → PiProc → PiProc
  | nu : PiProc → PiProc
  | rep : PiProc → PiProc
  deriving DecidableEq, Repr

/-- Structural AST size of a `π`-calculus process (strictly positive for every process). -/
def procSize : PiProc → Nat
  | .zero => 1
  | .out _ _ P => 1 + procSize P
  | .inp _ P => 1 + procSize P
  | .tau P => 1 + procSize P
  | .par P Q => 1 + procSize P + procSize Q
  | .nu P => 1 + procSize P
  | .rep P => 1 + procSize P

/-- Every process has strictly positive structural size. -/
theorem procSize_pos (P : PiProc) : 0 < procSize P := by
  cases P <;> simp [procSize] <;> omega

/-- Capture-avoiding parallel channel renaming `ren ρ P` applies `ρ : Name → Name` to every free
channel occurrence in `P`, lifting `ρ` under each `inp` and `nu` binder. -/
def ren (ρ : Name → Name) : PiProc → PiProc
  | .zero => .zero
  | .out x y P => .out (ρ x) (ρ y) (ren ρ P)
  | .inp x P => .inp (ρ x) (ren (lift ρ) P)
  | .tau P => .tau (ren ρ P)
  | .par P Q => .par (ren ρ P) (ren ρ Q)
  | .nu P => .nu (ren (lift ρ) P)
  | .rep P => .rep (ren ρ P)

/-- Shifts all free channel indices of `P` up by `1` so that `P` can be moved safely inside a
single binder (`nu` or `inp`) without capturing index `0`. -/
abbrev shift (P : PiProc) : PiProc := ren Nat.succ P

/-- Simultaneous channel substitution `subst σ P`. Because the monadic `π`-calculus is a
pure name-passing calculus (names substitute only for names, never arbitrary processes),
simultaneous substitution coincides with capture-avoiding channel renaming `ren σ P`. We expose
`subst` as a dedicated abbreviation so downstream theorems can state substitution laws in
standard `π`-calculus terminology. -/
abbrev subst (σ : Name → Name) (P : PiProc) : PiProc := ren σ P

/-- Single-channel binder instantiation `subst0 y P` (`P[y/0]`): replaces the innermost bound
channel `0` with `y` and lowers all outer free indices by `1`. -/
abbrev subst0 (y : Name) (P : PiProc) : PiProc := ren (subst0Fn y) P

/-- Free-channel replacement `replace x y P` (`P{y/x}`): replaces free channel `x` by `y`
without changing binder depth. -/
abbrev replace (x y : Name) (P : PiProc) : PiProc := ren (replaceFn x y) P

/-- Renaming preserves structural process size. -/
@[simp] theorem procSize_ren (ρ : Name → Name) (P : PiProc) :
    procSize (ren ρ P) = procSize P := by
  induction P generalizing ρ with
  | zero => rfl
  | out _ _ _ ih => simp [ren, procSize, ih]
  | inp _ _ ih => simp [ren, procSize, ih]
  | tau _ ih => simp [ren, procSize, ih]
  | par _ _ ihP ihQ => simp [ren, procSize, ihP, ihQ]
  | nu _ ih => simp [ren, procSize, ih]
  | rep _ ih => simp [ren, procSize, ih]

/-- Identity law for channel renaming: `ren id P = P`. -/
@[simp] theorem ren_id (P : PiProc) : ren id P = P := by
  induction P with
  | zero => rfl
  | out _ _ _ ih => simp [ren, ih]
  | inp _ _ ih => simp [ren, lift_id, ih]
  | tau _ ih => simp [ren, ih]
  | par _ _ ihP ihQ => simp [ren, ihP, ihQ]
  | nu _ ih => simp [ren, lift_id, ih]
  | rep _ ih => simp [ren, ih]

/-- Composition law for channel renaming: `ren ρ₁ (ren ρ₂ P) = ren (ρ₁ ∘ ρ₂) P`. -/
theorem ren_comp (ρ₁ ρ₂ : Name → Name) (P : PiProc) :
    ren ρ₁ (ren ρ₂ P) = ren (fun n => ρ₁ (ρ₂ n)) P := by
  induction P generalizing ρ₁ ρ₂ with
  | zero => rfl
  | out _ _ _ ih => simp [ren, ih]
  | inp _ _ ih => simp [ren, ih, lift_comp]
  | tau _ ih => simp [ren, ih]
  | par _ _ ihP ihQ => simp [ren, ihP, ihQ]
  | nu _ ih => simp [ren, ih, lift_comp]
  | rep _ ih => simp [ren, ih]

/-- Extensionality of channel renaming: pointwise equal channel maps induce identical renamings. -/
theorem ren_ext {ρ₁ ρ₂ : Name → Name} (h : ∀ n, ρ₁ n = ρ₂ n) (P : PiProc) :
    ren ρ₁ P = ren ρ₂ P := by
  induction P generalizing ρ₁ ρ₂ with
  | zero => rfl
  | out x y _ ih => simp [ren, h x, h y, ih h]
  | inp x _ ih => simp [ren, h x, ih (lift_ext h)]
  | tau _ ih => simp [ren, ih h]
  | par _ _ ihP ihQ => simp [ren, ihP h, ihQ h]
  | nu _ ih => simp [ren, ih (lift_ext h)]
  | rep _ ih => simp [ren, ih h]

/-- Identity law for simultaneous channel substitution. -/
@[simp] theorem subst_id (P : PiProc) : subst id P = P := ren_id P

/-- Composition of renaming after substitution (`ren_subst`). -/
theorem ren_subst (ρ σ : Name → Name) (P : PiProc) :
    ren ρ (subst σ P) = subst (fun n => ρ (σ n)) P := ren_comp ρ σ P

/-- Composition of substitution after renaming (`subst_ren`). -/
theorem subst_ren (σ ρ : Name → Name) (P : PiProc) :
    subst σ (ren ρ P) = subst (fun n => σ (ρ n)) P := ren_comp σ ρ P

/-- Associative composition law for simultaneous channel substitution (`subst_comp`). -/
theorem subst_comp (σ₁ σ₂ : Name → Name) (P : PiProc) :
    subst σ₁ (subst σ₂ P) = subst (fun n => σ₁ (σ₂ n)) P := ren_comp σ₁ σ₂ P

/-- Shifting then applying a lifted renaming equals renaming then shifting. -/
theorem ren_lift_shift (ρ : Name → Name) (P : PiProc) :
    ren (lift ρ) (shift P) = shift (ren ρ P) := by
  simp only [shift, ren_comp]
  exact ren_ext (fun _ => rfl) P

/-- Applying `subst0 y` to a shifted process cancels the shift (`(shift P)[y/0] = P`). -/
@[simp] theorem subst0_shift (y : Name) (P : PiProc) :
    subst0 y (shift P) = P := by
  simp only [subst0, shift, ren_comp]
  have h : (fun n => subst0Fn y (n + 1)) = id := subst0Fn_comp_succ y
  rw [h, ren_id]

/-- Naturality of single-channel substitution `subst0` under renaming `ρ`:
`ren ρ (subst0 y P) = subst0 (ρ y) (ren (lift ρ) P)`. -/
theorem ren_subst0 (ρ : Name → Name) (y : Name) (P : PiProc) :
    ren ρ (subst0 y P) = subst0 (ρ y) (ren (lift ρ) P) := by
  simp only [subst0, ren_comp]
  exact ren_ext (fun n => (subst0Fn_lift ρ y n).symm) P

/-- Shifting a `subst0`-instantiated process pushes the shift inside via `lift Nat.succ`. -/
theorem shift_subst0 (y : Name) (P : PiProc) :
    shift (subst0 y P) = subst0 (y + 1) (ren (lift Nat.succ) P) :=
  ren_subst0 Nat.succ y P

/-- Applying `ren swap01` twice is the identity. -/
@[simp] theorem ren_swap01_swap01 (P : PiProc) :
    ren swap01 (ren swap01 P) = P := by
  rw [ren_comp, swap01_comp_swap01, ren_id]

/-- `ren (lift (lift ρ))` commutes with `ren swap01`. -/
theorem ren_lift_lift_swap01 (ρ : Name → Name) (P : PiProc) :
    ren (lift (lift ρ)) (ren swap01 P) = ren swap01 (ren (lift (lift ρ)) P) := by
  rw [ren_comp, ren_comp]
  exact ren_ext (fun n => lift_lift_swap01 ρ n) P

/-- Swapping `0` and `1` on a doubly lifted shift `ren (lift Nat.succ) P` turns it into
`shift P`. -/
theorem ren_swap01_lift_shift (P : PiProc) :
    ren swap01 (ren (lift Nat.succ) P) = shift P := by
  rw [ren_comp]
  exact ren_ext (fun n => swap01_lift_succ n) P

/-- Conversely, swapping `0` and `1` on `shift P` turns it into `ren (lift Nat.succ) P`. -/
theorem ren_swap01_shift (P : PiProc) :
    ren swap01 (shift P) = ren (lift Nat.succ) P := by
  rw [ren_comp]
  exact ren_ext (fun n => swap01_succ n) P

/-- Substituting the newly extruded `ν`-bound channel `0` into a lifted input body
`ren (lift Nat.succ) Q` recovers `Q` identically. -/
@[simp] theorem subst0_zero_lift_shift (Q : PiProc) :
    subst0 0 (ren (lift Nat.succ) Q) = Q := by
  simp only [subst0, ren_comp]
  have h : (fun n => subst0Fn 0 (lift Nat.succ n)) = id := by
    funext n
    exact subst0Fn_zero_lift_succ n
  rw [h, ren_id]

/-- Commutation of two substitutions across `swap01`:
`subst0 y (subst0 (z + 1) (ren swap01 P)) = subst0 z (subst0 (y + 1) P)`. -/
theorem subst0_swap01_comm (y z : Name) (P : PiProc) :
    subst0 y (subst0 (z + 1) (ren swap01 P)) = subst0 z (subst0 (y + 1) P) := by
  simp only [subst0, ren_comp]
  exact ren_ext (fun n => subst0Fn_swap01_comm y z n) P

/-- Lifting `subst0Fn y` cancels `lift Nat.succ`:
`ren (lift (subst0Fn y)) (ren (lift Nat.succ) P) = P`. -/
@[simp] theorem ren_lift_subst0_lift_shift (y : Name) (P : PiProc) :
    ren (lift (subst0Fn y)) (ren (lift Nat.succ) P) = P := by
  rw [ren_comp]
  have h : (fun n => lift (subst0Fn y) (lift Nat.succ n)) = id := by
    funext n
    exact lift_subst0Fn_lift_succ y n
  rw [h, ren_id]

/-- Substituting `y + 1` for `0` after `swap01` and `shift` equals `shift (subst0 y P)`. -/
theorem subst0_succ_swap01_shift (y : Name) (P : PiProc) :
    subst0 (y + 1) (ren swap01 (shift P)) = shift (subst0 y P) := by
  rw [ren_swap01_shift, shift_subst0]

/-- `shift` distributes over all non-binding constructors and lifts under binders. -/
@[simp] theorem shift_zero : shift .zero = .zero := rfl
/-- `shift` on output increments both channel indices and shifts the continuation. -/
@[simp] theorem shift_out (x y : Name) (P : PiProc) :
    shift (.out x y P) = .out (x + 1) (y + 1) (shift P) := rfl
/-- `shift` on input increments the subject channel and applies `lift Nat.succ` to the body. -/
@[simp] theorem shift_inp (x : Name) (P : PiProc) :
    shift (.inp x P) = .inp (x + 1) (ren (lift Nat.succ) P) := rfl
/-- `shift` on `tau` shifts the continuation. -/
@[simp] theorem shift_tau (P : PiProc) : shift (.tau P) = .tau (shift P) := rfl
/-- `shift` distributes over parallel composition. -/
@[simp] theorem shift_par (P Q : PiProc) : shift (.par P Q) = .par (shift P) (shift Q) := rfl
/-- `shift` under `nu` applies `lift Nat.succ` to the body. -/
@[simp] theorem shift_nu (P : PiProc) : shift (.nu P) = .nu (ren (lift Nat.succ) P) := rfl
/-- `shift` distributes over replication. -/
@[simp] theorem shift_rep (P : PiProc) : shift (.rep P) = .rep (shift P) := rfl

/-! ## Section 3: Computable Free Names (`freeNames`) and Decidable Membership (`freeIn`) -/

/-- Decidable predicate testing whether channel index `k` occurs free in process `P`. -/
def freeIn (k : Name) : PiProc → Bool
  | .zero => false
  | .out x y P => (x == k) || (y == k) || freeIn k P
  | .inp x P => (x == k) || freeIn (k + 1) P
  | .tau P => freeIn k P
  | .par P Q => freeIn k P || freeIn k Q
  | .nu P => freeIn (k + 1) P
  | .rep P => freeIn k P

/-- Helper that decrements positive indices and discards `0`, projecting free names out of a
binder body. -/
def dropZero (xs : List Name) : List Name :=
  xs.filterMap (fun n => match n with | 0 => none | k + 1 => some k)

/-- Membership characterization of `dropZero`: `k ∈ dropZero xs ↔ k + 1 ∈ xs`. -/
theorem mem_dropZero_iff (k : Name) (xs : List Name) :
    k ∈ dropZero xs ↔ k + 1 ∈ xs := by
  induction xs with
  | nil => simp [dropZero]
  | cons a as ih =>
    cases a with
    | zero =>
      simp only [dropZero, List.filterMap_cons, List.mem_cons]
      constructor
      · intro h
        exact Or.inr (ih.mp h)
      · intro h
        rcases h with h | h
        · exact absurd h (Nat.succ_ne_zero k)
        · exact ih.mpr h
    | succ m =>
      simp only [dropZero, List.filterMap_cons, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (ih.mp h)
      · intro h
        rcases h with h | h
        · exact Or.inl (Nat.succ.inj h)
        · exact Or.inr (ih.mpr h)

/-- Computable list of free channel names occurring in a process `P`. -/
def freeNames : PiProc → List Name
  | .zero => []
  | .out x y P => x :: y :: freeNames P
  | .inp x P => x :: dropZero (freeNames P)
  | .tau P => freeNames P
  | .par P Q => freeNames P ++ freeNames Q
  | .nu P => dropZero (freeNames P)
  | .rep P => freeNames P

/-- Exact equivalence between list membership `k ∈ freeNames P` and the boolean predicate
`freeIn k P = true`. -/
theorem mem_freeNames_iff (k : Name) (P : PiProc) :
    k ∈ freeNames P ↔ freeIn k P = true := by
  induction P generalizing k with
  | zero => simp [freeNames, freeIn]
  | out x y P ih =>
    simp only [freeNames, freeIn, List.mem_cons, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · intro h
      rcases h with rfl | rfl | h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr h
    · intro h
      rcases h with (h | h) | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
  | inp x P ih =>
    simp only [freeNames, freeIn, List.mem_cons, Bool.or_eq_true, beq_iff_eq,
      mem_dropZero_iff, ih]
    constructor
    · intro h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  | tau P ih => exact ih k
  | par P Q ihP ihQ =>
    simp [freeNames, freeIn, ihP, ihQ]
  | nu P ih =>
    simp [freeNames, freeIn, mem_dropZero_iff, ih]
  | rep P ih => exact ih k

/-- Characterization of free names after channel renaming:
`k` is free in `ren ρ P` iff some `m` free in `P` satisfies `ρ m = k`. -/
theorem freeIn_ren_iff (ρ : Name → Name) (P : PiProc) (k : Name) :
    freeIn k (ren ρ P) = true ↔ ∃ m, freeIn m P = true ∧ ρ m = k := by
  induction P generalizing ρ k with
  | zero => simp [ren, freeIn]
  | out x y P ih =>
    simp only [ren, freeIn, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · intro h
      rcases h with (h | h) | ⟨m, hm, hmk⟩
      · exact ⟨x, Or.inl (Or.inl rfl), h⟩
      · exact ⟨y, Or.inl (Or.inr rfl), h⟩
      · exact ⟨m, Or.inr hm, hmk⟩
    · rintro ⟨m, hm, rfl⟩
      rcases hm with (rfl | rfl) | hm
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨m, hm, rfl⟩
  | inp x P ih =>
    simp only [ren, freeIn, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · intro h
      rcases h with h | ⟨m, hm, hmk⟩
      · exact ⟨x, Or.inl rfl, h⟩
      · cases m with
        | zero => simp [lift] at hmk
        | succ m' =>
          simp only [lift] at hmk
          exact ⟨m', Or.inr hm, Nat.succ.inj hmk⟩
    · rintro ⟨m, hm, rfl⟩
      rcases hm with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr ⟨m + 1, hm, rfl⟩
  | tau P ih => exact ih ρ k
  | par P Q ihP ihQ =>
    simp only [ren, freeIn, Bool.or_eq_true, ihP, ihQ]
    constructor
    · rintro (⟨m, hm, hmk⟩ | ⟨m, hm, hmk⟩)
      · exact ⟨m, Or.inl hm, hmk⟩
      · exact ⟨m, Or.inr hm, hmk⟩
    · rintro ⟨m, hm | hm, hmk⟩
      · exact Or.inl ⟨m, hm, hmk⟩
      · exact Or.inr ⟨m, hm, hmk⟩
  | nu P ih =>
    simp only [ren, freeIn, ih]
    constructor
    · rintro ⟨m, hm, hmk⟩
      cases m with
      | zero => simp [lift] at hmk
      | succ m' =>
        simp only [lift] at hmk
        exact ⟨m', hm, Nat.succ.inj hmk⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m + 1, hm, rfl⟩
  | rep P ih => exact ih ρ k

/-- Corollary in terms of `freeNames`: `k ∈ freeNames (ren ρ P) ↔ ∃ m ∈ freeNames P, ρ m = k`. -/
theorem mem_freeNames_ren_iff (ρ : Name → Name) (P : PiProc) (k : Name) :
    k ∈ freeNames (ren ρ P) ↔ ∃ m, m ∈ freeNames P ∧ ρ m = k := by
  simp only [mem_freeNames_iff]
  exact freeIn_ren_iff ρ P k

/-- Index `0` is never free in a shifted process `shift P`. -/
@[simp] theorem freeIn_zero_shift (P : PiProc) : freeIn 0 (shift P) = false := by
  cases h : freeIn 0 (shift P) with
  | false => rfl
  | true =>
    rcases (freeIn_ren_iff Nat.succ P 0).mp h with ⟨m, _, hm⟩
    exact absurd hm (Nat.succ_ne_zero m)

/-- For positive indices, `k + 1` is free in `shift P` iff `k` is free in `P`. -/
@[simp] theorem freeIn_succ_shift (k : Name) (P : PiProc) :
    freeIn (k + 1) (shift P) = freeIn k P := by
  cases h : freeIn k P with
  | true =>
    exact (freeIn_ren_iff Nat.succ P (k + 1)).mpr ⟨k, h, rfl⟩
  | false =>
    cases h' : freeIn (k + 1) (shift P) with
    | false => rfl
    | true =>
      rcases (freeIn_ren_iff Nat.succ P (k + 1)).mp h' with ⟨m, hm, hmk⟩
      have heq : m = k := Nat.succ.inj hmk
      subst heq
      rw [h] at hm
      exact Bool.noConfusion hm

/-- Free-name characterization of single-channel substitution `subst0 y P`:
every free channel of `subst0 y P` is either `y` (when `0` was free in `P`) or a channel `k`
whose lifted index `k + 1` was free in `P`. -/
theorem freeIn_subst0_subset (y : Name) (P : PiProc) (k : Name)
    (hk : freeIn k (subst0 y P) = true) :
    k = y ∨ freeIn (k + 1) P = true := by
  rcases (freeIn_ren_iff (subst0Fn y) P k).mp hk with ⟨m, hm, hmk⟩
  cases m with
  | zero => exact Or.inl hmk.symm
  | succ m' =>
    simp only [subst0Fn] at hmk
    subst hmk
    exact Or.inr hm

/-- Two renamings that agree on all free names of `P` produce identical processes. -/
theorem ren_eq_of_freeIn {ρ₁ ρ₂ : Name → Name} {P : PiProc}
    (h : ∀ k, freeIn k P = true → ρ₁ k = ρ₂ k) :
    ren ρ₁ P = ren ρ₂ P := by
  induction P generalizing ρ₁ ρ₂ with
  | zero => rfl
  | out x y P ih =>
    simp only [ren]
    have hx : ρ₁ x = ρ₂ x := h x (by simp [freeIn])
    have hy : ρ₁ y = ρ₂ y := h y (by simp [freeIn])
    have hP : ren ρ₁ P = ren ρ₂ P := ih (fun k hk => h k (by simp [freeIn, hk]))
    rw [hx, hy, hP]
  | inp x P ih =>
    simp only [ren]
    have hx : ρ₁ x = ρ₂ x := h x (by simp [freeIn])
    have hP : ren (lift ρ₁) P = ren (lift ρ₂) P := by
      apply ih
      intro k hk
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [lift]
        exact congrArg Nat.succ (h k' (by simp [freeIn, hk]))
    rw [hx, hP]
  | tau P ih =>
    simp only [ren]
    exact congrArg PiProc.tau (ih h)
  | par P Q ihP ihQ =>
    simp only [ren]
    have hP : ren ρ₁ P = ren ρ₂ P := ihP (fun k hk => h k (by simp [freeIn, hk]))
    have hQ : ren ρ₁ Q = ren ρ₂ Q := ihQ (fun k hk => h k (by simp [freeIn, hk]))
    rw [hP, hQ]
  | nu P ih =>
    simp only [ren]
    apply congrArg PiProc.nu
    apply ih
    intro k hk
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [lift]
      exact congrArg Nat.succ (h k' (by simp [freeIn, hk]))
  | rep P ih =>
    simp only [ren]
    exact congrArg PiProc.rep (ih h)

/-- Unshifting a process `P` when index `0` is not free in `P`: maps `0 ↦ 0` and `k + 1 ↦ k`. -/
def unshift0 (P : PiProc) : PiProc := subst0 0 P

/-- Shifting an unshifted process recovers `P` whenever `0` is not free in `P`. -/
theorem shift_unshift0_of_not_freeIn {P : PiProc} (h0 : freeIn 0 P = false) :
    shift (unshift0 P) = P := by
  calc
    shift (unshift0 P) = ren (fun n => Nat.succ (subst0Fn 0 n)) P := by
      simp only [shift, unshift0, subst0, ren_comp]
    _ = ren id P := by
      apply ren_eq_of_freeIn
      intro k hk
      cases k with
      | zero =>
        rw [h0] at hk
        exact Bool.noConfusion hk
      | succ k' => rfl
    _ = P := ren_id P

/-- Decidable check that a process is closed (has no free channel names). -/
def isClosed (P : PiProc) : Bool := (freeNames P).isEmpty

/-- `isClosed P = true` iff no channel index occurs free in `P`. -/
theorem isClosed_iff (P : PiProc) : isClosed P = true ↔ ∀ k, freeIn k P = false := by
  simp only [isClosed, List.isEmpty_iff]
  constructor
  · intro h k
    cases hk : freeIn k P with
    | false => rfl
    | true =>
      have hmem : k ∈ freeNames P := (mem_freeNames_iff k P).mpr hk
      rw [h] at hmem
      exact absurd hmem (List.not_mem_nil)
  · intro h
    cases hf : freeNames P with
    | nil => rfl
    | cons a as =>
      have hmem : a ∈ freeNames P := by rw [hf]; exact List.mem_cons_self
      have ha : freeIn a P = true := (mem_freeNames_iff a P).mp hmem
      rw [h a] at ha
      exact Bool.noConfusion ha

/-! ## Section 4: Structural Congruence (`StructCong`, `P ≡ Q`) -/

/-- Structural congruence `StructCong P Q` (`P ≡ Q`) for the monadic `π`-calculus (Milner 1992).

Includes:
- Equivalence relation (`refl`, `symm`, `trans`);
- Congruence under every process constructor (`congOut`, `congInp`, `congTau`, `congPar`,
  `congNu`, `congRep`);
- Abelian monoid laws for `(par, zero)` (`parComm`, `parAssoc`, `parZero`);
- **Scope extrusion** (`scopeExtrude`): `(nu P).par Q ≡ nu (P.par (shift Q))` (where `shift Q`
  structurally enforces Milner's freshness side-condition `x ∉ fn(Q)` in de Bruijn form);
- Restriction swap (`nuSwap`): `nu (nu P) ≡ nu (nu (ren swap01 P))`;
- Restriction garbage collection (`nuZero`): `nu zero ≡ zero`;
- Replication unfolding (`repUnfold`): `rep P ≡ P.par (rep P)`. -/
inductive StructCong : PiProc → PiProc → Prop where
  | refl (P : PiProc) : StructCong P P
  | symm {P Q : PiProc} : StructCong P Q → StructCong Q P
  | trans {P Q R : PiProc} : StructCong P Q → StructCong Q R → StructCong P R
  | congOut (x y : Name) {P P' : PiProc} :
      StructCong P P' → StructCong (.out x y P) (.out x y P')
  | congInp (x : Name) {P P' : PiProc} :
      StructCong P P' → StructCong (.inp x P) (.inp x P')
  | congTau {P P' : PiProc} :
      StructCong P P' → StructCong (.tau P) (.tau P')
  | congPar {P P' Q Q' : PiProc} :
      StructCong P P' → StructCong Q Q' → StructCong (.par P Q) (.par P' Q')
  | congNu {P P' : PiProc} :
      StructCong P P' → StructCong (.nu P) (.nu P')
  | congRep {P P' : PiProc} :
      StructCong P P' → StructCong (.rep P) (.rep P')
  | parComm (P Q : PiProc) :
      StructCong (.par P Q) (.par Q P)
  | parAssoc (P Q R : PiProc) :
      StructCong (.par (.par P Q) R) (.par P (.par Q R))
  | parZero (P : PiProc) :
      StructCong (.par P .zero) P
  | scopeExtrude (P Q : PiProc) :
      StructCong (.par (.nu P) Q) (.nu (.par P (shift Q)))
  | nuSwap (P : PiProc) :
      StructCong (.nu (.nu P)) (.nu (.nu (ren swap01 P)))
  | nuZero :
      StructCong (.nu .zero) .zero
  | repUnfold (P : PiProc) :
      StructCong (.rep P) (.par P (.rep P))

/-- Left-unit law `0 | P ≡ P`. -/
theorem structCong_zeroPar (P : PiProc) : StructCong (.par .zero P) P :=
  .trans (.parComm .zero P) (.parZero P)

/-- Symmetric right-side scope extrusion: `P | (νx) Q ≡ (νx) (shift P | Q)`. -/
theorem structCong_scopeExtrude_right (P Q : PiProc) :
    StructCong (.par P (.nu Q)) (.nu (.par (shift P) Q)) :=
  .trans (.parComm P (.nu Q))
    (.trans (.scopeExtrude Q P) (.congNu (.parComm Q (shift P))))

/-- Left-associative re-bracketing `P | (Q | R) ≡ (P | Q) | R`. -/
theorem structCong_parAssoc_symm (P Q R : PiProc) :
    StructCong (.par P (.par Q R)) (.par (.par P Q) R) :=
  .symm (.parAssoc P Q R)

/-- Swapping two trailing parallel components: `(P | Q) | R ≡ (P | R) | Q`. -/
theorem structCong_par_swap_right (P Q R : PiProc) :
    StructCong (.par (.par P Q) R) (.par (.par P R) Q) :=
  .trans (.parAssoc P Q R)
    (.trans (.congPar (.refl P) (.parComm Q R)) (.symm (.parAssoc P R Q)))

/-- Congruence on the left component of a parallel composition. -/
theorem structCong_parLeft {P P' : PiProc} (Q : PiProc) (h : StructCong P P') :
    StructCong (.par P Q) (.par P' Q) :=
  .congPar h (.refl Q)

/-- Congruence on the right component of a parallel composition. -/
theorem structCong_parRight (P : PiProc) {Q Q' : PiProc} (h : StructCong Q Q') :
    StructCong (.par P Q) (.par P Q') :=
  .congPar (.refl P) h

/-- Replication absorbs an inactive process: `!0 ≡ 0 | !0`. -/
theorem structCong_rep_zero : StructCong (.rep .zero) (.par .zero (.rep .zero)) :=
  .repUnfold .zero

/-- Unfolding replication `k` times yields `P | ... | P | !P`. -/
def repCopies : Nat → PiProc → PiProc
  | 0, P => .rep P
  | k + 1, P => .par P (repCopies k P)

/-- Structural congruence relates `!P` to any finite unfolding `repCopies k P`. -/
theorem structCong_repCopies (k : Name) (P : PiProc) :
    StructCong (.rep P) (repCopies k P) := by
  induction k with
  | zero => exact .refl (.rep P)
  | succ k ih => exact .trans (.repUnfold P) (.congPar (.refl P) ih)

/-- **Structural Congruence Preserves Free Names (`structCong_freeIn`):**
If `P ≡ Q`, then `P` and `Q` have the exact same free channel occurrences. -/
theorem structCong_freeIn {P Q : PiProc} (h : StructCong P Q) :
    ∀ k, freeIn k P = freeIn k Q := by
  induction h with
  | refl _ => intro _; rfl
  | symm _ ih => intro k; exact (ih k).symm
  | trans _ _ ih₁ ih₂ => intro k; exact (ih₁ k).trans (ih₂ k)
  | congOut x y _ ih => intro k; simp [freeIn, ih k]
  | congInp x _ ih => intro k; simp [freeIn, ih (k + 1)]
  | congTau _ ih => intro k; exact ih k
  | congPar _ _ ihP ihQ => intro k; simp [freeIn, ihP k, ihQ k]
  | congNu _ ih => intro k; exact ih (k + 1)
  | congRep _ ih => intro k; exact ih k
  | parComm P Q => intro k; simp [freeIn, Bool.or_comm]
  | parAssoc P Q R => intro k; simp [freeIn, Bool.or_assoc]
  | parZero P => intro k; simp [freeIn]
  | scopeExtrude P Q => intro k; simp [freeIn, freeIn_succ_shift]
  | nuSwap P =>
    intro k
    change freeIn (k + 2) P = freeIn (k + 2) (ren swap01 P)
    cases hP : freeIn (k + 2) P with
    | true =>
      symm
      exact (freeIn_ren_iff swap01 P (k + 2)).mpr ⟨k + 2, hP, rfl⟩
    | false =>
      cases hS : freeIn (k + 2) (ren swap01 P) with
      | false => rfl
      | true =>
        rcases (freeIn_ren_iff swap01 P (k + 2)).mp hS with ⟨m, hm, hmk⟩
        have hm_eq : m = k + 2 := by
          have := congrArg swap01 hmk
          rw [swap01_swap01, swap01_add_two] at this
          exact this
        subst hm_eq
        rw [hP] at hm
        exact Bool.noConfusion hm
  | nuZero => intro _; rfl
  | repUnfold P => intro k; simp [freeIn]

/-- List-membership corollary: structurally congruent processes have identical free-name sets. -/
theorem structCong_freeNames_iff {P Q : PiProc} (h : StructCong P Q) (k : Name) :
    k ∈ freeNames P ↔ k ∈ freeNames Q := by
  simp only [mem_freeNames_iff, structCong_freeIn h k]

/-- **Renaming / Substitution Closure of Structural Congruence (`structCong_ren`):**
For every channel renaming `ρ : Name → Name`, `P ≡ Q` implies `ren ρ P ≡ ren ρ Q`. -/
theorem structCong_ren {P Q : PiProc} (h : StructCong P Q) :
    ∀ ρ : Name → Name, StructCong (ren ρ P) (ren ρ Q) := by
  induction h with
  | refl P => intro ρ; exact .refl (ren ρ P)
  | symm _ ih => intro ρ; exact .symm (ih ρ)
  | trans _ _ ih₁ ih₂ => intro ρ; exact .trans (ih₁ ρ) (ih₂ ρ)
  | congOut x y _ ih => intro ρ; exact .congOut (ρ x) (ρ y) (ih ρ)
  | congInp x _ ih => intro ρ; exact .congInp (ρ x) (ih (lift ρ))
  | congTau _ ih => intro ρ; exact .congTau (ih ρ)
  | congPar _ _ ihP ihQ => intro ρ; exact .congPar (ihP ρ) (ihQ ρ)
  | congNu _ ih => intro ρ; exact .congNu (ih (lift ρ))
  | congRep _ ih => intro ρ; exact .congRep (ih ρ)
  | parComm P Q => intro ρ; exact .parComm (ren ρ P) (ren ρ Q)
  | parAssoc P Q R => intro ρ; exact .parAssoc (ren ρ P) (ren ρ Q) (ren ρ R)
  | parZero P => intro ρ; exact .parZero (ren ρ P)
  | scopeExtrude P Q =>
    intro ρ
    simp only [ren]
    rw [ren_lift_shift]
    exact .scopeExtrude (ren (lift ρ) P) (ren ρ Q)
  | nuSwap P =>
    intro ρ
    simp only [ren]
    rw [ren_lift_lift_swap01]
    exact .nuSwap (ren (lift (lift ρ)) P)
  | nuZero => intro _; exact .nuZero
  | repUnfold P => intro ρ; exact .repUnfold (ren ρ P)

/-- Simultaneous substitution closure of structural congruence. -/
theorem structCong_subst {P Q : PiProc} (σ : Name → Name) (h : StructCong P Q) :
    StructCong (subst σ P) (subst σ Q) :=
  structCong_ren h σ

/-- Single-channel substitution closure of structural congruence. -/
theorem structCong_subst0 {P Q : PiProc} (y : Name) (h : StructCong P Q) :
    StructCong (subst0 y P) (subst0 y Q) :=
  structCong_ren h (subst0Fn y)

/-- Shift closure of structural congruence. -/
theorem structCong_shift {P Q : PiProc} (h : StructCong P Q) :
    StructCong (shift P) (shift Q) :=
  structCong_ren h Nat.succ

/-! ## Section 5: Iterated Restriction (`nuN`) and Multi-Scope Extrusion -/

/-- Wraps a process in `n` nested channel restrictions `(ν0)...(ν(n-1)) P`. -/
def nuN : Nat → PiProc → PiProc
  | 0, P => P
  | n + 1, P => .nu (nuN n P)

/-- Shifts all free channel indices up by `n` (`ren (· + n)`). -/
def shiftN (n : Nat) (P : PiProc) : PiProc :=
  ren (fun k => k + n) P

/-- Shifting by `0` is the identity. -/
@[simp] theorem shiftN_zero (P : PiProc) : shiftN 0 P = P := by
  simp only [shiftN]
  have h : (fun k : Name => k + 0) = id := by funext k; exact Nat.add_zero k
  rw [h, ren_id]

/-- Shifting by `n + 1` equals shifting by `n` then shifting by `1`. -/
theorem shiftN_succ (n : Nat) (P : PiProc) :
    shiftN (n + 1) P = shift (shiftN n P) := by
  simp only [shiftN, shift, ren_comp]
  exact ren_ext (fun k => Nat.add_succ k n) P

/-- Congruence of `StructCong` under `n` nested restrictions. -/
theorem structCong_nuN (n : Nat) {P Q : PiProc} (h : StructCong P Q) :
    StructCong (nuN n P) (nuN n Q) := by
  induction n generalizing P Q with
  | zero => exact h
  | succ n ih => exact .congNu (ih h)

/-- Multi-binder scope extrusion: `(ν^n P) | Q ≡ ν^n (P | shiftN n Q)`. -/
theorem structCong_scopeExtrude_nuN (n : Nat) (P Q : PiProc) :
    StructCong (.par (nuN n P) Q) (nuN n (.par P (shiftN n Q))) := by
  induction n generalizing P Q with
  | zero =>
    simp only [nuN, shiftN_zero]
    exact .refl (.par P Q)
  | succ n ih =>
    simp only [nuN]
    refine .trans (.scopeExtrude (nuN n P) Q) (.congNu ?_)
    have hstep := ih P (shift Q)
    have hshift : shiftN n (shift Q) = shiftN (n + 1) Q := by
      simp only [shiftN, shift, ren_comp]
      exact ren_ext (fun k => (Nat.succ_add k n).trans (Nat.add_succ k n).symm) Q
    rw [hshift] at hstep
    exact hstep

end PNP.MPW92PiCalculusSyntaxCore
