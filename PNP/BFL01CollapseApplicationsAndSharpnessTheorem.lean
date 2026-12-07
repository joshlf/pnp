/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFL01AdviceFreeCDAndSymmetryCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buhrman–Fortnow–Laplante (2001): Sparse-`P` Collapse Applications and Sharpness

This module establishes the structural-complexity applications and quantitative sharpness theorems
accompanying Harry Buhrman, Lance Fortnow, and Sophie Laplante,
*"Resource-Bounded Kolmogorov Complexity Revisited"*,
*SIAM Journal on Computing* **31**(3):887–905 (2001), `doi:10.1137/s009753979834388x`.

## Main Components

1. **Unconditional logarithmic `CD^p` / `CND^p` for sparse sets (Section 1).**
   - `bfl01_sparse_inP_log_cd`: every polynomial-time sparse set `L ∈ P` (`|L^{=n}| ≤ (n + 1)^c`)
     unconditionally satisfies `CD^T(x | 1^n) ≤ (2 * c + 4) * Nat.log 2 (n + 1) + c₀` for all
     `x ∈ L^{=n}` (`n ≥ 1`), with zero advice and zero complexity assumptions (`E = UE` or `P = NP`
     not needed).
   - `bfl01_sparse_inNP_log_cnd`: the analogous unconditional `O(log n)` `CND^p` upper bound for
     every sparse `L ∈ NP`.
   - `bfl01_one_sparse_inP_log_cd`: the `1`-sparse (`|L^{=n}| ≤ 1`) specialization giving
     `CD^T(x | 1^n) ≤ 4 * Nat.log 2 n + c₀` unconditionally.
2. **Exact Sparsity Characterizations, `P`-Printability, and Collapse (Sections 2–3).**
   - `bfl01_log_cnd_implies_sparse`, `bfl01_inP_sparse_iff_log_cd`, and `bfl01_inNP_sparse_iff_log_cnd`:
     exact unconditional characterizations showing `L ∈ P` is sparse iff `CD^{poly}(x | 1^n) = O(log n)`
     on `L^{=n}`, and `L ∈ NP` is sparse iff `CND^{poly}(x | 1^n) = O(log n)` on `L^{=n}`.
   - `universalSlicePrinter` enumerates all descriptions of length at most `a * log₂(n + 1) + b`,
     simulates `runUniv` within time `tGen.eval n`, and filters by a `P` recognizer `R`, with
     explicit polynomial work bound `universalSlicePrinterWork`.
   - `bfl01_c_eq_cd_implies_sparseP_printable` and `bfl01_cnd_eq_c_collapse`: if
     `C^{poly}(x | 1^n) ≤ O(CD^{poly}(x | 1^n) + log n)` holds uniformly, then every sparse `L ∈ P`
     is `P`-printable; under `P = NP`, every sparse `L ∈ NP` also has `O(log n)` `CD^{poly}` and
     becomes `P`-printable.
   - `bfl01_p_printable_implies_sparse`, `bfl01_p_printable_implies_log_c`,
     `bfl01_p_printable_iff_inP_and_log_c`, and `bfl01_p_printable_closure`: exact characterization
     and closure properties of `P`-printable languages under intersection with `P` and union.
3. **Sharpness, random-advice elimination contrast, and `decide` witnesses (Section 4).**
   - `bfl01_factor_two_sandwich_sharpness` and `bfl01_dense_slice_incompressibility`: on `{0, 1}^n`
     (and any slice of size `≥ 2^k`), the advice-free upper bound sits within a factor of `2` of
     the unconditional incompressibility lower bound.
   - Concrete `n = 4` witnesses verified by `decide`: prime collision (`p = 3` collapses all four
     strings `{1, 4, 7, 10}` to residue `1`) vs. exact prime isolation (`p = 5` separates all four),
     payload round-trip (`primePairPayload 5 1`), and Reed–Solomon Horner collision (`a = 1` mod
     `17`) vs. exact isolation (`a = 2` mod `17`).
   - `bfl01_vs_sipser83_advice_elimination` and `bfl01_collapse_applications_and_sharpness_master`:
     quantitative comparison contrasting zero-advice `2 * log₂ |S| + O(log n)` distinguishing
     against the `k * (k * n)` random hash-matrix advice bits needed by linear hash families.

## Scope Notes

- `IsPPrintable` is formalized via the concrete universal-simulation slice printer
  `universalSlicePrinter`, with an explicit `PolyBound` bounding both the output cardinality and the
  total step budget `(# of descriptions) * (simulation budget + recognizer cost)`.
- No unproven complexity separation (`P ≠ NP`, `E ≠ UE`, or `C^p ≠ CD^p`) is claimed; the collapse
  `CDImpliesCUniform → IsPPrintable L` is proved conditionally on `CDImpliesCUniform`.
-/

set_option autoImplicit false

namespace PNP.BFL01

/-! ## Section 1: Unconditional Logarithmic `CD^p` / `CND^p` for Sparse Sets -/

/-- A language `L` is `c`-sparse when every length-`n` slice has at most `(n + 1) ^ c` words. -/
def IsSparse (L : Lang) (c : Nat) : Prop :=
  ∀ n : Nat, (sliceSetLang L n).card ≤ (n + 1) ^ c

/-- A language `L` is `1`-sparse (tally-like) when every length-`n` slice has at most one word. -/
def IsOneSparse (L : Lang) : Prop :=
  ∀ n : Nat, (sliceSetLang L n).card ≤ 1

/-- Every `1`-sparse language is `0`-sparse. -/
theorem isOneSparse_iff_isSparse_zero (L : Lang) : IsOneSparse L ↔ IsSparse L 0 := by
  simp [IsOneSparse, IsSparse]

/-- Elementary binary logarithm bound for powers: `Nat.log 2 (a ^ c) ≤ c * (Nat.log 2 a + 1)`. -/
theorem nat_log2_pow_le (a : Nat) : ∀ c : Nat, Nat.log 2 (a ^ c) ≤ c * (Nat.log 2 a + 1)
  | 0 => by simp
  | c + 1 => by
    have ih := nat_log2_pow_le a c
    have hmul : Nat.log 2 (a ^ c * a) ≤ Nat.log 2 (a ^ c) + Nat.log 2 a + 1 :=
      nat_log2_mul_le (a ^ c) a
    rw [pow_succ]
    have hlin : (c + 1) * (Nat.log 2 a + 1) = c * (Nat.log 2 a + 1) + (Nat.log 2 a + 1) := by ring
    omega

/-- **Flagship Theorem 3A (BFL 2001): Every Sparse Language in `P` Has Logarithmic `CD^p`.**
For every `c`-sparse language `L ∈ P`, there exist a polynomial bound `T` and constant `c₀` such
that for every `n ≥ 1` and every `x ∈ L^{=n}`,
`CD^T(x | 1^n) ≤ (2 * c + 4) * Nat.log 2 (n + 1) + c₀`, unconditionally (with zero advice and
without assuming `E = UE` or `P = NP`). -/
theorem bfl01_sparse_inP_log_cd {L : Lang} {c : Nat} (hL : InP L) (hsp : IsSparse L c) :
    ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
        ((2 * c + 4) * Nat.log 2 (n + 1) + c₀) := by
  obtain ⟨T, c₀, hcd⟩ := bfl01_advice_free_cd_upper_bound hL
  refine ⟨T, 2 * c + c₀, fun {n} hn x hx => ?_⟩
  have hbase := hcd hn x hx
  have hlog_card : Nat.log 2 (sliceSetLang L n).card ≤ c * (Nat.log 2 (n + 1) + 1) :=
    le_trans (Nat.log_mono_right (hsp n)) (nat_log2_pow_le (n + 1) c)
  have hlog_n : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (Nat.le_succ n)
  have hbound : 2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + c₀ ≤
      (2 * c + 4) * Nat.log 2 (n + 1) + (2 * c + c₀) := by
    have hmul : 2 * (c * (Nat.log 2 (n + 1) + 1)) = 2 * c * Nat.log 2 (n + 1) + 2 * c := by ring
    have hdist : (2 * c + 4) * Nat.log 2 (n + 1) =
        2 * c * Nat.log 2 (n + 1) + 4 * Nat.log 2 (n + 1) := by ring
    omega
  exact hbase.mono hbound (fun _ => le_rfl)

/-- **Sparse `NP` Corollary:** Every `c`-sparse language `L ∈ NP` unconditionally has logarithmic
nondeterministic distinguishing complexity `CND^T(x | 1^n) ≤ (2 * c + 4) * Nat.log 2 (n + 1) + c₀`. -/
theorem bfl01_sparse_inNP_log_cnd {L : Lang} {c : Nat} (hL : InNP L) (hsp : IsSparse L c) :
    ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CNDLe (fun l => T.eval l) (List.ofFn x) (unary n)
        ((2 * c + 4) * Nat.log 2 (n + 1) + c₀) := by
  obtain ⟨T, c₀, hcnd⟩ := bfl01_advice_free_cnd_upper_bound hL
  refine ⟨T, 2 * c + c₀, fun {n} hn x hx => ?_⟩
  have hbase := hcnd hn x hx
  have hlog_card : Nat.log 2 (sliceSetLang L n).card ≤ c * (Nat.log 2 (n + 1) + 1) :=
    le_trans (Nat.log_mono_right (hsp n)) (nat_log2_pow_le (n + 1) c)
  have hlog_n : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (Nat.le_succ n)
  have hbound : 2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + c₀ ≤
      (2 * c + 4) * Nat.log 2 (n + 1) + (2 * c + c₀) := by
    have hmul : 2 * (c * (Nat.log 2 (n + 1) + 1)) = 2 * c * Nat.log 2 (n + 1) + 2 * c := by ring
    have hdist : (2 * c + 4) * Nat.log 2 (n + 1) =
        2 * c * Nat.log 2 (n + 1) + 4 * Nat.log 2 (n + 1) := by ring
    omega
  exact hbase.mono_size hbound

/-- **`1`-Sparse Specialization:** Every `1`-sparse language `L ∈ P` unconditionally satisfies
`CD^T(x | 1^n) ≤ 4 * Nat.log 2 n + c₀` for all `x ∈ L^{=n}` (`n ≥ 1`), contrasting with `C^p`
where the analogous `O(log n)` bound for all `1`-sparse sets in `P` requires `E = UE`. -/
theorem bfl01_one_sparse_inP_log_cd {L : Lang} (hL : InP L) (h1 : IsOneSparse L) :
    ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CDLe (fun l => T.eval l) (List.ofFn x) (unary n) (4 * Nat.log 2 n + c₀) := by
  obtain ⟨T, c₀, hcd⟩ := bfl01_advice_free_cd_upper_bound hL
  refine ⟨T, c₀, fun {n} hn x hx => ?_⟩
  have hlog0 : Nat.log 2 (sliceSetLang L n).card = 0 := by
    have hle := h1 n
    have h := Nat.log_mono_right (b := 2) hle
    simp only [Nat.log_one_right] at h
    omega
  have hbase := hcd hn x hx
  rw [hlog0] at hbase
  simpa using hbase

/-! ## Section 2: `P`-Printability and `C^p = O(CD^p + log n)` Collapse -/

/-- Executable list enumerating all binary words of length at most `k`. -/
def wordsLeList : Nat → List Word
  | 0 => [[]]
  | k + 1 =>
    [] :: ((wordsLeList k).map (List.cons false) ++ (wordsLeList k).map (List.cons true))

/-- A word belongs to `wordsLeList k` iff its length is at most `k`. -/
theorem mem_wordsLeList : ∀ (k : Nat) (w : Word), w ∈ wordsLeList k ↔ w.length ≤ k
  | 0, [] => by simp [wordsLeList]
  | 0, _ :: _ => by simp [wordsLeList]
  | k + 1, [] => by simp [wordsLeList]
  | k + 1, false :: w => by
    have ih := mem_wordsLeList k w
    simp only [wordsLeList, List.mem_cons, List.mem_append, List.mem_map, List.length_cons,
      Nat.succ_le_succ_iff, reduceCtorEq, false_or]
    constructor
    · rintro (⟨u, hu, heq⟩ | ⟨u, _, heq⟩)
      · cases heq; exact ih.mp hu
      · cases heq
    · intro hlen
      left
      exact ⟨w, ih.mpr hlen, rfl⟩
  | k + 1, true :: w => by
    have ih := mem_wordsLeList k w
    simp only [wordsLeList, List.mem_cons, List.mem_append, List.mem_map, List.length_cons,
      Nat.succ_le_succ_iff, reduceCtorEq, false_or]
    constructor
    · rintro (⟨u, _, heq⟩ | ⟨u, hu, heq⟩)
      · cases heq
      · cases heq; exact ih.mp hu
    · intro hlen
      right
      exact ⟨w, ih.mpr hlen, rfl⟩

/-- Exact cardinality bound: `(wordsLeList k).length < 2 ^ (k + 1)`. -/
theorem length_wordsLeList_lt : ∀ k : Nat, (wordsLeList k).length < 2 ^ (k + 1)
  | 0 => by simp [wordsLeList]
  | k + 1 => by
    have ih := length_wordsLeList_lt k
    simp only [wordsLeList, List.length_cons, List.length_append, List.length_map, pow_succ']
    omega

/-- Polynomial bound on the number of descriptions of length at most `a * Nat.log 2 (n + 1) + b`. -/
theorem length_wordsLeList_log_le (a b n : Nat) :
    (wordsLeList (a * Nat.log 2 (n + 1) + b)).length ≤ 2 ^ (b + 1) * (n + 1) ^ a := by
  have hlt := length_wordsLeList_lt (a * Nat.log 2 (n + 1) + b)
  have hpow_log : 2 ^ (a * Nat.log 2 (n + 1)) ≤ (n + 1) ^ a := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) a
  have hsplit : 2 ^ (a * Nat.log 2 (n + 1) + b + 1) =
      2 ^ (b + 1) * 2 ^ (a * Nat.log 2 (n + 1)) := by
    rw [show a * Nat.log 2 (n + 1) + b + 1 = (b + 1) + a * Nat.log 2 (n + 1) by omega, pow_add]
  have hle : 2 ^ (a * Nat.log 2 (n + 1) + b + 1) ≤ 2 ^ (b + 1) * (n + 1) ^ a := by
    rw [hsplit]
    exact Nat.mul_le_mul_left _ hpow_log
  omega

/-- Concrete polynomial-time universal-simulation slice printer: enumerates all descriptions of
length at most `a * Nat.log 2 (n + 1) + b`, executes `runUniv p (unary n) (tGen.eval n)`, and
keeps outputs of length `n` accepted by the recognizer `R`. -/
def universalSlicePrinter (R : WordProg) (tGen : PolyBound) (a b n : Nat) : List Word :=
  (wordsLeList (a * Nat.log 2 (n + 1) + b)).filterMap fun p =>
    match runUniv p (unary n) (tGen.eval n) with
    | none => none
    | some w => if w.length = n ∧ R.accepts w = true then some w else none

/-- Explicit polynomial total-work bound for `universalSlicePrinter`: the product of the number of
candidate descriptions and the per-description simulation-plus-recognition time budget. -/
def universalSlicePrinterWork (T_R tGen : PolyBound) (a b : Nat) : PolyBound :=
  (PolyBound.mk (2 ^ (b + 1)) a).mul (tGen.add (T_R.add (PolyBound.const 2)))

/-- Total work of `universalSlicePrinter` is bounded by `universalSlicePrinterWork`. -/
theorem universalSlicePrinter_work_le (T_R tGen : PolyBound) (a b n : Nat) :
    (wordsLeList (a * Nat.log 2 (n + 1) + b)).length * (tGen.eval n + T_R.eval n + 2) ≤
      (universalSlicePrinterWork T_R tGen a b).eval n := by
  unfold universalSlicePrinterWork
  rw [PolyBound.eval_mul]
  have h1 : (wordsLeList (a * Nat.log 2 (n + 1) + b)).length ≤
      (PolyBound.mk (2 ^ (b + 1)) a).eval n := by
    simpa [PolyBound.eval] using length_wordsLeList_log_le a b n
  have h2 : tGen.eval n + T_R.eval n + 2 ≤ (tGen.add (T_R.add (PolyBound.const 2))).eval n := by
    have ha := tGen.eval_add_le (T_R.add (PolyBound.const 2)) n
    have hb := T_R.eval_add_le (PolyBound.const 2) n
    simp only [PolyBound.eval_const] at hb
    omega
  exact Nat.mul_le_mul h1 h2

/-- Output cardinality of `universalSlicePrinter` is bounded by `2 ^ (b + 1) * (n + 1) ^ a`. -/
theorem universalSlicePrinter_length_le (R : WordProg) (tGen : PolyBound) (a b n : Nat) :
    (universalSlicePrinter R tGen a b n).length ≤ 2 ^ (b + 1) * (n + 1) ^ a := by
  unfold universalSlicePrinter
  exact le_trans (List.length_filterMap_le _ _) (length_wordsLeList_log_le a b n)

/-- Every word printed by `universalSlicePrinter R tGen a b n` has length `n`, is accepted by `R`,
and satisfies `C^{tGen(n)}(w | 1^n) ≤ a * Nat.log 2 (n + 1) + b`. -/
theorem mem_universalSlicePrinter_iff (R : WordProg) (tGen : PolyBound) (a b n : Nat) (w : Word) :
    w ∈ universalSlicePrinter R tGen a b n ↔
      w.length = n ∧ R.accepts w = true ∧
        CLe (tGen.eval n) w (unary n) (a * Nat.log 2 (n + 1) + b) := by
  unfold universalSlicePrinter CLe
  simp only [List.mem_filterMap, mem_wordsLeList]
  constructor
  · rintro ⟨p, hp_len, hmatch⟩
    cases hrun : runUniv p (unary n) (tGen.eval n) with
    | none => simp [hrun] at hmatch
    | some u =>
      simp only [hrun] at hmatch
      split at hmatch
      · rename_i hcond
        simp only [Option.some.injEq] at hmatch
        subst hmatch
        exact ⟨hcond.1, hcond.2, p, hp_len, hrun⟩
      · simp at hmatch
  · rintro ⟨hw_len, hw_acc, p, hp_len, hrun⟩
    refine ⟨p, hp_len, ?_⟩
    simp [hrun, hw_len, hw_acc]

/-- **`P`-Printability (`IsPPrintable`).** A language `L` is `P`-printable when there exist a
polynomial-time recognizer `R` for `L` (clocked by `T_R`), a simulation clock `tGen`, and
logarithmic description parameters `(a, b)` such that `universalSlicePrinter R tGen a b n` prints
the exact length-`n` slice `L^{=n}` for every `n` within polynomial total work
`universalSlicePrinterWork T_R tGen a b`. -/
def IsPPrintable (L : Lang) : Prop :=
  ∃ (R : WordProg) (T_R tGen : PolyBound) (a b : Nat),
    Clocked R T_R ∧
    (∀ w : Word, R.accepts w = L w) ∧
    (∀ (n : Nat) (w : Word), w.length = n →
      (L w = true ↔ w ∈ universalSlicePrinter R tGen a b n))

/-- Uniform hypothesis asserting that polynomial-time generation complexity `C^{poly}(x | 1^n)` is
bounded by `O(CD^{poly}(x | 1^n) + log n)`. -/
def CDImpliesCUniform : Prop :=
  ∀ t : PolyBound, ∃ (t' : PolyBound) (α β : Nat),
    ∀ {x : Word} {n s : Nat}, x.length = n →
      CDLe (fun l => t.eval l) x (unary n) s →
        CLe (t'.eval n) x (unary n) (α * s + α * Nat.log 2 (n + 1) + β)

/-- **Flagship Theorem 3B (BFL 2001): `C^p = O(CD^p + log n)` Implies Every Sparse `L ∈ P` Is
`P`-Printable.**
Under `CDImpliesCUniform`, every `c`-sparse language `L ∈ P` satisfies:
1. Every `x ∈ L^{=n}` (`n ≥ 1`) has logarithmic generation complexity
   `C^{t'(|x|)}(x | 1^n) ≤ a * Nat.log 2 (n + 1) + b`;
2. `L` is `P`-printable (`IsPPrintable L`) via the explicit polynomial-work enumerator
   `universalSlicePrinter`. -/
theorem bfl01_c_eq_cd_implies_sparseP_printable (hEq : CDImpliesCUniform)
    {L : Lang} {c : Nat} (hL : InP L) (hsp : IsSparse L c) :
    (∃ (t' : PolyBound) (a b : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CLe (t'.eval n) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b)) ∧
    IsPPrintable L := by
  obtain ⟨R, T_R, hTR, hR⟩ := hL
  obtain ⟨T_cd, c₀, hlog_cd⟩ := bfl01_sparse_inP_log_cd ⟨R, T_R, hTR, hR⟩ hsp
  obtain ⟨t', α, β, hC_of_CD⟩ := hEq T_cd
  -- Handle `n = 0` (`w = []`) uniformly by adding a constant-program description for `[]`.
  let emptyGen : WordProg := .const []
  let tGen : PolyBound := t'.add (PolyBound.const 2)
  let a : Nat := α * (2 * c + 4) + α
  let b : Nat := max (α * c₀ + β) (encodeProg emptyGen).length
  have hC_pos : ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CLe (tGen.eval n) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b) := by
    intro n hn x hx
    have hcd_x := hlog_cd hn x hx
    have hcx := hC_of_CD (by simp : (List.ofFn x).length = n) hcd_x
    have ht_le : t'.eval n ≤ tGen.eval n := by
      have h1 := t'.eval_add_le (PolyBound.const 2) n
      simp only [PolyBound.eval_const] at h1
      dsimp only [tGen]
      omega
    have hs_le : α * ((2 * c + 4) * Nat.log 2 (n + 1) + c₀) + α * Nat.log 2 (n + 1) + β ≤
        a * Nat.log 2 (n + 1) + b := by
      have hring : α * ((2 * c + 4) * Nat.log 2 (n + 1) + c₀) + α * Nat.log 2 (n + 1) + β =
          (α * (2 * c + 4) + α) * Nat.log 2 (n + 1) + (α * c₀ + β) := by ring
      have hb : α * c₀ + β ≤ b := le_max_left _ _
      dsimp only [a]
      omega
    exact hcx.mono hs_le ht_le
  have hC_nil : CLe (tGen.eval 0) [] (unary 0) (a * Nat.log 2 (0 + 1) + b) := by
    refine ⟨encodeProg emptyGen ++ [], ?_, ?_⟩
    · rw [List.append_nil]
      have hb : (encodeProg emptyGen).length ≤ b := le_max_right _ _
      omega
    · have hcost : emptyGen.cost (pairWord [] (unary 0)) ≤ tGen.eval 0 := by
        have h1 := t'.eval_add_le (PolyBound.const 2) 0
        simp only [PolyBound.eval_const] at h1
        change 1 ≤ (t'.add (PolyBound.const 2)).eval 0
        omega
      exact runUniv_encode emptyGen [] (unary 0) (tGen.eval 0) hcost
  refine ⟨⟨tGen, a, b, hC_pos⟩, R, T_R, tGen, a, b, hTR, hR, fun n w hw_len => ?_⟩
  rw [mem_universalSlicePrinter_iff, hR w]
  constructor
  · intro hLw
    refine ⟨hw_len, hLw, ?_⟩
    cases n with
    | zero =>
      cases w with
      | nil => exact hC_nil
      | cons _ _ => simp at hw_len
    | succ k =>
      obtain ⟨x, rfl⟩ := exists_ofFn_of_length hw_len
      exact hC_pos (Nat.succ_pos k) x ((mem_sliceSetLang L (k + 1) x).mpr hLw)
  · rintro ⟨_, hLw, _⟩
    exact hLw

/-- **Converse 1:** Every `P`-printable language is sparse (with explicit sparsity exponent
`a + (b + 1)`). -/
theorem bfl01_p_printable_implies_sparse {L : Lang} (hP : IsPPrintable L) :
    ∃ c : Nat, IsSparse L c := by
  obtain ⟨R, _, tGen, a, b, _, _, hprint⟩ := hP
  refine ⟨a + (b + 1), fun n => ?_⟩
  have hsub : (sliceSetLang L n).image List.ofFn ⊆ (universalSlicePrinter R tGen a b n).toFinset := by
    intro w hw
    simp only [Finset.mem_image, mem_sliceSetLang] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rw [List.mem_toFinset]
    exact (hprint n (List.ofFn x) (by simp)).mp hx
  have hcard : (sliceSetLang L n).card ≤ (universalSlicePrinter R tGen a b n).length := by
    calc
      (sliceSetLang L n).card = ((sliceSetLang L n).image List.ofFn).card :=
        (Finset.card_image_of_injective _ List.ofFn_injective).symm
      _ ≤ (universalSlicePrinter R tGen a b n).toFinset.card := Finset.card_le_card hsub
      _ ≤ (universalSlicePrinter R tGen a b n).length := List.toFinset_card_le _
  have hlen := universalSlicePrinter_length_le R tGen a b n
  have h2pow : 2 ^ (b + 1) ≤ (n + 1) ^ (b + 1) ∨ n = 0 := by
    cases n with
    | zero => right; rfl
    | succ k =>
      left
      exact Nat.pow_le_pow_left (by omega) (b + 1)
  cases h2pow with
  | inl hge =>
    calc
      (sliceSetLang L n).card ≤ 2 ^ (b + 1) * (n + 1) ^ a := le_trans hcard hlen
      _ ≤ (n + 1) ^ (b + 1) * (n + 1) ^ a := Nat.mul_le_mul_right _ hge
      _ = (n + 1) ^ (a + (b + 1)) := by rw [mul_comm, ← pow_add]
  | inr hn0 =>
    subst hn0
    have hle1 : (sliceSetLang L 0).card ≤ 1 := by
      calc
        (sliceSetLang L 0).card ≤ (Finset.univ : Finset (BinVec 0)).card := Finset.card_le_univ _
        _ = 1 := by simp
    simpa using hle1

/-- **Converse 2:** Every string in a `P`-printable language has logarithmic `C^{poly}` generation
complexity. -/
theorem bfl01_p_printable_implies_log_c {L : Lang} (hP : IsPPrintable L) :
    ∃ (tGen : PolyBound) (a b : Nat), ∀ (n : Nat) (x : BinVec n),
      x ∈ sliceSetLang L n → CLe (tGen.eval n) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b) := by
  obtain ⟨R, _, tGen, a, b, _, _, hprint⟩ := hP
  refine ⟨tGen, a, b, fun n x hx => ?_⟩
  have hmem : List.ofFn x ∈ universalSlicePrinter R tGen a b n :=
    (hprint n (List.ofFn x) (by simp)).mp ((mem_sliceSetLang L n x).mp hx)
  exact ((mem_universalSlicePrinter_iff R tGen a b n (List.ofFn x)).mp hmem).2.2

/-- **Characterization of `P`-Printability via `P` and `O(log n)` `C^{poly}` Complexity.**
A language `L` is `P`-printable iff `L ∈ P` and every `x ∈ L^{=n}` has `C^{poly}(x | 1^n) ≤ a * log₂(n + 1) + b`. -/
theorem bfl01_p_printable_iff_inP_and_log_c (L : Lang) :
    IsPPrintable L ↔
      InP L ∧ ∃ (tGen : PolyBound) (a b : Nat), ∀ (n : Nat) (x : BinVec n),
        x ∈ sliceSetLang L n →
          CLe (tGen.eval n) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b) := by
  constructor
  · intro hP
    have hlog := bfl01_p_printable_implies_log_c hP
    obtain ⟨R, T_R, _, _, _, hTR, hR, _⟩ := hP
    exact ⟨⟨R, T_R, hTR, hR⟩, hlog⟩
  · rintro ⟨⟨R, T_R, hTR, hR⟩, tGen, a, b, hlogC⟩
    refine ⟨R, T_R, tGen, a, b, hTR, hR, fun n w hw_len => ?_⟩
    rw [mem_universalSlicePrinter_iff, hR w]
    constructor
    · intro hLw
      obtain ⟨x, rfl⟩ := exists_ofFn_of_length hw_len
      exact ⟨by simp, hLw, hlogC n x ((mem_sliceSetLang L n x).mpr hLw)⟩
    · rintro ⟨_, hLw, _⟩
      exact hLw

/-- A language is a tally language when every accepted word is of the form `unary n` (`1^n`). -/
def IsTally (L : Lang) : Prop :=
  ∀ w : Word, L w = true → w = unary w.length

/-- Every tally language is `1`-sparse (at most one accepted word of each length). -/
theorem isTally_implies_isOneSparse {L : Lang} (hT : IsTally L) : IsOneSparse L := by
  intro n
  have hsub : sliceSetLang L n ⊆ {fun _ : Fin n => true} := by
    intro x hx
    rw [Finset.mem_singleton]
    have hEq := hT (List.ofFn x) ((mem_sliceSetLang L n x).mp hx)
    simp only [List.length_ofFn] at hEq
    funext i
    have hget := congrArg (fun l => l[i.val]?) hEq
    simp only [List.getElem?_ofFn, i.isLt, dite_true, unary, List.getElem?_replicate, ite_true,
      Option.some.injEq] at hget
    exact hget
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Every tally language in `P` is unconditionally `P`-printable (each `1^n` is generated directly
from `unary n` by the second-projection program `.snd`). -/
theorem bfl01_tally_inP_isPPrintable {L : Lang} (hL : InP L) (hT : IsTally L) :
    IsPPrintable L := by
  rw [bfl01_p_printable_iff_inP_and_log_c]
  refine ⟨hL, PolyBound.const 2 |>.mul PolyBound.lin, 0, (encodeProg .snd).length, fun n x hx => ?_⟩
  have hEq : List.ofFn x = unary n := by
    simpa [List.length_ofFn] using hT (List.ofFn x) ((mem_sliceSetLang L n x).mp hx)
  refine ⟨encodeProg .snd ++ [], by simp, ?_⟩
  have hcost : WordProg.snd.cost (pairWord [] (unary n)) ≤
      ((PolyBound.const 2).mul PolyBound.lin).eval n := by
    simp only [WordProg.cost, pairWord_length, List.length_nil, unary_length, PolyBound.eval_mul,
      PolyBound.eval_const, PolyBound.eval_lin]
    omega
  have hrun := runUniv_encode .snd [] (unary n) _ hcost
  simpa [WordProg.eval, hEq] using hrun

/-- Pointwise intersection of two languages. -/
def interLang (L₁ L₂ : Lang) : Lang := fun w => L₁ w && L₂ w

/-- Pointwise union of two languages. -/
def unionLang (L₁ L₂ : Lang) : Lang := fun w => L₁ w || L₂ w

/-- `InP` is closed under complement, intersection, and union. -/
theorem inP_boolean_closure {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (compLang L₁) ∧ InP (interLang L₁ L₂) ∧ InP (unionLang L₁ L₂) := by
  obtain ⟨R₁, _, _, hR₁⟩ := h₁
  obtain ⟨R₂, _, _, hR₂⟩ := h₂
  obtain ⟨Tc, hTc⟩ := R₁.notB.exists_clock
  obtain ⟨Ti, hTi⟩ := (R₁.andB R₂).exists_clock
  obtain ⟨Tu, hTu⟩ := (R₁.orB R₂).exists_clock
  refine ⟨⟨R₁.notB, Tc, hTc, fun w => by simp [compLang, hR₁]⟩,
    ⟨R₁.andB R₂, Ti, hTi, fun w => by simp [interLang, hR₁, hR₂]⟩,
    ⟨R₁.orB R₂, Tu, hTu, fun w => by simp [unionLang, hR₁, hR₂]⟩⟩

/-- Intersection preserves sparsity; union of two `c`-sparse languages is `(c + 1)`-sparse. -/
theorem isSparse_inter_and_union {L₁ L₂ : Lang} {c : Nat}
    (h₁ : IsSparse L₁ c) (h₂ : IsSparse L₂ c) :
    IsSparse (interLang L₁ L₂) c ∧ IsSparse (unionLang L₁ L₂) (c + 1) := by
  constructor
  · intro n
    have hsub : sliceSetLang (interLang L₁ L₂) n ⊆ sliceSetLang L₁ n := by
      intro x hx
      simp only [mem_sliceSetLang, interLang, Bool.and_eq_true] at hx ⊢
      exact hx.1
    exact le_trans (Finset.card_le_card hsub) (h₁ n)
  · intro n
    have hsub : sliceSetLang (unionLang L₁ L₂) n ⊆ sliceSetLang L₁ n ∪ sliceSetLang L₂ n := by
      intro x hx
      simp only [mem_sliceSetLang, unionLang, Bool.or_eq_true, Finset.mem_union] at hx ⊢
      exact hx
    have hcard : (sliceSetLang (unionLang L₁ L₂) n).card ≤
        (sliceSetLang L₁ n).card + (sliceSetLang L₂ n).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    cases n with
    | zero =>
      have h1 : (sliceSetLang (unionLang L₁ L₂) 0).card ≤ 1 := by
        calc
          (sliceSetLang (unionLang L₁ L₂) 0).card ≤ (Finset.univ : Finset (BinVec 0)).card :=
            Finset.card_le_univ _
          _ = 1 := by simp
      simpa using h1
    | succ k =>
      have h2le : 2 ≤ k + 1 + 1 := by omega
      calc
        (sliceSetLang (unionLang L₁ L₂) (k + 1)).card ≤
            (k + 1 + 1) ^ c + (k + 1 + 1) ^ c := by linarith [h₁ (k + 1), h₂ (k + 1)]
        _ = 2 * (k + 1 + 1) ^ c := by ring
        _ ≤ (k + 1 + 1) * (k + 1 + 1) ^ c := Nat.mul_le_mul_right _ h2le
        _ = (k + 1 + 1) ^ (c + 1) := (pow_succ' _ c).symm

/-! ## Section 3: Sharpness, Random-Advice Elimination Contrast, and `decide` Witnesses -/

/-- The universal language accepting every binary word. -/
def allWordsLang : Lang := fun _ => true

/-- The universal language lies in `P`. -/
theorem allWordsLang_inP : InP allWordsLang := by
  obtain ⟨T, hT⟩ := (WordProg.const [true]).exists_clock
  exact ⟨.const [true], T, hT, fun _ => rfl⟩

/-- The length-`n` slice of `allWordsLang` has exact cardinality `2 ^ n`. -/
theorem card_sliceSetLang_allWords (n : Nat) : (sliceSetLang allWordsLang n).card = 2 ^ n := by
  have huniv : sliceSetLang allWordsLang n = Finset.univ := by
    ext x
    simp [sliceSetLang, allWordsLang]
  rw [huniv]
  simp [Fintype.card_pi]

/-- **Factor-of-2 Sandwich Sharpness on `{0, 1}^n`.**
There exist a polynomial bound `T` and constant `c₀` such that for every `n ≥ 1`:
1. Every `x ∈ {0, 1}^n` has advice-free `CD^T(x | 1^n) ≤ 2 * n + 4 * Nat.log 2 n + c₀`;
2. Some `x_cd ∈ {0, 1}^n` satisfies `∀ s < n, ¬ CD^T(x_cd | 1^n) s` and some `x_cnd ∈ {0, 1}^n`
   satisfies `∀ s < n, ¬ CND^T(x_cnd | 1^n) s`;
3. Strictly more than half of `{0, 1}^n` satisfy `∀ s < n - 1, ¬ CD^T(x | 1^n) s`. -/
theorem bfl01_factor_two_sandwich_sharpness :
    ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n →
      (∀ x : BinVec n, CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
        (2 * n + 4 * Nat.log 2 n + c₀)) ∧
      ((∃ x : BinVec n, ∀ s < n, ¬ CDLe (fun l => T.eval l) (List.ofFn x) (unary n) s) ∧
        (∃ x : BinVec n, ∀ s < n, ¬ CNDLe (fun l => T.eval l) (List.ofFn x) (unary n) s)) ∧
      (∃ incomp : Finset (BinVec n), 2 ^ n < 2 * incomp.card ∧
        ∀ x ∈ incomp, ∀ s < n - 1, ¬ CDLe (fun l => T.eval l) (List.ofFn x) (unary n) s) := by
  obtain ⟨T, c₀, hsand⟩ := bfl01_advice_free_cd_sandwich allWordsLang_inP
  refine ⟨T, c₀, fun {n} hn => ?_⟩
  have hcard : (sliceSetLang allWordsLang n).card = 2 ^ n := card_sliceSetLang_allWords n
  have h2le : 2 ≤ (sliceSetLang allWordsLang n).card := by
    rw [hcard]
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  obtain ⟨hup, incomp, _, hgt, hnot⟩ := hsand hn h2le
  have hlog : Nat.log 2 (sliceSetLang allWordsLang n).card = n := by
    rw [hcard]
    exact Nat.log_pow (by decide : 1 < 2) n
  rw [hcard] at hgt
  rw [hlog] at hnot
  refine ⟨fun x => ?_, bfl01_incompressible_string_exists (fun l => T.eval l) (unary n) n,
    ⟨incomp, hgt, hnot⟩⟩
  have hmem : x ∈ sliceSetLang allWordsLang n := by simp [sliceSetLang, allWordsLang]
  have hx := hup x hmem
  rwa [hlog] at hx

/-- Concrete 4-bit vector representing `1` (`[true, false, false, false]`, LSB-first). -/
def witVec1 : BinVec 4 := ![true, false, false, false]

/-- Concrete 4-bit vector representing `4` (`[false, false, true, false]`, LSB-first). -/
def witVec4 : BinVec 4 := ![false, false, true, false]

/-- Concrete 4-bit vector representing `7` (`[true, true, true, false]`, LSB-first). -/
def witVec7 : BinVec 4 := ![true, true, true, false]

/-- Concrete 4-bit vector representing `10` (`[false, true, false, true]`, LSB-first). -/
def witVec10 : BinVec 4 := ![false, true, false, true]

/-- Concrete 4-element subset `{1, 4, 7, 10} ⊆ {0, 1}^4`. -/
def witSet4 : Finset (BinVec 4) := {witVec1, witVec4, witVec7, witVec10}

/-- **Kernel-checked prime collision sharpness (`decide`).**
On `witSet4 = {1, 4, 7, 10}`, the prime `p = 3` divides `natDist 4 1 = 3` and collapses ALL four
distinct vectors to the same residue `1 mod 3`, so `p = 3` fails to isolate any element of `witSet4`. -/
theorem witness_prime_collision_mod3 :
    witVec1 ≠ witVec4 ∧
    3 ∣ natDist (natOfBits (List.ofFn witVec4)) (natOfBits (List.ofFn witVec1)) ∧
    natOfBits (List.ofFn witVec1) % 3 = 1 ∧
    natOfBits (List.ofFn witVec4) % 3 = 1 ∧
    natOfBits (List.ofFn witVec7) % 3 = 1 ∧
    natOfBits (List.ofFn witVec10) % 3 = 1 := by
  decide

/-- **Kernel-checked exact prime isolation (`decide`).**
On the same set `witSet4 = {1, 4, 7, 10}`, the prime `p = 5` produces four pairwise distinct
residues `(1, 4, 2, 0)` and isolates every element of `witSet4`. -/
theorem witness_prime_isolation_mod5 :
    Nat.Prime 5 ∧
    (∀ x ∈ witSet4, PrimeIsolates 5 witSet4 x) := by
  dsimp only [PrimeIsolates]
  decide

/-- **Kernel-checked Reed–Solomon Horner collision vs. isolation (`decide`).**
Over `ZMod 17` (`17 > 4 * 4`):
1. Evaluation at `a = 1` collides `witVec1` and `witVec4` (`hornerMod 17 1 = 1` for both);
2. Evaluation at `a = 2` isolates every element of `witSet4`. -/
theorem witness_rs_collision_and_isolation_mod17 :
    Nat.Prime 17 ∧
    witVec1 ≠ witVec4 ∧
    hornerMod 17 1 (List.ofFn witVec1) = hornerMod 17 1 (List.ofFn witVec4) ∧
    (∀ x ∈ witSet4, RSIsolates 17 2 witSet4 x) := by
  dsimp only [RSIsolates]
  decide

/-- Bit length of the random hash-family advice word (`k` Boolean matrices of shape `k × n`)
required by linear-hash-family distinguishing constructions such as Sipser (1983). -/
def sipserLinearHashAdviceBits (k n : Nat) : Nat := k * (k * n)

/-- Advice bit length required by BFL (2001)'s deterministic prime-modulus distinguisher: `0`. -/
def bfl01AdviceBits : Nat := 0

/-- **Random-Advice Elimination Contrast (BFL 2001 vs. Sipser 1983).**
1. BFL (2001) uses `0` advice bits, strictly fewer than the `k * (k * n)` advice bits of a
   `k`-member family of `k × n` linear hash matrices whenever `k ≥ 1` and `n ≥ 1`;
2. Every `L ∈ P` still achieves `CD^T(x | 1^n) ≤ 2 * Nat.log 2 |L^{=n}| + 4 * Nat.log 2 n + c₀`
   on the pure length conditioning `unary n`, with zero advice string. -/
theorem bfl01_vs_sipser83_advice_elimination :
    (∀ k n : Nat, 1 ≤ k → 1 ≤ n → bfl01AdviceBits < sipserLinearHashAdviceBits k n) ∧
    (∀ L : Lang, InP L → ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n →
      ∀ x ∈ sliceSetLang L n,
        CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
          (2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + c₀)) := by
  refine ⟨fun k n hk hn => ?_, fun _ hL => bfl01_advice_free_cd_upper_bound hL⟩
  unfold bfl01AdviceBits sipserLinearHashAdviceBits
  exact Nat.mul_pos hk (Nat.mul_pos hk hn)

/-! ## Section 4: Exact Sparsity Biconditionals, `P = NP` Collapses, and Closure Properties -/

/-- Any language whose length-`n` strings all have `CND^t(x | 1^n) ≤ a * log₂(n + 1) + b` is
automatically sparse (with explicit sparsity exponent `a + b + 1`), by injectivity of
`NDistinguishes`. -/
theorem bfl01_log_cnd_implies_sparse {L : Lang} {t : Nat → Nat} {a b : Nat}
    (hlog : ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CNDLe t (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b)) :
    IsSparse L (a + (b + 1)) := by
  classical
  intro n
  cases n with
  | zero =>
    have hle1 : (sliceSetLang L 0).card ≤ 1 := by
      calc
        (sliceSetLang L 0).card ≤ (Finset.univ : Finset (BinVec 0)).card := Finset.card_le_univ _
        _ = 1 := by simp
    simpa using hle1
  | succ k =>
    let n := k + 1
    let S : Finset Word := (sliceSetLang L n).image List.ofFn
    let bound : Nat := a * Nat.log 2 (n + 1) + b
    have hcard_eq : S.card = (sliceSetLang L n).card :=
      Finset.card_image_of_injective _ List.ofFn_injective
    have hsub : S.filter (fun w => ∃ s < bound + 1, CNDLe t w (unary n) s) = S := by
      ext w
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hw
      simp only [S, Finset.mem_image] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨bound, Nat.lt_succ_self bound, hlog (Nat.succ_pos k) x hx⟩
    have hlt : S.card < 2 ^ (bound + 1) := by
      have hcnt := card_cnd_lt_bound t (unary n) S (bound + 1)
      rwa [hsub] at hcnt
    have hpow_log : 2 ^ (a * Nat.log 2 (n + 1)) ≤ (n + 1) ^ a := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) a
    have h2pow : 2 ^ (b + 1) ≤ (n + 1) ^ (b + 1) :=
      Nat.pow_le_pow_left (by omega) (b + 1)
    have hsplit : 2 ^ (bound + 1) = 2 ^ (b + 1) * 2 ^ (a * Nat.log 2 (n + 1)) := by
      dsimp only [bound]
      rw [show a * Nat.log 2 (n + 1) + b + 1 = (b + 1) + a * Nat.log 2 (n + 1) by omega, pow_add]
    have hbound_le : 2 ^ (bound + 1) ≤ (n + 1) ^ (a + (b + 1)) := by
      calc
        2 ^ (bound + 1) = 2 ^ (b + 1) * 2 ^ (a * Nat.log 2 (n + 1)) := hsplit
        _ ≤ (n + 1) ^ (b + 1) * (n + 1) ^ a := Nat.mul_le_mul h2pow hpow_log
        _ = (n + 1) ^ (a + (b + 1)) := by rw [mul_comm, ← pow_add]
    exact le_trans (le_of_lt (by simpa [n, hcard_eq] using hlt)) (by simpa [n] using hbound_le)

/-- Any language whose length-`n` strings all have `CD^t(x | 1^n) ≤ a * log₂(n + 1) + b` is
automatically sparse (with explicit sparsity exponent `a + b + 1`), by injectivity of
`Distinguishes`. -/
theorem bfl01_log_cd_implies_sparse {L : Lang} {t : Nat → Nat} {a b : Nat}
    (hlog : ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CDLe t (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b)) :
    IsSparse L (a + (b + 1)) := by
  classical
  intro n
  cases n with
  | zero =>
    have hle1 : (sliceSetLang L 0).card ≤ 1 := by
      calc
        (sliceSetLang L 0).card ≤ (Finset.univ : Finset (BinVec 0)).card := Finset.card_le_univ _
        _ = 1 := by simp
    simpa using hle1
  | succ k =>
    let n := k + 1
    let S : Finset Word := (sliceSetLang L n).image List.ofFn
    let bound : Nat := a * Nat.log 2 (n + 1) + b
    have hcard_eq : S.card = (sliceSetLang L n).card :=
      Finset.card_image_of_injective _ List.ofFn_injective
    have hsub : S.filter (fun w => ∃ s < bound + 1, CDLe t w (unary n) s) = S := by
      ext w
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hw
      simp only [S, Finset.mem_image] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨bound, Nat.lt_succ_self bound, hlog (Nat.succ_pos k) x hx⟩
    have hlt : S.card < 2 ^ (bound + 1) := by
      have hcnt := card_cd_lt_bound t (unary n) S (bound + 1)
      rwa [hsub] at hcnt
    have hpow_log : 2 ^ (a * Nat.log 2 (n + 1)) ≤ (n + 1) ^ a := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) a
    have h2pow : 2 ^ (b + 1) ≤ (n + 1) ^ (b + 1) :=
      Nat.pow_le_pow_left (by omega) (b + 1)
    have hsplit : 2 ^ (bound + 1) = 2 ^ (b + 1) * 2 ^ (a * Nat.log 2 (n + 1)) := by
      dsimp only [bound]
      rw [show a * Nat.log 2 (n + 1) + b + 1 = (b + 1) + a * Nat.log 2 (n + 1) by omega, pow_add]
    have hbound_le : 2 ^ (bound + 1) ≤ (n + 1) ^ (a + (b + 1)) := by
      calc
        2 ^ (bound + 1) = 2 ^ (b + 1) * 2 ^ (a * Nat.log 2 (n + 1)) := hsplit
        _ ≤ (n + 1) ^ (b + 1) * (n + 1) ^ a := Nat.mul_le_mul h2pow hpow_log
        _ = (n + 1) ^ (a + (b + 1)) := by rw [mul_comm, ← pow_add]
    exact le_trans (le_of_lt (by simpa [n, hcard_eq] using hlt)) (by simpa [n] using hbound_le)

/-- **Exact BFL (2001) Characterization of Sparse Sets in `P` via `CD^{poly}`.**
For every language `L ∈ P`, `L` is sparse if and only if every `x ∈ L^{=n}` (`n ≥ 1`) has
logarithmic deterministic distinguishing complexity `CD^T(x | 1^n) ≤ a * log₂(n + 1) + b` for
some polynomial clock `T` and constants `a, b`. -/
theorem bfl01_inP_sparse_iff_log_cd {L : Lang} (hL : InP L) :
    (∃ c : Nat, IsSparse L c) ↔
      ∃ (T : PolyBound) (a b : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
        CDLe (fun l => T.eval l) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b) := by
  constructor
  · rintro ⟨c, hsp⟩
    obtain ⟨T, c₀, hcd⟩ := bfl01_sparse_inP_log_cd hL hsp
    exact ⟨T, 2 * c + 4, c₀, hcd⟩
  · rintro ⟨T, a, b, hlog⟩
    exact ⟨a + (b + 1), bfl01_log_cd_implies_sparse hlog⟩

/-- **Exact BFL (2001) Characterization of Sparse Sets in `NP` via `CND^{poly}`.**
For every language `L ∈ NP`, `L` is sparse if and only if every `x ∈ L^{=n}` (`n ≥ 1`) has
logarithmic nondeterministic distinguishing complexity `CND^T(x | 1^n) ≤ a * log₂(n + 1) + b` for
some polynomial clock `T` and constants `a, b`. -/
theorem bfl01_inNP_sparse_iff_log_cnd {L : Lang} (hL : InNP L) :
    (∃ c : Nat, IsSparse L c) ↔
      ∃ (T : PolyBound) (a b : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
        CNDLe (fun l => T.eval l) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b) := by
  constructor
  · rintro ⟨c, hsp⟩
    obtain ⟨T, c₀, hcnd⟩ := bfl01_sparse_inNP_log_cnd hL hsp
    exact ⟨T, 2 * c + 4, c₀, hcnd⟩
  · rintro ⟨T, a, b, hlog⟩
    exact ⟨a + (b + 1), bfl01_log_cnd_implies_sparse hlog⟩

/-- Uniform hypothesis asserting that polynomial-time generation complexity `C^{poly}(x | 1^n)` is
bounded by `O(CND^{poly}(x | 1^n) + log n)`. -/
def CNDImpliesCUniform : Prop :=
  ∀ t : PolyBound, ∃ (t' : PolyBound) (α β : Nat),
    ∀ {x : Word} {n s : Nat}, x.length = n →
      CNDLe (fun l => t.eval l) x (unary n) s →
        CLe (t'.eval n) x (unary n) (α * s + α * Nat.log 2 (n + 1) + β)

/-- Every word `x` has generation complexity at most `|x| + O(1)` from any conditional input `y`,
witnessed by the first-projection program `.fst` with data payload `x`. -/
theorem bfl01_c_trivial_upper_bound (x y : Word) :
    CLe (4 * x.length + 2 * y.length + 4) x y (x.length + (encodeProg .fst).length) := by
  refine ⟨encodeProg .fst ++ x, ?_, ?_⟩
  · simp [Nat.add_comm]
  · have hcost : WordProg.fst.cost (pairWord x y) ≤ 4 * x.length + 2 * y.length + 4 := by
      simp only [WordProg.cost, pairWord_length]
      omega
    have hrun := runUniv_encode .fst x y (4 * x.length + 2 * y.length + 4) hcost
    simpa [WordProg.eval] using hrun

/-- `CNDImpliesCUniform` implies `CDImpliesCUniform`, because every deterministic distinguisher of
size `s ≤ n` compiles to a nondeterministic distinguisher of size `s + 53` with uniform polynomial
time overhead, while strings with `s > n` are trivially generated in length `n + O(1)`. -/
theorem cndImpliesCUniform_implies_cdImpliesCUniform (h : CNDImpliesCUniform) :
    CDImpliesCUniform := by
  intro t
  let tNd : PolyBound :=
    t.add (((PolyBound.const 26).mul PolyBound.lin).add (PolyBound.const 32))
  obtain ⟨t', α, β, hC_of_CND⟩ := h tNd
  let α' : Nat := max α 1
  let β' : Nat := max (α * 53 + β) (encodeProg .fst).length
  let t'' : PolyBound := t'.add ((PolyBound.const 6).mul PolyBound.lin)
  have ht'_le : ∀ n, t'.eval n ≤ t''.eval n := by
    intro n
    have h1 := t'.eval_add_le ((PolyBound.const 6).mul PolyBound.lin) n
    dsimp only [t'']
    omega
  have htriv_le : ∀ n, 4 * n + 2 * n + 4 ≤ t''.eval n := by
    intro n
    have h1 := t'.eval_add_le ((PolyBound.const 6).mul PolyBound.lin) n
    simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin] at h1
    dsimp only [t'']
    omega
  refine ⟨t'', α', β', fun {x n s} hxlen hcd => ?_⟩
  by_cases hsn : s ≤ n
  · -- Case `s ≤ n`: compile the deterministic distinguisher into `ndFromDetProg` under `tNd`.
    obtain ⟨p, hp, hdist⟩ := hcd
    obtain ⟨outx, hrunx, _⟩ := hdist x
    obtain ⟨P, data, rfl, _, _⟩ := (runUniv_eq_some_iff p _ _ outx).mp hrunx
    rw [List.length_append] at hp
    have hrun_all : ∀ z w : Word,
        ∃ out : Word,
          runUniv (encodeProg (ndFromDetProg P) ++ data) (pairWord (pairWord z w) (unary n))
            (tNd.eval (pairWord (pairWord z w) (unary n)).length) = some out ∧
          wordToBool out = decide (z = x) := by
      intro z w
      obtain ⟨out, hrunz, hout⟩ := hdist z
      obtain ⟨P', data', heq, hc', hval'⟩ := (runUniv_eq_some_iff _ _ _ out).mp hrunz
      have hdec1 := decodeProg_encodeProg P data
      have hdec2 := decodeProg_encodeProg P' data'
      rw [heq] at hdec1
      rw [hdec2] at hdec1
      simp only [Option.some.injEq, Prod.mk.injEq] at hdec1
      obtain ⟨hP, hD⟩ := hdec1
      rw [hP, hD] at hc' hval'
      let L := (pairWord (pairWord z w) (unary n)).length
      have hlen_le : (pairWord z (unary n)).length ≤ L := by
        dsimp only [L]
        simp only [pairWord_length]
        omega
      have hn_le_L : n ≤ L := by
        dsimp only [L]
        simp only [pairWord_length, unary_length]
        omega
      have ht_le : t.eval (pairWord z (unary n)).length ≤ t.eval L := t.mono hlen_le
      have htNd_ge : t.eval L + 26 * L + 32 ≤ tNd.eval L := by
        dsimp only [tNd]
        have ha := t.eval_add_le
          (((PolyBound.const 26).mul PolyBound.lin).add (PolyBound.const 32)) L
        have hb := ((PolyBound.const 26).mul PolyBound.lin).eval_add_le (PolyBound.const 32) L
        simp only [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_lin] at hb
        omega
      have hcost := cost_ndFromDetProg_le P data z w (unary n)
      dsimp only at hc'
      refine ⟨out, ?_, hout⟩
      rw [← hval', ← eval_ndFromDetProg P data z w (unary n)]
      apply runUniv_encode
      change (ndFromDetProg P).cost (pairWord data (pairWord (pairWord z w) (unary n))) ≤ tNd.eval L
      dsimp only [L] at ht_le htNd_ge hn_le_L ⊢
      omega
    have hcnd : CNDLe (fun l => tNd.eval l) x (unary n) (s + 53) := by
      refine ⟨encodeProg (ndFromDetProg P) ++ data, ?_, ?_, ?_⟩
      · rw [List.length_append, encodeProg_ndFromDetProg_length]
        omega
      · obtain ⟨out, hrun, hout⟩ := hrun_all x []
        exact ⟨[], Nat.zero_le _, out, hrun, by simpa using hout⟩
      · intro z w hne _
        obtain ⟨out, hrun, hout⟩ := hrun_all z w
        exact ⟨out, hrun, by simpa [hne] using hout⟩
    have hcx := hC_of_CND hxlen hcnd
    have hs_le : α * (s + 53) + α * Nat.log 2 (n + 1) + β ≤
        α' * s + α' * Nat.log 2 (n + 1) + β' := by
      have hα : α ≤ α' := le_max_left α 1
      have hβ : α * 53 + β ≤ β' := le_max_left _ _
      have hm1 : α * s ≤ α' * s := Nat.mul_le_mul_right s hα
      have hm2 : α * Nat.log 2 (n + 1) ≤ α' * Nat.log 2 (n + 1) :=
        Nat.mul_le_mul_right (Nat.log 2 (n + 1)) hα
      have hring : α * (s + 53) + α * Nat.log 2 (n + 1) + β =
          α * s + α * Nat.log 2 (n + 1) + (α * 53 + β) := by ring
      omega
    exact hcx.mono hs_le (ht'_le n)
  · -- Case `n < s`: directly generate `x` via `bfl01_c_trivial_upper_bound`.
    have htriv := bfl01_c_trivial_upper_bound x (unary n)
    rw [hxlen, unary_length] at htriv
    have hα1 : 1 ≤ α' := le_max_right α 1
    have hβ1 : (encodeProg .fst).length ≤ β' := le_max_right _ _
    have hs_le : n + (encodeProg .fst).length ≤ α' * s + α' * Nat.log 2 (n + 1) + β' := by
      have h1 : s ≤ α' * s := by
        calc
          s = 1 * s := (Nat.one_mul s).symm
          _ ≤ α' * s := Nat.mul_le_mul_right s hα1
      omega
    exact htriv.mono hs_le (htriv_le n)

/-- **Collapse of Sparse `NP` Under `P = NP`.**
If `InNP ⊆ InP`, then every `c`-sparse language `L ∈ NP` has logarithmic deterministic
distinguishing complexity `CD^T(x | 1^n) ≤ (2 * c + 4) * log₂(n + 1) + c₀`; if in addition
`CDImpliesCUniform` holds, then every sparse `L ∈ NP` is `P`-printable. -/
theorem bfl01_p_eq_np_sparse_inNP_collapse (hPNP : ∀ L : Lang, InNP L → InP L)
    {L : Lang} {c : Nat} (hL : InNP L) (hsp : IsSparse L c) :
    (∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
        ((2 * c + 4) * Nat.log 2 (n + 1) + c₀)) ∧
    (CDImpliesCUniform → IsPPrintable L) := by
  have hP : InP L := hPNP L hL
  exact ⟨bfl01_sparse_inP_log_cd hP hsp,
    fun hEq => (bfl01_c_eq_cd_implies_sparseP_printable hEq hP hsp).2⟩

/-- **Sparse `NP` Compression Under `C^{poly} = O(CND^{poly} + log n)`.**
Without assuming `P = NP`, if `CNDImpliesCUniform` holds then every `c`-sparse `L ∈ NP` has
logarithmic generation complexity `C^{t'(n)}(x | 1^n) ≤ a * log₂(n + 1) + b` on every `n ≥ 1`. -/
theorem bfl01_cnd_eq_c_implies_sparseNP_log_c (hEq : CNDImpliesCUniform)
    {L : Lang} {c : Nat} (hL : InNP L) (hsp : IsSparse L c) :
    ∃ (t' : PolyBound) (a b : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CLe (t'.eval n) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b) := by
  obtain ⟨T_cnd, c₀, hlog_cnd⟩ := bfl01_sparse_inNP_log_cnd hL hsp
  obtain ⟨t', α, β, hC_of_CND⟩ := hEq T_cnd
  refine ⟨t', α * (2 * c + 4) + α, α * c₀ + β, fun {n} hn x hx => ?_⟩
  have hcx := hC_of_CND (by simp : (List.ofFn x).length = n) (hlog_cnd hn x hx)
  have hs_le : α * ((2 * c + 4) * Nat.log 2 (n + 1) + c₀) + α * Nat.log 2 (n + 1) + β ≤
      (α * (2 * c + 4) + α) * Nat.log 2 (n + 1) + (α * c₀ + β) := by
    have hring : α * ((2 * c + 4) * Nat.log 2 (n + 1) + c₀) + α * Nat.log 2 (n + 1) + β =
        (α * (2 * c + 4) + α) * Nat.log 2 (n + 1) + (α * c₀ + β) := by ring
    omega
  exact hcx.mono hs_le le_rfl

/-- **`P`-Printable Closure Properties.**
1. Intersecting any `P`-printable language with any language in `P` yields a `P`-printable language.
2. The union of two `P`-printable languages is `P`-printable. -/
theorem bfl01_p_printable_closure {L₁ L₂ : Lang} (h₁ : IsPPrintable L₁) :
    (InP L₂ → IsPPrintable (interLang L₁ L₂)) ∧
    (IsPPrintable L₂ → IsPPrintable (unionLang L₁ L₂)) := by
  rw [bfl01_p_printable_iff_inP_and_log_c] at h₁
  obtain ⟨hP₁, t₁, a₁, b₁, hC₁⟩ := h₁
  constructor
  · intro hP₂
    rw [bfl01_p_printable_iff_inP_and_log_c]
    refine ⟨(inP_boolean_closure hP₁ hP₂).2.1, t₁, a₁, b₁, fun n x hx => ?_⟩
    simp only [mem_sliceSetLang, interLang, Bool.and_eq_true] at hx
    exact hC₁ n x ((mem_sliceSetLang L₁ n x).mpr hx.1)
  · intro h₂
    rw [bfl01_p_printable_iff_inP_and_log_c] at h₂ ⊢
    obtain ⟨hP₂, t₂, a₂, b₂, hC₂⟩ := h₂
    refine ⟨(inP_boolean_closure hP₁ hP₂).2.2, t₁.add t₂, max a₁ a₂, max b₁ b₂, fun n x hx => ?_⟩
    simp only [mem_sliceSetLang, unionLang, Bool.or_eq_true] at hx
    have hsum := t₁.eval_add_le t₂ n
    rcases hx with hL₁ | hL₂
    · have hbase := hC₁ n x ((mem_sliceSetLang L₁ n x).mpr hL₁)
      have hle_a : a₁ * Nat.log 2 (n + 1) ≤ max a₁ a₂ * Nat.log 2 (n + 1) :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      have hle_b : b₁ ≤ max b₁ b₂ := le_max_left _ _
      exact hbase.mono (by omega) (by omega)
    · have hbase := hC₂ n x ((mem_sliceSetLang L₂ n x).mpr hL₂)
      have hle_a : a₂ * Nat.log 2 (n + 1) ≤ max a₁ a₂ * Nat.log 2 (n + 1) :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
      have hle_b : b₂ ≤ max b₁ b₂ := le_max_right _ _
      exact hbase.mono (by omega) (by omega)

/-- **Dense-Slice Incompressibility Lower Bound.**
For any language `L` and length `n`, if `2 ^ k ≤ |L^{=n}|` with `1 ≤ k`, then for EVERY time
bound `t : Nat → Nat`:
1. Strictly more than half the strings in `L^{=n}` satisfy `∀ s < k - 1, ¬ CND^t(x | 1^n) s`;
2. Strictly more than half the strings in `L^{=n}` satisfy `∀ s < k - 1, ¬ CD^t(x | 1^n) s`. -/
theorem bfl01_dense_slice_incompressibility (t : Nat → Nat) (L : Lang) {n k : Nat} (hk : 1 ≤ k)
    (hdense : 2 ^ k ≤ (sliceSetLang L n).card) :
    (∃ incomp : Finset (BinVec n),
      incomp ⊆ sliceSetLang L n ∧
      (sliceSetLang L n).card < 2 * incomp.card ∧
      ∀ x ∈ incomp, ∀ s < k - 1, ¬ CNDLe t (List.ofFn x) (unary n) s) ∧
    (∃ incomp : Finset (BinVec n),
      incomp ⊆ sliceSetLang L n ∧
      (sliceSetLang L n).card < 2 * incomp.card ∧
      ∀ x ∈ incomp, ∀ s < k - 1, ¬ CDLe t (List.ofFn x) (unary n) s) := by
  classical
  let S : Finset Word := (sliceSetLang L n).image List.ofFn
  have hcardS : S.card = (sliceSetLang L n).card :=
    Finset.card_image_of_injective _ List.ofFn_injective
  have h2le : 2 ≤ S.card := by
    rw [hcardS]
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      _ ≤ (sliceSetLang L n).card := hdense
  obtain ⟨⟨incompCnd, hsubCnd, hgtCnd, hnotCnd⟩, ⟨incompCd, hsubCd, hgtCd, hnotCd⟩⟩ :=
    bfl01_counting_lower_bound t (unary n) S h2le
  have hk_le : k ≤ Nat.log 2 S.card := by
    rw [hcardS]
    calc
      k = Nat.log 2 (2 ^ k) := (Nat.log_pow (by decide : 1 < 2) k).symm
      _ ≤ Nat.log 2 (sliceSetLang L n).card := Nat.log_mono_right hdense
  have liftSet : ∀ W : Finset Word, W ⊆ S → S.card < 2 * W.card →
      ∃ V : Finset (BinVec n), V ⊆ sliceSetLang L n ∧ (sliceSetLang L n).card < 2 * V.card ∧
        ∀ x ∈ V, List.ofFn x ∈ W := by
    intro W hsub hgt
    let V : Finset (BinVec n) := (sliceSetLang L n).filter fun x => List.ofFn x ∈ W
    have himg : V.image List.ofFn = W := by
      ext w
      simp only [Finset.mem_image, V, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxw⟩, rfl⟩
        exact hxw
      · intro hw
        have hwS : w ∈ S := hsub hw
        simp only [S, Finset.mem_image] at hwS
        obtain ⟨x, hx, rfl⟩ := hwS
        exact ⟨x, ⟨hx, hw⟩, rfl⟩
    have hcard_eq : V.card = W.card := by
      rw [← Finset.card_image_of_injective V List.ofFn_injective, himg]
    exact ⟨V, Finset.filter_subset _ _, by omega, fun x hx => (Finset.mem_filter.mp hx).2⟩
  obtain ⟨Vcnd, hVcnd_sub, hVcnd_gt, hVcnd_mem⟩ := liftSet incompCnd hsubCnd hgtCnd
  obtain ⟨Vcd, hVcd_sub, hVcd_gt, hVcd_mem⟩ := liftSet incompCd hsubCd hgtCd
  exact ⟨⟨Vcnd, hVcnd_sub, hVcnd_gt, fun x hx s hs => hnotCnd (List.ofFn x) (hVcnd_mem x hx) s (by omega)⟩,
    ⟨Vcd, hVcd_sub, hVcd_gt, fun x hx s hs => hnotCd (List.ofFn x) (hVcd_mem x hx) s (by omega)⟩⟩

/-- **Exact prime-pair payload round-trip witness.**
Verifies on `(p, r) = (5, 1)` that `primePairPayload 5 1` has length at most `6` and decodes back
to `p = 5` and `r = 1` via `halfFst` and `halfSnd`. -/
theorem witness_primePairPayload_roundtrip :
    (primePairPayload 5 1).length ≤ 6 ∧
    natOfBits (halfFst (primePairPayload 5 1)) = 5 ∧
    natOfBits (halfSnd (primePairPayload 5 1)) = 1 := by
  refine ⟨?_, natOfBits_halfFst_primePairPayload 5 1,
    natOfBits_halfSnd_primePairPayload (by decide : 1 < 5)⟩
  have hlen : (natToBits 5).length ≤ 3 :=
    natToBits_length_le_of_lt_two_pow (by decide : 5 < 2 ^ 3)
  simp only [primePairPayload, List.length_append, natToBitsPad_length]
  omega

/-- **Master Theorem (File 3): BFL (2001) Applications, Characterizations, and Sharpness.**
Packages:
1. Exact characterization `L ∈ P` is sparse iff `CD^{poly}(x | 1^n) = O(log n)`;
2. Exact characterization `L ∈ NP` is sparse iff `CND^{poly}(x | 1^n) = O(log n)`;
3. Collapse `CDImpliesCUniform → ∀ L ∈ P` sparse, `IsPPrintable L`;
4. Unconditional `P`-printability of every tally language in `P`;
5. Factor-of-2 sandwich sharpness on `{0, 1}^n` and concrete kernel-checked isolation witnesses. -/
theorem bfl01_collapse_applications_and_sharpness_master :
    (∀ L : Lang, InP L →
      ((∃ c : Nat, IsSparse L c) ↔
        ∃ (T : PolyBound) (a b : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
          CDLe (fun l => T.eval l) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b))) ∧
    (∀ L : Lang, InNP L →
      ((∃ c : Nat, IsSparse L c) ↔
        ∃ (T : PolyBound) (a b : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
          CNDLe (fun l => T.eval l) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b))) ∧
    (CDImpliesCUniform → ∀ {L : Lang} {c : Nat}, InP L → IsSparse L c → IsPPrintable L) ∧
    (∀ {L : Lang}, InP L → IsTally L → IsPPrintable L) ∧
    (Nat.Prime 5 ∧ (∀ x ∈ witSet4, PrimeIsolates 5 witSet4 x)) ∧
    (Nat.Prime 17 ∧ (∀ x ∈ witSet4, RSIsolates 17 2 witSet4 x)) := by
  refine ⟨fun _ hL => bfl01_inP_sparse_iff_log_cd hL,
    fun _ hL => bfl01_inNP_sparse_iff_log_cnd hL,
    fun hEq {_ _} hL hsp => (bfl01_c_eq_cd_implies_sparseP_printable hEq hL hsp).2,
    fun {_} hL hT => bfl01_tally_inP_isPPrintable hL hT,
    witness_prime_isolation_mod5,
    ⟨witness_rs_collision_and_isolation_mod17.1,
      witness_rs_collision_and_isolation_mod17.2.2.2⟩⟩

end PNP.BFL01