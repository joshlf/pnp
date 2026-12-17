/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.DvorakKoucky21CardModelCore
import PNP.DvorakKoucky21BarringtonSimTheorem
import PNP.DvorakKoucky21TMSimAndEncodingsTheorem
import PNP.DvorakKoucky21SpaceAndRWTheorem
import PNP.CF91A5CommutatorAndSafeStorageCore
/-!
# Dvořák–Koucký (STACS 2021): Theorem 10 — Read-Write Constant-Auxiliary-Card Protocols

Formalizes Section 4.1 (Theorem 10) of Pavel Dvořák and Michal Koucký, *"Barrington Plays Cards:
The Complexity of Card-Based Protocols"*, *STACS 2021*, LIPIcs Vol. 187, pp. 26:1–26:17
(`doi:10.4230/LIPIcs.STACS.2021.26`, `arXiv:2010.08445v1`): read-write classes (`InRWCardSPTime`,
`InRWCardSP`, `InRWCardSPConst`), `thm10Lang` and `[DK21-E5]` refutation, conditional virtual-memory
ops (`CondRWOp`, `IsCondWriteProg`, `rwProg_preserves_when_c_true`), reusable `pbp5Prog` and
`vTMSimAndCleanProg` (`[DK21-E6]` budget, `[DK21-P2-2]` cleanup), and **Theorem 10** (`24` cards).
-/
set_option autoImplicit false
namespace PNP.DvorakKoucky21RWConstAuxTheorem
open PNP.DvorakKoucky21CardModelCore PNP.DvorakKoucky21BarringtonSimTheorem
open PNP.DvorakKoucky21TMSimAndEncodingsTheorem PNP.DvorakKoucky21SpaceAndRWTheorem
open PNP.CF91A5CommutatorAndSafeStorageCore
/-! ## Section 1: Read-Write Protocol Classes, `thm10Lang`, and `[DK21-E5]` Refutation -/
/-- Time-parameterized read-write input-restoring secure card protocol class (`s n` aux cards, `≤ T n` steps). -/
def InRWCardSPTime (s T : ℕ → ℕ) (L : BoolLang) : Prop :=
  ∃ c : ℕ, ∃ hc : 2 ≤ c, ∃ (proto : ∀ n, ObliviousProtocol c (2 * n) (2 * s n)),
    (∀ n, (proto n).steps ≤ T n) ∧ (∀ n, Computes (proto n) (encodeInput2CardC hc) (L n)) ∧
    (∀ n, CommittedSecure (proto n) (encodeInput2CardC hc)) ∧
    (∀ n, IsInputRestoring (proto n) (encodeInput2CardC hc)) ∧ (∀ n, WorkOutputOnly (proto n))
/-- Polynomial-length read-write input-restoring secure card protocol class (`s n` auxiliary cards). -/
def InRWCardSP (s : ℕ → ℕ) (L : BoolLang) : Prop :=
  ∃ c : ℕ, ∃ hc : 2 ≤ c, ∃ (proto : ∀ n, ObliviousProtocol c (2 * n) (2 * s n)),
    PolyBounded (fun n => (proto n).steps) ∧ (∀ n, Computes (proto n) (encodeInput2CardC hc) (L n)) ∧
    (∀ n, CommittedSecure (proto n) (encodeInput2CardC hc)) ∧
    (∀ n, IsInputRestoring (proto n) (encodeInput2CardC hc)) ∧ (∀ n, WorkOutputOnly (proto n))
/-- Constant-auxiliary-card read-write protocol class `RW-SP`. -/
def InRWCardSPConst (L : BoolLang) : Prop := ∃ s : ℕ, InRWCardSP (fun _ => s) L
/-- Disjunction of the trailing `B` suffix bits `x[n - B .. n - 1]`; `false` iff the suffix is `0^B`. -/
def suffixOr {n : ℕ} (B : ℕ) (hB : B ≤ n) (x : Fin n → Bool) : Bool :=
  decide (∃ j : Fin B, x ⟨n - B + j.val, by omega⟩ = true)
/-- Prefix slice `x[0 .. n - B - 1]` of length `n - B`. -/
def prefixBits {n : ℕ} (B : ℕ) (hB : B ≤ n) (x : Fin n → Bool) : Fin (n - B) → Bool := fun i => x ⟨i.val, by omega⟩
/-- Theorem 10 combined language: `g n x` when `suffixOr = true`, else `h (n - B n) (prefixBits ...)`. -/
def thm10Lang (B : ℕ → ℕ) (hB : ∀ n, B n ≤ n) (g h : BoolLang) : BoolLang :=
  fun n x => if suffixOr (B n) (hB n) x then g n x else h (n - B n) (prefixBits (B n) (hB n) x)
/-- **Negative Control (`[DK21-E5]`):** Refutes literal `SEL(c, a, d)` / `SEL(c, h, g)` inversions on `n = 6, B = 3`. -/
theorem dk21_e5_thm10_sel_inversion_refutation :
    let x₁ : Fin 6 → Bool := fun i => decide (i.val < 3 ∨ i.val = 4)
    let x₂ : Fin 6 → Bool := fun i => decide (i.val < 3)
    let c₁ := suffixOr 3 (by decide) x₁; let c₂ := suffixOr 3 (by decide) x₂
    let d := x₁ ⟨3, by decide⟩; let a := true; let gVal := true; let hVal := false
    c₁ = true ∧ c₂ = false ∧ selBool c₁ a d ≠ d ∧ selBool c₁ d a = d ∧ selBool c₁ hVal gVal ≠ gVal ∧
    selBool c₂ hVal gVal ≠ hVal ∧ (∀ c d' a', selBool c d' a' = if c then d' else a') ∧
    (∀ c g' h', selBool c g' h' = if c then g' else h') := by decide
/-- Polynomial bound composition with any bounded index map `a n ≤ n`. -/
theorem polyBounded_comp_le {f a : ℕ → ℕ} (hf : PolyBounded f) (ha : ∀ n, a n ≤ n) :
    PolyBounded (fun n => f (a n)) := by
  obtain ⟨c, k, hck⟩ := hf
  exact ⟨c, k, fun n => le_trans (hck (a n)) (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by have := ha n; omega) k))⟩
/-- Monotonicity of `Nat.clog 2`. -/
theorem clog2_mono {a b : ℕ} (hab : a ≤ b) : Nat.clog 2 a ≤ Nat.clog 2 b :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_trans hab (Nat.le_pow_clog (by decide) b))
/-! ## Section 2: Conditional Virtual-Memory Ops, `IsCondWriteProg`, and Lowering to `CardOp` -/
/-- Dedicated physical registers inside the constant `R = 16` bank (`24` auxiliary cards). -/
abbrev rC : Fin 16 := 0
/-- Register storing `g n x` (preserved by `vTMSimAndCleanProg`). -/
abbrev rG : Fin 16 := 1
/-- Register storing TM acceptance bit `h (n - B) prefix`. -/
abbrev rH : Fin 16 := 2
/-- Final output register `SEL(rC, rG, rH)`. -/
abbrev rOut : Fin 16 := 3
/-- Exclusive scratch register for lowering `condWriteVirt` into `vCondWriteCard`. -/
abbrev rD : Fin 16 := 15
private abbrev rInVal : Fin 16 := 4
private abbrev rInEnd : Fin 16 := 5
private abbrev rTapeV : Fin 16 := 6
private abbrev rNewSym : Fin 16 := 7
private abbrev rDIn0 : Fin 16 := 8
private abbrev rDIn1 : Fin 16 := 9
private abbrev rDWk0 : Fin 16 := 10
private abbrev rDWk1 : Fin 16 := 11
private abbrev rEq : Fin 16 := 12
private abbrev rTmp : Fin 16 := 13
private abbrev rBit : Fin 16 := 14
/-- Conditional read-write instruction set over `m` prefix bits, `B` virtual bits, and `R` registers. -/
inductive CondRWOp (m B R : ℕ) where
  | const (dst : Fin R) (b : Bool)
  | not (r : Fin R)
  | copy (src dst : Fin R) (hne : src ≠ dst)
  | sel (dst c t f : Fin R)
  | readPrefix (i : ℕ) (hi : i < m) (dst : Fin R)
  | readVirt (j : ℕ) (hj : j < B) (dst : Fin R)
  | condWriteVirt (j : ℕ) (hj : j < B) (cReg valReg : Fin R)
/-- Evaluates one `CondRWOp` on `(vMem, regs)` with read-only prefix `xP`. -/
def evalCondRWOp {m B R : ℕ} (xP : Fin m → Bool) (op : CondRWOp m B R)
    (st : (Fin B → Bool) × (Fin R → Bool)) : (Fin B → Bool) × (Fin R → Bool) :=
  let (vM, regs) := st
  match op with
  | .const dst b => (vM, fun r => if r = dst then b else regs r)
  | .not r₀ => (vM, fun r => if r = r₀ then !(regs r₀) else regs r)
  | .copy src dst _ => (vM, fun r => if r = dst then regs src else regs r)
  | .sel dst c t f => (vM, fun r => if r = dst then selBool (regs c) (regs t) (regs f) else regs r)
  | .readPrefix i hi dst => (vM, fun r => if r = dst then xP ⟨i, hi⟩ else regs r)
  | .readVirt j hj dst => (vM, fun r => if r = dst then vM ⟨j, hj⟩ else regs r)
  | .condWriteVirt j hj cReg valReg =>
      (fun k => if k = ⟨j, hj⟩ then selBool (regs cReg) (vM ⟨j, hj⟩) (regs valReg) else vM k, regs)
/-- Evaluates a sequence of `CondRWOp` instructions on `(vMem, regs)`. -/
def evalCondRWProg {m B R : ℕ} (xP : Fin m → Bool) :
    List (CondRWOp m B R) → (Fin B → Bool) × (Fin R → Bool) → (Fin B → Bool) × (Fin R → Bool)
  | [], st => st | op :: rest, st => evalCondRWProg xP rest (evalCondRWOp xP op st)
/-- Sequential composition law for `evalCondRWProg`. -/
@[simp] theorem evalCondRWProg_append {m B R : ℕ} (xP : Fin m → Bool)
    (p₁ p₂ : List (CondRWOp m B R)) (st : (Fin B → Bool) × (Fin R → Bool)) :
    evalCondRWProg xP (p₁ ++ p₂) st = evalCondRWProg xP p₂ (evalCondRWProg xP p₁ st) := by
  induction p₁ generalizing st with | nil => rfl | cons op rest ih => simp [evalCondRWProg, ih]
private theorem prod_eq_fst {α β : Type} {p : α × β} {a : α} (h : p.1 = a) : p = (a, p.2) := Prod.ext h rfl
/-- Sequential evaluation when the first `CondRWProg` leaves virtual memory `vM` unchanged. -/
theorem evalCondRWProg_append_ro {m B R : ℕ} (xP : Fin m → Bool) (p₁ p₂ : List (CondRWOp m B R))
    (vM : Fin B → Bool) (r : Fin R → Bool) (h1 : (evalCondRWProg xP p₁ (vM, r)).1 = vM) :
    evalCondRWProg xP (p₁ ++ p₂) (vM, r) = evalCondRWProg xP p₂ (vM, (evalCondRWProg xP p₁ (vM, r)).2) := by
  rw [evalCondRWProg_append, prod_eq_fst h1]
/-- Checks that an instruction never references register `r`. -/
def CondRWOp.avoids {m B R : ℕ} (r : Fin R) : CondRWOp m B R → Bool
  | .const dst _ | .not dst | .readPrefix _ _ dst | .readVirt _ _ dst => decide (dst ≠ r)
  | .copy src dst _ => decide (src ≠ r ∧ dst ≠ r)
  | .sel dst c t f => decide (dst ≠ r ∧ c ≠ r ∧ t ≠ r ∧ f ≠ r)
  | .condWriteVirt _ _ cReg valReg => decide (cReg ≠ r ∧ valReg ≠ r)
/-- Checks that an instruction never writes `r` and every `condWriteVirt` guards on `r`. -/
def CondRWOp.guardedBy {m B R : ℕ} (r : Fin R) : CondRWOp m B R → Bool
  | .const dst _ | .not dst | .copy _ dst _ | .sel dst _ _ _ | .readPrefix _ _ dst | .readVirt _ _ dst =>
      decide (dst ≠ r)
  | .condWriteVirt _ _ cReg _ => decide (cReg = r)
/-- Checks that an instruction uses only workspace registers and `readPrefix`. -/
def CondRWOp.isPrefixOnly {m B R : ℕ} : CondRWOp m B R → Bool
  | .readVirt _ _ _ | .condWriteVirt _ _ _ _ => false | _ => true
/-- Cleanliness predicate for `R = 16` TM programs: avoids `rD`, preserves `rC, rG, rOut`, guards on `rC`. -/
def CondRWOp.isClean {m B : ℕ} : CondRWOp m B 16 → Bool
  | .const dst _ | .not dst | .readPrefix _ _ dst | .readVirt _ _ dst =>
      decide (dst ≠ rD ∧ dst ≠ rC ∧ dst ≠ rG ∧ dst ≠ rOut)
  | .copy src dst _ => decide (src ≠ rD ∧ dst ≠ rD ∧ dst ≠ rC ∧ dst ≠ rG ∧ dst ≠ rOut)
  | .sel dst c t f => decide (dst ≠ rD ∧ c ≠ rD ∧ t ≠ rD ∧ f ≠ rD ∧ dst ≠ rC ∧ dst ≠ rG ∧ dst ≠ rOut)
  | .condWriteVirt _ _ cReg valReg => decide (cReg = rC ∧ valReg ≠ rD)
/-- Any `guardedBy r` program preserves `regs r` and preserves `vM` when `regs r = true`. -/
theorem evalCondRWProg_guarded {m B R : ℕ} {r : Fin R} {xP : Fin m → Bool}
    {prog : List (CondRWOp m B R)} (hg : prog.all (CondRWOp.guardedBy r) = true)
    (vM : Fin B → Bool) (regs : Fin R → Bool) :
    (evalCondRWProg xP prog (vM, regs)).2 r = regs r ∧
    (regs r = true → (evalCondRWProg xP prog (vM, regs)).1 = vM) := by
  induction prog generalizing vM regs with | nil => exact ⟨rfl, fun _ => rfl⟩ | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hg
    have h1 : (evalCondRWOp xP op (vM, regs)).2 r = regs r ∧
        (regs r = true → (evalCondRWOp xP op (vM, regs)).1 = vM) := by
      cases op with
      | const _ _ | not _ | copy _ _ _ | sel _ _ _ _ | readPrefix _ _ _ | readVirt _ _ _ =>
        simp only [CondRWOp.guardedBy, decide_eq_true_eq] at hg
        exact ⟨by simp only [evalCondRWOp, hg.1.symm, ↓reduceIte], fun _ => rfl⟩
      | condWriteVirt j hj _ _ =>
        simp only [CondRWOp.guardedBy, decide_eq_true_eq] at hg; obtain ⟨rfl, _⟩ := hg
        exact ⟨rfl, fun hc => funext fun k => by by_cases hk : k = ⟨j, hj⟩ <;> simp [evalCondRWOp, hk, hc, selBool]⟩
    have h2 := ih hg.2 (evalCondRWOp xP op (vM, regs)).1 (evalCondRWOp xP op (vM, regs)).2
    exact ⟨h2.1.trans h1.1, fun hc => by rw [evalCondRWProg, h2.2 (h1.1.trans hc), h1.2 hc]⟩
/-- Every clean program satisfies `avoids rD`, `guardedBy rC`, preserves `rC, rG, rOut`, and preserves `vM` on `rC`. -/
theorem evalCondRWProg_clean {m B : ℕ} {xP : Fin m → Bool} {prog : List (CondRWOp m B 16)}
    (hcl : prog.all CondRWOp.isClean = true) (vM : Fin B → Bool) (regs : Fin 16 → Bool) :
    prog.all (CondRWOp.avoids rD) = true ∧ prog.all (CondRWOp.guardedBy rC) = true ∧
    (evalCondRWProg xP prog (vM, regs)).2 rC = regs rC ∧ (evalCondRWProg xP prog (vM, regs)).2 rG = regs rG ∧
    (evalCondRWProg xP prog (vM, regs)).2 rOut = regs rOut ∧
    (regs rC = true → (evalCondRWProg xP prog (vM, regs)).1 = vM) := by
  have h1 : ∀ {prog : List (CondRWOp m B 16)}, prog.all CondRWOp.isClean = true → ∀ vM regs,
      prog.all (CondRWOp.avoids rD) = true ∧ prog.all (CondRWOp.guardedBy rC) = true ∧
      (evalCondRWProg xP prog (vM, regs)).2 rG = regs rG ∧ (evalCondRWProg xP prog (vM, regs)).2 rOut = regs rOut := by
    intro prog; induction prog with | nil => intros; exact ⟨rfl, rfl, rfl, rfl⟩ | cons op rest ih =>
      intro hcl vM regs; simp only [List.all_cons, Bool.and_eq_true] at hcl
      have ho : op.avoids rD = true ∧ op.guardedBy rC = true ∧
          (evalCondRWOp xP op (vM, regs)).2 rG = regs rG ∧ (evalCondRWOp xP op (vM, regs)).2 rOut = regs rOut := by
        cases op with
        | const _ _ | not _ | readPrefix _ _ _ | readVirt _ _ _ =>
          simp only [CondRWOp.isClean, decide_eq_true_eq] at hcl; obtain ⟨a, b, c, d⟩ := hcl.1
          exact ⟨decide_eq_true a, decide_eq_true b, by simp [evalCondRWOp, c.symm], by simp [evalCondRWOp, d.symm]⟩
        | copy _ _ _ =>
          simp only [CondRWOp.isClean, decide_eq_true_eq] at hcl; obtain ⟨a, b, c, d, e⟩ := hcl.1
          exact ⟨decide_eq_true ⟨a, b⟩, decide_eq_true c,
            by simp [evalCondRWOp, d.symm], by simp [evalCondRWOp, e.symm]⟩
        | sel _ _ _ _ =>
          simp only [CondRWOp.isClean, decide_eq_true_eq] at hcl; obtain ⟨a, b, c, d, e, f, g⟩ := hcl.1
          exact ⟨decide_eq_true ⟨a, b, c, d⟩, decide_eq_true e, by simp [evalCondRWOp, f.symm],
            by simp [evalCondRWOp, g.symm]⟩
        | condWriteVirt _ _ _ _ =>
          simp only [CondRWOp.isClean, decide_eq_true_eq] at hcl; obtain ⟨rfl, hv⟩ := hcl.1
          exact ⟨decide_eq_true ⟨by decide, hv⟩, by simp [CondRWOp.guardedBy], rfl, rfl⟩
      have h2 := ih hcl.2 (evalCondRWOp xP op (vM, regs)).1 (evalCondRWOp xP op (vM, regs)).2
      exact ⟨by simp [ho.1, h2.1], by simp [ho.2.1, h2.2.1], h2.2.2.1.trans ho.2.2.1, h2.2.2.2.trans ho.2.2.2⟩
  obtain ⟨ha, hg, hG, hO⟩ := h1 hcl vM regs; obtain ⟨hC, hM⟩ := evalCondRWProg_guarded hg vM regs
  exact ⟨ha, hg, hC, hG, hO, hM⟩
/-- Conditional write macro (`[DK21-E5]`): reads slot `i` into `dReg`, sets `SEL(cReg, dReg, valR)`, swaps back. -/
def vCondWriteCard {n R : ℕ} (cReg dReg : Fin R) (i : ℕ) (hi : i < n) (valR : Fin R) : List (CardOp n R) :=
  [.readInp i hi dReg, .sel dReg cReg dReg valR, .swapInp i hi dReg]
/-- `CardOp` programs whose only input writes are `vCondWriteCard` blocks guarded by preserved `cReg`. -/
inductive IsCondWriteProg {n R : ℕ} (cReg dReg : Fin R) : List (CardOp n R) → Prop where
  | nil : IsCondWriteProg cReg dReg []
  | readOnly {op : CardOp n R} {rest : List (CardOp n R)} (hro : op.isReadOnly = true)
      (hrc : ∀ x regs, (evalCardOp op (x, regs)).2 cReg = regs cReg)
      (hrest : IsCondWriteProg cReg dReg rest) : IsCondWriteProg cReg dReg (op :: rest)
  | condWrite {i : ℕ} {hi : i < n} {valR : Fin R} {rest : List (CardOp n R)}
      (hneq : dReg ≠ cReg) (hrest : IsCondWriteProg cReg dReg rest) :
      IsCondWriteProg cReg dReg (vCondWriteCard cReg dReg i hi valR ++ rest)
/-- **Universal `c = 1` Preservation (`[DK21-E5]`):** `IsCondWriteProg` with `regs cReg = true` leaves `x` untouched. -/
theorem rwProg_preserves_when_c_true {n R : ℕ} {cReg dReg : Fin R} {prog : List (CardOp n R)}
    (hprog : IsCondWriteProg cReg dReg prog) (x : Fin n → Bool) (regs : Fin R → Bool) (hc : regs cReg = true) :
    (evalCardProg prog (x, regs)).1 = x ∧ (evalCardProg prog (x, regs)).2 cReg = true := by
  induction hprog generalizing regs with
  | nil => exact ⟨rfl, hc⟩
  | @readOnly op rest hro hrc _ ih =>
    have hfst : (evalCardOp op (x, regs)).1 = x := by
      cases op with | swapInp _ _ _ => simp [CardOp.isReadOnly] at hro | _ => rfl
    rw [evalCardProg, prod_eq_fst hfst]; exact ih _ ((hrc x regs).trans hc)
  | @condWrite i hi valR rest hneq _ ih =>
    rw [evalCardProg_append]
    have hblk : evalCardProg (vCondWriteCard cReg dReg i hi valR) (x, regs) =
        (x, fun r => if r = dReg then x ⟨i, hi⟩ else regs r) := by
      simp only [vCondWriteCard, evalCardProg, evalCardOp, hneq.symm, ↓reduceIte, hc, selBool]
      exact Prod.ext (funext fun k => by by_cases hk : k = ⟨i, hi⟩ <;> simp [hk])
        (funext fun r => by by_cases hr : r = dReg <;> simp [hr])
    rw [hblk]; exact ih _ (by simp [hneq.symm, hc])
private theorem flatMap_length_le {α β : Type} (c : ℕ) (xs : List α) (f : α → List β)
    (h : ∀ x ∈ xs, (f x).length ≤ c) : (xs.flatMap f).length ≤ xs.length * c := by
  induction xs with | nil => simp | cons a rest ih =>
    have h1 := h a (List.mem_cons_self ..); have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; linarith
private theorem flatMap_all {α β : Type} (p : β → Bool) (xs : List α) (f : α → List β)
    (h : ∀ x ∈ xs, (f x).all p = true) : (xs.flatMap f).all p = true := by
  induction xs with | nil => rfl | cons a rest ih =>
    simp only [List.flatMap_cons, List.all_append, h a (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx), Bool.and_self]
private theorem flatMap_map_length {α β γ : Type} (xs : List α) (ys : List β) (g : α → β → γ) :
    (xs.flatMap fun a => ys.map fun b => g a b).length = xs.length * ys.length := by
  induction xs with | nil => simp | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]; linarith
private theorem condRW_dispatch {m B : ℕ} {α : Type} (xP : Fin m → Bool)
    (br : α → List (CondRWOp m B 16)) (Inv Hit : (Fin B → Bool) × (Fin 16 → Bool) → Prop) (key : α)
    (ts : List α) (hInv : ∀ t ∈ ts, ∀ st, Inv st → Inv (evalCondRWProg xP (br t) st))
    (hHit : ∀ st, Inv st → Hit (evalCondRWProg xP (br key) st))
    (hKeep : ∀ t ∈ ts, t ≠ key → ∀ st, Inv st → Hit st → Hit (evalCondRWProg xP (br t) st))
    (st : (Fin B → Bool) × (Fin 16 → Bool)) (hI : Inv st) :
    Inv (evalCondRWProg xP (ts.flatMap br) st) ∧
    (Hit st ∨ key ∈ ts → Hit (evalCondRWProg xP (ts.flatMap br) st)) := by
  induction ts generalizing st with | nil => exact ⟨hI, fun h => h.resolve_right (by simp)⟩ | cons t rest ih =>
    rw [List.flatMap_cons, evalCondRWProg_append]
    have h1 := ih (fun x hx => hInv x (List.mem_cons_of_mem _ hx)) (fun x hx => hKeep x (List.mem_cons_of_mem _ hx))
      (evalCondRWProg xP (br t) st) (hInv t (List.mem_cons_self ..) st hI)
    refine ⟨h1.1, fun h => h1.2 ?_⟩
    by_cases htk : t = key
    · subst htk; exact Or.inl (hHit st hI)
    · exact h.elim (fun hs => Or.inl (hKeep t (List.mem_cons_self ..) htk st hI hs))
        (fun hm => Or.inr ((List.mem_cons.mp hm).resolve_left (Ne.symm htk)))
/-- Joins prefix `xP : Fin m → Bool` and virtual suffix `vM : Fin B → Bool` into `Fin n → Bool`. -/
def joinInp {m B n : ℕ} (hmB : m + B = n) (xP : Fin m → Bool) (vM : Fin B → Bool) : Fin n → Bool :=
  fun k => if hk : k.val < m then xP ⟨k.val, hk⟩ else vM ⟨k.val - m, by omega⟩
/-- Lowers one `CondRWOp m B R` to `CardOp n R` using scratch register `dReg`. -/
def condRWOpToCard {m B n R : ℕ} (hmB : m + B = n) (dReg : Fin R) : CondRWOp m B R → List (CardOp n R)
  | .const dst b => [.const dst b] | .not r => [.not r] | .copy src dst hne => [.copy src dst hne]
  | .sel dst c t f => [.sel dst c t f] | .readPrefix i hi dst => [.readInp i (by omega) dst]
  | .readVirt j hj dst => [.readInp (m + j) (by omega) dst]
  | .condWriteVirt j hj cReg valReg => vCondWriteCard cReg dReg (m + j) (by omega) valReg
/-- Lowers a `CondRWOp` program to `CardOp n R`. -/
def condRWToCardProg {m B n R : ℕ} (hmB : m + B = n) (dReg : Fin R) : List (CondRWOp m B R) → List (CardOp n R)
  | [] => [] | op :: rest => condRWOpToCard hmB dReg op ++ condRWToCardProg hmB dReg rest
/-- Each `CondRWOp` lowers to at most `3` `CardOp` instructions. -/
theorem condRWToCardProg_length_le {m B n R : ℕ} (hmB : m + B = n) (dReg : Fin R) (prog : List (CondRWOp m B R)) :
    (condRWToCardProg hmB dReg prog).length ≤ 3 * prog.length := by
  induction prog with | nil => simp [condRWToCardProg] | cons op rest ih =>
    have h1 : (condRWOpToCard hmB dReg op).length ≤ 3 := by cases op <;> simp [condRWOpToCard, vCondWriteCard]
    simp only [condRWToCardProg, List.length_append, List.length_cons]; omega
/-- Any `guardedBy cReg` program lowers to `IsCondWriteProg cReg dReg` (`dReg ≠ cReg`). -/
theorem condRWToCardProg_isCondWrite {m B n R : ℕ} (hmB : m + B = n) {cReg dReg : Fin R} (hneq : dReg ≠ cReg)
    (prog : List (CondRWOp m B R)) (hg : prog.all (CondRWOp.guardedBy cReg) = true) :
    IsCondWriteProg cReg dReg (condRWToCardProg hmB dReg prog) := by
  induction prog with | nil => exact .nil | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hg; have hrest := ih hg.2
    cases op with
    | const dst _ | not dst | copy _ dst _ | sel dst _ _ _ | readPrefix _ _ dst | readVirt _ _ dst =>
      simp only [CondRWOp.guardedBy, decide_eq_true_eq] at hg
      exact .readOnly rfl (fun _ _ => by simp only [evalCardOp, hg.1.symm, ↓reduceIte]) hrest
    | condWriteVirt _ _ _ _ =>
      simp only [CondRWOp.guardedBy, decide_eq_true_eq] at hg; obtain ⟨rfl, _⟩ := hg; exact .condWrite hneq hrest
/-- Exact simulation theorem for `condRWToCardProg`: agrees on joined inputs and all registers `r ≠ dReg`. -/
theorem evalCardProg_condRWToCardProg {m B n R : ℕ} (hmB : m + B = n) {dReg : Fin R}
    (prog : List (CondRWOp m B R)) (hav : prog.all (CondRWOp.avoids dReg) = true)
    (xP : Fin m → Bool) (vM : Fin B → Bool) (regs regsC : Fin R → Bool)
    (hagree : ∀ r : Fin R, r ≠ dReg → regsC r = regs r) :
    (evalCardProg (condRWToCardProg hmB dReg prog) (joinInp hmB xP vM, regsC)).1 =
      joinInp hmB xP (evalCondRWProg xP prog (vM, regs)).1 ∧
    (∀ r : Fin R, r ≠ dReg → (evalCardProg (condRWToCardProg hmB dReg prog) (joinInp hmB xP vM, regsC)).2 r =
      (evalCondRWProg xP prog (vM, regs)).2 r) := by
  induction prog generalizing vM regs regsC with
  | nil => exact ⟨rfl, hagree⟩
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hav; rw [condRWToCardProg, evalCardProg_append]
    have h1 : (evalCardProg (condRWOpToCard hmB dReg op) (joinInp hmB xP vM, regsC)).1 =
        joinInp hmB xP (evalCondRWOp xP op (vM, regs)).1 ∧
        (∀ r : Fin R, r ≠ dReg → (evalCardProg (condRWOpToCard hmB dReg op) (joinInp hmB xP vM, regsC)).2 r =
          (evalCondRWOp xP op (vM, regs)).2 r) := by
      cases op with
      | const _ _ => exact ⟨rfl, fun r hr => by simp only [condRWOpToCard, evalCardProg, evalCardOp, evalCondRWOp]
                                                split_ifs <;> [rfl; exact hagree r hr]⟩
      | not r₀ => simp only [CondRWOp.avoids, decide_eq_true_eq] at hav
                  exact ⟨rfl, fun r hr => by simp only [condRWOpToCard, evalCardProg, evalCardOp, evalCondRWOp]
                                             split_ifs <;> [rw [hagree r₀ hav.1]; exact hagree r hr]⟩
      | copy src _ _ => simp only [CondRWOp.avoids, decide_eq_true_eq] at hav
                        exact ⟨rfl, fun r hr => by simp only [condRWOpToCard, evalCardProg, evalCardOp, evalCondRWOp]
                                                   split_ifs <;> [exact hagree src hav.1.1; exact hagree r hr]⟩
      | sel _ c t f => simp only [CondRWOp.avoids, decide_eq_true_eq] at hav
                       exact ⟨rfl, fun r hr => by simp only [condRWOpToCard, evalCardProg, evalCardOp, evalCondRWOp]
                                                  split_ifs <;> [rw [hagree c hav.1.2.1, hagree t hav.1.2.2.1,
                                                    hagree f hav.1.2.2.2]; exact hagree r hr]⟩
      | readPrefix _ hi _ => exact ⟨rfl, fun r hr => by
          simp only [condRWOpToCard, evalCardProg, evalCardOp, evalCondRWOp, joinInp, hi, ↓reduceDIte]
          split_ifs <;> [rfl; exact hagree r hr]⟩
      | readVirt j _ _ => exact ⟨rfl, fun r hr => by
          simp only [condRWOpToCard, evalCardProg, evalCardOp, evalCondRWOp, joinInp, show ¬(m + j < m) by omega,
            ↓reduceDIte, Nat.add_sub_cancel_left]; split_ifs <;> [rfl; exact hagree r hr]⟩
      | condWriteVirt j hj cReg valReg =>
        simp only [CondRWOp.avoids, decide_eq_true_eq] at hav; obtain ⟨⟨hc, hv⟩, _⟩ := hav
        simp only [condRWOpToCard, vCondWriteCard, evalCardProg, evalCardOp, evalCondRWOp, ↓reduceIte, hc, hv,
          hagree cReg hc, hagree valReg hv]
        refine ⟨funext fun k => ?_, fun r hr => by simp [hr, hagree r hr]⟩
        simp only [joinInp, show ¬(m + j < m) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
        by_cases hkm : k.val < m
        · simp [hkm, show k ≠ ⟨m + j, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
        · by_cases hkj : k.val = m + j
          · simp only [show k = ⟨m + j, by omega⟩ from Fin.ext hkj, show ¬(m + j < m) by omega, ↓reduceDIte,
              ↓reduceIte, Nat.add_sub_cancel_left]
          · simp [hkm, show k ≠ ⟨m + j, by omega⟩ from Fin.ne_of_val_ne hkj,
              show (⟨k.val - m, by omega⟩ : Fin B) ≠ ⟨j, hj⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
    rw [prod_eq_fst h1.1]; exact ih hav.2 _ _ _ h1.2
/-! ## Section 3: Constant-Register `5-PBP` Evaluator in `CondRWOp n 0 16` -/
/-- Two-op gadget updating `acc := acc && decide (regs r = b)` using scratch `tmp`. -/
def rwAndEqBit {m B : ℕ} (acc tmp r : Fin 16) (b : Bool) : List (CondRWOp m B 16) :=
  [.const tmp false, .sel acc r (if b then acc else tmp) (if b then tmp else acc)]
/-- Two-op gadget updating `dst := selBool (regs eqR) b (regs dst)` using scratch `tmp`. -/
def rwCondConstReg {m B : ℕ} (dst eqR tmp : Fin 16) (b : Bool) : List (CondRWOp m B 16) :=
  [.const tmp b, .sel dst eqR tmp dst]
private theorem rwAndEqBit_spec {m B : ℕ} (acc tmp r : Fin 16) (b : Bool) (hat : acc ≠ tmp) (hrt : r ≠ tmp)
    (xP : Fin m → Bool) (vM : Fin B → Bool) (regs : Fin 16 → Bool) :
    (evalCondRWProg xP (rwAndEqBit acc tmp r b) (vM, regs)).1 = vM ∧
    (evalCondRWProg xP (rwAndEqBit acc tmp r b) (vM, regs)).2 acc = (regs acc && decide (regs r = b)) ∧
    (∀ j : Fin 16, j ≠ acc → j ≠ tmp → (evalCondRWProg xP (rwAndEqBit acc tmp r b) (vM, regs)).2 j = regs j) := by
  refine ⟨rfl, ?_, fun j hja hjt => by simp only [rwAndEqBit, evalCondRWProg, evalCondRWOp, hja, hjt, ↓reduceIte]⟩
  simp only [rwAndEqBit, evalCondRWProg, evalCondRWOp, ↓reduceIte, hrt]
  cases ha : regs acc <;> cases hr : regs r <;> cases b <;> simp [selBool, hat, ha]
/-- Fixed 3-bit equality test on `(rInVal, rInEnd, rTapeV)` against `u : Fin 5`, storing in `rEq`. -/
private def pbp5Eq3 {n : ℕ} (u : Fin 5) : List (CondRWOp n 0 16) :=
  .const rEq true :: (rwAndEqBit rEq rTmp rInVal (bitOfNat u.val 0) ++
    rwAndEqBit rEq rTmp rInEnd (bitOfNat u.val 1) ++ rwAndEqBit rEq rTmp rTapeV (bitOfNat u.val 2))
/-- Fixed 3-bit conditional write of `v : Fin 5` into `(rNewSym, rDIn0, rDIn1)` controlled by `rEq`. -/
private def pbp5SetNxt3 {n : ℕ} (v : Fin 5) : List (CondRWOp n 0 16) :=
  rwCondConstReg rNewSym rEq rTmp (bitOfNat v.val 0) ++
  rwCondConstReg rDIn0 rEq rTmp (bitOfNat v.val 1) ++ rwCondConstReg rDIn1 rEq rTmp (bitOfNat v.val 2)
private def pbp5LayerPairs {n : ℕ} (P : RestrictedPBP n 5) (idx : Fin P.len) : List (Fin 5 × Bool × Fin 5) :=
  (List.finRange 5).flatMap fun u => [false, true].map fun b => (u, b, if b then P.perm1 idx u else P.perm0 idx u)
/-- One layer of `RestrictedPBP n 5` on registers `4..6` (`cur`), `7..9` (`nxt`), `rDWk0` (`var`). -/
def pbp5LayerProg {n : ℕ} (P : RestrictedPBP n 5) (idx : Fin P.len) : List (CondRWOp n 0 16) :=
  (.readPrefix (P.var idx).val (P.var idx).isLt rDWk0 ::
    (pbp5LayerPairs P idx).flatMap fun t => pbp5Eq3 t.1 ++ rwAndEqBit rEq rTmp rDWk0 t.2.1 ++ pbp5SetNxt3 t.2.2) ++
    [.copy rNewSym rInVal (by decide), .copy rDIn0 rInEnd (by decide), .copy rDIn1 rTapeV (by decide)]
/-- Evaluates `P : RestrictedPBP n 5` on registers `4..13` into `rG`, avoiding `rD` and guarding `rC`. -/
def pbp5Prog {n : ℕ} (P : RestrictedPBP n 5) : List (CondRWOp n 0 16) :=
  [.const rInVal (bitOfNat P.start.val 0), .const rInEnd (bitOfNat P.start.val 1),
   .const rTapeV (bitOfNat P.start.val 2)] ++
  (flatRange P.len fun i hi => pbp5LayerProg P ⟨i, hi⟩) ++
  (.const rG false :: (List.finRange 5).flatMap fun u =>
    pbp5Eq3 u ++ [.const rTmp (P.accept u), .sel rG rEq rTmp rG])
private theorem rwAndEqBit_isClean {m B : ℕ} (acc tmp r : Fin 16) (b : Bool)
    (ha : acc ≠ rD ∧ acc ≠ rC ∧ acc ≠ rG ∧ acc ≠ rOut) (ht : tmp ≠ rD ∧ tmp ≠ rC ∧ tmp ≠ rG ∧ tmp ≠ rOut)
    (hr : r ≠ rD) : (rwAndEqBit (m := m) (B := B) acc tmp r b).all CondRWOp.isClean = true := by
  cases b <;> simp only [rwAndEqBit, List.all_cons, List.all_nil, Bool.and_true, CondRWOp.isClean,
    Bool.and_eq_true, decide_eq_true_eq] <;>
    exact ⟨ht, ha.1, hr, by first | exact ha.1 | exact ht.1, by first | exact ha.1 | exact ht.1, ha.2⟩
private theorem rwCondConstReg_isClean {m B : ℕ} (dst eqR tmp : Fin 16) (b : Bool)
    (hd : dst ≠ rD ∧ dst ≠ rC ∧ dst ≠ rG ∧ dst ≠ rOut) (he : eqR ≠ rD)
    (ht : tmp ≠ rD ∧ tmp ≠ rC ∧ tmp ≠ rG ∧ tmp ≠ rOut) :
    (rwCondConstReg (m := m) (B := B) dst eqR tmp b).all CondRWOp.isClean = true := by
  simp only [rwCondConstReg, List.all_cons, List.all_nil, Bool.and_true, CondRWOp.isClean,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨ht, hd.1, he, ht.1, hd.1, hd.2⟩
private def pbp5OK {n : ℕ} (op : CondRWOp n 0 16) : Bool :=
  op.avoids rD && op.guardedBy rC && op.isPrefixOnly
private theorem pbp5OK_of_clean {n : ℕ} {p : List (CondRWOp n 0 16)}
    (hc : p.all CondRWOp.isClean = true) (hp : p.all CondRWOp.isPrefixOnly = true) :
    p.all pbp5OK = true := by
  have h := evalCondRWProg_clean (xP := fun _ => false) hc Fin.elim0 (fun _ => false)
  simp only [List.all_eq_true] at h hp ⊢
  intro op ho; simp [pbp5OK, h.1 op ho, h.2.1 op ho, hp op ho]
private theorem pbp5Eq3_meta {n : ℕ} (u : Fin 5) :
    (pbp5Eq3 (n := n) u).length = 7 ∧ (pbp5Eq3 (n := n) u).all pbp5OK = true :=
  ⟨by simp [pbp5Eq3, rwAndEqBit], pbp5OK_of_clean (by
    simp only [pbp5Eq3, List.all_cons, List.all_append, rwAndEqBit_isClean rEq rTmp rInVal _ (by decide) (by decide)
      (by decide), rwAndEqBit_isClean rEq rTmp rInEnd _ (by decide) (by decide) (by decide), rwAndEqBit_isClean rEq rTmp
      rTapeV _ (by decide) (by decide) (by decide), Bool.and_true, CondRWOp.isClean]; decide)
    (by simp [pbp5Eq3, rwAndEqBit, CondRWOp.isPrefixOnly])⟩
private theorem pbp5SetNxt3_meta {n : ℕ} (v : Fin 5) :
    (pbp5SetNxt3 (n := n) v).length = 6 ∧ (pbp5SetNxt3 (n := n) v).all pbp5OK = true :=
  ⟨by simp [pbp5SetNxt3, rwCondConstReg], pbp5OK_of_clean (by
    simp only [pbp5SetNxt3, List.all_append,
      rwCondConstReg_isClean rNewSym rEq rTmp _ (by decide) (by decide) (by decide),
      rwCondConstReg_isClean rDIn0 rEq rTmp _ (by decide) (by decide) (by decide),
      rwCondConstReg_isClean rDIn1 rEq rTmp _ (by decide) (by decide) (by decide), Bool.and_true])
    (by simp [pbp5SetNxt3, rwCondConstReg, CondRWOp.isPrefixOnly])⟩
private def pbp5Enc (rg : Fin 16 → Bool) (u : Fin 5) : Prop :=
  rg rInVal = bitOfNat u.val 0 ∧ rg rInEnd = bitOfNat u.val 1 ∧ rg rTapeV = bitOfNat u.val 2
private theorem pbp5Eq3_eval {n : ℕ} (u u₀ : Fin 5) (x : Fin n → Bool) (vM : Fin 0 → Bool)
    (rg : Fin 16 → Bool) (h : pbp5Enc rg u₀) :
    (evalCondRWProg x (pbp5Eq3 u) (vM, rg)).2 rEq = decide (u₀ = u) ∧
    (∀ r : Fin 16, r ≠ rEq → r ≠ rTmp → (evalCondRWProg x (pbp5Eq3 u) (vM, rg)).2 r = rg r) := by
  have h1 : ∀ a b : Fin 5, (((true && decide (bitOfNat a.val 0 = bitOfNat b.val 0)) &&
      decide (bitOfNat a.val 1 = bitOfNat b.val 1)) && decide (bitOfNat a.val 2 = bitOfNat b.val 2)) =
      decide (a = b) := by decide
  have ha := rwAndEqBit_spec (m := n) (B := 0) rEq rTmp rInVal (bitOfNat u.val 0) (by decide) (by decide) x vM
    (fun r => if r = rEq then true else rg r)
  set r1 := (evalCondRWProg x (rwAndEqBit rEq rTmp rInVal (bitOfNat u.val 0)) (vM, _)).2
  have hb := rwAndEqBit_spec (m := n) (B := 0) rEq rTmp rInEnd (bitOfNat u.val 1) (by decide) (by decide) x vM r1
  set r2 := (evalCondRWProg x (rwAndEqBit rEq rTmp rInEnd (bitOfNat u.val 1)) (vM, r1)).2
  have hc := rwAndEqBit_spec (m := n) (B := 0) rEq rTmp rTapeV (bitOfNat u.val 2) (by decide) (by decide) x vM r2
  have hev : evalCondRWProg x (pbp5Eq3 u) (vM, rg) =
      evalCondRWProg x (rwAndEqBit rEq rTmp rTapeV (bitOfNat u.val 2)) (vM, r2) := by
    unfold pbp5Eq3; rw [evalCondRWProg, evalCondRWOp, evalCondRWProg_append_ro _ _ _ _ _ (by
      rw [evalCondRWProg_append_ro _ _ _ _ _ ha.1]; exact hb.1), evalCondRWProg_append_ro _ _ _ _ _ ha.1]
  refine ⟨?_, fun r a b => by rw [hev, hc.2.2 r a b, hb.2.2 r a b, ha.2.2 r a b]; simp [a]⟩
  rw [hev, hc.2.1, hb.2.1, ha.2.1, hb.2.2 rTapeV (by decide) (by decide), ha.2.2 rTapeV (by decide) (by decide),
    ha.2.2 rInEnd (by decide) (by decide)]
  simp only [show rInVal ≠ rEq by decide, show rInEnd ≠ rEq by decide, show rTapeV ≠ rEq by decide, ↓reduceIte,
    h.1, h.2.1, h.2.2, h1 u₀ u]
private theorem pbp5SetNxt3_eval {n : ℕ} (v : Fin 5) (x : Fin n → Bool) (vM : Fin 0 → Bool) (rg : Fin 16 → Bool) :
    (evalCondRWProg x (pbp5SetNxt3 v) (vM, rg)).2 rNewSym = selBool (rg rEq) (bitOfNat v.val 0) (rg rNewSym) ∧
    (evalCondRWProg x (pbp5SetNxt3 v) (vM, rg)).2 rDIn0 = selBool (rg rEq) (bitOfNat v.val 1) (rg rDIn0) ∧
    (evalCondRWProg x (pbp5SetNxt3 v) (vM, rg)).2 rDIn1 = selBool (rg rEq) (bitOfNat v.val 2) (rg rDIn1) ∧
    (∀ r : Fin 16, r ≠ rNewSym → r ≠ rDIn0 → r ≠ rDIn1 → r ≠ rTmp →
      (evalCondRWProg x (pbp5SetNxt3 v) (vM, rg)).2 r = rg r) := by
  simp only [pbp5SetNxt3, rwCondConstReg, List.cons_append, List.nil_append, evalCondRWProg, evalCondRWOp, ↓reduceIte,
    show rNewSym ≠ rDIn1 by decide, show rNewSym ≠ rDIn0 by decide, show rNewSym ≠ rTmp by decide,
    show rDIn0 ≠ rNewSym by decide, show rDIn0 ≠ rDIn1 by decide, show rDIn0 ≠ rTmp by decide,
    show rDIn1 ≠ rNewSym by decide, show rDIn1 ≠ rDIn0 by decide, show rDIn1 ≠ rTmp by decide,
    show rEq ≠ rTmp by decide, show rEq ≠ rNewSym by decide, show rEq ≠ rDIn0 by decide]
  exact ⟨trivial, trivial, trivial, fun r a b c d => by simp [a, b, c, d]⟩
/-- Exact evaluation, length bound, register hygiene, and prefix-only status of `pbp5Prog`. -/
theorem pbp5Prog_spec {n : ℕ} (P : RestrictedPBP n 5) (x : Fin n → Bool) (vM : Fin 0 → Bool) (regs : Fin 16 → Bool) :
    (pbp5Prog P).length ≤ 154 * P.len + 50 ∧
    (pbp5Prog P).all (CondRWOp.avoids rD) = true ∧ (pbp5Prog P).all (CondRWOp.guardedBy rC) = true ∧
    (pbp5Prog P).all CondRWOp.isPrefixOnly = true ∧ (evalCondRWProg x (pbp5Prog P) (vM, regs)).2 rG = P.eval x := by
  let br (t : Fin 5 × Bool × Fin 5) : List (CondRWOp n 0 16) :=
    pbp5Eq3 t.1 ++ rwAndEqBit rEq rTmp rDWk0 t.2.1 ++ pbp5SetNxt3 t.2.2
  have hbrM : ∀ t, (br t).length ≤ 15 ∧ (br t).all pbp5OK = true := fun ⟨u, b, v⟩ =>
    ⟨by simp [br, (pbp5Eq3_meta (n := n) u).1, (pbp5SetNxt3_meta (n := n) v).1, rwAndEqBit],
     by simp [br, (pbp5Eq3_meta (n := n) u).2, (pbp5SetNxt3_meta (n := n) v).2,
       pbp5OK_of_clean (rwAndEqBit_isClean (m := n) (B := 0) rEq rTmp rDWk0 b (by decide) (by decide) (by decide))
         (by simp [rwAndEqBit, CondRWOp.isPrefixOnly])]⟩
  have hlayM (idx : Fin P.len) : (pbp5LayerProg P idx).length ≤ 154 ∧ (pbp5LayerProg P idx).all pbp5OK = true :=
    ⟨by have hPL : (pbp5LayerPairs P idx).length = 10 := by rw [pbp5LayerPairs, flatMap_map_length]; simp
        have hFL := flatMap_length_le 15 (pbp5LayerPairs P idx) br fun t _ => (hbrM t).1
        simp only [pbp5LayerProg, List.length_append, List.length_cons, List.length_nil]
        dsimp only [br] at hFL; rw [hPL] at hFL; omega,
     by simp only [pbp5LayerProg, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨⟨by simp [pbp5OK, CondRWOp.avoids, CondRWOp.guardedBy, CondRWOp.isPrefixOnly]; decide,
          flatMap_all _ _ _ fun t _ => (hbrM t).2⟩,
          by simp [pbp5OK, CondRWOp.avoids, CondRWOp.guardedBy, CondRWOp.isPrefixOnly]; decide⟩⟩
  have hbr : ∀ (t : Fin 5 × Bool × Fin 5) (u₀ : Fin 5) (rg : Fin 16 → Bool), pbp5Enc rg u₀ →
      let r' := (evalCondRWProg x (br t) (vM, rg)).2
      pbp5Enc r' u₀ ∧ r' rDWk0 = rg rDWk0 ∧
      r' rNewSym = (if u₀ = t.1 ∧ rg rDWk0 = t.2.1 then bitOfNat t.2.2.val 0 else rg rNewSym) ∧
      r' rDIn0 = (if u₀ = t.1 ∧ rg rDWk0 = t.2.1 then bitOfNat t.2.2.val 1 else rg rDIn0) ∧
      r' rDIn1 = (if u₀ = t.1 ∧ rg rDWk0 = t.2.1 then bitOfNat t.2.2.val 2 else rg rDIn1) := by
    intro ⟨u, b, v⟩ u₀ rg hE
    have h1 := pbp5Eq3_eval u u₀ x vM rg hE; set r1 := (evalCondRWProg x (pbp5Eq3 u) (vM, rg)).2
    have h2 := rwAndEqBit_spec (m := n) (B := 0) rEq rTmp rDWk0 b (by decide) (by decide) x vM r1
    set r2 := (evalCondRWProg x (rwAndEqBit rEq rTmp rDWk0 b) (vM, r1)).2; have h3 := pbp5SetNxt3_eval v x vM r2
    have hr2e : r2 rEq = decide (u₀ = u ∧ rg rDWk0 = b) := by
      rw [h2.2.1, h1.1, h1.2 rDWk0 (by decide) (by decide)]
      cases rg rDWk0 <;> cases b <;> by_cases h : u₀ = u <;> simp [h]
    have hr2p : ∀ r : Fin 16, r ≠ rEq → r ≠ rTmp → r2 r = rg r := fun r a b' => (h2.2.2 r a b').trans (h1.2 r a b')
    have hev : evalCondRWProg x (br (u, b, v)) (vM, rg) = evalCondRWProg x (pbp5SetNxt3 v) (vM, r2) := by
      rw [show br (u, b, v) = _ from rfl, evalCondRWProg_append_ro _ _ _ _ _ (funext fun i => Fin.elim0 i),
        evalCondRWProg_append_ro _ _ _ _ _ (funext fun i => Fin.elim0 i)]
    have hpr : ∀ r, r ≠ rNewSym → r ≠ rDIn0 → r ≠ rDIn1 → r ≠ rEq → r ≠ rTmp →
        (evalCondRWProg x (br (u, b, v)) (vM, rg)).2 r = rg r := fun r a b' c d e => by
      rw [hev, h3.2.2.2 r a b' c e, hr2p r d e]
    have hs : ∀ a c, selBool (r2 rEq) a c = if u₀ = u ∧ rg rDWk0 = b then a else c := fun a c => by
      rw [hr2e]; by_cases h : u₀ = u ∧ rg rDWk0 = b <;> simp [selBool, h]
    exact ⟨⟨(hpr rInVal (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.1,
        (hpr rInEnd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.1,
        (hpr rTapeV (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE.2.2⟩,
      hpr rDWk0 (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [hev, h3.1, hr2p rNewSym (by decide) (by decide), hs],
      by rw [hev, h3.2.1, hr2p rDIn0 (by decide) (by decide), hs],
      by rw [hev, h3.2.2.1, hr2p rDIn1 (by decide) (by decide), hs]⟩
  have hlay : ∀ (idx : Fin P.len) (rg : Fin 16 → Bool) (u₀ : Fin 5), pbp5Enc rg u₀ →
      pbp5Enc (evalCondRWProg x (pbp5LayerProg P idx) (vM, rg)).2
        (if x (P.var idx) then P.perm1 idx u₀ else P.perm0 idx u₀) := fun idx rg u₀ hu₀ => by
    let u1 := if x (P.var idx) then P.perm1 idx u₀ else P.perm0 idx u₀
    let key : Fin 5 × Bool × Fin 5 := (u₀, x (P.var idx), u1)
    let rg1 := (evalCondRWOp x (.readPrefix (P.var idx).val (P.var idx).isLt rDWk0) (vM, rg)).2
    have hdet : ∀ t ∈ pbp5LayerPairs P idx, t.1 = u₀ → t.2.1 = x (P.var idx) → t.2.2 = u1 := by
      intro t ht h1 h2; simp only [pbp5LayerPairs, List.mem_flatMap, List.mem_map] at ht
      rcases ht with ⟨u, _, b, _, rfl⟩; subst h1 h2; rfl
    have hmem : key ∈ pbp5LayerPairs P idx := List.mem_flatMap.mpr ⟨u₀, List.mem_finRange u₀,
      List.mem_map.mpr ⟨x (P.var idx), by cases x (P.var idx) <;> simp, rfl⟩⟩
    have hc5 := condRW_dispatch x br (fun st => pbp5Enc st.2 u₀ ∧ st.2 rDWk0 = x (P.var idx))
      (fun st => st.2 rNewSym = bitOfNat u1.val 0 ∧ st.2 rDIn0 = bitOfNat u1.val 1 ∧ st.2 rDIn1 = bitOfNat u1.val 2)
      key (pbp5LayerPairs P idx) (fun t _ st ⟨hE, hV⟩ => by
        rw [show st = (vM, st.2) from Prod.ext (funext fun i => Fin.elim0 i) rfl]
        have h0 := hbr t u₀ st.2 hE; exact ⟨h0.1, h0.2.1.trans hV⟩)
      (fun st ⟨hE, hV⟩ => by
        rw [show st = (vM, st.2) from Prod.ext (funext fun i => Fin.elim0 i) rfl]
        have h0 := hbr key u₀ st.2 hE; simp [h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2, hV, key])
      (fun t ht hne st ⟨hE, hV⟩ ⟨s0, s1, s2⟩ => by
        rw [show st = (vM, st.2) from Prod.ext (funext fun i => Fin.elim0 i) rfl]
        have h0 := hbr t u₀ st.2 hE; have hno : ¬(u₀ = t.1 ∧ x (P.var idx) = t.2.1) := fun ⟨h1, h2⟩ =>
          hne (Prod.ext h1.symm (Prod.ext h2.symm (hdet t ht h1.symm h2.symm)))
        simp [h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2, hV, hno, s0, s1, s2])
      (vM, rg1) ⟨⟨by simp [rg1, evalCondRWOp, show rInVal ≠ rDWk0 by decide, hu₀.1],
        by simp [rg1, evalCondRWOp, show rInEnd ≠ rDWk0 by decide, hu₀.2.1],
        by simp [rg1, evalCondRWOp, show rTapeV ≠ rDWk0 by decide, hu₀.2.2]⟩, by simp [rg1, evalCondRWOp]⟩
    rw [pbp5LayerProg, evalCondRWProg_append_ro _ _ _ _ _ (funext fun i => Fin.elim0 i)]
    obtain ⟨c0, c1, c2⟩ := hc5.2 (Or.inr hmem)
    change pbp5Enc (evalCondRWProg x [.copy rNewSym rInVal _, .copy rDIn0 rInEnd _, .copy rDIn1 rTapeV _]
      (vM, (evalCondRWProg x ((pbp5LayerPairs P idx).flatMap br) (vM, rg1)).2)).2 u1
    exact ⟨by simp [evalCondRWProg, evalCondRWOp, show rInVal ≠ rTapeV by decide, show rInVal ≠ rInEnd by decide, c0],
      by simp [evalCondRWProg, evalCondRWOp, show rInEnd ≠ rTapeV by decide, show rDIn0 ≠ rInVal by decide, c1],
      by simp [evalCondRWProg, evalCondRWOp, show rDIn1 ≠ rInEnd by decide, show rDIn1 ≠ rInVal by decide, c2]⟩
  let layers (k : ℕ) (hk : k ≤ P.len) : List (CondRWOp n 0 16) :=
    [.const rInVal (bitOfNat P.start.val 0), .const rInEnd (bitOfNat P.start.val 1),
     .const rTapeV (bitOfNat P.start.val 2)] ++ flatRange k fun i hi => pbp5LayerProg P ⟨i, by omega⟩
  have hrun : ∀ (k : ℕ) (hk : k ≤ P.len), pbp5Enc (evalCondRWProg x (layers k hk) (vM, regs)).2
      (P.toLayeredBP.evalRange 0 k (by change 0 + k ≤ P.len; omega) P.start x) := by
    intro k; induction k with
    | zero => intro _; exact ⟨by simp [layers, flatRange, evalCondRWProg, evalCondRWOp, LayeredBP.evalRange,
        show rInVal ≠ rTapeV by decide, show rInVal ≠ rInEnd by decide],
      by simp [layers, flatRange, evalCondRWProg, evalCondRWOp, LayeredBP.evalRange, show rInEnd ≠ rTapeV by decide],
      by simp [layers, flatRange, evalCondRWProg, evalCondRWOp, LayeredBP.evalRange]⟩
    | succ k ih =>
      intro hk; rw [show layers (k + 1) hk = layers k (by omega) ++ pbp5LayerProg P ⟨k, hk⟩ from by
        simp [layers, flatRange], evalCondRWProg_append_ro _ _ _ _ _ (funext fun i => Fin.elim0 i),
        P.toLayeredBP.evalRange_add 0 k 1 (by change 0 + k + 1 ≤ P.len; omega) P.start x]
      simpa [LayeredBP.evalRange, RestrictedPBP.toLayeredBP] using hlay ⟨k, hk⟩ _ _ (ih (by omega))
  let accCh (u : Fin 5) : List (CondRWOp n 0 16) := pbp5Eq3 u ++ [.const rTmp (P.accept u), .sel rG rEq rTmp rG]
  have haccM : ∀ u, (accCh u).length ≤ 9 ∧ (accCh u).all pbp5OK = true := fun u =>
    ⟨by simp [accCh, (pbp5Eq3_meta (n := n) u).1],
     by simp only [accCh, List.all_append, List.all_cons, List.all_nil, (pbp5Eq3_meta (n := n) u).2, Bool.and_true,
       Bool.true_and, pbp5OK, CondRWOp.avoids, CondRWOp.guardedBy, CondRWOp.isPrefixOnly]; decide⟩
  have hacc1 : ∀ (u u₀ : Fin 5) (st : (Fin 0 → Bool) × (Fin 16 → Bool)), pbp5Enc st.2 u₀ →
      pbp5Enc (evalCondRWProg x (accCh u) st).2 u₀ ∧
      (evalCondRWProg x (accCh u) st).2 rG = if u₀ = u then P.accept u else st.2 rG := fun u u₀ st hE => by
    have h1 := pbp5Eq3_eval u u₀ x st.1 st.2 hE
    rw [show evalCondRWProg x (accCh u) st = evalCondRWProg x [.const rTmp (P.accept u), .sel rG rEq rTmp rG]
      (st.1, (evalCondRWProg x (pbp5Eq3 u) st).2) from evalCondRWProg_append_ro _ _ _ _ _ (funext fun i => Fin.elim0 i)]
    refine ⟨⟨by simp [evalCondRWProg, evalCondRWOp, show rInVal ≠ rG by decide, show rInVal ≠ rTmp by decide,
          h1.2 rInVal (by decide) (by decide), hE.1],
        by simp [evalCondRWProg, evalCondRWOp, show rInEnd ≠ rG by decide, show rInEnd ≠ rTmp by decide,
          h1.2 rInEnd (by decide) (by decide), hE.2.1],
        by simp [evalCondRWProg, evalCondRWOp, show rTapeV ≠ rG by decide, show rTapeV ≠ rTmp by decide,
          h1.2 rTapeV (by decide) (by decide), hE.2.2]⟩, ?_⟩
    simp only [evalCondRWProg, evalCondRWOp, ↓reduceIte, show rEq ≠ rTmp by decide, show rG ≠ rTmp by decide,
      h1.1, h1.2 rG (by decide) (by decide)]; by_cases he : u₀ = u <;> simp [he, selBool]
  have hOK : (pbp5Prog P).all pbp5OK = true := by
    simp only [pbp5Prog, List.all_append, List.all_cons, List.all_nil, pbp5OK, CondRWOp.avoids, CondRWOp.guardedBy,
      CondRWOp.isPrefixOnly, Bool.and_eq_true]
    exact ⟨⟨by decide, flatRange_all _ P.len _ fun i hi => (hlayM ⟨i, hi⟩).2⟩,
      ⟨by decide, flatMap_all _ _ _ fun u _ => (haccM u).2⟩⟩
  have hU : ∀ o ∈ pbp5Prog P, o.avoids rD = true ∧ o.guardedBy rC = true ∧ o.isPrefixOnly = true := fun o h => by
    have := List.all_eq_true.mp hOK o h; simp only [pbp5OK, Bool.and_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨by
      have hfl := flatRange_length_le 154 P.len (fun i hi => pbp5LayerProg P ⟨i, hi⟩) fun i hi => (hlayM ⟨i, hi⟩).1
      have hL5 := flatMap_length_le 9 (List.finRange 5) accCh fun u _ => (haccM u).1
      simp only [List.length_finRange] at hL5
      change ((_ ++ flatRange P.len _) ++ (CondRWOp.const rG false :: (List.finRange 5).flatMap accCh)).length ≤ _
      simp only [List.length_append, List.length_cons, List.length_nil]; omega,
    List.all_eq_true.mpr fun o h => (hU o h).1, List.all_eq_true.mpr fun o h => (hU o h).2.1,
    List.all_eq_true.mpr fun o h => (hU o h).2.2, ?_⟩
  change (evalCondRWProg x (layers P.len (le_refl _) ++ (CondRWOp.const rG false :: (List.finRange 5).flatMap accCh))
    (vM, regs)).2 rG = _
  rw [evalCondRWProg_append_ro _ _ _ _ _ (funext fun i => Fin.elim0 i)]
  set rgL := (evalCondRWProg x (layers P.len (le_refl _)) (vM, regs)).2; have hrunF := hrun P.len (le_refl _)
  let uF := P.toLayeredBP.evalRange 0 P.len (by change 0 + P.len ≤ P.len; omega) P.start x
  have hE' : pbp5Enc (evalCondRWOp x (.const rG false) (vM, rgL)).2 uF :=
    ⟨by simp only [evalCondRWOp, show rInVal ≠ rG by decide, ↓reduceIte]; exact hrunF.1,
     by simp only [evalCondRWOp, show rInEnd ≠ rG by decide, ↓reduceIte]; exact hrunF.2.1,
     by simp only [evalCondRWOp, show rTapeV ≠ rG by decide, ↓reduceIte]; exact hrunF.2.2⟩
  have hD := (condRW_dispatch x accCh (fun st => pbp5Enc st.2 uF) (fun st => st.2 rG = P.accept uF) uF
    (List.finRange 5) (fun u _ st hE => (hacc1 u uF st hE).1)
    (fun st hE => by simpa using (hacc1 uF uF st hE).2)
    (fun u _ hne st hE hG => by simpa [Ne.symm hne, hG] using (hacc1 u uF st hE).2)
    (vM, (evalCondRWOp x (.const rG false) (vM, rgL)).2) hE').2 (Or.inr (List.mem_finRange uF))
  simpa [evalCondRWProg, evalCondRWOp, RestrictedPBP.eval, LayeredBP.eval, RestrictedPBP.toLayeredBP, uF] using hD
/-! ## Section 4: Virtual-Memory Bit-Vector Combinators (`R = 16`, `CondRWOp.isClean`) -/
/-- Conditionally writes `w`-bit constant vector `v` into virtual slice `[off, off + w)` when `rC = false`. -/
def vConstBits {m B : ℕ} (off w : ℕ) (hw : off + w ≤ B) (v : Fin w → Bool) : List (CondRWOp m B 16) :=
  flatRange w fun i hi => [.const rBit (v ⟨i, hi⟩), .condWriteVirt (off + i) (by omega) rC rBit]
/-- Conditionally copies virtual slice `[srcOff, srcOff + w)` to disjoint `[dstOff, dstOff + w)`. -/
def vCopyBits {m B : ℕ} (srcOff dstOff w : ℕ) (hs : srcOff + w ≤ B) (hd : dstOff + w ≤ B)
    (_ : srcOff + w ≤ dstOff ∨ dstOff + w ≤ srcOff) : List (CondRWOp m B 16) :=
  flatRange w fun i hi => [.readVirt (srcOff + i) (by omega) rBit, .condWriteVirt (dstOff + i) (by omega) rC rBit]
/-- Tests whether virtual slice `[off, off + w)` equals constant vector `v`, storing result in `acc`. -/
def vEqConstBits {m B : ℕ} (acc : Fin 16) (off w : ℕ) (hw : off + w ≤ B) (v : Fin w → Bool) : List (CondRWOp m B 16) :=
  .const acc true :: flatRange w fun i hi =>
    .readVirt (off + i) (by omega) rBit :: rwAndEqBit acc rTmp rBit (v ⟨i, hi⟩)
/-- Conditionally writes `v` into virtual slice `[dstOff, dstOff + w)` when `rC = false` and `rEq = true`. -/
def vCondConstBits {m B : ℕ} (dstOff w : ℕ) (hd : dstOff + w ≤ B) (v : Fin w → Bool) : List (CondRWOp m B 16) :=
  flatRange w fun i hi => [.readVirt (dstOff + i) (by omega) rBit, .const rTmp (v ⟨i, hi⟩),
    .sel rBit rEq rTmp rBit, .condWriteVirt (dstOff + i) (by omega) rC rBit]
/-- Multiplexed evaluator matching `w`-bit virtual pointer `[off, off + w)` against `0 .. bound - 1` into `outR`. -/
def vMuxEval {m B : ℕ} (bound off w : ℕ) (hw : off + w ≤ B) (outR : Fin 16)
    (loadOp : (i : ℕ) → i < bound → CondRWOp m B 16) : List (CondRWOp m B 16) :=
  .const outR false :: flatRange bound fun i hi =>
    vEqConstBits rEq off w hw (fun j => bitOfNat i j.val) ++ [loadOp i hi, .sel outR rEq rBit outR]
private theorem vSliceLoop_spec {m B : ℕ} (dstOff w stepLen : ℕ) (hd : dstOff + w ≤ B)
    (pres : Fin 16 → Prop) (hpresC : pres rC)
    (body : (i : ℕ) → i < w → List (CondRWOp m B 16)) (val : Fin w → Bool)
    (xP : Fin m → Bool) (vM : Fin B → Bool) (regs : Fin 16 → Bool) (hc : regs rC = false)
    (hstepLen : ∀ i hi, (body i hi).length ≤ stepLen) (hstepCl : ∀ i hi, (body i hi).all CondRWOp.isClean = true)
    (hstepEv : ∀ (i : ℕ) (hi : i < w) (vm : Fin B → Bool) (rg : Fin 16 → Bool),
      rg rC = false → (∀ r, pres r → rg r = regs r) →
      (∀ u : Fin B, (u.val < dstOff ∨ dstOff + i ≤ u.val) → vm u = vM u) →
      (evalCondRWProg xP (body i hi) (vm, rg)).1 =
        (fun j => if j = ⟨dstOff + i, by omega⟩ then val ⟨i, hi⟩ else vm j) ∧
      (∀ r : Fin 16, pres r → (evalCondRWProg xP (body i hi) (vm, rg)).2 r = rg r)) :
    (flatRange w body).length ≤ w * stepLen ∧ (flatRange w body).all CondRWOp.isClean = true ∧
    (evalCondRWProg xP (flatRange w body) (vM, regs)).1 =
      (fun j => if h : dstOff ≤ j.val ∧ j.val < dstOff + w then val ⟨j.val - dstOff, by omega⟩ else vM j) ∧
    (∀ r : Fin 16, pres r → (evalCondRWProg xP (flatRange w body) (vM, regs)).2 r = regs r) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ w),
      (evalCondRWProg xP (flatRange k fun i hi => body i (by omega)) (vM, regs)).1 =
        (fun j => if h : dstOff ≤ j.val ∧ j.val < dstOff + k then val ⟨j.val - dstOff, by omega⟩ else vM j) ∧
      (∀ r : Fin 16, pres r →
        (evalCondRWProg xP (flatRange k fun i hi => body i (by omega)) (vM, regs)).2 r = regs r) := by
    intro k; induction k with
    | zero => intro _; exact ⟨funext fun j => by simp [flatRange, evalCondRWProg], fun _ _ => rfl⟩
    | succ k ih =>
      intro hk; obtain ⟨ihM, ihR⟩ := ih (by omega); rw [flatRange, evalCondRWProg_append]
      set st1 := evalCondRWProg xP (flatRange k fun i hi => body i (by omega)) (vM, regs)
      have hst := hstepEv k hk st1.1 st1.2 ((ihR rC hpresC).trans hc) ihR fun u hu => by
        rw [ihM]; simp [show ¬(dstOff ≤ u.val ∧ u.val < dstOff + k) by omega]
      refine ⟨funext fun j => ?_, fun r hr => (hst.2 r hr).trans (ihR r hr)⟩
      rw [hst.1]; simp only [ihM]; by_cases he : j = ⟨dstOff + k, by omega⟩
      · subst he; simp [show dstOff ≤ dstOff + k ∧ dstOff + k < dstOff + (k + 1) by omega]
      · have hne : j.val ≠ dstOff + k := fun e => he (Fin.ext e)
        by_cases h1 : dstOff ≤ j.val ∧ j.val < dstOff + k
        · simp [he, h1, show dstOff ≤ j.val ∧ j.val < dstOff + (k + 1) by omega]
        · simp [he, h1, show ¬(dstOff ≤ j.val ∧ j.val < dstOff + (k + 1)) by omega]
  have hf := hgen w (le_refl w)
  exact ⟨flatRange_length_le stepLen w body hstepLen, flatRange_all _ w body hstepCl, hf.1, hf.2⟩
private theorem vConstBits_spec {m B : ℕ} (off w : ℕ) (hw : off + w ≤ B) (v : Fin w → Bool)
    (xP : Fin m → Bool) (vM : Fin B → Bool) (regs : Fin 16 → Bool) (hc : regs rC = false) :
    (vConstBits (m := m) off w hw v).length ≤ 2 * w ∧ (vConstBits (m := m) off w hw v).all CondRWOp.isClean = true ∧
    (evalCondRWProg xP (vConstBits off w hw v) (vM, regs)).1 =
      (fun k => if h : off ≤ k.val ∧ k.val < off + w then v ⟨k.val - off, by omega⟩ else vM k) ∧
    (∀ r : Fin 16, r ≠ rTmp → r ≠ rBit → (evalCondRWProg xP (vConstBits off w hw v) (vM, regs)).2 r = regs r) := by
  have h := vSliceLoop_spec (m := m) off w 2 hw (fun r => r ≠ rTmp ∧ r ≠ rBit) (by decide)
    (fun i hi => [.const rBit (v ⟨i, hi⟩), .condWriteVirt (off + i) (by omega) rC rBit]) v xP vM regs hc
    (fun _ _ => le_refl 2) (fun _ _ => by simp [CondRWOp.isClean]; decide) fun i hi vm rg hcg _ _ =>
    ⟨funext fun j => by simp [evalCondRWProg, evalCondRWOp, show rC ≠ rBit by decide, hcg, selBool],
     fun r hr => by simp [evalCondRWProg, evalCondRWOp, hr.2]⟩
  exact ⟨by simpa [vConstBits, Nat.mul_comm] using h.1, h.2.1, h.2.2.1, fun r a b => h.2.2.2 r ⟨a, b⟩⟩
private theorem vCopyBits_spec {m B : ℕ} (srcOff dstOff w : ℕ) (hs : srcOff + w ≤ B) (hd : dstOff + w ≤ B)
    (hdisj : srcOff + w ≤ dstOff ∨ dstOff + w ≤ srcOff) (xP : Fin m → Bool) (vM : Fin B → Bool)
    (regs : Fin 16 → Bool) (hc : regs rC = false) :
    (vCopyBits (m := m) srcOff dstOff w hs hd hdisj).length ≤ 2 * w ∧
    (vCopyBits (m := m) srcOff dstOff w hs hd hdisj).all CondRWOp.isClean = true ∧
    (evalCondRWProg xP (vCopyBits srcOff dstOff w hs hd hdisj) (vM, regs)).1 =
      (fun j => if h : dstOff ≤ j.val ∧ j.val < dstOff + w then vM ⟨srcOff + (j.val - dstOff), by omega⟩ else vM j) ∧
    (∀ r : Fin 16, r ≠ rTmp → r ≠ rBit →
      (evalCondRWProg xP (vCopyBits srcOff dstOff w hs hd hdisj) (vM, regs)).2 r = regs r) := by
  have h := vSliceLoop_spec (m := m) dstOff w 2 hd (fun r => r ≠ rTmp ∧ r ≠ rBit) (by decide)
    (fun i hi => [.readVirt (srcOff + i) (by omega) rBit, .condWriteVirt (dstOff + i) (by omega) rC rBit])
    (fun k => vM ⟨srcOff + k.val, by omega⟩) xP vM regs hc
    (fun _ _ => le_refl 2) (fun _ _ => by simp [CondRWOp.isClean]; decide) fun i hi vm rg hcg _ hvm =>
    ⟨funext fun j => by simp [evalCondRWProg, evalCondRWOp, show rC ≠ rBit by decide, hcg, selBool,
        hvm ⟨srcOff + i, by omega⟩ (by dsimp; omega)],
     fun r hr => by simp [evalCondRWProg, evalCondRWOp, hr.2]⟩
  exact ⟨by simpa [vCopyBits, Nat.mul_comm] using h.1, h.2.1, h.2.2.1, fun r a b => h.2.2.2 r ⟨a, b⟩⟩
private theorem vEqConstBits_spec {m B : ℕ} (acc : Fin 16)
    (hacc : acc ≠ rD ∧ acc ≠ rC ∧ acc ≠ rG ∧ acc ≠ rOut ∧ acc ≠ rTmp ∧ acc ≠ rBit)
    (off w : ℕ) (hw : off + w ≤ B) (v : Fin w → Bool) (xP : Fin m → Bool) (vM : Fin B → Bool) (regs : Fin 16 → Bool) :
    (vEqConstBits (m := m) acc off w hw v).length ≤ 3 * w + 1 ∧
    (vEqConstBits (m := m) acc off w hw v).all CondRWOp.isClean = true ∧
    (evalCondRWProg xP (vEqConstBits acc off w hw v) (vM, regs)).1 = vM ∧
    (evalCondRWProg xP (vEqConstBits acc off w hw v) (vM, regs)).2 acc =
      decide (∀ j : Fin w, vM ⟨off + j.val, by omega⟩ = v j) ∧
    (∀ r : Fin 16, r ≠ acc → r ≠ rTmp → r ≠ rBit →
      (evalCondRWProg xP (vEqConstBits acc off w hw v) (vM, regs)).2 r = regs r) := by
  let stV (k : ℕ) (hk : k ≤ w) : List (CondRWOp m B 16) := .const acc true :: flatRange k fun i hi =>
    .readVirt (off + i) (by omega) rBit :: rwAndEqBit acc rTmp rBit (v ⟨i, by omega⟩)
  have hgen : ∀ (k : ℕ) (hk : k ≤ w), (evalCondRWProg xP (stV k hk) (vM, regs)).1 = vM ∧
      (evalCondRWProg xP (stV k hk) (vM, regs)).2 acc =
        decide (∀ j : Fin k, vM ⟨off + j.val, by omega⟩ = v ⟨j.val, by omega⟩) ∧
      (∀ r : Fin 16, r ≠ acc → r ≠ rTmp → r ≠ rBit → (evalCondRWProg xP (stV k hk) (vM, regs)).2 r = regs r) := by
    intro k; induction k with
    | zero => intro _; exact ⟨rfl, by simp [stV, flatRange, evalCondRWProg, evalCondRWOp],
        fun r hr _ _ => by simp [stV, flatRange, evalCondRWProg, evalCondRWOp, hr]⟩
    | succ k ih =>
      intro hk; obtain ⟨ihM, ihA, ihR⟩ := ih (by omega)
      rw [show stV (k + 1) hk = stV k (by omega) ++
        (.readVirt (off + k) (by omega) rBit :: rwAndEqBit acc rTmp rBit (v ⟨k, hk⟩)) from rfl,
        evalCondRWProg_append_ro _ _ _ _ _ ihM]
      set r1 := (evalCondRWProg xP (stV k (by omega)) (vM, regs)).2
      let r2 := (evalCondRWOp xP (.readVirt (off + k) (by omega) rBit) (vM, r1)).2
      have h1 := rwAndEqBit_spec acc rTmp rBit (v ⟨k, hk⟩) hacc.2.2.2.2.1 (by decide) xP vM r2
      have hs : evalCondRWProg xP (.readVirt (off + k) (by omega) rBit :: rwAndEqBit acc rTmp rBit (v ⟨k, hk⟩))
          (vM, r1) = evalCondRWProg xP (rwAndEqBit acc rTmp rBit (v ⟨k, hk⟩)) (vM, r2) := rfl
      rw [hs]; refine ⟨h1.1, ?_, fun r a b c => by rw [h1.2.2 r a b]; simp [r2, evalCondRWOp, c, ihR r a b c]⟩
      rw [h1.2.1]; simp only [r2, evalCondRWOp, hacc.2.2.2.2.2, ↓reduceIte, ihA]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨hL, hR⟩ j => if hj : j.val < k then hL ⟨j.val, hj⟩ else by
          have : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show j.val = k by have := j.isLt; omega); subst this; exact hR,
        fun h => ⟨fun j => h ⟨j.val, by omega⟩, h ⟨k, by omega⟩⟩⟩
  have hf := hgen w (le_refl w)
  exact ⟨by have := flatRange_length_le 3 w (fun i hi => CondRWOp.readVirt (m := m) (B := B) (off + i) (by omega) rBit
              :: rwAndEqBit acc rTmp rBit (v ⟨i, hi⟩)) (fun _ _ => le_refl 3)
            simp only [vEqConstBits, List.length_cons]; omega,
    by simp only [vEqConstBits, List.all_cons, Bool.and_eq_true]
       exact ⟨decide_eq_true ⟨hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩, flatRange_all _ w _ fun i hi => by
         simp only [List.all_cons, Bool.and_eq_true]; exact ⟨by simp [CondRWOp.isClean]; decide,
           rwAndEqBit_isClean acc rTmp rBit (v ⟨i, hi⟩) ⟨hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1⟩
             (by decide) (by decide)⟩⟩, hf.1, hf.2.1, hf.2.2⟩
private theorem vCondConstBits_spec {m B : ℕ} (dstOff w : ℕ) (hd : dstOff + w ≤ B) (v : Fin w → Bool)
    (xP : Fin m → Bool) (vM : Fin B → Bool) (regs : Fin 16 → Bool) (hc : regs rC = false) :
    (vCondConstBits (m := m) dstOff w hd v).length ≤ 4 * w ∧
    (vCondConstBits (m := m) dstOff w hd v).all CondRWOp.isClean = true ∧
    (evalCondRWProg xP (vCondConstBits dstOff w hd v) (vM, regs)).1 =
      (fun j => if h : dstOff ≤ j.val ∧ j.val < dstOff + w then
        selBool (regs rEq) (v ⟨j.val - dstOff, by omega⟩) (vM j) else vM j) ∧
    (∀ r : Fin 16, r ≠ rTmp → r ≠ rBit →
      (evalCondRWProg xP (vCondConstBits dstOff w hd v) (vM, regs)).2 r = regs r) := by
  have h := vSliceLoop_spec (m := m) dstOff w 4 hd (fun r => r ≠ rTmp ∧ r ≠ rBit) (by decide)
    (fun i hi => [.readVirt (dstOff + i) (by omega) rBit, .const rTmp (v ⟨i, hi⟩),
      .sel rBit rEq rTmp rBit, .condWriteVirt (dstOff + i) (by omega) rC rBit])
    (fun k => selBool (regs rEq) (v k) (vM ⟨dstOff + k.val, by omega⟩)) xP vM regs hc
    (fun _ _ => le_refl 4) (fun _ _ => by simp [CondRWOp.isClean]; decide) fun i hi vm rg hcg hrg hvm =>
    ⟨funext fun j => by
      simp only [evalCondRWProg, evalCondRWOp, ↓reduceIte, show rC ≠ rBit by decide, show rC ≠ rTmp by decide,
        show rEq ≠ rTmp by decide, show rEq ≠ rBit by decide, show rBit ≠ rTmp by decide, hcg, Bool.false_eq_true,
        hrg rEq (by decide), hvm ⟨dstOff + i, by omega⟩ (Or.inr (by dsimp; omega)), selBool],
     fun r hr => by simp [evalCondRWProg, evalCondRWOp, hr.1, hr.2]⟩
  refine ⟨by simpa [vCondConstBits, Nat.mul_comm] using h.1, h.2.1, ?_, fun r a b => h.2.2.2 r ⟨a, b⟩⟩
  unfold vCondConstBits; rw [h.2.2.1]; funext j; split_ifs with hj <;> [ (congr 2; ext; dsimp; omega); rfl ]
private theorem vMuxEval_spec {m B : ℕ} (bound off w : ℕ) (hw : off + w ≤ B) (outR : Fin 16)
    (hout : outR ≠ rD ∧ outR ≠ rC ∧ outR ≠ rG ∧ outR ≠ rOut ∧ outR ≠ rEq ∧ outR ≠ rTmp ∧ outR ≠ rBit)
    (loadOp : (i : ℕ) → i < bound → CondRWOp m B 16) (val : (i : ℕ) → i < bound → Bool)
    (xP : Fin m → Bool) (vM : Fin B → Bool) (regs : Fin 16 → Bool)
    (hloadCl : ∀ i hi, (loadOp i hi).isClean = true)
    (hloadEv : ∀ i hi rg, evalCondRWOp xP (loadOp i hi) (vM, rg) = (vM, fun r => if r = rBit then val i hi else rg r))
    (p : ℕ) (hp2 : p < 2 ^ w) (hb2 : bound ≤ 2 ^ w)
    (hpEnc : ∀ k : Fin w, vM ⟨off + k.val, by omega⟩ = bitOfNat p k.val) :
    let P := vMuxEval bound off w hw outR loadOp
    P.length ≤ 1 + bound * (3 * w + 3) ∧ P.all CondRWOp.isClean = true ∧
    (evalCondRWProg xP P (vM, regs)).1 = vM ∧
    (∀ hp : p < bound, (evalCondRWProg xP P (vM, regs)).2 outR = val p hp) ∧
    (∀ r : Fin 16, r ≠ outR → r ≠ rEq → r ≠ rTmp → r ≠ rBit → (evalCondRWProg xP P (vM, regs)).2 r = regs r) := by
  let stM (k : ℕ) (hk : k ≤ bound) : List (CondRWOp m B 16) := .const outR false :: flatRange k fun i hi =>
    vEqConstBits rEq off w hw (fun j => bitOfNat i j.val) ++ [loadOp i (by omega), .sel outR rEq rBit outR]
  have hgen : ∀ (k : ℕ) (hk : k ≤ bound), (evalCondRWProg xP (stM k hk) (vM, regs)).1 = vM ∧
      (∀ hp : p < bound, p < k → (evalCondRWProg xP (stM k hk) (vM, regs)).2 outR = val p hp) ∧
      (∀ r : Fin 16, r ≠ outR → r ≠ rEq → r ≠ rTmp → r ≠ rBit →
        (evalCondRWProg xP (stM k hk) (vM, regs)).2 r = regs r) := by
    intro k; induction k with
    | zero => intro _; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun r hr _ _ _ => by simp [stM, flatRange, evalCondRWProg, evalCondRWOp, hr]⟩
    | succ k ih =>
      intro hk; obtain ⟨ihM, ihV, ihR⟩ := ih (by omega)
      rw [show stM (k + 1) hk = stM k (by omega) ++ (vEqConstBits rEq off w hw (fun j => bitOfNat k j.val) ++
        [loadOp k hk, .sel outR rEq rBit outR]) from rfl, evalCondRWProg_append_ro _ _ _ _ _ ihM]
      set r1 := (evalCondRWProg xP (stM k (by omega)) (vM, regs)).2
      have heq := vEqConstBits_spec (m := m) rEq (by decide) off w hw (fun j => bitOfNat k j.val) xP vM r1
      have hiff : (∀ j : Fin w, vM ⟨off + j.val, by omega⟩ = bitOfNat k j.val) ↔ p = k := by
        simpa [hpEnc] using eq_iff_bitOfNat_eq hp2 (by omega : k < 2 ^ w)
      rw [evalCondRWProg_append_ro _ _ _ _ _ heq.2.2.1]
      have h2 : evalCondRWProg xP [loadOp k hk, .sel outR rEq rBit outR]
          (vM, (evalCondRWProg xP (vEqConstBits rEq off w hw (fun j => bitOfNat k j.val)) (vM, r1)).2) =
          evalCondRWOp xP (.sel outR rEq rBit outR) (vM, fun r => if r = rBit then val k hk else
            (evalCondRWProg xP (vEqConstBits rEq off w hw (fun j => bitOfNat k j.val)) (vM, r1)).2 r) := by
        simp only [evalCondRWProg, hloadEv k hk]
      rw [h2]; refine ⟨rfl, fun hp hpk => ?_, fun r a b c d => by
        simp only [evalCondRWOp, a, d, ↓reduceIte]; exact (heq.2.2.2.2 r b c d).trans (ihR r a b c d)⟩
      simp only [evalCondRWOp, ↓reduceIte, show rEq ≠ rBit by decide, hout.2.2.2.2.2.2, heq.2.2.2.1,
        decide_eq_decide.mpr hiff, heq.2.2.2.2 outR hout.2.2.2.2.1 hout.2.2.2.2.2.1 hout.2.2.2.2.2.2]
      by_cases hpk' : p = k
      · subst hpk'; simp [selBool]
      · simp only [selBool, hpk', decide_false, Bool.false_eq_true, ↓reduceIte]; exact ihV hp (by omega)
  have hf := hgen bound (le_refl bound)
  refine ⟨by have := flatRange_length_le (3 * w + 3) bound (fun i hi => vEqConstBits (m := m) rEq off w hw
               (fun j => bitOfNat i j.val) ++ [loadOp i hi, .sel outR rEq rBit outR]) fun i _ => by
               have := (vEqConstBits_spec (m := m) rEq (by decide) off w hw (fun j => bitOfNat i j.val) xP vM regs).1
               simp only [List.length_append, List.length_cons, List.length_nil]; omega
             simp only [vMuxEval, List.length_cons]; omega,
    by simp only [vMuxEval, List.all_cons, Bool.and_eq_true]
       exact ⟨decide_eq_true ⟨hout.1, hout.2.1, hout.2.2.1, hout.2.2.2.1⟩, flatRange_all _ bound _ fun i hi => by
         simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
         exact ⟨(vEqConstBits_spec (m := m) rEq (by decide) off w hw (fun j => bitOfNat i j.val) xP vM regs).2.1,
           hloadCl i hi, decide_eq_true ⟨hout.1, by decide, by decide, hout.1, hout.2.1, hout.2.2.1, hout.2.2.2.1⟩⟩⟩,
    hf.1, fun hp => hf.2.1 hp hp, hf.2.2⟩
private def headPairs (bound : ℕ) : List (Fin bound × HeadDir) :=
  (List.finRange bound).flatMap fun p => [HeadDir.left, .stay, .right].map fun d => (p, d)
/-- Single head-movement branch on virtual slice `[curOff, curOff + w)` writing `[curOff + w, curOff + 2*w)`. -/
private def vMoveHeadBr {m B : ℕ} (curOff w bound : ℕ) (hcur : curOff + 2 * w ≤ B)
    (rD0 rD1 : Fin 16) (j : ℕ) (hj : j < bound) (d : HeadDir) : List (CondRWOp m B 16) :=
  vEqConstBits rEq curOff w (by omega) (fun k => bitOfNat j k.val) ++
  rwAndEqBit rEq rTmp rD0 d.bit0 ++ rwAndEqBit rEq rTmp rD1 d.bit1 ++
  vCondConstBits (curOff + w) w (by omega) (fun k => bitOfNat (moveHead ⟨j, hj⟩ d).val k.val)
/-- Moves a `w`-bit virtual head at `[curOff, curOff + w)` in `Fin bound` according to `(rD0, rD1)`. -/
def vMoveHeadProg {m B : ℕ} (curOff w bound : ℕ) (hcur : curOff + 2 * w ≤ B)
    (rD0 rD1 : Fin 16) : List (CondRWOp m B 16) :=
  ((headPairs bound).flatMap fun pd => vMoveHeadBr curOff w bound hcur rD0 rD1 pd.1.val pd.1.isLt pd.2) ++
  vCopyBits (curOff + w) curOff w (by omega) (by omega) (Or.inr (by omega))
private theorem headDir_eq_iff (a b : HeadDir) : (a.bit0 = b.bit0 ∧ a.bit1 = b.bit1) ↔ a = b := by
  cases a <;> cases b <;> decide
private theorem vMoveHeadBr_spec {m B : ℕ} (curOff w bound : ℕ) (hcur : curOff + 2 * w ≤ B)
    (rD0 rD1 : Fin 16) (hd : rD0 ≠ rC ∧ rD0 ≠ rEq ∧ rD0 ≠ rTmp ∧ rD0 ≠ rBit ∧ rD0 ≠ rD ∧
      rD1 ≠ rC ∧ rD1 ≠ rEq ∧ rD1 ≠ rTmp ∧ rD1 ≠ rBit ∧ rD1 ≠ rD)
    (hb2 : bound ≤ 2 ^ w) (j : ℕ) (hj : j < bound) (d : HeadDir)
    (xP : Fin m → Bool) (vM : Fin B → Bool) (regs : Fin 16 → Bool) (hc : regs rC = false)
    (p : Fin bound) (dir : HeadDir)
    (hpEnc : ∀ k : Fin w, vM ⟨curOff + k.val, by omega⟩ = bitOfNat p.val k.val)
    (hd0 : regs rD0 = dir.bit0) (hd1 : regs rD1 = dir.bit1) :
    let P := vMoveHeadBr (m := m) curOff w bound hcur rD0 rD1 j hj d
    P.length ≤ 7 * w + 5 ∧ P.all CondRWOp.isClean = true ∧
    (∀ k : Fin w, (evalCondRWProg xP P (vM, regs)).1 ⟨curOff + w + k.val, by omega⟩ =
      if p.val = j ∧ dir = d then bitOfNat (moveHead p dir).val k.val else vM ⟨curOff + w + k.val, by omega⟩) ∧
    (∀ u : Fin B, (u.val < curOff + w ∨ curOff + 2 * w ≤ u.val) → (evalCondRWProg xP P (vM, regs)).1 u = vM u) ∧
    (∀ r : Fin 16, r ≠ rEq → r ≠ rTmp → r ≠ rBit → (evalCondRWProg xP P (vM, regs)).2 r = regs r) := by
  have h1 := vEqConstBits_spec (m := m) rEq (by decide) curOff w (by omega) (fun k => bitOfNat j k.val) xP vM regs
  set r1 := (evalCondRWProg xP (vEqConstBits rEq curOff w (by omega) (fun k => bitOfNat j k.val)) (vM, regs)).2
  have h2 := rwAndEqBit_spec (m := m) (B := B) rEq rTmp rD0 d.bit0 (by decide) hd.2.2.1 xP vM r1
  set r2 := (evalCondRWProg xP (rwAndEqBit rEq rTmp rD0 d.bit0) (vM, r1)).2
  have h3 := rwAndEqBit_spec (m := m) (B := B) rEq rTmp rD1 d.bit1 (by decide) hd.2.2.2.2.2.2.2.1 xP vM r2
  set r3 := (evalCondRWProg xP (rwAndEqBit rEq rTmp rD1 d.bit1) (vM, r2)).2
  have hr3p : ∀ r : Fin 16, r ≠ rEq → r ≠ rTmp → r ≠ rBit → r3 r = regs r := fun r h1' h2' h3' =>
    (h3.2.2 r h1' h2').trans ((h2.2.2 r h1' h2').trans (h1.2.2.2.2 r h1' h2' h3'))
  have h4 := vCondConstBits_spec (m := m) (curOff + w) w (by omega)
    (fun k => bitOfNat (moveHead ⟨j, hj⟩ d).val k.val) xP vM r3
    ((hr3p rC (by decide) (by decide) (by decide)).trans hc)
  have hev : evalCondRWProg xP (vMoveHeadBr curOff w bound hcur rD0 rD1 j hj d) (vM, regs) =
      evalCondRWProg xP (vCondConstBits (curOff + w) w (by omega)
        (fun k => bitOfNat (moveHead ⟨j, hj⟩ d).val k.val)) (vM, r3) := by
    have h12 : (evalCondRWProg xP (vEqConstBits rEq curOff w (by omega) (fun k => bitOfNat j k.val) ++
        rwAndEqBit rEq rTmp rD0 d.bit0) (vM, regs)).1 = vM := by
      rw [evalCondRWProg_append_ro _ _ _ _ _ h1.2.2.1]; exact h2.1
    unfold vMoveHeadBr
    rw [evalCondRWProg_append_ro _ _ _ _ _ (by rw [evalCondRWProg_append_ro _ _ _ _ _ h12]; exact h3.1),
      evalCondRWProg_append_ro _ _ _ _ _ h12, evalCondRWProg_append_ro _ _ _ _ _ h1.2.2.1]
  have hr3eq : r3 rEq = decide (p.val = j ∧ dir = d) := by
    have hdq : decide (∀ k : Fin w, vM ⟨curOff + k.val, by omega⟩ = bitOfNat j k.val) = decide (p.val = j) :=
      decide_eq_decide.mpr
        (by simpa [hpEnc] using eq_iff_bitOfNat_eq (lt_of_lt_of_le p.isLt hb2) (by omega : j < 2 ^ w))
    rw [h3.2.1, h2.2.1, h1.2.2.2.1, hdq, h1.2.2.2.2 rD0 hd.2.1 hd.2.2.1 hd.2.2.2.1, hd0,
      h2.2.2 rD1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1,
      h1.2.2.2.2 rD1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1, hd1]
    rw [Bool.eq_iff_iff]; simp [headDir_eq_iff, and_assoc]
  refine ⟨by have := h1.1; have := h4.1; simp only [vMoveHeadBr, rwAndEqBit, List.length_append, List.length_cons,
      List.length_nil]; omega,
    by simp only [vMoveHeadBr, List.all_append, h1.2.1, h4.2.1,
        rwAndEqBit_isClean rEq rTmp rD0 d.bit0 (by decide) (by decide) hd.2.2.2.2.1,
        rwAndEqBit_isClean rEq rTmp rD1 d.bit1 (by decide) (by decide) hd.2.2.2.2.2.2.2.2.2, Bool.and_self],
    fun k => by
      rw [hev, h4.2.2.1]
      simp only [show curOff + w ≤ curOff + w + k.val ∧ curOff + w + k.val < curOff + w + w by omega,
        and_self, ↓reduceDIte, Nat.add_sub_cancel_left, hr3eq]
      by_cases hc' : p.val = j ∧ dir = d
      · rcases hc' with ⟨hpj, rfl⟩; simp [selBool, hpj, show (⟨j, hj⟩ : Fin bound) = p from Fin.ext hpj.symm]
      · simp [selBool, hc'],
    fun u hu => by rw [hev, h4.2.2.1]; simp [show ¬(curOff + w ≤ u.val ∧ u.val < curOff + w + w) by omega],
    fun r a b c => by rw [hev, h4.2.2.2 r b c]; exact hr3p r a b c⟩
private theorem vMoveHeadProg_spec {m B : ℕ} (curOff w bound : ℕ) (hcur : curOff + 2 * w ≤ B)
    (rD0 rD1 : Fin 16) (hd : rD0 ≠ rC ∧ rD0 ≠ rEq ∧ rD0 ≠ rTmp ∧ rD0 ≠ rBit ∧ rD0 ≠ rD ∧
      rD1 ≠ rC ∧ rD1 ≠ rEq ∧ rD1 ≠ rTmp ∧ rD1 ≠ rBit ∧ rD1 ≠ rD)
    (hb2 : bound ≤ 2 ^ w) (xP : Fin m → Bool) (vM : Fin B → Bool) (regs : Fin 16 → Bool) (hc : regs rC = false)
    (p : Fin bound) (dir : HeadDir)
    (hpEnc : ∀ k : Fin w, vM ⟨curOff + k.val, by omega⟩ = bitOfNat p.val k.val)
    (hd0 : regs rD0 = dir.bit0) (hd1 : regs rD1 = dir.bit1) :
    let P := vMoveHeadProg (m := m) curOff w bound hcur rD0 rD1
    P.length ≤ bound * (21 * w + 15) + 2 * w ∧ P.all CondRWOp.isClean = true ∧
    (∀ k : Fin w, (evalCondRWProg xP P (vM, regs)).1 ⟨curOff + k.val, by omega⟩ = bitOfNat (moveHead p dir).val k.val) ∧
    (∀ u : Fin B, (u.val < curOff ∨ curOff + 2 * w ≤ u.val) → (evalCondRWProg xP P (vM, regs)).1 u = vM u) ∧
    (∀ r : Fin 16, r ≠ rEq → r ≠ rTmp → r ≠ rBit → (evalCondRWProg xP P (vM, regs)).2 r = regs r) := by
  let br (pd : Fin bound × HeadDir) := vMoveHeadBr (m := m) curOff w bound hcur rD0 rD1 pd.1.val pd.1.isLt pd.2
  let getH (pd : Fin bound × HeadDir) (st : (Fin B → Bool) × (Fin 16 → Bool))
      (hU : ∀ u : Fin B, (u.val < curOff + w ∨ curOff + 2 * w ≤ u.val) → st.1 u = vM u)
      (hR : ∀ r : Fin 16, r ≠ rEq → r ≠ rTmp → r ≠ rBit → st.2 r = regs r) :=
    vMoveHeadBr_spec curOff w bound hcur rD0 rD1 hd hb2 pd.1.val pd.1.isLt pd.2 xP st.1 st.2
      ((hR rC (by decide) (by decide) (by decide)).trans hc) p dir
      (fun k => (hU _ (Or.inl (by dsimp; omega))).trans (hpEnc k))
      ((hR rD0 hd.2.1 hd.2.2.1 hd.2.2.2.1).trans hd0)
      ((hR rD1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1).trans hd1)
  have hD := condRW_dispatch xP br
    (fun st => (∀ u : Fin B, (u.val < curOff + w ∨ curOff + 2 * w ≤ u.val) → st.1 u = vM u) ∧
      (∀ r : Fin 16, r ≠ rEq → r ≠ rTmp → r ≠ rBit → st.2 r = regs r))
    (fun st => ∀ k : Fin w, st.1 ⟨curOff + w + k.val, by omega⟩ = bitOfNat (moveHead p dir).val k.val)
    (p, dir) (headPairs bound)
    (fun pd _ st ⟨hU, hR⟩ => ⟨fun u hu => ((getH pd st hU hR).2.2.2.1 u hu).trans (hU u hu),
      fun r a b c => ((getH pd st hU hR).2.2.2.2 r a b c).trans (hR r a b c)⟩)
    (fun st ⟨hU, hR⟩ k => by simpa using (getH (p, dir) st hU hR).2.2.1 k)
    (fun pd _ hne st ⟨hU, hR⟩ hK k => by
      have hno : ¬(p.val = pd.1.val ∧ dir = pd.2) := fun ⟨a, b⟩ => hne (Prod.ext (Fin.ext a.symm) b.symm)
      simpa [hno, hK k] using (getH pd st hU hR).2.2.1 k) (vM, regs) ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  set stF := evalCondRWProg xP ((headPairs bound).flatMap br) (vM, regs)
  have hcp := vCopyBits_spec (m := m) (curOff + w) curOff w (by omega) (by omega) (Or.inr (by omega))
    xP stF.1 stF.2 ((hD.1.2 rC (by decide) (by decide) (by decide)).trans hc)
  have hmem : (p, dir) ∈ headPairs bound :=
    List.mem_flatMap.mpr ⟨p, List.mem_finRange p, List.mem_map.mpr ⟨dir, by cases dir <;> simp, rfl⟩⟩
  refine ⟨by have := hcp.1
             have hfl := flatMap_length_le (7 * w + 5) (headPairs bound) br fun pd _ =>
               (getH pd (vM, regs) (fun _ _ => rfl) (fun _ _ _ _ => rfl)).1
             rw [show (headPairs bound).length = bound * 3 by rw [headPairs, flatMap_map_length]; simp] at hfl
             simp only [vMoveHeadProg, List.length_append]; dsimp only [br] at hfl; linarith,
    by simp only [vMoveHeadProg, List.all_append, hcp.2.1, Bool.and_true]
       exact flatMap_all _ _ _ fun pd _ => (getH pd (vM, regs) (fun _ _ => rfl) (fun _ _ _ _ => rfl)).2.1,
    fun k => by change (evalCondRWProg xP ((headPairs bound).flatMap br ++ _) (vM, regs)).1 _ = _
                rw [evalCondRWProg_append, hcp.2.2.1]
                simpa [show curOff ≤ curOff + k.val ∧ curOff + k.val < curOff + w by omega] using hD.2 (Or.inr hmem) k,
    fun u hu => by change (evalCondRWProg xP ((headPairs bound).flatMap br ++ _) (vM, regs)).1 u = _
                   rw [evalCondRWProg_append, hcp.2.2.1]
                   simp only [show ¬(curOff ≤ u.val ∧ u.val < curOff + w) by omega, ↓reduceDIte]
                   exact hD.1.1 u (by omega),
    fun r a b c => by change (evalCondRWProg xP ((headPairs bound).flatMap br ++ _) (vM, regs)).2 r = _
                      rw [evalCondRWProg_append, hcp.2.2.2 r b c]; exact hD.1.2 r a b c⟩
/-! ## Section 5: Virtual-Memory `SpaceTM` Simulator + `[DK21-P2-2]` Cleanup (`CondRWOp.isClean`) -/
/-- Minimum virtual-memory slots for simulating `SpaceTM` `M` on `m`-bit prefix and `S` work cells. -/
def vTMMinSlots (M : SpaceTM) (m S : ℕ) : ℕ :=
  S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (m + 2) + 2 * Nat.clog 2 (M.states + 1)
/-- Encoding invariant stating that virtual memory `vM : Fin B → Bool` holds `TMConfig m S M`. -/
def VTMEncoded (M : SpaceTM) {m S B : ℕ} (hB : vTMMinSlots M m S ≤ B)
    (vM : Fin B → Bool) (cfg : TMConfig m S M) : Prop :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (m + 2); let wQ := Nat.clog 2 (M.states + 1)
  (∀ j : Fin S, vM ⟨j.val, by unfold vTMMinSlots at hB; omega⟩ = cfg.tape j) ∧
  (∀ k : Fin wW, vM ⟨S + k.val, by unfold vTMMinSlots at hB; omega⟩ = bitOfNat cfg.workHead.val k.val) ∧
  (∀ k : Fin wI, vM ⟨S + 2 * wW + k.val, by unfold vTMMinSlots at hB; omega⟩ = bitOfNat cfg.inHead.val k.val) ∧
  (∀ k : Fin wQ, vM ⟨S + 2 * wW + 2 * wI + k.val, by unfold vTMMinSlots at hB; omega⟩ = bitOfNat cfg.state.val k.val)
/-- The 6 possible `(inputSymbol, workSymbol)` pairs in a `SpaceTM` transition table. -/
private def tmSymPairs : List (Option Bool × Bool) :=
  [(none, false), (none, true), (some false, false), (some false, true), (some true, false), (some true, true)]
/-- Matches `Option Bool` input symbol against `(rInEnd, rInVal)` into accumulator `rEq`. -/
private def tmMatchOpt {m B : ℕ} : Option Bool → List (CondRWOp m B 16)
  | none => rwAndEqBit rEq rTmp rInEnd true
  | some bv => rwAndEqBit rEq rTmp rInEnd false ++ rwAndEqBit rEq rTmp rInVal bv
/-- Writes the 5 transition output bits conditionally on `rEq`. -/
private def rwSet5 {m B : ℕ} (b0 b1 b2 b3 b4 : Bool) : List (CondRWOp m B 16) :=
  rwCondConstReg rNewSym rEq rTmp b0 ++ rwCondConstReg rDIn0 rEq rTmp b1 ++
  rwCondConstReg rDIn1 rEq rTmp b2 ++ rwCondConstReg rDWk0 rEq rTmp b3 ++ rwCondConstReg rDWk1 rEq rTmp b4
/-- One TM transition branch `(q, opt, bw)`. -/
private def vTMTransBr (M : SpaceTM) {m S B : ℕ} (hB : vTMMinSlots M m S ≤ B)
    (q : Fin M.states) (opt : Option Bool) (bw : Bool) : List (CondRWOp m B 16) :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (m + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offQ := S + 2 * wW + 2 * wI; let res := M.trans q opt bw
  have hle : offQ + 2 * wQ ≤ B := by unfold vTMMinSlots at hB; dsimp [offQ, wW, wI, wQ]; omega
  vEqConstBits rEq offQ wQ (by omega) (fun k => bitOfNat q.val k.val) ++ tmMatchOpt opt ++
  rwAndEqBit rEq rTmp rTapeV bw ++ vCondConstBits (offQ + wQ) wQ (by omega) (fun k => bitOfNat res.1.val k.val) ++
  rwSet5 res.2.1 res.2.2.1.bit0 res.2.2.1.bit1 res.2.2.2.bit0 res.2.2.2.bit1
/-- All `6 * M.states` transition table triples `(q, inSym, workSym)`. -/
private def tmTransList (M : SpaceTM) : List (Fin M.states × Option Bool × Bool) :=
  (List.finRange M.states).flatMap fun q => tmSymPairs.map fun p => (q, p.1, p.2)
/-- One full virtual-memory `SpaceTM` step in `CondRWOp m B 16` (`R = 16` constant registers). -/
def vTMStepProg (M : SpaceTM) {m S B : ℕ} (hB : vTMMinSlots M m S ≤ B) : List (CondRWOp m B 16) :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (m + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offI := S + 2 * wW; let offQ := offI + 2 * wI
  have hle : offQ + 2 * wQ ≤ B := by unfold vTMMinSlots at hB; dsimp [offQ, offI, wW, wI, wQ]; omega
  vMuxEval m offI wI (by omega) rInVal (fun i hi => .readPrefix i hi rBit) ++
  vEqConstBits rInEnd offI wI (by omega) (fun k => bitOfNat m k.val) ++
  vMuxEval S S wW (by omega) rTapeV (fun j hj => .readVirt j (by omega) rBit) ++
  ((tmTransList M).flatMap fun t => vTMTransBr M hB t.1 t.2.1 t.2.2) ++
  (flatRange S fun j hj => vEqConstBits rEq S wW (by omega) (fun k => bitOfNat j k.val) ++
    [.readVirt j (by omega) rBit, .sel rBit rEq rNewSym rBit, .condWriteVirt j (by omega) rC rBit]) ++
  vMoveHeadProg S wW S (by omega) rDWk0 rDWk1 ++ vMoveHeadProg offI wI (m + 1) (by omega) rDIn0 rDIn1 ++
  vCopyBits (offQ + wQ) offQ wQ (by omega) (by omega) (Or.inr (by omega))
/-- Upper bound on `CondRWOp` length of `vTMStepProg`. -/
def vTMStepLenBound (M : SpaceTM) (m S : ℕ) : ℕ :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (m + 2); let wQ := Nat.clog 2 (M.states + 1)
  (1 + m * (3 * wI + 3)) + (3 * wI + 1) + (1 + S * (3 * wW + 3)) + M.states * (42 * wQ + 102) +
  S * (3 * wW + 4) + (S * (21 * wW + 15) + 2 * wW) + ((m + 1) * (21 * wI + 15) + 2 * wI) + 2 * wQ
/-- Full virtual-memory `SpaceTM` simulator (`t` steps) + `[DK21-P2-2]` `c = 0` cleanup. -/
def vTMSimAndCleanProg (M : SpaceTM) {m S B : ℕ} (hB : vTMMinSlots M m S ≤ B) (t : ℕ) : List (CondRWOp m B 16) :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (m + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offQ := S + 2 * wW + 2 * wI
  have hle : offQ + 2 * wQ ≤ B := by unfold vTMMinSlots at hB; dsimp [offQ, wW, wI, wQ]; omega
  vConstBits 0 (offQ + wQ) (by omega)
    (fun k => if offQ ≤ k.val then bitOfNat M.initState.val (k.val - offQ) else false) ++
  (flatRange t fun _ _ => vTMStepProg M hB) ++
  vMuxEval M.states offQ wQ (by omega) rH (fun q hq => .const rBit (M.accept ⟨q, hq⟩)) ++
  vConstBits 0 B (by omega) (fun _ => false)
/-- Upper bound on `CondRWOp` length of `vTMSimAndCleanProg`. -/
def vTMSimLenBound (M : SpaceTM) (m S B t : ℕ) : ℕ :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (m + 2); let wQ := Nat.clog 2 (M.states + 1)
  2 * (S + 2 * wW + 2 * wI + wQ) + t * vTMStepLenBound M m S + (1 + M.states * (3 * wQ + 3)) + 2 * B
private def tmTransOutRegs (M : SpaceTM) (rg : Fin 16 → Bool) (res : Fin M.states × Bool × HeadDir × HeadDir) : Prop :=
  rg rNewSym = res.2.1 ∧ rg rDIn0 = res.2.2.1.bit0 ∧ rg rDIn1 = res.2.2.1.bit1 ∧
  rg rDWk0 = res.2.2.2.bit0 ∧ rg rDWk1 = res.2.2.2.bit1
private theorem rwSet5_spec {m B : ℕ} (b0 b1 b2 b3 b4 : Bool) (xP : Fin m → Bool) (vM : Fin B → Bool)
    (rg : Fin 16 → Bool) :
    (rwSet5 (m := m) (B := B) b0 b1 b2 b3 b4).length = 10 ∧
    (rwSet5 (m := m) (B := B) b0 b1 b2 b3 b4).all CondRWOp.isClean = true ∧
    (evalCondRWProg xP (rwSet5 b0 b1 b2 b3 b4) (vM, rg)).1 = vM ∧
    (evalCondRWProg xP (rwSet5 b0 b1 b2 b3 b4) (vM, rg)).2 rNewSym = selBool (rg rEq) b0 (rg rNewSym) ∧
    (evalCondRWProg xP (rwSet5 b0 b1 b2 b3 b4) (vM, rg)).2 rDIn0 = selBool (rg rEq) b1 (rg rDIn0) ∧
    (evalCondRWProg xP (rwSet5 b0 b1 b2 b3 b4) (vM, rg)).2 rDIn1 = selBool (rg rEq) b2 (rg rDIn1) ∧
    (evalCondRWProg xP (rwSet5 b0 b1 b2 b3 b4) (vM, rg)).2 rDWk0 = selBool (rg rEq) b3 (rg rDWk0) ∧
    (evalCondRWProg xP (rwSet5 b0 b1 b2 b3 b4) (vM, rg)).2 rDWk1 = selBool (rg rEq) b4 (rg rDWk1) ∧
    (∀ r ∈ [rC, rG, rH, rOut, rInVal, rInEnd, rTapeV],
      (evalCondRWProg xP (rwSet5 b0 b1 b2 b3 b4) (vM, rg)).2 r = rg r) := by
  refine ⟨by simp [rwSet5, rwCondConstReg], by simp only [rwSet5, List.all_append,
      rwCondConstReg_isClean rNewSym rEq rTmp b0 (by decide) (by decide) (by decide),
      rwCondConstReg_isClean rDIn0 rEq rTmp b1 (by decide) (by decide) (by decide),
      rwCondConstReg_isClean rDIn1 rEq rTmp b2 (by decide) (by decide) (by decide),
      rwCondConstReg_isClean rDWk0 rEq rTmp b3 (by decide) (by decide) (by decide),
      rwCondConstReg_isClean rDWk1 rEq rTmp b4 (by decide) (by decide) (by decide), Bool.and_self], ?_⟩
  simp only [rwSet5, rwCondConstReg, List.cons_append, List.nil_append, evalCondRWProg, evalCondRWOp, ↓reduceIte,
    show rEq ≠ rTmp by decide, show rEq ≠ rNewSym by decide, show rEq ≠ rDIn0 by decide, show rEq ≠ rDIn1 by decide,
    show rEq ≠ rDWk0 by decide, show rNewSym ≠ rTmp by decide, show rNewSym ≠ rDIn0 by decide,
    show rNewSym ≠ rDIn1 by decide, show rNewSym ≠ rDWk0 by decide, show rNewSym ≠ rDWk1 by decide,
    show rDIn0 ≠ rNewSym by decide, show rDIn0 ≠ rTmp by decide, show rDIn0 ≠ rDIn1 by decide,
    show rDIn0 ≠ rDWk0 by decide, show rDIn0 ≠ rDWk1 by decide, show rDIn1 ≠ rNewSym by decide,
    show rDIn1 ≠ rDIn0 by decide, show rDIn1 ≠ rTmp by decide, show rDIn1 ≠ rDWk0 by decide,
    show rDIn1 ≠ rDWk1 by decide, show rDWk0 ≠ rNewSym by decide, show rDWk0 ≠ rDIn0 by decide,
    show rDWk0 ≠ rDIn1 by decide, show rDWk0 ≠ rTmp by decide, show rDWk0 ≠ rDWk1 by decide,
    show rDWk1 ≠ rNewSym by decide, show rDWk1 ≠ rDIn0 by decide, show rDWk1 ≠ rDIn1 by decide,
    show rDWk1 ≠ rDWk0 by decide, show rDWk1 ≠ rTmp by decide]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun r hr => by
    have hn : r ≠ rTmp ∧ r ≠ rNewSym ∧ r ≠ rDIn0 ∧ r ≠ rDIn1 ∧ r ≠ rDWk0 ∧ r ≠ rDWk1 := by revert r hr; decide
    simp [hn]⟩
private theorem vTMTransBr_spec (M : SpaceTM) {m S B : ℕ} (hB : vTMMinSlots M m S ≤ B)
    (q : Fin M.states) (opt : Option Bool) (bw : Bool) (xP : Fin m → Bool) (vM : Fin B → Bool)
    (regs : Fin 16 → Bool) (hc : regs rC = false) (cfg : TMConfig m S M) (henc : VTMEncoded M hB vM cfg)
    (hIn : (if regs rInEnd then none else some (regs rInVal)) = tmReadInput xP cfg.inHead)
    (hTp : regs rTapeV = cfg.tape cfg.workHead) :
    let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (m + 2); let wQ := Nat.clog 2 (M.states + 1)
    let offQ := S + 2 * wW + 2 * wI; let res := M.trans q opt bw
    let hit := cfg.state = q ∧ tmReadInput xP cfg.inHead = opt ∧ cfg.tape cfg.workHead = bw
    let P := vTMTransBr M hB q opt bw; let st := evalCondRWProg xP P (vM, regs)
    P.length ≤ 7 * wQ + 17 ∧ P.all CondRWOp.isClean = true ∧
    (∀ k : Fin wQ, st.1 ⟨offQ + wQ + k.val, by unfold vTMMinSlots at hB; omega⟩ =
      if hit then bitOfNat res.1.val k.val else vM ⟨offQ + wQ + k.val, by unfold vTMMinSlots at hB; omega⟩) ∧
    (∀ u : Fin B, (u.val < offQ + wQ ∨ offQ + 2 * wQ ≤ u.val) → st.1 u = vM u) ∧
    (hit → tmTransOutRegs M st.2 res) ∧
    (¬hit → ∀ r ∈ [rNewSym, rDIn0, rDIn1, rDWk0, rDWk1], st.2 r = regs r) ∧
    (∀ r ∈ [rC, rG, rH, rOut, rInVal, rInEnd, rTapeV], st.2 r = regs r) := by
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (m + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offQ := S + 2 * wW + 2 * wI; let res := M.trans q opt bw
  have hle : offQ + 2 * wQ ≤ B := by unfold vTMMinSlots at hB; dsimp [offQ, wW, wI, wQ]; omega
  let pQ := vEqConstBits (m := m) (B := B) rEq offQ wQ (by omega) (fun k => bitOfNat q.val k.val)
  let pOpt : List (CondRWOp m B 16) := tmMatchOpt opt; let pTp := rwAndEqBit (m := m) (B := B) rEq rTmp rTapeV bw
  let pC := vCondConstBits (m := m) (B := B) (offQ + wQ) wQ (by omega) (fun k => bitOfNat res.1.val k.val)
  let pRs : List (CondRWOp m B 16) := rwSet5 res.2.1 res.2.2.1.bit0 res.2.2.1.bit1 res.2.2.2.bit0 res.2.2.2.bit1
  have h1 := vEqConstBits_spec (m := m) (B := B) rEq (by decide) offQ wQ (by omega)
    (fun k => bitOfNat q.val k.val) xP vM regs
  set r1 := (evalCondRWProg xP pQ (vM, regs)).2
  have hq2 : M.states ≤ 2 ^ wQ := le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide) _)
  have hr1q : r1 rEq = decide (cfg.state = q) := h1.2.2.2.1.trans (decide_eq_decide.mpr (by
    simpa [offQ, wW, wI, henc.2.2.2, Fin.ext_iff] using
      eq_iff_bitOfNat_eq (lt_of_lt_of_le cfg.state.isLt hq2) (lt_of_lt_of_le q.isLt hq2)))
  have hOpt : pOpt.length ≤ 4 ∧ pOpt.all CondRWOp.isClean = true ∧ (evalCondRWProg xP pOpt (vM, r1)).1 = vM ∧
      (evalCondRWProg xP pOpt (vM, r1)).2 rEq = decide (cfg.state = q ∧ tmReadInput xP cfg.inHead = opt) ∧
      (∀ r : Fin 16, r ≠ rEq → r ≠ rTmp → (evalCondRWProg xP pOpt (vM, r1)).2 r = r1 r) := by
    cases opt with
    | none =>
      have ha := rwAndEqBit_spec (m := m) (B := B) rEq rTmp rInEnd true (by decide) (by decide) xP vM r1
      exact ⟨by simp [pOpt, tmMatchOpt, rwAndEqBit],
        rwAndEqBit_isClean rEq rTmp rInEnd true (by decide) (by decide) (by decide), ha.1, by
        dsimp only [pOpt, tmMatchOpt]
        rw [ha.2.1, hr1q, h1.2.2.2.2 rInEnd (by decide) (by decide) (by decide), ← hIn]
        cases regs rInEnd <;> by_cases hqs : cfg.state = q <;> simp [hqs], ha.2.2⟩
    | some bv =>
      have ha1 := rwAndEqBit_spec (m := m) (B := B) rEq rTmp rInEnd false (by decide) (by decide) xP vM r1
      set r1' := (evalCondRWProg xP (rwAndEqBit rEq rTmp rInEnd false) (vM, r1)).2
      have ha2 := rwAndEqBit_spec (m := m) (B := B) rEq rTmp rInVal bv (by decide) (by decide) xP vM r1'
      have hEvO : evalCondRWProg xP pOpt (vM, r1) =
          evalCondRWProg xP (rwAndEqBit rEq rTmp rInVal bv) (vM, r1') := evalCondRWProg_append_ro _ _ _ _ _ ha1.1
      exact ⟨by simp [pOpt, tmMatchOpt, rwAndEqBit],
        by simp only [pOpt, tmMatchOpt, List.all_append,
          rwAndEqBit_isClean rEq rTmp rInEnd false (by decide) (by decide) (by decide),
          rwAndEqBit_isClean rEq rTmp rInVal bv (by decide) (by decide) (by decide), Bool.and_self],
        by rw [hEvO]; exact ha2.1, by
        rw [hEvO, ha2.2.1, ha1.2.1, hr1q, ha1.2.2 rInVal (by decide) (by decide),
          h1.2.2.2.2 rInEnd (by decide) (by decide) (by decide),
          h1.2.2.2.2 rInVal (by decide) (by decide) (by decide), ← hIn]
        cases regs rInEnd <;> cases regs rInVal <;> cases bv <;> by_cases hqs : cfg.state = q <;> simp [hqs],
        fun r a b => by rw [hEvO]; exact (ha2.2.2 r a b).trans (ha1.2.2 r a b)⟩
  set r2 := (evalCondRWProg xP pOpt (vM, r1)).2
  have h3 := rwAndEqBit_spec (m := m) (B := B) rEq rTmp rTapeV bw (by decide) (by decide) xP vM r2
  set r3 := (evalCondRWProg xP pTp (vM, r2)).2
  have hr3p : ∀ r : Fin 16, r ≠ rEq → r ≠ rTmp → r ≠ rBit → r3 r = regs r := fun r a b c =>
    (h3.2.2 r a b).trans ((hOpt.2.2.2.2 r a b).trans (h1.2.2.2.2 r a b c))
  have hr3eq : r3 rEq = decide (cfg.state = q ∧ tmReadInput xP cfg.inHead = opt ∧ cfg.tape cfg.workHead = bw) := by
    rw [h3.2.1, hOpt.2.2.2.1, hOpt.2.2.2.2 rTapeV (by decide) (by decide),
      h1.2.2.2.2 rTapeV (by decide) (by decide) (by decide), hTp]
    by_cases h1' : cfg.state = q ∧ tmReadInput xP cfg.inHead = opt <;>
      by_cases h2' : cfg.tape cfg.workHead = bw <;> simp [h1', h2']
  have h4 := vCondConstBits_spec (m := m) (B := B) (offQ + wQ) wQ (by omega)
    (fun k => bitOfNat res.1.val k.val) xP vM r3 ((hr3p rC (by decide) (by decide) (by decide)).trans hc)
  set s4 := evalCondRWProg xP pC (vM, r3)
  have hs4p : ∀ r : Fin 16, r ≠ rEq → r ≠ rTmp → r ≠ rBit → s4.2 r = regs r := fun r a b c =>
    (h4.2.2.2 r b c).trans (hr3p r a b c)
  have hs4eq : s4.2 rEq = r3 rEq := h4.2.2.2 rEq (by decide) (by decide)
  have heqL : vTMTransBr M hB q opt bw = (((pQ ++ pOpt) ++ pTp) ++ pC) ++ pRs := rfl
  have hev : evalCondRWProg xP (vTMTransBr M hB q opt bw) (vM, regs) = evalCondRWProg xP pRs (s4.1, s4.2) := by
    have h12 : (evalCondRWProg xP (pQ ++ pOpt) (vM, regs)).1 = vM := by
      rw [evalCondRWProg_append_ro _ _ _ _ _ h1.2.2.1]; exact hOpt.2.2.1
    rw [heqL, evalCondRWProg_append, evalCondRWProg_append, evalCondRWProg_append_ro _ _ _ _ _ h12,
      evalCondRWProg_append_ro _ _ _ _ _ h1.2.2.1, prod_eq_fst h3.1]
  have hpRs := rwSet5_spec (m := m) (B := B) res.2.1 res.2.2.1.bit0 res.2.2.1.bit1
    res.2.2.2.bit0 res.2.2.2.bit1 xP s4.1 s4.2
  refine ⟨by rw [heqL]; have := h1.1; have := hOpt.1; have := h4.1; have := hpRs.1
             dsimp only [pQ, pC, pRs] at *; simp only [List.length_append, show pTp.length = 2 from rfl]; omega,
    by rw [heqL]; dsimp only [pQ, pTp, pC, pRs]
       simp only [List.all_append, h1.2.1, hOpt.2.1, h4.2.1, hpRs.2.1,
         rwAndEqBit_isClean rEq rTmp rTapeV bw (by decide) (by decide) (by decide), Bool.and_self],
    fun k => by rw [hev, hpRs.2.2.1]; dsimp only [s4, pC]; rw [h4.2.2.1]
                have hkB : offQ + wQ ≤ offQ + wQ + k.val ∧ offQ + wQ + k.val < offQ + wQ + wQ := by omega
                dsimp only [offQ, wW, wI, wQ] at hkB ⊢; simp only [hkB, Nat.add_sub_cancel_left, hr3eq]
                by_cases hh : cfg.state = q ∧ tmReadInput xP cfg.inHead = opt ∧ cfg.tape cfg.workHead = bw <;>
                  simp [selBool, hh, res],
    fun u hu => by rw [hev, hpRs.2.2.1]; dsimp only [s4, pC]; rw [h4.2.2.1]
                   simp [show ¬(offQ + wQ ≤ u.val ∧ u.val < offQ + wQ + wQ) by omega],
    fun hh => by dsimp only [tmTransOutRegs]; rw [hev, hpRs.2.2.2.1, hpRs.2.2.2.2.1, hpRs.2.2.2.2.2.1,
        hpRs.2.2.2.2.2.2.1, hpRs.2.2.2.2.2.2.2.1, hs4eq, hr3eq]; simp [selBool, hh, res],
    fun hnh r hr => by
      rw [hev]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hpRs.2.2.2.1, hs4eq, hr3eq, hs4p rNewSym (by decide) (by decide) (by decide)]; simp [selBool, hnh]
      · rw [hpRs.2.2.2.2.1, hs4eq, hr3eq, hs4p rDIn0 (by decide) (by decide) (by decide)]; simp [selBool, hnh]
      · rw [hpRs.2.2.2.2.2.1, hs4eq, hr3eq, hs4p rDIn1 (by decide) (by decide) (by decide)]; simp [selBool, hnh]
      · rw [hpRs.2.2.2.2.2.2.1, hs4eq, hr3eq, hs4p rDWk0 (by decide) (by decide) (by decide)]; simp [selBool, hnh]
      · rw [hpRs.2.2.2.2.2.2.2.1, hs4eq, hr3eq, hs4p rDWk1 (by decide) (by decide) (by decide)]; simp [selBool, hnh],
    fun r hr => by
      rw [hev, hpRs.2.2.2.2.2.2.2.2 r hr]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hs4p _ (by decide) (by decide) (by decide)⟩
private theorem vTMStepProg_spec (M : SpaceTM) {m S B : ℕ} (hB : vTMMinSlots M m S ≤ B)
    (xP : Fin m → Bool) (vM : Fin B → Bool) (regs : Fin 16 → Bool) (hc : regs rC = false)
    (cfg : TMConfig m S M) (henc : VTMEncoded M hB vM cfg) :
    (vTMStepProg M hB).length ≤ vTMStepLenBound M m S ∧ (vTMStepProg M hB).all CondRWOp.isClean = true ∧
    VTMEncoded M hB (evalCondRWProg xP (vTMStepProg M hB) (vM, regs)).1 (tmStep M xP cfg) := by
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (m + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offI := S + 2 * wW; let offQ := offI + 2 * wI
  have hle : offQ + 2 * wQ ≤ B := by unfold vTMMinSlots at hB; dsimp [offQ, offI, wW, wI, wQ]; omega
  have hS2 : S ≤ 2 ^ wW := le_trans (Nat.le_succ S) (Nat.le_pow_clog (by decide) _)
  have hm2 : m + 1 ≤ 2 ^ wI := le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide) _)
  let p1a := vMuxEval (m := m) (B := B) m offI wI (by omega) rInVal (fun i hi => .readPrefix i hi rBit)
  have h1a := vMuxEval_spec (m := m) (B := B) m offI wI (by omega) rInVal (by decide)
    (fun i hi => .readPrefix i hi rBit) (fun i hi => xP ⟨i, hi⟩) xP vM regs
    (fun _ _ => by simp [CondRWOp.isClean]; decide) (fun _ _ _ => rfl) cfg.inHead.val
    (lt_of_lt_of_le cfg.inHead.isLt hm2) (by omega) henc.2.2.1
  set r1a := (evalCondRWProg xP p1a (vM, regs)).2
  let p1b := vEqConstBits (m := m) (B := B) rInEnd offI wI (by omega) (fun k => bitOfNat m k.val)
  have h1b := vEqConstBits_spec (m := m) (B := B) rInEnd (by decide) offI wI (by omega)
    (fun k => bitOfNat m k.val) xP vM r1a
  set r1b := (evalCondRWProg xP p1b (vM, r1a)).2
  have h1bIn : (if r1b rInEnd then none else some (r1b rInVal)) = tmReadInput xP cfg.inHead := by
    have hE : r1b rInEnd = decide (cfg.inHead.val = m) := h1b.2.2.2.1.trans (decide_eq_decide.mpr (by
      simpa [offI, wW, henc.2.2.1] using
        eq_iff_bitOfNat_eq (lt_of_lt_of_le cfg.inHead.isLt hm2) (by omega : m < 2 ^ wI)))
    have hV : r1b rInVal = r1a rInVal := h1b.2.2.2.2 rInVal (by decide) (by decide) (by decide)
    simp only [hE, hV]; unfold tmReadInput; by_cases hlt : cfg.inHead.val < m
    · simp only [hlt, show cfg.inHead.val ≠ m by omega, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact congrArg some (h1a.2.2.2.1 hlt)
    · simp [show cfg.inHead.val = m by have := cfg.inHead.isLt; omega]
  let p2 := vMuxEval (m := m) (B := B) S S wW (by omega) rTapeV (fun j hj => .readVirt j (by omega) rBit)
  have h2 := vMuxEval_spec (m := m) (B := B) S S wW (by omega) rTapeV (by decide)
    (fun j hj => .readVirt j (by omega) rBit) (fun j hj => vM ⟨j, by omega⟩) xP vM r1b
    (fun _ _ => by simp [CondRWOp.isClean]; decide) (fun _ _ _ => rfl) cfg.workHead.val
    (lt_of_lt_of_le cfg.workHead.isLt hS2) hS2 henc.2.1
  set r2 := (evalCondRWProg xP p2 (vM, r1b)).2
  have hr2C : r2 rC = false := (h2.2.2.2.2 rC (by decide) (by decide) (by decide) (by decide)).trans
    ((h1b.2.2.2.2 rC (by decide) (by decide) (by decide)).trans
      ((h1a.2.2.2.2 rC (by decide) (by decide) (by decide) (by decide)).trans hc))
  have h2In : (if r2 rInEnd then none else some (r2 rInVal)) = tmReadInput xP cfg.inHead := by
    have hE : r2 rInEnd = r1b rInEnd := h2.2.2.2.2 rInEnd (by decide) (by decide) (by decide) (by decide)
    have hV : r2 rInVal = r1b rInVal := h2.2.2.2.2 rInVal (by decide) (by decide) (by decide) (by decide)
    simp only [hE, hV]; exact h1bIn
  have h2Tp : r2 rTapeV = cfg.tape cfg.workHead := (h2.2.2.2.1 cfg.workHead.isLt).trans (henc.1 cfg.workHead)
  let resT := M.trans cfg.state (tmReadInput xP cfg.inHead) (cfg.tape cfg.workHead)
  let key := (cfg.state, tmReadInput xP cfg.inHead, cfg.tape cfg.workHead)
  let trBr (t : Fin M.states × Option Bool × Bool) := vTMTransBr (m := m) M hB t.1 t.2.1 t.2.2
  have getT (t : Fin M.states × Option Bool × Bool) (st : (Fin B → Bool) × (Fin 16 → Bool))
      (hU : ∀ u : Fin B, (u.val < offQ + wQ ∨ offQ + 2 * wQ ≤ u.val) → st.1 u = vM u)
      (hR : ∀ r ∈ [rC, rG, rH, rOut, rInVal, rInEnd, rTapeV], st.2 r = r2 r) :=
    vTMTransBr_spec M hB t.1 t.2.1 t.2.2 xP st.1 st.2 ((hR rC (by simp)).trans hr2C) cfg
      ⟨fun j => (hU _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (henc.1 j),
       fun k => (hU _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (henc.2.1 k),
       fun k => (hU _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (henc.2.2.1 k),
       fun k => (hU _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (henc.2.2.2 k)⟩
      (by rw [hR rInEnd (by simp), hR rInVal (by simp)]; exact h2In) ((hR rTapeV (by simp)).trans h2Tp)
  have hmemT : key ∈ tmTransList M := List.mem_flatMap.mpr ⟨cfg.state, List.mem_finRange _,
    List.mem_map.mpr ⟨(tmReadInput xP cfg.inHead, cfg.tape cfg.workHead), by
      cases tmReadInput xP cfg.inHead with
      | none => cases cfg.tape cfg.workHead <;> decide
      | some bv => cases bv <;> cases cfg.tape cfg.workHead <;> decide, rfl⟩⟩
  let p3 := (tmTransList M).flatMap trBr; set s3 := evalCondRWProg xP p3 (vM, r2)
  have h3D := condRW_dispatch xP trBr
    (fun st => (∀ u : Fin B, (u.val < offQ + wQ ∨ offQ + 2 * wQ ≤ u.val) → st.1 u = vM u) ∧
      (∀ r ∈ [rC, rG, rH, rOut, rInVal, rInEnd, rTapeV], st.2 r = r2 r))
    (fun st => (∀ k : Fin wQ, st.1 ⟨offQ + wQ + k.val, by omega⟩ = bitOfNat resT.1.val k.val) ∧
      tmTransOutRegs M st.2 resT) key (tmTransList M)
    (fun t _ st ⟨hU, hR⟩ => ⟨fun u hu => ((getT t st hU hR).2.2.2.1 u hu).trans (hU u hu),
      fun r hr => ((getT t st hU hR).2.2.2.2.2.2 r hr).trans (hR r hr)⟩)
    (fun st ⟨hU, hR⟩ => by
      have h1 := getT key st hU hR
      refine ⟨fun k => ?_, h1.2.2.2.2.1 ⟨rfl, rfl, rfl⟩⟩
      have := h1.2.2.1 k; dsimp only [offQ, offI, wW, wI, wQ] at this ⊢; simpa [resT, key] using this)
    (fun t _ hne st hI hH => by
      rcases hI with ⟨hU, hR⟩; rcases hH with ⟨hK, hO⟩
      have hno : ¬(cfg.state = t.1 ∧ tmReadInput xP cfg.inHead = t.2.1 ∧ cfg.tape cfg.workHead = t.2.2) :=
        fun ⟨a, b, c⟩ => hne (Prod.ext a.symm (Prod.ext b.symm c.symm))
      have h1 := getT t st hU hR; have hk := h1.2.2.2.2.2.1 hno
      refine ⟨fun k => ?_, ⟨(hk rNewSym (by simp)).trans hO.1, (hk rDIn0 (by simp)).trans hO.2.1,
        (hk rDIn1 (by simp)).trans hO.2.2.1, (hk rDWk0 (by simp)).trans hO.2.2.2.1,
        (hk rDWk1 (by simp)).trans hO.2.2.2.2⟩⟩
      have := h1.2.2.1 k; have hK' := hK k
      dsimp only [offQ, offI, wW, wI, wQ] at this hK' ⊢; simpa [hno, hK'] using this)
    (vM, r2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨h3Q, h3Out⟩ := h3D.2 (Or.inr hmemT); have hs3C : s3.2 rC = false := (h3D.1.2 rC (by simp)).trans hr2C
  let p4S (j : ℕ) (hj : j < S) : List (CondRWOp m B 16) :=
    vEqConstBits rEq S wW (by omega) (fun i => bitOfNat j i.val) ++
    [.readVirt j (by omega) rBit, .sel rBit rEq rNewSym rBit, .condWriteVirt j (by omega) rC rBit]
  let p4 := flatRange S p4S
  have h4F := vSliceLoop_spec (m := m) 0 S (3 * wW + 4) (by omega) (fun r => r ≠ rEq ∧ r ≠ rTmp ∧ r ≠ rBit)
    (by decide) p4S (fun j => if j = cfg.workHead then resT.2.1 else cfg.tape j) xP s3.1 s3.2 hs3C
    (fun j _ => by
      have := (vEqConstBits_spec (m := m) rEq (by decide) S wW (by omega) (fun i => bitOfNat j i.val) xP vM r2).1
      simp only [p4S, List.length_append, List.length_cons, List.length_nil]; omega)
    (fun j _ => by
      simp only [p4S, List.all_append, List.all_cons, List.all_nil, (vEqConstBits_spec (m := m) rEq (by decide) S wW
        (by omega) (fun i => bitOfNat j i.val) xP vM r2).2.1, CondRWOp.isClean, Bool.true_and]; decide)
    fun j hj vm rg hcg hrg hvm => by
      have heq := vEqConstBits_spec (m := m) rEq (by decide) S wW (by omega) (fun i => bitOfNat j i.val) xP vm rg
      have hwh : ∀ i : Fin wW, vm ⟨S + i.val, by omega⟩ = bitOfNat cfg.workHead.val i.val := fun i =>
        (hvm _ (Or.inr (by dsimp; omega))).trans
          ((h3D.1.1 _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (henc.2.1 i))
      have hiff : (∀ i : Fin wW, vm ⟨S + i.val, by omega⟩ = bitOfNat j i.val) ↔ cfg.workHead.val = j := by
        simpa [hwh] using eq_iff_bitOfNat_eq (lt_of_lt_of_le cfg.workHead.isLt hS2) (by omega : j < 2 ^ wW)
      dsimp only [p4S]; rw [evalCondRWProg_append_ro _ _ _ _ _ heq.2.2.1]
      set r1 := (evalCondRWProg xP (vEqConstBits rEq S wW (by omega) (fun i => bitOfNat j i.val)) (vm, rg)).2
      have hrc1 : r1 rC = false := (heq.2.2.2.2 rC (by decide) (by decide) (by decide)).trans hcg
      have hns1 : r1 rNewSym = resT.2.1 :=
        (heq.2.2.2.2 rNewSym (by decide) (by decide) (by decide)).trans ((hrg rNewSym (by decide)).trans h3Out.1)
      refine ⟨funext fun u => ?_, fun r hr => by simp only [evalCondRWProg, evalCondRWOp, hr.2.2, ↓reduceIte]
                                                 exact heq.2.2.2.2 r hr.1 hr.2.1 hr.2.2⟩
      simp only [evalCondRWProg, evalCondRWOp, ↓reduceIte, show rC ≠ rBit by decide, show rEq ≠ rBit by decide,
        show rNewSym ≠ rBit by decide, hrc1, Bool.false_eq_true, hns1, heq.2.2.2.1, decide_eq_decide.mpr hiff, selBool]
      by_cases hu : u = ⟨0 + j, by omega⟩
      · subst hu; simp only [Nat.zero_add, ↓reduceIte, hvm ⟨j, by omega⟩ (Or.inr (by dsimp; omega))]
        by_cases hw : (⟨j, hj⟩ : Fin S) = cfg.workHead
        · simp [hw, show cfg.workHead.val = j from (congrArg Fin.val hw).symm]
        · simp only [hw, show cfg.workHead.val ≠ j from fun e => hw (Fin.ext e.symm), decide_false,
            Bool.false_eq_true, ↓reduceIte]
          exact (h3D.1.1 ⟨j, by omega⟩ (Or.inl (by dsimp [offQ, offI]; omega))).trans (henc.1 ⟨j, hj⟩)
      · simp [show u ≠ ⟨j, by omega⟩ by simpa using hu]
  set s4 := evalCondRWProg xP p4 (s3.1, s3.2)
  have hs4U : ∀ u : Fin B, S ≤ u.val → s4.1 u = s3.1 u := fun u hu => by
    dsimp only [s4, p4]; rw [h4F.2.2.1]; simp [show ¬(u.val < S) by omega]
  have hs4R : ∀ r, r ≠ rEq → r ≠ rTmp → r ≠ rBit → s4.2 r = s3.2 r := fun r a b c => h4F.2.2.2 r ⟨a, b, c⟩
  let p5 := vMoveHeadProg (m := m) (B := B) S wW S (by omega) rDWk0 rDWk1
  let p6 := vMoveHeadProg (m := m) (B := B) offI wI (m + 1) (by omega) rDIn0 rDIn1
  let p7 := vCopyBits (m := m) (B := B) (offQ + wQ) offQ wQ (by omega) (by omega) (Or.inr (by omega))
  have h5 := vMoveHeadProg_spec (m := m) S wW S (by omega) rDWk0 rDWk1 (by decide) hS2 xP s4.1 s4.2
    ((hs4R rC (by decide) (by decide) (by decide)).trans hs3C) cfg.workHead resT.2.2.2
    (fun k => (hs4U _ (by dsimp; omega)).trans ((h3D.1.1 _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (henc.2.1 k)))
    ((hs4R rDWk0 (by decide) (by decide) (by decide)).trans h3Out.2.2.2.1)
    ((hs4R rDWk1 (by decide) (by decide) (by decide)).trans h3Out.2.2.2.2)
  set s5 := evalCondRWProg xP p5 (s4.1, s4.2)
  have hs5R : ∀ r, r ≠ rEq → r ≠ rTmp → r ≠ rBit → s5.2 r = s3.2 r := fun r a b c =>
    (h5.2.2.2.2 r a b c).trans (hs4R r a b c)
  have h6 := vMoveHeadProg_spec (m := m) offI wI (m + 1) (by omega) rDIn0 rDIn1 (by decide) hm2 xP s5.1 s5.2
    ((hs5R rC (by decide) (by decide) (by decide)).trans hs3C) cfg.inHead resT.2.2.1
    (fun k => (h5.2.2.2.1 _ (Or.inr (by dsimp; omega))).trans ((hs4U _ (by dsimp [offI]; omega)).trans
      ((h3D.1.1 _ (Or.inl (by dsimp [offQ]; omega))).trans (henc.2.2.1 k))))
    ((hs5R rDIn0 (by decide) (by decide) (by decide)).trans h3Out.2.1)
    ((hs5R rDIn1 (by decide) (by decide) (by decide)).trans h3Out.2.2.1)
  set s6 := evalCondRWProg xP p6 (s5.1, s5.2)
  have h7 := vCopyBits_spec (m := m) (offQ + wQ) offQ wQ (by omega) (by omega) (Or.inr (by omega)) xP s6.1 s6.2
    ((h6.2.2.2.2 rC (by decide) (by decide) (by decide)).trans
      ((hs5R rC (by decide) (by decide) (by decide)).trans hs3C))
  have hfull : evalCondRWProg xP (vTMStepProg M hB) (vM, regs) = evalCondRWProg xP p7 (s6.1, s6.2) := by
    have h123 : evalCondRWProg xP ((p1a ++ p1b) ++ p2) (vM, regs) = (vM, r2) := by
      rw [evalCondRWProg_append, evalCondRWProg_append_ro _ _ _ _ _ h1a.2.2.1, prod_eq_fst h1b.2.2.1]
      exact Prod.ext h2.2.2.1 rfl
    change evalCondRWProg xP (((((((p1a ++ p1b) ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7) (vM, regs) = _
    simp only [evalCondRWProg_append, h123]; rfl
  refine ⟨by change (((((((p1a ++ p1b) ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7).length ≤ vTMStepLenBound M m S
             have hL3 : p3.length ≤ M.states * (42 * wQ + 102) := by
               have hf := flatMap_length_le (7 * wQ + 17) (tmTransList M) trBr fun t _ =>
                 (getT t (vM, r2) (fun _ _ => rfl) (fun _ _ => rfl)).1
               have hTL : (tmTransList M).length = M.states * 6 := by
                 rw [tmTransList, flatMap_map_length]; simp [tmSymPairs]
               rw [hTL] at hf; dsimp only [p3]; linarith
             have := h1a.1; have := h1b.1; have := h2.1; have := h4F.1; have := h5.1; have := h6.1; have := h7.1
             dsimp only [p1a, p1b, p2, p4, p5, p6, p7, wW, wI, wQ] at *
             simp only [vTMStepLenBound, List.length_append]; omega,
    by change (((((((p1a ++ p1b) ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7).all CondRWOp.isClean = true
       dsimp only [p1a, p1b, p2, p3, p4, p5, p6, p7, trBr]
       simp only [List.all_append, h1a.2.1, h1b.2.1, h2.2.1, h4F.2.1, h5.2.1, h6.2.1, h7.2.1,
         Bool.and_true, Bool.true_and]
       exact flatMap_all _ (tmTransList M) _ fun t _ => (getT t (vM, r2) (fun _ _ => rfl) (fun _ _ => rfl)).2.1,
    ⟨fun j => by
       rw [hfull, h7.2.2.1]
       simp only [show ¬(offQ ≤ j.val ∧ j.val < offQ + wQ) by dsimp [offQ, offI]; omega, ↓reduceDIte]
       rw [h6.2.2.2.1 _ (Or.inl (by dsimp [offI]; omega)), h5.2.2.2.1 _ (Or.inl j.isLt)]
       dsimp only [s4, p4]; rw [h4F.2.2.1]; simp [tmStep, resT, j.isLt],
     fun k => by
       rw [hfull, h7.2.2.1]
       simp only [show ¬(offQ ≤ S + k.val ∧ S + k.val < offQ + wQ) by dsimp [offQ, offI]; omega, ↓reduceDIte]
       rw [h6.2.2.2.1 _ (Or.inl (by dsimp [offI]; omega))]; exact h5.2.2.1 k,
     fun k => by
       rw [hfull, h7.2.2.1]
       have hno : ¬(offQ ≤ offI + k.val ∧ offI + k.val < offQ + wQ) := by dsimp [offQ, offI]; omega
       dsimp only [offQ, offI, wW, wI, wQ] at hno ⊢; simp only [hno, ↓reduceDIte]; exact h6.2.2.1 k,
     fun k => by
       rw [hfull, h7.2.2.1]; have hyes : offQ ≤ offQ + k.val ∧ offQ + k.val < offQ + wQ := by omega
       dsimp only; dsimp only [offQ, offI, wW, wI, wQ] at hyes ⊢
       simp only [hyes, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
       rw [h6.2.2.2.1 _ (Or.inr (by dsimp [offQ, offI, wW, wI, wQ]; omega)),
         h5.2.2.2.1 _ (Or.inr (by dsimp [offQ, offI, wW, wI, wQ]; omega)),
         hs4U _ (by dsimp [offQ, offI, wW, wI, wQ]; omega)]
       simpa [tmStep, resT, offQ, offI, wW, wI, wQ] using h3Q k⟩⟩
/-- Virtual-memory `SpaceTM` simulator (`isClean`): computes `tmDecides` into `rH` and clears `vM` (`[DK21-P2-2]`). -/
theorem vTMSimAndCleanProg_spec (M : SpaceTM) {m S B : ℕ} (hS : 1 ≤ S) (hB : vTMMinSlots M m S ≤ B) (t : ℕ)
    (xP : Fin m → Bool) (vM : Fin B → Bool) (regs : Fin 16 → Bool) :
    let P := vTMSimAndCleanProg M hB t
    P.length ≤ vTMSimLenBound M m S B t ∧ P.all CondRWOp.isClean = true ∧
    (regs rC = false → (evalCondRWProg xP P (vM, regs)).1 = (fun _ => false) ∧
      (evalCondRWProg xP P (vM, regs)).2 rH = tmDecides hS M t xP) := by
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (m + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offQ := S + 2 * wW + 2 * wI
  have hle : offQ + 2 * wQ ≤ B := by unfold vTMMinSlots at hB; dsimp [offQ, wW, wI, wQ]; omega
  let initV : Fin (offQ + wQ) → Bool := fun k => if offQ ≤ k.val then bitOfNat M.initState.val (k.val - offQ) else false
  let pInit := vConstBits (m := m) (B := B) 0 (offQ + wQ) (by omega) initV
  let pLoop (k : ℕ) := flatRange k fun _ _ => vTMStepProg (m := m) M hB
  let pAcc := vMuxEval (m := m) (B := B) M.states offQ wQ (by omega) rH (fun q hq => .const rBit (M.accept ⟨q, hq⟩))
  let pClean := vConstBits (m := m) (B := B) 0 B (by omega) (fun _ => false); let rZ : Fin 16 → Bool := fun _ => false
  have hi0 := vConstBits_spec (m := m) 0 (offQ + wQ) (by omega) initV xP vM rZ rfl
  have hcl0 := vConstBits_spec (m := m) 0 B (by omega) (fun _ => false) xP vM rZ rfl
  have hInitEnc : ∀ (rg : Fin 16 → Bool), rg rC = false →
      VTMEncoded M hB (evalCondRWProg xP pInit (vM, rg)).1 (tmInitConfig m S hS M) := fun rg hrg => by
    rw [(vConstBits_spec (m := m) 0 (offQ + wQ) (by omega) initV xP vM rg hrg).2.2.1]
    exact ⟨fun j => by simp [initV, tmInitConfig, show j.val < offQ + wQ by dsimp [offQ]; omega,
        show ¬(offQ ≤ j.val) by dsimp [offQ]; omega],
      fun k => by simp [initV, tmInitConfig, bitOfNat, show S + k.val < offQ + wQ by dsimp [offQ, wW]; omega,
        show ¬(offQ ≤ S + k.val) by dsimp [offQ, wW]; omega],
      fun k => by
        have h1 : S + 2 * wW + k.val < offQ + wQ := by dsimp [offQ, wW, wI, wQ]; omega
        have h2 : ¬(offQ ≤ S + 2 * wW + k.val) := by dsimp [offQ, wW, wI]; omega
        dsimp only [wW, wI, wQ] at h1 h2 ⊢; simp [initV, tmInitConfig, bitOfNat, h1, h2],
      fun k => by
        have h1 : offQ + k.val < offQ + wQ := by omega
        have h2 : offQ ≤ offQ + k.val := by omega
        dsimp only [offQ, wW, wI, wQ] at h1 h2 ⊢; simp [initV, tmInitConfig, h1, h2, offQ, wW, wI, wQ]⟩
  have hStep0 := vTMStepProg_spec M hB xP _ _ ((hi0.2.2.2 rC (by decide) (by decide)).trans rfl)
    (tmInitConfig m S hS M) (hInitEnc rZ rfl)
  have hq2 : M.states ≤ 2 ^ wQ := le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide) _)
  have hAcc0 := vMuxEval_spec (m := m) (B := B) M.states offQ wQ (by omega) rH (by decide)
    (fun q hq => .const rBit (M.accept ⟨q, hq⟩)) (fun q hq => M.accept ⟨q, hq⟩) xP
    (evalCondRWProg xP pInit (vM, rZ)).1 rZ (fun _ _ => by simp [CondRWOp.isClean]; decide) (fun _ _ _ => rfl)
    M.initState.val (lt_of_lt_of_le M.initState.isLt hq2) hq2 (hInitEnc rZ rfl).2.2.2
  refine ⟨by change (((pInit ++ pLoop t) ++ pAcc) ++ pClean).length ≤ _
             have h1 := hi0.1; have h4 := hcl0.1; have h3 := hAcc0.1
             have h2 := flatRange_length_le (vTMStepLenBound M m S) t (fun _ _ => vTMStepProg (m := m) M hB)
               fun _ _ => hStep0.1
             dsimp only [pInit, pLoop, pAcc, pClean, offQ, wW, wI, wQ] at h1 h2 h3 h4 ⊢
             simp only [vTMSimLenBound, List.length_append]; omega,
    by change (((pInit ++ pLoop t) ++ pAcc) ++ pClean).all CondRWOp.isClean = true
       dsimp only [pInit, pLoop, pAcc, pClean]; simp only [List.all_append, hi0.2.1, hAcc0.2.1, hcl0.2.1, Bool.and_true]
       exact flatRange_all _ t _ fun _ _ => hStep0.2.1, fun hc => ?_⟩
  have hi := vConstBits_spec (m := m) 0 (offQ + wQ) (by omega) initV xP vM regs hc
  set sInit := evalCondRWProg xP pInit (vM, regs)
  have hLoop : ∀ k : ℕ, VTMEncoded M hB (evalCondRWProg xP (pLoop k) sInit).1
      (tmExec M xP (tmInitConfig m S hS M) k) ∧ (evalCondRWProg xP (pLoop k) sInit).2 rC = false := by
    intro k; induction k with
    | zero => exact ⟨hInitEnc regs hc, (hi.2.2.2 rC (by decide) (by decide)).trans hc⟩
    | succ k ih =>
      rw [show pLoop (k + 1) = pLoop k ++ vTMStepProg M hB from rfl, evalCondRWProg_append]
      have hs := vTMStepProg_spec M hB xP _ _ ih.2 (tmExec M xP (tmInitConfig m S hS M) k) ih.1
      exact ⟨hs.2.2, ((evalCondRWProg_clean hs.2.1 _ _).2.2.1).trans ih.2⟩
  set sExec := evalCondRWProg xP (pLoop t) sInit; have hExecF := hLoop t
  have hAcc := vMuxEval_spec (m := m) (B := B) M.states offQ wQ (by omega) rH (by decide)
    (fun q hq => .const rBit (M.accept ⟨q, hq⟩)) (fun q hq => M.accept ⟨q, hq⟩) xP sExec.1 sExec.2
    (fun _ _ => by simp [CondRWOp.isClean]; decide) (fun _ _ _ => rfl)
    (tmExec M xP (tmInitConfig m S hS M) t).state.val
    (lt_of_lt_of_le (tmExec M xP (tmInitConfig m S hS M) t).state.isLt hq2) hq2 hExecF.1.2.2.2
  set sAcc := evalCondRWProg xP pAcc sExec
  have hCl := vConstBits_spec (m := m) 0 B (by omega) (fun _ => false) xP sAcc.1 sAcc.2
    ((hAcc.2.2.2.2 rC (by decide) (by decide) (by decide) (by decide)).trans hExecF.2)
  change (evalCondRWProg xP (((pInit ++ pLoop t) ++ pAcc) ++ pClean) (vM, regs)).1 = _ ∧
    (evalCondRWProg xP (((pInit ++ pLoop t) ++ pAcc) ++ pClean) (vM, regs)).2 rH = _
  simp only [evalCondRWProg_append]
  exact ⟨by rw [hCl.2.2.1]; funext j; simp [j.isLt],
    (hCl.2.2.2 rH (by decide) (by decide)).trans (hAcc.2.2.2.1 (tmExec M xP (tmInitConfig m S hS M) t).state.isLt)⟩
/-! ## Section 6: Theorem 10 — Constant-Auxiliary Read-Write Protocols (`24` Auxiliary Cards) -/
/-- Read-only `CardProg` computing `suffixOr B hB x` into `rC`. -/
def suffixOrCardProg {n : ℕ} (B : ℕ) (hB : B ≤ n) : List (CardOp n 16) :=
  .const rC false :: flatRange B fun j hj =>
    [.readInp (n - B + j) (by omega) rBit, .const rTmp true, .sel rC rBit rTmp rC]
private theorem suffixOrCardProg_spec {n : ℕ} (B : ℕ) (hB : B ≤ n) (x : Fin n → Bool) (regs : Fin 16 → Bool) :
    (suffixOrCardProg B hB).length ≤ 3 * B + 1 ∧ (evalCardProg (suffixOrCardProg B hB) (x, regs)).1 = x ∧
    (evalCardProg (suffixOrCardProg B hB) (x, regs)).2 rC = suffixOr B hB x := by
  let stepO (k : ℕ) (hk : k ≤ B) : List (CardOp n 16) := .const rC false :: flatRange k fun j hj =>
    [.readInp (n - B + j) (by omega) rBit, .const rTmp true, .sel rC rBit rTmp rC]
  have hgen : ∀ (k : ℕ) (hk : k ≤ B), (evalCardProg (stepO k hk) (x, regs)).1 = x ∧
      (evalCardProg (stepO k hk) (x, regs)).2 rC = decide (∃ j : Fin k, x ⟨n - B + j.val, by omega⟩ = true) := by
    intro k; induction k with
    | zero => intro _; exact ⟨rfl, by simp [stepO, flatRange, evalCardProg, evalCardOp]⟩
    | succ k ih =>
      intro hk; obtain ⟨ihX, ihC⟩ := ih (by omega)
      rw [show stepO (k + 1) hk = stepO k (by omega) ++
        [.readInp (n - B + k) (by omega) rBit, .const rTmp true, .sel rC rBit rTmp rC] from rfl,
        evalCardProg_append_ro _ _ _ _ ihX]
      refine ⟨rfl, ?_⟩
      simp only [evalCardProg, evalCardOp, ↓reduceIte, show rBit ≠ rTmp by decide, show rC ≠ rTmp by decide,
        show rC ≠ rBit by decide, ihC]
      cases hx : x ⟨n - B + k, by omega⟩
      · simp only [selBool, Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
        exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, hj⟩, fun ⟨j, hj⟩ =>
          if hjk : j.val < k then ⟨⟨j.val, hjk⟩, hj⟩ else by
            have : x ⟨n - B + k, by omega⟩ = true := by simpa [show j.val = k by have := j.isLt; omega] using hj
            rw [hx] at this; cases this⟩
      · simp only [selBool, ↓reduceIte]; exact (decide_eq_true ⟨⟨k, Nat.lt_succ_self k⟩, hx⟩).symm
  have hf := hgen B (le_refl B)
  refine ⟨by have := flatRange_length_le 3 B (fun j hj => [CardOp.readInp (n := n) (n - B + j) (by omega) rBit,
               .const rTmp true, .sel rC rBit rTmp rC]) (fun _ _ => le_refl 3)
             simp only [suffixOrCardProg, List.length_cons]; omega, hf.1, hf.2⟩
/-- Constant-register (`R = 16`, `24` aux cards) `CardOp n 16` program for Theorem 10 (`[DK21-E5]`). -/
def thm10CardProg {n B S : ℕ} (hB : B ≤ n) (P : RestrictedPBP n 5) (M : SpaceTM)
    (hBud : vTMMinSlots M (n - B) S ≤ B) (t : ℕ) : List (CardOp n 16) :=
  suffixOrCardProg B hB ++ condRWToCardProg (n := n) (Nat.add_zero n) rD (pbp5Prog P) ++
  condRWToCardProg (n := n) (Nat.sub_add_cancel hB) rD (vTMSimAndCleanProg M hBud t) ++ [.sel rOut rC rG rH]
/-- Upper bound on `CardOp` length of `thm10CardProg`. -/
def thm10LenBound {n : ℕ} (P : RestrictedPBP n 5) (M : SpaceTM) (B S t : ℕ) : ℕ :=
  (3 * B + 1) + 3 * (154 * P.len + 50) + 3 * vTMSimLenBound M (n - B) S B t + 1
/-- Exact correctness, input restoration (`∀ x, x' = x`), and length bound for `thm10CardProg`. -/
theorem thm10CardProg_spec {n B S : ℕ} (hB : B ≤ n) (hS : 1 ≤ S) (P : RestrictedPBP n 5) (M : SpaceTM)
    (hBud : vTMMinSlots M (n - B) S ≤ B) (t : ℕ) (x : Fin n → Bool) (r0 : Fin 16 → Bool) :
    (thm10CardProg hB P M hBud t).length ≤ thm10LenBound P M B S t ∧
    (evalCardProg (thm10CardProg hB P M hBud t) (x, r0)).1 = x ∧
    (evalCardProg (thm10CardProg hB P M hBud t) (x, r0)).2 rOut =
      if suffixOr B hB x then P.eval x else tmDecides hS M t (prefixBits B hB x) := by
  let p1 := suffixOrCardProg B hB; let p2 := condRWToCardProg (n := n) (Nat.add_zero n) rD (pbp5Prog P)
  let p3 := condRWToCardProg (n := n) (Nat.sub_add_cancel hB) rD (vTMSimAndCleanProg M hBud t)
  have h1 := suffixOrCardProg_spec B hB x r0; set r1 := (evalCardProg p1 (x, r0)).2
  have hpP := pbp5Prog_spec P x Fin.elim0 r1
  have h2 := evalCardProg_condRWToCardProg (Nat.add_zero n) (pbp5Prog P) hpP.2.1 x Fin.elim0 r1 r1 (fun _ _ => rfl)
  rw [show joinInp (Nat.add_zero n) x Fin.elim0 = x from funext fun k => by simp [joinInp, k.isLt]] at h2
  have h2x : (evalCardProg p2 (x, r1)).1 = x := h2.1.trans (funext fun k => by simp [joinInp, k.isLt])
  set r2 := (evalCardProg p2 (x, r1)).2
  have h2C : r2 rC = suffixOr B hB x :=
    (h2.2 rC (by decide)).trans ((evalCondRWProg_guarded hpP.2.2.1 Fin.elim0 r1).1.trans h1.2.2)
  have h2G : r2 rG = P.eval x := (h2.2 rG (by decide)).trans hpP.2.2.2.2
  let xP := prefixBits B hB x; let vM : Fin B → Bool := fun j => x ⟨n - B + j.val, by omega⟩
  have hjoinB : joinInp (Nat.sub_add_cancel hB) xP vM = x := funext fun k => by
    simp only [joinInp, xP, prefixBits, vM]; split_ifs with hk <;> [rfl; (congr 1; ext; dsimp; omega)]
  have hTM := vTMSimAndCleanProg_spec M hS hBud t xP vM r2; have hCl := evalCondRWProg_clean (xP := xP) hTM.2.1 vM r2
  have h3 := evalCardProg_condRWToCardProg (Nat.sub_add_cancel hB) (vTMSimAndCleanProg M hBud t) hCl.1 xP vM r2 r2
    (fun _ _ => rfl)
  rw [hjoinB] at h3; set s3 := evalCardProg p3 (x, r2)
  have hfull : evalCardProg (thm10CardProg hB P M hBud t) (x, r0) = evalCardOp (CardOp.sel rOut rC rG rH) s3 := by
    change evalCardProg (((p1 ++ p2) ++ p3) ++ [.sel rOut rC rG rH]) (x, r0) = _
    rw [evalCardProg_append, evalCardProg_append, evalCardProg_append_ro _ _ _ _ h1.2.1, prod_eq_fst h2x]; rfl
  refine ⟨by change (((p1 ++ p2) ++ p3) ++ [CardOp.sel rOut rC rG rH]).length ≤ _
             have hL1 := h1.1
             have hL2 := le_trans (condRWToCardProg_length_le (Nat.add_zero n) rD (pbp5Prog P))
               (Nat.mul_le_mul_left 3 hpP.1)
             have hL3 := le_trans (condRWToCardProg_length_le (Nat.sub_add_cancel hB) rD (vTMSimAndCleanProg M hBud t))
               (Nat.mul_le_mul_left 3 hTM.1)
             dsimp only [p1, p2, p3]; simp only [thm10LenBound, List.length_append, List.length_cons, List.length_nil]
             omega, ?_, ?_⟩
  · rw [hfull]; change s3.1 = x; cases hc : suffixOr B hB x
    · have hvZero : vM = fun _ => false := funext fun j => by
        cases hxj : x ⟨n - B + j.val, by omega⟩ with
        | false => exact hxj
        | true => exfalso; have : suffixOr B hB x = true := by simp [suffixOr]; exact ⟨j, hxj⟩
                  rw [hc] at this; cases this
      rw [h3.1, (hTM.2.2 (h2C.trans hc)).1, ← hvZero, hjoinB]
    · exact (rwProg_preserves_when_c_true (condRWToCardProg_isCondWrite (Nat.sub_add_cancel hB) (by decide) _ hCl.2.1)
        x r2 (h2C.trans hc)).1
  · rw [hfull]; simp only [evalCardOp, ↓reduceIte, (h3.2 rC (by decide)).trans (hCl.2.2.1.trans h2C),
      (h3.2 rG (by decide)).trans (hCl.2.2.2.1.trans h2G)]
    cases hc : suffixOr B hB x
    · simp only [selBool, Bool.false_eq_true, ↓reduceIte]
      exact (h3.2 rH (by decide)).trans (hTM.2.2 (h2C.trans hc)).2
    · simp [selBool]
/-- **Theorem 10 (Time-Parameterized):** Constant-aux (`24` cards) secure input-restoring RW protocol (`[DK21-E6]`). -/
theorem theorem10_rw_constant_aux_time {B s t : ℕ → ℕ} (hB : ∀ n, B n ≤ n) {g h : BoolLang}
    (P : ∀ n, RestrictedPBP n 5) (hg : ∀ n x, (P n).eval x = g n x)
    (M : SpaceTM) (hS : ∀ n, 1 ≤ s n) (hh : ∀ n x, tmDecides (hS n) M (t n) x = h n x)
    (hBud : ∀ n, 3 * s (n - B n) + 2 * Nat.clog 2 (n + 2) + 2 * Nat.clog 2 (M.states + 1) ≤ B n) :
    InRWCardSPTime (fun _ => 24) (fun n => 100 * thm10LenBound (P n) M (B n) (s (n - B n)) (t (n - B n)))
      (thm10Lang B hB g h) := by
  have hMin : ∀ n, vTMMinSlots M (n - B n) (s (n - B n)) ≤ B n := fun n => by
    have := clog2_succ_le (hS (n - B n)); have : Nat.clog 2 (n - B n + 2) ≤ Nat.clog 2 (n + 2) := clog2_mono (by omega)
    have := hBud n; unfold vTMMinSlots; omega
  let proto (n : ℕ) : ObliviousProtocol 2 (2 * n) (2 * 24) :=
    castWorkProto (by decide : 2 * 16 + 16 = 2 * 24)
      (cardProgToProtocol (thm10CardProg (hB n) (P n) M (hMin n) (t (n - B n))) (fun _ => true) rOut)
  have hsp (n : ℕ) : (proto n).steps ≤ 100 * thm10LenBound (P n) M (B n) (s (n - B n)) (t (n - B n)) ∧
      Computes (proto n) (encodeInput2CardC (le_refl 2)) (thm10Lang B hB g h n) ∧
      CommittedSecure (proto n) (encodeInput2CardC (le_refl 2)) ∧
      IsInputRestoring (proto n) (encodeInput2CardC (le_refl 2)) ∧ WorkOutputOnly (proto n) := by
    let p := thm10CardProg (hB n) (P n) M (hMin n) (t (n - B n))
    have hs := fun x => thm10CardProg_spec (hB n) (hS (n - B n)) (P n) M (hMin n) (t (n - B n)) x (fun _ => true)
    have hcp := cardProgToProtocol_spec p (fun _ => true) rOut (thm10Lang B hB g h n) fun x => by
      rw [(hs x).2.2, hg n x, hh (n - B n) (prefixBits (B n) (hB n) x)]; rfl
    have hc := castWorkProto_spec (by decide : 2 * 16 + 16 = 2 * 24)
      (cardProgToProtocol p (fun _ => true) rOut) encodeInput2Card (thm10Lang B hB g h n)
    rw [show encodeInput2CardC (m := n) (le_refl 2) = encodeInput2Card from funext encodeInput2CardC_two]
    exact ⟨le_trans (hc.1.symm ▸ hcp.1) (Nat.mul_le_mul_left 100 (hs (fun _ => false)).1),
      hc.2.1.mpr hcp.2.1, hc.2.2.1.mpr hcp.2.2.1,
      hc.2.2.2.2.2.2.mpr fun x st hr => by rw [hcp.2.2.2.2 x st hr, (hs x).2.1], hc.2.2.2.2.2.1.mpr hcp.2.2.2.1⟩
  exact ⟨2, le_refl 2, proto, fun n => (hsp n).1, fun n => (hsp n).2.1, fun n => (hsp n).2.2.1,
    fun n => (hsp n).2.2.2.1, fun n => (hsp n).2.2.2.2⟩
/-- Polynomial length bound helper for `vTMSimLenBound` (reusable in Theorem 11). -/
theorem polyBounded_vTMSimLen (M : SpaceTM) {m B s t : ℕ → ℕ} (hm : ∀ n, m n ≤ n) (hB : ∀ n, B n ≤ n)
    (hS : ∀ n, 1 ≤ s n) (hsPoly : PolyBounded s) (htPoly : PolyBounded t) :
    PolyBounded (fun n => vTMSimLenBound M (m n) (s (m n)) (B n) (t (m n))) := by
  have hsM := polyBounded_comp_le hsPoly hm; have htM := polyBounded_comp_le htPoly hm
  have hmP := polyBounded_mono polyBounded_id hm; have hBP := polyBounded_mono polyBounded_id hB
  have hwW : PolyBounded (fun n => Nat.clog 2 (s (m n) + 1)) := polyBounded_mono hsM fun n => clog2_succ_le (hS (m n))
  have hwI : PolyBounded (fun n => Nat.clog 2 (m n + 2)) :=
    polyBounded_mono polyBounded_clog2_add fun n => clog2_mono (by have := hm n; omega)
  let pA := @polyBounded_add; let pM := @polyBounded_mul; let pC := @polyBounded_const; let pK := @polyBounded_const_mul
  have hStep : PolyBounded (fun n => vTMStepLenBound M (m n) (s (m n))) :=
    pA (pA (pA (pA (pA (pA (pA (pA (pC 1) (pM hmP (pA (pK 3 hwI) (pC 3)))) (pA (pK 3 hwI) (pC 1)))
      (pA (pC 1) (pM hsM (pA (pK 3 hwW) (pC 3))))) (pC _)) (pM hsM (pA (pK 3 hwW) (pC 4))))
      (pA (pM hsM (pA (pK 21 hwW) (pC 15))) (pK 2 hwW)))
      (pA (pM (pA hmP (pC 1)) (pA (pK 21 hwI) (pC 15))) (pK 2 hwI))) (pC _)
  exact pA (pA (pA (pK 2 (pA (pA (pA hsM (pK 2 hwW)) (pK 2 hwI)) (pC _))) (pM htM hStep)) (pC _)) (pK 2 hBP)
/-- **Theorem 10 (Constant-Aux Poly-Length RW Protocol):** `g ∈ NC¹`, `h ∈ SPACE-TIME(s, t)` (`[DK21-E6]`). -/
theorem theorem10_rw_constant_aux {s t : ℕ → ℕ} {g h : BoolLang} (hg : InNC1 g)
    (hh : InSpaceTime s t h) (hsPoly : PolyBounded s) (htPoly : PolyBounded t) :
    ∃ C : ℕ, ∀ (B : ℕ → ℕ) (hB : ∀ n, B n ≤ n),
      (∀ n, 3 * s (n - B n) + 2 * Nat.clog 2 (n + 2) + C ≤ B n) → InRWCardSPConst (thm10Lang B hB g h) := by
  obtain ⟨P, hPlen, _, hPeval⟩ := barrington_nc1_subset_5pbp hg; obtain ⟨M, hS, hdec⟩ := hh
  refine ⟨2 * Nat.clog 2 (M.states + 1), fun B hB hBud => ?_⟩
  obtain ⟨c, hc, proto, hsteps, hcomp, hsec, hrest, hwo⟩ :=
    theorem10_rw_constant_aux_time hB P hPeval M hS hdec hBud
  have hLenPoly : PolyBounded (fun n => 100 * thm10LenBound (P n) M (B n) (s (n - B n)) (t (n - B n))) := by
    let pA := @polyBounded_add; let pC := @polyBounded_const; let pK := @polyBounded_const_mul
    have hTM := polyBounded_vTMSimLen M (fun n => Nat.sub_le n (B n)) hB hS hsPoly htPoly
    exact pK 100 (pA (pA (pA (pA (pK 3 (polyBounded_mono polyBounded_id hB)) (pC 1))
      (pK 3 (pA (pK 154 hPlen) (pC 50)))) (pK 3 hTM)) (pC 1))
  exact ⟨24, c, hc, proto, polyBounded_mono hLenPoly hsteps, hcomp, hsec, hrest, hwo⟩
end PNP.DvorakKoucky21RWConstAuxTheorem
