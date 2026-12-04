/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MS72RegexWithSquaringCore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential-Space Turing Machine Tableaux and the Meyer–Stockmeyer Regex Compiler

This module formalizes the core reduction of A. R. Meyer and L. J. Stockmeyer,
*The equivalence problem for regular expressions with squaring requires exponential space*,
*13th Annual Symposium on Switching and Automata Theory (SWAT 1972)*, pp. 125–129 (1972),
`doi:10.1109/swat.1972.29`.

## Main contents

1. **Space-bounded deterministic Turing machines (`ExpSpaceTM Q Γ`):**
   fixed tape length `L ≥ 1` with boundary-clamped head motion, configuration strings over
   `TapeSym Q Γ` (`#` delimiter plus cell symbols `(a, optHead)`), infinite computation trace
   `trace M hL x`, and the deterministic 3-cell local transition function `localNext M`.
2. **Exact four-defect tableau characterization (`HasDefect`):**
   proves unconditionally for every tape length `L ≥ 1` and input `x` with `x.length ≤ L` that
   a string `w : List (TapeSym Q Γ)` fails to encode an accepting computation history
   `# C₀ # C₁ # ⋯ # C_T #` iff `w` commits at least one of four local defects:
   - **Bad format (`HasBadFormat`):** `w` is empty or does not end with `#`.
   - **Bad start (`HasBadStart`):** `w` does not begin with `# C₀(x) #`.
   - **Bad accept (`HasBadAccept`):** `w` contains no accepting head symbol `qAccept`.
   - **Bad window (`HasBadWindow`):** some 3-cell window `(w[p-1], w[p], w[p+1])` disagrees with
     `w[p + L + 1]` under `localNext M` (`ms72_not_accepts_iff_all_strings_defective`).
3. **Polynomial-size `SqRegex` non-accepting-history compiler (`nonAcceptRegex M x k`):**
   using `powBits` to encode `Σ^{2^k - 1}`, `(ε ∪ Σ)^{m - 1}`, and `Σ^{2^k + 1}` in size
   `O(k² · |Σ|)`, constructs `nonAcceptRegex M x k : SqRegex (TapeSym Q Γ)` of AST size
   `O(k² · |Σ|⁴ + |x| · |Σ|)` and proves exact bidirectional correctness:
   `ms72_nonAcceptRegex_univ_iff_not_accepts`:
   `(nonAcceptRegex M x k).lang = Set.univ ↔ ¬ M.acceptsInSpace x (2 ^ k)`.
4. **Squaring-free `RegExp` compiler (`nonAcceptPlainRegex M x L`):**
   compiles the exact same four defects at tape length `L ≥ 1` without squaring into a plain
   `RegExp` of size `O(L · |Σ|⁴)` (`ms72_nonAcceptPlainRegex_univ_iff_not_accepts`), enabling
   the `PSPACE`-vs-`EXPSPACE` completeness contrast in Module 3.
-/

namespace PNP.MS72ExpSpaceTableauEncodingCore

open PNP.MS72RegexWithSquaringCore

/-! ## Section 1: Space-Bounded Turing Machines and Computation Traces -/

/-- Head movement direction on a fixed-width tape. -/
inductive Dir where
  | left : Dir
  | stay : Dir
  | right : Dir
  deriving DecidableEq, Repr

/-- A deterministic space-bounded Turing machine with state set `Q` and tape alphabet `Γ`. -/
structure ExpSpaceTM (Q Γ : Type) where
  -- Initial control state.
  qStart : Q
  -- Accepting control state.
  qAccept : Q
  -- Rejecting control state.
  qReject : Q
  -- Blank tape symbol.
  blank : Γ
  -- Deterministic transition function mapping `(state, scannedSymbol)` to `(nextState, write, dir)`.
  step : Q → Γ → Q × Γ × Dir

/-- Tableau alphabet `Σ = {#} ∪ (Γ × (Option Q))` encoding `#`-delimited configurations. -/
inductive TapeSym (Q Γ : Type) where
  | delim : TapeSym Q Γ
  | cell : Γ → Option Q → TapeSym Q Γ
  deriving DecidableEq, Repr

/-- Equivalence `TapeSym Q Γ ≃ Option (Γ × Option Q)` inducing `Fintype` and cardinality. -/
def tapeSymEquiv (Q Γ : Type) : TapeSym Q Γ ≃ Option (Γ × Option Q) where
  toFun
    | .delim => none
    | .cell a h => some (a, h)
  invFun
    | none => .delim
    | some (a, h) => .cell a h
  left_inv s := by cases s <;> rfl
  right_inv o := by cases o <;> rfl

instance instFintypeTapeSym {Q Γ : Type} [Fintype Q] [Fintype Γ] : Fintype (TapeSym Q Γ) :=
  Fintype.ofEquiv (Option (Γ × Option Q)) (tapeSymEquiv Q Γ).symm

/-- Exact cardinality of the tableau alphabet: `|Σ| = 1 + |Γ| * (1 + |Q|)`. -/
theorem card_tapeSym (Q Γ : Type) [Fintype Q] [Fintype Γ] :
    Fintype.card (TapeSym Q Γ) = 1 + Fintype.card Γ * (1 + Fintype.card Q) := by
  rw [Fintype.card_congr (tapeSymEquiv Q Γ), Fintype.card_option, Fintype.card_prod,
    Fintype.card_option]
  ring

/-- Computable enumeration of `TapeSym Q Γ` from lists covering `Q` and `Γ`. -/
def allTapeSyms {Q Γ : Type} (qs : List Q) (gs : List Γ) : List (TapeSym Q Γ) :=
  .delim :: gs.flatMap (fun a => .cell a none :: qs.map (fun q => .cell a (some q)))

/-- `allTapeSyms qs gs` covers `TapeSym Q Γ` whenever `qs` covers `Q` and `gs` covers `Γ`. -/
theorem mem_allTapeSyms {Q Γ : Type} {qs : List Q} {gs : List Γ}
    (hqs : ∀ q : Q, q ∈ qs) (hgs : ∀ a : Γ, a ∈ gs) (s : TapeSym Q Γ) :
    s ∈ allTapeSyms qs gs := by
  cases s with
  | delim => exact List.mem_cons_self
  | cell a h =>
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨a, hgs a, ?_⟩
      cases h with
      | none => exact List.mem_cons_self
      | some q =>
          apply List.mem_cons_of_mem
          exact List.mem_map.mpr ⟨q, hqs q, rfl⟩

/-- Length of `allTapeSyms qs gs`: `1 + gs.length * (1 + qs.length)`. -/
theorem length_allTapeSyms {Q Γ : Type} (qs : List Q) (gs : List Γ) :
    (allTapeSyms qs gs).length = 1 + gs.length * (1 + qs.length) := by
  have hfl : ∀ l : List Γ,
      (l.flatMap (fun a => TapeSym.cell a none :: qs.map (fun q => TapeSym.cell a (some q)))).length =
        l.length * (1 + qs.length) := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_map, ih]
        ring
  simp only [allTapeSyms, List.length_cons, hfl]
  omega

/-- A machine configuration on a fixed tape of length `L`. -/
structure Config (Q Γ : Type) (L : ℕ) where
  -- Current control state.
  state : Q
  -- Current head cell index in `Fin L`.
  head : Fin L
  -- Current tape contents across `Fin L`.
  tape : Fin L → Γ

/-- Initial configuration of `M` on input `x` in tape space `L > 0`. -/
def ExpSpaceTM.initConfig {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ} (hL : 0 < L)
    (x : List Γ) : Config Q Γ L where
  state := M.qStart
  head := ⟨0, hL⟩
  tape := fun i => x[i.val]?.getD M.blank

/-- Single deterministic step of `M` on an `L`-cell tape (head motion clamped at `0` and `L - 1`). -/
def ExpSpaceTM.stepConfig {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ}
    (c : Config Q Γ L) : Config Q Γ L :=
  let res := M.step c.state (c.tape c.head)
  let q' := res.1
  let sym' := res.2.1
  let dir := res.2.2
  let head' : Fin L :=
    match dir with
    | .left => if h : 0 < c.head.val then ⟨c.head.val - 1, by omega⟩ else c.head
    | .stay => c.head
    | .right => if h : c.head.val + 1 < L then ⟨c.head.val + 1, h⟩ else c.head
  let tape' : Fin L → Γ := fun i => if i = c.head then sym' else c.tape i
  ⟨q', head', tape'⟩

/-- Configuration of `M` on input `x` in space `L` after `t` steps. -/
def ExpSpaceTM.runConfig {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ} (hL : 0 < L)
    (x : List Γ) : ℕ → Config Q Γ L
  | 0 => M.initConfig hL x
  | t + 1 => M.stepConfig (M.runConfig hL x t)

/-- `M` accepts input `x` within tape space `L` iff `L > 0` and some step reaches `M.qAccept`. -/
def ExpSpaceTM.acceptsInSpace {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) : Prop :=
  ∃ (hL : 0 < L) (t : ℕ), (M.runConfig hL x t).state = M.qAccept

/-- Swap `qAccept` and `qReject` of `M` (for complement closure of halting space deciders). -/
def ExpSpaceTM.flipAccept {Q Γ : Type} (M : ExpSpaceTM Q Γ) : ExpSpaceTM Q Γ where
  qStart := M.qStart
  qAccept := M.qReject
  qReject := M.qAccept
  blank := M.blank
  step := M.step

/-- `flipAccept` leaves `runConfig` completely unchanged at every step. -/
theorem ExpSpaceTM.flipAccept_runConfig {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ}
    (hL : 0 < L) (x : List Γ) (t : ℕ) :
    M.flipAccept.runConfig hL x t = M.runConfig hL x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [ExpSpaceTM.runConfig, ExpSpaceTM.runConfig, ih]
      rfl

/-- Predicate testing whether a tableau symbol carries an accepting state `qAcc`. -/
def isAcceptSym {Q Γ : Type} [DecidableEq Q] (qAcc : Q) : TapeSym Q Γ → Bool
  | .cell _ (some q) => decide (q = qAcc)
  | _ => false

/-- Encode cell `i` of configuration `c` as a `TapeSym Q Γ`. -/
def cellSym {Q Γ : Type} {L : ℕ} (c : Config Q Γ L) (i : Fin L) : TapeSym Q Γ :=
  .cell (c.tape i) (if i = c.head then some c.state else none)

/-- Infinite computation trace `# C₀ # C₁ # C₂ # ⋯` indexed by `j : ℕ`. -/
def ExpSpaceTM.trace {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ} (hL : 0 < L)
    (x : List Γ) (j : ℕ) : TapeSym Q Γ :=
  let t := j / (L + 1)
  let r := j % (L + 1)
  if hr : r = 0 then
    .delim
  else
    cellSym (M.runConfig hL x t) ⟨r - 1, by
      have hlt : j % (L + 1) < L + 1 := Nat.mod_lt j (by omega)
      omega⟩

/-- Exact deterministic 3-cell local transition function `δ(a₁, a₂, a₃)` predicting the cell
at distance `L + 1` after `a₂` in a `#`-delimited computation history. -/
def ExpSpaceTM.localNext {Q Γ : Type} (M : ExpSpaceTM Q Γ)
    (a₁ a₂ a₃ : TapeSym Q Γ) : TapeSym Q Γ :=
  match a₂ with
  | .delim => .delim
  | .cell sym (some q) =>
      let res := M.step q sym
      let q' := res.1
      let sym' := res.2.1
      let dir := res.2.2
      let head' : Option Q :=
        match dir with
        | .stay => some q'
        | .left => match a₁ with | .delim => some q' | .cell _ _ => none
        | .right => match a₃ with | .delim => some q' | .cell _ _ => none
      .cell sym' head'
  | .cell sym none =>
      match a₁ with
      | .cell sym₁ (some q₁) =>
          let res₁ := M.step q₁ sym₁
          match res₁.2.2 with
          | .right => .cell sym (some res₁.1)
          | _ => .cell sym none
      | _ =>
          match a₃ with
          | .cell sym₃ (some q₃) =>
              let res₃ := M.step q₃ sym₃
              match res₃.2.2 with
              | .left => .cell sym (some res₃.1)
              | _ => .cell sym none
          | _ => .cell sym none

/-- **Local Transition Window Soundness:** for every `p ≥ 1`, the symbol at `p + (L + 1)` in the
computation trace of `M` is uniquely determined by `localNext M` applied to `(p - 1, p, p + 1)`. -/
theorem ExpSpaceTM.trace_shift_eq_localNext {Q Γ : Type} (M : ExpSpaceTM Q Γ)
    {L : ℕ} (hL : 0 < L) (x : List Γ) {p : ℕ} (hp : 1 ≤ p) :
    M.trace hL x (p + (L + 1)) =
      M.localNext (M.trace hL x (p - 1)) (M.trace hL x p) (M.trace hL x (p + 1)) := by
  have hL1 : 0 < L + 1 := by omega
  set t := p / (L + 1)
  set r := p % (L + 1)
  have hrlt : r < L + 1 := Nat.mod_lt p hL1
  have hp_eq : p = (L + 1) * t + r := (Nat.div_add_mod p (L + 1)).symm
  have hnext_div : (p + (L + 1)) / (L + 1) = t + 1 := by
    rw [Nat.add_div_right p hL1]
  have hnext_mod : (p + (L + 1)) % (L + 1) = r := by
    rw [Nat.add_mod_right]
  by_cases hr0 : r = 0
  · have hrp : p % (L + 1) = 0 := hr0
    have hnm : (p + (L + 1)) % (L + 1) = 0 := by rw [hnext_mod, hr0]
    simp [ExpSpaceTM.trace, hnm, hrp, ExpSpaceTM.localNext]
  · have hrpos : 1 ≤ r := by omega
    have hile : r - 1 < L := by omega
    let i : Fin L := ⟨r - 1, hile⟩
    let c := M.runConfig hL x t
    have htrace_p : M.trace hL x p = cellSym c i := by
      simp [ExpSpaceTM.trace, hr0, t, r, c, i]
    have htrace_next : M.trace hL x (p + (L + 1)) = cellSym (M.stepConfig c) i := by
      simp [ExpSpaceTM.trace, hnext_mod, hnext_div, hr0, c, i, ExpSpaceTM.runConfig]
    have hpm1_mod : (p - 1) % (L + 1) = r - 1 := by
      have : p - 1 = (L + 1) * t + (r - 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hpm1_div : (p - 1) / (L + 1) = t := by
      have : p - 1 = (L + 1) * t + (r - 1) := by omega
      rw [this, Nat.mul_add_div hL1, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have htrace_prev :
        M.trace hL x (p - 1) =
          if hi0 : i.val = 0 then .delim
          else cellSym c ⟨i.val - 1, by omega⟩ := by
      by_cases hi0 : i.val = 0
      · have hr1 : r - 1 = 0 := hi0
        simp [ExpSpaceTM.trace, hpm1_mod, hr1, hi0]
      · have hrne : r - 1 ≠ 0 := hi0
        simp [ExpSpaceTM.trace, hpm1_mod, hpm1_div, hrne, c, i]
    have htrace_succ :
        M.trace hL x (p + 1) =
          if hiL : i.val + 1 = L then .delim
          else cellSym c ⟨i.val + 1, by omega⟩ := by
      by_cases hiL : i.val + 1 = L
      · have hrL : r = L := by dsimp [i] at hiL; omega
        have hmod0 : (p + 1) % (L + 1) = 0 := by
          have : p + 1 = (L + 1) * (t + 1) := by rw [hp_eq, hrL]; ring
          rw [this, Nat.mul_mod_right]
        simp [ExpSpaceTM.trace, hmod0, hiL]
      · have hrltL : r + 1 < L + 1 := by dsimp [i] at hiL; omega
        have hmod1 : (p + 1) % (L + 1) = r + 1 := by
          have : p + 1 = (L + 1) * t + (r + 1) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hrltL]
        have hdiv1 : (p + 1) / (L + 1) = t := by
          have : p + 1 = (L + 1) * t + (r + 1) := by omega
          rw [this, Nat.mul_add_div hL1, Nat.div_eq_of_lt hrltL, Nat.add_zero]
        have hidx : r + 1 - 1 = i.val + 1 := by dsimp [i]; omega
        simp [ExpSpaceTM.trace, hmod1, hdiv1, hiL, c, hidx]
    rw [htrace_next, htrace_p, htrace_prev, htrace_succ]
    rcases hstep_eq : M.step c.state (c.tape c.head) with ⟨q', sym', dir⟩
    by_cases hhi : i = c.head
    · have hhi_val : i.val = c.head.val := congrArg Fin.val hhi
      have hsym_i : cellSym c i = .cell (c.tape c.head) (some c.state) := by
        simp [cellSym, hhi]
      rw [hsym_i]
      simp only [ExpSpaceTM.localNext, hstep_eq]
      cases dir with
      | left =>
          by_cases hhd0 : c.head.val = 0
          · simp [cellSym, ExpSpaceTM.stepConfig, hstep_eq, hhi, hhd0]
          · have hpos : 0 < c.head.val := by omega
            have hne : c.head ≠ ⟨c.head.val - 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [cellSym, ExpSpaceTM.stepConfig, hstep_eq, hhi, hhd0, hpos, hne]
      | stay =>
          simp [cellSym, ExpSpaceTM.stepConfig, hstep_eq, hhi]
      | right =>
          by_cases hhdL : c.head.val + 1 = L
          · simp [cellSym, ExpSpaceTM.stepConfig, hstep_eq, hhi, hhdL]
          · have hlt : c.head.val + 1 < L := by omega
            have hne : c.head ≠ ⟨c.head.val + 1, hlt⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [cellSym, ExpSpaceTM.stepConfig, hstep_eq, hhi, hhdL, hlt, hne]
    · have hne_sym : cellSym c i = .cell (c.tape i) none := by
        simp [cellSym, hhi]
      rw [hne_sym]
      by_cases hleft : c.head.val + 1 = i.val
      · have hi0 : i.val ≠ 0 := by omega
        have hprev_eq : (⟨i.val - 1, by omega⟩ : Fin L) = c.head := Fin.ext (by dsimp; omega)
        simp only [hi0, ↓reduceDIte, hprev_eq, cellSym, ↓reduceIte, ExpSpaceTM.localNext,
          ExpSpaceTM.stepConfig, hhi, hstep_eq]
        cases dir with
        | left =>
            have hne' : i ≠ (if h : 0 < c.head.val then ⟨c.head.val - 1, by omega⟩ else c.head) := by
              split_ifs with h
              · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
              · exact hhi
            simp [hne']
        | stay =>
            simp [hhi]
        | right =>
            have hlt : c.head.val + 1 < L := by omega
            have heq' : i = ⟨c.head.val + 1, hlt⟩ := Fin.ext (by dsimp; omega)
            simp [hlt, heq']
      · have hprev_nohead :
            (if hi0 : i.val = 0 then TapeSym.delim else cellSym c ⟨i.val - 1, by omega⟩) =
              if hi0 : i.val = 0 then TapeSym.delim
              else .cell (c.tape ⟨i.val - 1, by omega⟩) none := by
          split_ifs with hi0
          · rfl
          · have hne_prev : (⟨i.val - 1, by omega⟩ : Fin L) ≠ c.head := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [cellSym, hne_prev]
        rw [hprev_nohead]
        by_cases hright : i.val + 1 = c.head.val
        · have hiL : i.val + 1 ≠ L := by omega
          have hsucc_eq : (⟨i.val + 1, by omega⟩ : Fin L) = c.head := Fin.ext (by dsimp; omega)
          have hhead_pos : 0 < c.head.val := by omega
          simp only [hiL, ↓reduceDIte, hsucc_eq, cellSym, ↓reduceIte, ExpSpaceTM.stepConfig,
            hhi, hstep_eq]
          cases dir with
          | left =>
              have heq' : i = ⟨c.head.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              split_ifs <;> simp [ExpSpaceTM.localNext, hstep_eq, heq']
          | stay =>
              split_ifs <;> simp [ExpSpaceTM.localNext, hstep_eq]
          | right =>
              have hne' : i ≠ (if h : c.head.val + 1 < L then ⟨c.head.val + 1, h⟩ else c.head) := by
                split_ifs with h
                · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
                · exact hhi
              split_ifs <;> simp [ExpSpaceTM.localNext, hstep_eq]
        · have hsucc_nohead :
              (if hiL : i.val + 1 = L then TapeSym.delim else cellSym c ⟨i.val + 1, by omega⟩) =
                if hiL : i.val + 1 = L then TapeSym.delim
                else .cell (c.tape ⟨i.val + 1, by omega⟩) none := by
            split_ifs with hiL
            · rfl
            · have hne_succ : (⟨i.val + 1, by omega⟩ : Fin L) ≠ c.head := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp [cellSym, hne_succ]
          rw [hsucc_nohead]
          have hnot_reached : i ≠ (M.stepConfig c).head := by
            simp only [ExpSpaceTM.stepConfig, hstep_eq]
            cases dir with
            | left =>
                dsimp only
                split_ifs with h
                · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
                · exact hhi
            | stay => exact hhi
            | right =>
                dsimp only
                split_ifs with h
                · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
                · exact hhi
          have hstep_sym : cellSym (M.stepConfig c) i = .cell (c.tape i) none := by
            simp only [cellSym, hnot_reached, ↓reduceIte]
            simp [ExpSpaceTM.stepConfig, hhi]
          rw [hstep_sym]
          split_ifs <;> rfl

/-! ## Section 2: Exact Four-Defect Tableau Characterization -/

/-- Explicit non-blank prefix `# c₀ c₁ … c_{max 1 |x| - 1}` of the initial configuration `# C₀(x) #`. -/
def headPrefix {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ) : List (TapeSym Q Γ) :=
  match x with
  | [] => [.delim, .cell M.blank (some M.qStart)]
  | a :: tl => .delim :: .cell a (some M.qStart) :: tl.map (fun b => .cell b none)

/-- Exact length of `headPrefix M x`: `max 1 x.length + 1`. -/
theorem headPrefix_length {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ) :
    (headPrefix M x).length = max 1 x.length + 1 := by
  cases x with
  | nil => simp [headPrefix]
  | cons a tl => simp [headPrefix]

/-- Full initial configuration block `# C₀(x) #` of exact length `L + 2`. -/
def initBlock {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) : List (TapeSym Q Γ) :=
  headPrefix M x ++ List.replicate (L - max 1 x.length) (.cell M.blank none) ++ [.delim]

/-- Exact length of `initBlock M x L` when `0 < L` and `x.length ≤ L`: `L + 2`. -/
theorem initBlock_length {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ) {L : ℕ}
    (hL : 0 < L) (hx : x.length ≤ L) :
    (initBlock M x L).length = L + 2 := by
  simp only [initBlock, List.length_append, headPrefix_length, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-- Every entry `j < L + 2` of `initBlock M x L` equals `M.trace hL x j`. -/
theorem initBlock_getElem_eq_trace {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ) {L : ℕ}
    (hL : 0 < L) (hx : x.length ≤ L) (j : ℕ) (hj : j < L + 2) :
    (initBlock M x L)[j]'(by rw [initBlock_length M x hL hx]; exact hj) = M.trace hL x j := by
  have hplen : (headPrefix M x).length = max 1 x.length + 1 := headPrefix_length M x
  have hm : (headPrefix M x ++ List.replicate (L - max 1 x.length)
      (TapeSym.cell M.blank none)).length = L + 1 := by
    simp only [List.length_append, hplen, List.length_replicate]; omega
  by_cases hjLast : j = L + 1
  · subst hjLast
    have hget : (initBlock M x L)[L + 1]'(by rw [initBlock_length M x hL hx]; omega) = .delim := by
      unfold initBlock
      rw [List.getElem_append_right (by omega)]
      simp [hm]
    rw [hget]
    simp [ExpSpaceTM.trace]
  · have hjlt : j < L + 1 := by omega
    have hdiv0 : j / (L + 1) = 0 := Nat.div_eq_of_lt hjlt
    have hmodj : j % (L + 1) = j := Nat.mod_eq_of_lt hjlt
    by_cases hj0 : j = 0
    · subst hj0
      have hget : (initBlock M x L)[0]'(by rw [initBlock_length M x hL hx]; omega) = .delim := by
        cases x <;> simp [initBlock, headPrefix]
      rw [hget]
      simp [ExpSpaceTM.trace]
    · have hjpos : 1 ≤ j := by omega
      have htrace_j : M.trace hL x j =
          cellSym (M.initConfig hL x) ⟨j - 1, by omega⟩ := by
        simp [ExpSpaceTM.trace, hdiv0, hmodj, hj0, ExpSpaceTM.runConfig]
      rw [htrace_j]
      by_cases hj1 : j = 1
      · subst hj1
        have hget : (initBlock M x L)[1]'(by rw [initBlock_length M x hL hx]; omega) =
            .cell (x[0]?.getD M.blank) (some M.qStart) := by
          cases x <;> simp [initBlock, headPrefix]
        rw [hget]
        simp [cellSym, ExpSpaceTM.initConfig]
      · have hjge2 : 2 ≤ j := by omega
        have hne0 : (⟨j - 1, by omega⟩ : Fin L) ≠ ⟨0, hL⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [cellSym, ExpSpaceTM.initConfig, hne0, ↓reduceIte]
        by_cases hjp : j < (headPrefix M x).length
        · have hget : (initBlock M x L)[j]'(by rw [initBlock_length M x hL hx]; omega) =
              (headPrefix M x)[j]'hjp := by
            unfold initBlock
            rw [List.getElem_append_left (by omega), List.getElem_append_left hjp]
          rw [hget]
          cases x with
          | nil =>
              simp [headPrefix] at hjp; omega
          | cons a tl =>
              have hjm2 : j - 2 < tl.length := by simp [headPrefix] at hjp; omega
              have hget_hp : (headPrefix M (a :: tl))[j]'hjp = .cell tl[j - 2] none := by
                rcases Nat.exists_eq_add_of_le hjge2 with ⟨k, rfl⟩
                simp [headPrefix, Nat.add_comm 2 k]
              have hget_x : (a :: tl)[j - 1]? = some tl[j - 2] := by
                rcases Nat.exists_eq_add_of_le hjge2 with ⟨k, rfl⟩
                have hk1 : 2 + k - 1 = k + 1 := by omega
                have hk2 : 2 + k - 2 = k := by omega
                have hlt : k < tl.length := by omega
                have hstep : (a :: tl)[k + 1]? = some tl[k] := by simp [hlt]
                simp [hk1, hk2, hstep]
              rw [hget_hp, hget_x]
              rfl
        · have hget : (initBlock M x L)[j]'(by rw [initBlock_length M x hL hx]; omega) =
              .cell M.blank none := by
            unfold initBlock
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp
          have hxnone : x[j - 1]? = none := by
            apply List.getElem?_eq_none
            rw [hplen] at hjp
            omega
          rw [hget, hxnone]
          rfl

/-- Defect 1: `w` is empty or does not terminate with the delimiter `.delim`. -/
def HasBadFormat {Q Γ : Type} (w : List (TapeSym Q Γ)) : Prop :=
  w = [] ∨ w.getLast? ≠ some .delim

/-- Defect 2: `w` does not begin with `# C₀(x) #`. -/
def HasBadStart {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ)
    (w : List (TapeSym Q Γ)) : Prop :=
  ¬ (initBlock M x L <+: w)

/-- Defect 3: `w` contains no accepting cell symbol carrying `M.qAccept`. -/
def HasBadAccept {Q Γ : Type} [DecidableEq Q] (M : ExpSpaceTM Q Γ)
    (w : List (TapeSym Q Γ)) : Prop :=
  ∀ c ∈ w, isAcceptSym M.qAccept c = false

/-- Defect 4: `w` contains a 3-cell window `(w[p-1], w[p], w[p+1])` disagreeing with
`w[p + (L + 1)]` under `M.localNext`. -/
def HasBadWindow {Q Γ : Type} (M : ExpSpaceTM Q Γ) (L : ℕ)
    (w : List (TapeSym Q Γ)) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ ∃ hhi : p + (L + 1) < w.length,
    w[p + (L + 1)]'hhi ≠
      M.localNext (w[p - 1]'(by omega)) (w[p]'(by omega)) (w[p + 1]'(by omega))

/-- Disjunction of all four Meyer–Stockmeyer tableau defects. -/
def HasDefect {Q Γ : Type} [DecidableEq Q] (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ)
    (w : List (TapeSym Q Γ)) : Prop :=
  HasBadFormat w ∨ HasBadStart M x L w ∨ HasBadAccept M w ∨ HasBadWindow M L w

/-- Any string free of `HasBadStart` and `HasBadWindow` agrees pointwise with `M.trace hL x`. -/
theorem eq_trace_of_no_start_window_defect {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ)
    {L : ℕ} (hL : 0 < L) (hx : x.length ≤ L) {w : List (TapeSym Q Γ)}
    (hstart : ¬ HasBadStart M x L w) (hwin : ¬ HasBadWindow M L w) :
    ∀ (j : ℕ) (hj : j < w.length), w[j]'hj = M.trace hL x j := by
  have hpref : initBlock M x L <+: w := by
    unfold HasBadStart at hstart; exact Classical.not_not.mp hstart
  obtain ⟨rest, hcat⟩ := hpref
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj
      by_cases hjinit : j < L + 2
      · have hlen_ib : (initBlock M x L).length = L + 2 := initBlock_length M x hL hx
        have hget : w[j]'hj = (initBlock M x L)[j]'(by omega) := by
          subst hcat
          exact List.getElem_append_left (by omega)
        rw [hget]
        exact initBlock_getElem_eq_trace M x hL hx j hjinit
      · let p := j - (L + 1)
        have hp1 : 1 ≤ p := by omega
        have hpadd : p + (L + 1) = j := by omega
        have hok : w[p + (L + 1)]'(by omega) =
            M.localNext (w[p - 1]'(by omega)) (w[p]'(by omega)) (w[p + 1]'(by omega)) := by
          by_contra hne
          exact hwin ⟨p, hp1, by omega, hne⟩
        have hpm1 : w[p - 1]'(by omega) = M.trace hL x (p - 1) := ih (p - 1) (by omega) (by omega)
        have hp0 : w[p]'(by omega) = M.trace hL x p := ih p (by omega) (by omega)
        have hpp1 : w[p + 1]'(by omega) = M.trace hL x (p + 1) := ih (p + 1) (by omega) (by omega)
        have hj_eq : w[j]'hj = w[p + (L + 1)]'(by omega) := by congr 1; omega
        rw [hj_eq, hok, hpm1, hp0, hpp1, ← M.trace_shift_eq_localNext hL x hp1, hpadd]

/-- The canonical computation history string `# C₀ # C₁ # ⋯ # C_T #` of length `(T + 1) * (L + 1) + 1`. -/
def ExpSpaceTM.historyWord {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ} (hL : 0 < L)
    (x : List Γ) (T : ℕ) : List (TapeSym Q Γ) :=
  List.ofFn (fun j : Fin ((T + 1) * (L + 1) + 1) => M.trace hL x j.val)

/-- Length of `M.historyWord hL x T`. -/
theorem ExpSpaceTM.historyWord_length {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ} (hL : 0 < L)
    (x : List Γ) (T : ℕ) :
    (M.historyWord hL x T).length = (T + 1) * (L + 1) + 1 := by
  rw [ExpSpaceTM.historyWord, List.length_ofFn]

/-- Element access for `M.historyWord hL x T`. -/
theorem ExpSpaceTM.historyWord_getElem {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ} (hL : 0 < L)
    (x : List Γ) (T j : ℕ) (hj : j < (M.historyWord hL x T).length) :
    (M.historyWord hL x T)[j]'hj = M.trace hL x j := by
  unfold ExpSpaceTM.historyWord
  exact List.getElem_ofFn _

/-- If `M` accepts `x` at step `T` in space `L`, then `M.historyWord hL x T` has NO defects. -/
theorem historyWord_no_defect {Q Γ : Type} [DecidableEq Q] (M : ExpSpaceTM Q Γ) (x : List Γ)
    {L : ℕ} (hL : 0 < L) (hx : x.length ≤ L) {T : ℕ}
    (hacc : (M.runConfig hL x T).state = M.qAccept) :
    ¬ HasDefect M x L (M.historyWord hL x T) := by
  have hwlen : (M.historyWord hL x T).length = (T + 1) * (L + 1) + 1 := M.historyWord_length hL x T
  have hget := M.historyWord_getElem hL x T
  set w := M.historyWord hL x T
  rintro (hfmt | hstart | hbadacc | hwin)
  · rcases hfmt with hnil | hlast
    · rw [hnil] at hwlen; simp at hwlen
    · apply hlast
      have hne : w ≠ [] := by intro h; rw [h] at hwlen; simp at hwlen
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
      congr 1
      rw [hget (w.length - 1) (by omega)]
      have hmod : (w.length - 1) % (L + 1) = 0 := by
        have : w.length - 1 = (T + 1) * (L + 1) := by omega
        rw [this, Nat.mul_mod_left]
      simp [ExpSpaceTM.trace, hmod]
  · apply hstart
    have hle : (initBlock M x L).length ≤ w.length := by
      rw [initBlock_length M x hL hx, hwlen]
      have : L + 1 ≤ (T + 1) * (L + 1) := Nat.le_mul_of_pos_left (L + 1) (by omega)
      omega
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · simp [List.length_take, hle]
    · intro j hj1 hj2
      rw [List.getElem_take, hget j (by omega)]
      have hjlt : j < L + 2 := by rw [initBlock_length M x hL hx] at hj1; exact hj1
      exact initBlock_getElem_eq_trace M x hL hx j hjlt
  · let jAcc := T * (L + 1) + 1 + (M.runConfig hL x T).head.val
    have hjAcc_lt : jAcc < w.length := by
      have hhd := (M.runConfig hL x T).head.isLt
      have hmul : (T + 1) * (L + 1) = T * (L + 1) + L + 1 := by ring
      omega
    have hmem : w[jAcc]'hjAcc_lt ∈ w := List.getElem_mem hjAcc_lt
    have hfalse := hbadacc _ hmem
    rw [hget jAcc hjAcc_lt] at hfalse
    have hhd := (M.runConfig hL x T).head.isLt
    have hdiv : jAcc / (L + 1) = T := by
      have h1 : jAcc = (1 + (M.runConfig hL x T).head.val) + (L + 1) * T := by
        dsimp [jAcc]; ring
      rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : jAcc % (L + 1) = 1 + (M.runConfig hL x T).head.val := by
      have h1 : jAcc = (1 + (M.runConfig hL x T).head.val) + (L + 1) * T := by
        dsimp [jAcc]; ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hne0 : 1 + (M.runConfig hL x T).head.val ≠ 0 := by omega
    have hidx : (⟨1 + (M.runConfig hL x T).head.val - 1, by omega⟩ : Fin L) =
        (M.runConfig hL x T).head := Fin.ext (by dsimp; omega)
    simp only [ExpSpaceTM.trace, hdiv, hmod, hne0, ↓reduceDIte, hidx, cellSym, ↓reduceIte,
      isAcceptSym, hacc, decide_true] at hfalse
    cases hfalse
  · obtain ⟨p, hp1, hhi, hne⟩ := hwin
    rw [hget (p + (L + 1)) hhi, hget (p - 1) (by omega), hget p (by omega),
      hget (p + 1) (by omega)] at hne
    exact hne (M.trace_shift_eq_localNext hL x hp1)

/-- **Exact Tableau-Defect Characterization:** for any tape length `L > 0` and input `x` with
`x.length ≤ L`, every string `w` has a Meyer–Stockmeyer defect iff `M` does NOT accept `x` in
space `L`. -/
theorem ms72_not_accepts_iff_all_strings_defective {Q Γ : Type} [DecidableEq Q]
    (M : ExpSpaceTM Q Γ) (x : List Γ) {L : ℕ} (hL : 0 < L) (hx : x.length ≤ L) :
    (∀ w : List (TapeSym Q Γ), HasDefect M x L w) ↔ ¬ M.acceptsInSpace x L := by
  constructor
  · intro hall ⟨_, T, hacc⟩
    exact historyWord_no_defect M x hL hx hacc (hall (M.historyWord hL x T))
  · intro hnot w
    by_contra hnodef
    have hstart : ¬ HasBadStart M x L w := fun h => hnodef (Or.inr (Or.inl h))
    have hacc : ¬ HasBadAccept M w := fun h => hnodef (Or.inr (Or.inr (Or.inl h)))
    have hwin : ¬ HasBadWindow M L w := fun h => hnodef (Or.inr (Or.inr (Or.inr h)))
    have hpt := eq_trace_of_no_start_window_defect M x hL hx hstart hwin
    have hex : ∃ c ∈ w, isAcceptSym M.qAccept c = true := by
      by_contra hno
      apply hacc
      intro c hc
      cases hval : isAcceptSym M.qAccept c with
      | false => rfl
      | true => exact absurd ⟨c, hc, hval⟩ hno
    obtain ⟨c, hmem, hcis⟩ := hex
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [hpt j hj] at hcis
    unfold ExpSpaceTM.trace at hcis
    dsimp only at hcis
    split_ifs at hcis with hr0
    · simp [isAcceptSym] at hcis
    · simp only [cellSym] at hcis
      split_ifs at hcis with hhd
      · simp only [isAcceptSym, decide_eq_true_eq] at hcis
        exact hnot ⟨hL, j / (L + 1), hcis⟩
      · simp [isAcceptSym] at hcis

/-! ## Section 3: Polynomial-Size `SqRegex` Compiler (`L = 2 ^ k`) -/

private theorem list_getElem_mid_char {α : Type*} {u mid suf : List α} {b : α} {n : ℕ}
    (hn : u.length + mid.length = n) :
    (u ++ (mid ++ ([b] ++ suf)))[n]'(by simp; omega) = b := by
  subst hn
  simp

private theorem initBlock_getElem_headPrefix {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ)
    {L i : ℕ} (hL : 0 < L) (hx : x.length ≤ L) (hi : i < (headPrefix M x).length) :
    (initBlock M x L)[i]'(by
      rw [initBlock_length M x hL hx]; have := headPrefix_length M x; omega) =
      (headPrefix M x)[i]'hi := by
  have hplen := headPrefix_length M x
  unfold initBlock
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate]; omega),
    List.getElem_append_left hi]

private theorem initBlock_getElem_blank {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ)
    {L r : ℕ} (hL : 0 < L) (hx : x.length ≤ L) (hr : r < L - max 1 x.length) :
    (initBlock M x L)[(headPrefix M x).length + r]'(by
      rw [initBlock_length M x hL hx]; have := headPrefix_length M x; omega) =
      .cell M.blank none := by
  have hplen := headPrefix_length M x
  unfold initBlock
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate]; omega),
    List.getElem_append_right (by omega)]
  simp

private theorem initBlock_getElem_delim {Q Γ : Type} (M : ExpSpaceTM Q Γ) (x : List Γ)
    {L : ℕ} (hL : 0 < L) (hx : x.length ≤ L) :
    (initBlock M x L)[L + 1]'(by rw [initBlock_length M x hL hx]; omega) = .delim := by
  have hplen := headPrefix_length M x
  unfold initBlock
  rw [List.getElem_append_right (by simp only [List.length_append, List.length_replicate]; omega)]
  simp

private theorem window_extract_getElem {α : Type*} {u mid v : List α} {a₁ a₂ a₃ b : α} {L : ℕ}
    (hL : 1 ≤ L) (hmid : mid.length = L - 1) :
    let w := u ++ (([a₁] ++ ([a₂] ++ ([a₃] ++ (mid ++ [b])))) ++ v)
    let p := u.length + 1
    ∃ hhi : p + (L + 1) < w.length,
      w[p - 1]'(by omega) = a₁ ∧
      w[p]'(by omega) = a₂ ∧
      w[p + 1]'(by omega) = a₃ ∧
      w[p + (L + 1)]'hhi = b := by
  intro w p
  have hcat1 : w = u ++ (a₁ :: a₂ :: a₃ :: (mid ++ (b :: v))) := by
    simp [w, List.append_assoc]
  have hcat2 : w = (u ++ [a₁, a₂, a₃] ++ mid) ++ (b :: v) := by
    simp [w, List.append_assoc]
  have hhi : p + (L + 1) < w.length := by
    simp [w, p, hmid]; omega
  refine ⟨hhi, ?_, ?_, ?_, ?_⟩
  · have hidx : p - 1 = u.length := by omega
    simp [hcat1, hidx]
  · have hcat' : w = (u ++ [a₁]) ++ (a₂ :: a₃ :: (mid ++ (b :: v))) := by
      simp [w, List.append_assoc]
    have hidx : p = (u ++ [a₁]).length := by simp [p]
    simp [hcat', hidx]
  · have hcat' : w = (u ++ [a₁, a₂]) ++ (a₃ :: (mid ++ (b :: v))) := by
      simp [w, List.append_assoc]
    have hidx : p + 1 = (u ++ [a₁, a₂]).length := by simp [p]
    simp [hcat', hidx]
  · have hidx : p + (L + 1) = (u ++ [a₁, a₂, a₃] ++ mid).length := by
      simp [p, hmid]; omega
    simp [hcat2, hidx]

private theorem window_split_eq {α : Type*} (w : List α) {L p : ℕ} (hL : 1 ≤ L) (hp : 1 ≤ p)
    (hhi : p + (L + 1) < w.length) :
    let u := w.take (p - 1)
    let a₁ := w[p - 1]'(by omega)
    let a₂ := w[p]'(by omega)
    let a₃ := w[p + 1]'(by omega)
    let mid := (w.drop (p + 2)).take (L - 1)
    let b := w[p + (L + 1)]'hhi
    let v := w.drop (p + (L + 1) + 1)
    u ++ (([a₁] ++ ([a₂] ++ ([a₃] ++ (mid ++ [b])))) ++ v) = w := by
  intro u a₁ a₂ a₃ mid b v
  have hmid_drop : mid ++ (b :: v) = w.drop (p + 2) := by
    have h1 : b :: v = w.drop (p + (L + 1)) := List.getElem_cons_drop hhi
    have h2 : (w.drop (p + 2)).drop (L - 1) = w.drop (p + (L + 1)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [h1, ← h2]
    exact List.take_append_drop (L - 1) (w.drop (p + 2))
  have h3 : a₃ :: w.drop (p + 2) = w.drop (p + 1) := List.getElem_cons_drop (by omega)
  have h2 : a₂ :: w.drop (p + 1) = w.drop p := List.getElem_cons_drop (by omega)
  have h1 : a₁ :: w.drop p = w.drop (p - 1) := by
    have hlt : p - 1 < w.length := by omega
    have hcons := List.getElem_cons_drop hlt
    simpa [a₁, show p - 1 + 1 = p by omega] using hcons
  calc
    u ++ (([a₁] ++ ([a₂] ++ ([a₃] ++ (mid ++ [b])))) ++ v)
        = u ++ (a₁ :: a₂ :: a₃ :: (mid ++ (b :: v))) := by simp [List.append_assoc]
    _ = u ++ w.drop (p - 1) := by rw [hmid_drop, h3, h2, h1]
    _ = w := List.take_append_drop (p - 1) w

/-- Auxiliary prefix-mismatch regex `notStartWithList chars p`: concatenated with `Σ*`, matches
strings that mismatch `p` at some position `< p.length` (when long enough). -/
def notStartWithList {α : Type*} [DecidableEq α] (chars : List α) : List α → SqRegex α
  | [] => .empty
  | a :: rest => .union (anyOtherChar chars a) (.concat (.char a) (notStartWithList chars rest))

/-- Exact language characterization of `(notStartWithList chars p) · Σ*`. -/
theorem notStartWithList_concat_sigmaStar_lang {α : Type*} [DecidableEq α]
    {chars : List α} (hchars : ∀ a : α, a ∈ chars) (p : List α) (w : List α) :
    w ∈ ((notStartWithList chars p).concat (sigmaStar chars)).lang ↔
      ∃ i : ℕ, ∃ hi : i < p.length, ∃ hw : i < w.length, w[i]'hw ≠ p[i]'hi := by
  induction p generalizing w with
  | nil =>
      simp [notStartWithList, SqRegex.lang, langConcat]
  | cons a rest ih =>
      simp only [notStartWithList, SqRegex.lang, langConcat_union_left, Set.mem_union,
        sigmaStar_lang hchars]
      constructor
      · rintro (⟨u, v, hu, _, rfl⟩ | ⟨u, v, ⟨u₁, u₂, hu₁, hu₂, rfl⟩, hv, rfl⟩)
        · rw [anyOtherChar_lang hchars] at hu
          obtain ⟨b, hne, rfl⟩ := hu
          exact ⟨0, by simp, by simp, hne⟩
        · change u₁ ∈ ({[a]} : Set (List α)) at hu₁
          rw [Set.mem_singleton_iff] at hu₁
          subst hu₁
          have hmem : u₂ ++ v ∈ ((notStartWithList chars rest).concat (sigmaStar chars)).lang :=
            ⟨u₂, v, hu₂, by rw [sigmaStar_lang hchars]; trivial, rfl⟩
          obtain ⟨i, hi, hw, hne⟩ := (ih (u₂ ++ v)).mp hmem
          exact ⟨i + 1, by simp; omega, by simp only [List.length_append] at hw; simp; omega,
            by simpa using hne⟩
      · rintro ⟨i, hi, hw, hne⟩
        cases w with
        | nil => simp at hw
        | cons b tl =>
            by_cases hba : b = a
            · subst hba
              cases i with
              | zero => exact absurd rfl hne
              | succ i =>
                  have htail : tl ∈ ((notStartWithList chars rest).concat (sigmaStar chars)).lang :=
                    (ih tl).mpr ⟨i, by simp at hi; omega, by simp at hw; omega, by simpa using hne⟩
                  obtain ⟨u₂, v, hu₂, hv, hcat⟩ := htail
                  refine Or.inr ⟨b :: u₂, v, ⟨[b], u₂, rfl, hu₂, rfl⟩, trivial, ?_⟩
                  simpa using congrArg (List.cons b) hcat
            · left
              refine ⟨[b], tl, ?_, trivial, rfl⟩
              rw [anyOtherChar_lang hchars]
              exact ⟨b, hba, rfl⟩

/-- Linear-in-`|p|` AST size bound for `notStartWithList chars p`. -/
theorem notStartWithList_size_le {α : Type*} [DecidableEq α] (chars : List α) (p : List α) :
    (notStartWithList chars p).size ≤ p.length * (2 * chars.length + 4) + 1 := by
  induction p with
  | nil => simp [notStartWithList, SqRegex.size]
  | cons a rest ih =>
      have hoth := anyOtherChar_size_le chars a
      simp only [notStartWithList, SqRegex.size, List.length_cons]
      have hmul : (rest.length + 1) * (2 * chars.length + 4) =
          rest.length * (2 * chars.length + 4) + 2 * chars.length + 4 := by ring
      omega

/-- Defect-1 `SqRegex`: matches empty strings and strings not ending with `.delim`. -/
def badFormatSqRegex {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) : SqRegex (TapeSym Q Γ) :=
  .union .eps (.concat (sigmaStar chars) (anyOtherChar chars .delim))

/-- Exact language characterization of `badFormatSqRegex`. -/
theorem badFormatSqRegex_lang {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {chars : List (TapeSym Q Γ)} (hchars : ∀ s, s ∈ chars) (w : List (TapeSym Q Γ)) :
    w ∈ (badFormatSqRegex chars).lang ↔ HasBadFormat w := by
  simp only [badFormatSqRegex, SqRegex.lang, Set.mem_union, Set.mem_singleton_iff,
    mem_langConcat, sigmaStar_lang hchars, anyOtherChar_lang hchars, Set.mem_univ, true_and,
    Set.mem_ofPred_eq, HasBadFormat]
  constructor
  · rintro (rfl | ⟨u, v, ⟨b, hne, rfl⟩, rfl⟩)
    · exact Or.inl rfl
    · right
      simp [hne]
  · rintro (rfl | hlast)
    · exact Or.inl rfl
    · cases w with
      | nil => exact Or.inl rfl
      | cons a tl =>
          right
          have hne : a :: tl ≠ [] := List.cons_ne_nil a tl
          set b := (a :: tl).getLast hne
          have hlast_ne : b ≠ .delim := by
            intro hb
            apply hlast
            rw [List.getLast?_eq_some_getLast hne]
            exact congrArg some hb
          exact ⟨(a :: tl).dropLast, [b], ⟨b, hlast_ne, rfl⟩, List.dropLast_append_getLast hne⟩

/-- AST size bound for `badFormatSqRegex`. -/
theorem badFormatSqRegex_size_le {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) :
    (badFormatSqRegex chars).size ≤ 4 * chars.length + 6 := by
  have h1 := sigmaStar_size_le chars
  have h2 := anyOtherChar_size_le chars .delim
  simp only [badFormatSqRegex, SqRegex.size]
  omega

/-- Defect-2 `SqRegex`: matches strings not beginning with `# C₀(x) #` at tape length `L = 2 ^ k`. -/
def badStartSqRegex {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ) :
    SqRegex (TapeSym Q Γ) :=
  let L := 2 ^ k
  let hp := headPrefix M x
  let m := L - max 1 x.length
  let tooShort := lenAtMost chars (k + 2) (L + 1)
  let badPref := (notStartWithList chars hp).concat (sigmaStar chars)
  let badBlank :=
    if m = 0 then .empty
    else
      .concat (exactLen chars (k + 2) hp.length)
        (.concat (lenAtMost chars (k + 2) (m - 1))
          (.concat (anyOtherChar chars (.cell M.blank none)) (sigmaStar chars)))
  let badEndDelim :=
    .concat (exactLen chars (k + 2) (L + 1))
      (.concat (anyOtherChar chars .delim) (sigmaStar chars))
  .union tooShort (.union badPref (.union badBlank badEndDelim))

/-- Exact language characterization of `badStartSqRegex` for `x.length ≤ 2 ^ k`. -/
theorem badStartSqRegex_lang {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {chars : List (TapeSym Q Γ)} (hchars : ∀ s, s ∈ chars)
    (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ) (hx : x.length ≤ 2 ^ k)
    (w : List (TapeSym Q Γ)) :
    w ∈ (badStartSqRegex chars M x k).lang ↔ HasBadStart M x (2 ^ k) w := by
  have hL : 0 < 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hpow2 : 2 ^ k + 1 < 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
    omega
  set hp := headPrefix M x
  have hhplen : hp.length = max 1 x.length + 1 := headPrefix_length M x
  have hhplt : hp.length < 2 ^ (k + 2) := by omega
  set m := 2 ^ k - max 1 x.length
  have hmlt : m - 1 < 2 ^ (k + 2) := by omega
  have hibl : (initBlock M x (2 ^ k)).length = 2 ^ k + 2 := initBlock_length M x hL hx
  unfold badStartSqRegex
  dsimp only
  simp only [SqRegex.lang.eq_4, Set.mem_union]
  rw [lenAtMost_lang hchars hpow2, notStartWithList_concat_sigmaStar_lang hchars]
  simp only [Set.mem_ofPred_eq]
  have hbadBlank_iff :
      w ∈ (if m = 0 then (SqRegex.empty : SqRegex (TapeSym Q Γ))
        else .concat (exactLen chars (k + 2) hp.length)
          (.concat (lenAtMost chars (k + 2) (m - 1))
            (.concat (anyOtherChar chars (.cell M.blank none)) (sigmaStar chars)))).lang ↔
        ∃ r : ℕ, r < m ∧ ∃ hw : hp.length + r < w.length,
          w[hp.length + r]'hw ≠ .cell M.blank none := by
    by_cases hm0 : m = 0
    · simp [hm0, SqRegex.lang]
    · simp only [hm0, ↓reduceIte, SqRegex.lang, mem_langConcat,
        exactLen_lang hchars hhplt, lenAtMost_lang hchars hmlt,
        anyOtherChar_lang hchars, sigmaStar_lang hchars, Set.mem_ofPred_eq, Set.mem_univ, true_and]
      constructor
      · rintro ⟨u, rest, hu, ⟨mid, tail, hmid, ⟨ch, suf, ⟨b, hne, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨mid.length, by omega, by simp [hu], ?_⟩
        rw [list_getElem_mid_char (by omega : u.length + mid.length = hp.length + mid.length)]
        exact hne
      · rintro ⟨r, hrm, hw, hne⟩
        refine ⟨w.take hp.length, w.drop hp.length, by simp [List.length_take]; omega, ?_,
          List.take_append_drop hp.length w⟩
        refine ⟨(w.drop hp.length).take r, (w.drop hp.length).drop r,
          by simp [List.length_take]; omega, ?_, List.take_append_drop r _⟩
        refine ⟨[w[hp.length + r]'hw], w.drop (hp.length + r + 1), ⟨w[hp.length + r]'hw, hne, rfl⟩,
          ?_⟩
        rw [List.drop_drop, List.singleton_append]
        exact List.getElem_cons_drop hw
  have hbadEnd_iff :
      w ∈ (SqRegex.concat (exactLen chars (k + 2) (2 ^ k + 1))
        (SqRegex.concat (anyOtherChar chars .delim) (sigmaStar chars))).lang ↔
        ∃ hw : 2 ^ k + 1 < w.length, w[2 ^ k + 1]'hw ≠ .delim := by
    simp only [SqRegex.lang, mem_langConcat, exactLen_lang hchars hpow2,
      anyOtherChar_lang hchars, sigmaStar_lang hchars, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    constructor
    · rintro ⟨u, rest, hu, ⟨ch, suf, ⟨b, hne, rfl⟩, rfl⟩, rfl⟩
      refine ⟨by simp [hu], ?_⟩
      rw [List.getElem_append_right (by omega)]
      simp [hu, hne]
    · rintro ⟨hw, hne⟩
      refine ⟨w.take (2 ^ k + 1), w.drop (2 ^ k + 1), by simp [List.length_take]; omega, ?_,
        List.take_append_drop (2 ^ k + 1) w⟩
      refine ⟨[w[2 ^ k + 1]'hw], w.drop (2 ^ k + 2), ⟨w[2 ^ k + 1]'hw, hne, rfl⟩, ?_⟩
      rw [List.singleton_append]
      exact List.getElem_cons_drop hw
  rw [hbadBlank_iff, hbadEnd_iff]
  unfold HasBadStart
  constructor
  · rintro (hshort | ⟨i, hi, hw, hne⟩ | ⟨r, hrm, hw, hne⟩ | ⟨hw, hne⟩) hpref
    · have hle := hpref.length_le
      omega
    · obtain ⟨suf, rfl⟩ := hpref
      apply hne
      have hi' : i < (initBlock M x (2 ^ k)).length := by
        rw [initBlock_length M x hL hx]; have := headPrefix_length M x; omega
      rw [List.getElem_append_left hi']
      exact initBlock_getElem_headPrefix M x hL hx hi
    · obtain ⟨suf, rfl⟩ := hpref
      apply hne
      have hi' : hp.length + r < (initBlock M x (2 ^ k)).length := by omega
      rw [List.getElem_append_left hi']
      exact initBlock_getElem_blank M x hL hx hrm
    · obtain ⟨suf, rfl⟩ := hpref
      apply hne
      have hi' : 2 ^ k + 1 < (initBlock M x (2 ^ k)).length := by omega
      rw [List.getElem_append_left hi']
      exact initBlock_getElem_delim M x hL hx
  · intro hnotpref
    by_cases hlen : w.length ≤ 2 ^ k + 1
    · exact Or.inl hlen
    · right
      have hge : (initBlock M x (2 ^ k)).length ≤ w.length := by omega
      have hex_diff : ∃ j : ℕ, ∃ hj : j < 2 ^ k + 2,
          w[j]'(by omega) ≠ (initBlock M x (2 ^ k))[j]'(by omega) := by
        by_contra hall
        push Not at hall
        apply hnotpref
        rw [List.prefix_iff_eq_take]
        apply List.ext_getElem
        · simp [List.length_take, Nat.min_eq_left hge]
        · intro j hj1 hj2
          rw [List.getElem_take]
          exact (hall j (by omega)).symm
      obtain ⟨j, hj, hdiff⟩ := hex_diff
      by_cases hj1 : j < hp.length
      · left
        rw [initBlock_getElem_headPrefix M x hL hx hj1] at hdiff
        exact ⟨j, hj1, by omega, hdiff⟩
      · by_cases hj2 : j < 2 ^ k + 1
        · right; left
          let r := j - hp.length
          have hrm : r < m := by omega
          have hjeq : hp.length + r = j := by omega
          have hget : (initBlock M x (2 ^ k))[j]'(by omega) = .cell M.blank none := by
            have := initBlock_getElem_blank M x hL hx hrm
            simpa [hp, hjeq] using this
          rw [hget] at hdiff
          refine ⟨r, hrm, by omega, ?_⟩
          simpa [hjeq] using hdiff
        · right; right
          have hjeq : j = 2 ^ k + 1 := by omega
          subst hjeq
          rw [initBlock_getElem_delim M x hL hx] at hdiff
          exact ⟨by omega, hdiff⟩

/-- Polynomial AST size bound for `badStartSqRegex`. -/
theorem badStartSqRegex_size_le {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ) :
    (badStartSqRegex chars M x k).size ≤
      4 * (k + 2) * (2 * chars.length + 3 + (k + 2)) +
        (x.length + 2) * (2 * chars.length + 4) + 12 * chars.length + 24 := by
  have h1 := lenAtMost_size_le chars (k + 2) (2 ^ k + 1)
  have h2 := notStartWithList_size_le chars (headPrefix M x)
  have h2len : (headPrefix M x).length ≤ x.length + 2 := by
    rw [headPrefix_length]; omega
  have h2' : (notStartWithList chars (headPrefix M x)).size ≤
      (x.length + 2) * (2 * chars.length + 4) + 1 :=
    le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ h2len) 1)
  have h3 := sigmaStar_size_le chars
  have h4 := exactLen_size_le chars (k + 2) (headPrefix M x).length
  have h5 := lenAtMost_size_le chars (k + 2) (2 ^ k - max 1 x.length - 1)
  have h6 := anyOtherChar_size_le chars (.cell M.blank none)
  have h7 := exactLen_size_le chars (k + 2) (2 ^ k + 1)
  have h8 := anyOtherChar_size_le chars .delim
  have hex1 : (k + 2) * (2 * chars.length + 1 + (k + 2)) ≤
      (k + 2) * (2 * chars.length + 3 + (k + 2)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmul4 : 4 * (k + 2) * (2 * chars.length + 3 + (k + 2)) =
      4 * ((k + 2) * (2 * chars.length + 3 + (k + 2))) := by ring
  rw [hmul4]
  unfold badStartSqRegex
  dsimp only
  split_ifs
  · simp only [SqRegex.size]
    omega
  · simp only [SqRegex.size]
    omega

/-- Defect-3 `SqRegex`: matches strings containing no accepting cell symbol. -/
def badAcceptSqRegex {Q Γ : Type} [DecidableEq Q]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) : SqRegex (TapeSym Q Γ) :=
  .star (anyChar (chars.filter (fun s => !isAcceptSym M.qAccept s)))

/-- Exact language characterization of `badAcceptSqRegex`. -/
theorem badAcceptSqRegex_lang {Q Γ : Type} [DecidableEq Q]
    {chars : List (TapeSym Q Γ)} (hchars : ∀ s, s ∈ chars)
    (M : ExpSpaceTM Q Γ) (w : List (TapeSym Q Γ)) :
    w ∈ (badAcceptSqRegex chars M).lang ↔ HasBadAccept M w := by
  unfold badAcceptSqRegex HasBadAccept
  simp only [SqRegex.lang]
  have hset : (anyChar (chars.filter (fun s => !isAcceptSym M.qAccept s))).lang =
      { u | ∃ a, isAcceptSym M.qAccept a = false ∧ u = [a] } := by
    rw [anyChar_lang]
    ext u
    simp only [List.mem_filter, Bool.not_eq_true', Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ⟨_, hfa⟩, rfl⟩; exact ⟨a, hfa, rfl⟩
    · rintro ⟨a, hfa, rfl⟩; exact ⟨a, ⟨hchars a, hfa⟩, rfl⟩
  rw [hset, langStar_pred_char]
  rfl

/-- AST size bound for `badAcceptSqRegex`. -/
theorem badAcceptSqRegex_size_le {Q Γ : Type} [DecidableEq Q]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) :
    (badAcceptSqRegex chars M).size ≤ 2 * chars.length + 2 := by
  have h1 := anyChar_size_le (chars.filter (fun s => !isAcceptSym M.qAccept s))
  have h2 : (chars.filter (fun s => !isAcceptSym M.qAccept s)).length ≤ chars.length :=
    List.length_filter_le _ _
  simp only [badAcceptSqRegex, SqRegex.size]
  omega

/-- All 3-symbol triples `(a₁, a₂, a₃)` drawn from `chars`. -/
def allTriples {α : Type*} (chars : List α) : List (α × α × α) :=
  chars.flatMap (fun a₁ => chars.flatMap (fun a₂ => chars.map (fun a₃ => (a₁, a₂, a₃))))

/-- Membership in `allTriples chars`. -/
theorem mem_allTriples {α : Type*} {chars : List α} (hchars : ∀ a, a ∈ chars)
    (a₁ a₂ a₃ : α) :
    (a₁, a₂, a₃) ∈ allTriples chars := by
  simp [allTriples, hchars]

/-- Exact length of `allTriples chars`: `chars.length ^ 3`. -/
theorem length_allTriples {α : Type*} (chars : List α) :
    (allTriples chars).length = chars.length ^ 3 := by
  unfold allTriples
  have h2 : ∀ a₁ : α,
      (chars.flatMap (fun a₂ => chars.map (fun a₃ => (a₁, a₂, a₃)))).length =
        chars.length * chars.length := by
    intro a₁
    have haux : ∀ l : List α,
        (l.flatMap (fun a₂ => chars.map (fun a₃ => (a₁, a₂, a₃)))).length =
          l.length * chars.length := by
      intro l
      induction l with
      | nil => simp
      | cons _ tl ih => simp [List.flatMap_cons, ih]; ring
    exact haux chars
  have h3 : ∀ l : List α,
      (l.flatMap (fun a₁ => chars.flatMap (fun a₂ => chars.map (fun a₃ => (a₁, a₂, a₃))))).length =
        l.length * (chars.length * chars.length) := by
    intro l
    induction l with
    | nil => simp
    | cons a₁ tl ih => simp [List.flatMap_cons, h2 a₁, ih]; ring
  rw [h3 chars]
  ring

/-- Single 3-cell bad-window regex `a₁ · a₂ · a₃ · Σ^{2^k - 1} · (Σ \ {δ(a₁, a₂, a₃)})`. -/
def windowMismatchSq {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (k : ℕ)
    (t : TapeSym Q Γ × TapeSym Q Γ × TapeSym Q Γ) : SqRegex (TapeSym Q Γ) :=
  let (a₁, a₂, a₃) := t
  let gap := exactLen chars (k + 1) (2 ^ k - 1)
  .concat (.char a₁)
    (.concat (.char a₂)
      (.concat (.char a₃)
        (.concat gap (anyOtherChar chars (M.localNext a₁ a₂ a₃)))))

/-- Defect-4 `SqRegex`: `Σ* · (⋃_{a₁,a₂,a₃} a₁ a₂ a₃ Σ^{2^k - 1} (Σ \ {δ(a₁,a₂,a₃)})) · Σ*`. -/
def badWindowSqRegex {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (k : ℕ) :
    SqRegex (TapeSym Q Γ) :=
  .concat (sigmaStar chars)
    (.concat (unionList ((allTriples chars).map (windowMismatchSq chars M k)))
      (sigmaStar chars))

/-- Exact language characterization of `badWindowSqRegex`. -/
theorem badWindowSqRegex_lang {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {chars : List (TapeSym Q Γ)} (hchars : ∀ s, s ∈ chars)
    (M : ExpSpaceTM Q Γ) (k : ℕ) (w : List (TapeSym Q Γ)) :
    w ∈ (badWindowSqRegex chars M k).lang ↔ HasBadWindow M (2 ^ k) w := by
  have hL : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hgap_lt : 2 ^ k - 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
  simp only [badWindowSqRegex, SqRegex.lang, mem_langConcat, sigmaStar_lang hchars,
    Set.mem_univ, true_and, mem_unionList_lang, List.mem_map]
  constructor
  · rintro ⟨u, rest, ⟨body, v, ⟨_, ⟨⟨a₁, a₂, a₃⟩, _, rfl⟩, hbody⟩, rfl⟩, rfl⟩
    simp only [windowMismatchSq, SqRegex.lang, mem_langConcat, Set.mem_singleton_iff,
      exactLen_lang hchars hgap_lt, anyOtherChar_lang hchars, Set.mem_ofPred_eq] at hbody
    obtain ⟨c₁, r₁, rfl, ⟨c₂, r₂, rfl, ⟨c₃, r₃, rfl, ⟨mid, ch, hmid, ⟨b, hne, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hbody
    obtain ⟨hhi, hg0, hg1, hg2, hgb⟩ :=
      window_extract_getElem (u := u) (mid := mid) (v := v) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
        (b := b) hL hmid
    refine ⟨u.length + 1, by omega, hhi, ?_⟩
    rw [hg0, hg1, hg2, hgb]
    exact hne
  · rintro ⟨p, hp1, hhi, hne⟩
    let u := w.take (p - 1)
    let a₁ := w[p - 1]'(by omega)
    let a₂ := w[p]'(by omega)
    let a₃ := w[p + 1]'(by omega)
    let mid := (w.drop (p + 2)).take (2 ^ k - 1)
    let b := w[p + (2 ^ k + 1)]'hhi
    let v := w.drop (p + (2 ^ k + 1) + 1)
    have hmid_len : mid.length = 2 ^ k - 1 := by
      simp [mid, List.length_take, List.length_drop]; omega
    have hsplit : u ++ (([a₁] ++ ([a₂] ++ ([a₃] ++ (mid ++ [b])))) ++ v) = w :=
      window_split_eq w hL hp1 hhi
    refine ⟨u, ([a₁] ++ ([a₂] ++ ([a₃] ++ (mid ++ [b])))) ++ v, ?_, hsplit⟩
    refine ⟨[a₁] ++ ([a₂] ++ ([a₃] ++ (mid ++ [b]))), v, ?_, rfl⟩
    refine ⟨windowMismatchSq chars M k (a₁, a₂, a₃),
      ⟨(a₁, a₂, a₃), mem_allTriples hchars a₁ a₂ a₃, rfl⟩, ?_⟩
    simp only [windowMismatchSq, SqRegex.lang, mem_langConcat, Set.mem_singleton_iff,
      exactLen_lang hchars hgap_lt, anyOtherChar_lang hchars, Set.mem_ofPred_eq]
    exact ⟨[a₁], [a₂] ++ ([a₃] ++ (mid ++ [b])), rfl,
      ⟨[a₂], [a₃] ++ (mid ++ [b]), rfl,
        ⟨[a₃], mid ++ [b], rfl, ⟨mid, [b], hmid_len, ⟨b, hne, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- Polynomial AST size bound for `badWindowSqRegex`: `O(k² · |Σ|⁴)`. -/
theorem badWindowSqRegex_size_le {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (k : ℕ) :
    (badWindowSqRegex chars M k).size ≤
      chars.length ^ 3 * ((k + 1) * (2 * chars.length + 1 + (k + 1)) + 2 * chars.length + 10) +
        4 * chars.length + 7 := by
  have hB : ∀ e ∈ (allTriples chars).map (windowMismatchSq chars M k),
      e.size ≤ (k + 1) * (2 * chars.length + 1 + (k + 1)) + 2 * chars.length + 9 := by
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨⟨a₁, a₂, a₃⟩, _, rfl⟩ := he
    have hgap := exactLen_size_le chars (k + 1) (2 ^ k - 1)
    have hoth := anyOtherChar_size_le chars (M.localNext a₁ a₂ a₃)
    simp only [windowMismatchSq, SqRegex.size]
    omega
  have hunion := unionList_size_le hB
  rw [List.length_map, length_allTriples] at hunion
  have hsig := sigmaStar_size_le chars
  simp only [badWindowSqRegex, SqRegex.size]
  have hring : (k + 1) * (2 * chars.length + 1 + (k + 1)) + 2 * chars.length + 9 + 1 =
      (k + 1) * (2 * chars.length + 1 + (k + 1)) + 2 * chars.length + 10 := by ring
  rw [hring] at hunion
  omega

/-- **Computable Meyer–Stockmeyer Non-Accepting-History `SqRegex` Compiler** parameterized by an
explicit alphabet list `chars`. -/
def nonAcceptRegexWith {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ) :
    SqRegex (TapeSym Q Γ) :=
  .union (badFormatSqRegex chars)
    (.union (badStartSqRegex chars M x k)
      (.union (badAcceptSqRegex chars M) (badWindowSqRegex chars M k)))

/-- Exact language of `nonAcceptRegexWith`: all strings having at least one Meyer–Stockmeyer
tableau defect at space `2 ^ k`. -/
theorem nonAcceptRegexWith_lang {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {chars : List (TapeSym Q Γ)} (hchars : ∀ s, s ∈ chars)
    (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ) (hx : x.length ≤ 2 ^ k) :
    (nonAcceptRegexWith chars M x k).lang = { w | HasDefect M x (2 ^ k) w } := by
  ext w
  simp only [nonAcceptRegexWith, SqRegex.lang, Set.mem_union, Set.mem_ofPred_eq,
    badFormatSqRegex_lang hchars, badStartSqRegex_lang hchars M x k hx,
    badAcceptSqRegex_lang hchars, badWindowSqRegex_lang hchars, HasDefect]

/-- **Bidirectional Correctness for `nonAcceptRegexWith`:**
`(nonAcceptRegexWith chars M x k).lang = Set.univ ↔ ¬ M.acceptsInSpace x (2 ^ k)`. -/
theorem nonAcceptRegexWith_univ_iff_not_accepts {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {chars : List (TapeSym Q Γ)} (hchars : ∀ s, s ∈ chars)
    (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ) (hx : x.length ≤ 2 ^ k) :
    (nonAcceptRegexWith chars M x k).lang = Set.univ ↔ ¬ M.acceptsInSpace x (2 ^ k) := by
  rw [nonAcceptRegexWith_lang hchars M x k hx, Set.eq_univ_iff_forall]
  exact ms72_not_accepts_iff_all_strings_defective M x (Nat.one_le_pow k 2 (by omega)) hx

/-- **Polynomial AST Size Bound for `nonAcceptRegexWith`:**
AST size is `O(k² · |Σ|⁴ + |x| · |Σ|)`. -/
theorem nonAcceptRegexWith_size_le {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ) :
    (nonAcceptRegexWith chars M x k).size ≤
      (chars.length ^ 3 + 4) * ((k + 2) * (2 * chars.length + 3 + (k + 2)) + 2 * chars.length + 10) +
        (x.length + 2) * (2 * chars.length + 4) + 22 * chars.length + 42 := by
  have h1 := badFormatSqRegex_size_le chars
  have h2 := badStartSqRegex_size_le chars M x k
  have h3 := badAcceptSqRegex_size_le chars M
  have h4 := badWindowSqRegex_size_le chars M k
  have hmono : (k + 1) * (2 * chars.length + 1 + (k + 1)) + 2 * chars.length + 10 ≤
      (k + 2) * (2 * chars.length + 3 + (k + 2)) + 2 * chars.length + 10 := by
    have hmul : (k + 1) * (2 * chars.length + 1 + (k + 1)) ≤
        (k + 2) * (2 * chars.length + 3 + (k + 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmul3 : chars.length ^ 3 *
      ((k + 1) * (2 * chars.length + 1 + (k + 1)) + 2 * chars.length + 10) ≤
      chars.length ^ 3 * ((k + 2) * (2 * chars.length + 3 + (k + 2)) + 2 * chars.length + 10) :=
    Nat.mul_le_mul_left _ hmono
  have hmul4 : 4 * (k + 2) * (2 * chars.length + 3 + (k + 2)) =
      4 * ((k + 2) * (2 * chars.length + 3 + (k + 2))) := by ring
  have hexp : (chars.length ^ 3 + 4) *
      ((k + 2) * (2 * chars.length + 3 + (k + 2)) + 2 * chars.length + 10) =
      chars.length ^ 3 * ((k + 2) * (2 * chars.length + 3 + (k + 2)) + 2 * chars.length + 10) +
      4 * ((k + 2) * (2 * chars.length + 3 + (k + 2))) + 4 * (2 * chars.length + 10) := by ring
  simp only [nonAcceptRegexWith, SqRegex.size]
  omega

/-- **Canonical Meyer–Stockmeyer Non-Accepting-History `SqRegex` Compiler (`nonAcceptRegex`):**
uses the full `Fintype` enumeration of `TapeSym Q Γ`. -/
noncomputable def nonAcceptRegex {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ) :
    SqRegex (TapeSym Q Γ) :=
  nonAcceptRegexWith (Finset.univ : Finset (TapeSym Q Γ)).toList M x k

/-- **Exact Bidirectional Correctness (`ms72_nonAcceptRegex_univ_iff_not_accepts`):**
for any `ExpSpaceTM Q Γ`, input `x`, and exponent `k` with `x.length ≤ 2 ^ k`,
`(nonAcceptRegex M x k).lang = Set.univ ↔ ¬ M.acceptsInSpace x (2 ^ k)`. -/
theorem ms72_nonAcceptRegex_univ_iff_not_accepts {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ)
    (hx : x.length ≤ 2 ^ k) :
    (nonAcceptRegex M x k).lang = Set.univ ↔ ¬ M.acceptsInSpace x (2 ^ k) :=
  nonAcceptRegexWith_univ_iff_not_accepts (fun s => Finset.mem_toList.mpr (Finset.mem_univ s))
    M x k hx

/-- **Polynomial Size Bound for `nonAcceptRegex`:** explicit `O(k² · |Σ|⁴ + |x| · |Σ|)` AST bound
where `|Σ| = 1 + |Γ| * (1 + |Q|)`. -/
theorem ms72_nonAcceptRegex_size_le {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : ExpSpaceTM Q Γ) (x : List Γ) (k : ℕ) :
    let S := Fintype.card (TapeSym Q Γ)
    (nonAcceptRegex M x k).size ≤
      (S ^ 3 + 4) * ((k + 2) * (2 * S + 3 + (k + 2)) + 2 * S + 10) +
        (x.length + 2) * (2 * S + 4) + 22 * S + 42 := by
  have hlen : (Finset.univ : Finset (TapeSym Q Γ)).toList.length = Fintype.card (TapeSym Q Γ) := by
    rw [Finset.length_toList, Finset.card_univ]
  simpa only [nonAcceptRegex, hlen] using
    nonAcceptRegexWith_size_le (Finset.univ : Finset (TapeSym Q Γ)).toList M x k

/-! ## Section 4: Squaring-Free `RegExp` Compiler (`L`-Space `PSPACE` Contrast) -/

/-- Squaring-free prefix-mismatch regex `plainNotStartWithList chars p`. -/
def plainNotStartWithList {α : Type*} [DecidableEq α] (chars : List α) : List α → RegExp α
  | [] => .empty
  | a :: rest =>
      .union (plainAnyOtherChar chars a) (.concat (.char a) (plainNotStartWithList chars rest))

/-- Exact language characterization of `(plainNotStartWithList chars p) · Σ*`. -/
theorem plainNotStartWithList_concat_sigmaStar_lang {α : Type*} [DecidableEq α]
    {chars : List α} (hchars : ∀ a : α, a ∈ chars) (p : List α) (w : List α) :
    w ∈ ((plainNotStartWithList chars p).concat (plainSigmaStar chars)).lang ↔
      ∃ i : ℕ, ∃ hi : i < p.length, ∃ hw : i < w.length, w[i]'hw ≠ p[i]'hi := by
  induction p generalizing w with
  | nil =>
      simp [plainNotStartWithList, RegExp.lang, langConcat]
  | cons a rest ih =>
      simp only [plainNotStartWithList, RegExp.lang, langConcat_union_left, Set.mem_union,
        plainSigmaStar_lang hchars]
      constructor
      · rintro (⟨u, v, hu, _, rfl⟩ | ⟨u, v, ⟨u₁, u₂, hu₁, hu₂, rfl⟩, hv, rfl⟩)
        · rw [plainAnyOtherChar_lang hchars] at hu
          obtain ⟨b, hne, rfl⟩ := hu
          exact ⟨0, by simp, by simp, hne⟩
        · change u₁ ∈ ({[a]} : Set (List α)) at hu₁
          rw [Set.mem_singleton_iff] at hu₁
          subst hu₁
          have hmem :
              u₂ ++ v ∈ ((plainNotStartWithList chars rest).concat (plainSigmaStar chars)).lang :=
            ⟨u₂, v, hu₂, by rw [plainSigmaStar_lang hchars]; trivial, rfl⟩
          obtain ⟨i, hi, hw, hne⟩ := (ih (u₂ ++ v)).mp hmem
          exact ⟨i + 1, by simp; omega, by simp only [List.length_append] at hw; simp; omega,
            by simpa using hne⟩
      · rintro ⟨i, hi, hw, hne⟩
        cases w with
        | nil => simp at hw
        | cons b tl =>
            by_cases hba : b = a
            · subst hba
              cases i with
              | zero => exact absurd rfl hne
              | succ i =>
                  have htail :
                      tl ∈ ((plainNotStartWithList chars rest).concat (plainSigmaStar chars)).lang :=
                    (ih tl).mpr ⟨i, by simp at hi; omega, by simp at hw; omega, by simpa using hne⟩
                  obtain ⟨u₂, v, hu₂, hv, hcat⟩ := htail
                  refine Or.inr ⟨b :: u₂, v, ⟨[b], u₂, rfl, hu₂, rfl⟩, trivial, ?_⟩
                  simpa using congrArg (List.cons b) hcat
            · left
              refine ⟨[b], tl, ?_, trivial, rfl⟩
              rw [plainAnyOtherChar_lang hchars]
              exact ⟨b, hba, rfl⟩

/-- AST size bound for `plainNotStartWithList`. -/
theorem plainNotStartWithList_size_le {α : Type*} [DecidableEq α] (chars : List α) (p : List α) :
    (plainNotStartWithList chars p).size ≤ p.length * (2 * chars.length + 4) + 1 := by
  induction p with
  | nil => simp [plainNotStartWithList, RegExp.size]
  | cons a rest ih =>
      have hoth := plainAnyOtherChar_size_le chars a
      simp only [plainNotStartWithList, RegExp.size, List.length_cons]
      have hmul : (rest.length + 1) * (2 * chars.length + 4) =
          rest.length * (2 * chars.length + 4) + 2 * chars.length + 4 := by ring
      omega

/-- Squaring-free Defect-1 regex. -/
def badFormatPlainRegex {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) : RegExp (TapeSym Q Γ) :=
  .union .eps (.concat (plainSigmaStar chars) (plainAnyOtherChar chars .delim))

/-- Exact language characterization of `badFormatPlainRegex`. -/
theorem badFormatPlainRegex_lang {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {chars : List (TapeSym Q Γ)} (hchars : ∀ s, s ∈ chars) (w : List (TapeSym Q Γ)) :
    w ∈ (badFormatPlainRegex chars).lang ↔ HasBadFormat w := by
  simp only [badFormatPlainRegex, RegExp.lang, Set.mem_union, Set.mem_singleton_iff,
    mem_langConcat, plainSigmaStar_lang hchars, plainAnyOtherChar_lang hchars, Set.mem_univ,
    true_and, Set.mem_ofPred_eq, HasBadFormat]
  constructor
  · rintro (rfl | ⟨u, v, ⟨b, hne, rfl⟩, rfl⟩)
    · exact Or.inl rfl
    · right; simp [hne]
  · rintro (rfl | hlast)
    · exact Or.inl rfl
    · cases w with
      | nil => exact Or.inl rfl
      | cons a tl =>
          right
          have hne : a :: tl ≠ [] := List.cons_ne_nil a tl
          set b := (a :: tl).getLast hne
          have hlast_ne : b ≠ .delim := by
            intro hb; apply hlast
            rw [List.getLast?_eq_some_getLast hne]
            exact congrArg some hb
          exact ⟨(a :: tl).dropLast, [b], ⟨b, hlast_ne, rfl⟩, List.dropLast_append_getLast hne⟩

/-- Squaring-free Defect-2 regex at arbitrary tape length `L`. -/
def badStartPlainRegex {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) :
    RegExp (TapeSym Q Γ) :=
  let hp := headPrefix M x
  let m := L - max 1 x.length
  let tooShort := plainPow (L + 1) (plainOptAnyChar chars)
  let badPref := (plainNotStartWithList chars hp).concat (plainSigmaStar chars)
  let badBlank :=
    if m = 0 then .empty
    else
      .concat (plainPow hp.length (plainAnyChar chars))
        (.concat (plainPow (m - 1) (plainOptAnyChar chars))
          (.concat (plainAnyOtherChar chars (.cell M.blank none)) (plainSigmaStar chars)))
  let badEndDelim :=
    .concat (plainPow (L + 1) (plainAnyChar chars))
      (.concat (plainAnyOtherChar chars .delim) (plainSigmaStar chars))
  .union tooShort (.union badPref (.union badBlank badEndDelim))

/-- Exact language characterization of `badStartPlainRegex` for `0 < L` and `x.length ≤ L`. -/
theorem badStartPlainRegex_lang {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {chars : List (TapeSym Q Γ)} (hchars : ∀ s, s ∈ chars)
    (M : ExpSpaceTM Q Γ) (x : List Γ) {L : ℕ} (hL : 0 < L) (hx : x.length ≤ L)
    (w : List (TapeSym Q Γ)) :
    w ∈ (badStartPlainRegex chars M x L).lang ↔ HasBadStart M x L w := by
  set hp := headPrefix M x
  have hhplen : hp.length = max 1 x.length + 1 := headPrefix_length M x
  set m := L - max 1 x.length
  have hibl : (initBlock M x L).length = L + 2 := initBlock_length M x hL hx
  unfold badStartPlainRegex
  dsimp only
  simp only [RegExp.lang.eq_4, Set.mem_union]
  rw [plainPow_lang, plainOptAnyChar_lang hchars, langPow_len_le_one,
    plainNotStartWithList_concat_sigmaStar_lang hchars]
  simp only [Set.mem_ofPred_eq]
  have hbadBlank_iff :
      w ∈ (if m = 0 then (RegExp.empty : RegExp (TapeSym Q Γ))
        else .concat (plainPow hp.length (plainAnyChar chars))
          (.concat (plainPow (m - 1) (plainOptAnyChar chars))
            (.concat (plainAnyOtherChar chars (.cell M.blank none)) (plainSigmaStar chars)))).lang ↔
        ∃ r : ℕ, r < m ∧ ∃ hw : hp.length + r < w.length,
          w[hp.length + r]'hw ≠ .cell M.blank none := by
    by_cases hm0 : m = 0
    · simp [hm0, RegExp.lang]
    · simp only [hm0, ↓reduceIte, RegExp.lang, mem_langConcat, plainPow_lang,
        plainAnyChar_lang_complete hchars, langPow_len_one,
        plainOptAnyChar_lang hchars, langPow_len_le_one,
        plainAnyOtherChar_lang hchars, plainSigmaStar_lang hchars,
        Set.mem_ofPred_eq, Set.mem_univ, true_and]
      constructor
      · rintro ⟨u, rest, hu, ⟨mid, tail, hmid, ⟨ch, suf, ⟨b, hne, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨mid.length, by omega, by simp [hu], ?_⟩
        rw [list_getElem_mid_char (by omega : u.length + mid.length = hp.length + mid.length)]
        exact hne
      · rintro ⟨r, hrm, hw, hne⟩
        refine ⟨w.take hp.length, w.drop hp.length, by simp [List.length_take]; omega, ?_,
          List.take_append_drop hp.length w⟩
        refine ⟨(w.drop hp.length).take r, (w.drop hp.length).drop r,
          by simp [List.length_take]; omega, ?_, List.take_append_drop r _⟩
        refine ⟨[w[hp.length + r]'hw], w.drop (hp.length + r + 1), ⟨w[hp.length + r]'hw, hne, rfl⟩,
          ?_⟩
        rw [List.drop_drop, List.singleton_append]
        exact List.getElem_cons_drop hw
  have hbadEnd_iff :
      w ∈ (RegExp.concat (plainPow (L + 1) (plainAnyChar chars))
        (RegExp.concat (plainAnyOtherChar chars .delim) (plainSigmaStar chars))).lang ↔
        ∃ hw : L + 1 < w.length, w[L + 1]'hw ≠ .delim := by
    simp only [RegExp.lang, mem_langConcat, plainPow_lang, plainAnyChar_lang_complete hchars,
      langPow_len_one, plainAnyOtherChar_lang hchars, plainSigmaStar_lang hchars,
      Set.mem_ofPred_eq, Set.mem_univ, true_and]
    constructor
    · rintro ⟨u, rest, hu, ⟨ch, suf, ⟨b, hne, rfl⟩, rfl⟩, rfl⟩
      refine ⟨by simp [hu], ?_⟩
      rw [List.getElem_append_right (by omega)]
      simp [hu, hne]
    · rintro ⟨hw, hne⟩
      refine ⟨w.take (L + 1), w.drop (L + 1), by simp [List.length_take]; omega, ?_,
        List.take_append_drop (L + 1) w⟩
      refine ⟨[w[L + 1]'hw], w.drop (L + 2), ⟨w[L + 1]'hw, hne, rfl⟩, ?_⟩
      rw [List.singleton_append]
      exact List.getElem_cons_drop hw
  rw [hbadBlank_iff, hbadEnd_iff]
  unfold HasBadStart
  constructor
  · rintro (hshort | ⟨i, hi, hw, hne⟩ | ⟨r, hrm, hw, hne⟩ | ⟨hw, hne⟩) hpref
    · have hle := hpref.length_le; omega
    · obtain ⟨suf, rfl⟩ := hpref
      apply hne
      have hi' : i < (initBlock M x L).length := by
        rw [initBlock_length M x hL hx]; have := headPrefix_length M x; omega
      rw [List.getElem_append_left hi']
      exact initBlock_getElem_headPrefix M x hL hx hi
    · obtain ⟨suf, rfl⟩ := hpref
      apply hne
      have hi' : hp.length + r < (initBlock M x L).length := by omega
      rw [List.getElem_append_left hi']
      exact initBlock_getElem_blank M x hL hx hrm
    · obtain ⟨suf, rfl⟩ := hpref
      apply hne
      have hi' : L + 1 < (initBlock M x L).length := by omega
      rw [List.getElem_append_left hi']
      exact initBlock_getElem_delim M x hL hx
  · intro hnotpref
    by_cases hlen : w.length ≤ L + 1
    · exact Or.inl hlen
    · right
      have hge : (initBlock M x L).length ≤ w.length := by omega
      have hex_diff : ∃ j : ℕ, ∃ hj : j < L + 2,
          w[j]'(by omega) ≠ (initBlock M x L)[j]'(by omega) := by
        by_contra hall
        push Not at hall
        apply hnotpref
        rw [List.prefix_iff_eq_take]
        apply List.ext_getElem
        · simp [List.length_take, Nat.min_eq_left hge]
        · intro j hj1 hj2
          rw [List.getElem_take]
          exact (hall j (by omega)).symm
      obtain ⟨j, hj, hdiff⟩ := hex_diff
      by_cases hj1 : j < hp.length
      · left
        rw [initBlock_getElem_headPrefix M x hL hx hj1] at hdiff
        exact ⟨j, hj1, by omega, hdiff⟩
      · by_cases hj2 : j < L + 1
        · right; left
          let r := j - hp.length
          have hrm : r < m := by omega
          have hjeq : hp.length + r = j := by omega
          have hget : (initBlock M x L)[j]'(by omega) = .cell M.blank none := by
            have := initBlock_getElem_blank M x hL hx hrm
            simpa [hp, hjeq] using this
          rw [hget] at hdiff
          refine ⟨r, hrm, by omega, ?_⟩
          simpa [hjeq] using hdiff
        · right; right
          have hjeq : j = L + 1 := by omega
          subst hjeq
          rw [initBlock_getElem_delim M x hL hx] at hdiff
          exact ⟨by omega, hdiff⟩

/-- Squaring-free Defect-3 regex. -/
def badAcceptPlainRegex {Q Γ : Type} [DecidableEq Q]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) : RegExp (TapeSym Q Γ) :=
  .star (plainAnyChar (chars.filter (fun s => !isAcceptSym M.qAccept s)))

/-- Exact language characterization of `badAcceptPlainRegex`. -/
theorem badAcceptPlainRegex_lang {Q Γ : Type} [DecidableEq Q]
    {chars : List (TapeSym Q Γ)} (hchars : ∀ s, s ∈ chars)
    (M : ExpSpaceTM Q Γ) (w : List (TapeSym Q Γ)) :
    w ∈ (badAcceptPlainRegex chars M).lang ↔ HasBadAccept M w := by
  unfold badAcceptPlainRegex HasBadAccept
  simp only [RegExp.lang]
  have hset : (plainAnyChar (chars.filter (fun s => !isAcceptSym M.qAccept s))).lang =
      { u | ∃ a, isAcceptSym M.qAccept a = false ∧ u = [a] } := by
    rw [plainAnyChar_lang]
    ext u
    simp only [List.mem_filter, Bool.not_eq_true', Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ⟨_, hfa⟩, rfl⟩; exact ⟨a, hfa, rfl⟩
    · rintro ⟨a, hfa, rfl⟩; exact ⟨a, ⟨hchars a, hfa⟩, rfl⟩
  rw [hset, langStar_pred_char]
  rfl

/-- Single squaring-free bad-window regex at tape length `L`. -/
def windowMismatchPlain {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (L : ℕ)
    (t : TapeSym Q Γ × TapeSym Q Γ × TapeSym Q Γ) : RegExp (TapeSym Q Γ) :=
  let (a₁, a₂, a₃) := t
  let gap := plainPow (L - 1) (plainAnyChar chars)
  .concat (.char a₁)
    (.concat (.char a₂)
      (.concat (.char a₃)
        (.concat gap (plainAnyOtherChar chars (M.localNext a₁ a₂ a₃)))))

/-- Squaring-free Defect-4 regex at tape length `L`. -/
def badWindowPlainRegex {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (L : ℕ) :
    RegExp (TapeSym Q Γ) :=
  .concat (plainSigmaStar chars)
    (.concat (plainUnionList ((allTriples chars).map (windowMismatchPlain chars M L)))
      (plainSigmaStar chars))

/-- Exact language characterization of `badWindowPlainRegex` for `L ≥ 1`. -/
theorem badWindowPlainRegex_lang {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {chars : List (TapeSym Q Γ)} (hchars : ∀ s, s ∈ chars)
    (M : ExpSpaceTM Q Γ) {L : ℕ} (hL : 0 < L) (w : List (TapeSym Q Γ)) :
    w ∈ (badWindowPlainRegex chars M L).lang ↔ HasBadWindow M L w := by
  simp only [badWindowPlainRegex, RegExp.lang, mem_langConcat, plainSigmaStar_lang hchars,
    Set.mem_univ, true_and, mem_plainUnionList_lang, List.mem_map]
  constructor
  · rintro ⟨u, rest, ⟨body, v, ⟨_, ⟨⟨a₁, a₂, a₃⟩, _, rfl⟩, hbody⟩, rfl⟩, rfl⟩
    simp only [windowMismatchPlain, RegExp.lang, mem_langConcat, Set.mem_singleton_iff,
      plainPow_lang, plainAnyChar_lang_complete hchars, langPow_len_one,
      plainAnyOtherChar_lang hchars, Set.mem_ofPred_eq] at hbody
    obtain ⟨c₁, r₁, rfl, ⟨c₂, r₂, rfl, ⟨c₃, r₃, rfl, ⟨mid, ch, hmid, ⟨b, hne, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hbody
    obtain ⟨hhi, hg0, hg1, hg2, hgb⟩ :=
      window_extract_getElem (u := u) (mid := mid) (v := v) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
        (b := b) hL hmid
    refine ⟨u.length + 1, by omega, hhi, ?_⟩
    rw [hg0, hg1, hg2, hgb]
    exact hne
  · rintro ⟨p, hp1, hhi, hne⟩
    let u := w.take (p - 1)
    let a₁ := w[p - 1]'(by omega)
    let a₂ := w[p]'(by omega)
    let a₃ := w[p + 1]'(by omega)
    let mid := (w.drop (p + 2)).take (L - 1)
    let b := w[p + (L + 1)]'hhi
    let v := w.drop (p + (L + 1) + 1)
    have hmid_len : mid.length = L - 1 := by
      simp [mid, List.length_take, List.length_drop]; omega
    have hsplit : u ++ (([a₁] ++ ([a₂] ++ ([a₃] ++ (mid ++ [b])))) ++ v) = w :=
      window_split_eq w hL hp1 hhi
    refine ⟨u, ([a₁] ++ ([a₂] ++ ([a₃] ++ (mid ++ [b])))) ++ v, ?_, hsplit⟩
    refine ⟨[a₁] ++ ([a₂] ++ ([a₃] ++ (mid ++ [b]))), v, ?_, rfl⟩
    refine ⟨windowMismatchPlain chars M L (a₁, a₂, a₃),
      ⟨(a₁, a₂, a₃), mem_allTriples hchars a₁ a₂ a₃, rfl⟩, ?_⟩
    simp only [windowMismatchPlain, RegExp.lang, mem_langConcat, Set.mem_singleton_iff,
      plainPow_lang, plainAnyChar_lang_complete hchars, langPow_len_one,
      plainAnyOtherChar_lang hchars, Set.mem_ofPred_eq]
    exact ⟨[a₁], [a₂] ++ ([a₃] ++ (mid ++ [b])), rfl,
      ⟨[a₂], [a₃] ++ (mid ++ [b]), rfl,
        ⟨[a₃], mid ++ [b], rfl, ⟨mid, [b], hmid_len, ⟨b, hne, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- Squaring-free non-accepting-history `RegExp` compiler for tape length `L`. -/
def nonAcceptPlainRegexWith {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (chars : List (TapeSym Q Γ)) (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) :
    RegExp (TapeSym Q Γ) :=
  .union (badFormatPlainRegex chars)
    (.union (badStartPlainRegex chars M x L)
      (.union (badAcceptPlainRegex chars M) (badWindowPlainRegex chars M L)))

/-- Canonical squaring-free non-accepting-history `RegExp` compiler over `Fintype`. -/
noncomputable def nonAcceptPlainRegex {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : ExpSpaceTM Q Γ) (x : List Γ) (L : ℕ) :
    RegExp (TapeSym Q Γ) :=
  nonAcceptPlainRegexWith (Finset.univ : Finset (TapeSym Q Γ)).toList M x L

/-- **Exact Bidirectional Correctness for `nonAcceptPlainRegex`:**
`(nonAcceptPlainRegex M x L).lang = Set.univ ↔ ¬ M.acceptsInSpace x L`. -/
theorem ms72_nonAcceptPlainRegex_univ_iff_not_accepts {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : ExpSpaceTM Q Γ) (x : List Γ) {L : ℕ}
    (hL : 0 < L) (hx : x.length ≤ L) :
    (nonAcceptPlainRegex M x L).lang = Set.univ ↔ ¬ M.acceptsInSpace x L := by
  have hchars : ∀ s : TapeSym Q Γ, s ∈ (Finset.univ : Finset (TapeSym Q Γ)).toList :=
    fun s => Finset.mem_toList.mpr (Finset.mem_univ s)
  have hlang : (nonAcceptPlainRegex M x L).lang = { w | HasDefect M x L w } := by
    ext w
    simp only [nonAcceptPlainRegex, nonAcceptPlainRegexWith, RegExp.lang, Set.mem_union,
      Set.mem_ofPred_eq, badFormatPlainRegex_lang hchars,
      badStartPlainRegex_lang hchars M x hL hx, badAcceptPlainRegex_lang hchars,
      badWindowPlainRegex_lang hchars M hL, HasDefect]
  rw [hlang, Set.eq_univ_iff_forall]
  exact ms72_not_accepts_iff_all_strings_defective M x hL hx

/-- **Linear-in-`L` AST Size Bound for `nonAcceptPlainRegex`:**
without squaring, the exact same 3-cell-window compiler has size `O(L · |Σ|⁴)` (polynomial in
`L`, hence polynomial in `n` for `L = p(n)` in `PSPACE`). -/
theorem ms72_nonAcceptPlainRegex_size_le {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : ExpSpaceTM Q Γ) (x : List Γ) {L : ℕ}
    (hL : 0 < L) (hx : x.length ≤ L) :
    let S := Fintype.card (TapeSym Q Γ)
    (nonAcceptPlainRegex M x L).size ≤
      (S ^ 3 + 5) * ((L + 1) * (2 * S + 4) + 2 * S + 10) + 22 * S + 42 := by
  let chars := (Finset.univ : Finset (TapeSym Q Γ)).toList
  have hlen : chars.length = Fintype.card (TapeSym Q Γ) := by
    simp [chars]
  have h1 : (badFormatPlainRegex chars).size ≤ 4 * chars.length + 6 := by
    have ha := plainSigmaStar_size_le chars
    have hb := plainAnyOtherChar_size_le chars .delim
    simp only [badFormatPlainRegex, RegExp.size]; omega
  have h2 : (badStartPlainRegex chars M x L).size ≤
      5 * ((L + 1) * (2 * chars.length + 4)) + 12 * chars.length + 26 := by
    have ha := plainOptAnyChar_size_le chars
    have hb := plainAnyChar_size_le chars
    have hc := plainSigmaStar_size_le chars
    have hd := plainAnyOtherChar_size_le chars (.cell M.blank none)
    have he := plainAnyOtherChar_size_le chars .delim
    have hf := plainNotStartWithList_size_le chars (headPrefix M x)
    have hhplen : (headPrefix M x).length ≤ L + 1 := by rw [headPrefix_length]; omega
    have hml : L - max 1 x.length - 1 ≤ L + 1 := by omega
    have hp1 : (plainPow (L + 1) (plainOptAnyChar chars)).size ≤
        (L + 1) * (2 * chars.length + 4) + 1 := by
      rw [plainPow_size]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
    have hp2 : (plainNotStartWithList chars (headPrefix M x)).size ≤
        (L + 1) * (2 * chars.length + 4) + 1 :=
      le_trans hf (Nat.add_le_add_right (Nat.mul_le_mul_right _ hhplen) 1)
    have hp3 : (plainPow (headPrefix M x).length (plainAnyChar chars)).size ≤
        (L + 1) * (2 * chars.length + 4) + 1 := by
      rw [plainPow_size]; exact Nat.add_le_add_right (Nat.mul_le_mul hhplen (by omega)) 1
    have hp4 : (plainPow (L - max 1 x.length - 1) (plainOptAnyChar chars)).size ≤
        (L + 1) * (2 * chars.length + 4) + 1 := by
      rw [plainPow_size]; exact Nat.add_le_add_right (Nat.mul_le_mul hml (by omega)) 1
    have hp5 : (plainPow (L + 1) (plainAnyChar chars)).size ≤
        (L + 1) * (2 * chars.length + 4) + 1 := by
      rw [plainPow_size]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
    unfold badStartPlainRegex
    dsimp only
    split_ifs <;> simp only [RegExp.size] <;> omega
  have h3 : (badAcceptPlainRegex chars M).size ≤ 2 * chars.length + 2 := by
    have ha := plainAnyChar_size_le (chars.filter (fun s => !isAcceptSym M.qAccept s))
    have hb : (chars.filter (fun s => !isAcceptSym M.qAccept s)).length ≤ chars.length :=
      List.length_filter_le _ _
    simp only [badAcceptPlainRegex, RegExp.size]; omega
  have h4 : (badWindowPlainRegex chars M L).size ≤
      chars.length ^ 3 * ((L + 1) * (2 * chars.length + 4) + 2 * chars.length + 10) +
        4 * chars.length + 7 := by
    have hB : ∀ e ∈ (allTriples chars).map (windowMismatchPlain chars M L),
        e.size ≤ (L + 1) * (2 * chars.length + 4) + 2 * chars.length + 9 := by
      intro e he
      simp only [List.mem_map] at he
      obtain ⟨⟨a₁, a₂, a₃⟩, _, rfl⟩ := he
      have hb := plainAnyChar_size_le chars
      have hoth := plainAnyOtherChar_size_le chars (M.localNext a₁ a₂ a₃)
      have hgap : (plainPow (L - 1) (plainAnyChar chars)).size ≤
          (L + 1) * (2 * chars.length + 4) + 1 := by
        rw [plainPow_size]; exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
      simp only [windowMismatchPlain, RegExp.size]
      omega
    have hunion := plainUnionList_size_le hB
    rw [List.length_map, length_allTriples] at hunion
    have hsig := plainSigmaStar_size_le chars
    simp only [badWindowPlainRegex, RegExp.size]
    have hring : (L + 1) * (2 * chars.length + 4) + 2 * chars.length + 9 + 1 =
        (L + 1) * (2 * chars.length + 4) + 2 * chars.length + 10 := by ring
    rw [hring] at hunion
    omega
  change (nonAcceptPlainRegexWith chars M x L).size ≤ _
  have hexp : (chars.length ^ 3 + 5) * ((L + 1) * (2 * chars.length + 4) + 2 * chars.length + 10) =
      chars.length ^ 3 * ((L + 1) * (2 * chars.length + 4) + 2 * chars.length + 10) +
      5 * ((L + 1) * (2 * chars.length + 4)) + 5 * (2 * chars.length + 10) := by ring
  simp only [nonAcceptPlainRegexWith, RegExp.size]
  rw [← hlen]
  omega

end PNP.MS72ExpSpaceTableauEncodingCore
