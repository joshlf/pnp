/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import PNP.Greib73HardestCFLConstructionCore

/-!
# Greibach's Universal Completeness Theorem, Complexity Collapses, and Sharpness

This module establishes the three flagship theorems of Sheila A. Greibach, *The Hardest
Context-Free Language*, SIAM Journal on Computing 2(4):304–310 (1973),
`doi:10.1137/0202025`:

1. **Flagship Theorem 1 (`greib73_hardest_cfl_theorem`):**
   There exists a single fixed context-free language `hardestCFL` (`L₀`) over the 6-symbol
   alphabet `G73Sym` — and its binary-encoded counterpart `hardestCFLBin` over `Bool` — such
   that for EVERY context-free language `L` over any alphabet `T`, there is an explicit
   non-erasing homomorphism `h` satisfying `L \ {[]} = h⁻¹(L₀)` (and `L = h⁻¹(L₀ ∪ {ε})`
   whenever `[] ∈ L`), plus a fixed-width padded variant for constant-factor circuit reductions.
2. **Flagship Theorem 2 (`greib73_complexity_collapse_corollaries`):**
   Using the concrete off-line read-only-input Turing machine model (`HomTM`) and concrete
   Boolean circuit model (`BoolCircuit`), any time/space bound for `L₀` transfers to every
   context-free language up to a constant input-length factor `c`, yielding exact equivalences
   `CFL ⊆ L ↔ L₀ ∈ L`, `CFL ⊆ DTIME(O(n)) ↔ L₀ ∈ DTIME(O(n))`, `CFL ⊆ P ↔ L₀ ∈ P`, and
   `CFL_bin ⊆ NC ↔ L₀_bin ∈ NC`.
3. **Flagship Theorem 3 (`greib73_sharpness_and_concrete_witnesses`):**
   - `hardestCFL` and `hardestCFLBin` are unconditionally non-regular (`hardestCFL_not_regular`).
   - Unlike `hardestCFL`, `Dyck₂` is NOT universal under inverse homomorphism alone
     (`dyck2_not_invHom_universal`), quantifying why Chomsky–Schützenberger requires regular
     intersection while Greibach's `L₀` does not.
   - Kernel-verified concrete witnesses on `{ aⁿ bⁿ | n ≥ 1 }` (`ab`, `aabb`, `¬ aab`, `¬ abab`)
     compiled through `compileGNFToHom` and checked directly in the Lean kernel.
-/

namespace PNP.Greib73UniversalCompletenessTheorem

open PNP.Greib73BinaryDyckAndGNFCore
open PNP.Greib73HardestCFLConstructionCore

/-! ## Section 1: Flagship Theorem 1 — Greibach's Hardest Context-Free Language Theorem -/

/-- Non-erasingness of `compileGNFToHom G`. -/
theorem compileGNFToHom_nonErasing {k : Nat} {T : Type} [DecidableEq T]
    (G : GNFGrammar (Fin k) T) : NonErasing (compileGNFToHom G) := by
  intro a
  simp [compileGNFToHom]

/-- Non-erasingness of the composed binary homomorphism `compHom binEncodeSym (compileGNFToHom G)`. -/
theorem compileGNFToBinHom_nonErasing {k : Nat} {T : Type} [DecidableEq T]
    (G : GNFGrammar (Fin k) T) :
    NonErasing (compHom binEncodeSym (compileGNFToHom G)) := by
  intro a
  have h1 : 0 < (compileGNFToHom G a).length := compileGNFToHom_nonErasing G a
  change 0 < (binEncodeWord (compileGNFToHom G a)).length
  rw [binEncodeWord_length]
  omega

/-- Non-erasingness of the fixed-width padded compiler `compileGNFToFixedHom G`. -/
theorem compileGNFToFixedHom_nonErasing {k : Nat} {T : Type} [Fintype T] [DecidableEq T]
    (G : GNFGrammar (Fin k) T) : NonErasing (compileGNFToFixedHom G) := by
  intro a
  rw [compileGNFToFixedHom_length]
  exact homScale_pos _

/-- Non-erasingness of the fixed-width binary compiler `compileGNFToFixedBinHom G`. -/
theorem compileGNFToFixedBinHom_nonErasing {k : Nat} {T : Type} [Fintype T] [DecidableEq T]
    (G : GNFGrammar (Fin k) T) : NonErasing (compileGNFToFixedBinHom G) := by
  intro a
  rw [compileGNFToFixedBinHom_length]
  have := homScale_pos (compileGNFToHom G)
  omega

/-- **Flagship Theorem 1 (`greib73_hardest_cfl_theorem` — Greibach 1973, Main Theorem):**
    The fixed languages `hardestCFL` (over 6 symbols), `hardestCFLWithEps`, `hardestCFLBin`
    (over `{false, true}`), and `hardestCFLBinWithEps` are all context-free, and for EVERY
    context-free language `L` over any alphabet `T` (`[DecidableEq T]`):
    1. There exists a non-erasing homomorphism `h : T → List G73Sym` with
       `L \ {[]} = invHom h hardestCFL`, and when `L []`, `L = invHom h hardestCFLWithEps`.
    2. There exists a non-erasing binary homomorphism `hBin : T → List Bool` with
       `L \ {[]} = invHom hBin hardestCFLBin`, and when `L []`, `L = invHom hBin hardestCFLBinWithEps`. -/
theorem greib73_hardest_cfl_theorem :
    IsCFL hardestCFL ∧
    IsCFL hardestCFLWithEps ∧
    IsCFL hardestCFLBin ∧
    IsCFL hardestCFLBinWithEps ∧
    (∀ {T : Type} [DecidableEq T] (L : List T → Prop), IsCFL L →
      ∃ (h : T → List G73Sym), NonErasing h ∧
        (∀ w, (L w ∧ w ≠ []) ↔ invHom h hardestCFL w) ∧
        (L [] → ∀ w, L w ↔ invHom h hardestCFLWithEps w)) ∧
    (∀ {T : Type} [DecidableEq T] (L : List T → Prop), IsCFL L →
      ∃ (hBin : T → List Bool), NonErasing hBin ∧
        (∀ w, (L w ∧ w ≠ []) ↔ invHom hBin hardestCFLBin w) ∧
        (L [] → ∀ w, L w ↔ invHom hBin hardestCFLBinWithEps w)) := by
  refine ⟨greib73_hardestCFL_isCFL, greib73_hardestCFLWithEps_isCFL,
    greib73_hardestCFLBin_isCFL, greib73_hardestCFLBinWithEps_isCFL, ?_, ?_⟩
  · intro T _ L hL
    obtain ⟨k, G, _, hG⟩ := toGNF_nonempty hL
    refine ⟨compileGNFToHom G, compileGNFToHom_nonErasing G, ?_, ?_⟩
    · intro w
      rw [← hG w]
      exact greib73_mem_gnf_iff_hom_mem_hardestCFL G w
    · intro hnil w
      simp only [invHom, hardestCFLWithEps, homWord_compileGNFToHom_eq_nil_iff]
      rw [← greib73_mem_gnf_iff_hom_mem_hardestCFL G w, hG w]
      by_cases hw : w = []
      · subst hw; simp [hnil]
      · simp [hw]
  · intro T _ L hL
    obtain ⟨k, G, _, hG⟩ := toGNF_nonempty hL
    let hBin := compHom binEncodeSym (compileGNFToHom G)
    refine ⟨hBin, compileGNFToBinHom_nonErasing G, ?_, ?_⟩
    · intro w
      rw [← hG w]
      exact greib73_mem_gnf_iff_hom_mem_hardestCFLBin G w
    · intro hnil w
      simp only [invHom, hBin, homWord_comp]
      change L w ↔ hardestCFLBinWithEps (binEncodeWord (homWord (compileGNFToHom G) w))
      rw [← hardestCFLWithEps_iff_binEncodeWord]
      simp only [hardestCFLWithEps, homWord_compileGNFToHom_eq_nil_iff]
      rw [← greib73_mem_gnf_iff_hom_mem_hardestCFL G w, hG w]
      by_cases hw : w = []
      · subst hw; simp [hnil]
      · simp [hw]

/-- Fixed-width binary completeness theorem: for every CFL `L` over a finite alphabet `T`,
    there exists a positive width `c ≥ 1` and a fixed-width binary homomorphism `hBin : T → List Bool`
    (`∀ a, (hBin a).length = c`) with `L \ {[]} = invHom hBin hardestCFLBin`. -/
theorem greib73_hardest_cfl_fixed_width {T : Type} [Fintype T] [DecidableEq T]
    {L : List T → Prop} (hL : IsCFL L) :
    ∃ (c : Nat) (hBin : T → List Bool),
      1 ≤ c ∧ (∀ a, (hBin a).length = c) ∧
      (∀ w, (L w ∧ w ≠ []) ↔ invHom hBin hardestCFLBin w) := by
  obtain ⟨k, G, _, hG⟩ := toGNF_nonempty hL
  refine ⟨3 * homScale (compileGNFToHom G), compileGNFToFixedBinHom G, ?_,
    compileGNFToFixedBinHom_length G, fun w => ?_⟩
  · have := homScale_pos (compileGNFToHom G); omega
  · rw [← hG w]
    exact greib73_mem_gnf_iff_fixedBinHom_mem_hardestCFLBin G w

/-! ## Section 2: Concrete Empty-Word Toggling & Complexity Collapse Corollaries -/

/-- Finite-control wrapper states for toggling acceptance of the empty word `[]` on a `HomTM`. -/
inductive EmptyToggleState (Q : Type) where
  -- Initial state at `inPos = 0`: step right to inspect `inPos = 1`.
  | checkStart
  -- At `inPos = 1`: if `.rightEnd` then input is `[]`; else step left back to `0`.
  | checkRight
  -- Dedicated halting state for the empty word `[]`.
  | haltEmpty
  -- Wrapped execution of the underlying machine `M`.
  | run (q : Q)
  deriving DecidableEq

/-- Equivalence witnessing finiteness of `EmptyToggleState Q`. -/
def emptyToggleEquiv (Q : Type) : EmptyToggleState Q ≃ Fin 3 ⊕ Q where
  toFun
    | .checkStart => .inl 0
    | .checkRight => .inl 1
    | .haltEmpty => .inl 2
    | .run q => .inr q
  invFun
    | .inl ⟨0, _⟩ => .checkStart
    | .inl ⟨1, _⟩ => .checkRight
    | .inl ⟨2, _⟩ => .haltEmpty
    | .inr q => .run q
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | q
    · match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    · rfl

instance emptyToggleFintype {Q : Type} [Fintype Q] : Fintype (EmptyToggleState Q) :=
  Fintype.ofEquiv _ (emptyToggleEquiv Q).symm

/-- Concrete `HomTM` wrapper deciding `fun w => if w = [] then epsBit = true else L w` from a
    machine `M` deciding `L`, adding strictly 2 transitions and 0 work-tape cells. -/
def toggleEmptyTM {T Q Γ : Type} (M : HomTM T Q Γ) (epsBit : Bool) :
    HomTM T (EmptyToggleState Q) Γ where
  start := .checkStart
  blank := M.blank
  halt
    | .checkStart => false
    | .checkRight => false
    | .haltEmpty => true
    | .run q => M.halt q
  accept
    | .haltEmpty => epsBit
    | .run q => M.accept q
    | _ => false
  delta s inSym g :=
    match s with
    | .checkStart => (.checkRight, g, .right, .stay)
    | .checkRight =>
      match inSym with
      | .rightEnd => (.haltEmpty, g, .stay, .stay)
      | _ => (.run M.start, g, .left, .stay)
    | .haltEmpty => (.haltEmpty, g, .stay, .stay)
    | .run q =>
      let (q', g', dIn, dW) := M.delta q inSym g
      (.run q', g', dIn, dW)

/-- On any nonempty input `w ≠ []`, `toggleEmptyTM M epsBit` reaches `M.initCfg` at step `2`
    and then simulates `M` in lockstep. -/
theorem toggleEmptyTM_run_ne_nil {T Q Γ : Type} (M : HomTM T Q Γ) (epsBit : Bool)
    {w : List T} (hw : w ≠ []) (t : Nat) :
    (toggleEmptyTM M epsBit).run w (t + 2) =
      { (M.run w t) with state := .run (M.run w t).state } := by
  induction t with
  | zero =>
    cases w with
    | nil => exact (hw rfl).elim
    | cons a rest =>
      have hmin : min 1 (rest.length + 2) = 1 := by omega
      dsimp only [HomTM.run, HomTM.step, HomTM.initCfg, toggleEmptyTM, readInput, moveClamped]
      simp only [List.length_cons, hmin, List.getElem?_cons_zero, Bool.false_eq_true, ite_false]
      congr 1
      funext i
      by_cases h : i = 0 <;> simp [h]
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, HomTM.run, ih, HomTM.step, HomTM.run, HomTM.step]
    change (if M.halt (M.run w t).state then _ else _) = _
    split_ifs with hh
    · rfl
    · rfl

/-- `toggleEmptyTM M epsBit` decides `L'` agreeing with `L` on nonempty words and taking value
    `epsBit` on `[]`, in time `T(n) + 2` and identical work space `S(n)`. -/
theorem toggleEmptyTM_decidesWithin {T Q Γ : Type} {M : HomTM T Q Γ}
    {L L' : List T → Prop} {Tbound Sbound : Nat → Nat} (epsBit : Bool)
    (heps : epsBit = true ↔ L' [])
    (hne : ∀ w, w ≠ [] → (L w ↔ L' w))
    (hM : M.DecidesWithin L Tbound Sbound) :
    (toggleEmptyTM M epsBit).DecidesWithin L' (fun n => Tbound n + 2) Sbound := by
  intro w
  cases w with
  | nil =>
    refine ⟨2, Nat.le_add_left 2 _, rfl, ?_, heps⟩
    intro j hj
    cases j with
    | zero => simp [HomTM.run, HomTM.initCfg, toggleEmptyTM]
    | succ j1 =>
      cases j1 with
      | zero => simp [HomTM.run, HomTM.step, HomTM.initCfg, toggleEmptyTM]
      | succ j2 =>
        cases j2 with
        | zero =>
          simp [HomTM.run, HomTM.step, HomTM.initCfg, toggleEmptyTM, readInput, moveClamped]
        | succ _ => omega
  | cons a rest =>
    have hw : a :: rest ≠ [] := List.cons_ne_nil _ _
    obtain ⟨t, ht, hhalt, hsp, hacc⟩ := hM (a :: rest)
    refine ⟨t + 2, Nat.add_le_add_right ht 2, ?_, ?_, ?_⟩
    · rw [toggleEmptyTM_run_ne_nil M epsBit hw t]
      exact hhalt
    · intro j hj
      cases j with
      | zero => simp [HomTM.run, HomTM.initCfg, toggleEmptyTM]
      | succ j' =>
        cases j' with
        | zero => simp [HomTM.run, HomTM.step, HomTM.initCfg, toggleEmptyTM]
        | succ k =>
          rw [toggleEmptyTM_run_ne_nil M epsBit hw k]
          exact hsp k (by omega)
    · rw [toggleEmptyTM_run_ne_nil M epsBit hw t]
      exact hacc.trans (hne (a :: rest) hw)

/-- Patching membership of the empty word preserves `InTMTimeSpace` with `+ 2` time and `0` space. -/
theorem inTMTimeSpace_patch_nil {T : Type} {L L' : List T → Prop} {Tbound Sbound : Nat → Nat}
    (hne : ∀ w, w ≠ [] → (L w ↔ L' w))
    (hL : InTMTimeSpace L Tbound Sbound) :
    InTMTimeSpace L' (fun n => Tbound n + 2) Sbound := by
  classical
  rcases hL with ⟨q, g, M, hM⟩
  let epsBit : Bool := decide (L' [])
  have heps : epsBit = true ↔ L' [] := decide_eq_true_iff
  let Q' := EmptyToggleState (Fin q)
  let e : Q' ≃ Fin (Fintype.card Q') := Fintype.equivFin Q'
  exact ⟨Fintype.card Q', g, (toggleEmptyTM M epsBit).reindexState e,
    homTM_decidesWithin_reindexState e (toggleEmptyTM_decidesWithin epsBit heps hne hM)⟩

/-- Patching membership of the empty word preserves `InCircuitNC` with zero overhead. -/
theorem inCircuitNC_patch_nil {L L' : List Bool → Prop}
    (hne : ∀ w, w ≠ [] → (L w ↔ L' w))
    (hNC : InCircuitNC L) : InCircuitNC L' := by
  classical
  rcases hNC with ⟨d, k, C, F, hcorr, hdepth, hsize⟩
  let epsBit : Bool := decide (L' [])
  let F' : ∀ n : Nat, BoolCircuit n
    | 0 => .const epsBit
    | n + 1 => F (n + 1)
  refine ⟨d, k, max 1 C, F', ?_, ?_, ?_⟩
  · intro w
    cases w with
    | nil =>
      change decide (L' []) = true ↔ L' []
      exact decide_eq_true_iff
    | cons b rest =>
      exact (hcorr (b :: rest)).trans (hne (b :: rest) (List.cons_ne_nil _ _))
  · intro n
    cases n with
    | zero => simp [F', BoolCircuit.depth]
    | succ m =>
      have h1 := hdepth (m + 1)
      have hC : C ≤ max 1 C := Nat.le_max_right 1 C
      exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hC) hC)
  · intro n
    cases n with
    | zero =>
      simp only [F', BoolCircuit.size, Nat.zero_add, one_pow, mul_one]
      have : 1 ≤ max 1 C := Nat.le_max_left 1 C
      omega
    | succ m =>
      have h1 := hsize (m + 1)
      have hC : C ≤ max 1 C := Nat.le_max_right 1 C
      exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hC) hC)

/-- **Universal Time/Space Transfer (`greib73_hardest_cfl_universal_bound`):**
    If `hardestCFL` is decided by a concrete off-line Turing machine in monotone time `Tbound`
    and work space `Sbound`, then EVERY context-free language `L` over any finite alphabet `T`
    is decided in time `Tbound (c · n) + 2` and work space `Sbound (c · n)` for a constant
    `c ≥ 1` depending only on `L`. -/
theorem greib73_hardest_cfl_universal_bound {Tbound Sbound : Nat → Nat}
    (hT : Monotone Tbound) (hS : Monotone Sbound)
    (hL0 : InTMTimeSpace hardestCFL Tbound Sbound)
    {T : Type} [Fintype T] [DecidableEq T] {L : List T → Prop} (hL : IsCFL L) :
    ∃ c : Nat, 1 ≤ c ∧
      InTMTimeSpace L (fun n => Tbound (c * n) + 2) (fun n => Sbound (c * n)) := by
  obtain ⟨_, _, _, _, hMain, _⟩ := greib73_hardest_cfl_theorem
  obtain ⟨h, hne, hiff, _⟩ := hMain L hL
  have hpull := invHom_preserves_time_space hne hT hS hL0
  refine ⟨homScale h, homScale_pos h, ?_⟩
  exact inTMTimeSpace_patch_nil (fun w hw => by
    rw [← hiff w]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hw⟩⟩) hpull

/-- **Log-Space Collapse (`greib73_cfl_in_L_iff_L0_in_L`):**
    Every context-free language over a finite alphabet lies in machine-grounded `L` iff
    `hardestCFL` (equivalently `hardestCFLBin`) lies in `L`. -/
theorem greib73_cfl_in_L_iff_L0_in_L :
    (∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMLogSpace L) ↔
      InTMLogSpace hardestCFL := by
  constructor
  · intro hall
    exact hall hardestCFL greib73_hardestCFL_isCFL
  · intro hL0 T _ _ L hL
    obtain ⟨_, _, _, _, hMain, _⟩ := greib73_hardest_cfl_theorem
    obtain ⟨h, hne, hiff, _⟩ := hMain L hL
    obtain ⟨C, hTM⟩ := invHom_preserves_tmLogSpace hne hL0
    have hpatch := inTMTimeSpace_patch_nil (L' := L)
      (fun w hw => by rw [← hiff w]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hw⟩⟩) hTM
    refine ⟨C + 1, inTMTimeSpace_mono (fun n => ?_) (fun n => ?_) hpatch⟩
    · have h2 : 2 ≤ (n + 2) ^ (C + 1) :=
        (by omega : 2 ≤ n + 2).trans (Nat.le_self_pow (Nat.succ_ne_zero C) _)
      have hstep : (n + 2) ^ (C + 1) + 2 ≤ 2 * (n + 2) ^ (C + 1) := by omega
      have hmul : 2 * (n + 2) ^ (C + 1) ≤ (n + 2) ^ (C + 2) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      exact hstep.trans hmul
    · exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ C)) (Nat.le_succ C)

/-- **Linear-Time Collapse (`greib73_cfl_linear_time_iff_L0_linear_time`):**
    Every context-free language over a finite alphabet is recognizable in deterministic `O(n)`
    time iff `hardestCFL` is recognizable in deterministic `O(n)` time. -/
theorem greib73_cfl_linear_time_iff_L0_linear_time :
    (∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMLinearTime L) ↔
      InTMLinearTime hardestCFL := by
  constructor
  · intro hall
    exact hall hardestCFL greib73_hardestCFL_isCFL
  · intro hL0 T _ _ L hL
    obtain ⟨_, _, _, _, hMain, _⟩ := greib73_hardest_cfl_theorem
    obtain ⟨h, hne, hiff, _⟩ := hMain L hL
    obtain ⟨C, hTM⟩ := invHom_preserves_tmLinearTime hne hL0
    have hpatch := inTMTimeSpace_patch_nil (L' := L)
      (fun w hw => by rw [← hiff w]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hw⟩⟩) hTM
    refine ⟨C + 2, inTMTimeSpace_mono (fun n => ?_) (fun n => ?_) hpatch⟩
    · have : 2 ≤ 2 * (n + 1) := by omega
      calc
        C * (n + 1) + 2 ≤ C * (n + 1) + 2 * (n + 1) := Nat.add_le_add_left this _
        _ = (C + 2) * (n + 1) := by rw [Nat.add_mul]
    · exact Nat.mul_le_mul_right _ (by omega)

/-- **Polynomial-Time Collapse (`greib73_cfl_in_P_iff_L0_in_P`):**
    Every context-free language over a finite alphabet lies in machine-grounded `P` iff
    `hardestCFL` lies in `P`. -/
theorem greib73_cfl_in_P_iff_L0_in_P :
    (∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMPolyTime L) ↔
      InTMPolyTime hardestCFL := by
  constructor
  · intro hall
    exact hall hardestCFL greib73_hardestCFL_isCFL
  · intro hL0 T _ _ L hL
    obtain ⟨_, _, _, _, hMain, _⟩ := greib73_hardest_cfl_theorem
    obtain ⟨h, hne, hiff, _⟩ := hMain L hL
    obtain ⟨k, C, hTM⟩ := invHom_preserves_tmPolyTime hne hL0
    have hpatch := inTMTimeSpace_patch_nil (L' := L)
      (fun w hw => by rw [← hiff w]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hw⟩⟩) hTM
    refine ⟨k, C + 2, inTMTimeSpace_mono (fun n => ?_) (fun n => ?_) hpatch⟩
    · have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
      have h2 : 2 ≤ 2 * (n + 1) ^ k := by omega
      calc
        C * (n + 1) ^ k + 2 ≤ C * (n + 1) ^ k + 2 * (n + 1) ^ k := Nat.add_le_add_left h2 _
        _ = (C + 2) * (n + 1) ^ k := by rw [Nat.add_mul]
    · exact Nat.mul_le_mul_right _ (by omega)

/-- **Circuit-`NC` Collapse (`greib73_cfl_in_NC_iff_L0Bin_in_NC`):**
    Every binary context-free language lies in concrete circuit-grounded `NC` iff
    `hardestCFLBin` lies in `NC`. -/
theorem greib73_cfl_in_NC_iff_L0Bin_in_NC :
    (∀ (L : List Bool → Prop), IsCFL L → InCircuitNC L) ↔ InCircuitNC hardestCFLBin := by
  constructor
  · intro hall
    exact hall hardestCFLBin greib73_hardestCFLBin_isCFL
  · intro hNC L hL
    obtain ⟨c, hBin, hc_pos, hc_len, hiff⟩ := greib73_hardest_cfl_fixed_width hL
    have hpull := invHom_preserves_circuitNC hc_pos hc_len hNC
    exact inCircuitNC_patch_nil
      (fun w hw => by rw [← hiff w]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hw⟩⟩) hpull

/-- **Flagship Theorem 2 (`greib73_complexity_collapse_corollaries`):**
    Bundles the universal resource-transfer theorem and the four exact class-collapse
    equivalences (`L`, `DTIME(O(n))`, `P`, and `NC`). -/
theorem greib73_complexity_collapse_corollaries :
    ((∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMLogSpace L) ↔
      InTMLogSpace hardestCFL) ∧
    ((∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMLinearTime L) ↔
      InTMLinearTime hardestCFL) ∧
    ((∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMPolyTime L) ↔
      InTMPolyTime hardestCFL) ∧
    ((∀ (L : List Bool → Prop), IsCFL L → InCircuitNC L) ↔ InCircuitNC hardestCFLBin) :=
  ⟨greib73_cfl_in_L_iff_L0_in_L, greib73_cfl_linear_time_iff_L0_linear_time,
   greib73_cfl_in_P_iff_L0_in_P, greib73_cfl_in_NC_iff_L0Bin_in_NC⟩

/-! ## Section 3: Flagship Theorem 3 — Sharpness, Non-Regularity, and Concrete Witnesses -/

/-- Pull back a Mathlib `DFA` across an arbitrary word homomorphism `h : T₁ → List T₂`. -/
def invHomDFA {T₁ T₂ Q : Type} (h : T₁ → List T₂) (M : DFA T₂ Q) : DFA T₁ Q where
  step q a := M.evalFrom q (h a)
  start := M.start
  accept := M.accept

/-- Multi-step evaluation of `invHomDFA h M` agrees with `M.evalFrom` on `homWord h w`. -/
theorem invHomDFA_evalFrom {T₁ T₂ Q : Type} (h : T₁ → List T₂) (M : DFA T₂ Q)
    (q : Q) (w : List T₁) :
    (invHomDFA h M).evalFrom q w = M.evalFrom q (homWord h w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a rest ih =>
    rw [DFA.evalFrom_cons, ih, homWord_cons, DFA.evalFrom_of_append]
    rfl

/-- Regular languages (`Language.IsRegular`) are closed under arbitrary inverse homomorphisms. -/
theorem invHom_preserves_isRegular {T₁ T₂ : Type} (h : T₁ → List T₂) {L : Language T₂}
    (hReg : L.IsRegular) :
    Language.IsRegular ({w : List T₁ | homWord h w ∈ L} : Language T₁) := by
  rcases hReg with ⟨Q, hFin, M, hM⟩
  refine ⟨Q, hFin, invHomDFA h M, ?_⟩
  ext w
  change (invHomDFA h M).evalFrom M.start w ∈ M.accept ↔ homWord h w ∈ L
  rw [invHomDFA_evalFrom, ← hM]
  rfl

/-- The canonical non-regular context-free language `{ aⁿ bⁿ | n ≥ 1 }` over `Bool`
    (`true = a`, `false = b`). -/
def anbnLang (w : List Bool) : Prop :=
  ∃ n : Nat, 1 ≤ n ∧ w = List.replicate n true ++ List.replicate n false

/-- Explicit 2-nonterminal strict GNF grammar for `{ aⁿ bⁿ | n ≥ 1 }`:
    `S → a B | a S B`, `B → b` (`0 = S`, `1 = B`). -/
def anbnGNF : GNFGrammar (Fin 2) Bool where
  start := 0
  rules := [(0, true, [1]), (0, true, [0, 1]), (1, false, [])]

/-- Helper characterizing derivations from `1` (`B`) in `anbnGNF`. -/
private theorem anbnGNF_derives_one (w : List Bool) :
    anbnGNF.Derives 1 w ↔ w = [false] := by
  constructor
  · intro h
    cases h with
    | cons hr h1 h2 =>
      cases h2
      simp only [anbnGNF, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
      rcases hr with ⟨habs, _, _⟩ | ⟨habs, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases habs
      · cases habs
      · cases h1; rfl
  · rintro rfl
    exact GNFDerivesSeq.cons (by simp [anbnGNF]) GNFDerivesSeq.nil GNFDerivesSeq.nil

/-- Exact language characterization: `anbnGNF` accepts `w` iff `anbnLang w`. -/
theorem anbnGNF_accepts_iff (w : List Bool) :
    anbnGNF.accepts w ↔ anbnLang w := by
  constructor
  · intro h
    suffices ∀ α w, GNFDerivesSeq anbnGNF α w →
        (α = [0] → anbnLang w) ∧
        (α = [1] → w = [false]) ∧
        (α = [0, 1] → ∃ u, w = u ++ [false] ∧ anbnLang u) from
      (this [0] w h).1 rfl
    intro α w hseq
    induction hseq with
    | nil => exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    | @cons A a bs rest u v hr h1 h2 ih1 ih2 =>
      refine ⟨fun hα => ?_, fun hα => ?_, fun hα => ?_⟩
      · simp only [List.cons.injEq] at hα
        rcases hα with ⟨rfl, rfl⟩
        cases h2
        rw [List.append_nil]
        simp only [anbnGNF, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
        rcases hr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨habs, _, _⟩
        · have hu := ih1.2.1 rfl
          subst hu
          exact ⟨1, le_refl 1, rfl⟩
        · obtain ⟨u0, rfl, ⟨n, hn, rfl⟩⟩ := ih1.2.2 rfl
          refine ⟨n + 1, by omega, ?_⟩
          rw [List.replicate_succ, List.replicate_succ', List.cons_append, List.append_assoc]
        · cases habs
      · simp only [List.cons.injEq] at hα
        rcases hα with ⟨rfl, rfl⟩
        cases h2
        simp only [anbnGNF, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
        rcases hr with ⟨habs, _, _⟩ | ⟨habs, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases habs
        · cases habs
        · cases h1; rfl
      · simp only [List.cons.injEq] at hα
        rcases hα with ⟨rfl, rfl⟩
        have hv := ih2.2.1 rfl
        subst hv
        have h0 : anbnLang (a :: u) := by
          simp only [anbnGNF, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
          rcases hr with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨habs, _, _⟩
          · have hu := ih1.2.1 rfl
            subst hu
            exact ⟨1, le_refl 1, rfl⟩
          · obtain ⟨u0, rfl, ⟨n, hn, rfl⟩⟩ := ih1.2.2 rfl
            refine ⟨n + 1, by omega, ?_⟩
            rw [List.replicate_succ, List.replicate_succ', List.cons_append, List.append_assoc]
          · cases habs
        exact ⟨a :: u, rfl, h0⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction m with
    | zero =>
      have h1 : GNFDerivesSeq anbnGNF [1] [false] := (anbnGNF_derives_one [false]).mpr rfl
      simpa [GNFGrammar.accepts, GNFGrammar.Derives, anbnGNF] using
        GNFDerivesSeq.cons (G := anbnGNF) (A := 0) (a := true) (bs := [1]) (rest := [])
          (by simp [anbnGNF]) h1 GNFDerivesSeq.nil
    | succ m ih =>
      have h1 : GNFDerivesSeq anbnGNF [1] [false] := (anbnGNF_derives_one [false]).mpr rfl
      have hpair : GNFDerivesSeq anbnGNF [0, 1]
          ((List.replicate (1 + m) true ++ List.replicate (1 + m) false) ++ [false]) :=
        gnfDerivesSeq_append ih h1
      have hstep := GNFDerivesSeq.cons (G := anbnGNF) (A := 0) (a := true) (bs := [0, 1])
        (rest := []) (by simp [anbnGNF]) hpair GNFDerivesSeq.nil
      have heq : true :: ((List.replicate (1 + m) true ++ List.replicate (1 + m) false) ++ [false] ++ []) =
          List.replicate (1 + (m + 1)) true ++ List.replicate (1 + (m + 1)) false := by
        rw [List.append_nil, ← Nat.add_assoc, List.replicate_succ, List.replicate_succ',
          List.cons_append, List.append_assoc]
      rw [heq] at hstep
      exact hstep

/-- `{ aⁿ bⁿ | n ≥ 1 }` is context-free. -/
theorem anbnLang_isCFL : IsCFL anbnLang :=
  ⟨2, anbnGNF.toCFG, fun w => (gnfGrammar_accepts_iff_toCFG anbnGNF w).symm.trans
    (anbnGNF_accepts_iff w)⟩

/-- Helper counting `true` symbols in `List.replicate m true ++ List.replicate n false`. -/
private theorem count_true_replicate_anbn (m n : Nat) :
    (List.replicate m true ++ List.replicate n false).count true = m := by
  simp [List.count_append, List.count_replicate]

/-- Helper counting `false` symbols in `List.replicate m true ++ List.replicate n false`. -/
private theorem count_false_replicate_anbn (m n : Nat) :
    (List.replicate m true ++ List.replicate n false).count false = n := by
  simp [List.count_append, List.count_replicate]

/-- Unconditional Myhill–Nerode / pigeonhole proof that `{ aⁿ bⁿ | n ≥ 1 }` is NOT regular. -/
theorem anbnLang_not_regular : ¬ Language.IsRegular ({w : List Bool | anbnLang w} : Language Bool) := by
  rintro ⟨Q, hFin, M, hM⟩
  let f : Fin (Fintype.card Q + 1) → Q := fun k => M.eval (List.replicate (k.val + 1) true)
  have hlt : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
    simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hmem_i : List.replicate (i.val + 1) true ++ List.replicate (i.val + 1) false ∈ M.accepts := by
    rw [hM]; exact ⟨i.val + 1, by omega, rfl⟩
  have hmem_j : List.replicate (j.val + 1) true ++ List.replicate (i.val + 1) false ∈ M.accepts := by
    change M.evalFrom M.start (List.replicate (j.val + 1) true ++ List.replicate (i.val + 1) false) ∈ M.accept
    rw [DFA.evalFrom_of_append]
    change M.evalFrom (f j) (List.replicate (i.val + 1) false) ∈ M.accept
    rw [← heq]
    change M.evalFrom (M.evalFrom M.start (List.replicate (i.val + 1) true))
      (List.replicate (i.val + 1) false) ∈ M.accept
    rw [← DFA.evalFrom_of_append]
    exact hmem_i
  rw [hM] at hmem_j
  rcases hmem_j with ⟨n, _, hw⟩
  have hct := congrArg (List.count true) hw
  have hcf := congrArg (List.count false) hw
  rw [count_true_replicate_anbn, count_true_replicate_anbn] at hct
  rw [count_false_replicate_anbn, count_false_replicate_anbn] at hcf
  exact hne (Fin.ext (by omega))

/-- **Sharpness 1A (`hardestCFL_not_regular`):** Greibach's hardest CFL `L₀` is unconditionally
    non-regular (since `{ aⁿ bⁿ | n ≥ 1 }` reduces to `L₀` by inverse homomorphism). -/
theorem hardestCFL_not_regular :
    ¬ Language.IsRegular ({w : List G73Sym | hardestCFL w} : Language G73Sym) := by
  intro hReg
  have hpull := invHom_preserves_isRegular (compileGNFToHom anbnGNF) hReg
  have heq : ({w : List Bool | homWord (compileGNFToHom anbnGNF) w ∈
      ({w | hardestCFL w} : Language G73Sym)} : Language Bool) =
      ({w : List Bool | anbnLang w} : Language Bool) := by
    ext w
    change hardestCFL (homWord (compileGNFToHom anbnGNF) w) ↔ anbnLang w
    rw [← greib73_mem_gnf_iff_hom_mem_hardestCFL anbnGNF w, anbnGNF_accepts_iff w]
  exact anbnLang_not_regular (heq ▸ hpull)

/-- **Sharpness 1B (`hardestCFLBin_not_regular`):** The binary-encoded hardest CFL `hardestCFLBin`
    is unconditionally non-regular. -/
theorem hardestCFLBin_not_regular :
    ¬ Language.IsRegular ({u : List Bool | hardestCFLBin u} : Language Bool) := by
  intro hReg
  have hpull := invHom_preserves_isRegular binEncodeSym hReg
  have heq : ({w : List G73Sym | homWord binEncodeSym w ∈
      ({u | hardestCFLBin u} : Language Bool)} : Language G73Sym) =
      ({w : List G73Sym | hardestCFL w} : Language G73Sym) := by
    ext w
    exact (hardestCFL_iff_binEncodeWord w).symm
  exact hardestCFL_not_regular (heq ▸ hpull)

/-- **Sharpness 1C (Chomsky–Schützenberger Contrast — `dyck2_not_invHom_universal`):**
    Unlike Greibach's `L₀`, the 2-pair Dyck language `Dyck₂` is NOT universal for `CFL` under
    inverse homomorphism alone (without regular intersection), because `Dyck₂` is closed under
    concatenation whereas the singleton CFL `{ [true] }` is not. -/
theorem dyck2_not_invHom_universal :
    ∃ L : List Bool → Prop, IsCFL L ∧
      ∀ h : Bool → List Dyck2Sym, ¬ (∀ w, (L w ∧ w ≠ []) ↔ Dyck2 (homWord h w)) := by
  let L : List Bool → Prop := fun w => w = [true]
  let G : G73CFG (Fin 1) Bool := { start := 0, rules := [(0, [.term true])] }
  have hCFL : IsCFL L := by
    refine ⟨1, G, fun w => ?_⟩
    constructor
    · intro h
      obtain ⟨rhs, hr, hrhs⟩ := derives_iff.mp h
      simp only [G, List.mem_singleton, Prod.mk.injEq] at hr
      rcases hr with ⟨_, rfl⟩
      cases hrhs with
      | cons_term hnil => cases hnil; rfl
    · rintro rfl
      exact derives_iff.mpr ⟨[.term true], by simp [G], DerivesSeq.cons_term DerivesSeq.nil⟩
  refine ⟨L, hCFL, fun h hall => ?_⟩
  have h1 : Dyck2 (homWord h [true]) := (hall [true]).mp ⟨rfl, List.cons_ne_nil _ _⟩
  have h2 : Dyck2 (homWord h [true, true]) := by
    simpa [homWord_cons, homWord_nil] using Dyck2.append h1 h1
  have hmem := (hall [true, true]).mpr h2
  have hcontra : ([true, true] : List Bool) = [true] := hmem.1
  cases hcontra

/-- Compiled Greibach homomorphism for the concrete `{ aⁿ bⁿ | n ≥ 1 }` GNF grammar. -/
def anbnHom : Bool → List G73Sym :=
  compileGNFToHom anbnGNF

/-- Kernel-verified positive witness 1: `anbnHom("ab") ∈ L₀`. -/
theorem witness_anbn_ab : hardestCFL (homWord anbnHom [true, false]) :=
  (greib73_mem_gnf_iff_hom_mem_hardestCFL anbnGNF [true, false]).mp
    ((anbnGNF_accepts_iff [true, false]).mpr ⟨1, le_refl 1, rfl⟩)

/-- Kernel-verified positive witness 2: `anbnHom("aabb") ∈ L₀`. -/
theorem witness_anbn_aabb : hardestCFL (homWord anbnHom [true, true, false, false]) :=
  (greib73_mem_gnf_iff_hom_mem_hardestCFL anbnGNF [true, true, false, false]).mp
    ((anbnGNF_accepts_iff [true, true, false, false]).mpr ⟨2, by omega, rfl⟩)

/-- Kernel-verified negative witness 1: `anbnHom("aab") ∉ L₀`. -/
theorem witness_anbn_not_aab : ¬ hardestCFL (homWord anbnHom [true, true, false]) := by
  intro h
  have hacc := (greib73_mem_gnf_iff_hom_mem_hardestCFL anbnGNF [true, true, false]).mpr h
  obtain ⟨n, _, hw⟩ := (anbnGNF_accepts_iff [true, true, false]).mp hacc
  have hct := congrArg (List.count true) hw
  have hcf := congrArg (List.count false) hw
  rw [count_true_replicate_anbn] at hct
  rw [count_false_replicate_anbn] at hcf
  simp at hct hcf
  omega

/-- Kernel-verified negative witness 2: `anbnHom("abab") ∉ L₀`. -/
theorem witness_anbn_not_abab : ¬ hardestCFL (homWord anbnHom [true, false, true, false]) := by
  intro h
  have hacc := (greib73_mem_gnf_iff_hom_mem_hardestCFL anbnGNF [true, false, true, false]).mpr h
  obtain ⟨n, _, hw⟩ := (anbnGNF_accepts_iff [true, false, true, false]).mp hacc
  have hct := congrArg (List.count true) hw
  rw [count_true_replicate_anbn] at hct
  simp at hct
  subst hct
  simp [List.replicate] at hw

/-- **Flagship Theorem 3 (`greib73_sharpness_and_concrete_witnesses`):**
    Bundles unconditional non-regularity of `L₀` and `L₀_bin`, the Chomsky–Schützenberger
    non-universality contrast for `Dyck₂`, and all four kernel-verified `{ aⁿ bⁿ | n ≥ 1 }`
    homomorphism witnesses. -/
theorem greib73_sharpness_and_concrete_witnesses :
    (¬ Language.IsRegular ({w : List G73Sym | hardestCFL w} : Language G73Sym)) ∧
    (¬ Language.IsRegular ({u : List Bool | hardestCFLBin u} : Language Bool)) ∧
    (∃ L : List Bool → Prop, IsCFL L ∧
      ∀ h : Bool → List Dyck2Sym, ¬ (∀ w, (L w ∧ w ≠ []) ↔ Dyck2 (homWord h w))) ∧
    hardestCFL (homWord anbnHom [true, false]) ∧
    hardestCFL (homWord anbnHom [true, true, false, false]) ∧
    (¬ hardestCFL (homWord anbnHom [true, true, false])) ∧
    (¬ hardestCFL (homWord anbnHom [true, false, true, false])) :=
  ⟨hardestCFL_not_regular, hardestCFLBin_not_regular, dyck2_not_invHom_universal,
   witness_anbn_ab, witness_anbn_aabb, witness_anbn_not_aab, witness_anbn_not_abab⟩

end PNP.Greib73UniversalCompletenessTheorem
