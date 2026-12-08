/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KMixedStronglyTwoDepCore
import PNP.Zwick91Mod3AndThresholdCaseCore

/-!
# Lachish–Raz (`4.5n - o(n)`) Unate-Basis Gate Elimination & Shared `SD` Engine

Second module of the formalization of the Lachish–Raz (`4.5n - o(n)`, *STOC* 2001,
`doi:10.1145/380752.380832`) and Iwama–Morizumi (`5n - o(n)`, *MFCS* 2002,
`doi:10.1007/3-540-45687-2_29`) explicit circuit lower bounds over the unate dyadic basis `U_2`.

## Main Definitions and Results

1. **Degeneracy, `SD(C)` Measure, and Lexicographically Minimal Normal Form (`Section 1`):**
   - `degeneracy C`: number of input variables `v < C.varCount` with `ndGateRefCount C v ≤ 1`.
   - `sdMeasure C := (C.size : Int) - (degeneracy C : Int)`: the Iwama–Lachish–Morizumi–Raz
     potential.
   - `LexMinSD n f C`: lexicographic minimization of `(sdMeasure C, C.size, wireSum C)` over all
     well-formed `U_2` circuits computing `f`, proved always to exist (`exists_lexMinSD`).
   - Full Proposition 3.4 normal form (`lexMinSD_reduced`, `lexMinSD_no_sem_const`,
     `twoDep_out_is_gate`, `lexMinSD_no_triangle`): no degenerate gates, no semantically constant
     gates, no unused gates, no duplicate-input gates, and all-pairs input-triangle freeness.
2. **Structural Theorems for Strongly-Two-Dependent Circuits (`Section 2`):**
   - **Proposition 3.1 (`twoDep_no_shared_deg2_pair`):** No two distinct input variables have the
     exact same two consumer gates of fanout `2`.
   - **Proposition 3.2 (`stronglyTwoDep_var_reaches_out`), Corollary 3.3
     (`stronglyTwoDep_degGate_fanin_gt`, `gate_reading_deg_ge_two_var_is_ND`,
     `gate_reading_small_cone_is_ND`, `gate_reading_small_gate_is_ND`, `not_out_of_prop_const`),
     and Proposition 3.5 (`lexMinSD_degeneracy_le_k`)**: `degeneracy C ≤ k`.
3. **Single-Pass Batch Elimination & Cut-Frontier Escape (`Section 3`):**
   - `dropOneVar`, `elim_one_var`, and `elim_two_vars`: single-pass batch gate elimination with
     exact `SD` accounting (`sdMeasure E + (R.card + Bonus.card) ≤ sdMeasure C`), supporting
     killed, bypassed, and dead gates simultaneously.
   - `exists_degBlockAssign` and `exists_nd_consumer_of_closed_set`: general cut-frontier escape
     lemma under arbitrary non-degenerate blocking assignments.
4. **Blocking Helpers & Shared Lemmas 4.3–4.5 (`Section 4`):**
   - `ndConsumers`, `gateBlockVal`, `gateBlockOut`, `propWire_eq_gateBlockOut_of_blockVal`,
     `propWire_eq_not_gateBlockOut_of_nonblock_both`, `pigeonhole_three_gates_block_two`,
     `inputGate_props`, `elim_one_var_no_dead`.
   - Complete proofs of `im02_lemma_4_3`, `im02_lemma_4_4`, and `im02_lemma_4_5`.
5. **Base Gate-Elimination Cases & General `SD` Induction Engine (`Section 5`):**
   - Complete `ΔSD ≥ 5` elimination lemmas for `im02_case_1` (`deg(x₁) ≥ 4`) and `im02_case_3`
     (`deg = (3, 2)`).
   - `sd_induction_of_step`: general strong induction turning any `1`- or `2`-variable `SD`
     step with slope `β / α` into `β * (n - (2 * k + 4)) ≤ α * C.size + α * k`, instantiating
     both the Lachish–Raz `4.5n - o(n)` and Iwama–Morizumi `5n - o(n)` lower bounds.
-/

namespace PNP.LachishRaz45nUnateGateElimCore

open Finset
open PNP.NearMaxCircuitAndLinearBounds
open PNP.Zwick91
open PNP.KMixedStronglyTwoDepCore

/-! ## Section 1: `SD(C) = Size(C) - Degeneracy(C)` and `LexMinSD` Normal Form -/

/-- Number of input variables `v < C.varCount` referenced by at most `1` non-degenerate gate
(`Degeneracy(C)`). On any `Reduced` circuit, `ndGateRefCount C v = gateRefCount C v`, while
remaining immune to dummy `0`-pins introduced by `B2Circuit.removeGate` and `B2Circuit.simplify`. -/
def degeneracy (C : B2Circuit) : Nat :=
  ((List.range C.varCount).filter fun v => decide (ndGateRefCount C v ≤ 1)).length

/-- `degeneracy C ≤ C.varCount` always. -/
theorem degeneracy_le_varCount (C : B2Circuit) : degeneracy C ≤ C.varCount := by
  dsimp only [degeneracy]
  exact (List.length_filter_le _ _).trans (by simp)

/-- The Iwama–Lachish–Morizumi–Raz circuit measure `SD(C) = Size(C) - Degeneracy(C)` in `Int`
(preventing `Nat`-truncation artifacts on intermediate unsimplified circuits). -/
def sdMeasure (C : B2Circuit) : Int :=
  (C.size : Int) - (degeneracy C : Int)

/-- Shifted non-negative key `sdKey C = Size(C) + (varCount - Degeneracy(C)) = SD(C) + varCount`
used for `Nat.find` lexicographic minimization at fixed `varCount`. -/
def sdKey (C : B2Circuit) : Nat :=
  C.size + (C.varCount - degeneracy C)

/-- Exact algebraic bridge `(sdKey C : Int) = sdMeasure C + (C.varCount : Int)`. -/
theorem sdKey_coe_eq (C : B2Circuit) :
    (sdKey C : Int) = sdMeasure C + (C.varCount : Int) := by
  have hle := degeneracy_le_varCount C
  dsimp only [sdKey, sdMeasure]
  omega

/-- `sdMeasure C ≤ (C.size : Int)` always. -/
theorem sdMeasure_le_size (C : B2Circuit) : sdMeasure C ≤ (C.size : Int) := by
  dsimp only [sdMeasure]; omega

/-- `(C.size : Int) = sdMeasure C + (degeneracy C : Int)` always. -/
theorem size_eq_sdMeasure_add_degeneracy (C : B2Circuit) :
    (C.size : Int) = sdMeasure C + (degeneracy C : Int) := by
  dsimp only [sdMeasure]; omega

/-- Predicate: input variable `v < C.varCount` is a degree-1 (degenerate) variable. -/
def IsDegVar (C : B2Circuit) (v : Nat) : Prop :=
  v < C.varCount ∧ gateRefCount C v ≤ 1

/-- Predicate: gate `j` (`hj : j < C.gates.length`) is non-degenerate (`ND`), meaning neither of
its input pins is a degree-1 input variable of `C`. -/
def IsNDGate (C : B2Circuit) (j : Nat) (hj : j < C.gates.length) : Prop :=
  ¬ IsDegVar C (C.gates[j]'hj).lhs ∧ ¬ IsDegVar C (C.gates[j]'hj).rhs

/-- `degeneracy C` equals the cardinality of the finset of `Fin C.varCount` variables with
`ndGateRefCount C v ≤ 1`. -/
def degVarFinset (C : B2Circuit) : Finset (Fin C.varCount) :=
  Finset.univ.filter fun v => ndGateRefCount C v.val ≤ 1

/-- Exact equality `(degVarFinset C).card = degeneracy C`. -/
theorem card_degVarFinset_eq_degeneracy (C : B2Circuit) :
    (degVarFinset C).card = degeneracy C := by
  dsimp only [degVarFinset, degeneracy]
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  have hinj : Function.Injective (fun v : Fin C.varCount => v.val) := Fin.val_injective
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v.isLt, hv⟩
  · rintro ⟨hlt, hle⟩; exact ⟨⟨x, hlt⟩, hle, rfl⟩

/-- On a `Reduced` circuit, `v ∈ degVarFinset C ↔ gateRefCount C v.val ≤ 1`. -/
theorem mem_degVarFinset_iff_of_reduced {C : B2Circuit} (hred : C.Reduced) (v : Fin C.varCount) :
    v ∈ degVarFinset C ↔ gateRefCount C v.val ≤ 1 := by
  simp only [degVarFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    ndGateRefCount_eq_gateRefCount_of_reduced hred]

/-- Removing gate `j` with replacement `rep` decreases `degeneracy` by at most `1` (and by `0`
when `rep = .const _`). -/
theorem degeneracy_removeGate_ge {C : B2Circuit} {j : Nat} (hj : j < C.gates.length)
    (rep : B2Out) :
    degeneracy C - 1 ≤ degeneracy (C.removeGate j rep) := by
  rw [← card_degVarFinset_eq_degeneracy C, ← card_degVarFinset_eq_degeneracy (C.removeGate j rep)]
  cases rep with
  | const c =>
      have hsub : degVarFinset C ⊆ degVarFinset (C.removeGate j (.const c)) := by
        intro v hv
        have hv' : ndGateRefCount C v.val ≤ 1 := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.le_trans
            (ndGateRefCount_removeGate_le C hj v.isLt (rep := .const c) (fun _ h => by cases h)) hv'⟩
      exact Nat.le_trans (Nat.sub_le _ 1) (Finset.card_le_card hsub)
  | wire idx neg =>
      by_cases hidx : idx < C.varCount
      · let idxF : Fin C.varCount := ⟨idx, hidx⟩
        have hsub : (degVarFinset C).erase idxF ⊆
            degVarFinset (C.removeGate j (.wire idx neg)) := by
          intro v hv
          rcases Finset.mem_erase.mp hv with ⟨hne, hvC⟩
          have hv' : ndGateRefCount C v.val ≤ 1 := (Finset.mem_filter.mp hvC).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.le_trans
              (ndGateRefCount_removeGate_le C hj v.isLt (rep := .wire idx neg)
                (fun _ h => hne (Fin.ext (by injection h with hi; exact hi.symm)))) hv'⟩
        exact Nat.le_trans (Finset.pred_card_le_card_erase (s := degVarFinset C) (a := idxF))
          (Finset.card_le_card hsub)
      · have hsub : degVarFinset C ⊆ degVarFinset (C.removeGate j (.wire idx neg)) := by
          intro v hv
          have hv' : ndGateRefCount C v.val ≤ 1 := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.le_trans
              (ndGateRefCount_removeGate_le C hj v.isLt (rep := .wire idx neg)
                (fun _ h => hidx (by injection h with hi; rw [hi]; exact v.isLt))) hv'⟩
        exact Nat.le_trans (Nat.sub_le _ 1) (Finset.card_le_card hsub)

/-- Removing gate `j` never increases `sdMeasure`. -/
theorem sdMeasure_removeGate_le {C : B2Circuit} {j : Nat} (hj : j < C.gates.length)
    (rep : B2Out) : sdMeasure (C.removeGate j rep) ≤ sdMeasure C := by
  dsimp only [sdMeasure]
  have hsz : (C.removeGate j rep).size + 1 = C.size := C.removeGate_size hj rep
  have hdeg := degeneracy_removeGate_ge hj rep
  omega

/-- A single `simplifyStep` never increases `sdMeasure`. -/
theorem sdMeasure_simplifyStep_le {C C' : B2Circuit} (hstep : C.simplifyStep = some C') :
    sdMeasure C' ≤ sdMeasure C := by
  dsimp only [B2Circuit.simplifyStep] at hstep
  split at hstep
  · cases hstep
  · rename_i j hfind
    have hj : j < C.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    rw [List.getElem?_eq_getElem hj] at hstep
    dsimp only at hstep
    split_ifs at hstep
    · injection hstep with hEq; rw [← hEq]; exact sdMeasure_removeGate_le hj _
    · injection hstep with hEq; rw [← hEq]; exact sdMeasure_removeGate_le hj _
    · injection hstep with hEq; rw [← hEq]; exact sdMeasure_removeGate_le hj _

/-- Full simplification `C.simplify` never increases `sdMeasure`. -/
theorem sdMeasure_simplify_le (C : B2Circuit) : sdMeasure C.simplify ≤ sdMeasure C := by
  have haux : ∀ (fuel : Nat) (D : B2Circuit), sdMeasure (D.simplifyFuel fuel) ≤ sdMeasure D := by
    intro fuel
    induction fuel with
    | zero => intro D; exact Int.le_refl _
    | succ f ih =>
        intro D
        dsimp only [B2Circuit.simplifyFuel]
        cases hstep : D.simplifyStep with
        | none => exact Int.le_refl _
        | some D' => exact (ih D').trans (sdMeasure_simplifyStep_le hstep)
  exact haux C.gates.length C

/-- Lexicographic minimality with respect to `(sdMeasure C, C.size, wireSum C)` over all valid
`U_2` circuits computing `f` on `n` variables. -/
def LexMinSD (n : Nat) (f : Word → Bool) (C : B2Circuit) : Prop :=
  ValidU2For n f C ∧
  ∀ C' : B2Circuit, ValidU2For n f C' →
    sdMeasure C < sdMeasure C' ∨
    (sdMeasure C = sdMeasure C' ∧ C.size < C'.size) ∨
    (sdMeasure C = sdMeasure C' ∧ C.size = C'.size ∧ wireSum C ≤ wireSum C')

/-- Existence of a `LexMinSD n f` circuit with `sdMeasure C* ≤ sdMeasure C₀`. -/
theorem exists_lexMinSD {n : Nat} {f : Word → Bool} {C₀ : B2Circuit}
    (h0 : ValidU2For n f C₀) :
    ∃ C : B2Circuit, LexMinSD n f C ∧ sdMeasure C ≤ sdMeasure C₀ := by
  classical
  have hex_p : ∃ p, ∃ C, ValidU2For n f C ∧ sdKey C = p := ⟨sdKey C₀, C₀, h0, rfl⟩
  let p_min := Nat.find hex_p
  have hp_spec : ∃ C, ValidU2For n f C ∧ sdKey C = p_min := Nat.find_spec hex_p
  have hp_min : ∀ C', ValidU2For n f C' → p_min ≤ sdKey C' :=
    fun C' hC' => Nat.find_min' hex_p ⟨C', hC', rfl⟩
  have hex_s : ∃ s, ∃ C, ValidU2For n f C ∧ sdKey C = p_min ∧ C.size = s := by
    rcases hp_spec with ⟨C, hC, hp⟩; exact ⟨C.size, C, hC, hp, rfl⟩
  let s_min := Nat.find hex_s
  have hs_spec : ∃ C, ValidU2For n f C ∧ sdKey C = p_min ∧ C.size = s_min :=
    Nat.find_spec hex_s
  have hs_min : ∀ C', ValidU2For n f C' → sdKey C' = p_min → s_min ≤ C'.size :=
    fun C' hC' hp' => Nat.find_min' hex_s ⟨C', hC', hp', rfl⟩
  have hex_w : ∃ w, ∃ C, ValidU2For n f C ∧ sdKey C = p_min ∧ C.size = s_min ∧
      wireSum C = w := by
    rcases hs_spec with ⟨C, hC, hp, hs⟩; exact ⟨wireSum C, C, hC, hp, hs, rfl⟩
  let w_min := Nat.find hex_w
  rcases Nat.find_spec hex_w with ⟨C, hC, hp, hs, hw⟩
  have hw_min : ∀ C', ValidU2For n f C' → sdKey C' = p_min → C'.size = s_min →
      w_min ≤ wireSum C' :=
    fun C' hC' hp' hs' => Nat.find_min' hex_w ⟨C', hC', hp', hs', rfl⟩
  have hsd_iff : ∀ C₁ C₂, ValidU2For n f C₁ → ValidU2For n f C₂ →
      (sdKey C₁ : Int) - (sdKey C₂ : Int) = sdMeasure C₁ - sdMeasure C₂ := by
    intro C₁ C₂ h1 h2
    rw [sdKey_coe_eq C₁, sdKey_coe_eq C₂, h1.2.1, h2.2.1]; omega
  refine ⟨C, ⟨hC, ?_⟩, ?_⟩
  · intro C' hC'
    have hp' := hp_min C' hC'
    have hbridge := hsd_iff C C' hC hC'
    by_cases hpeq : p_min = sdKey C'
    · have hsd_eq : sdMeasure C = sdMeasure C' := by omega
      have hs' := hs_min C' hC' hpeq.symm
      by_cases hseq : s_min = C'.size
      · right; right
        exact ⟨hsd_eq, hs.trans hseq, hw.symm ▸ hw_min C' hC' hpeq.symm hseq.symm⟩
      · right; left; exact ⟨hsd_eq, by omega⟩
    · left; omega
  · have hle := hp_min C₀ h0
    have hbridge := hsd_iff C C₀ hC h0
    omega

/-- **Proposition 3.4 (Parts 1, 3, 4):** Every `LexMinSD` circuit is `Reduced` (no degenerate
gates, no duplicate-input gates `g.lhs = g.rhs`, and no unused gates `wireUses = 0`). -/
theorem lexMinSD_reduced {n : Nat} {f : Word → Bool} {C : B2Circuit}
    (hmin : LexMinSD n f C) : C.Reduced := by
  by_contra hnr
  cases hstep : C.simplifyStep with
  | none => exact hnr (C.simplifyStep_none_reduced hstep)
  | some C' =>
      rcases C.simplifyStep_spec hstep with ⟨hvc', hsz', _, hwf_ev, hu'⟩
      rcases hwf_ev hmin.1.1 with ⟨hwf', hev'⟩
      let Cs := C'.simplify
      have hvalid : ValidU2For n f Cs :=
        ⟨C'.simplify_wellFormed hwf', C'.simplify_varCount.trans (hvc'.trans hmin.1.2.1),
         C'.simplify_isU2 (hu' (C.isU2_implies_everyNonDeg hmin.1.2.2.1)),
         fun z hz => by
           rw [C'.simplify_eval hwf' (by rw [hvc', hmin.1.2.1]; exact hz),
             hev' z (by rw [hmin.1.2.1]; exact hz)]
           exact hmin.1.2.2.2 z hz⟩
      have hsz_lt : Cs.size < C.size := by
        dsimp only [Cs]; have h1 := C'.simplify_size_le; omega
      have hsd_le : sdMeasure Cs ≤ sdMeasure C :=
        (sdMeasure_simplify_le C').trans (sdMeasure_simplifyStep_le hstep)
      rcases hmin.2 Cs hvalid with h1 | ⟨_, h2⟩ | ⟨_, h3, _⟩ <;> omega

/-- **Proposition 3.4 (Part 2):** No gate in a `LexMinSD` circuit is semantically constant. -/
theorem lexMinSD_no_sem_const {n : Nat} {f : Word → Bool} {C : B2Circuit}
    (hmin : LexMinSD n f C) {k : Nat} (hk : k < C.gates.length) (c : Bool) :
    ∃ z : Word, z.length = n ∧
      (C.gates[k]'hk).op.eval
        (OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount z))
          (C.gates[k]'hk).lhs)
        (OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount z))
          (C.gates[k]'hk).rhs) ≠ c := by
  by_contra hconst
  have hall : ∀ z : Word, z.length = C.varCount →
      (B2Out.const c).eval (evalB2Gates (C.gates.take k) (padInput C.varCount z)) =
      (C.gates[k]'hk).op.eval
        (OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount z))
          (C.gates[k]'hk).lhs)
        (OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount z))
          (C.gates[k]'hk).rhs) := by
    intro z hz
    by_contra hne
    exact hconst ⟨z, hmin.1.2.1 ▸ hz, fun heq => hne heq.symm⟩
  let C₁ := C.removeGate k (.const c)
  have hwf₁ : C₁.WellFormed := C.removeGate_wellFormed hmin.1.1 hk rfl
  have hsz₁ : C₁.size + 1 = C.size := C.removeGate_size hk (.const c)
  have hu₁ : C₁.EveryNonDegenerateIsU2 :=
    C.removeGate_everyNonDeg_isU2 (C.isU2_implies_everyNonDeg hmin.1.2.2.1) hk (.const c)
  let Cs := C₁.simplify
  have hvalid : ValidU2For n f Cs :=
    ⟨C₁.simplify_wellFormed hwf₁, C₁.simplify_varCount.trans hmin.1.2.1,
     C₁.simplify_isU2 hu₁, fun z hz => by
       rw [C₁.simplify_eval hwf₁ (hmin.1.2.1 ▸ hz),
         C.removeGate_eval hmin.1.1 hk rfl hall z (hmin.1.2.1 ▸ hz)]
       exact hmin.1.2.2.2 z hz⟩
  have hsz_lt : Cs.size < C.size := by dsimp only [Cs]; have := C₁.simplify_size_le; omega
  have hsd_le : sdMeasure Cs ≤ sdMeasure C :=
    (sdMeasure_simplify_le C₁).trans (sdMeasure_removeGate_le hk (.const c))
  rcases hmin.2 Cs hvalid with h1 | ⟨_, h2⟩ | ⟨_, h3, _⟩ <;> omega

/-- For any `Two-Dependent` function on `n ≥ 2` variables, no valid circuit can have `C.out`
equal to a constant or an input wire `v < n`; hence `0 < C.gates.length` and `C.out` reads a gate. -/
theorem twoDep_out_is_gate {n : Nat} {f : Word → Bool}
    (hn : 2 ≤ n) (h2d : IsTwoDependent n f) {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hcomp : ∀ z, z.length = n → C.eval z = f z) :
    ∃ (j_out : Nat) (neg : Bool),
      j_out < C.gates.length ∧ C.out = .wire (n + j_out) neg := by
  cases ho : C.out with
  | const b =>
      obtain ⟨z, hz, hne⟩ := isTwoDependent_nonconst hn h2d b
      have hev : C.eval z = b := by rw [eval_eq_wireVal_out, ho]
      exact absurd ((hcomp z hz).symm.trans hev) hne
  | wire w neg =>
      have hw_lt : w < n + C.gates.length := by
        have h := hwf.1; rw [ho, hvc] at h; exact of_decide_eq_true h
      by_cases hwin : w < n
      · -- `C.eval z = xor (z[w]) neg`, independent of every other variable `v ≠ w`!
        let v := if w = 0 then 1 else 0
        have hv : v < n := by dsimp only [v]; split_ifs <;> omega
        have hvw : v ≠ w := by dsimp only [v]; split_ifs <;> omega
        obtain ⟨z', hz', hne⟩ := isTwoDependent_depends_on_var hn h2d hv
        have hev_eq : ∀ b : Bool,
            C.eval (insertBit z' v b) = xor (OracleCircuit.lookup (insertBit z' v b) w) neg := by
          intro b
          rw [eval_eq_wireVal_out, ho]
          dsimp only
          rw [wireVal_input ((insertBit_length hz' hv).trans hvc.symm) (by omega)]
        have hlu : OracleCircuit.lookup (insertBit z' v false) w =
            OracleCircuit.lookup (insertBit z' v true) w := by
          rw [lookup_insertBit_other false (by omega) (by omega) hvw.symm,
            lookup_insertBit_other true (by omega) (by omega) hvw.symm]
        have hf := hcomp (insertBit z' v false) (insertBit_length hz' hv)
        have ht := hcomp (insertBit z' v true) (insertBit_length hz' hv)
        rw [hev_eq false] at hf
        rw [hev_eq true, ← hlu] at ht
        exact absurd (hf.symm.trans ht) hne
      · exact ⟨w - n, neg, by omega, by congr 1; omega⟩

/-- In a `Reduced` circuit computing a `Two-Dependent` function (`n ≥ 2`), the output gate is
strictly the last gate (`j_out = C.gates.length - 1`) and has `gateRefCount = 0`. -/
theorem twoDep_reduced_out_is_last {n : Nat} {f : Word → Bool}
    (hn : 2 ≤ n) (h2d : IsTwoDependent n f) {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hred : C.Reduced)
    (hcomp : ∀ z, z.length = n → C.eval z = f z) :
    ∃ (neg : Bool), 0 < C.gates.length ∧
      C.out = .wire (n + (C.gates.length - 1)) neg ∧
      gateRefCount C (n + (C.gates.length - 1)) = 0 := by
  obtain ⟨j_out, neg, hj_lt, ho⟩ := twoDep_out_is_gate hn h2d hwf hvc hcomp
  have hpos : 0 < C.gates.length := by omega
  have hlast : j_out = C.gates.length - 1 := by
    by_contra hne
    let m := C.gates.length - 1
    have hm_lt : m < C.gates.length := by omega
    have hun := (hred m hm_lt).2.2
    -- Every gate `k < C.gates.length` has `lhs, rhs < C.varCount + k ≤ C.varCount + m`!
    have hzero_gates : ∀ g ∈ C.gates, g.lhs ≠ C.varCount + m ∧ g.rhs ≠ C.varCount + m := by
      intro g hg
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
      have hkw : (C.gates[k]'hk).lhs < C.varCount + k ∧ (C.gates[k]'hk).rhs < C.varCount + k := by
        simpa using hwf.2 ⟨k, hk⟩
      exact ⟨by omega, by omega⟩
    have hsum0 : (C.gates.map fun g =>
        (if g.lhs = C.varCount + m then 1 else 0) +
        (if g.rhs = C.varCount + m then 1 else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      have hne' := hzero_gates g hg
      simp [hne'.1, hne'.2]
    dsimp only [wireUses] at hun
    rw [hsum0, ho, hvc] at hun
    have hne_out : n + j_out ≠ n + m := by omega
    simp only [hne_out, ↓reduceIte, Nat.add_zero] at hun
    omega
  subst hlast
  refine ⟨neg, hpos, ho, ?_⟩
  dsimp only [gateRefCount]
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro g hg
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
  have hkw : (C.gates[k]'hk).lhs < C.varCount + k ∧ (C.gates[k]'hk).rhs < C.varCount + k := by
    simpa using hwf.2 ⟨k, hk⟩
  simp only [decide_eq_true_eq, not_or]
  exact ⟨by omega, by omega⟩

/-- Every input variable `v < n` in a circuit computing a `Two-Dependent` function (`n ≥ 2`) has
`gateRefCount C v ≥ 1`. -/
theorem twoDep_input_gateRefCount_pos {n : Nat} {f : Word → Bool}
    (hn : 2 ≤ n) (h2d : IsTwoDependent n f) {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hcomp : ∀ z, z.length = n → C.eval z = f z) {v : Nat} (hv : v < n) :
    1 ≤ gateRefCount C v := by
  by_contra h0
  have hzero : gateRefCount C v = 0 := by omega
  have hno_gate : ∀ g ∈ C.gates, g.lhs ≠ v ∧ g.rhs ≠ v := by
    intro g hg
    have hnil := List.length_eq_zero_iff.mp hzero
    have hmem := List.filter_eq_nil_iff.mp hnil g hg
    simp only [decide_eq_true_eq, not_or] at hmem
    exact hmem
  obtain ⟨j_out, neg, hj_out, ho⟩ := twoDep_out_is_gate hn h2d hwf hvc hcomp
  obtain ⟨z', hz', hne⟩ := isTwoDependent_depends_on_var hn h2d hv
  -- Show `wireVal C (insertBit z' v false) w = wireVal C (insertBit z' v true) w` for all `w ≠ v`!
  have hagree : ∀ w < n + C.gates.length, w ≠ v →
      wireVal C (insertBit z' v false) w = wireVal C (insertBit z' v true) w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
        intro hw hne_v
        by_cases hwin : w < n
        · rw [wireVal_input ((insertBit_length hz' hv).trans hvc.symm) (by omega),
            wireVal_input ((insertBit_length hz' hv).trans hvc.symm) (by omega)]
          rw [lookup_insertBit_other false (by omega) (by omega) hne_v,
            lookup_insertBit_other true (by omega) (by omega) hne_v]
        · let k := w - n
          have hk : k < C.gates.length := by omega
          have hwk : w = C.varCount + k := by omega
          rw [hwk, wireVal_gate hwf _ hk, wireVal_gate hwf _ hk]
          have hng := hno_gate (C.gates[k]'hk) (List.getElem_mem hk)
          have hkw : (C.gates[k]'hk).lhs < C.varCount + k ∧ (C.gates[k]'hk).rhs < C.varCount + k := by
            simpa using hwf.2 ⟨k, hk⟩
          rw [ih _ (by omega) (by omega) hng.1, ih _ (by omega) (by omega) hng.2]
  have hev : C.eval (insertBit z' v false) = C.eval (insertBit z' v true) := by
    rw [eval_eq_wireVal_out, eval_eq_wireVal_out, ho]
    dsimp only
    rw [hagree (n + j_out) (by omega) (by omega)]
  have hf := hcomp (insertBit z' v false) (insertBit_length hz' hv)
  have ht := hcomp (insertBit z' v true) (insertBit_length hz' hv)
  exact hne (hf.symm.trans (hev.trans ht))

/-- If `C` is a `U_2` circuit computing a `Two-Dependent` function (`n ≥ 2`) and variable `v < n`
has `gateRefCount C v = 1` feeding gate `j`, then gate `j`'s other input CANNOT be an input
variable `u < n`. -/
theorem twoDep_deg1_partner_not_input {n : Nat} {f : Word → Bool}
    (hn : 2 ≤ n) (h2d : IsTwoDependent n f) {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hred : C.Reduced) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = n → C.eval z = f z)
    {v : Nat} (hv : v < n) (hv1 : gateRefCount C v ≤ 1)
    {j : Nat} (hj : j < C.gates.length) (hreads : gateReads (C.gates[j]'hj) v) :
    let g := C.gates[j]'hj
    let other := if g.lhs = v then g.rhs else g.lhs
    n ≤ other := by
  intro g other
  by_contra hlt
  have hother_lt : other < n := Nat.lt_of_not_ge hlt
  have hne_lr : g.lhs ≠ g.rhs := (hred j hj).2.1
  have hne_vo : v ≠ other := by
    dsimp only [other]; split_ifs with h
    · rw [← h]; exact hne_lr
    · exact fun heq => h heq.symm
  have hand : g.op.isAndType = true :=
    b2Op_isAndType_of_isU2_not_deg (hu g (List.getElem_mem hj)) (hred j hj).1
  -- Gate `j` is the UNIQUE gate reading `v`
  have huniq : ∀ k (hk : k < C.gates.length), k ≠ j → ¬ gateReads (C.gates[k]'hk) v := by
    intro k hk hkj hrk
    have hc := card_gateConsumers_eq_gateRefCount C v
    have hmem_j : (⟨j, hj⟩ : Fin C.gates.length) ∈ gateConsumers C v := by
      simp [gateConsumers, hreads]
    have hmem_k : (⟨k, hk⟩ : Fin C.gates.length) ∈ gateConsumers C v := by
      simp [gateConsumers, hrk]
    have h2 : 2 ≤ (gateConsumers C v).card := by
      have hneF : (⟨j, hj⟩ : Fin C.gates.length) ≠ ⟨k, hk⟩ := fun h => hkj (congrArg Fin.val h).symm
      exact Finset.one_lt_card.mpr ⟨⟨j, hj⟩, hmem_j, ⟨k, hk⟩, hmem_k, hneF⟩
    omega
  obtain ⟨j_out, neg, hj_out, ho⟩ := twoDep_out_is_gate hn h2d hwf hvc hcomp
  -- Fix `other` to its blocking value `b_blk` for gate `j`!
  let b_blk : Bool := if g.lhs = v then g.op.andFixRightVal else g.op.andFixLeftVal
  -- For ANY two inputs `z₀, z₁` of length `n` that agree everywhere except `v` and both set `other = b_blk`,
  -- gate `j` evaluates to the same constant, so EVERY wire `w ≠ v` agrees, hence `C.eval z₀ = C.eval z₁`!
  have hsame : ∀ z₀ z₁ : Word, z₀.length = n → z₁.length = n →
      (∀ u < n, u ≠ v → OracleCircuit.lookup z₀ u = OracleCircuit.lookup z₁ u) →
      OracleCircuit.lookup z₀ other = b_blk →
      OracleCircuit.lookup z₁ other = b_blk →
      C.eval z₀ = C.eval z₁ := by
    intro z₀ z₁ hz₀ hz₁ hag hb0 hb1
    have hwire : ∀ w < n + C.gates.length, w ≠ v → wireVal C z₀ w = wireVal C z₁ w := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
          intro hw hne_v
          by_cases hwin : w < n
          · rw [wireVal_input (hz₀.trans hvc.symm) (by omega),
              wireVal_input (hz₁.trans hvc.symm) (by omega)]
            exact hag w hwin hne_v
          · let k := w - n
            have hk : k < C.gates.length := by omega
            have hwk : w = C.varCount + k := by omega
            rw [hwk, wireVal_gate hwf _ hk, wireVal_gate hwf _ hk]
            by_cases hkj : k = j
            · subst hkj
              change g.op.eval (wireVal C z₀ g.lhs) (wireVal C z₀ g.rhs) =
                g.op.eval (wireVal C z₁ g.lhs) (wireVal C z₁ g.rhs)
              by_cases hgl : g.lhs = v
              · have hgr : g.rhs = other := by dsimp only [other]; simp [hgl]
                have hb : b_blk = g.op.andFixRightVal := by dsimp only [b_blk]; simp [hgl]
                have hw0 : wireVal C z₀ other = b_blk := by
                  rw [wireVal_input (hz₀.trans hvc.symm) (by omega), hb0]
                have hw1 : wireVal C z₁ other = b_blk := by
                  rw [wireVal_input (hz₁.trans hvc.symm) (by omega), hb1]
                rw [hgr, hw0, hw1, hb]
                exact (B2Op.andFixRight_spec hand _).trans (B2Op.andFixRight_spec hand _).symm
              · have hgr : g.rhs = v := hreads.resolve_left hgl
                have hgl' : g.lhs = other := by dsimp only [other]; simp [hgl]
                have hb : b_blk = g.op.andFixLeftVal := by dsimp only [b_blk]; simp [hgl]
                have hw0 : wireVal C z₀ other = b_blk := by
                  rw [wireVal_input (hz₀.trans hvc.symm) (by omega), hb0]
                have hw1 : wireVal C z₁ other = b_blk := by
                  rw [wireVal_input (hz₁.trans hvc.symm) (by omega), hb1]
                rw [hgl', hw0, hw1, hb]
                exact (B2Op.andFixLeft_spec hand _).trans (B2Op.andFixLeft_spec hand _).symm
            · have hng := huniq k hk hkj
              have hkw : (C.gates[k]'hk).lhs < C.varCount + k ∧
                  (C.gates[k]'hk).rhs < C.varCount + k := by simpa using hwf.2 ⟨k, hk⟩
              have hnl : (C.gates[k]'hk).lhs ≠ v := fun h => hng (Or.inl h)
              have hnr : (C.gates[k]'hk).rhs ≠ v := fun h => hng (Or.inr h)
              rw [ih _ (by omega) (by omega) hnl, ih _ (by omega) (by omega) hnr]
    rw [eval_eq_wireVal_out, eval_eq_wireVal_out, ho]
    dsimp only
    rw [hwire (n + j_out) (by omega) (by omega)]
  -- Contradict `IsTwoDependent n f` on pair `{v, other}`!
  rcases Nat.lt_or_gt_of_ne hne_vo with hlt_vo | hgt_vo
  · obtain ⟨z, hz, hdiff⟩ := h2d v other hlt_vo hother_lt (false, b_blk) (true, b_blk) (by simp)
    apply hdiff
    dsimp only [restrict2]
    let z₀ := insertBit (insertBit z v false) other b_blk
    let z₁ := insertBit (insertBit z v true) other b_blk
    have hv_le : v ≤ z.length := by omega
    have hlen_f : (insertBit z v false).length = n - 1 := by rw [insertBit_length_le _ hv_le]; omega
    have hlen_t : (insertBit z v true).length = n - 1 := by rw [insertBit_length_le _ hv_le]; omega
    have hz₀ : z₀.length = n := by dsimp only [z₀]; rw [insertBit_length_le _ (by omega)]; omega
    have hz₁ : z₁.length = n := by dsimp only [z₁]; rw [insertBit_length_le _ (by omega)]; omega
    rw [← hcomp z₀ hz₀, ← hcomp z₁ hz₁]
    apply hsame z₀ z₁ hz₀ hz₁
    · intro u hun huv
      by_cases huo : u = other
      · rw [huo]
        dsimp only [z₀, z₁]
        rw [lookup_insertBit_self b_blk (by omega), lookup_insertBit_self b_blk (by omega)]
      · dsimp only [z₀, z₁]
        rw [lookup_insertBit_other b_blk (by omega) (by omega) huo,
          lookup_insertBit_other b_blk (by omega) (by omega) huo]
        have hne_v' : (if u < other then u else u - 1) ≠ v := by split_ifs <;> omega
        rw [lookup_insertBit_other false hv_le (by split_ifs <;> omega) hne_v',
          lookup_insertBit_other true hv_le (by split_ifs <;> omega) hne_v']
    · exact lookup_insertBit_self b_blk (by omega)
    · exact lookup_insertBit_self b_blk (by omega)
  · obtain ⟨z, hz, hdiff⟩ := h2d other v hgt_vo hv (b_blk, false) (b_blk, true) (by simp)
    apply hdiff
    dsimp only [restrict2]
    let z₀ := insertBit (insertBit z other b_blk) v false
    let z₁ := insertBit (insertBit z other b_blk) v true
    have ho_le : other ≤ z.length := by omega
    have hlen_b : (insertBit z other b_blk).length = n - 1 := by rw [insertBit_length_le _ ho_le]; omega
    have hz₀ : z₀.length = n := by dsimp only [z₀]; rw [insertBit_length_le _ (by omega)]; omega
    have hz₁ : z₁.length = n := by dsimp only [z₁]; rw [insertBit_length_le _ (by omega)]; omega
    rw [← hcomp z₀ hz₀, ← hcomp z₁ hz₁]
    apply hsame z₀ z₁ hz₀ hz₁
    · intro u hun huv
      dsimp only [z₀, z₁]
      rw [lookup_insertBit_other false (by omega) (by omega) huv,
        lookup_insertBit_other true (by omega) (by omega) huv]
    · dsimp only [z₀]
      rw [lookup_insertBit_other false (by omega) (by omega) hne_vo.symm]
      simp only [hgt_vo, ↓reduceIte]
      exact lookup_insertBit_self b_blk ho_le
    · dsimp only [z₁]
      rw [lookup_insertBit_other true (by omega) (by omega) hne_vo.symm]
      simp only [hgt_vo, ↓reduceIte]
      exact lookup_insertBit_self b_blk ho_le

/-- **Proposition 3.4 (Part 5 — General Input-Triangle Freeness):**
In a `LexMinSD n f C` circuit for a `Two-Dependent` function `f` (`n ≥ 2`), for EVERY input
variable `x < n` and EVERY pair of gates `u < v < C.gates.length`, if gate `u` reads `x`, then
gate `v` CANNOT read BOTH `x` and `n + u`. -/
theorem lexMinSD_no_triangle {n : Nat} {f : Word → Bool}
    (hn : 2 ≤ n) (h2d : IsTwoDependent n f) {C : B2Circuit}
    (hmin : LexMinSD n f C) {x : Nat} (hx : x < n)
    {u v : Nat} (hu_lt : u < C.gates.length) (hv_lt : v < C.gates.length)
    (hreads_u : gateReads (C.gates[u]'hu_lt) x) :
    ¬ (gateReads (C.gates[v]'hv_lt) x ∧ gateReads (C.gates[v]'hv_lt) (n + u)) := by
  rintro ⟨hreads_vx, hreads_vu⟩
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hisu2 := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinSD_reduced hmin
  let gu := C.gates[u]'hu_lt
  let gv := C.gates[v]'hv_lt
  have huv_lt : u < v := by
    have hvw : gv.lhs < C.varCount + v ∧ gv.rhs < C.varCount + v := by
      simpa [gv] using hwf.2 ⟨v, hv_lt⟩
    change gv.lhs = n + u ∨ gv.rhs = n + u at hreads_vu
    rcases hreads_vu with h | h <;> omega
  -- Let `w` be the other input pin of gate `u` (distinct from `x`)
  let w := if gu.lhs = x then gu.rhs else gu.lhs
  have hgu_ne : gu.lhs ≠ gu.rhs := (hred u hu_lt).2.1
  have hgv_ne : gv.lhs ≠ gv.rhs := (hred v hv_lt).2.1
  have hwx : w ≠ x := by
    dsimp only [w]; split_ifs with h
    · rw [← h]; exact hgu_ne.symm
    · exact h
  have hw_lt : w < n + u := by
    have huw : gu.lhs < C.varCount + u ∧ gu.rhs < C.varCount + u := by
      simpa [gu] using hwf.2 ⟨u, hu_lt⟩
    dsimp only [w]; split_ifs <;> omega
  -- Crucial check: `w` CANNOT be a degree-1 input variable (since `gu` also reads `x < n`!)
  have hw_not_deg : ¬ IsDegVar C w := by
    rintro ⟨hw_in, hw1⟩
    have hreads_uw : gateReads gu w := by
      dsimp only [w]; split_ifs with h
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hnot_in := twoDep_deg1_partner_not_input hn h2d hwf hvc hred hisu2 hcomp
      (hvc ▸ hw_in) hw1 hu_lt hreads_uw
    have hpartner : (if gu.lhs = w then gu.rhs else gu.lhs) = x := by
      by_cases hgl : gu.lhs = x
      · have hw_eq : w = gu.rhs := by simp [w, hgl]
        have hne' : x ≠ gu.rhs := hgl ▸ hgu_ne
        simp only [hw_eq, hgl, hne', ↓reduceIte]
      · have hgr : gu.rhs = x := hreads_u.resolve_left hgl
        have hw_eq : w = gu.lhs := by simp [w, hgl]
        rw [hw_eq]; simp only [↓reduceIte, hgr]
    dsimp only at hnot_in
    change n ≤ (if gu.lhs = w then gu.rhs else gu.lhs) at hnot_in
    rw [hpartner] at hnot_in
    omega
  -- Construct `op_new ∈ U_2` computing `gv(x, gu(x, w))` directly on inputs `(x, w)`
  have hgu_u2 : gu.op.isU2 = true := hisu2 gu (List.getElem_mem hu_lt)
  have hgv_u2 : gv.op.isU2 = true := hisu2 gv (List.getElem_mem hv_lt)
  -- Normalize `gu` to `op0` such that `op0.eval xval wval = gu.op.eval lval rval`
  let op0 : B2Op := if gu.lhs = x then gu.op else swapOp gu.op
  have hop0_u2 : op0.isU2 = true := by
    dsimp only [op0]; split_ifs
    · exact hgu_u2
    · exact swapOp_isU2 hgu_u2
  have hop0_eval : ∀ a b : Bool,
      op0.eval a b = gu.op.eval (if gu.lhs = x then a else b) (if gu.lhs = x then b else a) := by
    intro a b; dsimp only [op0]; split_ifs <;> simp
  let op_new : B2Op :=
    if gv.lhs = x then composeTriangleLeft gv.op op0 else composeTriangleRight gv.op op0
  have hop_new_u2 : op_new.isU2 = true := by
    dsimp only [op_new]; split_ifs
    · exact composeTriangleLeft_isU2 hgv_u2 hop0_u2
    · exact composeTriangleRight_isU2 hgv_u2 hop0_u2
  let g_new : B2Gate := ⟨op_new, x, w⟩
  let C' := replaceGate C v g_new
  -- `C'` is `ValidU2For n f C'`, has `C'.size = C.size`, `degeneracy C' ≥ degeneracy C`,
  -- and strictly smaller `wireSum C' < wireSum C` (since `w < n + u`)!
  have hwf' : C'.WellFormed := by
    apply B2Circuit.wellFormed_of_forall
    · dsimp only [C', replaceGate]; rw [List.length_set]; exact hwf.1
    · intro i hi
      dsimp only [C', replaceGate] at hi ⊢
      rw [List.length_set] at hi
      by_cases hiv : i = v
      · subst hiv; rw [List.getElem_set_self]; dsimp only [g_new]; omega
      · rw [List.getElem_set_ne (Ne.symm hiv)]; exact hwf.2 ⟨i, hi⟩
  have hisu2' : C'.IsU2 := by
    intro g hg
    dsimp only [C', replaceGate] at hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    rw [List.length_set] at hi
    by_cases hiv : i = v
    · subst hiv; rw [List.getElem_set_self]; exact hop_new_u2
    · rw [List.getElem_set_ne (Ne.symm hiv)]; exact hisu2 _ (List.getElem_mem hi)
  have hev' : ∀ z, z.length = n → C'.eval z = f z := by
    intro z hz
    rw [replaceGate_eval hv_lt g_new z]
    · exact hcomp z hz
    · dsimp only
      let p := evalB2Gates (C.gates.take v) (padInput C.varCount z)
      have hp_agree : ∀ k < n + v, OracleCircuit.lookup p k = wireVal C z k := by
        intro k hk
        dsimp only [p, wireVal]
        have h1 : C.gates = C.gates.take v ++ C.gates.drop v := (List.take_append_drop v C.gates).symm
        conv_rhs => rw [h1, evalB2Gates_append]
        exact (evalB2Gates_prefix _ _ (by
          rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hv_lt)]; omega)).symm
      have hx_v : x < n + v := by omega
      have hw_v : w < n + v := by omega
      have hnu_v : n + u < n + v := by omega
      rw [hp_agree x hx_v, hp_agree w hw_v]
      have hgv_l : gv.lhs < n + v := by
        have h := hwf.2 ⟨v, hv_lt⟩; simp only [hvc] at h; exact h.1
      have hgv_r : gv.rhs < n + v := by
        have h := hwf.2 ⟨v, hv_lt⟩; simp only [hvc] at h; exact h.2
      rw [hp_agree gv.lhs hgv_l, hp_agree gv.rhs hgv_r]
      have hgu_val : wireVal C z (n + u) = op0.eval (wireVal C z x) (wireVal C z w) := by
        rw [← hvc, wireVal_gate hwf z hu_lt, hop0_eval]
        by_cases hgl : gu.lhs = x
        · have hgr : gu.rhs = w := by dsimp only [w]; simp [hgl]
          change gu.op.eval (wireVal C z gu.lhs) (wireVal C z gu.rhs) =
            gu.op.eval (if gu.lhs = x then wireVal C z x else wireVal C z w)
              (if gu.lhs = x then wireVal C z w else wireVal C z x)
          simp only [hgl, ↓reduceIte]; rw [hgr]
        · have hgr : gu.rhs = x := hreads_u.resolve_left hgl
          have hgl' : gu.lhs = w := by dsimp only [w]; simp [hgl]
          change gu.op.eval (wireVal C z gu.lhs) (wireVal C z gu.rhs) =
            gu.op.eval (if gu.lhs = x then wireVal C z x else wireVal C z w)
              (if gu.lhs = x then wireVal C z w else wireVal C z x)
          simp only [hgl, ↓reduceIte]; rw [hgl', hgr]
      dsimp only [g_new, op_new]
      by_cases hgvl : gv.lhs = x
      · have hgvr : gv.rhs = n + u := by
          rcases hreads_vu with h | h
          · rw [hgvl] at h; omega
          · exact h
        change (if gv.lhs = x then composeTriangleLeft gv.op op0 else composeTriangleRight gv.op op0).eval
            (wireVal C z x) (wireVal C z w) =
          gv.op.eval (wireVal C z gv.lhs) (wireVal C z gv.rhs)
        simp only [hgvl, ↓reduceIte, eval_composeTriangleLeft]; rw [hgvr, hgu_val]
      · have hgvr : gv.rhs = x := hreads_vx.resolve_left hgvl
        have hgvl' : gv.lhs = n + u := by
          rcases hreads_vu with h | h
          · exact h
          · rw [hgvr] at h; omega
        change (if gv.lhs = x then composeTriangleLeft gv.op op0 else composeTriangleRight gv.op op0).eval
            (wireVal C z x) (wireVal C z w) =
          gv.op.eval (wireVal C z gv.lhs) (wireVal C z gv.rhs)
        simp only [hgvl, ↓reduceIte, eval_composeTriangleRight]; rw [hgvl', hgvr, hgu_val]
  -- `degeneracy C' ≥ degeneracy C` since the ONLY wire gaining a reference is `w`, which is NOT in `degVarFinset C`!
  have hdeg_ge : degeneracy C ≤ degeneracy C' := by
    rw [← card_degVarFinset_eq_degeneracy C, ← card_degVarFinset_eq_degeneracy C']
    have hsub : degVarFinset C ⊆ degVarFinset C' := by
      intro y hy
      rw [mem_degVarFinset_iff_of_reduced hred] at hy
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hyw : y.val ≠ w := fun h => hw_not_deg ⟨h ▸ y.isLt, h ▸ hy⟩
      have hnd_le : ndGateRefCount C' y.val ≤ gateRefCount C' y.val :=
        ndGateRefCount_le_gateRefCount C' y.val
      -- Show `gateRefCount C' y.val ≤ gateRefCount C y.val`
      rw [← card_gateConsumers_eq_gateRefCount C' y.val] at hnd_le
      rw [← card_gateConsumers_eq_gateRefCount C y.val] at hy
      have hlen' : C'.gates.length = C.gates.length := replaceGate_size C v g_new
      have hcsub : (gateConsumers C' y.val).map
          ⟨fun j : Fin C'.gates.length => ⟨j.val, hlen' ▸ j.isLt⟩,
           fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ ⊆ gateConsumers C y.val := by
        intro j hj
        obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
        have hj'_r : gateReads (C'.gates[j'.val]'j'.isLt) y.val := (Finset.mem_filter.mp hj').2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        let gs' := C.gates.set v g_new
        have hj'_lt : j'.val < gs'.length := j'.isLt
        have hj'_ltC : j'.val < C.gates.length := by rw [← hlen']; exact j'.isLt
        dsimp only [C', replaceGate, gateReads] at hj'_r
        change (gs'[j'.val]'hj'_lt).lhs = y.val ∨ (gs'[j'.val]'hj'_lt).rhs = y.val at hj'_r
        by_cases hjv : j'.val = v
        · have hjv' : gs'[j'.val]'hj'_lt = g_new := by
            dsimp only [gs']; simp only [hjv, List.getElem_set_self]
          rw [hjv'] at hj'_r
          dsimp only [g_new] at hj'_r
          rcases hj'_r with hxy | hwy
          · rw [← hxy]
            have hge : C.gates[j'.val]'hj'_ltC = C.gates[v]'hv_lt := by congr 1
            change gateReads (C.gates[j'.val]'hj'_ltC) x
            rw [hge]; exact hreads_vx
          · exact absurd hwy.symm hyw
        · have hne' : gs'[j'.val]'hj'_lt = C.gates[j'.val]'hj'_ltC := by
            dsimp only [gs']; rw [List.getElem_set_ne (Ne.symm hjv)]
          rw [hne'] at hj'_r
          exact hj'_r
      have hle := Finset.card_le_card hcsub
      rw [Finset.card_map] at hle
      omega
    exact Finset.card_le_card hsub
  have hsz_eq : C'.size = C.size := replaceGate_size C v g_new
  have hsd_le : sdMeasure C' ≤ sdMeasure C := by
    dsimp only [sdMeasure]; rw [hsz_eq]; omega
  have hws_lt : wireSum C' < wireSum C := by
    apply replaceGate_wireSum_lt hv_lt g_new
    dsimp only [g_new]
    change x + w < gv.lhs + gv.rhs
    rcases hreads_vx with hlx | hrx
    · rcases hreads_vu with hlu | hru
      · rw [hlx] at hlu; omega
      · rw [hlx, hru]; omega
    · rcases hreads_vu with hlu | hru
      · rw [hrx, hlu]; omega
      · rw [hrx] at hru; omega
  have hvalid' : ValidU2For n f C' := ⟨hwf', hvc, hisu2', hev'⟩
  rcases hmin.2 C' hvalid' with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩ <;> omega

/-! ## Section 2: Structural Theorems of Strongly-Two-Dependent Circuits (Props. 3.1–3.5) -/

/-- **Finite `U_2` Gate-Pair Pigeonhole Lemma:**
Any two non-degenerate `U_2` (`AND`-type) operations `op₁, op₂` on a pair of Boolean inputs
`(a, b)` collide on some pair of distinct input settings `p₁ ≠ p₂ ∈ {false, true}²`. -/
theorem u2_pair_has_collision {op₁ op₂ : B2Op}
    (h₁ : op₁.isAndType = true) (h₂ : op₂.isAndType = true) :
    ∃ p₁ p₂ : Bool × Bool, p₁ ≠ p₂ ∧
      op₁.eval p₁.1 p₁.2 = op₁.eval p₂.1 p₂.2 ∧
      op₂.eval p₁.1 p₁.2 = op₂.eval p₂.1 p₂.2 := by
  have hall : ∀ o₁ ∈ allAndTypeOps, ∀ o₂ ∈ allAndTypeOps,
      ([(false, false), (false, true), (true, false), (true, true)].any fun p₁ =>
        [(false, false), (false, true), (true, false), (true, true)].any fun p₂ =>
          decide (p₁ ≠ p₂) &&
          (o₁.eval p₁.1 p₁.2 == o₁.eval p₂.1 p₂.2) &&
          (o₂.eval p₁.1 p₁.2 == o₂.eval p₂.1 p₂.2)) = true := by
    decide
  have hmem := hall op₁ (List.mem_filter.mpr ⟨mem_allB2Ops op₁, h₁⟩)
    op₂ (List.mem_filter.mpr ⟨mem_allB2Ops op₂, h₂⟩)
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmem
  rcases hmem with ⟨p₁, _, p₂, _, ⟨hne, he1⟩, he2⟩
  exact ⟨p₁, p₂, hne, he1, he2⟩

/-- `swapOp` preserves `isAndType`. -/
theorem swapOp_isAndType {op : B2Op} (h : op.isAndType = true) : (swapOp op).isAndType = true := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Proposition 3.1 (`twoDep_no_shared_deg2_pair`):**
In any reduced `U_2` circuit `C` computing a `Two-Dependent` function `f` (`n ≥ 2`), there do NOT
exist two distinct input variables `x₁ ≠ x₂ < n` with `gateConsumers C x₁ = gateConsumers C x₂` of
cardinality `2` (i.e., `OUT_C(x₁) = OUT_C(x₂) = {g₁, g₂}`). -/
theorem twoDep_no_shared_deg2_pair {n : Nat} {f : Word → Bool}
    (hn : 2 ≤ n) (h2d : IsTwoDependent n f) {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hred : C.Reduced) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = n → C.eval z = f z)
    {x₁ x₂ : Nat} (hx₁ : x₁ < n) (hx₂ : x₂ < n) (hne : x₁ ≠ x₂)
    {j₁ j₂ : Nat} (hj₁ : j₁ < C.gates.length) (hj₂ : j₂ < C.gates.length)
    (h1 : gateConsumers C x₁ = {⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩})
    (h2 : gateConsumers C x₂ = {⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩}) : False := by
  let g₁ := C.gates[j₁]'hj₁
  let g₂ := C.gates[j₂]'hj₂
  have hreads1 : gateReads g₁ x₁ ∧ gateReads g₁ x₂ := by
    have m1 : (⟨j₁, hj₁⟩ : Fin C.gates.length) ∈ gateConsumers C x₁ := by rw [h1]; simp
    have m2 : (⟨j₁, hj₁⟩ : Fin C.gates.length) ∈ gateConsumers C x₂ := by rw [h2]; simp
    exact ⟨(Finset.mem_filter.mp m1).2, (Finset.mem_filter.mp m2).2⟩
  have hreads2 : gateReads g₂ x₁ ∧ gateReads g₂ x₂ := by
    have m1 : (⟨j₂, hj₂⟩ : Fin C.gates.length) ∈ gateConsumers C x₁ := by rw [h1]; simp
    have m2 : (⟨j₂, hj₂⟩ : Fin C.gates.length) ∈ gateConsumers C x₂ := by rw [h2]; simp
    exact ⟨(Finset.mem_filter.mp m1).2, (Finset.mem_filter.mp m2).2⟩
  -- Normalize `g₁, g₂` as non-degenerate `U_2` (`AND`-type) binary functions of `(x₁, x₂)`
  let op₁ : B2Op := if g₁.lhs = x₁ then g₁.op else swapOp g₁.op
  let op₂ : B2Op := if g₂.lhs = x₁ then g₂.op else swapOp g₂.op
  have hg1_and : g₁.op.isAndType = true :=
    b2Op_isAndType_of_isU2_not_deg (hu g₁ (List.getElem_mem hj₁)) (hred j₁ hj₁).1
  have hg2_and : g₂.op.isAndType = true :=
    b2Op_isAndType_of_isU2_not_deg (hu g₂ (List.getElem_mem hj₂)) (hred j₂ hj₂).1
  have hop₁_and : op₁.isAndType = true := by
    dsimp only [op₁]; split_ifs
    · exact hg1_and
    · exact swapOp_isAndType hg1_and
  have hop₂_and : op₂.isAndType = true := by
    dsimp only [op₂]; split_ifs
    · exact hg2_and
    · exact swapOp_isAndType hg2_and
  obtain ⟨p₁, p₂, hpne, heq₁, heq₂⟩ := u2_pair_has_collision hop₁_and hop₂_and
  -- Show `C.eval z₀ = C.eval z₁` whenever `z₀, z₁` set `(x₁, x₂)` to `p₁, p₂` and agree elsewhere!
  obtain ⟨j_out, neg, hj_out, ho⟩ := twoDep_out_is_gate hn h2d hwf hvc hcomp
  have hg1_pins : (g₁.lhs = x₁ ∧ g₁.rhs = x₂) ∨ (g₁.lhs = x₂ ∧ g₁.rhs = x₁) := by
    rcases hreads1.1 with hl1 | hr1 <;> rcases hreads1.2 with hl2 | hr2
    · exact absurd (hl1.symm.trans hl2) hne
    · exact Or.inl ⟨hl1, hr2⟩
    · exact Or.inr ⟨hl2, hr1⟩
    · exact absurd (hr1.symm.trans hr2) hne
  have hg2_pins : (g₂.lhs = x₁ ∧ g₂.rhs = x₂) ∨ (g₂.lhs = x₂ ∧ g₂.rhs = x₁) := by
    rcases hreads2.1 with hl1 | hr1 <;> rcases hreads2.2 with hl2 | hr2
    · exact absurd (hl1.symm.trans hl2) hne
    · exact Or.inl ⟨hl1, hr2⟩
    · exact Or.inr ⟨hl2, hr1⟩
    · exact absurd (hr1.symm.trans hr2) hne
  have hsame : ∀ z₀ z₁ : Word, z₀.length = n → z₁.length = n →
      (∀ u < n, u ≠ x₁ → u ≠ x₂ → OracleCircuit.lookup z₀ u = OracleCircuit.lookup z₁ u) →
      OracleCircuit.lookup z₀ x₁ = p₁.1 → OracleCircuit.lookup z₀ x₂ = p₁.2 →
      OracleCircuit.lookup z₁ x₁ = p₂.1 → OracleCircuit.lookup z₁ x₂ = p₂.2 →
      C.eval z₀ = C.eval z₁ := by
    intro z₀ z₁ hz₀ hz₁ hag hx10 hx20 hx11 hx21
    have hwire : ∀ w < n + C.gates.length, w ≠ x₁ → w ≠ x₂ →
        wireVal C z₀ w = wireVal C z₁ w := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
          intro hw hwx1 hwx2
          by_cases hwin : w < n
          · rw [wireVal_input (hz₀.trans hvc.symm) (by omega),
              wireVal_input (hz₁.trans hvc.symm) (by omega)]
            exact hag w hwin hwx1 hwx2
          · let k := w - n
            have hk : k < C.gates.length := by omega
            have hwk : w = C.varCount + k := by omega
            rw [hwk, wireVal_gate hwf _ hk, wireVal_gate hwf _ hk]
            by_cases hk1 : k = j₁
            · subst hk1
              change g₁.op.eval (wireVal C z₀ g₁.lhs) (wireVal C z₀ g₁.rhs) =
                g₁.op.eval (wireVal C z₁ g₁.lhs) (wireVal C z₁ g₁.rhs)
              rcases hg1_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩
              · rw [hl, hr, wireVal_input (hz₀.trans hvc.symm) (by omega),
                  wireVal_input (hz₀.trans hvc.symm) (by omega),
                  wireVal_input (hz₁.trans hvc.symm) (by omega),
                  wireVal_input (hz₁.trans hvc.symm) (by omega), hx10, hx20, hx11, hx21]
                simpa only [op₁, hl, ↓reduceIte] using heq₁
              · rw [hl, hr, wireVal_input (hz₀.trans hvc.symm) (by omega),
                  wireVal_input (hz₀.trans hvc.symm) (by omega),
                  wireVal_input (hz₁.trans hvc.symm) (by omega),
                  wireVal_input (hz₁.trans hvc.symm) (by omega), hx10, hx20, hx11, hx21]
                have hne' : ¬ (g₁.lhs = x₁) := by rw [hl]; exact hne.symm
                simpa only [op₁, hne', ↓reduceIte, eval_swapOp] using heq₁
            · by_cases hk2 : k = j₂
              · subst hk2
                change g₂.op.eval (wireVal C z₀ g₂.lhs) (wireVal C z₀ g₂.rhs) =
                  g₂.op.eval (wireVal C z₁ g₂.lhs) (wireVal C z₁ g₂.rhs)
                rcases hg2_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩
                · rw [hl, hr, wireVal_input (hz₀.trans hvc.symm) (by omega),
                    wireVal_input (hz₀.trans hvc.symm) (by omega),
                    wireVal_input (hz₁.trans hvc.symm) (by omega),
                    wireVal_input (hz₁.trans hvc.symm) (by omega), hx10, hx20, hx11, hx21]
                  simpa only [op₂, hl, ↓reduceIte] using heq₂
                · rw [hl, hr, wireVal_input (hz₀.trans hvc.symm) (by omega),
                    wireVal_input (hz₀.trans hvc.symm) (by omega),
                    wireVal_input (hz₁.trans hvc.symm) (by omega),
                    wireVal_input (hz₁.trans hvc.symm) (by omega), hx10, hx20, hx11, hx21]
                  have hne' : ¬ (g₂.lhs = x₁) := by rw [hl]; exact hne.symm
                  simpa only [op₂, hne', ↓reduceIte, eval_swapOp] using heq₂
              · have hnk1 : ¬ gateReads (C.gates[k]'hk) x₁ := by
                  intro hr
                  have hmem : (⟨k, hk⟩ : Fin C.gates.length) ∈ gateConsumers C x₁ := by
                    simp [gateConsumers, hr]
                  rw [h1] at hmem
                  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
                  rcases hmem with h | h <;> [exact hk1 h; exact hk2 h]
                have hnk2 : ¬ gateReads (C.gates[k]'hk) x₂ := by
                  intro hr
                  have hmem : (⟨k, hk⟩ : Fin C.gates.length) ∈ gateConsumers C x₂ := by
                    simp [gateConsumers, hr]
                  rw [h2] at hmem
                  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
                  rcases hmem with h | h <;> [exact hk1 h; exact hk2 h]
                have hkw : (C.gates[k]'hk).lhs < C.varCount + k ∧
                    (C.gates[k]'hk).rhs < C.varCount + k := by simpa using hwf.2 ⟨k, hk⟩
                rw [ih _ (by omega) (by omega) (fun h => hnk1 (Or.inl h)) (fun h => hnk2 (Or.inl h)),
                  ih _ (by omega) (by omega) (fun h => hnk1 (Or.inr h)) (fun h => hnk2 (Or.inr h))]
    rw [eval_eq_wireVal_out, eval_eq_wireVal_out, ho]
    dsimp only
    rw [hwire (n + j_out) (by omega) (by omega) (by omega)]
  -- Contradict `IsTwoDependent n f` on `{x₁, x₂}`
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨z, hz, hdiff⟩ := h2d x₁ x₂ hlt hx₂ p₁ p₂ hpne
    apply hdiff
    dsimp only [restrict2]
    let z₀ := insertBit (insertBit z x₁ p₁.1) x₂ p₁.2
    let z₁ := insertBit (insertBit z x₁ p₂.1) x₂ p₂.2
    have hx1_le : x₁ ≤ z.length := by omega
    have hz₀ : z₀.length = n := by
      dsimp only [z₀]; rw [insertBit_length_le _ (by rw [insertBit_length_le _ hx1_le]; omega),
        insertBit_length_le _ hx1_le]; omega
    have hz₁ : z₁.length = n := by
      dsimp only [z₁]; rw [insertBit_length_le _ (by rw [insertBit_length_le _ hx1_le]; omega),
        insertBit_length_le _ hx1_le]; omega
    rw [← hcomp z₀ hz₀, ← hcomp z₁ hz₁]
    apply hsame z₀ z₁ hz₀ hz₁
    · intro u hun hux1 hux2
      dsimp only [z₀, z₁]
      rw [lookup_insertBit_other p₁.2 (by rw [insertBit_length_le _ hx1_le]; omega)
          (by rw [insertBit_length_le _ hx1_le]; omega) hux2,
        lookup_insertBit_other p₂.2 (by rw [insertBit_length_le _ hx1_le]; omega)
          (by rw [insertBit_length_le _ hx1_le]; omega) hux2]
      have hne1 : (if u < x₂ then u else u - 1) ≠ x₁ := by split_ifs <;> omega
      rw [lookup_insertBit_other p₁.1 hx1_le (by split_ifs <;> omega) hne1,
        lookup_insertBit_other p₂.1 hx1_le (by split_ifs <;> omega) hne1]
    · dsimp only [z₀]
      rw [lookup_insertBit_other p₁.2 (by rw [insertBit_length_le _ hx1_le]; omega)
        (by rw [insertBit_length_le _ hx1_le]; omega) hne]
      simp only [hlt, ↓reduceIte]; exact lookup_insertBit_self p₁.1 hx1_le
    · exact lookup_insertBit_self p₁.2 (by rw [insertBit_length_le _ hx1_le]; omega)
    · dsimp only [z₁]
      rw [lookup_insertBit_other p₂.2 (by rw [insertBit_length_le _ hx1_le]; omega)
        (by rw [insertBit_length_le _ hx1_le]; omega) hne]
      simp only [hlt, ↓reduceIte]; exact lookup_insertBit_self p₂.1 hx1_le
    · exact lookup_insertBit_self p₂.2 (by rw [insertBit_length_le _ hx1_le]; omega)
  · obtain ⟨z, hz, hdiff⟩ := h2d x₂ x₁ hgt hx₁ (p₁.2, p₁.1) (p₂.2, p₂.1)
      (fun h => hpne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
    apply hdiff
    dsimp only [restrict2]
    let z₀ := insertBit (insertBit z x₂ p₁.2) x₁ p₁.1
    let z₁ := insertBit (insertBit z x₂ p₂.2) x₁ p₂.1
    have hx2_le : x₂ ≤ z.length := by omega
    have hz₀ : z₀.length = n := by
      dsimp only [z₀]; rw [insertBit_length_le _ (by rw [insertBit_length_le _ hx2_le]; omega),
        insertBit_length_le _ hx2_le]; omega
    have hz₁ : z₁.length = n := by
      dsimp only [z₁]; rw [insertBit_length_le _ (by rw [insertBit_length_le _ hx2_le]; omega),
        insertBit_length_le _ hx2_le]; omega
    rw [← hcomp z₀ hz₀, ← hcomp z₁ hz₁]
    apply hsame z₀ z₁ hz₀ hz₁
    · intro u hun hux1 hux2
      dsimp only [z₀, z₁]
      rw [lookup_insertBit_other p₁.1 (by rw [insertBit_length_le _ hx2_le]; omega)
          (by rw [insertBit_length_le _ hx2_le]; omega) hux1,
        lookup_insertBit_other p₂.1 (by rw [insertBit_length_le _ hx2_le]; omega)
          (by rw [insertBit_length_le _ hx2_le]; omega) hux1]
      have hne2 : (if u < x₁ then u else u - 1) ≠ x₂ := by split_ifs <;> omega
      rw [lookup_insertBit_other p₁.2 hx2_le (by split_ifs <;> omega) hne2,
        lookup_insertBit_other p₂.2 hx2_le (by split_ifs <;> omega) hne2]
    · exact lookup_insertBit_self p₁.1 (by rw [insertBit_length_le _ hx2_le]; omega)
    · dsimp only [z₀]
      rw [lookup_insertBit_other p₁.1 (by rw [insertBit_length_le _ hx2_le]; omega)
        (by rw [insertBit_length_le _ hx2_le]; omega) hne.symm]
      simp only [hgt, ↓reduceIte]; exact lookup_insertBit_self p₁.2 hx2_le
    · exact lookup_insertBit_self p₂.1 (by rw [insertBit_length_le _ hx2_le]; omega)
    · dsimp only [z₁]
      rw [lookup_insertBit_other p₂.1 (by rw [insertBit_length_le _ hx2_le]; omega)
        (by rw [insertBit_length_le _ hx2_le]; omega) hne.symm]
      simp only [hgt, ↓reduceIte]; exact lookup_insertBit_self p₂.2 hx2_le

/-- **Proposition 3.2 (`stronglyTwoDep_var_reaches_out`):**
If `f` is `(n, k)`-Strongly-Two-Dependent (`2 ≤ k`), `C` computes `f`, `θ` fixes at most `n - k`
variables, and `x` is free (`θ x = none`), then `reachesUnblocked C θ x.val outWire = true`. -/
theorem stronglyTwoDep_var_reaches_out {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hstd : IsStronglyTwoDependent n k f) {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hcomp : ∀ z, z.length = n → C.eval z = f z)
    (θ : PartialAssign C.varCount) (hcnt : θ.fixedCount + k ≤ n)
    {x : Fin C.varCount} (hx : θ x = none)
    {j_out : Nat} {neg : Bool} (hj_out : j_out < C.gates.length)
    (ho : C.out = .wire (n + j_out) neg) :
    reachesUnblocked C θ x.val (n + j_out) = true := by
  subst hvc
  by_contra hfalse
  have hnr : reachesUnblocked C θ x.val (C.varCount + j_out) = false := by
    cases h : reachesUnblocked C θ x.val (C.varCount + j_out) <;> simp_all
  -- Pick another free variable `y ≠ x` (exists because `C.varCount - θ.fixedCount ≥ k ≥ 2`!)
  have hfree_ge2 : 2 ≤ (Finset.univ \ θ.fixedSet).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp only [PartialAssign.fixedCount] at hcnt; omega
  have hex_y : ∃ y : Fin C.varCount, y ≠ x ∧ θ y = none := by
    have hgt1 : 1 < (Finset.univ \ θ.fixedSet).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
    have hnone : ∀ z ∈ Finset.univ \ θ.fixedSet, θ z = none := by
      intro z hz
      have hnot : z ∉ θ.fixedSet := (Finset.mem_sdiff.mp hz).2
      simp only [PartialAssign.fixedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases hz' : θ z <;> simp_all
    by_cases hax : a = x
    · exact ⟨b, fun h => hab (hax.trans h.symm), hnone b hb⟩
    · exact ⟨a, hax, hnone a ha⟩
  obtain ⟨y, hyx, hy⟩ := hex_y
  obtain ⟨u, hdiff⟩ := isStronglyTwoDependent_partialAssign hstd θ hcnt hyx.symm hx hy
    (false, false) (true, false) (by decide)
  apply hdiff
  let u₁ : Fin C.varCount → Bool := fun z => if z = x then false else if z = y then false else u z
  let u₂ : Fin C.varCount → Bool := fun z => if z = x then true else if z = y then false else u z
  have hcomp1 : ((θ.set x false).set y false).complete u = θ.complete u₁ := by
    apply List.ext_getElem (by simp [PartialAssign.complete_length])
    intro r hr1 hr2
    rw [← lookup_eq_getElem hr1, ← lookup_eq_getElem hr2]
    have hrc : r < C.varCount := by rw [PartialAssign.complete_length] at hr1; exact hr1
    rw [PartialAssign.lookup_complete _ _ ⟨r, hrc⟩, PartialAssign.lookup_complete _ _ ⟨r, hrc⟩]
    by_cases hry : (⟨r, hrc⟩ : Fin C.varCount) = y
    · rw [hry]; simp [PartialAssign.set, hy, u₁, hyx]
    · by_cases hrx : (⟨r, hrc⟩ : Fin C.varCount) = x
      · rw [hrx]; simp [PartialAssign.set, hx, u₁, hyx.symm]
      · simp [PartialAssign.set, hry, hrx, u₁]
  have hcomp2 : ((θ.set x true).set y false).complete u = θ.complete u₂ := by
    apply List.ext_getElem (by simp [PartialAssign.complete_length])
    intro r hr1 hr2
    rw [← lookup_eq_getElem hr1, ← lookup_eq_getElem hr2]
    have hrc : r < C.varCount := by rw [PartialAssign.complete_length] at hr1; exact hr1
    rw [PartialAssign.lookup_complete _ _ ⟨r, hrc⟩, PartialAssign.lookup_complete _ _ ⟨r, hrc⟩]
    by_cases hry : (⟨r, hrc⟩ : Fin C.varCount) = y
    · rw [hry]; simp [PartialAssign.set, hy, u₂, hyx]
    · by_cases hrx : (⟨r, hrc⟩ : Fin C.varCount) = x
      · rw [hrx]; simp [PartialAssign.set, hx, u₂, hyx.symm]
      · simp [PartialAssign.set, hry, hrx, u₂]
  rw [hcomp1, hcomp2,
    ← hcomp _ (PartialAssign.complete_length θ u₁),
    ← hcomp _ (PartialAssign.complete_length θ u₂),
    eval_eq_wireVal_out, eval_eq_wireVal_out, ho]
  dsimp only
  rw [wireVal_indep_of_not_reachesUnblocked hwf θ x u₁ u₂
    (fun z hzx => by simp [u₁, u₂, hzx]) (C.varCount + j_out) (by omega) hnr]

/-- **Corollary 3.3 (`stronglyTwoDep_degGate_fanin_gt`):**
In a `LexMinSD` circuit computing an `(n, k)`-Strongly-Two-Dependent function (`2 ≤ k`), if input
variable `x < n` has `gateRefCount C x = 1` feeding gate `j`, and `w` is the other input wire of
gate `j`, then `n - k < (faninVars C w).card`. -/
theorem stronglyTwoDep_degGate_fanin_gt {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    {x : Fin C.varCount} (hx1 : gateRefCount C x.val ≤ 1)
    {j : Nat} (hj : j < C.gates.length) (hreads : gateReads (C.gates[j]'hj) x.val) :
    let g := C.gates[j]'hj
    let w := if g.lhs = x.val then g.rhs else g.lhs
    n - k < (faninVars C w).card := by
  intro g w
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep hkn hstd
  have hne_lr : g.lhs ≠ g.rhs := (hred j hj).2.1
  have hand : g.op.isAndType = true :=
    b2Op_isAndType_of_isU2_not_deg (hu g (List.getElem_mem hj)) (hred j hj).1
  have hw_lt : w < C.varCount + j := by
    have hjw := hwf.2 ⟨j, hj⟩
    dsimp only [w]; split_ifs <;> [exact hjw.2; exact hjw.1]
  -- Gate `j` is the unique gate reading `x.val`
  have huniq : ∀ m (hm : m < C.gates.length), m ≠ j → ¬ gateReads (C.gates[m]'hm) x.val := by
    intro m hm hmj hrm
    have hc := card_gateConsumers_eq_gateRefCount C x.val
    have h2 : 2 ≤ (gateConsumers C x.val).card :=
      Finset.one_lt_card.mpr ⟨⟨j, hj⟩, by simp [gateConsumers, hreads],
        ⟨m, hm⟩, by simp [gateConsumers, hrm], fun h => hmj (congrArg Fin.val h).symm⟩
    omega
  -- Therefore `x ∉ faninVars C w` (since `w < C.varCount + j` cannot read `x`!)
  have hx_not_fv : x ∉ faninVars C w := by
    have haux : ∀ u < C.varCount + j, u ≠ x.val → x ∉ faninVars C u := by
      intro u
      induction u using Nat.strong_induction_on with
      | _ u ih =>
          intro hu_lt hux
          unfold faninVars
          by_cases huin : u < C.varCount
          · simp only [huin, ↓reduceDIte, Finset.mem_singleton]
            intro h; exact hux (congrArg Fin.val h).symm
          · simp only [huin, ↓reduceDIte]
            have hm : u - C.varCount < C.gates.length := by omega
            have hmw : (C.gates[u - C.varCount]'hm).lhs < u ∧
                (C.gates[u - C.varCount]'hm).rhs < u := by
              have h : (C.gates[u - C.varCount]'hm).lhs < C.varCount + (u - C.varCount) ∧
                  (C.gates[u - C.varCount]'hm).rhs < C.varCount + (u - C.varCount) := by
                simpa using hwf.2 ⟨u - C.varCount, hm⟩
              exact ⟨by omega, by omega⟩
            simp only [hm, hmw, and_self, ↓reduceDIte, Finset.mem_union, not_or]
            have hne_j : u - C.varCount ≠ j := by omega
            have hnr := huniq (u - C.varCount) hm hne_j
            exact ⟨ih _ hmw.1 (by omega) (fun h => hnr (Or.inl h)),
              ih _ hmw.2 (by omega) (fun h => hnr (Or.inr h))⟩
    have hwx : w ≠ x.val := by
      dsimp only [w]; split_ifs with h
      · rw [← h]; exact hne_lr.symm
      · exact h
    exact haux w hw_lt hwx
  -- By contradiction, assume `(faninVars C w).card ≤ n - k`
  by_contra hle
  have hcard_le : (faninVars C w).card + k ≤ n := by omega
  -- Find an input `z` making `wireVal C z w = b_blk` (blocking gate `j`!)
  let b_blk : Bool := if g.lhs = x.val then g.op.andFixRightVal else g.op.andFixLeftVal
  have hex_z : ∃ z : Word, z.length = n ∧ wireVal C z w = b_blk := by
    by_cases hwin : w < C.varCount
    · refine ⟨setBit (List.replicate n false) w b_blk, by simp, ?_⟩
      rw [wireVal_input (by simp [hvc]) hwin,
        lookup_setBit (by rw [List.length_replicate, ← hvc]; exact hwin)]
      simp
    · let kw := w - C.varCount
      have hkw : kw < C.gates.length := by omega
      obtain ⟨z, hz, hne_c⟩ := lexMinSD_no_sem_const hmin hkw (!b_blk)
      refine ⟨z, hz, ?_⟩
      have hev_kw : wireVal C z w = (C.gates[kw]'hkw).op.eval
          (OracleCircuit.lookup (evalB2Gates (C.gates.take kw) (padInput C.varCount z))
            (C.gates[kw]'hkw).lhs)
          (OracleCircuit.lookup (evalB2Gates (C.gates.take kw) (padInput C.varCount z))
            (C.gates[kw]'hkw).rhs) := by
        have hwk : w = C.varCount + kw := by omega
        rw [hwk, wireVal_gate hwf z hkw]
        have hp_agree : ∀ u < C.varCount + kw,
            wireVal C z u =
              OracleCircuit.lookup (evalB2Gates (C.gates.take kw) (padInput C.varCount z)) u := by
          intro u hu_lt
          dsimp only [wireVal]
          have h1 : C.gates = C.gates.take kw ++ C.gates.drop kw :=
            (List.take_append_drop kw C.gates).symm
          conv_lhs => rw [h1, evalB2Gates_append]
          exact evalB2Gates_prefix _ _ (by
            rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hkw)]; omega)
        have hgkw : (C.gates[kw]'hkw).lhs < C.varCount + kw ∧
            (C.gates[kw]'hkw).rhs < C.varCount + kw := by simpa using hwf.2 ⟨kw, hkw⟩
        rw [hp_agree _ hgkw.1, hp_agree _ hgkw.2]
      rw [hev_kw]
      cases hb : b_blk <;> rw [hb] at hne_c <;>
        cases hval : (C.gates[kw]'hkw).op.eval
          (OracleCircuit.lookup (evalB2Gates (C.gates.take kw) (padInput C.varCount z))
            (C.gates[kw]'hkw).lhs)
          (OracleCircuit.lookup (evalB2Gates (C.gates.take kw) (padInput C.varCount z))
            (C.gates[kw]'hkw).rhs) <;> simp_all
  obtain ⟨z, hz, hw_val⟩ := hex_z
  -- Fix ONLY `faninVars C w` to their values in `z`; this blocks gate `j`, cutting ALL paths from `x`!
  let θ : PartialAssign C.varCount := fun v =>
    if v ∈ faninVars C w then some (OracleCircuit.lookup z v.val) else none
  have hθ_cnt : θ.fixedCount = (faninVars C w).card := by
    dsimp only [PartialAssign.fixedCount, PartialAssign.fixedSet]
    congr 1; ext v; simp [θ]
  have hθ_x : θ x = none := by simp [θ, hx_not_fv]
  have hprop_w : propWire C θ w = some b_blk := by
    rw [← hw_val]
    exact propWire_eq_some_of_faninVars_fixed hwf θ z (hvc.symm ▸ hz) w (by omega)
      (fun v hv => by simp [θ, hv])
  have hprop_j_some : (propWire C θ (C.varCount + j)).isSome = true := by
    rw [propWire_gate hwf θ hj]
    by_cases hgl : g.lhs = x.val
    · have hgr : g.rhs = w := by dsimp only [w]; simp [hgl]
      have hb : b_blk = g.op.andFixRightVal := by dsimp only [b_blk]; simp [hgl]
      have hc : (g.op.fixRight g.op.andFixRightVal).isConst = true :=
        fixRight_andFixRightVal_isConst hand
      change (match propWire C θ g.lhs, propWire C θ g.rhs with
        | some a, some b => some (g.op.eval a b)
        | some a, none => if (g.op.fixLeft a).isConst then some (g.op.eval a false) else none
        | none, some b => if (g.op.fixRight b).isConst then some (g.op.eval false b) else none
        | none, none => none).isSome = true
      rw [hgr, hprop_w, hb]
      cases propWire C θ g.lhs with
      | some a => rfl
      | none => simp only [hc, ↓reduceIte, Option.isSome_some]
    · have hgl' : g.lhs = w := by dsimp only [w]; simp [hgl]
      have hb : b_blk = g.op.andFixLeftVal := by dsimp only [b_blk]; simp [hgl]
      have hc : (g.op.fixLeft g.op.andFixLeftVal).isConst = true :=
        fixLeft_andFixLeftVal_isConst hand
      change (match propWire C θ g.lhs, propWire C θ g.rhs with
        | some a, some b => some (g.op.eval a b)
        | some a, none => if (g.op.fixLeft a).isConst then some (g.op.eval a false) else none
        | none, some b => if (g.op.fixRight b).isConst then some (g.op.eval false b) else none
        | none, none => none).isSome = true
      rw [hgl', hprop_w, hb]
      cases propWire C θ g.rhs with
      | some b => rfl
      | none => simp only [hc, ↓reduceIte, Option.isSome_some]
  -- Now show `reachesUnblocked C θ x.val u = false` for EVERY wire `u ≥ C.varCount`!
  have hno_reach : ∀ u < C.varCount + C.gates.length, u ≠ x.val →
      reachesUnblocked C θ x.val u = false := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
        intro hu_lt hux
        unfold reachesUnblocked
        by_cases hps : (propWire C θ u).isSome = true
        · simp [hps]
        · have hpsf : (propWire C θ u).isSome = false := by
            cases h : (propWire C θ u).isSome <;> simp_all
          simp only [hpsf, Bool.false_eq_true, ↓reduceIte]
          by_cases huin : u < C.varCount
          · simp [huin, hux]
          · simp only [huin, ↓reduceIte]
            have hm : u - C.varCount < C.gates.length := by omega
            have hmw : (C.gates[u - C.varCount]'hm).lhs < u ∧
                (C.gates[u - C.varCount]'hm).rhs < u := by
              have h : (C.gates[u - C.varCount]'hm).lhs < C.varCount + (u - C.varCount) ∧
                  (C.gates[u - C.varCount]'hm).rhs < C.varCount + (u - C.varCount) := by
                simpa using hwf.2 ⟨u - C.varCount, hm⟩
              exact ⟨by omega, by omega⟩
            simp only [hm, hmw, and_self, ↓reduceDIte, Bool.or_eq_false_iff]
            have hne_j : u - C.varCount ≠ j := by
              intro heq
              have hu_eq : u = C.varCount + j := by omega
              rw [hu_eq] at hps; exact hps hprop_j_some
            have hnr := huniq (u - C.varCount) hm hne_j
            exact ⟨ih _ hmw.1 (by omega) (fun h => hnr (Or.inl h)),
              ih _ hmw.2 (by omega) (fun h => hnr (Or.inr h))⟩
  obtain ⟨j_out, neg, hj_out, ho⟩ := twoDep_out_is_gate (by omega) h2d hwf hvc hcomp
  have hreach := stronglyTwoDep_var_reaches_out hk2 hstd hwf hvc hcomp θ (by omega) hθ_x hj_out ho
  have hnot := hno_reach (n + j_out) (by omega) (by omega)
  rw [hreach] at hnot; cases hnot

/-- **Corollary 3.3b (`gate_reading_small_cone_is_ND`):**
If `w` is NOT a degree-1 input variable (`¬ IsDegVar C w`) and has `(faninVars C w).card ≤ n - k`,
then EVERY gate `j` reading `w` is non-degenerate (`IsNDGate`). -/
theorem gate_reading_small_cone_is_ND {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    {w : Nat} (hw_nd : ¬ IsDegVar C w) (hsmall : (faninVars C w).card ≤ n - k)
    {j : Nat} (hj : j < C.gates.length) (hreads : gateReads (C.gates[j]'hj) w) :
    IsNDGate C j hj := by
  have hred := lexMinSD_reduced hmin
  have hne_lr : (C.gates[j]'hj).lhs ≠ (C.gates[j]'hj).rhs := (hred j hj).2.1
  have hnot_deg : ∀ v, IsDegVar C v → ¬ gateReads (C.gates[j]'hj) v := by
    intro v ⟨hv_lt, hv1⟩ hrv
    by_cases hvw : v = w
    · exact hw_nd ⟨hvw ▸ hv_lt, hvw ▸ hv1⟩
    · have hgt := stronglyTwoDep_degGate_fanin_gt hk2 hkn hstd hmin (x := ⟨v, hv_lt⟩) hv1 hj hrv
      have hother : (if (C.gates[j]'hj).lhs = v then (C.gates[j]'hj).rhs else (C.gates[j]'hj).lhs) = w := by
        rcases hrv with hlv | hrv'
        · simp only [hlv, ↓reduceIte]
          rcases hreads with hlw | hrw
          · exact absurd (hlv.symm.trans hlw) hvw
          · exact hrw
        · have hne' : (C.gates[j]'hj).lhs ≠ v := fun h => hne_lr (h.trans hrv'.symm)
          simp only [hne', ↓reduceIte]
          rcases hreads with hlw | hrw
          · exact hlw
          · exact absurd (hrv'.symm.trans hrw) hvw
      dsimp only at hgt
      rw [hother] at hgt
      omega
  exact ⟨fun hd => hnot_deg _ hd (Or.inl rfl), fun hd => hnot_deg _ hd (Or.inr rfl)⟩

/-- Corollary 3.3c: every gate reading a gate wire `n + u` with `(faninVars C (n + u)).card ≤ n - k`
is non-degenerate (`IsNDGate`). -/
theorem gate_reading_small_gate_is_ND {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    {u : Nat} (hsmall : (faninVars C (C.varCount + u)).card ≤ n - k)
    {j : Nat} (hj : j < C.gates.length) (hreads : gateReads (C.gates[j]'hj) (C.varCount + u)) :
    IsNDGate C j hj :=
  gate_reading_small_cone_is_ND hk2 hkn hstd hmin (fun ⟨hlt, _⟩ => by omega) hsmall hj hreads

/-- Corollary 3.3d: every gate reading an input variable `v < C.varCount` of degree `≥ 2`
is non-degenerate (`IsNDGate`) whenever `1 ≤ n - k`. -/
theorem gate_reading_deg_ge_two_var_is_ND {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    {v : Nat} (hv : v < C.varCount) (hdeg : 2 ≤ gateRefCount C v)
    {j : Nat} (hj : j < C.gates.length) (hreads : gateReads (C.gates[j]'hj) v) :
    IsNDGate C j hj := by
  apply gate_reading_small_cone_is_ND hk2 (by omega) hstd hmin (fun ⟨_, h1⟩ => by omega) _ hj hreads
  have hfv : faninVars C v = {⟨v, hv⟩} := by unfold faninVars; simp [hv]
  rw [hfv, Finset.card_singleton]
  omega

/-- Corollary 3.3e: if `propWire C θ (C.varCount + j) = some c` for a partial assignment `θ` with
`θ.fixedCount + k ≤ n` (`2 ≤ k`), then gate `j` is NOT the output gate and has `0 < gateRefCount`. -/
theorem not_out_of_prop_const {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (_hkn : k ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    (θ : PartialAssign C.varCount) (hcnt : θ.fixedCount + k ≤ n)
    {j : Nat} (hj : j < C.gates.length) {c : Bool}
    (hprop : propWire C θ (C.varCount + j) = some c) :
    (∀ neg, C.out ≠ .wire (C.varCount + j) neg) ∧ 0 < gateRefCount C (C.varCount + j) := by
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinSD_reduced hmin
  have hno_out : ∀ neg, C.out ≠ .wire (C.varCount + j) neg := by
    intro neg ho
    -- Pick any free variable `x` (`θ x = none`, exists since `θ.fixedCount + 2 ≤ n`)
    have hfree_pos : 0 < (Finset.univ \ θ.fixedSet).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      dsimp only [PartialAssign.fixedCount] at hcnt; omega
    obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp hfree_pos
    have hx_none : θ x = none := by
      have hnot := (Finset.mem_sdiff.mp hx_mem).2
      simp only [PartialAssign.fixedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases hx : θ x <;> simp_all
    have hreach := stronglyTwoDep_var_reaches_out hk2 hstd hwf hvc hcomp θ hcnt hx_none hj
      (by rwa [← hvc])
    unfold reachesUnblocked at hreach
    rw [← hvc, hprop] at hreach
    simp at hreach
  refine ⟨hno_out, ?_⟩
  have hun := (hred j hj).2.2
  dsimp only [wireUses] at hun
  have hzero_out : (match C.out with | .const _ => 0 | .wire idx _ => if idx = C.varCount + j then 1 else 0) = 0 := by
    cases ho : C.out with
    | const _ => rfl
    | wire idx neg =>
        have hne : idx ≠ C.varCount + j := fun h => hno_out neg (h ▸ ho)
        simp [hne]
  by_contra h0
  have hnil := List.length_eq_zero_iff.mp (show gateRefCount C (C.varCount + j) = 0 by omega)
  have hsum0 : (C.gates.map fun g =>
      (if g.lhs = C.varCount + j then 1 else 0) +
      (if g.rhs = C.varCount + j then 1 else 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have hf := List.filter_eq_nil_iff.mp hnil g hg
    simp only [decide_eq_true_eq, not_or] at hf
    simp [hf.1, hf.2]
  rw [hsum0] at hun
  cases ho : C.out with
  | const b => rw [ho] at hun; simp at hun
  | wire idx neg =>
      have hne : idx ≠ C.varCount + j := fun h => hno_out neg (h ▸ ho)
      rw [ho] at hun; simp [hne] at hun

/-- **Proposition 3.5 (`lexMinSD_degeneracy_le_k`):**
For every `(n, k)`-Strongly-Two-Dependent function (`2 ≤ k ≤ n`) and `LexMinSD n f C`,
`degeneracy C ≤ k`. -/
theorem lexMinSD_degeneracy_le_k {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C) :
    degeneracy C ≤ k := by
  classical
  by_contra hgt
  have hdeg_gt : k < degeneracy C := Nat.lt_of_not_ge hgt
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep hkn hstd
  -- Since `0 < degeneracy C`, at least one degenerate gate exists; pick the MINIMUM-INDEX one!
  have hex_deg_gate : ∃ j : Nat, ∃ hj : j < C.gates.length,
      ∃ x : Fin C.varCount, gateRefCount C x.val ≤ 1 ∧ gateReads (C.gates[j]'hj) x.val := by
    have hpos : 0 < (degVarFinset C).card := by rw [card_degVarFinset_eq_degeneracy]; omega
    obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp hpos
    have hx1 : gateRefCount C x.val ≤ 1 := (mem_degVarFinset_iff_of_reduced hred x).mp hx_mem
    have hx_pos := twoDep_input_gateRefCount_pos (by omega) h2d hwf hvc hcomp (by omega : x.val < n)
    have hc_pos : 0 < (gateConsumers C x.val).card := by
      rw [card_gateConsumers_eq_gateRefCount]; omega
    obtain ⟨jf, hjf⟩ := Finset.card_pos.mp hc_pos
    exact ⟨jf.val, jf.isLt, x, hx1, (Finset.mem_filter.mp hjf).2⟩
  let j_min := Nat.find hex_deg_gate
  have hj_spec := Nat.find_spec hex_deg_gate
  have hj_min : ∀ m < j_min, ∀ (hm : m < C.gates.length),
      ∀ y : Fin C.varCount, gateRefCount C y.val ≤ 1 → ¬ gateReads (C.gates[m]'hm) y.val := by
    intro m hm_lt hm y hy1 hrm
    exact Nat.find_min hex_deg_gate hm_lt ⟨hm, y, hy1, hrm⟩
  rcases hj_spec with ⟨hj_lt, x, hx1, hreads_x⟩
  let g := C.gates[j_min]'hj_lt
  let w := if g.lhs = x.val then g.rhs else g.lhs
  have hw_lt : w < C.varCount + j_min := by
    have hjw : g.lhs < C.varCount + j_min ∧ g.rhs < C.varCount + j_min := by
      simpa [g] using hwf.2 ⟨j_min, hj_lt⟩
    dsimp only [w]; split_ifs <;> [exact hjw.2; exact hjw.1]
  -- By minimality of `j_min`, NO degree-1 variable `y ∈ degVarFinset C` can appear in `faninVars C w`!
  -- Also `w` itself is NOT an input variable (`n ≤ w` since `x` has degree 1)!
  have hw_ge_n : C.varCount ≤ w := by
    have h := twoDep_deg1_partner_not_input (by omega) h2d hwf hvc hred
      hmin.1.2.2.1 hcomp (by omega : x.val < n) hx1 hj_lt hreads_x
    dsimp only at h
    change n ≤ w at h
    omega
  have hdisj : Disjoint (faninVars C w) (degVarFinset C) := by
    rw [Finset.disjoint_left]
    intro y hy_fv hy_deg
    have hy1 : gateRefCount C y.val ≤ 1 := (mem_degVarFinset_iff_of_reduced hred y).mp hy_deg
    -- Prove by strong induction that no wire `u < C.varCount + j_min` with `C.varCount ≤ u` contains `y`!
    have hno_y : ∀ u < C.varCount + j_min,
        (u < C.varCount → u ≠ y.val) → y ∉ faninVars C u := by
      intro u
      induction u using Nat.strong_induction_on with
      | _ u ih =>
          intro hu_lt hne_in
          unfold faninVars
          by_cases huin : u < C.varCount
          · simp only [huin, ↓reduceDIte, Finset.mem_singleton]
            intro h; exact hne_in huin (congrArg Fin.val h).symm
          · simp only [huin, ↓reduceDIte]
            have hm : u - C.varCount < C.gates.length := by omega
            have hmw : (C.gates[u - C.varCount]'hm).lhs < u ∧
                (C.gates[u - C.varCount]'hm).rhs < u := by
              have h : (C.gates[u - C.varCount]'hm).lhs < C.varCount + (u - C.varCount) ∧
                  (C.gates[u - C.varCount]'hm).rhs < C.varCount + (u - C.varCount) := by
                simpa using hwf.2 ⟨u - C.varCount, hm⟩
              exact ⟨by omega, by omega⟩
            simp only [hm, hmw, and_self, ↓reduceDIte, Finset.mem_union, not_or]
            have hnr := hj_min (u - C.varCount) (by omega) hm y hy1
            exact ⟨ih _ hmw.1 (by omega) (fun _ h => hnr (Or.inl h)),
              ih _ hmw.2 (by omega) (fun _ h => hnr (Or.inr h))⟩
    exact hno_y w hw_lt (fun h => by omega) hy_fv
  have hcard_le : (faninVars C w).card + (degVarFinset C).card ≤ C.varCount := by
    have h1 := Finset.card_union_of_disjoint hdisj
    have h2 : (faninVars C w ∪ degVarFinset C).card ≤ C.varCount := by
      have h3 := Finset.card_le_univ (faninVars C w ∪ degVarFinset C)
      rwa [Fintype.card_fin] at h3
    omega
  rw [card_degVarFinset_eq_degeneracy] at hcard_le
  have hgt_w := stronglyTwoDep_degGate_fanin_gt hk2 hkn hstd hmin hx1 hj_lt hreads_x
  dsimp only at hgt_w
  change n - k < (faninVars C w).card at hgt_w
  omega

/-! ## Section 3: Variable Dropping, Batch Elimination, & Frontier Escape -/

/-- Drop a single unused input variable `x < D.varCount`, shifting all wires `w > x` down by `1`. -/
def dropOneVar (D : B2Circuit) (x : Nat) : B2Circuit :=
  let sh : Nat → Nat := fun w => if w < x then w else w - 1
  ⟨D.varCount - 1,
   D.gates.map fun g => ⟨g.op, sh g.lhs, sh g.rhs⟩,
   match D.out with
   | .const c => .const c
   | .wire w neg => .wire (sh w) neg⟩

/-- `dropOneVar` preserves gate count and `IsU2`. -/
theorem dropOneVar_size_isU2 {D : B2Circuit} (hu : D.IsU2) (x : Nat) :
    (dropOneVar D x).size = D.size ∧ (dropOneVar D x).IsU2 := by
  refine ⟨by simp [dropOneVar, B2Circuit.size], ?_⟩
  intro g hg
  dsimp only [dropOneVar] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
  exact hu g0 hg0

/-- `dropOneVar` preserves `WellFormed` when `x < D.varCount` is unused in `D`. -/
theorem dropOneVar_wellFormed {D : B2Circuit} (hwf : D.WellFormed)
    {x : Nat} (hx : x < D.varCount)
    (hg_ne : ∀ g ∈ D.gates, g.lhs ≠ x ∧ g.rhs ≠ x)
    (ho_ne : ∀ neg, D.out ≠ .wire x neg) :
    (dropOneVar D x).WellFormed := by
  apply B2Circuit.wellFormed_of_forall
  · dsimp only [dropOneVar]; rw [List.length_map]
    cases ho : D.out with
    | const c => rfl
    | wire w neg =>
        have hw : w < D.varCount + D.gates.length := by
          have h := hwf.1; rw [ho] at h; exact of_decide_eq_true h
        have hwx : w ≠ x := fun h => ho_ne neg (h ▸ ho)
        dsimp only [B2Out.valid]; rw [decide_eq_true_eq]; split_ifs <;> omega
  · intro i hi
    dsimp only [dropOneVar] at hi ⊢; rw [List.length_map] at hi; rw [List.getElem_map]
    let g := D.gates[i]'hi
    have hgw : g.lhs < D.varCount + i ∧ g.rhs < D.varCount + i := by
      simpa [g] using hwf.2 ⟨i, hi⟩
    have hne : g.lhs ≠ x ∧ g.rhs ≠ x := hg_ne g (List.getElem_mem hi)
    change (if g.lhs < x then g.lhs else g.lhs - 1) < D.varCount - 1 + i ∧
      (if g.rhs < x then g.rhs else g.rhs - 1) < D.varCount - 1 + i
    exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩

/-- Evaluating `dropOneVar D x` on `z` (`z.length = D.varCount - 1`) equals evaluating `D` on
`insertBit z x b` for any `b : Bool`. -/
theorem dropOneVar_eval {D : B2Circuit} (hwf : D.WellFormed)
    {x : Nat} (hx : x < D.varCount)
    (hg_ne : ∀ g ∈ D.gates, g.lhs ≠ x ∧ g.rhs ≠ x)
    (ho_ne : ∀ neg, D.out ≠ .wire x neg)
    (b : Bool) (z : Word) (hz : z.length = D.varCount - 1) :
    (dropOneVar D x).eval z = D.eval (insertBit z x b) := by
  let E := dropOneVar D x
  have hwfE : E.WellFormed := dropOneVar_wellFormed hwf hx hg_ne ho_ne
  have hvcE : E.varCount = D.varCount - 1 := rfl
  have hlen : (insertBit z x b).length = D.varCount := by
    rw [insertBit_length_le b (by omega)]; omega
  have hwire : ∀ w < D.varCount + D.gates.length, w ≠ x →
      wireVal E z (if w < x then w else w - 1) = wireVal D (insertBit z x b) w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
        intro hw hwx
        by_cases hwin : w < D.varCount
        · rw [wireVal_input (hz.trans hvcE.symm)
            (by rw [hvcE]; split_ifs <;> omega),
            wireVal_input hlen hwin, lookup_insertBit_other b (by omega) (by omega) hwx]
        · have hj : w - D.varCount < D.gates.length := by omega
          have hsh : (if w < x then w else w - 1) = E.varCount + (w - D.varCount) := by
            rw [hvcE]; split_ifs <;> omega
          have hjE : w - D.varCount < E.gates.length := by simp [E, dropOneVar, hj]
          have hwk : w = D.varCount + (w - D.varCount) := by omega
          rw [hsh, wireVal_gate hwfE z hjE]
          conv_rhs => rw [hwk, wireVal_gate hwf (insertBit z x b) hj]
          have hgE : E.gates[w - D.varCount]'hjE =
              ⟨(D.gates[w - D.varCount]'hj).op,
               if (D.gates[w - D.varCount]'hj).lhs < x then (D.gates[w - D.varCount]'hj).lhs
                 else (D.gates[w - D.varCount]'hj).lhs - 1,
               if (D.gates[w - D.varCount]'hj).rhs < x then (D.gates[w - D.varCount]'hj).rhs
                 else (D.gates[w - D.varCount]'hj).rhs - 1⟩ :=
            List.getElem_map _
          rw [hgE]
          have hgw : (D.gates[w - D.varCount]'hj).lhs < w ∧
              (D.gates[w - D.varCount]'hj).rhs < w := by
            have h : (D.gates[w - D.varCount]'hj).lhs < D.varCount + (w - D.varCount) ∧
                (D.gates[w - D.varCount]'hj).rhs < D.varCount + (w - D.varCount) := by
              simpa using hwf.2 ⟨w - D.varCount, hj⟩
            exact ⟨by omega, by omega⟩
          have hne := hg_ne _ (List.getElem_mem hj)
          rw [ih _ hgw.1 (by omega) hne.1, ih _ hgw.2 (by omega) hne.2]
  rw [eval_eq_wireVal_out, eval_eq_wireVal_out]
  cases ho : D.out with
  | const c => simp [dropOneVar, ho]
  | wire w neg =>
      have hw : w < D.varCount + D.gates.length := by
        have h := hwf.1; rw [ho] at h; exact of_decide_eq_true h
      have hwx : w ≠ x := fun h => ho_ne neg (h ▸ ho)
      have hEo : E.out = .wire (if w < x then w else w - 1) neg := by
        simp [E, dropOneVar, ho]
      change (match E.out with | .const c => c | .wire idx s => xor (wireVal E z idx) s) =
        xor (wireVal D (insertBit z x b) w) neg
      rw [hEo]; dsimp only; rw [hwire w hw hwx]

/-- `dropOneVar` preserves `ndGateRefCount` on every variable `v ≠ x`. -/
theorem ndGateRefCount_dropOneVar {D : B2Circuit} {x v : Nat}
    (hg_ne : ∀ g ∈ D.gates, g.lhs ≠ x ∧ g.rhs ≠ x) (hvx : v ≠ x) :
    ndGateRefCount (dropOneVar D x) (if v < x then v else v - 1) = ndGateRefCount D v := by
  dsimp only [ndGateRefCount, dropOneVar]
  have haux : ∀ gs : List B2Gate, (∀ g ∈ gs, g.lhs ≠ x ∧ g.rhs ≠ x) →
      ((gs.map fun g : B2Gate => (⟨g.op, if g.lhs < x then g.lhs else g.lhs - 1,
          if g.rhs < x then g.rhs else g.rhs - 1⟩ : B2Gate)).filter fun g : B2Gate =>
        !g.op.isDegenerate && decide (g.lhs = (if v < x then v else v - 1) ∨
          g.rhs = (if v < x then v else v - 1))).length =
      (gs.filter fun g : B2Gate => !g.op.isDegenerate && decide (g.lhs = v ∨ g.rhs = v)).length := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g rest ih =>
        intro hne
        have hg := hne g List.mem_cons_self
        have heq_l : (if g.lhs < x then g.lhs else g.lhs - 1) = (if v < x then v else v - 1) ↔
            g.lhs = v := by split_ifs <;> omega
        have heq_r : (if g.rhs < x then g.rhs else g.rhs - 1) = (if v < x then v else v - 1) ↔
            g.rhs = v := by split_ifs <;> omega
        simp only [List.map_cons, List.filter_cons, heq_l, heq_r]
        cases hcond : (!g.op.isDegenerate && decide (g.lhs = v ∨ g.rhs = v))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (fun g' hg' => hne g' (List.mem_cons_of_mem g hg'))
        · simp only [↓reduceIte, List.length_cons]
          exact congrArg Nat.succ (ih (fun g' hg' => hne g' (List.mem_cons_of_mem g hg')))
  exact haux D.gates hg_ne

/-- `degeneracy (dropOneVar D x)` is at least the count of `v ∈ S` (`x ∉ S`) with `ndGateRefCount D v ≤ 1`. -/
theorem degeneracy_dropOneVar_ge {D : B2Circuit} {x : Nat} (hx : x < D.varCount)
    (hg_ne : ∀ g ∈ D.gates, g.lhs ≠ x ∧ g.rhs ≠ x)
    (S : Finset (Fin D.varCount)) (hS_ne : ∀ v ∈ S, v.val ≠ x)
    (hS_le : ∀ v ∈ S, ndGateRefCount D v.val ≤ 1) :
    S.card ≤ degeneracy (dropOneVar D x) := by
  by_cases hne : S.Nonempty
  · obtain ⟨v0, hv0⟩ := hne
    have hvc2 : 2 ≤ D.varCount := by have := hS_ne v0 hv0; omega
    rw [← card_degVarFinset_eq_degeneracy]
    let f : Fin D.varCount → Fin (dropOneVar D x).varCount := fun v =>
      ⟨if v.val < x then v.val else if v.val = x then 0 else v.val - 1, by
        dsimp only [dropOneVar]; split_ifs <;> omega⟩
    have hinj : Set.InjOn f S := by
      intro a ha b hb hab
      have hax := hS_ne a ha; have hbx := hS_ne b hb
      have hval := congrArg Fin.val hab
      dsimp only [f] at hval
      exact Fin.ext (by split_ifs at hval <;> omega)
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hvx := hS_ne v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hf_eq : (f v).val = if v.val < x then v.val else v.val - 1 := by
      dsimp only [f]; split_ifs <;> omega
    rw [hf_eq, ndGateRefCount_dropOneVar hg_ne hvx]
    exact hS_le v hv
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **Single-Variable Batch Elimination Master Theorem (`elim_one_var`):**
From a `LexMinSD n f C` circuit (`2 ≤ n`), fixing variable `x < n` to `b`, removing a set `R` of
non-degenerate gates (valid under `DeadGatesValid`), and earning `Bonus` new degree-1 variables
(each of degree `≥ 2` in `C`, distinct from `x`, never bypassed in `R`, and left with `≤ 1` gate
outside `R`), yields a valid `U_2` circuit `E` for `restrictFn f x b` with
`sdMeasure E + (R.card + Bonus.card : Int) ≤ sdMeasure C`. -/
theorem elim_one_var {n : Nat} {f : Word → Bool} (hn : 2 ≤ n) {C : B2Circuit}
    (hmin : LexMinSD n f C) {x : Nat} (hx : x < n) (b : Bool)
    (R : Finset (Fin C.gates.length)) (Bonus : Finset (Fin C.varCount))
    (hdead : DeadGatesValid C ((PartialAssign.empty C.varCount).set ⟨x, hmin.1.2.1 ▸ hx⟩ b) R)
    (hnd : ∀ j ∈ R, IsNDGate C j.val j.isLt)
    (hbonus_prop : ∀ v ∈ Bonus, v.val ≠ x ∧ 2 ≤ gateRefCount C v.val)
    (hbonus_nb : ∀ v ∈ Bonus, ∀ j ∈ R, gateReads (C.gates[j.val]'j.isLt) v.val →
      (propWire C ((PartialAssign.empty C.varCount).set ⟨x, hmin.1.2.1 ▸ hx⟩ b)
        (C.varCount + j.val)).isSome = true ∨
      (propWire C ((PartialAssign.empty C.varCount).set ⟨x, hmin.1.2.1 ▸ hx⟩ b)
        (C.gates[j.val]'j.isLt).lhs = none ∧
       propWire C ((PartialAssign.empty C.varCount).set ⟨x, hmin.1.2.1 ▸ hx⟩ b)
        (C.gates[j.val]'j.isLt).rhs = none))
    (hbonus_drop : ∀ v ∈ Bonus, ((gateConsumers C v.val) \ R).card ≤ 1)
    (hx_deg : 2 ≤ gateRefCount C x) :
    ∃ E : B2Circuit, ValidU2For (n - 1) (restrictFn f x b) E ∧
      sdMeasure E + (R.card + Bonus.card : Int) ≤ sdMeasure C := by
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinSD_reduced hmin
  let xF : Fin C.varCount := ⟨x, hvc ▸ hx⟩
  let θ := (PartialAssign.empty C.varCount).set xF b
  let dummy := if x = 0 then 1 else 0
  have hd_lt : dummy < C.varCount := by dsimp only [dummy]; split_ifs <;> omega
  have hd_none : θ ⟨dummy, hd_lt⟩ = none := by
    have hdx : (⟨dummy, hd_lt⟩ : Fin C.varCount) ≠ xF := by
      intro h; have hv := congrArg Fin.val h; dsimp only [dummy, xF] at hv; split_ifs at hv <;> omega
    simp [θ, PartialAssign.set, PartialAssign.empty, hdx]
  let D := compileElim C θ R dummy
  have hwfD := compileElim_wellFormed hwf θ R hd_lt
  have huD := compileElim_isU2 hu θ R dummy
  have hno := compileElim_no_fixed_pin hwf θ R (hd_lt := hd_lt) hd_none (x := xF)
    (by simp [θ, PartialAssign.set])
  let E := dropOneVar D x
  refine ⟨E, ⟨dropOneVar_wellFormed hwfD (hvc ▸ hx) hno.1 hno.2,
    by dsimp only [E, dropOneVar, D, compileElim]; omega,
    (dropOneVar_size_isU2 huD x).2, ?_⟩, ?_⟩
  · intro z hz
    rw [dropOneVar_eval hwfD (hvc ▸ hx) hno.1 hno.2 b z (by dsimp only [D, compileElim]; omega)]
    let u : Fin C.varCount → Bool := fun v => OracleCircuit.lookup (insertBit z x b) v.val
    have hzu : θ.complete u = insertBit z x b := by
      apply List.ext_getElem (by rw [PartialAssign.complete_length, insertBit_length_le b (by omega)]; omega)
      intro i hi1 hi2
      rw [← lookup_eq_getElem hi1, ← lookup_eq_getElem hi2]
      have hic : i < C.varCount := by rwa [PartialAssign.complete_length] at hi1
      rw [PartialAssign.lookup_complete θ u ⟨i, hic⟩]
      by_cases hix : (⟨i, hic⟩ : Fin C.varCount) = xF
      · have hie : i = x := congrArg Fin.val hix
        subst hie; simp only [θ, PartialAssign.set, xF]
        exact (lookup_insertBit_self b (by rw [hz]; omega)).symm
      · simp [θ, PartialAssign.set, PartialAssign.empty, hix, u]
    rw [← hzu, compileElim_eval hwf θ R hd_lt hdead u, hzu,
      hcomp _ (by rw [insertBit_length_le b (by omega)]; omega)]
    rfl
  · have hszE : E.size + R.card = C.size := by
      rw [(dropOneVar_size_isU2 huD x).1]; exact compileElim_size C θ R dummy
    have hdisj : Disjoint (degVarFinset C) Bonus := by
      rw [Finset.disjoint_left]
      intro v hvD hvB
      have h1 := (mem_degVarFinset_iff_of_reduced hred v).mp hvD
      have h2 := (hbonus_prop v hvB).2
      omega
    have hdegE : (degVarFinset C ∪ Bonus).card ≤ degeneracy E := by
      apply degeneracy_dropOneVar_ge (hvc ▸ hx) hno.1
      · intro v hv
        rcases Finset.mem_union.mp hv with hvD | hvB
        · intro heq
          have h1 := (mem_degVarFinset_iff_of_reduced hred v).mp hvD
          dsimp only [xF] at heq
          rw [heq] at h1; omega
        · exact (hbonus_prop v hvB).1
      · intro v hv
        rcases Finset.mem_union.mp hv with hvD | hvB
        · have h1 := (mem_degVarFinset_iff_of_reduced hred v).mp hvD
          have hle := ndGateRefCount_compileElim_le hwf θ R dummy v.isLt (fun j hjR hrv => by
            have hndj := hnd j hjR
            have hdv : IsDegVar C v.val := ⟨v.isLt, h1⟩
            rcases hrv with hl | hr
            · exact absurd (hl ▸ hdv) hndj.1
            · exact absurd (hr ▸ hdv) hndj.2)
          have hle2 : ((gateConsumers C v.val) \ R).card ≤ (gateConsumers C v.val).card :=
            Finset.card_le_card Finset.sdiff_subset
          rw [card_gateConsumers_eq_gateRefCount] at hle2
          omega
        · exact Nat.le_trans (ndGateRefCount_compileElim_le hwf θ R dummy v.isLt (hbonus_nb v hvB))
            (hbonus_drop v hvB)
    rw [Finset.card_union_of_disjoint hdisj, card_degVarFinset_eq_degeneracy] at hdegE
    dsimp only [sdMeasure]; omega

/-- **Two-Variable Batch Elimination Master Theorem (`elim_two_vars`):**
Fixes two distinct variables `x₁ < x₂ < n` (`3 ≤ n`) to `(b₁, b₂)`, removes a set `R` of ND gates,
earns `Bonus` new degree-1 variables, and drops `x₂` then `x₁` into a valid `U_2` circuit on
`n - 2` variables computing `restrictFn (restrictFn f x₂ b₂) x₁ b₁`. -/
theorem elim_two_vars {n : Nat} {f : Word → Bool} (hn : 3 ≤ n) {C : B2Circuit}
    (hmin : LexMinSD n f C) {x₁ x₂ : Nat} (hx12 : x₁ < x₂) (hx2 : x₂ < n) (b₁ b₂ : Bool)
    (R : Finset (Fin C.gates.length)) (Bonus : Finset (Fin C.varCount))
    (hdead : DeadGatesValid C
      (((PartialAssign.empty C.varCount).set ⟨x₁, hmin.1.2.1 ▸ Nat.lt_trans hx12 hx2⟩ b₁).set
        ⟨x₂, hmin.1.2.1 ▸ hx2⟩ b₂) R)
    (hnd : ∀ j ∈ R, IsNDGate C j.val j.isLt)
    (hbonus_prop : ∀ v ∈ Bonus, v.val ≠ x₁ ∧ v.val ≠ x₂ ∧ 2 ≤ gateRefCount C v.val)
    (hbonus_nb : ∀ v ∈ Bonus, ∀ j ∈ R, gateReads (C.gates[j.val]'j.isLt) v.val →
      (propWire C
        (((PartialAssign.empty C.varCount).set ⟨x₁, hmin.1.2.1 ▸ Nat.lt_trans hx12 hx2⟩ b₁).set
          ⟨x₂, hmin.1.2.1 ▸ hx2⟩ b₂) (C.varCount + j.val)).isSome = true ∨
      (propWire C
        (((PartialAssign.empty C.varCount).set ⟨x₁, hmin.1.2.1 ▸ Nat.lt_trans hx12 hx2⟩ b₁).set
          ⟨x₂, hmin.1.2.1 ▸ hx2⟩ b₂) (C.gates[j.val]'j.isLt).lhs = none ∧
       propWire C
        (((PartialAssign.empty C.varCount).set ⟨x₁, hmin.1.2.1 ▸ Nat.lt_trans hx12 hx2⟩ b₁).set
          ⟨x₂, hmin.1.2.1 ▸ hx2⟩ b₂) (C.gates[j.val]'j.isLt).rhs = none))
    (hbonus_drop : ∀ v ∈ Bonus, ((gateConsumers C v.val) \ R).card ≤ 1)
    (hx1_deg : 2 ≤ gateRefCount C x₁) (hx2_deg : 2 ≤ gateRefCount C x₂) :
    ∃ E : B2Circuit, ValidU2For (n - 2) (restrictFn (restrictFn f x₂ b₂) x₁ b₁) E ∧
      sdMeasure E + (R.card + Bonus.card : Int) ≤ sdMeasure C := by
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinSD_reduced hmin
  let x1F : Fin C.varCount := ⟨x₁, hvc ▸ Nat.lt_trans hx12 hx2⟩
  let x2F : Fin C.varCount := ⟨x₂, hvc ▸ hx2⟩
  let θ := ((PartialAssign.empty C.varCount).set x1F b₁).set x2F b₂
  -- Pick a free dummy variable in `{0, 1, 2} \ {x₁, x₂}`
  let dummy := if x₁ ≠ 0 ∧ x₂ ≠ 0 then 0 else if x₁ ≠ 1 ∧ x₂ ≠ 1 then 1 else 2
  have hd_lt : dummy < C.varCount := by dsimp only [dummy]; split_ifs <;> omega
  have hd_ne : dummy ≠ x₁ ∧ dummy ≠ x₂ := by dsimp only [dummy]; split_ifs <;> omega
  have hd_none : θ ⟨dummy, hd_lt⟩ = none := by
    have h1 : (⟨dummy, hd_lt⟩ : Fin C.varCount) ≠ x1F := fun h => hd_ne.1 (congrArg Fin.val h)
    have h2 : (⟨dummy, hd_lt⟩ : Fin C.varCount) ≠ x2F := fun h => hd_ne.2 (congrArg Fin.val h)
    simp [θ, PartialAssign.set, PartialAssign.empty, h1, h2]
  have hx12F : x1F ≠ x2F := fun h => by have := congrArg Fin.val h; dsimp only [x1F, x2F] at this; omega
  let D := compileElim C θ R dummy
  have hwfD := compileElim_wellFormed hwf θ R hd_lt
  have huD := compileElim_isU2 hu θ R dummy
  have hno1 := compileElim_no_fixed_pin hwf θ R (hd_lt := hd_lt) hd_none (x := x1F)
    (by simp [θ, PartialAssign.set, hx12F])
  have hno2 := compileElim_no_fixed_pin hwf θ R (hd_lt := hd_lt) hd_none (x := x2F)
    (by simp [θ, PartialAssign.set])
  let E1 := dropOneVar D x₂
  have hwfE1 := dropOneVar_wellFormed hwfD (hvc ▸ hx2) hno2.1 hno2.2
  have huE1 := (dropOneVar_size_isU2 huD x₂).2
  have hno1_E1 : (∀ g ∈ E1.gates, g.lhs ≠ x₁ ∧ g.rhs ≠ x₁) ∧
      (∀ neg, E1.out ≠ .wire x₁ neg) := by
    constructor
    · intro g hg
      dsimp only [E1, dropOneVar] at hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      rcases hno1.1 g0 hg0 with ⟨h1l, h1r⟩; rcases hno2.1 g0 hg0 with ⟨h2l, h2r⟩
      dsimp only [x1F, x2F] at h1l h1r h2l h2r
      change (if g0.lhs < x₂ then g0.lhs else g0.lhs - 1) ≠ x₁ ∧
        (if g0.rhs < x₂ then g0.rhs else g0.rhs - 1) ≠ x₁
      exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
    · intro neg ho
      dsimp only [E1, dropOneVar] at ho
      cases hDo : D.out with
      | const c => rw [hDo] at ho; cases ho
      | wire w nw =>
          rw [hDo] at ho; injection ho with hw
          have h1 : w ≠ x₁ := fun h => hno1.2 nw (by dsimp only [x1F]; rw [← h]; exact hDo)
          have h2 : w ≠ x₂ := fun h => hno2.2 nw (by dsimp only [x2F]; rw [← h]; exact hDo)
          split_ifs at hw <;> omega
  let E := dropOneVar E1 x₁
  have hvcE1 : E1.varCount = n - 1 := by dsimp only [E1, dropOneVar, D, compileElim]; omega
  refine ⟨E, ⟨dropOneVar_wellFormed hwfE1 (by rw [hvcE1]; omega) hno1_E1.1 hno1_E1.2,
    by dsimp only [E, dropOneVar]; omega,
    (dropOneVar_size_isU2 huE1 x₁).2, ?_⟩, ?_⟩
  · intro z hz
    rw [dropOneVar_eval hwfE1 (by rw [hvcE1]; omega) hno1_E1.1 hno1_E1.2 b₁ z (by rw [hvcE1]; omega),
      dropOneVar_eval hwfD (hvc ▸ hx2) hno2.1 hno2.2 b₂ _
        (by rw [insertBit_length_le b₁ (by omega)]; dsimp only [D, compileElim]; omega)]
    let w_in := insertBit (insertBit z x₁ b₁) x₂ b₂
    have hw_len : w_in.length = C.varCount := by
      dsimp only [w_in]
      rw [insertBit_length_le b₂ (by rw [insertBit_length_le b₁ (by omega)]; omega),
        insertBit_length_le b₁ (by omega)]; omega
    let u : Fin C.varCount → Bool := fun v => OracleCircuit.lookup w_in v.val
    have hzu : θ.complete u = w_in := by
      apply List.ext_getElem (by rw [PartialAssign.complete_length, hw_len])
      intro i hi1 hi2
      rw [← lookup_eq_getElem hi1, ← lookup_eq_getElem hi2]
      have hic : i < C.varCount := by rwa [PartialAssign.complete_length] at hi1
      rw [PartialAssign.lookup_complete θ u ⟨i, hic⟩]
      by_cases hi2' : (⟨i, hic⟩ : Fin C.varCount) = x2F
      · have hie : i = x₂ := congrArg Fin.val hi2'
        subst hie; simp only [θ, PartialAssign.set, x2F]
        exact (lookup_insertBit_self b₂ (by rw [insertBit_length_le b₁ (by omega)]; omega)).symm
      · by_cases hi1' : (⟨i, hic⟩ : Fin C.varCount) = x1F
        · have hie : i = x₁ := congrArg Fin.val hi1'
          subst hie
          have h12ne : x1F ≠ x2F := fun h => Nat.ne_of_lt hx12 (congrArg Fin.val h)
          simp only [θ, PartialAssign.set, x1F, h12ne, ↓reduceIte, Option.getD_some]
          dsimp only [w_in]
          rw [lookup_insertBit_other b₂ (by rw [insertBit_length_le b₁ (by omega)]; omega)
            (by rw [insertBit_length_le b₁ (by omega)]; omega) (Nat.ne_of_lt hx12)]
          simp only [hx12, ↓reduceIte]
          exact (lookup_insertBit_self b₁ (by omega)).symm
        · simp [θ, PartialAssign.set, PartialAssign.empty, hi1', hi2', u]
    change D.eval w_in = restrictFn (restrictFn f x₂ b₂) x₁ b₁ z
    rw [← hzu, compileElim_eval hwf θ R hd_lt hdead u, hzu, hcomp _ (hw_len.trans hvc)]
    rfl
  · have hszE : E.size + R.card = C.size := by
      rw [(dropOneVar_size_isU2 huE1 x₁).1, (dropOneVar_size_isU2 huD x₂).1]
      exact compileElim_size C θ R dummy
    have hdisj : Disjoint (degVarFinset C) Bonus := by
      rw [Finset.disjoint_left]
      intro v hvD hvB
      have h1 := (mem_degVarFinset_iff_of_reduced hred v).mp hvD
      have h2 := (hbonus_prop v hvB).2.2
      omega
    -- Map `degVarFinset C ∪ Bonus` through `dropOneVar · x₂` into `E1`, then `dropOneVar · x₁` into `E`
    let f2 : Fin C.varCount → Fin E1.varCount := fun v =>
      ⟨if v.val < x₂ then v.val else v.val - 1, by dsimp only [E1, dropOneVar, D, compileElim]; split_ifs <;> omega⟩
    have hS_ne2 : ∀ v ∈ degVarFinset C ∪ Bonus, v.val ≠ x₁ ∧ v.val ≠ x₂ := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvD | hvB
      · have h1 := (mem_degVarFinset_iff_of_reduced hred v).mp hvD
        exact ⟨fun h => by rw [h] at h1; omega, fun h => by rw [h] at h1; omega⟩
      · exact ⟨(hbonus_prop v hvB).1, (hbonus_prop v hvB).2.1⟩
    have hS_leD : ∀ v ∈ degVarFinset C ∪ Bonus, ndGateRefCount D v.val ≤ 1 := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvD | hvB
      · have h1 := (mem_degVarFinset_iff_of_reduced hred v).mp hvD
        have hle := ndGateRefCount_compileElim_le hwf θ R dummy v.isLt (fun j hjR hrv => by
          have hndj := hnd j hjR
          have hdv : IsDegVar C v.val := ⟨v.isLt, h1⟩
          rcases hrv with hl | hr
          · exact absurd (hl ▸ hdv) hndj.1
          · exact absurd (hr ▸ hdv) hndj.2)
        have hle2 : ((gateConsumers C v.val) \ R).card ≤ (gateConsumers C v.val).card :=
          Finset.card_le_card Finset.sdiff_subset
        rw [card_gateConsumers_eq_gateRefCount] at hle2
        exact Nat.le_trans hle (Nat.le_trans hle2 h1)
      · exact Nat.le_trans (ndGateRefCount_compileElim_le hwf θ R dummy v.isLt (hbonus_nb v hvB))
          (hbonus_drop v hvB)
    have hinj2 : Set.InjOn f2 ↑(degVarFinset C ∪ Bonus) := by
      intro a ha b hb hab
      have h2a := (hS_ne2 a (Finset.mem_coe.mp ha)).2
      have h2b := (hS_ne2 b (Finset.mem_coe.mp hb)).2
      have hv := congrArg Fin.val hab; dsimp only [f2] at hv
      exact Fin.ext (by split_ifs at hv <;> omega)
    let S1 := (degVarFinset C ∪ Bonus).image f2
    have hcardS1 : S1.card = (degVarFinset C ∪ Bonus).card := Finset.card_image_of_injOn hinj2
    have hdegE : S1.card ≤ degeneracy E := by
      apply degeneracy_dropOneVar_ge (by omega) hno1_E1.1
      · intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have h12 := hS_ne2 v hv; dsimp only [f2]; split_ifs <;> omega
      · intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        dsimp only [f2]
        rw [ndGateRefCount_dropOneVar hno2.1 (hS_ne2 v hv).2]
        exact hS_leD v hv
    rw [hcardS1, Finset.card_union_of_disjoint hdisj, card_degVarFinset_eq_degeneracy] at hdegE
    dsimp only [sdMeasure]; omega

/-- Fixing a single variable on `PartialAssign.empty` yields `fixedCount = 1`. -/
theorem fixedCount_set_empty {n : Nat} (x : Fin n) (b : Bool) :
    ((PartialAssign.empty n).set x b).fixedCount = 1 := by
  dsimp only [PartialAssign.fixedCount, PartialAssign.fixedSet]
  have h : (Finset.univ.filter fun v : Fin n => (((PartialAssign.empty n).set x b) v).isSome) = {x} := by
    ext v; simp [PartialAssign.set, PartialAssign.empty]
  rw [h, Finset.card_singleton]

/-- Fixing two variables on `PartialAssign.empty` yields `fixedCount ≤ 2`. -/
theorem fixedCount_set_set_empty {n : Nat} (x y : Fin n) (a b : Bool) :
    (((PartialAssign.empty n).set x a).set y b).fixedCount ≤ 2 := by
  dsimp only [PartialAssign.fixedCount, PartialAssign.fixedSet]
  have h : (Finset.univ.filter fun v : Fin n => ((((PartialAssign.empty n).set x a).set y b) v).isSome) ⊆
      {x, y} := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hy : v = y
    · exact Or.inr hy
    · by_cases hx : v = x
      · exact Or.inl hx
      · simp [PartialAssign.set, PartialAssign.empty, hy, hx] at hv
  exact Nat.le_trans (Finset.card_le_card h) (Finset.card_le_two)

/-- Every reduced `U_2` circuit extends any partial assignment `θ_blk` (free on `degVarFinset C`)
to an assignment `θ'` fixing at most `θ_blk.fixedCount + degeneracy C` variables such that
every degenerate gate is statically blocked (`(propWire C θ' (C.varCount + m)).isSome = true`). -/
theorem exists_degBlockAssign {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2)
    (hred : C.Reduced) (θ_blk : PartialAssign C.varCount)
    (hθ_nd : ∀ y ∈ degVarFinset C, θ_blk y = none) :
    ∃ θ' : PartialAssign C.varCount,
      (∀ v c, θ_blk v = some c → θ' v = some c) ∧
      (∀ v, v ∉ degVarFinset C → θ' v = θ_blk v) ∧
      θ'.fixedCount ≤ θ_blk.fixedCount + degeneracy C ∧
      (∀ m : Fin C.gates.length, ¬ IsNDGate C m.val m.isLt →
        (propWire C θ' (C.varCount + m.val)).isSome = true) := by
  classical
  let degBlockVal : Fin C.varCount → Option Bool := fun y =>
    match (List.range C.gates.length).find? (fun m =>
        match C.gates[m]? with | none => false | some g => decide (gateReads g y.val)) with
    | none => some false
    | some m =>
        match C.gates[m]? with
        | none => some false
        | some g => some (if g.lhs = y.val then g.op.andFixLeftVal else g.op.andFixRightVal)
  let θ' : PartialAssign C.varCount := fun y =>
    if y ∈ degVarFinset C then degBlockVal y else θ_blk y
  refine ⟨θ', ?_, ?_, ?_, ?_⟩
  · intro v c hv
    by_cases hdv : v ∈ degVarFinset C
    · rw [hθ_nd v hdv] at hv; cases hv
    · simp [θ', hdv, hv]
  · intro v hdv; simp [θ', hdv]
  · dsimp only [PartialAssign.fixedCount, PartialAssign.fixedSet]
    rw [← card_degVarFinset_eq_degeneracy]
    have hsub : (Finset.univ.filter fun v : Fin C.varCount => (θ' v).isSome) ⊆
        (Finset.univ.filter fun v : Fin C.varCount => (θ_blk v).isSome) ∪ degVarFinset C := by
      intro v hv
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      by_cases hdv : v ∈ degVarFinset C
      · exact Or.inr hdv
      · left; simp only [θ', hdv, ↓reduceIte] at hv; exact hv
    exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  · intro m hm_deg
    have hex_y : ∃ y : Fin C.varCount, y ∈ degVarFinset C ∧ gateReads (C.gates[m.val]'m.isLt) y.val := by
      dsimp only [IsNDGate] at hm_deg; push Not at hm_deg
      by_cases hl : IsDegVar C (C.gates[m.val]'m.isLt).lhs
      · exact ⟨⟨_, hl.1⟩, (mem_degVarFinset_iff_of_reduced hred ⟨_, hl.1⟩).mpr hl.2, Or.inl rfl⟩
      · have hr := hm_deg hl
        exact ⟨⟨_, hr.1⟩, (mem_degVarFinset_iff_of_reduced hred ⟨_, hr.1⟩).mpr hr.2, Or.inr rfl⟩
    obtain ⟨y, hy_deg, hrm⟩ := hex_y
    have hy1 : gateRefCount C y.val ≤ 1 := (mem_degVarFinset_iff_of_reduced hred y).mp hy_deg
    have hfind : (List.range C.gates.length).find? (fun k =>
        match C.gates[k]? with | none => false | some g => decide (gateReads g y.val)) =
        some m.val := by
      cases hf : (List.range C.gates.length).find? (fun k =>
          match C.gates[k]? with | none => false | some g => decide (gateReads g y.val)) with
      | none =>
          have hall := List.find?_eq_none.mp hf m.val (List.mem_range.mpr m.isLt)
          rw [List.getElem?_eq_getElem m.isLt] at hall; simp [hrm] at hall
      | some k =>
          have hk_lt : k < C.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          have hpk := List.find?_some hf; rw [List.getElem?_eq_getElem hk_lt] at hpk
          have hrk : gateReads (C.gates[k]'hk_lt) y.val := of_decide_eq_true hpk
          have hkm : k = m.val := by
            by_contra hne
            have h2 : 1 < (gateConsumers C y.val).card := Finset.one_lt_card.mpr
              ⟨⟨k, hk_lt⟩, by simp [gateConsumers, hrk], m,
               by simp [gateConsumers, hrm], fun h => hne (congrArg Fin.val h)⟩
            rw [card_gateConsumers_eq_gateRefCount] at h2; omega
          rw [hkm]
    have hθy : θ' y = some (if (C.gates[m.val]'m.isLt).lhs = y.val then
        (C.gates[m.val]'m.isLt).op.andFixLeftVal else (C.gates[m.val]'m.isLt).op.andFixRightVal) := by
      simp [θ', hy_deg, degBlockVal, hfind]
    have hand : (C.gates[m.val]'m.isLt).op.isAndType = true :=
      b2Op_isAndType_of_isU2_not_deg (hu _ (List.getElem_mem m.isLt)) (hred m.val m.isLt).1
    have hpy : propWire C θ' y.val = θ' y := by unfold propWire; simp [y.isLt]
    rw [propWire_gate hwf θ' m.isLt]
    by_cases hgl : (C.gates[m.val]'m.isLt).lhs = y.val
    · have hpl : propWire C θ' (C.gates[m.val]'m.isLt).lhs =
          some (C.gates[m.val]'m.isLt).op.andFixLeftVal := by rw [hgl, hpy, hθy]; simp [hgl]
      change (match propWire C θ' (C.gates[m.val]'m.isLt).lhs,
          propWire C θ' (C.gates[m.val]'m.isLt).rhs with
        | some a, some b => some ((C.gates[m.val]'m.isLt).op.eval a b)
        | some a, none => if ((C.gates[m.val]'m.isLt).op.fixLeft a).isConst then
            some ((C.gates[m.val]'m.isLt).op.eval a false) else none
        | none, some b => if ((C.gates[m.val]'m.isLt).op.fixRight b).isConst then
            some ((C.gates[m.val]'m.isLt).op.eval false b) else none
        | none, none => none).isSome = true
      rw [hpl]
      cases propWire C θ' (C.gates[m.val]'m.isLt).rhs with
      | some _ => rfl
      | none => simp [fixLeft_andFixLeftVal_isConst hand]
    · have hgr : (C.gates[m.val]'m.isLt).rhs = y.val := hrm.resolve_left hgl
      have hpr : propWire C θ' (C.gates[m.val]'m.isLt).rhs =
          some (C.gates[m.val]'m.isLt).op.andFixRightVal := by rw [hgr, hpy, hθy]; simp [hgl]
      change (match propWire C θ' (C.gates[m.val]'m.isLt).lhs,
          propWire C θ' (C.gates[m.val]'m.isLt).rhs with
        | some a, some b => some ((C.gates[m.val]'m.isLt).op.eval a b)
        | some a, none => if ((C.gates[m.val]'m.isLt).op.fixLeft a).isConst then
            some ((C.gates[m.val]'m.isLt).op.eval a false) else none
        | none, some b => if ((C.gates[m.val]'m.isLt).op.fixRight b).isConst then
            some ((C.gates[m.val]'m.isLt).op.eval false b) else none
        | none, none => none).isSome = true
      rw [hpr]
      cases propWire C θ' (C.gates[m.val]'m.isLt).lhs with
      | some _ => rfl
      | none => simp [fixRight_andFixRightVal_isConst hand]

/-- **General Cut-Frontier Escape Lemma (`exists_nd_consumer_of_closed_set`):**
Given `LexMinSD n f C` for `(n, k)`-Strongly-Two-Dependent `f`, a partial assignment `θ_blk`
fixing only non-degenerate variables with `θ_blk.fixedCount + 2 * k ≤ n`, a free non-degenerate
variable `x` (`θ_blk x = none`), and a set of non-output gates `S` covering all unblocked ND
consumers of `x`, there MUST exist an unblocked ND gate `u ∉ S` reading some gate `j ∈ S`. -/
theorem exists_nd_consumer_of_closed_set {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    (θ_blk : PartialAssign C.varCount) (hcnt : θ_blk.fixedCount + 2 * k ≤ n)
    (hθ_nd : ∀ y ∈ degVarFinset C, θ_blk y = none)
    {x : Fin C.varCount} (hx_free : θ_blk x = none) (hx_deg : 2 ≤ gateRefCount C x.val)
    (S : Finset (Fin C.gates.length))
    (hS_no_out : ∀ j ∈ S, ∀ neg, C.out ≠ .wire (C.varCount + j.val) neg)
    (hx_cov : ∀ m : Fin C.gates.length, gateReads (C.gates[m.val]'m.isLt) x.val →
      m ∉ S → (propWire C θ_blk (C.varCount + m.val)).isSome = true ∨ ¬ IsNDGate C m.val m.isLt) :
    ∃ u : Fin C.gates.length, u ∉ S ∧ IsNDGate C u.val u.isLt ∧
      propWire C θ_blk (C.varCount + u.val) = none ∧
      ∃ j ∈ S, gateReads (C.gates[u.val]'u.isLt) (C.varCount + j.val) := by
  classical
  by_contra hnone
  push Not at hnone
  have hwf := hmin.1.1; have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1; have hcomp := hmin.1.2.2.2
  have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep hkn hstd
  have hdeg_le := lexMinSD_degeneracy_le_k hk2 hkn hstd hmin
  obtain ⟨θ', hext, hθ'_nd, hθ'_cnt, hdeg_blocked⟩ :=
    exists_degBlockAssign hwf hu hred θ_blk hθ_nd
  have hx_not_deg : x ∉ degVarFinset C := by
    intro hmem; have := (mem_degVarFinset_iff_of_reduced hred x).mp hmem; omega
  have hθ'_x : θ' x = none := by rw [hθ'_nd x hx_not_deg, hx_free]
  -- Strong induction: every unblocked wire reachable from `x` under `θ'` lies in `{x} ∪ S`
  have htrap : ∀ w < C.varCount + C.gates.length,
      reachesUnblocked C θ' x.val w = true →
      w = x.val ∨ ∃ j ∈ S, w = C.varCount + j.val := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
        intro hw hreach
        unfold reachesUnblocked at hreach
        by_cases hps : (propWire C θ' w).isSome = true
        · simp [hps] at hreach
        · have hpsf : (propWire C θ' w).isSome = false := by
            cases h : (propWire C θ' w).isSome <;> simp_all
          simp only [hpsf, Bool.false_eq_true, ↓reduceIte] at hreach
          by_cases hwin : w < C.varCount
          · simp only [hwin, ↓reduceIte, decide_eq_true_eq] at hreach; exact Or.inl hreach
          · simp only [hwin, ↓reduceIte] at hreach
            have hm : w - C.varCount < C.gates.length := by omega
            have hmw : (C.gates[w - C.varCount]'hm).lhs < w ∧
                (C.gates[w - C.varCount]'hm).rhs < w := by
              have h : (C.gates[w - C.varCount]'hm).lhs < C.varCount + (w - C.varCount) ∧
                  (C.gates[w - C.varCount]'hm).rhs < C.varCount + (w - C.varCount) := by
                simpa using hwf.2 ⟨w - C.varCount, hm⟩
              exact ⟨by omega, by omega⟩
            simp only [hm, hmw, and_self, ↓reduceDIte, Bool.or_eq_true] at hreach
            have hwm : C.varCount + (w - C.varCount) = w := by omega
            let mF : Fin C.gates.length := ⟨w - C.varCount, hm⟩
            by_cases hmS : mF ∈ S
            · exact Or.inr ⟨mF, hmS, hwm.symm⟩
            · exfalso
              have hpm_blk : propWire C θ_blk (C.varCount + mF.val) = none := by
                cases hp : propWire C θ_blk (C.varCount + mF.val) with
                | none => rfl
                | some c =>
                    have h2 := propWire_mono hwf hext (C.varCount + mF.val) (by omega) c hp
                    rw [show C.varCount + mF.val = w from hwm] at h2
                    exact absurd (by rw [h2]; rfl) hps
              have hm_nd : IsNDGate C mF.val mF.isLt := by
                by_contra hndm
                have hb := hdeg_blocked mF hndm
                rw [hwm] at hb; exact hps hb
              have hsrc : gateReads (C.gates[mF.val]'mF.isLt) x.val ∨
                  ∃ j ∈ S, gateReads (C.gates[mF.val]'mF.isLt) (C.varCount + j.val) := by
                rcases hreach with hl | hr
                · rcases ih _ hmw.1 (by omega) hl with h1 | ⟨j, hj, h2⟩
                  · exact Or.inl (Or.inl h1)
                  · exact Or.inr ⟨j, hj, Or.inl h2⟩
                · rcases ih _ hmw.2 (by omega) hr with h1 | ⟨j, hj, h2⟩
                  · exact Or.inl (Or.inr h1)
                  · exact Or.inr ⟨j, hj, Or.inr h2⟩
              rcases hsrc with hrx | ⟨j, hj, hrj⟩
              · rcases hx_cov mF hrx hmS with h1 | h2
                · rw [hpm_blk] at h1; cases h1
                · exact h2 hm_nd
              · exact hnone mF hmS hm_nd hpm_blk j hj hrj
  obtain ⟨j_out, neg, hj_out, ho⟩ := twoDep_out_is_gate (by omega) h2d hwf hvc hcomp
  have hreach := stronglyTwoDep_var_reaches_out hk2 hstd hwf hvc hcomp θ' (by omega) hθ'_x hj_out ho
  rcases htrap (n + j_out) (by omega) hreach with h1 | ⟨j, hj, h2⟩
  · omega
  · have hjeq : j.val = j_out := by omega
    exact hS_no_out j hj neg (by rw [hvc, hjeq]; exact ho)


/-! ## Section 4: Blocking Helpers, Lemmas 4.3–4.5, and Lachish–Raz (`4.5n - o(n)`) Lower Bound -/

/-- Decidable instance for `IsDegVar`. -/
instance (C : B2Circuit) (v : Nat) : Decidable (IsDegVar C v) :=
  inferInstanceAs (Decidable (v < C.varCount ∧ gateRefCount C v ≤ 1))

/-- Decidable instance for `IsNDGate`. -/
instance (C : B2Circuit) (j : Nat) (hj : j < C.gates.length) : Decidable (IsNDGate C j hj) :=
  inferInstanceAs (Decidable (¬ IsDegVar C (C.gates[j]'hj).lhs ∧ ¬ IsDegVar C (C.gates[j]'hj).rhs))

/-- Finset of non-degenerate consumer gates of wire `w` (`ND` gates in `OUT_C(w)`). -/
def ndConsumers (C : B2Circuit) (w : Nat) : Finset (Fin C.gates.length) :=
  (gateConsumers C w).filter fun j => IsNDGate C j.val j.isLt

/-- Blocking value for an AND-type gate `g` on pin `w`: fixing wire `w` to `gateBlockVal g w`
forces gate `g`'s output to a constant independent of its other pin. -/
def gateBlockVal (g : B2Gate) (w : Nat) : Bool :=
  if g.lhs = w then g.op.andFixLeftVal else g.op.andFixRightVal

/-- Output constant produced when an AND-type gate `g` is blocked on either input. -/
def gateBlockOut (g : B2Gate) : Bool :=
  g.op.eval g.op.andFixLeftVal false

/-- For any AND-type `B2Op`, blocking left or right yields the same constant `c`, and setting
BOTH inputs to their non-blocking values yields `!c`. -/
theorem andType_block_and_nonblock {op : B2Op} (h : op.isAndType = true) :
    op.eval false op.andFixRightVal = op.eval op.andFixLeftVal false ∧
    op.eval (!op.andFixLeftVal) (!op.andFixRightVal) = !(op.eval op.andFixLeftVal false) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h; cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- If `propWire C θ w = some (gateBlockVal g w)` for a reduced U_2 gate `j` reading `w`, then
`propWire C θ (C.varCount + j) = some (gateBlockOut g)`. -/
theorem propWire_eq_gateBlockOut_of_blockVal {C : B2Circuit} (hwf : C.WellFormed)
    (hred : C.Reduced) (hu : C.IsU2) (θ : PartialAssign C.varCount)
    {j : Nat} (hj : j < C.gates.length) {w : Nat}
    (hreads : gateReads (C.gates[j]'hj) w)
    (hpw : propWire C θ w = some (gateBlockVal (C.gates[j]'hj) w)) :
    propWire C θ (C.varCount + j) = some (gateBlockOut (C.gates[j]'hj)) := by
  let g := C.gates[j]'hj
  have hand : g.op.isAndType = true :=
    b2Op_isAndType_of_isU2_not_deg (hu g (List.getElem_mem hj)) (hred j hj).1
  rw [propWire_gate hwf θ hj]
  change (match propWire C θ g.lhs, propWire C θ g.rhs with
    | some a, some b => some (g.op.eval a b)
    | some a, none => if (g.op.fixLeft a).isConst then some (g.op.eval a false) else none
    | none, some b => if (g.op.fixRight b).isConst then some (g.op.eval false b) else none
    | none, none => none) = some (gateBlockOut g)
  by_cases hgl : g.lhs = w
  · have hpl : propWire C θ g.lhs = some g.op.andFixLeftVal := by
      rw [hgl, hpw]; simp only [gateBlockVal, g, hgl, ↓reduceIte]
    rw [hpl]
    cases propWire C θ g.rhs with
    | some b => exact congrArg some (B2Op.andFixLeft_spec hand b)
    | none => simp only [fixLeft_andFixLeftVal_isConst hand, ↓reduceIte]; rfl
  · have hgr : g.rhs = w := hreads.resolve_left hgl
    have hpr : propWire C θ g.rhs = some g.op.andFixRightVal := by
      rw [hgr, hpw]; simp only [gateBlockVal, g, hgl, ↓reduceIte]
    rw [hpr]
    cases propWire C θ g.lhs with
    | some a =>
        exact congrArg some ((B2Op.andFixRight_spec hand a).trans (andType_block_and_nonblock hand).1)
    | none =>
        simp only [fixRight_andFixRightVal_isConst hand, ↓reduceIte]
        exact congrArg some (andType_block_and_nonblock hand).1

/-- If both inputs `w₁, w₂` of a reduced U_2 gate `j` are set to their NON-blocking values,
then `propWire C θ (C.varCount + j) = some (!(gateBlockOut g))`. -/
theorem propWire_eq_not_gateBlockOut_of_nonblock_both {C : B2Circuit} (hwf : C.WellFormed)
    (hred : C.Reduced) (hu : C.IsU2) (θ : PartialAssign C.varCount)
    {j : Nat} (hj : j < C.gates.length) {w₁ w₂ : Nat}
    (hne : w₁ ≠ w₂) (hr₁ : gateReads (C.gates[j]'hj) w₁) (hr₂ : gateReads (C.gates[j]'hj) w₂)
    (hp₁ : propWire C θ w₁ = some (!(gateBlockVal (C.gates[j]'hj) w₁)))
    (hp₂ : propWire C θ w₂ = some (!(gateBlockVal (C.gates[j]'hj) w₂))) :
    propWire C θ (C.varCount + j) = some (!(gateBlockOut (C.gates[j]'hj))) := by
  let g := C.gates[j]'hj
  have hand : g.op.isAndType = true :=
    b2Op_isAndType_of_isU2_not_deg (hu g (List.getElem_mem hj)) (hred j hj).1
  rw [propWire_gate hwf θ hj]
  change (match propWire C θ g.lhs, propWire C θ g.rhs with
    | some a, some b => some (g.op.eval a b)
    | some a, none => if (g.op.fixLeft a).isConst then some (g.op.eval a false) else none
    | none, some b => if (g.op.fixRight b).isConst then some (g.op.eval false b) else none
    | none, none => none) = some (!(gateBlockOut g))
  by_cases hgl : g.lhs = w₁
  · have hgr : g.rhs = w₂ := by
      rcases hr₂ with h | h
      · exact absurd (hgl.symm.trans h) hne
      · exact h
    have hpl : propWire C θ g.lhs = some (!g.op.andFixLeftVal) := by
      rw [hgl, hp₁]; simp only [gateBlockVal, g, hgl, ↓reduceIte]
    have hpr : propWire C θ g.rhs = some (!g.op.andFixRightVal) := by
      have hne_l : g.lhs ≠ w₂ := fun h => hne (hgl.symm.trans h)
      rw [hgr, hp₂]; simp only [gateBlockVal, g, hne_l, ↓reduceIte]
    rw [hpl, hpr]
    exact congrArg some (andType_block_and_nonblock hand).2
  · have hgr : g.rhs = w₁ := hr₁.resolve_left hgl
    have hgl' : g.lhs = w₂ := by
      rcases hr₂ with h | h
      · exact h
      · exact absurd (h.symm.trans hgr) hne.symm
    have hpl : propWire C θ g.lhs = some (!g.op.andFixLeftVal) := by
      rw [hgl', hp₂]; simp only [gateBlockVal, g, hgl', ↓reduceIte]
    have hpr : propWire C θ g.rhs = some (!g.op.andFixRightVal) := by
      rw [hgr, hp₁]; simp only [gateBlockVal, g, hgl, ↓reduceIte]
    rw [hpl, hpr]
    exact congrArg some (andType_block_and_nonblock hand).2

/-- Pigeonhole on 3 gates reading wire `w`: some `b : Bool` blocks at least two of them. -/
theorem pigeonhole_three_gates_block_two (g₁ g₂ g₃ : B2Gate) (w : Nat) :
    ∃ b : Bool,
      (gateBlockVal g₁ w = b ∧ gateBlockVal g₂ w = b) ∨
      (gateBlockVal g₁ w = b ∧ gateBlockVal g₃ w = b) ∨
      (gateBlockVal g₂ w = b ∧ gateBlockVal g₃ w = b) := by
  cases h1 : gateBlockVal g₁ w <;> cases h2 : gateBlockVal g₂ w <;> cases h3 : gateBlockVal g₃ w
  · exact ⟨false, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨false, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨false, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨true, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨false, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨true, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨true, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨true, Or.inl ⟨rfl, rfl⟩⟩

/-- For any gate `j` in a well-formed circuit, `faninVars C (C.varCount + j)` is the union of
the fanin cones of its two inputs. -/
theorem faninVars_gate {C : B2Circuit} (hwf : C.WellFormed) {j : Nat} (hj : j < C.gates.length) :
    faninVars C (C.varCount + j) =
      faninVars C (C.gates[j]'hj).lhs ∪ faninVars C (C.gates[j]'hj).rhs := by
  conv_lhs => unfold faninVars
  have h1 : ¬ (C.varCount + j < C.varCount) := by omega
  have hkw : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j := by
    simpa using hwf.2 ⟨j, hj⟩
  simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, hj, hkw, and_self]

/-- Any gate `j` whose two inputs are input variables `< C.varCount` has `(faninVars C (C.varCount + j)).card ≤ 2`. -/
theorem card_faninVars_le_two_of_inputs {C : B2Circuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length)
    (hl : (C.gates[j]'hj).lhs < C.varCount) (hr : (C.gates[j]'hj).rhs < C.varCount) :
    (faninVars C (C.varCount + j)).card ≤ 2 := by
  rw [faninVars_gate hwf hj]
  have hfl : (faninVars C (C.gates[j]'hj).lhs).card = 1 := by
    unfold faninVars; simp [hl]
  have hfr : (faninVars C (C.gates[j]'hj).rhs).card = 1 := by
    unfold faninVars; simp [hr]
  have hu := Finset.card_union_le (faninVars C (C.gates[j]'hj).lhs)
    (faninVars C (C.gates[j]'hj).rhs)
  omega

/-- Any gate `j` whose two inputs are input variables `< C.varCount` in a `LexMinSD` circuit for an
`(n, k)`-Strongly-Two-Dependent function (`2 ≤ k`, `k + 2 ≤ n`) has:
(1) both input variables of degree `≥ 2`,
(2) `j` is not the output gate and has `0 < gateRefCount C (C.varCount + j)`, and
(3) every consumer of `j` is non-degenerate (`IsNDGate`). -/
theorem inputGate_props {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    {j : Nat} (hj : j < C.gates.length)
    (hl : (C.gates[j]'hj).lhs < C.varCount) (hr : (C.gates[j]'hj).rhs < C.varCount) :
    (2 ≤ gateRefCount C (C.gates[j]'hj).lhs ∧ 2 ≤ gateRefCount C (C.gates[j]'hj).rhs) ∧
    (∀ neg, C.out ≠ .wire (C.varCount + j) neg) ∧
    0 < gateRefCount C (C.varCount + j) ∧
    (∀ u ∈ gateConsumers C (C.varCount + j), IsNDGate C u.val u.isLt) := by
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2; have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hne : (C.gates[j]'hj).lhs ≠ (C.gates[j]'hj).rhs := (hred j hj).2.1
  have hdl : 2 ≤ gateRefCount C (C.gates[j]'hj).lhs := by
    by_contra hlt
    have h1 := twoDep_deg1_partner_not_input (by omega) h2d hwf hvc hred hu hcomp
      (by omega) (by omega) hj (Or.inl rfl)
    dsimp only at h1; simp only [↓reduceIte] at h1; omega
  have hdr : 2 ≤ gateRefCount C (C.gates[j]'hj).rhs := by
    by_contra hlt
    have h1 := twoDep_deg1_partner_not_input (by omega) h2d hwf hvc hred hu hcomp
      (by omega) (by omega) hj (Or.inr rfl)
    dsimp only at h1; simp only [hne, ↓reduceIte] at h1; omega
  -- Fix `lhs` to block gate `j` (`θ.fixedCount = 1`, `1 + k ≤ n`)
  let xL : Fin C.varCount := ⟨(C.gates[j]'hj).lhs, hl⟩
  let θ := (PartialAssign.empty C.varCount).set xL (gateBlockVal (C.gates[j]'hj) xL.val)
  have hcnt : θ.fixedCount + k ≤ n := by
    have h1 : θ.fixedCount = 1 := by
      dsimp only [PartialAssign.fixedCount, PartialAssign.fixedSet]
      have heq : (Finset.univ.filter fun v : Fin C.varCount => (θ v).isSome) = {xL} := by
        ext v; simp [θ, PartialAssign.set, PartialAssign.empty]
      rw [heq, Finset.card_singleton]
    omega
  have hpx : propWire C θ xL.val = some (gateBlockVal (C.gates[j]'hj) xL.val) := by
    unfold propWire; simp [xL, θ, PartialAssign.set, hl]
  have hpj := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ hj (Or.inl rfl) hpx
  have hno := not_out_of_prop_const hk2 (by omega) hstd hmin θ hcnt hj hpj
  have hfv := card_faninVars_le_two_of_inputs hwf hj hl hr
  refine ⟨⟨hdl, hdr⟩, hno.1, hno.2, fun u hu_mem => ?_⟩
  exact gate_reading_small_gate_is_ND hk2 (by omega) hstd hmin (by omega) u.isLt
    (Finset.mem_filter.mp hu_mem).2

/-- Convenience wrapper for `elim_one_var` when every gate in `R` is either killed or has a
constant-propagated input (no dead gates in `R`). -/
theorem elim_one_var_no_dead {n : Nat} {f : Word → Bool} (hn : 2 ≤ n) {C : B2Circuit}
    (hmin : LexMinSD n f C) {x : Nat} (hx : x < n) (b : Bool)
    (R : Finset (Fin C.gates.length)) (Bonus : Finset (Fin C.varCount))
    (hactive : ∀ j ∈ R,
      (propWire C ((PartialAssign.empty C.varCount).set ⟨x, hmin.1.2.1 ▸ hx⟩ b)
        (C.varCount + j.val)).isSome = true ∨
      (propWire C ((PartialAssign.empty C.varCount).set ⟨x, hmin.1.2.1 ▸ hx⟩ b)
        (C.gates[j.val]'j.isLt).lhs).isSome = true ∨
      (propWire C ((PartialAssign.empty C.varCount).set ⟨x, hmin.1.2.1 ▸ hx⟩ b)
        (C.gates[j.val]'j.isLt).rhs).isSome = true)
    (hnd : ∀ j ∈ R, IsNDGate C j.val j.isLt)
    (hbonus_prop : ∀ v ∈ Bonus, v.val ≠ x ∧ 2 ≤ gateRefCount C v.val)
    (hbonus_nb : ∀ v ∈ Bonus, ∀ j ∈ R, gateReads (C.gates[j.val]'j.isLt) v.val →
      (propWire C ((PartialAssign.empty C.varCount).set ⟨x, hmin.1.2.1 ▸ hx⟩ b)
        (C.varCount + j.val)).isSome = true)
    (hbonus_drop : ∀ v ∈ Bonus, ((gateConsumers C v.val) \ R).card ≤ 1)
    (hx_deg : 2 ≤ gateRefCount C x) :
    ∃ E : B2Circuit, ValidU2For (n - 1) (restrictFn f x b) E ∧
      sdMeasure E + (R.card + Bonus.card : Int) ≤ sdMeasure C := by
  apply elim_one_var hn hmin hx b R Bonus _ hnd hbonus_prop
    (fun v hv j hj hr => Or.inl (hbonus_nb v hv j hj hr)) hbonus_drop hx_deg
  intro j hj hp hpl hpr
  rcases hactive j hj with h1 | h2 | h3
  · rw [hp] at h1; cases h1
  · rw [hpl] at h2; cases h2
  · rw [hpr] at h3; cases h3

/-- Helper: in a `LexMinSD` circuit, fixing input variable `x` to `b` makes `propWire` evaluate to
`some b` on wire `x`. -/
theorem propWire_set_self (C : B2Circuit) {x : Nat} (hx : x < C.varCount) (b : Bool) :
    propWire C ((PartialAssign.empty C.varCount).set ⟨x, hx⟩ b) x = some b := by
  unfold propWire; simp [hx, PartialAssign.set]

/-- Helper: if `gateReads g w` and `(propWire C θ w).isSome = true`, then either `lhs` or `rhs`
of `g` has `(propWire C θ _).isSome = true`. -/
theorem propWire_input_isSome_of_reads {C : B2Circuit} (θ : PartialAssign C.varCount)
    {g : B2Gate} {w : Nat} (hr : gateReads g w) (hp : (propWire C θ w).isSome = true) :
    (propWire C θ g.lhs).isSome = true ∨ (propWire C θ g.rhs).isSome = true := by
  rcases hr with hl | hr'
  · exact Or.inl (hl ▸ hp)
  · exact Or.inr (hr' ▸ hp)

/-- **Lemma 4.3 (`im02_lemma_4_3`):**
If input variable `x < n` has `gateConsumers C x = {v₁, v₂, v₃}` (three distinct gates) and
`ndConsumers v₁ ∪ ndConsumers v₂ ∪ ndConsumers v₃` contains at least `3` non-degenerate gates,
then fixing `x` appropriately decreases `sdMeasure` by at least `5`. -/
theorem im02_lemma_4_3 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    {x : Nat} (hx : x < n) {v₁ v₂ v₃ : Fin C.gates.length}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hcov : gateConsumers C x = {v₁, v₂, v₃})
    (hnd3 : 3 ≤ (ndConsumers C (C.varCount + v₁.val) ∪
        ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val)).card) :
    ∃ (b : Bool) (E : B2Circuit), ValidU2For (n - 1) (restrictFn f x b) E ∧
      sdMeasure E + 5 ≤ sdMeasure C := by
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1
  have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx_deg : 2 ≤ gateRefCount C x := by
    rw [← card_gateConsumers_eq_gateRefCount, hcov]
    have hc : ({v₁, v₂, v₃} : Finset (Fin C.gates.length)).card = 3 := by
      simp [Finset.card_insert_of_notMem, h12, h13, h23]
    omega
  have hr_of : ∀ v ∈ ({v₁, v₂, v₃} : Finset (Fin C.gates.length)),
      gateReads (C.gates[v.val]'v.isLt) x := fun v hv =>
    (Finset.mem_filter.mp (show v ∈ gateConsumers C x by rw [hcov]; exact hv)).2
  have hnd_v : ∀ v ∈ ({v₁, v₂, v₃} : Finset (Fin C.gates.length)), IsNDGate C v.val v.isLt :=
    fun v hv => gate_reading_deg_ge_two_var_is_ND hk2 hkn hstd hmin (hvc ▸ hx) hx_deg v.isLt (hr_of v hv)
  -- Helper: any consumer `u` of any `v ∈ {v₁, v₂, v₃}` is disjoint from `{v₁, v₂, v₃}` by no-triangle!
  have hnot_in_123 : ∀ v ∈ ({v₁, v₂, v₃} : Finset (Fin C.gates.length)),
      ∀ u ∈ gateConsumers C (C.varCount + v.val), u ∉ ({v₁, v₂, v₃} : Finset (Fin C.gates.length)) := by
    intro v hv u hu hu123
    have hru : gateReads (C.gates[u.val]'u.isLt) (n + v.val) :=
      hvc ▸ (Finset.mem_filter.mp hu).2
    exact lexMinSD_no_triangle (by omega) h2d hmin hx v.isLt u.isLt (hr_of v hv)
      ⟨hr_of u hu123, hru⟩
  -- Helper: Case A (one of `v₁, v₂, v₃` has ≥ 2 ND consumers)
  have hcaseA : ∀ v ∈ ({v₁, v₂, v₃} : Finset (Fin C.gates.length)),
      2 ≤ (ndConsumers C (C.varCount + v.val)).card →
      ∃ (b : Bool) (E : B2Circuit), ValidU2For (n - 1) (restrictFn f x b) E ∧
        sdMeasure E + 5 ≤ sdMeasure C := by
    intro v hv hge2
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (ndConsumers C (C.varCount + v.val)).card)
    have hu₁_c := (Finset.mem_filter.mp hu₁).1
    have hu₂_c := (Finset.mem_filter.mp hu₂).1
    have hu₁_nd := (Finset.mem_filter.mp hu₁).2
    have hu₂_nd := (Finset.mem_filter.mp hu₂).2
    have hu₁_ni := hnot_in_123 v hv u₁ hu₁_c
    have hu₂_ni := hnot_in_123 v hv u₂ hu₂_c
    let b := gateBlockVal (C.gates[v.val]'v.isLt) x
    let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, u₁, u₂}
    have hRcard : R.card = 5 := by
      have h1 : u₁ ∉ ({v₁, v₂, v₃} : Finset _) := hu₁_ni
      have h2 : u₂ ∉ ({v₁, v₂, v₃} : Finset _) := hu₂_ni
      simp only [R, Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2 ⊢
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, Ne.symm h1.1, Ne.symm h2.1]),
        Finset.card_insert_of_notMem (by simp [h23, Ne.symm h1.2.1, Ne.symm h2.2.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm h1.2.2, Ne.symm h2.2.2]),
        Finset.card_insert_of_notMem (by simp [hu12]), Finset.card_singleton]
    have hpx := propWire_set_self C (hvc ▸ hx) b
    have hpv := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v.isLt (hr_of v hv) hpx
    obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx b R ∅
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
        · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₁ (by simp)) (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₂ (by simp)) (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₃ (by simp)) (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hu₁_c).2 (by rw [hpv]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hu₂_c).2 (by rw [hpv]; rfl)))
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
        · exact hnd_v v₁ (by simp)
        · exact hnd_v v₂ (by simp)
        · exact hnd_v v₃ (by simp)
        · exact hu₁_nd
        · exact hu₂_nd)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hx_deg
    refine ⟨b, E, hval, ?_⟩
    rw [hRcard, Finset.card_empty] at hsd; omega
  by_cases hA1 : 2 ≤ (ndConsumers C (C.varCount + v₁.val)).card
  · exact hcaseA v₁ (by simp) hA1
  by_cases hA2 : 2 ≤ (ndConsumers C (C.varCount + v₂.val)).card
  · exact hcaseA v₂ (by simp) hA2
  by_cases hA3 : 2 ≤ (ndConsumers C (C.varCount + v₃.val)).card
  · exact hcaseA v₃ (by simp) hA3
  -- Case B: each of `v₁, v₂, v₃` has a unique ND consumer, and all 3 are pairwise distinct!
  have hne1 : (ndConsumers C (C.varCount + v₁.val)).Nonempty := by
    have hle := Finset.card_union_le (ndConsumers C (C.varCount + v₁.val))
      (ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val))
    have hle2 := Finset.card_union_le (ndConsumers C (C.varCount + v₂.val))
      (ndConsumers C (C.varCount + v₃.val))
    rw [Finset.union_assoc] at hnd3
    exact Finset.card_pos.mp (by omega)
  have hne2 : (ndConsumers C (C.varCount + v₂.val)).Nonempty := by
    have hle := Finset.card_union_le (ndConsumers C (C.varCount + v₁.val) ∪
      ndConsumers C (C.varCount + v₂.val)) (ndConsumers C (C.varCount + v₃.val))
    have hle2 := Finset.card_union_le (ndConsumers C (C.varCount + v₁.val))
      (ndConsumers C (C.varCount + v₂.val))
    exact Finset.card_pos.mp (by omega)
  have hne3 : (ndConsumers C (C.varCount + v₃.val)).Nonempty := by
    have hle := Finset.card_union_le (ndConsumers C (C.varCount + v₁.val) ∪
      ndConsumers C (C.varCount + v₂.val)) (ndConsumers C (C.varCount + v₃.val))
    have hle2 := Finset.card_union_le (ndConsumers C (C.varCount + v₁.val))
      (ndConsumers C (C.varCount + v₂.val))
    exact Finset.card_pos.mp (by omega)
  obtain ⟨u₁, hu₁⟩ := hne1; obtain ⟨u₂, hu₂⟩ := hne2; obtain ⟨u₃, hu₃⟩ := hne3
  have hsub_u : ndConsumers C (C.varCount + v₁.val) ∪ ndConsumers C (C.varCount + v₂.val) ∪
      ndConsumers C (C.varCount + v₃.val) ⊆ {u₁, u₂, u₃} := by
    intro u hu
    have hsing : ∀ (v : Fin C.gates.length) (u0 : Fin C.gates.length),
        (ndConsumers C (C.varCount + v.val)).card ≤ 1 →
        u0 ∈ ndConsumers C (C.varCount + v.val) →
        ∀ z ∈ ndConsumers C (C.varCount + v.val), z = u0 := by
      intro v u0 hle hu0 z hz
      by_contra hne
      have hgt := Finset.one_lt_card.mpr ⟨z, hz, u0, hu0, hne⟩; omega
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with (h1 | h2) | h3
    · exact Or.inl (hsing v₁ u₁ (by omega) hu₁ u h1)
    · exact Or.inr (Or.inl (hsing v₂ u₂ (by omega) hu₂ u h2))
    · exact Or.inr (Or.inr (hsing v₃ u₃ (by omega) hu₃ u h3))
  have hcard_u : 3 ≤ ({u₁, u₂, u₃} : Finset (Fin C.gates.length)).card :=
    Nat.le_trans hnd3 (Finset.card_le_card hsub_u)
  have hu12 : u₁ ≠ u₂ := by
    intro h; subst h
    have : ({u₁, u₁, u₃} : Finset _).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
    omega
  have hu13 : u₁ ≠ u₃ := by
    intro h; subst h
    have : ({u₁, u₂, u₁} : Finset _).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
    omega
  have hu23 : u₂ ≠ u₃ := by
    intro h; subst h
    have : ({u₁, u₂, u₂} : Finset _).card ≤ 2 := by
      rw [show ({u₁, u₂, u₂} : Finset _) = {u₁, u₂} by ext z; simp]; exact Finset.card_le_two
    omega
  -- Helper: if `b` blocks two distinct gates `va, vb ∈ {v₁, v₂, v₃}` with distinct ND consumers `ua, ub`, done!
  have hcaseB : ∀ (b : Bool) (va vb : Fin C.gates.length) (ua ub : Fin C.gates.length),
      va ∈ ({v₁, v₂, v₃} : Finset _) → vb ∈ ({v₁, v₂, v₃} : Finset _) →
      ua ∈ ndConsumers C (C.varCount + va.val) → ub ∈ ndConsumers C (C.varCount + vb.val) →
      ua ≠ ub →
      gateBlockVal (C.gates[va.val]'va.isLt) x = b →
      gateBlockVal (C.gates[vb.val]'vb.isLt) x = b →
      ∃ (E : B2Circuit), ValidU2For (n - 1) (restrictFn f x b) E ∧
        sdMeasure E + 5 ≤ sdMeasure C := by
    intro b va vb ua ub hva hvb hua hub huab hba hbb
    have hua_c := (Finset.mem_filter.mp hua).1; have hub_c := (Finset.mem_filter.mp hub).1
    have hua_ni := hnot_in_123 va hva ua hua_c; have hub_ni := hnot_in_123 vb hvb ub hub_c
    let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, ua, ub}
    have hRcard : R.card = 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hua_ni hub_ni
      dsimp only [R]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, Ne.symm hua_ni.1, Ne.symm hub_ni.1]),
        Finset.card_insert_of_notMem (by simp [h23, Ne.symm hua_ni.2.1, Ne.symm hub_ni.2.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hua_ni.2.2, Ne.symm hub_ni.2.2]),
        Finset.card_insert_of_notMem (by simp [huab]), Finset.card_singleton]
    have hpx := propWire_set_self C (hvc ▸ hx) b
    have hpva := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ va.isLt (hr_of va hva) (by rw [hba]; exact hpx)
    have hpvb := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ vb.isLt (hr_of vb hvb) (by rw [hbb]; exact hpx)
    obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx b R ∅
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
        · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₁ (by simp)) (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₂ (by simp)) (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₃ (by simp)) (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hua_c).2 (by rw [hpva]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hub_c).2 (by rw [hpvb]; rfl)))
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
        · exact hnd_v v₁ (by simp)
        · exact hnd_v v₂ (by simp)
        · exact hnd_v v₃ (by simp)
        · exact (Finset.mem_filter.mp hua).2
        · exact (Finset.mem_filter.mp hub).2)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hx_deg
    refine ⟨E, hval, ?_⟩
    rw [hRcard, Finset.card_empty] at hsd; omega
  obtain ⟨b, hb⟩ := pigeonhole_three_gates_block_two
    (C.gates[v₁.val]'v₁.isLt) (C.gates[v₂.val]'v₂.isLt) (C.gates[v₃.val]'v₃.isLt) x
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · exact ⟨b, hcaseB b v₁ v₂ u₁ u₂ (by simp) (by simp) hu₁ hu₂ hu12 h1 h2⟩
  · exact ⟨b, hcaseB b v₁ v₃ u₁ u₃ (by simp) (by simp) hu₁ hu₃ hu13 h1 h3⟩
  · exact ⟨b, hcaseB b v₂ v₃ u₂ u₃ (by simp) (by simp) hu₂ hu₃ hu23 h2 h3⟩

/-- **Lemma 4.4 (`im02_lemma_4_4`):**
If `2 * k + 4 ≤ n`, `k + 5 ≤ n`, `2 ≤ k`, `gateConsumers C x = {v₁, v₂, v₃}` (distinct),
`v₁` has at least one ND consumer, and both `v₂, v₃` take only input variables `< C.varCount`,
then fixing `x` appropriately decreases `sdMeasure` by at least `5`. -/
theorem im02_lemma_4_4 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn1 : 2 * k + 4 ≤ n) (hn2 : k + 5 ≤ n)
    (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    {x : Nat} (hx : x < n) {v₁ v₂ v₃ : Fin C.gates.length}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hcov : gateConsumers C x = {v₁, v₂, v₃})
    (hv1_nd : (ndConsumers C (C.varCount + v₁.val)).Nonempty)
    (hv2_in : (C.gates[v₂.val]'v₂.isLt).lhs < C.varCount ∧ (C.gates[v₂.val]'v₂.isLt).rhs < C.varCount)
    (hv3_in : (C.gates[v₃.val]'v₃.isLt).lhs < C.varCount ∧ (C.gates[v₃.val]'v₃.isLt).rhs < C.varCount) :
    ∃ (b : Bool) (E : B2Circuit), ValidU2For (n - 1) (restrictFn f x b) E ∧
      sdMeasure E + 5 ≤ sdMeasure C := by
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1
  have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx_deg : 2 ≤ gateRefCount C x := by
    rw [← card_gateConsumers_eq_gateRefCount, hcov]
    have hc : ({v₁, v₂, v₃} : Finset _).card = 3 := by
      simp [Finset.card_insert_of_notMem, h12, h13, h23]
    omega
  have hr_of : ∀ v ∈ ({v₁, v₂, v₃} : Finset (Fin C.gates.length)),
      gateReads (C.gates[v.val]'v.isLt) x := fun v hv =>
    (Finset.mem_filter.mp (show v ∈ gateConsumers C x by rw [hcov]; exact hv)).2
  have hnd_v : ∀ v ∈ ({v₁, v₂, v₃} : Finset (Fin C.gates.length)), IsNDGate C v.val v.isLt :=
    fun v hv => gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx) hx_deg v.isLt (hr_of v hv)
  have hnot_in_123 : ∀ v ∈ ({v₁, v₂, v₃} : Finset (Fin C.gates.length)),
      ∀ u ∈ gateConsumers C (C.varCount + v.val), u ∉ ({v₁, v₂, v₃} : Finset (Fin C.gates.length)) := by
    intro v hv u hu hu123
    exact lexMinSD_no_triangle (by omega) h2d hmin hx v.isLt u.isLt (hr_of v hv)
      ⟨hr_of u hu123, hvc ▸ (Finset.mem_filter.mp hu).2⟩
  have hp2 := inputGate_props hk2 (by omega) hstd hmin v₂.isLt hv2_in.1 hv2_in.2
  have hp3 := inputGate_props hk2 (by omega) hstd hmin v₃.isLt hv3_in.1 hv3_in.2
  -- Consumers of `v₂` and `v₃` are nonempty and all ND
  have hne2 : (gateConsumers C (C.varCount + v₂.val)).Nonempty :=
    Finset.card_pos.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hp2.2.2.1)
  have hne3 : (gateConsumers C (C.varCount + v₃.val)).Nonempty :=
    Finset.card_pos.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hp3.2.2.1)
  -- Helper for Case B (symmetric in `v₂` and `v₃`!)
  have hcaseB : ∀ (va vb : Fin C.gates.length),
      (va = v₂ ∧ vb = v₃ ∨ va = v₃ ∧ vb = v₂) →
      (gateConsumers C (C.varCount + v₁.val) ∩ gateConsumers C (C.varCount + va.val)).Nonempty →
      ∃ (b : Bool) (E : B2Circuit), ValidU2For (n - 1) (restrictFn f x b) E ∧
        sdMeasure E + 5 ≤ sdMeasure C := by
    intro va vb hswap hinter
    obtain ⟨v₄, hv₄⟩ := hinter
    rcases Finset.mem_inter.mp hv₄ with ⟨hv4_1, hv4_a⟩
    have hva_in : (C.gates[va.val]'va.isLt).lhs < C.varCount ∧
        (C.gates[va.val]'va.isLt).rhs < C.varCount := by
      rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hv2_in; exact hv3_in]
    have hvb_in : (C.gates[vb.val]'vb.isLt).lhs < C.varCount ∧
        (C.gates[vb.val]'vb.isLt).rhs < C.varCount := by
      rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hv3_in; exact hv2_in]
    have hpa := inputGate_props hk2 (by omega) hstd hmin va.isLt hva_in.1 hva_in.2
    have hpb := inputGate_props hk2 (by omega) hstd hmin vb.isLt hvb_in.1 hvb_in.2
    have hv4_nd : IsNDGate C v₄.val v₄.isLt := hpa.2.2.2 v₄ hv4_a
    have hva_mem : va ∈ ({v₁, v₂, v₃} : Finset _) := by
      rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hvb_mem : vb ∈ ({v₁, v₂, v₃} : Finset _) := by
      rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have h1a : v₁ ≠ va := by rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h12; exact h13]
    have hab : va ≠ vb := by rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h23; exact h23.symm]
    have h1b : v₁ ≠ vb := by rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h13; exact h12]
    have hv4_ni : v₄ ∉ ({v₁, v₂, v₃} : Finset _) := hnot_in_123 v₁ (by simp) v₄ hv4_1
    by_cases hsame : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x =
        gateBlockVal (C.gates[va.val]'va.isLt) x
    · -- Case B.1: `x := b` blocks both `v₁` and `va`, killing `v₄`!
      let b := gateBlockVal (C.gates[v₁.val]'v₁.isLt) x
      let θx := (PartialAssign.empty C.varCount).set ⟨x, hvc ▸ hx⟩ b
      have hpx := propWire_set_self C (hvc ▸ hx) b
      have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx v₁.isLt (hr_of v₁ (by simp)) hpx
      have hpva := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx va.isLt (hr_of va hva_mem)
        (hsame.symm ▸ hpx)
      -- Both inputs of `v₄` are `{C.varCount + v₁, C.varCount + va}`, so `v₄` is killed under `θx`!
      have hpv4_some : (propWire C θx (C.varCount + v₄.val)).isSome = true := by
        have hr4_1 := (Finset.mem_filter.mp hv4_1).2
        have hr4_a := (Finset.mem_filter.mp hv4_a).2
        have hne_1a : C.varCount + v₁.val ≠ C.varCount + va.val := by intro h; exact h1a (Fin.ext (by omega))
        rw [propWire_gate hwf θx v₄.isLt]
        rcases hr4_1 with h1l | h1r <;> rcases hr4_a with hal | har
        · exact absurd (h1l.symm.trans hal) hne_1a
        · rw [h1l, har, hpv1, hpva]; rfl
        · rw [hal, h1r, hpva, hpv1]; rfl
        · exact absurd (h1r.symm.trans har) hne_1a
      obtain ⟨c4, hc4⟩ := Option.isSome_iff_exists.mp hpv4_some
      have hcnt_x : θx.fixedCount + k ≤ n := by
        have : θx.fixedCount = 1 := by
          dsimp only [PartialAssign.fixedCount, PartialAssign.fixedSet]
          have heq : (Finset.univ.filter fun v : Fin C.varCount => (θx v).isSome) = {⟨x, hvc ▸ hx⟩} := by
            ext v; simp [θx, PartialAssign.set, PartialAssign.empty]
          rw [heq, Finset.card_singleton]
        omega
      have hno1 := (not_out_of_prop_const hk2 (by omega) hstd hmin θx hcnt_x v₁.isLt hpv1).1
      have hnoa := (not_out_of_prop_const hk2 (by omega) hstd hmin θx hcnt_x va.isLt hpva).1
      have hno4 := (not_out_of_prop_const hk2 (by omega) hstd hmin θx hcnt_x v₄.isLt hc4).1
      -- Fix `vb`'s other input `xl` to block `vb`
      let gb := C.gates[vb.val]'vb.isLt
      let xl := if gb.lhs = x then gb.rhs else gb.lhs
      have hxl_lt : xl < C.varCount := by dsimp only [xl]; split_ifs <;> [exact hvb_in.2; exact hvb_in.1]
      have hxl_ne : xl ≠ x := by
        have hlr := (hred vb.val vb.isLt).2.1
        dsimp only [xl]; split_ifs with h
        · rw [← h]; exact hlr.symm
        · exact h
      have hxl_deg : 2 ≤ gateRefCount C xl := by
        dsimp only [xl]; split_ifs <;> [exact hpb.1.2; exact hpb.1.1]
      have hrb_xl : gateReads gb xl := by dsimp only [xl]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      let bl := gateBlockVal gb xl
      let θl := (PartialAssign.empty C.varCount).set ⟨xl, hxl_lt⟩ bl
      have hcnt_l : θl.fixedCount + 2 * k ≤ n := by
        have : θl.fixedCount = 1 := by
          dsimp only [PartialAssign.fixedCount, PartialAssign.fixedSet]
          have heq : (Finset.univ.filter fun v : Fin C.varCount => (θl v).isSome) = {⟨xl, hxl_lt⟩} := by
            ext v; simp [θl, PartialAssign.set, PartialAssign.empty]
          rw [heq, Finset.card_singleton]
        omega
      have hpl := propWire_set_self C hxl_lt bl
      have hpvb := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θl vb.isLt hrb_xl hpl
      obtain ⟨v₆, hv6_nS, hv6_nd, hv6_unblk, j_src, hj_src, hv6_reads⟩ :=
        exists_nd_consumer_of_closed_set hk2 (by omega) hstd hmin θl hcnt_l
          (fun y hy => by
            have hy1 := (mem_degVarFinset_iff_of_reduced hred y).mp hy
            have hne' : y ≠ ⟨xl, hxl_lt⟩ := fun h => by rw [h] at hy1; dsimp only at hy1; omega
            simp [θl, PartialAssign.set, PartialAssign.empty, hne'])
          (x := ⟨x, hvc ▸ hx⟩) (by
            have hne' : (⟨x, hvc ▸ hx⟩ : Fin C.varCount) ≠ ⟨xl, hxl_lt⟩ := fun h => hxl_ne (congrArg Fin.val h).symm
            simp [θl, PartialAssign.set, PartialAssign.empty, hne'])
          hx_deg {v₁, va, v₄}
          (fun j hj => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl <;> assumption)
          (fun m hrm hm_nS => by
            have hm_mem : m ∈ ({v₁, v₂, v₃} : Finset _) := by
              rw [← hcov]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩
            have hm_eq_vb : m = vb := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem hm_nS
              rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
            subst hm_eq_vb; exact Or.inl (by rw [hpvb]; rfl))
      have hv6_ne_vb : v₆ ≠ vb := by intro h; subst h; rw [hpvb] at hv6_unblk; cases hv6_unblk
      have hv6_ni : v₆ ∉ ({v₁, v₂, v₃} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv6_nS ⊢
        rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      have hv6_ne4 : v₆ ≠ v₄ := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv6_nS; exact hv6_nS.2.2
      let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₄, v₆}
      have hRcard : R.card = 5 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv4_ni hv6_ni
        dsimp only [R]
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, Ne.symm hv4_ni.1, Ne.symm hv6_ni.1]),
          Finset.card_insert_of_notMem (by simp [h23, Ne.symm hv4_ni.2.1, Ne.symm hv6_ni.2.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hv4_ni.2.2, Ne.symm hv6_ni.2.2]),
          Finset.card_insert_of_notMem (by simp [hv6_ne4.symm]), Finset.card_singleton]
      obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx b R ∅
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
          · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₁ (by simp)) (by rw [hpx]; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₂ (by simp)) (by rw [hpx]; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₃ (by simp)) (by rw [hpx]; rfl))
          · exact Or.inl hpv4_some
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hj_src
            rcases hj_src with rfl | rfl | rfl
            · exact Or.inr (propWire_input_isSome_of_reads _ hv6_reads (by rw [hpv1]; rfl))
            · exact Or.inr (propWire_input_isSome_of_reads _ hv6_reads (by rw [hpva]; rfl))
            · exact Or.inr (propWire_input_isSome_of_reads _ hv6_reads hpv4_some))
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
          · exact hnd_v v₁ (by simp)
          · exact hnd_v v₂ (by simp)
          · exact hnd_v v₃ (by simp)
          · exact hv4_nd
          · exact hv6_nd)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hx_deg
      refine ⟨b, E, hval, ?_⟩
      rw [hRcard, Finset.card_empty] at hsd; omega
    · -- Case B.2: `gateBlockVal v₁ x ≠ gateBlockVal va x`, so `vb` matches one of them!
      have hneb : (gateConsumers C (C.varCount + vb.val)).Nonempty :=
        Finset.card_pos.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hpb.2.2.1)
      obtain ⟨v₅, hv₅⟩ := hneb
      have hv5_nd : IsNDGate C v₅.val v₅.isLt := hpb.2.2.2 v₅ hv₅
      have hv5_ni : v₅ ∉ ({v₁, v₂, v₃} : Finset _) := hnot_in_123 vb hvb_mem v₅ hv₅
      have hv45 : v₄ ≠ v₅ := by
        intro heq; subst heq
        have hr4_1 := (Finset.mem_filter.mp hv4_1).2
        have hr4_a := (Finset.mem_filter.mp hv4_a).2
        have hr4_b := (Finset.mem_filter.mp hv₅).2
        rcases hr4_1 with h1 | h1 <;> rcases hr4_a with h2 | h2 <;> rcases hr4_b with h3 | h3
        · exact h1a (Fin.ext (by omega))
        · exact h1a (Fin.ext (by omega))
        · exact h1b (Fin.ext (by omega))
        · exact hab (Fin.ext (by omega))
        · exact hab (Fin.ext (by omega))
        · exact h1b (Fin.ext (by omega))
        · exact h1a (Fin.ext (by omega))
        · exact h1a (Fin.ext (by omega))
      let b := gateBlockVal (C.gates[vb.val]'vb.isLt) x
      have hb_match : gateBlockVal (C.gates[v₁.val]'v₁.isLt) x = b ∨
          gateBlockVal (C.gates[va.val]'va.isLt) x = b := by
        dsimp only [b]
        generalize gateBlockVal (C.gates[v₁.val]'v₁.isLt) x = b1 at hsame ⊢
        generalize gateBlockVal (C.gates[va.val]'va.isLt) x = b2 at hsame ⊢
        generalize gateBlockVal (C.gates[vb.val]'vb.isLt) x = b3
        cases b1 <;> cases b2 <;> cases b3 <;> first | (left; rfl) | (right; rfl) | exact absurd rfl hsame
      let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₄, v₅}
      have hRcard : R.card = 5 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv4_ni hv5_ni
        dsimp only [R]
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, Ne.symm hv4_ni.1, Ne.symm hv5_ni.1]),
          Finset.card_insert_of_notMem (by simp [h23, Ne.symm hv4_ni.2.1, Ne.symm hv5_ni.2.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hv4_ni.2.2, Ne.symm hv5_ni.2.2]),
          Finset.card_insert_of_notMem (by simp [hv45]), Finset.card_singleton]
      have hpx := propWire_set_self C (hvc ▸ hx) b
      have hpvb := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ vb.isLt (hr_of vb hvb_mem) hpx
      obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx b R ∅
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
          · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₁ (by simp)) (by rw [hpx]; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₂ (by simp)) (by rw [hpx]; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₃ (by simp)) (by rw [hpx]; rfl))
          · rcases hb_match with hm1 | hma
            · have hp1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₁.isLt
                (hr_of v₁ (by simp)) (by rw [hm1]; exact hpx)
              exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv4_1).2 (by rw [hp1]; rfl))
            · have hpa' := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ va.isLt
                (hr_of va hva_mem) (by rw [hma]; exact hpx)
              exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv4_a).2 (by rw [hpa']; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv₅).2 (by rw [hpvb]; rfl)))
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
          · exact hnd_v v₁ (by simp)
          · exact hnd_v v₂ (by simp)
          · exact hnd_v v₃ (by simp)
          · exact hv4_nd
          · exact hv5_nd)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hx_deg
      refine ⟨b, E, hval, ?_⟩
      rw [hRcard, Finset.card_empty] at hsd; omega
  -- Split into Case B (1∩2 or 1∩3 nonempty), Case C (2∩3 nonempty), or Case A (all pairwise disjoint)!
  by_cases hB1 : (gateConsumers C (C.varCount + v₁.val) ∩ gateConsumers C (C.varCount + v₂.val)).Nonempty
  · exact hcaseB v₂ v₃ (Or.inl ⟨rfl, rfl⟩) hB1
  by_cases hB2 : (gateConsumers C (C.varCount + v₁.val) ∩ gateConsumers C (C.varCount + v₃.val)).Nonempty
  · exact hcaseB v₃ v₂ (Or.inr ⟨rfl, rfl⟩) hB2
  obtain ⟨v₄, hv₄⟩ := hv1_nd
  have hv4_c := (Finset.mem_filter.mp hv₄).1
  have hv4_nd := (Finset.mem_filter.mp hv₄).2
  have hv4_ni := hnot_in_123 v₁ (by simp) v₄ hv4_c
  by_cases hC : (gateConsumers C (C.varCount + v₂.val) ∩ gateConsumers C (C.varCount + v₃.val)).Nonempty
  · -- Case C: `v₅ ∈ OUT(v₂) ∩ OUT(v₃)`
    obtain ⟨v₅, hv₅⟩ := hC
    rcases Finset.mem_inter.mp hv₅ with ⟨hv5_2, hv5_3⟩
    have hv5_nd : IsNDGate C v₅.val v₅.isLt := hp2.2.2.2 v₅ hv5_2
    have hv5_ni := hnot_in_123 v₂ (by simp) v₅ hv5_2
    have hv45 : v₄ ≠ v₅ := by
      intro heq; subst heq; exact hB1 ⟨v₄, Finset.mem_inter.mpr ⟨hv4_c, hv5_2⟩⟩
    by_cases hsame : gateBlockVal (C.gates[v₂.val]'v₂.isLt) x =
        gateBlockVal (C.gates[v₃.val]'v₃.isLt) x
    · -- Case C.1: `x := b` blocks both `v₂` and `v₃`, killing `v₅`!
      let b := gateBlockVal (C.gates[v₂.val]'v₂.isLt) x
      let θx := (PartialAssign.empty C.varCount).set ⟨x, hvc ▸ hx⟩ b
      have hpx := propWire_set_self C (hvc ▸ hx) b
      have hpv2 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx v₂.isLt (hr_of v₂ (by simp)) hpx
      have hpv3 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θx v₃.isLt (hr_of v₃ (by simp))
        (hsame.symm ▸ hpx)
      have hpv5_some : (propWire C θx (C.varCount + v₅.val)).isSome = true := by
        have hr5_2 := (Finset.mem_filter.mp hv5_2).2; have hr5_3 := (Finset.mem_filter.mp hv5_3).2
        have hne23 : C.varCount + v₂.val ≠ C.varCount + v₃.val := fun h => h23 (Fin.ext (by omega))
        rw [propWire_gate hwf θx v₅.isLt]
        rcases hr5_2 with h2l | h2r <;> rcases hr5_3 with h3l | h3r
        · exact absurd (h2l.symm.trans h3l) hne23
        · rw [h2l, h3r, hpv2, hpv3]; rfl
        · rw [h3l, h2r, hpv3, hpv2]; rfl
        · exact absurd (h2r.symm.trans h3r) hne23
      obtain ⟨c5, hc5⟩ := Option.isSome_iff_exists.mp hpv5_some
      have hcnt_x : θx.fixedCount + k ≤ n := by
        have : θx.fixedCount = 1 := by
          dsimp only [PartialAssign.fixedCount, PartialAssign.fixedSet]
          have heq : (Finset.univ.filter fun v : Fin C.varCount => (θx v).isSome) = {⟨x, hvc ▸ hx⟩} := by
            ext v; simp [θx, PartialAssign.set, PartialAssign.empty]
          rw [heq, Finset.card_singleton]
        omega
      have href5 := (not_out_of_prop_const hk2 (by omega) hstd hmin θx hcnt_x v₅.isLt hc5).2
      have hne5 : (gateConsumers C (C.varCount + v₅.val)).Nonempty :=
        Finset.card_pos.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact href5)
      obtain ⟨v₆, hv₆⟩ := hne5
      -- `(faninVars C (C.varCount + v₅)).card ≤ 4 ≤ n - k`, so `v₆` is ND!
      have hfv5 : (faninVars C (C.varCount + v₅.val)).card ≤ 4 := by
        rw [faninVars_gate hwf v₅.isLt]
        have hr5_2 := (Finset.mem_filter.mp hv5_2).2; have hr5_3 := (Finset.mem_filter.mp hv5_3).2
        have hf2 := card_faninVars_le_two_of_inputs hwf v₂.isLt hv2_in.1 hv2_in.2
        have hf3 := card_faninVars_le_two_of_inputs hwf v₃.isLt hv3_in.1 hv3_in.2
        have hne23 : C.varCount + v₂.val ≠ C.varCount + v₃.val := fun h => h23 (Fin.ext (by omega))
        have hle := Finset.card_union_le (faninVars C (C.gates[v₅.val]'v₅.isLt).lhs)
          (faninVars C (C.gates[v₅.val]'v₅.isLt).rhs)
        rcases hr5_2 with h2l | h2r <;> rcases hr5_3 with h3l | h3r
        · exact absurd (h2l.symm.trans h3l) hne23
        · rw [h2l, h3r] at hle ⊢; omega
        · rw [h3l, h2r] at hle ⊢; omega
        · exact absurd (h2r.symm.trans h3r) hne23
      have hv6_nd : IsNDGate C v₆.val v₆.isLt :=
        gate_reading_small_gate_is_ND hk2 (by omega) hstd hmin (by omega) v₆.isLt
          (Finset.mem_filter.mp hv₆).2
      have hv6_ne2 : v₆ ≠ v₂ := by
        intro h; subst h; rcases (Finset.mem_filter.mp hv₆).2 with hl | hr <;> omega
      have hv6_ne3 : v₆ ≠ v₃ := by
        intro h; subst h; rcases (Finset.mem_filter.mp hv₆).2 with hl | hr <;> omega
      have hv6_ne5 : v₆ ≠ v₅ := by
        intro h; subst h
        have hgw : (C.gates[v₆.val]'v₆.isLt).lhs < C.varCount + v₆.val ∧
            (C.gates[v₆.val]'v₆.isLt).rhs < C.varCount + v₆.val := by simpa using hwf.2 v₆
        rcases (Finset.mem_filter.mp hv₆).2 with hl | hr <;> omega
      by_cases hv61 : v₆ = v₁
      · -- `v₅ → v₁`, so `v₁` receives BOTH `x` and `v₅`, hence `v₁` is KILLED too, removing `v₄`!
        subst hv61
        have hpv1_some : (propWire C θx (C.varCount + v₆.val)).isSome = true := by
          have hr1_x := hr_of v₆ (by simp); have hr1_5 := (Finset.mem_filter.mp hv₆).2
          rw [propWire_gate hwf θx v₆.isLt]
          rcases hr1_x with hxl | hxr <;> rcases hr1_5 with h5l | h5r
          · omega
          · rw [hxl, h5r, hpx, hc5]; rfl
          · rw [h5l, hxr, hc5, hpx]; rfl
          · omega
        let R : Finset (Fin C.gates.length) := {v₆, v₂, v₃, v₄, v₅}
        have hRcard : R.card = 5 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv4_ni hv5_ni
          dsimp only [R]
          rw [Finset.card_insert_of_notMem (by simp [h12, h13, Ne.symm hv4_ni.1, Ne.symm hv5_ni.1]),
            Finset.card_insert_of_notMem (by simp [h23, Ne.symm hv4_ni.2.1, Ne.symm hv5_ni.2.1]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hv4_ni.2.2, Ne.symm hv5_ni.2.2]),
            Finset.card_insert_of_notMem (by simp [hv45]), Finset.card_singleton]
        obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx b R ∅
          (fun j hj => by
            simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
            · exact Or.inl hpv1_some
            · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₂ (by simp)) (by rw [hpx]; rfl))
            · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₃ (by simp)) (by rw [hpx]; rfl))
            · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv4_c).2 hpv1_some)
            · exact Or.inl hpv5_some)
          (fun j hj => by
            simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
            · exact hnd_v v₆ (by simp)
            · exact hnd_v v₂ (by simp)
            · exact hnd_v v₃ (by simp)
            · exact hv4_nd
            · exact hv5_nd)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hx_deg
        refine ⟨b, E, hval, ?_⟩
        rw [hRcard, Finset.card_empty] at hsd; omega
      · let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₅, v₆}
        have hRcard : R.card = 5 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv5_ni
          dsimp only [R]
          rw [Finset.card_insert_of_notMem (by simp [h12, h13, Ne.symm hv5_ni.1, Ne.symm hv61]),
            Finset.card_insert_of_notMem (by simp [h23, Ne.symm hv5_ni.2.1, Ne.symm hv6_ne2]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hv5_ni.2.2, Ne.symm hv6_ne3]),
            Finset.card_insert_of_notMem (by simp [hv6_ne5.symm]), Finset.card_singleton]
        obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx b R ∅
          (fun j hj => by
            simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
            · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₁ (by simp)) (by rw [hpx]; rfl))
            · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₂ (by simp)) (by rw [hpx]; rfl))
            · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₃ (by simp)) (by rw [hpx]; rfl))
            · exact Or.inl hpv5_some
            · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv₆).2 hpv5_some))
          (fun j hj => by
            simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
            · exact hnd_v v₁ (by simp)
            · exact hnd_v v₂ (by simp)
            · exact hnd_v v₃ (by simp)
            · exact hv5_nd
            · exact hv6_nd)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hx_deg
        refine ⟨b, E, hval, ?_⟩
        rw [hRcard, Finset.card_empty] at hsd; omega
    · -- Case C.2: `gateBlockVal v₂ x ≠ gateBlockVal v₃ x`, so `v₁` matches one of `{v₂, v₃}`!
      let b := gateBlockVal (C.gates[v₁.val]'v₁.isLt) x
      have hb_match : gateBlockVal (C.gates[v₂.val]'v₂.isLt) x = b ∨
          gateBlockVal (C.gates[v₃.val]'v₃.isLt) x = b := by
        dsimp only [b]
        generalize gateBlockVal (C.gates[v₁.val]'v₁.isLt) x = b1
        generalize gateBlockVal (C.gates[v₂.val]'v₂.isLt) x = b2 at hsame ⊢
        generalize gateBlockVal (C.gates[v₃.val]'v₃.isLt) x = b3 at hsame ⊢
        cases b1 <;> cases b2 <;> cases b3 <;> first | (left; rfl) | (right; rfl) | exact absurd rfl hsame
      let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₄, v₅}
      have hRcard : R.card = 5 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv4_ni hv5_ni
        dsimp only [R]
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, Ne.symm hv4_ni.1, Ne.symm hv5_ni.1]),
          Finset.card_insert_of_notMem (by simp [h23, Ne.symm hv4_ni.2.1, Ne.symm hv5_ni.2.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hv4_ni.2.2, Ne.symm hv5_ni.2.2]),
          Finset.card_insert_of_notMem (by simp [hv45]), Finset.card_singleton]
      have hpx := propWire_set_self C (hvc ▸ hx) b
      have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₁.isLt (hr_of v₁ (by simp)) hpx
      obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx b R ∅
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
          · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₁ (by simp)) (by rw [hpx]; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₂ (by simp)) (by rw [hpx]; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ (hr_of v₃ (by simp)) (by rw [hpx]; rfl))
          · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv4_c).2 (by rw [hpv1]; rfl))
          · rcases hb_match with hm2 | hm3
            · have hp2' := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₂.isLt
                (hr_of v₂ (by simp)) (by rw [hm2]; exact hpx)
              exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv5_2).2 (by rw [hp2']; rfl))
            · have hp3' := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₃.isLt
                (hr_of v₃ (by simp)) (by rw [hm3]; exact hpx)
              exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv5_3).2 (by rw [hp3']; rfl)))
        (fun j hj => by
          simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hj | hj | hj | hj | hj <;> rw [hj]
          · exact hnd_v v₁ (by simp)
          · exact hnd_v v₂ (by simp)
          · exact hnd_v v₃ (by simp)
          · exact hv4_nd
          · exact hv5_nd)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hx_deg
      refine ⟨b, E, hval, ?_⟩
      rw [hRcard, Finset.card_empty] at hsd; omega
  · -- Case A: all three consumer sets are pairwise disjoint → apply `im02_lemma_4_3`!
    obtain ⟨v₅, hv₅⟩ := hne2; obtain ⟨v₆, hv₆⟩ := hne3
    have hv5_nd : v₅ ∈ ndConsumers C (C.varCount + v₂.val) :=
      Finset.mem_filter.mpr ⟨hv₅, hp2.2.2.2 v₅ hv₅⟩
    have hv6_nd : v₆ ∈ ndConsumers C (C.varCount + v₃.val) :=
      Finset.mem_filter.mpr ⟨hv₆, hp3.2.2.2 v₆ hv₆⟩
    have h45 : v₄ ≠ v₅ := fun h => hB1 ⟨v₄, Finset.mem_inter.mpr ⟨hv4_c, h ▸ hv₅⟩⟩
    have h46 : v₄ ≠ v₆ := fun h => hB2 ⟨v₄, Finset.mem_inter.mpr ⟨hv4_c, h ▸ hv₆⟩⟩
    have h56 : v₅ ≠ v₆ := fun h => hC ⟨v₅, Finset.mem_inter.mpr ⟨hv₅, h ▸ hv₆⟩⟩
    have hsub : ({v₄, v₅, v₆} : Finset _) ⊆ ndConsumers C (C.varCount + v₁.val) ∪
        ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu ⊢
      rcases hu with rfl | rfl | rfl
      · exact Or.inl (Or.inl hv₄)
      · exact Or.inl (Or.inr hv5_nd)
      · exact Or.inr hv6_nd
    have h3 : 3 ≤ (ndConsumers C (C.varCount + v₁.val) ∪
        ndConsumers C (C.varCount + v₂.val) ∪ ndConsumers C (C.varCount + v₃.val)).card := by
      have hc : ({v₄, v₅, v₆} : Finset _).card = 3 := by
        simp [Finset.card_insert_of_notMem, h45, h46, h56]
      exact hc ▸ Finset.card_le_card hsub
    exact im02_lemma_4_3 hk2 (by omega) hstd hmin hx h12 h13 h23 hcov h3

/-- **Lemma 4.5 (`im02_lemma_4_5`):**
If `2 * k + 4 ≤ n`, `2 ≤ k`, `x₁ ≠ x₂ < n` share two distinct gates `{v₁, v₂} ⊆ OUT(x₁) ∩ OUT(x₂)`
and `(OUT(x₁) ∪ OUT(x₂)) \ {v₁, v₂}` is nonempty, then at least one gate `v_l` in
`(OUT(x₁) ∪ OUT(x₂)) \ {v₁, v₂}` has an ND consumer gate. -/
theorem im02_lemma_4_5 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn1 : 2 * k + 4 ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    {x₁ x₂ : Nat} (hx1 : x₁ < n) (hx2 : x₂ < n) (hne : x₁ ≠ x₂)
    {v₁ v₂ : Fin C.gates.length} (hv12 : v₁ ≠ v₂)
    (h1_1 : v₁ ∈ gateConsumers C x₁) (h2_1 : v₂ ∈ gateConsumers C x₁)
    (h1_2 : v₁ ∈ gateConsumers C x₂) (h2_2 : v₂ ∈ gateConsumers C x₂)
    (hextra : ((gateConsumers C x₁ ∪ gateConsumers C x₂) \ {v₁, v₂}).Nonempty) :
    ∃ v_l ∈ (gateConsumers C x₁ ∪ gateConsumers C x₂) \ {v₁, v₂},
      (ndConsumers C (C.varCount + v_l.val)).Nonempty := by
  classical
  have _ := hextra
  by_contra hnone; push Not at hnone
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2; have hred := lexMinSD_reduced hmin
  subst hvc
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hdeg_le := lexMinSD_degeneracy_le_k hk2 (by omega) hstd hmin
  let U := (gateConsumers C x₁ ∪ gateConsumers C x₂) \ {v₁, v₂}
  obtain ⟨θ', _, hθ'_nd, hθ'_le, hdeg_blocked⟩ :=
    exists_degBlockAssign hwf hu hred (PartialAssign.empty C.varCount) (fun _ _ => rfl)
  have hθ'_cnt : θ'.fixedCount + k ≤ C.varCount := by
    have h0 : (PartialAssign.empty C.varCount).fixedCount = 0 := by
      simp [PartialAssign.fixedCount, PartialAssign.fixedSet, PartialAssign.empty]
    omega
  have hx1_deg : 2 ≤ gateRefCount C x₁ := by
    rw [← card_gateConsumers_eq_gateRefCount]
    exact Finset.one_lt_card.mpr ⟨v₁, h1_1, v₂, h2_1, hv12⟩
  have hx2_deg : 2 ≤ gateRefCount C x₂ := by
    rw [← card_gateConsumers_eq_gateRefCount]
    exact Finset.one_lt_card.mpr ⟨v₁, h1_2, v₂, h2_2, hv12⟩
  let x1F : Fin C.varCount := ⟨x₁, hx1⟩
  let x2F : Fin C.varCount := ⟨x₂, hx2⟩
  have hx1_free : θ' x1F = none := by
    have hni : x1F ∉ degVarFinset C := fun h => by
      have h1 := (mem_degVarFinset_iff_of_reduced hred x1F).mp h
      dsimp only [x1F] at h1; omega
    rw [hθ'_nd x1F hni]; rfl
  have hx2_free : θ' x2F = none := by
    have hni : x2F ∉ degVarFinset C := fun h => by
      have h1 := (mem_degVarFinset_iff_of_reduced hred x2F).mp h
      dsimp only [x2F] at h1; omega
    rw [hθ'_nd x2F hni]; rfl
  have hand1 : (C.gates[v₁.val]'v₁.isLt).op.isAndType = true :=
    b2Op_isAndType_of_isU2_not_deg (hu _ (List.getElem_mem v₁.isLt)) (hred v₁.val v₁.isLt).1
  have hand2 : (C.gates[v₂.val]'v₂.isLt).op.isAndType = true :=
    b2Op_isAndType_of_isU2_not_deg (hu _ (List.getElem_mem v₂.isLt)) (hred v₂.val v₂.isLt).1
  let op1 : B2Op := if (C.gates[v₁.val]'v₁.isLt).lhs = x₁ then (C.gates[v₁.val]'v₁.isLt).op
    else swapOp (C.gates[v₁.val]'v₁.isLt).op
  let op2 : B2Op := if (C.gates[v₂.val]'v₂.isLt).lhs = x₁ then (C.gates[v₂.val]'v₂.isLt).op
    else swapOp (C.gates[v₂.val]'v₂.isLt).op
  have hop1 : op1.isAndType = true := by dsimp only [op1]; split_ifs <;> [exact hand1; exact swapOp_isAndType hand1]
  have hop2 : op2.isAndType = true := by dsimp only [op2]; split_ifs <;> [exact hand2; exact swapOp_isAndType hand2]
  obtain ⟨p₁, p₂, hpne, hcol1, hcol2⟩ := u2_pair_has_collision hop1 hop2
  obtain ⟨u, hdiff⟩ := isStronglyTwoDependent_partialAssign hstd θ' hθ'_cnt
    (fun h => hne (congrArg Fin.val h)) hx1_free hx2_free p₁ p₂ hpne
  apply hdiff
  let uOf : Bool × Bool → Fin C.varCount → Bool := fun p y =>
    if y = x1F then p.1 else if y = x2F then p.2 else u y
  have hcomp_of : ∀ p : Bool × Bool, ((θ'.set x1F p.1).set x2F p.2).complete u = θ'.complete (uOf p) := by
    intro p
    apply List.ext_getElem (by simp [PartialAssign.complete_length])
    intro r hr1 hr2; rw [← lookup_eq_getElem hr1, ← lookup_eq_getElem hr2]
    have hrc : r < C.varCount := by rwa [PartialAssign.complete_length] at hr1
    rw [PartialAssign.lookup_complete _ _ ⟨r, hrc⟩, PartialAssign.lookup_complete _ _ ⟨r, hrc⟩]
    by_cases h2 : (⟨r, hrc⟩ : Fin C.varCount) = x2F
    · rw [h2]; simp [PartialAssign.set, hx2_free, uOf, show x2F ≠ x1F from fun h => hne (congrArg Fin.val h).symm]
    · by_cases h1 : (⟨r, hrc⟩ : Fin C.varCount) = x1F
      · rw [h1]; simp [PartialAssign.set, hx1_free, uOf, show x1F ≠ x2F from fun h => hne (congrArg Fin.val h)]
      · simp [PartialAssign.set, h1, h2, uOf]
  have hlu_x1 : ∀ p, wireVal C (θ'.complete (uOf p)) x₁ = p.1 := fun p => by
    rw [wireVal_input (PartialAssign.complete_length _ _) hx1, PartialAssign.lookup_complete _ _ x1F, hx1_free]
    simp [uOf]
  have hlu_x2 : ∀ p, wireVal C (θ'.complete (uOf p)) x₂ = p.2 := fun p => by
    rw [wireVal_input (PartialAssign.complete_length _ _) hx2, PartialAssign.lookup_complete _ _ x2F, hx2_free]
    simp [uOf, show x2F ≠ x1F from fun h => hne (congrArg Fin.val h).symm]
  have hwire : ∀ w < C.varCount + C.gates.length, w ≠ x₁ → w ≠ x₂ →
      (∀ vl ∈ U, w ≠ C.varCount + vl.val) →
      wireVal C (θ'.complete (uOf p₁)) w = wireVal C (θ'.complete (uOf p₂)) w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
        intro hw hwx1 hwx2 hwU
        by_cases hwin : w < C.varCount
        · rw [wireVal_input (PartialAssign.complete_length θ' _) hwin,
            wireVal_input (PartialAssign.complete_length θ' _) hwin,
            PartialAssign.lookup_complete θ' _ ⟨w, hwin⟩,
            PartialAssign.lookup_complete θ' _ ⟨w, hwin⟩]
          have h1 : (⟨w, hwin⟩ : Fin C.varCount) ≠ x1F := fun h => hwx1 (congrArg Fin.val h)
          have h2 : (⟨w, hwin⟩ : Fin C.varCount) ≠ x2F := fun h => hwx2 (congrArg Fin.val h)
          simp [uOf, h1, h2]
        · have hk : w - C.varCount < C.gates.length := by omega
          have hwk : w = C.varCount + (w - C.varCount) := by omega
          let mF : Fin C.gates.length := ⟨w - C.varCount, hk⟩
          by_cases hm1 : mF = v₁
          · rw [hwk, show w - C.varCount = v₁.val from congrArg Fin.val hm1,
              wireVal_gate hwf _ v₁.isLt, wireVal_gate hwf _ v₁.isLt]
            have hr1 := (Finset.mem_filter.mp h1_1).2; have hr2 := (Finset.mem_filter.mp h1_2).2
            by_cases hgl : (C.gates[v₁.val]'v₁.isLt).lhs = x₁
            · have hgr : (C.gates[v₁.val]'v₁.isLt).rhs = x₂ := by
                rcases hr2 with h | h
                · exact absurd (hgl.symm.trans h) hne
                · exact h
              rw [hgl, hgr, hlu_x1 p₁, hlu_x2 p₁, hlu_x1 p₂, hlu_x2 p₂]
              simpa [op1, hgl] using hcol1
            · have hgr : (C.gates[v₁.val]'v₁.isLt).rhs = x₁ := hr1.resolve_left hgl
              have hgl' : (C.gates[v₁.val]'v₁.isLt).lhs = x₂ := by
                rcases hr2 with h | h
                · exact h
                · exact absurd (h.symm.trans hgr) hne.symm
              rw [hgl', hgr, hlu_x1 p₁, hlu_x2 p₁, hlu_x1 p₂, hlu_x2 p₂]
              simpa [op1, hgl] using hcol1
          by_cases hm2 : mF = v₂
          · rw [hwk, show w - C.varCount = v₂.val from congrArg Fin.val hm2,
              wireVal_gate hwf _ v₂.isLt, wireVal_gate hwf _ v₂.isLt]
            have hr1 := (Finset.mem_filter.mp h2_1).2; have hr2 := (Finset.mem_filter.mp h2_2).2
            by_cases hgl : (C.gates[v₂.val]'v₂.isLt).lhs = x₁
            · have hgr : (C.gates[v₂.val]'v₂.isLt).rhs = x₂ := by
                rcases hr2 with h | h
                · exact absurd (hgl.symm.trans h) hne
                · exact h
              rw [hgl, hgr, hlu_x1 p₁, hlu_x2 p₁, hlu_x1 p₂, hlu_x2 p₂]
              simpa [op2, hgl] using hcol2
            · have hgr : (C.gates[v₂.val]'v₂.isLt).rhs = x₁ := hr1.resolve_left hgl
              have hgl' : (C.gates[v₂.val]'v₂.isLt).lhs = x₂ := by
                rcases hr2 with h | h
                · exact h
                · exact absurd (h.symm.trans hgr) hne.symm
              rw [hgl', hgr, hlu_x1 p₁, hlu_x2 p₁, hlu_x1 p₂, hlu_x2 p₂]
              simpa [op2, hgl] using hcol2
          have hm_nU : mF ∉ U := fun hmU => hwU mF hmU hwk
          have hm_nx1 : ¬ gateReads (C.gates[mF.val]'mF.isLt) x₁ := by
            intro hr; apply hm_nU
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩),
              by simp [hm1, hm2]⟩
          have hm_nx2 : ¬ gateReads (C.gates[mF.val]'mF.isLt) x₂ := by
            intro hr; apply hm_nU
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩),
              by simp [hm1, hm2]⟩
          by_cases hreadsU : ∃ vl ∈ U, gateReads (C.gates[mF.val]'mF.isLt) (C.varCount + vl.val)
          · obtain ⟨vl, hvl, hrm⟩ := hreadsU
            have hnot_nd : ¬ IsNDGate C mF.val mF.isLt := by
              intro hnd_m
              exact Finset.eq_empty_iff_forall_notMem.mp (hnone vl hvl) mF
                (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, hnd_m⟩)
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hdeg_blocked mF hnot_nd)
            rw [hwk, propWire_sound hwf θ' _ _ c hc, propWire_sound hwf θ' _ _ c hc]
          · push Not at hreadsU
            have hgw : (C.gates[mF.val]'mF.isLt).lhs < w ∧ (C.gates[mF.val]'mF.isLt).rhs < w := by
              have h : (C.gates[mF.val]'mF.isLt).lhs < C.varCount + mF.val ∧
                  (C.gates[mF.val]'mF.isLt).rhs < C.varCount + mF.val := by simpa using hwf.2 mF
              have hmval : mF.val = w - C.varCount := rfl
              exact ⟨by omega, by omega⟩
            rw [hwk, wireVal_gate hwf _ hk, wireVal_gate hwf _ hk]
            rw [ih _ hgw.1 (by omega) (fun h => hm_nx1 (Or.inl h)) (fun h => hm_nx2 (Or.inl h))
                (fun vl hvl h => hreadsU vl hvl (Or.inl h)),
              ih _ hgw.2 (by omega) (fun h => hm_nx1 (Or.inr h)) (fun h => hm_nx2 (Or.inr h))
                (fun vl hvl h => hreadsU vl hvl (Or.inr h))]
  obtain ⟨j_out, neg, hj_out, ho⟩ := twoDep_out_is_gate (by omega) h2d hwf rfl hcomp
  have hout_nU : ∀ vl ∈ U, C.varCount + j_out ≠ C.varCount + vl.val := by
    intro vl hvl heq
    have hvle : vl.val = j_out := by omega
    have hmem := (Finset.mem_sdiff.mp hvl).1
    rcases Finset.mem_union.mp hmem with h1 | h2
    · let θ1 := (PartialAssign.empty C.varCount).set x1F (gateBlockVal (C.gates[vl.val]'vl.isLt) x₁)
      have hcnt1 : θ1.fixedCount + k ≤ C.varCount := by rw [fixedCount_set_empty]; omega
      have hp := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ1 vl.isLt (Finset.mem_filter.mp h1).2
        (propWire_set_self C hx1 _)
      exact (not_out_of_prop_const hk2 (by omega) hstd hmin θ1 hcnt1 vl.isLt hp).1 neg (hvle ▸ ho)
    · let θ2 := (PartialAssign.empty C.varCount).set x2F (gateBlockVal (C.gates[vl.val]'vl.isLt) x₂)
      have hcnt2 : θ2.fixedCount + k ≤ C.varCount := by rw [fixedCount_set_empty]; omega
      have hp := propWire_eq_gateBlockOut_of_blockVal hwf hred hu θ2 vl.isLt (Finset.mem_filter.mp h2).2
        (propWire_set_self C hx2 _)
      exact (not_out_of_prop_const hk2 (by omega) hstd hmin θ2 hcnt2 vl.isLt hp).1 neg (hvle ▸ ho)
  rw [hcomp_of p₁, hcomp_of p₂,
    ← hcomp _ (PartialAssign.complete_length θ' (uOf p₁)),
    ← hcomp _ (PartialAssign.complete_length θ' (uOf p₂)),
    eval_eq_wireVal_out, eval_eq_wireVal_out, ho]
  dsimp only
  rw [hwire (C.varCount + j_out) (by omega) (by omega) (by omega) hout_nU]


/-! ## Section 5: Base Gate-Elimination Cases & General `SD` Induction Engine -/

/-- **Case 1 (`im02_case_1`):** If an input-only gate `v₁` reads `x₁` and `4 ≤ gateRefCount C x₁`,
then fixing `x₁` to block `v₁` eliminates `5` non-degenerate gates (`ΔSD ≥ 5`). -/
theorem im02_case_1 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ : Fin C.gates.length}
    (hl : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount)
    (hr : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount)
    {x₁ : Nat} (hx1_r : gateReads (C.gates[v₁.val]'v₁.isLt) x₁)
    (hdeg4 : 4 ≤ gateRefCount C x₁) :
    ∃ (b : Bool) (E : B2Circuit), ValidU2For (n - 1) (restrictFn f x₁ b) E ∧
      sdMeasure E + 5 ≤ sdMeasure C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1
  have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx1_lt : x₁ < n := by rcases hx1_r with rfl | rfl <;> omega
  have hp1 := inputGate_props hk2 hkn hstd hmin v₁.isLt hl hr
  have hv1_in : v₁ ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1_r⟩
  have hcard_sdiff : 3 ≤ ((gateConsumers C x₁).erase v₁).card := by
    rw [Finset.card_erase_of_mem hv1_in, card_gateConsumers_eq_gateRefCount]; omega
  obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq hcard_sdiff
  have hne_c : (gateConsumers C (C.varCount + v₁.val)).Nonempty :=
    Finset.card_pos.mp (by rw [card_gateConsumers_eq_gateRefCount]; exact hp1.2.2.1)
  obtain ⟨v₅, hv₅⟩ := hne_c
  have hv5_nx1 : v₅ ∉ gateConsumers C x₁ := by
    intro hmem
    exact lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt v₅.isLt hx1_r
      ⟨(Finset.mem_filter.mp hmem).2, hvc ▸ (Finset.mem_filter.mp hv₅).2⟩
  let R : Finset (Fin C.gates.length) := insert v₅ (insert v₁ S3)
  have hv1_nS3 : v₁ ∉ S3 := fun h => (Finset.mem_erase.mp (hS3_sub h)).1 rfl
  have hv5_nS3 : v₅ ∉ S3 := fun h => hv5_nx1 (Finset.mem_of_mem_erase (hS3_sub h))
  have hv5_ne1 : v₅ ≠ v₁ := fun h => hv5_nx1 (h ▸ hv1_in)
  have hRcard : R.card = 5 := by
    dsimp only [R]
    rw [Finset.card_insert_of_notMem (by simp [hv5_ne1, hv5_nS3]),
      Finset.card_insert_of_notMem hv1_nS3, hS3_card]
  let b := gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁
  have hpx := propWire_set_self C (hvc ▸ hx1_lt) b
  have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₁.isLt hx1_r hpx
  obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx1_lt b R ∅
    (fun j hj => by
      simp only [R, Finset.mem_insert] at hj
      rcases hj with rfl | rfl | hj3
      · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv₅).2 (by rw [hpv1]; rfl))
      · exact Or.inl (by rw [hpv1]; rfl)
      · exact Or.inr (propWire_input_isSome_of_reads _
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hS3_sub hj3))).2 (by rw [hpx]; rfl)))
    (fun j hj => by
      simp only [R, Finset.mem_insert] at hj
      rcases hj with hj | hj | hj3
      · rw [hj]; exact hp1.2.2.2 v₅ hv₅
      · rw [hj]; exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt)
          (by omega) v₁.isLt hx1_r
      · exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt)
          (by omega) j.isLt (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hS3_sub hj3))).2)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (by omega)
  refine ⟨b, E, hval, ?_⟩
  rw [hRcard, Finset.card_empty] at hsd; omega

/-- **Case 3 (`im02_case_3`):** If an input-only gate `v₁` reads `x₁, x₂` with
`gateRefCount C x₁ = 3` and `gateRefCount C x₂ = 2`, then fixing `x₁` eliminates `ΔSD ≥ 5`. -/
theorem im02_case_3 {n k : Nat} {f : Word → Bool}
    (hk2 : 2 ≤ k) (hn1 : 2 * k + 4 ≤ n) (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hmin : LexMinSD n f C)
    {v₁ : Fin C.gates.length}
    (hl : (C.gates[v₁.val]'v₁.isLt).lhs < C.varCount)
    (hr : (C.gates[v₁.val]'v₁.isLt).rhs < C.varCount)
    {x₁ x₂ : Nat} (hne : x₁ ≠ x₂)
    (hr1 : gateReads (C.gates[v₁.val]'v₁.isLt) x₁)
    (hr2 : gateReads (C.gates[v₁.val]'v₁.isLt) x₂)
    (hdeg1 : gateRefCount C x₁ = 3) (hdeg2 : gateRefCount C x₂ = 2) :
    ∃ (b : Bool) (E : B2Circuit), ValidU2For (n - 1) (restrictFn f x₁ b) E ∧
      sdMeasure E + 5 ≤ sdMeasure C := by
  classical
  have hwf := hmin.1.1; have hvc := hmin.1.2.1; have hu := hmin.1.2.2.1
  have hred := lexMinSD_reduced hmin
  have h2d := isStronglyTwoDependent_twoDep (by omega) hstd
  have hx1_lt : x₁ < n := by rcases hr1 with rfl | rfl <;> omega
  have hx2_lt : x₂ < n := by rcases hr2 with rfl | rfl <;> omega
  have hp1 := inputGate_props hk2 (by omega) hstd hmin v₁.isLt hl hr
  have hv1_1 : v₁ ∈ gateConsumers C x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩
  have hv1_2 : v₁ ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩
  have hc1 : ((gateConsumers C x₁).erase v₁).card = 2 := by
    rw [Finset.card_erase_of_mem hv1_1, card_gateConsumers_eq_gateRefCount, hdeg1]
  obtain ⟨v₂, v₃, h23, h123⟩ := Finset.card_eq_two.mp hc1
  have hv2_1 : v₂ ∈ gateConsumers C x₁ := Finset.mem_of_mem_erase (by rw [h123]; simp)
  have hv3_1 : v₃ ∈ gateConsumers C x₁ := Finset.mem_of_mem_erase (by rw [h123]; simp)
  have h12 : v₁ ≠ v₂ := (Finset.mem_erase.mp (by rw [h123]; simp)).1.symm
  have h13 : v₁ ≠ v₃ := (Finset.mem_erase.mp (by rw [h123]; simp)).1.symm
  have hcov1 : gateConsumers C x₁ = {v₁, v₂, v₃} := by
    ext u; by_cases hu1 : u = v₁
    · subst hu1; simp [hv1_1]
    · have : u ∈ (gateConsumers C x₁).erase v₁ ↔ u ∈ ({v₂, v₃} : Finset _) := by rw [h123]
      simp [Finset.mem_erase, hu1] at this ⊢; exact this
  have hc2 : ((gateConsumers C x₂).erase v₁).card = 1 := by
    rw [Finset.card_erase_of_mem hv1_2, card_gateConsumers_eq_gateRefCount, hdeg2]
  obtain ⟨v₅, hv5_eq⟩ := Finset.card_eq_one.mp hc2
  have hv5_2 : v₅ ∈ gateConsumers C x₂ := Finset.mem_of_mem_erase (by rw [hv5_eq]; simp)
  have h15 : v₁ ≠ v₅ := (Finset.mem_erase.mp (by rw [hv5_eq]; simp)).1.symm
  have hcov2 : gateConsumers C x₂ = {v₁, v₅} := by
    ext u; by_cases hu1 : u = v₁
    · subst hu1; simp [hv1_2]
    · have : u ∈ (gateConsumers C x₂).erase v₁ ↔ u ∈ ({v₅} : Finset _) := by rw [hv5_eq]
      simp [Finset.mem_erase, hu1] at this ⊢; exact this
  by_cases hshare : v₅ ∈ gateConsumers C x₁
  · -- Case 3.1: `|OUT(x₁) ∩ OUT(x₂)| = 2` (`v₅ ∈ {v₂, v₃}`), so `v₁, v₅` both read `{x₁, x₂}`!
    have hv5_in : (C.gates[v₅.val]'v₅.isLt).lhs < C.varCount ∧
        (C.gates[v₅.val]'v₅.isLt).rhs < C.varCount := by
      have h5_1 := (Finset.mem_filter.mp hshare).2; have h5_2 := (Finset.mem_filter.mp hv5_2).2
      rcases h5_1 with h1 | h1 <;> rcases h5_2 with h2 | h2
      · exact absurd (h1.symm.trans h2) hne
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact absurd (h1.symm.trans h2) hne
    have hextra : ((gateConsumers C x₁ ∪ gateConsumers C x₂) \ {v₁, v₅}).Nonempty := by
      rw [hcov1, hcov2]
      by_cases h52 : v₅ = v₂
      · exact ⟨v₃, by subst h52; simp [h13.symm, h23.symm]⟩
      · exact ⟨v₂, by simp [h12.symm, Ne.symm h52]⟩
    obtain ⟨v_l, hvl_mem, hvl_nd⟩ := im02_lemma_4_5 hk2 hn1 hstd hmin hx1_lt hx2_lt hne h15
      hv1_1 hshare hv1_2 hv5_2 hextra
    have hvl_in1 : v_l ∈ gateConsumers C x₁ := by
      have h1 := (Finset.mem_sdiff.mp hvl_mem).1; have h2 := (Finset.mem_sdiff.mp hvl_mem).2
      rcases Finset.mem_union.mp h1 with h | h
      · exact h
      · rw [hcov2] at h; exact absurd h h2
    have hvl_ne15 : v_l ≠ v₁ ∧ v_l ≠ v₅ := by
      have h2 := (Finset.mem_sdiff.mp hvl_mem).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2; exact h2
    have hcov_l : gateConsumers C x₁ = {v_l, v₁, v₅} := by
      have h5_123 : v₅ = v₂ ∨ v₅ = v₃ := by
        rw [hcov1] at hshare; simp only [Finset.mem_insert, Finset.mem_singleton] at hshare
        exact hshare.resolve_left h15.symm
      have hl_123 : v_l = v₂ ∨ v_l = v₃ := by
        rw [hcov1] at hvl_in1; simp only [Finset.mem_insert, Finset.mem_singleton] at hvl_in1
        exact hvl_in1.resolve_left hvl_ne15.1
      rw [hcov1]; ext u
      rcases h5_123 with rfl | rfl <;> rcases hl_123 with rfl | rfl
      · exact absurd rfl hvl_ne15.2
      · simp [or_left_comm, or_comm]
      · simp [or_left_comm, or_comm]
      · exact absurd rfl hvl_ne15.2
    exact im02_lemma_4_4 hk2 hn1 (by omega) hstd hmin hx1_lt hvl_ne15.1 hvl_ne15.2 h15
      hcov_l hvl_nd ⟨hl, hr⟩ hv5_in
  · -- Case 3.2: `|OUT(x₁) ∩ OUT(x₂)| = 1` → block `v₁` via `x₁`, remove `{v₁, v₂, v₃, v₄}` + bonus `x₂`!
    obtain ⟨v₄, hv₄⟩ := Finset.card_pos.mp
      (by rw [card_gateConsumers_eq_gateRefCount]; exact hp1.2.2.1)
    have hv4_nx1 : v₄ ∉ gateConsumers C x₁ := fun hm =>
      lexMinSD_no_triangle (by omega) h2d hmin hx1_lt v₁.isLt v₄.isLt hr1
        ⟨(Finset.mem_filter.mp hm).2, hvc ▸ (Finset.mem_filter.mp hv₄).2⟩
    have hv4_nx2 : v₄ ∉ gateConsumers C x₂ := fun hm =>
      lexMinSD_no_triangle (by omega) h2d hmin hx2_lt v₁.isLt v₄.isLt hr2
        ⟨(Finset.mem_filter.mp hm).2, hvc ▸ (Finset.mem_filter.mp hv₄).2⟩
    let R : Finset (Fin C.gates.length) := {v₁, v₂, v₃, v₄}
    have hRcard : R.card = 4 := by
      have h41 : v₁ ≠ v₄ := fun h => hv4_nx1 (h ▸ hv1_1)
      have h42 : v₂ ≠ v₄ := fun h => hv4_nx1 (h ▸ hv2_1)
      have h43 : v₃ ≠ v₄ := fun h => hv4_nx1 (h ▸ hv3_1)
      dsimp only [R]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h41]),
        Finset.card_insert_of_notMem (by simp [h23, h42]),
        Finset.card_insert_of_notMem (by simp [h43]), Finset.card_singleton]
    let x2F : Fin C.varCount := ⟨x₂, hvc ▸ hx2_lt⟩
    let b := gateBlockVal (C.gates[v₁.val]'v₁.isLt) x₁
    have hpx := propWire_set_self C (hvc ▸ hx1_lt) b
    have hpv1 := propWire_eq_gateBlockOut_of_blockVal hwf hred hu _ v₁.isLt hr1 hpx
    obtain ⟨E, hval, hsd⟩ := elim_one_var_no_dead (by omega) hmin hx1_lt b R {x2F}
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · exact Or.inl (by rw [hpv1]; rfl)
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv2_1).2 (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv3_1).2 (by rw [hpx]; rfl))
        · exact Or.inr (propWire_input_isSome_of_reads _ (Finset.mem_filter.mp hv₄).2 (by rw [hpv1]; rfl)))
      (fun j hj => by
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj | hj
        · rw [hj]; exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt)
            (by omega) v₁.isLt hr1
        · rw [hj]; exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt)
            (by omega) v₂.isLt (Finset.mem_filter.mp hv2_1).2
        · rw [hj]; exact gate_reading_deg_ge_two_var_is_ND hk2 (by omega) hstd hmin (hvc ▸ hx1_lt)
            (by omega) v₃.isLt (Finset.mem_filter.mp hv3_1).2
        · rw [hj]; exact hp1.2.2.2 v₄ hv₄)
      (fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; exact ⟨hne.symm, by dsimp [x2F]; omega⟩)
      (fun v hv j hjR hrj => by
        simp only [Finset.mem_singleton] at hv; subst hv
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hjR
        rcases hjR with hjR | hjR | hjR | hjR
        · rw [hjR, hpv1]; rfl
        · exfalso; subst hjR
          have hmem2 : j ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩
          rw [hcov2] at hmem2; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h | h
          · exact h12 h.symm
          · exact hshare (h ▸ hv2_1)
        · exfalso; subst hjR
          have hmem2 : j ∈ gateConsumers C x₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩
          rw [hcov2] at hmem2; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h | h
          · exact h13 h.symm
          · exact hshare (h ▸ hv3_1)
        · subst hjR
          exact absurd (show j ∈ gateConsumers C x₂ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrj⟩) hv4_nx2)
      (fun v hv => by
        simp only [Finset.mem_singleton] at hv; subst hv
        have hsub : (gateConsumers C x₂) \ R ⊆ {v₅} := by
          intro u hu'; rw [hcov2] at hu'; simp only [Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton, R] at hu' ⊢
          rcases hu'.1 with rfl | rfl
          · exact absurd (Or.inl rfl) hu'.2
          · rfl
        exact Nat.le_trans (Finset.card_le_card hsub) (by simp))
      (by omega)
    refine ⟨b, E, hval, ?_⟩
    rw [hRcard, Finset.card_singleton] at hsd; omega

/-- **General `SD` Induction Engine (`sd_induction_of_step`):**
Any 1- or 2-variable `SD`-reduction step with rational slope `β / α` on all `(n', k)`-Strongly-
Two-Dependent circuits (`n' ≥ 2 * k + 5`) implies the global `U_2` circuit lower bound
`β * (n - (2 * k + 4)) ≤ α * C.size + α * k`. Instantiating `(α, β) = (2, 9)` yields the
Lachish–Raz `4.5n - o(n)` lower bound and `(α, β) = (1, 5)` yields the Iwama–Morizumi `5n - o(n)`
lower bound. -/
theorem sd_induction_of_step {α β k : Nat} (hα : 1 ≤ α) (hk2 : 2 ≤ k)
    (hstep : ∀ (n' : Nat) (g : Word → Bool) (D : B2Circuit),
      2 * k + 5 ≤ n' → IsStronglyTwoDependent n' k g → LexMinSD n' g D →
      (∃ (x : Nat), x < n' ∧ ∃ (b : Bool) (E : B2Circuit),
        E.WellFormed ∧ E.varCount = n' - 1 ∧ E.IsU2 ∧
        (∀ z, z.length = n' - 1 → E.eval z = restrictFn g x b z) ∧
        (α : Int) * sdMeasure E + (β : Int) ≤ (α : Int) * sdMeasure D) ∨
      (∃ (x₁ x₂ : Nat), x₁ < x₂ ∧ x₂ < n' ∧ ∃ (b₁ b₂ : Bool) (E : B2Circuit),
        E.WellFormed ∧ E.varCount = n' - 2 ∧ E.IsU2 ∧
        (∀ z, z.length = n' - 2 → E.eval z = restrictFn (restrictFn g x₂ b₂) x₁ b₁ z) ∧
        (α : Int) * sdMeasure E + 2 * (β : Int) ≤ (α : Int) * sdMeasure D))
    {n : Nat} {f : Word → Bool} (hstd : IsStronglyTwoDependent n k f)
    {C : B2Circuit} (hwf : C.WellFormed) (hvc : C.varCount = n) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = n → C.eval z = f z) :
    β * (n - (2 * k + 4)) ≤ α * C.size + α * k := by
  have hmain : ∀ (m : Nat) (g : Word → Bool) (D : B2Circuit),
      k ≤ m → IsStronglyTwoDependent m k g → LexMinSD m g D →
      ((β * (m - (2 * k + 4)) : Nat) : Int) ≤ (α : Int) * (sdMeasure D + (k : Int)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        intro g D hkm hg hD
        by_cases hbase : m ≤ 2 * k + 4
        · have hsub0 : m - (2 * k + 4) = 0 := by omega
          rw [hsub0, Nat.mul_zero, Nat.cast_zero]
          have hdeg_le := lexMinSD_degeneracy_le_k hk2 hkm hg hD
          have hnonneg : (0 : Int) ≤ sdMeasure D + (k : Int) := by dsimp only [sdMeasure]; omega
          exact mul_nonneg (by omega) hnonneg
        · push Not at hbase
          rcases hstep m g D (by omega) hg hD with
            ⟨x, hx, b, E, hwfE, hvcE, huE, hcompE, hsdE⟩ |
            ⟨x₁, x₂, hx12, hx2, b₁, b₂, E, hwfE, hvcE, huE, hcompE, hsdE⟩
          · have hg' : IsStronglyTwoDependent (m - 1) k (restrictFn g x b) :=
              isStronglyTwoDependent_restrict (by omega) hg hx b
            obtain ⟨Emin, hEmin, hle_min⟩ := exists_lexMinSD ⟨hwfE, hvcE, huE, hcompE⟩
            have hih := ih (m - 1) (by omega) _ Emin (by omega) hg' hEmin
            have hαle : (α : Int) * sdMeasure Emin ≤ (α : Int) * sdMeasure E :=
              mul_le_mul_of_nonneg_left hle_min (by omega)
            have hm_eq : m - (2 * k + 4) = (m - 1 - (2 * k + 4)) + 1 := by omega
            rw [hm_eq, Nat.mul_add, Nat.mul_one, Nat.cast_add]
            linarith
          · have hg1 : IsStronglyTwoDependent (m - 1) k (restrictFn g x₂ b₂) :=
              isStronglyTwoDependent_restrict (by omega) hg hx2 b₂
            have hg2 : IsStronglyTwoDependent (m - 2) k (restrictFn (restrictFn g x₂ b₂) x₁ b₁) := by
              have h := isStronglyTwoDependent_restrict (by omega) hg1 (show x₁ < m - 1 by omega) b₁
              rwa [show m - 1 - 1 = m - 2 by omega] at h
            obtain ⟨Emin, hEmin, hle_min⟩ := exists_lexMinSD ⟨hwfE, hvcE, huE, hcompE⟩
            have hih := ih (m - 2) (by omega) _ Emin (by omega) hg2 hEmin
            have hαle : (α : Int) * sdMeasure Emin ≤ (α : Int) * sdMeasure E :=
              mul_le_mul_of_nonneg_left hle_min (by omega)
            have hm_le : m - (2 * k + 4) ≤ (m - 2 - (2 * k + 4)) + 2 := by omega
            have hcast : ((β * (m - (2 * k + 4)) : Nat) : Int) ≤
                ((β * (m - 2 - (2 * k + 4)) : Nat) : Int) + 2 * (β : Int) := by
              have h1 : β * (m - (2 * k + 4)) ≤ β * (m - 2 - (2 * k + 4)) + 2 * β := by
                have := Nat.mul_le_mul_left β hm_le
                rw [Nat.mul_add] at this; omega
              exact_mod_cast h1
            linarith
  by_cases hkn : k ≤ n
  · obtain ⟨D, hD, hleD⟩ := exists_lexMinSD ⟨hwf, hvc, hu, hcomp⟩
    have hsdC : sdMeasure C ≤ (C.size : Int) := by dsimp only [sdMeasure]; omega
    have h1 := hmain n f D hkn hstd hD
    have h2 : (α : Int) * (sdMeasure D + (k : Int)) ≤ (α : Int) * ((C.size : Int) + (k : Int)) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h3 : ((β * (n - (2 * k + 4)) : Nat) : Int) ≤ ((α * C.size + α * k : Nat) : Int) := by
      calc ((β * (n - (2 * k + 4)) : Nat) : Int)
          ≤ (α : Int) * (sdMeasure D + (k : Int)) := h1
        _ ≤ (α : Int) * ((C.size : Int) + (k : Int)) := h2
        _ = ((α * C.size + α * k : Nat) : Int) := by push_cast; ring
    exact_mod_cast h3
  · have h0 : n - (2 * k + 4) = 0 := by omega
    rw [h0, Nat.mul_zero]; exact Nat.zero_le _

end PNP.LachishRaz45nUnateGateElimCore
