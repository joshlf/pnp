/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Zwick91UnateBasisGateElimCore

/-!
# Zwick (`1991`) Multi-Gate Elimination Case Core (`4n - 9` over `U_2`)

Second module (`M2`) of the four-module formalization of Uri Zwick, *"A `4n` Lower Bound on the
Combinational Complexity of Certain Symmetric Boolean Functions over the Basis of Unate Dyadic
Boolean Functions"*, *SIAM J. Comput.* 20(3):499–505 / 545–564 (1991), `doi:10.1137/0220032`
(preliminary *FOCS 1990*).

## Main Definitions and Results

1. **Dummy-Safe Fanout Accounting (`ndGateRefCount`, `CleanOneVar`):**
   - `ndGateRefCount C w` counts non-degenerate gates reading wire `w`, coinciding with
     `gateRefCount C w` on reduced circuits while remaining immune to dummy wires introduced by
     `B2Circuit.restrictVar` and `B2Circuit.removeGate`.
   - `CleanOneVar C v` tracks an input variable `v < C.varCount` not read by `C.out`, with
     `ndGateRefCount C v ≤ 1`, and not appearing as the active pin of any degenerate gate.

2. **Full-Dependency & Two-`1`-Variables Elimination (`oneVar_partner_depends_on_all`,
   `two_oneVars_eliminates_two_gates`):**
   - For any reduced `U_2` circuit computing `symFn s` with `ZwickSpectrum m s` (`m ≥ 3`), if an
     input variable `v` has fanout `1` (feeding only gate `j_v` alongside partner wire `w_v`),
     and `w_v` is independent of any other coordinate `u ≠ v`, then `w_v` must be semantically
     constant (non-blocking), because `s` avoids `000` and `111`.
   - Consequently, if a reduced `U_2` circuit for `symFn s` (`m ≥ 3`) contains TWO distinct
     fanout-`1` variables `v₁ ≠ v₂`, the earlier gate's partner wire `w₁` is a semantically constant
     gate, so replacing `w₁` with its constant eliminates `≥ 2` non-degenerate gates (`w₁` and
     `j₁`).

3. **Preservation-or-Drop Lemmas under `B2Circuit.simplify`:**
   - `simplify_cleanOneVar_bound`: `CleanOneVar D v` implies
     `zwickPotential D.simplify + 1 ≤ D.nonDegenerateCount`.
   - `simplify_twoCleanOneVars_bound`: two distinct `CleanOneVar`s `v₁ ≠ v₂` on a `U_2` circuit
     computing `symFn s` (`ZwickSpectrum m s`, `m ≥ 3`) yield an equivalent `U_2` circuit `D_out`
     with `zwickPotential D_out + 2 ≤ D.nonDegenerateCount`.

4. **Lexicographically Minimal Normalization & Complete `4`-Case Induction (`4n - 9`):**
   - Minimizing `(zwickPotential C, C.size, wireSum C)` yields a `Reduced`, semantically
     constant-free `U_2` circuit satisfying the **Top-Gate No-Triangle** invariant
     (`lexMin_topGate_no_triangle`): no gate `j > 0` reads both `g₀` and an input of `g₀`.
   - Base case `n = 3` (`zwick_n3_size_ge_four`): `C.size ≥ 4` and `zwickPotential C ≥ 3 = 4*3 - 9`
     (sharp for `MAJ_3`).
   - Inductive step `n ≥ 4` (`zwick_elim_step_four`): complete case analysis across `d(x) ≥ 4`,
     `d(x) = 3`, `d(x) = d(y) = 2` with shared second gate `g₁(x, y)` (splitting on `d(g₀), d(g₁)`
     and invoking `InQ23` pigeonhole to rule out a common child `h₀ = h₁`), and `d(x) = d(y) = 2`
     with distinct second gates `g_x ≠ g_y`, proving `zwickPotential C_next + 4 ≤ zwickPotential C`.
   - Headline `M2` theorems: `zwick91_symFn_four_n_lower_bound` (`4 * n - 9 ≤ C.size` for every
     `ZwickSpectrum n s`) and `zwick91_mod3_four_n_lower_bound` (`4 * n - 9 ≤ C.size` for
     `mod3Fn r`, `r < 3`).
-/

namespace PNP.Zwick91

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Lexicographically Minimal Normalization & Top-Gate No-Triangle Invariant -/

/-- Predicate expressing that `C` is a well-formed `U_2` circuit on `n` variables computing `f`. -/
def ValidU2For (n : Nat) (f : Word → Bool) (C : B2Circuit) : Prop :=
  C.WellFormed ∧ C.varCount = n ∧ C.IsU2 ∧ ∀ z, z.length = n → C.eval z = f z

/-- A circuit `C` is lexicographically minimal for `(n, f)` with respect to
`(zwickPotential C, C.size, wireSum C)`. -/
def LexMinU2For (n : Nat) (f : Word → Bool) (C : B2Circuit) : Prop :=
  ValidU2For n f C ∧
  ∀ C' : B2Circuit, ValidU2For n f C' →
    zwickPotential C < zwickPotential C' ∨
    (zwickPotential C = zwickPotential C' ∧ C.size < C'.size) ∨
    (zwickPotential C = zwickPotential C' ∧ C.size = C'.size ∧ wireSum C ≤ wireSum C')

/-- Existence of a lexicographically minimal `U_2` circuit for `(n, f)` whenever at least one
valid `U_2` circuit exists (with `zwickPotential C* ≤ zwickPotential C`). -/
theorem exists_lexMinU2For {n : Nat} {f : Word → Bool} {C₀ : B2Circuit}
    (h0 : ValidU2For n f C₀) :
    ∃ C : B2Circuit, LexMinU2For n f C ∧ zwickPotential C ≤ zwickPotential C₀ := by
  classical
  have hex_p : ∃ p, ∃ C, ValidU2For n f C ∧ zwickPotential C = p :=
    ⟨zwickPotential C₀, C₀, h0, rfl⟩
  let p_min := Nat.find hex_p
  have hp_spec : ∃ C, ValidU2For n f C ∧ zwickPotential C = p_min := Nat.find_spec hex_p
  have hp_min : ∀ C', ValidU2For n f C' → p_min ≤ zwickPotential C' :=
    fun C' hC' => Nat.find_min' hex_p ⟨C', hC', rfl⟩
  have hex_s : ∃ s, ∃ C, ValidU2For n f C ∧ zwickPotential C = p_min ∧ C.size = s := by
    rcases hp_spec with ⟨C, hC, hp⟩; exact ⟨C.size, C, hC, hp, rfl⟩
  let s_min := Nat.find hex_s
  have hs_spec : ∃ C, ValidU2For n f C ∧ zwickPotential C = p_min ∧ C.size = s_min :=
    Nat.find_spec hex_s
  have hs_min : ∀ C', ValidU2For n f C' → zwickPotential C' = p_min → s_min ≤ C'.size :=
    fun C' hC' hp' => Nat.find_min' hex_s ⟨C', hC', hp', rfl⟩
  have hex_w : ∃ w, ∃ C, ValidU2For n f C ∧ zwickPotential C = p_min ∧ C.size = s_min ∧
      wireSum C = w := by
    rcases hs_spec with ⟨C, hC, hp, hs⟩; exact ⟨wireSum C, C, hC, hp, hs, rfl⟩
  let w_min := Nat.find hex_w
  rcases Nat.find_spec hex_w with ⟨C, hC, hp, hs, hw⟩
  have hw_min : ∀ C', ValidU2For n f C' → zwickPotential C' = p_min → C'.size = s_min →
      w_min ≤ wireSum C' :=
    fun C' hC' hp' hs' => Nat.find_min' hex_w ⟨C', hC', hp', hs', rfl⟩
  refine ⟨C, ⟨hC, ?_⟩, hp.symm ▸ hp_min C₀ h0⟩
  intro C' hC'
  have hp' := hp_min C' hC'
  by_cases hpeq : p_min = zwickPotential C'
  · have hs' := hs_min C' hC' hpeq.symm
    by_cases hseq : s_min = C'.size
    · right; right
      exact ⟨hp.trans hpeq, hs.trans hseq, hw.symm ▸ hw_min C' hC' hpeq.symm hseq.symm⟩
    · right; left; exact ⟨hp.trans hpeq, by omega⟩
  · left; omega

/-- Every lexicographically minimal `U_2` circuit is `Reduced`. -/
theorem lexMinU2For_reduced {n : Nat} {f : Word → Bool} {C : B2Circuit}
    (hmin : LexMinU2For n f C) : C.Reduced := by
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
      have hzp_le : zwickPotential Cs ≤ zwickPotential C := zwickPotential_le_of_size_lt hsz_lt
      rcases hmin.2 Cs hvalid with h1 | ⟨_, h2⟩ | ⟨_, h3, _⟩ <;> omega

/-- No gate in a lexicographically minimal `U_2` circuit is semantically constant. -/
theorem lexMinU2For_no_sem_const {n : Nat} {f : Word → Bool} {C : B2Circuit}
    (hmin : LexMinU2For n f C) {k : Nat} (hk : k < C.gates.length) (c : Bool) :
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
  have hzp_le := zwickPotential_le_of_size_lt hsz_lt
  rcases hmin.2 Cs hvalid with h1 | ⟨_, h2⟩ | ⟨_, h3, _⟩ <;> omega

/-- Replace gate `j` in `C` with a new gate `g_new` (preserving `varCount`, `size`, and `out`). -/
def replaceGate (C : B2Circuit) (j : Nat) (g_new : B2Gate) : B2Circuit :=
  ⟨C.varCount, C.gates.set j g_new, C.out⟩

/-- `replaceGate` preserves `size` (`gates.length`). -/
theorem replaceGate_size (C : B2Circuit) (j : Nat) (g_new : B2Gate) :
    (replaceGate C j g_new).size = C.size := by
  dsimp only [replaceGate, B2Circuit.size]; rw [List.length_set]

/-- Replacing gate `j` (`j < C.gates.length`) with a semantically equivalent gate preserves
`evalB2Gates` on every input table, hence preserves `C.eval`. -/
theorem replaceGate_eval {C : B2Circuit} {j : Nat} (hj : j < C.gates.length) (g_new : B2Gate)
    (z : Word)
    (heq :
      let p := evalB2Gates (C.gates.take j) (padInput C.varCount z)
      g_new.op.eval (OracleCircuit.lookup p g_new.lhs) (OracleCircuit.lookup p g_new.rhs) =
      (C.gates[j]'hj).op.eval (OracleCircuit.lookup p (C.gates[j]'hj).lhs)
        (OracleCircuit.lookup p (C.gates[j]'hj).rhs)) :
    (replaceGate C j g_new).eval z = C.eval z := by
  dsimp only [B2Circuit.eval, replaceGate]
  congr 1
  have hsp1 : C.gates.set j g_new =
      (C.gates.take j ++ [g_new]) ++ C.gates.drop (j + 1) := by
    have h1 := List.set_eq_take_cons_drop g_new hj
    simpa only [List.append_assoc, List.singleton_append] using h1
  have hsp2 : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  conv_lhs => rw [hsp1]
  conv_rhs => rw [hsp2]
  rw [evalB2Gates_append, evalB2Gates_append, evalB2Gates_append, evalB2Gates_append]
  dsimp only [evalB2Gates]
  rw [heq]

/-- Replacing gate `j` with `g_new` strictly decreases `wireSum` whenever
`g_new.lhs + g_new.rhs < (C.gates[j]).lhs + (C.gates[j]).rhs`. -/
theorem replaceGate_wireSum_lt {C : B2Circuit} {j : Nat} (hj : j < C.gates.length)
    (g_new : B2Gate) (hlt : g_new.lhs + g_new.rhs < (C.gates[j]'hj).lhs + (C.gates[j]'hj).rhs) :
    wireSum (replaceGate C j g_new) < wireSum C := by
  dsimp only [wireSum, replaceGate]
  have hsp1 : C.gates.set j g_new = C.gates.take j ++ g_new :: C.gates.drop (j + 1) :=
    List.set_eq_take_cons_drop g_new hj
  have hsp2 : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
  conv_lhs => rw [hsp1, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  conv_rhs => rw [hsp2, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- **Top-Gate No-Triangle Invariant:**
In a lexicographically minimal `U_2` circuit `C` computing `symFn s` (`ZwickSpectrum n s`, `n ≥ 3`),
NO gate `j` reads BOTH wire `n` (the output of gate `0`) AND one of gate `0`'s inputs
(`g₀.lhs` or `g₀.rhs`). -/
theorem lexMin_topGate_no_triangle {n : Nat} {s : Nat → Bool}
    (hn : 3 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (hmin : LexMinU2For n (symFn s) C) (hne : 0 < C.gates.length) :
    let g₀ := C.gates[0]'hne
    ∀ j (hj : j < C.gates.length),
      ¬ (((C.gates[j]'hj).lhs = n ∨ (C.gates[j]'hj).rhs = n) ∧
         ((C.gates[j]'hj).lhs = g₀.lhs ∨ (C.gates[j]'hj).rhs = g₀.lhs ∨
          (C.gates[j]'hj).lhs = g₀.rhs ∨ (C.gates[j]'hj).rhs = g₀.rhs)) := by
  intro g₀ j hj ⟨hreads_n, hreads_pin⟩
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinU2For_reduced hmin
  have hlN : g₀.lhs < n := hvc ▸ (hwf.2 ⟨0, hne⟩).1
  have hrN : g₀.rhs < n := hvc ▸ (hwf.2 ⟨0, hne⟩).2
  have hfan := topGate_inputs_fanout_ge_two hn hz C hwf hvc hred hu hcomp hne
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    subst hj0
    dsimp only [g₀] at hlN hrN
    rcases hreads_n with h | h <;> omega
  let gj := C.gates[j]'hj
  have hgj_u2 : gj.op.isU2 = true := hu gj (List.getElem_mem hj)
  have hg₀_u2 : g₀.op.isU2 = true := hu g₀ (List.getElem_mem hne)
  -- Construct the rewritten gate g_new reading (g₀.lhs, g₀.rhs) directly!
  have hex_new : ∃ op_new : B2Op, op_new.isU2 = true ∧
      ∀ (a b : Bool),
        op_new.eval a b =
          gj.op.eval
            (if gj.lhs = n then g₀.op.eval a b else if gj.lhs = g₀.lhs then a else b)
            (if gj.rhs = n then g₀.op.eval a b else if gj.rhs = g₀.lhs then a else b) := by
    have hne_lr : gj.lhs ≠ gj.rhs := (hred j hj).2.1
    have hg0_ne : g₀.lhs ≠ g₀.rhs := (hred 0 hne).2.1
    have hgl_ne_n : g₀.lhs ≠ n := by omega
    change gj.lhs = n ∨ gj.rhs = n at hreads_n
    change gj.lhs = g₀.lhs ∨ gj.rhs = g₀.lhs ∨ gj.lhs = g₀.rhs ∨ gj.rhs = g₀.rhs at hreads_pin
    rcases hreads_n with hl_n | hr_n
    · -- gj.lhs = n, so gj.rhs ∈ {g₀.lhs, g₀.rhs}
      have hr_ne_n : gj.rhs ≠ n := by rw [← hl_n]; exact hne_lr.symm
      have hr_pin : gj.rhs = g₀.lhs ∨ gj.rhs = g₀.rhs := by
        rcases hreads_pin with h | h | h | h
        · rw [hl_n] at h; omega
        · exact Or.inl h
        · rw [hl_n] at h; omega
        · exact Or.inr h
      rcases hr_pin with hr_l | hr_r
      · refine ⟨composeTriangleRight gj.op g₀.op, composeTriangleRight_isU2 hgj_u2 hg₀_u2, fun a b => ?_⟩
        simp only [hl_n, hr_l, hgl_ne_n, ↓reduceIte, eval_composeTriangleRight]
      · refine ⟨swapOp (composeTriangleRight gj.op (swapOp g₀.op)),
          swapOp_isU2 (composeTriangleRight_isU2 hgj_u2 (swapOp_isU2 hg₀_u2)), fun a b => ?_⟩
        have hr_ne_l : gj.rhs ≠ g₀.lhs := by rw [hr_r]; exact hg0_ne.symm
        simp only [hl_n, hr_ne_n, hr_ne_l, ↓reduceIte, eval_swapOp, eval_composeTriangleRight]
    · -- gj.rhs = n, so gj.lhs ∈ {g₀.lhs, g₀.rhs}
      have hl_ne_n : gj.lhs ≠ n := by rw [← hr_n]; exact hne_lr
      have hl_pin : gj.lhs = g₀.lhs ∨ gj.lhs = g₀.rhs := by
        rcases hreads_pin with h | h | h | h
        · exact Or.inl h
        · rw [hr_n] at h; omega
        · exact Or.inr h
        · rw [hr_n] at h; omega
      rcases hl_pin with hl_l | hl_r
      · refine ⟨composeTriangleLeft gj.op g₀.op, composeTriangleLeft_isU2 hgj_u2 hg₀_u2, fun a b => ?_⟩
        simp only [hr_n, hl_l, hgl_ne_n, ↓reduceIte, eval_composeTriangleLeft]
      · refine ⟨swapOp (composeTriangleLeft gj.op (swapOp g₀.op)),
          swapOp_isU2 (composeTriangleLeft_isU2 hgj_u2 (swapOp_isU2 hg₀_u2)), fun a b => ?_⟩
        have hl_ne_l : gj.lhs ≠ g₀.lhs := by rw [hl_r]; exact hg0_ne.symm
        simp only [hr_n, hl_ne_n, hl_ne_l, ↓reduceIte, eval_swapOp, eval_composeTriangleLeft]
  obtain ⟨op_new, hop_u2, hop_eval⟩ := hex_new
  let g_new : B2Gate := ⟨op_new, g₀.lhs, g₀.rhs⟩
  let C' := replaceGate C j g_new
  -- Show C' is ValidU2For n (symFn s), has C'.size = C.size, wireSum C' < wireSum C, and hasOneVar C' ≥ hasOneVar C!
  have hwf' : C'.WellFormed := by
    apply B2Circuit.wellFormed_of_forall
    · dsimp only [C', replaceGate]; rw [List.length_set]; exact hwf.1
    · intro i hi
      dsimp only [C', replaceGate] at hi ⊢
      rw [List.length_set] at hi
      by_cases hij : i = j
      · subst hij; rw [List.getElem_set_self]; dsimp only [g_new]; omega
      · rw [List.getElem_set_ne (Ne.symm hij)]; exact hwf.2 ⟨i, hi⟩
  have hu' : C'.IsU2 := by
    intro g hg
    dsimp only [C', replaceGate] at hg
    rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
    rw [List.length_set] at hi
    by_cases hij : i = j
    · subst hij; rw [List.getElem_set_self]; exact hop_u2
    · rw [List.getElem_set_ne (Ne.symm hij)]; exact hu _ (List.getElem_mem hi)
  have hev' : ∀ z, z.length = n → C'.eval z = symFn s z := by
    intro z hzlen
    rw [replaceGate_eval hj g_new z]
    · exact hcomp z hzlen
    · dsimp only
      let p := evalB2Gates (C.gates.take j) (padInput C.varCount z)
      have hpl : OracleCircuit.lookup p g₀.lhs = OracleCircuit.lookup z g₀.lhs := by
        dsimp only [p]
        rw [evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hlN),
          padInput_eq_self (hvc ▸ hzlen)]
      have hpr : OracleCircuit.lookup p g₀.rhs = OracleCircuit.lookup z g₀.rhs := by
        dsimp only [p]
        rw [evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hrN),
          padInput_eq_self (hvc ▸ hzlen)]
      have hpn : OracleCircuit.lookup p n =
          g₀.op.eval (OracleCircuit.lookup z g₀.lhs) (OracleCircuit.lookup z g₀.rhs) := by
        have hsp : C.gates.take j = [g₀] ++ (C.gates.take j).drop 1 := by
          have h1 := List.take_append_drop 1 (C.gates.take j)
          have h0_lt : 0 < (C.gates.take j).length := by
            rw [List.length_take_of_le (Nat.le_of_lt hj)]; exact hj_pos
          have htk1 : (C.gates.take j).take 1 = [g₀] := by
            rw [List.take_take, Nat.min_eq_left hj_pos]
            have h2 := List.drop_eq_getElem_cons hne
            have h3 : (C.gates.take 1).length = 1 := by rw [List.length_take]; omega
            apply List.ext_getElem (by simp [h3])
            intro i hi1 hi2
            have hi0 : i = 0 := by simp at hi2; exact hi2
            subst hi0; simp [g₀]
          rw [htk1] at h1; exact h1.symm
        dsimp only [p]
        rw [hsp, evalB2Gates_append, evalB2Gates_prefix _ _ (by
          rw [evalB2Gates_length, padInput_length, hvc, List.length_singleton]; omega)]
        dsimp only [evalB2Gates]
        rw [lookup_append_singleton_eq (by rw [padInput_length, hvc]),
          padInput_eq_self (hvc ▸ hzlen)]
      have hpin_val : ∀ w : Nat, (w = n ∨ w = g₀.lhs ∨ w = g₀.rhs) →
          OracleCircuit.lookup p w =
            (if w = n then g₀.op.eval (OracleCircuit.lookup z g₀.lhs) (OracleCircuit.lookup z g₀.rhs)
             else if w = g₀.lhs then OracleCircuit.lookup z g₀.lhs
             else OracleCircuit.lookup z g₀.rhs) := by
        intro w hw
        rcases hw with rfl | rfl | rfl
        · simp [hpn]
        · have hne1 : g₀.lhs ≠ n := by omega
          simp [hne1, hpl]
        · have hne1 : g₀.rhs ≠ n := by omega
          have hne2 : g₀.rhs ≠ g₀.lhs := (hred 0 hne).2.1.symm
          simp [hne1, hne2, hpr]
      have hgj_l_in : gj.lhs = n ∨ gj.lhs = g₀.lhs ∨ gj.lhs = g₀.rhs := by
        rcases hreads_n with hl | hr
        · exact Or.inl hl
        · rcases hreads_pin with h | h | h | h
          · exact Or.inr (Or.inl h)
          · rw [hr] at h; omega
          · exact Or.inr (Or.inr h)
          · rw [hr] at h; omega
      have hgj_r_in : gj.rhs = n ∨ gj.rhs = g₀.lhs ∨ gj.rhs = g₀.rhs := by
        rcases hreads_n with hl | hr
        · rcases hreads_pin with h | h | h | h
          · rw [hl] at h; omega
          · exact Or.inr (Or.inl h)
          · rw [hl] at h; omega
          · exact Or.inr (Or.inr h)
        · exact Or.inl hr
      dsimp only [g_new]
      rw [hpl, hpr, hop_eval, ← hpin_val gj.lhs hgj_l_in, ← hpin_val gj.rhs hgj_r_in]
  -- Check hasOneVar C' ≥ hasOneVar C (since g₀.lhs and g₀.rhs already have fanout ≥ 2, any 1-var v ≠ g₀.lhs, g₀.rhs!)
  have h1v_ge : hasOneVar C ≤ hasOneVar C' := by
    by_cases h1 : hasOneVar C = 1
    · obtain ⟨v, hv, hle1⟩ := (hasOneVar_eq_one_iff C).mp h1
      have hvl : v ≠ g₀.lhs := fun h => by rw [h] at hle1; dsimp only [g₀] at hle1; omega
      have hvr : v ≠ g₀.rhs := fun h => by rw [h] at hle1; dsimp only [g₀] at hle1; omega
      have href' : gateRefCount C' v ≤ gateRefCount C v := by
        dsimp only [gateRefCount, C', replaceGate]
        have hsp1 := List.set_eq_take_cons_drop g_new hj
        have hsp2 : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
          have h := List.take_append_drop j C.gates; rw [List.drop_eq_getElem_cons hj] at h; exact h.symm
        conv_lhs => rw [hsp1, List.filter_append, List.length_append, List.filter_cons]
        conv_rhs => rw [hsp2, List.filter_append, List.length_append, List.filter_cons]
        have hgn_not : decide (g_new.lhs = v ∨ g_new.rhs = v) = false := by
          dsimp only [g_new]
          exact decide_eq_false (fun h => by rcases h with h | h <;> [exact hvl h.symm; exact hvr h.symm])
        rw [hgn_not]; simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> (try simp only [List.length_cons]) <;> omega
      have h1' : hasOneVar C' = 1 := (hasOneVar_eq_one_iff C').mpr ⟨v, hv, by omega⟩
      omega
    · have h0 : hasOneVar C = 0 := by have := hasOneVar_le_one C; omega
      omega
  have hsz_eq : C'.size = C.size := replaceGate_size C j g_new
  have hzp_le : zwickPotential C' ≤ zwickPotential C := by
    dsimp only [zwickPotential]; omega
  have hws_lt : wireSum C' < wireSum C := by
    apply replaceGate_wireSum_lt hj g_new
    dsimp only [g_new, g₀] at *
    rcases hreads_n with hl | hr
    · rcases hreads_pin with h | h | h | h
      · rw [hl] at h; omega
      · omega
      · rw [hl] at h; omega
      · omega
    · rcases hreads_pin with h | h | h | h
      · omega
      · rw [hr] at h; omega
      · omega
      · rw [hr] at h; omega
  have hvalid' : ValidU2For n (symFn s) C' := ⟨hwf', hvc, hu', hev'⟩
  rcases hmin.2 C' hvalid' with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩ <;> omega

/-! ## Section 2: Base Case `n = 3` (`C.size ≥ 4`, `zwickPotential C ≥ 3`) & Inductive `4n` Step -/

/-- Helper: in any `C`, if `wireUses C w > 0` and `C.out ≠ .wire w _`, then some gate reads `w`. -/
theorem exists_consumer_gate_of_wireUses_pos {C : B2Circuit} {w : Nat}
    (hpos : 0 < wireUses C w) (hno_out : ∀ neg, C.out ≠ .wire w neg) :
    ∃ j, ∃ hj : j < C.gates.length, (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w := by
  have hsum_pos : 0 < (C.gates.map fun g => (if g.lhs = w then 1 else 0) +
      (if g.rhs = w then 1 else 0)).sum := by
    dsimp only [wireUses] at hpos
    cases ho : C.out with
    | const c => rw [ho] at hpos; omega
    | wire idx neg =>
        rw [ho] at hpos
        have hne : idx ≠ w := fun h => hno_out neg (by rw [ho, h])
        simp only [hne, ↓reduceIte] at hpos
        omega
  have hex : ∃ g ∈ C.gates, 0 < (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) := by
    by_contra hall
    have hzero : ∀ g ∈ C.gates, (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) = 0 := by
      intro g hg; by_contra hnz; exact hall ⟨g, hg, by omega⟩
    have hsum0 : (C.gates.map fun g => (if g.lhs = w then 1 else 0) +
        (if g.rhs = w then 1 else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx; rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩; exact hzero g hg
    omega
  obtain ⟨g, hg_mem, hg_pos⟩ := hex
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg_mem
  refine ⟨j, hj, ?_⟩
  by_cases hl : (C.gates[j]'hj).lhs = w
  · exact Or.inl hl
  · right; by_contra hr; simp only [hl, hr, ↓reduceIte] at hg_pos; omega

/-- Helper: if `2 ≤ gateRefCount C w`, then there exist TWO distinct gates `j₁ < j₂` reading `w`. -/
theorem exists_two_consumer_gates {C : B2Circuit} {w : Nat}
    (h2 : 2 ≤ gateRefCount C w) :
    ∃ j₁ j₂, ∃ (hj₁ : j₁ < C.gates.length) (hj₂ : j₂ < C.gates.length),
      j₁ < j₂ ∧
      ((C.gates[j₁]'hj₁).lhs = w ∨ (C.gates[j₁]'hj₁).rhs = w) ∧
      ((C.gates[j₂]'hj₂).lhs = w ∨ (C.gates[j₂]'hj₂).rhs = w) := by
  have hlist : ∀ gs : List B2Gate,
      2 ≤ (gs.filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length →
      ∃ j₁ j₂, ∃ (hj₁ : j₁ < gs.length) (hj₂ : j₂ < gs.length),
        j₁ < j₂ ∧
        ((gs[j₁]'hj₁).lhs = w ∨ (gs[j₁]'hj₁).rhs = w) ∧
        ((gs[j₂]'hj₂).lhs = w ∨ (gs[j₂]'hj₂).rhs = w) := by
    intro gs
    induction gs with
    | nil => intro h; simp at h
    | cons x rest ih =>
        intro h
        simp only [List.filter_cons] at h
        by_cases hx : x.lhs = w ∨ x.rhs = w
        · simp only [decide_eq_true hx, ↓reduceIte, List.length_cons] at h
          have hpos : 0 < (rest.filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length := by omega
          obtain ⟨g, hg⟩ := List.length_pos_iff_exists_mem.mp hpos
          obtain ⟨hg_mem, hg_p⟩ := List.mem_filter.mp hg
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg_mem
          exact ⟨0, k + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hk, Nat.zero_lt_succ k,
            hx, of_decide_eq_true hg_p⟩
        · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨a, b, ha, hb, hab, hra, hrb⟩ := ih h
          exact ⟨a + 1, b + 1, Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, Nat.succ_lt_succ hab, hra, hrb⟩
  exact hlist C.gates h2

/-- Helper: gate access on `C.restrictVar x b` when `2 ≤ C.varCount`. -/
theorem restrictVar_getElem_eq {C : B2Circuit} (h2 : 2 ≤ C.varCount) (x : Nat) (b : Bool)
    {j : Nat} (hj : j < C.gates.length) :
    have hj' : j < (C.restrictVar x b).gates.length := by
      dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
      have hne : ¬ (C.varCount ≤ 1) := by omega
      simp [hne, hj]
    (C.restrictVar x b).gates[j]'hj' =
      let g := C.gates[j]'hj
      let sh := fun w => if w < x then w else w - 1
      let dummy := if x = 0 then 1 else 0
      if g.lhs = x ∧ g.rhs = x then ⟨.constOp (g.op.eval b b), sh dummy, sh dummy⟩
      else if g.lhs = x then ⟨g.op.fixLeft b, sh dummy, sh g.rhs⟩
      else if g.rhs = x then ⟨g.op.fixRight b, sh g.lhs, sh dummy⟩
      else ⟨g.op, sh g.lhs, sh g.rhs⟩ := by
  intro hj'
  dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
  have hne : ¬ (C.varCount ≤ 1) := by omega
  simp only [hne, ↓reduceIte, List.getElem_map]
  by_cases hl : (C.gates[j]'hj).lhs = x <;> by_cases hr : (C.gates[j]'hj).rhs = x <;>
    simp [hl, hr]

/-- Helper: `varCount` of `C.restrictVar x b` when `2 ≤ C.varCount`. -/
theorem restrictVar_varCount_eq {C : B2Circuit} (h2 : 2 ≤ C.varCount) (x : Nat) (b : Bool) :
    (C.restrictVar x b).varCount = C.varCount - 1 := by
  dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
  have hne : ¬ (C.varCount ≤ 1) := by omega
  simp [hne]

/-- Helper: `gates.length` of `C.restrictVar x b` when `2 ≤ C.varCount`. -/
theorem restrictVar_gates_length {C : B2Circuit} (h2 : 2 ≤ C.varCount) (x : Nat) (b : Bool) :
    (C.restrictVar x b).gates.length = C.gates.length := by
  dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
  have hne : ¬ (C.varCount ≤ 1) := by omega
  simp [hne]

/-- Helper: `out` of `C.restrictVar x b` when `2 ≤ C.varCount`. -/
theorem restrictVar_out_eq {C : B2Circuit} (h2 : 2 ≤ C.varCount) (x : Nat) (b : Bool) :
    (C.restrictVar x b).out =
      match C.out with
      | .const c => .const c
      | .wire idx neg =>
          if idx = x then .const (xor b neg)
          else .wire (if idx < x then idx else idx - 1) neg := by
  dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
  have hne : ¬ (C.varCount ≤ 1) := by omega
  simp only [hne, ↓reduceIte]
  cases C.out with
  | const c => rfl
  | wire idx neg => by_cases hix : idx = x <;> simp [hix]

/-- Helper: `ndGateRefCount` after `C.restrictVar x b` for `v ≠ x` is at most the number of
non-degenerate gates in `C` reading `v` and NOT reading `x`. -/
theorem ndGateRefCount_restrictVar_le {C : B2Circuit} (h2 : 2 ≤ C.varCount)
    {x v : Nat} (hvx : v ≠ x) (b : Bool) :
    ndGateRefCount (C.restrictVar x b) (shiftDown x v) ≤
      (C.gates.filter fun g => !g.op.isDegenerate &&
        decide ((g.lhs = v ∨ g.rhs = v) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)).length := by
  dsimp only [ndGateRefCount, B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep,
    shiftDown]
  have hne : ¬ (C.varCount ≤ 1) := by omega
  simp only [hne, ↓reduceIte, List.map_map]
  have hsh_inj : ∀ w : Nat, w ≠ x →
      ((if w < x then w else w - 1) = (if v < x then v else v - 1) ↔ w = v) := by
    intro w hwx; split_ifs <;> omega
  induction C.gates with
  | nil => simp
  | cons g rest ih =>
      simp only [List.map_cons, List.filter_cons, Function.comp_apply]
      by_cases hlx : g.lhs = x
      · by_cases hrx : g.rhs = x
        · have hd : (B2Op.constOp (g.op.eval b b)).isDegenerate = true := by
            cases g.op.eval b b <;> decide
          have hcond1 : ∀ l r, (!(B2Gate.mk (B2Op.constOp (g.op.eval b b)) l r).op.isDegenerate &&
              decide (l = (if v < x then v else v - 1) ∨
                r = (if v < x then v else v - 1))) = false := fun _ _ => by simp [hd]
          have hcond2 : (!g.op.isDegenerate &&
              decide ((g.lhs = v ∨ g.rhs = v) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)) = false := by
            simp [hlx]
          rw [hcond2]
          simp only [hlx, hrx, and_self, ↓reduceIte, hcond1, Bool.false_eq_true]
          exact ih
        · have hcond1 : ∀ l r, (!(B2Gate.mk (g.op.fixLeft b) l r).op.isDegenerate &&
              decide (l = (if v < x then v else v - 1) ∨
                r = (if v < x then v else v - 1))) = false := fun _ _ => by
            simp [B2Op.fixLeft_isDegenerate]
          have hcond2 : (!g.op.isDegenerate &&
              decide ((g.lhs = v ∨ g.rhs = v) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)) = false := by
            simp [hlx]
          rw [hcond2]
          simp only [hlx, hrx, and_false, ↓reduceIte, hcond1, Bool.false_eq_true]
          exact ih
      · by_cases hrx : g.rhs = x
        · have hcond1 : ∀ l r, (!(B2Gate.mk (g.op.fixRight b) l r).op.isDegenerate &&
              decide (l = (if v < x then v else v - 1) ∨
                r = (if v < x then v else v - 1))) = false := fun _ _ => by
            simp [B2Op.fixRight_isDegenerate]
          have hcond2 : (!g.op.isDegenerate &&
              decide ((g.lhs = v ∨ g.rhs = v) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)) = false := by
            simp [hrx]
          rw [hcond2]
          simp only [hlx, hrx, false_and, ↓reduceIte, hcond1, Bool.false_eq_true]
          exact ih
        · have hiff : (!(B2Gate.mk g.op
              (if g.lhs < x then g.lhs else g.lhs - 1)
              (if g.rhs < x then g.rhs else g.rhs - 1)).op.isDegenerate &&
              decide ((if g.lhs < x then g.lhs else g.lhs - 1) = (if v < x then v else v - 1) ∨
                (if g.rhs < x then g.rhs else g.rhs - 1) = (if v < x then v else v - 1))) =
              (!g.op.isDegenerate &&
                decide ((g.lhs = v ∨ g.rhs = v) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)) := by
            simp [hsh_inj g.lhs hlx, hsh_inj g.rhs hrx, hlx, hrx]
          simp only [hlx, hrx, false_and, ↓reduceIte]
          rw [hiff]
          cases (!g.op.isDegenerate &&
              decide ((g.lhs = v ∨ g.rhs = v) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
          | true => simp only [↓reduceIte, List.length_cons]; omega

/-- Helper: if `op.fixLeft b` is non-constant, it depends only on its right input. -/
private theorem fixLeft_dependsOnlyLeft_false {op : B2Op} {b : Bool}
    (h : (op.fixLeft b).isConst = false) : (op.fixLeft b).dependsOnlyLeft = false := by
  rcases op with ⟨a0, b0, c0, d0⟩
  revert h; cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> cases b <;> decide

/-- Helper: if `op.fixRight b` is non-constant, it depends only on its left input. -/
private theorem fixRight_dependsOnlyLeft_true {op : B2Op} {b : Bool}
    (h : (op.fixRight b).isConst = false) : (op.fixRight b).dependsOnlyLeft = true := by
  rcases op with ⟨a0, b0, c0, d0⟩
  revert h; cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> cases b <;> decide

/-- Helper: a constant `B2Op` evaluates identically on all pairs of Booleans. -/
private theorem eval_eq_of_isConst {op : B2Op} (h : op.isConst = true) (a b c d : Bool) :
    op.eval a b = op.eval c d := by
  rcases op with ⟨f0, f1, f2, f3⟩
  revert h
  cases f0 <;> cases f1 <;> cases f2 <;> cases f3 <;>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Helper: every degenerate gate in `C.restrictVar x b` (for a `Reduced` circuit `C`) has
`toOut ≠ .wire (shiftDown x v) _` whenever `v ≠ x` and every gate reading BOTH `x` and `v`
becomes constant under `x := b`. -/
theorem restrictVar_deg_toOut_ne {C : B2Circuit} (h2 : 2 ≤ C.varCount) (hred : C.Reduced)
    {x v : Nat} (hvx : v ≠ x) (b : Bool)
    (hboth_const : ∀ j (hj : j < C.gates.length),
      ((C.gates[j]'hj).lhs = x ∧ (C.gates[j]'hj).rhs = v → ((C.gates[j]'hj).op.fixLeft b).isConst = true) ∧
      ((C.gates[j]'hj).rhs = x ∧ (C.gates[j]'hj).lhs = v → ((C.gates[j]'hj).op.fixRight b).isConst = true)) :
    ∀ g' ∈ (C.restrictVar x b).gates, g'.op.isDegenerate = true →
      ∀ neg, g'.toOut ≠ .wire (shiftDown x v) neg := by
  intro g' hg' hdg' neg
  rcases List.mem_iff_getElem.mp hg' with ⟨j, hj', rfl⟩
  have hj : j < C.gates.length := by rw [← restrictVar_gates_length h2 x b]; exact hj'
  have heq := restrictVar_getElem_eq h2 x b hj
  have hsh_ne : ∀ w : Nat, w ≠ x → w ≠ v → (if w < x then w else w - 1) ≠ shiftDown x v := by
    intro w hwx hwv; dsimp only [shiftDown]; split_ifs <;> omega
  have hfixL_ne : ∀ (op : B2Op) (l r : Nat), (op.fixLeft b).isConst = false →
      r ≠ shiftDown x v → (B2Gate.mk (op.fixLeft b) l r).toOut ≠ .wire (shiftDown x v) neg := by
    intro op l r hnc hr h
    have hdl : (op.fixLeft b).dependsOnlyLeft = false := by
      rcases op with ⟨a0, b0, c0, d0⟩
      revert hnc
      cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> cases b <;> decide
    dsimp only [B2Gate.toOut] at h
    rw [hnc, hdl] at h; simp at h; exact hr h.1
  have hfixR_ne : ∀ (op : B2Op) (l r : Nat), (op.fixRight b).isConst = false →
      l ≠ shiftDown x v → (B2Gate.mk (op.fixRight b) l r).toOut ≠ .wire (shiftDown x v) neg := by
    intro op l r hnc hl h
    have hdl : (op.fixRight b).dependsOnlyLeft = true := by
      rcases op with ⟨a0, b0, c0, d0⟩
      revert hnc
      cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> cases b <;> decide
    dsimp only [B2Gate.toOut] at h
    rw [hnc, hdl] at h; simp at h; exact hl h.1
  rw [heq] at hdg' ⊢
  dsimp only at hdg' ⊢
  by_cases hlx : (C.gates[j]'hj).lhs = x
  · by_cases hrx : (C.gates[j]'hj).rhs = x
    · simp only [hlx, hrx, and_self, ↓reduceIte]
      intro h; dsimp only [B2Gate.toOut] at h
      have hc : (B2Op.constOp ((C.gates[j]'hj).op.eval b b)).isConst = true := by
        cases (C.gates[j]'hj).op.eval b b <;> decide
      rw [hc] at h; simp at h
    · simp only [hlx, hrx, and_false, ↓reduceIte]
      cases hc : ((C.gates[j]'hj).op.fixLeft b).isConst with
      | true => intro h; dsimp only [B2Gate.toOut] at h; rw [hc] at h; simp at h
      | false =>
          have hrv : (C.gates[j]'hj).rhs ≠ v := fun hr => by
            have hct := (hboth_const j hj).1 ⟨hlx, hr⟩; rw [hct] at hc; cases hc
          exact hfixL_ne _ _ _ hc (hsh_ne _ hrx hrv)
  · by_cases hrx : (C.gates[j]'hj).rhs = x
    · simp only [hlx, hrx, false_and, ↓reduceIte]
      cases hc : ((C.gates[j]'hj).op.fixRight b).isConst with
      | true => intro h; dsimp only [B2Gate.toOut] at h; rw [hc] at h; simp at h
      | false =>
          have hlv : (C.gates[j]'hj).lhs ≠ v := fun hl => by
            have hct := (hboth_const j hj).2 ⟨hrx, hl⟩; rw [hct] at hc; cases hc
          exact hfixR_ne _ _ _ hc (hsh_ne _ hlx hlv)
    · simp only [hlx, hrx, false_and, ↓reduceIte] at hdg'
      rw [(hred j hj).1] at hdg'; cases hdg'

/-- Helper: `removeGate 0 (.const c)` preserves `CleanOneVar` whenever every gate in `C₁` reading
gate `0` (wire `C₁.varCount`) does NOT read `v` (Wait: even if a gate reading gate `0` reads `v`,
when `c` makes it constant it's fine — we only need that no gate reading `0` and `v` becomes
`.wire v _`!). -/
theorem cleanOneVar_removeGate_zero_const {C₁ : B2Circuit} {v : Nat}
    (h0 : 0 < C₁.gates.length) (hclean : CleanOneVar C₁ v) (c : Bool)
    (hno_both : ∀ j (hj : j < C₁.gates.length), 0 < j →
      (C₁.gates[j]'hj).lhs = C₁.varCount ∨ (C₁.gates[j]'hj).rhs = C₁.varCount →
      (C₁.gates[j]'hj).lhs ≠ v ∧ (C₁.gates[j]'hj).rhs ≠ v) :
    CleanOneVar (C₁.removeGate 0 (.const c)) v := by
  rcases hclean with ⟨hv, hout, hnd, hdeg⟩
  refine ⟨hv, substWireInOut_ne_wire (by omega) (fun _ h => by cases h) hout,
    Nat.le_trans (ndGateRefCount_removeGate_le C₁ h0 hv (fun _ h => by cases h)) hnd, ?_⟩
  intro g' hg' hdg' neg
  dsimp only [B2Circuit.removeGate] at hg'
  simp only [List.take_zero, List.nil_append, List.mem_map] at hg'
  rcases hg' with ⟨g, hg_drop, rfl⟩
  rcases List.mem_iff_getElem.mp hg_drop with ⟨i, hi, rfl⟩
  rw [List.length_drop] at hi
  rw [List.getElem_drop] at hdg' ⊢
  let j := 1 + i
  have hj : j < C₁.gates.length := by omega
  change (substWireInGate (C₁.varCount + 0) (B2Out.const c) (C₁.gates[j]'hj)).op.isDegenerate = true at hdg'
  change (substWireInGate (C₁.varCount + 0) (B2Out.const c) (C₁.gates[j]'hj)).toOut ≠ B2Out.wire v neg
  by_cases hdg : (C₁.gates[j]'hj).op.isDegenerate = true
  · exact substWireInGate_toOut_ne_wire (by omega) hdg (fun _ h => by cases h)
      (hdeg _ (List.getElem_mem hj) hdg) neg
  · -- g was non-deg in C₁ and became deg after substituting C₁.varCount := .const c -> g read C₁.varCount!
    have hreads0 : (C₁.gates[j]'hj).lhs = C₁.varCount ∨ (C₁.gates[j]'hj).rhs = C₁.varCount := by
      by_contra hnr
      have hnl : (C₁.gates[j]'hj).lhs ≠ C₁.varCount := fun h => hnr (Or.inl h)
      have hnr' : (C₁.gates[j]'hj).rhs ≠ C₁.varCount := fun h => hnr (Or.inr h)
      dsimp only [substWireInGate] at hdg'
      simp only [Nat.add_zero, hnl, hnr', false_and, ↓reduceIte] at hdg'
      exact hdg hdg'
    have hnv := hno_both j hj (by omega) hreads0
    dsimp only [substWireInGate]
    simp only [Nat.add_zero]
    by_cases hl : (C₁.gates[j]'hj).lhs = C₁.varCount <;>
      by_cases hr : (C₁.gates[j]'hj).rhs = C₁.varCount
    · simp only [hl, hr, and_self, ↓reduceIte]
      intro h; dsimp only [B2Gate.toOut] at h
      have hc : (B2Op.constOp ((C₁.gates[j]'hj).op.eval c c)).isConst = true := by
        cases (C₁.gates[j]'hj).op.eval c c <;> decide
      rw [hc] at h; simp at h
    · simp only [hl, hr, and_false, ↓reduceIte]
      intro h; dsimp only [B2Gate.toOut] at h
      cases hc : ((C₁.gates[j]'hj).op.fixLeft c).isConst with
      | true => rw [hc] at h; simp at h
      | false =>
          have hdl : ((C₁.gates[j]'hj).op.fixLeft c).dependsOnlyLeft = false := by
            have hall : ∀ (op : B2Op) (b : Bool),
                (op.fixLeft b).isConst = false → (op.fixLeft b).dependsOnlyLeft = false := by
              intro ⟨a0, b0, c0, d0⟩ b
              cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> cases b <;> decide
            exact hall _ c hc
          rw [hc, hdl] at h; simp at h
          have hsh : (if (C₁.gates[j]'hj).rhs < C₁.varCount then (C₁.gates[j]'hj).rhs
              else (C₁.gates[j]'hj).rhs - 1) ≠ v := by split_ifs <;> omega
          exact hsh h.1
    · simp only [hl, hr, false_and, ↓reduceIte]
      intro h; dsimp only [B2Gate.toOut] at h
      cases hc : ((C₁.gates[j]'hj).op.fixRight c).isConst with
      | true => rw [hc] at h; simp at h
      | false =>
          have hdl : ((C₁.gates[j]'hj).op.fixRight c).dependsOnlyLeft = true := by
            have hall : ∀ (op : B2Op) (b : Bool),
                (op.fixRight b).isConst = false → (op.fixRight b).dependsOnlyLeft = true := by
              intro ⟨a0, b0, c0, d0⟩ b
              cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> cases b <;> decide
            exact hall _ c hc
          rw [hc, hdl] at h; simp at h
          have hsh : (if (C₁.gates[j]'hj).lhs < C₁.varCount then (C₁.gates[j]'hj).lhs
              else (C₁.gates[j]'hj).lhs - 1) ≠ v := by split_ifs <;> omega
          exact hsh h.1
    · rcases hreads0 with h | h <;> [exact absurd h hl; exact absurd h hr]

/-- If at most one index `m` in a list satisfies `p`, then `(L.filter p).length ≤ 1`. -/
theorem filter_length_le_one_of_unique {α : Type} (L : List α) (p : α → Bool) (m : Nat)
    (huniq : ∀ i (hi : i < L.length), i ≠ m → p (L[i]'hi) = false) :
    (L.filter p).length ≤ 1 := by
  induction L generalizing m with
  | nil => simp
  | cons a rest ih =>
      simp only [List.filter_cons]
      cases m with
      | zero =>
          have hall : ∀ x ∈ rest, p x = false := by
            intro x hx
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            exact huniq (i + 1) (Nat.succ_lt_succ hi) (by omega)
          have hnil : rest.filter p = [] := List.filter_eq_nil_iff.mpr (fun x hx => by simp [hall x hx])
          rw [hnil]; cases p a <;> simp
      | succ m' =>
          have ha : p a = false := huniq 0 (Nat.zero_lt_succ _) (by omega)
          rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih m' (fun i hi hne => huniq (i + 1) (Nat.succ_lt_succ hi) (by omega))

/-- Substituting a wire `(.wire w sgn)` into a gate preserves `isDegenerate`, `isConst`,
and `dependsOnlyLeft`. -/
theorem substWireInGate_wire_op_props (k w : Nat) (sgn : Bool) (g : B2Gate) :
    (substWireInGate k (.wire w sgn) g).op.isDegenerate = g.op.isDegenerate ∧
    (substWireInGate k (.wire w sgn) g).op.isConst = g.op.isConst ∧
    (substWireInGate k (.wire w sgn) g).op.dependsOnlyLeft = g.op.dependsOnlyLeft := by
  dsimp only [substWireInGate]
  have hfl : ∀ op : B2Op, op.flipLeft.isDegenerate = op.isDegenerate ∧
      op.flipLeft.isConst = op.isConst ∧ op.flipLeft.dependsOnlyLeft = op.dependsOnlyLeft := by
    intro ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hfr : ∀ op : B2Op, op.flipRight.isDegenerate = op.isDegenerate ∧
      op.flipRight.isConst = op.isConst ∧ op.flipRight.dependsOnlyLeft = op.dependsOnlyLeft := by
    intro ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
  cases h1 : (g.lhs = k && sgn) <;> cases h2 : (g.rhs = k && sgn)
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hfr g.op
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hfl g.op
  · simp only [↓reduceIte]
    exact ⟨(hfr _).1.trans (hfl _).1, (hfr _).2.1.trans (hfl _).2.1, (hfr _).2.2.trans (hfl _).2.2⟩

/-- Removing any gate `k` by substituting a wire `(.wire w sgn)` with `w ≠ z'` preserves
`CleanOneVar C z'`. -/
theorem cleanOneVar_removeGate_wire {C : B2Circuit} {k w z' : Nat} {sgn : Bool}
    (hk : k < C.gates.length) (hclean : CleanOneVar C z') (hwz : w ≠ z') :
    CleanOneVar (C.removeGate k (.wire w sgn)) z' := by
  have hz'lt : z' < C.varCount := hclean.1
  refine ⟨hz'lt, ?_, ?_, ?_⟩
  · exact substWireInOut_ne_wire (by omega) (fun _ h => by cases h; exact hwz rfl) hclean.2.1
  · have hsp : C.gates = C.gates.take k ++ C.gates[k]'hk :: C.gates.drop (k + 1) := by
      have h1 := List.take_append_drop k C.gates
      rw [List.drop_eq_getElem_cons hk] at h1; exact h1.symm
    have hnd_drop : (((C.gates.drop (k + 1)).map (substWireInGate (C.varCount + k) (.wire w sgn))).filter
        fun g => !g.op.isDegenerate && decide (g.lhs = z' ∨ g.rhs = z')).length ≤
        ((C.gates.drop (k + 1)).filter
        fun g => !g.op.isDegenerate && decide (g.lhs = z' ∨ g.rhs = z')).length := by
      induction (C.gates.drop (k + 1)) with
      | nil => simp
      | cons g rest ih =>
          simp only [List.map_cons, List.filter_cons]
          have hdeg := (substWireInGate_wire_op_props (C.varCount + k) w sgn g).1
          by_cases h1 : (!g.op.isDegenerate && decide (g.lhs = z' ∨ g.rhs = z')) = true
          · simp only [h1, ↓reduceIte, List.length_cons]
            split_ifs <;> (try simp only [List.length_cons]) <;> omega
          · have h2 : (!(substWireInGate (C.varCount + k) (.wire w sgn) g).op.isDegenerate &&
                decide ((substWireInGate (C.varCount + k) (.wire w sgn) g).lhs = z' ∨
                  (substWireInGate (C.varCount + k) (.wire w sgn) g).rhs = z')) = false := by
              rw [hdeg]
              cases hgd : g.op.isDegenerate with
              | true => rfl
              | false =>
                  simp only [hgd, Bool.not_false, Bool.true_and] at h1 ⊢
                  have hnr : ¬(g.lhs = z' ∨ g.rhs = z') := by
                    intro hr; exact h1 (decide_eq_true hr)
                  apply decide_eq_false
                  dsimp only [substWireInGate]
                  rintro (hl | hr)
                  · by_cases hlk : g.lhs = C.varCount + k
                    · simp only [hlk, ↓reduceIte] at hl; exact hwz hl
                    · simp only [hlk, ↓reduceIte] at hl
                      have : g.lhs = z' := by split_ifs at hl <;> omega
                      exact hnr (Or.inl this)
                  · by_cases hrk : g.rhs = C.varCount + k
                    · simp only [hrk, ↓reduceIte] at hr; exact hwz hr
                    · simp only [hrk, ↓reduceIte] at hr
                      have : g.rhs = z' := by split_ifs at hr <;> omega
                      exact hnr (Or.inr this)
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; exact ih
    have hfull : ndGateRefCount C z' =
        ((C.gates.take k).filter fun g => !g.op.isDegenerate && decide (g.lhs = z' ∨ g.rhs = z')).length +
        ((C.gates[k]'hk :: C.gates.drop (k + 1)).filter
          fun g => !g.op.isDegenerate && decide (g.lhs = z' ∨ g.rhs = z')).length := by
      dsimp only [ndGateRefCount]; conv_lhs => rw [hsp]
      rw [List.filter_append, List.length_append]
    have hcons : ((C.gates.drop (k + 1)).filter
          fun g => !g.op.isDegenerate && decide (g.lhs = z' ∨ g.rhs = z')).length ≤
        ((C.gates[k]'hk :: C.gates.drop (k + 1)).filter
          fun g => !g.op.isDegenerate && decide (g.lhs = z' ∨ g.rhs = z')).length := by
      simp only [List.filter_cons]; split_ifs <;> (try simp only [List.length_cons]) <;> omega
    dsimp only [ndGateRefCount, B2Circuit.removeGate]
    rw [List.filter_append, List.length_append]
    have hle1 := hclean.2.2.1
    omega
  · intro g' hg' hdg' neg
    dsimp only [B2Circuit.removeGate] at hg'
    rcases List.mem_append.mp hg' with htake | hmap
    · exact hclean.2.2.2 g' (List.mem_of_mem_take htake) hdg' neg
    · rcases List.mem_map.mp hmap with ⟨g, hg, rfl⟩
      have hg_mem : g ∈ C.gates := List.mem_of_mem_drop hg
      have hprops := substWireInGate_wire_op_props (C.varCount + k) w sgn g
      have hdg : g.op.isDegenerate = true := hprops.1 ▸ hdg'
      have hne_g := hclean.2.2.2 g hg_mem hdg
      intro heq
      dsimp only [B2Gate.toOut] at heq
      rw [hprops.2.1, hprops.2.2] at heq
      cases hc : g.op.isConst with
      | true => rw [hc] at heq; simp at heq
      | false =>
          rw [hc] at heq
          cases hdl : g.op.dependsOnlyLeft with
          | true =>
              rw [hdl] at heq; simp only [Bool.false_eq_true, ↓reduceIte, B2Out.wire.injEq] at heq
              dsimp only [substWireInGate] at heq
              by_cases hlk : g.lhs = C.varCount + k
              · simp only [hlk, ↓reduceIte] at heq; exact hwz heq.1
              · simp only [hlk, ↓reduceIte] at heq
                have hlz : g.lhs = z' := by split_ifs at heq <;> omega
                apply hne_g (!g.op.f00 == false)
                dsimp only [B2Gate.toOut]; rw [hc, hdl, hlz]; rfl
          | false =>
              rw [hdl] at heq; simp only [Bool.false_eq_true, ↓reduceIte, B2Out.wire.injEq] at heq
              dsimp only [substWireInGate] at heq
              by_cases hrk : g.rhs = C.varCount + k
              · simp only [hrk, ↓reduceIte] at heq; exact hwz heq.1
              · simp only [hrk, ↓reduceIte] at heq
                have hrz : g.rhs = z' := by split_ifs at heq <;> omega
                apply hne_g (!g.op.f00 == false)
                dsimp only [B2Gate.toOut]; rw [hc, hdl, hrz]; rfl

/-- **Base Case `n = 3`:** Every well-formed `U_2` circuit computing `symFn s` for
`ZwickSpectrum 3 s` has `C.size ≥ 4` and `zwickPotential C ≥ 3` (sharp for `MAJ_3`). -/
theorem zwick_n3_potential_ge_three {s : Nat → Bool} (hz : ZwickSpectrum 3 s)
    {C : B2Circuit} (hvalid : ValidU2For 3 (symFn s) C) :
    3 ≤ zwickPotential C ∧ 4 ≤ C.size := by
  obtain ⟨Cm, hmin, hzp_le⟩ := exists_lexMinU2For hvalid
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinU2For_reduced hmin
  have hpos := zwickSpectrum_u2_size_pos (n := 3) (by omega) hz ⟨Cm, hvc, hwf, hu⟩ hcomp
  have hne : 0 < Cm.gates.length := hpos
  let g₀ := Cm.gates[0]'hne
  have hlN : g₀.lhs < 3 := hvc ▸ (hwf.2 ⟨0, hne⟩).1
  have hrN : g₀.rhs < 3 := hvc ▸ (hwf.2 ⟨0, hne⟩).2
  have hne_lr : g₀.lhs ≠ g₀.rhs := (hred 0 hne).2.1
  have hand₀ := b2Op_isAndType_of_isU2_not_deg (hu g₀ (List.getElem_mem hne)) (hred 0 hne).1
  have hfan := topGate_inputs_fanout_ge_two (by omega) hz Cm hwf hvc hred hu hcomp hne
  have hnotri := lexMin_topGate_no_triangle (by omega) hz hmin hne
  have hno_out_3 := zwickSpectrum_no_out_two_var_gate (by omega) hz hwf hvc hcomp hne hlN hrN
  have hun0 : 0 < wireUses Cm 3 := by
    have h := (hred 0 hne).2.2; rwa [hvc, Nat.add_zero] at h
  obtain ⟨jh, hjh, hreads3⟩ := exists_consumer_gate_of_wireUses_pos hun0 hno_out_3
  have hjh_pos : 0 < jh := by
    by_contra h0
    have hjh0 : jh = 0 := by omega
    subst hjh0
    dsimp only [g₀] at hlN hrN
    rcases hreads3 with h | h <;> omega
  have hjh_ne_x : (Cm.gates[jh]'hjh).lhs ≠ g₀.lhs ∧ (Cm.gates[jh]'hjh).rhs ≠ g₀.lhs := by
    constructor <;> intro h <;> exact hnotri jh hjh ⟨hreads3, by simp [g₀, h]⟩
  let x := g₀.lhs
  let b := g₀.op.andFixLeftVal
  let c₀ := g₀.op.eval b false
  let C₁ := Cm.restrictVar x b
  have hvc₁ : C₁.varCount = 2 := by rw [restrictVar_varCount_eq (by omega), hvc]
  have hwf₁ : C₁.WellFormed := Cm.restrictVar_wellFormed hwf (hvc ▸ hlN) b
  have hu₁ : C₁.EveryNonDegenerateIsU2 :=
    Cm.restrictVar_everyNonDeg_isU2 (Cm.isU2_implies_everyNonDeg hu) x b
  have hnd₁ : C₁.nonDegenerateCount + gateRefCount Cm x ≤ Cm.size :=
    Cm.restrictVar_nonDegenerateCount_le (hvc ▸ hlN) (by omega) b
  have hlen₁ : C₁.gates.length = Cm.gates.length := restrictVar_gates_length (by omega) x b
  have h0_lt₁ : 0 < C₁.gates.length := hlen₁.symm ▸ hne
  have hC1_g0 : C₁.gates[0]'h0_lt₁ =
      ⟨g₀.op.fixLeft b, shiftDown x (if x = 0 then 1 else 0), shiftDown x g₀.rhs⟩ := by
    rw [restrictVar_getElem_eq (by omega) x b hne]; dsimp only
    have h1 : (Cm.gates[0]'hne).lhs = x := rfl
    have h2 : (Cm.gates[0]'hne).rhs ≠ x := hne_lr.symm
    simp only [h1, h2, and_false, ↓reduceIte]; rfl
  have hC1_g0_const : (C₁.gates[0]'h0_lt₁).op.isConst = true := by
    rw [hC1_g0]; exact fixLeft_andFixLeftVal_isConst hand₀
  have hC1_g0_deg : (C₁.gates[0]'h0_lt₁).op.isDegenerate = true := by
    rw [hC1_g0]; exact B2Op.fixLeft_isDegenerate _ _
  have hrep0_eval : ∀ z, z.length = C₁.varCount →
      (B2Out.const c₀).eval (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z)) =
      (C₁.gates[0]'h0_lt₁).op.eval
        (OracleCircuit.lookup (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z))
          (C₁.gates[0]'h0_lt₁).lhs)
        (OracleCircuit.lookup (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z))
          (C₁.gates[0]'h0_lt₁).rhs) := by
    intro z _
    rw [hC1_g0]; dsimp only [B2Out.eval]
    rw [B2Op.eval_fixLeft]
    exact (B2Op.andFixLeft_spec hand₀ _).symm
  let C₂ := C₁.removeGate 0 (.const c₀)
  have hjh_lt₁ : jh < C₁.gates.length := hlen₁.symm ▸ hjh
  have hC1_gjh_eq := restrictVar_getElem_eq (by omega) x b hjh
  have hC1_gjh_nd : (C₁.gates[jh]'hjh_lt₁).op.isDegenerate = false := by
    rw [hC1_gjh_eq]; dsimp only [x]
    simp only [hjh_ne_x.1, hjh_ne_x.2, false_and, ↓reduceIte]
    exact (hred jh hjh).1
  have hC1_gjh_reads : (C₁.gates[jh]'hjh_lt₁).lhs = C₁.varCount + 0 ∨
      (C₁.gates[jh]'hjh_lt₁).rhs = C₁.varCount + 0 := by
    rw [hC1_gjh_eq, hvc₁, Nat.add_zero]; dsimp only [x]
    simp only [hjh_ne_x.1, hjh_ne_x.2, false_and, ↓reduceIte]
    have hnot : ¬ (3 < g₀.lhs) := by omega
    rcases hreads3 with h | h
    · left; rw [h]; simp [hnot]
    · right; rw [h]; simp [hnot]
  have hnd₂ : C₂.nonDegenerateCount + 1 ≤ C₁.nonDegenerateCount := by
    have h := C₁.nonDegenerateCount_removeGate_const_reads h0_lt₁ hjh_pos hjh_lt₁ c₀
      hC1_gjh_nd hC1_gjh_reads
    simp only [hC1_g0_deg, ↓reduceIte, Nat.add_zero] at h; exact h
  let s' := if b then shiftSpectrum s else s
  have hz' : ZwickSpectrum 2 s' := by
    dsimp only [s']; split_ifs
    · exact zwickSpectrum_restrict_true hz
    · exact zwickSpectrum_restrict_false hz
  let C₂s := C₂.simplify
  have hwf₂ : C₂.WellFormed := C₁.removeGate_wellFormed hwf₁ h0_lt₁ rfl
  have hvc₂ : C₂.varCount = 2 := hvc₁
  have hcomp₂ : ∀ z', z'.length = 2 → C₂s.eval z' = symFn s' z' := by
    intro z' hz'len
    rw [C₂.simplify_eval hwf₂ (hvc₂ ▸ hz'len),
      C₁.removeGate_eval hwf₁ h0_lt₁ rfl hrep0_eval z' (hvc₁ ▸ hz'len),
      Cm.restrictVar_eval hwf (hvc ▸ hlN) b (by rw [hvc]; exact hz'len),
      hcomp _ (insertBit_length hz'len hlN),
      symFn_insertBit s z' x b (by omega)]
    dsimp only [s']; cases b <;> rfl
  have hpos2 := zwickSpectrum_u2_size_pos (n := 2) (by omega) hz'
    ⟨C₂s, C₂.simplify_varCount.trans hvc₂, C₂.simplify_wellFormed hwf₂,
     C₂.simplify_isU2 (C₁.removeGate_everyNonDeg_isU2 hu₁ h0_lt₁ (.const c₀))⟩ hcomp₂
  have hsz2 : C₂s.size ≤ C₂.nonDegenerateCount := C₂.simplify_size_le_nonDegenerate
  have hCm_ge4 : 4 ≤ Cm.size := by
    have hf1 : 2 ≤ gateRefCount Cm x := hfan.1
    change 1 ≤ C₂s.size at hpos2
    omega
  have hCm_zp3 : 3 ≤ zwickPotential Cm := by
    have := size_le_zwickPotential_add_one Cm; omega
  have hC_ge4 : 4 ≤ C.size := by
    have hzp_C : 3 ≤ zwickPotential C := Nat.le_trans hCm_zp3 hzp_le
    -- Even stronger: if C.size ≤ 3 then zwickPotential C ≤ 3, wait: C.size could be 3 if hasOneVar C = 0!
    -- Wait: C has a lex-min Cm with Cm.size ≥ 4 and zwickPotential Cm ≤ zwickPotential C!
    -- If C.size ≤ 3, then zwickPotential C ≤ 3, so zwickPotential Cm = 3 -> Cm.size ≤ 4;
    -- wait: if C.size = 3 and hasOneVar C = 0, then zwickPotential C = 3 = zwickPotential Cm,
    -- which would mean C ITSELF has smaller size than Cm (3 < 4), CONTRADICTING `LexMinU2For`!!
    by_contra hlt4
    have hle3 : C.size ≤ 3 := by omega
    have hzp_C_le3 : zwickPotential C ≤ 3 := Nat.le_trans (zwickPotential_le_size C) hle3
    rcases hmin.2 C hvalid with h1 | ⟨_, h2⟩ | ⟨_, h3, _⟩ <;> omega
  exact ⟨Nat.le_trans hCm_zp3 hzp_le, hC_ge4⟩

/-- Helper: in a lexicographically minimal `U_2` circuit `C` on `n ≥ 4` variables computing `symFn s`
(`ZwickSpectrum n s`), if variable `z < n` has `gateRefCount C z ≤ 1`, then its unique gate `g_z`
reads NEITHER an input variable other than `z` NOR any `2`-variable gate `j` (whose inputs are
both `< n`). -/
theorem lexMin_oneVar_disjoint_from_twoVar_gate {n : Nat} {s : Nat → Bool}
    (hn : 4 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (hmin : LexMinU2For n (symFn s) C)
    {z : Nat} (hz_lt : z < n) (hz_le1 : gateRefCount C z ≤ 1) :
    ∃ j_z, ∃ hj_z : j_z < C.gates.length,
      ((C.gates[j_z]'hj_z).lhs = z ∨ (C.gates[j_z]'hj_z).rhs = z) ∧
      (∀ j (hj : j < C.gates.length), j ≠ j_z →
        (C.gates[j]'hj).lhs ≠ z ∧ (C.gates[j]'hj).rhs ≠ z) ∧
      (∀ v < n, v ≠ z → (C.gates[j_z]'hj_z).lhs ≠ v ∧ (C.gates[j_z]'hj_z).rhs ≠ v) ∧
      (∀ k (hk : k < C.gates.length),
        (C.gates[k]'hk).lhs < n → (C.gates[k]'hk).rhs < n →
        (C.gates[j_z]'hj_z).lhs ≠ n + k ∧ (C.gates[j_z]'hj_z).rhs ≠ n + k) := by
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinU2For_reduced hmin
  have hpos := zwickSpectrum_input_gateRefCount_pos (by omega) hz hwf hvc hcomp hz_lt
  obtain ⟨j_z, hj_z, hreads_z, huniq_z⟩ :=
    gateRefCount_eq_one_exists_unique (by omega : gateRefCount C z = 1)
  refine ⟨j_z, hj_z, hreads_z, huniq_z, ?_, ?_⟩
  · -- Partner wire w_z cannot be an input variable v < n (v ≠ z): pick u ∉ {z, v} (exists since n ≥ 4)!
    intro v hv hvz
    let g := C.gates[j_z]'hj_z
    let w_z := if g.lhs = z then g.rhs else g.lhs
    have hw_ne_v : w_z ≠ v := by
      intro heq
      -- Pick u < n with u ≠ z and u ≠ v
      have hex_u : ∃ u < n, u ≠ z ∧ u ≠ v := by
        by_cases h0 : (0 : Nat) ≠ z ∧ (0 : Nat) ≠ v
        · exact ⟨0, by omega, h0⟩
        · by_cases h1 : (1 : Nat) ≠ z ∧ (1 : Nat) ≠ v
          · exact ⟨1, by omega, h1⟩
          · exact ⟨2, by omega, by omega, by omega⟩
      obtain ⟨u, hu_lt, huz, huv⟩ := hex_u
      have hindep : ∀ x : Word, x.length = n →
          OracleCircuit.lookup (evalB2Gates (C.gates.take j_z) (padInput C.varCount x)) w_z =
          OracleCircuit.lookup (evalB2Gates (C.gates.take j_z)
            (padInput C.varCount (setBit x u (!(OracleCircuit.lookup x u))))) w_z := by
        intro x hxlen
        rw [heq,
          evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hv),
          evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hv),
          padInput_eq_self (hvc ▸ hxlen),
          padInput_eq_self (by rw [hvc]; simp [hxlen]),
          lookup_setBit (hxlen.symm ▸ hv) _]
        simp [huv.symm]
      have hconst := oneVar_partner_const_if_indep (by omega) hz hwf hvc hred hu hcomp
        hz_lt hu_lt huz hj_z hreads_z huniq_z hindep
      let c_blk := if g.lhs = z then g.op.andFixRightVal else g.op.andFixLeftVal
      let xf := setBit (List.replicate n false) v c_blk
      have hxf_len : xf.length = n := by simp [xf]
      have h1 := hconst xf hxf_len
      dsimp only [w_z, g] at heq
      rw [heq, evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hv),
        padInput_eq_self (hvc ▸ hxf_len)] at h1
      dsimp only [xf] at h1
      rw [lookup_setBit (by simp; exact hv) c_blk] at h1
      have hite : (if v = v then c_blk else OracleCircuit.lookup (List.replicate n false) v) = c_blk := by
        simp
      rw [hite] at h1
      have hne_not : ∀ b : Bool, b ≠ !b := fun b => by cases b <;> decide
      exact hne_not c_blk h1
    constructor
    · intro hl
      by_cases hgl : g.lhs = z
      · exact hvz (hl.symm.trans hgl)
      · exact hw_ne_v (by
          dsimp only [w_z, g]; simp only [show (C.gates[j_z]'hj_z).lhs ≠ z from hgl, ↓reduceIte]; exact hl)
    · intro hr
      by_cases hgl : g.lhs = z
      · exact hw_ne_v (by
          dsimp only [w_z, g]; simp only [show (C.gates[j_z]'hj_z).lhs = z from hgl, ↓reduceIte]; exact hr)
      · have hgr : g.rhs = z := hreads_z.resolve_left hgl
        exact hvz (hr.symm.trans hgr)
  · -- Partner wire w_z cannot be a 2-variable gate n + k (lhs, rhs < n): pick u ∉ {z, lhs, rhs} (n ≥ 4)!
    intro k hk hkl hkr
    let g := C.gates[j_z]'hj_z
    let w_z := if g.lhs = z then g.rhs else g.lhs
    have hw_ne_k : w_z ≠ n + k := by
      intro heq
      have hk_lt_jz : k < j_z := by
        have hgwf := hwf.2 ⟨j_z, hj_z⟩
        have hwlt : w_z < n + j_z := by
          dsimp only [w_z, g]; split_ifs <;> [exact hvc ▸ hgwf.2; exact hvc ▸ hgwf.1]
        omega
      -- Pick u < n distinct from z, (C.gates[k]).lhs, (C.gates[k]).rhs (possible since n ≥ 4!)
      have hex_u : ∃ u < n, u ≠ z ∧ u ≠ (C.gates[k]'hk).lhs ∧ u ≠ (C.gates[k]'hk).rhs := by
        by_cases h0 : (0 : Nat) ≠ z ∧ (0 : Nat) ≠ (C.gates[k]'hk).lhs ∧ (0 : Nat) ≠ (C.gates[k]'hk).rhs
        · exact ⟨0, by omega, h0⟩
        · by_cases h1 : (1 : Nat) ≠ z ∧ (1 : Nat) ≠ (C.gates[k]'hk).lhs ∧ (1 : Nat) ≠ (C.gates[k]'hk).rhs
          · exact ⟨1, by omega, h1⟩
          · by_cases h2 : (2 : Nat) ≠ z ∧ (2 : Nat) ≠ (C.gates[k]'hk).lhs ∧ (2 : Nat) ≠ (C.gates[k]'hk).rhs
            · exact ⟨2, by omega, h2⟩
            · exact ⟨3, by omega, by omega, by omega, by omega⟩
      obtain ⟨u, hu_lt, huz, hul, hur⟩ := hex_u
      -- Helper: wire n + k in evalB2Gates (C.gates.take j_z) evaluates to gate k on input bits!
      have hlu_k : ∀ x : Word, x.length = n →
          OracleCircuit.lookup (evalB2Gates (C.gates.take j_z) (padInput C.varCount x)) (n + k) =
          (C.gates[k]'hk).op.eval
            (OracleCircuit.lookup x (C.gates[k]'hk).lhs)
            (OracleCircuit.lookup x (C.gates[k]'hk).rhs) := by
        intro x hxlen
        have hsp : C.gates.take j_z =
            (C.gates.take k ++ [C.gates[k]'hk]) ++ (C.gates.take j_z).drop (k + 1) := by
          have h1 := List.take_append_drop k (C.gates.take j_z)
          have hk_tk : k < (C.gates.take j_z).length := by
            rw [List.length_take_of_le (Nat.le_of_lt hj_z)]; exact hk_lt_jz
          rw [List.drop_eq_getElem_cons hk_tk, List.take_take, Nat.min_eq_left (Nat.le_of_lt hk_lt_jz),
            List.getElem_take] at h1
          simpa only [List.append_assoc, List.singleton_append] using h1.symm
        have hlt_pfx : n + k < (evalB2Gates (C.gates.take k ++ [C.gates[k]'hk])
            (padInput C.varCount x)).length := by
          rw [evalB2Gates_append, evalB2Gates_length, evalB2Gates_length, padInput_length, hvc,
            List.length_take_of_le (Nat.le_of_lt hk), List.length_singleton]; omega
        rw [hsp, evalB2Gates_append, evalB2Gates_prefix _ _ hlt_pfx, evalB2Gates_append]
        let pk := evalB2Gates (C.gates.take k) (padInput C.varCount x)
        have hpk_len : pk.length = n + k := by
          dsimp only [pk]; rw [evalB2Gates_length, padInput_length, hvc,
            List.length_take_of_le (Nat.le_of_lt hk)]
        change OracleCircuit.lookup (pk ++ [(C.gates[k]'hk).op.eval
          (OracleCircuit.lookup pk (C.gates[k]'hk).lhs)
          (OracleCircuit.lookup pk (C.gates[k]'hk).rhs)]) (n + k) = _
        rw [lookup_append_singleton_eq hpk_len]
        dsimp only [pk]
        rw [evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hkl),
          evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hkr),
          padInput_eq_self (hvc ▸ hxlen)]
      have hindep : ∀ x : Word, x.length = n →
          OracleCircuit.lookup (evalB2Gates (C.gates.take j_z) (padInput C.varCount x)) w_z =
          OracleCircuit.lookup (evalB2Gates (C.gates.take j_z)
            (padInput C.varCount (setBit x u (!(OracleCircuit.lookup x u))))) w_z := by
        intro x hxlen
        rw [heq, hlu_k x hxlen, hlu_k _ (by simp [hxlen]),
          lookup_setBit (hxlen.symm ▸ hkl) _, lookup_setBit (hxlen.symm ▸ hkr) _]
        simp [hul.symm, hur.symm]
      have hconst := oneVar_partner_const_if_indep (by omega) hz hwf hvc hred hu hcomp
        hz_lt hu_lt huz hj_z hreads_z huniq_z hindep
      let c_blk := if g.lhs = z then g.op.andFixRightVal else g.op.andFixLeftVal
      -- Contradict `lexMinU2For_no_sem_const` on gate k!
      obtain ⟨x, hxlen, hne_k⟩ := lexMinU2For_no_sem_const hmin hk (!c_blk)
      have h1 := hconst x hxlen
      dsimp only [w_z, g] at heq
      rw [heq, hlu_k x hxlen] at h1
      have hpk_l : OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount x))
          (C.gates[k]'hk).lhs = OracleCircuit.lookup x (C.gates[k]'hk).lhs := by
        rw [evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hkl),
          padInput_eq_self (hvc ▸ hxlen)]
      have hpk_r : OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount x))
          (C.gates[k]'hk).rhs = OracleCircuit.lookup x (C.gates[k]'hk).rhs := by
        rw [evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hkr),
          padInput_eq_self (hvc ▸ hxlen)]
      rw [hpk_l, hpk_r] at hne_k
      exact hne_k h1
    constructor
    · intro hl
      by_cases hgl : g.lhs = z
      · rw [hgl] at hl; omega
      · exact hw_ne_k (by
          dsimp only [w_z, g]; simp only [show (C.gates[j_z]'hj_z).lhs ≠ z from hgl, ↓reduceIte]; exact hl)
    · intro hr
      by_cases hgl : g.lhs = z
      · exact hw_ne_k (by
          dsimp only [w_z, g]; simp only [show (C.gates[j_z]'hj_z).lhs = z from hgl, ↓reduceIte]; exact hr)
      · have hgr : g.rhs = z := hreads_z.resolve_left hgl
        rw [hgr] at hr; omega

set_option maxHeartbeats 600000 in
/-- Helper: in Case `3A`, if `x` and `y` both have fanout `2` feeding ONLY `g₀` and `g₁`, and
`g₀` and `g₁` BOTH have fanout `1`, then their unique consumers `h₀` and `h₁` MUST be distinct
(by `InQ23` pigeonhole!). -/
theorem case3A_consumers_distinct {n : Nat} {s : Nat → Bool}
    (hn : 4 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hred : C.Reduced)
    (hcomp : ∀ z, z.length = n → C.eval z = symFn s z)
    (hne : 0 < C.gates.length)
    {j₁ jh : Nat} (hj₁ : j₁ < C.gates.length) (hj₁_pos : 0 < j₁) (hjh : jh < C.gates.length)
    (honly_xy : ∀ j (hj : j < C.gates.length), j ≠ 0 → j ≠ j₁ →
      (C.gates[j]'hj).lhs ≠ (C.gates[0]'hne).lhs ∧ (C.gates[j]'hj).rhs ≠ (C.gates[0]'hne).lhs ∧
      (C.gates[j]'hj).lhs ≠ (C.gates[0]'hne).rhs ∧ (C.gates[j]'hj).rhs ≠ (C.gates[0]'hne).rhs)
    (hg₁_pins : ((C.gates[j₁]'hj₁).lhs = (C.gates[0]'hne).lhs ∧ (C.gates[j₁]'hj₁).rhs = (C.gates[0]'hne).rhs) ∨
      ((C.gates[j₁]'hj₁).lhs = (C.gates[0]'hne).rhs ∧ (C.gates[j₁]'hj₁).rhs = (C.gates[0]'hne).lhs))
    (huniq_g0 : ∀ j (hj : j < C.gates.length), j ≠ jh →
      (C.gates[j]'hj).lhs ≠ n ∧ (C.gates[j]'hj).rhs ≠ n)
    (huniq_g1 : ∀ j (hj : j < C.gates.length), j ≠ jh →
      (C.gates[j]'hj).lhs ≠ n + j₁ ∧ (C.gates[j]'hj).rhs ≠ n + j₁)
    (hjh_reads : ((C.gates[jh]'hjh).lhs = n ∧ (C.gates[jh]'hjh).rhs = n + j₁) ∨
      ((C.gates[jh]'hjh).lhs = n + j₁ ∧ (C.gates[jh]'hjh).rhs = n)) :
    False := by
  let g₀ := C.gates[0]'hne
  let g₁ := C.gates[j₁]'hj₁
  let gh := C.gates[jh]'hjh
  have hxN : g₀.lhs < n := hvc ▸ (hwf.2 ⟨0, hne⟩).1
  have hyN : g₀.rhs < n := hvc ▸ (hwf.2 ⟨0, hne⟩).2
  have hxy_ne : g₀.lhs ≠ g₀.rhs := (hred 0 hne).2.1
  have hno_out_x := zwickSpectrum_no_out_input (by omega) hz hvc hcomp hxN
  have hno_out_y := zwickSpectrum_no_out_input (by omega) hz hvc hcomp hyN
  have hno_out_g0 := zwickSpectrum_no_out_two_var_gate (by omega) hz hwf hvc hcomp hne hxN hyN
  have hg1_lN : g₁.lhs < n := by rcases hg₁_pins with ⟨h, _⟩ | ⟨h, _⟩ <;> [rw [h]; rw [h]] <;> omega
  have hg1_rN : g₁.rhs < n := by rcases hg₁_pins with ⟨_, h⟩ | ⟨_, h⟩ <;> [rw [h]; rw [h]] <;> omega
  have hno_out_g1 := zwickSpectrum_no_out_two_var_gate (by omega) hz hwf hvc hcomp hj₁ hg1_lN hg1_rN
  -- Express gh's output as a function ONLY of (x, y) ∈ Bool × Bool!
  let valG0 : Bool → Bool → Bool := fun a b => g₀.op.eval a b
  let valG1 : Bool → Bool → Bool := fun a b =>
    if g₁.lhs = g₀.lhs then g₁.op.eval a b else g₁.op.eval b a
  let valH : Bool → Bool → Bool := fun a b =>
    if gh.lhs = n then gh.op.eval (valG0 a b) (valG1 a b)
    else gh.op.eval (valG1 a b) (valG0 a b)
  -- Order the two coordinates i < k (< n)
  let i := if g₀.lhs < g₀.rhs then g₀.lhs else g₀.rhs
  let k := if g₀.lhs < g₀.rhs then g₀.rhs else g₀.lhs
  have hik : i < k := by dsimp only [i, k]; split_ifs <;> omega
  have hkn : k < n := by dsimp only [k]; split_ifs <;> omega
  obtain ⟨p₁, p₂, p₃, hd12, hd13, hd23⟩ := zwickSpectrum_inQ23 (by omega) hz i k hik hkn
  -- Define valH' in terms of (i, k) values
  let valH' : Bool × Bool → Bool := fun p =>
    if g₀.lhs < g₀.rhs then valH p.1 p.2 else valH p.2 p.1
  -- Show if valH' p = valH' q, then for ALL z'' of length n - 2,
  -- restrict2 (symFn s) i k p.1 p.2 z'' = restrict2 (symFn s) i k q.1 q.2 z''!
  have hsame_valH : ∀ (p q : Bool × Bool), valH' p = valH' q →
      ∀ z'' : Word, z''.length = n - 2 →
        restrict2 (symFn s) i k p.1 p.2 z'' = restrict2 (symFn s) i k q.1 q.2 z'' := by
    intro p q hpq z'' hz''
    dsimp only [restrict2]
    let z₁ := insertBit (insertBit z'' i p.1) k p.2
    let z₂ := insertBit (insertBit z'' i q.1) k q.2
    have hl1 : (insertBit z'' i p.1).length = n - 1 := by
      rw [insertBit_length_le p.1 (by omega)]; omega
    have hl2 : (insertBit z'' i q.1).length = n - 1 := by
      rw [insertBit_length_le q.1 (by omega)]; omega
    have hz₁ : z₁.length = n := by
      dsimp only [z₁]; rw [insertBit_length_le p.2 (by omega)]; omega
    have hz₂ : z₂.length = n := by
      dsimp only [z₂]; rw [insertBit_length_le q.2 (by omega)]; omega
    rw [← hcomp z₁ hz₁, ← hcomp z₂ hz₂]
    -- Show every wire w ∉ {x, y, n, n + j₁} evaluates identically on z₁ and z₂!
    let bad : Nat → Prop := fun w => w = g₀.lhs ∨ w = g₀.rhs ∨ w = n ∨ w = n + j₁
    have hagree_in : ∀ w < n, ¬ bad w → OracleCircuit.lookup z₁ w = OracleCircuit.lookup z₂ w := by
      intro w hw hnb
      have hwi : w ≠ i := by dsimp only [i, bad] at *; split_ifs <;> tauto
      have hwk : w ≠ k := by dsimp only [k, bad] at *; split_ifs <;> tauto
      dsimp only [z₁, z₂]
      rw [lookup_insertBit_other p.2 (by omega) (by omega) hwk,
        lookup_insertBit_other q.2 (by omega) (by omega) hwk]
      let w' := if w < k then w else w - 1
      have hw'_lt : w' < n - 1 := by dsimp only [w']; split_ifs <;> omega
      have hw'_ne : w' ≠ i := by dsimp only [w']; split_ifs <;> omega
      rw [lookup_insertBit_other p.1 (by omega) (by omega) hw'_ne,
        lookup_insertBit_other q.1 (by omega) (by omega) hw'_ne]
    -- Lookups of x and y in z₁ and z₂
    have hlu_xy : ∀ (r : Bool × Bool),
        let zr := insertBit (insertBit z'' i r.1) k r.2
        OracleCircuit.lookup zr g₀.lhs = (if g₀.lhs < g₀.rhs then r.1 else r.2) ∧
        OracleCircuit.lookup zr g₀.rhs = (if g₀.lhs < g₀.rhs then r.2 else r.1) := by
      intro r
      have hlr : (insertBit z'' i r.1).length = n - 1 := by
        rw [insertBit_length_le r.1 (by omega)]; omega
      by_cases hlt : g₀.lhs < g₀.rhs
      · have hi_eq : i = g₀.lhs := by dsimp only [i]; simp [hlt]
        have hk_eq : k = g₀.rhs := by dsimp only [k]; simp [hlt]
        simp only [hlt, ↓reduceIte]
        constructor
        · rw [← hi_eq, lookup_insertBit_other r.2 (by omega) (by omega) (by omega)]
          simp only [hik, ↓reduceIte]
          exact lookup_insertBit_self r.1 (by omega)
        · rw [← hk_eq]; exact lookup_insertBit_self r.2 (by omega)
      · have hi_eq : i = g₀.rhs := by dsimp only [i]; simp [hlt]
        have hk_eq : k = g₀.lhs := by dsimp only [k]; simp [hlt]
        simp only [hlt, ↓reduceIte]
        constructor
        · rw [← hk_eq]; exact lookup_insertBit_self r.2 (by omega)
        · rw [← hi_eq, lookup_insertBit_other r.2 (by omega) (by omega) (by omega)]
          simp only [hik, ↓reduceIte]
          exact lookup_insertBit_self r.1 (by omega)
    -- Prove by induction over m ≤ C.gates.length that evalB2Gates (C.gates.take m) agrees on all w ∉ bad!
    have hstep : ∀ m ≤ C.gates.length,
        let v₁ := evalB2Gates (C.gates.take m) (padInput C.varCount z₁)
        let v₂ := evalB2Gates (C.gates.take m) (padInput C.varCount z₂)
        (∀ w < n + m, ¬ bad w → OracleCircuit.lookup v₁ w = OracleCircuit.lookup v₂ w) ∧
        (0 < m → OracleCircuit.lookup v₁ n = valG0 (if g₀.lhs < g₀.rhs then p.1 else p.2)
          (if g₀.lhs < g₀.rhs then p.2 else p.1) ∧
          OracleCircuit.lookup v₂ n = valG0 (if g₀.lhs < g₀.rhs then q.1 else q.2)
          (if g₀.lhs < g₀.rhs then q.2 else q.1)) ∧
        (j₁ < m → OracleCircuit.lookup v₁ (n + j₁) = valG1 (if g₀.lhs < g₀.rhs then p.1 else p.2)
          (if g₀.lhs < g₀.rhs then p.2 else p.1) ∧
          OracleCircuit.lookup v₂ (n + j₁) = valG1 (if g₀.lhs < g₀.rhs then q.1 else q.2)
          (if g₀.lhs < g₀.rhs then q.2 else q.1)) := by
      intro m
      induction m with
      | zero =>
          intro _
          refine ⟨?_, fun h => by omega, fun h => by omega⟩
          intro w hw hnb
          dsimp only [List.take_zero, evalB2Gates]
          rw [padInput_eq_self (hvc ▸ hz₁), padInput_eq_self (hvc ▸ hz₂)]
          exact hagree_in w (by omega) hnb
      | succ t ih =>
          intro ht
          have ht_lt : t < C.gates.length := by omega
          rcases ih (by omega) with ⟨hag, hg0_eq, hg1_eq⟩
          have htk_succ : C.gates.take (t + 1) = C.gates.take t ++ [C.gates[t]'ht_lt] :=
            List.take_succ_eq_append_getElem ht_lt
          let prev₁ := evalB2Gates (C.gates.take t) (padInput C.varCount z₁)
          let prev₂ := evalB2Gates (C.gates.take t) (padInput C.varCount z₂)
          have hp1_len : prev₁.length = n + t := by
            dsimp only [prev₁]; rw [evalB2Gates_length, padInput_length, hvc,
              List.length_take_of_le (Nat.le_of_lt ht_lt)]
          have hp2_len : prev₂.length = n + t := by
            dsimp only [prev₂]; rw [evalB2Gates_length, padInput_length, hvc,
              List.length_take_of_le (Nat.le_of_lt ht_lt)]
          let gt := C.gates[t]'ht_lt
          let bt₁ := gt.op.eval (OracleCircuit.lookup prev₁ gt.lhs) (OracleCircuit.lookup prev₁ gt.rhs)
          let bt₂ := gt.op.eval (OracleCircuit.lookup prev₂ gt.lhs) (OracleCircuit.lookup prev₂ gt.rhs)
          have hev1 : evalB2Gates (C.gates.take (t + 1)) (padInput C.varCount z₁) = prev₁ ++ [bt₁] := by
            rw [htk_succ, evalB2Gates_append]; rfl
          have hev2 : evalB2Gates (C.gates.take (t + 1)) (padInput C.varCount z₂) = prev₂ ++ [bt₂] := by
            rw [htk_succ, evalB2Gates_append]; rfl
          have hprev_in : ∀ (r : Bool × Bool) (hrlen : (insertBit (insertBit z'' i r.1) k r.2).length = n)
              (pin : Nat), pin < n →
              OracleCircuit.lookup (evalB2Gates (C.gates.take t)
                (padInput C.varCount (insertBit (insertBit z'' i r.1) k r.2))) pin =
              OracleCircuit.lookup (insertBit (insertBit z'' i r.1) k r.2) pin := by
            intro r hrlen pin hpin
            rw [evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hpin),
              padInput_eq_self (hvc ▸ hrlen)]
          refine ⟨?_, ?_, ?_⟩
          · intro w hw hnb
            rw [hev1, hev2]
            by_cases hlast : w = n + t
            · subst hlast
              rw [lookup_append_singleton_eq hp1_len, lookup_append_singleton_eq hp2_len]
              have ht_ne0 : t ≠ 0 := fun h => hnb (by right; right; left; omega)
              have ht_nej1 : t ≠ j₁ := fun h => hnb (by right; right; right; omega)
              by_cases ht_jh : t = jh
              · -- Gate jh computes valH' p = valH' q!
                have hj1_lt_t : j₁ < t := by
                  rcases hwf.2 ⟨jh, hjh⟩ with ⟨hwl, hwr⟩
                  dsimp only at hwl hwr
                  rw [hvc] at hwl hwr
                  rcases hjh_reads with ⟨_, h⟩ | ⟨h, _⟩
                  · rw [h] at hwr; omega
                  · rw [h] at hwl; omega
                rcases hg0_eq (by omega) with ⟨h01, h02⟩
                rcases hg1_eq hj1_lt_t with ⟨h11, h12⟩
                have hgt_eq : gt = gh := by dsimp only [gt, gh]; congr 1
                dsimp only [bt₁, bt₂]
                rw [hgt_eq]
                rcases hjh_reads with ⟨hlh, hrh⟩ | ⟨hlh, hrh⟩
                · rw [hlh, hrh, h01, h02, h11, h12]
                  have hv1 : gh.op.eval (valG0 (if g₀.lhs < g₀.rhs then p.1 else p.2)
                      (if g₀.lhs < g₀.rhs then p.2 else p.1))
                      (valG1 (if g₀.lhs < g₀.rhs then p.1 else p.2)
                      (if g₀.lhs < g₀.rhs then p.2 else p.1)) = valH' p := by
                    dsimp only [valH', valH, gh]; simp only [hlh, ↓reduceIte]; split_ifs <;> rfl
                  have hv2 : gh.op.eval (valG0 (if g₀.lhs < g₀.rhs then q.1 else q.2)
                      (if g₀.lhs < g₀.rhs then q.2 else q.1))
                      (valG1 (if g₀.lhs < g₀.rhs then q.1 else q.2)
                      (if g₀.lhs < g₀.rhs then q.2 else q.1)) = valH' q := by
                    dsimp only [valH', valH, gh]; simp only [hlh, ↓reduceIte]; split_ifs <;> rfl
                  rw [hv1, hv2, hpq]
                · have hne_h : gh.lhs ≠ n := by rw [hlh]; omega
                  rw [hlh, hrh, h01, h02, h11, h12]
                  have hv1 : gh.op.eval (valG1 (if g₀.lhs < g₀.rhs then p.1 else p.2)
                      (if g₀.lhs < g₀.rhs then p.2 else p.1))
                      (valG0 (if g₀.lhs < g₀.rhs then p.1 else p.2)
                      (if g₀.lhs < g₀.rhs then p.2 else p.1)) = valH' p := by
                    dsimp only [valH', valH]; simp only [hne_h, ↓reduceIte]; split_ifs <;> rfl
                  have hv2 : gh.op.eval (valG1 (if g₀.lhs < g₀.rhs then q.1 else q.2)
                      (if g₀.lhs < g₀.rhs then q.2 else q.1))
                      (valG0 (if g₀.lhs < g₀.rhs then q.1 else q.2)
                      (if g₀.lhs < g₀.rhs then q.2 else q.1)) = valH' q := by
                    dsimp only [valH', valH]; simp only [hne_h, ↓reduceIte]; split_ifs <;> rfl
                  rw [hv1, hv2, hpq]
              · -- Gate t ∉ {0, j₁, jh} reads NO bad wire -> bt₁ = bt₂ by IH!
                have hgt_wf := hwf.2 ⟨t, ht_lt⟩
                have hxy := honly_xy t ht_lt ht_ne0 ht_nej1
                have hg0 := huniq_g0 t ht_lt ht_jh
                have hg1 := huniq_g1 t ht_lt ht_jh
                have hnb_l : ¬ bad gt.lhs := by
                  rintro (h | h | h | h)
                  · exact hxy.1 h
                  · exact hxy.2.2.1 h
                  · exact hg0.1 h
                  · exact hg1.1 h
                have hnb_r : ¬ bad gt.rhs := by
                  rintro (h | h | h | h)
                  · exact hxy.2.1 h
                  · exact hxy.2.2.2 h
                  · exact hg0.2 h
                  · exact hg1.2 h
                dsimp only [bt₁, bt₂]
                rw [hag gt.lhs (hvc ▸ hgt_wf.1) hnb_l, hag gt.rhs (hvc ▸ hgt_wf.2) hnb_r]
            · have hlt : w < n + t := by omega
              rw [lookup_append_left_lt (by omega), lookup_append_left_lt (by omega)]
              exact hag w hlt hnb
          · intro _
            rw [hev1, hev2]
            cases t with
            | zero =>
                have hp1_n : prev₁.length = n := by omega
                have hp2_n : prev₂.length = n := by omega
                rw [lookup_append_singleton_eq hp1_n, lookup_append_singleton_eq hp2_n]
                dsimp only [bt₁, bt₂, gt, valG0]
                have hp1_l := hprev_in p hz₁ g₀.lhs hxN
                have hp1_r := hprev_in p hz₁ g₀.rhs hyN
                have hp2_l := hprev_in q hz₂ g₀.lhs hxN
                have hp2_r := hprev_in q hz₂ g₀.rhs hyN
                exact ⟨by rw [hp1_l, hp1_r, (hlu_xy p).1, (hlu_xy p).2],
                       by rw [hp2_l, hp2_r, (hlu_xy q).1, (hlu_xy q).2]⟩
            | succ t' =>
                rw [lookup_append_left_lt (by omega), lookup_append_left_lt (by omega)]
                exact hg0_eq (Nat.zero_lt_succ t')
          · intro hj1_lt
            rw [hev1, hev2]
            by_cases ht_eq : t = j₁
            · subst ht_eq
              rw [lookup_append_singleton_eq hp1_len, lookup_append_singleton_eq hp2_len]
              dsimp only [bt₁, bt₂, gt, valG1]
              have hp1_l := hprev_in p hz₁ g₁.lhs hg1_lN
              have hp1_r := hprev_in p hz₁ g₁.rhs hg1_rN
              have hp2_l := hprev_in q hz₂ g₁.lhs hg1_lN
              have hp2_r := hprev_in q hz₂ g₁.rhs hg1_rN
              dsimp only [g₁] at hp1_l hp1_r hp2_l hp2_r
              rcases hg₁_pins with ⟨hl1, hr1⟩ | ⟨hl1, hr1⟩
              · have hcond : g₁.lhs = g₀.lhs := hl1
                simp only [hcond, ↓reduceIte]
                rw [hp1_l, hp1_r, hp2_l, hp2_r, hl1, hr1,
                  (hlu_xy p).1, (hlu_xy p).2, (hlu_xy q).1, (hlu_xy q).2]
                exact ⟨rfl, rfl⟩
              · have hne1 : g₁.lhs ≠ g₀.lhs := by rw [hl1]; exact hxy_ne.symm
                simp only [hne1, ↓reduceIte]
                rw [hp1_l, hp1_r, hp2_l, hp2_r, hl1, hr1,
                  (hlu_xy p).1, (hlu_xy p).2, (hlu_xy q).1, (hlu_xy q).2]
                exact ⟨rfl, rfl⟩
            · rw [lookup_append_left_lt (by omega), lookup_append_left_lt (by omega)]
              exact hg1_eq (by omega)
    have hfull := (hstep C.gates.length (Nat.le_refl _)).1
    rw [List.take_length] at hfull
    dsimp only [B2Circuit.eval]
    cases ho : C.out with
    | const c => rfl
    | wire idx neg =>
        dsimp only [B2Out.eval]
        have hidx_lt : idx < n + C.gates.length := by
          have hco := hwf.1; rw [ho, hvc] at hco; exact of_decide_eq_true hco
        have hnb : ¬ bad idx := by
          rintro (rfl | rfl | rfl | rfl)
          · exact hno_out_x neg ho
          · exact hno_out_y neg ho
          · exact hno_out_g0 neg ho
          · exact hno_out_g1 neg ho
        rw [hfull idx hidx_lt hnb]
  -- Pigeonhole on valH' p₁, valH' p₂, valH' p₃ ∈ Bool!
  cases h1 : valH' p₁ <;> cases h2 : valH' p₂ <;> cases h3 : valH' p₃
  · rcases hd12 with ⟨z'', hz'', hne'⟩; exact hne' (hsame_valH p₁ p₂ (h1.trans h2.symm) z'' hz'')
  · rcases hd12 with ⟨z'', hz'', hne'⟩; exact hne' (hsame_valH p₁ p₂ (h1.trans h2.symm) z'' hz'')
  · rcases hd13 with ⟨z'', hz'', hne'⟩; exact hne' (hsame_valH p₁ p₃ (h1.trans h3.symm) z'' hz'')
  · rcases hd23 with ⟨z'', hz'', hne'⟩; exact hne' (hsame_valH p₂ p₃ (h2.trans h3.symm) z'' hz'')
  · rcases hd23 with ⟨z'', hz'', hne'⟩; exact hne' (hsame_valH p₂ p₃ (h2.trans h3.symm) z'' hz'')
  · rcases hd13 with ⟨z'', hz'', hne'⟩; exact hne' (hsame_valH p₁ p₃ (h1.trans h3.symm) z'' hz'')
  · rcases hd12 with ⟨z'', hz'', hne'⟩; exact hne' (hsame_valH p₁ p₂ (h1.trans h2.symm) z'' hz'')
  · rcases hd12 with ⟨z'', hz'', hne'⟩; exact hne' (hsame_valH p₁ p₂ (h1.trans h2.symm) z'' hz'')

/-- Helper: shifting a wire `a ≠ n + k` (with `a ≠ x`) down past `x < n` (`2 ≤ n`) never lands
on `n - 1 + k`. -/
private theorem shiftDown_ne_add {a x n k : Nat} (h2 : 2 ≤ n) (hx : x < n)
    (_hax : a ≠ x) (ha : a ≠ n + k) :
    (if a < x then a else a - 1) ≠ n - 1 + k := by
  split_ifs <;> omega

/-- Helper: shifting a wire `a ≠ v` (with `a ≠ x`, `v ≠ x`) down past `x` never lands on
`shiftDown x v`. -/
private theorem shiftDown_ne_of_ne {a v x : Nat} (hax : a ≠ x) (hvx : v ≠ x) (hav : a ≠ v) :
    (if a < x then a else a - 1) ≠ shiftDown x v := by
  dsimp only [shiftDown]; split_ifs <;> omega

/-- Helper: double-shifting a wire `a ∉ {x, y}` whose first shift is `≠ n - 1 + 0`
never lands on `shiftDown x y`. -/
private theorem double_shift_ne_y' {a x y n : Nat}
    (h2 : 2 ≤ n) (hx : x < n) (hy : y < n) (hxy : x ≠ y)
    (hax : a ≠ x) (hay : a ≠ y)
    (han : (if a < x then a else a - 1) ≠ n - 1 + 0) :
    (if (if a < x then a else a - 1) < n - 1 + 0
      then (if a < x then a else a - 1)
      else (if a < x then a else a - 1) - 1) ≠ shiftDown x y := by
  dsimp only [shiftDown]; split_ifs at han ⊢ <;> omega

/-- Helper: triple-shifting a wire `a ∉ {x, y, n + j₁}` whose first shift is `≠ n - 1 + 0`
never lands on `shiftDown x y`. -/
private theorem triple_shift_ne_y' {a x y n j₁ : Nat}
    (h2 : 2 ≤ n) (hx : x < n) (hy : y < n) (hxy : x ≠ y) (hj1 : 0 < j₁)
    (hax : a ≠ x) (hay : a ≠ y)
    (han : (if a < x then a else a - 1) ≠ n - 1 + 0) (hag1 : a ≠ n + j₁) :
    let a1 := if a < x then a else a - 1
    let a2 := if a1 < n - 1 + 0 then a1 else a1 - 1
    (if a2 = n - 1 + (j₁ - 1) then shiftDown x y
      else if a2 < n - 1 + (j₁ - 1) then a2 else a2 - 1) ≠ shiftDown x y := by
  dsimp only [shiftDown]; split_ifs at han ⊢ <;> omega

/-- Helper: double-shifting a wire `a ∉ {x, n + j₁}` after removing gate `0`
never lands on `(n - 1) + (j₁ - 1)`. -/
private theorem double_shift_ne_g1 {a x n j₁ : Nat}
    (h2 : 2 ≤ n) (hx : x < n) (hj1 : 0 < j₁) (_hax : a ≠ x) (hag1 : a ≠ n + j₁) :
    (if (if a < x then a else a - 1) < n - 1 + 0
      then (if a < x then a else a - 1)
      else (if a < x then a else a - 1) - 1) ≠ n - 1 + (j₁ - 1) := by
  split_ifs <;> omega

/-- Helper: if a non-degenerate gate `g` not reading `v < k` becomes degenerate under
`substWireInGate k (.const c) g`, its `toOut` is never `.wire v neg`. -/
private theorem substWireInGate_const_toOut_ne_of_nondeg {k v : Nat} {c : Bool} {g : B2Gate}
    (hvk : v < k) (hlv : g.lhs ≠ v) (hrv : g.rhs ≠ v) (hnd : g.op.isDegenerate = false)
    (hdg' : (substWireInGate k (.const c) g).op.isDegenerate = true) (neg : Bool) :
    (substWireInGate k (.const c) g).toOut ≠ .wire v neg := by
  dsimp only [substWireInGate] at hdg' ⊢
  by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k
  · simp only [hl, hr, and_self, ↓reduceIte]
    intro h; dsimp only [B2Gate.toOut] at h
    have hc : (B2Op.constOp (g.op.eval c c)).isConst = true := by cases g.op.eval c c <;> decide
    rw [hc] at h; simp at h
  · simp only [hl, hr, and_false, ↓reduceIte]
    intro h; dsimp only [B2Gate.toOut] at h
    cases hc : (g.op.fixLeft c).isConst with
    | true => rw [hc] at h; simp at h
    | false =>
        have hdl := fixLeft_dependsOnlyLeft_false hc
        rw [hc, hdl] at h; simp at h
        have hsh : (if g.rhs < k then g.rhs else g.rhs - 1) ≠ v := by split_ifs <;> omega
        exact hsh h.1
  · simp only [hl, hr, false_and, ↓reduceIte]
    intro h; dsimp only [B2Gate.toOut] at h
    cases hc : (g.op.fixRight c).isConst with
    | true => rw [hc] at h; simp at h
    | false =>
        have hdl := fixRight_dependsOnlyLeft_true hc
        rw [hc, hdl] at h; simp at h
        have hsh : (if g.lhs < k then g.lhs else g.lhs - 1) ≠ v := by split_ifs <;> omega
        exact hsh h.1
  · simp only [hl, hr, false_and, ↓reduceIte] at hdg'
    exact absurd (hnd.symm.trans hdg') Bool.false_ne_true


/-- Helper: shifting the dummy wire `if x = 0 then 1 else 0` down past `x` never equals `n - 1`
for `n ≥ 4`. -/
private theorem shiftDown_dummy_ne_pred {x n : Nat} (hn : 4 ≤ n) :
    (if (if x = 0 then 1 else 0) < x then (if x = 0 then 1 else 0)
      else (if x = 0 then 1 else 0) - 1) ≠ n - 1 := by
  by_cases hx0 : x = 0
  · simp only [hx0, ↓reduceIte]; split_ifs <;> omega
  · simp only [hx0, ↓reduceIte]; split_ifs <;> omega

/-- Helper: `shiftDown x y < n - 1 + 0` when `x, y < n` and `x ≠ y`. -/
private theorem shiftDown_lt_pred_add0 {x y n : Nat} (hx : x < n) (hy : y < n) (hxy : x ≠ y) :
    shiftDown x y < n - 1 + 0 := by
  dsimp only [shiftDown]; split_ifs <;> omega

/-- Helper: `shiftDown x (if x = 0 then 1 else 0) < n - 1 + 0` for `n ≥ 4`. -/
private theorem shiftDown_dummy_lt_pred_add0 {x n : Nat} (hn : 4 ≤ n) :
    shiftDown x (if x = 0 then 1 else 0) < n - 1 + 0 := by
  dsimp only [shiftDown]
  by_cases hx0 : x = 0
  · simp only [hx0, ↓reduceIte]; split_ifs <;> omega
  · simp only [hx0, ↓reduceIte]; split_ifs <;> omega

/-- Helper: if `(if a < x then a else a - 1) = n - 1` with `2 ≤ n` and `x < n`, then `a = n`. -/
private theorem eq_n_of_shiftDown_eq_pred {a x n : Nat} (h2 : 2 ≤ n) (hx : x < n)
    (h : (if a < x then a else a - 1) = n - 1) : a = n := by
  split_ifs at h <;> omega

/-- Helper: if `v < b`, `a ≠ b`, and `a ≠ v`, then `(if a < b then a else a - 1) ≠ v`. -/
private theorem shiftDown_ne_of_lt_bound {a v b : Nat} (hv : v < b) (hab : a ≠ b) (hav : a ≠ v) :
    (if a < b then a else a - 1) ≠ v := by
  split_ifs <;> omega

/-- Helper: if `v < b`, `a ≠ b`, and `(if a < b then a else a - 1) = v`, then `a = v`. -/
private theorem eq_of_shiftDown_eq_lt {a v b : Nat} (hv : v < b) (hab : a ≠ b)
    (h : (if a < b then a else a - 1) = v) : a = v := by
  split_ifs at h <;> omega

/-- Helper: recovering `a = n + j₁` from its double shift equaling `n - 1 + (j₁ - 1)`. -/
private theorem eq_n_add_of_double_shift {a x n j₁ : Nat} (h2 : 2 ≤ n) (hx : x < n)
    (hj1 : 0 < j₁) (_h1 : (if a < x then a else a - 1) ≠ n - 1 + 0)
    (h2' : (if (if a < x then a else a - 1) < n - 1 + 0
      then (if a < x then a else a - 1)
      else (if a < x then a else a - 1) - 1) = n - 1 + (j₁ - 1)) :
    a = n + j₁ := by
  split_ifs at h2' <;> omega

set_option maxHeartbeats 800000 in
/-- Helper: `d(y) ≥ 3` subcase of Zwick's `4`-elimination step. -/
private theorem zwick_elim_case_y_ge3 {n : Nat} {s : Nat → Bool}
    (hn : 4 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (hmin : LexMinU2For n (symFn s) C) (hne : 0 < C.gates.length)
    (hfan_y3 : 3 ≤ gateRefCount C (C.gates[0]'hne).rhs) :
    ∃ (s' : Nat → Bool) (C_next : B2Circuit),
      ZwickSpectrum (n - 1) s' ∧ ValidU2For (n - 1) (symFn s') C_next ∧
      zwickPotential C_next + 4 ≤ zwickPotential C := by
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinU2For_reduced hmin
  let g₀ := C.gates[0]'hne
  let x := g₀.lhs
  let y := g₀.rhs
  have hfan_y3' : 3 ≤ gateRefCount C y := hfan_y3
  have hxN : x < n := hvc ▸ (hwf.2 ⟨0, hne⟩).1
  have hyN : y < n := hvc ▸ (hwf.2 ⟨0, hne⟩).2
  have hxy_ne : x ≠ y := (hred 0 hne).2.1
  have hand₀ := b2Op_isAndType_of_isU2_not_deg (hu g₀ (List.getElem_mem hne)) (hred 0 hne).1
  have hnotri := lexMin_topGate_no_triangle (by omega) hz hmin hne
  have hno_out_all : ∀ v < n, ∀ neg, C.out ≠ .wire v neg :=
    fun v hv => zwickSpectrum_no_out_input (by omega) hz hvc hcomp hv
  have hno_out_g0 := zwickSpectrum_no_out_two_var_gate (by omega) hz hwf hvc hcomp hne hxN hyN
  have hun0 : 0 < wireUses C n := by have h := (hred 0 hne).2.2; rwa [hvc, Nat.add_zero] at h
  let b_y := g₀.op.andFixRightVal
  let c₀y := g₀.op.eval false b_y
  let s_y := if b_y then shiftSpectrum s else s
  let D₁ := C.restrictVar y b_y
  have hvcD1 : D₁.varCount = n - 1 := by rw [restrictVar_varCount_eq (by omega), hvc]
  have hwfD1 : D₁.WellFormed := C.restrictVar_wellFormed hwf (hvc ▸ hyN) b_y
  have huD1 : D₁.EveryNonDegenerateIsU2 :=
    C.restrictVar_everyNonDeg_isU2 (C.isU2_implies_everyNonDeg hu) y b_y
  have hcompD1 : ∀ z', z'.length = n - 1 → D₁.eval z' = symFn s_y z' := by
    intro z' hz'len
    rw [C.restrictVar_eval hwf (hvc ▸ hyN) b_y (by rw [hvc]; exact hz'len),
      hcomp _ (insertBit_length hz'len hyN), symFn_insertBit s z' y b_y (by omega)]
    dsimp only [s_y]; cases b_y <;> rfl
  have hndD1 : D₁.nonDegenerateCount + gateRefCount C y ≤ C.size :=
    C.restrictVar_nonDegenerateCount_le (hvc ▸ hyN) (by omega) b_y
  have hlenD1 : D₁.gates.length = C.gates.length := restrictVar_gates_length (by omega) y b_y
  have h0_ltD1 : 0 < D₁.gates.length := hlenD1.symm ▸ hne
  have hD1_g0 : D₁.gates[0]'h0_ltD1 =
      ⟨g₀.op.fixRight b_y, shiftDown y x, shiftDown y (if y = 0 then 1 else 0)⟩ := by
    rw [restrictVar_getElem_eq (by omega) y b_y hne]; dsimp only
    have h1 : (C.gates[0]'hne).lhs ≠ y := hxy_ne
    have h2 : (C.gates[0]'hne).rhs = y := rfl
    simp only [h1, h2, false_and, ↓reduceIte]; rfl
  have hD1_g0_deg : (D₁.gates[0]'h0_ltD1).op.isDegenerate = true := by
    rw [hD1_g0]; exact B2Op.fixRight_isDegenerate _ _
  have hrep0y_eval : ∀ z, z.length = D₁.varCount →
      (B2Out.const c₀y).eval (evalB2Gates (D₁.gates.take 0) (padInput D₁.varCount z)) =
      (D₁.gates[0]'h0_ltD1).op.eval
        (OracleCircuit.lookup (evalB2Gates (D₁.gates.take 0) (padInput D₁.varCount z))
          (D₁.gates[0]'h0_ltD1).lhs)
        (OracleCircuit.lookup (evalB2Gates (D₁.gates.take 0) (padInput D₁.varCount z))
          (D₁.gates[0]'h0_ltD1).rhs) := by
    intro z _
    rw [hD1_g0]; dsimp only [B2Out.eval]; rw [B2Op.eval_fixRight]
    exact (B2Op.andFixRight_spec hand₀ _).symm
  let D₂ := D₁.removeGate 0 (.const c₀y)
  have hwfD2 : D₂.WellFormed := D₁.removeGate_wellFormed hwfD1 h0_ltD1 rfl
  have hvcD2 : D₂.varCount = n - 1 := hvcD1
  have huD2 : D₂.EveryNonDegenerateIsU2 := D₁.removeGate_everyNonDeg_isU2 huD1 h0_ltD1 (.const c₀y)
  have hcompD2 : ∀ z', z'.length = n - 1 → D₂.eval z' = symFn s_y z' := fun z' hz'len => by
    rw [D₁.removeGate_eval hwfD1 h0_ltD1 rfl hrep0y_eval z' (hvcD1 ▸ hz'len)]
    exact hcompD1 z' hz'len
  obtain ⟨jh, hjh, hreads_n⟩ := exists_consumer_gate_of_wireUses_pos hun0 hno_out_g0
  have hjh_pos : 0 < jh := by
    by_contra h0; have hjh0 : jh = 0 := by omega
    subst hjh0; dsimp only [g₀, x, y] at hxN hyN; rcases hreads_n with h | h <;> omega
  have hjh_ne_y : (C.gates[jh]'hjh).lhs ≠ y ∧ (C.gates[jh]'hjh).rhs ≠ y := by
    constructor <;> intro h <;> exact hnotri jh hjh ⟨hreads_n, by simp [g₀, y, h]⟩
  have hjh_ltD1 : jh < D₁.gates.length := hlenD1.symm ▸ hjh
  have hD1_gjh_nd : (D₁.gates[jh]'hjh_ltD1).op.isDegenerate = false := by
    rw [restrictVar_getElem_eq (by omega) y b_y hjh]; dsimp only
    simp only [hjh_ne_y.1, hjh_ne_y.2, false_and, ↓reduceIte]; exact (hred jh hjh).1
  have hD1_gjh_reads : (D₁.gates[jh]'hjh_ltD1).lhs = D₁.varCount + 0 ∨
      (D₁.gates[jh]'hjh_ltD1).rhs = D₁.varCount + 0 := by
    rw [restrictVar_getElem_eq (by omega) y b_y hjh, hvcD1, Nat.add_zero]; dsimp only
    simp only [hjh_ne_y.1, hjh_ne_y.2, false_and, ↓reduceIte]
    have hnot : ¬ (n < y) := by omega
    rcases hreads_n with h | h <;> [left; right] <;> rw [h] <;> simp [hnot]
  have hndD2 : D₂.nonDegenerateCount + 1 ≤ D₁.nonDegenerateCount := by
    have h := D₁.nonDegenerateCount_removeGate_const_reads h0_ltD1 hjh_pos hjh_ltD1 c₀y
      hD1_gjh_nd hD1_gjh_reads
    simp only [hD1_g0_deg, ↓reduceIte, Nat.add_zero] at h; exact h
  have hzy_spec : ZwickSpectrum (n - 1) s_y := by
    dsimp only [s_y]; split_ifs
    · exact zwickSpectrum_restrict_true hz
    · exact zwickSpectrum_restrict_false hz
  let D₂s := D₂.simplify
  have hvalid_y : ValidU2For (n - 1) (symFn s_y) D₂s :=
    ⟨D₂.simplify_wellFormed hwfD2, D₂.simplify_varCount.trans hvcD2, D₂.simplify_isU2 huD2,
     fun z' hz'len => by rw [D₂.simplify_eval hwfD2 (hvcD2 ▸ hz'len)]; exact hcompD2 z' hz'len⟩
  refine ⟨s_y, D₂s, hzy_spec, hvalid_y, ?_⟩
  by_cases h1v : hasOneVar C = 1
  · obtain ⟨z, hz_lt, hz_le1⟩ := (hasOneVar_eq_one_iff C).mp h1v
    have hz_n : z < n := hvc ▸ hz_lt
    have hzy : z ≠ y := fun h => by rw [h] at hz_le1; omega
    obtain ⟨j_z, hj_z, _, huniq_z, hno_in_z, hno_2v_z⟩ :=
      lexMin_oneVar_disjoint_from_twoVar_gate hn hz hmin hz_n hz_le1
    have hclean_z_D1 : CleanOneVar D₁ (shiftDown y z) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hvcD1]; dsimp only [shiftDown]; split_ifs <;> omega
      · intro neg h
        rw [restrictVar_out_eq (by omega)] at h
        cases ho : C.out with
        | const c => rw [ho] at h; cases h
        | wire idx sgn =>
            rw [ho] at h
            by_cases hiy : idx = y
            · simp only [hiy, ↓reduceIte] at h; cases h
            · simp only [hiy, ↓reduceIte, B2Out.wire.injEq] at h
              have hiz : idx ≠ z := fun heq => hno_out_all z hz_n sgn (by rw [ho, heq])
              have hsh_ne : (if idx < y then idx else idx - 1) ≠ shiftDown y z := by
                dsimp only [shiftDown]; split_ifs <;> omega
              exact hsh_ne h.1
      · have h1 := ndGateRefCount_restrictVar_le (by omega : 2 ≤ C.varCount) hzy b_y
        have h2 : (C.gates.filter fun g => !g.op.isDegenerate &&
            decide ((g.lhs = z ∨ g.rhs = z) ∧ g.lhs ≠ y ∧ g.rhs ≠ y)).length ≤
            gateRefCount C z := by
          dsimp only [gateRefCount]
          induction C.gates with
          | nil => simp
          | cons g rest ih =>
              simp only [List.filter_cons]
              by_cases hr : g.lhs = z ∨ g.rhs = z
              · simp only [decide_eq_true hr, ↓reduceIte, List.length_cons]
                split_ifs <;> (try simp only [List.length_cons]) <;> omega
              · have hf : (!g.op.isDegenerate &&
                    decide ((g.lhs = z ∨ g.rhs = z) ∧ g.lhs ≠ y ∧ g.rhs ≠ y)) = false := by
                  cases g.op.isDegenerate <;> simp [hr]
                simp only [hf, decide_eq_false hr, Bool.false_eq_true, ↓reduceIte]
                exact ih
        have h1' : ndGateRefCount D₁ (shiftDown y z) ≤
            (C.gates.filter fun g => !g.op.isDegenerate &&
              decide ((g.lhs = z ∨ g.rhs = z) ∧ g.lhs ≠ y ∧ g.rhs ≠ y)).length := h1
        omega
      · apply restrictVar_deg_toOut_ne (by omega) hred hzy b_y
        intro j hj
        constructor
        · rintro ⟨hly, hrz⟩
          by_cases hjz : j = j_z
          · subst hjz; exact absurd hly (hno_in_z y hyN hzy.symm).1
          · exact absurd hrz (huniq_z j hj hjz).2
        · rintro ⟨hry, hlz⟩
          by_cases hjz : j = j_z
          · subst hjz; exact absurd hry (hno_in_z y hyN hzy.symm).2
          · exact absurd hlz (huniq_z j hj hjz).1
    have hclean_z_D2 : CleanOneVar D₂ (shiftDown y z) := by
      apply cleanOneVar_removeGate_zero_const h0_ltD1 hclean_z_D1 c₀y
      intro j hj₁ hj_pos hreads_vc
      have hj : j < C.gates.length := by rw [← hlenD1]; exact hj₁
      rw [restrictVar_getElem_eq (by omega) y b_y hj] at hreads_vc ⊢
      dsimp only at hreads_vc ⊢
      have hj_ne_jz : j ≠ j_z := by
        intro heq
        have hge : C.gates[j]'hj = C.gates[j_z]'hj_z := by congr 1
        have hnz_y := hno_in_z y hyN hzy.symm
        have hnz_g0 := hno_2v_z 0 hne hxN hyN
        rw [Nat.add_zero] at hnz_g0
        have hny_j : (C.gates[j]'hj).lhs ≠ y ∧ (C.gates[j]'hj).rhs ≠ y := by
          rw [hge]; exact hnz_y
        have hng0_j : (C.gates[j]'hj).lhs ≠ n ∧ (C.gates[j]'hj).rhs ≠ n := by
          rw [hge]; exact hnz_g0
        simp only [hny_j.1, hny_j.2, false_and, ↓reduceIte, hvcD1] at hreads_vc
        rcases hreads_vc with h | h
        · exact shiftDown_ne_add (k := 0) (by omega) hyN hny_j.1 (by omega) h
        · exact shiftDown_ne_add (k := 0) (by omega) hyN hny_j.2 (by omega) h
      have hnot_z := huniq_z j hj hj_ne_jz
      have hnot_y : (C.gates[j]'hj).lhs ≠ y ∧ (C.gates[j]'hj).rhs ≠ y := by
        have hsh_dummy_ne : (if (if y = 0 then 1 else 0) < y then (if y = 0 then 1 else 0)
            else (if y = 0 then 1 else 0) - 1) ≠ n - 1 := by split_ifs <;> omega
        constructor
        · intro hly
          by_cases hry : (C.gates[j]'hj).rhs = y
          · simp only [hly, hry, and_self, ↓reduceIte, hvcD1] at hreads_vc
            rcases hreads_vc with h | h <;> exact hsh_dummy_ne h
          · simp only [hly, hry, and_false, ↓reduceIte, hvcD1] at hreads_vc
            rcases hreads_vc with h | h
            · exact hsh_dummy_ne h
            · have hrn : (C.gates[j]'hj).rhs = n := by split_ifs at h <;> omega
              exact hnotri j hj ⟨Or.inr hrn, Or.inr (Or.inr (Or.inl hly))⟩
        · intro hry
          by_cases hly : (C.gates[j]'hj).lhs = y
          · simp only [hly, hry, and_self, ↓reduceIte, hvcD1] at hreads_vc
            rcases hreads_vc with h | h <;> exact hsh_dummy_ne h
          · simp only [hly, hry, false_and, ↓reduceIte, hvcD1] at hreads_vc
            rcases hreads_vc with h | h
            · have hln : (C.gates[j]'hj).lhs = n := by split_ifs at h <;> omega
              exact hnotri j hj ⟨Or.inl hln, Or.inr (Or.inr (Or.inr hry))⟩
            · exact hsh_dummy_ne h
      simp only [hnot_y.1, hnot_y.2, false_and, ↓reduceIte]
      constructor <;> (dsimp only [shiftDown]; split_ifs <;> omega)
    have h1 : zwickPotential D₂s ≤ D₂.nonDegenerateCount - 1 :=
      simplify_cleanOneVar_bound _ D₂ (Nat.le_refl _) hwfD2 (shiftDown y z) hclean_z_D2
    dsimp only [zwickPotential] at h1 ⊢; rw [h1v]
    have hnd_pos : 1 ≤ D₂.nonDegenerateCount := by
      have hpos_d := zwickSpectrum_u2_size_pos (n := n - 1) (by omega) hzy_spec
        ⟨D₂s, D₂.simplify_varCount.trans hvcD2, D₂.simplify_wellFormed hwfD2, D₂.simplify_isU2 huD2⟩
        hvalid_y.2.2.2
      have hle := D₂.simplify_size_le_nonDegenerate
      change 1 ≤ D₂.simplify.size at hpos_d
      omega
    omega
  · have h0v : hasOneVar C = 0 := by have := hasOneVar_le_one C; omega
    have h1 := zwickPotential_le_size D₂s
    have h2 : D₂s.size ≤ D₂.nonDegenerateCount := D₂.simplify_size_le_nonDegenerate
    dsimp only [zwickPotential] at h1 ⊢; rw [h0v]; omega

/-- Helper: gate at index `i < k` in `C.removeGate k rep` equals `C.gates[i]`. -/
private theorem removeGate_getElem_lt {C : B2Circuit} {k : Nat} (hk : k < C.gates.length)
    (rep : B2Out) {i : Nat} (hi : i < (C.removeGate k rep).gates.length) (hilt : i < k) :
    (C.removeGate k rep).gates[i]'hi = C.gates[i]'(by omega) := by
  have htk : i < (C.gates.take k).length := by
    rw [List.length_take_of_le (Nat.le_of_lt hk)]; exact hilt
  simp only [B2Circuit.removeGate, List.getElem_append_left htk, List.getElem_take]

/-- Helper: gate at index `i ≥ k` in `C.removeGate k rep` equals `substWireInGate ... (C.gates[i + 1])`. -/
private theorem removeGate_getElem_ge {C : B2Circuit} {k : Nat} (hk : k < C.gates.length)
    (rep : B2Out) {i : Nat} (hi : i < (C.removeGate k rep).gates.length) (hige : k ≤ i) :
    (C.removeGate k rep).gates[i]'hi =
      substWireInGate (C.varCount + k) rep (C.gates[i + 1]'(by
        have hsz := C.removeGate_size hk rep; dsimp only [B2Circuit.size] at hsz; omega)) := by
  have htk : (C.gates.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hge : (C.gates.take k).length ≤ i := by omega
  simp only [B2Circuit.removeGate, List.getElem_append_right hge, List.getElem_map, List.getElem_drop]
  congr 2; omega

set_option maxHeartbeats 1200000 in
/-- Helper: Case `3A-3` (`d(x) = d(y) = 2`, shared `g₁(x, y)`, `d(g₀) = d(g₁) = 1`) of Zwick's
`4`-elimination step. -/
private theorem zwick_elim_case3A3 {n : Nat} {s : Nat → Bool}
    (hn : 4 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (hmin : LexMinU2For n (symFn s) C) (hne : 0 < C.gates.length)
    {j₁ : Nat} (hj_x : j₁ < C.gates.length) (hj_x_pos : 0 < j₁)
    (hfan_x_eq2 : gateRefCount C (C.gates[0]'hne).lhs = 2)
    (hfan_y_eq2 : gateRefCount C (C.gates[0]'hne).rhs = 2)
    (huniq_x : ∀ j (hj : j < C.gates.length), j ≠ 0 → j ≠ j₁ →
      (C.gates[j]'hj).lhs ≠ (C.gates[0]'hne).lhs ∧ (C.gates[j]'hj).rhs ≠ (C.gates[0]'hne).lhs)
    (huniq_y : ∀ j (hj : j < C.gates.length), j ≠ 0 → j ≠ j₁ →
      (C.gates[j]'hj).lhs ≠ (C.gates[0]'hne).rhs ∧ (C.gates[j]'hj).rhs ≠ (C.gates[0]'hne).rhs)
    (hg₁_pins : ((C.gates[j₁]'hj_x).lhs = (C.gates[0]'hne).lhs ∧
        (C.gates[j₁]'hj_x).rhs = (C.gates[0]'hne).rhs) ∨
      ((C.gates[j₁]'hj_x).lhs = (C.gates[0]'hne).rhs ∧
        (C.gates[j₁]'hj_x).rhs = (C.gates[0]'hne).lhs))
    (hdg0 : ¬ 2 ≤ gateRefCount C n)
    (hdg1 : ¬ 2 ≤ gateRefCount C (n + j₁))
    (hclean_z_C2 : ∀ (b c : Bool) (z : Nat), z < n → gateRefCount C z ≤ 1 →
      CleanOneVar ((C.restrictVar (C.gates[0]'hne).lhs b).removeGate 0 (.const c))
        (shiftDown (C.gates[0]'hne).lhs z))
    (finish_3_plus_y : ∀ (b : Bool) (D : B2Circuit),
      let s' := if b then shiftSpectrum s else s
      D.WellFormed → D.varCount = n - 1 → D.EveryNonDegenerateIsU2 →
      (∀ z', z'.length = n - 1 → D.eval z' = symFn s' z') →
      D.nonDegenerateCount + 3 ≤ C.size →
      CleanOneVar D (shiftDown (C.gates[0]'hne).lhs (C.gates[0]'hne).rhs) →
      (∀ z < n, gateRefCount C z ≤ 1 → CleanOneVar D (shiftDown (C.gates[0]'hne).lhs z)) →
      ∃ (s' : Nat → Bool) (C_next : B2Circuit),
        ZwickSpectrum (n - 1) s' ∧ ValidU2For (n - 1) (symFn s') C_next ∧
        zwickPotential C_next + 4 ≤ zwickPotential C) :
    ∃ (s' : Nat → Bool) (C_next : B2Circuit),
      ZwickSpectrum (n - 1) s' ∧ ValidU2For (n - 1) (symFn s') C_next ∧
      zwickPotential C_next + 4 ≤ zwickPotential C := by
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinU2For_reduced hmin
  let g₀ := C.gates[0]'hne
  let x := g₀.lhs
  let y := g₀.rhs
  have hfan_x_eq2' : gateRefCount C x = 2 := hfan_x_eq2
  have hfan_y_eq2' : gateRefCount C y = 2 := hfan_y_eq2
  have huniq_x' : ∀ j (hj : j < C.gates.length), j ≠ 0 → j ≠ j₁ →
      (C.gates[j]'hj).lhs ≠ x ∧ (C.gates[j]'hj).rhs ≠ x := huniq_x
  have huniq_y' : ∀ j (hj : j < C.gates.length), j ≠ 0 → j ≠ j₁ →
      (C.gates[j]'hj).lhs ≠ y ∧ (C.gates[j]'hj).rhs ≠ y := huniq_y
  have hxN : x < n := hvc ▸ (hwf.2 ⟨0, hne⟩).1
  have hyN : y < n := hvc ▸ (hwf.2 ⟨0, hne⟩).2
  have hxy_ne : x ≠ y := (hred 0 hne).2.1
  have hand₀ := b2Op_isAndType_of_isU2_not_deg (hu g₀ (List.getElem_mem hne)) (hred 0 hne).1
  have hno_out_all : ∀ v < n, ∀ neg, C.out ≠ .wire v neg :=
    fun v hv => zwickSpectrum_no_out_input (by omega) hz hvc hcomp hv
  have hno_out_g0 := zwickSpectrum_no_out_two_var_gate (by omega) hz hwf hvc hcomp hne hxN hyN
  have hun0 : 0 < wireUses C n := by have h := (hred 0 hne).2.2; rwa [hvc, Nat.add_zero] at h
  let g₁ := C.gates[j₁]'hj_x
  have hg₁_pins' : (g₁.lhs = x ∧ g₁.rhs = y) ∨ (g₁.lhs = y ∧ g₁.rhs = x) := hg₁_pins
  have hg₁_ne_lr : g₁.lhs ≠ g₁.rhs := (hred j₁ hj_x).2.1
  have hg1_lN : g₁.lhs < n := by rcases hg₁_pins' with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have hg1_rN : g₁.rhs < n := by rcases hg₁_pins' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
  have hno_out_g1 := zwickSpectrum_no_out_two_var_gate (by omega) hz hwf hvc hcomp hj_x hg1_lN hg1_rN
  let b_x := g₀.op.andFixLeftVal
  let c₀ := g₀.op.eval b_x false
  let s_x := if b_x then shiftSpectrum s else s
  let C₁ := C.restrictVar x b_x
  have hvc₁ : C₁.varCount = n - 1 := by rw [restrictVar_varCount_eq (by omega), hvc]
  have hwf₁ : C₁.WellFormed := C.restrictVar_wellFormed hwf (hvc ▸ hxN) b_x
  have hu₁ : C₁.EveryNonDegenerateIsU2 :=
    C.restrictVar_everyNonDeg_isU2 (C.isU2_implies_everyNonDeg hu) x b_x
  have hcomp₁ : ∀ z', z'.length = n - 1 → C₁.eval z' = symFn s_x z' := by
    intro z' hz'len
    rw [C.restrictVar_eval hwf (hvc ▸ hxN) b_x (by rw [hvc]; exact hz'len),
      hcomp _ (insertBit_length hz'len hxN), symFn_insertBit s z' x b_x (by omega)]
    dsimp only [s_x]; cases b_x <;> rfl
  have hnd₁ : C₁.nonDegenerateCount + gateRefCount C x ≤ C.size :=
    C.restrictVar_nonDegenerateCount_le (hvc ▸ hxN) (by omega) b_x
  have hlen₁ : C₁.gates.length = C.gates.length := restrictVar_gates_length (by omega) x b_x
  have h0_lt₁ : 0 < C₁.gates.length := hlen₁.symm ▸ hne
  have hC1_g0 : C₁.gates[0]'h0_lt₁ =
      ⟨g₀.op.fixLeft b_x, shiftDown x (if x = 0 then 1 else 0), shiftDown x y⟩ := by
    rw [restrictVar_getElem_eq (by omega) x b_x hne]; dsimp only
    have h1 : (C.gates[0]'hne).lhs = x := rfl
    have h2 : (C.gates[0]'hne).rhs ≠ x := hxy_ne.symm
    simp only [h1, h2, and_false, ↓reduceIte]; rfl
  have hC1_g0_deg : (C₁.gates[0]'h0_lt₁).op.isDegenerate = true := by
    rw [hC1_g0]; exact B2Op.fixLeft_isDegenerate _ _
  have hrep0_eval : ∀ z, z.length = C₁.varCount →
      (B2Out.const c₀).eval (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z)) =
      (C₁.gates[0]'h0_lt₁).op.eval
        (OracleCircuit.lookup (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z))
          (C₁.gates[0]'h0_lt₁).lhs)
        (OracleCircuit.lookup (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z))
          (C₁.gates[0]'h0_lt₁).rhs) := by
    intro z _
    rw [hC1_g0]; dsimp only [B2Out.eval]; rw [B2Op.eval_fixLeft]
    exact (B2Op.andFixLeft_spec hand₀ _).symm
  let C₂ := C₁.removeGate 0 (.const c₀)
  have hwf₂ : C₂.WellFormed := C₁.removeGate_wellFormed hwf₁ h0_lt₁ rfl
  have hvc₂ : C₂.varCount = n - 1 := hvc₁
  have hu₂ : C₂.EveryNonDegenerateIsU2 := C₁.removeGate_everyNonDeg_isU2 hu₁ h0_lt₁ (.const c₀)
  have hcomp₂ : ∀ z', z'.length = n - 1 → C₂.eval z' = symFn s_x z' := fun z' hz'len => by
    rw [C₁.removeGate_eval hwf₁ h0_lt₁ rfl hrep0_eval z' (hvc₁ ▸ hz'len)]
    exact hcomp₁ z' hz'len
  have hun1 : 0 < wireUses C (n + j₁) := by have h := (hred j₁ hj_x).2.2; rwa [hvc] at h
  obtain ⟨h₀, hh₀, hr_h0⟩ := exists_consumer_gate_of_wireUses_pos hun0 hno_out_g0
  obtain ⟨h₁, hh₁, hr_h1⟩ := exists_consumer_gate_of_wireUses_pos hun1 hno_out_g1
  have hdg0_eq1 : gateRefCount C n = 1 := by
    have hpos0 : 1 ≤ gateRefCount C n :=
      List.length_pos_iff_exists_mem.mpr
        ⟨C.gates[h₀]'hh₀, List.mem_filter.mpr ⟨List.getElem_mem hh₀, decide_eq_true hr_h0⟩⟩
    omega
  have hdg1_eq1 : gateRefCount C (n + j₁) = 1 := by
    have hpos1 : 1 ≤ gateRefCount C (n + j₁) :=
      List.length_pos_iff_exists_mem.mpr
        ⟨C.gates[h₁]'hh₁, List.mem_filter.mpr ⟨List.getElem_mem hh₁, decide_eq_true hr_h1⟩⟩
    omega
  obtain ⟨h₀', hh₀', hr_h0', huniq_g0⟩ := gateRefCount_eq_one_exists_unique hdg0_eq1
  obtain ⟨h₁', hh₁', hr_h1', huniq_g1⟩ := gateRefCount_eq_one_exists_unique hdg1_eq1
  -- Prove h₀' ≠ h₁' using `case3A_consumers_distinct`!
  have hh01_ne : h₀' ≠ h₁' := by
    intro heq; subst heq
    have hjh_reads : ((C.gates[h₀']'hh₀').lhs = n ∧ (C.gates[h₀']'hh₀').rhs = n + j₁) ∨
        ((C.gates[h₀']'hh₀').lhs = n + j₁ ∧ (C.gates[h₀']'hh₀').rhs = n) := by
      have hne_g01 : n ≠ n + j₁ := by omega
      rcases hr_h0' with h1 | h1 <;> rcases hr_h1' with h2 | h2
      · exact absurd (h1.symm.trans h2) hne_g01
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact absurd (h1.symm.trans h2) hne_g01
    exact case3A_consumers_distinct hn hz hwf hvc hred hcomp hne hj_x hj_x_pos hh₀'
      (fun j hj hj0 hjj1 => ⟨(huniq_x j hj hj0 hjj1).1, (huniq_x j hj hj0 hjj1).2,
        (huniq_y j hj hj0 hjj1).1, (huniq_y j hj hj0 hjj1).2⟩)
      hg₁_pins huniq_g0 huniq_g1 hjh_reads
  -- Prove b_x does NOT block g₁ on x (else setting x := b_x makes BOTH g₀ and g₁ const, killing y!)
  have hbx_not_blk_g1 :
      (g₁.lhs = x → (g₁.op.fixLeft b_x).isConst = false) ∧
      (g₁.rhs = x → (g₁.op.fixRight b_x).isConst = false) := by
    have hkill_y : (g₁.lhs = x ∧ (g₁.op.fixLeft b_x).isConst = true) ∨
        (g₁.rhs = x ∧ (g₁.op.fixRight b_x).isConst = true) → False := by
      intro hboth_c
      -- In C₁ = C.restrictVar x b_x, BOTH g₀ and g₁ are constant, and NO other gate reads y' = shiftDown x y!
      let y' := shiftDown x y
      have hy' : y' < n - 1 := by dsimp only [y', shiftDown]; split_ifs <;> omega
      have hz_sx : ZwickSpectrum (n - 1) s_x := by
        dsimp only [s_x]; split_ifs
        · exact zwickSpectrum_restrict_true hz
        · exact zwickSpectrum_restrict_false hz
      obtain ⟨z'', hz'', hflip⟩ := zwickSpectrum_depends_on_var (n := n - 1) (by omega) hz_sx hy'
      let w₀ := insertBit z'' y' false
      let w₁ := insertBit z'' y' true
      have hw₀ : w₀.length = n - 1 := insertBit_length hz'' hy'
      have hw₁ : w₁.length = n - 1 := insertBit_length hz'' hy'
      -- Show evalB2Gates C₁.gates agrees on ALL wires w ≠ y' for w₀ and w₁!
      have hno_out_y' : ∀ neg, C₁.out ≠ .wire y' neg := by
        intro neg ho
        rw [restrictVar_out_eq (by omega)] at ho
        cases hco : C.out with
        | const c => rw [hco] at ho; cases ho
        | wire idx sgn =>
            rw [hco] at ho
            by_cases hix : idx = x
            · simp only [hix, ↓reduceIte] at ho; cases ho
            · simp only [hix, ↓reduceIte, B2Out.wire.injEq] at ho
              have hiy : idx ≠ y := fun heq => hno_out_all y hyN sgn (by rw [hco, heq])
              have hsh_ne : (if idx < x then idx else idx - 1) ≠ y' := by
                dsimp only [y', shiftDown]; split_ifs <;> omega
              exact hsh_ne ho.1
      -- Prove by induction on prefix length that evalB2Gates (C₁.gates.take m) agrees on all w ≠ y'!
      have hstep_c1 : ∀ m ≤ C₁.gates.length,
          ∀ w < (n - 1) + m, w ≠ y' →
            OracleCircuit.lookup (evalB2Gates (C₁.gates.take m) (padInput C₁.varCount w₀)) w =
            OracleCircuit.lookup (evalB2Gates (C₁.gates.take m) (padInput C₁.varCount w₁)) w := by
        intro m
        induction m with
        | zero =>
            intro _ w hw hwy
            dsimp only [List.take_zero, evalB2Gates]
            rw [padInput_eq_self (hvc₁ ▸ hw₀), padInput_eq_self (hvc₁ ▸ hw₁)]
            dsimp only [w₀, w₁]
            have hy'_le : y' ≤ z''.length := by omega
            have hw_lt' : w < z''.length + 1 := by omega
            rw [lookup_insertBit_other false hy'_le hw_lt' hwy,
              lookup_insertBit_other true hy'_le hw_lt' hwy]
        | succ t ih =>
            intro ht w hw hwy
            have ht_lt₁ : t < C₁.gates.length := by omega
            have ht_lt : t < C.gates.length := by rw [← hlen₁]; exact ht_lt₁
            have htk : C₁.gates.take (t + 1) = C₁.gates.take t ++ [C₁.gates[t]'ht_lt₁] :=
              List.take_succ_eq_append_getElem ht_lt₁
            let p₀ := evalB2Gates (C₁.gates.take t) (padInput C₁.varCount w₀)
            let p₁ := evalB2Gates (C₁.gates.take t) (padInput C₁.varCount w₁)
            have hp0_len : p₀.length = (n - 1) + t := by
              dsimp only [p₀]; rw [evalB2Gates_length, padInput_length, hvc₁,
                List.length_take_of_le (Nat.le_of_lt ht_lt₁)]
            have hp1_len : p₁.length = (n - 1) + t := by
              dsimp only [p₁]; rw [evalB2Gates_length, padInput_length, hvc₁,
                List.length_take_of_le (Nat.le_of_lt ht_lt₁)]
            rw [htk, evalB2Gates_append, evalB2Gates_append]
            dsimp only [evalB2Gates]
            by_cases hlast : w = (n - 1) + t
            · subst hlast
              rw [lookup_append_singleton_eq hp0_len, lookup_append_singleton_eq hp1_len]
              let gt := C₁.gates[t]'ht_lt₁
              by_cases ht0 : t = 0
              · subst ht0
                have hc : gt.op.isConst = true := by
                  dsimp only [gt]; rw [hC1_g0]; exact fixLeft_andFixLeftVal_isConst hand₀
                exact eval_eq_of_isConst hc _ _ _ _
              · by_cases htj1 : t = j₁
                · subst htj1
                  have hc : gt.op.isConst = true := by
                    dsimp only [gt]; rw [restrictVar_getElem_eq (by omega) x b_x hj_x]; dsimp only
                    rcases hboth_c with ⟨hl1, hfc⟩ | ⟨hr1, hfc⟩
                    · have hne1 : g₁.rhs ≠ x := by rw [← hl1]; exact hg₁_ne_lr.symm
                      dsimp only [g₁] at hl1 hne1 hfc
                      simp only [hl1, hne1, and_false, ↓reduceIte]; exact hfc
                    · have hne1 : g₁.lhs ≠ x := by rw [← hr1]; exact hg₁_ne_lr
                      dsimp only [g₁] at hr1 hne1 hfc
                      simp only [hne1, hr1, false_and, ↓reduceIte]; exact hfc
                  exact eval_eq_of_isConst hc _ _ _ _
                · -- Gate t ∉ {0, j₁}: reads neither x nor y in C, so gt reads neither y' nor out-of-bounds!
                  have hnx := huniq_x' t ht_lt ht0 htj1
                  have hny := huniq_y' t ht_lt ht0 htj1
                  have hgt_wf := hwf₁.2 ⟨t, ht_lt₁⟩
                  have hgt_ny : gt.lhs ≠ y' ∧ gt.rhs ≠ y' := by
                    dsimp only [gt]; rw [restrictVar_getElem_eq (by omega) x b_x ht_lt]; dsimp only
                    simp only [hnx.1, hnx.2, false_and, ↓reduceIte]
                    exact ⟨shiftDown_ne_of_ne hnx.1 hxy_ne.symm hny.1,
                           shiftDown_ne_of_ne hnx.2 hxy_ne.symm hny.2⟩
                  rw [ih (by omega) gt.lhs (hvc₁ ▸ hgt_wf.1) hgt_ny.1,
                    ih (by omega) gt.rhs (hvc₁ ▸ hgt_wf.2) hgt_ny.2]
            · have hw_lt_p0 : w < p₀.length := by omega
              have hw_lt_p1 : w < p₁.length := by omega
              rw [lookup_append_left_lt hw_lt_p0, lookup_append_left_lt hw_lt_p1]
              exact ih (by omega) w (by omega) hwy
      have hev_eq : C₁.eval w₀ = C₁.eval w₁ := by
        have hfull := hstep_c1 C₁.gates.length (Nat.le_refl _)
        rw [List.take_length] at hfull
        dsimp only [B2Circuit.eval]
        cases ho : C₁.out with
        | const c => rfl
        | wire idx neg =>
            dsimp only [B2Out.eval]
            have hlt : idx < (n - 1) + C₁.gates.length := by
              have hco := hwf₁.1; rw [ho, hvc₁] at hco; exact of_decide_eq_true hco
            have hne' : idx ≠ y' := fun h => hno_out_y' neg (by rw [ho, h])
            rw [hfull idx hlt hne']
      exact hflip ((hcomp₁ w₀ hw₀).symm.trans (hev_eq.trans (hcomp₁ w₁ hw₁)))
    exact ⟨fun hl => Bool.eq_false_iff.mpr (fun hc => hkill_y (Or.inl ⟨hl, hc⟩)),
           fun hr => Bool.eq_false_iff.mpr (fun hc => hkill_y (Or.inr ⟨hr, hc⟩))⟩
  -- Now form C₂ = C₁.removeGate 0 (.const c₀) (eliminating g₀ and degenerating h₀'),
  -- then form C₃ = C₂.removeGate (j₁ - 1) (.wire y' neg₁) (leaving y' with unique consumer h₁''!)
  have hh0_pos : 0 < h₀' := by
    by_contra h0; have heq : h₀' = 0 := by omega
    subst heq; dsimp only [g₀, x, y] at hxN hyN; rcases hr_h0' with h | h <;> omega
  have hh0_ne_j1 : h₀' ≠ j₁ := by
    intro heq; subst heq
    rcases hg₁_pins' with ⟨hl1, hr1⟩ | ⟨hl1, hr1⟩ <;> dsimp only [g₁] at hl1 hr1 <;>
      rcases hr_h0' with h | h <;> omega
  have hh0_nex : (C.gates[h₀']'hh₀').lhs ≠ x ∧ (C.gates[h₀']'hh₀').rhs ≠ x :=
    huniq_x' h₀' hh₀' (by omega) hh0_ne_j1
  have hh0_lt₁ : h₀' < C₁.gates.length := hlen₁.symm ▸ hh₀'
  have hC1_h0_nd : (C₁.gates[h₀']'hh0_lt₁).op.isDegenerate = false := by
    rw [restrictVar_getElem_eq (by omega) x b_x hh₀']; dsimp only
    simp only [hh0_nex.1, hh0_nex.2, false_and, ↓reduceIte]; exact (hred h₀' hh₀').1
  have hnot_nx : ¬ (n < x) := by omega
  have hC1_h0_r : (C₁.gates[h₀']'hh0_lt₁).lhs = C₁.varCount + 0 ∨
      (C₁.gates[h₀']'hh0_lt₁).rhs = C₁.varCount + 0 := by
    rw [restrictVar_getElem_eq (by omega) x b_x hh₀', hvc₁, Nat.add_zero]; dsimp only
    simp only [hh0_nex.1, hh0_nex.2, false_and, ↓reduceIte]
    rcases hr_h0' with h | h <;> [left; right] <;> rw [h] <;> simp [hnot_nx]
  have hnd₂ : C₂.nonDegenerateCount + 1 ≤ C₁.nonDegenerateCount := by
    have h := C₁.nonDegenerateCount_removeGate_const_reads h0_lt₁ hh0_pos hh0_lt₁ c₀
      hC1_h0_nd hC1_h0_r
    simp only [hC1_g0_deg, ↓reduceIte, Nat.add_zero] at h; exact h
  -- Examine gate j₁' = j₁ - 1 in C₂: it is degenerate with `toOut = .wire (shiftDown x y) neg₁`!
  let j₁' := j₁ - 1
  have hj₁_lt₁ : j₁ < C₁.gates.length := hlen₁.symm ▸ hj_x
  have hlen₂ : C₂.gates.length + 1 = C₁.gates.length := C₁.removeGate_size h0_lt₁ (.const c₀)
  have hj₁'_lt₂ : j₁' < C₂.gates.length := by omega
  have hC2_g1_eq : C₂.gates[j₁']'hj₁'_lt₂ =
      substWireInGate (C₁.varCount + 0) (.const c₀) (C₁.gates[j₁]'hj₁_lt₁) := by
    dsimp only [C₂, B2Circuit.removeGate]
    simp only [List.take_zero, List.nil_append, List.getElem_map, List.getElem_drop]
    congr 2; omega
  have hC1_g1_eq : C₁.gates[j₁]'hj₁_lt₁ =
      if g₁.lhs = x then ⟨g₁.op.fixLeft b_x, shiftDown x (if x = 0 then 1 else 0), shiftDown x y⟩
      else ⟨g₁.op.fixRight b_x, shiftDown x y, shiftDown x (if x = 0 then 1 else 0)⟩ := by
    rw [restrictVar_getElem_eq (by omega) x b_x hj_x]; dsimp only
    rcases hg₁_pins' with ⟨hl1, hr1⟩ | ⟨hl1, hr1⟩
    · dsimp only [g₁] at hl1 hr1 ⊢
      simp only [hl1, hr1, hxy_ne.symm, and_false, ↓reduceIte]; rfl
    · dsimp only [g₁] at hl1 hr1 ⊢
      simp only [hl1, hr1, hxy_ne.symm, false_and, ↓reduceIte]; rfl
  have hC2_g1_same : C₂.gates[j₁']'hj₁'_lt₂ = C₁.gates[j₁]'hj₁_lt₁ := by
    rw [hC2_g1_eq, hC1_g1_eq]
    have hlt_y' : shiftDown x y < C₁.varCount + 0 := hvc₁.symm ▸ shiftDown_lt_pred_add0 hxN hyN hxy_ne
    have hlt_d' : shiftDown x (if x = 0 then 1 else 0) < C₁.varCount + 0 :=
      hvc₁.symm ▸ shiftDown_dummy_lt_pred_add0 hn
    have hne_y' : shiftDown x y ≠ C₁.varCount + 0 := Nat.ne_of_lt hlt_y'
    have hne_d' : shiftDown x (if x = 0 then 1 else 0) ≠ C₁.varCount + 0 := Nat.ne_of_lt hlt_d'
    by_cases hgl1 : g₁.lhs = x
    · simp only [hgl1, ↓reduceIte]; dsimp only [substWireInGate]
      simp only [hne_d', hne_y', hlt_d', hlt_y', false_and, ↓reduceIte]
    · simp only [hgl1, ↓reduceIte]; dsimp only [substWireInGate]
      simp only [hne_d', hne_y', hlt_d', hlt_y', false_and, ↓reduceIte]
  have hC2_g1_deg : (C₂.gates[j₁']'hj₁'_lt₂).op.isDegenerate = true := by
    rw [hC2_g1_same, hC1_g1_eq]
    by_cases hgl1 : g₁.lhs = x
    · simp only [hgl1, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
    · simp only [hgl1, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
  let rep₁ := (C₂.gates[j₁']'hj₁'_lt₂).toOut
  have hrep₁_wire : ∃ neg₁ : Bool, rep₁ = .wire (shiftDown x y) neg₁ := by
    dsimp only [rep₁]; rw [hC2_g1_same, hC1_g1_eq]
    rcases hg₁_pins' with ⟨hl1, _⟩ | ⟨hl1, hr1⟩
    · simp only [hl1, ↓reduceIte]
      have hnc := hbx_not_blk_g1.1 hl1
      have hdl := fixLeft_dependsOnlyLeft_false hnc
      dsimp only [B2Gate.toOut]; rw [hnc, hdl]; exact ⟨_, rfl⟩
    · have hne1 : g₁.lhs ≠ x := by rw [hl1]; exact hxy_ne.symm
      simp only [hne1, ↓reduceIte]
      have hnc := hbx_not_blk_g1.2 hr1
      have hdl := fixRight_dependsOnlyLeft_true hnc
      dsimp only [B2Gate.toOut]; rw [hnc, hdl]; exact ⟨_, rfl⟩
  obtain ⟨neg₁, hrep₁_eq⟩ := hrep₁_wire
  have hy'_lt_pred : shiftDown x y < n - 1 := by
    have h := shiftDown_lt_pred_add0 hxN hyN hxy_ne; omega
  have hrep₁_valid : rep₁.valid (C₂.varCount + j₁') = true := by
    rw [hrep₁_eq]; dsimp only [B2Out.valid]; rw [hvc₂]; exact decide_eq_true (by omega)
  have hrep₁_eval : ∀ z, z.length = C₂.varCount →
      rep₁.eval (evalB2Gates (C₂.gates.take j₁') (padInput C₂.varCount z)) =
      (C₂.gates[j₁']'hj₁'_lt₂).op.eval
        (OracleCircuit.lookup (evalB2Gates (C₂.gates.take j₁') (padInput C₂.varCount z))
          (C₂.gates[j₁']'hj₁'_lt₂).lhs)
        (OracleCircuit.lookup (evalB2Gates (C₂.gates.take j₁') (padInput C₂.varCount z))
          (C₂.gates[j₁']'hj₁'_lt₂).rhs) :=
    fun _ _ => B2Gate.toOut_eval hC2_g1_deg _
  let C₃ := C₂.removeGate j₁' rep₁
  have hwf₃ : C₃.WellFormed := C₂.removeGate_wellFormed hwf₂ hj₁'_lt₂ hrep₁_valid
  have hvc₃ : C₃.varCount = n - 1 := hvc₂
  have hu₃ : C₃.EveryNonDegenerateIsU2 := C₂.removeGate_everyNonDeg_isU2 hu₂ hj₁'_lt₂ rep₁
  have hcomp₃ : ∀ z', z'.length = n - 1 → C₃.eval z' = symFn s_x z' := fun z' hz'len => by
    rw [C₂.removeGate_eval hwf₂ hj₁'_lt₂ hrep₁_valid hrep₁_eval z' (hvc₂ ▸ hz'len)]
    exact hcomp₂ z' hz'len
  have hnd₃ : C₃.nonDegenerateCount ≤ C₂.nonDegenerateCount := by
    have h := C₂.nonDegenerateCount_removeGate_le hj₁'_lt₂ rep₁
    simp only [hC2_g1_deg, ↓reduceIte, Nat.add_zero] at h; exact h
  -- Prove CleanOneVar C₃ (shiftDown x y)!
  let y' := shiftDown x y
  have hy'_lt : y' < n - 1 := hy'_lt_pred
  have hclean_y_C3 : CleanOneVar C₃ y' := by
    have hout_y_C2 : ∀ neg, C₂.out ≠ .wire y' neg := by
      apply substWireInOut_ne_wire (by rw [hvc₁]; omega) (fun _ h => by cases h)
      intro neg ho
      rw [restrictVar_out_eq (by omega)] at ho
      cases hco : C.out with
      | const c => rw [hco] at ho; cases ho
      | wire idx sgn =>
          rw [hco] at ho
          by_cases hix : idx = x
          · simp only [hix, ↓reduceIte] at ho; cases ho
          · simp only [hix, ↓reduceIte, B2Out.wire.injEq] at ho
            have hiy : idx ≠ y := fun heq => hno_out_all y hyN sgn (by rw [hco, heq])
            exact shiftDown_ne_of_ne hix hxy_ne.symm hiy ho.1
    have hout_y_C3 : ∀ neg, C₃.out ≠ .wire y' neg := by
      intro neg ho
      dsimp only [C₃, B2Circuit.removeGate] at ho
      cases hco2 : C₂.out with
      | const c => rw [hco2] at ho; cases ho
      | wire idx sgn =>
          rw [hco2] at ho; dsimp only [substWireInOut] at ho
          by_cases hik : idx = C₂.varCount + j₁'
          · -- That would mean C.out = .wire (n + j₁) sgn, contradicting hno_out_g1!
            dsimp only [C₂, B2Circuit.removeGate] at hco2
            rw [restrictVar_out_eq (by omega)] at hco2
            cases hco : C.out with
            | const c => rw [hco] at hco2; cases hco2
            | wire id0 s0 =>
                rw [hco] at hco2
                by_cases hi0x : id0 = x
                · simp only [hi0x, ↓reduceIte] at hco2; cases hco2
                · simp only [hi0x, ↓reduceIte] at hco2
                  dsimp only [substWireInOut] at hco2
                  by_cases hi0n : (if id0 < x then id0 else id0 - 1) = C₁.varCount + 0
                  · simp only [hi0n, ↓reduceIte] at hco2; cases hco2
                  · simp only [hi0n, ↓reduceIte, B2Out.wire.injEq] at hco2
                    rw [hvc₁] at hi0n hco2
                    rw [hvc₂] at hik
                    have hid0 : id0 = n + j₁ :=
                      eq_n_add_of_double_shift (by omega) hxN hj_x_pos hi0n (hco2.1.trans hik)
                    exact hno_out_g1 s0 (by rw [hco, hid0])
          · simp only [hik, ↓reduceIte, B2Out.wire.injEq] at ho
            have hiy' : idx ≠ y' := fun heq => hout_y_C2 sgn (by rw [hco2, heq])
            exact shiftDown_ne_of_lt_bound (by rw [hvc₂]; omega) hik hiy' ho.1
    -- Complete CleanOneVar C₃ y' using filter_length_le_one_of_unique + substWireInGate_wire_op_props!
    have hh1_gt_j1 : j₁ < h₁' := by
      rcases hwf.2 ⟨h₁', hh₁'⟩ with ⟨hwl, hwr⟩
      dsimp only at hwl hwr; rw [hvc] at hwl hwr
      rcases hr_h1' with h | h
      · rw [h] at hwl; omega
      · rw [h] at hwr; omega
    have hlen₃ : C₃.gates.length + 1 = C₂.gates.length := C₂.removeGate_size hj₁'_lt₂ rep₁
    have hC2_get : ∀ i (hi : i < C₂.gates.length),
        C₂.gates[i]'hi = substWireInGate (C₁.varCount + 0) (.const c₀)
          (C₁.gates[i + 1]'(by omega)) := by
      intro i hi
      dsimp only [C₂, B2Circuit.removeGate]
      simp only [List.take_zero, List.nil_append, List.getElem_map, List.getElem_drop]
      congr 2; omega
    have hC3_get_lt : ∀ i (hi : i < C₃.gates.length), i < j₁' →
        C₃.gates[i]'hi = C₂.gates[i]'(by omega) :=
      fun _ hi hilt => removeGate_getElem_lt hj₁'_lt₂ rep₁ hi hilt
    have hC3_get_ge : ∀ i (hi : i < C₃.gates.length), j₁' ≤ i →
        C₃.gates[i]'hi = substWireInGate (C₂.varCount + j₁') (.wire y' neg₁)
          (C₂.gates[i + 1]'(by omega)) :=
      fun _ hi hige => hrep₁_eq ▸ removeGate_getElem_ge hj₁'_lt₂ rep₁ hi hige
    refine ⟨hvc₃ ▸ hy'_lt, hout_y_C3, ?_, ?_⟩
    · -- ndGateRefCount C₃ y' ≤ 1: ONLY index h₁' - 2 can be non-deg and read y'!
      apply filter_length_le_one_of_unique C₃.gates _ (h₁' - 2)
      intro i hi hine
      by_cases hilt : i < j₁'
      · rw [hC3_get_lt i hi hilt, hC2_get i (by omega)]
        have hi1_lt : i + 1 < C.gates.length := by omega
        have hnx := huniq_x' (i + 1) hi1_lt (by omega) (by omega)
        have hny := huniq_y' (i + 1) hi1_lt (by omega) (by omega)
        have hC1_i := restrictVar_getElem_eq (by omega) x b_x hi1_lt
        rw [hC1_i]; dsimp only
        simp only [hnx.1, hnx.2, false_and, ↓reduceIte]
        dsimp only [substWireInGate]
        by_cases hl0 : (if (C.gates[i + 1]'hi1_lt).lhs < x then (C.gates[i + 1]'hi1_lt).lhs
            else (C.gates[i + 1]'hi1_lt).lhs - 1) = C₁.varCount + 0 <;>
          by_cases hr0 : (if (C.gates[i + 1]'hi1_lt).rhs < x then (C.gates[i + 1]'hi1_lt).rhs
            else (C.gates[i + 1]'hi1_lt).rhs - 1) = C₁.varCount + 0
        · simp only [hl0, hr0, and_self, ↓reduceIte]
          have hc : (B2Op.constOp ((C.gates[i + 1]'hi1_lt).op.eval c₀ c₀)).isDegenerate = true := by
            cases (C.gates[i + 1]'hi1_lt).op.eval c₀ c₀ <;> decide
          rw [hc]; rfl
        · simp only [hl0, hr0, and_false, ↓reduceIte, B2Op.fixLeft_isDegenerate]; rfl
        · simp only [hl0, hr0, false_and, ↓reduceIte, B2Op.fixRight_isDegenerate]; rfl
        · simp only [hl0, hr0, false_and, ↓reduceIte]
          have hnr' : ¬((if (if (C.gates[i + 1]'hi1_lt).lhs < x then (C.gates[i + 1]'hi1_lt).lhs
                else (C.gates[i + 1]'hi1_lt).lhs - 1) < C₁.varCount + 0
              then (if (C.gates[i + 1]'hi1_lt).lhs < x then (C.gates[i + 1]'hi1_lt).lhs
                else (C.gates[i + 1]'hi1_lt).lhs - 1)
              else (if (C.gates[i + 1]'hi1_lt).lhs < x then (C.gates[i + 1]'hi1_lt).lhs
                else (C.gates[i + 1]'hi1_lt).lhs - 1) - 1) = y' ∨
              (if (if (C.gates[i + 1]'hi1_lt).rhs < x then (C.gates[i + 1]'hi1_lt).rhs
                else (C.gates[i + 1]'hi1_lt).rhs - 1) < C₁.varCount + 0
              then (if (C.gates[i + 1]'hi1_lt).rhs < x then (C.gates[i + 1]'hi1_lt).rhs
                else (C.gates[i + 1]'hi1_lt).rhs - 1)
              else (if (C.gates[i + 1]'hi1_lt).rhs < x then (C.gates[i + 1]'hi1_lt).rhs
                else (C.gates[i + 1]'hi1_lt).rhs - 1) - 1) = y') := by
            rw [hvc₁]; rw [hvc₁] at hl0 hr0; rintro (h | h)
            · exact double_shift_ne_y' (by omega) hxN hyN hxy_ne hnx.1 hny.1 hl0 h
            · exact double_shift_ne_y' (by omega) hxN hyN hxy_ne hnx.2 hny.2 hr0 h
          rw [decide_eq_false hnr', Bool.and_false]
      · have hige : j₁' ≤ i := by omega
        rw [hC3_get_ge i hi hige]
        have hprops := substWireInGate_wire_op_props (C₂.varCount + j₁') y' neg₁
          (C₂.gates[i + 1]'(by omega))
        rw [hprops.1]
        have hi2_lt : i + 2 < C.gates.length := by omega
        have hnx := huniq_x' (i + 2) hi2_lt (by omega) (by omega)
        have hny := huniq_y' (i + 2) hi2_lt (by omega) (by omega)
        have hng1 := huniq_g1 (i + 2) hi2_lt (by omega)
        have hC2_i1 := hC2_get (i + 1) (by omega)
        have hC1_i2 := restrictVar_getElem_eq (by omega) x b_x hi2_lt
        have hC2_eq : C₂.gates[i + 1]'(by omega) =
            substWireInGate (C₁.varCount + 0) (.const c₀)
              ⟨(C.gates[i + 2]'hi2_lt).op,
                if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1,
                if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1⟩ := by
          rw [hC2_i1, hC1_i2]; dsimp only
          simp only [hnx.1, hnx.2, false_and, ↓reduceIte]
        rw [hC2_eq]
        dsimp only [substWireInGate]
        by_cases hl0 : (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
            else (C.gates[i + 2]'hi2_lt).lhs - 1) = C₁.varCount + 0 <;>
          by_cases hr0 : (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
            else (C.gates[i + 2]'hi2_lt).rhs - 1) = C₁.varCount + 0
        · simp only [hl0, hr0, and_self, ↓reduceIte]
          have hc : (B2Op.constOp ((C.gates[i + 2]'hi2_lt).op.eval c₀ c₀)).isDegenerate = true := by
            cases (C.gates[i + 2]'hi2_lt).op.eval c₀ c₀ <;> decide
          rw [hc]; rfl
        · simp only [hl0, hr0, and_false, ↓reduceIte, B2Op.fixLeft_isDegenerate]; rfl
        · simp only [hl0, hr0, false_and, ↓reduceIte, B2Op.fixRight_isDegenerate]; rfl
        · simp only [hl0, hr0, false_and, ↓reduceIte]
          have hnr' : ¬((if (if (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1) < C₁.varCount + 0
                then (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1)
                else (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1) - 1) = C₂.varCount + j₁'
              then y'
              else if (if (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1) < C₁.varCount + 0
                then (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1)
                else (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1) - 1) < C₂.varCount + j₁'
                then (if (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1) < C₁.varCount + 0
                then (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1)
                else (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1) - 1)
                else (if (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1) < C₁.varCount + 0
                then (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1)
                else (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
                  else (C.gates[i + 2]'hi2_lt).lhs - 1) - 1) - 1) = y' ∨
              (if (if (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1) < C₁.varCount + 0
                then (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1)
                else (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1) - 1) = C₂.varCount + j₁'
              then y'
              else if (if (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1) < C₁.varCount + 0
                then (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1)
                else (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1) - 1) < C₂.varCount + j₁'
                then (if (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1) < C₁.varCount + 0
                then (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1)
                else (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1) - 1)
                else (if (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1) < C₁.varCount + 0
                then (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1)
                else (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
                  else (C.gates[i + 2]'hi2_lt).rhs - 1) - 1) - 1) = y') := by
            rw [hvc₁, hvc₂]; rw [hvc₁] at hl0 hr0; rintro (h | h)
            · exact triple_shift_ne_y' (by omega) hxN hyN hxy_ne hj_x_pos hnx.1 hny.1 hl0 hng1.1 h
            · exact triple_shift_ne_y' (by omega) hxN hyN hxy_ne hj_x_pos hnx.2 hny.2 hr0 hng1.2 h
          rw [decide_eq_false hnr', Bool.and_false]
    · -- Every degenerate gate in C₃ has toOut ≠ .wire y' neg!
      intro g3 hg3 hdg3 neg
      rcases List.mem_iff_getElem.mp hg3 with ⟨i, hi, rfl⟩
      by_cases hilt : i < j₁'
      · rw [hC3_get_lt i hi hilt, hC2_get i (by omega)] at hdg3 ⊢
        have hi1_lt : i + 1 < C.gates.length := by omega
        have hnx := huniq_x' (i + 1) hi1_lt (by omega) (by omega)
        have hny := huniq_y' (i + 1) hi1_lt (by omega) (by omega)
        have hC1_i := restrictVar_getElem_eq (by omega) x b_x hi1_lt
        have hny1 : (C₁.gates[i + 1]'(by omega)).lhs ≠ y' ∧
            (C₁.gates[i + 1]'(by omega)).rhs ≠ y' := by
          rw [hC1_i]; dsimp only; simp only [hnx.1, hnx.2, false_and, ↓reduceIte]
          exact ⟨shiftDown_ne_of_ne hnx.1 hxy_ne.symm hny.1,
                 shiftDown_ne_of_ne hnx.2 hxy_ne.symm hny.2⟩
        have hnd1 : (C₁.gates[i + 1]'(by omega)).op.isDegenerate = false := by
          rw [hC1_i]; dsimp only; simp only [hnx.1, hnx.2, false_and, ↓reduceIte]
          exact (hred (i + 1) hi1_lt).1
        exact substWireInGate_const_toOut_ne_of_nondeg (by rw [hvc₁]; omega)
          hny1.1 hny1.2 hnd1 hdg3 neg
      · have hige : j₁' ≤ i := by omega
        rw [hC3_get_ge i hi hige] at hdg3 ⊢
        have hprops := substWireInGate_wire_op_props (C₂.varCount + j₁') y' neg₁
          (C₂.gates[i + 1]'(by omega))
        have hdg2 : (C₂.gates[i + 1]'(by omega)).op.isDegenerate = true := hprops.1 ▸ hdg3
        have hi2_lt : i + 2 < C.gates.length := by omega
        have hnx := huniq_x' (i + 2) hi2_lt (by omega) (by omega)
        have hny := huniq_y' (i + 2) hi2_lt (by omega) (by omega)
        have hC1_i2 := restrictVar_getElem_eq (by omega) x b_x hi2_lt
        have hnd1 : (C₁.gates[i + 2]'(by omega)).op.isDegenerate = false := by
          rw [hC1_i2]; dsimp only; simp only [hnx.1, hnx.2, false_and, ↓reduceIte]
          exact (hred (i + 2) hi2_lt).1
        -- Since C₂.gates[i+1] is degenerate while C₁.gates[i+2] is non-degenerate, C₁.gates[i+2] read g₀!
        have hreads_g0 : (C.gates[i + 2]'hi2_lt).lhs = n ∨ (C.gates[i + 2]'hi2_lt).rhs = n := by
          by_contra hnr0
          have hnl_c : (C.gates[i + 2]'hi2_lt).lhs ≠ n := fun h => hnr0 (Or.inl h)
          have hnr_c : (C.gates[i + 2]'hi2_lt).rhs ≠ n := fun h => hnr0 (Or.inr h)
          have hnl : (C₁.gates[i + 2]'(by omega)).lhs ≠ C₁.varCount + 0 := by
            rw [hC1_i2, hvc₁]; dsimp only; simp only [hnx.1, hnx.2, false_and, ↓reduceIte]
            exact shiftDown_ne_add (k := 0) (by omega) hxN hnx.1 hnl_c
          have hnr : (C₁.gates[i + 2]'(by omega)).rhs ≠ C₁.varCount + 0 := by
            rw [hC1_i2, hvc₁]; dsimp only; simp only [hnx.1, hnx.2, false_and, ↓reduceIte]
            exact shiftDown_ne_add (k := 0) (by omega) hxN hnx.2 hnr_c
          rw [hC2_get (i + 1) (by omega)] at hdg2
          dsimp only [substWireInGate] at hdg2
          simp only [hnl, hnr, false_and, ↓reduceIte] at hdg2
          exact Bool.false_ne_true (hnd1.symm.trans hdg2)
        -- Hence i + 2 = h₀' (unique consumer of g₀), so i + 2 ≠ h₁', so C.gates[i + 2] does NOT read g₁!
        have hi2_eq_h0 : i + 2 = h₀' := by
          by_contra hne0; have h0 := huniq_g0 (i + 2) hi2_lt hne0
          rcases hreads_g0 with h | h <;> [exact h0.1 h; exact h0.2 h]
        have hng1 := huniq_g1 (i + 2) hi2_lt (by omega)
        -- Thus C₂.gates[i+1] does NOT read C₂.varCount + j₁', and its toOut ≠ .wire y' _!
        have hny1 : (C₁.gates[i + 2]'(by omega)).lhs ≠ y' ∧
            (C₁.gates[i + 2]'(by omega)).rhs ≠ y' := by
          rw [hC1_i2]; dsimp only; simp only [hnx.1, hnx.2, false_and, ↓reduceIte]
          exact ⟨shiftDown_ne_of_ne hnx.1 hxy_ne.symm hny.1,
                 shiftDown_ne_of_ne hnx.2 hxy_ne.symm hny.2⟩
        have hto2_ne : ∀ s0, (C₂.gates[i + 1]'(by omega)).toOut ≠ .wire y' s0 := by
          have hdg2' := hdg2
          rw [hC2_get (i + 1) (by omega)] at hdg2' ⊢
          exact substWireInGate_const_toOut_ne_of_nondeg (by rw [hvc₁]; omega)
            hny1.1 hny1.2 hnd1 hdg2'
        have hC2_ng1 : (C₂.gates[i + 1]'(by omega)).lhs ≠ C₂.varCount + j₁' ∧
            (C₂.gates[i + 1]'(by omega)).rhs ≠ C₂.varCount + j₁' := by
          rw [hC2_get (i + 1) (by omega), hC1_i2]; dsimp only
          simp only [hnx.1, hnx.2, false_and, ↓reduceIte]
          dsimp only [substWireInGate]
          rw [hvc₁, hvc₂]
          have h0_ne : (0 : Nat) ≠ n - 1 + j₁' := by omega
          have hl_ne := double_shift_ne_g1 (by omega) hxN hj_x_pos hnx.1 hng1.1
          have hr_ne := double_shift_ne_g1 (by omega) hxN hj_x_pos hnx.2 hng1.2
          by_cases hl0 : (if (C.gates[i + 2]'hi2_lt).lhs < x then (C.gates[i + 2]'hi2_lt).lhs
              else (C.gates[i + 2]'hi2_lt).lhs - 1) = n - 1 + 0 <;>
            by_cases hr0 : (if (C.gates[i + 2]'hi2_lt).rhs < x then (C.gates[i + 2]'hi2_lt).rhs
              else (C.gates[i + 2]'hi2_lt).rhs - 1) = n - 1 + 0
          · simp only [hl0, hr0, and_self, ↓reduceIte]; exact h0_ne
          · simp only [hl0, hr0, and_false, ↓reduceIte]; exact ⟨h0_ne, hr_ne⟩
          · simp only [hl0, hr0, false_and, ↓reduceIte]; exact ⟨hl_ne, h0_ne⟩
          · simp only [hl0, hr0, false_and, ↓reduceIte]; exact ⟨hl_ne, hr_ne⟩
        intro heq
        dsimp only [B2Gate.toOut] at heq
        rw [hprops.2.1, hprops.2.2] at heq
        cases hc : (C₂.gates[i + 1]'(by omega)).op.isConst with
        | true => rw [hc] at heq; simp at heq
        | false =>
            rw [hc] at heq
            cases hdl : (C₂.gates[i + 1]'(by omega)).op.dependsOnlyLeft with
            | true =>
                rw [hdl] at heq; simp only [Bool.false_eq_true, ↓reduceIte, B2Out.wire.injEq] at heq
                dsimp only [substWireInGate] at heq
                simp only [hC2_ng1.1, ↓reduceIte] at heq
                have hly' : (C₂.gates[i + 1]'(by omega)).lhs = y' :=
                  eq_of_shiftDown_eq_lt (by rw [hvc₂]; omega) hC2_ng1.1 heq.1
                apply hto2_ne (!(C₂.gates[i + 1]'(by omega)).op.f00 == false)
                dsimp only [B2Gate.toOut]; rw [hc, hdl, hly']; rfl
            | false =>
                rw [hdl] at heq; simp only [Bool.false_eq_true, ↓reduceIte, B2Out.wire.injEq] at heq
                dsimp only [substWireInGate] at heq
                simp only [hC2_ng1.2, ↓reduceIte] at heq
                have hry' : (C₂.gates[i + 1]'(by omega)).rhs = y' :=
                  eq_of_shiftDown_eq_lt (by rw [hvc₂]; omega) hC2_ng1.2 heq.1
                apply hto2_ne (!(C₂.gates[i + 1]'(by omega)).op.f00 == false)
                dsimp only [B2Gate.toOut]; rw [hc, hdl, hry']; rfl
  have hclean_z_C3 : ∀ z < n, gateRefCount C z ≤ 1 → CleanOneVar C₃ (shiftDown x z) := by
    intro z hz hdz
    have hzx : z ≠ x := by intro heq; subst heq; omega
    have hzy : z ≠ y := by intro heq; subst heq; omega
    have hyz' : y' ≠ shiftDown x z := shiftDown_ne_of_ne hxy_ne.symm hzx hzy.symm
    have hcz2 := hclean_z_C2 b_x c₀ z hz hdz
    dsimp only [C₃]; rw [hrep₁_eq]
    exact cleanOneVar_removeGate_wire hj₁'_lt₂ hcz2 hyz'
  exact finish_3_plus_y b_x C₃ hwf₃ hvc₃ hu₃ hcomp₃ (by omega) hclean_y_C3 hclean_z_C3

set_option maxHeartbeats 400000 in
private theorem zwick_elim_case3A2 {n : Nat} {s : Nat → Bool}
    (hn : 4 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (hmin : LexMinU2For n (symFn s) C) (hne : 0 < C.gates.length)
    {j₁ : Nat} (hj_x : j₁ < C.gates.length)
    (hfan_x_eq2 : gateRefCount C (C.gates[0]'hne).lhs = 2)
    (huniq_x : ∀ j (hj : j < C.gates.length), j ≠ 0 → j ≠ j₁ →
      (C.gates[j]'hj).lhs ≠ (C.gates[0]'hne).lhs ∧
      (C.gates[j]'hj).rhs ≠ (C.gates[0]'hne).lhs)
    (hg₁_pins : ((C.gates[j₁]'hj_x).lhs = (C.gates[0]'hne).lhs ∧
        (C.gates[j₁]'hj_x).rhs = (C.gates[0]'hne).rhs) ∨
      ((C.gates[j₁]'hj_x).lhs = (C.gates[0]'hne).rhs ∧
        (C.gates[j₁]'hj_x).rhs = (C.gates[0]'hne).lhs))
    (hdg1 : 2 ≤ gateRefCount C (n + j₁))
    (hclean_z_C1 : ∀ (b : Bool) (z : Nat), z < n → gateRefCount C z ≤ 1 →
      CleanOneVar (C.restrictVar (C.gates[0]'hne).lhs b) (shiftDown (C.gates[0]'hne).lhs z))
    (finish_4 : ∀ (b : Bool) (D : B2Circuit),
      D.WellFormed → D.varCount = n - 1 → D.EveryNonDegenerateIsU2 →
      (∀ z', z'.length = n - 1 → D.eval z' = symFn (if b then shiftSpectrum s else s) z') →
      D.nonDegenerateCount + 4 ≤ C.size →
      (∀ z < n, gateRefCount C z ≤ 1 → CleanOneVar D (shiftDown (C.gates[0]'hne).lhs z)) →
      ∃ (s' : Nat → Bool) (C_next : B2Circuit),
        ZwickSpectrum (n - 1) s' ∧ ValidU2For (n - 1) (symFn s') C_next ∧
        zwickPotential C_next + 4 ≤ zwickPotential C) :
    ∃ (s' : Nat → Bool) (C_next : B2Circuit),
      ZwickSpectrum (n - 1) s' ∧ ValidU2For (n - 1) (symFn s') C_next ∧
      zwickPotential C_next + 4 ≤ zwickPotential C := by
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinU2For_reduced hmin
  let g₀ := C.gates[0]'hne
  let x := g₀.lhs
  let y := g₀.rhs
  have hxN : x < n := hvc ▸ (hwf.2 ⟨0, hne⟩).1
  have hyN : y < n := hvc ▸ (hwf.2 ⟨0, hne⟩).2
  have hxy_ne : x ≠ y := (hred 0 hne).2.1
  let g₁ := C.gates[j₁]'hj_x
  have hfan_x_eq2' : gateRefCount C x = 2 := hfan_x_eq2
  have huniq_x' : ∀ j (hj : j < C.gates.length), j ≠ 0 → j ≠ j₁ →
      (C.gates[j]'hj).lhs ≠ x ∧ (C.gates[j]'hj).rhs ≠ x := huniq_x
  have hg₁_pins' : (g₁.lhs = x ∧ g₁.rhs = y) ∨ (g₁.lhs = y ∧ g₁.rhs = x) := hg₁_pins
  have hand₁ := b2Op_isAndType_of_isU2_not_deg (hu g₁ (List.getElem_mem hj_x)) (hred j₁ hj_x).1
  have hg1_lN : g₁.lhs < n := by rcases hg₁_pins' with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have hg1_rN : g₁.rhs < n := by rcases hg₁_pins' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
  let b₁ := if g₁.lhs = x then g₁.op.andFixLeftVal else g₁.op.andFixRightVal
  let c₁ := if g₁.lhs = x then g₁.op.eval b₁ false else g₁.op.eval false b₁
  let s₁ := if b₁ then shiftSpectrum s else s
  let E₁ := C.restrictVar x b₁
  have hvcE1 : E₁.varCount = n - 1 := by rw [restrictVar_varCount_eq (by omega), hvc]
  have hwfE1 : E₁.WellFormed := C.restrictVar_wellFormed hwf (hvc ▸ hxN) b₁
  have huE1 : E₁.EveryNonDegenerateIsU2 :=
    C.restrictVar_everyNonDeg_isU2 (C.isU2_implies_everyNonDeg hu) x b₁
  have hcompE1 : ∀ z', z'.length = n - 1 → E₁.eval z' = symFn s₁ z' := by
    intro z' hz'len
    rw [C.restrictVar_eval hwf (hvc ▸ hxN) b₁ (by rw [hvc]; exact hz'len),
      hcomp _ (insertBit_length hz'len hxN), symFn_insertBit s z' x b₁ (by omega)]
    dsimp only [s₁]; cases b₁ <;> rfl
  have hndE1 : E₁.nonDegenerateCount + gateRefCount C x ≤ C.size :=
    C.restrictVar_nonDegenerateCount_le (hvc ▸ hxN) (by omega) b₁
  have hlenE1 : E₁.gates.length = C.gates.length := restrictVar_gates_length (by omega) x b₁
  have hj1_ltE1 : j₁ < E₁.gates.length := hlenE1.symm ▸ hj_x
  have hE1_g1_deg : (E₁.gates[j₁]'hj1_ltE1).op.isDegenerate = true := by
    rw [restrictVar_getElem_eq (by omega) x b₁ hj_x]; dsimp only
    rcases hg₁_pins' with ⟨hl1, hr1⟩ | ⟨hl1, hr1⟩
    · have hne1 : g₁.rhs ≠ x := by rw [hr1]; exact hxy_ne.symm
      dsimp only [g₁] at hl1 hne1
      simp only [hl1, hne1, and_false, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
    · have hne1 : g₁.lhs ≠ x := by rw [hl1]; exact hxy_ne.symm
      dsimp only [g₁] at hr1 hne1
      simp only [hne1, hr1, false_and, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
  have hrep1_eval : ∀ z, z.length = E₁.varCount →
      (B2Out.const c₁).eval (evalB2Gates (E₁.gates.take j₁) (padInput E₁.varCount z)) =
      (E₁.gates[j₁]'hj1_ltE1).op.eval
        (OracleCircuit.lookup (evalB2Gates (E₁.gates.take j₁) (padInput E₁.varCount z))
          (E₁.gates[j₁]'hj1_ltE1).lhs)
        (OracleCircuit.lookup (evalB2Gates (E₁.gates.take j₁) (padInput E₁.varCount z))
          (E₁.gates[j₁]'hj1_ltE1).rhs) := by
    intro z _
    rw [restrictVar_getElem_eq (by omega) x b₁ hj_x]; dsimp only [B2Out.eval]
    rcases hg₁_pins' with ⟨hl1, hr1⟩ | ⟨hl1, hr1⟩
    · have hne1 : g₁.rhs ≠ x := by rw [hr1]; exact hxy_ne.symm
      have hb1 : b₁ = g₁.op.andFixLeftVal := by dsimp only [b₁]; simp [hl1]
      have hc1 : c₁ = g₁.op.eval b₁ false := by dsimp only [c₁]; simp [hl1]
      dsimp only [g₁] at hl1 hne1 hb1 hc1 ⊢
      simp only [hl1, hne1, and_false, ↓reduceIte, B2Op.eval_fixLeft, hc1, hb1]
      exact (B2Op.andFixLeft_spec hand₁ _).symm
    · have hne1 : g₁.lhs ≠ x := by rw [hl1]; exact hxy_ne.symm
      have hb1 : b₁ = g₁.op.andFixRightVal := by dsimp only [b₁]; simp [hne1]
      have hc1 : c₁ = g₁.op.eval false b₁ := by dsimp only [c₁]; simp [hne1]
      dsimp only [g₁] at hr1 hne1 hb1 hc1 ⊢
      simp only [hne1, hr1, false_and, ↓reduceIte, B2Op.eval_fixRight, hc1, hb1]
      exact (B2Op.andFixRight_spec hand₁ _).symm
  let E₂ := E₁.removeGate j₁ (.const c₁)
  have hwfE2 : E₂.WellFormed := E₁.removeGate_wellFormed hwfE1 hj1_ltE1 rfl
  have hvcE2 : E₂.varCount = n - 1 := hvcE1
  have huE2 : E₂.EveryNonDegenerateIsU2 := E₁.removeGate_everyNonDeg_isU2 huE1 hj1_ltE1 (.const c₁)
  have hcompE2 : ∀ z', z'.length = n - 1 → E₂.eval z' = symFn s₁ z' := fun z' hz'len => by
    rw [E₁.removeGate_eval hwfE1 hj1_ltE1 rfl hrep1_eval z' (hvcE1 ▸ hz'len)]
    exact hcompE1 z' hz'len
  obtain ⟨h₁, h₂, hh₁, hh₂, hh12, hr₁, hr₂⟩ := exists_two_consumer_gates hdg1
  have hj1_lt_h1 : j₁ < h₁ := by
    rcases hwf.2 ⟨h₁, hh₁⟩ with ⟨hwl, hwr⟩
    dsimp only at hwl hwr; rw [hvc] at hwl hwr
    rcases hr₁ with h | h
    · rw [h] at hwl; omega
    · rw [h] at hwr; omega
  have h1_nex : (C.gates[h₁]'hh₁).lhs ≠ x ∧ (C.gates[h₁]'hh₁).rhs ≠ x :=
    huniq_x' h₁ hh₁ (by omega) (by omega)
  have h2_nex : (C.gates[h₂]'hh₂).lhs ≠ x ∧ (C.gates[h₂]'hh₂).rhs ≠ x :=
    huniq_x' h₂ hh₂ (by omega) (by omega)
  have hh₁_ltE1 : h₁ < E₁.gates.length := hlenE1.symm ▸ hh₁
  have hh₂_ltE1 : h₂ < E₁.gates.length := hlenE1.symm ▸ hh₂
  have hE1_nd1 : (E₁.gates[h₁]'hh₁_ltE1).op.isDegenerate = false := by
    rw [restrictVar_getElem_eq (by omega) x b₁ hh₁]; dsimp only
    simp only [h1_nex.1, h1_nex.2, false_and, ↓reduceIte]; exact (hred h₁ hh₁).1
  have hE1_nd2 : (E₁.gates[h₂]'hh₂_ltE1).op.isDegenerate = false := by
    rw [restrictVar_getElem_eq (by omega) x b₁ hh₂]; dsimp only
    simp only [h2_nex.1, h2_nex.2, false_and, ↓reduceIte]; exact (hred h₂ hh₂).1
  have hnot_nj1 : ¬ (n + j₁ < x) := by omega
  have hE1_r1 : (E₁.gates[h₁]'hh₁_ltE1).lhs = E₁.varCount + j₁ ∨
      (E₁.gates[h₁]'hh₁_ltE1).rhs = E₁.varCount + j₁ := by
    rw [restrictVar_getElem_eq (by omega) x b₁ hh₁, hvcE1]; dsimp only
    simp only [h1_nex.1, h1_nex.2, false_and, ↓reduceIte]
    rcases hr₁ with h | h <;> [left; right] <;> (rw [h]; simp only [hnot_nj1, ↓reduceIte]; omega)
  have hE1_r2 : (E₁.gates[h₂]'hh₂_ltE1).lhs = E₁.varCount + j₁ ∨
      (E₁.gates[h₂]'hh₂_ltE1).rhs = E₁.varCount + j₁ := by
    rw [restrictVar_getElem_eq (by omega) x b₁ hh₂, hvcE1]; dsimp only
    simp only [h2_nex.1, h2_nex.2, false_and, ↓reduceIte]
    rcases hr₂ with h | h <;> [left; right] <;> (rw [h]; simp only [hnot_nj1, ↓reduceIte]; omega)
  have hnd_two : E₂.nonDegenerateCount + 2 ≤ E₁.nonDegenerateCount := by
    have h := nonDegenerateCount_removeGate_const_two_reads E₁ hj1_ltE1 hj1_lt_h1 hh12 hh₂_ltE1
      c₁ hE1_nd1 hE1_nd2 hE1_r1 hE1_r2
    simp only [hE1_g1_deg, ↓reduceIte, Nat.add_zero] at h; exact h
  have hclean_z_E2 : ∀ z < n, gateRefCount C z ≤ 1 → CleanOneVar E₂ (shiftDown x z) := by
    intro z hz_n hz_le1
    have hzx : z ≠ x := fun h => by rw [h] at hz_le1; omega
    obtain ⟨j_z, hj_z, _, huniq_z, _, hno_2v_z⟩ :=
      lexMin_oneVar_disjoint_from_twoVar_gate hn hz hmin hz_n hz_le1
    rcases hclean_z_C1 b₁ z hz_n hz_le1 with ⟨hv_z, hout_z, hnd_z, hdeg_z⟩
    have hv_z' : shiftDown x z < E₁.varCount := hv_z
    refine ⟨hv_z', substWireInOut_ne_wire (by omega) (fun _ h => by cases h) hout_z,
      Nat.le_trans (ndGateRefCount_removeGate_le E₁ hj1_ltE1 hv_z' (fun _ h => by cases h)) hnd_z, ?_⟩
    intro g' hg' hdg' neg
    dsimp only [E₂, B2Circuit.removeGate] at hg'
    rcases List.mem_append.mp hg' with htk | hmp
    · exact hdeg_z g' (List.mem_of_mem_take htk) hdg' neg
    · rcases List.mem_map.mp hmp with ⟨g, hg_d, rfl⟩
      rcases List.mem_iff_getElem.mp hg_d with ⟨i, hi, rfl⟩
      rw [List.length_drop] at hi
      rw [List.getElem_drop] at hdg' ⊢
      let j := j₁ + 1 + i
      have hj_lt : j < C.gates.length := by rw [← hlenE1]; omega
      have hj_ltE1 : j < E₁.gates.length := hlenE1.symm ▸ hj_lt
      change (substWireInGate (E₁.varCount + j₁) (B2Out.const c₁)
        (E₁.gates[j]'hj_ltE1)).op.isDegenerate = true at hdg'
      change (substWireInGate (E₁.varCount + j₁) (B2Out.const c₁)
        (E₁.gates[j]'hj_ltE1)).toOut ≠ B2Out.wire (shiftDown x z) neg
      have hj_nex := huniq_x' j hj_lt (by omega) (by omega)
      have hE1_gj := restrictVar_getElem_eq (by omega) x b₁ hj_lt
      have hE1_gj_nd : (E₁.gates[j]'hj_ltE1).op.isDegenerate = false := by
        rw [hE1_gj]; dsimp only; simp only [hj_nex.1, hj_nex.2, false_and, ↓reduceIte]
        exact (hred j hj_lt).1
      have hreads_j1 : (E₁.gates[j]'hj_ltE1).lhs = E₁.varCount + j₁ ∨
          (E₁.gates[j]'hj_ltE1).rhs = E₁.varCount + j₁ := by
        by_contra hnr
        have hnl : (E₁.gates[j]'hj_ltE1).lhs ≠ E₁.varCount + j₁ := fun h => hnr (Or.inl h)
        have hnr' : (E₁.gates[j]'hj_ltE1).rhs ≠ E₁.varCount + j₁ := fun h => hnr (Or.inr h)
        dsimp only [substWireInGate] at hdg'
        simp only [hnl, hnr', false_and, ↓reduceIte] at hdg'
        rw [hE1_gj_nd] at hdg'; cases hdg'
      have hj_ne_jz : j ≠ j_z := by
        intro heq
        have hnz_g1 := hno_2v_z j₁ hj_x hg1_lN hg1_rN
        have hge : C.gates[j]'hj_lt = C.gates[j_z]'hj_z := by congr 1
        have hl_ne : (C.gates[j]'hj_lt).lhs ≠ n + j₁ := by rw [hge]; exact hnz_g1.1
        have hr_ne : (C.gates[j]'hj_lt).rhs ≠ n + j₁ := by rw [hge]; exact hnz_g1.2
        rw [hE1_gj, hvcE1] at hreads_j1; dsimp only at hreads_j1
        simp only [hj_nex.1, hj_nex.2, false_and, ↓reduceIte] at hreads_j1
        rcases hreads_j1 with h | h
        · exact shiftDown_ne_add (by omega) hxN hj_nex.1 hl_ne h
        · exact shiftDown_ne_add (by omega) hxN hj_nex.2 hr_ne h
      have hnz := huniq_z j hj_lt hj_ne_jz
      have hE1_nz : (E₁.gates[j]'hj_ltE1).lhs ≠ shiftDown x z ∧
          (E₁.gates[j]'hj_ltE1).rhs ≠ shiftDown x z := by
        rw [hE1_gj]; dsimp only; simp only [hj_nex.1, hj_nex.2, false_and, ↓reduceIte]
        exact ⟨shiftDown_ne_of_ne hj_nex.1 hzx hnz.1, shiftDown_ne_of_ne hj_nex.2 hzx hnz.2⟩
      exact substWireInGate_const_toOut_ne_of_nondeg (by omega) hE1_nz.1 hE1_nz.2 hE1_gj_nd hdg' neg
  exact finish_4 b₁ E₂ hwfE2 hvcE2 huE2 hcompE2 (by omega) hclean_z_E2

set_option maxHeartbeats 400000 in
private theorem zwick_elim_case3B {n : Nat} {s : Nat → Bool}
    (hn : 4 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (hmin : LexMinU2For n (symFn s) C) (hne : 0 < C.gates.length)
    {j_x j_y : Nat} (hsame : j_x ≠ j_y)
    (hfan_x_eq2 : gateRefCount C (C.gates[0]'hne).lhs = 2)
    (hfan_y_eq2 : gateRefCount C (C.gates[0]'hne).rhs = 2)
    (huniq_x : ∀ j (hj : j < C.gates.length), j ≠ 0 → j ≠ j_x →
      (C.gates[j]'hj).lhs ≠ (C.gates[0]'hne).lhs ∧
      (C.gates[j]'hj).rhs ≠ (C.gates[0]'hne).lhs)
    (huniq_y : ∀ j (hj : j < C.gates.length), j ≠ 0 → j ≠ j_y →
      (C.gates[j]'hj).lhs ≠ (C.gates[0]'hne).rhs ∧
      (C.gates[j]'hj).rhs ≠ (C.gates[0]'hne).rhs)
    (hclean_z_C2 : ∀ (b c : Bool) (z : Nat), z < n → gateRefCount C z ≤ 1 →
      CleanOneVar ((C.restrictVar (C.gates[0]'hne).lhs b).removeGate 0 (.const c))
        (shiftDown (C.gates[0]'hne).lhs z))
    (finish_3_plus_y : ∀ (b : Bool) (D : B2Circuit),
      D.WellFormed → D.varCount = n - 1 → D.EveryNonDegenerateIsU2 →
      (∀ z', z'.length = n - 1 → D.eval z' = symFn (if b then shiftSpectrum s else s) z') →
      D.nonDegenerateCount + 3 ≤ C.size →
      CleanOneVar D (shiftDown (C.gates[0]'hne).lhs (C.gates[0]'hne).rhs) →
      (∀ z < n, gateRefCount C z ≤ 1 → CleanOneVar D (shiftDown (C.gates[0]'hne).lhs z)) →
      ∃ (s' : Nat → Bool) (C_next : B2Circuit),
        ZwickSpectrum (n - 1) s' ∧ ValidU2For (n - 1) (symFn s') C_next ∧
        zwickPotential C_next + 4 ≤ zwickPotential C) :
    ∃ (s' : Nat → Bool) (C_next : B2Circuit),
      ZwickSpectrum (n - 1) s' ∧ ValidU2For (n - 1) (symFn s') C_next ∧
      zwickPotential C_next + 4 ≤ zwickPotential C := by
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinU2For_reduced hmin
  let g₀ := C.gates[0]'hne
  let x := g₀.lhs
  let y := g₀.rhs
  have hfan_x_eq2' : gateRefCount C x = 2 := hfan_x_eq2
  have hfan_y_eq2' : gateRefCount C y = 2 := hfan_y_eq2
  have hxN : x < n := hvc ▸ (hwf.2 ⟨0, hne⟩).1
  have hyN : y < n := hvc ▸ (hwf.2 ⟨0, hne⟩).2
  have hxy_ne : x ≠ y := (hred 0 hne).2.1
  have hand₀ := b2Op_isAndType_of_isU2_not_deg (hu g₀ (List.getElem_mem hne)) (hred 0 hne).1
  have hnotri := lexMin_topGate_no_triangle (by omega) hz hmin hne
  have hno_out_all : ∀ v < n, ∀ neg, C.out ≠ .wire v neg :=
    fun v hv => zwickSpectrum_no_out_input (by omega) hz hvc hcomp hv
  have hno_out_g0 := zwickSpectrum_no_out_two_var_gate (by omega) hz hwf hvc hcomp hne hxN hyN
  have hun0 : 0 < wireUses C n := by have h := (hred 0 hne).2.2; rwa [hvc, Nat.add_zero] at h
  let b_x := g₀.op.andFixLeftVal
  let c₀ := g₀.op.eval b_x false
  let s_x := if b_x then shiftSpectrum s else s
  let C₁ := C.restrictVar x b_x
  have hvc₁ : C₁.varCount = n - 1 := by rw [restrictVar_varCount_eq (by omega), hvc]
  have hwf₁ : C₁.WellFormed := C.restrictVar_wellFormed hwf (hvc ▸ hxN) b_x
  have hu₁ : C₁.EveryNonDegenerateIsU2 :=
    C.restrictVar_everyNonDeg_isU2 (C.isU2_implies_everyNonDeg hu) x b_x
  have hcomp₁ : ∀ z', z'.length = n - 1 → C₁.eval z' = symFn s_x z' := by
    intro z' hz'len
    rw [C.restrictVar_eval hwf (hvc ▸ hxN) b_x (by rw [hvc]; exact hz'len),
      hcomp _ (insertBit_length hz'len hxN), symFn_insertBit s z' x b_x (by omega)]
    dsimp only [s_x]; cases b_x <;> rfl
  have hnd₁ : C₁.nonDegenerateCount + gateRefCount C x ≤ C.size :=
    C.restrictVar_nonDegenerateCount_le (hvc ▸ hxN) (by omega) b_x
  have hlen₁ : C₁.gates.length = C.gates.length := restrictVar_gates_length (by omega) x b_x
  have h0_lt₁ : 0 < C₁.gates.length := hlen₁.symm ▸ hne
  have hC1_g0 : C₁.gates[0]'h0_lt₁ =
      ⟨g₀.op.fixLeft b_x, shiftDown x (if x = 0 then 1 else 0), shiftDown x y⟩ := by
    rw [restrictVar_getElem_eq (by omega) x b_x hne]; dsimp only
    have h1 : (C.gates[0]'hne).lhs = x := rfl
    have h2 : (C.gates[0]'hne).rhs ≠ x := hxy_ne.symm
    simp only [h1, h2, and_false, ↓reduceIte]; rfl
  have hC1_g0_deg : (C₁.gates[0]'h0_lt₁).op.isDegenerate = true := by
    rw [hC1_g0]; exact B2Op.fixLeft_isDegenerate _ _
  have hrep0_eval : ∀ z, z.length = C₁.varCount →
      (B2Out.const c₀).eval (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z)) =
      (C₁.gates[0]'h0_lt₁).op.eval
        (OracleCircuit.lookup (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z))
          (C₁.gates[0]'h0_lt₁).lhs)
        (OracleCircuit.lookup (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z))
          (C₁.gates[0]'h0_lt₁).rhs) := by
    intro z _
    rw [hC1_g0]; dsimp only [B2Out.eval]; rw [B2Op.eval_fixLeft]
    exact (B2Op.andFixLeft_spec hand₀ _).symm
  let C₂ := C₁.removeGate 0 (.const c₀)
  have hwf₂ : C₂.WellFormed := C₁.removeGate_wellFormed hwf₁ h0_lt₁ rfl
  have hvc₂ : C₂.varCount = n - 1 := hvc₁
  have hu₂ : C₂.EveryNonDegenerateIsU2 := C₁.removeGate_everyNonDeg_isU2 hu₁ h0_lt₁ (.const c₀)
  have hcomp₂ : ∀ z', z'.length = n - 1 → C₂.eval z' = symFn s_x z' := fun z' hz'len => by
    rw [C₁.removeGate_eval hwf₁ h0_lt₁ rfl hrep0_eval z' (hvc₁ ▸ hz'len)]
    exact hcomp₁ z' hz'len
  obtain ⟨jh, hjh, hreads_n⟩ := exists_consumer_gate_of_wireUses_pos hun0 hno_out_g0
  have hjh_pos : 0 < jh := by
    by_contra h0; have hjh0 : jh = 0 := by omega
    subst hjh0; dsimp only [g₀, x, y] at hxN hyN; rcases hreads_n with h | h <;> omega
  have hjh_ne_x : (C.gates[jh]'hjh).lhs ≠ x ∧ (C.gates[jh]'hjh).rhs ≠ x := by
    constructor <;> intro h <;> exact hnotri jh hjh ⟨hreads_n, by simp [g₀, x, h]⟩
  have hjh_lt₁ : jh < C₁.gates.length := hlen₁.symm ▸ hjh
  have hC1_gjh_nd : (C₁.gates[jh]'hjh_lt₁).op.isDegenerate = false := by
    rw [restrictVar_getElem_eq (by omega) x b_x hjh]; dsimp only
    simp only [hjh_ne_x.1, hjh_ne_x.2, false_and, ↓reduceIte]; exact (hred jh hjh).1
  have hnot_nx : ¬ (n < x) := by omega
  have hC1_gjh_reads : (C₁.gates[jh]'hjh_lt₁).lhs = C₁.varCount + 0 ∨
      (C₁.gates[jh]'hjh_lt₁).rhs = C₁.varCount + 0 := by
    rw [restrictVar_getElem_eq (by omega) x b_x hjh, hvc₁, Nat.add_zero]; dsimp only
    simp only [hjh_ne_x.1, hjh_ne_x.2, false_and, ↓reduceIte]
    rcases hreads_n with h | h <;> [left; right] <;> rw [h] <;> simp [hnot_nx]
  have hnd₂ : C₂.nonDegenerateCount + 1 ≤ C₁.nonDegenerateCount := by
    have h := C₁.nonDegenerateCount_removeGate_const_reads h0_lt₁ hjh_pos hjh_lt₁ c₀
      hC1_gjh_nd hC1_gjh_reads
    simp only [hC1_g0_deg, ↓reduceIte, Nat.add_zero] at h; exact h
  have hclean_y_C1 : CleanOneVar C₁ (shiftDown x y) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hvc₁]; dsimp only [shiftDown]; split_ifs <;> omega
    · intro neg ho
      rw [restrictVar_out_eq (by omega)] at ho
      cases hco : C.out with
      | const c => rw [hco] at ho; cases ho
      | wire idx sgn =>
          rw [hco] at ho
          by_cases hix : idx = x
          · simp only [hix, ↓reduceIte] at ho; cases ho
          · simp only [hix, ↓reduceIte, B2Out.wire.injEq] at ho
            have hiy : idx ≠ y := fun heq => hno_out_all y hyN sgn (by rw [hco, heq])
            exact shiftDown_ne_of_ne hix hxy_ne.symm hiy ho.1
    · have h1 := ndGateRefCount_restrictVar_le (by omega : 2 ≤ C.varCount) hxy_ne.symm b_x
      have hsp : C.gates = C.gates[0]'hne :: C.gates.drop 1 := by
        have h := List.drop_eq_getElem_cons hne; simpa using h
      have hle1 : (C.gates.filter fun g => !g.op.isDegenerate &&
          decide ((g.lhs = y ∨ g.rhs = y) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)).length ≤ 1 := by
        rw [hsp, List.filter_cons]
        have h0_f : (!g₀.op.isDegenerate &&
            decide ((g₀.lhs = y ∨ g₀.rhs = y) ∧ g₀.lhs ≠ x ∧ g₀.rhs ≠ x)) = false := by
          have : g₀.lhs = x := rfl; simp [this]
        change ((if (!g₀.op.isDegenerate &&
            decide ((g₀.lhs = y ∨ g₀.rhs = y) ∧ g₀.lhs ≠ x ∧ g₀.rhs ≠ x)) = true
            then g₀ :: _ else _)).length ≤ 1
        rw [h0_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub : ((C.gates.drop 1).filter fun g => !g.op.isDegenerate &&
            decide ((g.lhs = y ∨ g.rhs = y) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)).length ≤
            ((C.gates.drop 1).filter fun g => decide (g.lhs = y ∨ g.rhs = y)).length := by
          induction (C.gates.drop 1) with
          | nil => simp
          | cons g rest ih =>
              simp only [List.filter_cons]
              by_cases hr : g.lhs = y ∨ g.rhs = y
              · simp only [decide_eq_true hr, ↓reduceIte, List.length_cons]
                split_ifs <;> (try simp only [List.length_cons]) <;> omega
              · have hf : (!g.op.isDegenerate &&
                    decide ((g.lhs = y ∨ g.rhs = y) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)) = false := by
                  cases g.op.isDegenerate <;> simp [hr]
                simp only [hf, decide_eq_false hr, Bool.false_eq_true, ↓reduceIte]; exact ih
        have hdrop1 : ((C.gates.drop 1).filter fun g => decide (g.lhs = y ∨ g.rhs = y)).length = 1 := by
          dsimp only [gateRefCount] at hfan_y_eq2'
          rw [hsp, List.filter_cons, decide_eq_true (Or.inr (rfl : (C.gates[0]'hne).rhs = y))] at hfan_y_eq2'
          simp only [↓reduceIte, List.length_cons] at hfan_y_eq2'; omega
        omega
      have h1' : ndGateRefCount C₁ (shiftDown x y) ≤
          (C.gates.filter fun g => !g.op.isDegenerate &&
            decide ((g.lhs = y ∨ g.rhs = y) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)).length := h1
      omega
    · apply restrictVar_deg_toOut_ne (by omega) hred hxy_ne.symm b_x
      intro j hj
      constructor
      · rintro ⟨hlx, hry⟩
        by_cases hj0 : j = 0
        · subst hj0; exact fixLeft_andFixLeftVal_isConst hand₀
        · have h1 : j = j_x := by
            by_contra hne1; exact (huniq_x j hj hj0 hne1).1 hlx
          have h2 : j = j_y := by
            by_contra hne2; exact (huniq_y j hj hj0 hne2).2 hry
          exact absurd (h1.symm.trans h2) hsame
      · rintro ⟨hrx, hly⟩
        by_cases hj0 : j = 0
        · subst hj0; exact absurd hrx hxy_ne.symm
        · have h1 : j = j_x := by
            by_contra hne1; exact (huniq_x j hj hj0 hne1).2 hrx
          have h2 : j = j_y := by
            by_contra hne2; exact (huniq_y j hj hj0 hne2).1 hly
          exact absurd (h1.symm.trans h2) hsame
  have hclean_y_C2 : CleanOneVar C₂ (shiftDown x y) := by
    apply cleanOneVar_removeGate_zero_const h0_lt₁ hclean_y_C1 c₀
    intro j hj₁ hj_pos hreads_vc
    have hj : j < C.gates.length := by rw [← hlen₁]; exact hj₁
    rw [restrictVar_getElem_eq (by omega) x b_x hj] at hreads_vc ⊢
    dsimp only at hreads_vc ⊢
    have hsh_dummy_ne : (if (if x = 0 then 1 else 0) < x then (if x = 0 then 1 else 0)
        else (if x = 0 then 1 else 0) - 1) ≠ n - 1 := shiftDown_dummy_ne_pred hn
    have hnot_x : (C.gates[j]'hj).lhs ≠ x ∧ (C.gates[j]'hj).rhs ≠ x := by
      constructor
      · intro hlx
        by_cases hrx : (C.gates[j]'hj).rhs = x
        · simp only [hlx, hrx, and_self, ↓reduceIte, hvc₁] at hreads_vc
          rcases hreads_vc with h | h <;> exact hsh_dummy_ne h
        · simp only [hlx, hrx, and_false, ↓reduceIte, hvc₁] at hreads_vc
          rcases hreads_vc with h | h
          · exact hsh_dummy_ne h
          · have hrn : (C.gates[j]'hj).rhs = n := eq_n_of_shiftDown_eq_pred (by omega) hxN h
            exact hnotri j hj ⟨Or.inr hrn, Or.inl hlx⟩
      · intro hrx
        by_cases hlx : (C.gates[j]'hj).lhs = x
        · simp only [hlx, hrx, and_self, ↓reduceIte, hvc₁] at hreads_vc
          rcases hreads_vc with h | h <;> exact hsh_dummy_ne h
        · simp only [hlx, hrx, false_and, ↓reduceIte, hvc₁] at hreads_vc
          rcases hreads_vc with h | h
          · have hln : (C.gates[j]'hj).lhs = n := eq_n_of_shiftDown_eq_pred (by omega) hxN h
            exact hnotri j hj ⟨Or.inl hln, Or.inr (Or.inl hrx)⟩
          · exact hsh_dummy_ne h
    simp only [hnot_x.1, hnot_x.2, false_and, ↓reduceIte, hvc₁] at hreads_vc ⊢
    have hrn : (C.gates[j]'hj).lhs = n ∨ (C.gates[j]'hj).rhs = n := by
      rcases hreads_vc with h | h
      · exact Or.inl (eq_n_of_shiftDown_eq_pred (by omega) hxN h)
      · exact Or.inr (eq_n_of_shiftDown_eq_pred (by omega) hxN h)
    have hny : (C.gates[j]'hj).lhs ≠ y ∧ (C.gates[j]'hj).rhs ≠ y := by
      constructor <;> intro h <;> exact hnotri j hj ⟨hrn, by simp [g₀, y, h]⟩
    exact ⟨shiftDown_ne_of_ne hnot_x.1 hxy_ne.symm hny.1,
           shiftDown_ne_of_ne hnot_x.2 hxy_ne.symm hny.2⟩
  exact finish_3_plus_y b_x C₂ hwf₂ hvc₂ hu₂ hcomp₂ (by omega) hclean_y_C2 (hclean_z_C2 b_x c₀)

set_option maxHeartbeats 800000 in
/-- **Core Inductive `4n` Gate-Elimination Step (`n ≥ 4`):**
For any `n ≥ 4`, `ZwickSpectrum n s`, and lexicographically minimal `U_2` circuit `C` computing
`symFn s`, there exists a restricted spectrum `s'` (`ZwickSpectrum (n - 1) s'`) and a valid `U_2`
circuit `C_next` on `n - 1` variables computing `symFn s'` such that
`zwickPotential C_next + 4 ≤ zwickPotential C`. -/
theorem zwick_elim_step_four {n : Nat} {s : Nat → Bool}
    (hn : 4 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (hmin : LexMinU2For n (symFn s) C) :
    ∃ (s' : Nat → Bool) (C_next : B2Circuit),
      ZwickSpectrum (n - 1) s' ∧
      ValidU2For (n - 1) (symFn s') C_next ∧
      zwickPotential C_next + 4 ≤ zwickPotential C := by
  have hwf := hmin.1.1
  have hvc := hmin.1.2.1
  have hu := hmin.1.2.2.1
  have hcomp := hmin.1.2.2.2
  have hred := lexMinU2For_reduced hmin
  have hpos := zwickSpectrum_u2_size_pos (n := n) (by omega) hz ⟨C, hvc, hwf, hu⟩ hcomp
  have hne : 0 < C.gates.length := hpos
  let g₀ := C.gates[0]'hne
  let x := g₀.lhs
  let y := g₀.rhs
  have hxN : x < n := hvc ▸ (hwf.2 ⟨0, hne⟩).1
  have hyN : y < n := hvc ▸ (hwf.2 ⟨0, hne⟩).2
  have hxy_ne : x ≠ y := (hred 0 hne).2.1
  have hand₀ := b2Op_isAndType_of_isU2_not_deg (hu g₀ (List.getElem_mem hne)) (hred 0 hne).1
  have hfan := topGate_inputs_fanout_ge_two (by omega) hz C hwf hvc hred hu hcomp hne
  have hfan_x : 2 ≤ gateRefCount C x := hfan.1
  have hfan_y : 2 ≤ gateRefCount C y := hfan.2
  have hnotri := lexMin_topGate_no_triangle (by omega) hz hmin hne
  have hno_out_all : ∀ v < n, ∀ neg, C.out ≠ .wire v neg :=
    fun v hv => zwickSpectrum_no_out_input (by omega) hz hvc hcomp hv
  have hno_out_g0 := zwickSpectrum_no_out_two_var_gate (by omega) hz hwf hvc hcomp hne hxN hyN
  have hun0 : 0 < wireUses C n := by have h := (hred 0 hne).2.2; rwa [hvc, Nat.add_zero] at h
  -- Helper: finish from a valid intermediate circuit D on (n - 1) vars (with nonDeg ≤ C.size - 4),
  -- preserving any existing 1-variable z if `hasOneVar C = 1`!
  have finish_4 : ∀ (b : Bool) (D : B2Circuit),
      let s' := if b then shiftSpectrum s else s
      D.WellFormed → D.varCount = n - 1 → D.EveryNonDegenerateIsU2 →
      (∀ z', z'.length = n - 1 → D.eval z' = symFn s' z') →
      D.nonDegenerateCount + 4 ≤ C.size →
      (∀ z < n, gateRefCount C z ≤ 1 → CleanOneVar D (shiftDown x z)) →
      ∃ (s' : Nat → Bool) (C_next : B2Circuit),
        ZwickSpectrum (n - 1) s' ∧ ValidU2For (n - 1) (symFn s') C_next ∧
        zwickPotential C_next + 4 ≤ zwickPotential C := by
    intro b D s' hwfD hvcD huD hcompD hndD hclean_z
    have hz' : ZwickSpectrum (n - 1) s' := by
      dsimp only [s']; split_ifs
      · exact zwickSpectrum_restrict_true hz
      · exact zwickSpectrum_restrict_false hz
    let Ds := D.simplify
    have hvalid_s : ValidU2For (n - 1) (symFn s') Ds :=
      ⟨D.simplify_wellFormed hwfD, D.simplify_varCount.trans hvcD, D.simplify_isU2 huD,
       fun z' hz'len => by rw [D.simplify_eval hwfD (hvcD ▸ hz'len)]; exact hcompD z' hz'len⟩
    refine ⟨s', Ds, hz', hvalid_s, ?_⟩
    by_cases h1v : hasOneVar C = 1
    · obtain ⟨z, hz_lt, hz_le1⟩ := (hasOneVar_eq_one_iff C).mp h1v
      have h1 := simplify_cleanOneVar_bound _ D (Nat.le_refl _) hwfD (shiftDown x z)
        (hclean_z z (hvc ▸ hz_lt) hz_le1)
      have hzpD : zwickPotential Ds ≤ D.nonDegenerateCount - 1 := h1
      have hnd_pos : 1 ≤ D.nonDegenerateCount := by
        have hpos_d := zwickSpectrum_u2_size_pos (n := n - 1) (by omega) hz'
          ⟨Ds, hvalid_s.2.1, hvalid_s.1, hvalid_s.2.2.1⟩ hvalid_s.2.2.2
        have hle : Ds.size ≤ D.nonDegenerateCount := D.simplify_size_le_nonDegenerate
        dsimp only [U2Circuit.size] at hpos_d; omega
      dsimp only [zwickPotential] at hzpD ⊢; rw [h1v]
      omega
    · have h0v : hasOneVar C = 0 := by have := hasOneVar_le_one C; omega
      have h1 := zwickPotential_le_size Ds
      have h2 : Ds.size ≤ D.nonDegenerateCount := D.simplify_size_le_nonDegenerate
      dsimp only [zwickPotential] at h1 ⊢; rw [h0v]; omega
  -- Helper: finish from a valid intermediate circuit D on (n - 1) vars (with nonDeg ≤ C.size - 3)
  -- that ALREADY has a clean 1-var y' = shiftDown x y (and preserves any existing 1-var z' ≠ y')!
  have finish_3_plus_y : ∀ (b : Bool) (D : B2Circuit),
      let s' := if b then shiftSpectrum s else s
      D.WellFormed → D.varCount = n - 1 → D.EveryNonDegenerateIsU2 →
      (∀ z', z'.length = n - 1 → D.eval z' = symFn s' z') →
      D.nonDegenerateCount + 3 ≤ C.size →
      CleanOneVar D (shiftDown x y) →
      (∀ z < n, gateRefCount C z ≤ 1 → CleanOneVar D (shiftDown x z)) →
      ∃ (s' : Nat → Bool) (C_next : B2Circuit),
        ZwickSpectrum (n - 1) s' ∧ ValidU2For (n - 1) (symFn s') C_next ∧
        zwickPotential C_next + 4 ≤ zwickPotential C := by
    intro b D s' hwfD hvcD huD hcompD hndD hclean_y hclean_z
    have hz' : ZwickSpectrum (n - 1) s' := by
      dsimp only [s']; split_ifs
      · exact zwickSpectrum_restrict_true hz
      · exact zwickSpectrum_restrict_false hz
    by_cases h1v : hasOneVar C = 1
    · obtain ⟨z, hz_lt, hz_le1⟩ := (hasOneVar_eq_one_iff C).mp h1v
      have hz_n : z < n := hvc ▸ hz_lt
      have hzx : z ≠ x := fun h => by rw [h] at hz_le1; omega
      have hzy : z ≠ y := fun h => by rw [h] at hz_le1; omega
      have hsh_ne : shiftDown x z ≠ shiftDown x y := by
        dsimp only [shiftDown]; split_ifs <;> omega
      obtain ⟨D_out, hwf_o, hvc_o, hu_o, hcomp_o, hzp_o⟩ :=
        simplify_twoCleanOneVars_bound (m := n - 1) (by omega) hz' _ D (Nat.le_refl _)
          hwfD hvcD huD hcompD (shiftDown x z) (shiftDown x y) hsh_ne
          (hclean_z z hz_n hz_le1) hclean_y
      refine ⟨s', D_out, hz', ⟨hwf_o, hvc_o, hu_o, hcomp_o⟩, ?_⟩
      have hnd_ge2 : 2 ≤ D.nonDegenerateCount := by
        let Ds := D.simplify
        have h2n := u2_zwickSym_warmup_two_n_bound (n - 1) s' hz'
          ⟨Ds, D.simplify_varCount.trans hvcD, D.simplify_wellFormed hwfD, D.simplify_isU2 huD⟩
          (fun z' hz'len => by rw [U2Circuit.eval, D.simplify_eval hwfD (hvcD ▸ hz'len)]; exact hcompD z' hz'len)
        have hle : Ds.size ≤ D.nonDegenerateCount := D.simplify_size_le_nonDegenerate
        dsimp only [U2Circuit.size] at h2n; omega
      dsimp only [zwickPotential] at hzp_o ⊢; rw [h1v]
      omega
    · have h0v : hasOneVar C = 0 := by have := hasOneVar_le_one C; omega
      let Ds := D.simplify
      have hvalid_s : ValidU2For (n - 1) (symFn s') Ds :=
        ⟨D.simplify_wellFormed hwfD, D.simplify_varCount.trans hvcD, D.simplify_isU2 huD,
         fun z' hz'len => by rw [D.simplify_eval hwfD (hvcD ▸ hz'len)]; exact hcompD z' hz'len⟩
      have h1 : zwickPotential Ds ≤ D.nonDegenerateCount - 1 :=
        simplify_cleanOneVar_bound _ D (Nat.le_refl _) hwfD (shiftDown x y) hclean_y
      refine ⟨s', Ds, hz', hvalid_s, ?_⟩
      dsimp only [zwickPotential] at h1 ⊢; rw [h0v]
      have hnd_pos : 1 ≤ D.nonDegenerateCount := by
        have hpos_d := zwickSpectrum_u2_size_pos (n := n - 1) (by omega) hz'
          ⟨Ds, D.simplify_varCount.trans hvcD, D.simplify_wellFormed hwfD, D.simplify_isU2 huD⟩
          hvalid_s.2.2.2
        have hle := D.simplify_size_le_nonDegenerate
        change 1 ≤ D.simplify.size at hpos_d
        omega
      omega
  -- Helper: CleanOneVar for any existing 1-variable z after `C₁ = C.restrictVar x b`
  have hclean_z_C1 : ∀ (b : Bool) (z : Nat) (hz_n : z < n) (hz_le1 : gateRefCount C z ≤ 1),
      CleanOneVar (C.restrictVar x b) (shiftDown x z) := by
    intro b z hz_n hz_le1
    have hzx : z ≠ x := fun h => by rw [h] at hz_le1; omega
    obtain ⟨j_z, hj_z, _, huniq_z, hno_in_z, _⟩ :=
      lexMin_oneVar_disjoint_from_twoVar_gate hn hz hmin hz_n hz_le1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [restrictVar_varCount_eq (by omega), hvc]; dsimp only [shiftDown]; split_ifs <;> omega
    · intro neg h
      rw [restrictVar_out_eq (by omega)] at h
      cases ho : C.out with
      | const c => rw [ho] at h; cases h
      | wire idx sgn =>
          rw [ho] at h
          by_cases hix : idx = x
          · simp only [hix, ↓reduceIte] at h; cases h
          · simp only [hix, ↓reduceIte, B2Out.wire.injEq] at h
            have hiz : idx ≠ z := fun heq => hno_out_all z hz_n sgn (by rw [ho, heq])
            have hsh_ne : (if idx < x then idx else idx - 1) ≠ shiftDown x z := by
              dsimp only [shiftDown]; split_ifs <;> omega
            exact hsh_ne h.1
    · have h1 := ndGateRefCount_restrictVar_le (by omega : 2 ≤ C.varCount) hzx b
      have h2 : (C.gates.filter fun g => !g.op.isDegenerate &&
          decide ((g.lhs = z ∨ g.rhs = z) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)).length ≤
          gateRefCount C z := by
        dsimp only [gateRefCount]
        induction C.gates with
        | nil => simp
        | cons g rest ih =>
            simp only [List.filter_cons]
            by_cases hr : g.lhs = z ∨ g.rhs = z
            · simp only [decide_eq_true hr, ↓reduceIte, List.length_cons]
              split_ifs <;> (try simp only [List.length_cons]) <;> omega
            · have hf : (!g.op.isDegenerate &&
                  decide ((g.lhs = z ∨ g.rhs = z) ∧ g.lhs ≠ x ∧ g.rhs ≠ x)) = false := by
                cases g.op.isDegenerate <;> simp [hr]
              simp only [hf, decide_eq_false hr, Bool.false_eq_true, ↓reduceIte]
              exact ih
      omega
    · apply restrictVar_deg_toOut_ne (by omega) hred hzx b
      intro j hj
      constructor
      · rintro ⟨hlx, hrz⟩
        by_cases hjz : j = j_z
        · subst hjz; exact absurd hlx (hno_in_z x hxN hzx.symm).1
        · exact absurd hrz (huniq_z j hj hjz).2
      · rintro ⟨hrx, hlz⟩
        by_cases hjz : j = j_z
        · subst hjz; exact absurd hrx (hno_in_z x hxN hzx.symm).2
        · exact absurd hlz (huniq_z j hj hjz).1
  -- Helper: CleanOneVar for any existing 1-variable z after `C₂ = (C.restrictVar x b).removeGate 0 (.const c)`
  have hclean_z_C2 : ∀ (b c : Bool) (z : Nat) (hz_n : z < n) (hz_le1 : gateRefCount C z ≤ 1),
      CleanOneVar ((C.restrictVar x b).removeGate 0 (.const c)) (shiftDown x z) := by
    intro b c z hz_n hz_le1
    have hzx : z ≠ x := fun h => by rw [h] at hz_le1; omega
    obtain ⟨j_z, hj_z, _, huniq_z, hno_in_z, hno_2v_z⟩ :=
      lexMin_oneVar_disjoint_from_twoVar_gate hn hz hmin hz_n hz_le1
    have h0_lt₁ : 0 < (C.restrictVar x b).gates.length := by
      rw [restrictVar_gates_length (by omega)]; exact hne
    apply cleanOneVar_removeGate_zero_const h0_lt₁ (hclean_z_C1 b z hz_n hz_le1) c
    intro j hj₁ hj_pos hreads_vc
    have hj : j < C.gates.length := by rw [← restrictVar_gates_length (by omega) x b]; exact hj₁
    have hvc₁ : (C.restrictVar x b).varCount = n - 1 := by
      rw [restrictVar_varCount_eq (by omega), hvc]
    rw [restrictVar_getElem_eq (by omega) x b hj] at hreads_vc ⊢
    dsimp only at hreads_vc ⊢
    -- Gate j in C₁ cannot read BOTH (n - 1) and (shiftDown x z)
    have hj_ne_jz : j ≠ j_z := by
      intro heq
      have hge : C.gates[j]'hj = C.gates[j_z]'hj_z := by congr 1
      have hnz_x := hno_in_z x hxN hzx.symm
      have hnz_g0 := hno_2v_z 0 hne hxN hyN
      rw [Nat.add_zero] at hnz_g0
      have hnx_j : (C.gates[j]'hj).lhs ≠ x ∧ (C.gates[j]'hj).rhs ≠ x := by
        rw [hge]; exact hnz_x
      have hng0_j : (C.gates[j]'hj).lhs ≠ n ∧ (C.gates[j]'hj).rhs ≠ n := by
        rw [hge]; exact hnz_g0
      simp only [hnx_j.1, hnx_j.2, false_and, ↓reduceIte, hvc₁] at hreads_vc
      rcases hreads_vc with h | h
      · exact shiftDown_ne_add (k := 0) (by omega) hxN hnx_j.1 (by omega) h
      · exact shiftDown_ne_add (k := 0) (by omega) hxN hnx_j.2 (by omega) h
    have hnot_z := huniq_z j hj hj_ne_jz
    -- Also check that `dummy` shifted isn't `shiftDown x z`? Wait: if g read x, dummy could equal z,
    -- BUT if g read x, then its other pin would have to be n (to read C₁.varCount = n - 1 after shift),
    -- which violates TOP-GATE NO-TRIANGLE (`hnotri`)!!
    have hnot_x : (C.gates[j]'hj).lhs ≠ x ∧ (C.gates[j]'hj).rhs ≠ x := by
      have hsh_dummy_ne : (if (if x = 0 then 1 else 0) < x then (if x = 0 then 1 else 0)
          else (if x = 0 then 1 else 0) - 1) ≠ n - 1 := by split_ifs <;> omega
      constructor
      · intro hlx
        by_cases hrx : (C.gates[j]'hj).rhs = x
        · simp only [hlx, hrx, and_self, ↓reduceIte, hvc₁] at hreads_vc
          rcases hreads_vc with h | h <;> exact hsh_dummy_ne h
        · simp only [hlx, hrx, and_false, ↓reduceIte, hvc₁] at hreads_vc
          rcases hreads_vc with h | h
          · exact hsh_dummy_ne h
          · have hrn : (C.gates[j]'hj).rhs = n := by split_ifs at h <;> omega
            exact hnotri j hj ⟨Or.inr hrn, Or.inl hlx⟩
      · intro hrx
        by_cases hlx : (C.gates[j]'hj).lhs = x
        · simp only [hlx, hrx, and_self, ↓reduceIte, hvc₁] at hreads_vc
          rcases hreads_vc with h | h <;> exact hsh_dummy_ne h
        · simp only [hlx, hrx, false_and, ↓reduceIte, hvc₁] at hreads_vc
          rcases hreads_vc with h | h
          · have hln : (C.gates[j]'hj).lhs = n := by split_ifs at h <;> omega
            exact hnotri j hj ⟨Or.inl hln, Or.inr (Or.inl hrx)⟩
          · exact hsh_dummy_ne h
    simp only [hnot_x.1, hnot_x.2, false_and, ↓reduceIte]
    constructor <;> (dsimp only [shiftDown]; split_ifs <;> omega)
  -- Prepare standard restriction C₁ = C.restrictVar x b_x (blocking g₀ on x!)
  let b_x := g₀.op.andFixLeftVal
  let c₀ := g₀.op.eval b_x false
  let s_x := if b_x then shiftSpectrum s else s
  let C₁ := C.restrictVar x b_x
  have hvc₁ : C₁.varCount = n - 1 := by rw [restrictVar_varCount_eq (by omega), hvc]
  have hwf₁ : C₁.WellFormed := C.restrictVar_wellFormed hwf (hvc ▸ hxN) b_x
  have hu₁ : C₁.EveryNonDegenerateIsU2 :=
    C.restrictVar_everyNonDeg_isU2 (C.isU2_implies_everyNonDeg hu) x b_x
  have hcomp₁ : ∀ z', z'.length = n - 1 → C₁.eval z' = symFn s_x z' := by
    intro z' hz'len
    rw [C.restrictVar_eval hwf (hvc ▸ hxN) b_x (by rw [hvc]; exact hz'len),
      hcomp _ (insertBit_length hz'len hxN), symFn_insertBit s z' x b_x (by omega)]
    dsimp only [s_x]; cases b_x <;> rfl
  have hnd₁ : C₁.nonDegenerateCount + gateRefCount C x ≤ C.size :=
    C.restrictVar_nonDegenerateCount_le (hvc ▸ hxN) (by omega) b_x
  -- ============ CASE 1: d(x) ≥ 4 ============
  by_cases hfan4 : 4 ≤ gateRefCount C x
  · exact finish_4 b_x C₁ hwf₁ hvc₁ hu₁ hcomp₁ (by omega) (hclean_z_C1 b_x)
  -- Prepare C₂ = C₁.removeGate 0 (.const c₀) (shared by Cases 2, 3A, 3B!)
  have hlen₁ : C₁.gates.length = C.gates.length := restrictVar_gates_length (by omega) x b_x
  have h0_lt₁ : 0 < C₁.gates.length := hlen₁.symm ▸ hne
  have hC1_g0 : C₁.gates[0]'h0_lt₁ =
      ⟨g₀.op.fixLeft b_x, shiftDown x (if x = 0 then 1 else 0), shiftDown x y⟩ := by
    rw [restrictVar_getElem_eq (by omega) x b_x hne]; dsimp only
    have h1 : (C.gates[0]'hne).lhs = x := rfl
    have h2 : (C.gates[0]'hne).rhs ≠ x := hxy_ne.symm
    simp only [h1, h2, and_false, ↓reduceIte]; rfl
  have hC1_g0_deg : (C₁.gates[0]'h0_lt₁).op.isDegenerate = true := by
    rw [hC1_g0]; exact B2Op.fixLeft_isDegenerate _ _
  have hrep0_eval : ∀ z, z.length = C₁.varCount →
      (B2Out.const c₀).eval (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z)) =
      (C₁.gates[0]'h0_lt₁).op.eval
        (OracleCircuit.lookup (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z))
          (C₁.gates[0]'h0_lt₁).lhs)
        (OracleCircuit.lookup (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z))
          (C₁.gates[0]'h0_lt₁).rhs) := by
    intro z _
    rw [hC1_g0]; dsimp only [B2Out.eval]; rw [B2Op.eval_fixLeft]
    exact (B2Op.andFixLeft_spec hand₀ _).symm
  let C₂ := C₁.removeGate 0 (.const c₀)
  have hwf₂ : C₂.WellFormed := C₁.removeGate_wellFormed hwf₁ h0_lt₁ rfl
  have hvc₂ : C₂.varCount = n - 1 := hvc₁
  have hu₂ : C₂.EveryNonDegenerateIsU2 := C₁.removeGate_everyNonDeg_isU2 hu₁ h0_lt₁ (.const c₀)
  have hcomp₂ : ∀ z', z'.length = n - 1 → C₂.eval z' = symFn s_x z' := fun z' hz'len => by
    rw [C₁.removeGate_eval hwf₁ h0_lt₁ rfl hrep0_eval z' (hvc₁ ▸ hz'len)]
    exact hcomp₁ z' hz'len
  -- ============ CASE 2: d(x) = 3 ============
  by_cases hfan3 : 3 ≤ gateRefCount C x
  · obtain ⟨jh, hjh, hreads_n⟩ := exists_consumer_gate_of_wireUses_pos hun0 hno_out_g0
    have hjh_pos : 0 < jh := by
      by_contra h0; have hjh0 : jh = 0 := by omega
      subst hjh0; dsimp only [g₀, x, y] at hxN hyN; rcases hreads_n with h | h <;> omega
    have hjh_ne_x : (C.gates[jh]'hjh).lhs ≠ x ∧ (C.gates[jh]'hjh).rhs ≠ x := by
      constructor <;> intro h <;> exact hnotri jh hjh ⟨hreads_n, by simp [g₀, x, h]⟩
    have hjh_lt₁ : jh < C₁.gates.length := hlen₁.symm ▸ hjh
    have hC1_gjh_nd : (C₁.gates[jh]'hjh_lt₁).op.isDegenerate = false := by
      rw [restrictVar_getElem_eq (by omega) x b_x hjh]; dsimp only
      simp only [hjh_ne_x.1, hjh_ne_x.2, false_and, ↓reduceIte]; exact (hred jh hjh).1
    have hC1_gjh_reads : (C₁.gates[jh]'hjh_lt₁).lhs = C₁.varCount + 0 ∨
        (C₁.gates[jh]'hjh_lt₁).rhs = C₁.varCount + 0 := by
      rw [restrictVar_getElem_eq (by omega) x b_x hjh, hvc₁, Nat.add_zero]; dsimp only
      simp only [hjh_ne_x.1, hjh_ne_x.2, false_and, ↓reduceIte]
      have hnot : ¬ (n < x) := by omega
      rcases hreads_n with h | h <;> [left; right] <;> rw [h] <;> simp [hnot]
    have hnd₂ : C₂.nonDegenerateCount + 1 ≤ C₁.nonDegenerateCount := by
      have h := C₁.nonDegenerateCount_removeGate_const_reads h0_lt₁ hjh_pos hjh_lt₁ c₀
        hC1_gjh_nd hC1_gjh_reads
      simp only [hC1_g0_deg, ↓reduceIte, Nat.add_zero] at h; exact h
    exact finish_4 b_x C₂ hwf₂ hvc₂ hu₂ hcomp₂ (by omega) (hclean_z_C2 b_x c₀)
  -- ============ NOW d(x) = 2! ============
  -- Also check if d(y) ≥ 3 (by symmetric argument on y, swap roles of x and y!)
  -- Even simpler: let's split on d(y) ≥ 3 directly using the exact same Case 1 / Case 2 on y!
  have hfan_x_eq2 : gateRefCount C x = 2 := by omega
  by_cases hfan_y3 : 3 ≤ gateRefCount C y
  · exact zwick_elim_case_y_ge3 hn hz hmin hne hfan_y3
  -- ============ NOW d(x) = 2 AND d(y) = 2! ============
  have hfan_y_eq2 : gateRefCount C y = 2 := by omega
  -- Find the unique second gates j_x > 0 reading x and j_y > 0 reading y
  have hex_second : ∀ (w : Nat), gateRefCount C w = 2 →
      ((C.gates[0]'hne).lhs = w ∨ (C.gates[0]'hne).rhs = w) →
      ∃ j₁, ∃ hj₁ : j₁ < C.gates.length, 0 < j₁ ∧
        ((C.gates[j₁]'hj₁).lhs = w ∨ (C.gates[j₁]'hj₁).rhs = w) ∧
        (∀ j (hj : j < C.gates.length), j ≠ 0 → j ≠ j₁ →
          (C.gates[j]'hj).lhs ≠ w ∧ (C.gates[j]'hj).rhs ≠ w) := by
    intro w hw2 h0w
    have hsp : C.gates = C.gates[0]'hne :: C.gates.drop 1 := by
      have h1 := List.drop_eq_getElem_cons hne; simpa using h1
    have hdrop1 : ((C.gates.drop 1).filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length = 1 := by
      dsimp only [gateRefCount] at hw2
      rw [hsp, List.filter_cons, decide_eq_true h0w] at hw2
      simp only [↓reduceIte, List.length_cons] at hw2; omega
    let Ctail : B2Circuit := ⟨C.varCount, C.gates.drop 1, C.out⟩
    obtain ⟨k, hk, hrk, hunk⟩ := gateRefCount_eq_one_exists_unique (C := Ctail) hdrop1
    have hlen_d : (C.gates.drop 1).length = C.gates.length - 1 := List.length_drop
    have hk1 : k + 1 < C.gates.length := by dsimp only [Ctail] at hk; omega
    have hget : (Ctail.gates[k]'hk) = C.gates[k + 1]'hk1 := by
      dsimp only [Ctail]; rw [List.getElem_drop]; congr 1; omega
    refine ⟨k + 1, hk1, Nat.zero_lt_succ k, hget ▸ hrk, ?_⟩
    intro j hj hj0 hjk
    have hj' : j - 1 < Ctail.gates.length := by dsimp only [Ctail]; omega
    have hget' : Ctail.gates[j - 1]'hj' = C.gates[j]'hj := by
      dsimp only [Ctail]; rw [List.getElem_drop]; congr 1; omega
    have := hunk (j - 1) hj' (by omega)
    rwa [hget'] at this
  obtain ⟨j_x, hj_x, hj_x_pos, hr_jx, huniq_x⟩ := hex_second x hfan_x_eq2 (Or.inl rfl)
  obtain ⟨j_y, hj_y, hj_y_pos, hr_jy, huniq_y⟩ := hex_second y hfan_y_eq2 (Or.inr rfl)
  -- Split: CASE 3A (j_x = j_y) vs CASE 3B (j_x ≠ j_y)!
  by_cases hsame : j_x = j_y
  · -- ============ CASE 3A: j_x = j_y (both x and y feed g₀ and g₁ = C.gates[j_x]) ============
    subst hsame
    let j₁ := j_x
    let g₁ := C.gates[j₁]'hj_x
    have hg₁_ne_lr : g₁.lhs ≠ g₁.rhs := (hred j₁ hj_x).2.1
    have hg₁_pins : (g₁.lhs = x ∧ g₁.rhs = y) ∨ (g₁.lhs = y ∧ g₁.rhs = x) := by
      rcases hr_jx with h1 | h1 <;> rcases hr_jy with h2 | h2
      · exact absurd (h1.symm.trans h2) hxy_ne
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact absurd (h1.symm.trans h2) hxy_ne
    have hand₁ := b2Op_isAndType_of_isU2_not_deg (hu g₁ (List.getElem_mem hj_x)) (hred j₁ hj_x).1
    have hg1_lN : g₁.lhs < n := by rcases hg₁_pins with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
    have hg1_rN : g₁.rhs < n := by rcases hg₁_pins with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
    have hno_out_g1 := zwickSpectrum_no_out_two_var_gate (by omega) hz hwf hvc hcomp hj_x hg1_lN hg1_rN
    -- Subcase 3A-1: gateRefCount C n ≥ 2 (g₀ has ≥ 2 children!)
    by_cases hdg0 : 2 ≤ gateRefCount C n
    · obtain ⟨h₁, h₂, hh₁, hh₂, hh12, hr₁, hr₂⟩ := exists_two_consumer_gates hdg0
      have hh1_pos : 0 < h₁ := by
        by_contra h0; have heq : h₁ = 0 := by omega
        subst heq; dsimp only [g₀, x, y] at hxN hyN; rcases hr₁ with h | h <;> omega
      have hh2_pos : 0 < h₂ := by omega
      have hne_x_of_n : ∀ j (hj : j < C.gates.length),
          ((C.gates[j]'hj).lhs = n ∨ (C.gates[j]'hj).rhs = n) →
          (C.gates[j]'hj).lhs ≠ x ∧ (C.gates[j]'hj).rhs ≠ x := by
        intro j hj hrn
        constructor <;> intro h <;> exact hnotri j hj ⟨hrn, by simp [g₀, x, h]⟩
      have h1_nex := hne_x_of_n h₁ hh₁ hr₁
      have h2_nex := hne_x_of_n h₂ hh₂ hr₂
      have hh₁_lt₁ : h₁ < C₁.gates.length := hlen₁.symm ▸ hh₁
      have hh₂_lt₁ : h₂ < C₁.gates.length := hlen₁.symm ▸ hh₂
      have hC1_nd1 : (C₁.gates[h₁]'hh₁_lt₁).op.isDegenerate = false := by
        rw [restrictVar_getElem_eq (by omega) x b_x hh₁]; dsimp only
        simp only [h1_nex.1, h1_nex.2, false_and, ↓reduceIte]; exact (hred h₁ hh₁).1
      have hC1_nd2 : (C₁.gates[h₂]'hh₂_lt₁).op.isDegenerate = false := by
        rw [restrictVar_getElem_eq (by omega) x b_x hh₂]; dsimp only
        simp only [h2_nex.1, h2_nex.2, false_and, ↓reduceIte]; exact (hred h₂ hh₂).1
      have hnot_nx : ¬ (n < x) := by omega
      have hC1_r1 : (C₁.gates[h₁]'hh₁_lt₁).lhs = C₁.varCount + 0 ∨
          (C₁.gates[h₁]'hh₁_lt₁).rhs = C₁.varCount + 0 := by
        rw [restrictVar_getElem_eq (by omega) x b_x hh₁, hvc₁, Nat.add_zero]; dsimp only
        simp only [h1_nex.1, h1_nex.2, false_and, ↓reduceIte]
        rcases hr₁ with h | h <;> [left; right] <;> rw [h] <;> simp [hnot_nx]
      have hC1_r2 : (C₁.gates[h₂]'hh₂_lt₁).lhs = C₁.varCount + 0 ∨
          (C₁.gates[h₂]'hh₂_lt₁).rhs = C₁.varCount + 0 := by
        rw [restrictVar_getElem_eq (by omega) x b_x hh₂, hvc₁, Nat.add_zero]; dsimp only
        simp only [h2_nex.1, h2_nex.2, false_and, ↓reduceIte]
        rcases hr₂ with h | h <;> [left; right] <;> rw [h] <;> simp [hnot_nx]
      have hnd_two : C₂.nonDegenerateCount + 2 ≤ C₁.nonDegenerateCount := by
        have h := nonDegenerateCount_removeGate_const_two_reads C₁ h0_lt₁ hh1_pos hh12 hh₂_lt₁
          c₀ hC1_nd1 hC1_nd2 hC1_r1 hC1_r2
        simp only [hC1_g0_deg, ↓reduceIte, Nat.add_zero] at h; exact h
      exact finish_4 b_x C₂ hwf₂ hvc₂ hu₂ hcomp₂ (by omega) (hclean_z_C2 b_x c₀)
    -- Subcase 3A-2: gateRefCount C (n + j₁) ≥ 2 (g₁ has ≥ 2 children!)
    by_cases hdg1 : 2 ≤ gateRefCount C (n + j₁)
    · exact zwick_elim_case3A2 hn hz hmin hne hj_x hfan_x_eq2 huniq_x hg₁_pins hdg1
        hclean_z_C1 finish_4
    -- Subcase 3A-3: d(g₀) = 1 AND d(g₁) = 1!
    · exact zwick_elim_case3A3 hn hz hmin hne hj_x hj_x_pos hfan_x_eq2 hfan_y_eq2
        huniq_x huniq_y hg₁_pins hdg0 hdg1 hclean_z_C2 finish_3_plus_y
  · -- ============ CASE 3B: j_x ≠ j_y (g₀(x, y), g_x(x, u), g_y(y, v) are 3 distinct gates!) ============
    exact zwick_elim_case3B hn hz hmin hne hsame hfan_x_eq2 hfan_y_eq2 huniq_x huniq_y
      hclean_z_C2 finish_3_plus_y

/-! ## Section 3: Zwick (`1991`) `4n - 9` Lower Bound Induction -/

/-- **Zwick (`1991`) Main Potential Lower Bound:**
For every `n : Nat`, every spectrum `s` satisfying `ZwickSpectrum n s`, and every valid `U_2`
circuit `C` on `n` variables computing `symFn s`, `4 * n - 9 ≤ zwickPotential C`. -/
theorem zwick91_potential_four_n_lower_bound :
    ∀ (n : Nat) (s : Nat → Bool), ZwickSpectrum n s →
      ∀ (C : B2Circuit), ValidU2For n (symFn s) C →
      4 * n - 9 ≤ zwickPotential C := by
  intro n
  induction n with
  | zero => intro _ _ _ _; simp
  | succ m ih =>
      cases m with
      | zero => intro _ _ _ _; simp
      | succ k =>
          cases k with
          | zero => intro _ _ _ _; simp
          | succ r =>
              cases r with
              | zero =>
                  intro s hz C hvalid
                  exact (zwick_n3_potential_ge_three hz hvalid).1
              | succ q =>
                  intro s hz C hvalid
                  obtain ⟨Cm, hmin, hzp_le⟩ := exists_lexMinU2For hvalid
                  obtain ⟨s', C_next, hz', hvalid', hstep⟩ :=
                    zwick_elim_step_four (n := q + 4) (by omega) hz hmin
                  have hih := ih s' hz' C_next hvalid'
                  omega

/-- **Zwick (`1991`) `4n - 9` Unconditional Circuit Lower Bound for Admissible Symmetric Functions:**
Every `U2Circuit n` computing `symFn s` (where `ZwickSpectrum n s`) has size at least `4 * n - 9`. -/
theorem zwick91_symFn_four_n_lower_bound (n : Nat) (s : Nat → Bool)
    (hz : ZwickSpectrum n s) (C : U2Circuit n) (hcomp : C.Computes (symFn s)) :
    4 * n - 9 ≤ C.size := by
  have h1 := zwick91_potential_four_n_lower_bound n s hz C.circuit
    ⟨C.wellFormed, C.varCount_eq, C.isU2, hcomp⟩
  have h2 := zwickPotential_le_size C.circuit
  dsimp only [U2Circuit.size]; omega

/-- **Zwick (`1991`) `4n - 9` Unconditional Circuit Lower Bound for `MOD_3^r` (`r < 3`):**
Every `U2Circuit n` computing `mod3Fn r` has size at least `4 * n - 9`. -/
theorem zwick91_mod3_four_n_lower_bound (n r : Nat) (hr : r < 3)
    (C : U2Circuit n) (hcomp : C.Computes (mod3Fn r)) :
    4 * n - 9 ≤ C.size :=
  zwick91_symFn_four_n_lower_bound n (fun k => decide (k % 3 = r))
    (mod3_zwickSpectrum n r hr) C hcomp

end PNP.Zwick91
