/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CK14GateElimSubstCore

/-!
# Chen–Kabanets (2014) Gate-Elimination Potential Shrinkage Core (`Lemmas 3.1 & 4.1`)

Formalizes the one-step `U_2` and `B_2` potential shrinkage lemmas of Ruiwen Chen and Valentine
Kabanets, *Correlation Bounds and `#SAT` Algorithms for Small Linear-Size Circuits* (ECCC Report
No. 184, 2014, `https://eccc.weizmann.ac.il/report/2014/184/`; COCOON 2015, LNCS pp. 211–222,
`https://doi.org/10.1007/978-3-319-21398-9_17`; *Theoretical Computer Science* 654, pp. 2–10,
2016, `https://doi.org/10.1016/j.tcs.2016.05.005`), building on `PNP.CK14GateElimSubstCore`:

1. **One-Step `U_2` Concentrated Shrinkage (`Lemma 3.1`, `Section 3`):**
   - Defines `u2ShrinkLabel?`, `applyStepRaw`, `applyStep`, and proves **`Lemma 3.1`**
     (`ck14_lemma3_1_u2_shrink`: `Δμ ≥ 3` and `𝔼[Δμ] ≥ 4` for `μ ≥ 4`, collapsing `0 < μ < 4`
     directly to `μ = 0`).
2. **One-Step `B_2` Concentrated Shrinkage (`Lemma 4.1`, `Section 4`):**
   - Defines `substXorVar` and `b2ShrinkLabel?`, and proves **`Lemma 4.1`**
     (`ck14_lemma4_1_b2_shrink`: `Δμ ≥ 3` and `𝔼[Δμ] ≥ 7/2` for `μ > 4`, collapsing
     `0 < μ ≤ 4` directly to `μ = 0`).

Inline one-sided Azuma supermartingale concentration (`Lemmas 2.4, 3.2–3.3, 4.2`) and exact
deterministic `#SAT` running times are formalized in `PNP.CK14SharpSATCountTheorem`.
-/

set_option autoImplicit false

namespace PNP.CK14GateElimShrinkCore

open PNP.NearMaxCircuitAndLinearBounds
open PNP.CK14GateElimSubstCore

/-! ## Section 3: Shared Elimination Helpers & `U_2` One-Step Shrinkage (`Lemma 3.1`) -/

section U2Shrinkage

/-- Branching query label for CK14 generalized (`U_2`) and generalized parity (`B_2`) trees. -/
inductive B2StepLabel where
  -- Single-variable query `x_i`.
  | var (i : Nat)
  -- `U_2` / `B_2` `AND`-type twig query `op(x_i, x_j)`.
  | twig (op : B2Op) (i j : Nat)
  -- Affine parity query `f(x) = c ⊕ ⊕_{i ∈ supp} x_i` with chosen substitution pivot `pivot ∈ supp`.
  | parity (f : XorForm) (pivot : Nat)
  deriving DecidableEq, Repr

/-- Boolean evaluation of a `B2StepLabel` on input word `z`. -/
def B2StepLabel.eval (z : Word) : B2StepLabel → Bool
  | .var i => z.getD i false
  | .twig op i j => op.eval (z.getD i false) (z.getD j false)
  | .parity f _ => evalXorForm f z

/-- Variable indices eliminated (rendered inactive) along any branch of `lbl`. -/
def B2StepLabel.eliminatedVars : B2StepLabel → List Nat
  | .var i => [i]
  | .twig _ i j => [i, j]
  | .parity _ p => [p]

/-- Syntactic well-formedness of a `B2StepLabel` over `n` variables. -/
def B2StepLabel.wellFormed (n : Nat) : B2StepLabel → Prop
  | .var i => i < n
  | .twig op i j => op.isAndType = true ∧ i < n ∧ j < n ∧ i ≠ j
  | .parity f p => f.supp.Pairwise (· < ·) ∧ 2 ≤ f.supp.length ∧ p ∈ f.supp ∧ ∀ i ∈ f.supp, i < n

/-- Predicate selecting labels allowed in standard `U_2` generalized decision trees (`var` or `twig`). -/
def B2StepLabel.isU2Label : B2StepLabel → Bool
  | .var _ => true
  | .twig _ _ _ => true
  | .parity _ _ => false

/-- Substitution of input variable `p` by `(f \ {p}) ⊕ b` in `C` without shifting `varCount`. -/
def substXorVar (C : B2Circuit) (p : Nat) (f : XorForm) (b : Bool) : B2Circuit :=
  let xs := f.supp.erase p
  let c := xor f.const b
  match xs with
  | [] => if C.varCount ≤ 1 then ⟨C.varCount, [], .const c⟩ else C.restrictVarKeep p c
  | [q] => C.substVarKeep p q c
  | _ :: _ :: _ =>
      let chain := buildXorChain C.varCount ⟨xs, c⟩
      let C₁ := prependGates C chain
      C₁.substVarKeep p (C.varCount + chain.length - 1) false

/-- One `Rule (1)` constant-gate elimination step: remove the first `isConst` gate. -/
def elimConstStep (D : B2Circuit) : Option B2Circuit :=
  match (List.range D.gates.length).find? (fun j =>
      match D.gates[j]? with | some g => g.op.isConst | none => false) with
  | none => none
  | some j =>
      match D.gates[j]? with
      | some g => some (D.removeGate j (.const g.op.f00))
      | none => none

/-- Exhaustively propagate `isConst` gates up to `k` steps (`Rule (1)`). -/
def elimConstFuel : Nat → B2Circuit → B2Circuit
  | 0, D => D
  | k + 1, D => match elimConstStep D with | none => D | some D' => elimConstFuel k D'

/-- Exhaustively eliminate all `isConst` gates before full `simplifyCK14`. -/
def elimConstGates (D : B2Circuit) : B2Circuit :=
  elimConstFuel D.gates.length D

/-- Raw pre-simplification step for one `B2StepLabel` outcome `b` (shared by `U_2` and `B_2`). -/
def applyStepRaw (C : B2Circuit) (lbl : B2StepLabel) (b : Bool) : B2Circuit :=
  match lbl with
  | .var i =>
      if C.varCount ≤ 1 then ⟨C.varCount, [], .const (C.eval [b])⟩
      else elimConstGates (C.restrictVarKeep i b)
  | .twig op i j =>
      match (List.range C.gates.length).find? (fun k =>
          match C.gates[k]? with | some g => g.op == op && g.lhs == i && g.rhs == j | none => false) with
      | some k => elimConstGates (C.removeGate k (.const b))
      | none => elimConstGates C
  | .parity f p =>
      let findU := (List.range C.gates.length).find? (fun k =>
        match C.gates[k]? with
        | some g => g.op.isAndType || (g.op.isLinearXor && 2 ≤ wireUses C (C.varCount + k))
        | none => false)
      let matchPin (w : Nat) : Bool :=
        if C.varCount ≤ w then match xorCone? C (w - C.varCount) with
          | some (fc, _) => fc.supp == f.supp | none => false
        else false
      let jOpt : Option Nat :=
        match findU with
        | some u => match C.gates[u]? with
          | some gu =>
              if gu.op.isLinearXor then match xorCone? C u with
                | some (fc, _) => if fc.supp == f.supp then some u else none | none => none
              else if matchPin gu.lhs then some (gu.lhs - C.varCount)
              else if matchPin gu.rhs then some (gu.rhs - C.varCount) else none
          | none => none
        | none => none
      let jFinal := match jOpt with
        | some j => some j
        | none => (List.range C.gates.length).reverse.find? (fun j =>
            match xorCone? C j with | some (fc, _) => fc.supp == f.supp | none => false)
      let C1 := match jFinal with
        | some j => match xorCone? C j with
          | some (fc, gs) => dropDeadGates (C.removeGate j (.const (xor b (xor f.const fc.const)))) (sortDescUnique gs)
          | none => C
        | none => C
      elimConstGates (substXorVar C1 p f b)

/-- Full Chen–Kabanets restriction + simplification step `C ↦ simplifyCK14 (applyStepRaw C lbl b)`. -/
def applyStep (C : B2Circuit) (lbl : B2StepLabel) (b : Bool) : B2Circuit :=
  simplifyCK14 (applyStepRaw C lbl b)

/-! ### Constant-Gate Cascade Lemmas (`OneConst` & `TwoConst`) & `U_2` Shrinkage (`Lemma 3.1`) -/

private theorem isConst_isDegenerate {op : B2Op} (hc : op.isConst = true) : op.isDegenerate = true := by
  rcases op with ⟨a, b, c, d⟩; revert hc; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem isConst_eval {op : B2Op} (hc : op.isConst = true) (x y : Bool) : op.eval x y = op.f00 := by
  rcases op with ⟨a, b, c, d⟩; revert hc; cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> decide

private theorem substWireInGate_const_isConst {k : Nat} {b : Bool} {g : B2Gate} (hc : g.op.isConst = true) :
    (substWireInGate k (.const b) g).op.isConst = true := by
  have hfl : ∀ op : B2Op, op.isConst = true → (op.fixLeft b).isConst = true := fun op h => by
    rcases op with ⟨a, b0, c, d⟩; revert h; cases a <;> cases b0 <;> cases c <;> cases d <;> cases b <;> decide
  have hfr : ∀ op : B2Op, op.isConst = true → (op.fixRight b).isConst = true := fun op h => by
    rcases op with ⟨a, b0, c, d⟩; revert h; cases a <;> cases b0 <;> cases c <;> cases d <;> cases b <;> decide
  dsimp only [substWireInGate]
  by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k
  · simp [hl, hr, constOp_isConst]
  · simp [hl, hr, hfl g.op hc]
  · simp [hl, hr, hfr g.op hc]
  · simp [hl, hr, hc]

private theorem fixLeftRight_isConst (op : B2Op) (c1 c2 : Bool) :
    ((op.fixLeft c1).fixRight c2).isConst = true ∧ ((op.fixRight c1).fixLeft c2).isConst = true := by
  rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases c1 <;> cases c2 <;> decide

private theorem isAndType_of_isU2_not_deg {op : B2Op} (hu : op.isU2 = true) (hnd : op.isDegenerate = false) :
    op.isAndType = true := by
  rcases op with ⟨a, b, c, d⟩; revert hu hnd; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem wireUses_pos_iff (D : B2Circuit) (w : Nat) :
    0 < wireUses D w ↔
      (∃ (q : Nat) (hq : q < D.gates.length), (D.gates[q]'hq).lhs = w ∨ (D.gates[q]'hq).rhs = w) ∨
      (∃ neg, D.out = .wire w neg) := by
  dsimp only [wireUses]
  constructor
  · intro h
    by_cases hsum : (D.gates.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum = 0
    · rw [hsum, Nat.zero_add] at h
      cases ho : D.out with
      | const _ => rw [ho] at h; simp at h
      | wire idx neg => rw [ho] at h; by_cases heq : idx = w
                        · exact Or.inr ⟨neg, by rw [heq]⟩
                        · simp [heq] at h
    · have hne0 : ∃ g ∈ D.gates, g.lhs = w ∨ g.rhs = w := by
        by_contra hnone
        exact hsum (sum_map_eq_zero_of_all _ _ fun g hg => by
          simp [show g.lhs ≠ w from fun h1 => hnone ⟨g, hg, Or.inl h1⟩,
            show g.rhs ≠ w from fun h1 => hnone ⟨g, hg, Or.inr h1⟩])
      rcases hne0 with ⟨g, hg, hor⟩; rcases List.mem_iff_getElem.mp hg with ⟨q, hq, rfl⟩
      exact Or.inl ⟨q, hq, hor⟩
  · rintro (⟨q, hq, hor⟩ | ⟨neg, ho⟩)
    · have hle : (if (D.gates[q]'hq).lhs = w then 1 else 0) + (if (D.gates[q]'hq).rhs = w then 1 else 0) ≤
          (D.gates.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩)
      rcases hor with h | h <;> simp only [h, ↓reduceIte] at hle <;> omega
    · rw [ho]; simp

private theorem mem_varConsumersAux_iff (v : Nat) : ∀ (idx : Nat) (gs : List B2Gate) (q : Nat),
    q ∈ varConsumersAux v idx gs ↔
      idx ≤ q ∧ ∃ hq : q - idx < gs.length, (gs[q - idx]'hq).lhs = v ∨ (gs[q - idx]'hq).rhs = v := by
  intro idx gs; induction gs generalizing idx with
  | nil => intro q; simp [varConsumersAux]
  | cons g gs ih =>
      let ggs := g :: gs
      intro q; dsimp only [varConsumersAux]; split_ifs with hreads
      · constructor
        · intro h; rcases List.mem_cons.mp h with rfl | h'
          · exact ⟨Nat.le_refl _, by simp, by simp [hreads]⟩
          · obtain ⟨hle, hlen, hr⟩ := (ih (idx + 1) q).mp h'
            have h1 : q - idx < ggs.length := by simp only [ggs, List.length_cons]; omega
            have h2 : ggs[q - idx]'h1 = gs[q - (idx + 1)]'hlen := by
              obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le hle
              simp only [ggs, show q - idx = d + 1 by omega, show q - (idx + 1) = d by omega, List.getElem_cons_succ]
            exact ⟨Nat.le_of_lt hle, h1, h2 ▸ hr⟩
        · rintro ⟨hle, hlen, hr⟩
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · exact List.mem_cons_self
          · refine List.mem_cons_of_mem _ ((ih (idx + 1) q).mpr ⟨hlt, by
              simp only [List.length_cons] at hlen; omega, ?_⟩)
            have h2 : ggs[q - idx]'hlen = gs[q - (idx + 1)]'(by
                simp only [List.length_cons] at hlen; omega) := by
              obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le hlt
              simp only [ggs, show q - idx = d + 1 by omega, show q - (idx + 1) = d by omega, List.getElem_cons_succ]
            exact h2 ▸ hr
      · constructor
        · intro h; obtain ⟨hle, hlen, hr⟩ := (ih (idx + 1) q).mp h
          have h1 : q - idx < ggs.length := by simp only [ggs, List.length_cons]; omega
          have h2 : ggs[q - idx]'h1 = gs[q - (idx + 1)]'hlen := by
            obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le hle
            simp only [ggs, show q - idx = d + 1 by omega, show q - (idx + 1) = d by omega, List.getElem_cons_succ]
          exact ⟨Nat.le_of_lt hle, h1, h2 ▸ hr⟩
        · rintro ⟨hle, hlen, hr⟩
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · simp only [Nat.sub_self, List.getElem_cons_zero] at hr; exact absurd hr hreads
          · refine (ih (idx + 1) q).mpr ⟨hlt, by simp only [List.length_cons] at hlen; omega, ?_⟩
            have h2 : ggs[q - idx]'hlen = gs[q - (idx + 1)]'(by
                simp only [List.length_cons] at hlen; omega) := by
              obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le hlt
              simp only [ggs, show q - idx = d + 1 by omega, show q - (idx + 1) = d by omega, List.getElem_cons_succ]
            exact h2 ▸ hr

private theorem mem_varConsumers_iff {C : B2Circuit} {v q : Nat} :
    q ∈ varConsumers C v ↔ ∃ hq : q < C.gates.length, (C.gates[q]'hq).lhs = v ∨ (C.gates[q]'hq).rhs = v := by
  dsimp only [varConsumers]; rw [mem_varConsumersAux_iff]
  exact ⟨fun ⟨_, h⟩ => by simpa using h, fun h => ⟨Nat.zero_le _, by simpa using h⟩⟩

private theorem nonDeg_removeGate_of_const_drops {D : B2Circuit} {j : Nat} (hj : j < D.gates.length)
    (c : Bool) (hdeg_j : (D.gates[j]'hj).op.isDegenerate = true) (S : List Nat) (hpw : S.Pairwise (· < ·))
    (hS : ∀ q ∈ S, j < q ∧ ∃ hq : q < D.gates.length, (D.gates[q]'hq).op.isDegenerate = false ∧
      ((D.gates[q]'hq).lhs = D.varCount + j ∨ (D.gates[q]'hq).rhs = D.varCount + j)) :
    (D.removeGate j (.const c)).nonDegenerateCount + S.length ≤ D.nonDegenerateCount := by
  dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.removeGate]
  have hsplit : D.gates = D.gates.take j ++ D.gates[j]'hj :: D.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j D.gates; rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
  let tail := D.gates.drop (j + 1); let S' := S.map (· - (j + 1))
  have hpw' : S'.Pairwise (· < ·) := List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun {x y} hx hy _ => by have := (hS x hx).1; have := (hS y hy).1; show x - (j + 1) < y - (j + 1); omega) hpw)
  have hdrop := nonDeg_drop_count (substWireInGate (D.varCount + j) (.const c))
    (substWireInGate_const_pres_deg (D.varCount + j) c) tail S' hpw' fun k hk => by
      rcases List.mem_map.mp hk with ⟨q, hq_mem, rfl⟩; obtain ⟨hjq, hq, hnd_q, hreads⟩ := hS q hq_mem
      have hk_len : q - (j + 1) < tail.length := by dsimp only [tail]; rw [List.length_drop]; omega
      have hget : tail[q - (j + 1)]'hk_len = D.gates[q]'hq := by
        dsimp only [tail]; rw [List.getElem_drop]; congr 1; omega
      refine ⟨hk_len, hget ▸ hnd_q, ?_⟩; rw [hget]; dsimp only [substWireInGate]
      by_cases hl : (D.gates[q]'hq).lhs = D.varCount + j <;> by_cases hr : (D.gates[q]'hq).rhs = D.varCount + j
      · simp only [hl, hr, and_self, ↓reduceIte]; exact constOp_isDegenerate _
      · simp only [hl, hr, and_false, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
      · simp only [hl, hr, false_and, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
      · rcases hreads with h | h <;> [exact absurd h hl; exact absurd h hr]
  have hS_len : S'.length = S.length := List.length_map ..
  rw [List.filter_append, List.length_append]
  conv_rhs => rw [hsplit, List.filter_append, List.filter_cons, List.length_append]
  simp only [hdeg_j, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; dsimp only [tail] at hdrop; omega

private theorem find?_range_lt_spec {p : Nat → Bool} :
    ∀ (m j : Nat), (List.range m).find? p = some j → j < m ∧ p j = true ∧ ∀ i < j, p i = false := by
  intro m; induction m with
  | zero => intro _ h; simp at h
  | succ m ih =>
      intro j h; rw [List.range_succ, List.find?_append] at h
      cases hf : (List.range m).find? p with
      | some k =>
          rw [hf] at h; injection h with hkj; subst hkj
          obtain ⟨hk, hpk, hmin⟩ := ih k hf; exact ⟨Nat.lt_succ_of_lt hk, hpk, hmin⟩
      | none =>
          rw [hf] at h; dsimp only [Option.or, List.find?] at h
          by_cases hpm : p m = true
          · simp only [hpm] at h; injection h with hmj; subst hmj
            exact ⟨Nat.lt_succ_self _, hpm, fun i hi => Bool.eq_false_iff.mpr fun ht => by
              have hm := List.find?_eq_none.mp hf i (List.mem_range.mpr hi); simp [ht] at hm⟩
          · have hpf : p m = false := Bool.eq_false_iff.mpr hpm
            simp only [hpf] at h; cases h

private theorem elimConstStep_spec {D D' : B2Circuit} (hstep : elimConstStep D = some D') :
    ∃ (j : Nat) (hj : j < D.gates.length),
      (D.gates[j]'hj).op.isConst = true ∧
      (∀ i (hi : i < j), (D.gates[i]'(Nat.lt_trans hi hj)).op.isConst = false) ∧
      D' = D.removeGate j (.const (D.gates[j]'hj).op.f00) ∧
      D'.varCount = D.varCount ∧ D'.size + 1 = D.size ∧
      D'.nonDegenerateCount ≤ D.nonDegenerateCount ∧
      (D.WellFormed → D'.WellFormed) ∧
      (D.IsU2 → D'.IsU2) ∧
      (∀ i ∈ activeVars D', i ∈ activeVars D) ∧
      (D.WellFormed → ∀ z : Word, z.length = D.varCount → D'.eval z = D.eval z) ∧
      (∀ b, D.out = .const b → D'.out = .const b) := by
  dsimp only [elimConstStep] at hstep
  cases hf : (List.range D.gates.length).find? (fun j =>
      match D.gates[j]? with | some g => g.op.isConst | none => false) with
  | none => rw [hf] at hstep; cases hstep
  | some j =>
      obtain ⟨hj, hc_true, hmin_p⟩ := find?_range_lt_spec D.gates.length j hf
      rw [List.getElem?_eq_getElem hj] at hc_true
      have hmin : ∀ i (hi : i < j), (D.gates[i]'(Nat.lt_trans hi hj)).op.isConst = false := fun i hi => by
        have := hmin_p i hi; rw [List.getElem?_eq_getElem (Nat.lt_trans hi hj)] at this; exact this
      rw [hf] at hstep; dsimp only at hstep; rw [List.getElem?_eq_getElem hj] at hstep; dsimp only at hstep
      injection hstep with hD'; subst hD'
      have hnd := nonDeg_removeGate_of_const_drops hj (D.gates[j]'hj).op.f00 (isConst_isDegenerate hc_true)
        [] List.Pairwise.nil (fun _ h => by cases h)
      rw [List.length_nil, Nat.add_zero] at hnd
      refine ⟨j, hj, hc_true, hmin, rfl, rfl, D.removeGate_size hj (.const _), hnd,
        fun hwf => D.removeGate_wellFormed hwf hj (rep := .const _) rfl, fun hu => removeGate_isU2 hj (.const _) hu,
        activeVars_subset_removeGate hj (fun _ _ h => by cases h), fun hwf z hz => ?_, fun b hb => ?_⟩
      · refine D.removeGate_eval hwf hj (rep := .const _) rfl (fun _ _ => (isConst_eval hc_true _ _).symm) z hz
      · dsimp only [B2Circuit.removeGate, substWireInOut]; rw [hb]

private theorem elimConstGates_step {D D' : B2Circuit} (hstep : elimConstStep D = some D') :
    elimConstGates D = elimConstGates D' := by
  obtain ⟨_, _, _, _, _, _, hsz, _, _, _, _, _, _⟩ := elimConstStep_spec hstep
  dsimp only [elimConstGates, B2Circuit.size] at hsz ⊢
  rw [← hsz, elimConstFuel, hstep]

private theorem elimConstGates_spec (D : B2Circuit) (hwf : D.WellFormed) :
    let D' := elimConstGates D
    D'.varCount = D.varCount ∧ D'.size ≤ D.size ∧ D'.WellFormed ∧
    D'.nonDegenerateCount ≤ D.nonDegenerateCount ∧ (D.IsU2 → D'.IsU2) ∧
    (∀ i ∈ activeVars D', i ∈ activeVars D) ∧
    (∀ z : Word, z.length = D.varCount → D'.eval z = D.eval z) ∧
    (∀ b, D.out = .const b → D'.out = .const b) := by
  have hfuel : ∀ k (D₀ : B2Circuit), D₀.WellFormed → D₀.gates.length ≤ k →
      let D' := elimConstFuel k D₀
      D'.varCount = D₀.varCount ∧ D'.size ≤ D₀.size ∧ D'.WellFormed ∧
      D'.nonDegenerateCount ≤ D₀.nonDegenerateCount ∧ (D₀.IsU2 → D'.IsU2) ∧
      (∀ i ∈ activeVars D', i ∈ activeVars D₀) ∧
      (∀ z : Word, z.length = D₀.varCount → D'.eval z = D₀.eval z) ∧
      (∀ b, D₀.out = .const b → D'.out = .const b) := by
    intro k; induction k with
    | zero =>
        exact fun D₀ hwf0 _ => ⟨rfl, Nat.le_refl _, hwf0, Nat.le_refl _, id, fun _ h => h, fun _ _ => rfl, fun _ h => h⟩
    | succ k ih =>
        intro D₀ hwf0 hk; dsimp only [elimConstFuel]; cases hs : elimConstStep D₀ with
        | none => exact ⟨rfl, Nat.le_refl _, hwf0, Nat.le_refl _, id, fun _ h => h, fun _ _ => rfl, fun _ h => h⟩
        | some D₁ =>
            obtain ⟨_, _, _, _, _, hvc1, hsz1, hnd1, hwf1, hu1, hav1, hev1, ho1⟩ := elimConstStep_spec hs
            have hwf1' := hwf1 hwf0
            obtain ⟨hvc2, hsz2, hwf2, hnd2, hu2, hav2, hev2, ho2⟩ :=
              ih D₁ hwf1' (by dsimp only [B2Circuit.size] at hsz1; omega)
            exact ⟨hvc2.trans hvc1, le_trans hsz2 (by dsimp only [B2Circuit.size] at hsz1 ⊢; omega), hwf2,
              le_trans hnd2 hnd1, fun hu => hu2 (hu1 hu), fun i hi => hav1 i (hav2 i hi),
              fun z hz => (hev2 z (hvc1 ▸ hz)).trans (hev1 hwf0 z hz), fun b hb => ho2 b (ho1 b hb)⟩
  exact hfuel D.gates.length D hwf (Nat.le_refl _)

private theorem find?_range_min_spec {p : Nat → Bool} :
    ∀ (m : Nat) {k : Nat}, k < m → p k = true → (∀ i < k, p i = false) →
      (List.range m).find? p = some k := by
  intro m; induction m with
  | zero => intro _ hk; cases hk
  | succ m ih =>
      intro k hk hpk hmin; rw [List.range_succ, List.find?_append]
      by_cases hkm : k < m
      · rw [ih hkm hpk hmin]; rfl
      · have heq : k = m := by omega
        subst heq
        have hnone : (List.range k).find? p = none :=
          List.find?_eq_none.mpr fun i hi => by rw [hmin i (List.mem_range.mp hi)]; decide
        rw [hnone]; simp [hpk]

private theorem elimConstStep_of_min {D : B2Circuit} {k : Nat} (hk : k < D.gates.length)
    (hc : (D.gates[k]'hk).op.isConst = true)
    (hmin : ∀ i (hi : i < k), (D.gates[i]'(Nat.lt_trans hi hk)).op.isConst = false) :
    elimConstStep D = some (D.removeGate k (.const (D.gates[k]'hk).op.f00)) := by
  dsimp only [elimConstStep]
  let p : Nat → Bool := fun j => match D.gates[j]? with | some g => g.op.isConst | none => false
  have hpk : p k = true := by dsimp only [p]; rw [List.getElem?_eq_getElem hk]; exact hc
  have hpm : ∀ i < k, p i = false := fun i hi => by
    dsimp only [p]; rw [List.getElem?_eq_getElem (Nat.lt_trans hi hk)]; exact hmin i hi
  show (match (List.range D.gates.length).find? p with | none => none | some j => _) = _
  rw [find?_range_min_spec D.gates.length hk hpk hpm]
  dsimp only; rw [List.getElem?_eq_getElem hk]

private theorem wireUses_pos_removeGate_const_gt {D : B2Circuit} (hwf : D.WellFormed)
    {j k : Nat} (hj : j < D.gates.length) (hk : k < D.gates.length) (hjk : j < k) (c : Bool)
    (hwu : 0 < wireUses D (D.varCount + k)) :
    0 < wireUses (D.removeGate j (.const c)) ((D.removeGate j (.const c)).varCount + (k - 1)) := by
  change 0 < wireUses (D.removeGate j (.const c)) (D.varCount + (k - 1))
  rcases (wireUses_pos_iff D (D.varCount + k)).mp hwu with ⟨q, hq, hor⟩ | ⟨neg, ho⟩
  · have hkq : k < q := by have := hwf.2 ⟨q, hq⟩; dsimp only at this; rcases hor with h | h <;> omega
    have hq1_lt : q - 1 < (D.removeGate j (.const c)).gates.length := by
      dsimp only [B2Circuit.removeGate]
      rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hj), List.length_map, List.length_drop]; omega
    have htk := List.length_take_of_le (Nat.le_of_lt hj)
    have hget : (D.removeGate j (.const c)).gates[q - 1]'hq1_lt =
        substWireInGate (D.varCount + j) (.const c) (D.gates[q]'hq) := by
      have hidx : (D.gates.take j).length ≤ q - 1 := by rw [htk]; omega
      dsimp only [B2Circuit.removeGate] at hq1_lt ⊢
      rw [List.getElem_append_right hidx, List.getElem_map, List.getElem_drop]; congr 2; rw [htk]; omega
    refine (wireUses_pos_iff _ _).mpr (Or.inl ⟨q - 1, hq1_lt, ?_⟩); rw [hget]; dsimp only [substWireInGate]
    have hne_kj : k ≠ j := by omega
    have hnlt_kj : ¬ k < j := by omega
    by_cases hl : (D.gates[q]'hq).lhs = D.varCount + j <;> by_cases hr : (D.gates[q]'hq).rhs = D.varCount + j
    · rcases hor with h | h <;> omega
    · rcases hor with h | h
      · omega
      · right; simp [hl, h, hne_kj, hnlt_kj]; omega
    · rcases hor with h | h
      · left; simp [hr, h, hne_kj, hnlt_kj]; omega
      · omega
    · rcases hor with h | h
      · left; simp [hr, h, hne_kj, hnlt_kj]; omega
      · right; simp [hl, h, hne_kj, hnlt_kj]; omega
  · refine (wireUses_pos_iff _ _).mpr (Or.inr ⟨neg, ?_⟩)
    dsimp only [B2Circuit.removeGate, substWireInOut]; rw [ho]
    simp only [show D.varCount + k ≠ D.varCount + j by omega, ↓reduceIte,
      show ¬ D.varCount + k < D.varCount + j by omega]
    exact congrArg (B2Out.wire · neg) (by omega)

private theorem elimConst_step_or_const {D : B2Circuit} (hwf : D.WellFormed) {k : Nat} (hk : k < D.gates.length)
    (hc : (D.gates[k]'hk).op.isConst = true)
    (hmin : ∀ i (hi : i < k), (D.gates[i]'(Nat.lt_trans hi hk)).op.isConst = false)
    (hwu : 0 < wireUses D (D.varCount + k)) :
    let D₁ := D.removeGate k (.const (D.gates[k]'hk).op.f00)
    elimConstStep D = some D₁ ∧
    ((∃ b, (elimConstGates D).out = .const b) ∨
      (1 ≤ (varConsumers D (D.varCount + k)).length ∧
        ∀ q ∈ varConsumers D (D.varCount + k), ∃ hq : q < D.gates.length, k < q ∧
          ((D.gates[q]'hq).lhs = D.varCount + k ∨ (D.gates[q]'hq).rhs = D.varCount + k))) := by
  have hst := elimConstStep_of_min hk hc hmin
  refine ⟨hst, ?_⟩
  rcases (wireUses_pos_iff D (D.varCount + k)).mp hwu with ⟨q0, hq0, hor0⟩ | ⟨neg, ho⟩
  · right; refine ⟨List.length_pos_of_mem (mem_varConsumers_iff.mpr ⟨hq0, hor0⟩), fun q hq => ?_⟩
    obtain ⟨hq_lt, hor⟩ := mem_varConsumers_iff.mp hq
    have hgw := hwf.2 ⟨q, hq_lt⟩; dsimp only at hgw
    exact ⟨hq_lt, by rcases hor with h | h <;> omega, hor⟩
  · left; have ho1 : (D.removeGate k (.const (D.gates[k]'hk).op.f00)).out =
        .const (xor (D.gates[k]'hk).op.f00 neg) := by
      dsimp only [B2Circuit.removeGate, substWireInOut]; rw [ho]; simp [B2Out.applyNeg]
    rw [elimConstGates_step hst]
    exact ⟨_, (elimConstGates_spec _ (D.removeGate_wellFormed hwf hk (rep := .const _) rfl)).2.2.2.2.2.2.2 _ ho1⟩

private theorem elimConst_first_const_drops {D : B2Circuit} (hwf : D.WellFormed) {k : Nat} (hk : k < D.gates.length)
    (hc : (D.gates[k]'hk).op.isConst = true)
    (hmin : ∀ i (hi : i < k), (D.gates[i]'(Nat.lt_trans hi hk)).op.isConst = false)
    (hwu : 0 < wireUses D (D.varCount + k))
    (hnd_cons : ∀ q ∈ varConsumers D (D.varCount + k),
      ∃ hq : q < D.gates.length, (D.gates[q]'hq).op.isDegenerate = false) :
    (∃ b, (elimConstGates D).out = .const b) ∨
    (elimConstGates D).nonDegenerateCount + 1 ≤ D.nonDegenerateCount := by
  obtain ⟨hst, hcases⟩ := elimConst_step_or_const hwf hk hc hmin hwu
  rcases hcases with ⟨b, hb⟩ | ⟨hpos, hcons⟩
  · exact Or.inl ⟨b, hb⟩
  · have hne : varConsumers D (D.varCount + k) ≠ [] := List.ne_nil_of_length_pos hpos
    obtain ⟨q0, htail, hq0_eq⟩ := List.exists_cons_of_ne_nil hne
    have hq0_mem : q0 ∈ varConsumers D (D.varCount + k) := hq0_eq ▸ List.mem_cons_self
    obtain ⟨hq0, hkq0, horq0⟩ := hcons q0 hq0_mem
    obtain ⟨_, hnd_q0⟩ := hnd_cons q0 hq0_mem
    have hdrop := nonDeg_removeGate_of_const_drops hk (D.gates[k]'hk).op.f00 (isConst_isDegenerate hc) [q0]
      (List.pairwise_singleton _ _) fun q hq => by
        rcases List.mem_singleton.mp hq with rfl; exact ⟨hkq0, hq0, hnd_q0, horq0⟩
    rw [List.length_singleton] at hdrop; rw [elimConstGates_step hst]
    have hsp := (elimConstGates_spec _ (D.removeGate_wellFormed hwf hk
      (rep := .const (D.gates[k]'hk).op.f00) rfl)).2.2.2.1
    right; omega

private theorem no_triangle_two_consumers {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hnr : NoRule4Triangles C) {v u₀ w₀ : Nat} (hv_lt : v < C.varCount) (huw : u₀ < w₀) (hw₀ : w₀ < C.gates.length)
    (hu : (C.gates[u₀]'(Nat.lt_trans huw hw₀)).lhs = v ∨ (C.gates[u₀]'(Nat.lt_trans huw hw₀)).rhs = v)
    (hw : (C.gates[w₀]'hw₀).lhs = v ∨ (C.gates[w₀]'hw₀).rhs = v) :
    (C.gates[w₀]'hw₀).lhs ≠ C.varCount + u₀ ∧ (C.gates[w₀]'hw₀).rhs ≠ C.varCount + u₀ := by
  have hu₀ : u₀ < C.gates.length := Nat.lt_trans huw hw₀
  have hgu := hwf.2 ⟨u₀, hu₀⟩; have hgw := hwf.2 ⟨w₀, hw₀⟩; dsimp only at hgu hgw
  have hnd_u := (hred u₀ hu₀).1; have hnd_w := (hred w₀ hw₀).1
  have hr4 := hnr w₀ hw₀; dsimp only [rule4Match?] at hr4
  rw [List.getElem?_eq_getElem hw₀] at hr4; dsimp only at hr4
  have hcheck : ∀ (pinU pinX : Nat) (mkLR mkSW : B2Op → B2Op → B2Op),
      pinU = C.varCount + u₀ → pinX = v → rule4MatchSide? C w₀ (C.gates[w₀]'hw₀) pinU pinX mkLR mkSW ≠ none := by
    intro pinU pinX mkLR mkSW hU hX hm
    dsimp only [rule4MatchSide?] at hm
    have h1 : (!((C.gates[w₀]'hw₀).op.isDegenerate) && decide (C.varCount ≤ pinU)) = true := by
      simp [hnd_w, hU]
    have hsub0 : pinU - C.varCount = u₀ := by omega
    have hnd_u_b : (!(C.gates[u₀]'hu₀).op.isDegenerate) = true := by simp [hnd_u]
    simp only [h1, ↓reduceIte, hsub0, huw, List.getElem?_eq_getElem hu₀, hnd_u_b] at hm
    rw [hX] at hm
    rcases hu with hl | hr <;> [simp [hl] at hm; (by_cases hl2 : (C.gates[u₀]'hu₀).lhs = v <;> simp [hl2, hr] at hm)]
  constructor <;> intro heq
  · have hvr : (C.gates[w₀]'hw₀).rhs = v := hw.elim (fun h => absurd (h ▸ heq) (by omega)) id
    have hnone_l : rule4MatchSide? C w₀ (C.gates[w₀]'hw₀) (C.gates[w₀]'hw₀).rhs (C.gates[w₀]'hw₀).lhs
        rule4LR rule4LRSwapped = none := by
      dsimp only [rule4MatchSide?]; simp [hvr, Nat.not_le_of_lt hv_lt]
    rw [hnone_l] at hr4; exact hcheck _ _ rule4RL rule4RLSwapped heq hvr hr4
  · have hvl : (C.gates[w₀]'hw₀).lhs = v := hw.elim id (fun h => absurd (h ▸ heq) (by omega))
    cases cases_l : rule4MatchSide? C w₀ (C.gates[w₀]'hw₀) (C.gates[w₀]'hw₀).rhs (C.gates[w₀]'hw₀).lhs
        rule4LR rule4LRSwapped with
    | some _ => rw [cases_l] at hr4; cases hr4
    | none => exact absurd cases_l (hcheck _ _ rule4LR rule4LRSwapped heq hvl)

private theorem isConst_isDegenerate_false {op : B2Op} (hnd : op.isDegenerate = false) : op.isConst = false :=
  Bool.eq_false_iff.mpr fun h => by rw [isConst_isDegenerate h] at hnd; cases hnd

private theorem andType_nonConst_branch {op : B2Op} (hand : op.isAndType = true) :
    (op.fixLeft (!op.andFixLeftVal)).isConst = false ∧ (op.fixRight (!op.andFixRightVal)).isConst = false := by
  rcases op with ⟨a, b, c, d⟩; revert hand; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem restrictVarKeep_andGate_nonConst {C : B2Circuit} {v q : Nat} (hq : q < C.gates.length)
    (hand : (C.gates[q]'hq).op.isAndType = true) (hne : (C.gates[q]'hq).lhs ≠ (C.gates[q]'hq).rhs)
    (hreads : (C.gates[q]'hq).lhs = v ∨ (C.gates[q]'hq).rhs = v)
    {b : Bool} (hb : b = !(andConstBranch (C.gates[q]'hq) v)) :
    ((C.restrictVarKeep v b).gates[q]'(by simp [B2Circuit.restrictVarKeep]; exact hq)).op.isConst = false := by
  have hq' : q < (C.restrictVarKeep v b).gates.length := by simp [B2Circuit.restrictVarKeep]; exact hq
  rw [restrictVarKeep_getElem C v b hq' hq]; subst hb; dsimp only [andConstBranch]
  set g := C.gates[q]'hq
  by_cases hl : g.lhs = v <;> by_cases hr : g.rhs = v
  · exact absurd (hl.trans hr.symm) hne
  · simp [hl, hr, (andType_nonConst_branch hand).1]
  · simp [hl, hr, (andType_nonConst_branch hand).2]
  · rcases hreads with h | h <;> [exact absurd h hl; exact absurd h hr]

private theorem elimConst_second_const_drops {D D₁ : B2Circuit} (hwf1 : D₁.WellFormed) {a b : Nat}
    (hab : a < b) (hb : b < D₁.gates.length)
    (ha_c : (D₁.gates[a]'(Nat.lt_trans hab hb)).op.isConst = true)
    (hother1 : ∀ j' (hj' : j' < D₁.gates.length), j' ≠ a → j' ≠ b → (D₁.gates[j']'hj').op.isDegenerate = false)
    (hwu_a : 0 < wireUses D₁ (D₁.varCount + a)) (hwu_b : 0 < wireUses D₁ (D₁.varCount + b))
    (hnd_prev : D₁.nonDegenerateCount + 1 ≤ D.nonDegenerateCount)
    (hb_drop_c : ((D₁.gates[b]'hb).lhs = D₁.varCount + a ∨ (D₁.gates[b]'hb).rhs = D₁.varCount + a) →
      ((D₁.removeGate a (.const (D₁.gates[a]'(Nat.lt_trans hab hb)).op.f00)).gates[b - 1]'(by
        have hsz := D₁.removeGate_size (Nat.lt_trans hab hb)
          (.const (D₁.gates[a]'(Nat.lt_trans hab hb)).op.f00)
        dsimp only [B2Circuit.size] at hsz; omega)).op.isConst = true) :
    (∃ c, (elimConstGates D₁).out = .const c) ∨
    (elimConstGates D₁).nonDegenerateCount + 2 ≤ D.nonDegenerateCount := by
  have ha : a < D₁.gates.length := Nat.lt_trans hab hb
  have hmin_a : ∀ i (hi : i < a), (D₁.gates[i]'(Nat.lt_trans hi ha)).op.isConst = false := fun i hi =>
    isConst_isDegenerate_false (hother1 i (Nat.lt_trans hi ha) (by omega) (by omega))
  obtain ⟨hst2, hcases2⟩ := elimConst_step_or_const hwf1 ha ha_c hmin_a hwu_a
  rcases hcases2 with ⟨c, hc⟩ | ⟨hQ_pos, hcons2⟩
  · exact Or.inl ⟨c, hc⟩
  · let Q := varConsumers D₁ (D₁.varCount + a)
    by_cases hQ_ex : ∃ q' ∈ Q, q' ≠ b
    · obtain ⟨q', hq'_mem, hq'_ne⟩ := hQ_ex
      obtain ⟨hq'_lt, haq', horq'⟩ := hcons2 q' hq'_mem
      have hdrop2 := nonDeg_removeGate_of_const_drops ha (D₁.gates[a]'ha).op.f00
        (isConst_isDegenerate ha_c) [q'] (List.pairwise_singleton _ _) fun q hq => by
          rcases List.mem_singleton.mp hq with rfl; exact ⟨haq', hq'_lt, hother1 _ hq'_lt (by omega) hq'_ne, horq'⟩
      rw [List.length_singleton] at hdrop2
      let D_next := D₁.removeGate a (.const (D₁.gates[a]'ha).op.f00)
      have hsp := (elimConstGates_spec D_next (D₁.removeGate_wellFormed hwf1 ha
        (rep := .const (D₁.gates[a]'ha).op.f00) rfl)).2.2.2.1
      rw [elimConstGates_step hst2]; right; dsimp only [D_next] at hsp; omega
    · have hQ_eq : ∀ q' ∈ Q, q' = b := fun q' hq' => by by_contra hne; exact hQ_ex ⟨q', hq', hne⟩
      have hb_mem_Q : b ∈ Q := by
        rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hQ_pos : Q ≠ []) with ⟨q0, _, hqt⟩
        have hm : q0 ∈ Q := hqt ▸ List.mem_cons_self; exact hQ_eq q0 hm ▸ hm
      let c_a := (D₁.gates[a]'ha).op.f00; let D₂ := D₁.removeGate a (.const c_a)
      have hwf2 : D₂.WellFormed := D₁.removeGate_wellFormed hwf1 ha (rep := .const c_a) rfl
      have hsz2 : D₂.gates.length + 1 = D₁.gates.length := D₁.removeGate_size ha (.const c_a)
      have hnd2_le : D₂.nonDegenerateCount ≤ D₁.nonDegenerateCount := by
        simpa using nonDeg_removeGate_of_const_drops ha c_a (isConst_isDegenerate ha_c) []
          List.Pairwise.nil (fun _ h => by cases h)
      let b' := b - 1; have hb'_lt : b' < D₂.gates.length := by omega
      have htk_a : (D₁.gates.take a).length = a := List.length_take_of_le (Nat.le_of_lt ha)
      have hother2 : ∀ j'' (hj'' : j'' < D₂.gates.length), j'' ≠ b' → (D₂.gates[j'']'hj'').op.isDegenerate = false := by
        intro j'' hj'' hj''b
        by_cases hj''a : j'' < a
        · have hidx : j'' < (D₁.gates.take a).length := by rw [htk_a]; exact hj''a
          have hget2 : D₂.gates[j'']'hj'' = D₁.gates[j'']'(Nat.lt_trans hj''a ha) := by
            dsimp only [D₂, B2Circuit.removeGate] at hj'' ⊢; rw [List.getElem_append_left hidx, List.getElem_take]
          rw [hget2]; exact hother1 j'' (Nat.lt_trans hj''a ha) (by omega) (by omega)
        · have hj1_lt : j'' + 1 < D₁.gates.length := by omega
          have hj1_nreads : (D₁.gates[j'' + 1]'hj1_lt).lhs ≠ D₁.varCount + a ∧
              (D₁.gates[j'' + 1]'hj1_lt).rhs ≠ D₁.varCount + a :=
            ⟨fun h => (by omega : j'' + 1 ≠ b) (hQ_eq _ (mem_varConsumers_iff.mpr ⟨hj1_lt, Or.inl h⟩)),
             fun h => (by omega : j'' + 1 ≠ b) (hQ_eq _ (mem_varConsumers_iff.mpr ⟨hj1_lt, Or.inr h⟩))⟩
          have hidx : (D₁.gates.take a).length ≤ j'' := by rw [htk_a]; exact Nat.le_of_not_lt hj''a
          have hget2 : D₂.gates[j'']'hj'' =
              substWireInGate (D₁.varCount + a) (.const c_a) (D₁.gates[j'' + 1]'hj1_lt) := by
            dsimp only [D₂, B2Circuit.removeGate] at hj'' ⊢
            rw [List.getElem_append_right hidx, List.getElem_map, List.getElem_drop]; congr 2; rw [htk_a]; omega
          rw [hget2]; dsimp only [substWireInGate]; simp only [hj1_nreads.1, hj1_nreads.2, and_false, ↓reduceIte]
          exact hother1 (j'' + 1) hj1_lt (by omega) (by omega)
      have hstep_ec := elimConstGates_step hst2
      change elimConstGates D₁ = elimConstGates D₂ at hstep_ec
      rw [hstep_ec]
      rcases elimConst_first_const_drops hwf2 hb'_lt (hb_drop_c (hcons2 b hb_mem_Q).2.2)
          (fun i hi => isConst_isDegenerate_false (hother2 i (Nat.lt_trans hi hb'_lt) (by omega)))
          (wireUses_pos_removeGate_const_gt hwf1 ha hb hab c_a hwu_b)
          (fun q'' hq'' => by
            obtain ⟨hq''_lt, horq''⟩ := mem_varConsumers_iff.mp hq''
            have hgw2 := hwf2.2 ⟨q'', hq''_lt⟩; dsimp only at hgw2
            exact ⟨hq''_lt, hother2 q'' hq''_lt (by rcases horq'' with h | h <;> omega)⟩) with ⟨b0, hb0⟩ | hdrop3
      · exact Or.inl ⟨b0, hb0⟩
      · right; omega

private theorem elimConst_twoConst_drops {D : B2Circuit} (hwf : D.WellFormed) {u₀ w₀ : Nat}
    (huw : u₀ < w₀) (hw₀ : w₀ < D.gates.length)
    (hcu : (D.gates[u₀]'(Nat.lt_trans huw hw₀)).op.isConst = true)
    (hcw : (D.gates[w₀]'hw₀).op.isConst = true)
    (hother : ∀ j (hj : j < D.gates.length), j ≠ u₀ → j ≠ w₀ → (D.gates[j]'hj).op.isDegenerate = false)
    (hno_ne : ∀ j (hj : j < D.gates.length), j ≠ u₀ → j ≠ w₀ → (D.gates[j]'hj).lhs ≠ (D.gates[j]'hj).rhs)
    (hwu_all : ∀ j (_hj : j < D.gates.length), 0 < wireUses D (D.varCount + j))
    (hno_uw :
      (D.gates[w₀]'hw₀).lhs ≠ D.varCount + u₀ ∧ (D.gates[w₀]'hw₀).rhs ≠ D.varCount + u₀) :
    (∃ b, (elimConstGates D).out = .const b) ∨
    (elimConstGates D).nonDegenerateCount + 2 ≤ D.nonDegenerateCount := by
  have hu₀ : u₀ < D.gates.length := Nat.lt_trans huw hw₀
  have hmin_u : ∀ i (hi : i < u₀), (D.gates[i]'(Nat.lt_trans hi hu₀)).op.isConst = false := fun i hi =>
    isConst_isDegenerate_false (hother i (Nat.lt_trans hi hu₀) (by omega) (by omega))
  obtain ⟨hst1, hcases1⟩ := elimConst_step_or_const hwf hu₀ hcu hmin_u (hwu_all u₀ hu₀)
  rcases hcases1 with ⟨b, hb⟩ | ⟨hP_pos, hcons1⟩
  · exact Or.inl ⟨b, hb⟩
  · let c₀ := (D.gates[u₀]'hu₀).op.f00
    let D₁ := D.removeGate u₀ (.const c₀)
    have hwf1 : D₁.WellFormed := D.removeGate_wellFormed hwf hu₀ (rep := .const c₀) rfl
    have hsz1 : D₁.gates.length + 1 = D.gates.length := D.removeGate_size hu₀ (.const c₀)
    have htk_u : (D.gates.take u₀).length = u₀ := List.length_take_of_le (Nat.le_of_lt hu₀)
    have hget1_lt : ∀ i (hi : i < u₀) (hi1 : i < D₁.gates.length),
        D₁.gates[i]'hi1 = D.gates[i]'(Nat.lt_trans hi hu₀) := fun i hi hi1 => by
      have hidx : i < (D.gates.take u₀).length := by rw [htk_u]; exact hi
      dsimp only [D₁, B2Circuit.removeGate] at hi1 ⊢
      rw [List.getElem_append_left hidx, List.getElem_take]
    have hget1_gt : ∀ i (hi : u₀ ≤ i) (hi1 : i < D₁.gates.length),
        D₁.gates[i]'hi1 = substWireInGate (D.varCount + u₀) (.const c₀) (D.gates[i + 1]'(by omega)) := by
      intro i hi hi1
      have hidx : (D.gates.take u₀).length ≤ i := by rw [htk_u]; exact hi
      dsimp only [D₁, B2Circuit.removeGate] at hi1 ⊢
      rw [List.getElem_append_right hidx, List.getElem_map, List.getElem_drop]; congr 2; rw [htk_u]; omega
    let P := varConsumers D (D.varCount + u₀)
    have hP_nd : ∀ q ∈ P, ∃ hq : q < D.gates.length, (D.gates[q]'hq).op.isDegenerate = false ∧ q ≠ w₀ := fun q hq => by
      obtain ⟨hq_lt, _, hor⟩ := hcons1 q hq
      have hne_w : q ≠ w₀ := fun hqw => by subst hqw; exact hor.elim hno_uw.1 hno_uw.2
      exact ⟨hq_lt, hother q hq_lt (by omega) hne_w, hne_w⟩
    by_cases hP2 : 2 ≤ P.length
    · have hpw_P : P.Pairwise (· < ·) := (varConsumersAux_spec (D.varCount + u₀) 0 D.gates).1
      have hdrop1 := nonDeg_removeGate_of_const_drops hu₀ c₀ (isConst_isDegenerate hcu) P hpw_P
        fun q hq => ⟨(hcons1 q hq).2.1, (hP_nd q hq).1, (hP_nd q hq).2.1, (hcons1 q hq).2.2⟩
      have hstep_ec := elimConstGates_step hst1
      change elimConstGates D = elimConstGates D₁ at hstep_ec
      have hsp := (elimConstGates_spec D₁ hwf1).2.2.2.1
      rw [hstep_ec]; right; dsimp only [D₁, c₀] at hsp hdrop1 ⊢; omega
    · have hP1 : P.length = 1 := by dsimp only [P] at hP2 ⊢; omega
      obtain ⟨p, hP_eq⟩ := List.length_eq_one_iff.mp hP1
      have hp_mem : p ∈ P := by rw [hP_eq]; exact List.mem_cons_self
      obtain ⟨hp_lt, hup, hor_p⟩ := hcons1 p hp_mem
      have hpw0 : p ≠ w₀ := (hP_nd p hp_mem).2.2
      have hP_uniq : ∀ q (hq : q < D.gates.length),
          ((D.gates[q]'hq).lhs = D.varCount + u₀ ∨ (D.gates[q]'hq).rhs = D.varCount + u₀) → q = p := fun q hq hor => by
        have hqm : q ∈ P := mem_varConsumers_iff.mpr ⟨hq, hor⟩; rw [hP_eq] at hqm; exact List.mem_singleton.mp hqm
      have hnd_D1 : D₁.nonDegenerateCount + 1 ≤ D.nonDegenerateCount := by
        have hdrop1 := nonDeg_removeGate_of_const_drops hu₀ c₀ (isConst_isDegenerate hcu) [p]
          (List.pairwise_singleton _ _) fun q hq => by
            rcases List.mem_singleton.mp hq with rfl; exact ⟨hup, hp_lt, (hP_nd _ hp_mem).2.1, hor_p⟩
        simpa using hdrop1
      let w' := w₀ - 1; let p' := p - 1
      have hw'_lt : w' < D₁.gates.length := by omega
      have hp'_lt : p' < D₁.gates.length := by omega
      have hw'_c : (D₁.gates[w']'hw'_lt).op.isConst = true := by
        have h_gw : D.gates[w' + 1]'(by omega) = D.gates[w₀]'hw₀ := by congr 1; omega
        rw [hget1_gt w' (by omega) hw'_lt, h_gw]; exact substWireInGate_const_isConst hcw
      have hother1 : ∀ j' (hj' : j' < D₁.gates.length), j' ≠ w' → j' ≠ p' →
          (D₁.gates[j']'hj').op.isDegenerate = false := by
        intro j' hj' _ hjp
        by_cases hj'u : j' < u₀
        · rw [hget1_lt j' hj'u hj']; exact hother j' (Nat.lt_trans hj'u hu₀) (by omega) (by omega)
        · have hj1_lt : j' + 1 < D.gates.length := by omega
          have hj1_nreads : (D.gates[j' + 1]'hj1_lt).lhs ≠ D.varCount + u₀ ∧
              (D.gates[j' + 1]'hj1_lt).rhs ≠ D.varCount + u₀ :=
            ⟨fun h => (by omega : j' + 1 ≠ p) (hP_uniq _ hj1_lt (Or.inl h)),
             fun h => (by omega : j' + 1 ≠ p) (hP_uniq _ hj1_lt (Or.inr h))⟩
          rw [hget1_gt j' (Nat.le_of_not_lt hj'u) hj']
          dsimp only [substWireInGate]; simp only [hj1_nreads.1, hj1_nreads.2, and_false, ↓reduceIte]
          exact hother (j' + 1) hj1_lt (by omega) (by omega)
      have hwu_w1 : 0 < wireUses D₁ (D₁.varCount + w') :=
        wireUses_pos_removeGate_const_gt hwf hu₀ hw₀ huw c₀ (hwu_all w₀ hw₀)
      have hwu_p1 : 0 < wireUses D₁ (D₁.varCount + p') :=
        wireUses_pos_removeGate_const_gt hwf hu₀ hp_lt hup c₀ (hwu_all p hp_lt)
      have hstep_ec := elimConstGates_step hst1
      change elimConstGates D = elimConstGates D₁ at hstep_ec
      rw [hstep_ec]
      rcases Nat.lt_or_gt.mp (show w' ≠ p' by omega) with hwp' | hpw'
      · refine elimConst_second_const_drops hwf1 hwp' hp'_lt hw'_c hother1 hwu_w1 hwu_p1 hnd_D1 fun hor_w' => ?_
        let c_w := (D₁.gates[w']'hw'_lt).op.f00; let D₂ := D₁.removeGate w' (.const c_w)
        have hsz2 : D₂.gates.length + 1 = D₁.gates.length := D₁.removeGate_size hw'_lt (.const c_w)
        have hp''_lt : p' - 1 < D₂.gates.length := by omega
        have htk_w : (D₁.gates.take w').length = w' := List.length_take_of_le (Nat.le_of_lt hw'_lt)
        have hget2_gt : D₂.gates[p' - 1]'hp''_lt =
            substWireInGate (D₁.varCount + w') (.const c_w) (D₁.gates[p']'hp'_lt) := by
          have hidx : (D₁.gates.take w').length ≤ p' - 1 := by rw [htk_w]; omega
          dsimp only [D₂, B2Circuit.removeGate] at hp''_lt ⊢
          rw [List.getElem_append_right hidx, List.getElem_map, List.getElem_drop]; congr 2; rw [htk_w]; omega
        have h_gp : D.gates[p' + 1]'(by omega) = D.gates[p]'hp_lt := by congr 1; omega
        change (D₂.gates[p' - 1]'hp''_lt).op.isConst = true
        rw [hget2_gt]
        rw [hget1_gt p' (by omega) hp'_lt, h_gp] at hor_w' ⊢
        have hgp_ne := hno_ne p hp_lt (by omega) hpw0
        have hvc_lt : 0 < D₁.varCount + w' := by
          have := (hwf.2 ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hu₀⟩).1
          dsimp only [D₁, B2Circuit.removeGate] at *; omega
        dsimp only [substWireInGate] at hor_w' ⊢
        rcases hor_p with hL_u | hR_u
        · have hnr_u : (D.gates[p]'hp_lt).rhs ≠ D.varCount + u₀ := by rw [← hL_u]; exact hgp_ne.symm
          simp only [hL_u, hnr_u, and_false, ↓reduceIte] at hor_w' ⊢
          have hr_w' : (if (D.gates[p]'hp_lt).rhs < D.varCount + u₀ then (D.gates[p]'hp_lt).rhs
              else (D.gates[p]'hp_lt).rhs - 1) = D₁.varCount + w' := hor_w'.elim (fun h => by omega) id
          simp only [hr_w', show (0 : Nat) ≠ D₁.varCount + w' by omega, false_and, ↓reduceIte]
          exact (fixLeftRight_isConst _ c₀ c_w).1
        · have hnl_u : (D.gates[p]'hp_lt).lhs ≠ D.varCount + u₀ := by rw [← hR_u]; exact hgp_ne
          simp only [hR_u, hnl_u, false_and, ↓reduceIte] at hor_w' ⊢
          have hl_w' : (if (D.gates[p]'hp_lt).lhs < D.varCount + u₀ then (D.gates[p]'hp_lt).lhs
              else (D.gates[p]'hp_lt).lhs - 1) = D₁.varCount + w' := hor_w'.elim id (fun h => by omega)
          simp only [hl_w', show (0 : Nat) ≠ D₁.varCount + w' by omega, and_false, ↓reduceIte]
          exact (fixLeftRight_isConst _ c₀ c_w).2
      · by_cases hp'_c : (D₁.gates[p']'hp'_lt).op.isConst = true
        · refine elimConst_second_const_drops hwf1 hpw' hw'_lt hp'_c
              (fun j' hj' hjp hjw => hother1 j' hj' hjw hjp) hwu_p1 hwu_w1 hnd_D1 fun _ => ?_
          let c_p := (D₁.gates[p']'hp'_lt).op.f00; let D₂ := D₁.removeGate p' (.const c_p)
          have hsz2 : D₂.gates.length + 1 = D₁.gates.length := D₁.removeGate_size hp'_lt (.const c_p)
          have hw''_lt : w' - 1 < D₂.gates.length := by omega
          have htk_p : (D₁.gates.take p').length = p' := List.length_take_of_le (Nat.le_of_lt hp'_lt)
          have hidx : (D₁.gates.take p').length ≤ w' - 1 := by rw [htk_p]; omega
          have hget2_gt : D₂.gates[w' - 1]'hw''_lt =
              substWireInGate (D₁.varCount + p') (.const c_p) (D₁.gates[w']'hw'_lt) := by
            dsimp only [D₂, B2Circuit.removeGate] at hw''_lt ⊢
            rw [List.getElem_append_right hidx, List.getElem_map, List.getElem_drop]; congr 2; rw [htk_p]; omega
          rw [hget2_gt]; exact substWireInGate_const_isConst hw'_c
        · have hp'_nc : (D₁.gates[p']'hp'_lt).op.isConst = false := Bool.eq_false_iff.mpr hp'_c
          have hmin_w' : ∀ i (hi : i < w'), (D₁.gates[i]'(Nat.lt_trans hi hw'_lt)).op.isConst = false := fun i hi =>
            if hip : i = p' then hip ▸ hp'_nc else
              isConst_isDegenerate_false (hother1 i (Nat.lt_trans hi hw'_lt) (by omega) hip)
          rcases elimConst_first_const_drops hwf1 hw'_lt hw'_c hmin_w' hwu_w1 (fun q' hq' => by
              obtain ⟨hq'_lt, horq'⟩ := mem_varConsumers_iff.mp hq'
              have hgw1 := hwf1.2 ⟨q', hq'_lt⟩; dsimp only at hgw1
              exact ⟨hq'_lt, hother1 q' hq'_lt (by rcases horq' with h | h <;> omega)
                (by rcases horq' with h | h <;> omega)⟩) with ⟨b, hb⟩ | hdrop2
          · exact Or.inl ⟨b, hb⟩
          · right; omega

private theorem restrictVarKeep_gate_wireUses_pos {C : B2Circuit} (hred : C.Reduced) (v : Nat)
    (hv : v < C.varCount) (b : Bool) :
    ∀ k (_hk : k < (C.restrictVarKeep v b).gates.length),
      0 < wireUses (C.restrictVarKeep v b) ((C.restrictVarKeep v b).varCount + k) := by
  intro k hk; dsimp only [B2Circuit.restrictVarKeep] at hk ⊢; rw [List.length_map] at hk
  have hwu := (hred k hk).2.2
  rcases (wireUses_pos_iff C (C.varCount + k)).mp hwu with ⟨q, hq, hor⟩ | ⟨neg, ho⟩
  · have hq' : q < (C.gates.map fun g =>
        let d := if v = 0 then 1 else 0
        if g.lhs = v ∧ g.rhs = v then ⟨.constOp (g.op.eval b b), d, d⟩
        else if g.lhs = v then ⟨g.op.fixLeft b, d, g.rhs⟩
        else if g.rhs = v then ⟨g.op.fixRight b, g.lhs, d⟩ else g).length := by rw [List.length_map]; exact hq
    refine (wireUses_pos_iff _ _).mpr (Or.inl ⟨q, hq', ?_⟩); rw [List.getElem_map]
    rcases hor with hL | hR
    · have hne : C.varCount + k ≠ v := by omega
      by_cases hr : (C.gates[q]'hq).rhs = v <;> simp [hL, hr, hne]
    · have hne : C.varCount + k ≠ v := by omega
      by_cases hl : (C.gates[q]'hq).lhs = v <;> simp [hR, hl, hne]
  · refine (wireUses_pos_iff _ _).mpr (Or.inr ⟨neg, ?_⟩); dsimp only; rw [ho]
    simp [show C.varCount + k ≠ v by omega]

private theorem restrictVarKeep_isDegenerate_implies_reads {C : B2Circuit} (hred : C.Reduced)
    {v : Nat} (b : Bool) {j : Nat} (hj : j < (C.restrictVarKeep v b).gates.length) :
    ((C.restrictVarKeep v b).gates[j]'hj).op.isDegenerate = true →
    j < C.gates.length ∧ ((C.gates[j]'(by simpa [B2Circuit.restrictVarKeep] using hj)).lhs = v ∨
      (C.gates[j]'(by simpa [B2Circuit.restrictVarKeep] using hj)).rhs = v) := by
  dsimp only [B2Circuit.restrictVarKeep] at hj ⊢; rw [List.length_map] at hj; rw [List.getElem_map]
  intro hdeg; refine ⟨hj, ?_⟩; have hnd := (hred j hj).1; by_contra hneither
  have hl : (C.gates[j]'hj).lhs ≠ v := fun h => hneither (Or.inl h)
  have hr : (C.gates[j]'hj).rhs ≠ v := fun h => hneither (Or.inr h)
  simp [hl, hr] at hdeg; rw [hnd] at hdeg; cases hdeg

private theorem list_length_eq_two_mem {α : Type} {xs : List α} (h : xs.length = 2) :
    xs = [xs[0]'(by omega), xs[1]'(by omega)] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, ds⟩⟩⟩ <;> simp at h ⊢

private theorem restrictVarKeep_isU2 {C : B2Circuit} (hu : C.IsU2) (v : Nat) (b : Bool) :
    (C.restrictVarKeep v b).IsU2 := by
  intro g' hg'; dsimp only [B2Circuit.restrictVarKeep] at hg'
  rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
  by_cases hl : g.lhs = v <;> by_cases hr : g.rhs = v <;>
    simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte]
  · exact isU2_of_isDegenerate (constOp_isDegenerate _)
  · exact isU2_of_isDegenerate (B2Op.fixLeft_isDegenerate _ _)
  · exact isU2_of_isDegenerate (B2Op.fixRight_isDegenerate _ _)
  · exact hu g hg

private theorem setBit_eq_self_of_lookup {z : Word} {n i : Nat} {b : Bool}
    (_hz : z.length = n) (_hi : i < n) (hb : OracleCircuit.lookup z i = b) :
    setBit z i b = z := by
  refine List.ext_getElem (setBit_length z i b) fun k hk1 hk2 => ?_
  dsimp only [setBit] at hk1 ⊢
  rw [List.getElem_map, List.getElem_range]
  split_ifs with heq
  · subst heq; rw [← hb, OracleCircuit.lookup, List.getElem?_eq_getElem hk2]; rfl
  · rw [OracleCircuit.lookup, List.getElem?_eq_getElem hk2]; rfl

private theorem removeGate_const_eval_at {C : B2Circuit} (hwf : C.WellFormed) {j : Nat} (hj : j < C.gates.length)
    (c : Bool) {z : Word} (hz : z.length = C.varCount)
    (heval : let vals := evalB2Gates (C.gates.take j) (padInput C.varCount z)
      (C.gates[j]'hj).op.eval (OracleCircuit.lookup vals (C.gates[j]'hj).lhs)
        (OracleCircuit.lookup vals (C.gates[j]'hj).rhs) = c) :
    (C.removeGate j (.const c)).eval z = C.eval z := by
  have hvc_pos : 0 < C.varCount := by
    have := (hwf.2 ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hj⟩).1; dsimp only at this; omega
  let g_c : B2Gate := ⟨.constOp c, 0, 0⟩
  let C_c : B2Circuit := ⟨C.varCount, C.gates.set j g_c, C.out⟩
  have hwf_c : C_c.WellFormed := by
    apply B2Circuit.wellFormed_of_forall; · simpa [C_c] using hwf.1
    intro i hi; dsimp only [C_c] at hi ⊢; rw [List.length_set] at hi
    by_cases hij : i = j
    · subst hij; rw [List.getElem_set_self]; exact ⟨Nat.lt_of_lt_of_le hvc_pos (Nat.le_add_right _ _),
        Nat.lt_of_lt_of_le hvc_pos (Nat.le_add_right _ _)⟩
    · rw [List.getElem_set_ne (Ne.symm hij)]; exact hwf.2 ⟨i, hi⟩
  have hrm_eq : C_c.removeGate j (.const c) = C.removeGate j (.const c) := by
    dsimp only [B2Circuit.removeGate, C_c]
    have htk : (C.gates.set j g_c).take j = C.gates.take j := List.take_set_of_le (Nat.le_refl _)
    have hdr : (C.gates.set j g_c).drop (j + 1) = C.gates.drop (j + 1) := List.drop_set_of_lt (Nat.lt_succ_self _)
    rw [htk, hdr]
  have hev_c : C_c.eval z = C.eval z := by
    have hsp1 : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
      have h1 := List.take_append_drop j C.gates; rw [List.drop_eq_getElem_cons hj] at h1
      simpa only [List.append_assoc, List.singleton_append] using h1.symm
    have hsp2 : C_c.gates = (C.gates.take j ++ [g_c]) ++ C.gates.drop (j + 1) := by
      dsimp only [C_c]; rw [list_set_eq_take_cons_drop C.gates j g_c hj]; simp [List.append_assoc]
    have htk_eq : evalB2Gates (C.gates.take j ++ [g_c]) (padInput C.varCount z) =
        evalB2Gates (C.gates.take j ++ [C.gates[j]'hj]) (padInput C.varCount z) := by
      rw [evalB2Gates_append, evalB2Gates_append]; simp only [evalB2Gates, g_c]; rw [B2Op.eval_constOp]
      dsimp only at heval; rw [heval]
    dsimp only [B2Circuit.eval, C_c]
    conv_lhs => change B2Out.eval (evalB2Gates C_c.gates (padInput C.varCount z)) C.out
    rw [hsp2, evalB2Gates_append, htk_eq, ← evalB2Gates_append, ← hsp1]
  have hrm_ev := C_c.removeGate_eval hwf_c (by simp [C_c]; exact hj) (rep := .const c) rfl (fun _ _ => by
    dsimp only [C_c]; rw [List.getElem_set_self]; simp [g_c, B2Out.eval, B2Op.eval_constOp]) z hz
  rw [← hrm_eq, hrm_ev, hev_c]

private theorem applyStep_var_drop_mu_of_const_or_drop {C : B2Circuit} (hwf : C.WellFormed)
    (v : Nat) (_hv_vc : v < C.varCount) (hvc2 : 2 ≤ C.varCount) (b : Bool)
    (hv_av : v ∈ activeVars C)
    (hact_sub : ∀ i ∈ activeVars (applyStep C (.var v) b), i ∈ activeVars C ∧ i ≠ v)
    (s k : Nat) (hle_mu : s + k + 1 ≤ mu C) (hnd_c : C.nonDegenerateCount = C.size)
    (hnd_rv : (C.restrictVarKeep v b).nonDegenerateCount + s ≤ C.nonDegenerateCount)
    (hdrop : (∃ b0, (elimConstGates (C.restrictVarKeep v b)).out = .const b0) ∨
      (elimConstGates (C.restrictVarKeep v b)).nonDegenerateCount + k ≤
        (C.restrictVarKeep v b).nonDegenerateCount) :
    mu (applyStep C (.var v) b) + (s + k + 1) ≤ mu C := by
  let D := C.restrictVarKeep v b
  have hraw_eq : applyStepRaw C (.var v) b = elimConstGates D := by
    dsimp only [applyStepRaw, D]; simp [show ¬ C.varCount ≤ 1 by omega]
  have hwf_d : D.WellFormed := C.restrictVarKeep_wellFormed hwf v b hvc2
  have hsp_ec := elimConstGates_spec D hwf_d
  rcases hdrop with ⟨b0, hb0⟩ | hndk
  · have hmu0 := (simplifyCK14_of_out_const (hraw_eq ▸ hsp_ec.2.2.1) (hraw_eq ▸ hb0)).2.2
    dsimp only [applyStep]; rw [hmu0, Nat.zero_add]; exact hle_mu
  · have hsz1 := simplifyCK14_size_le_nonDeg _ (hraw_eq ▸ hsp_ec.2.2.1)
    have hav_drop := activeVarCount_drop_one (fun i hi => (hact_sub i hi).1) hv_av
      (fun hm => (hact_sub v hm).2 rfl)
    have hsz_f : (applyStep C (.var v) b).size + (s + k) ≤ C.size := by
      have h_ec_nd := hsp_ec.2.2.2.1
      dsimp only [applyStep] at hsz1 ⊢; rw [hraw_eq] at hsz1 ⊢
      dsimp only [D] at hsz1 h_ec_nd ⊢
      dsimp only [B2Circuit.size] at hsz1 ⊢
      have hnd_c' : C.nonDegenerateCount = C.gates.length := hnd_c
      omega
    dsimp only [mu] at hav_drop ⊢; omega

private theorem applyStep_var_base {C : B2Circuit} (hwf : C.WellFormed) (_hred : C.Reduced)
    (v : Nat) (hv_vc : v < C.varCount) (hvc2 : 2 ≤ C.varCount) (S : List Nat)
    (hpw_S : S.Pairwise (· < ·))
    (hS_spec : ∀ q ∈ S, ∃ hq : q < C.gates.length, (C.gates[q]'hq).op.isDegenerate = false ∧
      ((C.gates[q]'hq).lhs = v ∨ (C.gates[q]'hq).rhs = v))
    (hv_av : v ∈ activeVars C) (b : Bool) :
    let C' := applyStep C (.var v) b
    C'.varCount = C.varCount ∧ C'.WellFormed ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ XorNormalized C' ∧
    (C.IsU2 → C'.IsU2) ∧
    (∀ i ∈ activeVars C', i ∈ activeVars C ∧ i ≠ v) ∧
    (∀ z : Word, z.length = C.varCount → z.getD v false = b → C'.eval z = C.eval z) ∧
    (C.nonDegenerateCount = C.size → mu C' + (S.length + 1) ≤ mu C) := by
  let D := C.restrictVarKeep v b
  have hraw_eq : applyStepRaw C (.var v) b = elimConstGates D := by
    dsimp only [applyStepRaw, D]; simp [show ¬ C.varCount ≤ 1 by omega]
  have hwf_d : D.WellFormed := C.restrictVarKeep_wellFormed hwf v b hvc2
  have hsp_ec := elimConstGates_spec D hwf_d
  rcases simplifyCK14_spec (applyStepRaw C (.var v) b) (hraw_eq ▸ hsp_ec.2.2.1) with
    ⟨hs_vc, _, _, _, hs_red, hs_nr, hs_xn, hs_wf, hs_u2, hs_ev⟩
  have hnd_drop : D.nonDegenerateCount + S.length ≤ C.nonDegenerateCount :=
    nonDeg_restrictVarKeep_drops b S hpw_S hS_spec
  have hav_sub : ∀ i ∈ activeVars (applyStep C (.var v) b), i ∈ activeVars C ∧ i ≠ v := fun i hi =>
    restrictVarKeep_activeVars_subset C v b i
      (hsp_ec.2.2.2.2.2.1 i (activeVars_subset_simplifyCK14 (hraw_eq ▸ hsp_ec.2.2.1) i (hraw_eq ▸ hi)))
  refine ⟨hs_vc.trans (hraw_eq ▸ hsp_ec.1), hs_wf, hs_red, hs_nr, hs_xn,
    fun hu => hs_u2 (hraw_eq ▸ hsp_ec.2.2.2.2.1 (restrictVarKeep_isU2 hu v b)),
    hav_sub, fun z hz hzb => by
      dsimp only [applyStep]
      rw [hs_ev z (hraw_eq ▸ hsp_ec.1 ▸ hz), hraw_eq, hsp_ec.2.2.2.2.2.2.1 z hz,
        C.restrictVarKeep_eval hwf hv_vc b hz, setBit_eq_self_of_lookup hz hv_vc
          (by simpa [OracleCircuit.lookup, hz ▸ hv_vc] using hzb)],
    fun hnd_c => ?_⟩
  have hav_drop := activeVarCount_drop_one (fun i hi => (hav_sub i hi).1) hv_av
    (fun hm => (hav_sub v hm).2 rfl)
  have hsz_f : (applyStep C (.var v) b).size + S.length ≤ C.size := by
    have h1 := simplifyCK14_size_le_nonDeg _ (hraw_eq ▸ hsp_ec.2.2.1)
    have h2 : (elimConstGates D).nonDegenerateCount ≤ D.nonDegenerateCount := hsp_ec.2.2.2.1
    dsimp only [applyStep] at h1 ⊢; rw [hraw_eq] at h1 ⊢; omega
  dsimp only [mu] at hav_drop ⊢; omega

private theorem applyStep_twig_at_spec {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hnr : NoRule4Triangles C) {u : Nat} (hu : u < C.gates.length)
    (hpre_lx : ∀ k (hk : k < u), (C.gates[k]'(Nat.lt_trans hk hu)).op.isLinearXor = true)
    (hand : (C.gates[u]'hu).op.isAndType = true)
    (hl_vc : (C.gates[u]'hu).lhs < C.varCount) (hr_vc : (C.gates[u]'hu).rhs < C.varCount)
    (hcons_l : (varConsumers C (C.gates[u]'hu).lhs).length < 2)
    (hcons_r : (varConsumers C (C.gates[u]'hu).rhs).length < 2) (b : Bool) :
    let gu := C.gates[u]'hu
    let C' := applyStep C (.twig gu.op gu.lhs gu.rhs) b
    C'.varCount = C.varCount ∧ C'.WellFormed ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ XorNormalized C' ∧
    (C.IsU2 → C'.IsU2) ∧
    (∀ i ∈ activeVars C', i ∈ activeVars C ∧ i ≠ gu.lhs ∧ i ≠ gu.rhs) ∧
    (∀ z : Word, z.length = C.varCount →
      gu.op.eval (z.getD gu.lhs false) (z.getD gu.rhs false) = b → C'.eval z = C.eval z) ∧
    (mu C ≤ 4 → mu C' = 0) ∧ (4 < mu C → mu C' + 4 ≤ mu C) := by
  set gu := C.gates[u]'hu; have hnd_u := (hred u hu).1; have hne_lr := (hred u hu).2.1
  have hnot_and_lx : ∀ (op : B2Op), op.isLinearXor = true → op.isAndType = true → False := by
    intro op h1 h2; rcases op with ⟨a, b0, c, d⟩; revert h1 h2
    cases a <;> cases b0 <;> cases c <;> cases d <;> decide
  have hfind_u : (List.range C.gates.length).find? (fun k =>
      match C.gates[k]? with
      | some g => g.op == gu.op && g.lhs == gu.lhs && g.rhs == gu.rhs
      | none => false) = some u :=
    find?_range_min_spec C.gates.length hu (by rw [List.getElem?_eq_getElem hu]; simp [gu]) fun i hi => by
      rw [List.getElem?_eq_getElem (Nat.lt_trans hi hu)]
      have hne_op : (C.gates[i]'(Nat.lt_trans hi hu)).op ≠ gu.op := fun h =>
        hnot_and_lx _ (hpre_lx i hi) (h ▸ hand)
      simp [beq_false_of_ne hne_op]
  have hraw_eq : applyStepRaw C (.twig gu.op gu.lhs gu.rhs) b =
      elimConstGates (C.removeGate u (.const b)) := by
    dsimp only [applyStepRaw]; rw [hfind_u]
  let D₁ := C.removeGate u (.const b)
  have hwf_d1 : D₁.WellFormed := C.removeGate_wellFormed hwf hu (rep := .const b) rfl
  obtain ⟨neg_out, ho_last⟩ := out_eq_lastGate_of_reduced hwf hred (Nat.lt_of_le_of_lt (Nat.zero_le _) hu)
  have h_no_other : ∀ w ∈ [gu.lhs, gu.rhs], ∀ q (hq : q < C.gates.length), q ≠ u →
      (C.gates[q]'hq).lhs ≠ w ∧ (C.gates[q]'hq).rhs ≠ w := fun w hw q hq hqu => by
    have hu_mem : u ∈ varConsumers C w := mem_varConsumers_iff.mpr ⟨hu,
      (List.mem_cons.mp hw).elim (fun h => Or.inl h.symm) fun h => Or.inr (List.mem_singleton.mp h).symm⟩
    have hlen1 : (varConsumers C w).length = 1 := by
      have : (varConsumers C w).length < 2 := (List.mem_cons.mp hw).elim (fun h => h ▸ hcons_l)
        fun h => (List.mem_singleton.mp h) ▸ hcons_r
      have := List.length_pos_of_mem hu_mem; omega
    obtain ⟨q0, hq0_eq⟩ := List.length_eq_one_iff.mp hlen1
    have hq0_u : q0 = u := by rw [hq0_eq] at hu_mem; exact (List.mem_singleton.mp hu_mem).symm
    subst hq0_u; constructor <;> intro heq <;>
      [have hm := mem_varConsumers_iff.mpr ⟨hq, Or.inl heq⟩;
       have hm := mem_varConsumers_iff.mpr ⟨hq, Or.inr heq⟩] <;>
      rw [hq0_eq, List.mem_singleton] at hm <;> exact hqu hm
  have hnot_pin : ∀ x ∈ [gu.lhs, gu.rhs], x < C.varCount → x ∉ activeVars D₁ := fun x hx _hx_vc hi => by
    obtain ⟨_, hwu_i⟩ := mem_activeVars_iff.mp hi
    have hzero_g : (D₁.gates.map fun g =>
        (if opReadsLeft g.op && g.lhs == x then 1 else 0) +
        (if opReadsRight g.op && g.rhs == x then 1 else 0)).sum = 0 := by
      refine sum_map_eq_zero_of_all _ _ fun g' hg' => ?_
      rcases List.mem_iff_getElem.mp hg' with ⟨q, hq, rfl⟩
      have hq' : q < (C.removeGate u (.const b)).gates.length := hq
      by_cases hqu : q < u
      · have hgq : D₁.gates[q]'hq = C.gates[q]'(Nat.lt_trans hqu hu) :=
          removeGate_getElem_lt C u (.const b) hu hq' hqu
        rw [hgq]; have hno := h_no_other x hx q (Nat.lt_trans hqu hu) (by omega)
        simp [beq_false_of_ne hno.1, beq_false_of_ne hno.2]
      · obtain ⟨hqp1_lt, hgq⟩ := removeGate_getElem_ge C u (.const b) hu hq' (Nat.le_of_not_lt hqu)
        change D₁.gates[q]'hq = substWireInGate (C.varCount + u) (.const b) (C.gates[q + 1]'hqp1_lt) at hgq
        rw [hgq]; have hno := h_no_other x hx (q + 1) hqp1_lt (by omega)
        dsimp only [substWireInGate]
        by_cases hgl : (C.gates[q + 1]'hqp1_lt).lhs = C.varCount + u <;>
          by_cases hgr : (C.gates[q + 1]'hqp1_lt).rhs = C.varCount + u
        · simp [hgl, hgr, (opReadsLR_constOp _).1, (opReadsLR_constOp _).2]
        · have hR_ne : (if (C.gates[q + 1]'hqp1_lt).rhs < C.varCount + u then (C.gates[q + 1]'hqp1_lt).rhs
              else (C.gates[q + 1]'hqp1_lt).rhs - 1) ≠ x := by split_ifs <;> omega
          simp [hgl, hgr, (opReadsLR_fixLeft _ _).1, beq_false_of_ne hR_ne]
        · have hL_ne : (if (C.gates[q + 1]'hqp1_lt).lhs < C.varCount + u then (C.gates[q + 1]'hqp1_lt).lhs
              else (C.gates[q + 1]'hqp1_lt).lhs - 1) ≠ x := by split_ifs <;> omega
          simp [hgl, hgr, (opReadsLR_fixRight _ _).1, beq_false_of_ne hL_ne]
        · have hL_ne : (if (C.gates[q + 1]'hqp1_lt).lhs < C.varCount + u then (C.gates[q + 1]'hqp1_lt).lhs
              else (C.gates[q + 1]'hqp1_lt).lhs - 1) ≠ x := by split_ifs <;> omega
          have hR_ne : (if (C.gates[q + 1]'hqp1_lt).rhs < C.varCount + u then (C.gates[q + 1]'hqp1_lt).rhs
              else (C.gates[q + 1]'hqp1_lt).rhs - 1) ≠ x := by split_ifs <;> omega
          simp [hgl, hgr, beq_false_of_ne hL_ne, beq_false_of_ne hR_ne]
    dsimp only [trueWireUses] at hwu_i; rw [hzero_g, Nat.zero_add] at hwu_i
    dsimp only [D₁, B2Circuit.removeGate, substWireInOut] at hwu_i; rw [ho_last] at hwu_i
    by_cases hlast : u = C.gates.length - 1
    · simp [hlast, B2Out.applyNeg] at hwu_i
    · simp only [show C.varCount + (C.gates.length - 1) ≠ C.varCount + u by omega,
        show ¬ (C.varCount + (C.gates.length - 1) < C.varCount + u) by omega, ↓reduceIte] at hwu_i
      simp only [show C.varCount + (C.gates.length - 1) - 1 ≠ x by omega, ↓reduceIte] at hwu_i
      exact Nat.lt_irrefl 0 hwu_i
  have hav_d1 : ∀ i ∈ activeVars D₁, i ∈ activeVars C ∧ i ≠ gu.lhs ∧ i ≠ gu.rhs := fun i hi =>
    ⟨activeVars_subset_removeGate hu (fun _ _ h => by cases h) i hi,
     fun h => hnot_pin _ (by simp) hl_vc (h ▸ hi), fun h => hnot_pin _ (by simp) hr_vc (h ▸ hi)⟩
  have hsp_ec := elimConstGates_spec D₁ hwf_d1
  rcases simplifyCK14_spec (applyStepRaw C (.twig gu.op gu.lhs gu.rhs) b) (hraw_eq ▸ hsp_ec.2.2.1) with
    ⟨hs_vc, _, _, _, hs_red, hs_nr, hs_xn, hs_wf, hs_u2, hs_ev⟩
  have hav_fin : ∀ i ∈ activeVars (applyStep C (.twig gu.op gu.lhs gu.rhs) b),
      i ∈ activeVars C ∧ i ≠ gu.lhs ∧ i ≠ gu.rhs := fun i hi =>
    hav_d1 i (hsp_ec.2.2.2.2.2.1 i
      (activeVars_subset_simplifyCK14 (hraw_eq ▸ hsp_ec.2.2.1) i (hraw_eq ▸ hi)))
  have hLR_u := opReadsLR_of_not_deg hnd_u
  have hmem_l : gu.lhs ∈ activeVars C := mem_activeVars_iff.mpr
    ⟨hl_vc, trueWireUses_pos_of_gate (List.getElem_mem hu) (Or.inl ⟨hLR_u.1, rfl⟩)⟩
  have hmem_r : gu.rhs ∈ activeVars C := mem_activeVars_iff.mpr
    ⟨hr_vc, trueWireUses_pos_of_gate (List.getElem_mem hu) (Or.inr ⟨hLR_u.2, rfl⟩)⟩
  refine ⟨hs_vc.trans (hraw_eq ▸ hsp_ec.1), hs_wf, hs_red, hs_nr, hs_xn,
    fun hu2 => hs_u2 (hraw_eq ▸ hsp_ec.2.2.2.2.1 (removeGate_isU2 hu (.const b) hu2)),
    hav_fin, fun z hz hgb => ?_, fun hle4 => ?_, fun hgt4 => ?_⟩
  · dsimp only [applyStep]; rw [hs_ev z (hraw_eq ▸ hsp_ec.1 ▸ hz), hraw_eq, hsp_ec.2.2.2.2.2.2.1 z hz]
    refine removeGate_const_eval_at hwf hu b hz ?_
    have htk_len : (evalB2Gates (C.gates.take u) (padInput C.varCount z)).length = C.varCount + u := by
      rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hu)]
    have hpfx : ∀ w < C.varCount, OracleCircuit.lookup (evalB2Gates (C.gates.take u) (padInput C.varCount z)) w =
        z.getD w false := fun w hw => by
      conv_lhs => rw [← List.take_append_drop 0 (C.gates.take u), List.take_zero]
      rw [evalB2Gates_append, evalB2Gates_prefix _ _ (by simp only [evalB2Gates]; rw [padInput_length]; exact hw)]
      simp only [evalB2Gates]; rw [lookup_padInput z hw]
      dsimp only [OracleCircuit.lookup]; simp [hz ▸ hw]
    dsimp only; rw [hpfx _ hl_vc, hpfx _ hr_vc]; exact hgb
  · have hc1 : C.gates.length = 1 := by
      by_contra hne1; have h5 := five_le_mu_of_two_le_gates hwf hred hnr (by omega); omega
    have hu0 : u = 0 := by omega
    have ho_d1 : D₁.out = .const (xor b neg_out) := by
      dsimp only [D₁, B2Circuit.removeGate, substWireInOut]; rw [ho_last]; simp [hc1, hu0, B2Out.applyNeg]
    exact (simplifyCK14_of_out_const (hraw_eq ▸ hsp_ec.2.2.1) (hraw_eq ▸ hsp_ec.2.2.2.2.2.2.2 _ ho_d1)).2.2
  · have hc2 : 2 ≤ C.gates.length := by
      by_contra hlt2; have h1 : C.gates.length = 1 := by omega
      have hu0 : u = 0 := by omega
      have hact_le : activeVarCount C ≤ 2 := by
        have hnd_av : (activeVars C).Nodup := by
          dsimp only [activeVars]; exact List.Nodup.filter _ List.nodup_range
        have hs : ∀ w ∈ activeVars C, w ∈ [gu.lhs, gu.rhs] := fun w hw => by
          obtain ⟨_, hwu_w⟩ := mem_activeVars_iff.mp hw
          by_contra hnone; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnone
          dsimp only [trueWireUses] at hwu_w
          have hgates_eq : C.gates = [gu] := List.ext_getElem (by simp [h1]) fun | 0, _, _ => by simp [gu, hu0]
          rw [hgates_eq, ho_last] at hwu_w
          simp [h1, show C.varCount ≠ w by omega, Ne.symm hnone.1, Ne.symm hnone.2] at hwu_w
        have hle := nodup_subset_length_le hnd_av hs
        dsimp only [activeVarCount]; simpa using hle
      dsimp only [mu, B2Circuit.size] at hgt4; omega
    have hu_lt_last : u + 1 < C.gates.length := by
      by_contra hnl; have hlast : u = C.gates.length - 1 := by omega
      obtain ⟨q', _, _, hor'⟩ := exists_consumer_of_lt_last hwf hred (j := u - 1) (by omega)
      have hq'_eq : q' = u := by omega
      subst hq'_eq; dsimp only [gu] at hl_vc hr_vc; rcases hor' with h | h <;> omega
    obtain ⟨q, hqu, hq_len, hor_q⟩ := exists_consumer_of_lt_last hwf hred hu_lt_last
    have hdrop_q := nonDeg_removeGate_const_drops hu b hnd_u [q] (List.pairwise_singleton _ _)
      fun q' hq' => by rcases List.mem_singleton.mp hq' with rfl; exact ⟨hqu, hq_len, (hred _ hq_len).1, hor_q⟩
    rw [List.length_singleton] at hdrop_q
    have hnd_c : C.nonDegenerateCount = C.size := by
      dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.size]
      rw [List.filter_eq_self.mpr fun g hg => by
        rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩; simp [(hred k hk).1]]
    have hsz_f : (applyStep C (.twig gu.op gu.lhs gu.rhs) b).size + 2 ≤ C.size := by
      have hsz1 := simplifyCK14_size_le_nonDeg _ (hraw_eq ▸ hsp_ec.2.2.1)
      have hnd2 := hsp_ec.2.2.2.1
      dsimp only [applyStep, D₁] at hsz1 hnd2 hdrop_q ⊢; rw [hraw_eq] at hsz1 ⊢; omega
    have hav_drop := activeVarCount_drop_two hne_lr
      (fun i hi => (hav_fin i hi).1) hmem_l hmem_r
      (fun hm => (hav_fin _ hm).2.1 rfl) (fun hm => (hav_fin _ hm).2.2 rfl)
    dsimp only [mu] at hsz_f hav_drop ⊢; omega

/-- Decision-tree branching label selected for one `U_2` shrinkage step (`Lemma 3.1`). -/
def u2ShrinkLabel? (C : B2Circuit) : Option B2StepLabel :=
  if C.gates.isEmpty then
    match C.out with
    | .const _ => none
    | .wire i _ => some (.var i)
  else
    match (List.range C.varCount).find? (fun v => decide (2 ≤ (varConsumers C v).length)) with
    | some v => some (.var v)
    | none =>
        match C.gates[0]? with
        | some g => some (.twig g.op g.lhs g.rhs)
        | none => none

/-- **Lemma 3.1 (`ck14_lemma3_1_u2_shrink`):**
For any `WellFormed`, `Reduced`, `NoRule4Triangles` `U_2`-circuit `C` with `0 < mu C`,
`u2ShrinkLabel? C = some lbl` returns a valid `U_2` branching label (`.var` or `.twig`) whose
branches preserve `WellFormed`, `Reduced`, `NoRule4Triangles`, `XorNormalized`, `IsU2`, and
semantics on agreeing inputs, eliminate `lbl.eliminatedVars` from `activeVars`, collapse
`0 < mu C < 4` directly to `mu = 0`, and for `4 ≤ mu C` guarantee worst-case shrinkage `Δμ ≥ 3`
and expected shrinkage `𝔼[Δμ] ≥ 4`. -/
theorem ck14_lemma3_1_u2_shrink {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hnr : NoRule4Triangles C) (hu : C.IsU2) (hmu : 0 < mu C) :
    ∃ lbl, u2ShrinkLabel? C = some lbl ∧ lbl.isU2Label = true ∧ lbl.wellFormed C.varCount ∧
      (∀ i ∈ lbl.eliminatedVars, i ∈ activeVars C) ∧
      (∀ b : Bool, let C' := applyStep C lbl b
        C'.varCount = C.varCount ∧ C'.WellFormed ∧ C'.Reduced ∧ NoRule4Triangles C' ∧
        XorNormalized C' ∧ C'.IsU2 ∧
        (∀ i ∈ activeVars C', i ∈ activeVars C ∧ i ∉ lbl.eliminatedVars) ∧
        (∀ z : Word, z.length = C.varCount → lbl.eval z = b → C'.eval z = C.eval z) ∧
        (mu C < 4 → mu C' = 0) ∧
        (4 ≤ mu C → mu C' + 3 ≤ mu C)) ∧
      (4 ≤ mu C → mu (applyStep C lbl false) + mu (applyStep C lbl true) + 8 ≤ 2 * mu C) := by
  by_cases hnil : C.gates = []
  · cases ho : C.out with
    | const c => exfalso; rw [mu_const hnil ho] at hmu; omega
    | wire i neg =>
        have hi : i < C.varCount := by have hco := hwf.1; rw [ho] at hco; simpa [B2Out.valid, hnil] using hco
        have hmu_eq1 : mu C = 1 := mu_literal hnil ho hi
        have hi_av : i ∈ activeVars C := mem_activeVars_iff.mpr ⟨hi, by dsimp only [trueWireUses]; rw [ho]; simp⟩
        refine ⟨.var i, ?_, rfl, hi, fun _ h => (List.mem_singleton.mp h) ▸ hi_av, fun b => ?_, fun h => by omega⟩
        · dsimp only [u2ShrinkLabel?]; simp [hnil, ho]
        · have hraw_spec : let R := applyStepRaw C (.var i) b
              R.varCount = C.varCount ∧ R.WellFormed ∧ (∃ c, R.out = .const c) ∧ R.IsU2 ∧
              (∀ z : Word, z.length = C.varCount → z.getD i false = b → R.eval z = C.eval z) := by
            dsimp only [applyStepRaw]; by_cases hvc : C.varCount ≤ 1
            · have hi0 : i = 0 := by omega
              split_ifs
              refine ⟨rfl, B2Circuit.wellFormed_of_forall rfl (fun _ hk => absurd hk (Nat.not_lt_zero _)), ⟨_, rfl⟩,
                (fun _ hg => by cases hg), fun z hz hzb => ?_⟩
              have hz_eq : z = [b] := by
                rcases z with _ | ⟨z0, ztail⟩
                · simp at hz; omega
                · cases ztail with
                  | nil => rw [hi0] at hzb; simp only [List.getD_cons_zero] at hzb; simp [hzb]
                  | cons _ _ => simp at hz; omega
              simp [B2Circuit.eval, B2Out.eval, hz_eq]
            · simp only [hvc, ↓reduceIte]
              have hwf_rv := C.restrictVarKeep_wellFormed hwf i b (by omega)
              have hsp_ec := elimConstGates_spec (C.restrictVarKeep i b) hwf_rv
              have ho_rv : (C.restrictVarKeep i b).out = .const (xor b neg) := by
                dsimp only [B2Circuit.restrictVarKeep]; rw [ho]; simp
              refine ⟨hsp_ec.1, hsp_ec.2.2.1, ⟨_, hsp_ec.2.2.2.2.2.2.2 _ ho_rv⟩,
                hsp_ec.2.2.2.2.1 (restrictVarKeep_isU2 hu i b), fun z hz hzb => ?_⟩
              rw [hsp_ec.2.2.2.2.2.2.1 z hz, C.restrictVarKeep_eval hwf hi b hz,
                setBit_eq_self_of_lookup hz hi (by simpa [OracleCircuit.lookup, hz ▸ hi] using hzb)]
          obtain ⟨hvc_r, hwf_r, ⟨c, hc_r⟩, hu_r, hev_r⟩ := hraw_spec
          have hsp := simplifyCK14_spec (applyStepRaw C (.var i) b) hwf_r
          obtain ⟨_, _, hmu_f⟩ := simplifyCK14_of_out_const hwf_r hc_r
          refine ⟨hsp.1.trans hvc_r, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1,
            hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1 hu_r, (fun w hw => by
              exfalso
              have h0 : activeVarCount (applyStep C (.var i) b) = 0 := by
                have hm := hmu_f; dsimp only [applyStep, mu] at hm ⊢; omega
              dsimp only [activeVarCount] at h0; rw [List.length_eq_zero_iff.mp h0] at hw; cases hw),
            fun z hz hzb => (hsp.2.2.2.2.2.2.2.2.2 z (hvc_r ▸ hz)).trans (hev_r z hz hzb),
            fun _ => hmu_f, fun h4 => by omega⟩
  · have hne_pos : 0 < C.gates.length := List.length_pos_iff.mpr hnil
    have hnot_empty : C.gates.isEmpty = false := by
      cases hg : C.gates with | nil => exact absurd hg hnil | cons _ _ => rfl
    cases hf : (List.range C.varCount).find? (fun v => decide (2 ≤ (varConsumers C v).length)) with
    | none =>
        set g₀ := C.gates[0]'hne_pos
        have hg₀_wf := hwf.2 ⟨0, hne_pos⟩; dsimp only at hg₀_wf
        have hl_vc : g₀.lhs < C.varCount := by dsimp only [g₀]; omega
        have hr_vc : g₀.rhs < C.varCount := by dsimp only [g₀]; omega
        have hnd₀ := (hred 0 hne_pos).1; have hne_lr := (hred 0 hne_pos).2.1
        have hand₀ := isAndType_of_isU2_not_deg (hu g₀ (List.getElem_mem hne_pos)) hnd₀
        have hLR₀ := opReadsLR_of_not_deg hnd₀
        have hmem_l : g₀.lhs ∈ activeVars C := mem_activeVars_iff.mpr
          ⟨hl_vc, trueWireUses_pos_of_gate (List.getElem_mem hne_pos) (Or.inl ⟨hLR₀.1, rfl⟩)⟩
        have hmem_r : g₀.rhs ∈ activeVars C := mem_activeVars_iff.mpr
          ⟨hr_vc, trueWireUses_pos_of_gate (List.getElem_mem hne_pos) (Or.inr ⟨hLR₀.2, rfl⟩)⟩
        have hcons_l : (varConsumers C g₀.lhs).length < 2 := by
          have := List.find?_eq_none.mp hf g₀.lhs (List.mem_range.mpr hl_vc)
          by_contra hge; simp [Nat.not_lt.mp hge] at this
        have hcons_r : (varConsumers C g₀.rhs).length < 2 := by
          have := List.find?_eq_none.mp hf g₀.rhs (List.mem_range.mpr hr_vc)
          by_contra hge; simp [Nat.not_lt.mp hge] at this
        have hgt4_of_ge4 : 4 ≤ mu C → 4 < mu C := fun h4 => by
          by_contra hnl; have heq4 : mu C = 4 := by omega
          by_cases hc2 : 2 ≤ C.gates.length
          · have := five_le_mu_of_two_le_gates hwf hred hnr hc2; omega
          · have h1 : C.gates.length = 1 := by omega
            obtain ⟨_, ho_last⟩ := out_eq_lastGate_of_reduced hwf hred hne_pos
            have hact_le : activeVarCount C ≤ 2 := by
              have hnd_av : (activeVars C).Nodup := by
                dsimp only [activeVars]; exact List.Nodup.filter _ List.nodup_range
              have hs : ∀ w ∈ activeVars C, w ∈ [g₀.lhs, g₀.rhs] := fun w hw => by
                obtain ⟨_, hwu_w⟩ := mem_activeVars_iff.mp hw
                by_contra hnone; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnone
                dsimp only [trueWireUses] at hwu_w
                have hgates_eq : C.gates = [g₀] := List.ext_getElem (by simp [h1]) fun | 0, _, _ => rfl
                rw [hgates_eq, ho_last] at hwu_w
                simp [h1, show C.varCount ≠ w by omega, Ne.symm hnone.1, Ne.symm hnone.2] at hwu_w
              have hle := nodup_subset_length_le hnd_av hs
              dsimp only [activeVarCount]; simpa using hle
            dsimp only [mu, B2Circuit.size] at heq4; omega
        let branch_twig (b : Bool) := applyStep_twig_at_spec hwf hred hnr hne_pos
          (fun k hk => absurd hk (Nat.not_lt_zero _)) hand₀ hl_vc hr_vc hcons_l hcons_r b
        refine ⟨.twig g₀.op g₀.lhs g₀.rhs, ?_, rfl, ⟨hand₀, hl_vc, hr_vc, hne_lr⟩, fun i hi => ?_,
          fun b => ?_, fun h4 => ?_⟩
        · dsimp only [u2ShrinkLabel?]; rw [hnot_empty, List.getElem?_eq_getElem hne_pos]; simp [hf, g₀]
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact hmem_l
          · rw [List.mem_singleton.mp hi']; exact hmem_r
        · obtain ⟨h1, h2, h3, h4', h5, h6u, h7, h8, h9, h10⟩ := branch_twig b
          dsimp only [branch_twig, g₀] at h1 h2 h3 h4' h5 h6u h7 h8 h9 h10 ⊢
          exact ⟨h1, h2, h3, h4', h5, h6u hu, fun i hi => ⟨(h7 i hi).1, fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact (h7 _ hi).2.1 rfl
            · exact (h7 _ hi).2.2 (List.mem_singleton.mp hm')⟩, h8, fun _ => h9 (by omega),
            fun h4 => by have := h10 (hgt4_of_ge4 h4); omega⟩
        · have hbf := (branch_twig false).2.2.2.2.2.2.2.2.2 (hgt4_of_ge4 h4)
          have hbt := (branch_twig true).2.2.2.2.2.2.2.2.2 (hgt4_of_ge4 h4)
          dsimp only [branch_twig, g₀] at hbf hbt ⊢; omega
    | some v =>
        obtain ⟨hv_vc, hS2_bool, _⟩ := find?_range_lt_spec C.varCount v hf
        have hS2 : 2 ≤ (varConsumers C v).length := by simpa using hS2_bool
        set S := varConsumers C v
        have hpw_S : S.Pairwise (· < ·) := (varConsumersAux_spec v 0 C.gates).1
        have hS_spec : ∀ q ∈ S, ∃ hq : q < C.gates.length, (C.gates[q]'hq).op.isDegenerate = false ∧
            ((C.gates[q]'hq).lhs = v ∨ (C.gates[q]'hq).rhs = v) := fun q hq => by
          obtain ⟨hq_lt, hor⟩ := mem_varConsumers_iff.mp hq; exact ⟨hq_lt, (hred q hq_lt).1, hor⟩
        set u₀ := S[0]'(by omega); set w₀ := S[1]'(by omega)
        have huw : u₀ < w₀ :=
          List.pairwise_iff_getElem.mp hpw_S 0 1 (by omega) (by omega) (by omega)
        obtain ⟨hu₀, hnd_u, hor_u⟩ := hS_spec u₀ (List.getElem_mem (by omega))
        obtain ⟨hw₀, hnd_w, hor_w⟩ := hS_spec w₀ (List.getElem_mem (by omega))
        have h2gates : 2 ≤ C.gates.length := by omega
        have hvc2 : 2 ≤ C.varCount := by
          have := (hwf.2 ⟨0, by omega⟩).1; have := (hwf.2 ⟨0, by omega⟩).2
          have := (hred 0 (by omega)).2.1; dsimp only at *; omega
        have h5mu : 5 ≤ mu C := five_le_mu_of_two_le_gates hwf hred hnr h2gates
        have hv_av : v ∈ activeVars C := mem_activeVars_iff.mpr ⟨hv_vc, by
          have hLR_u := opReadsLR_of_not_deg hnd_u
          exact trueWireUses_pos_of_gate (List.getElem_mem hu₀)
            (hor_u.elim (fun h => Or.inl ⟨hLR_u.1, h⟩) (fun h => Or.inr ⟨hLR_u.2, h⟩))⟩
        have hnd_c : C.nonDegenerateCount = C.size := by
          dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.size]
          rw [List.filter_eq_self.mpr
            fun g hg => by rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩; simp [(hred k hk).1]]
        let branch_base (b : Bool) := applyStep_var_base hwf hred v hv_vc hvc2 S hpw_S hS_spec hv_av b
        refine ⟨.var v, ?_, rfl, hv_vc, fun _ h => (List.mem_singleton.mp h) ▸ hv_av, fun b => ?_, fun _ => ?_⟩
        · dsimp only [u2ShrinkLabel?]; rw [hnot_empty, hf]; rfl
        · obtain ⟨h1, h2, h3, h4, h5, h6u, h7, h8, h9⟩ := branch_base b
          exact ⟨h1, h2, h3, h4, h5, h6u hu, fun i hi =>
            ⟨(h7 i hi).1, fun hm => (h7 i hi).2 (List.mem_singleton.mp hm)⟩,
            h8, fun _ => by omega, fun _ => by have := h9 hnd_c; omega⟩
        · by_cases hS3 : 3 ≤ S.length
          · have hbf := (branch_base false).2.2.2.2.2.2.2.2 hnd_c
            have hbt := (branch_base true).2.2.2.2.2.2.2.2 hnd_c; omega
          · have hS_eq2 : S.length = 2 := by omega
            have hS_list : S = [u₀, w₀] := list_length_eq_two_mem hS_eq2
            have h_other_u : ∀ j (hj : j < C.gates.length), j ≠ u₀ → j ≠ w₀ →
                (C.gates[j]'hj).lhs ≠ v ∧ (C.gates[j]'hj).rhs ≠ v := fun j hj hju hjw => by
              constructor <;> intro heq <;>
                [have hm := mem_varConsumers_iff.mpr ⟨hj, Or.inl heq⟩;
                 have hm := mem_varConsumers_iff.mpr ⟨hj, Or.inr heq⟩] <;>
                change j ∈ S at hm <;> rw [hS_list] at hm <;> simp [hju, hjw] at hm
            have hand_u := isAndType_of_isU2_not_deg (hu _ (List.getElem_mem hu₀)) hnd_u
            have hand_w := isAndType_of_isU2_not_deg (hu _ (List.getElem_mem hw₀)) hnd_w
            have hno_uw := no_triangle_two_consumers hwf hred hnr hv_vc huw hw₀ hor_u hor_w
            let b₁ := andConstBranch (C.gates[u₀]'hu₀) v; let b₂ := andConstBranch (C.gates[w₀]'hw₀) v
            have hD_prop : ∀ b : Bool,
                let D := C.restrictVarKeep v b
                ∀ j (hj : j < D.gates.length), j ≠ u₀ → j ≠ w₀ →
                  (D.gates[j]'hj).op.isDegenerate = false ∧ (D.gates[j]'hj).lhs ≠ (D.gates[j]'hj).rhs := by
              intro b D j hj hju hjw; dsimp only [D, B2Circuit.restrictVarKeep] at hj ⊢
              rw [List.length_map] at hj; rw [List.getElem_map]
              have hnr := h_other_u j hj hju hjw
              simp only [hnr.1, hnr.2, and_false, ↓reduceIte]; exact ⟨(hred j hj).1, (hred j hj).2.1⟩
            by_cases hbb : b₁ = b₂
            · have h_two := elimConst_twoConst_drops (C.restrictVarKeep_wellFormed hwf v b₁ hvc2) huw
                (by simp [B2Circuit.restrictVarKeep]; exact hw₀)
                (restrictVarKeep_andGate_isConst hu₀ hand_u hor_u rfl)
                (restrictVarKeep_andGate_isConst hw₀ hand_w hor_w hbb)
                (fun j hj hju hjw => (hD_prop b₁ j hj hju hjw).1)
                (fun j hj hju hjw => (hD_prop b₁ j hj hju hjw).2)
                (restrictVarKeep_gate_wireUses_pos hred v hv_vc b₁)
                (by have hw1 : w₀ < (C.restrictVarKeep v b₁).gates.length := by
                      simp [B2Circuit.restrictVarKeep]; exact hw₀
                    rw [restrictVarKeep_getElem C v b₁ hw1 hw₀]
                    dsimp only; have hvc_le : v < C.varCount := hv_vc
                    constructor <;> (
                      intro heq
                      dsimp only [B2Circuit.restrictVarKeep] at heq
                      split_ifs at heq <;> try dsimp only at heq
                      all_goals omega))
              have h5 := applyStep_var_drop_mu_of_const_or_drop hwf v hv_vc hvc2 b₁ hv_av
                (fun i hi => (branch_base b₁).2.2.2.2.2.2.1 i hi) 2 2 h5mu hnd_c
                (hS_eq2 ▸ nonDeg_restrictVarKeep_drops b₁ S hpw_S hS_spec) h_two
              have h3 := (branch_base (!b₁)).2.2.2.2.2.2.2.2 hnd_c
              cases hb1 : b₁ <;> (rw [hb1] at h5 h3; simp at h3; omega)
            · have one_branch_4 : ∀ b : Bool, b = b₁ ∨ b = b₂ → mu (applyStep C (.var v) b) + 4 ≤ mu C := by
                intro b hbor
                let D := C.restrictVarKeep v b; have hwf_d := C.restrictVarKeep_wellFormed hwf v b hvc2
                have hu_d : u₀ < D.gates.length := by simp [D, B2Circuit.restrictVarKeep]; exact hu₀
                have hw_d : w₀ < D.gates.length := by simp [D, B2Circuit.restrictVarKeep]; exact hw₀
                have h_one : (∃ b0, (elimConstGates D).out = .const b0) ∨
                    (elimConstGates D).nonDegenerateCount + 1 ≤ D.nonDegenerateCount := by
                  rcases hbor with rfl | rfl
                  · refine elimConst_first_const_drops hwf_d hu_d
                      (restrictVarKeep_andGate_isConst hu₀ hand_u hor_u rfl)
                      (fun i hi =>
                        isConst_isDegenerate_false (hD_prop b₁ i (Nat.lt_trans hi hu_d) (by omega) (by omega)).1)
                      (restrictVarKeep_gate_wireUses_pos hred v hv_vc b₁ u₀ hu_d)
                      (fun q hq => by
                        obtain ⟨hq_lt, horq⟩ := mem_varConsumers_iff.mp hq
                        have hgw_d := hwf_d.2 ⟨q, hq_lt⟩; dsimp only [D] at hgw_d horq
                        have hD_vc : (C.restrictVarKeep v b₁).varCount = C.varCount := rfl
                        rw [hD_vc] at hgw_d horq
                        have hqu : u₀ < q := by rcases horq with h | h <;> omega
                        have hqw : q ≠ w₀ := fun hqw => by
                          have hq_lt0 : q < C.gates.length := by simpa [D, B2Circuit.restrictVarKeep] using hq_lt
                          rw [restrictVarKeep_getElem C v b₁ hq_lt hq_lt0] at horq
                          subst hqw; dsimp only at horq; have hvc_lt := hv_vc
                          rcases horq with hL | hR
                          · split_ifs at hL <;> try dsimp only at hL
                            all_goals omega
                          · split_ifs at hR <;> try dsimp only at hR
                            all_goals omega
                        exact ⟨hq_lt, (hD_prop b₁ q hq_lt (by omega) hqw).1⟩)
                  · have hb_ne : b₂ = !b₁ := by
                      cases hb1 : b₁ <;> cases hb2 : b₂ <;> simp [hb1, hb2] at hbb ⊢
                    have hu_nc : (D.gates[u₀]'hu_d).op.isConst = false :=
                      restrictVarKeep_andGate_nonConst hu₀ hand_u (hred u₀ hu₀).2.1 hor_u hb_ne
                    refine elimConst_first_const_drops hwf_d hw_d
                      (restrictVarKeep_andGate_isConst hw₀ hand_w hor_w rfl)
                      (fun i hi => if hiu : i = u₀ then hiu ▸ hu_nc
                        else isConst_isDegenerate_false (hD_prop b₂ i (Nat.lt_trans hi hw_d) hiu (by omega)).1)
                      (restrictVarKeep_gate_wireUses_pos hred v hv_vc b₂ w₀ hw_d)
                      (fun q hq => by
                        obtain ⟨hq_lt, horq⟩ := mem_varConsumers_iff.mp hq
                        have hgw_d := hwf_d.2 ⟨q, hq_lt⟩; dsimp only [D] at hgw_d horq
                        have hD_vc : (C.restrictVarKeep v b₂).varCount = C.varCount := rfl
                        rw [hD_vc] at hgw_d horq
                        have hqw : w₀ < q := by rcases horq with h | h <;> omega
                        exact ⟨hq_lt, (hD_prop b₂ q hq_lt (by omega) (by omega)).1⟩)
                exact applyStep_var_drop_mu_of_const_or_drop hwf v hv_vc hvc2 b hv_av
                  (fun i hi => (branch_base b).2.2.2.2.2.2.1 i hi) 2 1 (by omega) hnd_c
                  (hS_eq2 ▸ nonDeg_restrictVarKeep_drops b S hpw_S hS_spec) h_one
              have hf_4 : false = b₁ ∨ false = b₂ := by
                cases hb1 : b₁ <;> cases hb2 : b₂ <;> simp [hb1, hb2] at hbb ⊢
              have ht_4 : true = b₁ ∨ true = b₂ := by
                cases hb1 : b₁ <;> cases hb2 : b₂ <;> simp [hb1, hb2] at hbb ⊢
              have := one_branch_4 false hf_4; have := one_branch_4 true ht_4; omega

end U2Shrinkage

/-! ## Section 4: `B_2` One-Step Shrinkage (`Lemma 4.1`) -/

section B2Shrinkage

private theorem flipLeftRight_isConst (op : B2Op) :
    (op.isConst = true → op.flipLeft.isConst = true ∧ op.flipRight.isConst = true) ∧
    (op.flipLeft.isConst = true → op.isConst = true) ∧
    (op.flipRight.isConst = true → op.isConst = true) := by
  rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem flipLeftRight_isDegenerate (op : B2Op) :
    (op.isDegenerate = true → op.flipLeft.isDegenerate = true ∧ op.flipRight.isDegenerate = true) ∧
    (op.flipLeft.isDegenerate = true → op.isDegenerate = true) ∧
    (op.flipRight.isDegenerate = true → op.isDegenerate = true) := by
  rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem linearXor_restrict_nonConst {op : B2Op} (hlx : op.isLinearXor = true) (b : Bool) :
    (op.fixLeft b).isConst = false ∧ (op.fixRight b).isConst = false ∧ op.isConst = false := by
  rcases op with ⟨a, b0, c, d⟩; revert hlx; cases a <;> cases b0 <;> cases c <;> cases d <;> cases b <;> decide

private theorem not_deg_isLinearXor_or_isAndType {op : B2Op} (hnd : op.isDegenerate = false) :
    op.isLinearXor = true ∨ op.isAndType = true := by
  rcases op with ⟨a, b, c, d⟩; revert hnd; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem isLinearXor_not_deg {op : B2Op} (hlx : op.isLinearXor = true) : op.isDegenerate = false := by
  rcases op with ⟨a, b, c, d⟩; revert hlx; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem isLinearXor_not_andType {op : B2Op} (hlx : op.isLinearXor = true) : op.isAndType = false := by
  rcases op with ⟨a, b, c, d⟩; revert hlx; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem restrictVarKeep_linearXor_nonConst {C : B2Circuit} {v k : Nat} (hk : k < C.gates.length)
    (hlx : (C.gates[k]'hk).op.isLinearXor = true) (hne : (C.gates[k]'hk).lhs ≠ (C.gates[k]'hk).rhs) (b : Bool) :
    ((C.restrictVarKeep v b).gates[k]'(by simp [B2Circuit.restrictVarKeep]; exact hk)).op.isConst = false := by
  have hk' : k < (C.restrictVarKeep v b).gates.length := by simp [B2Circuit.restrictVarKeep]; exact hk
  rw [restrictVarKeep_getElem C v b hk' hk]; set g := C.gates[k]'hk
  by_cases hl : g.lhs = v <;> by_cases hr : g.rhs = v
  · exact absurd (hl.trans hr.symm) hne
  · simp [hl, hr, (linearXor_restrict_nonConst hlx b).1]
  · simp [hl, hr, (linearXor_restrict_nonConst hlx b).2.1]
  · simp [hl, hr, (linearXor_restrict_nonConst hlx b).2.2]

private theorem substVarKeep_nonDeg_le (C : B2Circuit) (p w : Nat) (sgn : Bool) :
    (C.substVarKeep p w sgn).nonDegenerateCount ≤ C.nonDegenerateCount := by
  let subGate : B2Gate → B2Gate := fun g =>
    let op1 := if g.lhs = p && sgn then g.op.flipLeft else g.op
    let op2 := if g.rhs = p && sgn then op1.flipRight else op1
    ⟨op2, if g.lhs = p then w else g.lhs, if g.rhs = p then w else g.rhs⟩
  have h := nonDeg_drop_count subGate (fun g hg => by
    dsimp only [subGate]; split_ifs
    · exact ((flipLeftRight_isDegenerate _).1 ((flipLeftRight_isDegenerate g.op).1 hg).2).1
    · exact ((flipLeftRight_isDegenerate g.op).1 hg).2
    · exact ((flipLeftRight_isDegenerate g.op).1 hg).1
    · exact hg) C.gates [] List.Pairwise.nil (fun _ h => by cases h)
  simpa [B2Circuit.nonDegenerateCount, B2Circuit.substVarKeep, subGate] using h

private theorem activeVars_subset_substVarKeep (C : B2Circuit) (p target : Nat) (htgt : target ≠ p) (sgn : Bool) :
    ∀ i ∈ activeVars (C.substVarKeep p target sgn), (i ∈ activeVars C ∨ i = target) ∧ i ≠ p := by
  intro i hi; rcases mem_activeVars_iff.mp hi with ⟨hi_vc, hwu⟩
  have hi_vc' : i < C.varCount := hi_vc
  have hne : i ≠ p := by
    intro hip
    have hwu_p : 0 < trueWireUses (C.substVarKeep p target sgn) p := hip ▸ hwu
    have hzero : ((C.substVarKeep p target sgn).gates.map fun g =>
        (if opReadsLeft g.op && g.lhs == p then 1 else 0) +
        (if opReadsRight g.op && g.rhs == p then 1 else 0)).sum = 0 := by
      dsimp only [B2Circuit.substVarKeep]; refine sum_map_eq_zero_of_all _ _ fun g' hg' => ?_
      rcases List.mem_map.mp hg' with ⟨g, _, rfl⟩
      have hL : (if g.lhs = p then target else g.lhs) ≠ p := by split_ifs <;> omega
      have hR : (if g.rhs = p then target else g.rhs) ≠ p := by split_ifs <;> omega
      simp [hL, hR]
    dsimp only [trueWireUses] at hwu_p; rw [hzero, Nat.zero_add] at hwu_p
    dsimp only [B2Circuit.substVarKeep] at hwu_p
    cases ho : C.out with
    | const _ => rw [ho] at hwu_p; simp at hwu_p
    | wire idx _ =>
        rw [ho] at hwu_p; dsimp only at hwu_p
        by_cases heq : idx = p
        · simp [heq, htgt] at hwu_p
        · simp [heq] at hwu_p
  refine ⟨?_, hne⟩; by_cases hit : i = target
  · exact Or.inr hit
  · left; refine mem_activeVars_iff.mpr ⟨hi_vc', ?_⟩; by_contra h0
    have hwu0 : trueWireUses C i = 0 := Nat.eq_zero_of_not_pos h0
    have hzero_g : ∀ g ∈ C.gates, (opReadsLeft g.op = true → g.lhs ≠ i) ∧
        (opReadsRight g.op = true → g.rhs ≠ i) := fun g hg => by
      dsimp only [trueWireUses] at hwu0
      have hs0 : (C.gates.map fun g => (if opReadsLeft g.op && g.lhs == i then 1 else 0) +
          (if opReadsRight g.op && g.rhs == i then 1 else 0)).sum = 0 := by omega
      have hle : ((if opReadsLeft g.op && g.lhs == i then 1 else 0) +
          (if opReadsRight g.op && g.rhs == i then 1 else 0) : Nat) ≤
          (C.gates.map fun g => (if opReadsLeft g.op && g.lhs == i then 1 else 0) +
            (if opReadsRight g.op && g.rhs == i then 1 else 0)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)
      rw [hs0] at hle; constructor <;> intro hr heq <;> simp [hr, heq] at hle
    have hnew_sum : ((C.substVarKeep p target sgn).gates.map fun g =>
        (if opReadsLeft g.op && g.lhs == i then 1 else 0) +
        (if opReadsRight g.op && g.rhs == i then 1 else 0)).sum = 0 := by
      dsimp only [B2Circuit.substVarKeep]; refine sum_map_eq_zero_of_all _ _ fun g' hg' => ?_
      rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩; obtain ⟨hL0, hR0⟩ := hzero_g g hg
      have hflip : ∀ (op : B2Op),
          opReadsLeft op.flipLeft = opReadsLeft op ∧ opReadsLeft op.flipRight = opReadsLeft op ∧
          opReadsRight op.flipLeft = opReadsRight op ∧ opReadsRight op.flipRight = opReadsRight op :=
        fun op => by rcases op with ⟨a, b0, c, d⟩; cases a <;> cases b0 <;> cases c <;> cases d <;> decide
      have hflip_lr : ∀ (q1 q2 : Bool) (op : B2Op),
          opReadsLeft (if q2 then (if q1 then op.flipLeft else op).flipRight else if q1 then op.flipLeft else op) =
            opReadsLeft op ∧
          opReadsRight (if q2 then (if q1 then op.flipLeft else op).flipRight else if q1 then op.flipLeft else op) =
            opReadsRight op := fun q1 q2 op => by
        cases q1 <;> cases q2 <;> simp [hflip]
      have hL_ne : (if g.lhs = p then target else g.lhs) = i → g.lhs = i := by split_ifs <;> omega
      have hR_ne : (if g.rhs = p then target else g.rhs) = i → g.rhs = i := by split_ifs <;> omega
      have h1 : (opReadsLeft (if (decide (g.rhs = p) && sgn) = true then
          (if (decide (g.lhs = p) && sgn) = true then g.op.flipLeft else g.op).flipRight
          else if (decide (g.lhs = p) && sgn) = true then g.op.flipLeft else g.op) &&
          ((if g.lhs = p then target else g.lhs) == i)) = false := by
        rw [(hflip_lr (decide (g.lhs = p) && sgn) (decide (g.rhs = p) && sgn) g.op).1]
        cases hrl : opReadsLeft g.op <;> simp; exact fun h => hL0 hrl (hL_ne h)
      have h2 : (opReadsRight (if (decide (g.rhs = p) && sgn) = true then
          (if (decide (g.lhs = p) && sgn) = true then g.op.flipLeft else g.op).flipRight
          else if (decide (g.lhs = p) && sgn) = true then g.op.flipLeft else g.op) &&
          ((if g.rhs = p then target else g.rhs) == i)) = false := by
        rw [(hflip_lr (decide (g.lhs = p) && sgn) (decide (g.rhs = p) && sgn) g.op).2]
        cases hrr : opReadsRight g.op <;> simp; exact fun h => hR0 hrr (hR_ne h)
      rw [h1, h2]; rfl
    dsimp only [trueWireUses] at hwu; rw [hnew_sum, Nat.zero_add] at hwu
    dsimp only [B2Circuit.substVarKeep] at hwu; cases ho : C.out with
    | const _ => rw [ho] at hwu; simp at hwu
    | wire idx _ =>
        rw [ho] at hwu; dsimp only at hwu
        have hidx_ne : idx ≠ i := by
          dsimp only [trueWireUses] at hwu0; rw [ho] at hwu0; by_contra h; subst h; simp at hwu0
        by_cases hp : idx = p
        · simp [hp, show target ≠ i from fun h => hit h.symm] at hwu
        · simp [hp, hidx_ne] at hwu

private theorem substVarKeep_wire_wellFormed {C : B2Circuit} (hwf : C.WellFormed) (p w m : Nat)
    (hm : m ≤ C.gates.length) (hw_lt : w < C.varCount + m)
    (hclean : ∀ k (hk : k < m), (C.gates[k]'(Nat.lt_of_lt_of_le hk hm)).lhs ≠ p ∧
      (C.gates[k]'(Nat.lt_of_lt_of_le hk hm)).rhs ≠ p) (sgn : Bool) :
    (C.substVarKeep p w sgn).WellFormed := by
  apply B2Circuit.wellFormed_of_forall
  · have hco := hwf.1; cases ho : C.out with
    | const _ => dsimp only [B2Circuit.substVarKeep]; rw [ho]; rfl
    | wire idx _ =>
        rw [ho] at hco; simp only [B2Out.valid, decide_eq_true_eq] at hco
        dsimp only [B2Circuit.substVarKeep]; rw [ho, List.length_map]; dsimp only
        split_ifs
        · simp only [B2Out.valid, decide_eq_true_eq]
          exact Nat.lt_of_lt_of_le hw_lt (Nat.add_le_add_left hm _)
        · simp only [B2Out.valid, decide_eq_true_eq]; exact hco
  · intro k hk; dsimp only [B2Circuit.substVarKeep] at hk ⊢; rw [List.length_map] at hk; rw [List.getElem_map]
    have hgk := hwf.2 ⟨k, hk⟩; dsimp only at hgk ⊢
    by_cases hkm : k < m
    · have hcl := hclean k hkm; simp only [hcl.1, hcl.2, ↓reduceIte]; exact hgk
    · constructor
      · by_cases hl : (C.gates[k]'hk).lhs = p
        · simp only [hl, ↓reduceIte]; exact Nat.lt_of_lt_of_le hw_lt (Nat.add_le_add_left (by omega) _)
        · simp only [hl, ↓reduceIte]; exact hgk.1
      · by_cases hr : (C.gates[k]'hk).rhs = p
        · simp only [hr, ↓reduceIte]; exact Nat.lt_of_lt_of_le hw_lt (Nat.add_le_add_left (by omega) _)
        · simp only [hr, ↓reduceIte]; exact hgk.2

private theorem substVarKeep_wire_eval {C : B2Circuit} (hwf : C.WellFormed)
    (p w m : Nat) (hp : p < C.varCount) (hm : m ≤ C.gates.length)
    (_hw_ge : C.varCount ≤ w) (hw_lt : w < C.varCount + m)
    (hclean : ∀ k (hk : k < m), (C.gates[k]'(Nat.lt_of_lt_of_le hk hm)).lhs ≠ p ∧
      (C.gates[k]'(Nat.lt_of_lt_of_le hk hm)).rhs ≠ p) (sgn : Bool)
    {z : Word} (hz : z.length = C.varCount) :
    let valW := OracleCircuit.lookup (evalB2Gates (C.gates.take m) (padInput C.varCount z)) w
    (C.substVarKeep p w sgn).eval z = C.eval (setBit z p (xor valW sgn)) := by
  let valW := OracleCircuit.lookup (evalB2Gates (C.gates.take m) (padInput C.varCount z)) w
  let b := xor valW sgn
  let subGate : B2Gate → B2Gate := fun g =>
    let op1 := if g.lhs = p && sgn then g.op.flipLeft else g.op
    let op2 := if g.rhs = p && sgn then op1.flipRight else op1
    ⟨op2, if g.lhs = p then w else g.lhs, if g.rhs = p then w else g.rhs⟩
  have htake_map : (C.gates.take m).map subGate = C.gates.take m :=
    List.ext_getElem (by simp) fun idx hi _ => by
      have hid_m : idx < m := by rw [List.length_map, List.length_take_of_le hm] at hi; exact hi
      have hcl := hclean idx hid_m
      rw [List.getElem_map, List.getElem_take]
      dsimp only [subGate]; simp [hcl.1, hcl.2]
  have hind : ∀ (k : Nat) (hk : k ≤ C.gates.length),
      (evalB2Gates ((C.gates.take k).map subGate) (padInput C.varCount z)).length = C.varCount + k ∧
      (evalB2Gates (C.gates.take k) (padInput C.varCount (setBit z p b))).length = C.varCount + k ∧
      ∀ w0 < C.varCount + k, w0 ≠ p →
        OracleCircuit.lookup (evalB2Gates ((C.gates.take k).map subGate) (padInput C.varCount z)) w0 =
          OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount (setBit z p b))) w0 := by
    intro k; induction k with
    | zero =>
        intro _
        simp only [List.take_zero, List.map_nil, evalB2Gates, padInput_length, Nat.add_zero, true_and]
        intro w0 hw0 hwn
        rw [lookup_padInput z hw0, lookup_padInput (setBit z p b) hw0, lookup_setBit (hz ▸ hw0)]
        simp only [hwn, ↓reduceIte]
    | succ k ih =>
        intro hk; have hk0 : k < C.gates.length := by omega
        rcases ih (by omega) with ⟨hl1, hl2, hagree⟩
        rw [List.take_succ_eq_append_getElem hk0, List.map_append, List.map_singleton,
          evalB2Gates_append, evalB2Gates_append]
        set v₁ := evalB2Gates ((C.gates.take k).map subGate) (padInput C.varCount z)
        set v₂ := evalB2Gates (C.gates.take k) (padInput C.varCount (setBit z p b))
        let g := C.gates[k]'hk0; have hg_wf := hwf.2 ⟨k, hk0⟩
        have hbp : OracleCircuit.lookup v₂ p = b := by
          rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hp),
            lookup_padInput (setBit z p b) hp, lookup_setBit (hz ▸ hp)]; simp only [↓reduceIte]
        have hflipL : ∀ (op : B2Op) (q x y : Bool), (if q then op.flipLeft else op).eval x y =
            op.eval (if q then !x else x) y := fun op q x y => by cases q <;> simp [B2Op.eval_flipLeft]
        have hflipR : ∀ (op : B2Op) (q x y : Bool), (if q then op.flipRight else op).eval x y =
            op.eval x (if q then !y else y) := fun op q x y => by cases q <;> simp [B2Op.eval_flipRight]
        have hstep : (subGate g).op.eval (OracleCircuit.lookup v₁ (subGate g).lhs)
              (OracleCircuit.lookup v₁ (subGate g).rhs) =
            g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs) := by
          by_cases hkm : k < m
          · have hcl := hclean k hkm
            have hgl : g.lhs ≠ p := hcl.1
            have hgr : g.rhs ≠ p := hcl.2
            have hsg : subGate g = g := by dsimp only [subGate]; simp [hgl, hgr]
            rw [hsg, hagree g.lhs hg_wf.1 hgl, hagree g.rhs hg_wf.2 hgr]
          · have hmk : m ≤ k := by omega
            have htk_eq : C.gates.take k = C.gates.take m ++ (C.gates.take k).drop m := by
              have := List.take_append_drop m (C.gates.take k)
              rw [List.take_take, Nat.min_eq_left hmk] at this; exact this.symm
            have hv1w : OracleCircuit.lookup v₁ w = valW := by
              dsimp only [v₁]; rw [htk_eq, List.map_append, htake_map, evalB2Gates_append]
              rw [evalB2Gates_prefix _ _
                (by rw [evalB2Gates_length, padInput_length, List.length_take_of_le hm]; exact hw_lt)]
            have hwire : ∀ (w0 : Nat) (hw0 : w0 < C.varCount + k),
                (if decide (w0 = p) && sgn then !OracleCircuit.lookup v₁ (if w0 = p then w else w0)
                  else OracleCircuit.lookup v₁ (if w0 = p then w else w0)) =
                  OracleCircuit.lookup v₂ w0 := fun w0 hw0 => by
              by_cases hwp : w0 = p
              · subst hwp; simp only [↓reduceIte, decide_true, Bool.true_and, hv1w, hbp, b]
                cases sgn <;> [exact (Bool.xor_false _).symm; exact (Bool.xor_true _).symm]
              · simp only [hwp, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
                exact hagree w0 hw0 hwp
            dsimp only [subGate]; rw [hflipR, hflipL, hwire g.lhs hg_wf.1, hwire g.rhs hg_wf.2]
        dsimp only [evalB2Gates]
        refine ⟨by rw [List.length_append, List.length_singleton, hl1, Nat.add_assoc],
          by rw [List.length_append, List.length_singleton, hl2, Nat.add_assoc], fun w0 hw0 hwn => ?_⟩
        by_cases hlast : w0 = C.varCount + k
        · subst hlast; rw [lookup_append_singleton_eq hl1, lookup_append_singleton_eq hl2]; exact hstep
        · have hlt : w0 < C.varCount + k := by omega
          rw [lookup_append_left_lt (hl1 ▸ hlt), lookup_append_left_lt (hl2 ▸ hlt)]; exact hagree w0 hlt hwn
  have hall := hind C.gates.length (Nat.le_refl _)
  rw [List.take_length] at hall; rcases hall with ⟨_, _, hagree⟩
  have hco := hwf.1; dsimp only [B2Circuit.eval, B2Circuit.substVarKeep]
  cases ho : C.out with
  | const c => rfl
  | wire idx neg =>
      rw [ho] at hco; simp only [B2Out.valid, decide_eq_true_eq] at hco; dsimp only
      by_cases heq : idx = p
      · subst heq; simp only [↓reduceIte, B2Out.eval]
        have hbp : OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount (setBit z idx b))) idx = b := by
          rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hp),
            lookup_padInput (setBit z idx b) hp, lookup_setBit (hz ▸ hp)]; simp only [↓reduceIte]
        have htk_m : C.gates = C.gates.take m ++ C.gates.drop m := (List.take_append_drop m C.gates).symm
        have hv1w : OracleCircuit.lookup (evalB2Gates (C.gates.map subGate) (padInput C.varCount z)) w = valW := by
          conv_lhs => rw [htk_m, List.map_append, htake_map, evalB2Gates_append]
          rw [evalB2Gates_prefix _ _
            (by rw [evalB2Gates_length, padInput_length, List.length_take_of_le hm]; exact hw_lt)]
        rw [hbp, hv1w]; dsimp only [b]; cases valW <;> cases neg <;> cases sgn <;> rfl
      · simp only [heq, ↓reduceIte, B2Out.eval]; rw [hagree idx hco heq]

private theorem evalXorList_erase_eq (xs : List Nat) (p : Nat) (hp : p ∈ xs) (z : Word) :
    evalXorList xs z = xor (z.getD p false) (evalXorList (xs.erase p) z) := by
  induction xs with
  | nil => cases hp
  | cons a as ih =>
      rw [List.erase_cons]; split_ifs with heq
      · have hpa : a = p := beq_iff_eq.mp heq
        subst hpa; rw [evalXorList_cons]
      · have hne : a ≠ p := fun h => heq (beq_iff_eq.mpr h)
        have hp' : p ∈ as := (List.mem_cons.mp hp).elim (fun h => absurd h.symm hne) id
        rw [evalXorList_cons, evalXorList_cons, ih hp']
        cases z.getD a false <;> cases z.getD p false <;> cases evalXorList (as.erase p) z <;> rfl

private theorem mem_erase_ne {xs : List Nat} (hnd : xs.Nodup) {p i : Nat} (hi : i ∈ xs.erase p) : i ≠ p := by
  induction xs with
  | nil => cases hi
  | cons a as ih =>
      rw [List.erase_cons] at hi; split_ifs at hi with heq
      · obtain rfl : a = p := beq_iff_eq.mp heq
        exact fun h => (List.nodup_cons.mp hnd).1 (h ▸ hi)
      · rcases List.mem_cons.mp hi with rfl | hi'
        · exact fun h => heq (beq_iff_eq.mpr h)
        · exact ih (List.nodup_cons.mp hnd).2 hi'

private theorem xorForm_pivot_eq {n : Nat} (f : XorForm) (p : Nat) (hp : p ∈ f.supp)
    (hp_lt : p < n) (z : Word) (hz : z.length = n) :
    evalXorForm f z = xor (OracleCircuit.lookup z p) (evalXorForm ⟨f.supp.erase p, f.const⟩ z) := by
  dsimp only [evalXorForm]
  have hget : OracleCircuit.lookup z p = z.getD p false := by
    dsimp only [OracleCircuit.lookup]; simp [hz ▸ hp_lt]
  rw [hget, evalXorList_erase_eq f.supp p hp z]
  cases f.const <;> cases z.getD p false <;> cases evalXorList (f.supp.erase p) z <;> rfl

private theorem nonDeg_prependGates_le (C : B2Circuit) (gs : List B2Gate) :
    (prependGates C gs).nonDegenerateCount ≤ C.nonDegenerateCount + gs.length := by
  dsimp only [B2Circuit.nonDegenerateCount, prependGates]
  rw [List.filter_append, List.length_append]
  have h1 : (gs.filter fun g => !g.op.isDegenerate).length ≤ gs.length := List.length_filter_le _ _
  have h2 : ((C.gates.map fun g : B2Gate => B2Gate.mk g.op
      (if g.lhs < C.varCount then g.lhs else g.lhs + gs.length)
      (if g.rhs < C.varCount then g.rhs else g.rhs + gs.length)).filter fun g => !g.op.isDegenerate).length =
      (C.gates.filter fun g => !g.op.isDegenerate).length := by
    rw [List.filter_map, List.length_map]; congr 1
  omega

private theorem substXorVar_spec (C : B2Circuit) (hwf : C.WellFormed)
    (p : Nat) (f : XorForm) (b : Bool)
    (hfw : f.supp.Pairwise (· < ·) ∧ 2 ≤ f.supp.length ∧ p ∈ f.supp ∧ ∀ i ∈ f.supp, i < C.varCount) :
    let R := substXorVar C p f b
    R.varCount = C.varCount ∧ R.WellFormed ∧
    R.nonDegenerateCount + 2 ≤ C.nonDegenerateCount + f.supp.length ∧
    (∀ i ∈ activeVars R, (i ∈ activeVars C ∨ i ∈ f.supp) ∧ i ≠ p) ∧
    (∀ z : Word, z.length = C.varCount → evalXorForm f z = b → R.eval z = C.eval z) ∧
    (∀ c0, C.out = .const c0 → R.out = .const c0) := by
  obtain ⟨hpw, hf2, hp_mem, hvars_vc⟩ := hfw
  have hnd : f.supp.Nodup := List.Pairwise.imp (fun {a b} (h : a < b) => Nat.ne_of_lt h) hpw
  have hp_vc : p < C.varCount := hvars_vc p hp_mem
  have hxs_len : (f.supp.erase p).length + 1 = f.supp.length := by
    have := List.length_erase_of_mem hp_mem; omega
  have hxs_mem : ∀ i ∈ f.supp.erase p, i ∈ f.supp ∧ i ≠ p := fun i hi =>
    ⟨List.mem_of_mem_erase hi, mem_erase_ne hnd hi⟩
  cases hxs : f.supp.erase p with
  | nil => rw [hxs, List.length_nil] at hxs_len; omega
  | cons q₁ rest =>
      cases rest with
      | nil =>
          have hxs2 : f.supp.length = 2 := by rw [hxs] at hxs_len; simpa using hxs_len.symm
          have hR_eq : substXorVar C p f b = C.substVarKeep p q₁ (xor f.const b) := by
            dsimp only [substXorVar]; rw [hxs]
          obtain ⟨hq1_f, hq1_ne⟩ := hxs_mem q₁ (hxs ▸ List.mem_cons_self)
          have hq1_vc : q₁ < C.varCount := hvars_vc q₁ hq1_f
          have hnd_r := Nat.le_trans (Nat.add_le_add_right (substVarKeep_nonDeg_le C p q₁ (xor f.const b)) 2)
            (by omega : C.nonDegenerateCount + 2 ≤ C.nonDegenerateCount + f.supp.length)
          refine ⟨by rw [hR_eq]; rfl, by rw [hR_eq]; exact C.substVarKeep_wellFormed hwf hq1_vc _,
            by rw [hR_eq]; exact hnd_r, fun i hi => ?_, fun z hz hev => ?_,
            fun c0 ho => by rw [hR_eq]; dsimp only [B2Circuit.substVarKeep]; rw [ho]⟩
          · rw [hR_eq] at hi
            obtain ⟨hor, hne⟩ := activeVars_subset_substVarKeep C p q₁ hq1_ne _ i hi
            exact ⟨hor.imp_right (fun h => by subst h; exact hq1_f), hne⟩
          · rw [hR_eq, C.substVarKeep_eval hwf hp_vc hq1_vc hq1_ne.symm _ hz]
            have hq1_ev : evalXorForm ⟨f.supp.erase p, f.const⟩ z = xor f.const (z.getD q₁ false) := by
              rw [hxs]; simp [evalXorForm, evalXorList]
            have hpiv := xorForm_pivot_eq f p hp_mem hp_vc z hz
            rw [hq1_ev, hev] at hpiv
            have hgetq : OracleCircuit.lookup z q₁ = z.getD q₁ false := by
              dsimp only [OracleCircuit.lookup]; simp [hz ▸ hq1_vc]
            have hxp : OracleCircuit.lookup z p = xor (OracleCircuit.lookup z q₁) (xor f.const b) := by
              rw [hgetq]; revert hpiv
              cases OracleCircuit.lookup z p <;> cases z.getD q₁ false <;>
                cases f.const <;> cases b <;> decide
            rw [← hxp, setBit_eq_self_of_lookup hz hp_vc rfl]
      | cons q₂ rest' =>
          let xs := q₁ :: q₂ :: rest'
          have hxs_eq : f.supp.erase p = xs := hxs
          have hxs_ge2 : 2 ≤ xs.length := by simp [xs]
          let c := xor f.const b
          let f' : XorForm := ⟨xs, c⟩
          let chain := buildXorChain C.varCount f'
          let C₁ := prependGates C chain
          let w0 := C.varCount + chain.length - 1
          have hch_len : chain.length + 1 = xs.length := buildXorChain_length C.varCount f' hxs_ge2
          have hch_pos : 0 < chain.length := by omega
          have hch_f : chain.length + 2 = f.supp.length := by
            have hlen_xs : xs.length + 1 = f.supp.length := hxs_eq ▸ hxs_len
            omega
          have hw0_ge : C.varCount ≤ w0 := by dsimp only [w0]; omega
          have hw0_lt : w0 < C₁.varCount + chain.length := by dsimp only [w0, C₁, prependGates]; omega
          have hxs_vars : ∀ i ∈ xs, i < C.varCount := fun i hi => hvars_vc i (hxs_mem i (hxs ▸ hi)).1
          obtain ⟨hch_wf, hch_ev⟩ := buildXorChain_spec C f' hxs_ge2 hxs_vars
          obtain ⟨h1_vc, _, h1_wf, h1_av, h1_ev, _⟩ := prependGates_spec_general C chain hwf
            (fun idx hi => ⟨(hch_wf idx hi).1, (hch_wf idx hi).2.1⟩)
          have hcl_m : chain.length ≤ C₁.gates.length := by
            dsimp only [C₁, prependGates]; rw [List.length_append]; omega
          have hclean : ∀ k (hk : k < chain.length),
              (C₁.gates[k]'(Nat.lt_of_lt_of_le hk hcl_m)).lhs ≠ p ∧
              (C₁.gates[k]'(Nat.lt_of_lt_of_le hk hcl_m)).rhs ≠ p := fun k hk => by
            have hget_k : C₁.gates[k]'(Nat.lt_of_lt_of_le hk hcl_m) = chain[k]'hk := by
              dsimp only [C₁, prependGates]; exact List.getElem_append_left hk
            rw [hget_k]; have hwf_k := hch_wf k hk
            constructor <;> intro heq <;>
              exact (hxs_mem p (hxs ▸ hwf_k.2.2.1 p hp_vc (by first | exact Or.inl heq | exact Or.inr heq))).2 rfl
          have hnd_r : (C₁.substVarKeep p w0 false).nonDegenerateCount + 2 ≤
              C.nonDegenerateCount + f.supp.length := by
            have h1 := substVarKeep_nonDeg_le C₁ p w0 false
            have h2 := nonDeg_prependGates_le C chain
            change (C₁.substVarKeep p w0 false).nonDegenerateCount ≤ C₁.nonDegenerateCount at h1
            change C₁.nonDegenerateCount ≤ C.nonDegenerateCount + chain.length at h2
            omega
          have hR_eq : substXorVar C p f b = C₁.substVarKeep p w0 false := by
            dsimp only [substXorVar]; rw [hxs]
          have hwf_r : (C₁.substVarKeep p w0 false).WellFormed :=
            substVarKeep_wire_wellFormed h1_wf p w0 chain.length hcl_m (h1_vc ▸ hw0_lt) hclean false
          refine ⟨by rw [hR_eq]; exact h1_vc, by rw [hR_eq]; exact hwf_r,
            by rw [hR_eq]; exact hnd_r, fun i hi => ?_, fun z hz hev => ?_,
            fun c0 ho => by rw [hR_eq]; dsimp only [B2Circuit.substVarKeep, C₁, prependGates]; rw [ho]⟩
          · rw [hR_eq] at hi
            obtain ⟨hor, hne⟩ := activeVars_subset_substVarKeep C₁ p w0 (by omega) false i hi
            have hi_c1 : i ∈ activeVars C₁ := hor.elim id fun rfl => by
              have hi_vc := (mem_activeVars_iff.mp hi).1
              change i < C₁.varCount at hi_vc; rw [h1_vc] at hi_vc; omega
            refine ⟨(h1_av i hi_c1).imp_right ?_, hne⟩
            rintro ⟨g, hg, hpin⟩
            rcases List.mem_iff_getElem.mp hg with ⟨idx, hidx, rfl⟩
            have hi_vc : i < C.varCount := h1_vc ▸ (mem_activeVars_iff.mp hi_c1).1
            exact (hxs_mem i (hxs ▸ (hch_wf idx hidx).2.2.1 i hi_vc hpin)).1
          · have hz1 : z.length = C₁.varCount := hz.trans h1_vc.symm
            rw [hR_eq, substVarKeep_wire_eval h1_wf p w0 chain.length (h1_vc ▸ hp_vc) hcl_m
              (h1_vc ▸ hw0_ge) (h1_vc ▸ hw0_lt) hclean false hz1]
            have hval_eq : OracleCircuit.lookup (evalB2Gates (C₁.gates.take chain.length)
                (padInput C₁.varCount z)) w0 = evalXorForm f' z := by
              have htk : C₁.gates.take chain.length = chain := by
                dsimp only [C₁, prependGates]; rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
              rw [htk, h1_vc, hch_ev z hz]
            rw [hval_eq, Bool.xor_false]
            have hpiv := xorForm_pivot_eq f p hp_mem hp_vc z hz
            have hev_f' : evalXorForm f' z = OracleCircuit.lookup z p := by
              have hfx : evalXorForm f' z = xor b (evalXorForm ⟨f.supp.erase p, f.const⟩ z) := by
                dsimp only [evalXorForm, f', c]; rw [← hxs_eq]
                cases f.const <;> cases b <;> cases evalXorList (f.supp.erase p) z <;> rfl
              rw [hev] at hpiv; rw [hfx]
              revert hpiv; cases OracleCircuit.lookup z p <;>
                cases evalXorForm ⟨f.supp.erase p, f.const⟩ z <;> cases b <;> decide
            rw [hev_f', setBit_eq_self_of_lookup hz hp_vc rfl, h1_ev z hz]

private theorem no_triangle_xor {C : B2Circuit} (_hwf : C.WellFormed) (hred : C.Reduced)
    (hnr : NoRule4Triangles C) {vIdx u w : Nat} (hvu : vIdx < u) (hu : u < C.gates.length)
    (hw_vc : w < C.varCount)
    (hreads : ((C.gates[u]'hu).lhs = C.varCount + vIdx ∧ (C.gates[u]'hu).rhs = w) ∨
      ((C.gates[u]'hu).rhs = C.varCount + vIdx ∧ (C.gates[u]'hu).lhs = w)) :
    (C.gates[vIdx]'(Nat.lt_trans hvu hu)).lhs ≠ w ∧
    (C.gates[vIdx]'(Nat.lt_trans hvu hu)).rhs ≠ w := by
  have hv_lt : vIdx < C.gates.length := Nat.lt_trans hvu hu
  have hnd_v := (hred vIdx hv_lt).1; have hnd_u := (hred u hu).1
  have hr4 := hnr u hu; dsimp only [rule4Match?] at hr4
  rw [List.getElem?_eq_getElem hu] at hr4; dsimp only at hr4
  have hcheck : ∀ (pinU pinX : Nat) (mkLR mkSW : B2Op → B2Op → B2Op),
      rule4MatchSide? C u (C.gates[u]'hu) pinU pinX mkLR mkSW = none →
      pinU = C.varCount + vIdx → pinX = w →
      (C.gates[vIdx]'hv_lt).lhs ≠ w ∧ (C.gates[vIdx]'hv_lt).rhs ≠ w := by
    intro pinU pinX mkLR mkSW hm hU hX
    dsimp only [rule4MatchSide?] at hm
    have hc1 : (!(C.gates[u]'hu).op.isDegenerate && decide (C.varCount ≤ pinU)) = true := by simp [hnd_u, hU]
    have hsub : pinU - C.varCount = vIdx := by omega
    have hv_b : (!(C.gates[vIdx]'hv_lt).op.isDegenerate) = true := by simp [hnd_v]
    simp only [hc1, ↓reduceIte, hsub, hvu, List.getElem?_eq_getElem hv_lt, hv_b] at hm
    rw [hX] at hm
    constructor
    · intro hL; simp [hL] at hm
    · intro hR; by_cases hL : (C.gates[vIdx]'hv_lt).lhs = w <;> simp [hL, hR] at hm
  rcases hreads with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · have hm_r : rule4MatchSide? C u (C.gates[u]'hu) (C.gates[u]'hu).rhs (C.gates[u]'hu).lhs
        rule4LR rule4LRSwapped = none := by
      dsimp only [rule4MatchSide?]; simp [hR, Nat.not_le_of_lt hw_vc]
    rw [hm_r] at hr4; exact hcheck _ _ _ _ hr4 hL hR
  · cases hc : rule4MatchSide? C u (C.gates[u]'hu) (C.gates[u]'hu).rhs (C.gates[u]'hu).lhs
        rule4LR rule4LRSwapped with
    | some _ => rw [hc] at hr4; cases hr4
    | none => exact hcheck _ _ _ _ hc hR hL

private theorem xorCone_of_prefix {C : B2Circuit} (hwf : C.WellFormed) {u : Nat} (hu : u ≤ C.gates.length)
    (hpre : ∀ k (hk : k < u), (C.gates[k]'(Nat.lt_of_lt_of_le hk hu)).op.isLinearXor = true ∧
      wireUses C (C.varCount + k) = 1) :
    (∀ w, w < C.varCount + u → ∃ f gs, xorSubtree? C w = some (f, gs)) ∧
    (∀ j (_hj : j ≤ u) (hj_lt : j < C.gates.length), (C.gates[j]'hj_lt).op.isLinearXor = true →
      ∃ f gs, xorCone? C j = some (f, gs)) := by
  have hsub : ∀ w, w < C.varCount + u → ∃ f gs, xorSubtree? C w = some (f, gs) := by
    intro w; induction w using Nat.strong_induction_on with
    | h w ih =>
        intro hw; rw [xorSubtree_unfold]
        by_cases hvc : w < C.varCount
        · simp only [hvc, ↓reduceIte]; exact ⟨_, _, rfl⟩
        · have hj_u : w - C.varCount < u := by omega
          have hj_lt : w - C.varCount < C.gates.length := Nat.lt_of_lt_of_le hj_u hu
          have hg := hwf.2 ⟨w - C.varCount, hj_lt⟩; dsimp only at hg
          have hltL : (C.gates[w - C.varCount]'hj_lt).lhs < w := by omega
          have hltR : (C.gates[w - C.varCount]'hj_lt).rhs < w := by omega
          obtain ⟨fL, gL, hL⟩ := ih _ hltL (Nat.lt_trans hltL hw)
          obtain ⟨fR, gR, hR⟩ := ih _ hltR (Nat.lt_trans hltR hw)
          obtain ⟨hlx, hwu⟩ := hpre (w - C.varCount) hj_u
          have hwu_eq : wireUses C w = 1 := by rwa [show C.varCount + (w - C.varCount) = w by omega] at hwu
          have hbL : Nat.blt (C.gates[w - C.varCount]'hj_lt).lhs w = true := Nat.blt_eq.mpr hltL
          have hbR : Nat.blt (C.gates[w - C.varCount]'hj_lt).rhs w = true := Nat.blt_eq.mpr hltR
          simp only [hvc, ↓reduceIte, List.getElem?_eq_getElem hj_lt, hlx, hwu_eq, hbL, hbR,
            beq_self_eq_true, Bool.and_self, ↓reduceIte, hL, hR]
          exact ⟨_, _, rfl⟩
  refine ⟨hsub, fun j _hj hj_lt hlx => ?_⟩
  have hgj := hwf.2 ⟨j, hj_lt⟩; dsimp only at hgj
  obtain ⟨fL, gL, hL⟩ := hsub _ (Nat.lt_of_lt_of_le hgj.1 (by omega))
  obtain ⟨fR, gR, hR⟩ := hsub _ (Nat.lt_of_lt_of_le hgj.2 (by omega))
  dsimp only [xorCone?]; rw [List.getElem?_eq_getElem hj_lt]; dsimp only
  simp [hlx, hL, hR]

private theorem closedDeadSuffix_removeGate_cone {C : B2Circuit} (hwf : C.WellFormed)
    (hred : C.Reduced) {j : Nat} (hj : j < C.gates.length) {f : XorForm} {gs : List Nat}
    (hcone : xorCone? C j = some (f, gs)) (c : Bool) :
    ClosedDeadSuffix (C.removeGate j (.const c)) (sortDescUnique gs) := by
  obtain ⟨_, _, _, _, _, hmem_gs⟩ := xorCone_spec hwf hred hj hcone
  let C0 := C.removeGate j (.const c); let dead := sortDescUnique gs
  have hd_spec := sortDescUnique_spec gs
  have hmem_dead : ∀ k ∈ dead, k ∈ gs := fun k hk => (hd_spec.2 k).mp hk
  have huniq_use : ∀ k ∈ gs, ∀ (neg : Bool), C.out ≠ .wire (C.varCount + k) neg := fun k hk neg hco => by
    obtain ⟨_, hwu, p, _, _, hp, hpin⟩ := hmem_gs k hk
    have hle : (if (C.gates[p]'hp).lhs = C.varCount + k then 1 else 0) +
        (if (C.gates[p]'hp).rhs = C.varCount + k then 1 else 0) ≤
        (C.gates.map fun g =>
          (if g.lhs = C.varCount + k then 1 else 0) + (if g.rhs = C.varCount + k then 1 else 0)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨C.gates[p]'hp, List.getElem_mem hp, rfl⟩)
    rcases hpin with h | h <;> simp only [h, ↓reduceIte] at hle
    all_goals (dsimp only [wireUses] at hwu; rw [hco] at hwu; simp only [↓reduceIte] at hwu; omega)
  have huniq_gate : ∀ k ∈ gs, ∀ q (hq : q < C.gates.length),
      ((C.gates[q]'hq).lhs = C.varCount + k ∨ (C.gates[q]'hq).rhs = C.varCount + k) →
      q ≤ j ∧ (q < j → q ∈ gs) := by
    intro k hk q hq hpin_q; obtain ⟨_, _, p, hp_mem, _, hp, hpin_p⟩ := hmem_gs k hk
    have hp_eq : p = q := by by_contra hne; have := gate_uses_wire_gt_one hp hq hne hpin_p hpin_q; omega
    subst hp_eq; exact (List.mem_cons.mp hp_mem).elim (fun h => h ▸ ⟨Nat.le_refl _, fun h' => by omega⟩)
      fun hm => ⟨Nat.le_of_lt (hmem_gs p hm).1, fun _ => hm⟩
  refine ⟨hd_spec.1, fun k hk => ?_, fun k hk => ?_⟩
  · have hkj := (hmem_gs k (hmem_dead k hk)).1
    dsimp only [C0, B2Circuit.removeGate]
    rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hj), List.length_map, List.length_drop]; omega
  · have hk_gs := hmem_dead k hk; have hkj := (hmem_gs k hk_gs).1
    refine ⟨fun neg hout => ?_, fun q hq hor => ?_⟩
    · dsimp only [C0, B2Circuit.removeGate] at hout
      cases ho : C.out with
      | const _ => rw [ho] at hout; cases hout
      | wire idx sgn =>
          rw [ho] at hout; dsimp only [substWireInOut] at hout
          by_cases heq : idx = C.varCount + j
          · simp only [heq, ↓reduceIte, B2Out.applyNeg] at hout; cases hout
          · simp only [heq, ↓reduceIte] at hout; injection hout with hidx _
            have hid : idx = C.varCount + k := by split_ifs at hidx <;> omega
            exact huniq_use k hk_gs sgn (ho.trans (by rw [hid]))
    · by_cases hqj : q < j
      · have hq0 : q < (C.removeGate j (.const c)).gates.length := hq
        have hs1 : C0.gates[q]'hq = C.gates[q]'(Nat.lt_trans hqj hj) :=
          removeGate_getElem_lt C j (.const c) hj hq0 hqj
        rw [hs1] at hor
        exact (hd_spec.2 q).mpr ((huniq_gate k hk_gs q (Nat.lt_trans hqj hj) hor).2 hqj)
      · have hq0 : q < (C.removeGate j (.const c)).gates.length := hq
        obtain ⟨hqp1_lt, hs1⟩ := removeGate_getElem_ge C j (.const c) hj hq0 (Nat.le_of_not_lt hqj)
        change C0.gates[q]'hq = substWireInGate (C.varCount + j) (.const c) (C.gates[q + 1]'hqp1_lt) at hs1
        rw [hs1] at hor
        have hor' : (substWireInGate (C.varCount + j) (.const c) (C.gates[q + 1]'hqp1_lt)).lhs = C.varCount + k ∨
            (substWireInGate (C.varCount + j) (.const c) (C.gates[q + 1]'hqp1_lt)).rhs = C.varCount + k := hor
        have hvc_pos : 0 < C.varCount + k := by
          have := (hwf.2 ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hj⟩).1; dsimp only at this; omega
        have hpin_k : (C.gates[q + 1]'hqp1_lt).lhs = C.varCount + k ∨
            (C.gates[q + 1]'hqp1_lt).rhs = C.varCount + k := by
          dsimp only [substWireInGate] at hor'
          by_cases hgl : (C.gates[q + 1]'hqp1_lt).lhs = C.varCount + j <;>
            by_cases hgr : (C.gates[q + 1]'hqp1_lt).rhs = C.varCount + j <;>
            simp only [hgl, hgr, and_self, and_false, false_and, ↓reduceIte] at hor'
          · exfalso; rcases hor' with h | h <;> exact absurd h (by omega)
          · rcases hor' with h | h
            · exact absurd h (by omega)
            · exact Or.inr (by split_ifs at h <;> omega)
          · rcases hor' with h | h
            · exact Or.inl (by split_ifs at h <;> omega)
            · exact absurd h (by omega)
          · rcases hor' with h | h
            · exact Or.inl (by split_ifs at h <;> omega)
            · exact Or.inr (by split_ifs at h <;> omega)
        exfalso; have := (huniq_gate k hk_gs (q + 1) hqp1_lt hpin_k).1; omega

private theorem dropDeadGates_nonDeg_unique_deg :
    ∀ (S : List Nat) (D : B2Circuit), D.WellFormed → ClosedDeadSuffix D S →
      (∀ k ∈ S, ∃ hk : k < D.gates.length, (D.gates[k]'hk).op.isDegenerate = false) →
      ∀ {u : Nat} (hu : u < D.gates.length), (∀ k ∈ S, k < u) →
        (D.gates[u]'hu).op.isDegenerate = true →
        (∀ j (hj : j < D.gates.length), j ≠ u → (D.gates[j]'hj).op.isDegenerate = false) →
        0 < wireUses D (D.varCount + u) →
        let D' := dropDeadGates D S
        D'.nonDegenerateCount + S.length ≤ D.nonDegenerateCount ∧
        ∃ (hu' : u - S.length < D'.gates.length),
          (D'.gates[u - S.length]'hu').op = (D.gates[u]'hu).op ∧
          (∀ j' (hj' : j' < D'.gates.length), j' ≠ u - S.length → (D'.gates[j']'hj').op.isDegenerate = false) ∧
          0 < wireUses D' (D'.varCount + (u - S.length)) := by
  intro S; induction S with
  | nil =>
      intro D _ _ _ u hu _ _ hother hwu
      exact ⟨Nat.le_refl _, hu, rfl, hother, hwu⟩
  | cons k ks ih =>
      intro D hwf hcds hS_nd u hu hSu hu_deg hother hwu
      have hku : k < u := hSu k List.mem_cons_self
      obtain ⟨hk_len, hk_nd⟩ := hS_nd k List.mem_cons_self
      have hwu0 : wireUses D (D.varCount + k) = 0 := closedDeadSuffix_head_wireUses hwf hcds
      have hzg := wireUses_eq_zero_gates hwu0
      let D₁ := D.dropUnusedGate k
      have hstep_eq : dropDeadGates D (k :: ks) = dropDeadGates D₁ ks := by
        dsimp only [dropDeadGates]; simp [hwu0, hk_len]; rfl
      have hwf1 : D₁.WellFormed := D.removeGate_wellFormed hwf hk_len (rep := .const false) rfl
      have hsz1 : D₁.gates.length + 1 = D.gates.length := D.removeGate_size hk_len (.const false)
      have hnd1 := nonDeg_removeGate_const_drops hk_len false hk_nd [] List.Pairwise.nil (fun _ h => by cases h)
      have hnd1' : D₁.nonDegenerateCount + 1 ≤ D.nonDegenerateCount := by
        simpa [D₁, B2Circuit.dropUnusedGate] using hnd1
      have htk_k : (D.gates.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk_len)
      have hget1_lt : ∀ i (hi : i < k) (hi1 : i < D₁.gates.length),
          D₁.gates[i]'hi1 = D.gates[i]'(Nat.lt_trans hi hk_len) := fun i hi hi1 => by
        dsimp only [D₁, B2Circuit.dropUnusedGate, B2Circuit.removeGate] at hi1 ⊢
        rw [List.getElem_append_left (by rw [htk_k]; exact hi), List.getElem_take]
      have hget1_ge : ∀ i (hi : k ≤ i) (hi1 : i < D₁.gates.length),
          D₁.gates[i]'hi1 = substWireInGate (D.varCount + k) (.const false) (D.gates[i + 1]'(by omega)) := by
        intro i hi hi1; dsimp only [D₁, B2Circuit.dropUnusedGate, B2Circuit.removeGate] at hi1 ⊢
        rw [List.getElem_append_right (by rw [htk_k]; exact hi), List.getElem_map, List.getElem_drop]
        congr 2; rw [htk_k]; omega
      have hsubst_op : ∀ i (hi : i < D.gates.length),
          (substWireInGate (D.varCount + k) (.const false) (D.gates[i]'hi)).op = (D.gates[i]'hi).op := by
        intro i hi; have hnz := hzg _ (List.getElem_mem hi)
        dsimp only [substWireInGate]; simp [hnz.1, hnz.2]
      have hu1_lt : u - 1 < D₁.gates.length := by omega
      have hu1_op : (D₁.gates[u - 1]'hu1_lt).op = (D.gates[u]'hu).op := by
        have h_eq : D.gates[(u - 1) + 1]'(by omega) = D.gates[u]'hu := by congr 1; omega
        rw [hget1_ge (u - 1) (by omega) hu1_lt, hsubst_op ((u - 1) + 1) (by omega), h_eq]
      have hu1_deg : (D₁.gates[u - 1]'hu1_lt).op.isDegenerate = true := hu1_op.symm ▸ hu_deg
      have hother1 : ∀ j (hj : j < D₁.gates.length), j ≠ u - 1 → (D₁.gates[j]'hj).op.isDegenerate = false := by
        intro j hj hju; by_cases hjk : j < k
        · rw [hget1_lt j hjk hj]; exact hother j (Nat.lt_trans hjk hk_len) (by omega)
        · rw [hget1_ge j (Nat.le_of_not_lt hjk) hj, hsubst_op]; exact hother (j + 1) (by omega) (by omega)
      have hpw_k := (List.pairwise_cons.mp hcds.1).1
      have hpw_k := (List.pairwise_cons.mp hcds.1).1
      have hS1_nd : ∀ k' ∈ ks, ∃ hk' : k' < D₁.gates.length, (D₁.gates[k']'hk').op.isDegenerate = false := by
        intro k' hk'; have hkk' := hpw_k k' hk'; obtain ⟨hk'_len, hk'_nd⟩ := hS_nd k' (List.mem_cons_of_mem _ hk')
        have hk'1 : k' < D₁.gates.length := by omega
        exact ⟨hk'1, (hget1_lt k' hkk' hk'1).symm ▸ hk'_nd⟩
      have hwu1 : 0 < wireUses D₁ (D₁.varCount + (u - 1)) :=
        wireUses_pos_removeGate_const_gt hwf hk_len hu hku false hwu
      obtain ⟨hnd_rec, hu'_lt, hu'_op, hother', hwu'⟩ := ih D₁ hwf1 (closedDeadSuffix_tail hwf hcds) hS1_nd hu1_lt
        (fun k' hk' => by have := hpw_k k' hk'; omega) hu1_deg hother1 hwu1
      rw [hstep_eq]
      have hsub_u : u - 1 - ks.length = u - (k :: ks).length := by simp only [List.length_cons]; omega
      refine ⟨by simp only [List.length_cons]; omega, hsub_u ▸ hu'_lt, ?_, ?_, ?_⟩
      · simp only [← hsub_u]; exact hu'_op.trans hu1_op
      · intro j' hj' hne; exact hother' j' hj' (by intro h; exact hne (h.trans hsub_u))
      · exact hsub_u ▸ hwu'

private theorem wireUses_pos_substVarKeep_gate {D : B2Circuit} {p w u : Nat}
    (_hp : p < D.varCount) (_hw : w < D.varCount) (sgn : Bool) (_hu : u < D.gates.length)
    (hwu : 0 < wireUses D (D.varCount + u)) :
    0 < wireUses (D.substVarKeep p w sgn) ((D.substVarKeep p w sgn).varCount + u) := by
  change 0 < wireUses (D.substVarKeep p w sgn) (D.varCount + u)
  rcases (wireUses_pos_iff D (D.varCount + u)).mp hwu with ⟨q, hq, hor⟩ | ⟨neg, ho⟩
  · have hq' : q < (D.substVarKeep p w sgn).gates.length := by simp [B2Circuit.substVarKeep]; exact hq
    refine (wireUses_pos_iff _ _).mpr (Or.inl ⟨q, hq', ?_⟩)
    rw [substVarKeep_getElem D p w sgn hq' hq]
    rcases hor with hL | hR
    · left; dsimp only; rw [ite_eq_right (fun h => by omega), hL]
    · right; dsimp only; rw [ite_eq_right (fun h => by omega), hR]
  · refine (wireUses_pos_iff _ _).mpr (Or.inr ⟨neg, ?_⟩)
    dsimp only [B2Circuit.substVarKeep]; rw [ho]; dsimp only
    rw [ite_eq_right (fun h => by omega)]

private theorem wireUses_pos_prependGates_gate {D : B2Circuit} {gs : List B2Gate} {u : Nat}
    (_hu : u < D.gates.length) (hwu : 0 < wireUses D (D.varCount + u)) :
    0 < wireUses (prependGates D gs) ((prependGates D gs).varCount + (gs.length + u)) := by
  let D₁ := prependGates D gs; let m := gs.length
  change 0 < wireUses D₁ (D.varCount + (m + u))
  rcases (wireUses_pos_iff D (D.varCount + u)).mp hwu with ⟨q, hq, hor⟩ | ⟨neg, ho⟩
  · have hq1 : m + q < D₁.gates.length := by
      dsimp only [D₁, prependGates]; rw [List.length_append, List.length_map]; omega
    refine (wireUses_pos_iff _ _).mpr (Or.inl ⟨m + q, hq1, ?_⟩)
    have hq1' : gs.length + q < (prependGates D gs).gates.length := hq1
    have hget := prependGates_getElem_ge D gs hq hq1'
    change D₁.gates[m + q]'hq1 = _ at hget
    rw [hget]; dsimp only
    rcases hor with hL | hR
    · left; simp only [hL, show ¬ D.varCount + u < D.varCount by omega, ↓reduceIte]; omega
    · right; simp only [hR, show ¬ D.varCount + u < D.varCount by omega, ↓reduceIte]; omega
  · refine (wireUses_pos_iff _ _).mpr (Or.inr ⟨neg, ?_⟩)
    dsimp only [D₁, prependGates]; rw [ho]
    simp only [show ¬ D.varCount + u < D.varCount by omega, ↓reduceIte]
    exact congrArg (B2Out.wire · neg) (by omega)

private theorem substVarKeep_no_drop_preserves_nonDeg {D : B2Circuit} {p w : Nat} {sgn : Bool}
    (hnodrop : D.nonDegenerateCount ≤ (D.substVarKeep p w sgn).nonDegenerateCount) :
    ∀ j (hj : j < D.gates.length), (D.gates[j]'hj).op.isDegenerate = false →
      ((D.substVarKeep p w sgn).gates[j]'(by simp [B2Circuit.substVarKeep]; exact hj)).op.isDegenerate = false := by
  let subGate : B2Gate → B2Gate := fun g =>
    let op1 := if g.lhs = p && sgn then g.op.flipLeft else g.op
    let op2 := if g.rhs = p && sgn then op1.flipRight else op1
    ⟨op2, if g.lhs = p then w else g.lhs, if g.rhs = p then w else g.rhs⟩
  intro j hj hnd
  have hj' : j < (D.substVarKeep p w sgn).gates.length := by simp [B2Circuit.substVarKeep]; exact hj
  by_contra hdeg
  have hdeg_t : ((D.substVarKeep p w sgn).gates[j]'hj').op.isDegenerate = true := by
    cases hval : ((D.substVarKeep p w sgn).gates[j]'hj').op.isDegenerate
    · exact absurd hval hdeg
    · rfl
  have hget := substVarKeep_getElem D p w sgn hj' hj
  change (D.substVarKeep p w sgn).gates[j]'hj' = subGate (D.gates[j]'hj) at hget
  rw [hget] at hdeg_t
  have hdrop := nonDeg_drop_count subGate (fun g hg => by
    dsimp only [subGate]; split_ifs
    · exact ((flipLeftRight_isDegenerate _).1 ((flipLeftRight_isDegenerate g.op).1 hg).2).1
    · exact ((flipLeftRight_isDegenerate g.op).1 hg).2
    · exact ((flipLeftRight_isDegenerate g.op).1 hg).1
    · exact hg) D.gates [j] (List.pairwise_singleton _ _) fun q hq => by
      rcases List.mem_singleton.mp hq with rfl; exact ⟨hj, hnd, hdeg_t⟩
  rw [List.length_singleton] at hdrop
  change (D.substVarKeep p w sgn).nonDegenerateCount + 1 ≤ D.nonDegenerateCount at hdrop
  omega

private theorem substVarKeep_const_preserves {D : B2Circuit} {p w u : Nat} {sgn : Bool}
    (hu : u < D.gates.length) (hc : (D.gates[u]'hu).op.isConst = true) :
    ((D.substVarKeep p w sgn).gates[u]'(by simp [B2Circuit.substVarKeep]; exact hu)).op.isConst = true := by
  have hu' : u < (D.substVarKeep p w sgn).gates.length := by simp [B2Circuit.substVarKeep]; exact hu
  rw [substVarKeep_getElem D p w sgn hu' hu]
  dsimp only; split_ifs
  · exact ((flipLeftRight_isConst _).1 ((flipLeftRight_isConst _).1 hc).1).2
  · exact ((flipLeftRight_isConst _).1 hc).2
  · exact ((flipLeftRight_isConst _).1 hc).1
  · exact hc

private theorem substXorVar_good_const_drops (C1 : B2Circuit) (hwf1 : C1.WellFormed)
    (p : Nat) (f : XorForm) (b : Bool)
    (hfw : f.supp.Pairwise (· < ·) ∧ 2 ≤ f.supp.length ∧ p ∈ f.supp ∧ ∀ i ∈ f.supp, i < C1.varCount)
    {u' : Nat} (hu' : u' < C1.gates.length)
    (hu'_c : (C1.gates[u']'hu').op.isConst = true)
    (hother : ∀ j (hj : j < C1.gates.length), j ≠ u' → (C1.gates[j]'hj).op.isDegenerate = false)
    (hwu : 0 < wireUses C1 (C1.varCount + u')) :
    let R := substXorVar C1 p f b
    (∃ c0, (elimConstGates R).out = .const c0) ∨
    (elimConstGates R).nonDegenerateCount + 3 ≤ C1.nonDegenerateCount + f.supp.length := by
  obtain ⟨hpw, hf2, hp_mem, hvars_vc⟩ := hfw
  have hnd : f.supp.Nodup := List.Pairwise.imp (fun {a b} (h : a < b) => Nat.ne_of_lt h) hpw
  have hp_vc : p < C1.varCount := hvars_vc p hp_mem
  have hxs_len : (f.supp.erase p).length + 1 = f.supp.length := by
    have := List.length_erase_of_mem hp_mem; omega
  have hxs_mem : ∀ i ∈ f.supp.erase p, i ∈ f.supp ∧ i ≠ p := fun i hi =>
    ⟨List.mem_of_mem_erase hi, mem_erase_ne hnd hi⟩
  have hdrop_via_substVarKeep : ∀ (D : B2Circuit) (hwf_d : D.WellFormed) (w : Nat) (hw : w < D.varCount)
      (sgn : Bool) (u0 : Nat) (hu0 : u0 < D.gates.length)
      (hu0_c : (D.gates[u0]'hu0).op.isConst = true)
      (hother_d : ∀ j (hj : j < D.gates.length), j ≠ u0 → (D.gates[j]'hj).op.isDegenerate = false)
      (hwu_d : 0 < wireUses D (D.varCount + u0)) (hp_d : p < D.varCount),
      (∃ c0, (elimConstGates (D.substVarKeep p w sgn)).out = .const c0) ∨
      (elimConstGates (D.substVarKeep p w sgn)).nonDegenerateCount + 1 ≤ D.nonDegenerateCount := by
    intro D hwf_d w hw sgn u0 hu0 hu0_c hother_d hwu_d hp_d
    let R := D.substVarKeep p w sgn
    have hwf_r : R.WellFormed := D.substVarKeep_wellFormed hwf_d hw sgn
    have hsp_ec := elimConstGates_spec R hwf_r
    by_cases hdrop1 : R.nonDegenerateCount + 1 ≤ D.nonDegenerateCount
    · right; exact le_trans (Nat.add_le_add_right hsp_ec.2.2.2.1 1) hdrop1
    · have hnd_ge : D.nonDegenerateCount ≤ R.nonDegenerateCount := by omega
      have hu0_r : u0 < R.gates.length := by simp [R, B2Circuit.substVarKeep]; exact hu0
      have hu0_rc : (R.gates[u0]'hu0_r).op.isConst = true := substVarKeep_const_preserves hu0 hu0_c
      have hother_r : ∀ j (hj : j < R.gates.length), j ≠ u0 → (R.gates[j]'hj).op.isDegenerate = false := by
        intro j hj hju; have hj0 : j < D.gates.length := by simpa [R, B2Circuit.substVarKeep] using hj
        exact substVarKeep_no_drop_preserves_nonDeg hnd_ge j hj0 (hother_d j hj0 hju)
      have hmin_r : ∀ i (hi : i < u0), (R.gates[i]'(Nat.lt_trans hi hu0_r)).op.isConst = false := fun i hi =>
        isConst_isDegenerate_false (hother_r i (Nat.lt_trans hi hu0_r) (by omega))
      have hwu_r : 0 < wireUses R (R.varCount + u0) := wireUses_pos_substVarKeep_gate hp_d hw sgn hu0 hwu_d
      have hfirst := elimConst_first_const_drops hwf_r hu0_r hu0_rc hmin_r hwu_r fun q hq => by
        obtain ⟨hq_lt, horq⟩ := mem_varConsumers_iff.mp hq
        have hgw := hwf_r.2 ⟨q, hq_lt⟩; dsimp only at hgw
        exact ⟨hq_lt, hother_r q hq_lt (by rcases horq with h | h <;> omega)⟩
      rcases hfirst with ⟨c0, hc0⟩ | _hdr
      · exact Or.inl ⟨c0, hc0⟩
      · right; have hnd_r := substVarKeep_nonDeg_le D p w sgn
        change R.nonDegenerateCount ≤ D.nonDegenerateCount at hnd_r
        dsimp only [R] at _hdr hnd_r; omega
  cases hxs : f.supp.erase p with
  | nil => rw [hxs, List.length_nil] at hxs_len; omega
  | cons q₁ rest =>
      cases rest with
      | nil =>
          have hxs2 : f.supp.length = 2 := by rw [hxs] at hxs_len; simpa using hxs_len.symm
          have hR_eq : substXorVar C1 p f b = C1.substVarKeep p q₁ (xor f.const b) := by
            dsimp only [substXorVar]; rw [hxs]
          have hq1_vc : q₁ < C1.varCount := hvars_vc q₁ (hxs_mem q₁ (hxs ▸ List.mem_cons_self)).1
          rw [hR_eq, hxs2]
          rcases hdrop_via_substVarKeep C1 hwf1 q₁ hq1_vc (xor f.const b) u' hu' hu'_c hother hwu hp_vc with
            ⟨c0, hc0⟩ | hdr
          · exact Or.inl ⟨c0, hc0⟩
          · right; omega
      | cons q₂ rest' =>
          let xs := q₁ :: q₂ :: rest'; have hxs_eq : f.supp.erase p = xs := hxs
          have hxs_ge2 : 2 ≤ xs.length := by simp [xs]
          let c := xor f.const b; let f' : XorForm := ⟨xs, c⟩
          let chain := buildXorChain C1.varCount f'; let D₁ := prependGates C1 chain
          let w0 := C1.varCount + chain.length - 1
          have hch_len : chain.length + 1 = xs.length := buildXorChain_length C1.varCount f' hxs_ge2
          have hch_pos : 0 < chain.length := by omega
          have hch_f : chain.length + 2 = f.supp.length := by
            have hlen_xs : xs.length + 1 = f.supp.length := hxs_eq ▸ hxs_len
            omega
          have hxs_vars : ∀ i ∈ xs, i < C1.varCount := fun i hi => hvars_vc i (hxs_mem i (hxs ▸ hi)).1
          obtain ⟨hch_wf, _⟩ := buildXorChain_spec C1 f' hxs_ge2 hxs_vars
          obtain ⟨h1_vc, _, h1_wf, _, _, _⟩ := prependGates_spec_general C1 chain hwf1
            (fun idx hi => ⟨(hch_wf idx hi).1, (hch_wf idx hi).2.1⟩)
          have hcl_m : chain.length ≤ D₁.gates.length := by
            dsimp only [D₁, prependGates]; rw [List.length_append]; omega
          have hclean : ∀ k (hk : k < chain.length),
              (D₁.gates[k]'(Nat.lt_of_lt_of_le hk hcl_m)).lhs ≠ p ∧
              (D₁.gates[k]'(Nat.lt_of_lt_of_le hk hcl_m)).rhs ≠ p := fun k hk => by
            have hget_k : D₁.gates[k]'(Nat.lt_of_lt_of_le hk hcl_m) = chain[k]'hk := by
              dsimp only [D₁, prependGates]; exact List.getElem_append_left hk
            rw [hget_k]; have hwf_k := hch_wf k hk
            constructor <;> intro heq <;>
              exact (hxs_mem p (hxs ▸ hwf_k.2.2.1 p hp_vc (by first | exact Or.inl heq | exact Or.inr heq))).2 rfl
          have hw0_lt : w0 < D₁.varCount + chain.length := by dsimp only [w0, D₁, prependGates]; omega
          have hR_eq : substXorVar C1 p f b = D₁.substVarKeep p w0 false := by dsimp only [substXorVar]; rw [hxs]
          have hwf_r : (D₁.substVarKeep p w0 false).WellFormed :=
            substVarKeep_wire_wellFormed h1_wf p w0 chain.length hcl_m (h1_vc ▸ hw0_lt) hclean false
          let R := D₁.substVarKeep p w0 false
          have hsp_ec := elimConstGates_spec R hwf_r
          have hd1_nd := nonDeg_prependGates_le C1 chain
          have hch_nd : ∀ idx (hi : idx < chain.length), (chain[idx]'hi).op.isDegenerate = false := fun idx hi =>
            isLinearXor_not_deg (hch_wf idx hi).2.2.2
          have hd1_get_lt : ∀ i (hi : i < chain.length) (hid : i < D₁.gates.length),
              D₁.gates[i]'hid = chain[i]'hi := fun i hi _ => by
            dsimp only [D₁, prependGates]; exact List.getElem_append_left hi
          have hd1_get_ge : ∀ i (hi : i < C1.gates.length) (hid : chain.length + i < D₁.gates.length),
              (D₁.gates[chain.length + i]'hid).op = (C1.gates[i]'hi).op := fun i hi hid => by
            have hid' : chain.length + i < (prependGates C1 chain).gates.length := hid
            have hget := prependGates_getElem_ge C1 chain hi hid'
            change D₁.gates[chain.length + i]'hid = _ at hget
            rw [hget]
          let u'' := chain.length + u'
          have hu''_d1 : u'' < D₁.gates.length := by
            dsimp only [u'', D₁, prependGates]; rw [List.length_append, List.length_map]; omega
          have hu''_c : (D₁.gates[u'']'hu''_d1).op.isConst = true := by
            rw [hd1_get_ge u' hu' hu''_d1]; exact hu'_c
          have hother_d1 : ∀ j (hj : j < D₁.gates.length), j ≠ u'' →
              (D₁.gates[j]'hj).op.isDegenerate = false := by
            intro j hj hju; by_cases hjc : j < chain.length
            · rw [hd1_get_lt j hjc hj]; exact hch_nd j hjc
            · have hjc_lt : j - chain.length < C1.gates.length := by
                dsimp only [D₁, prependGates] at hj; rw [List.length_append, List.length_map] at hj; omega
              have hj_eq : j = chain.length + (j - chain.length) := by omega
              have hj' : chain.length + (j - chain.length) < D₁.gates.length := hj_eq ▸ hj
              have hget : D₁.gates[j]'hj = D₁.gates[chain.length + (j - chain.length)]'hj' := by
                congr 1
              rw [hget, hd1_get_ge (j - chain.length) hjc_lt hj']
              exact hother (j - chain.length) hjc_lt (by omega)
          have hwu_d1 : 0 < wireUses D₁ (D₁.varCount + u'') := wireUses_pos_prependGates_gate hu' hwu
          rw [hR_eq]
          by_cases hdrop1 : R.nonDegenerateCount + 1 ≤ D₁.nonDegenerateCount
          · right
            have h1 : (elimConstGates (D₁.substVarKeep p w0 false)).nonDegenerateCount ≤ R.nonDegenerateCount :=
              hsp_ec.2.2.2.1
            have h2 : R.nonDegenerateCount + 1 ≤ D₁.nonDegenerateCount := hdrop1
            have h3 : D₁.nonDegenerateCount ≤ C1.nonDegenerateCount + chain.length := hd1_nd
            omega
          · have hnd_ge : D₁.nonDegenerateCount ≤ R.nonDegenerateCount := by omega
            have hu''_r : u'' < R.gates.length := by simp [R, B2Circuit.substVarKeep]; exact hu''_d1
            have hu''_rc : (R.gates[u'']'hu''_r).op.isConst = true := substVarKeep_const_preserves hu''_d1 hu''_c
            have hother_r : ∀ j (hj : j < R.gates.length), j ≠ u'' →
                (R.gates[j]'hj).op.isDegenerate = false := by
              intro j hj hju; have hj0 : j < D₁.gates.length := by simpa [R, B2Circuit.substVarKeep] using hj
              exact substVarKeep_no_drop_preserves_nonDeg hnd_ge j hj0 (hother_d1 j hj0 hju)
            have hmin_r : ∀ i (hi : i < u''), (R.gates[i]'(Nat.lt_trans hi hu''_r)).op.isConst = false := fun i hi =>
              isConst_isDegenerate_false (hother_r i (Nat.lt_trans hi hu''_r) (by omega))
            have hwu_r : 0 < wireUses R (R.varCount + u'') := by
              rcases (wireUses_pos_iff D₁ (D₁.varCount + u'')).mp hwu_d1 with ⟨q, hq, hor⟩ | ⟨neg, ho⟩
              · have hq' : q < R.gates.length := by simp [R, B2Circuit.substVarKeep]; exact hq
                refine (wireUses_pos_iff _ _).mpr (Or.inl ⟨q, hq', ?_⟩)
                have hget := substVarKeep_getElem D₁ p w0 false hq' hq
                change R.gates[q]'hq' = _ at hget
                rw [hget]
                have hne_p : D₁.varCount + u'' ≠ p := by rw [h1_vc]; omega
                rcases hor with hL | hR
                · left; dsimp only; rw [ite_eq_right (fun h => by omega), hL]; rfl
                · right; dsimp only; rw [ite_eq_right (fun h => by omega), hR]; rfl
              · refine (wireUses_pos_iff _ _).mpr (Or.inr ⟨neg, ?_⟩)
                dsimp only [R, B2Circuit.substVarKeep]; rw [ho]; dsimp only
                have hne_p : D₁.varCount + u'' ≠ p := by rw [h1_vc]; omega
                rw [ite_eq_right (fun h => by omega)]
            have hfirst := elimConst_first_const_drops hwf_r hu''_r hu''_rc hmin_r hwu_r fun q hq => by
              obtain ⟨hq_lt, horq⟩ := mem_varConsumers_iff.mp hq
              have hgw := hwf_r.2 ⟨q, hq_lt⟩; dsimp only at hgw
              exact ⟨hq_lt, hother_r q hq_lt (by rcases horq with h | h <;> omega)⟩
            rcases hfirst with ⟨c0, hc0⟩ | hdr
            · exact Or.inl ⟨c0, hc0⟩
            · right
              have h1 : (elimConstGates (D₁.substVarKeep p w0 false)).nonDegenerateCount + 1 ≤
                  R.nonDegenerateCount := hdr
              have h2 : R.nonDegenerateCount ≤ D₁.nonDegenerateCount := by
                have := substVarKeep_nonDeg_le D₁ p w0 false
                change R.nonDegenerateCount ≤ D₁.nonDegenerateCount at this; exact this
              have h3 : D₁.nonDegenerateCount ≤ C1.nonDegenerateCount + chain.length := hd1_nd
              omega

private theorem applyStep_parity_base {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {j : Nat} (hj : j < C.gates.length) {f : XorForm} {gs : List Nat}
    (hcone : xorCone? C j = some (f, gs)) {p : Nat} (hf2 : 2 ≤ f.supp.length)
    (hp_mem : p ∈ f.supp) (b : Bool)
    (hraw_eq : applyStepRaw C (.parity f p) b =
      elimConstGates (substXorVar (dropDeadGates (C.removeGate j (.const b)) (sortDescUnique gs)) p f b)) :
    let C0 := C.removeGate j (.const b)
    let C1 := dropDeadGates C0 (sortDescUnique gs)
    let R := substXorVar C1 p f b
    let C' := applyStep C (.parity f p) b
    C0.WellFormed ∧ C1.WellFormed ∧ R.WellFormed ∧
    C'.varCount = C.varCount ∧ C'.WellFormed ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ XorNormalized C' ∧
    (∀ i ∈ activeVars C', i ∈ activeVars C ∧ i ∉ [p]) ∧
    (∀ z : Word, z.length = C.varCount → evalXorForm f z = b → C'.eval z = C.eval z) ∧
    (∀ c0, C1.out = .const c0 → mu C' = 0) := by
  obtain ⟨hpw, _, _, hvars_c, hev_cone, _⟩ := xorCone_spec hwf hred hj hcone
  let C0 := C.removeGate j (.const b); let C1 := dropDeadGates C0 (sortDescUnique gs)
  let R := substXorVar C1 p f b; let C' := applyStep C (.parity f p) b
  have hwf0 : C0.WellFormed := C.removeGate_wellFormed hwf hj (rep := .const b) rfl
  have hav0 : ∀ i ∈ activeVars C0, i ∈ activeVars C := activeVars_subset_removeGate hj (fun _ _ h => by cases h)
  have hev0 : ∀ z : Word, z.length = C.varCount → evalXorForm f z = b → C0.eval z = C.eval z := fun z hz hev => by
    refine removeGate_const_eval_at hwf hj b hz ?_
    have hgj := hwf.2 ⟨j, hj⟩; dsimp only at hgj
    have hlu := evalB2Gates_lookup_gate C.gates (padInput C.varCount z) hj
      (by rw [padInput_length]; exact hgj.1) (by rw [padInput_length]; exact hgj.2)
    rw [padInput_length] at hlu
    have hpfx : ∀ w < C.varCount + j,
        OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) w =
        OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) w := fun w hw => by
      conv_lhs => rw [← List.take_append_drop j C.gates, evalB2Gates_append]
      rw [evalB2Gates_prefix (C.gates.drop j) _ (by
        rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hj)]; exact hw)]
    change (C.gates[j]'hj).op.eval
      (OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) (C.gates[j]'hj).lhs)
      (OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) (C.gates[j]'hj).rhs) = b
    rw [← hpfx _ hgj.1, ← hpfx _ hgj.2, ← hlu, ← hev_cone z hz]; exact hev
  obtain ⟨hvc1, _, hwf1, hav1, _, hev1⟩ := dropDeadGates_preserves C0 (sortDescUnique gs) hwf0
  have hvc01 : C1.varCount = C.varCount := hvc1
  obtain ⟨hvcr, hwfr, _, havr, hevr, hor⟩ := substXorVar_spec C1 hwf1 p f b
    ⟨hpw, hf2, hp_mem, fun i hi => hvc01 ▸ (hvars_c i hi).1⟩
  have hspec_ec := elimConstGates_spec R hwfr
  rcases simplifyCK14_spec (elimConstGates R) hspec_ec.2.2.1 with
    ⟨hs_vc, _, _, _, hs_red, hs_nr, hs_xn, hs_wf, _, hs_ev⟩
  have hraw_ec : applyStepRaw C (.parity f p) b = elimConstGates R := hraw_eq
  refine ⟨hwf0, hwf1, hwfr,
    by dsimp only [C', applyStep]; rw [hraw_ec]; exact hs_vc.trans (hspec_ec.1.trans (hvcr.trans hvc01)),
    by dsimp only [C', applyStep]; rw [hraw_ec]; exact hs_wf,
    by dsimp only [C', applyStep]; rw [hraw_ec]; exact hs_red,
    by dsimp only [C', applyStep]; rw [hraw_ec]; exact hs_nr,
    by dsimp only [C', applyStep]; rw [hraw_ec]; exact hs_xn,
    fun i hi => ?_, fun z hz hev => ?_, fun c0 hc0 => ?_⟩
  · have hi_ec : i ∈ activeVars (elimConstGates R) :=
      activeVars_subset_simplifyCK14 (hraw_ec ▸ hspec_ec.2.2.1) i (by simpa [applyStep, hraw_ec] using hi)
    have hi_r : i ∈ activeVars R := hspec_ec.2.2.2.2.2.1 i hi_ec
    obtain ⟨hor1, hne⟩ := havr i hi_r
    have hi_c : i ∈ activeVars C := hor1.elim
      (fun hi1 => hav0 i (hav1 i hi1))
      (fun hmem => mem_activeVars_iff.mpr (hvars_c i hmem))
    exact ⟨hi_c, fun hm => hne (List.mem_singleton.mp hm)⟩
  · dsimp only [applyStep]; rw [hraw_ec]
    rw [hs_ev z (hspec_ec.1.trans (hvcr.trans hvc01) ▸ hz),
      hspec_ec.2.2.2.2.2.2.1 z (hvcr.trans hvc01 ▸ hz), hevr z (hvc01 ▸ hz) hev, hev1 z hz, hev0 z hz hev]
  · have hc_r : R.out = .const c0 := hor c0 hc0
    have hc_ec : (elimConstGates R).out = .const c0 := hspec_ec.2.2.2.2.2.2.2 c0 hc_r
    dsimp only [applyStep]; rw [hraw_ec]
    exact (simplifyCK14_of_out_const hspec_ec.2.2.1 hc_ec).2.2

private theorem dropDeadGates_nonDeg_drop :
    ∀ (S : List Nat) (D : B2Circuit), D.WellFormed → ClosedDeadSuffix D S →
      (∀ k ∈ S, ∃ hk : k < D.gates.length, (D.gates[k]'hk).op.isDegenerate = false) →
      (dropDeadGates D S).nonDegenerateCount + S.length ≤ D.nonDegenerateCount := by
  intro S; induction S with
  | nil => intro D _ _ _; exact Nat.le_refl _
  | cons k ks ih =>
      intro D hwf hcds hS_nd
      obtain ⟨hk_len, hk_nd⟩ := hS_nd k List.mem_cons_self
      have hwu0 := closedDeadSuffix_head_wireUses hwf hcds
      let D₁ := D.dropUnusedGate k
      have hstep_eq : dropDeadGates D (k :: ks) = dropDeadGates D₁ ks := by
        dsimp only [dropDeadGates]; simp [hwu0, hk_len]; rfl
      have hwf1 : D₁.WellFormed := D.removeGate_wellFormed hwf hk_len (rep := .const false) rfl
      have hsz1 : D₁.gates.length + 1 = D.gates.length := D.removeGate_size hk_len (.const false)
      have hnd1 := nonDeg_removeGate_const_drops hk_len false hk_nd [] List.Pairwise.nil (fun _ h => by cases h)
      have hnd1' : D₁.nonDegenerateCount + 1 ≤ D.nonDegenerateCount := by
        simpa [D₁, B2Circuit.dropUnusedGate] using hnd1
      have hpw_k := (List.pairwise_cons.mp hcds.1).1
      have hS1_nd : ∀ k' ∈ ks, ∃ hk' : k' < D₁.gates.length, (D₁.gates[k']'hk').op.isDegenerate = false := by
        intro k' hk'; have hkk' := hpw_k k' hk'; obtain ⟨hk'_len, hk'_nd⟩ := hS_nd k' (List.mem_cons_of_mem _ hk')
        have hk'1 : k' < D₁.gates.length := by omega
        have hk'0 : k' < (D.removeGate k (.const false)).gates.length := hk'1
        have hget1 : D₁.gates[k']'hk'1 = D.gates[k']'hk'_len :=
          removeGate_getElem_lt D k (.const false) hk_len hk'0 hkk'
        exact ⟨hk'1, hget1 ▸ hk'_nd⟩
      have hih := ih D₁ hwf1 (closedDeadSuffix_tail hwf hcds) hS1_nd
      rw [hstep_eq]; simp only [List.length_cons]; omega

private theorem applyStep_b2_parity_pin {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hnr : NoRule4Triangles C) (hxn : XorNormalized C) {u vIdx : Nat} (hu : u < C.gates.length)
    (hvu : vIdx < u)
    (hpre : ∀ k (hk : k < u), (C.gates[k]'(Nat.lt_trans hk hu)).op.isLinearXor = true ∧
      wireUses C (C.varCount + k) = 1)
    (hand_u : (C.gates[u]'hu).op.isAndType = true)
    (hreads : (C.gates[u]'hu).lhs = C.varCount + vIdx ∨ (C.gates[u]'hu).rhs = C.varCount + vIdx)
    {f : XorForm} {gs : List Nat} (hcone : xorCone? C vIdx = some (f, gs))
    {p : Nat} (hp_mem : p ∈ f.supp)
    (hraw_eq : ∀ b : Bool, applyStepRaw C (.parity f p) b =
      elimConstGates (substXorVar (dropDeadGates (C.removeGate vIdx (.const b))
        (sortDescUnique gs)) p f b)) :
    let lbl := B2StepLabel.parity f p
    lbl.wellFormed C.varCount ∧
    (∀ i ∈ lbl.eliminatedVars, i ∈ activeVars C) ∧
    (∀ b : Bool, let C' := applyStep C lbl b
      C'.varCount = C.varCount ∧ C'.WellFormed ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ XorNormalized C' ∧
      (∀ i ∈ activeVars C', i ∈ activeVars C ∧ i ∉ lbl.eliminatedVars) ∧
      (∀ z : Word, z.length = C.varCount → lbl.eval z = b → C'.eval z = C.eval z) ∧
      (mu C ≤ 4 → mu C' = 0) ∧ (4 < mu C → mu C' + 3 ≤ mu C)) ∧
    (4 < mu C → mu (applyStep C lbl false) + mu (applyStep C lbl true) + 7 ≤ 2 * mu C) := by
  have hv_lt : vIdx < C.gates.length := Nat.lt_trans hvu hu
  have hnd_v := (hred vIdx hv_lt).1; have hnd_u := (hred u hu).1; have hne_u := (hred u hu).2.1
  have h5mu : 5 ≤ mu C := five_le_mu_of_two_le_gates hwf hred hnr (by omega)
  obtain ⟨hf2, hgs_len⟩ := hxn vIdx hv_lt f gs hcone
  obtain ⟨hpw, _, hnd_gs, hvars_c, _, hmem_gs⟩ := xorCone_spec hwf hred hv_lt hcone
  have hwu_v : wireUses C (C.varCount + vIdx) = 1 := (hpre vIdx hvu).2
  have huniq_v : ∀ q (hq : q < C.gates.length),
      ((C.gates[q]'hq).lhs = C.varCount + vIdx ∨ (C.gates[q]'hq).rhs = C.varCount + vIdx) → q = u := by
    intro q hq hor_q; by_contra hne
    have hgt := gate_uses_wire_gt_one hq hu hne hor_q hreads
    omega
  have hnd_c : C.nonDegenerateCount = C.size := by
    dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.size]
    rw [List.filter_eq_self.mpr fun g hg => by
      rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩; simp [(hred k hk).1]]
  have hdead_len : (sortDescUnique gs).length = gs.length := sortDescUnique_length_of_nodup hnd_gs
  have hdead_nd_fn : ∀ b : Bool, ∀ k ∈ sortDescUnique gs,
      ∃ hk : k < (C.removeGate vIdx (.const b)).gates.length,
        ((C.removeGate vIdx (.const b)).gates[k]'hk).op.isDegenerate = false := by
    intro b k hk
    have hk_gs := (sortDescUnique_spec gs).2 k |>.mp hk
    have hkv := (hmem_gs k hk_gs).1
    have hcds := closedDeadSuffix_removeGate_cone hwf hred hv_lt hcone b
    have hk0 : k < (C.removeGate vIdx (.const b)).gates.length := hcds.2.1 k hk
    have hget0 : (C.removeGate vIdx (.const b)).gates[k]'hk0 = C.gates[k]'(Nat.lt_trans hkv hv_lt) :=
      removeGate_getElem_lt C vIdx (.const b) hv_lt hk0 hkv
    exact ⟨hk0, hget0 ▸ (hred k (Nat.lt_trans hkv hv_lt)).1⟩
  have hbr_base : ∀ b : Bool,
      let C' := applyStep C (.parity f p) b
      C'.varCount = C.varCount ∧ C'.WellFormed ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ XorNormalized C' ∧
      (∀ i ∈ activeVars C', i ∈ activeVars C ∧ i ∉ [p]) ∧
      (∀ z : Word, z.length = C.varCount → evalXorForm f z = b → C'.eval z = C.eval z) ∧
      mu C' + 3 ≤ mu C := by
    intro b
    obtain ⟨hwf0, hwf1, hwfr, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
      applyStep_parity_base hwf hred hv_lt hcone hf2 hp_mem b (hraw_eq b)
    let C0 := C.removeGate vIdx (.const b); let dead := sortDescUnique gs
    let C1 := dropDeadGates C0 dead; let R := substXorVar C1 p f b
    have hdrop0 := nonDeg_removeGate_const_drops hv_lt b hnd_v [u] (List.pairwise_singleton _ _)
      fun q hq => by rcases List.mem_singleton.mp hq with rfl; exact ⟨hvu, hu, hnd_u, hreads⟩
    rw [List.length_singleton] at hdrop0
    have hcds := closedDeadSuffix_removeGate_cone hwf hred hv_lt hcone b
    have hdrop1 := dropDeadGates_nonDeg_drop dead C0 hwf0 hcds (hdead_nd_fn b)
    have hvc_c1 : C1.varCount = C.varCount := (dropDeadGates_preserves C0 dead hwf0).1
    have hnd_r := (substXorVar_spec C1 hwf1 p f b
      ⟨hpw, hf2, hp_mem, fun i hi => hvc_c1 ▸ (hvars_c i hi).1⟩).2.2.1
    have hsp_ec := elimConstGates_spec R hwfr
    have hsz_f : (applyStep C (.parity f p) b).size + 2 ≤ C.size := by
      have h1_sz := simplifyCK14_size_le_nonDeg _ (hraw_eq b ▸ hsp_ec.2.2.1)
      have h2_nd : (elimConstGates R).nonDegenerateCount ≤ R.nonDegenerateCount := hsp_ec.2.2.2.1
      dsimp only [applyStep] at h1_sz ⊢; rw [hraw_eq b] at h1_sz ⊢
      dsimp only [C0, C1, R, dead] at *
      omega
    have hp_av : p ∈ activeVars C := mem_activeVars_iff.mpr (hvars_c p hp_mem)
    have hav_drop := activeVarCount_drop_one (fun i hi => (h6 i hi).1) hp_av
      (fun hm => (h6 p hm).2 List.mem_cons_self)
    exact ⟨h1, h2, h3, h4, h5, h6, h7, by dsimp only [mu] at hsz_f hav_drop ⊢; omega⟩
  let b_ctrl := andConstBranch (C.gates[u]'hu) (C.varCount + vIdx)
  have hbr_ctrl : mu (applyStep C (.parity f p) b_ctrl) + 4 ≤ mu C := by
    obtain ⟨hwf0, hwf1, hwfr, _, _, _, _, _, hav6, _, _hconst0⟩ :=
      applyStep_parity_base hwf hred hv_lt hcone hf2 hp_mem b_ctrl (hraw_eq b_ctrl)
    let C0 := C.removeGate vIdx (.const b_ctrl); let dead := sortDescUnique gs
    let C1 := dropDeadGates C0 dead; let R := substXorVar C1 p f b_ctrl
    have hsz0 : C0.gates.length + 1 = C.gates.length := C.removeGate_size hv_lt (.const b_ctrl)
    have hu0 : u - 1 < C0.gates.length := by omega
    have hget0_lt : ∀ j (hj : j < vIdx) (hj0 : j < C0.gates.length),
        C0.gates[j]'hj0 = C.gates[j]'(Nat.lt_trans hj hv_lt) := fun j hj hj0 =>
      removeGate_getElem_lt C vIdx (.const b_ctrl) hv_lt hj0 hj
    have hget0_ge : ∀ j (hj : vIdx ≤ j) (hj0 : j < C0.gates.length),
        ∃ hjp1 : j + 1 < C.gates.length,
          C0.gates[j]'hj0 = substWireInGate (C.varCount + vIdx) (.const b_ctrl) (C.gates[j + 1]'hjp1) :=
      fun j hj hj0 => removeGate_getElem_ge C vIdx (.const b_ctrl) hv_lt hj0 hj
    have hu0_const : (C0.gates[u - 1]'hu0).op.isConst = true := by
      obtain ⟨hup1, hgetu⟩ := hget0_ge (u - 1) (by omega) hu0
      have h_eq : C.gates[(u - 1) + 1]'hup1 = C.gates[u]'hu := by congr 1; omega
      rw [hgetu, h_eq]
      dsimp only [substWireInGate, b_ctrl, andConstBranch]
      set gu := C.gates[u]'hu
      by_cases hgl : gu.lhs = C.varCount + vIdx <;> by_cases hgr : gu.rhs = C.varCount + vIdx
      · exact absurd (hgl.trans hgr.symm) hne_u
      · simp only [hgl, hgr, and_false, ↓reduceIte]; exact (andType_restrict_const hand_u).1
      · simp only [hgl, hgr, false_and, ↓reduceIte]; exact (andType_restrict_const hand_u).2
      · rcases hreads with h | h <;> [exact absurd h hgl; exact absurd h hgr]
    have hother0 : ∀ j (hj : j < C0.gates.length), j ≠ u - 1 → (C0.gates[j]'hj).op.isDegenerate = false := by
      intro j hj hju; by_cases hjv : j < vIdx
      · rw [hget0_lt j hjv hj]; exact (hred j (Nat.lt_trans hjv hv_lt)).1
      · obtain ⟨hj1_lt, hgetj⟩ := hget0_ge j (Nat.le_of_not_lt hjv) hj
        rw [hgetj]
        have hj1_ne : j + 1 ≠ u := by omega
        have hnl : (C.gates[j + 1]'hj1_lt).lhs ≠ C.varCount + vIdx := fun h =>
          hj1_ne (huniq_v (j + 1) hj1_lt (Or.inl h))
        have hnr_v : (C.gates[j + 1]'hj1_lt).rhs ≠ C.varCount + vIdx := fun h =>
          hj1_ne (huniq_v (j + 1) hj1_lt (Or.inr h))
        dsimp only [substWireInGate]; simp only [hnl, hnr_v, and_false, ↓reduceIte]
        exact (hred (j + 1) hj1_lt).1
    have hwu0 : 0 < wireUses C0 (C0.varCount + (u - 1)) :=
      wireUses_pos_removeGate_const_gt hwf hv_lt hu hvu b_ctrl (hred u hu).2.2
    have hcds := closedDeadSuffix_removeGate_cone hwf hred hv_lt hcone b_ctrl
    obtain ⟨hnd_c1, hu1, hu1_op, hother1, hwu1⟩ := dropDeadGates_nonDeg_unique_deg dead C0 hwf0 hcds
      (hdead_nd_fn b_ctrl) hu0 (fun k hk => by
        have := (hmem_gs k ((sortDescUnique_spec gs).2 k |>.mp hk)).1; omega)
      (isConst_isDegenerate hu0_const) hother0 hwu0
    have hvc_c1 : C1.varCount = C.varCount := (dropDeadGates_preserves C0 dead hwf0).1
    have hgood := substXorVar_good_const_drops C1 hwf1 p f b_ctrl
      ⟨hpw, hf2, hp_mem, fun i hi => hvc_c1 ▸ (hvars_c i hi).1⟩
      hu1 (hu1_op.symm ▸ hu0_const) hother1 hwu1
    have hdrop0 := nonDeg_removeGate_const_drops hv_lt b_ctrl hnd_v [u] (List.pairwise_singleton _ _)
      fun q hq => by rcases List.mem_singleton.mp hq with rfl; exact ⟨hvu, hu, hnd_u, hreads⟩
    rw [List.length_singleton] at hdrop0
    have hsp_ec := elimConstGates_spec R hwfr
    rcases hgood with ⟨c0, hc0⟩ | hgood_drop
    · have hmu0 := (simplifyCK14_of_out_const (hraw_eq b_ctrl ▸ hsp_ec.2.2.1) (hraw_eq b_ctrl ▸ hc0)).2.2
      dsimp only [applyStep]; rw [hmu0]; omega
    · have hsz_f : (applyStep C (.parity f p) b_ctrl).size + 3 ≤ C.size := by
        have h1_sz := simplifyCK14_size_le_nonDeg _ (hraw_eq b_ctrl ▸ hsp_ec.2.2.1)
        dsimp only [applyStep] at h1_sz ⊢; rw [hraw_eq b_ctrl] at h1_sz ⊢
        dsimp only [C0, C1, R, dead] at *; omega
      have hp_av : p ∈ activeVars C := mem_activeVars_iff.mpr (hvars_c p hp_mem)
      have hav_drop := activeVarCount_drop_one (fun i hi => (hav6 i hi).1) hp_av
        (fun hm => (hav6 p hm).2 List.mem_cons_self)
      dsimp only [mu] at hsz_f hav_drop ⊢; omega
  refine ⟨⟨hpw, hf2, hp_mem, fun i hi => (hvars_c i hi).1⟩,
    fun _ h => mem_activeVars_iff.mpr (hvars_c _ ((List.mem_singleton.mp h) ▸ hp_mem)),
    fun b => let hb := hbr_base b; ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, fun hle => by omega, fun _ => hb.2.2.2.2.2.2.2⟩,
    fun _ => by
      have h3f := (hbr_base false).2.2.2.2.2.2.2; have h3t := (hbr_base true).2.2.2.2.2.2.2
      cases hbc : b_ctrl <;> (rw [hbc] at hbr_ctrl; omega)⟩

private theorem applyStep_b2_var_deg2 {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hnr : NoRule4Triangles C) {u v : Nat} (hu : u < C.gates.length) (hv_vc : v < C.varCount)
    (hpre_lx : ∀ k (hk : k < u), (C.gates[k]'(Nat.lt_trans hk hu)).op.isLinearXor = true)
    (hand_u : (C.gates[u]'hu).op.isAndType = true)
    (hreads : (C.gates[u]'hu).lhs = v ∨ (C.gates[u]'hu).rhs = v)
    (hS2 : 2 ≤ (varConsumers C v).length) :
    let lbl := B2StepLabel.var v
    lbl.wellFormed C.varCount ∧
    (∀ i ∈ lbl.eliminatedVars, i ∈ activeVars C) ∧
    (∀ b : Bool, let C' := applyStep C lbl b
      C'.varCount = C.varCount ∧ C'.WellFormed ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ XorNormalized C' ∧
      (∀ i ∈ activeVars C', i ∈ activeVars C ∧ i ∉ lbl.eliminatedVars) ∧
      (∀ z : Word, z.length = C.varCount → lbl.eval z = b → C'.eval z = C.eval z) ∧
      (mu C ≤ 4 → mu C' = 0) ∧ (4 < mu C → mu C' + 3 ≤ mu C)) ∧
    (4 < mu C → mu (applyStep C lbl false) + mu (applyStep C lbl true) + 7 ≤ 2 * mu C) := by
  set S := varConsumers C v
  have hpw_S : S.Pairwise (· < ·) := (varConsumersAux_spec v 0 C.gates).1
  have hS_spec : ∀ q ∈ S, ∃ hq : q < C.gates.length, (C.gates[q]'hq).op.isDegenerate = false ∧
      ((C.gates[q]'hq).lhs = v ∨ (C.gates[q]'hq).rhs = v) := fun q hq => by
    obtain ⟨hq_lt, hor⟩ := mem_varConsumers_iff.mp hq; exact ⟨hq_lt, (hred q hq_lt).1, hor⟩
  have h2gates : 2 ≤ C.gates.length := by
    set q0 := S[0]'(by omega); set q1 := S[1]'(by omega)
    have := List.pairwise_iff_getElem.mp hpw_S 0 1 (by omega) (by omega) (by omega)
    have := (hS_spec q1 (List.getElem_mem (by omega))).1; omega
  have hvc2 : 2 ≤ C.varCount := by
    have := (hwf.2 ⟨0, by omega⟩).1; have := (hwf.2 ⟨0, by omega⟩).2
    have := (hred 0 (by omega)).2.1; dsimp only at *; omega
  have h5mu : 5 ≤ mu C := five_le_mu_of_two_le_gates hwf hred hnr h2gates
  have hu_mem : u ∈ S := mem_varConsumers_iff.mpr ⟨hu, hreads⟩
  have hv_av : v ∈ activeVars C := mem_activeVars_iff.mpr ⟨hv_vc, by
    have hLR_u := opReadsLR_of_not_deg (hred u hu).1
    exact trueWireUses_pos_of_gate (List.getElem_mem hu)
      (hreads.elim (fun h => Or.inl ⟨hLR_u.1, h⟩) (fun h => Or.inr ⟨hLR_u.2, h⟩))⟩
  have hnd_c : C.nonDegenerateCount = C.size := by
    dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.size]
    rw [List.filter_eq_self.mpr fun g hg => by
      rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩; simp [(hred k hk).1]]
  let branch_base (b : Bool) := applyStep_var_base hwf hred v hv_vc hvc2 S hpw_S hS_spec hv_av b
  refine ⟨hv_vc, fun _ h => (List.mem_singleton.mp h) ▸ hv_av, fun b => ?_, fun _ => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩ := branch_base b
    exact ⟨h1, h2, h3, h4, h5, fun i hi => ⟨(h7 i hi).1, fun hm => (h7 i hi).2 (List.mem_singleton.mp hm)⟩,
      h8, fun hlt => by omega, fun _ => by have := h9 hnd_c; omega⟩
  · by_cases hS3 : 3 ≤ S.length
    · have hbf := (branch_base false).2.2.2.2.2.2.2.2 hnd_c
      have hbt := (branch_base true).2.2.2.2.2.2.2.2 hnd_c; omega
    · have hS_eq2 : S.length = 2 := by omega
      set u₀ := S[0]'(by omega); set w₀ := S[1]'(by omega)
      have huw : u₀ < w₀ := List.pairwise_iff_getElem.mp hpw_S 0 1 (by omega) (by omega) (by omega)
      obtain ⟨hu₀, hnd_u₀, hor_u₀⟩ := hS_spec u₀ (List.getElem_mem (by omega))
      obtain ⟨hw₀, hnd_w₀, hor_w₀⟩ := hS_spec w₀ (List.getElem_mem (by omega))
      have hS_list : S = [u₀, w₀] := list_length_eq_two_mem hS_eq2
      have h_other_u : ∀ j (hj : j < C.gates.length), j ≠ u₀ → j ≠ w₀ →
          (C.gates[j]'hj).lhs ≠ v ∧ (C.gates[j]'hj).rhs ≠ v := fun j hj hju hjw => by
        constructor <;> intro heq <;>
          [have hm := mem_varConsumers_iff.mpr ⟨hj, Or.inl heq⟩;
           have hm := mem_varConsumers_iff.mpr ⟨hj, Or.inr heq⟩] <;>
          change j ∈ S at hm <;> rw [hS_list] at hm <;> simp [hju, hjw] at hm
      have hD_prop : ∀ b : Bool,
          let D := C.restrictVarKeep v b
          ∀ j (hj : j < D.gates.length), j ≠ u₀ → j ≠ w₀ →
            (D.gates[j]'hj).op.isDegenerate = false ∧ (D.gates[j]'hj).lhs ≠ (D.gates[j]'hj).rhs := by
        intro b D j hj hju hjw; dsimp only [D, B2Circuit.restrictVarKeep] at hj ⊢
        rw [List.length_map] at hj; rw [List.getElem_map]
        have hnr_j := h_other_u j hj hju hjw
        simp only [hnr_j.1, hnr_j.2, and_false, ↓reduceIte]; exact ⟨(hred j hj).1, (hred j hj).2.1⟩
      have hu_eq : u = u₀ ∨ u = w₀ := by
        have hm := hu_mem; rw [hS_list] at hm
        rcases List.mem_cons.mp hm with hu0_eq | hm'
        · exact Or.inl hu0_eq
        · exact Or.inr (List.mem_singleton.mp hm')
      have h_ctrl_4 : ∃ b_ctrl : Bool, mu (applyStep C (.var v) b_ctrl) + 4 ≤ mu C := by
        rcases hu_eq with hu_eq0 | hu_eq0
        · have hno_uw := no_triangle_two_consumers hwf hred hnr hv_vc huw hw₀ hor_u₀ hor_w₀
          have hand_u₀ : (C.gates[u₀]'hu₀).op.isAndType = true := by simpa [hu_eq0] using hand_u
          let b₁ := andConstBranch (C.gates[u₀]'hu₀) v
          let D := C.restrictVarKeep v b₁; have hwf_d := C.restrictVarKeep_wellFormed hwf v b₁ hvc2
          have hu_d : u₀ < D.gates.length := by simp [D, B2Circuit.restrictVarKeep]; exact hu₀
          have h_one := elimConst_first_const_drops hwf_d hu_d
            (restrictVarKeep_andGate_isConst hu₀ hand_u₀ hor_u₀ rfl)
            (fun i hi => isConst_isDegenerate_false (hD_prop b₁ i (Nat.lt_trans hi hu_d) (by omega) (by omega)).1)
            (restrictVarKeep_gate_wireUses_pos hred v hv_vc b₁ u₀ hu_d)
            (fun q hq => by
              obtain ⟨hq_lt, horq⟩ := mem_varConsumers_iff.mp hq
              have hgw_d := hwf_d.2 ⟨q, hq_lt⟩; dsimp only [D] at hgw_d horq
              have hD_vc : (C.restrictVarKeep v b₁).varCount = C.varCount := rfl
              rw [hD_vc] at hgw_d horq
              have hqu : u₀ < q := by rcases horq with h | h <;> omega
              have hqw : q ≠ w₀ := fun hqw => by
                have hq_lt0 : q < C.gates.length := by simpa [D, B2Circuit.restrictVarKeep] using hq_lt
                rw [restrictVarKeep_getElem C v b₁ hq_lt hq_lt0] at horq
                subst hqw; dsimp only at horq; have hvc_lt := hv_vc
                rcases horq with hL | hR
                · split_ifs at hL <;> try dsimp only at hL
                  all_goals omega
                · split_ifs at hR <;> try dsimp only at hR
                  all_goals omega
              exact ⟨hq_lt, (hD_prop b₁ q hq_lt (by omega) hqw).1⟩)
          exact ⟨b₁, applyStep_var_drop_mu_of_const_or_drop hwf v hv_vc hvc2 b₁ hv_av
            (fun i hi => (branch_base b₁).2.2.2.2.2.2.1 i hi) 2 1 (by omega) hnd_c
            (hS_eq2 ▸ nonDeg_restrictVarKeep_drops b₁ S hpw_S hS_spec) h_one⟩
        · have hlx_u₀ : (C.gates[u₀]'hu₀).op.isLinearXor = true := hpre_lx u₀ (hu_eq0 ▸ huw)
          have hand_w₀ : (C.gates[w₀]'hw₀).op.isAndType = true := by simpa [hu_eq0] using hand_u
          let b₂ := andConstBranch (C.gates[w₀]'hw₀) v
          let D := C.restrictVarKeep v b₂; have hwf_d := C.restrictVarKeep_wellFormed hwf v b₂ hvc2
          have hu_d : w₀ < D.gates.length := by simp [D, B2Circuit.restrictVarKeep]; exact hw₀
          have hu0_nc : (D.gates[u₀]'(by simp [D, B2Circuit.restrictVarKeep]; exact hu₀)).op.isConst = false :=
            restrictVarKeep_linearXor_nonConst hu₀ hlx_u₀ (hred u₀ hu₀).2.1 b₂
          have h_one := elimConst_first_const_drops hwf_d hu_d
            (restrictVarKeep_andGate_isConst hw₀ hand_w₀ hor_w₀ rfl)
            (fun i hi => if hiu : i = u₀ then hiu ▸ hu0_nc
              else isConst_isDegenerate_false (hD_prop b₂ i (Nat.lt_trans hi hu_d) hiu (by omega)).1)
            (restrictVarKeep_gate_wireUses_pos hred v hv_vc b₂ w₀ hu_d)
            (fun q hq => by
              obtain ⟨hq_lt, horq⟩ := mem_varConsumers_iff.mp hq
              have hgw_d := hwf_d.2 ⟨q, hq_lt⟩; dsimp only [D] at hgw_d horq
              have hD_vc : (C.restrictVarKeep v b₂).varCount = C.varCount := rfl
              rw [hD_vc] at hgw_d horq
              have hqu : w₀ < q := by rcases horq with h | h <;> omega
              exact ⟨hq_lt, (hD_prop b₂ q hq_lt (by omega) (by omega)).1⟩)
          exact ⟨b₂, applyStep_var_drop_mu_of_const_or_drop hwf v hv_vc hvc2 b₂ hv_av
            (fun i hi => (branch_base b₂).2.2.2.2.2.2.1 i hi) 2 1 (by omega) hnd_c
            (hS_eq2 ▸ nonDeg_restrictVarKeep_drops b₂ S hpw_S hS_spec) h_one⟩
      obtain ⟨b_ctrl, h4_ctrl⟩ := h_ctrl_4
      have hbf := (branch_base false).2.2.2.2.2.2.2.2 hnd_c
      have hbt := (branch_base true).2.2.2.2.2.2.2.2 hnd_c
      cases hb : b_ctrl <;> (rw [hb] at h4_ctrl; omega)

/-- Decision-tree branching label selected for one `B_2` shrinkage step (`Lemma 4.1`). -/
def b2ShrinkLabel? (C : B2Circuit) : Option B2StepLabel :=
  if C.gates.isEmpty then
    match C.out with
    | .const _ => none
    | .wire i _ => some (.var i)
  else
    let findU := (List.range C.gates.length).find? (fun k =>
      match C.gates[k]? with
      | some g => g.op.isAndType || (g.op.isLinearXor && 2 ≤ wireUses C (C.varCount + k))
      | none => false)
    match findU with
    | none =>
        match xorCone? C (C.gates.length - 1) with
        | some (f, _) => match f.supp[0]? with | some p => some (.parity f p) | none => none
        | none => none
    | some u =>
        match C.gates[u]? with
        | none => none
        | some gu =>
            if gu.op.isLinearXor then
              match xorCone? C u with
              | some (f, _) => match f.supp[0]? with | some p => some (.parity f p) | none => none
              | none => none
            else
              let deg2 (w : Nat) : Bool := w < C.varCount && 2 ≤ (varConsumers C w).length
              if C.varCount ≤ gu.lhs && !deg2 gu.rhs then
                match xorCone? C (gu.lhs - C.varCount) with
                | some (f, _) => match f.supp[0]? with | some p => some (.parity f p) | none => none
                | none => none
              else if C.varCount ≤ gu.rhs && !deg2 gu.lhs then
                match xorCone? C (gu.rhs - C.varCount) with
                | some (f, _) => match f.supp[0]? with | some p => some (.parity f p) | none => none
                | none => none
              else if deg2 gu.lhs then some (.var gu.lhs)
              else if deg2 gu.rhs then some (.var gu.rhs)
              else some (.twig gu.op gu.lhs gu.rhs)

/-- **Lemma 4.1 (`ck14_lemma4_1_b2_shrink`):**
For any `WellFormed`, `Reduced`, `NoRule4Triangles`, `XorNormalized` `B_2`-circuit `C` with
`0 < mu C`, `b2ShrinkLabel? C = some lbl` returns a valid `B_2` branching label (`.var`, `.twig`,
or `.parity`) whose branches preserve `WellFormed`, `Reduced`, `NoRule4Triangles`, `XorNormalized`,
and semantics on agreeing inputs, eliminate `lbl.eliminatedVars` from `activeVars`, collapse
`0 < mu C ≤ 4` directly to `mu = 0`, and for `4 < mu C` guarantee worst-case shrinkage `Δμ ≥ 3`
and expected shrinkage `𝔼[Δμ] ≥ 7/2`. -/
theorem ck14_lemma4_1_b2_shrink {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hnr : NoRule4Triangles C) (hxn : XorNormalized C) (hmu : 0 < mu C) :
    ∃ lbl, b2ShrinkLabel? C = some lbl ∧ lbl.wellFormed C.varCount ∧
      (∀ i ∈ lbl.eliminatedVars, i ∈ activeVars C) ∧
      (∀ b : Bool, let C' := applyStep C lbl b
        C'.varCount = C.varCount ∧ C'.WellFormed ∧ C'.Reduced ∧ NoRule4Triangles C' ∧
        XorNormalized C' ∧
        (∀ i ∈ activeVars C', i ∈ activeVars C ∧ i ∉ lbl.eliminatedVars) ∧
        (∀ z : Word, z.length = C.varCount → lbl.eval z = b → C'.eval z = C.eval z) ∧
        (mu C ≤ 4 → mu C' = 0) ∧
        (4 < mu C → mu C' + 3 ≤ mu C)) ∧
      (4 < mu C → mu (applyStep C lbl false) + mu (applyStep C lbl true) + 7 ≤ 2 * mu C) := by
  by_cases hnil : C.gates = []
  · cases ho : C.out with
    | const c => exfalso; rw [mu_const hnil ho] at hmu; omega
    | wire i neg =>
        have hi : i < C.varCount := by have hco := hwf.1; rw [ho] at hco; simpa [B2Out.valid, hnil] using hco
        have hmu_eq1 : mu C = 1 := mu_literal hnil ho hi
        have hi_av : i ∈ activeVars C := mem_activeVars_iff.mpr ⟨hi, by dsimp only [trueWireUses]; rw [ho]; simp⟩
        refine ⟨.var i, ?_, hi, fun _ h => (List.mem_singleton.mp h) ▸ hi_av, fun b => ?_, fun h => by omega⟩
        · dsimp only [b2ShrinkLabel?]; simp [hnil, ho]
        · have hraw_spec : let R := applyStepRaw C (.var i) b
              R.varCount = C.varCount ∧ R.WellFormed ∧ (∃ c, R.out = .const c) ∧
              (∀ z : Word, z.length = C.varCount → z.getD i false = b → R.eval z = C.eval z) := by
            dsimp only [applyStepRaw]; by_cases hvc : C.varCount ≤ 1
            · have hi0 : i = 0 := by omega
              split_ifs
              refine ⟨rfl, B2Circuit.wellFormed_of_forall rfl (fun _ hk => absurd hk (Nat.not_lt_zero _)), ⟨_, rfl⟩,
                fun z hz hzb => ?_⟩
              have hz_eq : z = [b] := by
                rcases z with _ | ⟨z0, ztail⟩
                · simp at hz; omega
                · cases ztail with
                  | nil => rw [hi0] at hzb; simp only [List.getD_cons_zero] at hzb; simp [hzb]
                  | cons _ _ => simp at hz; omega
              simp [B2Circuit.eval, B2Out.eval, hz_eq]
            · simp only [hvc, ↓reduceIte]
              have hwf_rv := C.restrictVarKeep_wellFormed hwf i b (by omega)
              have hsp_ec := elimConstGates_spec (C.restrictVarKeep i b) hwf_rv
              have ho_rv : (C.restrictVarKeep i b).out = .const (xor b neg) := by
                dsimp only [B2Circuit.restrictVarKeep]; rw [ho]; simp
              refine ⟨hsp_ec.1, hsp_ec.2.2.1, ⟨_, hsp_ec.2.2.2.2.2.2.2 _ ho_rv⟩, fun z hz hzb => ?_⟩
              rw [hsp_ec.2.2.2.2.2.2.1 z hz, C.restrictVarKeep_eval hwf hi b hz,
                setBit_eq_self_of_lookup hz hi (by simpa [OracleCircuit.lookup, hz ▸ hi] using hzb)]
          obtain ⟨hvc_r, hwf_r, ⟨c, hc_r⟩, hev_r⟩ := hraw_spec
          rcases simplifyCK14_spec (applyStepRaw C (.var i) b) hwf_r with
            ⟨hs_vc, _, _, _, hs_red, hs_nr, hs_xn, hs_wf, _, hs_ev⟩
          obtain ⟨_, _, hmu_f⟩ := simplifyCK14_of_out_const hwf_r hc_r
          refine ⟨hs_vc.trans hvc_r, hs_wf, hs_red, hs_nr, hs_xn, (fun w hw => by
              exfalso; have h0 : activeVarCount (applyStep C (.var i) b) = 0 := by
                have hm := hmu_f; dsimp only [applyStep, mu] at hm ⊢; omega
              dsimp only [activeVarCount] at h0; rw [List.length_eq_zero_iff.mp h0] at hw; cases hw),
            fun z hz hzb => (hs_ev z (hvc_r ▸ hz)).trans (hev_r z hz hzb),
            fun _ => hmu_f, fun h4 => by omega⟩
  · have hne_pos : 0 < C.gates.length := List.length_pos_iff.mpr hnil
    have hnot_empty : C.gates.isEmpty = false := by
      cases hg : C.gates with | nil => exact absurd hg hnil | cons _ _ => rfl
    have hnd_c : C.nonDegenerateCount = C.size := by
      dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.size]
      rw [List.filter_eq_self.mpr fun g hg => by
        rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩; simp [(hred k hk).1]]
    let predU : Nat → Bool := fun k => match C.gates[k]? with
      | some g => g.op.isAndType || (g.op.isLinearXor && 2 ≤ wireUses C (C.varCount + k)) | none => false
    cases hfind : (List.range C.gates.length).find? predU with
    | none =>
        have hpre : ∀ k (hk : k < C.gates.length), (C.gates[k]'hk).op.isLinearXor = true ∧
            wireUses C (C.varCount + k) = 1 := fun k hk => by
          have hm := List.find?_eq_none.mp hfind k (List.mem_range.mpr hk)
          dsimp only [predU] at hm; rw [List.getElem?_eq_getElem hk] at hm
          rcases not_deg_isLinearXor_or_isAndType (hred k hk).1 with hlx | hand
          · have hwu_pos := (hred k hk).2.2
            have hnot2 : ¬ 2 ≤ wireUses C (C.varCount + k) := fun h => by simp [hlx, h] at hm
            exact ⟨hlx, by omega⟩
          · simp [hand] at hm
        let last := C.gates.length - 1
        have hlast_lt : last < C.gates.length := Nat.sub_lt hne_pos Nat.one_pos
        obtain ⟨f, gs, hcone⟩ := (xorCone_of_prefix hwf (Nat.le_refl _) hpre).2 last (Nat.sub_le _ _) hlast_lt
          (hpre last hlast_lt).1
        obtain ⟨hf2, hgs_len⟩ := hxn last hlast_lt f gs hcone
        obtain ⟨hpw, _, _, hvars_c, _, _⟩ := xorCone_spec hwf hred hlast_lt hcone
        let p := f.supp[0]'(by omega)
        have hp_mem : p ∈ f.supp := List.getElem_mem (by omega)
        have hl_eq : b2ShrinkLabel? C = some (.parity f p) := by
          dsimp only [b2ShrinkLabel?]; rw [hnot_empty]
          change (match (List.range C.gates.length).find? predU with | none => _ | some u => _) = _
          rw [hfind]; dsimp only; rw [hcone]; cases hf0 : f.supp with
          | nil => rw [hf0] at hf2; simp at hf2
          | cons p0 ps => simp [p, hf0]
        have hraw_eq : ∀ b : Bool, applyStepRaw C (.parity f p) b =
            elimConstGates (substXorVar (dropDeadGates (C.removeGate last (.const b)) (sortDescUnique gs)) p f b) := by
          intro b; dsimp only [applyStepRaw]
          change (let findU := (List.range C.gates.length).find? predU; _) = _
          rw [hfind]; dsimp only
          have hrev : (List.range C.gates.length).reverse.find? (fun j =>
              match xorCone? C j with | some (fc, _) => fc.supp == f.supp | none => false) = some last := by
            have hrg : C.gates.length = last + 1 := by omega
            rw [hrg, List.range_succ, List.reverse_append, List.reverse_singleton,
              List.singleton_append, List.find?_cons]
            simp [hcone]
          rw [hrev]; dsimp only; rw [hcone]; simp
        have hbranch : ∀ b : Bool,
            let C' := applyStep C (.parity f p) b
            C'.varCount = C.varCount ∧ C'.WellFormed ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ XorNormalized C' ∧
            (∀ i ∈ activeVars C', i ∈ activeVars C ∧ i ∉ [p]) ∧
            (∀ z : Word, z.length = C.varCount → evalXorForm f z = b → C'.eval z = C.eval z) ∧
            mu C' = 0 := by
          intro b
          obtain ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            applyStep_parity_base hwf hred hlast_lt hcone hf2 hp_mem b (hraw_eq b)
          obtain ⟨neg_out, ho_last⟩ := out_eq_lastGate_of_reduced hwf hred hne_pos
          have ho0 : (C.removeGate last (.const b)).out = .const (xor b neg_out) := by
            dsimp only [B2Circuit.removeGate, substWireInOut]; rw [ho_last]; simp [last, B2Out.applyNeg]
          have ho1 : (dropDeadGates (C.removeGate last (.const b)) (sortDescUnique gs)).out =
              .const (xor b neg_out) := by
            have hdd : ∀ (S : List Nat) (D : B2Circuit), D.out = .const (xor b neg_out) →
                (dropDeadGates D S).out = .const (xor b neg_out) := fun S => by
              induction S with
              | nil => exact fun _ h => h
              | cons k ks ih => intro D h; dsimp only [dropDeadGates]; split_ifs
                                · exact ih _ (by dsimp only [B2Circuit.dropUnusedGate, B2Circuit.removeGate,
                                    substWireInOut]; rw [h])
                                · exact ih _ h
            exact hdd _ _ ho0
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8 _ ho1⟩
        refine ⟨.parity f p, hl_eq, ⟨hpw, hf2, hp_mem, fun i hi => (hvars_c i hi).1⟩,
          fun _ h => mem_activeVars_iff.mpr (hvars_c _ ((List.mem_singleton.mp h) ▸ hp_mem)),
          fun b => let hb := hbranch b; ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
            hb.2.2.2.2.2.2.1, fun _ => hb.2.2.2.2.2.2.2, fun h4 => by rw [hb.2.2.2.2.2.2.2]; omega⟩,
          fun h4 => by rw [(hbranch false).2.2.2.2.2.2.2, (hbranch true).2.2.2.2.2.2.2]; omega⟩
    | some u =>
        obtain ⟨hu, hpu_t, hmin_u⟩ := find?_range_lt_spec C.gates.length u hfind
        have hpre : ∀ k (hk : k < u), (C.gates[k]'(Nat.lt_trans hk hu)).op.isLinearXor = true ∧
            wireUses C (C.varCount + k) = 1 := fun k hk => by
          have hm := hmin_u k hk; dsimp only [predU] at hm; rw [List.getElem?_eq_getElem (Nat.lt_trans hk hu)] at hm
          rcases not_deg_isLinearXor_or_isAndType (hred k (Nat.lt_trans hk hu)).1 with hlx | hand
          · have hwu_pos := (hred k (Nat.lt_trans hk hu)).2.2
            have hnot2 : ¬ 2 ≤ wireUses C (C.varCount + k) := fun h => by simp [hlx, h] at hm
            exact ⟨hlx, by omega⟩
          · simp [hand] at hm
        set gu := C.gates[u]'hu
        have hgu_wf : gu.lhs < C.varCount + u ∧ gu.rhs < C.varCount + u := hwf.2 ⟨u, hu⟩
        have hnd_u := (hred u hu).1; have hne_u := (hred u hu).2.1
        by_cases hlx_u : gu.op.isLinearXor = true
        · have hwu_u : 2 ≤ wireUses C (C.varCount + u) := by
            have hnot_and := isLinearXor_not_andType hlx_u
            dsimp only [predU] at hpu_t; rw [List.getElem?_eq_getElem hu] at hpu_t
            change (gu.op.isAndType || (gu.op.isLinearXor && decide (2 ≤ wireUses C (C.varCount + u)))) = true at hpu_t
            simpa [hlx_u, hnot_and] using hpu_t
          have hu_lt_last : u < C.gates.length - 1 := by
            by_contra hnl; have hlast : u = C.gates.length - 1 := by omega
            obtain ⟨_, ho⟩ := out_eq_lastGate_of_reduced hwf hred hne_pos
            have h0g : (C.gates.map fun g => (if g.lhs = C.varCount + u then 1 else 0) +
                (if g.rhs = C.varCount + u then 1 else 0)).sum = 0 := sum_map_eq_zero_of_all _ _ fun g hg => by
              rcases List.mem_iff_getElem.mp hg with ⟨q, hq, rfl⟩
              have hgw := hwf.2 ⟨q, hq⟩; dsimp only at hgw
              simp [show (C.gates[q]'hq).lhs ≠ C.varCount + u by omega,
                show (C.gates[q]'hq).rhs ≠ C.varCount + u by omega]
            dsimp only [wireUses] at hwu_u; rw [h0g, Nat.zero_add, ho, hlast] at hwu_u; simp at hwu_u
          have h2cons : 2 ≤ (varConsumers C (C.varCount + u)).length := by
            obtain ⟨_, ho⟩ := out_eq_lastGate_of_reduced hwf hred hne_pos
            have h1 := (varConsumersAux_spec (C.varCount + u) 0 C.gates).2.2 fun g hg => by
              rcases List.mem_iff_getElem.mp hg with ⟨q, hq, rfl⟩; exact (hred q hq).2.1
            dsimp only [wireUses] at hwu_u; rw [ho] at hwu_u
            simp only [show C.varCount + (C.gates.length - 1) ≠ C.varCount + u by omega, ↓reduceIte,
              Nat.add_zero] at hwu_u
            exact le_trans hwu_u h1
          obtain ⟨f, gs, hcone⟩ := (xorCone_of_prefix hwf (Nat.le_of_lt hu) hpre).2 u (Nat.le_refl _) hu hlx_u
          obtain ⟨hf2, hgs_len⟩ := hxn u hu f gs hcone
          obtain ⟨hpw, _, hnd_gs, hvars_c, _, hmem_gs⟩ := xorCone_spec hwf hred hu hcone
          let p := f.supp[0]'(by omega); have hp_mem : p ∈ f.supp := List.getElem_mem (by omega)
          have h5mu : 5 ≤ mu C := five_le_mu_of_two_le_gates hwf hred hnr (by omega)
          have hl_eq : b2ShrinkLabel? C = some (.parity f p) := by
            dsimp only [b2ShrinkLabel?]; rw [hnot_empty]
            change (match (List.range C.gates.length).find? predU with | none => _ | some u' => _) = _
            rw [hfind]; dsimp only; rw [List.getElem?_eq_getElem hu]; dsimp only
            simp only [gu, hlx_u, ↓reduceIte] at *; rw [hcone]; cases hf0 : f.supp with
            | nil => rw [hf0] at hf2; simp at hf2
            | cons p0 ps => simp [p, hf0]
          have hraw_eq : ∀ b : Bool, applyStepRaw C (.parity f p) b =
              elimConstGates (substXorVar (dropDeadGates (C.removeGate u (.const b))
                (sortDescUnique gs)) p f b) := by
            intro b; dsimp only [applyStepRaw]
            change (let findU := (List.range C.gates.length).find? predU; _) = _
            rw [hfind]; dsimp only; rw [List.getElem?_eq_getElem hu]; dsimp only
            simp only [gu, hlx_u, ↓reduceIte, hcone, beq_self_eq_true, Bool.xor_self, Bool.xor_false]
          have hbranch : ∀ b : Bool,
              let C' := applyStep C (.parity f p) b
              C'.varCount = C.varCount ∧ C'.WellFormed ∧ C'.Reduced ∧ NoRule4Triangles C' ∧ XorNormalized C' ∧
              (∀ i ∈ activeVars C', i ∈ activeVars C ∧ i ∉ [p]) ∧
              (∀ z : Word, z.length = C.varCount → evalXorForm f z = b → C'.eval z = C.eval z) ∧
              mu C' + 4 ≤ mu C := by
            intro b
            obtain ⟨hwf0, hwf1, hwfr, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
              applyStep_parity_base hwf hred hu hcone hf2 hp_mem b (hraw_eq b)
            let C0 := C.removeGate u (.const b); let S := varConsumers C (C.varCount + u)
            have hS_pw : S.Pairwise (· < ·) := (varConsumersAux_spec (C.varCount + u) 0 C.gates).1
            have hdrop0 := nonDeg_removeGate_const_drops hu b hnd_u S hS_pw fun q hq => by
              obtain ⟨hq_lt, horq⟩ := mem_varConsumers_iff.mp hq
              have hgw := hwf.2 ⟨q, hq_lt⟩; dsimp only at hgw
              exact ⟨by rcases horq with h | h <;> omega, hq_lt, (hred q hq_lt).1, horq⟩
            let dead := sortDescUnique gs; have hcds := closedDeadSuffix_removeGate_cone hwf hred hu hcone b
            have hdead_nd : ∀ k ∈ dead, ∃ hk : k < C0.gates.length, (C0.gates[k]'hk).op.isDegenerate = false := by
              intro k hk; have hk_gs := (sortDescUnique_spec gs).2 k |>.mp hk
              have hku := (hmem_gs k hk_gs).1; have hk0 : k < C0.gates.length := hcds.2.1 k hk
              have hk0' : k < (C.removeGate u (.const b)).gates.length := hk0
              have hget0 : C0.gates[k]'hk0 = C.gates[k]'(Nat.lt_trans hku hu) :=
                removeGate_getElem_lt C u (.const b) hu hk0' hku
              exact ⟨hk0, hget0 ▸ (hred k (Nat.lt_trans hku hu)).1⟩
            have hdrop1 := dropDeadGates_nonDeg_drop dead C0 hwf0 hcds hdead_nd
            have hdead_len : dead.length = gs.length := sortDescUnique_length_of_nodup hnd_gs
            have hvc_c1_eq : (dropDeadGates C0 dead).varCount = C.varCount :=
              (dropDeadGates_preserves C0 dead hwf0).1
            have hnd_r := (substXorVar_spec (dropDeadGates C0 dead) hwf1 p f b
              ⟨hpw, hf2, hp_mem, fun i hi => hvc_c1_eq ▸ (hvars_c i hi).1⟩).2.2.1
            have hsp_ec := elimConstGates_spec (substXorVar (dropDeadGates C0 dead) p f b) hwfr
            have hsz_f : (applyStep C (.parity f p) b).size + 3 ≤ C.size := by
              have h1_sz := simplifyCK14_size_le_nonDeg _ (hraw_eq b ▸ hsp_ec.2.2.1)
              have h2_nd : (elimConstGates (substXorVar (dropDeadGates C0 dead) p f b)).nonDegenerateCount ≤
                  (substXorVar (dropDeadGates C0 dead) p f b).nonDegenerateCount := hsp_ec.2.2.2.1
              dsimp only [applyStep] at h1_sz ⊢; rw [hraw_eq b] at h1_sz ⊢
              dsimp only [C0, dead, S] at *; omega
            have hp_av : p ∈ activeVars C := mem_activeVars_iff.mpr (hvars_c p hp_mem)
            have hav_drop := activeVarCount_drop_one (fun i hi => (h6 i hi).1) hp_av
              (fun hm => (h6 p hm).2 List.mem_cons_self)
            exact ⟨h1, h2, h3, h4, h5, h6, h7, by dsimp only [mu] at hsz_f hav_drop ⊢; omega⟩
          refine ⟨.parity f p, hl_eq, ⟨hpw, hf2, hp_mem, fun i hi => (hvars_c i hi).1⟩,
            fun _ h => mem_activeVars_iff.mpr (hvars_c _ ((List.mem_singleton.mp h) ▸ hp_mem)),
            fun b => let hb := hbranch b; ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
              hb.2.2.2.2.2.2.1, fun hle => by omega, fun _ => by have := hb.2.2.2.2.2.2.2; omega⟩,
            fun _ => by
              have hbf := (hbranch false).2.2.2.2.2.2.2; have hbt := (hbranch true).2.2.2.2.2.2.2; omega⟩
        · have hand_u : gu.op.isAndType = true := (not_deg_isLinearXor_or_isAndType hnd_u).elim
            (fun h => absurd h hlx_u) id
          have hlx_u_f : gu.op.isLinearXor = false := Bool.eq_false_iff.mpr hlx_u
          let deg2 (w : Nat) : Bool := w < C.varCount && 2 ≤ (varConsumers C w).length
          have hpre_lx : ∀ k (hk : k < u), (C.gates[k]'(Nat.lt_trans hk hu)).op.isLinearXor = true := fun k hk =>
            (hpre k hk).1
          by_cases hbr1 : (C.varCount ≤ gu.lhs && !deg2 gu.rhs) = true
          · have hl_ge : C.varCount ≤ gu.lhs := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbr1).1
            let vIdx := gu.lhs - C.varCount
            have hvu : vIdx < u := by have hl_ub := hgu_wf.1; omega
            have hv_lt : vIdx < C.gates.length := Nat.lt_trans hvu hu
            obtain ⟨f, gs, hcone⟩ := (xorCone_of_prefix hwf (Nat.le_of_lt hu) hpre).2 vIdx
              (Nat.le_of_lt hvu) hv_lt (hpre vIdx hvu).1
            obtain ⟨hf2, _⟩ := hxn vIdx hv_lt f gs hcone
            let p := f.supp[0]'(by omega); have hp_mem : p ∈ f.supp := List.getElem_mem (by omega)
            have hl_eq : b2ShrinkLabel? C = some (.parity f p) := by
              dsimp only [b2ShrinkLabel?]; rw [hnot_empty]
              change (match (List.range C.gates.length).find? predU with | none => _ | some u' => _) = _
              rw [hfind]; dsimp only; rw [List.getElem?_eq_getElem hu]; dsimp only
              simp only [gu, hlx_u_f, Bool.false_eq_true, ↓reduceIte]
              have hbr1' : (C.varCount ≤ (C.gates[u]'hu).lhs &&
                  !((C.gates[u]'hu).rhs < C.varCount && 2 ≤ (varConsumers C (C.gates[u]'hu).rhs).length)) = true := hbr1
              rw [ite_eq_left hbr1']; rw [hcone]; cases hf0 : f.supp with
              | nil => rw [hf0] at hf2; simp at hf2
              | cons p0 ps => simp [p, hf0]
            have hraw_eq : ∀ b : Bool, applyStepRaw C (.parity f p) b =
                elimConstGates (substXorVar (dropDeadGates (C.removeGate vIdx (.const b))
                  (sortDescUnique gs)) p f b) := by
              intro b; dsimp only [applyStepRaw]
              change (let findU := (List.range C.gates.length).find? predU; _) = _
              rw [hfind]; dsimp only; rw [List.getElem?_eq_getElem hu]; dsimp only
              simp only [gu, hlx_u_f, Bool.false_eq_true, ↓reduceIte]
              have hmp : C.varCount ≤ (C.gates[u]'hu).lhs := hl_ge
              have hsub : (C.gates[u]'hu).lhs - C.varCount = vIdx := rfl
              simp only [hmp, ↓reduceIte, hsub, hcone, beq_self_eq_true, Bool.xor_self, Bool.xor_false]
            obtain ⟨hwf_l, hav_l, hbr_l, hsum_l⟩ := applyStep_b2_parity_pin hwf hred hnr hxn hu hvu hpre hand_u
              (Or.inl (by dsimp only [vIdx, gu] at hl_ge ⊢; omega)) hcone hp_mem hraw_eq
            exact ⟨.parity f p, hl_eq, hwf_l, hav_l, hbr_l, hsum_l⟩
          · by_cases hbr2 : (C.varCount ≤ gu.rhs && !deg2 gu.lhs) = true
            · have hr_ge : C.varCount ≤ gu.rhs := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbr2).1
              have hl_lt : gu.lhs < C.varCount := by
                by_contra hnl; have hlg : C.varCount ≤ gu.lhs := Nat.le_of_not_lt hnl
                have hnd2 : (!deg2 gu.rhs) = true := by dsimp only [deg2]; simp [Nat.not_lt_of_ge hr_ge]
                exact hbr1 (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hlg, hnd2⟩)
              let vIdx := gu.rhs - C.varCount
              have hvu : vIdx < u := by have hr_ub := hgu_wf.2; omega
              have hv_lt : vIdx < C.gates.length := Nat.lt_trans hvu hu
              obtain ⟨f, gs, hcone⟩ := (xorCone_of_prefix hwf (Nat.le_of_lt hu) hpre).2 vIdx
                (Nat.le_of_lt hvu) hv_lt (hpre vIdx hvu).1
              obtain ⟨hf2, _⟩ := hxn vIdx hv_lt f gs hcone
              let p := f.supp[0]'(by omega); have hp_mem : p ∈ f.supp := List.getElem_mem (by omega)
              have hl_eq : b2ShrinkLabel? C = some (.parity f p) := by
                dsimp only [b2ShrinkLabel?]; rw [hnot_empty]
                change (match (List.range C.gates.length).find? predU with | none => _ | some u' => _) = _
                rw [hfind]; dsimp only; rw [List.getElem?_eq_getElem hu]; dsimp only
                simp only [gu, hlx_u_f, Bool.false_eq_true, ↓reduceIte]
                have hbr1' : (C.varCount ≤ (C.gates[u]'hu).lhs &&
                    !((C.gates[u]'hu).rhs < C.varCount &&
                      2 ≤ (varConsumers C (C.gates[u]'hu).rhs).length)) = true → False :=
                  fun h => hbr1 h
                have hbr2' : (C.varCount ≤ (C.gates[u]'hu).rhs &&
                    !((C.gates[u]'hu).lhs < C.varCount &&
                      2 ≤ (varConsumers C (C.gates[u]'hu).lhs).length)) = true := hbr2
                rw [ite_eq_right hbr1', ite_eq_left hbr2']
                rw [hcone]; cases hf0 : f.supp with
                | nil => rw [hf0] at hf2; simp at hf2
                | cons p0 ps => simp [p, hf0]
              have hraw_eq : ∀ b : Bool, applyStepRaw C (.parity f p) b =
                  elimConstGates (substXorVar (dropDeadGates (C.removeGate vIdx (.const b))
                    (sortDescUnique gs)) p f b) := by
                intro b; dsimp only [applyStepRaw]
                change (let findU := (List.range C.gates.length).find? predU; _) = _
                rw [hfind]; dsimp only; rw [List.getElem?_eq_getElem hu]; dsimp only
                simp only [gu, hlx_u_f, Bool.false_eq_true, ↓reduceIte]
                have hnl : ¬ C.varCount ≤ (C.gates[u]'hu).lhs := Nat.not_le_of_lt hl_lt
                have hmp : C.varCount ≤ (C.gates[u]'hu).rhs := hr_ge
                have hsub : (C.gates[u]'hu).rhs - C.varCount = vIdx := rfl
                simp only [hnl, Bool.false_eq_true, hmp, ↓reduceIte, hsub, hcone,
                  beq_self_eq_true, Bool.xor_self, Bool.xor_false]
              obtain ⟨hwf_l, hav_l, hbr_l, hsum_l⟩ := applyStep_b2_parity_pin hwf hred hnr hxn hu hvu hpre hand_u
                (Or.inr (by dsimp only [vIdx, gu] at hr_ge ⊢; omega)) hcone hp_mem hraw_eq
              exact ⟨.parity f p, hl_eq, hwf_l, hav_l, hbr_l, hsum_l⟩
            · by_cases hbr3 : deg2 gu.lhs = true
              · have h_vc : gu.lhs < C.varCount := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbr3).1
                have h_s2 : 2 ≤ (varConsumers C gu.lhs).length := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbr3).2
                have hl_eq : b2ShrinkLabel? C = some (.var gu.lhs) := by
                  dsimp only [b2ShrinkLabel?]; rw [hnot_empty]
                  change (match (List.range C.gates.length).find? predU with | none => _ | some u' => _) = _
                  rw [hfind]; dsimp only; rw [List.getElem?_eq_getElem hu]; dsimp only
                  simp only [gu, hlx_u_f, Bool.false_eq_true, ↓reduceIte]
                  rw [ite_eq_right (fun h => hbr1 h), ite_eq_right (fun h => hbr2 h), ite_eq_left hbr3]
                obtain ⟨hwf_l, hav_l, hbr_l, hsum_l⟩ := applyStep_b2_var_deg2 hwf hred hnr hu h_vc hpre_lx hand_u
                  (Or.inl rfl) h_s2
                exact ⟨.var gu.lhs, hl_eq, hwf_l, hav_l, hbr_l, hsum_l⟩
              · by_cases hbr4 : deg2 gu.rhs = true
                · have h_vc : gu.rhs < C.varCount := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbr4).1
                  have h_s2 : 2 ≤ (varConsumers C gu.rhs).length :=
                    of_decide_eq_true ((Bool.and_eq_true _ _).mp hbr4).2
                  have hl_eq : b2ShrinkLabel? C = some (.var gu.rhs) := by
                    dsimp only [b2ShrinkLabel?]; rw [hnot_empty]
                    change (match (List.range C.gates.length).find? predU with | none => _ | some u' => _) = _
                    rw [hfind]; dsimp only; rw [List.getElem?_eq_getElem hu]; dsimp only
                    simp only [gu, hlx_u_f, Bool.false_eq_true, ↓reduceIte]
                    rw [ite_eq_right (fun h => hbr1 h), ite_eq_right (fun h => hbr2 h),
                      ite_eq_right (fun h => hbr3 h), ite_eq_left hbr4]
                  obtain ⟨hwf_l, hav_l, hbr_l, hsum_l⟩ := applyStep_b2_var_deg2 hwf hred hnr hu h_vc hpre_lx hand_u
                    (Or.inr rfl) h_s2
                  exact ⟨.var gu.rhs, hl_eq, hwf_l, hav_l, hbr_l, hsum_l⟩
                · have hl_vc : gu.lhs < C.varCount := by
                    by_contra hnl; have hlg := Nat.le_of_not_lt hnl
                    have hnd2 : (!deg2 gu.rhs) = true := by simp [hbr4]
                    exact hbr1 (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hlg, hnd2⟩)
                  have hr_vc : gu.rhs < C.varCount := by
                    by_contra hnl; have hrg := Nat.le_of_not_lt hnl
                    have hnd2 : (!deg2 gu.lhs) = true := by simp [hbr3]
                    exact hbr2 (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hrg, hnd2⟩)
                  have hcons_l : (varConsumers C gu.lhs).length < 2 := by
                    by_contra hnl
                    exact hbr3 (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hl_vc, decide_eq_true (by omega)⟩)
                  have hcons_r : (varConsumers C gu.rhs).length < 2 := by
                    by_contra hnl
                    exact hbr4 (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr_vc, decide_eq_true (by omega)⟩)
                  have hl_eq : b2ShrinkLabel? C = some (.twig gu.op gu.lhs gu.rhs) := by
                    dsimp only [b2ShrinkLabel?]; rw [hnot_empty]
                    change (match (List.range C.gates.length).find? predU with | none => _ | some u' => _) = _
                    rw [hfind]; dsimp only; rw [List.getElem?_eq_getElem hu]; dsimp only
                    simp only [gu, hlx_u_f, Bool.false_eq_true, ↓reduceIte]
                    rw [ite_eq_right (fun h => hbr1 h), ite_eq_right (fun h => hbr2 h),
                      ite_eq_right (fun h => hbr3 h), ite_eq_right (fun h => hbr4 h)]
                  have hLR_u := opReadsLR_of_not_deg hnd_u
                  have hmem_l : gu.lhs ∈ activeVars C := mem_activeVars_iff.mpr
                    ⟨hl_vc, trueWireUses_pos_of_gate (List.getElem_mem hu) (Or.inl ⟨hLR_u.1, rfl⟩)⟩
                  have hmem_r : gu.rhs ∈ activeVars C := mem_activeVars_iff.mpr
                    ⟨hr_vc, trueWireUses_pos_of_gate (List.getElem_mem hu) (Or.inr ⟨hLR_u.2, rfl⟩)⟩
                  let branch_t (b : Bool) := applyStep_twig_at_spec hwf hred hnr hu hpre_lx hand_u
                    hl_vc hr_vc hcons_l hcons_r b
                  refine ⟨.twig gu.op gu.lhs gu.rhs, hl_eq, ⟨hand_u, hl_vc, hr_vc, hne_u⟩, fun i hi => ?_,
                    fun b => ?_, fun h4 => ?_⟩
                  · rcases List.mem_cons.mp hi with rfl | hi'
                    · exact hmem_l
                    · rw [List.mem_singleton.mp hi']; exact hmem_r
                  · obtain ⟨h1, h2, h3, h4', h5, _, h7, h8, h9, h10⟩ := branch_t b
                    dsimp only [branch_t, gu] at h1 h2 h3 h4' h5 h7 h8 h9 h10 ⊢
                    exact ⟨h1, h2, h3, h4', h5, fun i hi => ⟨(h7 i hi).1, fun hm => by
                      rcases List.mem_cons.mp hm with rfl | hm'
                      · exact (h7 _ hi).2.1 rfl
                      · exact (h7 _ hi).2.2 (List.mem_singleton.mp hm')⟩, h8, h9,
                      fun hgt4 => by have := h10 hgt4; omega⟩
                  · have hbf := (branch_t false).2.2.2.2.2.2.2.2.2 h4
                    have hbt' := (branch_t true).2.2.2.2.2.2.2.2.2 h4
                    dsimp only [branch_t, gu] at hbf hbt' ⊢; omega

end B2Shrinkage

end PNP.CK14GateElimShrinkCore
