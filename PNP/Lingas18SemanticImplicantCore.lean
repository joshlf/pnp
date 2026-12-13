/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lingas18NormCircuitTermCore

/-!
# Repaired Semantic Prime-Implicant Lemmas 5–6 & `1`-Irreducible Reduction (`Lingas18`, Section 4)

Module 2 of the strictly additive, zero-black-box formalization of Andrzej Lingas,
*"Small Normalized Boolean Circuits for Semi-disjoint Bilinear Forms Require Logarithmic
Conjunction-depth"* (*CCC 2018*, `10.4230/LIPIcs.CCC.2018.26`; *ECCC TR18-108*,
`https://eccc.weizmann.ac.il/report/2018/108/`; *Theoretical Computer Science* 2020,
`10.1016/j.tcs.2020.03.005`), built with **zero direct `import Mathlib.*`** dependencies and
delivering the mandatory `[Lingas18-E1, E3]` repairs:

1. **Monotonicity, Exact Agreement & Term-Set Preservation under `C[h ← 1]`:**
   - Proves `evalGate_replaceWithOne_ge`, `evalGate_replaceWithOne_of_true`,
     `termSet_replaceWithOne_sub`, `termSet_replaceWithOne_sup`, and
     `singleTermRep_preserved_replaceWithOne` on arbitrarily reconvergent normalized DAGs.
2. **`1`-Irreducible Circuit Reduction (`[Lingas18-E3]`):**
   - Formalizes `NormCircuit.OneIrreducible` across both AND-gates and OR-gates and proves finite
     termination `exists_oneIrreducible_reduction` preserving `ComputesForm`, `andGateCount ≤`,
     output literal bound `≤ k`, and every single-term represented prime implicant.
3. **Repaired Semantic `Lemma 5` (`[Lingas18-E1]`):**
   - Replaces syntactic single-variable terms in `T(h)` by semantic single-variable implicants
     `SemSingleVarImp C h z` (`z ≤ f_h`) and constructs the explicit injection
     `semSingleVarImpSet C h → t'.lits`, proving `(semSingleVarImpSet C h).card ≤ k`.
4. **Repaired Semantic `Lemma 6`, Walk-Down & Counting (`[Lingas18-E1, E3]`):**
   - Defines Lingas's exact `lingasSg C F g`, proves `(lingasSg C F g).card ≤ a_1 * b_2 + b_1 * a_2 ≤ k^2`
     (`lingas18_lemma6_semantic`), proves the walk-down lemma `lingas18_singleTermRep_exists_andGate`,
     and derives the AND-gate counting bound `lingas18_singleTermRep_card_le_andGates_mul_sq`
     (`|S| ≤ C.andGateCount * k^2`).
-/

set_option autoImplicit false

namespace PNP.Lingas18

/-! ## Section 1: Monotonicity, Agreement & Term Preservation under `replaceWithOne` -/

/-- Helper: reading gate `v` in `C.replaceWithOne h` yields `.const true` at `v = h` and
`C.gates[v]?` for `v ≠ h`. -/
theorem NormCircuit.replaceWithOne_getElem? {n l : Nat} (C : NormCircuit n l)
    {h v : Nat} (hh : h < C.gates.length) :
    (C.replaceWithOne h).gates[v]? =
      if h = v then some (.const true) else C.gates[v]? := by
  unfold NormCircuit.replaceWithOne
  by_cases hhv : h = v
  · subst hhv
    simp only [↓reduceIte]
    rw [List.getElem?_eq_getElem (by simpa using hh), List.getElem_set_self]
  · simp only [hhv, ↓reduceIte]
    by_cases hv : v < C.gates.length
    · rw [List.getElem?_eq_getElem (by simpa using hv), List.getElem?_eq_getElem hv,
        List.getElem_set_ne hhv]
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hv),
        List.getElem?_eq_none (Nat.le_of_not_lt hv)]

/-- Pointwise monotonicity above `h` on arbitrarily reconvergent normalized DAGs:
replacing any gate `h` by constant `1` can only raise gate evaluations (`false → true`). -/
theorem NormCircuit.evalGate_replaceWithOne_ge {n l : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed) {h : Nat} (hh : h < C.gates.length) (α : Fin n → Bool) :
    ∀ {v : Nat}, v < C.gates.length →
      C.evalGate α v = true → (C.replaceWithOne h).evalGate α v = true := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv htrue
      have hwf' := C.replaceWithOne_wellFormed hwf h
      by_cases hhv : h = v
      · subst hhv
        have hget' : (C.replaceWithOne h).gates[h]? = some (.const true) := by
          rw [C.replaceWithOne_getElem? hh]; simp
        exact (C.replaceWithOne h).evalGate_const hget'
      · have hget : C.gates[v]? = some C.gates[v] := List.getElem?_eq_getElem hv
        have hget' : (C.replaceWithOne h).gates[v]? = some C.gates[v] := by
          rw [C.replaceWithOne_getElem? hh, ite_eq_right_iff.mpr fun h => absurd h hhv, hget]
        have hlt := hwf.2 v hv
        cases hg : C.gates[v] with
        | const b =>
            rw [hg] at hget hget'
            rw [C.evalGate_const hget] at htrue
            rw [(C.replaceWithOne h).evalGate_const hget', htrue]
        | lit x pos =>
            rw [hg] at hget hget'
            rw [C.evalGate_lit hget] at htrue
            rw [(C.replaceWithOne h).evalGate_lit hget', htrue]
        | and a b =>
            rw [hg] at hget hget' hlt
            rw [C.evalGate_and hwf hget, Bool.and_eq_true] at htrue
            rw [(C.replaceWithOne h).evalGate_and hwf' hget', Bool.and_eq_true]
            exact ⟨ih a hlt.1 (Nat.lt_trans hlt.1 hv) htrue.1,
              ih b hlt.2 (Nat.lt_trans hlt.2 hv) htrue.2⟩
        | or a b =>
            rw [hg] at hget hget' hlt
            rw [C.evalGate_or hwf hget, Bool.or_eq_true] at htrue
            rw [(C.replaceWithOne h).evalGate_or hwf' hget', Bool.or_eq_true]
            rcases htrue with ha | hb
            · exact Or.inl (ih a hlt.1 (Nat.lt_trans hlt.1 hv) ha)
            · exact Or.inr (ih b hlt.2 (Nat.lt_trans hlt.2 hv) hb)

/-- Exact semantic agreement on arbitrarily reconvergent DAGs: whenever gate `h` already evaluates
to `true` under `α`, every gate in `C.replaceWithOne h` evaluates identically to `C`. -/
theorem NormCircuit.evalGate_replaceWithOne_of_true {n l : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed) {h : Nat} (hh : h < C.gates.length) {α : Fin n → Bool}
    (hht : C.evalGate α h = true) :
    ∀ {v : Nat}, v < C.gates.length →
      (C.replaceWithOne h).evalGate α v = C.evalGate α v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv
      have hwf' := C.replaceWithOne_wellFormed hwf h
      by_cases hhv : h = v
      · subst hhv
        have hget' : (C.replaceWithOne h).gates[h]? = some (.const true) := by
          rw [C.replaceWithOne_getElem? hh]; simp
        rw [(C.replaceWithOne h).evalGate_const hget', hht]
      · have hget : C.gates[v]? = some C.gates[v] := List.getElem?_eq_getElem hv
        have hget' : (C.replaceWithOne h).gates[v]? = some C.gates[v] := by
          rw [C.replaceWithOne_getElem? hh, ite_eq_right_iff.mpr fun h => absurd h hhv, hget]
        have hlt := hwf.2 v hv
        cases hg : C.gates[v] with
        | const b =>
            rw [hg] at hget hget'
            rw [(C.replaceWithOne h).evalGate_const hget', C.evalGate_const hget]
        | lit x pos =>
            rw [hg] at hget hget'
            rw [(C.replaceWithOne h).evalGate_lit hget', C.evalGate_lit hget]
        | and a b =>
            rw [hg] at hget hget' hlt
            rw [(C.replaceWithOne h).evalGate_and hwf' hget', C.evalGate_and hwf hget,
              ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]
        | or a b =>
            rw [hg] at hget hget' hlt
            rw [(C.replaceWithOne h).evalGate_or hwf' hget', C.evalGate_or hwf hget,
              ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]

/-- Upper inclusion of syntactic term sets under `C[h ← 1]`: every term `t' ∈ T_{C'}(v)` has its
literal set contained in some original term `t ∈ T_C(v)` (handling reconvergent DAGs). -/
theorem NormCircuit.termSet_replaceWithOne_sub {n l : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed) {h : Nat} (hh : h < C.gates.length) :
    ∀ {v : Nat}, v < C.gates.length →
      ∀ t' ∈ (C.replaceWithOne h).termSet v, ∃ t ∈ C.termSet v, t'.lits ⊆ t.lits := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv t' ht'
      have hwf' := C.replaceWithOne_wellFormed hwf h
      by_cases hhv : h = v
      · subst hhv
        have hget' : (C.replaceWithOne h).gates[h]? = some (.const true) := by
          rw [C.replaceWithOne_getElem? hh]; simp
        rw [(C.replaceWithOne h).termSet_const_true hget', Finset.mem_singleton] at ht'
        subst ht'
        obtain ⟨t, ht⟩ := C.termSet_nonempty hwf hh
        exact ⟨t, ht, by simp [Term.one]⟩
      · have hget : C.gates[v]? = some C.gates[v] := List.getElem?_eq_getElem hv
        have hget' : (C.replaceWithOne h).gates[v]? = some C.gates[v] := by
          rw [C.replaceWithOne_getElem? hh, ite_eq_right_iff.mpr fun h => absurd h hhv, hget]
        have hlt := hwf.2 v hv
        cases hg : C.gates[v] with
        | const b =>
            rw [hg] at hget hget'
            cases b
            · rw [(C.replaceWithOne h).termSet_const_false hget'] at ht'
              rw [C.termSet_const_false hget]
              exact ⟨t', ht', Finset.Subset.refl _⟩
            · rw [(C.replaceWithOne h).termSet_const_true hget'] at ht'
              rw [C.termSet_const_true hget]
              exact ⟨t', ht', Finset.Subset.refl _⟩
        | lit x pos =>
            rw [hg] at hget hget'
            rw [(C.replaceWithOne h).termSet_lit hget'] at ht'
            rw [C.termSet_lit hget]
            exact ⟨t', ht', Finset.Subset.refl _⟩
        | and a b =>
            rw [hg] at hget hget' hlt
            rw [(C.replaceWithOne h).termSet_and hwf' hget'] at ht'
            rw [C.termSet_and hwf hget]
            obtain ⟨t₁', ht₁', ht_img⟩ := Finset.mem_biUnion.mp ht'
            obtain ⟨t₂', ht₂', rfl⟩ := Finset.mem_image.mp ht_img
            obtain ⟨t₁, ht₁, hsub₁⟩ := ih a hlt.1 (Nat.lt_trans hlt.1 hv) t₁' ht₁'
            obtain ⟨t₂, ht₂, hsub₂⟩ := ih b hlt.2 (Nat.lt_trans hlt.2 hv) t₂' ht₂'
            exact ⟨t₁.mul t₂, Finset.mem_biUnion.mpr ⟨t₁, ht₁, Finset.mem_image.mpr ⟨t₂, ht₂, rfl⟩⟩,
              Finset.union_subset_union hsub₁ hsub₂⟩
        | or a b =>
            rw [hg] at hget hget' hlt
            rw [(C.replaceWithOne h).termSet_or hwf' hget'] at ht'
            rw [C.termSet_or hwf hget]
            rcases Finset.mem_union.mp ht' with ha | hb
            · obtain ⟨t, ht, hsub⟩ := ih a hlt.1 (Nat.lt_trans hlt.1 hv) t' ha
              exact ⟨t, Finset.mem_union_left _ ht, hsub⟩
            · obtain ⟨t, ht, hsub⟩ := ih b hlt.2 (Nat.lt_trans hlt.2 hv) t' hb
              exact ⟨t, Finset.mem_union_right _ ht, hsub⟩

/-- Lower shadow of syntactic term sets under `C[h ← 1]`: every original term `t ∈ T_C(v)` yields
a term `t' ∈ T_{C'}(v)` with `t'.lits ⊆ t.lits` and `t.hasZero = false → t'.hasZero = false`. -/
theorem NormCircuit.termSet_replaceWithOne_sup {n l : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed) {h : Nat} (hh : h < C.gates.length) :
    ∀ {v : Nat}, v < C.gates.length →
      ∀ t ∈ C.termSet v, ∃ t' ∈ (C.replaceWithOne h).termSet v,
        t'.lits ⊆ t.lits ∧ (t.hasZero = false → t'.hasZero = false) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv t ht
      have hwf' := C.replaceWithOne_wellFormed hwf h
      by_cases hhv : h = v
      · subst hhv
        have hget' : (C.replaceWithOne h).gates[h]? = some (.const true) := by
          rw [C.replaceWithOne_getElem? hh]; simp
        rw [(C.replaceWithOne h).termSet_const_true hget']
        exact ⟨Term.one n, Finset.mem_singleton_self _, by simp [Term.one], fun _ => rfl⟩
      · have hget : C.gates[v]? = some C.gates[v] := List.getElem?_eq_getElem hv
        have hget' : (C.replaceWithOne h).gates[v]? = some C.gates[v] := by
          rw [C.replaceWithOne_getElem? hh, ite_eq_right_iff.mpr fun h => absurd h hhv, hget]
        have hlt := hwf.2 v hv
        cases hg : C.gates[v] with
        | const b =>
            rw [hg] at hget hget'
            cases b
            · rw [C.termSet_const_false hget] at ht
              rw [(C.replaceWithOne h).termSet_const_false hget']
              exact ⟨t, ht, Finset.Subset.refl _, fun hz => hz⟩
            · rw [C.termSet_const_true hget] at ht
              rw [(C.replaceWithOne h).termSet_const_true hget']
              exact ⟨t, ht, Finset.Subset.refl _, fun hz => hz⟩
        | lit x pos =>
            rw [hg] at hget hget'
            rw [C.termSet_lit hget] at ht
            rw [(C.replaceWithOne h).termSet_lit hget']
            exact ⟨t, ht, Finset.Subset.refl _, fun hz => hz⟩
        | and a b =>
            rw [hg] at hget hget' hlt
            rw [C.termSet_and hwf hget] at ht
            rw [(C.replaceWithOne h).termSet_and hwf' hget']
            obtain ⟨t₁, ht₁, ht_img⟩ := Finset.mem_biUnion.mp ht
            obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp ht_img
            obtain ⟨t₁', ht₁', hsub₁, hz₁⟩ := ih a hlt.1 (Nat.lt_trans hlt.1 hv) t₁ ht₁
            obtain ⟨t₂', ht₂', hsub₂, hz₂⟩ := ih b hlt.2 (Nat.lt_trans hlt.2 hv) t₂ ht₂
            refine ⟨t₁'.mul t₂',
              Finset.mem_biUnion.mpr ⟨t₁', ht₁', Finset.mem_image.mpr ⟨t₂', ht₂', rfl⟩⟩,
              Finset.union_subset_union hsub₁ hsub₂, ?_⟩
            intro hz
            simp only [Term.mul, Bool.or_eq_false_iff] at hz ⊢
            exact ⟨hz₁ hz.1, hz₂ hz.2⟩
        | or a b =>
            rw [hg] at hget hget' hlt
            rw [C.termSet_or hwf hget] at ht
            rw [(C.replaceWithOne h).termSet_or hwf' hget']
            rcases Finset.mem_union.mp ht with ha | hb
            · obtain ⟨t', ht', hsub, hz⟩ := ih a hlt.1 (Nat.lt_trans hlt.1 hv) t ha
              exact ⟨t', Finset.mem_union_left _ ht', hsub, hz⟩
            · obtain ⟨t', ht', hsub, hz⟩ := ih b hlt.2 (Nat.lt_trans hlt.2 hv) t hb
              exact ⟨t', Finset.mem_union_right _ ht', hsub, hz⟩

/-- Output-term literal bound `≤ k` is preserved under `C[h ← 1]`. -/
theorem NormCircuit.outTerm_lits_card_le_replaceWithOne {n l k : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed) {h : Nat} (hh : h < C.gates.length)
    (hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k) :
    ∀ o : Fin l, ∀ t' ∈ (C.replaceWithOne h).termSet ((C.replaceWithOne h).outGate o),
      t'.lits.card ≤ k := by
  intro o t' ht'
  change t' ∈ (C.replaceWithOne h).termSet (C.outGate o) at ht'
  obtain ⟨t, ht, hsub⟩ := C.termSet_replaceWithOne_sub hwf hh (hwf.1 o) t' ht'
  exact le_trans (Finset.card_le_card hsub) (hk o t ht)

/-- Single-term output representation of every bilinear prime implicant `(i, j) ∈ F.pairs o` is
preserved whenever `C[h ← 1]` still computes `F`. -/
theorem NormCircuit.singleTermRep_preserved_replaceWithOne {nx ny l : Nat}
    {C : NormCircuit (nx + ny) l} (hwf : C.WellFormed) {F : BilinearForm nx ny l}
    {h : Nat} (hh : h < C.gates.length) (hc' : (C.replaceWithOne h).ComputesForm F)
    (o : Fin l) {i : Fin nx} {j : Fin ny}
    (hrep : SingleTermRep C (C.outGate o) i j) :
    SingleTermRep (C.replaceWithOne h) ((C.replaceWithOne h).outGate o) i j := by
  have hwf' := C.replaceWithOne_wellFormed hwf h
  obtain ⟨t', ht'_mem, hsub, hz'⟩ :=
    C.termSet_replaceWithOne_sup hwf hh (hwf.1 o) _ hrep
  have hnot0 : t'.hasZero = false := hz' rfl
  have hti : Lit.mkPos (xVar i) ∈ t'.lits := by
    by_contra hnot
    let αy : Fin (nx + ny) → Bool := fun v => decide (v = yVar j)
    have ht_true : t'.eval αy = true := by
      rw [Term.eval_eq_true_iff]
      refine ⟨hnot0, fun ℓ hℓ => ?_⟩
      have hℓ' := hsub hℓ
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton] at hℓ'
      rcases hℓ' with rfl | rfl
      · exact False.elim (hnot hℓ)
      · simp [Lit.eval_mkPos, αy]
    have hout_true : (C.replaceWithOne h).evalOut o αy = true :=
      ((C.replaceWithOne h).evalGate_eq_exists_termSet hwf' αy (hwf'.1 o)).mpr
        ⟨t', ht'_mem, ht_true⟩
    rw [hc' o αy] at hout_true
    unfold BilinearForm.eval at hout_true
    obtain ⟨p, _, hx, _⟩ := of_decide_eq_true hout_true
    exact xVar_ne_yVar p.1 j (of_decide_eq_true hx)
  have htj : Lit.mkPos (yVar j) ∈ t'.lits := by
    by_contra hnot
    let αx : Fin (nx + ny) → Bool := fun v => decide (v = xVar i)
    have ht_true : t'.eval αx = true := by
      rw [Term.eval_eq_true_iff]
      refine ⟨hnot0, fun ℓ hℓ => ?_⟩
      have hℓ' := hsub hℓ
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton] at hℓ'
      rcases hℓ' with rfl | rfl
      · simp [Lit.eval_mkPos, αx]
      · exact False.elim (hnot hℓ)
    have hout_true : (C.replaceWithOne h).evalOut o αx = true :=
      ((C.replaceWithOne h).evalGate_eq_exists_termSet hwf' αx (hwf'.1 o)).mpr
        ⟨t', ht'_mem, ht_true⟩
    rw [hc' o αx] at hout_true
    unfold BilinearForm.eval at hout_true
    obtain ⟨p, _, _, hy⟩ := of_decide_eq_true hout_true
    exact xVar_ne_yVar i p.2 (of_decide_eq_true hy).symm
  have ht'_eq : t' = ⟨false, ({xVar i, yVar j} : Finset (Fin (nx + ny))).image Lit.mkPos⟩ := by
    ext1
    · exact hnot0
    · apply Finset.Subset.antisymm hsub
      intro ℓ hℓ
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl
      · exact hti
      · exact htj
  rw [ht'_eq] at ht'_mem
  exact ht'_mem

/-! ## Section 2: `1`-Irreducible Reduction Across Both AND- and OR-Gates (`[Lingas18-E3]`) -/

/-- A normalized circuit `C` computing bilinear form `F` is **`1`-irreducible** (`[Lingas18-E3]`)
iff no non-input gate (neither AND-gate nor OR-gate) can be replaced by constant `1` without
changing the bilinear form `F`. -/
def NormCircuit.OneIrreducible {nx ny l : Nat} (C : NormCircuit (nx + ny) l)
    (F : BilinearForm nx ny l) : Prop :=
  ∀ (h : Nat) (hh : h < C.gates.length),
    (C.gates[h]'hh).isNonInput = true →
    ¬ (C.replaceWithOne h).ComputesForm F

/-- **Finite `1`-Irreducible Reduction (Theorem 7 preprocessing, `[Lingas18-E3]`):**
Starting from any well-formed normalized circuit `C` computing `F` with output terms of at most
`k` literals, iterating `replaceWithOne` terminates in a `1`-irreducible normalized circuit `C''`
computing `F` with `C''.andGateCount ≤ C.andGateCount`, output terms of at most `k` literals,
and `singleTermOutputPairs C F ⊆ singleTermOutputPairs C'' F`. -/
theorem exists_oneIrreducible_reduction {nx ny l k : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hc : C.ComputesForm F)
    (hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k) :
    ∃ C'' : NormCircuit (nx + ny) l,
      C''.WellFormed ∧
      C''.ComputesForm F ∧
      C''.OneIrreducible F ∧
      C''.andGateCount ≤ C.andGateCount ∧
      (∀ o : Fin l, ∀ t ∈ C''.termSet (C''.outGate o), t.lits.card ≤ k) ∧
      singleTermOutputPairs C F ⊆ singleTermOutputPairs C'' F := by
  suffices hgen : ∀ (m : Nat) (C₀ : NormCircuit (nx + ny) l),
      C₀.nonInputSize = m →
      C₀.WellFormed →
      C₀.ComputesForm F →
      (∀ o : Fin l, ∀ t ∈ C₀.termSet (C₀.outGate o), t.lits.card ≤ k) →
      ∃ C'' : NormCircuit (nx + ny) l,
        C''.WellFormed ∧
        C''.ComputesForm F ∧
        C''.OneIrreducible F ∧
        C''.andGateCount ≤ C₀.andGateCount ∧
        (∀ o : Fin l, ∀ t ∈ C''.termSet (C''.outGate o), t.lits.card ≤ k) ∧
        singleTermOutputPairs C₀ F ⊆ singleTermOutputPairs C'' F by
    exact hgen C.nonInputSize C rfl hwf hc hk
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro C₀ hm hwf₀ hc₀ hk₀
      by_cases hirr : C₀.OneIrreducible F
      · exact ⟨C₀, hwf₀, hc₀, hirr, le_refl _, hk₀, Finset.Subset.refl _⟩
      · unfold NormCircuit.OneIrreducible at hirr
        push Not at hirr
        obtain ⟨h, hh, hni, hc₁⟩ := hirr
        let C₁ := C₀.replaceWithOne h
        have hlt : C₁.nonInputSize < m := by
          rw [← hm]; exact C₀.replaceWithOne_nonInputSize_lt hh hni
        have hwf₁ : C₁.WellFormed := C₀.replaceWithOne_wellFormed hwf₀ h
        have hk₁ : ∀ o : Fin l, ∀ t ∈ C₁.termSet (C₁.outGate o), t.lits.card ≤ k :=
          C₀.outTerm_lits_card_le_replaceWithOne hwf₀ hh hk₀
        obtain ⟨C'', hwf'', hc'', hirr'', hand'', hk'', hsub''⟩ :=
          ih C₁.nonInputSize hlt C₁ rfl hwf₁ hc₁ hk₁
        have hsub01 : singleTermOutputPairs C₀ F ⊆ singleTermOutputPairs C₁ F := by
          intro x hx
          obtain ⟨hxF, hrep⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr
            ⟨hxF, C₀.singleTermRep_preserved_replaceWithOne hwf₀ hh hc₁ x.1 hrep⟩
        exact ⟨C'', hwf'', hc'', hirr'',
          le_trans hand'' (C₀.replaceWithOne_andGateCount_le h),
          hk'', Finset.Subset.trans hsub01 hsub''⟩

/-! ## Section 3: Repaired Semantic `Lemma 5` (`[Lingas18-E1]`) -/

/-- Variable `z` is a **semantic single-variable implicant** of gate `v` in `C` (`z ≤ f_v`)
iff `C.evalGate α v = true` for every assignment `α` with `α z = true`. -/
def SemSingleVarImp {n l : Nat} (C : NormCircuit n l) (v : Nat) (z : Fin n) : Prop :=
  ∀ α : Fin n → Bool, α z = true → C.evalGate α v = true

/-- Finite set `H(v)` of all semantic single-variable positive implicants of gate `v`. -/
noncomputable def semSingleVarImpSet {n l : Nat} (C : NormCircuit n l) (v : Nat) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun z => SemSingleVarImp C v z

/-- Membership characterization of `semSingleVarImpSet`. -/
theorem mem_semSingleVarImpSet {n l : Nat} (C : NormCircuit n l) (v : Nat) (z : Fin n) :
    z ∈ semSingleVarImpSet C v ↔ SemSingleVarImp C v z := by
  classical
  simp [semSingleVarImpSet]

/-- **Repaired Semantic `Lemma 5` (Lingas '18, Section 4, `[Lingas18-E1]`):**
Let `C` be a well-formed normalized Boolean circuit computing a semi-disjoint bilinear form `F`
whose output terms each contain at most `k` distinct literals. For any gate `h < C.gates.length`,
either `h` can be replaced by Boolean constant `1` without changing `F`, OR:
1. There exists an output `o` and a witness term `t' ∈ T_{C[h ← 1]}(o)` with `t'.lits.card ≤ k`
   that is NOT an implicant of `F.eval o`, yet `z ∧ t'` IS an implicant of `F.eval o` for every
   semantic single-variable implicant `z ∈ H(h)` (holding on arbitrarily reconvergent DAGs!).
2. Consequently, there is an explicit injection `H(h) → t'.lits`, yielding
   **`(semSingleVarImpSet C h).card ≤ k`**. -/
theorem lingas18_lemma5_semantic {nx ny l k : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hsd : F.IsSemiDisjoint)
    (hc : C.ComputesForm F)
    (hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k)
    {h : Nat} (hh : h < C.gates.length)
    (hno1 : ¬ (C.replaceWithOne h).ComputesForm F) :
    (∃ o : Fin l, ∃ t' ∈ (C.replaceWithOne h).termSet (C.outGate o),
      t'.lits.card ≤ k ∧
      (∃ α : Fin (nx + ny) → Bool, t'.eval α = true ∧ F.eval o α = false) ∧
      (∀ z ∈ semSingleVarImpSet C h, ∀ β : Fin (nx + ny) → Bool,
        β z = true → t'.eval β = true → F.eval o β = true)) ∧
    (semSingleVarImpSet C h).card ≤ k := by
  classical
  have hwf' := C.replaceWithOne_wellFormed hwf h
  unfold NormCircuit.ComputesForm at hno1
  push Not at hno1
  obtain ⟨o, α, hne⟩ := hno1
  have hf_false : F.eval o α = false := by
    cases hfa : F.eval o α with
    | false => rfl
    | true =>
        have hc_true : C.evalGate α (C.outGate o) = true := by
          change C.evalOut o α = true; rw [hc o α, hfa]
        have hc'_true : (C.replaceWithOne h).evalOut o α = true :=
          C.evalGate_replaceWithOne_ge hwf hh α (hwf.1 o) hc_true
        exact False.elim (hne (by rw [hc'_true, hfa]))
  have hc'_true : (C.replaceWithOne h).evalOut o α = true := by
    cases hc' : (C.replaceWithOne h).evalOut o α with
    | true => rfl
    | false => exact False.elim (hne (by rw [hc', hf_false]))
  obtain ⟨t', ht'_mem, ht'_ev⟩ :=
    ((C.replaceWithOne h).evalGate_eq_exists_termSet hwf' α (hwf'.1 o)).mp hc'_true
  have ht'_k : t'.lits.card ≤ k :=
    C.outTerm_lits_card_le_replaceWithOne hwf hh hk o t' ht'_mem
  have himp : ∀ z ∈ semSingleVarImpSet C h, ∀ β : Fin (nx + ny) → Bool,
      β z = true → t'.eval β = true → F.eval o β = true := by
    intro z hz β hβz ht'β
    have hz_imp : SemSingleVarImp C h z := (mem_semSingleVarImpSet C h z).mp hz
    have hh_true : C.evalGate β h = true := hz_imp β hβz
    have hc'_β : (C.replaceWithOne h).evalGate β (C.outGate o) = true :=
      ((C.replaceWithOne h).evalGate_eq_exists_termSet hwf' β (hwf'.1 o)).mpr
        ⟨t', ht'_mem, ht'β⟩
    rw [C.evalGate_replaceWithOne_of_true hwf hh hh_true (hwf.1 o)] at hc'_β
    have hco := hc o β
    unfold NormCircuit.evalOut at hco
    rw [← hco]; exact hc'_β
  -- Construct the explicit injection `φ : H(h) → t'.lits`.
  obtain ⟨hnot0, hall_α⟩ := Term.eval_eq_true_iff.mp ht'_ev
  have hmate_or_neg : ∀ z ∈ semSingleVarImpSet C h,
      Lit.mkNeg z ∈ t'.lits ∨
      ∃ w : Fin (nx + ny), Lit.mkPos w ∈ t'.lits ∧
        ((∃ (i : Fin nx) (j : Fin ny), z = xVar i ∧ w = yVar j ∧ (i, j) ∈ F.pairs o) ∨
         (∃ (i : Fin nx) (j : Fin ny), z = yVar j ∧ w = xVar i ∧ (i, j) ∈ F.pairs o)) := by
    intro z hz
    by_cases hneg : Lit.mkNeg z ∈ t'.lits
    · exact Or.inl hneg
    · right
      let β₀ : Fin (nx + ny) → Bool := fun v => decide (Lit.mkPos v ∈ t'.lits ∨ v = z)
      have ht'β₀ : t'.eval β₀ = true := by
        rw [Term.eval_eq_true_iff]
        refine ⟨hnot0, fun ℓ hℓ => ?_⟩
        rcases ℓ with ⟨v, pos⟩
        cases pos
        · simp only [Lit.eval, β₀, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
            decide_eq_false_iff_not, not_or]
          refine ⟨?_, ?_⟩
          · intro hp
            have h1 := hall_α (Lit.mkPos v) hp
            have h2 := hall_α (Lit.mkNeg v) hℓ
            simp [Lit.eval_mkPos, Lit.eval_mkNeg] at h1 h2
            rw [h1] at h2; exact Bool.noConfusion h2
          · intro hvz; subst hvz; exact hneg hℓ
        · simp only [Lit.eval, β₀, ↓reduceIte, decide_eq_true_eq]
          exact Or.inl hℓ
      have hβ₀z : β₀ z = true := decide_eq_true (Or.inr rfl)
      have hfo : F.eval o β₀ = true := himp z hz β₀ hβ₀z ht'β₀
      unfold BilinearForm.eval at hfo
      obtain ⟨⟨i, j⟩, hij, hxi, hyj⟩ := of_decide_eq_true hfo
      have hxi' : Lit.mkPos (xVar i) ∈ t'.lits ∨ xVar i = z := of_decide_eq_true hxi
      have hyj' : Lit.mkPos (yVar j) ∈ t'.lits ∨ yVar j = z := of_decide_eq_true hyj
      have hnotboth : ¬ (Lit.mkPos (xVar i) ∈ t'.lits ∧ Lit.mkPos (yVar j) ∈ t'.lits) := by
        rintro ⟨hpi, hpj⟩
        have hαi : α (xVar i) = true := hall_α (Lit.mkPos (xVar i)) hpi
        have hαj : α (yVar j) = true := hall_α (Lit.mkPos (yVar j)) hpj
        have hfa : F.eval o α = true := decide_eq_true ⟨(i, j), hij, hαi, hαj⟩
        rw [hf_false] at hfa; exact Bool.noConfusion hfa
      rcases hxi' with hpi | hzi
      · rcases hyj' with hpj | hzj
        · exact False.elim (hnotboth ⟨hpi, hpj⟩)
        · exact ⟨xVar i, hpi, Or.inr ⟨i, j, hzj.symm, rfl, hij⟩⟩
      · rcases hyj' with hpj | hzj
        · exact ⟨yVar j, hpj, Or.inl ⟨i, j, hzi.symm, rfl, hij⟩⟩
        · exact False.elim (xVar_ne_yVar i j (hzi.trans hzj.symm))
  let φ : Fin (nx + ny) → Lit (nx + ny) := fun z =>
    if hz : z ∈ semSingleVarImpSet C h then
      if hneg : Lit.mkNeg z ∈ t'.lits then Lit.mkNeg z
      else Lit.mkPos ((hmate_or_neg z hz).resolve_left hneg).choose
    else Lit.mkNeg z
  have hcard_le : (semSingleVarImpSet C h).card ≤ t'.lits.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro z hz
      have hz' : z ∈ semSingleVarImpSet C h := hz
      change φ z ∈ t'.lits
      by_cases hneg : Lit.mkNeg z ∈ t'.lits
      · simp only [φ, hz', hneg, ↓reduceDIte]
      · simp only [φ, hz', hneg, ↓reduceDIte]
        exact ((hmate_or_neg z hz').resolve_left hneg).choose_spec.1
    · intro z₁ hz₁ z₂ hz₂ heq
      have hz₁' : z₁ ∈ semSingleVarImpSet C h := hz₁
      have hz₂' : z₂ ∈ semSingleVarImpSet C h := hz₂
      by_cases hneg₁ : Lit.mkNeg z₁ ∈ t'.lits <;> by_cases hneg₂ : Lit.mkNeg z₂ ∈ t'.lits
      · simp only [φ, hz₁', hz₂', hneg₁, hneg₂, ↓reduceDIte] at heq
        exact congrArg Lit.var heq
      · simp only [φ, hz₁', hz₂', hneg₁, hneg₂, ↓reduceDIte] at heq
        exact False.elim (Bool.noConfusion (congrArg Lit.pos heq))
      · simp only [φ, hz₁', hz₂', hneg₁, hneg₂, ↓reduceDIte] at heq
        exact False.elim (Bool.noConfusion (congrArg Lit.pos heq))
      · simp only [φ, hz₁', hz₂', hneg₁, hneg₂, ↓reduceDIte] at heq
        have hw : ((hmate_or_neg z₁ hz₁').resolve_left hneg₁).choose =
            ((hmate_or_neg z₂ hz₂').resolve_left hneg₂).choose := congrArg Lit.var heq
        have hs₁ := ((hmate_or_neg z₁ hz₁').resolve_left hneg₁).choose_spec.2
        have hs₂ := ((hmate_or_neg z₂ hz₂').resolve_left hneg₂).choose_spec.2
        rw [hw] at hs₁
        rcases hs₁ with ⟨i₁, j₁, hz₁_eq, hw₁, hp₁⟩ | ⟨i₁, j₁, hz₁_eq, hw₁, hp₁⟩
        · rcases hs₂ with ⟨i₂, j₂, hz₂_eq, hw₂, hp₂⟩ | ⟨i₂, j₂, hz₂_eq, hw₂, hp₂⟩
          · have hj : j₁ = j₂ := yVar_injective (hw₁.symm.trans hw₂)
            subst hj
            have hi : i₁ = i₂ := hsd.2.1 o i₁ i₂ j₁ hp₁ hp₂
            rw [hz₁_eq, hz₂_eq, hi]
          · exact False.elim (xVar_ne_yVar i₂ j₁ (hw₂.symm.trans hw₁))
        · rcases hs₂ with ⟨i₂, j₂, hz₂_eq, hw₂, hp₂⟩ | ⟨i₂, j₂, hz₂_eq, hw₂, hp₂⟩
          · exact False.elim (xVar_ne_yVar i₁ j₂ (hw₁.symm.trans hw₂))
          · have hi : i₁ = i₂ := xVar_injective (hw₁.symm.trans hw₂)
            subst hi
            have hj : j₁ = j₂ := hsd.1 o i₁ j₁ j₂ hp₁ hp₂
            rw [hz₁_eq, hz₂_eq, hj]
  exact ⟨⟨o, t', ht'_mem, ht'_k, ⟨α, ht'_ev, hf_false⟩, himp⟩, le_trans hcard_le ht'_k⟩

/-- Under `OneIrreducible C F` and `1 ≤ k`, EVERY gate `h < C.gates.length` other than `.const true`
has at most `k` semantic single-variable implicants. -/
theorem semSingleVarImpSet_card_le_of_ne_const_true {nx ny l k : Nat}
    {C : NormCircuit (nx + ny) l} (hwf : C.WellFormed)
    {F : BilinearForm nx ny l} (hsd : F.IsSemiDisjoint) (hc : C.ComputesForm F)
    (hirr : C.OneIrreducible F)
    (hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k)
    (hk1 : 1 ≤ k) {h : Nat} (hh : h < C.gates.length)
    (hnot1 : C.gates[h]'hh ≠ .const true) :
    (semSingleVarImpSet C h).card ≤ k := by
  have hget : C.gates[h]? = some (C.gates[h]'hh) := List.getElem?_eq_getElem hh
  cases hg : C.gates[h]'hh with
  | const b =>
      cases b with
      | true => exact False.elim (hnot1 hg)
      | false =>
          rw [hg] at hget
          have hempty : semSingleVarImpSet C h = ∅ := by
            ext z
            simp only [mem_semSingleVarImpSet, Finset.notMem_empty, iff_false]
            intro himp
            have ht := himp (fun _ => true) rfl
            rw [C.evalGate_const hget] at ht
            exact Bool.noConfusion ht
          rw [hempty]; simp
  | lit x pos =>
      rw [hg] at hget
      cases pos with
      | false =>
          have hempty : semSingleVarImpSet C h = ∅ := by
            ext z
            simp only [mem_semSingleVarImpSet, Finset.notMem_empty, iff_false]
            intro himp
            have ht := himp (fun _ => true) rfl
            rw [C.evalGate_lit hget] at ht
            simp [Lit.eval] at ht
          rw [hempty]; simp
      | true =>
          have hsub : semSingleVarImpSet C h ⊆ {x} := by
            intro z hz
            have himp := (mem_semSingleVarImpSet C h z).mp hz
            have ht := himp (fun v => decide (v = z)) (decide_eq_true rfl)
            rw [C.evalGate_lit hget] at ht
            simp only [Lit.eval, ↓reduceIte, decide_eq_true_eq] at ht
            exact Finset.mem_singleton.mpr ht.symm
          exact le_trans (Finset.card_le_card hsub) (by simpa using hk1)
  | and a b =>
      have hni : (C.gates[h]'hh).isNonInput = true := by rw [hg]; rfl
      exact (lingas18_lemma5_semantic hwf hsd hc hk hh (hirr h hh hni)).2
  | or a b =>
      have hni : (C.gates[h]'hh).isNonInput = true := by rw [hg]; rfl
      exact (lingas18_lemma5_semantic hwf hsd hc hk hh (hirr h hh hni)).2

/-! ## Section 4: Repaired Semantic `Lemma 6`, Walk-Down & AND-Gate Counting -/

/-- Bilinear monomial `x_i ∧ y_j` is a semantic implicant of Boolean function `f`. -/
def ImplicantPair {nx ny : Nat} (f : (Fin (nx + ny) → Bool) → Bool)
    (i : Fin nx) (j : Fin ny) : Prop :=
  ∀ α : Fin (nx + ny) → Bool, α (xVar i) = true → α (yVar j) = true → f α = true

/-- Bilinear monomial `x_i ∧ y_j` is a **prime implicant** of Boolean function `f`:
it implies `f`, while neither `x_i` nor `y_j` alone implies `f` (which also rules out `f ≡ 1`). -/
def PrimeImplicantPair {nx ny : Nat} (f : (Fin (nx + ny) → Bool) → Bool)
    (i : Fin nx) (j : Fin ny) : Prop :=
  ImplicantPair f i j ∧
  (¬ ∀ α : Fin (nx + ny) → Bool, α (xVar i) = true → f α = true) ∧
  (¬ ∀ α : Fin (nx + ny) → Bool, α (yVar j) = true → f α = true)

/-- Every `(i, j) ∈ F.pairs o` is a `PrimeImplicantPair` of `F.eval o`. -/
theorem bilinearForm_primeImplicantPair {nx ny l : Nat} (F : BilinearForm nx ny l)
    (o : Fin l) {i : Fin nx} {j : Fin ny} (hp : (i, j) ∈ F.pairs o) :
    PrimeImplicantPair (F.eval o) i j := by
  refine ⟨fun α hxi hyj => decide_eq_true ⟨(i, j), hp, hxi, hyj⟩, ?_, ?_⟩
  · intro h
    have ht := h (fun v => decide (v = xVar i)) (decide_eq_true rfl)
    obtain ⟨p, _, _, hy⟩ := of_decide_eq_true ht
    exact xVar_ne_yVar i p.2 (of_decide_eq_true hy).symm
  · intro h
    have ht := h (fun v => decide (v = yVar j)) (decide_eq_true rfl)
    obtain ⟨p, _, hx, _⟩ := of_decide_eq_true ht
    exact xVar_ne_yVar p.1 j (of_decide_eq_true hx)

/-- Directed reachability from gate `u` to gate `v` in normalized circuit `C`. -/
inductive GateReaches {n l : Nat} (C : NormCircuit n l) : Nat → Nat → Prop where
  | refl (v : Nat) : GateReaches C v v
  | stepAndL {u v a b : Nat} (hg : C.gates[v]? = some (.and a b)) (hr : GateReaches C u a) :
      GateReaches C u v
  | stepAndR {u v a b : Nat} (hg : C.gates[v]? = some (.and a b)) (hr : GateReaches C u b) :
      GateReaches C u v
  | stepOrL {u v a b : Nat} (hg : C.gates[v]? = some (.or a b)) (hr : GateReaches C u a) :
      GateReaches C u v
  | stepOrR {u v a b : Nat} (hg : C.gates[v]? = some (.or a b)) (hr : GateReaches C u b) :
      GateReaches C u v

/-- Transitivity of `GateReaches`. -/
theorem GateReaches.trans {n l : Nat} {C : NormCircuit n l} {u v w : Nat}
    (h1 : GateReaches C u v) (h2 : GateReaches C v w) : GateReaches C u w := by
  induction h2 with
  | refl => exact h1
  | stepAndL hg _ ih => exact GateReaches.stepAndL hg ih
  | stepAndR hg _ ih => exact GateReaches.stepAndR hg ih
  | stepOrL hg _ ih => exact GateReaches.stepOrL hg ih
  | stepOrR hg _ ih => exact GateReaches.stepOrR hg ih

/-- Lingas's exact set `S_g` (Section 4) for an AND-gate `g` in circuit `C` computing `F`:
all tagged prime implicants `(o, (i, j)) ∈ F.allTaggedPairs` such that:
1. `g` is an AND-gate `.and h₁ h₂`,
2. `x_i ∧ y_j` is a prime implicant of `f_g` represented by a single term in `T(g)`,
3. `x_i ∧ y_j` is NOT a prime implicant of `f_{h_1}` represented by a single term in `T(h_1)`,
   and likewise NOT for `h_2`,
4. there is a directed path from `g` to `C.outGate o`. -/
noncomputable def lingasSg {nx ny l : Nat} (C : NormCircuit (nx + ny) l)
    (F : BilinearForm nx ny l) (g : Nat) : Finset (Fin l × (Fin nx × Fin ny)) := by
  classical
  exact match C.gates[g]? with
  | some (.and h₁ h₂) =>
      F.allTaggedPairs.filter fun x =>
        PrimeImplicantPair (C.evalGate · g) x.2.1 x.2.2 ∧
        SingleTermRep C g x.2.1 x.2.2 ∧
        ¬ (PrimeImplicantPair (C.evalGate · h₁) x.2.1 x.2.2 ∧ SingleTermRep C h₁ x.2.1 x.2.2) ∧
        ¬ (PrimeImplicantPair (C.evalGate · h₂) x.2.1 x.2.2 ∧ SingleTermRep C h₂ x.2.1 x.2.2) ∧
        GateReaches C g (C.outGate x.1)
  | _ => ∅

/-- `X`-coordinate semantic single-variable implicants of gate `v`. -/
noncomputable def semXImpSet {nx ny l : Nat} (C : NormCircuit (nx + ny) l) (v : Nat) :
    Finset (Fin nx) := by
  classical
  exact Finset.univ.filter fun i => SemSingleVarImp C v (xVar i)

/-- `Y`-coordinate semantic single-variable implicants of gate `v`. -/
noncomputable def semYImpSet {nx ny l : Nat} (C : NormCircuit (nx + ny) l) (v : Nat) :
    Finset (Fin ny) := by
  classical
  exact Finset.univ.filter fun j => SemSingleVarImp C v (yVar j)

/-- Sum of `X`- and `Y`-semantic single-variable implicant counts equals `(semSingleVarImpSet C v).card`. -/
theorem card_semXImpSet_add_semYImpSet {nx ny l : Nat} (C : NormCircuit (nx + ny) l) (v : Nat) :
    (semXImpSet C v).card + (semYImpSet C v).card = (semSingleVarImpSet C v).card := by
  classical
  have hunion : semSingleVarImpSet C v =
      (semXImpSet C v).image xVar ∪ (semYImpSet C v).image yVar := by
    ext z
    simp only [mem_semSingleVarImpSet, Finset.mem_union, Finset.mem_image, semXImpSet, semYImpSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      rcases fin_add_cases z with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i, hz, rfl⟩
      · exact Or.inr ⟨j, hz, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hi
      · exact hj
  have hdisj : Disjoint ((semXImpSet C v).image xVar) ((semYImpSet C v).image yVar) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
    exact xVar_ne_yVar i j heq.symm
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ xVar_injective,
    Finset.card_image_of_injective _ yVar_injective]

/-- Core case analysis of repaired `Lemma 6`: for every `(o, (i, j)) ∈ lingasSg C F g` at an
AND-gate `g = .and h₁ h₂`, either `(i ∈ semXImpSet C h₁ ∧ j ∈ semYImpSet C h₂)` or
`(i ∈ semXImpSet C h₂ ∧ j ∈ semYImpSet C h₁)` — and if either child is `.const true`,
`lingasSg C F g` is empty. -/
theorem lingasSg_mem_semantic_cross_pairs {nx ny l : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l}
    {g h₁ h₂ : Nat} (hg : C.gates[g]? = some (.and h₁ h₂))
    {x : Fin l × (Fin nx × Fin ny)} (hx : x ∈ lingasSg C F g) :
    (C.gates[h₁]? ≠ some (.const true) ∧ C.gates[h₂]? ≠ some (.const true)) ∧
    ((x.2.1 ∈ semXImpSet C h₁ ∧ x.2.2 ∈ semYImpSet C h₂) ∨
     (x.2.1 ∈ semXImpSet C h₂ ∧ x.2.2 ∈ semYImpSet C h₁)) := by
  classical
  have hgv : g < C.gates.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg
    cases hg
  have hlt := hwf.2 g hgv
  rw [List.getElem?_eq_getElem hgv] at hg
  injection hg with heqg
  rw [heqg] at hlt
  have hg' : C.gates[g]? = some (.and h₁ h₂) := by
    rw [List.getElem?_eq_getElem hgv, heqg]
  have hh₁ : h₁ < C.gates.length := Nat.lt_trans hlt.1 hgv
  have hh₂ : h₂ < C.gates.length := Nat.lt_trans hlt.2 hgv
  unfold lingasSg at hx
  rw [hg'] at hx
  obtain ⟨_, hpi_g, hrep_g, hnot₁, hnot₂, _⟩ := Finset.mem_filter.mp hx
  rcases x with ⟨o, i, j⟩
  dsimp only at hpi_g hrep_g hnot₁ hnot₂ ⊢
  -- Helper: if `f_{h₁} ≡ 1` then `PrimeImplicantPair f_g → PrimeImplicantPair f_{h₂}`.
  have hnot_c1 : C.gates[h₁]? ≠ some (.const true) := by
    intro hc1
    have hfg : ∀ α, C.evalGate α g = C.evalGate α h₂ := fun α => by
      rw [C.evalGate_and hwf hg', C.evalGate_const hc1, Bool.true_and]
    have hpi₂ : PrimeImplicantPair (C.evalGate · h₂) i j := by
      have : (fun α => C.evalGate α h₂) = (fun α => C.evalGate α g) := funext fun α => (hfg α).symm
      rw [this]; exact hpi_g
    have hrep₂ : SingleTermRep C h₂ i j := by
      unfold SingleTermRep SingleTermRepSet at hrep_g ⊢
      rw [C.termSet_and hwf hg', C.termSet_const_true hc1] at hrep_g
      obtain ⟨t₁, ht₁, ht_img⟩ := Finset.mem_biUnion.mp hrep_g
      obtain ⟨t₂, ht₂, hmul⟩ := Finset.mem_image.mp ht_img
      rw [Finset.mem_singleton] at ht₁
      subst ht₁
      have ht₂_eq : t₂ = ⟨false, ({xVar i, yVar j} : Finset (Fin (nx + ny))).image Lit.mkPos⟩ := by
        ext1
        · have := congrArg Term.hasZero hmul; simpa [Term.one, Term.mul] using this
        · have := congrArg Term.lits hmul; simpa [Term.one, Term.mul] using this
      rw [← ht₂_eq]; exact ht₂
    exact hnot₂ ⟨hpi₂, hrep₂⟩
  have hnot_c2 : C.gates[h₂]? ≠ some (.const true) := by
    intro hc2
    have hfg : ∀ α, C.evalGate α g = C.evalGate α h₁ := fun α => by
      rw [C.evalGate_and hwf hg', C.evalGate_const hc2, Bool.and_true]
    have hpi₁ : PrimeImplicantPair (C.evalGate · h₁) i j := by
      have : (fun α => C.evalGate α h₁) = (fun α => C.evalGate α g) := funext fun α => (hfg α).symm
      rw [this]; exact hpi_g
    have hrep₁ : SingleTermRep C h₁ i j := by
      unfold SingleTermRep SingleTermRepSet at hrep_g ⊢
      rw [C.termSet_and hwf hg', C.termSet_const_true hc2] at hrep_g
      obtain ⟨t₁, ht₁, ht_img⟩ := Finset.mem_biUnion.mp hrep_g
      obtain ⟨t₂, ht₂, hmul⟩ := Finset.mem_image.mp ht_img
      rw [Finset.mem_singleton] at ht₂
      subst ht₂
      have ht₁_eq : t₁ = ⟨false, ({xVar i, yVar j} : Finset (Fin (nx + ny))).image Lit.mkPos⟩ := by
        ext1
        · have := congrArg Term.hasZero hmul; simpa [Term.one, Term.mul] using this
        · have := congrArg Term.lits hmul; simpa [Term.one, Term.mul] using this
      rw [← ht₁_eq]; exact ht₁
    exact hnot₁ ⟨hpi₁, hrep₁⟩
  -- Unpack `t = t₁.mul t₂ ∈ T(g)` representing `x_i ∧ y_j`.
  unfold SingleTermRep SingleTermRepSet at hrep_g
  rw [C.termSet_and hwf hg'] at hrep_g
  obtain ⟨t₁, ht₁, ht_img⟩ := Finset.mem_biUnion.mp hrep_g
  obtain ⟨t₂, ht₂, hmul⟩ := Finset.mem_image.mp ht_img
  have hz_both := congrArg Term.hasZero hmul
  simp only [Term.mul, Bool.or_eq_false_iff] at hz_both
  have hz₁ : t₁.hasZero = false := hz_both.1
  have hz₂ : t₂.hasZero = false := hz_both.2
  have hlits_u : t₁.lits ∪ t₂.lits = ({Lit.mkPos (xVar i), Lit.mkPos (yVar j)} : Finset (Lit (nx + ny))) := by
    have := congrArg Term.lits hmul
    simpa [Term.mul, Finset.image_insert, Finset.image_singleton] using this
  have hsub₁ : t₁.lits ⊆ {Lit.mkPos (xVar i), Lit.mkPos (yVar j)} := by
    rw [← hlits_u]; exact Finset.subset_union_left
  have hsub₂ : t₂.lits ⊆ {Lit.mkPos (xVar i), Lit.mkPos (yVar j)} := by
    rw [← hlits_u]; exact Finset.subset_union_right
  -- Helper: any subset of `{x_i, y_j}` inside `t_r.lits` implies a semantic implicant of `h_r`.
  have himp_of_sub : ∀ {v : Nat} (hv : v < C.gates.length) {t : Term (nx + ny)},
      t ∈ C.termSet v → t.hasZero = false →
      t.lits ⊆ {Lit.mkPos (xVar i), Lit.mkPos (yVar j)} →
      (t.lits = ∅ → ∀ α, C.evalGate α v = true) ∧
      (t.lits = {Lit.mkPos (xVar i)} → SemSingleVarImp C v (xVar i)) ∧
      (t.lits = {Lit.mkPos (yVar j)} → SemSingleVarImp C v (yVar j)) ∧
      (t.lits = {Lit.mkPos (xVar i), Lit.mkPos (yVar j)} →
        SingleTermRep C v i j ∧ ImplicantPair (C.evalGate · v) i j) := by
    intro v hv t ht hzt hsub
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hem α
      refine (C.evalGate_eq_exists_termSet hwf α hv).mpr ⟨t, ht, ?_⟩
      rw [Term.eval_eq_true_iff]; exact ⟨hzt, by simp [hem]⟩
    · intro hsing α hα
      refine (C.evalGate_eq_exists_termSet hwf α hv).mpr ⟨t, ht, ?_⟩
      rw [Term.eval_eq_true_iff]; refine ⟨hzt, fun ℓ hℓ => ?_⟩
      rw [hsing, Finset.mem_singleton] at hℓ; subst hℓ; exact hα
    · intro hsing α hα
      refine (C.evalGate_eq_exists_termSet hwf α hv).mpr ⟨t, ht, ?_⟩
      rw [Term.eval_eq_true_iff]; refine ⟨hzt, fun ℓ hℓ => ?_⟩
      rw [hsing, Finset.mem_singleton] at hℓ; subst hℓ; exact hα
    · intro hboth
      have hteq : t = ⟨false, ({xVar i, yVar j} : Finset (Fin (nx + ny))).image Lit.mkPos⟩ := by
        ext1
        · exact hzt
        · simp [hboth, Finset.image_insert, Finset.image_singleton]
      refine ⟨by unfold SingleTermRep SingleTermRepSet; rw [← hteq]; exact ht, fun α hxi hyj => ?_⟩
      refine (C.evalGate_eq_exists_termSet hwf α hv).mpr ⟨t, ht, ?_⟩
      rw [Term.eval_eq_true_iff]; refine ⟨hzt, fun ℓ hℓ => ?_⟩
      rw [hboth, Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl
      · exact hxi
      · exact hyj
  have hne_both_x : ¬ (SemSingleVarImp C h₁ (xVar i) ∧ SemSingleVarImp C h₂ (xVar i)) := by
    rintro ⟨hx₁, hx₂⟩
    exact hpi_g.2.1 fun α hα => by
      dsimp only
      rw [C.evalGate_and hwf hg', hx₁ α hα, hx₂ α hα]; rfl
  have hne_both_y : ¬ (SemSingleVarImp C h₁ (yVar j) ∧ SemSingleVarImp C h₂ (yVar j)) := by
    rintro ⟨hy₁, hy₂⟩
    exact hpi_g.2.2 fun α hα => by
      dsimp only
      rw [C.evalGate_and hwf hg', hy₁ α hα, hy₂ α hα]; rfl
  -- Helper: classify each `t_r.lits` into one of the 4 subsets of `{x_i, y_j}` and deduce
  -- semantic single-variable implicants of `h₁` and `h₂`.
  have hcase : ∀ {v : Nat} (hv : v < C.gates.length) {t : Term (nx + ny)},
      t ∈ C.termSet v → t.hasZero = false →
      t.lits ⊆ {Lit.mkPos (xVar i), Lit.mkPos (yVar j)} →
      ¬ (PrimeImplicantPair (C.evalGate · v) i j ∧ SingleTermRep C v i j) →
      SemSingleVarImp C v (xVar i) ∨ SemSingleVarImp C v (yVar j) := by
    intro v hv t ht hzt hsub hnotv
    have hcl := himp_of_sub hv ht hzt hsub
    by_cases hi_mem : Lit.mkPos (xVar i) ∈ t.lits
    · by_cases hj_mem : Lit.mkPos (yVar j) ∈ t.lits
      · have hboth : t.lits = {Lit.mkPos (xVar i), Lit.mkPos (yVar j)} := by
          apply Finset.Subset.antisymm hsub
          intro ℓ hℓ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
          rcases hℓ with rfl | rfl <;> assumption
        obtain ⟨hrepv, himpv⟩ := hcl.2.2.2 hboth
        have hnotpi : ¬ PrimeImplicantPair (C.evalGate · v) i j := fun hpi => hnotv ⟨hpi, hrepv⟩
        unfold PrimeImplicantPair at hnotpi
        by_cases hxi : ∀ α, α (xVar i) = true → C.evalGate α v = true
        · exact Or.inl hxi
        · by_cases hyj : ∀ α, α (yVar j) = true → C.evalGate α v = true
          · exact Or.inr hyj
          · exact False.elim (hnotpi ⟨himpv, hxi, hyj⟩)
      · have hsing : t.lits = {Lit.mkPos (xVar i)} := by
          ext ℓ; simp only [Finset.mem_singleton]
          constructor
          · intro hℓ
            have hℓ' := hsub hℓ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ'
            rcases hℓ' with rfl | rfl
            · rfl
            · exact False.elim (hj_mem hℓ)
          · rintro rfl; exact hi_mem
        exact Or.inl (hcl.2.1 hsing)
    · by_cases hj_mem : Lit.mkPos (yVar j) ∈ t.lits
      · have hsing : t.lits = {Lit.mkPos (yVar j)} := by
          ext ℓ; simp only [Finset.mem_singleton]
          constructor
          · intro hℓ
            have hℓ' := hsub hℓ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ'
            rcases hℓ' with rfl | rfl
            · exact False.elim (hi_mem hℓ)
            · rfl
          · rintro rfl; exact hj_mem
        exact Or.inr (hcl.2.2.1 hsing)
      · have hem : t.lits = ∅ := by
          ext ℓ; simp only [Finset.notMem_empty, iff_false]
          intro hℓ
          have hℓ' := hsub hℓ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ'
          rcases hℓ' with rfl | rfl
          · exact hi_mem hℓ
          · exact hj_mem hℓ
        exact Or.inl fun α _ => hcl.1 hem α
  have h1 := hcase hh₁ ht₁ hz₁ hsub₁ hnot₁
  have h2 := hcase hh₂ ht₂ hz₂ hsub₂ hnot₂
  refine ⟨⟨hnot_c1, hnot_c2⟩, ?_⟩
  rcases h1 with hx₁ | hy₁
  · rcases h2 with hx₂ | hy₂
    · exact False.elim (hne_both_x ⟨hx₁, hx₂⟩)
    · exact Or.inl ⟨by simp [semXImpSet, hx₁], by simp [semYImpSet, hy₂]⟩
  · rcases h2 with hx₂ | hy₂
    · exact Or.inr ⟨by simp [semXImpSet, hx₂], by simp [semYImpSet, hy₁]⟩
    · exact False.elim (hne_both_y ⟨hy₁, hy₂⟩)

/-- **Repaired Semantic `Lemma 6` (Lingas '18, Section 4, `[Lingas18-E1, E3]`):**
In any `1`-irreducible well-formed normalized Boolean circuit `C` computing a semi-disjoint
bilinear form `F` whose output terms contain at most `k` distinct literals (`1 ≤ k`), for every
AND-gate `g = .and h₁ h₂`:
`(lingasSg C F g).card ≤ a₁ * b₂ + b₁ * a₂ ≤ k ^ 2`
(where `a_r = (semXImpSet C h_r).card` and `b_r = (semYImpSet C h_r).card`, with `lingasSg = ∅`
when either predecessor is `.const true`). -/
theorem lingas18_lemma6_semantic {nx ny l k : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hsd : F.IsSemiDisjoint)
    (hc : C.ComputesForm F) (hirr : C.OneIrreducible F)
    (hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k)
    (hk1 : 1 ≤ k) {g h₁ h₂ : Nat} (hg : C.gates[g]? = some (.and h₁ h₂)) :
    (lingasSg C F g).card ≤ k ^ 2 ∧
    (C.gates[h₁]? ≠ some (.const true) → C.gates[h₂]? ≠ some (.const true) →
      (lingasSg C F g).card ≤
        (semXImpSet C h₁).card * (semYImpSet C h₂).card +
        (semYImpSet C h₁).card * (semXImpSet C h₂).card ∧
      (semXImpSet C h₁).card * (semYImpSet C h₂).card +
        (semYImpSet C h₁).card * (semXImpSet C h₂).card ≤ k ^ 2) := by
  classical
  have hgv : g < C.gates.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg
    cases hg
  have hlt := hwf.2 g hgv
  rw [List.getElem?_eq_getElem hgv] at hg
  injection hg with heqg
  rw [heqg] at hlt
  have hg' : C.gates[g]? = some (.and h₁ h₂) := by rw [List.getElem?_eq_getElem hgv, heqg]
  have hh₁ : h₁ < C.gates.length := Nat.lt_trans hlt.1 hgv
  have hh₂ : h₂ < C.gates.length := Nat.lt_trans hlt.2 hgv
  -- Projection `(o, (i, j)) ↦ (i, j)` is injective on `F.allTaggedPairs` by pairwise disjointness!
  have hinj : Set.InjOn (fun x : Fin l × (Fin nx × Fin ny) => x.2) (lingasSg C F g) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁F : x₁ ∈ F.allTaggedPairs := by
      unfold lingasSg at hx₁; rw [hg'] at hx₁; exact (Finset.mem_filter.mp hx₁).1
    have hx₂F : x₂ ∈ F.allTaggedPairs := by
      unfold lingasSg at hx₂; rw [hg'] at hx₂; exact (Finset.mem_filter.mp hx₂).1
    obtain ⟨o₁, _, h₁m⟩ := Finset.mem_biUnion.mp hx₁F
    obtain ⟨p₁, hp₁, he₁⟩ := Finset.mem_image.mp h₁m
    obtain ⟨o₂, _, h₂m⟩ := Finset.mem_biUnion.mp hx₂F
    obtain ⟨p₂, hp₂, he₂⟩ := Finset.mem_image.mp h₂m
    rw [← he₁, ← he₂] at heq ⊢
    dsimp only at heq
    subst heq
    have ho : o₁ = o₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hsd.2.2 o₁ o₂ hne) hp₁ hp₂
    subst ho; rfl
  let targetSet : Finset (Fin nx × Fin ny) :=
    ((semXImpSet C h₁) ×ˢ (semYImpSet C h₂)) ∪ ((semXImpSet C h₂) ×ˢ (semYImpSet C h₁))
  have hmaps : Set.MapsTo (fun x : Fin l × (Fin nx × Fin ny) => x.2) (lingasSg C F g) targetSet := by
    intro x hx
    have hcr := (lingasSg_mem_semantic_cross_pairs hwf hg' hx).2
    change x.2 ∈ targetSet
    simp only [targetSet, Finset.mem_union, Finset.mem_product]
    exact hcr
  have hcard_cross :
      (lingasSg C F g).card ≤
        (semXImpSet C h₁).card * (semYImpSet C h₂).card +
        (semYImpSet C h₁).card * (semXImpSet C h₂).card := by
    calc (lingasSg C F g).card
        ≤ targetSet.card :=
          Finset.card_le_card_of_injOn (fun x => x.2) hmaps hinj
      _ ≤ ((semXImpSet C h₁) ×ˢ (semYImpSet C h₂)).card +
          ((semXImpSet C h₂) ×ˢ (semYImpSet C h₁)).card := Finset.card_union_le _ _
      _ = (semXImpSet C h₁).card * (semYImpSet C h₂).card +
          (semXImpSet C h₂).card * (semYImpSet C h₁).card := by
          simp [Finset.card_product]
      _ = (semXImpSet C h₁).card * (semYImpSet C h₂).card +
          (semYImpSet C h₁).card * (semXImpSet C h₂).card := by ring
  have hbound_of_ne : C.gates[h₁]? ≠ some (.const true) → C.gates[h₂]? ≠ some (.const true) →
      (semXImpSet C h₁).card * (semYImpSet C h₂).card +
        (semYImpSet C h₁).card * (semXImpSet C h₂).card ≤ k ^ 2 := by
    intro hne₁ hne₂
    have hne₁' : C.gates[h₁]'hh₁ ≠ .const true := fun heq =>
      hne₁ (by rw [List.getElem?_eq_getElem hh₁, heq])
    have hne₂' : C.gates[h₂]'hh₂ ≠ .const true := fun heq =>
      hne₂ (by rw [List.getElem?_eq_getElem hh₂, heq])
    have h1k : (semXImpSet C h₁).card + (semYImpSet C h₁).card ≤ k := by
      rw [card_semXImpSet_add_semYImpSet]
      exact semSingleVarImpSet_card_le_of_ne_const_true hwf hsd hc hirr hk hk1 hh₁ hne₁'
    have h2k : (semXImpSet C h₂).card + (semYImpSet C h₂).card ≤ k := by
      rw [card_semXImpSet_add_semYImpSet]
      exact semSingleVarImpSet_card_le_of_ne_const_true hwf hsd hc hirr hk hk1 hh₂ hne₂'
    have hprod :
        (semXImpSet C h₁).card * (semYImpSet C h₂).card +
          (semYImpSet C h₁).card * (semXImpSet C h₂).card ≤
        ((semXImpSet C h₁).card + (semYImpSet C h₁).card) *
          ((semXImpSet C h₂).card + (semYImpSet C h₂).card) := by
      nlinarith
    calc (semXImpSet C h₁).card * (semYImpSet C h₂).card +
            (semYImpSet C h₁).card * (semXImpSet C h₂).card
        ≤ ((semXImpSet C h₁).card + (semYImpSet C h₁).card) *
            ((semXImpSet C h₂).card + (semYImpSet C h₂).card) := hprod
      _ ≤ k * k := Nat.mul_le_mul h1k h2k
      _ = k ^ 2 := (sq k).symm
  refine ⟨?_, fun hne₁ hne₂ => ⟨hcard_cross, hbound_of_ne hne₁ hne₂⟩⟩
  by_cases hne : C.gates[h₁]? ≠ some (.const true) ∧ C.gates[h₂]? ≠ some (.const true)
  · exact le_trans hcard_cross (hbound_of_ne hne.1 hne.2)
  · have hempty : lingasSg C F g = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      exact hne (lingasSg_mem_semantic_cross_pairs hwf hg' hx).1
    rw [hempty]; simp

/-- Walk-down lemma (Theorem 7): from any gate `v` where `x_i ∧ y_j` is a prime implicant of `f_v`
represented by a single term in `T(v)` and `v` reaches `C.outGate o`, there exists an AND-gate
`g ≤ v` with `(o, (i, j)) ∈ lingasSg C F g`. -/
theorem lingas18_walkDown_exists_andGate {nx ny l : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l}
    {o : Fin l} {i : Fin nx} {j : Fin ny} (hmemF : (o, (i, j)) ∈ F.allTaggedPairs) :
    ∀ {v : Nat}, v < C.gates.length →
      PrimeImplicantPair (C.evalGate · v) i j →
      SingleTermRep C v i j →
      GateReaches C v (C.outGate o) →
      ∃ (g : Nat) (hg : g < C.gates.length),
        (C.gates[g]'hg).isAnd = true ∧ (o, (i, j)) ∈ lingasSg C F g := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv hpi hrep hreach
      have hget : C.gates[v]? = some (C.gates[v]'hv) := List.getElem?_eq_getElem hv
      have hlt := hwf.2 v hv
      have hpair_card : (({xVar i, yVar j} : Finset (Fin (nx + ny))).image Lit.mkPos).card = 2 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Lit.var h),
          Finset.card_pair (xVar_ne_yVar i j)]
      cases hg : C.gates[v]'hv with
      | const b =>
          rw [hg] at hget
          unfold SingleTermRep SingleTermRepSet at hrep
          cases b
          · rw [C.termSet_const_false hget, Finset.mem_singleton] at hrep
            exact Bool.noConfusion (congrArg Term.hasZero hrep)
          · rw [C.termSet_const_true hget, Finset.mem_singleton] at hrep
            have hl := congrArg (fun t : Term (nx + ny) => t.lits.card) hrep
            simp only [Term.one, Finset.card_empty] at hl
            omega
      | lit x pos =>
          rw [hg] at hget
          unfold SingleTermRep SingleTermRepSet at hrep
          rw [C.termSet_lit hget, Finset.mem_singleton] at hrep
          have hl := congrArg (fun t : Term (nx + ny) => t.lits.card) hrep
          simp only [Term.ofLit, Finset.card_singleton] at hl
          omega
      | or a b =>
          rw [hg] at hget hlt
          have hrep' := hrep
          unfold SingleTermRep SingleTermRepSet at hrep'
          rw [C.termSet_or hwf hget, Finset.mem_union] at hrep'
          have hle_a : ∀ α, C.evalGate α a = true → C.evalGate α v = true := fun α ha => by
            rw [C.evalGate_or hwf hget, ha]; rfl
          have hle_b : ∀ α, C.evalGate α b = true → C.evalGate α v = true := fun α hb => by
            rw [C.evalGate_or hwf hget, hb]; simp
          rcases hrep' with ha | hb
          · have hpi_a : PrimeImplicantPair (C.evalGate · a) i j := by
              refine ⟨fun α hxi hyj => ?_, fun h => hpi.2.1 fun α hα => hle_a α (h α hα),
                fun h => hpi.2.2 fun α hα => hle_a α (h α hα)⟩
              refine (C.evalGate_eq_exists_termSet hwf α (Nat.lt_trans hlt.1 hv)).mpr ⟨_, ha, ?_⟩
              rw [(term_equiv_pair_iff _ i j).mpr rfl α, hxi, hyj]; rfl
            exact ih a hlt.1 (Nat.lt_trans hlt.1 hv) hpi_a ha
              ((GateReaches.stepOrL hget (GateReaches.refl a)).trans hreach)
          · have hpi_b : PrimeImplicantPair (C.evalGate · b) i j := by
              refine ⟨fun α hxi hyj => ?_, fun h => hpi.2.1 fun α hα => hle_b α (h α hα),
                fun h => hpi.2.2 fun α hα => hle_b α (h α hα)⟩
              refine (C.evalGate_eq_exists_termSet hwf α (Nat.lt_trans hlt.2 hv)).mpr ⟨_, hb, ?_⟩
              rw [(term_equiv_pair_iff _ i j).mpr rfl α, hxi, hyj]; rfl
            exact ih b hlt.2 (Nat.lt_trans hlt.2 hv) hpi_b hb
              ((GateReaches.stepOrR hget (GateReaches.refl b)).trans hreach)
      | and a b =>
          rw [hg] at hget hlt
          by_cases ha : PrimeImplicantPair (C.evalGate · a) i j ∧ SingleTermRep C a i j
          · exact ih a hlt.1 (Nat.lt_trans hlt.1 hv) ha.1 ha.2
              ((GateReaches.stepAndL hget (GateReaches.refl a)).trans hreach)
          · by_cases hb : PrimeImplicantPair (C.evalGate · b) i j ∧ SingleTermRep C b i j
            · exact ih b hlt.2 (Nat.lt_trans hlt.2 hv) hb.1 hb.2
                ((GateReaches.stepAndR hget (GateReaches.refl b)).trans hreach)
            · refine ⟨v, hv, by rw [hg]; rfl, ?_⟩
              classical
              unfold lingasSg
              rw [hget]
              exact Finset.mem_filter.mpr ⟨hmemF, hpi, hrep, ha, hb, hreach⟩

/-- Every single-term represented output prime implicant `(o, (i, j)) ∈ singleTermOutputPairs C F`
belongs to `lingasSg C F g` for some AND-gate `g` in `C`. -/
theorem lingas18_singleTermRep_exists_andGate {nx ny l : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hc : C.ComputesForm F)
    {x : Fin l × (Fin nx × Fin ny)} (hx : x ∈ singleTermOutputPairs C F) :
    ∃ (g : Nat) (hg : g < C.gates.length),
      (C.gates[g]'hg).isAnd = true ∧ x ∈ lingasSg C F g := by
  obtain ⟨hxF, hrep⟩ := Finset.mem_filter.mp hx
  rcases x with ⟨o, i, j⟩
  obtain ⟨o', _, h1⟩ := Finset.mem_biUnion.mp hxF
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h1
  have ho : o' = o := (Prod.mk.inj heq).1
  have hp_eq : p = (i, j) := (Prod.mk.inj heq).2
  subst ho; subst hp_eq
  have hpi : PrimeImplicantPair (C.evalGate · (C.outGate o')) i j := by
    have hev : (fun α => C.evalGate α (C.outGate o')) = F.eval o' := funext fun α => hc o' α
    rw [hev]
    exact bilinearForm_primeImplicantPair F o' hp
  exact lingas18_walkDown_exists_andGate hwf hxF (hwf.1 o') hpi hrep (GateReaches.refl _)

/-- Helper: Boolean test checking whether gate index `g` in `gs` is an AND-gate. -/
def isAndGateAt {n : Nat} (gs : List (NormGate n)) (g : Nat) : Bool :=
  match gs[g]? with
  | some (.and _ _) => true
  | _ => false

/-- Helper: cardinality of the Finset of AND-gate indices `{g ∈ range C.gates.length | isAndGateAt}`
equals `C.andGateCount`. -/
theorem card_andGateIndices {n l : Nat} (C : NormCircuit n l) :
    ((Finset.range C.gates.length).filter fun g => isAndGateAt C.gates g = true).card =
      C.andGateCount := by
  unfold NormCircuit.andGateCount
  generalize C.gates = gs
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs y ih =>
      rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
      have hlast : isAndGateAt (xs ++ [y]) xs.length = y.isAnd := by
        unfold isAndGateAt
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        cases y <;> rfl
      have hfilt_eq :
          (Finset.range xs.length).filter (fun g => isAndGateAt (xs ++ [y]) g = true) =
          (Finset.range xs.length).filter (fun g => isAndGateAt xs g = true) := by
        refine Finset.ext fun g => ?_
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor <;> rintro ⟨hg, hm⟩ <;> refine ⟨hg, ?_⟩
        · unfold isAndGateAt at hm ⊢; rwa [List.getElem?_append_left hg] at hm
        · unfold isAndGateAt at hm ⊢; rwa [List.getElem?_append_left hg]
      rw [hfilt_eq, hlast, List.filter_append, List.length_append]
      cases y with
      | const b => simp [NormGate.isAnd, ih]
      | lit x pos => simp [NormGate.isAnd, ih]
      | and a b =>
          have hnotmem : xs.length ∉ (Finset.range xs.length).filter
              (fun g => isAndGateAt xs g = true) := by
            simp
          simp only [NormGate.isAnd, ↓reduceIte, Finset.card_insert_of_notMem hnotmem,
            List.filter_cons, List.filter_nil, List.length_cons, List.length_nil, ih]
      | or a b => simp [NormGate.isAnd, ih]

/-- **Combined Counting Bound (Theorem 7 Step 2):**
In any `1`-irreducible well-formed normalized circuit `C` computing a semi-disjoint bilinear form
`F` whose output terms each contain at most `k` distinct literals (`1 ≤ k`), the number of prime
implicants of `F` represented by single output terms satisfies `|S| ≤ C.andGateCount * k ^ 2`. -/
theorem lingas18_singleTermRep_card_le_andGates_mul_sq {nx ny l k : Nat}
    {C : NormCircuit (nx + ny) l} (hwf : C.WellFormed)
    {F : BilinearForm nx ny l} (hsd : F.IsSemiDisjoint) (hc : C.ComputesForm F)
    (hirr : C.OneIrreducible F)
    (hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k)
    (hk1 : 1 ≤ k) :
    (singleTermOutputPairs C F).card ≤ C.andGateCount * k ^ 2 := by
  let andSet : Finset Nat :=
    (Finset.range C.gates.length).filter fun g => isAndGateAt C.gates g = true
  have hcov : singleTermOutputPairs C F ⊆ andSet.biUnion (fun g => lingasSg C F g) := by
    intro x hx
    obtain ⟨g, hg, hisAnd, hxSg⟩ := lingas18_singleTermRep_exists_andGate hwf hc hx
    refine Finset.mem_biUnion.mpr ⟨g, ?_, hxSg⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, ?_⟩
    unfold isAndGateAt
    rw [List.getElem?_eq_getElem hg]
    cases hgate : C.gates[g]'hg with
    | and a b => rfl
    | const _ => rw [hgate] at hisAnd; exact Bool.noConfusion hisAnd
    | lit _ _ => rw [hgate] at hisAnd; exact Bool.noConfusion hisAnd
    | or _ _ => rw [hgate] at hisAnd; exact Bool.noConfusion hisAnd
  calc (singleTermOutputPairs C F).card
      ≤ (andSet.biUnion fun g => lingasSg C F g).card := Finset.card_le_card hcov
    _ ≤ ∑ g ∈ andSet, (lingasSg C F g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ andSet, k ^ 2 := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hm := (Finset.mem_filter.mp hg).2
        unfold isAndGateAt at hm
        cases hget : C.gates[g]? with
        | none => rw [hget] at hm; exact Bool.noConfusion hm
        | some gate =>
            cases gate with
            | and h₁ h₂ => exact (lingas18_lemma6_semantic hwf hsd hc hirr hk hk1 hget).1
            | const _ => rw [hget] at hm; exact Bool.noConfusion hm
            | lit _ _ => rw [hget] at hm; exact Bool.noConfusion hm
            | or _ _ => rw [hget] at hm; exact Bool.noConfusion hm
    _ = andSet.card * k ^ 2 := by simp
    _ = C.andGateCount * k ^ 2 := by rw [card_andGateIndices C]

/-- Verification that `[Lingas18-E1]` counterexample `e1CounterexampleCircuit` satisfies the
repaired semantic `Lemma 6`: `|S_10| = 1`, `semSingleVarImpSet 6 = {x_0}` (`card = 1`),
`semSingleVarImpSet 9 = {y_0}` (`card = 1`), and `1 ≤ 1 * 1 + 0 * 0 = 1`. -/
theorem e1CounterexampleCircuit_semantic_lemma6_verified :
    e1CounterexampleCircuit.OneIrreducible e1BilinearForm ∧
    (lingasSg e1CounterexampleCircuit e1BilinearForm 10).card = 1 ∧
    (semSingleVarImpSet e1CounterexampleCircuit 6).card = 1 ∧
    (semSingleVarImpSet e1CounterexampleCircuit 9).card = 1 := by
  classical
  have hirr : e1CounterexampleCircuit.OneIrreducible e1BilinearForm :=
    e1CounterexampleCircuit_oneIrreducible
  have hsem6 : semSingleVarImpSet e1CounterexampleCircuit 6 = {⟨0, by decide⟩} := by
    ext z
    rw [mem_semSingleVarImpSet, Finset.mem_singleton]
    have hev6 := lingas18_e1_syntactic_lemma6_refutation.2.2.2.1
    constructor
    · intro himp
      rcases z with ⟨zv, hzv⟩
      match zv with
      | 0 => rfl
      | 1 =>
          have h := himp (fun v => decide (v.val = 1)) rfl
          rw [hev6] at h
          exact Bool.noConfusion h
      | zv + 2 => omega
    · rintro rfl α hα
      rw [hev6]; exact hα
  have hsem9 : semSingleVarImpSet e1CounterexampleCircuit 9 = {⟨1, by decide⟩} := by
    ext z
    rw [mem_semSingleVarImpSet, Finset.mem_singleton]
    have hev9 := lingas18_e1_syntactic_lemma6_refutation.2.2.2.2.1
    constructor
    · intro himp
      rcases z with ⟨zv, hzv⟩
      match zv with
      | 0 =>
          have h := himp (fun v => decide (v.val = 0)) rfl
          rw [hev9] at h
          exact Bool.noConfusion h
      | 1 => rfl
      | zv + 2 => omega
    · rintro rfl α hα
      rw [hev9]; exact hα
  have hsg10 : lingasSg e1CounterexampleCircuit e1BilinearForm 10 =
      {(⟨0, by decide⟩, (⟨0, by decide⟩, ⟨0, by decide⟩))} := by
    have hgate10 : e1CounterexampleCircuit.gates[10]? = some (.and 6 9) := rfl
    have hev6 := lingas18_e1_syntactic_lemma6_refutation.2.2.2.1
    have hev9 := lingas18_e1_syntactic_lemma6_refutation.2.2.2.2.1
    have hrep10 := lingas18_e1_syntactic_lemma6_refutation.2.2.1
    have hall : e1BilinearForm.allTaggedPairs =
        {(⟨0, by decide⟩, (⟨0, by decide⟩, ⟨0, by decide⟩))} := by
      ext ⟨o, i, j⟩
      simp only [BilinearForm.allTaggedPairs, e1BilinearForm, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨o', p, rfl, heq⟩
        have ho : o = ⟨0, by decide⟩ := Subsingleton.elim o _
        have hi : i = ⟨0, by decide⟩ := Subsingleton.elim i _
        have hj : j = ⟨0, by decide⟩ := Subsingleton.elim j _
        subst ho hi hj; rfl
      · intro heq
        have ho : o = ⟨0, by decide⟩ := Subsingleton.elim o _
        have hi : i = ⟨0, by decide⟩ := Subsingleton.elim i _
        have hj : j = ⟨0, by decide⟩ := Subsingleton.elim j _
        subst ho hi hj
        exact ⟨⟨0, by decide⟩, (⟨0, by decide⟩, ⟨0, by decide⟩), rfl, rfl⟩
    unfold lingasSg
    rw [hgate10, hall]
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, ?_, hrep10, ?_, ?_, GateReaches.refl 10⟩
      · have heq : (fun α => e1CounterexampleCircuit.evalGate α 10) =
            e1BilinearForm.eval ⟨0, by decide⟩ :=
          funext fun α => e1CounterexampleCircuit_computes ⟨0, by decide⟩ α
        rw [heq]
        exact bilinearForm_primeImplicantPair e1BilinearForm ⟨0, by decide⟩ (by simp [e1BilinearForm])
      · intro h
        exact h.1.2.1 fun α hα => by dsimp only; rw [hev6]; exact hα
      · intro h
        exact h.1.2.2 fun α hα => by dsimp only; rw [hev9]; exact hα
  exact ⟨hirr, by rw [hsg10]; rfl, by rw [hsem6]; rfl, by rw [hsem9]; rfl⟩

end PNP.Lingas18
