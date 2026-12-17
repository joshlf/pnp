/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CepekGK14MatchedCNFModelCore

/-!
# Exclusive Sets, Autarkies, Hall's Theorem, and Complexity Reductions (`Čepek–Gurský–Kučera 2014`)

Zero-Mathlib (`ml = 0`) core module building on `PNP.CepekGK14MatchedCNFModelCore` for Sections
2.3–2.5 and Section 3 of Ondřej Čepek, Štefan Gurský, and Petr Kučera, *"On Minimum
Representations of Matched Formulas"* (*JAIR* **51**, pp. 707–723, 2014,
`doi:10.1613/jair.4517`).

## Main Components

1. **Exclusive Sets of Implicates (`Section 1`, §2.3):**
   - `InResClosure f` (`I(f)`): resolution closure of prime implicates `I^p(f)` under conflict-free
     resolution and literal-set equivalence.
   - `IsExclusiveSet`, `lemma2_3_union_exclusive`, `lemma2_3_inter_exclusive`,
     `theorem2_4_exclusive_equiv` (`C₁ ∩ X ≡ C₂ ∩ X`, proved via `lemma2_1_prime_implicate`),
     and `corollary2_6_exclusive_swap`.
2. **Autarkies and Repaired `Lemma 2.10` (`Section 2`, §2.4):**
   - `IsAutarky`, sublist preservation `isMatchedCNF_applyCNF_of_autarky`, `lemma2_8_autarky_closure`,
     `corollary2_9_autarky_rep` (plus `cor2_9_non_If_counterexample`), `lemma2_10_exclusive_set`,
     unconditional `lemma2_10_autarky_semantic` (`ψ(t) ≡ I(f) ∩ X_t`), and
     `lemma2_10_literal_eq_refutation` refuting literal `ψ(t) = ψ ∩ X` when `ψ ⊈ I(f)`.
3. **Finite Hall's Marriage Theorem (`Section 3`, §2.5):**
   - Constructive zero-Mathlib proof of `theorem2_11_hall` (Halmos–Vaughan strong induction) and
     `isMatchedICNF_iff_hall`.
4. **Closure Counterexamples & Complexity Reductions (`Section 4`, §3):**
   - `partial_assign_not_closed_witness`, `prime_irred_nonmatched_witness`,
     `thm3_1_empty_cnf_refutation`, `theorem3_1_coNP_verifier`, `theorem3_1_karp_reduction`,
     `theorem3_2_sigma2p_verifier`, `theorem3_2_karp_reduction`, and `remark3_3_prime_preserves_size`.
-/

set_option autoImplicit false

namespace PNP.CepekGK14

open PNP.MakinoOno12
open PNP.BussK14

/-! ## Section 1: Exclusive Sets of Implicates (`§2.3`) -/

/-- Resolution closure `I(f)` of the prime implicates `I^p(f)` of Boolean function `f`,
closed under conflict-free resolution (`CanResolve`) and literal-set equivalence (`clauseEqv`)
while preserving well-formedness. -/
inductive InResClosure {n : Nat} (f : BoolFunc n) : HClause n → Prop where
  | prime {c : HClause n} : IsPrimeImplicate f c → InResClosure f c
  | resolve {x : Fin n} {c₁ c₂ : HClause n} :
      CanResolve x c₁ c₂ → InResClosure f c₁ → InResClosure f c₂ →
      InResClosure f (resolveClause x c₁ c₂)
  | eqv {c₁ c₂ : HClause n} :
      clauseEqv c₁ c₂ → c₂.WF → InResClosure f c₁ → InResClosure f c₂

/-- Every clause in `InResClosure f` is well-formed. -/
theorem InResClosure.wf {n : Nat} {f : BoolFunc n} {c : HClause n}
    (hc : InResClosure f c) : c.WF := by
  induction hc with
  | prime hp => exact hp.1.1
  | resolve hres _ _ => exact resolveClause_WF hres
  | eqv _ hwf _ => exact hwf

/-- Every clause in `InResClosure f` is an implicate of `f`. -/
theorem InResClosure.isImplicate {n : Nat} {f : BoolFunc n} {c : HClause n}
    (hc : InResClosure f c) : IsImplicate f c := by
  induction hc with
  | prime hp => exact hp.1
  | resolve hres _ _ ih1 ih2 =>
    exact ⟨resolveClause_WF hres, fun v hv => resolveClause_sound hres (ih1.2 v hv) (ih2.2 v hv)⟩
  | eqv heq hwf _ ih => exact isImplicate_of_eqv heq hwf ih

/-- `X ⊆ I(f)` is an exclusive set of clauses of `f` if `X` is closed under `clauseEqv` on
well-formed clauses and whenever a resolvent of two clauses in `I(f)` belongs to `X`, both
parent clauses belong to `X`. -/
def IsExclusiveSet {n : Nat} (f : BoolFunc n) (X : HClause n → Prop) : Prop :=
  (∀ c : HClause n, X c → InResClosure f c) ∧
  (∀ c₁ c₂ : HClause n, clauseEqv c₁ c₂ → c₂.WF → X c₁ → X c₂) ∧
  (∀ (x : Fin n) (c₁ c₂ : HClause n),
    CanResolve x c₁ c₂ → InResClosure f c₁ → InResClosure f c₂ →
    X (resolveClause x c₁ c₂) → X c₁ ∧ X c₂)

/-- **Lemma 2.3 (Union):** the union of two exclusive sets of `f` is an exclusive set of `f`. -/
theorem lemma2_3_union_exclusive {n : Nat} {f : BoolFunc n} {A B : HClause n → Prop}
    (hA : IsExclusiveSet f A) (hB : IsExclusiveSet f B) :
    IsExclusiveSet f (fun c => A c ∨ B c) := by
  refine ⟨fun c hc => hc.elim (hA.1 c) (hB.1 c), ?_, ?_⟩
  · intro c₁ c₂ heq hwf hc
    exact hc.elim (fun ha => Or.inl (hA.2.1 c₁ c₂ heq hwf ha))
      (fun hb => Or.inr (hB.2.1 c₁ c₂ heq hwf hb))
  · intro x c₁ c₂ hres hc1 hc2 hresX
    rcases hresX with ha | hb
    · obtain ⟨h1, h2⟩ := hA.2.2 x c₁ c₂ hres hc1 hc2 ha
      exact ⟨Or.inl h1, Or.inl h2⟩
    · obtain ⟨h1, h2⟩ := hB.2.2 x c₁ c₂ hres hc1 hc2 hb
      exact ⟨Or.inr h1, Or.inr h2⟩

/-- **Lemma 2.3 (Intersection):** the intersection of two exclusive sets of `f` is exclusive. -/
theorem lemma2_3_inter_exclusive {n : Nat} {f : BoolFunc n} {A B : HClause n → Prop}
    (hA : IsExclusiveSet f A) (hB : IsExclusiveSet f B) :
    IsExclusiveSet f (fun c => A c ∧ B c) := by
  refine ⟨fun c hc => hA.1 c hc.1, ?_, ?_⟩
  · intro c₁ c₂ heq hwf ⟨ha, hb⟩
    exact ⟨hA.2.1 c₁ c₂ heq hwf ha, hB.2.1 c₁ c₂ heq hwf hb⟩
  · intro x c₁ c₂ hres hc1 hc2 ⟨ha, hb⟩
    obtain ⟨h1a, h2a⟩ := hA.2.2 x c₁ c₂ hres hc1 hc2 ha
    obtain ⟨h1b, h2b⟩ := hB.2.2 x c₁ c₂ hres hc1 hc2 hb
    exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩

private theorem idxResTree_root_inResClosure {m n : Nat} {f : BoolFunc n}
    {φ : Fin m → HClause n} (hφ : ∀ i, InResClosure f (φ i)) (t : IdxResTree m n)
    (hv : t.Valid φ) : InResClosure f (t.root φ) := by
  induction t with
  | leaf idx => exact hφ idx
  | node piv c l r ihl ihr =>
    obtain ⟨hlv, hrv, hcwf, hstep⟩ := hv
    have hl := ihl hlv
    have hr := ihr hrv
    rcases hstep with ⟨hres, heqv⟩ | ⟨hres, heqv⟩
    · exact InResClosure.eqv (clauseEqv_symm heqv) hcwf (InResClosure.resolve hres hl hr)
    · exact InResClosure.eqv (clauseEqv_symm heqv) hcwf (InResClosure.resolve hres hr hl)

private theorem idxResTree_eval_of_exclusive {m n : Nat} {f : BoolFunc n}
    {X : HClause n → Prop} (hX : IsExclusiveSet f X) {φ : Fin m → HClause n}
    (hφ : ∀ i, InResClosure f (φ i)) {t : IdxResTree m n} (hv : t.Valid φ)
    (htX : X (t.root φ)) {v : BoolVec n} (hsat : ∀ i, X (φ i) → (φ i).eval v = true) :
    (t.root φ).eval v = true := by
  induction t with
  | leaf idx => exact hsat idx htX
  | node piv c l r ihl ihr =>
    obtain ⟨hlv, hrv, _, hstep⟩ := hv
    have hlI := idxResTree_root_inResClosure hφ l hlv
    have hrI := idxResTree_root_inResClosure hφ r hrv
    rcases hstep with ⟨hres, heqv⟩ | ⟨hres, heqv⟩
    · have hXres := hX.2.1 _ _ heqv (resolveClause_WF hres) htX
      obtain ⟨hXl, hXr⟩ := hX.2.2 piv (l.root φ) (r.root φ) hres hlI hrI hXres
      exact (clause_eval_of_eqv heqv v).trans
        (resolveClause_sound hres (ihl hlv hXl) (ihr hrv hXr))
    · have hXres := hX.2.1 _ _ heqv (resolveClause_WF hres) htX
      obtain ⟨hXr, hXl⟩ := hX.2.2 piv (r.root φ) (l.root φ) hres hrI hlI hXres
      exact (clause_eval_of_eqv heqv v).trans
        (resolveClause_sound hres (ihr hrv hXr) (ihl hlv hXl))

private theorem ofFn_getElem_eq {α : Type _} (l : List α) :
    (List.ofFn fun i : Fin l.length => l[i.val]) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

/-- Any clause `D ∈ I(f) ∩ X` is semantically entailed by `C ∩ X` for any representation `C ⊆ I(f)`
of `f`. -/
theorem exclusive_entails_inResClosure {n : Nat} {f : BoolFunc n} {X : HClause n → Prop}
    (hX : IsExclusiveSet f X) {C : CNF n} (hrep : cnfRep C f) (hCI : ∀ c ∈ C, InResClosure f c)
    {D : HClause n} (hDI : InResClosure f D) (hDX : X D) {v : BoolVec n}
    (hCX : ∀ c ∈ C, X c → c.eval v = true) : D.eval v = true := by
  induction hDI with
  | @prime c hp =>
    let φ : Fin C.length → HClause n := fun i => C[i.val]
    have hφ_wf : ∀ i, (φ i).WF := fun i => hrep.1 (φ i) (List.getElem_mem i.isLt)
    have hφ_eval : ∀ u : BoolVec n, CNF.eval (List.ofFn φ) u = f u := fun u => by
      rw [ofFn_getElem_eq C, hrep.2 u]
    have hp' : IsPrimeImplicate (fun u => CNF.eval (List.ofFn φ) u) c := by
      refine ⟨⟨hp.1.1, fun u hu => hp.1.2 u ((hφ_eval u).symm.trans hu)⟩,
        fun c' hc' hi' hs' => hp.2 c' hc' ⟨hi'.1, fun u hu => hi'.2 u ((hφ_eval u).trans hu)⟩ hs'⟩
    obtain ⟨t, htv, _, heqv, _⟩ := lemma2_1_prime_implicate φ hφ_wf hp'
    have hrootX : X (t.root φ) := hX.2.1 _ _ (clauseEqv_symm heqv) (t.root_WF htv) hDX
    have hφI : ∀ i, InResClosure f (φ i) := fun i => hCI (φ i) (List.getElem_mem i.isLt)
    have hrootEval := idxResTree_eval_of_exclusive hX hφI htv hrootX
      fun i hXi => hCX (φ i) (List.getElem_mem i.isLt) hXi
    exact (clause_eval_of_eqv heqv v).symm.trans hrootEval
  | resolve hres h1 h2 ih1 ih2 =>
    obtain ⟨hX1, hX2⟩ := hX.2.2 _ _ _ hres h1 h2 hDX
    exact resolveClause_sound hres (ih1 hX1) (ih2 hX2)
  | eqv heq _ h1 ih1 =>
    have hX1 : X _ := hX.2.1 _ _ (clauseEqv_symm heq) h1.wf hDX
    exact (clause_eval_of_eqv heq v).symm.trans (ih1 hX1)

/-- **Theorem 2.4 (Exclusive Component Equivalence, semantic form):** for any two CNF
representations `C₁, C₂ ⊆ I(f)` of `f` and exclusive set `X`, `C₁ ∩ X` and `C₂ ∩ X` are
semantically equivalent. -/
theorem theorem2_4_exclusive_equiv_sem {n : Nat} {f : BoolFunc n} {X : HClause n → Prop}
    (hX : IsExclusiveSet f X) {C₁ C₂ : CNF n} (hrep₁ : cnfRep C₁ f) (hrep₂ : cnfRep C₂ f)
    (hI₁ : ∀ c ∈ C₁, InResClosure f c) (hI₂ : ∀ c ∈ C₂, InResClosure f c) (v : BoolVec n) :
    (∀ c ∈ C₁, X c → c.eval v = true) ↔ (∀ c ∈ C₂, X c → c.eval v = true) :=
  ⟨fun h1 c hc hXc => exclusive_entails_inResClosure hX hrep₁ hI₁ (hI₂ c hc) hXc h1,
   fun h2 c hc hXc => exclusive_entails_inResClosure hX hrep₂ hI₂ (hI₁ c hc) hXc h2⟩

/-- **Theorem 2.4 (Exclusive Component Equivalence):** filtered list form `C₁ ∩ X ≡ C₂ ∩ X`. -/
theorem theorem2_4_exclusive_equiv {n : Nat} {f : BoolFunc n} (X : HClause n → Prop)
    [DecidablePred X] (hX : IsExclusiveSet f X) {C₁ C₂ : CNF n}
    (hrep₁ : cnfRep C₁ f) (hrep₂ : cnfRep C₂ f)
    (hI₁ : ∀ c ∈ C₁, InResClosure f c) (hI₂ : ∀ c ∈ C₂, InResClosure f c) :
    cnfEquiv (C₁.filter (fun c => decide (X c))) (C₂.filter (fun c => decide (X c))) := by
  intro v
  have heq := theorem2_4_exclusive_equiv_sem hX hrep₁ hrep₂ hI₁ hI₂ v
  let F₁ : CNF n := C₁.filter (fun c => decide (X c))
  let F₂ : CNF n := C₂.filter (fun c => decide (X c))
  change F₁.eval v = F₂.eval v
  have fwd : ∀ {A B : CNF n}, ((∀ c ∈ A, X c → c.eval v = true) → ∀ c ∈ B, X c → c.eval v = true) →
      CNF.eval (A.filter fun c => decide (X c)) v = true →
      CNF.eval (B.filter fun c => decide (X c)) v = true := fun imp hA =>
    cnf_eval_eq_true_iff.mpr fun c hc => by
      obtain ⟨hcB, hd⟩ := List.mem_filter.mp hc
      exact imp (fun d hdA hXd => cnf_eval_eq_true_iff.mp hA d
        (List.mem_filter.mpr ⟨hdA, decide_eq_true hXd⟩)) c hcB (of_decide_eq_true hd)
  cases h1 : F₁.eval v <;> cases h2 : F₂.eval v
  · rfl
  · exact absurd (fwd heq.mpr h2) (by rw [h1]; decide)
  · exact absurd (fwd heq.mp h1) (by rw [h2]; decide)
  · rfl

/-- **Corollary 2.6 (Exclusive Component Swap):** for `C₁, C₂ ⊆ I(f)` representing `f` and
exclusive `X`, `(C₁ \ X) ∪ (C₂ ∩ X)` also represents `f` (and lies in `I(f)`). -/
theorem corollary2_6_exclusive_swap {n : Nat} {f : BoolFunc n} (X : HClause n → Prop)
    [DecidablePred X] (hX : IsExclusiveSet f X) {C₁ C₂ : CNF n}
    (hrep₁ : cnfRep C₁ f) (hrep₂ : cnfRep C₂ f)
    (hI₁ : ∀ c ∈ C₁, InResClosure f c) (hI₂ : ∀ c ∈ C₂, InResClosure f c) :
    let C' : CNF n := C₁.filter (fun c => !decide (X c)) ++ C₂.filter (fun c => decide (X c))
    cnfRep C' f ∧ ∀ c ∈ C', InResClosure f c := by
  intro C'
  let F₁ : CNF n := C₁.filter (fun c => decide (X c))
  let F₂ : CNF n := C₂.filter (fun c => decide (X c))
  refine ⟨⟨fun c hc => (List.mem_append.mp hc).elim
      (fun h1 => hrep₁.1 c (List.mem_filter.mp h1).1)
      (fun h2 => hrep₂.1 c (List.mem_filter.mp h2).1), fun v => ?_⟩,
    fun c hc => (List.mem_append.mp hc).elim
      (fun h1 => hI₁ c (List.mem_filter.mp h1).1)
      (fun h2 => hI₂ c (List.mem_filter.mp h2).1)⟩
  have h24 : F₁.eval v = F₂.eval v := theorem2_4_exclusive_equiv X hX hrep₁ hrep₂ hI₁ hI₂ v
  cases hc' : C'.eval v <;> cases hf : f v
  · rfl
  · have hc1t : C₁.eval v = true := (hrep₁.2 v).trans hf
    have hc1X : F₁.eval v = true := cnf_eval_eq_true_iff.mpr fun c hc =>
      cnf_eval_eq_true_iff.mp hc1t c (List.mem_filter.mp hc).1
    have hc't : C'.eval v = true := cnf_eval_eq_true_iff.mpr fun c hc =>
      (List.mem_append.mp hc).elim
        (fun h1 => cnf_eval_eq_true_iff.mp hc1t c (List.mem_filter.mp h1).1)
        (fun h2 => cnf_eval_eq_true_iff.mp (h24 ▸ hc1X) c h2)
    rw [hc'] at hc't; cases hc't
  · have hall_c' : ∀ c ∈ C', c.eval v = true := cnf_eval_eq_true_iff.mp hc'
    have hc1X : F₁.eval v = true := h24 ▸ cnf_eval_eq_true_iff.mpr
      fun c hc => hall_c' c (List.mem_append_right _ hc)
    have hc1t : C₁.eval v = true := cnf_eval_eq_true_iff.mpr fun c hc =>
      if hXc : X c then cnf_eval_eq_true_iff.mp hc1X c (List.mem_filter.mpr ⟨hc, decide_eq_true hXc⟩)
      else hall_c' c (List.mem_append_left _ (List.mem_filter.mpr ⟨hc, by simp [hXc]⟩))
    have hft := (hrep₁.2 v).symm.trans hc1t
    rw [hf] at hft; cases hft
  · rfl


/-! ## Section 2: Autarkies and Repaired `Lemma 2.10` (`§2.4`) -/

/-- Computable well-formedness check for a `CNF n`. -/
def cnfWFB {n : Nat} (φ : CNF n) : Bool := φ.all clauseWFB

/-- Soundness and completeness of `cnfWFB`. -/
theorem cnfWFB_eq_true_iff {n : Nat} {φ : CNF n} : cnfWFB φ = true ↔ φ.WF := by
  simp only [cnfWFB, CNF.WF, List.all_eq_true, clauseWFB_eq_true_iff]

/-- Clause-level autarky condition: if `c` contains any variable in `dom(t)`, then `t` satisfies
`c`. -/
def IsAutarkyClause {n : Nat} (t : PartialAssign n) (c : HClause n) : Prop :=
  (∃ i : Fin n, t.dom i = true ∧ clauseHasVar c i = true) → t.satClause c = true

/-- **Definition 2.7 (Autarky):** partial assignment `t` is an autarky on `φ` iff every clause of
`φ` either contains no variable in `dom(t)` or is satisfied by `t`. -/
def IsAutarky {n : Nat} (t : PartialAssign n) (φ : CNF n) : Prop :=
  ∀ c ∈ φ, IsAutarkyClause t c

/-- Under an autarky `t` on `φ`, `t.applyCNF φ` equals the literal sublist `φ.filter (fun c => !t.satClause c)`. -/
theorem applyCNF_eq_filter_of_autarky {n : Nat} {t : PartialAssign n} {φ : CNF n}
    (haut : IsAutarky t φ) : t.applyCNF φ = φ.filter (fun c => !t.satClause c) := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    have hc : IsAutarkyClause t c := haut c (List.mem_cons_self ..)
    have hcs : IsAutarky t cs := fun d hd => haut d (List.mem_cons_of_mem _ hd)
    dsimp only [PartialAssign.applyCNF] at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    cases hs : t.satClause c
    · have hnone_pos : ∀ i ∈ c.pos, (t i).isNone = true := fun i hi => by
        cases hti : t i
        · rfl
        · exfalso
          have hdom : t.dom i = true := by simp [PartialAssign.dom, hti]
          have hvar : clauseHasVar c i = true := clauseHasVar_eq_true_iff.mpr (Or.inl hi)
          have hsat := hc ⟨i, hdom, hvar⟩
          rw [hs] at hsat; cases hsat
      have hnone_neg : ∀ i ∈ c.neg, (t i).isNone = true := fun i hi => by
        cases hti : t i
        · rfl
        · exfalso
          have hdom : t.dom i = true := by simp [PartialAssign.dom, hti]
          have hvar : clauseHasVar c i = true := clauseHasVar_eq_true_iff.mpr (Or.inr hi)
          have hsat := hc ⟨i, hdom, hvar⟩
          rw [hs] at hsat; cases hsat
      have hact : t.applyClause c = some c := by
        dsimp only [PartialAssign.applyClause]
        rw [hs]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        cases c with
        | mk p ng =>
          simp only [HClause.mk.injEq]
          exact ⟨List.filter_eq_self.mpr hnone_pos, List.filter_eq_self.mpr hnone_neg⟩
      rw [hact]
      simp [ih hcs]
    · have hact : t.applyClause c = none := by simp [PartialAssign.applyClause, hs]
      rw [hact]
      simp [ih hcs]

/-- Under an autarky `t` on `φ`, `t.applyCNF φ` is a sublist of `φ`. -/
theorem applyCNF_sublist_of_autarky {n : Nat} {t : PartialAssign n} {φ : CNF n}
    (haut : IsAutarky t φ) : (t.applyCNF φ).Sublist φ := by
  rw [applyCNF_eq_filter_of_autarky haut]
  exact List.filter_sublist

/-- Applying an autarky `t` to a matched CNF `φ` yields a matched CNF `t.applyCNF φ`. -/
theorem isMatchedCNF_applyCNF_of_autarky {n : Nat} {t : PartialAssign n} {φ : CNF n}
    (haut : IsAutarky t φ) (hm : IsMatchedCNF φ) : IsMatchedCNF (t.applyCNF φ) :=
  isMatchedCNF_of_sublist (applyCNF_sublist_of_autarky haut) hm

/-- Literal-set equivalence preserves `IsAutarkyClause`. -/
theorem autarkyClause_of_eqv {n : Nat} {t : PartialAssign n} {c₁ c₂ : HClause n}
    (heq : clauseEqv c₁ c₂) (h1 : IsAutarkyClause t c₁) : IsAutarkyClause t c₂ := by
  rintro ⟨i, hdom, hvar⟩
  have hvar1 : clauseHasVar c₁ i = true := (clauseHasVar_of_eqv heq i).trans hvar
  have hsat1 := h1 ⟨i, hdom, hvar1⟩
  dsimp only [PartialAssign.satClause] at hsat1 ⊢
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hsat1 ⊢
  rcases hsat1 with ⟨j, hj, htj⟩ | ⟨j, hj, htj⟩
  · exact Or.inl ⟨j, (heq.1 j).mp hj, htj⟩
  · exact Or.inr ⟨j, (heq.2 j).mp hj, htj⟩

private theorem autarky_sat_survives_resolve {n : Nat} {t : PartialAssign n} {x : Fin n}
    {c₁ c₂ : HClause n} (hres : CanResolve x c₁ c₂)
    (h1 : IsAutarkyClause t c₁) (h2 : IsAutarkyClause t c₂) (hdx : t.dom x = true) :
    ∃ k : Fin n, t.dom k = true ∧ clauseHasVar (resolveClause x c₁ c₂) k = true ∧
      t.satClause (resolveClause x c₁ c₂) = true := by
  let R := resolveClause x c₁ c₂
  have pick : ∀ {c : HClause n} (b : Bool), c.WF → IsAutarkyClause t c → t x = some b →
      (if b then x ∈ c.neg else x ∈ c.pos) →
      (∀ {k}, k ≠ x → clauseHasVar c k = true → clauseHasVar R k = true) →
      (∀ {k}, k ≠ x → k ∈ c.pos → k ∈ R.pos) →
      (∀ {k}, k ≠ x → k ∈ c.neg → k ∈ R.neg) →
      ∃ k : Fin n, t.dom k = true ∧ clauseHasVar R k = true ∧ t.satClause R = true := by
    intro c b hcwf hcaut htx hxin hcv hp hn
    have hvarx : clauseHasVar c x = true := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxin
      · exact clauseHasVar_eq_true_iff.mpr (Or.inl hxin)
      · exact clauseHasVar_eq_true_iff.mpr (Or.inr hxin)
    have hsat := hcaut ⟨x, hdx, hvarx⟩
    dsimp only [PartialAssign.satClause] at hsat
    rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hsat
    rcases hsat with ⟨k, hk, htk⟩ | ⟨k, hk, htk⟩
    · have htkt : t k = some true := by simpa using htk
      have hkx : k ≠ x := fun h => by
        subst h; cases b
        · rw [htx] at htkt; cases htkt
        · exact hcwf.2.2 k hk hxin
      refine ⟨k, by simp [PartialAssign.dom, htkt],
        hcv hkx (clauseHasVar_eq_true_iff.mpr (Or.inl hk)), ?_⟩
      dsimp only [PartialAssign.satClause]; rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
      exact Or.inl ⟨k, hp hkx hk, htk⟩
    · have htkf : t k = some false := by simpa using htk
      have hkx : k ≠ x := fun h => by
        subst h; cases b
        · exact hcwf.2.2 k hxin hk
        · rw [htx] at htkf; cases htkf
      refine ⟨k, by simp [PartialAssign.dom, htkf],
        hcv hkx (clauseHasVar_eq_true_iff.mpr (Or.inr hk)), ?_⟩
      dsimp only [PartialAssign.satClause]; rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
      exact Or.inr ⟨k, hn hkx hk, htk⟩
  cases htx : t x with
  | none => simp [PartialAssign.dom, htx] at hdx
  | some b =>
    cases b
    · exact pick false hres.1 h1 htx hres.2.2.1
        (fun hkx hv => (resolveClause_hasVar_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inl hv, hkx⟩)
        (fun hkx hk => (mem_resolveClause_pos_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inl hk, hkx⟩)
        (fun hkx hk => (mem_resolveClause_neg_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inl hk, hkx⟩)
    · exact pick true hres.2.1 h2 htx hres.2.2.2.1
        (fun hkx hv => (resolveClause_hasVar_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inr hv, hkx⟩)
        (fun hkx hk => (mem_resolveClause_pos_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inr hk, hkx⟩)
        (fun hkx hk => (mem_resolveClause_neg_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inr hk, hkx⟩)

/-- Conflict-free resolution preserves `IsAutarkyClause`. -/
theorem autarkyClause_resolve {n : Nat} {t : PartialAssign n} {x : Fin n} {c₁ c₂ : HClause n}
    (hres : CanResolve x c₁ c₂) (h1 : IsAutarkyClause t c₁) (h2 : IsAutarkyClause t c₂) :
    IsAutarkyClause t (resolveClause x c₁ c₂) := by
  rintro ⟨i, hdom, hvar⟩
  by_cases hdx : t.dom x = true
  · obtain ⟨_, _, _, h⟩ := autarky_sat_survives_resolve hres h1 h2 hdx; exact h
  · have sat_of : ∀ {c : HClause n}, t.satClause c = true →
        (∀ {k}, k ≠ x → k ∈ c.pos → k ∈ (resolveClause x c₁ c₂).pos) →
        (∀ {k}, k ≠ x → k ∈ c.neg → k ∈ (resolveClause x c₁ c₂).neg) →
        t.satClause (resolveClause x c₁ c₂) = true := by
      intro c hsat hp hn
      dsimp only [PartialAssign.satClause] at hsat ⊢
      rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hsat ⊢
      rcases hsat with ⟨k, hk, htk⟩ | ⟨k, hk, htk⟩
      · have hkx : k ≠ x := fun h => by
          subst h; exact hdx (by simp [PartialAssign.dom, show t k = some true by simpa using htk])
        exact Or.inl ⟨k, hp hkx hk, htk⟩
      · have hkx : k ≠ x := fun h => by
          subst h; exact hdx (by simp [PartialAssign.dom, show t k = some false by simpa using htk])
        exact Or.inr ⟨k, hn hkx hk, htk⟩
    rcases (resolveClause_hasVar_iff.mp hvar).1 with hv1 | hv2
    · exact sat_of (h1 ⟨i, hdom, hv1⟩)
        (fun hkx hk => (mem_resolveClause_pos_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inl hk, hkx⟩)
        (fun hkx hk => (mem_resolveClause_neg_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inl hk, hkx⟩)
    · exact sat_of (h2 ⟨i, hdom, hv2⟩)
        (fun hkx hk => (mem_resolveClause_pos_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inr hk, hkx⟩)
        (fun hkx hk => (mem_resolveClause_neg_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inr hk, hkx⟩)

private theorem idxResTree_autarkyClause {m n : Nat} {t : PartialAssign n}
    {φ : Fin m → HClause n} (haut : ∀ i, IsAutarkyClause t (φ i)) (T : IdxResTree m n)
    (hv : T.Valid φ) : IsAutarkyClause t (T.root φ) := by
  induction T with
  | leaf idx => exact haut idx
  | node piv c l r ihl ihr =>
    obtain ⟨hlv, hrv, _, hstep⟩ := hv
    rcases hstep with ⟨hres, heqv⟩ | ⟨hres, heqv⟩
    · exact autarkyClause_of_eqv (clauseEqv_symm heqv)
        (autarkyClause_resolve hres (ihl hlv) (ihr hrv))
    · exact autarkyClause_of_eqv (clauseEqv_symm heqv)
        (autarkyClause_resolve hres (ihr hrv) (ihl hlv))

/-- **Lemma 2.8 (Autarky Preservation under Resolution Closure):** if `ψ` represents `f` and `t` is
an autarky on `ψ`, then `t` is an autarky on every clause in `I(f)` (`InResClosure f`). -/
theorem lemma2_8_autarky_closure {n : Nat} {f : BoolFunc n} {ψ : CNF n} {t : PartialAssign n}
    (hrep : cnfRep ψ f) (haut : IsAutarky t ψ) :
    ∀ c : HClause n, InResClosure f c → IsAutarkyClause t c := by
  intro c hc
  induction hc with
  | @prime p hp =>
    let φ : Fin ψ.length → HClause n := fun i => ψ[i.val]
    have hφ_wf : ∀ i, (φ i).WF := fun i => hrep.1 (φ i) (List.getElem_mem i.isLt)
    have hφ_eval : ∀ u : BoolVec n, CNF.eval (List.ofFn φ) u = f u := fun u => by
      rw [ofFn_getElem_eq ψ, hrep.2 u]
    have hp' : IsPrimeImplicate (fun u => CNF.eval (List.ofFn φ) u) p :=
      ⟨⟨hp.1.1, fun u hu => hp.1.2 u ((hφ_eval u).symm.trans hu)⟩,
       fun c' hc' hi' hs' => hp.2 c' hc' ⟨hi'.1, fun u hu => hi'.2 u ((hφ_eval u).trans hu)⟩ hs'⟩
    obtain ⟨T, hTv, _, heqv, _⟩ := lemma2_1_prime_implicate φ hφ_wf hp'
    have haut_root := idxResTree_autarkyClause
      (fun i => haut (φ i) (List.getElem_mem i.isLt)) T hTv
    exact autarkyClause_of_eqv heqv haut_root
  | resolve hres _ _ ih1 ih2 => exact autarkyClause_resolve hres ih1 ih2
  | eqv heq _ _ ih => exact autarkyClause_of_eqv heq ih

/-- **Corollary 2.9 (Autarky Transfer to `I(f)` Representations):** if `t` is an autarky on a
representation `ψ` of `f` and `φ ⊆ I(f)`, then `t` is an autarky on `φ`. -/
theorem corollary2_9_autarky_rep {n : Nat} {f : BoolFunc n} {ψ φ : CNF n} {t : PartialAssign n}
    (hrep : cnfRep ψ f) (haut : IsAutarky t ψ) (hI : ∀ c ∈ φ, InResClosure f c) :
    IsAutarky t φ :=
  fun c hc => lemma2_8_autarky_closure hrep haut c (hI c hc)

private def isAutarkyB {n : Nat} (t : PartialAssign n) (φ : CNF n) : Bool :=
  φ.all fun c => !(List.finRange n).any (fun i => t.dom i && clauseHasVar c i) || t.satClause c

private theorem isAutarkyB_eq_true_iff {n : Nat} {t : PartialAssign n} {φ : CNF n} :
    isAutarkyB t φ = true ↔ IsAutarky t φ := by
  dsimp only [isAutarkyB, IsAutarky, IsAutarkyClause]
  rw [List.all_eq_true]
  constructor
  · intro h c hc ⟨i, hdom, hvar⟩
    have hc' := h c hc
    rw [Bool.or_eq_true] at hc'
    rcases hc' with hn | hs
    · exfalso
      have ha : (List.finRange n).any (fun j => t.dom j && clauseHasVar c j) = true :=
        List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hdom, hvar]⟩
      rw [ha] at hn; cases hn
    · exact hs
  · intro h c hc
    rw [Bool.or_eq_true]
    cases hs : t.satClause c
    · left
      cases ha : (List.finRange n).any (fun j => t.dom j && clauseHasVar c j)
      · rfl
      · exfalso
        obtain ⟨i, _, hi⟩ := List.any_eq_true.mp ha
        rw [Bool.and_eq_true] at hi
        have := h c hc ⟨i, hi.1, hi.2⟩; rw [hs] at this; cases this
    · right; rfl

private def cor29Psi : CNF 3 := [⟨[⟨0, by decide⟩, ⟨1, by decide⟩], []⟩, ⟨[⟨2, by decide⟩], []⟩]
private def cor29Phi : CNF 3 :=
  [⟨[⟨0, by decide⟩, ⟨1, by decide⟩], []⟩, ⟨[⟨2, by decide⟩, ⟨1, by decide⟩], []⟩,
   ⟨[⟨2, by decide⟩], [⟨1, by decide⟩]⟩]
private def cor29Assign : PartialAssign 3 := fun i => if i = ⟨1, by decide⟩ then some true else none

/-- **Counterexample to Unguarded `Corollary 2.9`:** `ψ = (x ∨ y) ∧ z` and
`φ = (x ∨ y) ∧ (z ∨ y) ∧ (z ∨ ¬y)` are semantically equivalent, `t(y) = 1` is an autarky on `ψ`,
yet `t` is not an autarky on `φ` (because `(z ∨ ¬y) ∉ I(f)`). -/
theorem cor2_9_non_If_counterexample :
    cor29Psi.WF ∧ cor29Phi.WF ∧ cnfEquiv cor29Psi cor29Phi ∧
      IsAutarky cor29Assign cor29Psi ∧ ¬ IsAutarky cor29Assign cor29Phi := by
  refine ⟨cnfWFB_eq_true_iff.mp (by decide), cnfWFB_eq_true_iff.mp (by decide),
    by decide, isAutarkyB_eq_true_iff.mp (by decide), fun haut => ?_⟩
  have hsat := haut ⟨[⟨2, by decide⟩], [⟨1, by decide⟩]⟩ (by simp [cor29Phi])
    ⟨⟨1, by decide⟩, by decide, by decide⟩
  have hf : cor29Assign.satClause ⟨[⟨2, by decide⟩], [⟨1, by decide⟩]⟩ = false := by decide
  rw [hf] at hsat; cases hsat

/-- The `t`-avoiding subset `X_t = {C ∈ I(f) | ∀ i ∈ dom(t), ¬clauseHasVar C i}` of `I(f)`. -/
def autarkyExclusiveSet {n : Nat} (f : BoolFunc n) (t : PartialAssign n) : HClause n → Prop :=
  fun c => InResClosure f c ∧ ∀ i : Fin n, t.dom i = true → clauseHasVar c i = false

/-- **Lemma 2.10 (Part 1, Exclusivity of `X_t`):** when `t` is an autarky on a representation `ψ`
of `f`, `X_t` is an exclusive set of `f`. -/
theorem lemma2_10_exclusive_set {n : Nat} {f : BoolFunc n} {ψ : CNF n} {t : PartialAssign n}
    (hrep : cnfRep ψ f) (haut : IsAutarky t ψ) :
    IsExclusiveSet f (autarkyExclusiveSet f t) := by
  refine ⟨fun _ hc => hc.1, ?_, ?_⟩
  · intro c₁ c₂ heq hwf ⟨hc1, hdisj⟩
    refine ⟨InResClosure.eqv heq hwf hc1, fun i hdom => ?_⟩
    rw [← clauseHasVar_of_eqv heq i]
    exact hdisj i hdom
  · intro x c₁ c₂ hres hc1 hc2 ⟨_, hdisj⟩
    have hnot_x : t.dom x = false := by
      cases hdx : t.dom x
      · rfl
      · exfalso
        obtain ⟨k, hdk, hkvar, _⟩ := autarky_sat_survives_resolve hres
          (lemma2_8_autarky_closure hrep haut c₁ hc1)
          (lemma2_8_autarky_closure hrep haut c₂ hc2) hdx
        rw [hdisj k hdk] at hkvar; cases hkvar
    refine ⟨⟨hc1, fun i hdom => ?_⟩, ⟨hc2, fun i hdom => ?_⟩⟩
    · cases hv : clauseHasVar c₁ i
      · rfl
      · exfalso
        have hix : i ≠ x := fun h => by subst h; rw [hnot_x] at hdom; cases hdom
        have hvres := (resolveClause_hasVar_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inl hv, hix⟩
        rw [hdisj i hdom] at hvres; cases hvres
    · cases hv : clauseHasVar c₂ i
      · rfl
      · exfalso
        have hix : i ≠ x := fun h => by subst h; rw [hnot_x] at hdom; cases hdom
        have hvres := (resolveClause_hasVar_iff (c₁ := c₁) (c₂ := c₂)).mpr ⟨Or.inr hv, hix⟩
        rw [hdisj i hdom] at hvres; cases hvres

/-- **Repaired Lemma 2.10 (Semantic Autarky Equivalence, Unconditional):** without assuming
`ψ ⊆ I(f)`, if `t` is an autarky on a representation `ψ` of `f`, then `ψ(t)` is semantically
equivalent to `I(f) ∩ X_t`. -/
theorem lemma2_10_autarky_semantic {n : Nat} {f : BoolFunc n} {ψ : CNF n} {t : PartialAssign n}
    (hrep : cnfRep ψ f) (haut : IsAutarky t ψ) (v : BoolVec n) :
    (t.applyCNF ψ).eval v = true ↔ ∀ c : HClause n, autarkyExclusiveSet f t c → c.eval v = true := by
  constructor
  · intro hψt c ⟨hcI, hc_disj⟩
    have hw : ψ.eval (t.override v) = true := by
      rw [← PartialAssign.applyCNF_eval_eq]; exact hψt
    have hf : f (t.override v) = true := (hrep.2 (t.override v)).symm.trans hw
    have hcw : c.eval (t.override v) = true := hcI.isImplicate.2 (t.override v) hf
    have hag : ∀ i : Fin n, clauseHasVar c i = true → v i = t.override v i := fun i hvar => by
      cases hti : t i with
      | none => simp [PartialAssign.override, hti]
      | some _ =>
        have hdom : t.dom i = true := by simp [PartialAssign.dom, hti]
        have hf := hc_disj i hdom
        rw [hf] at hvar; cases hvar
    exact (clause_eval_eq_of_agree hag).trans hcw
  · intro hall
    refine cnf_eval_eq_true_iff.mpr fun c' hc' => ?_
    have hsub := applyCNF_sublist_of_autarky haut
    have hc'_mem : c' ∈ ψ := hsub.subset hc'
    have hc'_imp : IsImplicate f c' :=
      ⟨hrep.1 c' hc'_mem, fun u hu => cnf_eval_eq_true_iff.mp ((hrep.2 u).trans hu) c' hc'_mem⟩
    obtain ⟨p, hp, hpsub⟩ := exists_primeImplicate_subsumes hc'_imp
    have hp_disj : ∀ i : Fin n, t.dom i = true → clauseHasVar p i = false := fun i hdom => by
      cases hv : clauseHasVar p i
      · rfl
      · exfalso
        have hc'_var : clauseHasVar c' i = true := by
          rcases clauseHasVar_eq_true_iff.mp hv with h1 | h2
          · exact clauseHasVar_eq_true_iff.mpr (Or.inl (hpsub.1 i h1))
          · exact clauseHasVar_eq_true_iff.mpr (Or.inr (hpsub.2 i h2))
        have hdisj' := PartialAssign.applyCNF_disjoint_dom t ψ hc' hdom
        rw [hdisj'] at hc'_var; cases hc'_var
    have hp_eval : p.eval v = true := hall p ⟨InResClosure.prime hp, hp_disj⟩
    exact clause_eval_of_subsumes hpsub hp_eval

/-- **Direct Autarky Transfer (`φ(t) ≡ ψ(t)`):** if `φ` and `ψ` represent the same function and
`t` is an autarky on both, then `φ(t)` and `ψ(t)` are semantically equivalent (even without
`ψ ⊆ I(f)`). -/
theorem applyCNF_equiv_of_autarky {n : Nat} {f : BoolFunc n} {φ ψ : CNF n} {t : PartialAssign n}
    (hrepφ : cnfRep φ f) (hrepψ : cnfRep ψ f) (hautφ : IsAutarky t φ) (hautψ : IsAutarky t ψ) :
    cnfEquiv (t.applyCNF φ) (t.applyCNF ψ) := fun v => by
  cases h1 : (t.applyCNF φ).eval v <;> cases h2 : (t.applyCNF ψ).eval v
  · rfl
  · exfalso
    have ht1 := (lemma2_10_autarky_semantic hrepφ hautφ v).mpr
      ((lemma2_10_autarky_semantic hrepψ hautψ v).mp h2)
    rw [h1] at ht1; cases ht1
  · exfalso
    have ht2 := (lemma2_10_autarky_semantic hrepψ hautψ v).mpr
      ((lemma2_10_autarky_semantic hrepφ hautφ v).mp h1)
    rw [h2] at ht2; cases ht2
  · rfl

private def lem210BadClause : HClause 3 := ⟨[⟨1, by decide⟩], [⟨0, by decide⟩]⟩
private def lem210Psi : CNF 3 :=
  [⟨[⟨0, by decide⟩], []⟩, lem210BadClause, ⟨[⟨2, by decide⟩], []⟩]
private def lem210Assign : PartialAssign 3 := fun i => if i = ⟨2, by decide⟩ then some true else none

/-- **Refutation of Literal `ψ(t) = ψ ∩ X` in `Lemma 2.10`:** for `ψ = x ∧ (¬x ∨ y) ∧ z` and
autarky `t(z) = 1`, clause `(¬x ∨ y)` belongs to `ψ(t)` yet is not in `I(f)` (hence not in `X_t`),
while `ψ(t) ≡ I(f) ∩ X_t` still holds by `lemma2_10_autarky_semantic`. -/
theorem lemma2_10_literal_eq_refutation :
    let f : BoolFunc 3 := fun v => lem210Psi.eval v
    lem210Psi.WF ∧ IsAutarky lem210Assign lem210Psi ∧
      lem210BadClause ∈ lem210Assign.applyCNF lem210Psi ∧
      ¬ InResClosure f lem210BadClause ∧ ¬ autarkyExclusiveSet f lem210Assign lem210BadClause := by
  intro f
  have hwf : lem210Psi.WF := cnfWFB_eq_true_iff.mp (by decide)
  have haut : IsAutarky lem210Assign lem210Psi := isAutarkyB_eq_true_iff.mp (by decide)
  have hmem : lem210BadClause ∈ lem210Assign.applyCNF lem210Psi := by
    rw [applyCNF_eq_filter_of_autarky haut]
    exact List.mem_filter.mpr ⟨by simp [lem210Psi], by decide⟩
  have hneg_nil : ∀ c : HClause 3, InResClosure f c → c.neg = [] := by
    intro c hc
    induction hc with
    | @prime p hp =>
      rcases HClause.eval_eq_true_iff.mp (hp.1.2 (allOnes 3) (by decide)) with ⟨i, hip, _⟩ | ⟨i, _, hvi⟩
      · let ui : HClause 3 := ⟨[i], []⟩
        have hui_wf : ui.WF := ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
          List.nodup_nil, fun _ _ hj => List.not_mem_nil hj⟩
        have hui_imp : IsImplicate f ui := ⟨hui_wf, fun v hv => by
          have h0 : v ⟨0, by decide⟩ = true := by
            simpa [HClause.eval] using cnf_eval_eq_true_iff.mp hv ⟨[⟨0, by decide⟩], []⟩ (by simp [lem210Psi])
          have h2 : v ⟨2, by decide⟩ = true := by
            simpa [HClause.eval] using cnf_eval_eq_true_iff.mp hv ⟨[⟨2, by decide⟩], []⟩ (by simp [lem210Psi])
          have h1 : v ⟨1, by decide⟩ = true := by
            have hcb := cnf_eval_eq_true_iff.mp hv lem210BadClause (by simp [lem210Psi])
            simp only [lem210BadClause, HClause.eval, List.any_cons, List.any_nil, Bool.or_false] at hcb
            rw [Bool.or_eq_true] at hcb
            rcases hcb with h | h
            · exact h
            · simp only [h0, Bool.not_true] at h; cases h
          have hvi : v i = true := by
            rcases i with ⟨iv, ilt⟩; match iv, ilt with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2
          simp [ui, HClause.eval, hvi]⟩
        have hback := isPrimeImplicate_minimal hp hui_imp
          ⟨fun j hj => by simp only [ui, List.mem_singleton] at hj; subst hj; exact hip,
           fun _ hj => absurd hj List.not_mem_nil⟩
        cases hpn : p.neg with
        | nil => rfl
        | cons a _ => exact absurd (hback.2 a (hpn ▸ List.mem_cons_self ..)) List.not_mem_nil
      · simp [allOnes] at hvi
    | resolve hres _ _ _ ih2 =>
      have hmem := hres.2.2.2.1; rw [ih2] at hmem; exact absurd hmem List.not_mem_nil
    | @eqv _ c₂ heq _ _ ih =>
      cases hcn : c₂.neg with
      | nil => rfl
      | cons a _ => exact absurd (ih ▸ (heq.2 a).mpr (hcn ▸ List.mem_cons_self ..)) List.not_mem_nil
  have hnot : ¬ InResClosure f lem210BadClause := fun hc => by
    have h := hneg_nil lem210BadClause hc; simp [lem210BadClause] at h
  exact ⟨hwf, haut, hmem, hnot, fun h => hnot h.1⟩


/-! ## Section 3: Finite Hall's Marriage Theorem (`Theorem 2.11`, `§2.5`) -/

/-- Neighborhood indicator `Γ(S)` in a bipartite graph `adj : Fin m → Fin n → Bool`. -/
def nbr {m n : Nat} (adj : Fin m → Fin n → Bool) (S : Fin m → Bool) : Fin n → Bool :=
  fun j => (List.finRange m).any (fun i => S i && adj i j)

/-- Characterization of `nbr adj S j = true`. -/
theorem nbr_eq_true_iff {m n : Nat} {adj : Fin m → Fin n → Bool} {S : Fin m → Bool}
    {j : Fin n} : nbr adj S j = true ↔ ∃ i : Fin m, S i = true ∧ adj i j = true := by
  dsimp only [nbr]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩
    rw [Bool.and_eq_true] at hi
    exact ⟨i, hi.1, hi.2⟩
  · rintro ⟨i, hS, ha⟩
    exact ⟨i, List.mem_finRange i, by simp [hS, ha]⟩

private theorem nodup_getElem_inj {α : Type _} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    obtain ⟨hx, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hx
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    obtain ⟨hx, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hx
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    obtain ⟨_, hxs⟩ := List.nodup_cons.mp hnd
    exact congrArg Nat.succ (nodup_getElem_inj hxs _ _ heq)

private theorem nodup_map_of_injective {α β : Type _} {f : α → β}
    (hf : Function.Injective f) : ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    obtain ⟨ha, has⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_of_injective hf has⟩
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    exact ha (hf heq ▸ hb)

private theorem countFin_eq_filter_length {n : Nat} (p : Fin n → Bool) :
    countFin p = ((List.finRange n).filter p).length := by
  dsimp only [countFin]
  rw [List.countP_eq_length_filter]

private theorem countFin_or_le {n : Nat} (p q : Fin n → Bool) :
    countFin (fun i => p i || q i) ≤ countFin p + countFin q := by
  dsimp only [countFin]
  induction (List.finRange n) with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

private theorem countFin_or_disj {n : Nat} {p q : Fin n → Bool}
    (hdisj : ∀ i : Fin n, p i = true → q i = false) :
    countFin (fun i => p i || q i) = countFin p + countFin q := by
  suffices h : ∀ l : List (Fin n), (∀ i ∈ l, p i = true → q i = false) →
      l.countP (fun i => p i || q i) = l.countP p + l.countP q from
    h (List.finRange n) (fun i _ => hdisj i)
  intro l hl
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons]
    have ha := hl a (List.mem_cons_self ..)
    have has := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    cases hp : p a
    · cases hq : q a <;> simp [has] <;> omega
    · rw [ha hp]; simp [has]; omega

private theorem countFin_eq_of_image {k m : Nat} {f : Fin k → Fin m} (hf : Function.Injective f)
    (T : Fin k → Bool) :
    countFin T = countFin (fun i => (List.finRange k).any (fun a => T a && decide (f a = i))) := by
  let S : Fin m → Bool := fun i => (List.finRange k).any (fun a => T a && decide (f a = i))
  change countFin T = countFin S
  let L₁ := ((List.finRange k).filter T).map f
  let L₂ := (List.finRange m).filter S
  have hnd1 : L₁.Nodup := nodup_map_of_injective hf ((List.nodup_finRange k).filter _)
  have hnd2 : L₂.Nodup := (List.nodup_finRange m).filter _
  have hsub1 : ∀ i ∈ L₁, i ∈ L₂ := fun i hi => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    have hTa := (List.mem_filter.mp ha).2
    refine List.mem_filter.mpr ⟨List.mem_finRange (f a), List.any_eq_true.mpr ?_⟩
    exact ⟨a, List.mem_finRange a, by simp [hTa]⟩
  have hsub2 : ∀ i ∈ L₂, i ∈ L₁ := fun i hi => by
    have hSi := (List.mem_filter.mp hi).2
    obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hSi
    rw [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_finRange a, ha.1⟩, ha.2⟩
  have h1 : L₁.length ≤ L₂.length := nodup_length_le_of_subset hnd1 hsub1
  have h2 : L₂.length ≤ L₁.length := nodup_length_le_of_subset hnd2 hsub2
  have hL1 : L₁.length = countFin T := by
    dsimp only [L₁]
    rw [List.length_map, ← countFin_eq_filter_length]
  have hL2 : L₂.length = countFin S := (countFin_eq_filter_length S).symm
  omega

private theorem countFin_cases_false {m : Nat} (S : Fin m → Bool) :
    countFin (Fin.cases false S) = countFin S := by
  let L₁ := ((List.finRange m).filter S).map Fin.succ
  let L₂ := (List.finRange (m + 1)).filter (Fin.cases false S)
  have hnd1 : L₁.Nodup :=
    nodup_map_of_injective (fun _ _ h => Fin.succ_inj.mp h) ((List.nodup_finRange m).filter _)
  have hnd2 : L₂.Nodup := (List.nodup_finRange (m + 1)).filter _
  have hL1_len : L₁.length = countFin S := by
    dsimp only [L₁]; rw [List.length_map, ← countFin_eq_filter_length]
  have hL2_len : L₂.length = countFin (Fin.cases false S) := (countFin_eq_filter_length _).symm
  have hs1 : ∀ i ∈ L₁, i ∈ L₂ := fun i hi => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    exact List.mem_filter.mpr ⟨List.mem_finRange _, (List.mem_filter.mp ha).2⟩
  have hs2 : ∀ i ∈ L₂, i ∈ L₁ := fun i hi => by
    have hci := (List.mem_filter.mp hi).2
    cases i using Fin.cases with
    | zero => simp at hci
    | succ a => exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_finRange a, hci⟩, rfl⟩
  have h1 := nodup_length_le_of_subset hnd1 hs1
  have h2 := nodup_length_le_of_subset hnd2 hs2
  omega

private theorem countFin_single {n : Nat} (j₀ : Fin n) :
    countFin (fun j : Fin n => decide (j = j₀)) = 1 := by
  let L := (List.finRange n).filter (fun j : Fin n => decide (j = j₀))
  have h1 : [j₀].length ≤ L.length := nodup_length_le_of_subset
    (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true rfl⟩
  have h2 : L.length ≤ [j₀].length := nodup_length_le_of_subset
    ((List.nodup_finRange n).filter _) fun x hx => by
      have he := of_decide_eq_true (List.mem_filter.mp hx).2
      subst he; exact List.mem_singleton.mpr rfl
  have hL : L.length = countFin (fun j : Fin n => decide (j = j₀)) :=
    (countFin_eq_filter_length _).symm
  simp only [List.length_singleton] at h1 h2
  omega

private theorem hall_strong_aux :
    ∀ m : Nat, ∀ (n : Nat) (adj : Fin m → Fin n → Bool),
      (∀ S : Fin m → Bool, countFin S ≤ countFin (nbr adj S)) →
      ∃ M : Fin m → Fin n, IsBipMatching adj M := by
  intro m
  refine Nat.strongRecOn m fun m ih n adj hHall => ?_
  cases m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m' =>
    by_cases htight : ∃ S₀ : Fin (m' + 1) → Bool,
        0 < countFin S₀ ∧ countFin S₀ < m' + 1 ∧ countFin S₀ = countFin (nbr adj S₀)
    · obtain ⟨S₀, hk1_pos, hk1_lt, hS0_eq⟩ := htight
      let L₁ := (List.finRange (m' + 1)).filter S₀
      let L₂ := (List.finRange (m' + 1)).filter (fun i => !S₀ i)
      let k₁ := L₁.length
      let k₂ := L₂.length
      have hk1_eq : k₁ = countFin S₀ := (countFin_eq_filter_length S₀).symm
      have hk2_eq : k₂ = countFin (fun i => !S₀ i) :=
        (countFin_eq_filter_length (fun i => !S₀ i)).symm
      have hsum : k₁ + k₂ = m' + 1 := by
        rw [hk1_eq, hk2_eq]; exact countFin_add_compl S₀
      have hk1_lt' : k₁ < m' + 1 := hk1_eq ▸ hk1_lt
      have hk2_lt : k₂ < m' + 1 := by omega
      have hk1_pos' : 0 < k₁ := hk1_eq ▸ hk1_pos
      let idx₁ : Fin k₁ → Fin (m' + 1) := fun a => L₁[a.val]
      let idx₂ : Fin k₂ → Fin (m' + 1) := fun b => L₂[b.val]
      have hnd1 : L₁.Nodup := (List.nodup_finRange (m' + 1)).filter _
      have hnd2 : L₂.Nodup := (List.nodup_finRange (m' + 1)).filter _
      have hinj1 : Function.Injective idx₁ := fun a₁ a₂ heq =>
        Fin.ext (nodup_getElem_inj hnd1 a₁.isLt a₂.isLt heq)
      have hinj2 : Function.Injective idx₂ := fun b₁ b₂ heq =>
        Fin.ext (nodup_getElem_inj hnd2 b₁.isLt b₂.isLt heq)
      have hS1_mem : ∀ a : Fin k₁, S₀ (idx₁ a) = true := fun a =>
        (List.mem_filter.mp (List.getElem_mem a.isLt)).2
      have hS2_mem : ∀ b : Fin k₂, S₀ (idx₂ b) = false := fun b => by
        have hm := (List.mem_filter.mp (List.getElem_mem b.isLt)).2
        dsimp only [idx₂]
        cases hs : S₀ L₂[b.val] with | false => rfl | true => simp [hs] at hm
      let adj₁ : Fin k₁ → Fin n → Bool := fun a j => adj (idx₁ a) j
      have hHall1 : ∀ T₁ : Fin k₁ → Bool, countFin T₁ ≤ countFin (nbr adj₁ T₁) := fun T₁ => by
        let S₁ : Fin (m' + 1) → Bool :=
          fun i => (List.finRange k₁).any (fun a => T₁ a && decide (idx₁ a = i))
        have hnbr : ∀ j : Fin n, nbr adj S₁ j = nbr adj₁ T₁ j := fun j => by
          cases h1 : nbr adj S₁ j <;> cases h2 : nbr adj₁ T₁ j
          · rfl
          · exfalso
            obtain ⟨a, hTa, hadj⟩ := nbr_eq_true_iff.mp h2
            have hSa : S₁ (idx₁ a) = true := by
              dsimp only [S₁]; exact List.any_eq_true.mpr ⟨a, List.mem_finRange a, by simp [hTa]⟩
            have ht := nbr_eq_true_iff.mpr ⟨idx₁ a, hSa, hadj⟩
            rw [h1] at ht; cases ht
          · exfalso
            obtain ⟨i, hSi, hadj⟩ := nbr_eq_true_iff.mp h1
            obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hSi
            rw [Bool.and_eq_true, decide_eq_true_eq] at ha
            have hadj1 : adj₁ a j = true := by
              change adj (idx₁ a) j = true; rw [ha.2]; exact hadj
            have ht := nbr_eq_true_iff.mpr ⟨a, ha.1, hadj1⟩
            rw [h2] at ht; cases ht
          · rfl
        rw [countFin_eq_of_image hinj1 T₁, ← countFin_congr hnbr]; exact hHall S₁
      obtain ⟨M₁, hM1⟩ := ih k₁ hk1_lt' n adj₁ hHall1
      let adj₂ : Fin k₂ → Fin n → Bool := fun b j => !nbr adj S₀ j && adj (idx₂ b) j
      have hHall2 : ∀ T₂ : Fin k₂ → Bool, countFin T₂ ≤ countFin (nbr adj₂ T₂) := fun T₂ => by
        let S₂ : Fin (m' + 1) → Bool :=
          fun i => (List.finRange k₂).any (fun b => T₂ b && decide (idx₂ b = i))
        have hdisjS : ∀ i : Fin (m' + 1), S₀ i = true → S₂ i = false := fun i hS0i => by
          cases hS2i : S₂ i; rfl
          obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hS2i
          rw [Bool.and_eq_true, decide_eq_true_eq] at hb
          have hf := hS2_mem b; rw [hb.2, hS0i] at hf; cases hf
        have hnbr_sub : ∀ j : Fin n, nbr adj (fun i => S₀ i || S₂ i) j = true →
            (nbr adj S₀ j || nbr adj₂ T₂ j) = true := fun j hj => by
          obtain ⟨i, hi, hadj⟩ := nbr_eq_true_iff.mp hj
          rw [Bool.or_eq_true] at hi ⊢
          rcases hi with hS0i | hS2i
          · exact Or.inl (nbr_eq_true_iff.mpr ⟨i, hS0i, hadj⟩)
          · cases hnb : nbr adj S₀ j
            · obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hS2i
              rw [Bool.and_eq_true, decide_eq_true_eq] at hb
              exact Or.inr (nbr_eq_true_iff.mpr ⟨b, hb.1, by dsimp only [adj₂]; rw [hnb]; simpa [hb.2] using hadj⟩)
            · exact Or.inl rfl
        have hc2 : countFin T₂ = countFin S₂ := countFin_eq_of_image hinj2 T₂
        have hsumS : countFin (fun i => S₀ i || S₂ i) = countFin S₀ + countFin S₂ := countFin_or_disj hdisjS
        have hHu := hHall (fun i => S₀ i || S₂ i); have hmn := countFin_mono hnbr_sub
        have hor := countFin_or_le (nbr adj S₀) (nbr adj₂ T₂)
        have hkb : k₁ = countFin (nbr adj S₀) := hk1_eq.trans hS0_eq
        omega
      obtain ⟨M₂, hM2⟩ := ih k₂ hk2_lt n adj₂ hHall2
      let M : Fin (m' + 1) → Fin n := fun i =>
        match (List.finRange k₁).find? (fun a => decide (idx₁ a = i)) with
        | some a => M₁ a
        | none => match (List.finRange k₂).find? (fun b => decide (idx₂ b = i)) with
          | some b => M₂ b
          | none => M₁ ⟨0, hk1_pos'⟩
      have hM1_nbr : ∀ a : Fin k₁, nbr adj S₀ (M₁ a) = true := fun a =>
        nbr_eq_true_iff.mpr ⟨idx₁ a, hS1_mem a, hM1.1 a⟩
      have hM2_nbr : ∀ b : Fin k₂, nbr adj S₀ (M₂ b) = false := fun b => by
        have h := hM2.1 b; dsimp only [adj₂] at h; rw [Bool.and_eq_true] at h
        cases hnb : nbr adj S₀ (M₂ b); rfl; simp [hnb] at h
      have hM_spec : ∀ i : Fin (m' + 1),
          (∃ a : Fin k₁, idx₁ a = i ∧ M i = M₁ a) ∨ (∃ b : Fin k₂, idx₂ b = i ∧ M i = M₂ b) := fun i => by
        dsimp only [M]
        cases hf1 : (List.finRange k₁).find? (fun a => decide (idx₁ a = i)) with
        | some a => exact Or.inl ⟨a, of_decide_eq_true (List.find?_some (p := fun a => decide (idx₁ a = i)) hf1), rfl⟩
        | none =>
          have hS0f : S₀ i = false := by
            cases hs : S₀ i with
            | false => rfl
            | true =>
              have hmem : i ∈ L₁ := List.mem_filter.mpr ⟨List.mem_finRange i, hs⟩
              obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
              have hnone := List.find?_eq_none.mp hf1 ⟨k, hk⟩ (List.mem_finRange _)
              dsimp only [idx₁] at hnone; rw [decide_eq_true heq] at hnone; contradiction
          have hmem2 : i ∈ L₂ := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hS0f]⟩
          obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem2
          cases hf2 : (List.finRange k₂).find? (fun b => decide (idx₂ b = i)) with
          | some b => exact Or.inr ⟨b, of_decide_eq_true (List.find?_some (p := fun b => decide (idx₂ b = i)) hf2), rfl⟩
          | none =>
            have hnone := List.find?_eq_none.mp hf2 ⟨k, hk⟩ (List.mem_finRange _)
            dsimp only [idx₂] at hnone; rw [decide_eq_true heq] at hnone; contradiction
      refine ⟨M, fun i => ?_, fun i₁ i₂ heq => ?_⟩
      · rcases hM_spec i with ⟨a, rfl, hMi⟩ | ⟨b, rfl, hMi⟩
        · rw [hMi]; exact hM1.1 a
        · rw [hMi]; have h := hM2.1 b; dsimp only [adj₂] at h; rw [Bool.and_eq_true] at h; exact h.2
      · rcases hM_spec i₁ with ⟨a₁, rfl, hM1i⟩ | ⟨b₁, rfl, hM1i⟩ <;>
            rcases hM_spec i₂ with ⟨a₂, rfl, hM2i⟩ | ⟨b₂, rfl, hM2i⟩
        · rw [hM1i, hM2i] at heq; exact congrArg idx₁ (hM1.2 heq)
        · rw [hM1i, hM2i] at heq; have h1 := hM1_nbr a₁; rw [heq, hM2_nbr b₂] at h1; cases h1
        · rw [hM1i, hM2i] at heq; have h1 := hM2_nbr b₁; rw [heq, hM1_nbr a₂] at h1; cases h1
        · rw [hM1i, hM2i] at heq; exact congrArg idx₂ (hM2.2 heq)
    · have hslack : ∀ S : Fin (m' + 1) → Bool,
          0 < countFin S → countFin S < m' + 1 → countFin S + 1 ≤ countFin (nbr adj S) := fun S hp hl => by
        have hle := hHall S; have hne : countFin S ≠ countFin (nbr adj S) := fun he => htight ⟨S, hp, hl, he⟩
        omega
      let S₀ : Fin (m' + 1) → Bool := fun i => decide (i = 0)
      have hc0 : countFin S₀ = 1 := countFin_single 0
      have hnb0 : 1 ≤ countFin (nbr adj S₀) := by have := hHall S₀; omega
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, nbr adj S₀ j₀ = true :=
        Classical.byContradiction fun hnone => by
          have hz : countFin (nbr adj S₀) = 0 := countFin_eq_zero_iff.mpr fun j => by
            cases h : nbr adj S₀ j; rfl; exact absurd ⟨j, h⟩ hnone
          omega
      obtain ⟨i₀, hi₀, hadj0⟩ := nbr_eq_true_iff.mp hj₀
      have hi0_eq : i₀ = 0 := of_decide_eq_true hi₀; subst hi0_eq
      let adj' : Fin m' → Fin n → Bool := fun i j => decide (j ≠ j₀) && adj i.succ j
      have hHall' : ∀ S' : Fin m' → Bool, countFin S' ≤ countFin (nbr adj' S') := fun S' => by
        cases hc' : countFin S' with
        | zero => omega
        | succ _ =>
          let S : Fin (m' + 1) → Bool := Fin.cases false S'
          have hcS : countFin S = countFin S' := countFin_cases_false S'
          have hsl := hslack S (by omega) (by have := countFin_le S'; omega)
          have hsub : ∀ j : Fin n, nbr adj S j = true → (nbr adj' S' j || decide (j = j₀)) = true := fun j hj => by
            obtain ⟨i, hSi, hadji⟩ := nbr_eq_true_iff.mp hj
            rw [Bool.or_eq_true]
            by_cases hjj0 : j = j₀
            · exact Or.inr (decide_eq_true hjj0)
            · cases i using Fin.cases with
              | zero => simp [S] at hSi
              | succ i' => exact Or.inl (nbr_eq_true_iff.mpr ⟨i', hSi, by dsimp only [adj']; simp [hjj0, hadji]⟩)
          have hle1 := countFin_mono hsub
          have hle2 := countFin_or_le (nbr adj' S') (fun j => decide (j = j₀))
          rw [countFin_single j₀] at hle2; omega
      obtain ⟨M', hM'⟩ := ih m' (Nat.lt_succ_self m') n adj' hHall'
      refine ⟨Fin.cases j₀ M', fun i => ?_, fun i₁ i₂ heq => ?_⟩
      · cases i using Fin.cases with
        | zero => exact hadj0
        | succ i' => have h := hM'.1 i'; dsimp only [adj'] at h; rw [Bool.and_eq_true] at h; exact h.2
      · cases i₁ using Fin.cases <;> cases i₂ using Fin.cases
        · rfl
        · rename_i i₂'; have h := hM'.1 i₂'; dsimp only [adj'] at h
          rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd heq.symm h.1
        · rename_i i₁'; have h := hM'.1 i₁'; dsimp only [adj'] at h
          rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd heq h.1
        · exact congrArg Fin.succ (hM'.2 heq)

/-- **Theorem 2.11 (Hall's Marriage Theorem):** a finite bipartite graph `adj : Fin m → Fin n → Bool`
possesses a left-saturating matching iff every left subset `S` has neighborhood at least `|S|`. -/
theorem theorem2_11_hall {m n : Nat} (adj : Fin m → Fin n → Bool) :
    (∃ M : Fin m → Fin n, IsBipMatching adj M) ↔
      ∀ S : Fin m → Bool, countFin S ≤ countFin (nbr adj S) := by
  constructor
  · rintro ⟨M, hM⟩ S
    let L₁ := (List.finRange m).filter S
    let L₂ := (List.finRange n).filter (nbr adj S)
    have hnd : (L₁.map M).Nodup := nodup_map_of_injective hM.2 ((List.nodup_finRange m).filter _)
    have hsub : ∀ j ∈ L₁.map M, j ∈ L₂ := fun j hj => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      have hSi := (List.mem_filter.mp hi).2
      exact List.mem_filter.mpr ⟨List.mem_finRange (M i), nbr_eq_true_iff.mpr ⟨i, hSi, hM.1 i⟩⟩
    have hle := nodup_length_le_of_subset hnd hsub
    rw [List.length_map, ← countFin_eq_filter_length S, ← countFin_eq_filter_length] at hle
    exact hle
  · exact hall_strong_aux m n adj

/-- Hall's condition characterization of matched indexed CNFs (`IsMatchedICNF`). -/
theorem isMatchedICNF_iff_hall {m n : Nat} (φ : Fin m → HClause n) :
    IsMatchedICNF φ ↔ ∀ S : Fin m → Bool, countFin S ≤ countFin (nbr (icnfAdj φ) S) :=
  theorem2_11_hall (icnfAdj φ)


/-! ## Section 4: Closure Counterexamples and Complexity Reductions (`§3`) -/

private theorem not_matched_of_hall_all {n : Nat} (φ : CNF n)
    (hfail : decide (countFin (fun _ : Fin φ.length => true) ≤
      countFin (nbr (icnfAdj fun i : Fin φ.length => φ[i.val]) (fun _ => true))) = false) :
    ¬ IsMatchedCNF φ := fun hm => by
  have htrue : decide (countFin (fun _ : Fin φ.length => true) ≤
      countFin (nbr (icnfAdj fun i : Fin φ.length => φ[i.val]) (fun _ => true))) = true :=
    decide_eq_true ((isMatchedICNF_iff_hall _).mp hm (fun _ => true))
  rw [hfail] at htrue; cases htrue

private def partialAssignExPhi : CNF 3 :=
  [⟨[⟨0, by decide⟩, ⟨1, by decide⟩], [⟨2, by decide⟩]⟩,
   ⟨[⟨0, by decide⟩, ⟨2, by decide⟩], [⟨1, by decide⟩]⟩,
   ⟨[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], []⟩]

private def partialAssignExT : PartialAssign 3 :=
  fun i => if i = ⟨0, by decide⟩ then some false else none

/-- **Partial Assignment Counterexample (`§3`):** `(x ∨ y ∨ ¬z) ∧ (x ∨ ¬y ∨ z) ∧ (x ∨ y ∨ z)`
is matched, yet fixing `x ← false` produces `(y ∨ ¬z) ∧ (¬y ∨ z) ∧ (y ∨ z)`, which is not matched. -/
theorem partial_assign_not_closed_witness :
    partialAssignExPhi.WF ∧ IsMatchedCNF partialAssignExPhi ∧
      ¬ IsMatchedCNF (partialAssignExT.applyCNF partialAssignExPhi) := by
  let M : Fin partialAssignExPhi.length → Fin 3 := fun i => ⟨2 - i.val, by omega⟩
  refine ⟨cnfWFB_eq_true_iff.mp (by decide), ⟨M, fun i => ?_, fun i₁ i₂ h => ?_⟩,
    not_matched_of_hall_all (partialAssignExT.applyCNF partialAssignExPhi) (by decide)⟩
  · revert i; decide
  · dsimp only [M] at h; revert i₁ i₂ h; decide

private def primeIrredExPhi : CNF 3 :=
  [⟨[⟨0, by decide⟩], [⟨1, by decide⟩]⟩, ⟨[⟨1, by decide⟩], [⟨2, by decide⟩]⟩,
   ⟨[⟨2, by decide⟩], [⟨0, by decide⟩]⟩]

private def primeIrredExPsi : CNF 3 :=
  [⟨[⟨0, by decide⟩], [⟨1, by decide⟩]⟩, ⟨[⟨1, by decide⟩], [⟨0, by decide⟩]⟩,
   ⟨[⟨2, by decide⟩], [⟨1, by decide⟩]⟩, ⟨[⟨1, by decide⟩], [⟨2, by decide⟩]⟩]

/-- **Prime & Irredundant Non-Matched Counterexample (`§3`–`§4`):**
`(a ∨ ¬b) ∧ (b ∨ ¬c) ∧ (c ∨ ¬a)` is matched, whereas the logically equivalent prime and
irredundant CNF `(a ∨ ¬b) ∧ (b ∨ ¬a) ∧ (c ∨ ¬b) ∧ (b ∨ ¬c)` has `4` clauses on `3` variables
and is not matched. -/
theorem prime_irred_nonmatched_witness :
    let f : BoolFunc 3 := fun v => primeIrredExPhi.eval v
    primeIrredExPhi.WF ∧ IsMatchedCNF primeIrredExPhi ∧ primeIrredExPsi.WF ∧
      cnfEquiv primeIrredExPhi primeIrredExPsi ∧
      IsPrimeCNF f primeIrredExPsi ∧ IsIrredundantCNF f primeIrredExPsi ∧
      ¬ IsMatchedCNF primeIrredExPsi := by
  have hwf_φ : primeIrredExPhi.WF := cnfWFB_eq_true_iff.mp (by decide)
  have hwf_ψ : primeIrredExPsi.WF := cnfWFB_eq_true_iff.mp (by decide)
  have heqv : cnfEquiv primeIrredExPhi primeIrredExPsi := by decide
  refine ⟨hwf_φ, ⟨fun i => ⟨i.val, by simpa [primeIrredExPhi] using i.isLt⟩, fun i => ?_,
    fun _ _ h => Fin.ext (congrArg Fin.val h)⟩, hwf_ψ, heqv, ⟨hwf_ψ, fun d hd => ?_⟩,
    ⟨⟨hwf_ψ, fun v => (heqv v).symm⟩, fun i => ?_⟩, not_matched_of_hall_all primeIrredExPsi (by decide)⟩
  · revert i; decide
  · simp only [primeIrredExPsi, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  · revert i; decide

/-- **Empty-CNF Guard Necessity (`Theorem 3.1` / `Theorem 3.2`):** when `m = 0`, the fresh
disjunction `D` is the empty clause `⊥`, so `[⊥]` is not matched. -/
theorem thm3_1_empty_cnf_refutation (n : Nat) : ¬ IsMatchedCNF ([⟨[], []⟩] : CNF n) := by
  rintro ⟨M, hM⟩
  have h := hM.1 ⟨0, Nat.zero_lt_one⟩
  simp [icnfAdj, clauseHasVar] at h

/-- Polynomial-time `co-NP` refutation verifier for `MatchedEquivalence`: `v` witnesses `φ ≢ ψ`. -/
def matchedNotEquivVerifier {n : Nat} (φ ψ : CNF n) (v : BoolVec n) : Bool :=
  φ.eval v != ψ.eval v

/-- **Theorem 3.1 (`co-NP` Verifier Completeness):** `φ ≢ ψ` iff a Boolean assignment `v` causes
`matchedNotEquivVerifier φ ψ v` to return `true`. -/
theorem theorem3_1_coNP_verifier {n : Nat} (φ ψ : CNF n) :
    ¬ cnfEquiv φ ψ ↔ ∃ v : BoolVec n, matchedNotEquivVerifier φ ψ v = true := by
  constructor
  · intro hne
    exact Classical.byContradiction fun hnone => hne fun v => by
      have hf : matchedNotEquivVerifier φ ψ v = false := by
        cases hv : matchedNotEquivVerifier φ ψ v; rfl; exact absurd ⟨v, hv⟩ hnone
      simpa [matchedNotEquivVerifier] using hf
  · rintro ⟨v, hv⟩ heq
    have hf : matchedNotEquivVerifier φ ψ v = false := by simp [matchedNotEquivVerifier, heq v]
    rw [hf] at hv; cases hv

/-- Disjunction `D_m = a_0 ∨ ... ∨ a_{m-1}` of `m` fresh variables appended after `n`. -/
def disjAllFresh (n m : Nat) : HClause (n + m) :=
  ⟨(List.finRange m).map (Fin.natAdd n), []⟩

/-- Lift a clause `c` on `n` variables and disjoin `D_m = a_0 ∨ ... ∨ a_{m-1}`. -/
def liftOrFresh {n : Nat} (m : Nat) (c : HClause n) : HClause (n + m) :=
  ⟨c.pos.map (Fin.castAdd m) ++ (disjAllFresh n m).pos, c.neg.map (Fin.castAdd m)⟩

/-- Reduction target `φ = ∧_{i} (C_i ∨ D_m)` used in Theorems 3.1 and 3.2. -/
def matchedPadCNF {n : Nat} (α : CNF n) : CNF (n + α.length) :=
  α.map (liftOrFresh α.length)

private theorem disjAllFresh_WF (n m : Nat) : (disjAllFresh n m).WF :=
  ⟨nodup_map_of_injective (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val h; simp [Fin.natAdd] at this; exact this)) (List.nodup_finRange m),
   List.nodup_nil, fun _ _ h => List.not_mem_nil h⟩

private theorem liftOrFresh_WF {n : Nat} (m : Nat) {c : HClause n} (hc : c.WF) :
    (liftOrFresh m c).WF := by
  have hc_inj : Function.Injective (Fin.castAdd m : Fin n → Fin (n + m)) := fun _ _ h =>
    Fin.ext (by have := congrArg Fin.val h; simpa using this)
  have hdisj : ∀ z₁ ∈ c.pos.map (Fin.castAdd m), ∀ z₂ ∈ (disjAllFresh n m).pos, z₁ ≠ z₂ :=
    fun z₁ hz1 z₂ hz2 heq => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz2
      have hv := congrArg Fin.val heq
      simp [Fin.natAdd] at hv; omega
  refine ⟨List.nodup_append.mpr ⟨nodup_map_of_injective hc_inj hc.1,
    (disjAllFresh_WF n m).1, hdisj⟩, nodup_map_of_injective hc_inj hc.2.1, fun z hz1 hz2 => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz2
  rcases List.mem_append.mp hz1 with hp | hd
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp hp
    exact hc.2.2 i hi ((hc_inj he) ▸ hj)
  · obtain ⟨k, _, he⟩ := List.mem_map.mp hd
    have hv := congrArg Fin.val he; simp [Fin.natAdd] at hv; omega

/-- Every `matchedPadCNF α` is well-formed whenever `α` is well-formed. -/
theorem matchedPadCNF_WF {n : Nat} {α : CNF n} (hα : α.WF) : (matchedPadCNF α).WF := fun c hc => by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact liftOrFresh_WF α.length (hα c₀ hc₀)

/-- Every `matchedPadCNF α` is matched via the fresh matching `C'_k ↦ a_k`. -/
theorem matchedPadCNF_matched {n : Nat} (α : CNF n) : IsMatchedCNF (matchedPadCNF α) := by
  let M : Fin (matchedPadCNF α).length → Fin (n + α.length) :=
    fun k => Fin.natAdd n ⟨k.val, by have h := k.isLt; simp only [matchedPadCNF, List.length_map] at h; exact h⟩
  refine ⟨M, fun k => ?_, fun k₁ k₂ he => ?_⟩
  · dsimp only [icnfAdj]
    apply clauseHasVar_eq_true_iff.mpr; apply Or.inl
    have hk : k.val < α.length := by have h := k.isLt; simp only [matchedPadCNF, List.length_map] at h; exact h
    have hget : (matchedPadCNF α)[k.val] = liftOrFresh α.length α[k.val] := by
      dsimp only [matchedPadCNF]; exact List.getElem_map ..
    rw [hget]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨k.val, hk⟩, List.mem_finRange _, rfl⟩)
  · exact Fin.ext (by have hv := congrArg Fin.val he; simp [M, Fin.natAdd] at hv; exact hv)

private theorem disjAllFresh_eval_iff {n m : Nat} (w : BoolVec (n + m)) :
    (disjAllFresh n m).eval w = true ↔ ∃ k : Fin m, w (Fin.natAdd n k) = true := by
  rw [HClause.eval_eq_true_iff]
  constructor
  · rintro (⟨_, hi, hwi⟩ | ⟨_, hi, _⟩)
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi; exact ⟨k, hwi⟩
    · exact absurd hi List.not_mem_nil
  · rintro ⟨k, hk⟩; exact Or.inl ⟨Fin.natAdd n k, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, hk⟩

private theorem map_liftOrFresh_eval {n m : Nat} (β : CNF n) (w : BoolVec (n + m)) :
    CNF.eval (β.map (liftOrFresh m)) w =
      ((disjAllFresh n m).eval w || β.eval (fun i => w (Fin.castAdd m i))) := by
  let v : BoolVec n := fun i => w (Fin.castAdd m i)
  cases hD : (disjAllFresh n m).eval w
  · simp only [Bool.false_or]
    have hnone : ∀ k : Fin m, w (Fin.natAdd n k) = false := fun k => by
      cases hk : w (Fin.natAdd n k); rfl
      have ht := (disjAllFresh_eval_iff w).mpr ⟨k, hk⟩; rw [hD] at ht; cases ht
    induction β with
    | nil => rfl
    | cons c cs ih =>
      dsimp only [CNF.eval] at ih ⊢
      rw [List.map_cons, List.all_cons, List.all_cons, ih]
      congr 1
      cases hc : c.eval v <;> cases hlc : (liftOrFresh m c).eval w
      · rfl
      · exfalso
        rcases HClause.eval_eq_true_iff.mp hlc with ⟨z, hz, hwz⟩ | ⟨z, hz, hwz⟩
        · rcases List.mem_append.mp hz with hp | hd
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
            have ht : c.eval v = true := HClause.eval_eq_true_iff.mpr (Or.inl ⟨i, hi, hwz⟩)
            rw [hc] at ht; cases ht
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd
            rw [hnone k] at hwz; cases hwz
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
          have ht : c.eval v = true := HClause.eval_eq_true_iff.mpr (Or.inr ⟨i, hi, hwz⟩)
          rw [hc] at ht; cases ht
      · exfalso
        have hlt : (liftOrFresh m c).eval w = true := HClause.eval_eq_true_iff.mpr (by
          rcases HClause.eval_eq_true_iff.mp hc with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
          · exact Or.inl ⟨Fin.castAdd m i, List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩), hvi⟩
          · exact Or.inr ⟨Fin.castAdd m i, List.mem_map.mpr ⟨i, hi, rfl⟩, hvi⟩)
        rw [hlc] at hlt; cases hlt
      · rfl
  · simp only [Bool.true_or]
    obtain ⟨k, hk⟩ := (disjAllFresh_eval_iff w).mp hD
    exact cnf_eval_eq_true_iff.mpr fun c' hc' => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc'
      exact HClause.eval_eq_true_iff.mpr (Or.inl ⟨Fin.natAdd n k,
        List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩), hk⟩)

/-- **Theorem 3.1 (`UNSAT ≤_p MatchedEquivalence`, `m ≥ 1` guard):** for any well-formed CNF `α`
with `1 ≤ α.length`, `matchedPadCNF α` and `[disjAllFresh n α.length]` are well-formed matched
CNFs of polynomial size, and they are equivalent iff `α` is unsatisfiable. -/
theorem theorem3_1_karp_reduction {n : Nat} (α : CNF n) (hα : α.WF) (hm : 1 ≤ α.length) :
    let φ := matchedPadCNF α
    let ψ : CNF (n + α.length) := [disjAllFresh n α.length]
    φ.WF ∧ ψ.WF ∧ IsMatchedCNF φ ∧ IsMatchedCNF ψ ∧
      φ.length = α.length ∧ ψ.length = 1 ∧
      (cnfEquiv φ ψ ↔ ¬ ∃ v : BoolVec n, α.eval v = true) := by
  intro φ ψ
  have hψ_wf : ψ.WF := fun c hc => by
    simp only [ψ, List.mem_singleton] at hc; subst hc; exact disjAllFresh_WF n α.length
  have hψ_m : IsMatchedCNF ψ := by
    let k₀ : Fin α.length := ⟨0, hm⟩
    refine ⟨fun _ => Fin.natAdd n k₀, fun i => ?_, fun i₁ i₂ _ => ?_⟩
    · rcases i with ⟨_ | k, hk⟩
      · dsimp only [icnfAdj, ψ]
        exact clauseHasVar_eq_true_iff.mpr (Or.inl (List.mem_map.mpr ⟨k₀, List.mem_finRange k₀, rfl⟩))
      · dsimp only [ψ] at hk; simp at hk
    · rcases i₁ with ⟨_ | k₁, h1⟩
      · rcases i₂ with ⟨_ | k₂, h2⟩
        · exact Fin.ext rfl
        · dsimp only [ψ] at h2; simp at h2
      · dsimp only [ψ] at h1; simp at h1
  refine ⟨matchedPadCNF_WF hα, hψ_wf, matchedPadCNF_matched α, hψ_m, by simp [φ, matchedPadCNF], rfl, ?_⟩
  constructor
  · intro heqv ⟨v, hv⟩
    let w : BoolVec (n + α.length) := fun z => if h : z.val < n then v ⟨z.val, h⟩ else false
    have hDv : (disjAllFresh n α.length).eval w = false := by
      cases hD : (disjAllFresh n α.length).eval w; rfl
      obtain ⟨k, hk⟩ := (disjAllFresh_eval_iff w).mp hD
      dsimp only [w, Fin.natAdd] at hk; split at hk
      · omega
      · cases hk
    have hv_eq : (fun i : Fin n => w (Fin.castAdd α.length i)) = v :=
      funext fun i => by simp [w, Fin.castAdd, i.isLt]
    have hφ_t : φ.eval w = true := by
      dsimp only [φ, matchedPadCNF]; rw [map_liftOrFresh_eval, hDv, Bool.false_or, hv_eq, hv]
    have hψ_f : ψ.eval w = false := by simp [ψ, CNF.eval, hDv]
    have hw_eval := heqv w; rw [hφ_t, hψ_f] at hw_eval; cases hw_eval
  · intro hunsat w
    have hα_f : α.eval (fun i => w (Fin.castAdd α.length i)) = false := by
      cases ha : α.eval (fun i => w (Fin.castAdd α.length i)); rfl; exact absurd ⟨_, ha⟩ hunsat
    have hD : φ.eval w = (disjAllFresh n α.length).eval w := by
      dsimp only [φ, matchedPadCNF]; rw [map_liftOrFresh_eval, hα_f, Bool.or_false]
    have hψ : ψ.eval w = (disjAllFresh n α.length).eval w := by
      simp [ψ, CNF.eval]
    exact hD.trans hψ.symm

/-- Decision problem `BooleanMinimization` / `MatchedMinimization`: `φ` has an equivalent `WF` CNF
of at most `k` clauses. -/
def HasSmallerEquivCNF {n : Nat} (φ : CNF n) (k : Nat) : Prop :=
  ∃ ψ : CNF n, ψ.WF ∧ ψ.length ≤ k ∧ cnfEquiv ψ φ

/-- `Σ_2^p` certificate verifier checking `ψ.WF ∧ ψ.length ≤ k ∧ ψ ≡ φ` using a `co-NP` oracle. -/
def sigma2pWitnessCheck {n : Nat} (φ ψ : CNF n) (k : Nat) : Bool :=
  cnfWFB ψ && decide (ψ.length ≤ k) && decide (cnfEquiv ψ φ)

/-- **Theorem 3.2 (`Σ_2^p` Verifier):** `HasSmallerEquivCNF φ k` iff a certificate `ψ` passes
`sigma2pWitnessCheck φ ψ k`. -/
theorem theorem3_2_sigma2p_verifier {n : Nat} (φ : CNF n) (k : Nat) :
    HasSmallerEquivCNF φ k ↔ ∃ ψ : CNF n, sigma2pWitnessCheck φ ψ k = true := by
  constructor
  · rintro ⟨ψ, hwf, hle, heq⟩; exact ⟨ψ, by simp [sigma2pWitnessCheck, cnfWFB_eq_true_iff.mpr hwf, hle, heq]⟩
  · rintro ⟨ψ, h⟩; simp only [sigma2pWitnessCheck, Bool.and_eq_true, cnfWFB_eq_true_iff, decide_eq_true_eq] at h
    exact ⟨ψ, h.1.1, h.1.2, h.2⟩

private def zeroFreshAssign (n m : Nat) : PartialAssign (n + m) :=
  fun z => if z.val < n then none else some false

private def restrictFreshClause (n m : Nat) (c : HClause (n + m)) : HClause n :=
  ⟨c.pos.filterMap (fun z => if h : z.val < n then some ⟨z.val, h⟩ else none),
   c.neg.filterMap (fun z => if h : z.val < n then some ⟨z.val, h⟩ else none)⟩

private theorem nodup_filterMap_of_inj {α β : Type _} {f : α → Option β}
    (hf : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    obtain ⟨ha, has⟩ := List.nodup_cons.mp h
    dsimp only [List.filterMap]
    cases hfa : f a with
    | none => exact nodup_filterMap_of_inj hf has
    | some b =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_filterMap_of_inj hf has⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hm
      exact ha ((hf a a' b hfa hfa') ▸ ha')

private theorem restrictFreshClause_WF {n m : Nat} {c : HClause (n + m)} (hc : c.WF) :
    (restrictFreshClause n m c).WF := by
  let proj : Fin (n + m) → Option (Fin n) := fun z => if h : z.val < n then some ⟨z.val, h⟩ else none
  have hinj : ∀ z₁ z₂ i, proj z₁ = some i → proj z₂ = some i → z₁ = z₂ := fun z₁ z₂ i h1 h2 => by
    dsimp only [proj] at h1 h2
    by_cases lt1 : z₁.val < n <;> by_cases lt2 : z₂.val < n <;> simp [lt1, lt2] at h1 h2
    exact Fin.ext ((congrArg Fin.val h1).trans (congrArg Fin.val h2).symm)
  refine ⟨nodup_filterMap_of_inj hinj hc.1, nodup_filterMap_of_inj hinj hc.2.1, fun i hip hin => ?_⟩
  obtain ⟨z₁, hz1, hp1⟩ := List.mem_filterMap.mp hip
  obtain ⟨z₂, hz2, hp2⟩ := List.mem_filterMap.mp hin
  exact hc.2.2 z₁ hz1 ((hinj z₁ z₂ i hp1 hp2) ▸ hz2)

private theorem restrictFreshClause_eval {n m : Nat} {c : HClause (n + m)}
    (hdisj : ∀ k : Fin m, clauseHasVar c (Fin.natAdd n k) = false) (v : BoolVec n) :
    (restrictFreshClause n m c).eval v =
      c.eval (fun z => if h : z.val < n then v ⟨z.val, h⟩ else false) := by
  let w : BoolVec (n + m) := fun z => if h : z.val < n then v ⟨z.val, h⟩ else false
  cases h1 : (restrictFreshClause n m c).eval v <;> cases h2 : c.eval w
  · rfl
  · exfalso
    have hlt_of : ∀ {z : Fin (n + m)}, clauseHasVar c z = true → z.val < n := fun {z} hcv => by
      by_cases h : z.val < n; exact h
      have hk : Fin.natAdd n ⟨z.val - n, by omega⟩ = z := Fin.ext (by simp [Fin.natAdd]; omega)
      have := hdisj ⟨z.val - n, by omega⟩; rw [hk, hcv] at this; cases this
    have ht : (restrictFreshClause n m c).eval v = true := HClause.eval_eq_true_iff.mpr (by
      rcases HClause.eval_eq_true_iff.mp h2 with ⟨z, hz, hwz⟩ | ⟨z, hz, hwz⟩
      · have hlt := hlt_of (clauseHasVar_eq_true_iff.mpr (Or.inl hz))
        exact Or.inl ⟨⟨z.val, hlt⟩, List.mem_filterMap.mpr ⟨z, hz, by simp [hlt]⟩, by simpa [w, hlt] using hwz⟩
      · have hlt := hlt_of (clauseHasVar_eq_true_iff.mpr (Or.inr hz))
        exact Or.inr ⟨⟨z.val, hlt⟩, List.mem_filterMap.mpr ⟨z, hz, by simp [hlt]⟩, by simpa [w, hlt] using hwz⟩)
    rw [h1] at ht; cases ht
  · exfalso
    have ht : c.eval w = true := HClause.eval_eq_true_iff.mpr (by
      rcases HClause.eval_eq_true_iff.mp h1 with ⟨i, hi, hvi⟩ | ⟨i, hi, hvi⟩
      · obtain ⟨z, hz, hp⟩ := List.mem_filterMap.mp hi
        by_cases hz_lt : z.val < n <;> simp [hz_lt] at hp
        subst hp; exact Or.inl ⟨z, hz, by simp [w, hz_lt, hvi]⟩
      · obtain ⟨z, hz, hp⟩ := List.mem_filterMap.mp hi
        by_cases hz_lt : z.val < n <;> simp [hz_lt] at hp
        subst hp; exact Or.inr ⟨z, hz, by simp [w, hz_lt, hvi]⟩)
    rw [h2] at ht; cases ht
  · rfl

private theorem zeroFresh_restrict_spec {n : Nat} (α : CNF n) {ψ : CNF (n + α.length)}
    (hψwf : ψ.WF) (heqv : cnfEquiv ψ (matchedPadCNF α)) :
    let tZero := zeroFreshAssign n α.length
    let β : CNF n := (tZero.applyCNF ψ).map (restrictFreshClause n α.length)
    β.WF ∧ β.length = (tZero.applyCNF ψ).length ∧ cnfEquiv β α := by
  intro tZero β
  refine ⟨fun c hc => by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact restrictFreshClause_WF (PartialAssign.applyCNF_WF tZero hψwf c₀ hc₀),
    List.length_map .., fun v => ?_⟩
  let w : BoolVec (n + α.length) := fun z => if h : z.val < n then v ⟨z.val, h⟩ else false
  have hdisj : ∀ c₀ ∈ tZero.applyCNF ψ, ∀ j : Fin α.length,
      clauseHasVar c₀ (Fin.natAdd n j) = false := fun c₀ hc₀ j =>
    PartialAssign.applyCNF_disjoint_dom tZero ψ hc₀ (by simp [tZero, PartialAssign.dom, zeroFreshAssign, Fin.natAdd])
  have hβ_eval : β.eval v = CNF.eval (tZero.applyCNF ψ) w := by
    dsimp only [β, CNF.eval]
    suffices h : ∀ l : CNF (n + α.length),
        (∀ c₀ ∈ l, ∀ j : Fin α.length, clauseHasVar c₀ (Fin.natAdd n j) = false) →
        (l.map (restrictFreshClause n α.length)).all (fun d => d.eval v) =
          l.all (fun d => d.eval w) from h (tZero.applyCNF ψ) hdisj
    intro l hl
    induction l with
    | nil => rfl
    | cons c₀ cs ih =>
      rw [List.map_cons, List.all_cons, List.all_cons,
        restrictFreshClause_eval (hl c₀ (List.mem_cons_self ..)) v,
        ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))]
  have hov : tZero.override w = w := funext fun z => by
    dsimp only [PartialAssign.override, tZero, zeroFreshAssign, w]
    by_cases hlt : z.val < n <;> simp [hlt]
  have hDw : (disjAllFresh n α.length).eval w = false := by
    cases hD : (disjAllFresh n α.length).eval w; rfl
    obtain ⟨j, hj⟩ := (disjAllFresh_eval_iff w).mp hD
    dsimp only [w, Fin.natAdd] at hj; split at hj
    · omega
    · cases hj
  have hv_eq : (fun i : Fin n => w (Fin.castAdd α.length i)) = v :=
    funext fun i => by simp [w, Fin.castAdd, i.isLt]
  rw [hβ_eval, PartialAssign.applyCNF_eval_eq, hov, heqv w]
  dsimp only [matchedPadCNF]
  rw [map_liftOrFresh_eval, hDw, Bool.false_or, hv_eq]

/-- **Theorem 3.2 (`MinCNF ≡_p MatchedMinimization`, `m ≥ 1` guard):** `matchedPadCNF α` is a
well-formed matched CNF preserving the minimum clause count threshold `k`. -/
theorem theorem3_2_karp_reduction {n : Nat} (α : CNF n) (hα : α.WF) (_hm : 1 ≤ α.length)
    (k : Nat) :
    IsMatchedCNF (matchedPadCNF α) ∧ (matchedPadCNF α).WF ∧
      (HasSmallerEquivCNF α k ↔ HasSmallerEquivCNF (matchedPadCNF α) k) := by
  refine ⟨matchedPadCNF_matched α, matchedPadCNF_WF hα, ?_⟩
  constructor
  · rintro ⟨β, hβwf, hβle, hβeq⟩
    refine ⟨β.map (liftOrFresh α.length), fun c hc => ?_, by simpa using hβle, fun w => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc; exact liftOrFresh_WF α.length (hβwf b hb)
    · dsimp only [matchedPadCNF]; rw [map_liftOrFresh_eval, map_liftOrFresh_eval, hβeq _]
  · rintro ⟨ψ, hψwf, hψle, hψeq⟩
    obtain ⟨hβwf, hβlen, hβeq⟩ := zeroFresh_restrict_spec α hψwf hψeq
    have hle : (((zeroFreshAssign n α.length).applyCNF ψ).map
        (restrictFreshClause n α.length)).length ≤ k := by
      have := PartialAssign.applyCNF_length_le (zeroFreshAssign n α.length) ψ
      omega
    exact ⟨_, hβwf, hle, hβeq⟩

/-- Every well-formed implicate of `matchedPadCNF α` contains all fresh `a_k` variables positively. -/
theorem implicate_matchedPadCNF_pos_fresh {n : Nat} (α : CNF n)
    {c : HClause (n + α.length)} (himp : IsImplicate (fun w => (matchedPadCNF α).eval w) c) :
    ∀ k : Fin α.length, Fin.natAdd n k ∈ c.pos := by
  intro k
  refine Classical.byContradiction fun hnin => ?_
  let w : BoolVec (n + α.length) := fun z =>
    if z = Fin.natAdd n k then true else !c.pos.contains z
  have hcw : c.eval w = false := by
    rw [HClause.eval_eq_false_iff]
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · dsimp only [w]; split
      · rename_i heq; subst heq; exact absurd hz hnin
      · simp [List.contains_eq_mem, hz]
    · dsimp only [w]; split
      · rfl
      · have hnp : z ∉ c.pos := fun hp => himp.1.2.2 z hp hz; simp [List.contains_eq_mem, hnp]
  have hpad : (matchedPadCNF α).eval w = true := by
    dsimp only [matchedPadCNF]
    have hD : (disjAllFresh n α.length).eval w = true :=
      (disjAllFresh_eval_iff w).mpr ⟨k, by simp [w]⟩
    rw [map_liftOrFresh_eval, hD, Bool.true_or]
  have hct := himp.2 w hpad
  rw [hcw] at hct; cases hct

/-- **Remark 3.3 (Exact Clause-Count Preservation):** for any prime (or arbitrary well-formed)
CNF `ψ` equivalent to `matchedPadCNF α`, setting all fresh `a_k := false` drops zero clauses
and yields `β` equivalent to `α` with `β.length = ψ.length`. -/
theorem remark3_3_prime_preserves_size {n : Nat} (α : CNF n)
    {ψ : CNF (n + α.length)} (hψwf : ψ.WF) (heqv : cnfEquiv ψ (matchedPadCNF α)) :
    let tZero := zeroFreshAssign n α.length
    (tZero.applyCNF ψ).length = ψ.length ∧
      ∃ β : CNF n, β.WF ∧ β.length = ψ.length ∧ cnfEquiv β α := by
  intro tZero
  have hsat_f : ∀ c ∈ ψ, tZero.satClause c = false := fun c hc => by
    have himp : IsImplicate (fun w => (matchedPadCNF α).eval w) c :=
      ⟨hψwf c hc, fun w hw => cnf_eval_eq_true_iff.mp ((heqv w).trans hw) c hc⟩
    have hpos := implicate_matchedPadCNF_pos_fresh α himp
    cases hs : tZero.satClause c
    · rfl
    · exfalso; dsimp only [PartialAssign.satClause] at hs
      rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hs
      rcases hs with ⟨z, _, htz⟩ | ⟨z, hz, htz⟩
      · dsimp only [tZero, zeroFreshAssign] at htz; split at htz <;> simp at htz
      · have hge : ¬ z.val < n := fun hlt => by simp [tZero, zeroFreshAssign, hlt] at htz
        have hk : Fin.natAdd n ⟨z.val - n, by omega⟩ = z := Fin.ext (by simp [Fin.natAdd]; omega)
        exact absurd (hk ▸ hpos ⟨z.val - n, by omega⟩) (fun hp => (hψwf c hc).2.2 z hp hz)
  have hlen : (tZero.applyCNF ψ).length = ψ.length := by
    dsimp only [PartialAssign.applyCNF]
    clear hψwf heqv
    induction ψ with
    | nil => rfl
    | cons c cs ih =>
      have hsc := hsat_f c (List.mem_cons_self ..)
      have hc' : tZero.applyClause c =
          some ⟨c.pos.filter (fun i => (tZero i).isNone), c.neg.filter (fun i => (tZero i).isNone)⟩ := by
        simp [PartialAssign.applyClause, hsc]
      rw [List.filterMap_cons, hc', List.length_cons, List.length_cons,
        ih (fun d hd => hsat_f d (List.mem_cons_of_mem _ hd))]
  obtain ⟨hβwf, hβlen, hβeq⟩ := zeroFresh_restrict_spec α hψwf heqv
  exact ⟨hlen, _, hβwf, hβlen.trans hlen, hβeq⟩

end PNP.CepekGK14