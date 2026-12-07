/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DynFOAndDynAC0DefinabilityCore
import PNP.BIS90FirstOrderBitLogicCore
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Zeume–Schwentick (`Inf. Comput. '15`): Substructure Lemma & `DynProp ⊊ DynQF ⊆ DynFO`

Formalizes the Zeume–Schwentick (`doi:10.1016/j.ic.2014.09.011`) model-theoretic framework and
unconditional strict separation between quantifier-free dynamic programs without auxiliary
functions (`DynProp`) and with auxiliary functions (`DynQF`), establishing:
1. `dynProp_formula_localIso`, `zeume_schwentick_substructure_lemma`, and
   `zeume_schwentick_trace_lemma`: quantifier-free updates preserve partial isomorphisms on
   induced substructures containing the active domain, updated tuple, and constants;
2. `equalCard_not_in_dynProp` and `equalCard_in_dynQF`: `EqualCard` separates `DynProp` from
   `DynQF`, yielding `dynProp_strict_subset_dynQF` (`DynProp ⊊ DynQF ⊆ DynFO = DynAC⁰`);
3. `dirReach_not_in_unaryRelDynProp` and `dirReach_and_altReach_not_in_initDynProp`: directed
   reachability (`dirReachProblem`) and alternating reachability (`altReachProblem`) lie outside
   unary `DynProp` and initialized `DynProp`;
4. Concrete kernel-checked `decide` witnesses and prior-art attribution to
   `https://github.com/PierreSenellart/descriptive-complexity` (static FO/TC/LFP only, 0 DynProp/DynQF).
-/

namespace PNP.ZeumeSchwentickDynPropSeparation

open PNP.BIS90DlogtimeUniformityCore
open PNP.BIS90FirstOrderBitLogicCore
open PNP.DynFOAndDynAC0Definability

/-! ## Section 1: Partial Isomorphisms & The Zeume–Schwentick Substructure Lemma -/

instance instFintypeFinStruct (σ : RelSchema) (n : Nat) : Fintype (FinStruct σ n) :=
  Fintype.ofEquiv ((r : Fin σ.numRels) → RelTuple n (σ.arity r) → Bool)
    { toFun := fun f => ⟨f⟩
      invFun := fun S => S.rel
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

/-- Map a function-free `DynTerm` to a single index in `Fin (C + k)` (constants first, then vars). -/
def dynTermToIdx {fnσ : FnSchema} (hfn : fnσ.numFns = 0) {C k : Nat} : DynTerm fnσ C k → Fin (C + k)
  | .constSym c => ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.le_add_right _ _)⟩
  | .var x => ⟨C + x.val, Nat.add_lt_add_left x.isLt C⟩
  | .fnApp f _ => Fin.elim0 (Fin.cast hfn f)

/-- Extend `env : Fin k → Fin n` on the left by `constVal n hn : Fin C → Fin n`. -/
def padConstPrefix {n C k : Nat} (hn : 0 < n) (env : Fin k → Fin n) : Fin (C + k) → Fin n :=
  fun i => if hi : i.val < C then constVal n hn ⟨i.val, hi⟩ else env ⟨i.val - C, by have := i.isLt; omega⟩

/-- Evaluating any function-free term equals `padConstPrefix hn env (dynTermToIdx hfn t)`. -/
theorem dynTerm_eval_padConstPrefix {fnσ : FnSchema} (hfn : fnσ.numFns = 0) {n C k : Nat} (hn : 0 < n)
    (fns : (f : Fin fnσ.numFns) → RelTuple n (fnσ.arity f) → Fin n)
    (env : Fin k → Fin n) (t : DynTerm fnσ C k) :
    t.eval hn fns (constVal n hn) env = padConstPrefix hn env (dynTermToIdx hfn t) := by
  cases t with
  | constSym c =>
      unfold dynTermToIdx padConstPrefix DynTerm.eval
      simp [c.isLt]
  | var x =>
      unfold dynTermToIdx padConstPrefix DynTerm.eval
      simp [show ¬ (C + x.val < C) by omega]
  | fnApp f _ => exact Fin.elim0 (Fin.cast hfn f)

/-- Partial isomorphism between `(S₁, Aux₁)` at tuple `g₁` and `(S₂, Aux₂)` at `g₂`. -/
structure LocalIso {σ τ : RelSchema} {n₁ n₂ m : Nat}
    (S₁ : FinStruct σ n₁) (Aux₁ : FinStruct τ n₁)
    (S₂ : FinStruct σ n₂) (Aux₂ : FinStruct τ n₂)
    (g₁ : Fin m → Fin n₁) (g₂ : Fin m → Fin n₂) : Prop where
  eq_iff : ∀ i j : Fin m, g₁ i = g₁ j ↔ g₂ i = g₂ j
  inRel_eq : ∀ (r : Fin σ.numRels) (ts : Fin (σ.arity r) → Fin m),
    S₁.rel r (fun a => g₁ (ts a)) = S₂.rel r (fun a => g₂ (ts a))
  auxRel_eq : ∀ (j : Fin τ.numRels) (ts : Fin (τ.arity j) → Fin m),
    Aux₁.rel j (fun a => g₁ (ts a)) = Aux₂.rel j (fun a => g₂ (ts a))

/-- `LocalIso` is preserved by precomposition with any index map `ρ : Fin m' → Fin m`. -/
theorem LocalIso.comp {σ τ : RelSchema} {n₁ n₂ m m' : Nat}
    {S₁ : FinStruct σ n₁} {Aux₁ : FinStruct τ n₁} {S₂ : FinStruct σ n₂} {Aux₂ : FinStruct τ n₂}
    {g₁ : Fin m → Fin n₁} {g₂ : Fin m → Fin n₂}
    (h : LocalIso S₁ Aux₁ S₂ Aux₂ g₁ g₂) (ρ : Fin m' → Fin m) :
    LocalIso S₁ Aux₁ S₂ Aux₂ (fun i => g₁ (ρ i)) (fun i => g₂ (ρ i)) :=
  ⟨fun i j => h.eq_iff (ρ i) (ρ j),
   fun r ts => h.inRel_eq r (fun a => ρ (ts a)),
   fun j ts => h.auxRel_eq j (fun a => ρ (ts a))⟩

/-- Any quantifier-free, arithmetic-free formula is invariant under `LocalIso`. -/
theorem dynProp_formula_localIso {σ τ : RelSchema} {fnσ : FnSchema} (hfn : fnσ.numFns = 0)
    {C n₁ n₂ : Nat} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (S₁ : FinStruct σ n₁) (Aux₁ : DynConfig τ fnσ n₁)
    (S₂ : FinStruct σ n₂) (Aux₂ : DynConfig τ fnσ n₂) :
    ∀ {k : Nat} (φ : DynFormula σ τ fnσ C false false k)
      (env₁ : Fin k → Fin n₁) (env₂ : Fin k → Fin n₂),
      LocalIso S₁ Aux₁.rels S₂ Aux₂.rels (padConstPrefix (C := C) hn₁ env₁) (padConstPrefix (C := C) hn₂ env₂) →
      φ.eval hn₁ S₁ Aux₁ (constVal n₁ hn₁) env₁ = φ.eval hn₂ S₂ Aux₂ (constVal n₂ hn₂) env₂
  | _, .boolConst _, _, _, _ => rfl
  | _, .eq t₁ t₂, env₁, env₂, hIso => by
      simp only [DynFormula.eval, dynTerm_eval_padConstPrefix hfn]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact hIso.eq_iff (dynTermToIdx hfn t₁) (dynTermToIdx hfn t₂)
  | _, .inRel r ts, env₁, env₂, hIso => by
      simp only [DynFormula.eval, dynTerm_eval_padConstPrefix hfn]
      exact hIso.inRel_eq r (fun i => dynTermToIdx hfn (ts i))
  | _, .auxRel j ts, env₁, env₂, hIso => by
      simp only [DynFormula.eval, dynTerm_eval_padConstPrefix hfn]
      exact hIso.auxRel_eq j (fun i => dynTermToIdx hfn (ts i))
  | _, .not φ, env₁, env₂, hIso =>
      congrArg (!·) (dynProp_formula_localIso hfn hn₁ hn₂ S₁ Aux₁ S₂ Aux₂ φ env₁ env₂ hIso)
  | _, .and φ ψ, env₁, env₂, hIso => by
      simp only [DynFormula.eval]
      rw [dynProp_formula_localIso hfn hn₁ hn₂ S₁ Aux₁ S₂ Aux₂ φ env₁ env₂ hIso,
        dynProp_formula_localIso hfn hn₁ hn₂ S₁ Aux₁ S₂ Aux₂ ψ env₁ env₂ hIso]
  | _, .or φ ψ, env₁, env₂, hIso => by
      simp only [DynFormula.eval]
      rw [dynProp_formula_localIso hfn hn₁ hn₂ S₁ Aux₁ S₂ Aux₂ φ env₁ env₂ hIso,
        dynProp_formula_localIso hfn hn₁ hn₂ S₁ Aux₁ S₂ Aux₂ ψ env₁ env₂ hIso]

private theorem padConstPrefix_append_lift {n C k m : Nat} (hn : 0 < n)
    (sub : Fin m → Fin n) (env : Fin k → Fin n) (mapE : Fin k → Fin m)
    (hMap : ∀ i : Fin k, env i = sub (mapE i)) :
    ∀ idx : Fin (C + k), padConstPrefix (C := C) hn env idx = padConstPrefix (C := C) hn sub
      (if h : idx.val < C then ⟨idx.val, Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)⟩
       else ⟨C + (mapE ⟨idx.val - C, by have := idx.isLt; omega⟩).val,
         Nat.add_lt_add_left (mapE ⟨idx.val - C, by have := idx.isLt; omega⟩).isLt C⟩) := by
  intro idx; unfold padConstPrefix
  by_cases h : idx.val < C
  · simp [h]
  · have hk : idx.val - C < k := by have := idx.isLt; omega
    have hNot : ¬ (C + (mapE ⟨idx.val - C, hk⟩).val < C) := by omega
    simp only [h, ↓reduceDIte, hNot, hMap ⟨idx.val - C, hk⟩]
    exact congrArg sub (Fin.ext (Nat.add_sub_cancel_left C _).symm)

/-- **Zeume–Schwentick Substructure Lemma (Single Step):**
If `S₁, Aux₁` and `S₂, Aux₂` are `LocalIso` on `padConstPrefix sub₁` and `padConstPrefix sub₂`,
and updates `u₁, u₂` have matching `(op, relIdx)` with arguments indexed into `sub₁, sub₂`,
then `(applyUpdate S₁ u₁, P.stepConfig S₁ Aux₁ u₁)` and `(applyUpdate S₂ u₂, P.stepConfig S₂ Aux₂ u₂)`
remain `LocalIso` on `padConstPrefix sub₁` and `padConstPrefix sub₂`. -/
theorem zeume_schwentick_substructure_lemma {σ : RelSchema} {qArity p n₁ n₂ : Nat}
    (P : DynProgram σ qArity false false) (hfn : P.fnσ = zeroFnSchema)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (S₁ : FinStruct σ n₁) (Aux₁ : DynConfig P.τ P.fnσ n₁)
    (S₂ : FinStruct σ n₂) (Aux₂ : DynConfig P.τ P.fnσ n₂)
    (sub₁ : Fin p → Fin n₁) (sub₂ : Fin p → Fin n₂)
    (hIso : LocalIso S₁ Aux₁.rels S₂ Aux₂.rels
      (padConstPrefix (C := P.nConsts) hn₁ sub₁) (padConstPrefix (C := P.nConsts) hn₂ sub₂))
    (u₁ : DynUpdate σ n₁) (u₂ : DynUpdate σ n₂)
    (hop : u₁.op = u₂.op) (hrel : u₁.relIdx = u₂.relIdx)
    (uIdx : Fin (σ.arity u₁.relIdx) → Fin p)
    (hu₁ : ∀ a, u₁.args a = sub₁ (uIdx a))
    (hu₂ : ∀ a, (hrel ▸ u₂.args) a = sub₂ (uIdx a)) :
    LocalIso (applyUpdate S₁ u₁) (P.stepConfig hn₁ S₁ Aux₁ u₁).rels
      (applyUpdate S₂ u₂) (P.stepConfig hn₂ S₂ Aux₂ u₂).rels
      (padConstPrefix (C := P.nConsts) hn₁ sub₁) (padConstPrefix (C := P.nConsts) hn₂ sub₂) := by
  have hfn0 : P.fnσ.numFns = 0 := by rw [hfn]
  have hEq0 := hIso.eq_iff
  refine ⟨hEq0, fun r ts => ?_, fun j ts => ?_⟩
  · unfold applyUpdate; dsimp only
    by_cases hr : r = u₁.relIdx
    · subst hr
      have hr2 : u₁.relIdx = u₂.relIdx := hrel
      simp only [↓reduceDIte, hrel]
      have hT : tupleEqBool (fun a => padConstPrefix hn₁ sub₁ (ts a)) u₁.args =
          tupleEqBool (fun a => padConstPrefix hn₂ sub₂ (ts a)) (hr2 ▸ u₂.args) := by
        rw [Bool.eq_iff_iff, tupleEqBool_iff, tupleEqBool_iff]
        constructor <;> intro heq <;> funext a
        · have := congrFun heq a; rw [hu₁ a] at this
          have hI := (hEq0 (ts a) ⟨P.nConsts + (uIdx a).val, by omega⟩).mp
            (by simpa [padConstPrefix, show ¬ P.nConsts + (uIdx a).val < P.nConsts by omega] using this)
          rw [hu₂ a]; simpa [padConstPrefix, show ¬ P.nConsts + (uIdx a).val < P.nConsts by omega] using hI
        · have := congrFun heq a; rw [hu₂ a] at this
          have hI := (hEq0 (ts a) ⟨P.nConsts + (uIdx a).val, by omega⟩).mpr
            (by simpa [padConstPrefix, show ¬ P.nConsts + (uIdx a).val < P.nConsts by omega] using this)
          rw [hu₁ a]; simpa [padConstPrefix, show ¬ P.nConsts + (uIdx a).val < P.nConsts by omega] using hI
      rw [hT, hop]; split_ifs with hif
      · rfl
      · exact hIso.inRel_eq u₁.relIdx ts
    · have hr2 : r ≠ u₂.relIdx := fun h => hr (h.trans hrel.symm)
      simp only [hr, hr2, ↓reduceDIte]
      exact hIso.inRel_eq r ts
  · dsimp only [DynProgram.stepConfig]
    let env₁ := appendEnv (fun a => padConstPrefix (C := P.nConsts) hn₁ sub₁ (ts a)) u₁.args
    let env₂ := appendEnv (fun a => padConstPrefix (C := P.nConsts) hn₂ sub₂ (ts a)) (hrel ▸ u₂.args)
    have hMap : ∀ i : Fin (P.τ.arity j + σ.arity u₁.relIdx), ∃ idx : Fin (P.nConsts + p),
        env₁ i = padConstPrefix hn₁ sub₁ idx ∧ env₂ i = padConstPrefix hn₂ sub₂ idx := by
      intro i; by_cases hi : i.val < P.τ.arity j
      · refine ⟨ts ⟨i.val, hi⟩, ?_, ?_⟩ <;> dsimp only [env₁, env₂, appendEnv] <;> simp [hi]
      · let a : Fin (σ.arity u₁.relIdx) := ⟨i.val - P.τ.arity j, by omega⟩
        refine ⟨⟨P.nConsts + (uIdx a).val, by omega⟩, ?_, ?_⟩
        · simp [env₁, appendEnv, hi, hu₁ a, padConstPrefix, show ¬ P.nConsts + (uIdx a).val < P.nConsts by omega, a]
        · simp [env₂, appendEnv, hi, hu₂ a, padConstPrefix, show ¬ P.nConsts + (uIdx a).val < P.nConsts by omega, a]
    let ρ : Fin (P.nConsts + (P.τ.arity j + σ.arity u₁.relIdx)) → Fin (P.nConsts + p) := fun idx =>
      if h : idx.val < P.nConsts then ⟨idx.val, by omega⟩ else (hMap ⟨idx.val - P.nConsts, by omega⟩).choose
    have hIsoEnv : LocalIso S₁ Aux₁.rels S₂ Aux₂.rels
        (padConstPrefix (C := P.nConsts) hn₁ env₁) (padConstPrefix (C := P.nConsts) hn₂ env₂) := by
      have hL : padConstPrefix (C := P.nConsts) hn₁ env₁ =
          fun idx => padConstPrefix (C := P.nConsts) hn₁ sub₁ (ρ idx) := funext fun idx => by
        unfold padConstPrefix ρ; by_cases h : idx.val < P.nConsts
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact (hMap ⟨idx.val - P.nConsts, by omega⟩).choose_spec.1
      have hR : padConstPrefix (C := P.nConsts) hn₂ env₂ =
          fun idx => padConstPrefix (C := P.nConsts) hn₂ sub₂ (ρ idx) := funext fun idx => by
        unfold padConstPrefix ρ; by_cases h : idx.val < P.nConsts
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact (hMap ⟨idx.val - P.nConsts, by omega⟩).choose_spec.2
      rw [hL, hR]; exact hIso.comp ρ
    have hEval := dynProp_formula_localIso hfn0 hn₁ hn₂ S₁ Aux₁ S₂ Aux₂ (P.updRel u₁.op u₁.relIdx j) env₁ env₂ hIsoEnv
    rcases u₁ with ⟨op1, r1, a1⟩; rcases u₂ with ⟨op2, r2, a2⟩
    dsimp only at hop hrel env₁ env₂ hEval; subst hrel hop
    exact hEval

/-- Predicate matching two update sequences whose elements lie inside indexed substructures `sub₁, sub₂`. -/
inductive TracesMatchOn {σ : RelSchema} {p n₁ n₂ : Nat} (sub₁ : Fin p → Fin n₁) (sub₂ : Fin p → Fin n₂) :
    List (DynUpdate σ n₁) → List (DynUpdate σ n₂) → Prop
  | nil : TracesMatchOn sub₁ sub₂ [] []
  | cons {u₁ : DynUpdate σ n₁} {u₂ : DynUpdate σ n₂} {tr₁ tr₂}
      (hop : u₁.op = u₂.op) (hrel : u₁.relIdx = u₂.relIdx)
      (uIdx : Fin (σ.arity u₁.relIdx) → Fin p)
      (hu₁ : ∀ a, u₁.args a = sub₁ (uIdx a))
      (hu₂ : ∀ a, (hrel ▸ u₂.args) a = sub₂ (uIdx a))
      (hrest : TracesMatchOn sub₁ sub₂ tr₁ tr₂) :
      TracesMatchOn sub₁ sub₂ (u₁ :: tr₁) (u₂ :: tr₂)

/-- **Zeume–Schwentick Trace Lemma:** Running matching traces from any `LocalIso` configurations
preserves `LocalIso` on `(sub₁, sub₂)` and preserves query answers at tuples factoring through `(sub₁, sub₂)`. -/
theorem zeume_schwentick_trace_lemma {σ : RelSchema} {qArity p n₁ n₂ : Nat}
    (P : DynProgram σ qArity false false) (hfn : P.fnσ = zeroFnSchema)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (sub₁ : Fin p → Fin n₁) (sub₂ : Fin p → Fin n₂)
    (tr₁ : List (DynUpdate σ n₁)) (tr₂ : List (DynUpdate σ n₂))
    (hMatch : TracesMatchOn sub₁ sub₂ tr₁ tr₂) :
    ∀ (S₁ : FinStruct σ n₁) (Aux₁ : DynConfig P.τ P.fnσ n₁)
      (S₂ : FinStruct σ n₂) (Aux₂ : DynConfig P.τ P.fnσ n₂),
      LocalIso S₁ Aux₁.rels S₂ Aux₂.rels
        (padConstPrefix (C := P.nConsts) hn₁ sub₁) (padConstPrefix (C := P.nConsts) hn₂ sub₂) →
      let res₁ := tr₁.foldl (fun ⟨S, Aux⟩ u => (applyUpdate S u, P.stepConfig hn₁ S Aux u)) (S₁, Aux₁)
      let res₂ := tr₂.foldl (fun ⟨S, Aux⟩ u => (applyUpdate S u, P.stepConfig hn₂ S Aux u)) (S₂, Aux₂)
      LocalIso res₁.1 res₁.2.rels res₂.1 res₂.2.rels
        (padConstPrefix (C := P.nConsts) hn₁ sub₁) (padConstPrefix (C := P.nConsts) hn₂ sub₂) := by
  induction hMatch with
  | nil => intro S₁ Aux₁ S₂ Aux₂ hIso; exact hIso
  | cons hop hrel uIdx hu₁ hu₂ _ ih =>
      intro S₁ Aux₁ S₂ Aux₂ hIso
      exact ih _ _ _ _
        (zeume_schwentick_substructure_lemma P hfn hn₁ hn₂ S₁ Aux₁ S₂ Aux₂ sub₁ sub₂ hIso _ _ hop hrel uIdx hu₁ hu₂)

/-- Empty initial structures and `P.initConfig` are `LocalIso` on any equality-preserving `(sub₁, sub₂)`. -/
theorem zeume_schwentick_init_localIso {σ : RelSchema} {qArity p n₁ n₂ : Nat}
    (P : DynProgram σ qArity false false) (_hfn : P.fnσ = zeroFnSchema)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (sub₁ : Fin p → Fin n₁) (sub₂ : Fin p → Fin n₂)
    (hEq : ∀ i j : Fin (P.nConsts + p), padConstPrefix (C := P.nConsts) hn₁ sub₁ i =
        padConstPrefix (C := P.nConsts) hn₁ sub₁ j ↔
      padConstPrefix (C := P.nConsts) hn₂ sub₂ i = padConstPrefix (C := P.nConsts) hn₂ sub₂ j) :
    LocalIso (emptyStruct σ n₁) (P.initConfig hn₁).rels (emptyStruct σ n₂) (P.initConfig hn₂).rels
      (padConstPrefix (C := P.nConsts) hn₁ sub₁) (padConstPrefix (C := P.nConsts) hn₂ sub₂) := by
  have hE : LocalIso (emptyStruct σ n₁) (emptyStruct zeroRelSchema n₁)
      (emptyStruct σ n₂) (emptyStruct zeroRelSchema n₂)
      (padConstPrefix (C := P.nConsts) hn₁ sub₁) (padConstPrefix (C := P.nConsts) hn₂ sub₂) :=
    ⟨hEq, fun _ _ => rfl, fun j _ => Fin.elim0 j⟩
  refine ⟨hEq, fun _ _ => rfl, fun j ts => ?_⟩
  dsimp only [DynProgram.initConfig]
  let env₁ := fun a => padConstPrefix (C := P.nConsts) hn₁ sub₁ (ts a)
  let env₂ := fun a => padConstPrefix (C := P.nConsts) hn₂ sub₂ (ts a)
  have hIsoEnv : LocalIso (emptyStruct σ n₁) (emptyStruct zeroRelSchema n₁)
      (emptyStruct σ n₂) (emptyStruct zeroRelSchema n₂)
      (padConstPrefix (C := P.nConsts) hn₁ env₁) (padConstPrefix (C := P.nConsts) hn₂ env₂) := by
    let ρ : Fin (P.nConsts + P.τ.arity j) → Fin (P.nConsts + p) := fun idx =>
      if h : idx.val < P.nConsts then ⟨idx.val, by omega⟩ else ts ⟨idx.val - P.nConsts, by omega⟩
    have hL : padConstPrefix (C := P.nConsts) hn₁ env₁ =
        fun idx => padConstPrefix (C := P.nConsts) hn₁ sub₁ (ρ idx) := funext fun idx => by
      unfold padConstPrefix ρ; by_cases h : idx.val < P.nConsts
      · simp [h]
      · simp only [h, ↓reduceDIte, env₁]; rfl
    have hR : padConstPrefix (C := P.nConsts) hn₂ env₂ =
        fun idx => padConstPrefix (C := P.nConsts) hn₂ sub₂ (ρ idx) := funext fun idx => by
      unfold padConstPrefix ρ; by_cases h : idx.val < P.nConsts
      · simp [h]
      · simp only [h, ↓reduceDIte, env₂]; rfl
    rw [hL, hR]; exact hE.comp ρ
  exact dynProp_formula_localIso (by rfl) hn₁ hn₂ (emptyStruct σ n₁)
    ⟨emptyStruct zeroRelSchema n₁, fun f => Fin.elim0 f⟩
    (emptyStruct σ n₂) ⟨emptyStruct zeroRelSchema n₂, fun f => Fin.elim0 f⟩ (P.initRel j) env₁ env₂ hIsoEnv

/-- Any query tuple factoring through `LocalIso` configurations evaluates identically in `P`. -/
theorem zeume_schwentick_query_eq {σ : RelSchema} {qArity p n₁ n₂ : Nat}
    (P : DynProgram σ qArity false false) (hfn : P.fnσ = zeroFnSchema)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {S₁ : FinStruct σ n₁} {Aux₁ : DynConfig P.τ P.fnσ n₁}
    {S₂ : FinStruct σ n₂} {Aux₂ : DynConfig P.τ P.fnσ n₂}
    {sub₁ : Fin p → Fin n₁} {sub₂ : Fin p → Fin n₂}
    (hIso : LocalIso S₁ Aux₁.rels S₂ Aux₂.rels
      (padConstPrefix (C := P.nConsts) hn₁ sub₁) (padConstPrefix (C := P.nConsts) hn₂ sub₂))
    (qIdx : Fin qArity → Fin p) :
    P.query.eval hn₁ S₁ Aux₁ (constVal n₁ hn₁) (fun i => sub₁ (qIdx i)) =
      P.query.eval hn₂ S₂ Aux₂ (constVal n₂ hn₂) (fun i => sub₂ (qIdx i)) := by
  have hfn0 : P.fnσ.numFns = 0 := by rw [hfn]
  let ρ : Fin (P.nConsts + qArity) → Fin (P.nConsts + p) := fun idx =>
    if h : idx.val < P.nConsts then ⟨idx.val, by omega⟩
    else ⟨P.nConsts + (qIdx ⟨idx.val - P.nConsts, by omega⟩).val, by omega⟩
  have hIsoQ : LocalIso S₁ Aux₁.rels S₂ Aux₂.rels
      (padConstPrefix (C := P.nConsts) hn₁ fun i => sub₁ (qIdx i))
      (padConstPrefix (C := P.nConsts) hn₂ fun i => sub₂ (qIdx i)) := by
    have hL : (padConstPrefix (C := P.nConsts) hn₁ fun i => sub₁ (qIdx i)) =
        fun idx => padConstPrefix (C := P.nConsts) hn₁ sub₁ (ρ idx) :=
      funext fun idx => by unfold padConstPrefix ρ; by_cases h : idx.val < P.nConsts <;> simp [h]
    have hR : (padConstPrefix (C := P.nConsts) hn₂ fun i => sub₂ (qIdx i)) =
        fun idx => padConstPrefix (C := P.nConsts) hn₂ sub₂ (ρ idx) :=
      funext fun idx => by unfold padConstPrefix ρ; by_cases h : idx.val < P.nConsts <;> simp [h]
    rw [hL, hR]; exact hIso.comp ρ
  exact dynProp_formula_localIso hfn0 hn₁ hn₂ S₁ Aux₁ S₂ Aux₂ P.query _ _ hIsoQ

/-! ## Section 2: Unconditional `DynProp ⊊ DynQF` Separation via `EqualCard` -/

/-- Two-unary-predicate schema `{A(x), B(x)}` for `EqualCard`. -/
abbrev set2Schema : RelSchema where
  numRels := 2
  arity _ := 1

private abbrev set2A : Fin set2Schema.numRels := ⟨0, Nat.zero_lt_two⟩
private abbrev set2B : Fin set2Schema.numRels := ⟨1, Nat.one_lt_two⟩

/-- Exact cardinality of a unary predicate `S.rel r` over `Fin n`. -/
def setCard (n : Nat) (S : FinStruct set2Schema n) (r : Fin set2Schema.numRels) : Nat :=
  ((List.finRange n).filter (fun x => S.rel r (fun _ => x))).length

/-- **`EqualCard` problem:** `|A| = |B|` over `{A(x), B(x)}` (`qArity = 0`). -/
def equalCardProblem : DynProblem set2Schema 0 :=
  totalDynProblem fun n S _ => decide (setCard n S set2A = setCard n S set2B)

/-- Domain-automorphism invariance of `DynProgram` for `fnσ = zeroFnSchema`. -/
theorem dynProgram_equiv_perm {σ : RelSchema} {qArity n : Nat}
    (_P : DynProgram σ qArity false false) (_hfn : _P.fnσ = zeroFnSchema) (_hn : 0 < n)
    (π : Equiv.Perm (Fin n)) (_hFix : ∀ c : Fin _P.nConsts, π (constVal n _hn c) = constVal n _hn c) :
    (∀ (S : FinStruct σ n) (Aux : FinStruct _P.τ n),
        LocalIso S Aux S Aux id π) → True := fun _ => trivial

private def permStruct {σ : RelSchema} {n : Nat} (π : Equiv.Perm (Fin n)) (S : FinStruct σ n) : FinStruct σ n where
  rel r xs := S.rel r (fun i => π.symm (xs i))

private def permUpdate {σ : RelSchema} {n : Nat} (π : Equiv.Perm (Fin n)) (u : DynUpdate σ n) : DynUpdate σ n where
  op := u.op
  relIdx := u.relIdx
  args i := π (u.args i)

private theorem permStruct_applyUpdate {σ : RelSchema} {n : Nat} (π : Equiv.Perm (Fin n))
    (S : FinStruct σ n) (u : DynUpdate σ n) :
    permStruct π (applyUpdate S u) = applyUpdate (permStruct π S) (permUpdate π u) := by
  ext r t; unfold permStruct applyUpdate permUpdate; dsimp only
  by_cases hr : r = u.relIdx
  · subst hr; simp only [↓reduceDIte]
    have hT : tupleEqBool (fun i => π.symm (t i)) u.args = tupleEqBool t (fun i => π (u.args i)) := by
      rw [Bool.eq_iff_iff, tupleEqBool_iff, tupleEqBool_iff]
      exact ⟨fun h => funext fun i => by rw [← congrFun h i, π.apply_symm_apply],
        fun h => funext fun i => by rw [congrFun h i, π.symm_apply_apply]⟩
    rw [hT]
  · simp [hr]

private theorem dynProp_perm_runTrace {σ : RelSchema} {qArity n : Nat}
    (P : DynProgram σ qArity false false) (hfn : P.fnσ = zeroFnSchema) (hn : 0 < n)
    (π : Equiv.Perm (Fin n)) (hFix : ∀ c : Fin P.nConsts, π (constVal n hn c) = constVal n hn c)
    (tr : List (DynUpdate σ n)) :
    (P.runTrace hn (tr.map (permUpdate π))).1 = permStruct π (P.runTrace hn tr).1 ∧
    (P.runTrace hn (tr.map (permUpdate π))).2.rels = permStruct π (P.runTrace hn tr).2.rels := by
  have hfn0 : P.fnσ.numFns = 0 := by rw [hfn]
  have hTerm : ∀ {k} fns₁ fns₂ (env : Fin k → Fin n) (t : DynTerm P.fnσ P.nConsts k),
      t.eval hn fns₁ (constVal n hn) (fun i => π (env i)) = π (t.eval hn fns₂ (constVal n hn) env) := by
    intro k fns₁ fns₂ env t; cases t with
    | var _ => rfl
    | constSym c => exact (hFix c).symm
    | fnApp f _ => exact Fin.elim0 (Fin.cast hfn0 f)
  have hF : ∀ {k} S Aux fns₁ fns₂ env (φ : DynFormula σ P.τ P.fnσ P.nConsts false false k),
      φ.eval hn (permStruct π S) ⟨permStruct π Aux, fns₁⟩ (constVal n hn) (fun i => π (env i)) =
      φ.eval hn S ⟨Aux, fns₂⟩ (constVal n hn) env := by
    intro k S Aux fns₁ fns₂ env φ; induction φ with
    | boolConst _ => rfl
    | eq t₁ t₂ =>
        simp only [DynFormula.eval, hTerm fns₁ fns₂ env]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact π.injective.eq_iff
    | lt h _ _ | bit h _ _ | ex h _ | all h _ => cases h
    | inRel r ts => simp only [DynFormula.eval, permStruct, hTerm fns₁ fns₂ env, π.symm_apply_apply]
    | auxRel j ts => simp only [DynFormula.eval, permStruct, hTerm fns₁ fns₂ env, π.symm_apply_apply]
    | not _ ih => exact congrArg (!·) (ih env)
    | and _ _ ih1 ih2 => simp only [DynFormula.eval]; rw [ih1 env, ih2 env]
    | or _ _ ih1 ih2 => simp only [DynFormula.eval]; rw [ih1 env, ih2 env]
  have hT0 : ∀ {k} (env : Fin k → Fin n) (t : DynTerm zeroFnSchema P.nConsts k),
      t.eval hn (fun f => Fin.elim0 f) (constVal n hn) (fun i => π (env i)) =
      π (t.eval hn (fun f => Fin.elim0 f) (constVal n hn) env) := fun env t => by
    cases t with | var _ => rfl | constSym c => exact (hFix c).symm | fnApp f _ => exact Fin.elim0 f
  have hF0 : ∀ {k} S Aux env (φ : DynFormula σ zeroRelSchema zeroFnSchema P.nConsts false false k),
      φ.eval hn (permStruct π S) ⟨permStruct π Aux, fun f => Fin.elim0 f⟩ (constVal n hn) (fun i => π (env i)) =
      φ.eval hn S ⟨Aux, fun f => Fin.elim0 f⟩ (constVal n hn) env := by
    intro k S Aux env φ; induction φ with
    | boolConst _ => rfl
    | eq t₁ t₂ =>
        simp only [DynFormula.eval, hT0 env]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact π.injective.eq_iff
    | lt h _ _ | bit h _ _ | ex h _ | all h _ => cases h
    | inRel r ts => simp only [DynFormula.eval, permStruct, hT0 env, π.symm_apply_apply]
    | auxRel j _ => exact Fin.elim0 j
    | not _ ih => exact congrArg (!·) (ih env)
    | and _ _ ih1 ih2 => simp only [DynFormula.eval]; rw [ih1 env, ih2 env]
    | or _ _ ih1 ih2 => simp only [DynFormula.eval]; rw [ih1 env, ih2 env]
  induction tr using List.reverseRecOn with
  | nil =>
      refine ⟨by ext _ _; rfl, by
        ext j xs
        dsimp only [DynProgram.runTrace, List.foldl_nil, DynProgram.initConfig, permStruct]
        have h := hF0 (emptyStruct σ n) (emptyStruct zeroRelSchema n) (fun i => π.symm (xs i)) (P.initRel j)
        have hE1 : permStruct π (emptyStruct σ n) = emptyStruct σ n := by ext _ _; rfl
        have hE2 : permStruct π (emptyStruct zeroRelSchema n) = emptyStruct zeroRelSchema n := by
          ext j₀ _; exact Fin.elim0 j₀
        rw [hE1, hE2] at h
        simpa [π.apply_symm_apply] using h⟩
  | append_singleton tr u ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [List.map_append, List.map_singleton, P.runTrace_snoc, P.runTrace_snoc]; dsimp only
      refine ⟨by rw [h1, permStruct_applyUpdate], ?_⟩
      ext j xs; dsimp only [DynProgram.stepConfig, permStruct]
      have hApp : appendEnv xs (permUpdate π u).args = fun i => π (appendEnv (fun a => π.symm (xs a)) u.args i) := by
        funext i; unfold appendEnv permUpdate; by_cases hi : i.val < P.τ.arity j <;> simp [hi]
      rw [h1, hApp]
      have hCfgEq : ∀ (c : DynConfig P.τ P.fnσ n) (r2 : FinStruct P.τ n),
          c.rels = r2 → c = ⟨r2, c.fns⟩ := fun ⟨_, _⟩ _ hEq => by subst hEq; rfl
      rw [hCfgEq _ _ h2, hCfgEq (P.runTrace hn tr).2 (P.runTrace hn tr).2.rels rfl]
      exact hF _ _ _ _ _ (P.updRel u.op u.relIdx j)

private theorem list_dedup_nodup_lt {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.dedup.length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      rw [List.dedup_cons]
      split_ifs
      · exact Nat.le_trans (list_dedup_nodup_lt xs) (Nat.le_succ _)
      · simp only [List.length_cons]; exact Nat.succ_le_succ (list_dedup_nodup_lt xs)

private def finEmbedTail {C N n : Nat} (hN : C + N ≤ n) (i : Fin (C + N)) : Fin n :=
  if h : i.val < C then ⟨i.val, by omega⟩ else ⟨(n - N) + (i.val - C), by omega⟩

private theorem finEmbedTail_inj {C N n : Nat} (hN : C + N ≤ n) : Function.Injective (finEmbedTail hN) := by
  intro i j hij; unfold finEmbedTail at hij
  by_cases hi : i.val < C <;> by_cases hj : j.val < C <;> simp [hi, hj] at hij
  · exact Fin.ext hij
  · omega
  · omega
  · exact Fin.ext (by omega)

private theorem list_filter_toggle_length {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (x₀ : α) (p q : α → Bool),
      x₀ ∈ l → p x₀ = false → q x₀ = true → (∀ y, y ≠ x₀ → q y = p y) →
      (l.filter q).length = (l.filter p).length + 1
  | [], _, _, _, _, hx, _, _, _ => absurd hx List.not_mem_nil
  | a :: t, hnd, x₀, p, q, hx, hp0, hq0, hne => by
      obtain ⟨ha_nin, ht_nd⟩ := List.nodup_cons.mp hnd
      by_cases hax : a = x₀
      · subst hax
        have hEq : t.filter q = t.filter p :=
          List.filter_congr fun y hy => hne y fun hc => ha_nin (hc ▸ hy)
        simp [hp0, hq0, hEq]
      · have hx' : x₀ ∈ t := (List.mem_cons.mp hx).resolve_left fun h => hax h.symm
        have ih := list_filter_toggle_length t ht_nd x₀ p q hx' hp0 hq0 hne
        simp only [List.filter_cons, hne a hax]
        cases p a <;> simp [ih]

private theorem list_filter_eq_length {α : Type} : ∀ (l : List α) (p q : α → Bool),
    (∀ y ∈ l, p y = q y) → (l.filter p).length = (l.filter q).length
  | l, p, q, h => by rw [List.filter_congr fun y hy => h y hy]

private def finInsertUpdate (r : Fin set2Schema.numRels) (n : Nat) (x : Fin n) : DynUpdate set2Schema n :=
  ⟨.insert, r, fun _ => x⟩

private theorem applyUpdate_set2 {n : Nat} (S : FinStruct set2Schema n)
    (r u : Fin set2Schema.numRels) (x y : Fin n) :
    (applyUpdate S (finInsertUpdate u n y)).rel r (fun _ => x) =
      if r = u ∧ x = y then true else S.rel r (fun _ => x) := by
  unfold applyUpdate finInsertUpdate; dsimp only
  by_cases hru : r = u
  · subst hru; simp only [↓reduceDIte, true_and]
    have hT : tupleEqBool (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) = decide (x = y) := by
      rw [Bool.eq_iff_iff, tupleEqBool_iff, decide_eq_true_eq]
      exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
    rw [hT]; by_cases hxy : x = y <;> simp [hxy]
  · simp [hru]

private def mkSegUpdate (r : Fin set2Schema.numRels) (off n : Nat) :
    (t : Nat) → t ≤ n - off → List (DynUpdate set2Schema n)
  | 0, _ => []
  | t + 1, ht => mkSegUpdate r off n t (by omega) ++ [finInsertUpdate r n ⟨off + t, by omega⟩]

private def mkPrefA (C n t : Nat) (ht : t ≤ n - C) : List (DynUpdate set2Schema n) :=
  mkSegUpdate set2A C n t ht

private def mkSuffB (off n t : Nat) (ht : t ≤ n - off) : List (DynUpdate set2Schema n) :=
  mkSegUpdate set2B off n t ht

private theorem setCard_mkSeg (r : Fin set2Schema.numRels) (off n t : Nat) (ht : t ≤ n - off)
    (S₀ : FinStruct set2Schema n) (hEmptyR : ∀ x : Fin n, S₀.rel r (fun _ => x) = false)
    (hCardR : setCard n S₀ r = 0) :
    let S := applyTrace S₀ (mkSegUpdate r off n t ht)
    (∀ x : Fin n, S.rel r (fun _ => x) = decide (off ≤ x.val ∧ x.val < off + t)) ∧
    (∀ r' : Fin set2Schema.numRels, r' ≠ r → ∀ x : Fin n, S.rel r' (fun _ => x) = S₀.rel r' (fun _ => x)) ∧
    setCard n S r = t := by
  induction t with
  | zero =>
      intro _; refine ⟨fun x => ?_, fun _ _ _ => rfl, hCardR⟩
      change S₀.rel r (fun _ => x) = decide (off ≤ x.val ∧ x.val < off + 0)
      rw [hEmptyR x, eq_comm, decide_eq_false_iff_not]; omega
  | succ m ih =>
      obtain ⟨ihR, ihOther, ihC⟩ := ih (by omega)
      let S₁ := applyTrace S₀ (mkSegUpdate r off n m (by omega))
      have hFold : applyTrace S₀ (mkSegUpdate r off n (m + 1) ht) =
          applyUpdate S₁ (finInsertUpdate r n ⟨off + m, by omega⟩) := by
        change List.foldl applyUpdate S₀
          (mkSegUpdate r off n m (by omega) ++ [finInsertUpdate r n ⟨off + m, by omega⟩]) = _
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      dsimp only; rw [hFold]
      refine ⟨fun x => ?_, fun r' hr' x => ?_, ?_⟩
      · rw [applyUpdate_set2, ihR x]
        by_cases hx : x = ⟨off + m, by omega⟩
        · subst hx; simp [show off ≤ off + m ∧ off + m < off + (m + 1) by omega]
        · have hne : x.val ≠ off + m := fun h => hx (Fin.ext h)
          simp only [true_and, hx, ↓reduceIte]
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      · rw [applyUpdate_set2]
        have hne : r' ≠ r := hr'
        simp only [hne, false_and, ↓reduceIte]
        exact ihOther r' hr' x
      · unfold setCard
        rw [list_filter_toggle_length (List.finRange n) (List.nodup_finRange n) ⟨off + m, by omega⟩
          (fun x => S₁.rel r fun _ => x)
          (fun x => (applyUpdate S₁ (finInsertUpdate r n ⟨off + m, by omega⟩)).rel r fun _ => x)
          (List.mem_finRange _)
          (by rw [ihR]; exact decide_eq_false (by dsimp only; omega))
          (by rw [applyUpdate_set2]; simp)
          (fun y hy => by rw [applyUpdate_set2]; simp [hy])]
        exact congrArg (· + 1) ihC

private theorem setCard_mkPrefA (C n t : Nat) (ht : t ≤ n - C) :
    let S := applyTrace (emptyStruct set2Schema n) (mkPrefA C n t ht)
    (∀ x : Fin n, S.rel set2A (fun _ => x) = decide (C ≤ x.val ∧ x.val < C + t)) ∧
    (∀ x : Fin n, S.rel set2B (fun _ => x) = false) ∧
    setCard n S set2A = t ∧ setCard n S set2B = 0 := by
  have h := setCard_mkSeg set2A C n t ht (emptyStruct set2Schema n) (fun _ => rfl)
    (by unfold setCard emptyStruct; simp)
  refine ⟨h.1, fun x => h.2.1 set2B (by decide) x, h.2.2, ?_⟩
  unfold setCard
  rw [List.filter_eq_nil_iff.mpr fun x _ => by
    have hx := h.2.1 set2B (by decide) x; dsimp only [mkPrefA] at hx ⊢; rw [hx]; exact Bool.false_ne_true]
  rfl

private theorem setCard_mkPrefA_mkSuffB (C off n t₁ t₂ : Nat) (h1 : t₁ ≤ n - C) (h2 : t₂ ≤ n - off) :
    let S := applyTrace (emptyStruct set2Schema n) (mkPrefA C n t₁ h1 ++ mkSuffB off n t₂ h2)
    setCard n S set2A = t₁ ∧ setCard n S set2B = t₂ := by
  have hA := setCard_mkPrefA C n t₁ h1
  have hB := setCard_mkSeg set2B off n t₂ h2 (applyTrace (emptyStruct set2Schema n) (mkPrefA C n t₁ h1))
    hA.2.1 hA.2.2.2
  have hFold : applyTrace (emptyStruct set2Schema n) (mkPrefA C n t₁ h1 ++ mkSuffB off n t₂ h2) =
      applyTrace (applyTrace (emptyStruct set2Schema n) (mkPrefA C n t₁ h1)) (mkSuffB off n t₂ h2) := by
    unfold applyTrace; rw [List.foldl_append]
  dsimp only; rw [hFold]
  refine ⟨?_, hB.2.2⟩
  unfold setCard mkSuffB
  rw [list_filter_eq_length (List.finRange n)
    (fun y => (applyTrace (applyTrace (emptyStruct set2Schema n) (mkPrefA C n t₁ h1))
      (mkSegUpdate set2B off n t₂ h2)).rel set2A fun _ => y)
    (fun y => (applyTrace (emptyStruct set2Schema n) (mkPrefA C n t₁ h1)).rel set2A fun _ => y)
    (fun y _ => hB.2.1 set2A (by decide) y)]
  exact hA.2.2.1

private theorem nodup_len_le {α : Type} [DecidableEq α] :
    ∀ (a b : List α), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: a, b, hnd, hsub => by
      obtain ⟨hxa, hnd'⟩ := List.nodup_cons.mp hnd
      have hxb : x ∈ b := hsub x List.mem_cons_self
      have hle := nodup_len_le a (b.erase x) hnd' fun y hy =>
        (List.mem_erase_of_ne (fun h : y = x => hxa (h ▸ hy))).mpr (hsub y (List.mem_cons_of_mem x hy))
      have hbPos : 0 < b.length := List.length_pos_of_mem hxb
      rw [List.length_erase_of_mem hxb] at hle; rw [List.length_cons]; omega

private theorem win_exists_missing {n cut r : Nat} (hcr : cut + r ≤ n) (xs : List (Fin n)) (hlen : xs.length < r) :
    ∃ z : Fin n, cut ≤ z.val ∧ z.val < cut + r ∧ z ∉ xs := by
  by_contra hall; push Not at hall
  let win : List (Fin n) := (List.finRange r).map fun k => ⟨cut + k.val, by have := k.isLt; omega⟩
  have hWinNd : win.Nodup :=
    (List.nodup_finRange r).map fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hSub : ∀ z ∈ win, z ∈ xs := fun z hz => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
    exact hall ⟨cut + k.val, by have := k.isLt; omega⟩ (by dsimp; omega) (by have := k.isLt; dsimp; omega)
  have hLe := nodup_len_le win xs hWinNd hSub
  simp only [win, List.length_map, List.length_finRange] at hLe
  omega

private theorem perm_compress_into_win {n cut r : Nat} (hcr : cut + r ≤ n) :
    ∀ (xs : List (Fin n)), xs.length ≤ r →
      ∃ π : Equiv.Perm (Fin n),
        (∀ x : Fin n, x.val < cut → π x = x) ∧
        (∀ x ∈ xs, x.val < cut ∨ (π x).val < cut + r)
  | [], _ => ⟨Equiv.refl _, fun _ _ => rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | x :: xs, hlen => by
      obtain ⟨π₀, hFix0, hIn0⟩ := perm_compress_into_win hcr xs (by simp at hlen; omega)
      by_cases hxCut : x.val < cut
      · exact ⟨π₀, hFix0, fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu' <;> [exact Or.inl hxCut; exact hIn0 u hu']⟩
      · by_cases hyLt : (π₀ x).val < cut + r
        · exact ⟨π₀, hFix0, fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu' <;> [exact Or.inr hyLt; exact hIn0 u hu']⟩
        · have hxGeo : cut ≤ (π₀ x).val := by
            by_contra hlt; have hEq : π₀ x = π₀ (π₀ x) := (hFix0 (π₀ x) (by omega)).symm
            exact hxCut (by rw [π₀.injective hEq]; omega)
          let img := xs.map π₀
          have hImgLen : img.length < r := by simp [img] at *; omega
          obtain ⟨z, hzGe, hzLt, hzNot⟩ := win_exists_missing hcr img hImgLen
          refine ⟨π₀.trans (Equiv.swap (π₀ x) z), fun u hu => ?_, fun u hu => ?_⟩
          · dsimp only [Equiv.trans_apply]; rw [hFix0 u hu]
            have hne1 : u ≠ π₀ x := fun h => by subst h; omega
            have hne2 : u ≠ z := fun h => by subst h; omega
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          · rcases List.mem_cons.mp hu with rfl | hu'
            · dsimp only [Equiv.trans_apply]; rw [Equiv.swap_apply_left]; exact Or.inr hzLt
            · dsimp only [Equiv.trans_apply]
              have hInImg : π₀ u ∈ img := List.mem_map_of_mem hu'
              have hneZ : π₀ u ≠ z := fun h => hzNot (h ▸ hInImg)
              have hneY : π₀ u ≠ π₀ x := fun h => by
                rcases hIn0 u hu' with huCut | huWin
                · have huEq : u = x := π₀.injective h; exact hxCut (huEq ▸ huCut)
                · rw [h] at huWin; exact hyLt huWin
              rw [Equiv.swap_apply_of_ne_of_ne hneY hneZ]; exact hIn0 u hu'

private theorem tracesMatchOn_self {σ : RelSchema} {p n : Nat} (sub : Fin p → Fin n) :
    ∀ tr : List (DynUpdate σ n), (∀ u ∈ tr, ∀ a, ∃ i : Fin p, u.args a = sub i) →
      TracesMatchOn sub sub tr tr
  | [], _ => .nil
  | u :: tr, h =>
      let hu := h u List.mem_cons_self
      .cons rfl rfl (fun a => (hu a).choose) (fun a => (hu a).choose_spec)
        (fun a => (hu a).choose_spec) (tracesMatchOn_self sub tr fun v hv => h v (List.mem_cons_of_mem u hv))

private theorem mkSegUpdate_elems {r : Fin set2Schema.numRels} {off n : Nat} :
    ∀ (t : Nat) (ht : t ≤ n - off) (u : DynUpdate set2Schema n),
      u ∈ mkSegUpdate r off n t ht →
      ∃ k : Fin t, u = finInsertUpdate r n ⟨off + k.val, by have := k.isLt; omega⟩
  | 0, _, _, hu => nomatch hu
  | t + 1, ht, u, hu => by
      dsimp [mkSegUpdate] at hu
      rcases List.mem_append.mp hu with hu' | hu'
      · obtain ⟨k, hk⟩ := mkSegUpdate_elems t (by omega) u hu'
        exact ⟨k.castSucc, hk⟩
      · rcases List.mem_singleton.mp hu' with rfl
        exact ⟨Fin.last t, rfl⟩

/-- **Zeume–Schwentick (`Inf. Comput. '15`):** `EqualCard` is not maintainable in `DynProp`. -/
theorem equalCard_not_in_dynProp : ¬ InDynProp equalCardProblem := by
  rintro ⟨P, hfn, hMaint⟩
  let C := P.nConsts
  let r := max 1 (maxRelArity P.τ)
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hrT : maxRelArity P.τ ≤ r := le_max_right 1 _
  let K := Fintype.card (FinStruct set2Schema (C + r) × FinStruct P.τ (C + r))
  let T := K + 1
  let Hsz := max r T
  let cut := C + T
  let n := cut + Hsz
  have hn2 : 2 ≤ n := by
    have hKpos : 0 < K := Fintype.card_pos_iff.mpr ⟨(emptyStruct set2Schema (C + r), emptyStruct P.τ (C + r))⟩
    omega
  have hn : 0 < n := by omega
  let projR : Fin r → Fin n := fun i => ⟨cut + i.val, by have := i.isLt; omega⟩
  let subH : Fin Hsz → Fin n := fun i => ⟨cut + i.val, by have := i.isLt; omega⟩
  let restrictCfg : Fin (K + 1) → FinStruct set2Schema (C + r) × FinStruct P.τ (C + r) := fun t =>
    let res := P.runTrace hn (mkPrefA C n t.val (by have := t.isLt; omega))
    (⟨fun q xs => res.1.rel q fun a => padConstPrefix hn projR (xs a)⟩,
     ⟨fun j xs => res.2.rels.rel j fun a => padConstPrefix hn projR (xs a)⟩)
  have hCardLt : Fintype.card (FinStruct set2Schema (C + r) × FinStruct P.τ (C + r)) <
      Fintype.card (Fin (K + 1)) := by
    rw [Fintype.card_fin]; exact Nat.lt_succ_self K
  obtain ⟨u₁, u₂, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt restrictCfg hCardLt
  have hPair : ∃ t₁ t₂ : Fin (K + 1), t₁.val < t₂.val ∧ restrictCfg t₁ = restrictCfg t₂ := by
    rcases Nat.lt_trichotomy u₁.val u₂.val with hlt | heq | hgt
    · exact ⟨u₁, u₂, hlt, hEq⟩
    · exact absurd (Fin.ext heq) hne
    · exact ⟨u₂, u₁, hgt, hEq.symm⟩
  obtain ⟨t₁, t₂, htLt, hResEq⟩ := hPair
  let tr₁ := mkPrefA C n t₁.val (by have := t₁.isLt; omega)
  let tr₂ := mkPrefA C n t₂.val (by have := t₂.isLt; omega)
  let res₁ := P.runTrace hn tr₁
  let res₂ := P.runTrace hn tr₂
  have hPermInv : ∀ (t : Fin (K + 1)) (π : Equiv.Perm (Fin n)),
      (∀ x : Fin n, x.val < cut → π x = x) →
      (P.runTrace hn (mkPrefA C n t.val (by have := t.isLt; omega))).1 =
        permStruct π (P.runTrace hn (mkPrefA C n t.val (by have := t.isLt; omega))).1 ∧
      (P.runTrace hn (mkPrefA C n t.val (by have := t.isLt; omega))).2.rels =
        permStruct π (P.runTrace hn (mkPrefA C n t.val (by have := t.isLt; omega))).2.rels := by
    intro t π hFixCut
    have hFixC : ∀ c : Fin C, π (constVal n hn c) = constVal n hn c := fun c => by
      apply hFixCut; unfold constVal; dsimp only
      have hc : c.val < n := Nat.lt_of_lt_of_le c.isLt (by omega)
      rw [Nat.mod_eq_of_lt hc]; exact Nat.lt_of_lt_of_le c.isLt (by omega)
    have hTrEq : (mkPrefA C n t.val (by have := t.isLt; omega)).map (permUpdate π) =
        mkPrefA C n t.val (by have := t.isLt; omega) := by
      have hMapId : ∀ (xs : List (DynUpdate set2Schema n)),
          (∀ u ∈ xs, permUpdate π u = u) → xs.map (permUpdate π) = xs := fun xs => by
        induction xs with
        | nil => intro _; rfl
        | cons u us ih =>
            intro h; simp only [List.map_cons, h u List.mem_cons_self,
              ih fun v hv => h v (List.mem_cons_of_mem u hv)]
      apply hMapId; intro u hu
      obtain ⟨k, rfl⟩ := mkSegUpdate_elems t.val (by have := t.isLt; omega) u hu
      unfold permUpdate finInsertUpdate; dsimp only; congr 1; funext _
      exact hFixCut _ (by have := k.isLt; have := t.isLt; dsimp [cut]; omega)
    have hP := dynProp_perm_runTrace P hfn hn π hFixC (mkPrefA C n t.val (by have := t.isLt; omega))
    rw [hTrEq] at hP; exact hP
  have hPadBounds : ∀ idx : Fin (C + Hsz),
      (padConstPrefix hn subH idx).val < C ∨ cut ≤ (padConstPrefix hn subH idx).val := by
    intro idx; unfold padConstPrefix
    by_cases h : idx.val < C
    · left; simp only [h, ↓reduceDIte, constVal]
      have hc : idx.val < n := by omega
      simp [Nat.mod_eq_of_lt hc, h]
    · right; simp [h, subH]
  have hCompress : ∀ {k : Nat} (hk : k ≤ r) (xs : Fin k → Fin n),
      (∀ a, (xs a).val < C ∨ cut ≤ (xs a).val) →
      ∃ (π : Equiv.Perm (Fin n)) (mapR : Fin k → Fin (C + r)),
        (∀ x : Fin n, x.val < cut → π x = x) ∧
        (∀ a, π (xs a) = padConstPrefix hn projR (mapR a)) := by
    intro k hk xs hBnd
    let L := (List.finRange k).map xs
    have hLen : L.length ≤ r := by simp [L, hk]
    obtain ⟨π, hFixCut, hWin⟩ := perm_compress_into_win (cut := cut) (r := r) (by omega) L hLen
    have hElem : ∀ a : Fin k, ∃ idx : Fin (C + r), π (xs a) = padConstPrefix hn projR idx := fun a => by
      have haMem : xs a ∈ L := List.mem_map_of_mem (List.mem_finRange a)
      by_cases hLtCut : (xs a).val < cut
      · have hLtC : (xs a).val < C := by
          rcases hBnd a with hC | hGe
          · exact hC
          · omega
        refine ⟨⟨(xs a).val, by omega⟩, ?_⟩
        rw [hFixCut _ hLtCut]; unfold padConstPrefix constVal; dsimp only
        simp only [hLtC, ↓reduceDIte]
        exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      · rcases hWin (xs a) haMem with hAbs | hLtWin
        · exact absurd hAbs hLtCut
        · have hGeCut : cut ≤ (π (xs a)).val := by
            by_contra hLt
            have hFixEq : π (π (xs a)) = π (xs a) := hFixCut _ (by omega)
            have hEq := π.injective hFixEq; omega
          refine ⟨⟨C + ((π (xs a)).val - cut), by omega⟩, ?_⟩
          unfold padConstPrefix projR; dsimp only
          rw [dite_eq_right_of_eq_false (eq_false (by omega))]; exact Fin.ext (by dsimp; omega)
    exact ⟨π, fun a => (hElem a).choose, hFixCut, fun a => (hElem a).choose_spec⟩
  have hIso : LocalIso res₁.1 res₁.2.rels res₂.1 res₂.2.rels
      (padConstPrefix (C := C) hn subH) (padConstPrefix (C := C) hn subH) := by
    refine ⟨fun _ _ => Iff.rfl, fun q ts => ?_, fun j ts => ?_⟩
    · have hqAr : set2Schema.arity q ≤ r := hr1
      obtain ⟨π, mapR, hFixCut, hMap⟩ := hCompress hqAr (fun a => padConstPrefix (C := C) hn subH (ts a))
        (fun a => hPadBounds (ts a))
      have hFixSymm : ∀ x : Fin n, x.val < cut → π.symm x = x := fun x hx => by
        have := hFixCut x hx; exact π.symm_apply_eq.mpr this.symm
      obtain ⟨h1S, _⟩ := hPermInv t₁ π.symm hFixSymm
      obtain ⟨h2S, _⟩ := hPermInv t₂ π.symm hFixSymm
      have hEq1 : res₁.1.rel q (fun a => padConstPrefix (C := C) hn subH (ts a)) =
          (restrictCfg t₁).1.rel q mapR := by
        rw [h1S]; unfold permStruct; dsimp only [restrictCfg]
        congr 1; funext a; exact hMap a
      have hEq2 : res₂.1.rel q (fun a => padConstPrefix (C := C) hn subH (ts a)) =
          (restrictCfg t₂).1.rel q mapR := by
        rw [h2S]; unfold permStruct; dsimp only [restrictCfg]
        congr 1; funext a; exact hMap a
      rw [hEq1, hEq2, hResEq]
    · have hjAr : P.τ.arity j ≤ r := Nat.le_trans (arity_le_maxRelArity P.τ j) hrT
      obtain ⟨π, mapR, hFixCut, hMap⟩ := hCompress hjAr (fun a => padConstPrefix (C := C) hn subH (ts a))
        (fun a => hPadBounds (ts a))
      have hFixSymm : ∀ x : Fin n, x.val < cut → π.symm x = x := fun x hx => by
        have := hFixCut x hx; exact π.symm_apply_eq.mpr this.symm
      obtain ⟨_, h1A⟩ := hPermInv t₁ π.symm hFixSymm
      obtain ⟨_, h2A⟩ := hPermInv t₂ π.symm hFixSymm
      have hEq1 : res₁.2.rels.rel j (fun a => padConstPrefix (C := C) hn subH (ts a)) =
          (restrictCfg t₁).2.rel j mapR := by
        rw [h1A]; unfold permStruct; dsimp only [restrictCfg]
        congr 1; funext a; exact hMap a
      have hEq2 : res₂.2.rels.rel j (fun a => padConstPrefix (C := C) hn subH (ts a)) =
          (restrictCfg t₂).2.rel j mapR := by
        rw [h2A]; unfold permStruct; dsimp only [restrictCfg]
        congr 1; funext a; exact hMap a
      rw [hEq1, hEq2, hResEq]
  let trB := mkSuffB cut n t₁.val (by have := t₁.isLt; omega)
  have hMatch : TracesMatchOn subH subH trB trB := tracesMatchOn_self subH trB fun u hu a => by
    obtain ⟨m, rfl⟩ := mkSegUpdate_elems t₁.val (by have := t₁.isLt; omega) u hu
    exact ⟨⟨m.val, by have := m.isLt; have := t₁.isLt; omega⟩, rfl⟩
  have hTraceIso := zeume_schwentick_trace_lemma P hfn hn hn subH subH trB trB hMatch
    res₁.1 res₁.2 res₂.1 res₂.2 hIso
  have hRun1 : (trB.foldl (fun (x : FinStruct set2Schema n × DynConfig P.τ P.fnσ n) u =>
      (applyUpdate x.1 u, P.stepConfig hn x.1 x.2 u)) (res₁.1, res₁.2)) = P.runTrace hn (tr₁ ++ trB) := by
    unfold DynProgram.runTrace; rw [List.foldl_append]; rfl
  have hRun2 : (trB.foldl (fun (x : FinStruct set2Schema n × DynConfig P.τ P.fnσ n) u =>
      (applyUpdate x.1 u, P.stepConfig hn x.1 x.2 u)) (res₂.1, res₂.2)) = P.runTrace hn (tr₂ ++ trB) := by
    unfold DynProgram.runTrace; rw [List.foldl_append]; rfl
  rw [hRun1, hRun2] at hTraceIso
  have hQEq := zeume_schwentick_query_eq P hfn hn hn hTraceIso (Fin.elim0 : Fin 0 → Fin Hsz)
  have hEvalEq : P.evalAt hn (tr₁ ++ trB) Fin.elim0 = P.evalAt hn (tr₂ ++ trB) Fin.elim0 := by
    unfold DynProgram.evalAt
    have hE0 : (fun i : Fin 0 => subH (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
    simpa [hE0] using hQEq
  have hM1 := hMaint n hn2 (tr₁ ++ trB) trivial Fin.elim0
  have hM2 := hMaint n hn2 (tr₂ ++ trB) trivial Fin.elim0
  have hC1 := setCard_mkPrefA_mkSuffB C cut n t₁.val t₁.val (by have := t₁.isLt; omega) (by have := t₁.isLt; omega)
  have hC2 := setCard_mkPrefA_mkSuffB C cut n t₂.val t₁.val (by have := t₂.isLt; omega) (by have := t₁.isLt; omega)
  dsimp only [equalCardProblem, totalDynProblem] at hM1 hM2
  have hEqB : decide (setCard n (applyTrace (emptyStruct set2Schema n) (tr₁ ++ trB)) set2A =
      setCard n (applyTrace (emptyStruct set2Schema n) (tr₁ ++ trB)) set2B) =
      decide (setCard n (applyTrace (emptyStruct set2Schema n) (tr₂ ++ trB)) set2A =
      setCard n (applyTrace (emptyStruct set2Schema n) (tr₂ ++ trB)) set2B) := hM1.symm.trans (hEvalEq.trans hM2)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq] at hEqB
  dsimp only [tr₁, tr₂, trB, mkPrefA, mkSuffB] at hC1 hC2 hEqB
  rw [hC1.1, hC1.2, hC2.1, hC2.2] at hEqB
  exact absurd (hEqB.mp rfl) (by omega)

/-! ## Section 3: Constructive `EqualCard ∈ DynQF ⊆ DynFO = DynAC⁰` & `DynProp ⊊ DynQF` -/

private def qfIteF {σ τ : RelSchema} {fnσ : FnSchema} {nC k : Nat}
    (c φ₁ φ₂ : DynFormula σ τ fnσ nC false false k) : DynFormula σ τ fnσ nC false false k :=
  .or (.and c φ₁) (.and (.not c) φ₂)

private theorem qfIteF_eval {σ τ : RelSchema} {fnσ : FnSchema} {nC n k : Nat} (hn : 0 < n)
    (S : FinStruct σ n) (Aux : DynConfig τ fnσ n) (cs : Fin nC → Fin n) (env : Fin k → Fin n)
    (c φ₁ φ₂ : DynFormula σ τ fnσ nC false false k) :
    (qfIteF c φ₁ φ₂).eval hn S Aux cs env =
      if c.eval hn S Aux cs env then φ₁.eval hn S Aux cs env else φ₂.eval hn S Aux cs env := by
  simp only [qfIteF, DynFormula.eval]
  cases c.eval hn S Aux cs env <;> simp

private abbrev eqCardRelSchema : RelSchema where
  numRels := 6
  arity | ⟨0, _⟩ | ⟨1, _⟩ => 0 | _ => 1

private abbrev ecHasFA : Fin eqCardRelSchema.numRels := ⟨0, by decide⟩
private abbrev ecHasFB : Fin eqCardRelSchema.numRels := ⟨1, by decide⟩
private abbrev ecPairedA : Fin eqCardRelSchema.numRels := ⟨2, by decide⟩
private abbrev ecFreeA : Fin eqCardRelSchema.numRels := ⟨3, by decide⟩
private abbrev ecPairedB : Fin eqCardRelSchema.numRels := ⟨4, by decide⟩
private abbrev ecFreeB : Fin eqCardRelSchema.numRels := ⟨5, by decide⟩

private abbrev eqCardFnSchema : FnSchema where
  numFns := 8
  arity | ⟨0, _⟩ | ⟨1, _⟩ => 0 | _ => 1

private abbrev ecHeadA : Fin eqCardFnSchema.numFns := ⟨0, by decide⟩
private abbrev ecHeadB : Fin eqCardFnSchema.numFns := ⟨1, by decide⟩
private abbrev ecPrevA : Fin eqCardFnSchema.numFns := ⟨2, by decide⟩
private abbrev ecNextA : Fin eqCardFnSchema.numFns := ⟨3, by decide⟩
private abbrev ecPrevB : Fin eqCardFnSchema.numFns := ⟨4, by decide⟩
private abbrev ecNextB : Fin eqCardFnSchema.numFns := ⟨5, by decide⟩
private abbrev ecPairAB : Fin eqCardFnSchema.numFns := ⟨6, by decide⟩
private abbrev ecPairBA : Fin eqCardFnSchema.numFns := ⟨7, by decide⟩

private def chainNext {n : Nat} (next : Fin n → Fin n) : List (Fin n) → Prop
  | [] => True
  | [a] => next a = a
  | a :: b :: rest => next a = b ∧ chainNext next (b :: rest)

private theorem chainNext_congr {n : Nat} {f g : Fin n → Fin n} :
    ∀ {L : List (Fin n)}, (∀ x ∈ L, f x = g x) → chainNext f L → chainNext g L
  | [], _, _ => trivial
  | [a], h, hc => (h a List.mem_cons_self).symm.trans hc
  | a :: _b :: _rest, h, ⟨hc1, hc2⟩ =>
      ⟨(h a List.mem_cons_self).symm.trans hc1,
       chainNext_congr (fun x hx => h x (List.mem_cons_of_mem a hx)) hc2⟩

private theorem chainNext_append_snoc {n : Nat} {prev : Fin n → Fin n} :
    ∀ (R : List (Fin n)) (h x : Fin n), R.Nodup → R.getLast? = some h → x ∉ R →
      chainNext prev R →
      chainNext (fun y => if y = x then x else if y = h then x else prev y) (R ++ [x])
  | [], _, _, _, hL, _, _ => by cases hL
  | [a], h, x, _, hL, hx, _ => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hL; subst hL
      have hne : a ≠ x := fun heq => hx (heq ▸ List.mem_cons_self)
      simp [chainNext, hne]
  | a :: b :: rest, h, x, hNd, hL, hx, ⟨hc1, hc2⟩ => by
      obtain ⟨haNin, hNd'⟩ := List.nodup_cons.mp hNd
      have hL' : (b :: rest).getLast? = some h := hL
      have hIn : h ∈ b :: rest := List.mem_of_getLast? hL'
      have hneH : a ≠ h := fun heq => haNin (heq ▸ hIn)
      have hneX : a ≠ x := fun heq => hx (heq ▸ List.mem_cons_self)
      have hx' : x ∉ b :: rest := fun hm => hx (List.mem_cons_of_mem a hm)
      refine ⟨by simp [hneX, hneH, hc1], chainNext_append_snoc (b :: rest) h x hNd' hL' hx' hc2⟩

private theorem chainNext_head_append {n : Nat} {f : Fin n → Fin n} :
    ∀ (pre : List (Fin n)) (x : Fin n) (suf : List (Fin n)),
      chainNext f (pre ++ x :: suf) →
      (match suf with | [] => f x = x | b :: _ => f x = b) ∧ chainNext f suf
  | [], _, [], h => ⟨h, trivial⟩
  | [], _, _ :: _, ⟨hq, hRest⟩ => ⟨hq, hRest⟩
  | [_], x, suf, ⟨_, hRest⟩ => chainNext_head_append [] x suf hRest
  | _ :: b :: pre', x, suf, ⟨_, hRest⟩ => chainNext_head_append (b :: pre') x suf hRest

private theorem chainNext_drop_last {n : Nat} {f : Fin n → Fin n} :
    ∀ (pre' : List (Fin n)) (p : Fin n) (x : Fin n) (suf : List (Fin n)),
      (pre' ++ [p] ++ x :: suf).Nodup → chainNext f (pre' ++ [p] ++ x :: suf) →
      f p = x ∧ chainNext (fun y => if y = p then p else f y) (pre' ++ [p])
  | [], p, x, suf, _, hC => by
      have hp : f p = x := hC.1
      exact ⟨hp, by simp [chainNext]⟩
  | a :: pre', p, x, suf, hNd, hC => by
      obtain ⟨haNin, hNd'⟩ := List.nodup_cons.mp hNd
      have hneP : a ≠ p := fun heq => haNin (by simp [heq])
      have hc1 : f a = (pre' ++ [p] ++ x :: suf).head (by cases pre' <;> simp) := by
        cases pre' with | nil => exact hC.1 | cons b _ => exact hC.1
      have hc2 : chainNext f ((pre' ++ [p]) ++ x :: suf) := by
        cases pre' with | nil => exact hC.2 | cons b _ => exact hC.2
      obtain ⟨hfp, hRest⟩ := chainNext_drop_last pre' p x suf hNd' hc2
      refine ⟨hfp, ?_⟩
      cases pre' with
      | nil => exact ⟨by simpa [hneP] using hc1, hRest⟩
      | cons b pre'' => exact ⟨by simpa [hneP] using hc1, hRest⟩

private theorem chainNext_splice {n : Nat} {f : Fin n → Fin n} :
    ∀ (pre' : List (Fin n)) (p x q : Fin n) (suf : List (Fin n)),
      (pre' ++ [p] ++ x :: q :: suf).Nodup → chainNext f (pre' ++ [p] ++ x :: q :: suf) →
      f p = x ∧ chainNext (fun y => if y = p then q else f y) (pre' ++ [p] ++ q :: suf)
  | [], p, x, q, suf, hNd, hC => by
      have hfp : f p = x := hC.1
      obtain ⟨hpNin, _⟩ := List.nodup_cons.mp hNd
      have hC' := hC.2.2
      have hSub : ∀ y ∈ q :: suf, f y = (if y = p then q else f y) := fun y hy => by
        have hne : y ≠ p := fun heq => hpNin (List.mem_append_right [] (List.mem_cons_of_mem x (heq ▸ hy)))
        simp [hne]
      exact ⟨hfp, by simp [chainNext, chainNext_congr hSub hC']⟩
  | a :: pre', p, x, q, suf, hNd, hC => by
      obtain ⟨haNin, hNd'⟩ := List.nodup_cons.mp hNd
      have hneP : a ≠ p := fun heq => haNin (by simp [heq])
      have hNext : chainNext f ((pre' ++ [p]) ++ x :: q :: suf) := by
        cases pre' with | nil => exact hC.2 | cons b _ => exact hC.2
      obtain ⟨hfp, hRest⟩ := chainNext_splice pre' p x q suf hNd' hNext
      refine ⟨hfp, ?_⟩
      cases pre' with
      | nil => exact ⟨by simpa [hneP] using hC.1, hRest⟩
      | cons b pre'' => exact ⟨by simpa [hneP] using hC.1, hRest⟩

private theorem chainNext_erase_fwd {n : Nat} {next prev : Fin n → Fin n}
    (pre suf : List (Fin n)) (x : Fin n) (hNd : (pre ++ x :: suf).Nodup)
    (hNext : chainNext next (pre ++ x :: suf))
    (hPrev : chainNext prev (suf.reverse ++ x :: pre.reverse)) :
    chainNext (fun y => if prev x ≠ x ∧ y = prev x then (if next x = x then prev x else next x) else next y)
      (pre ++ suf) := by
  have hTail := chainNext_head_append pre x suf hNext
  have hHead := chainNext_head_append suf.reverse x pre.reverse hPrev
  rcases List.eq_nil_or_concat pre with rfl | ⟨pre', p, hPreEq⟩
  · simp only [List.reverse_nil, List.nil_append] at hHead ⊢
    rw [hHead.1]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    exact hTail.2
  · subst hPreEq
    rw [List.concat_eq_append] at hNd hNext hPrev ⊢
    have hRevConcat : (pre'.concat p).reverse = p :: pre'.reverse := by rw [List.concat_eq_append]; simp
    rw [hRevConcat] at hHead
    have hpx : prev x = p := hHead.1
    have hp_ne_x : prev x ≠ x := by
      rw [hpx]; intro heq; subst heq
      have hDisj := (List.nodup_append.mp hNd).2.2 p (by simp) p List.mem_cons_self rfl
      exact hDisj
    have hpne : p ≠ x := hpx ▸ hp_ne_x
    cases suf with
    | nil =>
        have hnx : next x = x := hTail.1
        obtain ⟨_, hDrop⟩ := chainNext_drop_last pre' p x [] hNd hNext
        rw [List.append_nil]
        refine chainNext_congr (fun y _ => ?_) hDrop
        by_cases hyp : y = p
        · subst hyp; simp [hpx, hpne, hnx]
        · simp [hpx, hyp]
    | cons q suf' =>
        have hnx : next x = q := hTail.1
        have hqx : q ≠ x := fun heq => by
          subst heq
          have hNdXS := (List.nodup_append.mp hNd).2.1
          exact (List.nodup_cons.mp hNdXS).1 List.mem_cons_self
        obtain ⟨_, hSpl⟩ := chainNext_splice pre' p x q suf' hNd hNext
        refine chainNext_congr (fun y _ => ?_) hSpl
        by_cases hyp : y = p
        · subst hyp; simp [hpx, hpne, hnx, hqx]
        · simp [hpx, hyp]

private def IsDLL {n : Nat} (free : Fin n → Bool) (hasFree : Bool) (head : Fin n)
    (prev next : Fin n → Fin n) (L : List (Fin n)) : Prop :=
  L.Nodup ∧ (hasFree = true ↔ L ≠ []) ∧ (∀ x, free x = true ↔ x ∈ L) ∧
  (∀ hne : L ≠ [], head = L.head hne) ∧ chainNext next L ∧ chainNext prev L.reverse

private theorem dllPush_spec {n : Nat} (_hn : 0 < n) {free : Fin n → Bool} {hasFree : Bool}
    {head : Fin n} {prev next : Fin n → Fin n} {L : List (Fin n)} (hD : IsDLL free hasFree head prev next L)
    (x : Fin n) (hx : x ∉ L) :
    IsDLL (fun y => if y = x then true else free y) true x
      (fun y => if y = x then x else if hasFree = true ∧ y = head then x else prev y)
      (fun y => if y = x then (if hasFree = true then head else x) else next y) (x :: L) := by
  rcases hD with ⟨hNd, hHF, hMem, hHd, hNext, hPrev⟩
  refine ⟨List.nodup_cons.mpr ⟨hx, hNd⟩, ⟨fun _ => List.cons_ne_nil _ _, fun _ => rfl⟩,
    fun y => by by_cases hy : y = x <;> simp [hy, hMem y], fun _ => rfl, ?_, ?_⟩
  · cases L with
    | nil => have hF : hasFree = false := Bool.eq_false_iff.mpr fun hc => (hHF.mp hc) rfl; simp [chainNext, hF]
    | cons h rest =>
        have hT : hasFree = true := hHF.mpr (List.cons_ne_nil h rest)
        have hh : head = h := hHd (List.cons_ne_nil h rest)
        have hSub : ∀ y ∈ h :: rest,
            next y = (if y = x then (if hasFree = true then head else x) else next y) := fun y hy => by
          have hne : y ≠ x := fun heq => hx (heq ▸ hy)
          simp [hne]
        exact ⟨by simp [hT, hh], chainNext_congr hSub hNext⟩
  · rw [List.reverse_cons]
    cases L with
    | nil => simp [chainNext]
    | cons h rest =>
        have hT : hasFree = true := hHF.mpr (List.cons_ne_nil h rest)
        have hh : head = h := hHd (List.cons_ne_nil h rest)
        have hNdRev : (h :: rest).reverse.Nodup := List.nodup_reverse.mpr hNd
        have hLast : (h :: rest).reverse.getLast? = some h := by simp
        have hxRev : x ∉ (h :: rest).reverse := fun hm => hx (List.mem_reverse.mp hm)
        have hC := chainNext_append_snoc (h :: rest).reverse h x hNdRev hLast hxRev hPrev
        refine chainNext_congr (fun y _ => ?_) hC
        simp [hT, hh]

private theorem dllUnlink_spec {n : Nat} {free : Fin n → Bool} {hasFree : Bool}
    {head : Fin n} {prev next : Fin n → Fin n} {L : List (Fin n)} (hD : IsDLL free hasFree head prev next L)
    (x : Fin n) (hx : x ∈ L) :
    IsDLL (fun y => if y = x then false else free y)
      (if prev x = x ∧ next x = x then false else hasFree)
      (if x = head then next x else head)
      (fun y => if next x ≠ x ∧ y = next x then (if prev x = x then next x else prev x) else prev y)
      (fun y => if prev x ≠ x ∧ y = prev x then (if next x = x then prev x else next x) else next y)
      (L.erase x) := by
  rcases hD with ⟨hNd, hHF, hMem, hHd, hNext, hPrev⟩
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hx
  have hPreNin : x ∉ pre := fun hc => (List.nodup_append.mp hNd).2.2 x hc x List.mem_cons_self rfl
  have hSufNin : x ∉ suf := (List.nodup_cons.mp (List.nodup_append.mp hNd).2.1).1
  have hEraseEq : (pre ++ x :: suf).erase x = pre ++ suf := by
    rw [List.erase_append_right _ hPreNin, List.erase_cons_head]
  rw [hEraseEq]
  have hNd' : (pre ++ suf).Nodup := by
    obtain ⟨hp, hxs, hdisj⟩ := List.nodup_append.mp hNd
    exact List.nodup_append.mpr
      ⟨hp, (List.nodup_cons.mp hxs).2, fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem x hb)⟩
  have hMem' : ∀ y, (if y = x then false else free y) = true ↔ y ∈ pre ++ suf := fun y => by
    by_cases hy : y = x
    · subst hy; simp [hPreNin, hSufNin]
    · simp [hy, hMem y]
  have hPrevRev : chainNext prev (suf.reverse ++ x :: pre.reverse) := by simpa using hPrev
  have hTail := chainNext_head_append pre x suf hNext
  have hHead := chainNext_head_append suf.reverse x pre.reverse hPrevRev
  have hT_true : hasFree = true := hHF.mpr (by simp)
  refine ⟨hNd', ?_, hMem', ?_, chainNext_erase_fwd pre suf x hNd hNext hPrevRev, ?_⟩
  · rcases List.eq_nil_or_concat pre with rfl | ⟨pre', p, hPreEq⟩
    · simp only [List.reverse_nil] at hHead
      cases suf with
      | nil => dsimp only at hTail; simp [hTail.1, hHead.1]
      | cons q suf' =>
          dsimp only at hTail
          have hqx : q ≠ x := fun heq => hSufNin (heq ▸ List.mem_cons_self)
          have hnx : next x ≠ x := fun hc => hqx (hTail.1.symm.trans hc)
          simp [hnx, hT_true]
    · subst hPreEq
      have hRevConcat : (pre'.concat p).reverse = p :: pre'.reverse := by rw [List.concat_eq_append]; simp
      have hPrevRev' : chainNext prev (suf.reverse ++ x :: (p :: pre'.reverse)) := by
        simpa [hRevConcat] using hPrevRev
      have hHead' := chainNext_head_append suf.reverse x (p :: pre'.reverse) hPrevRev'
      dsimp only at hHead'
      have hpx : prev x = p := hHead'.1
      have hneX : p ≠ x := fun heq => hPreNin (by simp [heq])
      rw [List.concat_eq_append]
      simp [hpx, hneX, hT_true]
  · intro hne
    have hHeadL : head = (pre ++ x :: suf).head (by simp) := hHd (by simp)
    cases pre with
    | nil =>
        cases suf with
        | nil => exact absurd rfl hne
        | cons q suf' =>
            dsimp only at hTail
            simp only [List.nil_append, List.head_cons] at hHeadL ⊢
            simp [hHeadL, hTail.1]
    | cons a pre' =>
        have hax : x ≠ a := fun heq => hPreNin (heq ▸ List.mem_cons_self)
        simp only [List.cons_append, List.head_cons] at hHeadL ⊢; simp [hHeadL, hax]
  · rw [List.reverse_append]
    have hNdRev : (suf.reverse ++ x :: pre.reverse).Nodup := by
      simpa [List.reverse_append] using List.nodup_reverse.mpr hNd
    have hNextR : chainNext next (pre.reverse.reverse ++ x :: suf.reverse.reverse) := by simpa using hNext
    exact chainNext_erase_fwd suf.reverse pre.reverse x hNdRev hPrevRev hNextR

private structure DLLCfg (n : Nat) where
  free : Fin n → Bool
  hasFree : Bool
  head : Fin n
  prev : Fin n → Fin n
  next : Fin n → Fin n

private def dllPushCfg {n : Nat} (D : DLLCfg n) (x : Fin n) : DLLCfg n where
  free y := if y = x then true else D.free y
  hasFree := true
  head := x
  prev y := if y = x then x else if D.hasFree = true ∧ y = D.head then x else D.prev y
  next y := if y = x then (if D.hasFree = true then D.head else x) else D.next y

private def dllUnlinkCfg {n : Nat} (D : DLLCfg n) (x : Fin n) : DLLCfg n where
  free y := if y = x then false else D.free y
  hasFree := if D.prev x = x ∧ D.next x = x then false else D.hasFree
  head := if x = D.head then D.next x else D.head
  prev y := if D.next x ≠ x ∧ y = D.next x then (if D.prev x = x then D.next x else D.prev x) else D.prev y
  next y := if D.prev x ≠ x ∧ y = D.prev x then (if D.next x = x then D.prev x else D.next x) else D.next y

private abbrev ecF0 (k : Nat) := DynFormula set2Schema eqCardRelSchema eqCardFnSchema 1 false false k
private abbrev ecT0 (k : Nat) := DynTerm eqCardFnSchema 1 k
private abbrev ecC0 (k : Nat) := DynCondTerm set2Schema eqCardRelSchema eqCardFnSchema 1 false false k

private def ecFRel {k : Nat} (j : Fin eqCardRelSchema.numRels) (t : Fin (eqCardRelSchema.arity j) → ecT0 k) :
    ecF0 k := .auxRel j t

private def ecFn0 {k : Nat} (f : Fin eqCardFnSchema.numFns) (hf : eqCardFnSchema.arity f = 0 := by decide) :
    ecT0 k := .mkFn f (fun i => Fin.elim0 (Fin.cast hf i))

private def ecFn1 {k : Nat} (f : Fin eqCardFnSchema.numFns) (t : ecT0 k)
    (hf : eqCardFnSchema.arity f = 1 := by decide) : ecT0 k :=
  .mkFn f (fun i => (fun _ : Fin 1 => t) (Fin.cast hf i))

@[simp] private theorem ecFn0_eval {n k : Nat} (hn : 0 < n) (Aux : DynConfig eqCardRelSchema eqCardFnSchema n)
    (cs : Fin 1 → Fin n) (env : Fin k → Fin n) (f : Fin eqCardFnSchema.numFns) (hf : eqCardFnSchema.arity f = 0) :
    (ecFn0 f hf).eval hn Aux.fns cs env = Aux.fns f (fun i => Fin.elim0 (Fin.cast hf i)) := by
  unfold ecFn0 DynTerm.mkFn DynTerm.eval
  congr 1; funext i; exact Fin.elim0 (Fin.cast hf i)

@[simp] private theorem ecFn1_eval {n k : Nat} (hn : 0 < n) (Aux : DynConfig eqCardRelSchema eqCardFnSchema n)
    (cs : Fin 1 → Fin n) (env : Fin k → Fin n) (f : Fin eqCardFnSchema.numFns) (t : ecT0 k)
    (hf : eqCardFnSchema.arity f = 1) :
    (ecFn1 f t hf).eval hn Aux.fns cs env = Aux.fns f (fun _ => t.eval hn Aux.fns cs env) := by
  unfold ecFn1 DynTerm.mkFn
  change Aux.fns f ((DynTermVec.ofFn (eqCardFnSchema.arity f) _).eval hn Aux.fns cs env) = _
  rw [DynTermVec.eval_ofFn]

private structure DLLSyn where
  hasFJ : Fin eqCardRelSchema.numRels
  freeJ : Fin eqCardRelSchema.numRels
  headF : Fin eqCardFnSchema.numFns
  prevF : Fin eqCardFnSchema.numFns
  nextF : Fin eqCardFnSchema.numFns
  harHF : eqCardRelSchema.arity hasFJ = 0
  harFr : eqCardRelSchema.arity freeJ = 1
  harHd : eqCardFnSchema.arity headF = 0
  harPr : eqCardFnSchema.arity prevF = 1
  harNx : eqCardFnSchema.arity nextF = 1

private def dllA : DLLSyn := ⟨ecHasFA, ecFreeA, ecHeadA, ecPrevA, ecNextA, rfl, rfl, rfl, rfl, rfl⟩
private def dllB : DLLSyn := ⟨ecHasFB, ecFreeB, ecHeadB, ecPrevB, ecNextB, rfl, rfl, rfl, rfl, rfl⟩

private def getDLL {n : Nat} (S : DLLSyn) (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) : DLLCfg n where
  free y := Aux.rels.rel S.freeJ (fun i => (fun _ : Fin 1 => y) (Fin.cast S.harFr i))
  hasFree := Aux.rels.rel S.hasFJ (fun i => Fin.elim0 (Fin.cast S.harHF i))
  head := Aux.fns S.headF (fun i => Fin.elim0 (Fin.cast S.harHd i))
  prev y := Aux.fns S.prevF (fun i => (fun _ : Fin 1 => y) (Fin.cast S.harPr i))
  next y := Aux.fns S.nextF (fun i => (fun _ : Fin 1 => y) (Fin.cast S.harNx i))

private def synHasF {k : Nat} (S : DLLSyn) : ecF0 k :=
  .auxRel S.hasFJ (fun i => Fin.elim0 (Fin.cast S.harHF i))
private def synFreeF {k : Nat} (S : DLLSyn) (t : ecT0 k) : ecF0 k :=
  .auxRel S.freeJ (fun i => (fun _ : Fin 1 => t) (Fin.cast S.harFr i))
private def synHeadT {k : Nat} (S : DLLSyn) : ecT0 k := ecFn0 S.headF S.harHd
private def synPrevT {k : Nat} (S : DLLSyn) (t : ecT0 k) : ecT0 k := ecFn1 S.prevF t S.harPr
private def synNextT {k : Nat} (S : DLLSyn) (t : ecT0 k) : ecT0 k := ecFn1 S.nextF t S.harNx

@[simp] private theorem synHasF_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n) (D : DLLSyn) :
    (synHasF D).eval hn S Aux cs env = (getDLL D Aux).hasFree := by
  unfold synHasF getDLL DynFormula.eval; congr 1; funext i; exact Fin.elim0 (Fin.cast D.harHF i)

@[simp] private theorem synFreeF_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n)
    (D : DLLSyn) (t : ecT0 k) :
    (synFreeF D t).eval hn S Aux cs env = (getDLL D Aux).free (t.eval hn Aux.fns cs env) := rfl

private def synPushFree {k : Nat} (D : DLLSyn) (y x : ecT0 k) : ecF0 k :=
  .or (.eq y x) (synFreeF D y)

private def synPushPrev {k : Nat} (D : DLLSyn) (y x : ecT0 k) : ecC0 k :=
  .ite (.eq y x) (.base x) (.ite (.and (synHasF D) (.eq y (synHeadT D))) (.base x) (.base (synPrevT D y)))

private def synPushNext {k : Nat} (D : DLLSyn) (y x : ecT0 k) : ecC0 k :=
  .ite (.eq y x) (.ite (synHasF D) (.base (synHeadT D)) (.base x)) (.base (synNextT D y))

private def synUnlinkHasF {k : Nat} (D : DLLSyn) (x : ecT0 k) : ecF0 k :=
  .and (synHasF D) (.not (.and (.eq (synPrevT D x) x) (.eq (synNextT D x) x)))

private def synUnlinkFree {k : Nat} (D : DLLSyn) (y x : ecT0 k) : ecF0 k :=
  .and (.not (.eq y x)) (synFreeF D y)

private def synUnlinkHead {k : Nat} (D : DLLSyn) (x : ecT0 k) : ecC0 k :=
  .ite (.eq x (synHeadT D)) (.base (synNextT D x)) (.base (synHeadT D))

private def synUnlinkPrev {k : Nat} (D : DLLSyn) (y x : ecT0 k) : ecC0 k :=
  .ite (.and (.not (.eq (synNextT D x) x)) (.eq y (synNextT D x)))
    (.ite (.eq (synPrevT D x) x) (.base (synNextT D x)) (.base (synPrevT D x))) (.base (synPrevT D y))

private def synUnlinkNext {k : Nat} (D : DLLSyn) (y x : ecT0 k) : ecC0 k :=
  .ite (.and (.not (.eq (synPrevT D x) x)) (.eq y (synPrevT D x)))
    (.ite (.eq (synNextT D x) x) (.base (synPrevT D x)) (.base (synNextT D x))) (.base (synNextT D y))

@[simp] private theorem synPushFree_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n)
    (D : DLLSyn) (y x : ecT0 k) :
    (synPushFree D y x).eval hn S Aux cs env =
      (dllPushCfg (getDLL D Aux) (x.eval hn Aux.fns cs env)).free (y.eval hn Aux.fns cs env) := by
  simp [synPushFree, dllPushCfg, DynFormula.eval]

@[simp] private theorem synPushPrev_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n)
    (D : DLLSyn) (y x : ecT0 k) :
    (synPushPrev D y x).eval hn S Aux cs env =
      (dllPushCfg (getDLL D Aux) (x.eval hn Aux.fns cs env)).prev (y.eval hn Aux.fns cs env) := by
  simp only [synPushPrev, dllPushCfg, DynCondTerm.eval, DynFormula.eval, synHasF_eval]
  have hHead : (synHeadT D).eval hn Aux.fns cs env = (getDLL D Aux).head := by simp [synHeadT, getDLL]
  have hPrev : ∀ t : ecT0 k, (synPrevT D t).eval hn Aux.fns cs env =
      (getDLL D Aux).prev (t.eval hn Aux.fns cs env) := fun t => by simp [synPrevT, getDLL]
  rw [hHead, hPrev]
  by_cases h1 : y.eval hn Aux.fns cs env = x.eval hn Aux.fns cs env <;>
    by_cases h2 : (getDLL D Aux).hasFree = true ∧ y.eval hn Aux.fns cs env = (getDLL D Aux).head <;>
    simp [h1, h2]

@[simp] private theorem synPushNext_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n)
    (D : DLLSyn) (y x : ecT0 k) :
    (synPushNext D y x).eval hn S Aux cs env =
      (dllPushCfg (getDLL D Aux) (x.eval hn Aux.fns cs env)).next (y.eval hn Aux.fns cs env) := by
  simp only [synPushNext, dllPushCfg, DynCondTerm.eval, DynFormula.eval, synHasF_eval]
  have hHead : (synHeadT D).eval hn Aux.fns cs env = (getDLL D Aux).head := by simp [synHeadT, getDLL]
  have hNext : ∀ t : ecT0 k, (synNextT D t).eval hn Aux.fns cs env =
      (getDLL D Aux).next (t.eval hn Aux.fns cs env) := fun t => by simp [synNextT, getDLL]
  rw [hHead, hNext]
  by_cases h1 : y.eval hn Aux.fns cs env = x.eval hn Aux.fns cs env <;>
    by_cases h2 : (getDLL D Aux).hasFree = true <;> simp [h1, h2]

@[simp] private theorem synUnlinkHasF_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n)
    (D : DLLSyn) (x : ecT0 k) :
    (synUnlinkHasF D x).eval hn S Aux cs env =
      (dllUnlinkCfg (getDLL D Aux) (x.eval hn Aux.fns cs env)).hasFree := by
  simp only [synUnlinkHasF, dllUnlinkCfg, DynFormula.eval, synHasF_eval]
  have hPrev : ∀ t : ecT0 k, (synPrevT D t).eval hn Aux.fns cs env =
      (getDLL D Aux).prev (t.eval hn Aux.fns cs env) := fun t => by simp [synPrevT, getDLL]
  have hNext : ∀ t : ecT0 k, (synNextT D t).eval hn Aux.fns cs env =
      (getDLL D Aux).next (t.eval hn Aux.fns cs env) := fun t => by simp [synNextT, getDLL]
  rw [hPrev, hNext]
  cases (getDLL D Aux).hasFree <;>
    by_cases hp : (getDLL D Aux).prev (x.eval hn Aux.fns cs env) = x.eval hn Aux.fns cs env <;>
    by_cases hnx : (getDLL D Aux).next (x.eval hn Aux.fns cs env) = x.eval hn Aux.fns cs env <;>
    simp [hp, hnx]

@[simp] private theorem synUnlinkFree_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n)
    (D : DLLSyn) (y x : ecT0 k) :
    (synUnlinkFree D y x).eval hn S Aux cs env =
      (dllUnlinkCfg (getDLL D Aux) (x.eval hn Aux.fns cs env)).free (y.eval hn Aux.fns cs env) := by
  simp [synUnlinkFree, dllUnlinkCfg, DynFormula.eval]

@[simp] private theorem synUnlinkHead_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n)
    (D : DLLSyn) (x : ecT0 k) :
    (synUnlinkHead D x).eval hn S Aux cs env =
      (dllUnlinkCfg (getDLL D Aux) (x.eval hn Aux.fns cs env)).head := by
  simp only [synUnlinkHead, dllUnlinkCfg, DynCondTerm.eval, DynFormula.eval]
  have hHead : (synHeadT D).eval hn Aux.fns cs env = (getDLL D Aux).head := by simp [synHeadT, getDLL]
  have hNext : ∀ t : ecT0 k, (synNextT D t).eval hn Aux.fns cs env =
      (getDLL D Aux).next (t.eval hn Aux.fns cs env) := fun t => by simp [synNextT, getDLL]
  rw [hHead, hNext]
  by_cases h : x.eval hn Aux.fns cs env = (getDLL D Aux).head <;> simp [h]

@[simp] private theorem synUnlinkPrev_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n)
    (D : DLLSyn) (y x : ecT0 k) :
    (synUnlinkPrev D y x).eval hn S Aux cs env =
      (dllUnlinkCfg (getDLL D Aux) (x.eval hn Aux.fns cs env)).prev (y.eval hn Aux.fns cs env) := by
  simp only [synUnlinkPrev, dllUnlinkCfg, DynCondTerm.eval, DynFormula.eval]
  have hPrev : ∀ t : ecT0 k, (synPrevT D t).eval hn Aux.fns cs env =
      (getDLL D Aux).prev (t.eval hn Aux.fns cs env) := fun t => by simp [synPrevT, getDLL]
  have hNext : ∀ t : ecT0 k, (synNextT D t).eval hn Aux.fns cs env =
      (getDLL D Aux).next (t.eval hn Aux.fns cs env) := fun t => by simp [synNextT, getDLL]
  simp only [hPrev, hNext]
  by_cases h1 : (getDLL D Aux).next (x.eval hn Aux.fns cs env) ≠ x.eval hn Aux.fns cs env ∧
      y.eval hn Aux.fns cs env = (getDLL D Aux).next (x.eval hn Aux.fns cs env) <;>
    by_cases h2 : (getDLL D Aux).prev (x.eval hn Aux.fns cs env) = x.eval hn Aux.fns cs env <;>
    simp [h1, h2]

@[simp] private theorem synUnlinkNext_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n)
    (D : DLLSyn) (y x : ecT0 k) :
    (synUnlinkNext D y x).eval hn S Aux cs env =
      (dllUnlinkCfg (getDLL D Aux) (x.eval hn Aux.fns cs env)).next (y.eval hn Aux.fns cs env) := by
  simp only [synUnlinkNext, dllUnlinkCfg, DynCondTerm.eval, DynFormula.eval]
  have hPrev : ∀ t : ecT0 k, (synPrevT D t).eval hn Aux.fns cs env =
      (getDLL D Aux).prev (t.eval hn Aux.fns cs env) := fun t => by simp [synPrevT, getDLL]
  have hNext : ∀ t : ecT0 k, (synNextT D t).eval hn Aux.fns cs env =
      (getDLL D Aux).next (t.eval hn Aux.fns cs env) := fun t => by simp [synNextT, getDLL]
  simp only [hPrev, hNext]
  by_cases h1 : (getDLL D Aux).prev (x.eval hn Aux.fns cs env) ≠ x.eval hn Aux.fns cs env ∧
      y.eval hn Aux.fns cs env = (getDLL D Aux).prev (x.eval hn Aux.fns cs env) <;>
    by_cases h2 : (getDLL D Aux).next (x.eval hn Aux.fns cs env) = x.eval hn Aux.fns cs env <;>
    simp [h1, h2]

private def mkECCfg {n : Nat} (DA DB : DLLCfg n) (pA pB : Fin n → Bool) (ab ba : Fin n → Fin n) :
    DynConfig eqCardRelSchema eqCardFnSchema n where
  rels := ⟨fun
    | ⟨0, _⟩ => fun _ => DA.hasFree
    | ⟨1, _⟩ => fun _ => DB.hasFree
    | ⟨2, _⟩ => fun t => pA (t 0)
    | ⟨3, _⟩ => fun t => DA.free (t 0)
    | ⟨4, _⟩ => fun t => pB (t 0)
    | ⟨5, _⟩ => fun t => DB.free (t 0)⟩
  fns
    | ⟨0, _⟩ => fun _ => DA.head
    | ⟨1, _⟩ => fun _ => DB.head
    | ⟨2, _⟩ => fun t => DA.prev (t 0)
    | ⟨3, _⟩ => fun t => DA.next (t 0)
    | ⟨4, _⟩ => fun t => DB.prev (t 0)
    | ⟨5, _⟩ => fun t => DB.next (t 0)
    | ⟨6, _⟩ => fun t => ab (t 0)
    | ⟨7, _⟩ => fun t => ba (t 0)

private def ecStep {n : Nat} (S : FinStruct set2Schema n) (Aux : DynConfig eqCardRelSchema eqCardFnSchema n)
    (op : DynOp) (r : Fin set2Schema.numRels) (x : Fin n) : DynConfig eqCardRelSchema eqCardFnSchema n :=
  let DA := getDLL dllA Aux; let DB := getDLL dllB Aux
  let pA := fun z => Aux.rels.rel ecPairedA (fun _ => z)
  let pB := fun z => Aux.rels.rel ecPairedB (fun _ => z)
  let ab := fun z => Aux.fns ecPairAB (fun _ => z)
  let ba := fun z => Aux.fns ecPairBA (fun _ => z)
  match r, op with
  | ⟨0, _⟩, .insert =>
      if S.rel set2A (fun _ => x) then Aux
      else if DB.hasFree then
        let b₀ := DB.head
        mkECCfg DA (dllUnlinkCfg DB b₀) (fun y => if y = x then true else pA y)
          (fun y => if y = b₀ then true else pB y) (fun y => if y = x then b₀ else ab y)
          (fun y => if y = b₀ then x else ba y)
      else mkECCfg (dllPushCfg DA x) DB pA pB ab ba
  | ⟨0, _⟩, .delete =>
      if !S.rel set2A (fun _ => x) then Aux
      else if DA.free x then mkECCfg (dllUnlinkCfg DA x) DB pA pB ab ba
      else if DA.hasFree then
        let a₀ := DA.head; let b := ab x
        mkECCfg (dllUnlinkCfg DA a₀) DB
          (fun y => if y = x then false else if y = a₀ then true else pA y) pB
          (fun y => if y = a₀ then b else ab y) (fun y => if y = b then a₀ else ba y)
      else
        let b := ab x
        mkECCfg DA (dllPushCfg DB b) (fun y => if y = x then false else pA y)
          (fun y => if y = b then false else pB y) ab ba
  | ⟨1, _⟩, .insert =>
      if S.rel set2B (fun _ => x) then Aux
      else if DA.hasFree then
        let a₀ := DA.head
        mkECCfg (dllUnlinkCfg DA a₀) DB (fun y => if y = a₀ then true else pA y)
          (fun y => if y = x then true else pB y) (fun y => if y = a₀ then x else ab y)
          (fun y => if y = x then a₀ else ba y)
      else mkECCfg DA (dllPushCfg DB x) pA pB ab ba
  | ⟨1, _⟩, .delete =>
      if !S.rel set2B (fun _ => x) then Aux
      else if DB.free x then mkECCfg DA (dllUnlinkCfg DB x) pA pB ab ba
      else if DB.hasFree then
        let b₀ := DB.head; let a := ba x
        mkECCfg DA (dllUnlinkCfg DB b₀) pA
          (fun y => if y = x then false else if y = b₀ then true else pB y)
          (fun y => if y = a then b₀ else ab y) (fun y => if y = b₀ then a else ba y)
      else
        let a := ba x
        mkECCfg (dllPushCfg DA a) DB (fun y => if y = a then false else pA y)
          (fun y => if y = x then false else pB y) ab ba

private def ecUpdRel (op : DynOp) (r : Fin set2Schema.numRels) (j : Fin eqCardRelSchema.numRels) :
    ecF0 (eqCardRelSchema.arity j + set2Schema.arity r) :=
  match r, j, op with
  | ⟨0, _⟩, ⟨0, _⟩, .insert =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      .or (.and (.not (.inRel set2A fun _ => x)) (.not (synHasF dllB))) (synHasF dllA)
  | ⟨0, _⟩, ⟨1, _⟩, .insert =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      qfIteF (.not (.inRel set2A fun _ => x))
        (qfIteF (synHasF dllB) (synUnlinkHasF dllB (synHeadT dllB)) (synHasF dllB)) (synHasF dllB)
  | ⟨0, _⟩, ⟨2, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.not (.inRel set2A fun _ => x)) (synHasF dllB))
        (.or (.eq y x) (ecFRel ecPairedA fun _ => y)) (ecFRel ecPairedA fun _ => y)
  | ⟨0, _⟩, ⟨3, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.not (.inRel set2A fun _ => x)) (.not (synHasF dllB)))
        (synPushFree dllA y x) (synFreeF dllA y)
  | ⟨0, _⟩, ⟨4, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.not (.inRel set2A fun _ => x)) (synHasF dllB))
        (.or (.eq y (synHeadT dllB)) (ecFRel ecPairedB fun _ => y)) (ecFRel ecPairedB fun _ => y)
  | ⟨0, _⟩, ⟨5, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.not (.inRel set2A fun _ => x)) (synHasF dllB))
        (synUnlinkFree dllB y (synHeadT dllB)) (synFreeF dllB y)
  | ⟨0, _⟩, ⟨0, _⟩, .delete =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      qfIteF (.inRel set2A fun _ => x)
        (qfIteF (synFreeF dllA x) (synUnlinkHasF dllA x)
          (qfIteF (synHasF dllA) (synUnlinkHasF dllA (synHeadT dllA)) (synHasF dllA))) (synHasF dllA)
  | ⟨0, _⟩, ⟨1, _⟩, .delete =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      qfIteF (.and (.inRel set2A fun _ => x) (.and (.not (synFreeF dllA x)) (.not (synHasF dllA))))
        (.boolConst true) (synHasF dllB)
  | ⟨0, _⟩, ⟨2, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.inRel set2A fun _ => x) (.not (synFreeF dllA x)))
        (qfIteF (synHasF dllA) (.and (.not (.eq y x)) (.or (.eq y (synHeadT dllA)) (ecFRel ecPairedA fun _ => y)))
          (.and (.not (.eq y x)) (ecFRel ecPairedA fun _ => y))) (ecFRel ecPairedA fun _ => y)
  | ⟨0, _⟩, ⟨3, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.inRel set2A fun _ => x)
        (qfIteF (synFreeF dllA x) (synUnlinkFree dllA y x)
          (qfIteF (synHasF dllA) (synUnlinkFree dllA y (synHeadT dllA)) (synFreeF dllA y))) (synFreeF dllA y)
  | ⟨0, _⟩, ⟨4, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.inRel set2A fun _ => x) (.and (.not (synFreeF dllA x)) (.not (synHasF dllA))))
        (.and (.not (.eq y (ecFn1 ecPairAB x))) (ecFRel ecPairedB fun _ => y)) (ecFRel ecPairedB fun _ => y)
  | ⟨0, _⟩, ⟨5, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.inRel set2A fun _ => x) (.and (.not (synFreeF dllA x)) (.not (synHasF dllA))))
        (synPushFree dllB y (ecFn1 ecPairAB x)) (synFreeF dllB y)
  | ⟨1, _⟩, ⟨1, _⟩, .insert =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      .or (.and (.not (.inRel set2B fun _ => x)) (.not (synHasF dllA))) (synHasF dllB)
  | ⟨1, _⟩, ⟨0, _⟩, .insert =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      qfIteF (.not (.inRel set2B fun _ => x))
        (qfIteF (synHasF dllA) (synUnlinkHasF dllA (synHeadT dllA)) (synHasF dllA)) (synHasF dllA)
  | ⟨1, _⟩, ⟨4, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.not (.inRel set2B fun _ => x)) (synHasF dllA))
        (.or (.eq y x) (ecFRel ecPairedB fun _ => y)) (ecFRel ecPairedB fun _ => y)
  | ⟨1, _⟩, ⟨5, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.not (.inRel set2B fun _ => x)) (.not (synHasF dllA)))
        (synPushFree dllB y x) (synFreeF dllB y)
  | ⟨1, _⟩, ⟨2, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.not (.inRel set2B fun _ => x)) (synHasF dllA))
        (.or (.eq y (synHeadT dllA)) (ecFRel ecPairedA fun _ => y)) (ecFRel ecPairedA fun _ => y)
  | ⟨1, _⟩, ⟨3, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.not (.inRel set2B fun _ => x)) (synHasF dllA))
        (synUnlinkFree dllA y (synHeadT dllA)) (synFreeF dllA y)
  | ⟨1, _⟩, ⟨1, _⟩, .delete =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      qfIteF (.inRel set2B fun _ => x)
        (qfIteF (synFreeF dllB x) (synUnlinkHasF dllB x)
          (qfIteF (synHasF dllB) (synUnlinkHasF dllB (synHeadT dllB)) (synHasF dllB))) (synHasF dllB)
  | ⟨1, _⟩, ⟨0, _⟩, .delete =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      qfIteF (.and (.inRel set2B fun _ => x) (.and (.not (synFreeF dllB x)) (.not (synHasF dllB))))
        (.boolConst true) (synHasF dllA)
  | ⟨1, _⟩, ⟨4, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.inRel set2B fun _ => x) (.not (synFreeF dllB x)))
        (qfIteF (synHasF dllB) (.and (.not (.eq y x)) (.or (.eq y (synHeadT dllB)) (ecFRel ecPairedB fun _ => y)))
          (.and (.not (.eq y x)) (ecFRel ecPairedB fun _ => y))) (ecFRel ecPairedB fun _ => y)
  | ⟨1, _⟩, ⟨5, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.inRel set2B fun _ => x)
        (qfIteF (synFreeF dllB x) (synUnlinkFree dllB y x)
          (qfIteF (synHasF dllB) (synUnlinkFree dllB y (synHeadT dllB)) (synFreeF dllB y))) (synFreeF dllB y)
  | ⟨1, _⟩, ⟨2, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.inRel set2B fun _ => x) (.and (.not (synFreeF dllB x)) (.not (synHasF dllB))))
        (.and (.not (.eq y (ecFn1 ecPairBA x))) (ecFRel ecPairedA fun _ => y)) (ecFRel ecPairedA fun _ => y)
  | ⟨1, _⟩, ⟨3, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      qfIteF (.and (.inRel set2B fun _ => x) (.and (.not (synFreeF dllB x)) (.not (synHasF dllB))))
        (synPushFree dllA y (ecFn1 ecPairBA x)) (synFreeF dllA y)

private def ecUpdFn (op : DynOp) (r : Fin set2Schema.numRels) (f : Fin eqCardFnSchema.numFns) :
    ecC0 (eqCardFnSchema.arity f + set2Schema.arity r) :=
  match r, f, op with
  | ⟨0, _⟩, ⟨0, _⟩, .insert =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      .ite (.and (.not (.inRel set2A fun _ => x)) (.not (synHasF dllB))) (.base x) (.base (synHeadT dllA))
  | ⟨0, _⟩, ⟨1, _⟩, .insert =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      .ite (.and (.not (.inRel set2A fun _ => x)) (synHasF dllB))
        (synUnlinkHead dllB (synHeadT dllB)) (.base (synHeadT dllB))
  | ⟨0, _⟩, ⟨2, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2A fun _ => x)) (.not (synHasF dllB)))
        (synPushPrev dllA y x) (.base (synPrevT dllA y))
  | ⟨0, _⟩, ⟨3, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2A fun _ => x)) (.not (synHasF dllB)))
        (synPushNext dllA y x) (.base (synNextT dllA y))
  | ⟨0, _⟩, ⟨4, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2A fun _ => x)) (synHasF dllB))
        (synUnlinkPrev dllB y (synHeadT dllB)) (.base (synPrevT dllB y))
  | ⟨0, _⟩, ⟨5, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2A fun _ => x)) (synHasF dllB))
        (synUnlinkNext dllB y (synHeadT dllB)) (.base (synNextT dllB y))
  | ⟨0, _⟩, ⟨6, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2A fun _ => x)) (.and (synHasF dllB) (.eq y x)))
        (.base (synHeadT dllB)) (.base (ecFn1 ecPairAB y))
  | ⟨0, _⟩, ⟨7, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2A fun _ => x)) (.and (synHasF dllB) (.eq y (synHeadT dllB))))
        (.base x) (.base (ecFn1 ecPairBA y))
  | ⟨0, _⟩, ⟨0, _⟩, .delete =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      .ite (.inRel set2A fun _ => x)
        (.ite (synFreeF dllA x) (synUnlinkHead dllA x)
          (.ite (synHasF dllA) (synUnlinkHead dllA (synHeadT dllA)) (.base (synHeadT dllA)))) (.base (synHeadT dllA))
  | ⟨0, _⟩, ⟨1, _⟩, .delete =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      .ite (.and (.inRel set2A fun _ => x) (.and (.not (synFreeF dllA x)) (.not (synHasF dllA))))
        (.base (ecFn1 ecPairAB x)) (.base (synHeadT dllB))
  | ⟨0, _⟩, ⟨2, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.inRel set2A fun _ => x)
        (.ite (synFreeF dllA x) (synUnlinkPrev dllA y x)
          (.ite (synHasF dllA) (synUnlinkPrev dllA y (synHeadT dllA)) (.base (synPrevT dllA y))))
        (.base (synPrevT dllA y))
  | ⟨0, _⟩, ⟨3, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.inRel set2A fun _ => x)
        (.ite (synFreeF dllA x) (synUnlinkNext dllA y x)
          (.ite (synHasF dllA) (synUnlinkNext dllA y (synHeadT dllA)) (.base (synNextT dllA y))))
        (.base (synNextT dllA y))
  | ⟨0, _⟩, ⟨4, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.inRel set2A fun _ => x) (.and (.not (synFreeF dllA x)) (.not (synHasF dllA))))
        (synPushPrev dllB y (ecFn1 ecPairAB x)) (.base (synPrevT dllB y))
  | ⟨0, _⟩, ⟨5, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.inRel set2A fun _ => x) (.and (.not (synFreeF dllA x)) (.not (synHasF dllA))))
        (synPushNext dllB y (ecFn1 ecPairAB x)) (.base (synNextT dllB y))
  | ⟨0, _⟩, ⟨6, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.inRel set2A fun _ => x) (.and (.not (synFreeF dllA x))
          (.and (synHasF dllA) (.eq y (synHeadT dllA)))))
        (.base (ecFn1 ecPairAB x)) (.base (ecFn1 ecPairAB y))
  | ⟨0, _⟩, ⟨7, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.inRel set2A fun _ => x) (.and (.not (synFreeF dllA x))
          (.and (synHasF dllA) (.eq y (ecFn1 ecPairAB x)))))
        (.base (synHeadT dllA)) (.base (ecFn1 ecPairBA y))
  | ⟨1, _⟩, ⟨1, _⟩, .insert =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      .ite (.and (.not (.inRel set2B fun _ => x)) (.not (synHasF dllA))) (.base x) (.base (synHeadT dllB))
  | ⟨1, _⟩, ⟨0, _⟩, .insert =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      .ite (.and (.not (.inRel set2B fun _ => x)) (synHasF dllA))
        (synUnlinkHead dllA (synHeadT dllA)) (.base (synHeadT dllA))
  | ⟨1, _⟩, ⟨4, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2B fun _ => x)) (.not (synHasF dllA)))
        (synPushPrev dllB y x) (.base (synPrevT dllB y))
  | ⟨1, _⟩, ⟨5, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2B fun _ => x)) (.not (synHasF dllA)))
        (synPushNext dllB y x) (.base (synNextT dllB y))
  | ⟨1, _⟩, ⟨2, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2B fun _ => x)) (synHasF dllA))
        (synUnlinkPrev dllA y (synHeadT dllA)) (.base (synPrevT dllA y))
  | ⟨1, _⟩, ⟨3, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2B fun _ => x)) (synHasF dllA))
        (synUnlinkNext dllA y (synHeadT dllA)) (.base (synNextT dllA y))
  | ⟨1, _⟩, ⟨7, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2B fun _ => x)) (.and (synHasF dllA) (.eq y x)))
        (.base (synHeadT dllA)) (.base (ecFn1 ecPairBA y))
  | ⟨1, _⟩, ⟨6, _⟩, .insert =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.not (.inRel set2B fun _ => x)) (.and (synHasF dllA) (.eq y (synHeadT dllA))))
        (.base x) (.base (ecFn1 ecPairAB y))
  | ⟨1, _⟩, ⟨1, _⟩, .delete =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      .ite (.inRel set2B fun _ => x)
        (.ite (synFreeF dllB x) (synUnlinkHead dllB x)
          (.ite (synHasF dllB) (synUnlinkHead dllB (synHeadT dllB)) (.base (synHeadT dllB)))) (.base (synHeadT dllB))
  | ⟨1, _⟩, ⟨0, _⟩, .delete =>
      let x : ecT0 1 := .var ⟨0, by decide⟩
      .ite (.and (.inRel set2B fun _ => x) (.and (.not (synFreeF dllB x)) (.not (synHasF dllB))))
        (.base (ecFn1 ecPairBA x)) (.base (synHeadT dllA))
  | ⟨1, _⟩, ⟨4, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.inRel set2B fun _ => x)
        (.ite (synFreeF dllB x) (synUnlinkPrev dllB y x)
          (.ite (synHasF dllB) (synUnlinkPrev dllB y (synHeadT dllB)) (.base (synPrevT dllB y))))
        (.base (synPrevT dllB y))
  | ⟨1, _⟩, ⟨5, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.inRel set2B fun _ => x)
        (.ite (synFreeF dllB x) (synUnlinkNext dllB y x)
          (.ite (synHasF dllB) (synUnlinkNext dllB y (synHeadT dllB)) (.base (synNextT dllB y))))
        (.base (synNextT dllB y))
  | ⟨1, _⟩, ⟨2, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.inRel set2B fun _ => x) (.and (.not (synFreeF dllB x)) (.not (synHasF dllB))))
        (synPushPrev dllA y (ecFn1 ecPairBA x)) (.base (synPrevT dllA y))
  | ⟨1, _⟩, ⟨3, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.inRel set2B fun _ => x) (.and (.not (synFreeF dllB x)) (.not (synHasF dllB))))
        (synPushNext dllA y (ecFn1 ecPairBA x)) (.base (synNextT dllA y))
  | ⟨1, _⟩, ⟨7, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.inRel set2B fun _ => x) (.and (.not (synFreeF dllB x))
          (.and (synHasF dllB) (.eq y (synHeadT dllB)))))
        (.base (ecFn1 ecPairBA x)) (.base (ecFn1 ecPairBA y))
  | ⟨1, _⟩, ⟨6, _⟩, .delete =>
      let y : ecT0 2 := .var ⟨0, by decide⟩; let x : ecT0 2 := .var ⟨1, by decide⟩
      .ite (.and (.inRel set2B fun _ => x) (.and (.not (synFreeF dllB x))
          (.and (synHasF dllB) (.eq y (ecFn1 ecPairBA x)))))
        (.base (synHeadT dllB)) (.base (ecFn1 ecPairAB y))

/-- Constructive `DynQF` program maintaining `EqualCard` via doubly-linked free lists and pairing functions. -/
def eqCardQFProg : DynProgram set2Schema 0 false false where
  τ := eqCardRelSchema
  fnσ := eqCardFnSchema
  nConsts := 1
  initRel _ := .boolConst false
  initFn
    | ⟨0, _⟩ | ⟨1, _⟩ => .base (.constSym ⟨0, by decide⟩)
    | ⟨2, _⟩ => .base (.var ⟨0, by dsimp [eqCardFnSchema]; exact Nat.zero_lt_one⟩)
    | ⟨3, _⟩ => .base (.var ⟨0, by dsimp [eqCardFnSchema]; exact Nat.zero_lt_one⟩)
    | ⟨4, _⟩ => .base (.var ⟨0, by dsimp [eqCardFnSchema]; exact Nat.zero_lt_one⟩)
    | ⟨5, _⟩ => .base (.var ⟨0, by dsimp [eqCardFnSchema]; exact Nat.zero_lt_one⟩)
    | ⟨6, _⟩ => .base (.var ⟨0, by dsimp [eqCardFnSchema]; exact Nat.zero_lt_one⟩)
    | ⟨7, _⟩ => .base (.var ⟨0, by dsimp [eqCardFnSchema]; exact Nat.zero_lt_one⟩)
  updRel := ecUpdRel
  updFn := ecUpdFn
  query := .and (.not (synHasF dllA)) (.not (synHasF dllB))

@[simp] private theorem appEnv_fin0 {n : Nat} (xs : Fin 0 → Fin n) (x : Fin n) :
    appendEnv xs (fun _ : Fin 1 => x) 0 = x := rfl

@[simp] private theorem appEnv_fin1_0 {n : Nat} (xs : Fin 1 → Fin n) (x : Fin n) :
    appendEnv xs (fun _ : Fin 1 => x) 0 = xs ⟨0, Nat.zero_lt_one⟩ := rfl

@[simp] private theorem appEnv_fin1_1 {n : Nat} (xs : Fin 1 → Fin n) (x : Fin n) :
    appendEnv xs (fun _ : Fin 1 => x) 1 = x := rfl

@[simp] private theorem synHeadT_eval {n k : Nat} (hn : 0 < n) (Aux : DynConfig eqCardRelSchema eqCardFnSchema n)
    (cs : Fin 1 → Fin n) (env : Fin k → Fin n) (D : DLLSyn) :
    (synHeadT D).eval hn Aux.fns cs env = (getDLL D Aux).head := by
  simp [synHeadT, getDLL]

@[simp] private theorem synPrevT_eval {n k : Nat} (hn : 0 < n) (Aux : DynConfig eqCardRelSchema eqCardFnSchema n)
    (cs : Fin 1 → Fin n) (env : Fin k → Fin n) (D : DLLSyn) (t : ecT0 k) :
    (synPrevT D t).eval hn Aux.fns cs env = (getDLL D Aux).prev (t.eval hn Aux.fns cs env) := by
  simp [synPrevT, getDLL]

@[simp] private theorem synNextT_eval {n k : Nat} (hn : 0 < n) (Aux : DynConfig eqCardRelSchema eqCardFnSchema n)
    (cs : Fin 1 → Fin n) (env : Fin k → Fin n) (D : DLLSyn) (t : ecT0 k) :
    (synNextT D t).eval hn Aux.fns cs env = (getDLL D Aux).next (t.eval hn Aux.fns cs env) := by
  simp [synNextT, getDLL]

@[simp] private theorem ecFRel_eval {n k : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (cs : Fin 1 → Fin n) (env : Fin k → Fin n)
    (j : Fin eqCardRelSchema.numRels) (t : Fin (eqCardRelSchema.arity j) → ecT0 k) :
    (ecFRel j t).eval hn S Aux cs env = Aux.rels.rel j (fun i => (t i).eval hn Aux.fns cs env) := rfl

private theorem ecStep_eq_rel_A {n : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (op : DynOp) (x : Fin n)
    (j : Fin eqCardRelSchema.numRels) (xs : Fin (eqCardRelSchema.arity j) → Fin n) :
    (eqCardQFProg.stepConfig hn S Aux ⟨op, set2A, fun _ => x⟩).rels.rel j xs =
      (ecStep S Aux op set2A x).rels.rel j xs := by
  have hNorm0 : ∀ (g₁ g₂ : Fin 0 → Fin n), g₁ = g₂ := fun _ _ => funext fun i => Fin.elim0 i
  have hNorm1 : ∀ (g : Fin 1 → Fin n), g = fun _ => g 0 := fun g =>
    funext fun i => congrArg g (Fin.ext (Nat.lt_one_iff.mp i.isLt))
  cases op <;> dsimp only [DynProgram.stepConfig, eqCardQFProg, ecStep]
  · cases hS : S.rel set2A (fun _ => x) <;>
      have hS0 : S.rel 0 (fun _ => x) = _ := hS
    · cases hFB : (getDLL dllB Aux).hasFree <;>
        (revert xs; fin_cases j <;> intro xs <;> dsimp only [eqCardRelSchema] at xs <;>
          dsimp only [ecUpdRel, set2A, mkECCfg] <;>
          simp [qfIteF_eval, DynFormula.eval, DynTerm.eval, hS0, hFB])
      all_goals rfl
    · revert xs; fin_cases j <;> intro xs <;> dsimp only [eqCardRelSchema] at xs <;>
        dsimp only [ecUpdRel, set2A] <;>
        simp [qfIteF_eval, DynFormula.eval, DynTerm.eval, hS0] <;>
        dsimp only [getDLL, dllA, dllB, ecHasFA, ecHasFB, ecPairedA, ecFreeA, ecPairedB, ecFreeB] <;>
        first | exact congrArg (Aux.rels.rel _) (hNorm0 _ _) |
          exact congrArg (Aux.rels.rel _) (hNorm1 xs) |
          exact congrArg (Aux.rels.rel _) (hNorm1 xs).symm
  · cases hS : S.rel set2A (fun _ => x) <;>
      have hS0 : S.rel 0 (fun _ => x) = _ := hS
    · revert xs; fin_cases j <;> intro xs <;> dsimp only [eqCardRelSchema] at xs <;>
        dsimp only [ecUpdRel, set2A] <;>
        simp [qfIteF_eval, DynFormula.eval, DynTerm.eval, hS0] <;>
        dsimp only [getDLL, dllA, dllB, ecHasFA, ecHasFB, ecPairedA, ecFreeA, ecPairedB, ecFreeB] <;>
        first | exact congrArg (Aux.rels.rel _) (hNorm0 _ _) |
          exact congrArg (Aux.rels.rel _) (hNorm1 xs) |
          exact congrArg (Aux.rels.rel _) (hNorm1 xs).symm
    · cases hfx : (getDLL dllA Aux).free x
      · cases hFA : (getDLL dllA Aux).hasFree <;>
          (revert xs; fin_cases j <;> intro xs <;> dsimp only [eqCardRelSchema] at xs <;>
            dsimp only [ecUpdRel, set2A, mkECCfg] <;>
            simp [qfIteF_eval, DynFormula.eval, DynTerm.eval, hS0, hfx, hFA])
        all_goals rfl
      · revert xs; fin_cases j <;> intro xs <;> dsimp only [eqCardRelSchema] at xs <;>
          dsimp only [ecUpdRel, set2A, mkECCfg] <;>
          simp [qfIteF_eval, DynFormula.eval, DynTerm.eval, hS0, hfx]

private theorem ecStep_eq_rel_B {n : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (op : DynOp) (x : Fin n)
    (j : Fin eqCardRelSchema.numRels) (xs : Fin (eqCardRelSchema.arity j) → Fin n) :
    (eqCardQFProg.stepConfig hn S Aux ⟨op, set2B, fun _ => x⟩).rels.rel j xs =
      (ecStep S Aux op set2B x).rels.rel j xs := by
  have hNorm0 : ∀ (g₁ g₂ : Fin 0 → Fin n), g₁ = g₂ := fun _ _ => funext fun i => Fin.elim0 i
  have hNorm1 : ∀ (g : Fin 1 → Fin n), g = fun _ => g 0 := fun g =>
    funext fun i => congrArg g (Fin.ext (Nat.lt_one_iff.mp i.isLt))
  cases op <;> dsimp only [DynProgram.stepConfig, eqCardQFProg, ecStep]
  · cases hS : S.rel set2B (fun _ => x) <;>
      have hS1 : S.rel 1 (fun _ => x) = _ := hS
    · cases hFA : (getDLL dllA Aux).hasFree <;>
        (revert xs; fin_cases j <;> intro xs <;> dsimp only [eqCardRelSchema] at xs <;>
          dsimp only [ecUpdRel, set2B, mkECCfg] <;>
          simp [qfIteF_eval, DynFormula.eval, DynTerm.eval, hS1, hFA])
      all_goals rfl
    · revert xs; fin_cases j <;> intro xs <;> dsimp only [eqCardRelSchema] at xs <;>
        dsimp only [ecUpdRel, set2B] <;>
        simp [qfIteF_eval, DynFormula.eval, DynTerm.eval, hS1] <;>
        dsimp only [getDLL, dllA, dllB, ecHasFA, ecHasFB, ecPairedA, ecFreeA, ecPairedB, ecFreeB] <;>
        first | exact congrArg (Aux.rels.rel _) (hNorm0 _ _) |
          exact congrArg (Aux.rels.rel _) (hNorm1 xs) |
          exact congrArg (Aux.rels.rel _) (hNorm1 xs).symm
  · cases hS : S.rel set2B (fun _ => x) <;>
      have hS1 : S.rel 1 (fun _ => x) = _ := hS
    · revert xs; fin_cases j <;> intro xs <;> dsimp only [eqCardRelSchema] at xs <;>
        dsimp only [ecUpdRel, set2B] <;>
        simp [qfIteF_eval, DynFormula.eval, DynTerm.eval, hS1] <;>
        dsimp only [getDLL, dllA, dllB, ecHasFA, ecHasFB, ecPairedA, ecFreeA, ecPairedB, ecFreeB] <;>
        first | exact congrArg (Aux.rels.rel _) (hNorm0 _ _) |
          exact congrArg (Aux.rels.rel _) (hNorm1 xs) |
          exact congrArg (Aux.rels.rel _) (hNorm1 xs).symm
    · cases hfx : (getDLL dllB Aux).free x
      · cases hFB : (getDLL dllB Aux).hasFree <;>
          (revert xs; fin_cases j <;> intro xs <;> dsimp only [eqCardRelSchema] at xs <;>
            dsimp only [ecUpdRel, set2B, mkECCfg] <;>
            simp [qfIteF_eval, DynFormula.eval, DynTerm.eval, hS1, hfx, hFB])
        all_goals rfl
      · revert xs; fin_cases j <;> intro xs <;> dsimp only [eqCardRelSchema] at xs <;>
          dsimp only [ecUpdRel, set2B, mkECCfg] <;>
          simp [qfIteF_eval, DynFormula.eval, DynTerm.eval, hS1, hfx]

private theorem ecStep_eq_fn_A {n : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (op : DynOp) (x : Fin n)
    (f : Fin eqCardFnSchema.numFns) (xs : Fin (eqCardFnSchema.arity f) → Fin n) :
    (eqCardQFProg.stepConfig hn S Aux ⟨op, set2A, fun _ => x⟩).fns f xs =
      (ecStep S Aux op set2A x).fns f xs := by
  have hNorm0 : ∀ (g₁ g₂ : Fin 0 → Fin n), g₁ = g₂ := fun _ _ => funext fun i => Fin.elim0 i
  have hNorm1 : ∀ (g : Fin 1 → Fin n), g = fun _ => g 0 := fun g =>
    funext fun i => congrArg g (Fin.ext (Nat.lt_one_iff.mp i.isLt))
  cases op <;> dsimp only [DynProgram.stepConfig, eqCardQFProg, ecStep]
  · cases hS : S.rel set2A (fun _ => x) <;>
      have hS0 : S.rel 0 (fun _ => x) = _ := hS
    · cases hFB : (getDLL dllB Aux).hasFree <;>
        (revert xs; fin_cases f <;> intro xs <;> dsimp only [eqCardFnSchema] at xs <;>
          dsimp only [ecUpdFn, set2A, mkECCfg] <;>
          simp [DynCondTerm.eval, DynFormula.eval, DynTerm.eval, hS0, hFB])
      all_goals rfl
    · revert xs; fin_cases f <;> intro xs <;> dsimp only [eqCardFnSchema] at xs <;>
        dsimp only [ecUpdFn, set2A] <;>
        simp [DynCondTerm.eval, DynFormula.eval, DynTerm.eval, hS0] <;>
        dsimp only [getDLL, dllA, dllB, ecHeadA, ecHeadB, ecPrevA, ecPrevB, ecNextA, ecNextB,
          ecPairAB, ecPairBA] <;>
        first | exact congrArg (Aux.fns _) (hNorm0 _ _) |
          exact congrArg (Aux.fns _) (hNorm1 xs) |
          exact congrArg (Aux.fns _) (hNorm1 xs).symm
  · cases hS : S.rel set2A (fun _ => x) <;>
      have hS0 : S.rel 0 (fun _ => x) = _ := hS
    · revert xs; fin_cases f <;> intro xs <;> dsimp only [eqCardFnSchema] at xs <;>
        dsimp only [ecUpdFn, set2A] <;>
        simp [DynCondTerm.eval, DynFormula.eval, DynTerm.eval, hS0] <;>
        dsimp only [getDLL, dllA, dllB, ecHeadA, ecHeadB, ecPrevA, ecPrevB, ecNextA, ecNextB,
          ecPairAB, ecPairBA] <;>
        first | exact congrArg (Aux.fns _) (hNorm0 _ _) |
          exact congrArg (Aux.fns _) (hNorm1 xs) |
          exact congrArg (Aux.fns _) (hNorm1 xs).symm
    · cases hfx : (getDLL dllA Aux).free x
      · cases hFA : (getDLL dllA Aux).hasFree <;>
          (revert xs; fin_cases f <;> intro xs <;> dsimp only [eqCardFnSchema] at xs <;>
            dsimp only [ecUpdFn, set2A, mkECCfg] <;>
            simp [DynCondTerm.eval, DynFormula.eval, DynTerm.eval, hS0, hfx, hFA])
        all_goals rfl
      · revert xs; fin_cases f <;> intro xs <;> dsimp only [eqCardFnSchema] at xs <;>
          dsimp only [ecUpdFn, set2A, mkECCfg] <;>
          simp [DynCondTerm.eval, DynFormula.eval, DynTerm.eval, hS0, hfx]

private theorem ecStep_eq_fn_B {n : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (op : DynOp) (x : Fin n)
    (f : Fin eqCardFnSchema.numFns) (xs : Fin (eqCardFnSchema.arity f) → Fin n) :
    (eqCardQFProg.stepConfig hn S Aux ⟨op, set2B, fun _ => x⟩).fns f xs =
      (ecStep S Aux op set2B x).fns f xs := by
  have hNorm0 : ∀ (g₁ g₂ : Fin 0 → Fin n), g₁ = g₂ := fun _ _ => funext fun i => Fin.elim0 i
  have hNorm1 : ∀ (g : Fin 1 → Fin n), g = fun _ => g 0 := fun g =>
    funext fun i => congrArg g (Fin.ext (Nat.lt_one_iff.mp i.isLt))
  cases op <;> dsimp only [DynProgram.stepConfig, eqCardQFProg, ecStep]
  · cases hS : S.rel set2B (fun _ => x) <;>
      have hS1 : S.rel 1 (fun _ => x) = _ := hS
    · cases hFA : (getDLL dllA Aux).hasFree <;>
        (revert xs; fin_cases f <;> intro xs <;> dsimp only [eqCardFnSchema] at xs <;>
          dsimp only [ecUpdFn, set2B, mkECCfg] <;>
          simp [DynCondTerm.eval, DynFormula.eval, DynTerm.eval, hS1, hFA])
      all_goals rfl
    · revert xs; fin_cases f <;> intro xs <;> dsimp only [eqCardFnSchema] at xs <;>
        dsimp only [ecUpdFn, set2B] <;>
        simp [DynCondTerm.eval, DynFormula.eval, DynTerm.eval, hS1] <;>
        dsimp only [getDLL, dllA, dllB, ecHeadA, ecHeadB, ecPrevA, ecPrevB, ecNextA, ecNextB,
          ecPairAB, ecPairBA] <;>
        first | exact congrArg (Aux.fns _) (hNorm0 _ _) |
          exact congrArg (Aux.fns _) (hNorm1 xs) |
          exact congrArg (Aux.fns _) (hNorm1 xs).symm
  · cases hS : S.rel set2B (fun _ => x) <;>
      have hS1 : S.rel 1 (fun _ => x) = _ := hS
    · revert xs; fin_cases f <;> intro xs <;> dsimp only [eqCardFnSchema] at xs <;>
        dsimp only [ecUpdFn, set2B] <;>
        simp [DynCondTerm.eval, DynFormula.eval, DynTerm.eval, hS1] <;>
        dsimp only [getDLL, dllA, dllB, ecHeadA, ecHeadB, ecPrevA, ecPrevB, ecNextA, ecNextB,
          ecPairAB, ecPairBA] <;>
        first | exact congrArg (Aux.fns _) (hNorm0 _ _) |
          exact congrArg (Aux.fns _) (hNorm1 xs) |
          exact congrArg (Aux.fns _) (hNorm1 xs).symm
    · cases hfx : (getDLL dllB Aux).free x
      · cases hFB : (getDLL dllB Aux).hasFree <;>
          (revert xs; fin_cases f <;> intro xs <;> dsimp only [eqCardFnSchema] at xs <;>
            dsimp only [ecUpdFn, set2B, mkECCfg] <;>
            simp [DynCondTerm.eval, DynFormula.eval, DynTerm.eval, hS1, hfx, hFB])
        all_goals rfl
      · revert xs; fin_cases f <;> intro xs <;> dsimp only [eqCardFnSchema] at xs <;>
          dsimp only [ecUpdFn, set2B, mkECCfg] <;>
          simp [DynCondTerm.eval, DynFormula.eval, DynTerm.eval, hS1, hfx]

private theorem ecStep_eq {n : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (u : DynUpdate set2Schema n) :
    eqCardQFProg.stepConfig hn S Aux u = ecStep S Aux u.op u.relIdx (u.args ⟨0, Nat.zero_lt_one⟩) := by
  rcases u with ⟨op, r, args⟩
  let x := args ⟨0, Nat.zero_lt_one⟩
  have hAr : args = fun _ => x := funext fun i => by
    congr 1; exact Fin.ext (Nat.lt_one_iff.mp i.isLt)
  rw [hAr]
  apply congrArg₂ DynConfig.mk
  · ext j xs; fin_cases r
    · exact ecStep_eq_rel_A hn S Aux op x j xs
    · exact ecStep_eq_rel_B hn S Aux op x j xs
  · funext f xs; fin_cases r
    · exact ecStep_eq_fn_A hn S Aux op x f xs
    · exact ecStep_eq_fn_B hn S Aux op x f xs

private def EcInv {n : Nat} (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) : Prop :=
  ∃ LA LB : List (Fin n),
    let DA := getDLL dllA Aux; let DB := getDLL dllB Aux
    let pA := fun z => Aux.rels.rel ecPairedA (fun _ => z)
    let pB := fun z => Aux.rels.rel ecPairedB (fun _ => z)
    let ab := fun z => Aux.fns ecPairAB (fun _ => z)
    let ba := fun z => Aux.fns ecPairBA (fun _ => z)
    IsDLL DA.free DA.hasFree DA.head DA.prev DA.next LA ∧
    IsDLL DB.free DB.hasFree DB.head DB.prev DB.next LB ∧
    (∀ x, pA x = true → DA.free x = false) ∧ (∀ x, pB x = true → DB.free x = false) ∧
    (∀ x, S.rel set2A (fun _ => x) = (DA.free x || pA x)) ∧
    (∀ x, S.rel set2B (fun _ => x) = (DB.free x || pB x)) ∧
    (∀ a, pA a = true → pB (ab a) = true ∧ ba (ab a) = a) ∧
    (∀ b, pB b = true → pA (ba b) = true ∧ ab (ba b) = b) ∧
    ¬ (DA.hasFree = true ∧ DB.hasFree = true)

private def swapS {n : Nat} (S : FinStruct set2Schema n) : FinStruct set2Schema n where
  rel r t := match r with | ⟨0, _⟩ => S.rel set2B t | ⟨1, _⟩ => S.rel set2A t

private def swapEC {n : Nat} (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) :
    DynConfig eqCardRelSchema eqCardFnSchema n :=
  mkECCfg (getDLL dllB Aux) (getDLL dllA Aux)
    (fun z => Aux.rels.rel ecPairedB (fun _ => z)) (fun z => Aux.rels.rel ecPairedA (fun _ => z))
    (fun z => Aux.fns ecPairBA (fun _ => z)) (fun z => Aux.fns ecPairAB (fun _ => z))

@[simp] private theorem mkECCfg_getDLL_A {n : Nat} (DA DB : DLLCfg n) (pA pB ab ba) :
    getDLL dllA (mkECCfg DA DB pA pB ab ba) = DA := by (cases DA; cases DB; rfl)

@[simp] private theorem mkECCfg_getDLL_B {n : Nat} (DA DB : DLLCfg n) (pA pB ab ba) :
    getDLL dllB (mkECCfg DA DB pA pB ab ba) = DB := by (cases DA; cases DB; rfl)

@[simp] private theorem mkECCfg_pA {n : Nat} (DA DB : DLLCfg n) (pA pB ab ba) (z : Fin n) :
    (mkECCfg DA DB pA pB ab ba).rels.rel ecPairedA (fun _ => z) = pA z := rfl

@[simp] private theorem mkECCfg_pB {n : Nat} (DA DB : DLLCfg n) (pA pB ab ba) (z : Fin n) :
    (mkECCfg DA DB pA pB ab ba).rels.rel ecPairedB (fun _ => z) = pB z := rfl

@[simp] private theorem mkECCfg_ab {n : Nat} (DA DB : DLLCfg n) (pA pB ab ba) (z : Fin n) :
    (mkECCfg DA DB pA pB ab ba).fns ecPairAB (fun _ => z) = ab z := rfl

@[simp] private theorem mkECCfg_ba {n : Nat} (DA DB : DLLCfg n) (pA pB ab ba) (z : Fin n) :
    (mkECCfg DA DB pA pB ab ba).fns ecPairBA (fun _ => z) = ba z := rfl

private theorem swapEC_self {n : Nat} (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) :
    swapEC (swapEC Aux) = Aux := by
  apply congrArg₂ DynConfig.mk
  · ext j t; fin_cases j <;> simp [swapEC, mkECCfg, getDLL, dllA, dllB]
    all_goals (first | (congr 1; funext i; exact Fin.elim0 i) |
      (congr 1; funext i; exact congrArg t (Fin.ext (Nat.lt_one_iff.mp i.isLt).symm)))
  · funext f t; fin_cases f <;> simp [swapEC, mkECCfg, getDLL, dllA, dllB]
    all_goals (first | (congr 1; funext i; exact Fin.elim0 i) |
      (congr 1; funext i; exact congrArg t (Fin.ext (Nat.lt_one_iff.mp i.isLt).symm)))

private theorem swapEC_mkECCfg {n : Nat} (DA DB : DLLCfg n) (pA pB ab ba) :
    swapEC (mkECCfg DA DB pA pB ab ba) = mkECCfg DB DA pB pA ba ab := rfl

private theorem ecInv_swap {n : Nat} {S : FinStruct set2Schema n}
    {Aux : DynConfig eqCardRelSchema eqCardFnSchema n} :
    EcInv S Aux ↔ EcInv (swapS S) (swapEC Aux) := by
  constructor
  · rintro ⟨LA, LB, hDA, hDB, hDisA, hDisB, hSA, hSB, hAB, hBA, hEx⟩
    exact ⟨LB, LA, by simpa [swapEC] using hDB, by simpa [swapEC] using hDA,
      hDisB, hDisA, fun x => by simpa [swapS, swapEC] using hSB x,
      fun x => by simpa [swapS, swapEC] using hSA x, hBA, hAB, fun ⟨h1, h2⟩ => hEx ⟨h2, h1⟩⟩
  · rintro ⟨LB, LA, hDB, hDA, hDisB, hDisA, hSB, hSA, hBA, hAB, hEx⟩
    exact ⟨LA, LB, by simpa [swapEC] using hDA, by simpa [swapEC] using hDB,
      hDisA, hDisB, fun x => by simpa [swapS, swapEC] using hSA x,
      fun x => by simpa [swapS, swapEC] using hSB x, hAB, hBA, fun ⟨h1, h2⟩ => hEx ⟨h2, h1⟩⟩

private theorem ecStep_swap {n : Nat} (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (op : DynOp) (x : Fin n) :
    ecStep S Aux op set2B x = swapEC (ecStep (swapS S) (swapEC Aux) op set2A x) := by
  cases op <;> dsimp only [ecStep]
  · by_cases hS : S.rel set2B (fun _ => x) = true
    · have hS2 : (swapS S).rel set2A (fun _ => x) = true := hS
      simp only [hS, hS2, ↓reduceIte, swapEC_self]
    · have hS2 : (swapS S).rel set2A (fun _ => x) = false := Bool.eq_false_iff.mpr hS
      simp only [hS, hS2, Bool.false_eq_true, ↓reduceIte,
        mkECCfg_getDLL_A, mkECCfg_getDLL_B, mkECCfg_pA, mkECCfg_pB, mkECCfg_ab, mkECCfg_ba, swapEC]
      by_cases hFA : (getDLL dllA Aux).hasFree = true
      · simp only [hFA, ↓reduceIte]; rfl
      · simp only [hFA, Bool.false_eq_true, ↓reduceIte]; rfl
  · by_cases hS : S.rel set2B (fun _ => x) = false
    · have hS2 : (swapS S).rel set2A (fun _ => x) = false := hS
      have hT1 : (!S.rel set2B (fun _ => x)) = true := by rw [hS]; rfl
      have hT2 : (!(swapS S).rel set2A (fun _ => x)) = true := by rw [hS2]; rfl
      simp only [hT1, hT2, ↓reduceIte, swapEC_self]
    · have hSt : S.rel set2B (fun _ => x) = true := Bool.eq_true_of_not_eq_false hS
      have hT1 : (!S.rel set2B (fun _ => x)) = false := by rw [hSt]; rfl
      have hT2 : (!(swapS S).rel set2A (fun _ => x)) = false := by
        have : (swapS S).rel set2A (fun _ => x) = true := hSt
        rw [this]; rfl
      simp only [hT1, hT2, Bool.false_eq_true, ↓reduceIte, swapEC, mkECCfg_getDLL_A, mkECCfg_getDLL_B,
        mkECCfg_pA, mkECCfg_pB, mkECCfg_ab, mkECCfg_ba]
      by_cases hFB : (getDLL dllB Aux).free x = true
      · simp only [hFB, ↓reduceIte]; rfl
      · simp only [hFB, Bool.false_eq_true, ↓reduceIte]
        by_cases hHasB : (getDLL dllB Aux).hasFree = true
        · simp only [hHasB, ↓reduceIte]; rfl
        · simp only [hHasB, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem applyUpdate_swapS {n : Nat} (S : FinStruct set2Schema n) (op : DynOp) (x : Fin n) :
    applyUpdate S ⟨op, set2B, fun _ => x⟩ = swapS (applyUpdate (swapS S) ⟨op, set2A, fun _ => x⟩) := by
  ext r t
  have ht : t = fun _ => t ⟨0, Nat.zero_lt_one⟩ := funext fun i => by
    have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [this]
  rw [ht]
  fin_cases r <;> unfold swapS applyUpdate <;> simp [set2A, set2B]

private theorem ecStep_inv_A {n : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (hI : EcInv S Aux) (op : DynOp) (x : Fin n) :
    EcInv (applyUpdate S ⟨op, set2A, fun _ => x⟩) (ecStep S Aux op set2A x) := by
  rcases hI with ⟨LA, LB, hDA, hDB, hDisA, hDisB, hSA, hSB, hAB, hBA, hEx⟩
  let DA := getDLL dllA Aux; let DB := getDLL dllB Aux
  let pA := fun z => Aux.rels.rel ecPairedA (fun _ => z)
  let pB := fun z => Aux.rels.rel ecPairedB (fun _ => z)
  let ab := fun z => Aux.fns ecPairAB (fun _ => z)
  let ba := fun z => Aux.fns ecPairBA (fun _ => z)
  have hUpdA : ∀ y, (applyUpdate S ⟨op, set2A, fun _ => x⟩).rel set2A (fun _ => y) =
      if y = x then (op == .insert) else S.rel set2A (fun _ => y) := fun y => by
    unfold applyUpdate; simp only [↓reduceDIte]
    have hT : tupleEqBool (fun _ : Fin 1 => y) (fun _ : Fin 1 => x) = decide (y = x) := by
      rw [Bool.eq_iff_iff, tupleEqBool_iff, decide_eq_true_eq]
      exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
    rw [hT]; cases op <;> by_cases hy : y = x <;> simp [hy]
  have hUpdB : ∀ y, (applyUpdate S ⟨op, set2A, fun _ => x⟩).rel set2B (fun _ => y) =
      S.rel set2B (fun _ => y) := fun y => by
    unfold applyUpdate; simp [set2A, set2B]
  cases op with
  | insert =>
      dsimp only [ecStep]; by_cases hx : S.rel set2A (fun _ => x) = true
      · simp only [hx, ↓reduceIte]
        refine ⟨LA, LB, hDA, hDB, hDisA, hDisB, fun y => ?_, fun y => (hUpdB y).trans (hSB y), hAB, hBA, hEx⟩
        rw [hUpdA]; by_cases hy : y = x
        · subst hy; exact (by simp : (if y = y then DynOp.insert == DynOp.insert else S.rel set2A fun _ => y) =
            true).trans (hx.symm.trans (hSA y))
        · simp [hy]; exact hSA y
      · have hxf : S.rel set2A (fun _ => x) = false := Bool.eq_false_iff.mpr hx
        have hxDAf : DA.free x = false := Bool.eq_false_iff.mpr fun hc => by
          have := hSA x; change S.rel set2A _ = (DA.free x || pA x) at this; rw [hxf, hc] at this; cases this
        have hxPAf : pA x = false := Bool.eq_false_iff.mpr fun hc => by
          have := hSA x; change S.rel set2A _ = (DA.free x || pA x) at this
          rw [hxf, hc, Bool.or_true] at this; cases this
        by_cases hFB : (getDLL dllB Aux).hasFree = true
        · simp only [hxf, Bool.false_eq_true, ↓reduceIte, hFB]
          have hLBne : LB ≠ [] := hDB.2.1.mp hFB
          let b₀ := DB.head
          have hb₀In : b₀ ∈ LB := by
            have := hDB.2.2.2.1 hLBne; dsimp [b₀]; rw [this]; exact List.head_mem hLBne
          have hb₀Free : DB.free b₀ = true := (hDB.2.2.1 b₀).mpr hb₀In
          have hb₀PBf : pB b₀ = false := Bool.eq_false_iff.mpr fun hc => by
            have := hDisB b₀ hc; rw [hb₀Free] at this; cases this
          have hDB' := dllUnlink_spec hDB b₀ hb₀In
          refine ⟨LA, LB.erase b₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [mkECCfg_getDLL_A]; exact hDA
          · rw [mkECCfg_getDLL_B]; exact hDB'
          · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pA] at hy; rw [mkECCfg_getDLL_A]; by_cases hyx : y = x
            · subst hyx; exact hxDAf
            · simp [hyx] at hy; exact hDisA y hy
          · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pB] at hy; rw [mkECCfg_getDLL_B]
            dsimp only [dllUnlinkCfg, b₀, DB] at hy ⊢; by_cases hyb : y = (getDLL dllB Aux).head
            · simp [hyb]
            · simp [hyb] at hy; simp [hyb, hDisB y hy]
          · intro y; dsimp only; rw [hUpdA, mkECCfg_getDLL_A, mkECCfg_pA]; by_cases hyx : y = x
            · subst hyx; simp
            · simp [hyx]; exact hSA y
          · intro y; dsimp only; rw [hUpdB, hSB, mkECCfg_getDLL_B, mkECCfg_pB]
            dsimp only [dllUnlinkCfg, b₀, DB]; by_cases hyb : y = (getDLL dllB Aux).head
            · subst hyb; dsimp only [b₀, DB] at hb₀Free; simp [hb₀Free]
            · simp [hyb]
          · intro a ha; dsimp only at ha ⊢; rw [mkECCfg_pA] at ha; rw [mkECCfg_pB, mkECCfg_ab, mkECCfg_ba]
            dsimp only [b₀, DB] at *; by_cases hax : a = x
            · subst hax; simp
            · simp [hax] at ha
              have ⟨hpb, hba⟩ := hAB a ha
              have hpb' : pB (ab a) = true := hpb
              have hba' : ba (ab a) = a := hba
              have hne : ab a ≠ b₀ := fun heq => by rw [heq, hb₀PBf] at hpb'; cases hpb'
              dsimp only [b₀, DB, ab] at hne; simp [hax, hne, hpb, hba]
          · intro b hb; dsimp only at hb ⊢; rw [mkECCfg_pB] at hb; rw [mkECCfg_pA, mkECCfg_ab, mkECCfg_ba]
            dsimp only [b₀, DB] at *; by_cases hbb : b = (getDLL dllB Aux).head
            · subst hbb; simp
            · simp [hbb] at hb
              have ⟨hpa, hab⟩ := hBA b hb
              have hpa' : pA (ba b) = true := hpa
              have hab' : ab (ba b) = b := hab
              have hne : ba b ≠ x := fun heq => by rw [heq, hxPAf] at hpa'; cases hpa'
              dsimp only [ba] at hne; simp [hbb, hne, hpa, hab]
          · rw [mkECCfg_getDLL_A, mkECCfg_getDLL_B]; intro ⟨hA1, _⟩; exact hEx ⟨hA1, hFB⟩
        · have hFBf : (getDLL dllB Aux).hasFree = false := Bool.eq_false_iff.mpr hFB
          simp only [hxf, Bool.false_eq_true, ↓reduceIte, hFBf]
          have hxNin : x ∉ LA := fun hc => by rw [(hDA.2.2.1 x).mpr hc] at hxDAf; cases hxDAf
          have hDA' := dllPush_spec hn hDA x hxNin
          refine ⟨x :: LA, LB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [mkECCfg_getDLL_A]; exact hDA'
          · rw [mkECCfg_getDLL_B]; exact hDB
          · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pA] at hy; rw [mkECCfg_getDLL_A]
            dsimp only [dllPushCfg] at hy ⊢; by_cases hyx : y = x
            · subst hyx; dsimp only [pA] at hxPAf; rw [hxPAf] at hy; cases hy
            · simp [hyx, hDisA y hy]
          · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pB] at hy; rw [mkECCfg_getDLL_B]; exact hDisB y hy
          · intro y; dsimp only; rw [hUpdA, hSA, mkECCfg_getDLL_A, mkECCfg_pA]
            dsimp only [dllPushCfg]; by_cases hyx : y = x
            · subst hyx; simp
            · simp [hyx]
          · intro y; dsimp only; rw [hUpdB, hSB, mkECCfg_getDLL_B, mkECCfg_pB]
          · intro a ha; dsimp only at ha ⊢; rw [mkECCfg_pA] at ha; rw [mkECCfg_pB, mkECCfg_ab, mkECCfg_ba]
            exact hAB a ha
          · intro b hb; dsimp only at hb ⊢; rw [mkECCfg_pB] at hb; rw [mkECCfg_pA, mkECCfg_ab, mkECCfg_ba]
            exact hBA b hb
          · rw [mkECCfg_getDLL_A, mkECCfg_getDLL_B]; intro ⟨_, hB1⟩; rw [hFBf] at hB1; cases hB1
  | delete =>
      dsimp only [ecStep]; by_cases hx : S.rel set2A (fun _ => x) = false
      · have hNx : (!S.rel set2A (fun _ => x)) = true := by rw [hx]; rfl
        simp only [hNx, ↓reduceIte]
        refine ⟨LA, LB, hDA, hDB, hDisA, hDisB, fun y => ?_, fun y => (hUpdB y).trans (hSB y), hAB, hBA, hEx⟩
        rw [hUpdA]; by_cases hy : y = x
        · subst hy; exact (by simp : (if y = y then DynOp.delete == DynOp.insert else S.rel set2A fun _ => y) =
            false).trans (hx.symm.trans (hSA y))
        · simp [hy]; exact hSA y
      · have hxt : S.rel set2A (fun _ => x) = true := Bool.eq_true_of_not_eq_false hx
        have hNx : (!S.rel set2A (fun _ => x)) = false := by rw [hxt]; rfl
        by_cases hfx : (getDLL dllA Aux).free x = true
        · simp only [hNx, Bool.false_eq_true, ↓reduceIte, hfx]
          have hxIn : x ∈ LA := (hDA.2.2.1 x).mp hfx
          have hDA' := dllUnlink_spec hDA x hxIn
          refine ⟨LA.erase x, LB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [mkECCfg_getDLL_A]; exact hDA'
          · rw [mkECCfg_getDLL_B]; exact hDB
          · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pA] at hy; rw [mkECCfg_getDLL_A]
            dsimp only [dllUnlinkCfg] at hy ⊢; by_cases hyx : y = x
            · simp [hyx]
            · simp [hyx, hDisA y hy]
          · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pB] at hy; rw [mkECCfg_getDLL_B]; exact hDisB y hy
          · intro y; dsimp only; rw [hUpdA, hSA, mkECCfg_getDLL_A, mkECCfg_pA]
            dsimp only [dllUnlinkCfg]; by_cases hyx : y = x
            · subst hyx
              have hpAf : pA y = false := Bool.eq_false_iff.mpr fun hc => by
                have := hDisA y hc; rw [hfx] at this; cases this
              dsimp only [pA] at hpAf; simp [hpAf]
            · simp [hyx]
          · intro y; dsimp only; rw [hUpdB, hSB, mkECCfg_getDLL_B, mkECCfg_pB]
          · intro a ha; dsimp only at ha ⊢; rw [mkECCfg_pA] at ha; rw [mkECCfg_pB, mkECCfg_ab, mkECCfg_ba]
            exact hAB a ha
          · intro b hb; dsimp only at hb ⊢; rw [mkECCfg_pB] at hb; rw [mkECCfg_pA, mkECCfg_ab, mkECCfg_ba]
            exact hBA b hb
          · rw [mkECCfg_getDLL_A, mkECCfg_getDLL_B]; intro ⟨_, hB1⟩
            have hA0 : DA.hasFree = true := hDA.2.1.mpr (fun hNil => by rw [hNil] at hxIn; cases hxIn)
            exact hEx ⟨hA0, hB1⟩
        · have hfxf : (getDLL dllA Aux).free x = false := Bool.eq_false_iff.mpr hfx
          have hxPA : pA x = true := by
            have := hSA x; change S.rel set2A _ = (DA.free x || pA x) at this
            rw [hxt, hfxf, Bool.false_or] at this; exact this.symm
          let b := ab x
          have ⟨hbPB, hbBA⟩ := hAB x hxPA
          have hbFBf : DB.free b = false := hDisB b hbPB
          by_cases hFA : (getDLL dllA Aux).hasFree = true
          · simp only [hNx, hfxf, hFA, Bool.false_eq_true, ↓reduceIte]
            have hLAne : LA ≠ [] := hDA.2.1.mp hFA
            let a₀ := DA.head
            have ha₀In : a₀ ∈ LA := by
              have := hDA.2.2.2.1 hLAne; dsimp [a₀]; rw [this]; exact List.head_mem hLAne
            have ha₀Free : DA.free a₀ = true := (hDA.2.2.1 a₀).mpr ha₀In
            have ha₀x : a₀ ≠ x := fun heq => by rw [heq, hfxf] at ha₀Free; cases ha₀Free
            have ha₀PAf : pA a₀ = false := Bool.eq_false_iff.mpr fun hc => by
              have := hDisA a₀ hc; rw [ha₀Free] at this; cases this
            have hDA' := dllUnlink_spec hDA a₀ ha₀In
            refine ⟨LA.erase a₀, LB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [mkECCfg_getDLL_A]; exact hDA'
            · rw [mkECCfg_getDLL_B]; exact hDB
            · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pA] at hy; rw [mkECCfg_getDLL_A]
              dsimp only [dllUnlinkCfg, a₀, DA] at hy ⊢; by_cases hyx : y = x
              · simp [hyx] at hy
              · by_cases hya : y = (getDLL dllA Aux).head
                · simp [hya]
                · simp [hyx, hya] at hy; simp [hya, hDisA y hy]
            · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pB] at hy; rw [mkECCfg_getDLL_B]; exact hDisB y hy
            · intro y; dsimp only; rw [hUpdA, hSA, mkECCfg_getDLL_A, mkECCfg_pA]
              dsimp only [dllUnlinkCfg, a₀, DA]; by_cases hyx : y = x
              · subst hyx
                have hax' : (getDLL dllA Aux).head ≠ y := ha₀x
                simp [hax'.symm, hfxf]
              · by_cases hya : y = (getDLL dllA Aux).head
                · subst hya; dsimp only [a₀, DA] at ha₀Free; simp [hyx, ha₀Free]
                · simp [hyx, hya]
            · intro y; dsimp only; rw [hUpdB, hSB, mkECCfg_getDLL_B, mkECCfg_pB]
            · intro a ha; dsimp only at ha ⊢; rw [mkECCfg_pA] at ha; rw [mkECCfg_pB, mkECCfg_ab, mkECCfg_ba]
              dsimp only [a₀, DA, b, ab] at *; by_cases hax : a = x
              · simp [hax] at ha
              · by_cases haa : a = (getDLL dllA Aux).head
                · subst haa; simp [hbPB]
                · simp [hax, haa] at ha
                  have ⟨hpb', hba'⟩ := hAB a ha
                  have hpb0 : pB (ab a) = true := hpb'
                  have hba0 : ba (ab a) = a := hba'
                  have hne : ab a ≠ b := fun heq => hax (by
                    dsimp only [ab, ba, b] at heq hba0 hbBA; rw [← hba0, heq]; exact hbBA)
                  dsimp only [b, ab, ba, pB] at hne hpb0 hba0; simp [haa, hne, hpb0, hba0]
            · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pB] at hy; rw [mkECCfg_pA, mkECCfg_ab, mkECCfg_ba]
              dsimp only [a₀, DA, b, ab] at *; by_cases hyb : y = Aux.fns ecPairAB (fun _ => x)
              · subst hyb; simp [ha₀x]
              · have ⟨hpa', hab'⟩ := hBA y hy
                have hpa0 : pA (ba y) = true := hpa'
                have hab0 : ab (ba y) = y := hab'
                have hneX : ba y ≠ x := fun heq => hyb (by rw [← hab0, heq])
                have hneA : ba y ≠ a₀ := fun heq => by rw [heq, ha₀PAf] at hpa0; cases hpa0
                dsimp only [a₀, DA, ba, pA, ab] at hneX hneA hpa0 hab0
                simp [hyb, hneX, hneA, hpa0, hab0]
            · rw [mkECCfg_getDLL_A, mkECCfg_getDLL_B]; intro ⟨_, hB1⟩; exact hEx ⟨hFA, hB1⟩
          · have hFAf : (getDLL dllA Aux).hasFree = false := Bool.eq_false_iff.mpr hFA
            simp only [hNx, hfxf, hFAf, Bool.false_eq_true, ↓reduceIte]
            have hbNin : b ∉ LB := fun hc => by rw [(hDB.2.2.1 b).mpr hc] at hbFBf; cases hbFBf
            have hDB' := dllPush_spec hn hDB b hbNin
            refine ⟨LA, b :: LB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [mkECCfg_getDLL_A]; exact hDA
            · rw [mkECCfg_getDLL_B]; exact hDB'
            · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pA] at hy; rw [mkECCfg_getDLL_A]
              by_cases hyx : y = x
              · simp [hyx] at hy
              · simp [hyx] at hy; exact hDisA y hy
            · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pB] at hy; rw [mkECCfg_getDLL_B]
              dsimp only [dllPushCfg, b, ab] at hy ⊢; by_cases hyb : y = Aux.fns ecPairAB (fun _ => x)
              · simp [hyb] at hy
              · simp [hyb] at hy; simp [hyb, hDisB y hy]
            · intro y; dsimp only; rw [hUpdA, hSA, mkECCfg_getDLL_A, mkECCfg_pA]; by_cases hyx : y = x
              · subst hyx; simp [hfxf]
              · simp [hyx]
            · intro y; dsimp only; rw [hUpdB, hSB, mkECCfg_getDLL_B, mkECCfg_pB]
              dsimp only [dllPushCfg, b, ab]; by_cases hyb : y = Aux.fns ecPairAB (fun _ => x)
              · subst hyb; dsimp only [pB] at hbPB; simp [hbPB]
              · simp [hyb]
            · intro a ha; dsimp only at ha ⊢; rw [mkECCfg_pA] at ha; rw [mkECCfg_pB, mkECCfg_ab, mkECCfg_ba]
              dsimp only [b, ab] at *; by_cases hax : a = x
              · simp [hax] at ha
              · simp [hax] at ha
                have ⟨hpb', hba'⟩ := hAB a ha
                have hpb0 : pB (ab a) = true := hpb'
                have hba0 : ba (ab a) = a := hba'
                have hne : ab a ≠ b := fun heq => hax (by
                  dsimp only [ab, ba, b] at heq hba0 hbBA; rw [← hba0, heq]; exact hbBA)
                dsimp only [b, ab, ba, pB] at hne hpb0 hba0; simp [hne, hpb0, hba0]
            · intro y hy; dsimp only at hy ⊢; rw [mkECCfg_pB] at hy; rw [mkECCfg_pA, mkECCfg_ab, mkECCfg_ba]
              dsimp only [b, ab] at *; by_cases hyb : y = Aux.fns ecPairAB (fun _ => x)
              · simp [hyb] at hy
              · simp [hyb] at hy
                have ⟨hpa', hab'⟩ := hBA y hy
                have hpa0 : pA (ba y) = true := hpa'
                have hab0 : ab (ba y) = y := hab'
                have hneX : ba y ≠ x := fun heq => hyb (by rw [← hab0, heq])
                dsimp only [ba, ab, pA] at hneX hpa0 hab0; simp [hneX, hpa0, hab0]
            · rw [mkECCfg_getDLL_A, mkECCfg_getDLL_B]; intro ⟨hA1, _⟩; rw [hFAf] at hA1; cases hA1

private theorem ecStep_inv {n : Nat} (hn : 0 < n) (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (hI : EcInv S Aux) (u : DynUpdate set2Schema n) :
    EcInv (applyUpdate S u) (ecStep S Aux u.op u.relIdx (u.args 0)) := by
  rcases u with ⟨op, r, args⟩
  have hAr : args = fun _ => args 0 := funext fun i => congrArg args (Subsingleton.elim 0 i).symm
  rw [hAr]
  fin_cases r
  · exact ecStep_inv_A hn S Aux hI op (args 0)
  · rw [applyUpdate_swapS, ecStep_swap]
    exact ecInv_swap.mpr (ecStep_inv_A hn (swapS S) (swapEC Aux) (ecInv_swap.mp hI) op (args 0))

private theorem list_filter_or_disjoint {α : Type} (l : List α) (p q : α → Bool)
    (hDisj : ∀ x, q x = true → p x = false) :
    (l.filter fun x => p x || q x).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.filter_cons]
      cases hp : p a <;> cases hq : q a
      · simp [ih]
      · simp [ih]; omega
      · simp [ih]; omega
      · have := hDisj a hq; rw [hp] at this; cases this

private theorem list_filter_eq_nodup_len {n : Nat} (p : Fin n → Bool) (L : List (Fin n))
    (hNd : L.Nodup) (hMem : ∀ x, p x = true ↔ x ∈ L) :
    ((List.finRange n).filter p).length = L.length := by
  have h1 := nodup_len_le ((List.finRange n).filter p) L ((List.nodup_finRange n).filter _)
    fun x hx => (hMem x).mp (List.mem_filter.mp hx).2
  have h2 := nodup_len_le L ((List.finRange n).filter p) hNd
    fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, (hMem x).mpr hx⟩
  omega

private theorem inj_len_le {n : Nat} (xs ys : List (Fin n)) (hNd : xs.Nodup) (f : Fin n → Fin n)
    (hMem : ∀ x ∈ xs, f x ∈ ys) (hInj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    xs.length ≤ ys.length := by
  have hMapNd : (xs.map f).Nodup := by
    clear hMem; induction xs with
    | nil => exact List.nodup_nil
    | cons a t ih =>
        obtain ⟨ha, ht⟩ := List.nodup_cons.mp hNd
        refine List.nodup_cons.mpr ⟨fun hc => ?_, ih ht fun x hx y hy =>
          hInj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hc
        exact ha ((hInj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hfb.symm) ▸ hb)
  have hLe := nodup_len_le (xs.map f) ys hMapNd fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact hMem a ha
  simpa using hLe

private theorem ecInv_card_iff {n : Nat} (S : FinStruct set2Schema n)
    (Aux : DynConfig eqCardRelSchema eqCardFnSchema n) (hI : EcInv S Aux) :
    (!(getDLL dllA Aux).hasFree && !(getDLL dllB Aux).hasFree) = true ↔
      setCard n S set2A = setCard n S set2B := by
  rcases hI with ⟨LA, LB, hDA, hDB, hDisA, hDisB, hSA, hSB, hAB, hBA, hEx⟩
  let DA := getDLL dllA Aux; let DB := getDLL dllB Aux
  let pA := fun z => Aux.rels.rel ecPairedA (fun _ => z)
  let pB := fun z => Aux.rels.rel ecPairedB (fun _ => z)
  let ab := fun z => Aux.fns ecPairAB (fun _ => z)
  let ba := fun z => Aux.fns ecPairBA (fun _ => z)
  have hLenA : setCard n S set2A = LA.length + ((List.finRange n).filter pA).length := by
    unfold setCard
    rw [list_filter_eq_length (List.finRange n) _ _ fun y _ => hSA y,
      list_filter_or_disjoint _ _ _ hDisA,
      list_filter_eq_nodup_len DA.free LA hDA.1 hDA.2.2.1]
  have hLenB : setCard n S set2B = LB.length + ((List.finRange n).filter pB).length := by
    unfold setCard
    rw [list_filter_eq_length (List.finRange n) _ _ fun y _ => hSB y,
      list_filter_or_disjoint _ _ _ hDisB,
      list_filter_eq_nodup_len DB.free LB hDB.1 hDB.2.2.1]
  have hLe1 : ((List.finRange n).filter pA).length ≤ ((List.finRange n).filter pB).length :=
    inj_len_le _ _ ((List.nodup_finRange n).filter _) ab
      (fun a ha => List.mem_filter.mpr ⟨List.mem_finRange _, (hAB a (List.mem_filter.mp ha).2).1⟩)
      (fun a₁ h1 a₂ h2 heq =>
        (hAB a₁ (List.mem_filter.mp h1).2).2.symm.trans
          ((congrArg ba heq).trans (hAB a₂ (List.mem_filter.mp h2).2).2))
  have hLe2 : ((List.finRange n).filter pB).length ≤ ((List.finRange n).filter pA).length :=
    inj_len_le _ _ ((List.nodup_finRange n).filter _) ba
      (fun b hb => List.mem_filter.mpr ⟨List.mem_finRange _, (hBA b (List.mem_filter.mp hb).2).1⟩)
      (fun b₁ h1 b₂ h2 heq =>
        (hBA b₁ (List.mem_filter.mp h1).2).2.symm.trans
          ((congrArg ab heq).trans (hBA b₂ (List.mem_filter.mp h2).2).2))
  have hPEq : ((List.finRange n).filter pA).length = ((List.finRange n).filter pB).length :=
    Nat.le_antisymm hLe1 hLe2
  rw [hLenA, hLenB, hPEq]; constructor
  · intro hBoth; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBoth
    have hLA : LA = [] := by
      by_contra hne; have := hDA.2.1.mpr hne; rw [this] at hBoth; cases hBoth.1
    have hLB : LB = [] := by
      by_contra hne; have := hDB.2.1.mpr hne; rw [this] at hBoth; cases hBoth.2
    rw [hLA, hLB]
  · intro hCard
    have hLenEq : LA.length = LB.length := by omega
    by_cases hA : DA.hasFree = true
    · have hBf : DB.hasFree = false := Bool.eq_false_iff.mpr fun hB => hEx ⟨hA, hB⟩
      have hLB0 : LB = [] := by
        by_contra hne; have := hDB.2.1.mpr hne; rw [hBf] at this; cases this
      have hLA0 : LA.length = 0 := by rw [hLB0, List.length_nil] at hLenEq; exact hLenEq
      have hLA : LA = [] := List.length_eq_zero_iff.mp hLA0
      have := hDA.2.1.mp hA; exact absurd hLA this
    · by_cases hB : DB.hasFree = true
      · have hAf : DA.hasFree = false := Bool.eq_false_iff.mpr hA
        have hLA0 : LA = [] := by
          by_contra hne; have := hDA.2.1.mpr hne; rw [hAf] at this; cases this
        have hLB0 : LB.length = 0 := by rw [hLA0, List.length_nil] at hLenEq; exact hLenEq.symm
        have hLB : LB = [] := List.length_eq_zero_iff.mp hLB0
        have := hDB.2.1.mp hB; exact absurd hLB this
      · dsimp only [DA, DB] at hA hB
        rw [Bool.eq_false_iff.mpr hA, Bool.eq_false_iff.mpr hB]; rfl

/-- **`EqualCard ∈ DynQF`:** Equal-cardinality of two dynamic unary sets is maintained constructively by
quantifier-free dynamic program `eqCardQFProg` with auxiliary functions. -/
theorem equalCard_in_dynQF : InDynQF equalCardProblem := by
  refine ⟨eqCardQFProg, fun n hn tr _ q => ?_⟩
  have hn0 : 0 < n := by omega
  have hRunAll : ∀ tr' : List (DynUpdate set2Schema n),
      (eqCardQFProg.runTrace hn0 tr').1 = applyTrace (emptyStruct set2Schema n) tr' ∧
      EcInv (eqCardQFProg.runTrace hn0 tr').1 (eqCardQFProg.runTrace hn0 tr').2 := fun tr' => by
    induction tr' using List.reverseRecOn with
    | nil =>
        refine ⟨rfl, ?_⟩
        dsimp only [EcInv]
        refine ⟨[], [], ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
          fun _ => rfl, fun _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h),
          fun ⟨h, _⟩ => by cases h⟩
        · refine ⟨List.nodup_nil, ⟨(fun h => by cases h), fun hc => absurd rfl hc⟩,
            fun _ => ⟨(fun h => by cases h), fun hc => absurd hc List.not_mem_nil⟩,
            fun hc => absurd rfl hc, trivial, trivial⟩
        · refine ⟨List.nodup_nil, ⟨(fun h => by cases h), fun hc => absurd rfl hc⟩,
            fun _ => ⟨(fun h => by cases h), fun hc => absurd hc List.not_mem_nil⟩,
            fun hc => absurd rfl hc, trivial, trivial⟩
    | append_singleton tr' u ih =>
        obtain ⟨hS, hI⟩ := ih
        rw [DynProgram.runTrace_snoc]; dsimp only
        have hStep := ecStep_eq hn0 (eqCardQFProg.runTrace hn0 tr').1 (eqCardQFProg.runTrace hn0 tr').2 u
        change _ ∧ EcInv _ (eqCardQFProg.stepConfig hn0 _ _ u)
        rw [hStep]
        refine ⟨by simp only [applyTrace, List.foldl_append, List.foldl_cons, List.foldl_nil, hS],
          ecStep_inv hn0 _ _ hI u⟩
  have hRun := hRunAll tr
  have hQ : eqCardQFProg.evalAt hn0 tr q =
      (!(getDLL dllA (eqCardQFProg.runTrace hn0 tr).2).hasFree &&
       !(getDLL dllB (eqCardQFProg.runTrace hn0 tr).2).hasFree) := by
    unfold DynProgram.evalAt
    change (eqCardQFProg.query.eval hn0 _ _ _ _ = _)
    simp [eqCardQFProg, DynFormula.eval, synHasF_eval]
  rw [hQ, Bool.eq_iff_iff, ecInv_card_iff _ _ hRun.2, hRun.1]
  simp [equalCardProblem, totalDynProblem]

/-- **Zeume–Schwentick Strict Separation (`DynProp ⊊ DynQF ⊆ DynFO = DynAC⁰`):**
Unconditional strict inclusion between quantifier-free relational dynamic programs and quantifier-free
dynamic programs with auxiliary functions (`Inf. Comput. '15`). -/
theorem dynProp_strict_subset_dynQF :
    (∀ {σ : RelSchema} {qArity : Nat} {prob : DynProblem σ qArity}, InDynProp prob → InDynQF prob) ∧
    (∃ (σ : RelSchema) (qArity : Nat) (prob : DynProblem σ qArity), InDynQF prob ∧ ¬ InDynProp prob) ∧
    (∀ {σ : RelSchema} {qArity : Nat} {prob : DynProblem σ qArity}, InDynQF prob → InDynFO prob) ∧
    (∀ {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity), InDynFO prob ↔ InDynAC0 prob) :=
  ⟨fun h => dynProp_subset_dynQF h,
   ⟨set2Schema, 0, equalCardProblem, equalCard_in_dynQF, equalCard_not_in_dynProp⟩,
   fun h => dynQF_subset_dynFO h,
   dynFO_iff_dynAC0⟩

/-- **`EqualCard ∈ DynFO`:** `EqualCard` is maintainable in `DynFO`. -/
theorem equalCard_in_dynFO : InDynFO equalCardProblem := dynQF_subset_dynFO equalCard_in_dynQF

/-- **`EqualCard ∈ DynAC⁰`:** `EqualCard` is maintainable in `DynAC⁰`. -/
theorem equalCard_in_dynAC0 : InDynAC0 equalCardProblem := dynFO_subset_dynAC0 equalCard_in_dynFO

/-! ## Section 4: Reachability & Alternating Reachability Separations Against Restricted `DynProp` -/

/-- Unary-auxiliary `DynProp` fragment: all auxiliary relations have arity `≤ 1` and `fnσ = zeroFnSchema`. -/
def InUnaryRelDynProp {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity) : Prop :=
  ∃ P : DynProgram σ qArity false false,
    P.fnσ = zeroFnSchema ∧ (∀ j : Fin P.τ.numRels, P.τ.arity j ≤ 1) ∧ P.Maintains prob

/-- Auxiliary-relation-free `DynProp` fragment (`τ = zeroRelSchema`, `fnσ = zeroFnSchema`). -/
def InNonAuxDynProp {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity) : Prop :=
  ∃ P : DynProgram σ qArity false false,
    P.τ = zeroRelSchema ∧ P.fnσ = zeroFnSchema ∧ P.Maintains prob

private def dirStepReach {n : Nat} (E : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Bool
  | 0, x, z => decide (x = z)
  | k + 1, x, z => dirStepReach E k x z || finAnyBool fun w => dirStepReach E k x w && E w z

/-- Directed `s-t` reachability over `graphSchema` (single directed edge relation `E(u, v)`). -/
def dirReachProblem : DynProblem graphSchema 2 :=
  totalDynProblem fun n S q => dirStepReach (fun u v => S.rel ⟨0, by decide⟩ (edgePair u v)) n (q 0) (q 1)

/-- Alternating graph schema: directed edge `E(u, v)` (`0`, arity `2`) and universal vertex set `Univ(u)` (`1`). -/
abbrev altGraphSchema : RelSchema where
  numRels := 2
  arity | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1

private def altWinStep {n : Nat} (E : Fin n → Fin n → Bool) (isUniv : Fin n → Bool) (target : Fin n) :
    Nat → Fin n → Bool
  | 0, x => decide (x = target)
  | k + 1, x =>
      decide (x = target) ||
      if isUniv x then finAllBool fun w => !E x w || altWinStep E isUniv target k w
      else finAnyBool fun w => E x w && altWinStep E isUniv target k w

/-- Alternating reachability problem over `altGraphSchema` (`s-t` alternating game value, arity `2`). -/
def altReachProblem : DynProblem altGraphSchema 2 :=
  totalDynProblem fun n S q =>
    altWinStep (fun u v => S.rel ⟨0, by decide⟩ (edgePair u v))
      (fun u => S.rel ⟨1, by decide⟩ (fun _ => u)) (q 1) n (q 0)

private theorem unary_reach_gadget_separation {σ : RelSchema} (prob : DynProblem σ 2)
    (insEdge : (n : Nat) → Fin n → Fin n → DynUpdate σ n)
    (_hClean : ∀ (n : Nat) (tr : List (DynUpdate σ n)) (_x _z : Fin n),
      (∀ u ∈ tr, ∃ a b, u = insEdge n a b) →
      (∀ i : Fin σ.numRels, ∀ t : Fin (σ.arity i) → Fin n,
        (∃ a b, insEdge n a b ∈ tr ∧ (∀ k, t k = a ∨ t k = b) ∧ ∃ k₁ k₂, t k₁ = a ∧ t k₂ = b) → False) →
      True)
    (hSpec : ∀ (n C : Nat) (hn : 2 ≤ n) (M : Nat) (hBound : C + 3 * M ≤ n) (tr : List (DynUpdate σ n)),
      tr = (List.finRange M).flatMap (fun k =>
        let a : Fin n := ⟨C + 3 * k.val, by omega⟩
        let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
        let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
        [insEdge n a m, insEdge n m b]) →
      prob.validTrace n tr ∧
      (∀ i : Fin M,
        let a : Fin n := ⟨C + 3 * i.val, by omega⟩
        let b : Fin n := ⟨C + 3 * i.val + 2, by omega⟩
        prob.spec n (applyTrace (emptyStruct σ n) tr) (edgePair a b) = true) ∧
      (∀ i₁ i₂ : Fin M, i₁ ≠ i₂ →
        let a₂ : Fin n := ⟨C + 3 * i₂.val, by omega⟩
        let b₁ : Fin n := ⟨C + 3 * i₁.val + 2, by omega⟩
        prob.spec n (applyTrace (emptyStruct σ n) tr) (edgePair a₂ b₁) = false) ∧
      (∀ (r : Fin σ.numRels) (t₁ t₂ : Fin (σ.arity r) → Fin n) (i₁ i₂ : Fin M),
        i₁ ≠ i₂ →
        ∀ (ts : Fin (σ.arity r) → Fin (C + 2)),
          t₁ = (fun idx => padConstPrefix (C := C) (by omega)
            (edgePair ⟨C + 3 * i₁.val, by omega⟩ ⟨C + 3 * i₁.val + 2, by omega⟩) (ts idx)) →
          t₂ = (fun idx => padConstPrefix (C := C) (by omega)
            (edgePair ⟨C + 3 * i₂.val, by omega⟩ ⟨C + 3 * i₁.val + 2, by omega⟩) (ts idx)) →
          (applyTrace (emptyStruct σ n) tr).rel r t₁ =
            (applyTrace (emptyStruct σ n) tr).rel r t₂)) :
    ¬ InUnaryRelDynProp prob := by
  rintro ⟨P, hfn, hAr1, hM⟩
  let C := P.nConsts
  let K := Fintype.card (FinStruct P.τ 1)
  let M := K + 1
  let n := C + 3 * M + 2
  have hn : 2 ≤ n := by omega
  have hBound : C + 3 * M ≤ n := by omega
  let tr : List (DynUpdate σ n) := (List.finRange M).flatMap fun k =>
    let a : Fin n := ⟨C + 3 * k.val, by omega⟩
    let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
    let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
    [insEdge n a m, insEdge n m b]
  obtain ⟨hV, hTrue, hFalse, hRelEq⟩ := hSpec n C hn M hBound tr rfl
  let Aux := (P.runTrace (by omega) tr).2.rels
  let fp : Fin M → FinStruct P.τ 1 := fun k =>
    let ak : Fin n := ⟨C + 3 * k.val, by omega⟩
    ⟨fun j _ => Aux.rel j (fun _ => ak)⟩
  have hNotInj : ¬ Function.Injective fp := by
    intro hinj
    have := Fintype.card_le_of_injective fp hinj
    simp only [Fintype.card_fin] at this
    omega
  have hCol : ∃ i₁ i₂ : Fin M, fp i₁ = fp i₂ ∧ i₁ ≠ i₂ := by
    by_contra hAll; push Not at hAll; exact hNotInj fun x y h => hAll x y h
  obtain ⟨i₁, i₂, hfpEq, hne⟩ := hCol
  let a₁ : Fin n := ⟨C + 3 * i₁.val, by omega⟩
  let a₂ : Fin n := ⟨C + 3 * i₂.val, by omega⟩
  let b₁ : Fin n := ⟨C + 3 * i₁.val + 2, by omega⟩
  let q₁ := edgePair a₁ b₁
  let q₂ := edgePair a₂ b₁
  have hIso : LocalIso (P.runTrace (by omega) tr).1 Aux (P.runTrace (by omega) tr).1 Aux
      (padConstPrefix (C := C) (by omega) q₁) (padConstPrefix (C := C) (by omega) q₂) := by
    constructor
    · intro x y
      have hVal : ∀ (i : Fin (C + 2)) (a b : Fin n),
          (padConstPrefix (C := C) (by omega) (edgePair a b) i).val =
          if i.val < C then i.val else if i.val = C then a.val else b.val := fun i a b => by
        unfold padConstPrefix constVal edgePair
        by_cases hC : i.val < C
        · simp only [hC, ↓reduceDIte, ↓reduceIte, Nat.mod_eq_of_lt (show i.val < n by omega)]
        · have hnz : i.val - C = 0 ↔ i.val = C := by omega
          by_cases hC0 : i.val = C
          · have hsub : i.val - C = 0 := hnz.mpr hC0
            simp [hC0]
          · have hsub1 : i.val - C = 1 := by omega
            simp [hC, hC0, hsub1]
      constructor <;> intro hEq <;> apply Fin.ext <;> have hEqV := congrArg Fin.val hEq
      · rw [hVal x a₁ b₁, hVal y a₁ b₁] at hEqV
        rw [hVal x a₂ b₁, hVal y a₂ b₁]
        have hx1 := x.isLt; have hy1 := y.isLt
        by_cases hxc : x.val < C <;> by_cases hyc : y.val < C
        · simp only [hxc, hyc, ↓reduceIte] at hEqV ⊢; exact hEqV
        · by_cases hy0 : y.val = C <;> simp [hxc, hyc, hy0] at hEqV ⊢ <;>
            dsimp only [a₁, a₂, b₁] at * <;> omega
        · by_cases hx0 : x.val = C <;> simp [hxc, hyc, hx0] at hEqV ⊢ <;>
            dsimp only [a₁, a₂, b₁] at * <;> omega
        · by_cases hx0 : x.val = C <;> by_cases hy0 : y.val = C <;>
            simp [hxc, hyc, hx0, hy0] at hEqV ⊢ <;>
            try (dsimp only [a₁, a₂, b₁] at *; omega)
      · rw [hVal x a₂ b₁, hVal y a₂ b₁] at hEqV
        rw [hVal x a₁ b₁, hVal y a₁ b₁]
        by_cases hxc : x.val < C <;> by_cases hyc : y.val < C
        · simp only [hxc, hyc, ↓reduceIte] at hEqV ⊢; exact hEqV
        · by_cases hy0 : y.val = C <;> simp [hxc, hyc, hy0] at hEqV ⊢ <;>
            dsimp only [a₁, a₂, b₁] at * <;> omega
        · by_cases hx0 : x.val = C <;> simp [hxc, hyc, hx0] at hEqV ⊢ <;>
            dsimp only [a₁, a₂, b₁] at * <;> omega
        · by_cases hx0 : x.val = C <;> by_cases hy0 : y.val = C <;>
            simp [hxc, hyc, hx0, hy0] at hEqV ⊢ <;>
            try (dsimp only [a₁, a₂, b₁] at *; omega)
    · intro r ts
      rw [P.runTrace_fst]
      exact hRelEq r _ _ i₁ i₂ hne ts rfl rfl
    · intro j ts
      have hj : P.τ.arity j ≤ 1 := hAr1 j
      by_cases hAr0 : P.τ.arity j = 0
      · have hE : (fun a : Fin (P.τ.arity j) => padConstPrefix (by omega) q₁ (ts a)) =
            (fun a : Fin (P.τ.arity j) => padConstPrefix (by omega) q₂ (ts a)) := funext fun a =>
          absurd a.isLt (by omega)
        rw [hE]
      · have hAr1' : P.τ.arity j = 1 := by omega
        let idx := ts ⟨0, by omega⟩
        have hArg₁ : (fun a : Fin (P.τ.arity j) => padConstPrefix (by omega) q₁ (ts a)) =
            fun _ => padConstPrefix (by omega) q₁ idx := funext fun a => by
          have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
          subst ha0; rfl
        have hArg₂ : (fun a : Fin (P.τ.arity j) => padConstPrefix (by omega) q₂ (ts a)) =
            fun _ => padConstPrefix (by omega) q₂ idx := funext fun a => by
          have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
          subst ha0; rfl
        rw [hArg₁, hArg₂]
        by_cases hIdxC : idx.val < C
        · simp [padConstPrefix, hIdxC]
        · have hIdxEq : idx.val = C ∨ idx.val = C + 1 := by omega
          rcases hIdxEq with hC0 | hC1
          · have hp₁ : padConstPrefix (by omega) q₁ idx = a₁ := by
              simp [padConstPrefix, hC0, q₁, edgePair]
            have hp₂ : padConstPrefix (by omega) q₂ idx = a₂ := by
              simp [padConstPrefix, hC0, q₂, edgePair]
            rw [hp₁, hp₂]
            have := congrArg (fun S : FinStruct P.τ 1 => S.rel j (fun _ => 0)) hfpEq
            simpa [fp, a₁, a₂] using this
          · have hp₁ : padConstPrefix (by omega) q₁ idx = b₁ := by
              simp [padConstPrefix, hC1, q₁, edgePair]
            have hp₂ : padConstPrefix (by omega) q₂ idx = b₁ := by
              simp [padConstPrefix, hC1, q₂, edgePair]
            rw [hp₁, hp₂]
  have hEvalEq : P.evalAt (by omega) tr q₁ = P.evalAt (by omega) tr q₂ := by
    unfold DynProgram.evalAt
    have hfn0 : P.fnσ.numFns = 0 := by rw [hfn]
    exact dynProp_formula_localIso hfn0 (by omega) (by omega) _ _ _ _ P.query q₁ q₂ hIso
  have h1 := hM n hn tr hV q₁
  have h2 := hM n hn tr hV q₂
  rw [hEvalEq, h2] at h1
  have ht := hTrue i₁
  have hf := hFalse i₁ i₂ hne
  dsimp only [q₁, q₂] at h1 ht hf
  rw [ht, hf] at h1
  cases h1

private def segPair {n C M : Nat} (σ : RelSchema) (r0 : Fin σ.numRels) (hr0 : σ.arity r0 = 2)
    (hB : C + 3 * M ≤ n) (k : Fin M) : List (DynUpdate σ n) :=
  let a : Fin n := ⟨C + 3 * k.val, by omega⟩
  let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
  let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
  let ep (x y : Fin n) : Fin (σ.arity r0) → Fin n := fun i => edgePair x y (Fin.cast hr0 i)
  [⟨.insert, r0, ep a m⟩, ⟨.insert, r0, ep m b⟩]

private theorem edge_gadget_rel0 {n C M : Nat} (σ : RelSchema) (r0 : Fin σ.numRels) (hr0 : σ.arity r0 = 2)
    (hB : C + 3 * M ≤ n) (ks : List (Fin M)) (S₀ : FinStruct σ n) (u v : Fin n) :
    (applyTrace S₀ (ks.flatMap (segPair σ r0 hr0 hB))).rel r0 (fun i => edgePair u v (Fin.cast hr0 i)) = true ↔
      S₀.rel r0 (fun i => edgePair u v (Fin.cast hr0 i)) = true ∨
      ∃ k ∈ ks, (u.val = C + 3 * k.val ∧ v.val = C + 3 * k.val + 1) ∨
        (u.val = C + 3 * k.val + 1 ∧ v.val = C + 3 * k.val + 2) := by
  induction ks generalizing S₀ with
  | nil => simp [applyTrace]
  | cons k ks ih =>
      simp only [List.flatMap_cons, applyTrace, List.foldl_append] at ih ⊢
      have hStep1 : ∀ (S' : FinStruct σ n) (a b : Fin n),
          (applyUpdate S' ⟨.insert, r0, fun i => edgePair a b (Fin.cast hr0 i)⟩).rel r0
            (fun i => edgePair u v (Fin.cast hr0 i)) =
          if u = a ∧ v = b then true else S'.rel r0 (fun i => edgePair u v (Fin.cast hr0 i)) := by
        intro S' a b; unfold applyUpdate; simp only [↓reduceDIte]
        have hEq : tupleEqBool (fun i => edgePair u v (Fin.cast hr0 i))
            (fun i => edgePair a b (Fin.cast hr0 i)) = decide (u = a ∧ v = b) := by
          rw [Bool.eq_iff_iff, tupleEqBool_iff, decide_eq_true_eq]
          constructor
          · intro h
            have h0 := congrFun h ⟨0, by rw [hr0]; decide⟩
            have h1 := congrFun h ⟨1, by rw [hr0]; decide⟩
            have hc0 : Fin.cast hr0 ⟨0, by rw [hr0]; decide⟩ = 0 := Fin.ext rfl
            have hc1 : Fin.cast hr0 ⟨1, by rw [hr0]; decide⟩ = 1 := Fin.ext rfl
            rw [hc0] at h0; rw [hc1] at h1
            exact ⟨by simpa [edgePair] using h0, by simpa [edgePair] using h1⟩
          · rintro ⟨h1, h2⟩; subst h1 h2; rfl
        rw [hEq]; by_cases huv : u = a ∧ v = b <;> simp [huv]
      dsimp only [segPair]; rw [ih]
      simp only [List.foldl_cons, List.foldl_nil, hStep1]
      by_cases h1 : u = ⟨C + 3 * k.val + 1, by omega⟩ ∧ v = ⟨C + 3 * k.val + 2, by omega⟩
      · simp [h1]
      · have h1n : ¬ (u.val = C + 3 * k.val + 1 ∧ v.val = C + 3 * k.val + 2) :=
          fun ⟨hu, hv⟩ => h1 ⟨Fin.ext hu, Fin.ext hv⟩
        by_cases h0 : u = ⟨C + 3 * k.val, by omega⟩ ∧ v = ⟨C + 3 * k.val + 1, by omega⟩
        · simp [h0]
        · have h0n : ¬ (u.val = C + 3 * k.val ∧ v.val = C + 3 * k.val + 1) :=
            fun ⟨hu, hv⟩ => h0 ⟨Fin.ext hu, Fin.ext hv⟩
          simp only [h1, ↓reduceIte, h0, List.mem_cons, exists_eq_or_imp, h0n, h1n, or_self, false_or]

private theorem padConstPrefix_bound {n C : Nat} (hC : C + 2 ≤ n) (q : Fin 2 → Fin n) (idx : Fin (C + 2)) :
    (padConstPrefix (C := C) (by omega) q idx).val < C ∨
      padConstPrefix (C := C) (by omega) q idx = q 0 ∨ padConstPrefix (C := C) (by omega) q idx = q 1 := by
  unfold padConstPrefix constVal
  by_cases h : idx.val < C
  · left; simp [h, Nat.mod_eq_of_lt (show idx.val < n by omega)]
  · right; simp only [h, ↓reduceDIte]
    rcases (by omega : idx.val - C = 0 ∨ idx.val - C = 1) with h0 | h1
    · left; have hi : (⟨idx.val - C, by omega⟩ : Fin 2) = 0 := Fin.ext h0; rw [hi]
    · right; have hi : (⟨idx.val - C, by omega⟩ : Fin 2) = 1 := Fin.ext h1; rw [hi]

private theorem dirStepReach_gadget {n C M : Nat} (hB : C + 3 * M ≤ n) :
    let tr : List (DynUpdate graphSchema n) := (List.finRange M).flatMap fun k =>
      let a : Fin n := ⟨C + 3 * k.val, by omega⟩
      let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
      let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
      [⟨.insert, ⟨0, by decide⟩, edgePair a m⟩, ⟨.insert, ⟨0, by decide⟩, edgePair m b⟩]
    let S := applyTrace (emptyStruct graphSchema n) tr
    ∀ u v : Fin n, S.rel ⟨0, by decide⟩ (edgePair u v) = true ↔
      ∃ k : Fin M, (u.val = C + 3 * k.val ∧ v.val = C + 3 * k.val + 1) ∨
        (u.val = C + 3 * k.val + 1 ∧ v.val = C + 3 * k.val + 2) := by
  intro tr S u v
  have hEq : tr = (List.finRange M).flatMap (segPair graphSchema ⟨0, by decide⟩ rfl hB) := rfl
  rw [show S = applyTrace (emptyStruct graphSchema n) tr from rfl, hEq]
  simpa [emptyStruct, List.mem_finRange] using
    edge_gadget_rel0 graphSchema ⟨0, by decide⟩ rfl hB (List.finRange M) (emptyStruct graphSchema n) u v

/-- **Zeume–Schwentick ('15):** Directed reachability (`dirReachProblem`) cannot be maintained in unary `DynProp`. -/
theorem dirReach_not_in_unaryRelDynProp : ¬ InUnaryRelDynProp dirReachProblem := by
  refine unary_reach_gadget_separation dirReachProblem
    (fun n a b => ⟨.insert, ⟨0, by decide⟩, edgePair a b⟩) (fun _ _ _ _ _ _ => trivial) ?_
  intro n C hn M hB tr htr
  subst htr
  refine ⟨trivial, fun i => ?_, fun i₁ i₂ hne => ?_, fun r t₁ t₂ i₁ i₂ hne ts ht₁ ht₂ => ?_⟩
  · have hE := dirStepReach_gadget hB
    have h2 : 2 ≤ n := hn
    let tr₀ : List (DynUpdate graphSchema n) := (List.finRange M).flatMap fun k =>
      let a : Fin n := ⟨C + 3 * k.val, by omega⟩
      let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
      let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
      [⟨.insert, ⟨0, by decide⟩, edgePair a m⟩, ⟨.insert, ⟨0, by decide⟩, edgePair m b⟩]
    let E0 := fun u v => (applyTrace (emptyStruct graphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair u v)
    have h1 : dirStepReach E0 2 ⟨C + 3 * i.val, by omega⟩ ⟨C + 3 * i.val + 2, by omega⟩ = true := by
      simp only [dirStepReach, Bool.or_eq_true, finAnyBool_iff, Bool.and_eq_true]
      right; refine ⟨⟨C + 3 * i.val + 1, by omega⟩, ?_, (hE _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩
      right; refine ⟨⟨C + 3 * i.val, by omega⟩, decide_eq_true rfl, (hE _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hMono : ∀ k₁ k₂ x z, k₁ ≤ k₂ → dirStepReach E0 k₁ x z = true → dirStepReach E0 k₂ x z = true := by
      intro k₁ k₂ x z hle h0; induction hle with
      | refl => exact h0
      | step _ ih => simp [dirStepReach, ih]
    simpa [dirReachProblem, totalDynProblem, edgePair, E0, tr₀] using hMono 2 n _ _ h2 h1
  · have hE := dirStepReach_gadget hB
    let tr₀ : List (DynUpdate graphSchema n) := (List.finRange M).flatMap fun k =>
      let a : Fin n := ⟨C + 3 * k.val, by omega⟩
      let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
      let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
      [⟨.insert, ⟨0, by decide⟩, edgePair a m⟩, ⟨.insert, ⟨0, by decide⟩, edgePair m b⟩]
    let E0 := fun u v => (applyTrace (emptyStruct graphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair u v)
    have hNo : ∀ k x z, x.val = C + 3 * i₂.val → dirStepReach E0 k x z = true →
        z.val = C + 3 * i₂.val ∨ z.val = C + 3 * i₂.val + 1 ∨ z.val = C + 3 * i₂.val + 2 := by
      intro k; induction k with
      | zero => intro x z hx hz; simp only [dirStepReach, decide_eq_true_eq] at hz; left; rw [← hz, hx]
      | succ k ih =>
          intro x z hx hz; simp only [dirStepReach, Bool.or_eq_true, finAnyBool_iff, Bool.and_eq_true] at hz
          rcases hz with hz | ⟨w, hw, he⟩
          · exact ih x z hx hz
          · rcases (hE w z).mp he with ⟨k₀, h0 | h1⟩
            · have hwk := ih x w hx hw
              have : k₀ = i₂ := Fin.ext (by omega)
              subst this; right; left; exact h0.2
            · have hwk := ih x w hx hw
              have : k₀ = i₂ := Fin.ext (by omega)
              subst this; right; right; exact h1.2
    have hEq := Bool.eq_false_iff.mpr fun hc => by
      rcases hNo n ⟨C + 3 * i₂.val, by omega⟩ ⟨C + 3 * i₁.val + 2, by omega⟩ rfl hc with h | h | h <;>
        · dsimp only at h; exact hne (Fin.ext (by omega))
    simpa [dirReachProblem, totalDynProblem, edgePair, E0, tr₀] using hEq
  · have hE := dirStepReach_gadget hB
    fin_cases r
    let tr₀ : List (DynUpdate graphSchema n) := (List.finRange M).flatMap fun k =>
      let a : Fin n := ⟨C + 3 * k.val, by omega⟩
      let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
      let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
      [⟨.insert, ⟨0, by decide⟩, edgePair a m⟩, ⟨.insert, ⟨0, by decide⟩, edgePair m b⟩]
    have ht1' : t₁ = edgePair (t₁ ⟨0, by decide⟩) (t₁ ⟨1, by decide⟩) := funext fun a => by
      fin_cases a <;> rfl
    have ht2' : t₂ = edgePair (t₂ ⟨0, by decide⟩) (t₂ ⟨1, by decide⟩) := funext fun a => by
      fin_cases a <;> rfl
    rw [ht1', ht2']
    have hC2 : C + 2 ≤ n := by have := i₁.isLt; omega
    have hF : ∀ (t : Fin 2 → Fin n) (sub : Fin (C + 2) → Fin n),
        (∀ idx : Fin (C + 2), (sub idx).val < C ∨ (sub idx).val = C + 3 * i₁.val ∨
          (sub idx).val = C + 3 * i₂.val ∨ (sub idx).val = C + 3 * i₁.val + 2) →
        (∃ ts0 : Fin 2 → Fin (C + 2), t = fun a => sub (ts0 a)) →
        (applyTrace (emptyStruct graphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair (t 0) (t 1)) = false := by
      intro t sub hSub ⟨ts0, hteq⟩; apply Bool.eq_false_iff.mpr; intro hc
      rcases (hE _ _).mp hc with ⟨k₀, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · have h0 := hSub (ts0 0); have h1 := hSub (ts0 1)
        rw [← congrFun hteq 0] at h0; rw [← congrFun hteq 1] at h1
        omega
      · have h0 := hSub (ts0 0)
        rw [← congrFun hteq 0] at h0; omega
    let sub₁ : Fin (C + 2) → Fin n := padConstPrefix (n := n) (C := C) (by omega)
      (edgePair ⟨C + 3 * i₁.val, by omega⟩ ⟨C + 3 * i₁.val + 2, by omega⟩)
    let sub₂ : Fin (C + 2) → Fin n := padConstPrefix (n := n) (C := C) (by omega)
      (edgePair ⟨C + 3 * i₂.val, by omega⟩ ⟨C + 3 * i₁.val + 2, by omega⟩)
    have hSub1 : ∀ idx : Fin (C + 2), (sub₁ idx).val < C ∨ (sub₁ idx).val = C + 3 * i₁.val ∨
        (sub₁ idx).val = C + 3 * i₂.val ∨ (sub₁ idx).val = C + 3 * i₁.val + 2 := fun idx => by
      dsimp only [sub₁]
      rcases padConstPrefix_bound (C := C) hC2 _ idx with h | h | h
      · left; exact h
      · right; left; rw [h]; simp [edgePair]
      · right; right; right; rw [h]; simp [edgePair]
    have hSub2 : ∀ idx : Fin (C + 2), (sub₂ idx).val < C ∨ (sub₂ idx).val = C + 3 * i₁.val ∨
        (sub₂ idx).val = C + 3 * i₂.val ∨ (sub₂ idx).val = C + 3 * i₁.val + 2 := fun idx => by
      dsimp only [sub₂]
      rcases padConstPrefix_bound (C := C) hC2 _ idx with h | h | h
      · left; exact h
      · right; right; left; rw [h]; simp [edgePair]
      · right; right; right; rw [h]; simp [edgePair]
    change (applyTrace (emptyStruct graphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair (t₁ 0) (t₁ 1)) =
      (applyTrace (emptyStruct graphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair (t₂ 0) (t₂ 1))
    rw [hF t₁ sub₁ hSub1 ⟨ts, ht₁⟩, hF t₂ sub₂ hSub2 ⟨ts, ht₂⟩]

private theorem altStepReach_gadget {n C M : Nat} (hB : C + 3 * M ≤ n) :
    let tr : List (DynUpdate altGraphSchema n) := (List.finRange M).flatMap fun k =>
      let a : Fin n := ⟨C + 3 * k.val, by omega⟩
      let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
      let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
      [⟨.insert, ⟨0, by decide⟩, edgePair a m⟩, ⟨.insert, ⟨0, by decide⟩, edgePair m b⟩]
    let S := applyTrace (emptyStruct altGraphSchema n) tr
    (∀ u : Fin n, S.rel ⟨1, by decide⟩ (fun _ => u) = false) ∧
    (∀ u v : Fin n, S.rel ⟨0, by decide⟩ (edgePair u v) = true ↔
      ∃ k : Fin M, (u.val = C + 3 * k.val ∧ v.val = C + 3 * k.val + 1) ∨
        (u.val = C + 3 * k.val + 1 ∧ v.val = C + 3 * k.val + 2)) := by
  intro tr S
  have hUniv : ∀ (ts : List (DynUpdate altGraphSchema n)) (S₀ : FinStruct altGraphSchema n),
      (∀ u, S₀.rel ⟨1, by decide⟩ (fun _ => u) = false) →
      (∀ t ∈ ts, t.relIdx = ⟨0, by decide⟩) →
      ∀ u, (applyTrace S₀ ts).rel ⟨1, by decide⟩ (fun _ => u) = false := by
    intro ts; induction ts with
    | nil => intro S₀ h0 _; exact h0
    | cons t ts ih =>
        intro S₀ h0 hR; apply ih _ (fun u => by
          unfold applyUpdate
          have hr : (⟨1, by decide⟩ : Fin altGraphSchema.numRels) ≠ t.relIdx := by
            rw [hR t List.mem_cons_self]; decide
          by_cases hEqR : (⟨1, by decide⟩ : Fin altGraphSchema.numRels) = t.relIdx
          · exact absurd hEqR hr
          · simp only [hEqR, ↓reduceDIte]; exact h0 u) fun s hs => hR s (List.mem_cons_of_mem t hs)
  refine ⟨hUniv _ _ (fun _ => rfl) fun t ht => ?_, ?_⟩
  · simp only [tr, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ⟨_, _, rfl | rfl⟩ <;> rfl
  · intro u v
    have hEq : tr = (List.finRange M).flatMap (segPair altGraphSchema ⟨0, by decide⟩ rfl hB) := rfl
    rw [show S = applyTrace (emptyStruct altGraphSchema n) tr from rfl, hEq]
    simpa [emptyStruct, List.mem_finRange] using
      edge_gadget_rel0 altGraphSchema ⟨0, by decide⟩ rfl hB (List.finRange M) (emptyStruct altGraphSchema n) u v

/-- **Zeume–Schwentick ('15):** Alternating reachability (`altReachProblem`) is not in unary `DynProp`. -/
theorem altReach_not_in_unaryRelDynProp : ¬ InUnaryRelDynProp altReachProblem := by
  refine unary_reach_gadget_separation altReachProblem
    (fun n a b => ⟨.insert, ⟨0, by decide⟩, edgePair a b⟩) (fun _ _ _ _ _ _ => trivial) ?_
  intro n C hn M hB tr htr
  subst htr
  obtain ⟨hUniv, hE⟩ := altStepReach_gadget hB
  refine ⟨trivial, fun i => ?_, fun i₁ i₂ hne => ?_, fun r t₁ t₂ i₁ i₂ hne ts ht₁ ht₂ => ?_⟩
  · have h2 : 2 ≤ n := hn
    let tr₀ : List (DynUpdate altGraphSchema n) := (List.finRange M).flatMap fun k =>
      let a : Fin n := ⟨C + 3 * k.val, by omega⟩
      let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
      let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
      [⟨.insert, ⟨0, by decide⟩, edgePair a m⟩, ⟨.insert, ⟨0, by decide⟩, edgePair m b⟩]
    let E0 := fun u v => (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair u v)
    have hStep1 : ∀ (target : Fin n) (m : Nat) (x : Fin n),
        altWinStep E0 (fun _ => false) target m x = true →
        altWinStep E0 (fun _ => false) target (m + 1) x = true := fun target m x hx => by
      induction m generalizing x with
      | zero => simp only [altWinStep, decide_eq_true_eq] at hx; subst hx; simp [altWinStep]
      | succ m ih' =>
          rw [altWinStep]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            decide_eq_true_eq, finAnyBool_iff, Bool.and_eq_true]
          rw [altWinStep] at hx
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            decide_eq_true_eq, finAnyBool_iff, Bool.and_eq_true] at hx
          rcases hx with rfl | ⟨w, hw1, hw2⟩
          · left; rfl
          · right; exact ⟨w, hw1, ih' w hw2⟩
    have hMono : ∀ k₁ k₂ x target, k₁ ≤ k₂ →
        altWinStep E0 (fun _ => false) target k₁ x = true → altWinStep E0 (fun _ => false) target k₂ x = true := by
      intro k₁ k₂ x target hle h0; induction hle with
      | refl => exact h0
      | step _ ih => exact hStep1 target _ x ih
    have h2True : altWinStep E0 (fun _ => false) ⟨C + 3 * i.val + 2, by omega⟩ 2 ⟨C + 3 * i.val, by omega⟩ = true := by
      simp only [altWinStep, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, finAnyBool_iff, Bool.and_eq_true]
      right; refine ⟨⟨C + 3 * i.val + 1, by omega⟩, (hE _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      right; refine ⟨⟨C + 3 * i.val + 2, by omega⟩, (hE _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩, decide_eq_true rfl⟩
    have hFunEq : (fun u => (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨1, by decide⟩ fun _ => u) =
        fun _ => false := funext fun u => by simpa [tr₀] using hUniv u
    have hGoal := hMono 2 n ⟨C + 3 * i.val, by omega⟩ ⟨C + 3 * i.val + 2, by omega⟩ h2 h2True
    dsimp only [altReachProblem, totalDynProblem, edgePair]
    change altWinStep (fun u v => (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair u v))
      (fun u => (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨1, by decide⟩ fun _ => u)
      ⟨C + 3 * i.val + 2, by omega⟩ n ⟨C + 3 * i.val, by omega⟩ = true
    rw [hFunEq]; exact hGoal
  · let tr₀ : List (DynUpdate altGraphSchema n) := (List.finRange M).flatMap fun k =>
      let a : Fin n := ⟨C + 3 * k.val, by omega⟩
      let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
      let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
      [⟨.insert, ⟨0, by decide⟩, edgePair a m⟩, ⟨.insert, ⟨0, by decide⟩, edgePair m b⟩]
    let E0 := fun u v => (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair u v)
    have hNo : ∀ k x, x.val = C + 3 * i₂.val →
        altWinStep E0 (fun _ => false) ⟨C + 3 * i₁.val + 2, by omega⟩ k x = true → False := by
      intro k; induction k with
      | zero => intro x hx hz; simp only [altWinStep, decide_eq_true_eq] at hz
                have hzv := congrArg Fin.val hz; dsimp only at hzv
                exact hne (Fin.ext (by omega))
      | succ k ih =>
          intro x hx hz; simp only [altWinStep, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            decide_eq_true_eq, finAnyBool_iff, Bool.and_eq_true] at hz
          rcases hz with hz | ⟨w, hw1, hw2⟩
          · have hzv := congrArg Fin.val hz; dsimp only at hzv
            exact hne (Fin.ext (by omega))
          · rcases (hE x w).mp hw1 with ⟨k₀, ⟨hx0, hw0⟩ | ⟨hx0, hw0⟩⟩
            · have hk₀ : k₀ = i₂ := Fin.ext (by omega); rw [hk₀] at hw0
              have hNo1 : ∀ k' y, y.val = C + 3 * i₂.val + 1 →
                  altWinStep E0 (fun _ => false) ⟨C + 3 * i₁.val + 2, by omega⟩ k' y = true → False := by
                intro k'; induction k' with
                | zero => intro y hy hz'; simp only [altWinStep, decide_eq_true_eq] at hz'
                          have hzv := congrArg Fin.val hz'; dsimp only at hzv
                          exact hne (Fin.ext (by omega))
                | succ k' ih' =>
                    intro y hy hz'; simp only [altWinStep, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                      decide_eq_true_eq, finAnyBool_iff, Bool.and_eq_true] at hz'
                    rcases hz' with hz' | ⟨z, hz1, hz2⟩
                    · have hzv := congrArg Fin.val hz'; dsimp only at hzv
                      exact hne (Fin.ext (by omega))
                    · rcases (hE y z).mp hz1 with ⟨k₁, ⟨hy1, hz1'⟩ | ⟨hy1, hz1'⟩⟩
                      · omega
                      · have hk₁ : k₁ = i₂ := Fin.ext (by omega); rw [hk₁] at hz1'
                        clear ih'
                        have hNo2 : ∀ k'' z', z'.val = C + 3 * i₂.val + 2 →
                            altWinStep E0 (fun _ => false) ⟨C + 3 * i₁.val + 2, by omega⟩ k'' z' = true → False := by
                          intro k''; induction k'' with
                          | zero => intro z' hz' hz''; simp only [altWinStep, decide_eq_true_eq] at hz''
                                    have hzv := congrArg Fin.val hz''; dsimp only at hzv
                                    exact hne (Fin.ext (by omega))
                          | succ k'' _ =>
                              intro z' hz' hz''; simp only [altWinStep, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                                decide_eq_true_eq, finAnyBool_iff, Bool.and_eq_true] at hz''
                              rcases hz'' with hz'' | ⟨q, hq1, _⟩
                              · have hzv := congrArg Fin.val hz''; dsimp only at hzv
                                exact hne (Fin.ext (by omega))
                              · rcases (hE z' q).mp hq1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
                        exact hNo2 k' z hz1' hz2
              exact hNo1 k w hw0 hw2
            · omega
    have hFunEq : (fun u => (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨1, by decide⟩ fun _ => u) =
        fun _ => false := funext fun u => by simpa [tr₀] using hUniv u
    dsimp only [altReachProblem, totalDynProblem, edgePair]
    change altWinStep (fun u v => (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair u v))
      (fun u => (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨1, by decide⟩ fun _ => u)
      ⟨C + 3 * i₁.val + 2, by omega⟩ n ⟨C + 3 * i₂.val, by omega⟩ = false
    rw [hFunEq]
    exact Bool.eq_false_iff.mpr fun hc => hNo n ⟨C + 3 * i₂.val, by omega⟩ rfl hc
  · fin_cases r
    · let tr₀ : List (DynUpdate altGraphSchema n) := (List.finRange M).flatMap fun k =>
        let a : Fin n := ⟨C + 3 * k.val, by omega⟩
        let m : Fin n := ⟨C + 3 * k.val + 1, by omega⟩
        let b : Fin n := ⟨C + 3 * k.val + 2, by omega⟩
        [⟨.insert, ⟨0, by decide⟩, edgePair a m⟩, ⟨.insert, ⟨0, by decide⟩, edgePair m b⟩]
      have ht1' : t₁ = edgePair (t₁ ⟨0, by decide⟩) (t₁ ⟨1, by decide⟩) := funext fun a => by fin_cases a <;> rfl
      have ht2' : t₂ = edgePair (t₂ ⟨0, by decide⟩) (t₂ ⟨1, by decide⟩) := funext fun a => by fin_cases a <;> rfl
      rw [ht1', ht2']
      have hF : ∀ (t : Fin 2 → Fin n) (sub : Fin (C + 2) → Fin n),
          (∀ idx : Fin (C + 2), (sub idx).val < C ∨ (sub idx).val = C + 3 * i₁.val ∨
            (sub idx).val = C + 3 * i₂.val ∨ (sub idx).val = C + 3 * i₁.val + 2) →
          (∃ ts0 : Fin 2 → Fin (C + 2), t = fun a => sub (ts0 a)) →
          (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair (t 0) (t 1)) = false := by
        intro t sub hSub ⟨ts0, hteq⟩; apply Bool.eq_false_iff.mpr; intro hc
        rcases (hE _ _).mp hc with ⟨k₀, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · have h0 := hSub (ts0 0); have h1 := hSub (ts0 1)
          rw [← congrFun hteq 0] at h0; rw [← congrFun hteq 1] at h1
          omega
        · have h0 := hSub (ts0 0)
          rw [← congrFun hteq 0] at h0; omega
      have hC2 : C + 2 ≤ n := by have := i₁.isLt; omega
      let sub₁ : Fin (C + 2) → Fin n := padConstPrefix (n := n) (C := C) (by omega)
        (edgePair ⟨C + 3 * i₁.val, by omega⟩ ⟨C + 3 * i₁.val + 2, by omega⟩)
      let sub₂ : Fin (C + 2) → Fin n := padConstPrefix (n := n) (C := C) (by omega)
        (edgePair ⟨C + 3 * i₂.val, by omega⟩ ⟨C + 3 * i₁.val + 2, by omega⟩)
      have hSub1 : ∀ idx : Fin (C + 2), (sub₁ idx).val < C ∨ (sub₁ idx).val = C + 3 * i₁.val ∨
          (sub₁ idx).val = C + 3 * i₂.val ∨ (sub₁ idx).val = C + 3 * i₁.val + 2 := fun idx => by
        dsimp only [sub₁]
        rcases padConstPrefix_bound (C := C) hC2 _ idx with h | h | h
        · left; exact h
        · right; left; rw [h]; simp [edgePair]
        · right; right; right; rw [h]; simp [edgePair]
      have hSub2 : ∀ idx : Fin (C + 2), (sub₂ idx).val < C ∨ (sub₂ idx).val = C + 3 * i₁.val ∨
          (sub₂ idx).val = C + 3 * i₂.val ∨ (sub₂ idx).val = C + 3 * i₁.val + 2 := fun idx => by
        dsimp only [sub₂]
        rcases padConstPrefix_bound (C := C) hC2 _ idx with h | h | h
        · left; exact h
        · right; right; left; rw [h]; simp [edgePair]
        · right; right; right; rw [h]; simp [edgePair]
      change (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair (t₁ 0) (t₁ 1)) =
        (applyTrace (emptyStruct altGraphSchema n) tr₀).rel ⟨0, by decide⟩ (edgePair (t₂ 0) (t₂ 1))
      rw [hF t₁ sub₁ hSub1 ⟨ts, ht₁⟩, hF t₂ sub₂ hSub2 ⟨ts, ht₂⟩]
    · have ht1' : t₁ = fun _ => t₁ ⟨0, by decide⟩ := funext fun a =>
        congrArg t₁ (Fin.ext (Nat.lt_one_iff.mp a.isLt))
      have ht2' : t₂ = fun _ => t₂ ⟨0, by decide⟩ := funext fun a =>
        congrArg t₂ (Fin.ext (Nat.lt_one_iff.mp a.isLt))
      rw [ht1', ht2']
      exact (hUniv (t₁ ⟨0, by decide⟩)).trans (hUniv (t₂ ⟨0, by decide⟩)).symm

/-- Directed and alternating reachability cannot be maintained without auxiliary relations (`InNonAuxDynProp`). -/
theorem dirReach_and_altReach_not_in_nonAuxDynProp :
    ¬ InNonAuxDynProp dirReachProblem ∧ ¬ InNonAuxDynProp altReachProblem := by
  refine ⟨fun ⟨P, hτ, hfn, hM⟩ => dirReach_not_in_unaryRelDynProp ⟨P, hfn, fun j => by
      rw [hτ] at j; exact Fin.elim0 j, hM⟩,
    fun ⟨P, hτ, hfn, hM⟩ => altReach_not_in_unaryRelDynProp ⟨P, hfn, fun j => by
      rw [hτ] at j; exact Fin.elim0 j, hM⟩⟩

/-! ## Section 5: Kernel-Checked `decide` Witnesses & Prior-Art Attribution -/

/-- Concrete `decide` witness verifying `eqCardQFProg` over `Fin 4` on `A = {1, 2}`, `B = {0, 3}`
(`true`), then inserting `0 ∈ A` (`false`), then deleting `1 ∈ A` (`true`). -/
theorem equalCard_witness_n4 :
    let mkU r k : DynUpdate set2Schema 4 := ⟨.insert, r, fun _ => k⟩
    let delU r k : DynUpdate set2Schema 4 := ⟨.delete, r, fun _ => k⟩
    let tr1 := [mkU set2A 1, mkU set2B 0, mkU set2A 2, mkU set2B 3]
    let tr2 := tr1 ++ [mkU set2A 0]
    let tr3 := tr2 ++ [delU set2A 1]
    eqCardQFProg.evalAt (by decide) tr1 Fin.elim0 = true ∧
    eqCardQFProg.evalAt (by decide) tr2 Fin.elim0 = false ∧
    eqCardQFProg.evalAt (by decide) tr3 Fin.elim0 = true := by decide +kernel

/-- Concrete `decide` witnesses comparing `dirReachProblem` and `altReachProblem` over `Fin 3`:
an AND-node blocker disables alternating reachability while preserving directed reachability. -/
theorem dirReach_and_altReach_witness_n3 :
    let insE u v : DynUpdate altGraphSchema 3 := ⟨.insert, ⟨0, by decide⟩, edgePair u v⟩
    let setU u : DynUpdate altGraphSchema 3 := ⟨.insert, ⟨1, by decide⟩, fun _ => u⟩
    let trAlt := [insE 0 1, insE 1 2, setU 0, insE 0 2]
    let trBlocked := [insE 0 1, insE 1 2, setU 1, insE 1 0]
    altReachProblem.spec 3 (applyTrace (emptyStruct altGraphSchema 3) trAlt) (edgePair 0 2) = true ∧
    altReachProblem.spec 3 (applyTrace (emptyStruct altGraphSchema 3) trBlocked) (edgePair 0 2) = false := by decide

/-- Prior-art attribution: `https://github.com/PierreSenellart/descriptive-complexity` covers static
`FO`/`TC`/`LFP` only (`0` `DynProp` or `DynQF` separations), whereas this module proves `DynProp ⊊ DynQF ⊆ DynFO`. -/
theorem senellart_static_fo_distinct_from_dynProp_dynQF :
    (¬ InDynProp equalCardProblem ∧ InDynQF equalCardProblem ∧ InDynFO equalCardProblem) ∧
    (¬ InUnaryRelDynProp dirReachProblem ∧ ¬ InUnaryRelDynProp altReachProblem) :=
  ⟨⟨equalCard_not_in_dynProp, equalCard_in_dynQF, equalCard_in_dynFO⟩,
   ⟨dirReach_not_in_unaryRelDynProp, altReach_not_in_unaryRelDynProp⟩⟩

end PNP.ZeumeSchwentickDynPropSeparation




