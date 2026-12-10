/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SB22HardFamiliesAndTreeQResCore
import PNP.LongDistanceQResCore

/-!
# Reductionless `LD-Q-Res` Engine, Footnote 3 Lift, `[SB22-E6]` Repair, & `Theorem 25`

This module formalizes the reductionless Long-Distance Q-Resolution (`LD-Q-Res`) proof-lifting
machinery of Agnes Schleitzer and Olaf Beyersdorff (*"Classes of Hard Formulas for QBF
Resolution"*, *SAT 2022*, LIPIcs Vol. 236, Art. 5, `https://doi.org/10.4230/LIPIcs.SAT.2022.5`;
*JAIR* 77, 2023, `https://doi.org/10.1613/jair.1.14710`):

1. **Reductionless `LD-Q-Res` (DAG & Treelike) and Soundness:** Defines `RedlessLDQResProof Φ`
   and `TreeRedlessLDQResDeriv` / `TreeRedlessLDQResProof Φ`, proves linear post-order
   linearization, final universal-reduction completion to `LDQResProof Φ`, and soundness.
2. **`[SB22-E6]` Self-Star Conflict Witness & Footnote 3 `Σ^b_2` Lift:** Proves `ldResolveCompat`
   forbids merging `u^*` with `u^*` left of an existential pivot `t`, repairs `Theorem 25` via
   `DisjointCriticalCones`, and compiles any `QResProof g.toPCNF` of a `Sigma2Gadget` `g` into a
   `RedlessLDQResProof g.toPCNF` of size `≤ π.size`.
3. **Explicit `RG^F_{a,b}` Tree Proofs & `Theorem 25` (Treelike & DAG):** Builds a
   `TreeRedlessLDQResProof` of exact size `2 ^ (a + 1) - 1` for every `rgGadget a b F hnc` and
   lifts any `PropTreeResProof` with `DisjointCriticalCones` to `TreeRedlessLDQResProof` and
   `RedlessLDQResProof` refutations of `chiGadgetCompose`.
-/

set_option autoImplicit false

namespace PNP.SB22ReductionlessLDQResTheoremCore

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFCostAndCapacityCore
open PNP.QBFCapacityQResLowerBounds
open PNP.LongDistanceQResCore
open PNP.SB22QBFGadgetCostAndTreeQEFStrategyCore
open PNP.SB22HardFamiliesAndTreeQResCore

/-! ## Section 1: Reductionless `LD-Q-Res` (DAG & Treelike) & `normLDClause` Variable Equivalence -/

/-- Local helper: concatenation of two valid `LD-Q-Res` step lists remains valid. -/
theorem ldStepsValid_append {Φ : PCNF} {prev : List LDClause} {s₁ s₂ : List LDStep}
    (h₁ : ldStepsValid Φ prev s₁ = true)
    (h₂ : ldStepsValid Φ (prev ++ s₁.map LDStep.clause) s₂ = true) :
    ldStepsValid Φ prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h₂
  | cons s rest ih =>
      simp only [List.cons_append, ldStepsValid, Bool.and_eq_true] at h₁ ⊢
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      simpa [List.append_assoc] using h₂

/-- Prefix truncation preserves `ldStepsValid`. -/
theorem ldStepsValid_take {Φ : PCNF} {prev : List LDClause} {steps : List LDStep}
    (h : ldStepsValid Φ prev steps = true) (k : Nat) :
    ldStepsValid Φ prev (steps.take k) = true := by
  induction steps generalizing prev k with
  | nil => simp [ldStepsValid]
  | cons s rest ih =>
      cases k with
      | zero => simp [ldStepsValid]
      | succ k' =>
          simp only [List.take_succ_cons, ldStepsValid, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih h.2 k'⟩

/-- Variable-local equivalence principle for `normLDClause`: if `c₁` and `c₂` agree on all literals
referencing variable `v`, then `normLDClause c₁` and `normLDClause c₂` agree on all literals
referencing `v`. -/
theorem mem_normLDClause_iff_of_var_equiv {c₁ c₂ : LDClause} {v : Nat}
    (heq : ∀ l : LDLit, l.var = v → (l ∈ c₁ ↔ l ∈ c₂)) :
    ∀ l : LDLit, l.var = v → (l ∈ normLDClause c₁ ↔ l ∈ normLDClause c₂) := by
  have hdir : ∀ (a b : LDClause),
      (∀ l : LDLit, l.var = v → (l ∈ a ↔ l ∈ b)) →
      ∀ l : LDLit, l.var = v → l ∈ normLDClause a → l ∈ normLDClause b := by
    intro a b hab l hlv hl
    have hspA := normLDClause_spec a
    have hspB := normLDClause_spec b
    by_cases hst : l.pol = .star
    · rcases (hspA.2.2 l hl).2.2 hst with ⟨x, hx, hxv, hxst⟩ | ⟨x, hx, y, hy, hxv, hyv, hxy⟩
      · have hxB : x ∈ b := (hab x (hxv.trans hlv)).mp hx
        obtain ⟨z, hzB, hxz⟩ := hspB.2.1 x hxB
        have hzst : z.pol = .star := by
          rcases hxz.2 with hp | hp
          · exact hp.symm.trans hxst
          · exact hp
        have hzv : z.var = l.var := hxz.1.symm.trans hxv
        have hzl : z = l := by
          cases z; cases l; dsimp at hzv hzst hst; subst hzv; rw [hzst, hst]
        rwa [← hzl]
      · have hxB : x ∈ b := (hab x (hxv.trans hlv)).mp hx
        have hyB : y ∈ b := (hab y (hyv.trans hlv)).mp hy
        obtain ⟨zx, hzxB, hxzx⟩ := hspB.2.1 x hxB
        obtain ⟨zy, hzyB, hyzy⟩ := hspB.2.1 y hyB
        have hzv_eq : zx.var = zy.var := hxzx.1.symm.trans (hxv.trans (hyv.symm.trans hyzy.1))
        have hzeq : zx = zy := eq_of_mem_ld_nodup hspB.1 hzxB hzyB hzv_eq
        subst hzeq
        have hzst : zx.pol = .star := by
          rcases hxzx.2 with hpx | hpx
          · rcases hyzy.2 with hpy | hpy
            · exact False.elim (hxy (hpx.trans hpy.symm))
            · exact hpy
          · exact hpx
        have hzv : zx.var = l.var := hxzx.1.symm.trans hxv
        have hzl : zx = l := by
          cases zx; cases l; dsimp at hzv hzst hst; subst hzv; rw [hzst, hst]
        rwa [← hzl]
    · obtain ⟨x, hxA, rfl⟩ := (hspA.2.2 l hl).2.1 hst
      have hall_eq : ∀ y ∈ a, y.var = x.var → y = x := by
        intro y hyA hyv
        obtain ⟨z, hzA, hyz⟩ := hspA.2.1 y hyA
        have hzeq : z = x := eq_of_mem_ld_nodup hspA.1 hzA hl (hyz.1.symm.trans hyv)
        subst hzeq
        rcases hyz.2 with hp | hp
        · cases y; cases z; dsimp at hyv hp; subst hyv hp; rfl
        · exact False.elim (hst hp)
      have hxB : x ∈ b := (hab x hlv).mp hxA
      obtain ⟨z, hzB, hxz⟩ := hspB.2.1 x hxB
      have hz_ns : z.pol ≠ .star := by
        intro hzst
        rcases (hspB.2.2 z hzB).2.2 hzst with ⟨w, hwB, hwv, hwst⟩ | ⟨w₁, hw₁B, w₂, hw₂B, hv₁, hv₂, hne⟩
        · have hwA : w ∈ a := (hab w (hwv.trans (hxz.1.symm.trans hlv))).mpr hwB
          have hwx := hall_eq w hwA (hwv.trans hxz.1.symm)
          exact hst (hwx ▸ hwst)
        · have hw₁A : w₁ ∈ a := (hab w₁ (hv₁.trans (hxz.1.symm.trans hlv))).mpr hw₁B
          have hw₂A : w₂ ∈ a := (hab w₂ (hv₂.trans (hxz.1.symm.trans hlv))).mpr hw₂B
          have h1 := hall_eq w₁ hw₁A (hv₁.trans hxz.1.symm)
          have h2 := hall_eq w₂ hw₂A (hv₂.trans hxz.1.symm)
          exact hne (by rw [h1, h2])
      have hzp : x.pol = z.pol := hxz.2.elim id (fun h => False.elim (hz_ns h))
      have hzx : z = x := by
        cases z; cases x; dsimp at hzp; have hv' := hxz.1; dsimp at hv'; subst hv' hzp; rfl
      rwa [← hzx]
  intro l hlv
  exact ⟨hdir c₁ c₂ heq l hlv, hdir c₂ c₁ (fun x hx => (heq x hx).symm) l hlv⟩

/-- Normalizing a variable-unique `LDClause` preserves exact literal membership. -/
theorem mem_normLDClause_of_vars_nodup {c : LDClause} (hnd : (c.map LDLit.var).Nodup) (l : LDLit) :
    l ∈ normLDClause c ↔ l ∈ c := by
  have hsp := normLDClause_spec c
  constructor
  · intro hl
    by_cases hst : l.pol = .star
    · rcases (hsp.2.2 l hl).2.2 hst with ⟨a, ha, hav, hast⟩ | ⟨a, ha, b, hb, hav, hbv, hne⟩
      · have hal : a = l := by cases a; cases l; dsimp at hav hast hst; subst hav; rw [hast, hst]
        rwa [← hal]
      · exfalso
        exact hne (congrArg LDLit.pol (eq_of_mem_ld_nodup hnd ha hb (hav.trans hbv.symm)))
    · obtain ⟨a, ha, rfl⟩ := (hsp.2.2 l hl).2.1 hst
      exact ha
  · intro hl
    obtain ⟨y, hy, hly⟩ := hsp.2.1 l hl
    have hyl : y = l := by
      by_cases hst : y.pol = .star
      · rcases (hsp.2.2 y hy).2.2 hst with ⟨a, ha, hav, hast⟩ | ⟨a, ha, b, hb, hav, hbv, hne⟩
        · have hal : a = l := eq_of_mem_ld_nodup hnd ha hl (hav.trans hly.1.symm)
          subst hal
          cases y; cases a; dsimp at hav hst hast; subst hav; rw [hst, hast]
        · exfalso
          exact hne (congrArg LDLit.pol (eq_of_mem_ld_nodup hnd ha hb (hav.trans hbv.symm)))
      · have hp : l.pol = y.pol := hly.2.elim id (fun h => False.elim (hst h))
        cases y; cases l; have hv' := hly.1; dsimp at hv' hp; subst hv' hp; rfl
    rwa [← hyl]

/-- Check whether an `LDStep` uses no universal reduction (`∀-Red`). -/
def LDStep.isReductionless : LDStep → Bool
  | .univRed _ _ _ => false
  | _ => true

/-- Check whether every literal in an `LDClause` is a universal variable of `P`. -/
def ldClausePureUniv (P : Prefix) (c : LDClause) : Bool :=
  c.all fun l => isUnivVar P l.var

/-- **Reductionless Long-Distance Q-Resolution (`RedlessLDQResProof`):**
An `LD-Q-Res` derivation without `.univRed` steps that ends in a purely universal clause. -/
structure RedlessLDQResProof (Φ : PCNF) where
  -- Ordered list of reductionless derivation steps.
  steps : List LDStep
  -- Nonemptiness witness.
  nonempty : steps ≠ []
  -- Standard `LD-Q-Res` step validity.
  valid : ldStepsValid Φ [] steps = true
  -- No step is a universal reduction.
  no_univRed : steps.all LDStep.isReductionless = true
  -- Final derived clause contains only universal literals.
  concludes_pureUniv : ldClausePureUniv Φ.qprefix (steps.getLast nonempty).clause = true

/-- Step count (proof size) of a `RedlessLDQResProof`. -/
def RedlessLDQResProof.size {Φ : PCNF} (π : RedlessLDQResProof Φ) : Nat :=
  π.steps.length

/-- Append one `.univRed` step per variable in `us`, progressively stripping `cur`. -/
def stripUnivRedSteps (startIdx : Nat) (cur : LDClause) : List Nat → List LDStep
  | [] => []
  | u :: rest =>
      let next := cur.filter (fun l => l.var != u)
      LDStep.univRed u startIdx next :: stripUnivRedSteps (startIdx + 1) next rest

private theorem stripUnivRedSteps_length (startIdx : Nat) (cur : LDClause) (us : List Nat) :
    (stripUnivRedSteps startIdx cur us).length = us.length := by
  induction us generalizing startIdx cur with
  | nil => rfl
  | cons u rest ih => simp [stripUnivRedSteps, ih]

private theorem isExistVar_false_of_isUnivVar {P : Prefix} {v : Nat}
    (hu : isUnivVar P v = true) : isExistVar P v = false := by
  dsimp only [isUnivVar, isExistVar] at hu ⊢
  have hq : quantOf P v = some .univ := beq_iff_eq.mp hu
  rw [hq]; rfl

private theorem stripUnivRedSteps_spec (Φ : PCNF) (us : List Nat) :
    ∀ (prev : List LDClause) (cur : LDClause) (hprev : prev ≠ []),
      prev.getLast hprev = cur →
      (∀ l ∈ cur, isUnivVar Φ.qprefix l.var = true) →
      (∀ u ∈ us, isUnivVar Φ.qprefix u = true) →
      (∀ l ∈ cur, l.var ∈ us) →
      ldStepsValid Φ prev (stripUnivRedSteps (prev.length - 1) cur us) = true ∧
      ∀ hne : prev ++ (stripUnivRedSteps (prev.length - 1) cur us).map LDStep.clause ≠ [],
        (prev ++ (stripUnivRedSteps (prev.length - 1) cur us).map LDStep.clause).getLast hne = [] := by
  induction us with
  | nil =>
      intro prev cur hprev hlast _ _ hcov
      have hcur : cur = [] := by
        cases cur with
        | nil => rfl
        | cons l _ => exact False.elim (List.not_mem_nil (hcov l List.mem_cons_self))
      refine ⟨rfl, fun hne => ?_⟩
      simp only [stripUnivRedSteps, List.map_nil, List.append_nil]
      rw [hlast, hcur]
  | cons u rest ih =>
      intro prev cur hprev hlast hcur_u hus_u hcov
      let next := cur.filter (fun l => l.var != u)
      have hidx_lt : prev.length - 1 < prev.length := by
        have hpos := List.length_pos_of_ne_nil hprev; omega
      have hget : prev[prev.length - 1]? = some cur := by
        rw [List.getElem?_eq_getElem hidx_lt, ← List.getLast_eq_getElem hprev, hlast]
      have hu : isUnivVar Φ.qprefix u = true := hus_u u List.mem_cons_self
      have hlev : cur.all (fun l => !isExistVar Φ.qprefix l.var ||
          decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)) = true := by
        rw [List.all_eq_true]
        intro l hl
        simp [isExistVar_false_of_isUnivVar (hcur_u l hl)]
      have hstep_val : (LDStep.univRed u (prev.length - 1) next).isValid Φ prev = true := by
        simp [LDStep.isValid, hget, hu, hlev, next]
      have hprev'_ne : prev ++ [next] ≠ [] := by simp
      have hlen' : (prev ++ [next]).length - 1 = prev.length - 1 + 1 := by
        have hpos := List.length_pos_of_ne_nil hprev
        simp only [List.length_append, List.length_singleton]; omega
      have hih := ih (prev ++ [next]) next hprev'_ne (by simp)
        (fun l hl => hcur_u l (List.mem_filter.mp hl).1)
        (fun v hv => hus_u v (List.mem_cons_of_mem _ hv))
        (fun l hl => by
          obtain ⟨hlc, hne⟩ := List.mem_filter.mp hl
          rcases List.mem_cons.mp (hcov l hlc) with hveq | hrest
          · exact False.elim ((bne_iff_ne.mp hne) hveq)
          · exact hrest)
      rw [hlen'] at hih
      refine ⟨?_, fun hne => ?_⟩
      · dsimp only [stripUnivRedSteps, ldStepsValid]
        rw [Bool.and_eq_true]
        exact ⟨hstep_val, hih.1⟩
      · have heq : prev ++ (stripUnivRedSteps (prev.length - 1) cur (u :: rest)).map LDStep.clause =
            (prev ++ [next]) ++ (stripUnivRedSteps (prev.length - 1 + 1) next rest).map LDStep.clause := by
          simp [stripUnivRedSteps, LDStep.clause, next, List.append_assoc]
        have hne' : (prev ++ [next]) ++
            (stripUnivRedSteps (prev.length - 1 + 1) next rest).map LDStep.clause ≠ [] :=
          heq ▸ hne
        have hgl := hih.2 hne'
        simpa [heq] using hgl

/-- **Final Universal-Reduction Completion (`RedlessLDQResProof → LDQResProof`):**
Appending one `.univRed` step per literal of the final purely universal clause converts any
`RedlessLDQResProof Φ` into a full `LDQResProof Φ` of size `π.size + finalWidth`. -/
def RedlessLDQResProof.toLDQRes {Φ : PCNF} (π : RedlessLDQResProof Φ) : LDQResProof Φ :=
  let cLast := (π.steps.getLast π.nonempty).clause
  let us := cLast.map LDLit.var
  let tail := stripUnivRedSteps (π.steps.length - 1) cLast us
  have hprev_ne : π.steps.map LDStep.clause ≠ [] := by
    intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
  have hlen_map : (π.steps.map LDStep.clause).length - 1 = π.steps.length - 1 := by
    simp
  have hlast_map : (π.steps.map LDStep.clause).getLast hprev_ne = cLast := by
    rw [List.getLast_map]
  have hcur_u : ∀ l ∈ cLast, isUnivVar Φ.qprefix l.var = true :=
    fun l hl => (List.all_eq_true.mp π.concludes_pureUniv) l hl
  have hus_u : ∀ u ∈ us, isUnivVar Φ.qprefix u = true := by
    intro u hu
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
    exact hcur_u l hl
  have hcov : ∀ l ∈ cLast, l.var ∈ us := fun l hl => List.mem_map_of_mem hl
  have hsp := stripUnivRedSteps_spec Φ us (π.steps.map LDStep.clause) cLast hprev_ne
    hlast_map hcur_u hus_u hcov
  have htail_val : ldStepsValid Φ (π.steps.map LDStep.clause) tail = true := by
    simpa only [tail, hlen_map] using hsp.1
  { steps := π.steps ++ tail
    nonempty := List.append_ne_nil_of_left_ne_nil π.nonempty tail
    valid := ldStepsValid_append π.valid (by simpa using htail_val)
    concludes_empty := by
      have hne_all : (π.steps ++ tail).map LDStep.clause ≠ [] := by
        intro h; exact List.append_ne_nil_of_left_ne_nil π.nonempty tail (List.map_eq_nil_iff.mp h)
      have hgl : ((π.steps ++ tail).getLast (List.append_ne_nil_of_left_ne_nil π.nonempty tail)).clause =
          ((π.steps ++ tail).map LDStep.clause).getLast hne_all := by
        rw [List.getLast_map]
      rw [hgl]
      have hsp2 := hsp.2 (by simpa only [List.map_append, hlen_map] using hne_all)
      simpa only [List.map_append, hlen_map] using hsp2 }

/-- Exact size law for `RedlessLDQResProof.toLDQRes`. -/
theorem RedlessLDQResProof.toLDQRes_size {Φ : PCNF} (π : RedlessLDQResProof Φ) :
    π.toLDQRes.size = π.size + (π.steps.getLast π.nonempty).clause.length := by
  dsimp only [RedlessLDQResProof.toLDQRes, LDQResProof.size, RedlessLDQResProof.size]
  rw [List.length_append, stripUnivRedSteps_length, List.length_map]

/-- Unconditional soundness of reductionless `LD-Q-Res`. -/
theorem redlessLDQRes_sound {Φ : PCNF} (π : RedlessLDQResProof Φ) : evalPCNF Φ = false :=
  ldQRes_sound π.toLDQRes

/-- Treelike reductionless `LD-Q-Res` derivation tree (axioms + binary `.ldResolve` only). -/
inductive TreeRedlessLDQResDeriv where
  | axiomClause (c : QClause) : TreeRedlessLDQResDeriv
  | ldResolve (piv : Nat) (left right : TreeRedlessLDQResDeriv) (c : LDClause) :
      TreeRedlessLDQResDeriv
  deriving DecidableEq, Repr

/-- Derived `LDClause` at the root of a `TreeRedlessLDQResDeriv`. -/
def TreeRedlessLDQResDeriv.clause : TreeRedlessLDQResDeriv → LDClause
  | .axiomClause c => normLDClause (ldClauseFromQClause c)
  | .ldResolve _ _ _ c => c

/-- Number of nodes in a `TreeRedlessLDQResDeriv`. -/
def TreeRedlessLDQResDeriv.size : TreeRedlessLDQResDeriv → Nat
  | .axiomClause _ => 1
  | .ldResolve _ l r _ => l.size + r.size + 1

/-- Every `TreeRedlessLDQResDeriv` has positive size. -/
theorem TreeRedlessLDQResDeriv.one_le_size : ∀ t : TreeRedlessLDQResDeriv, 1 ≤ t.size
  | .axiomClause _ => Nat.le_refl 1
  | .ldResolve _ l r _ => by dsimp only [TreeRedlessLDQResDeriv.size]; omega

/-- Local tree validity predicate for `TreeRedlessLDQResDeriv`. -/
def TreeRedlessLDQResDeriv.isValid (Φ : PCNF) : TreeRedlessLDQResDeriv → Bool
  | .axiomClause c => decide (c ∈ Φ.matrix) && isNonTaut c
  | .ldResolve piv l r c =>
      l.isValid Φ && r.isValid Φ &&
      isExistVar Φ.qprefix piv &&
      decide (⟨piv, .pos⟩ ∈ l.clause) &&
      decide (⟨piv, .neg⟩ ∈ r.clause) &&
      l.clause.all (fun x => x.var != piv || x.pol == .pos) &&
      r.clause.all (fun x => x.var != piv || x.pol == .neg) &&
      ldResolveCompat Φ.qprefix piv l.clause r.clause &&
      decide (c = ldMergeClauses l.clause r.clause piv)

/-- **Treelike Reductionless `LD-Q-Res` Refutation (`TreeRedlessLDQResProof`):**
A valid `TreeRedlessLDQResDeriv` ending in a purely universal clause. -/
structure TreeRedlessLDQResProof (Φ : PCNF) where
  -- Derivation tree.
  root : TreeRedlessLDQResDeriv
  -- Every node satisfies `TreeRedlessLDQResDeriv.isValid`.
  valid : root.isValid Φ = true
  -- Root clause is purely universal.
  concludes_pureUniv : ldClausePureUniv Φ.qprefix root.clause = true

/-- Tree node count (proof size) of a `TreeRedlessLDQResProof`. -/
def TreeRedlessLDQResProof.size {Φ : PCNF} (π : TreeRedlessLDQResProof Φ) : Nat :=
  π.root.size

/-- Post-order linearization of a `TreeRedlessLDQResDeriv` starting at step index `base`. -/
def TreeRedlessLDQResDeriv.linearize (base : Nat) : TreeRedlessLDQResDeriv → List LDStep
  | .axiomClause c => [.axiomClause c]
  | .ldResolve piv l r c =>
      l.linearize base ++ r.linearize (base + l.size) ++
      [.ldResolve piv (base + l.size - 1) (base + l.size + r.size - 1) c]

private theorem TreeRedlessLDQResDeriv.linearize_length (t : TreeRedlessLDQResDeriv) :
    ∀ base : Nat, (t.linearize base).length = t.size := by
  induction t with
  | axiomClause _ => intro _; rfl
  | ldResolve _ l r _ ihl ihr =>
      intro base
      simp only [TreeRedlessLDQResDeriv.linearize, TreeRedlessLDQResDeriv.size,
        List.length_append, List.length_singleton, ihl, ihr]

private theorem TreeRedlessLDQResDeriv.linearize_ne_nil (t : TreeRedlessLDQResDeriv) (base : Nat) :
    t.linearize base ≠ [] := by
  intro h
  have hlen := t.linearize_length base
  rw [h, List.length_nil] at hlen
  have := t.one_le_size
  omega

private theorem TreeRedlessLDQResDeriv.linearize_getLast (t : TreeRedlessLDQResDeriv) (base : Nat) :
    ((t.linearize base).getLast (t.linearize_ne_nil base)).clause = t.clause := by
  cases t with
  | axiomClause c => rfl
  | ldResolve piv l r c =>
      simp only [TreeRedlessLDQResDeriv.linearize, List.getLast_append_singleton,
        LDStep.clause, TreeRedlessLDQResDeriv.clause]

private theorem TreeRedlessLDQResDeriv.linearize_reductionless (t : TreeRedlessLDQResDeriv) :
    ∀ base : Nat, (t.linearize base).all LDStep.isReductionless = true := by
  induction t with
  | axiomClause _ => intro _; rfl
  | ldResolve _ l r _ ihl ihr =>
      intro base
      simp only [TreeRedlessLDQResDeriv.linearize, List.all_append, List.all_cons, List.all_nil,
        LDStep.isReductionless, ihl, ihr, Bool.and_true]

private theorem TreeRedlessLDQResDeriv.linearize_valid (Φ : PCNF) (t : TreeRedlessLDQResDeriv) :
    ∀ (prev : List LDClause),
      t.isValid Φ = true →
      ldStepsValid Φ prev (t.linearize prev.length) = true := by
  induction t with
  | axiomClause c =>
      intro prev hval
      simpa [TreeRedlessLDQResDeriv.linearize, ldStepsValid, LDStep.isValid,
        TreeRedlessLDQResDeriv.isValid] using hval
  | ldResolve piv l r c ihl ihr =>
      intro prev hval
      simp only [TreeRedlessLDQResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlv, hrv⟩, hpiv⟩, hpos⟩, hneg⟩, hallL⟩, hallR⟩, hcompat⟩, hc_eq⟩ := hval
      let ls := l.linearize prev.length
      let rs := r.linearize (prev.length + l.size)
      have hls_len : ls.length = l.size := l.linearize_length prev.length
      have hrs_len : rs.length = r.size := r.linearize_length (prev.length + l.size)
      have h1 : ldStepsValid Φ prev ls = true := ihl prev hlv
      have hlen1 : (prev ++ ls.map LDStep.clause).length = prev.length + l.size := by
        simp [hls_len]
      have h2 : ldStepsValid Φ (prev ++ ls.map LDStep.clause) rs = true := by
        have h := ihr (prev ++ ls.map LDStep.clause) hrv
        rwa [hlen1] at h
      have h12 : ldStepsValid Φ prev (ls ++ rs) = true := ldStepsValid_append h1 h2
      let prevAll := prev ++ (ls ++ rs).map LDStep.clause
      have hl_pos := l.one_le_size
      have hr_pos := r.one_le_size
      have hgetL : prevAll[prev.length + l.size - 1]? = some l.clause := by
        have hlt1 : prev.length + l.size - 1 < (prev ++ ls.map LDStep.clause).length := by
          simp [hls_len]; omega
        have hprevAll_eq : prevAll = (prev ++ ls.map LDStep.clause) ++ rs.map LDStep.clause := by
          simp [prevAll, List.map_append, List.append_assoc]
        rw [hprevAll_eq, List.getElem?_eq_getElem (by rw [List.length_append]; omega),
          List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
        have hsub : prev.length + l.size - 1 - prev.length = ls.length - 1 := by omega
        simp only [hsub, List.getElem_map]
        rw [← List.getLast_eq_getElem (l.linearize_ne_nil prev.length)]
        exact congrArg some (l.linearize_getLast prev.length)
      have hgetR : prevAll[prev.length + l.size + r.size - 1]? = some r.clause := by
        have hprevAll_eq : prevAll = (prev ++ ls.map LDStep.clause) ++ rs.map LDStep.clause := by
          simp [prevAll, List.map_append, List.append_assoc]
        have hlen_all : prevAll.length = prev.length + l.size + r.size := by
          simp [prevAll, hls_len, hrs_len, Nat.add_assoc]
        rw [hprevAll_eq, List.getElem?_eq_getElem (by rw [List.length_append, hlen1, List.length_map, hrs_len]; omega),
          List.getElem_append_right (by rw [hlen1]; omega)]
        have hsub : prev.length + l.size + r.size - 1 - (prev ++ ls.map LDStep.clause).length =
            rs.length - 1 := by rw [hlen1, hrs_len]; omega
        simp only [hsub, List.getElem_map]
        rw [← List.getLast_eq_getElem (r.linearize_ne_nil (prev.length + l.size))]
        exact congrArg some (r.linearize_getLast (prev.length + l.size))
      have hlast_val : (LDStep.ldResolve piv (prev.length + l.size - 1)
          (prev.length + l.size + r.size - 1) c).isValid Φ prevAll = true := by
        simp [LDStep.isValid, hgetL, hgetR, hpiv, hpos, hneg, hallL, hallR, hcompat, hc_eq]
      exact ldStepsValid_append h12 (by simpa [ldStepsValid, prevAll] using hlast_val)

/-- Compile any `TreeRedlessLDQResProof Φ` into a `RedlessLDQResProof Φ` preserving exact size. -/
def TreeRedlessLDQResProof.toRedless {Φ : PCNF} (π : TreeRedlessLDQResProof Φ) :
    RedlessLDQResProof Φ where
  steps := π.root.linearize 0
  nonempty := π.root.linearize_ne_nil 0
  valid := π.root.linearize_valid Φ [] π.valid
  no_univRed := π.root.linearize_reductionless 0
  concludes_pureUniv := by
    rw [π.root.linearize_getLast 0]
    exact π.concludes_pureUniv

/-- Exact step-count preservation for `TreeRedlessLDQResProof.toRedless`. -/
theorem TreeRedlessLDQResProof.toRedless_size {Φ : PCNF} (π : TreeRedlessLDQResProof Φ) :
    π.toRedless.size = π.size :=
  π.root.linearize_length 0

/-- Compile any `TreeRedlessLDQResProof Φ` into a full `LDQResProof Φ`. -/
def TreeRedlessLDQResProof.toLDQRes {Φ : PCNF} (π : TreeRedlessLDQResProof Φ) :
    LDQResProof Φ :=
  π.toRedless.toLDQRes

/-- Unconditional soundness of treelike reductionless `LD-Q-Res`. -/
theorem treeRedlessLDQRes_sound {Φ : PCNF} (π : TreeRedlessLDQResProof Φ) : evalPCNF Φ = false :=
  redlessLDQRes_sound π.toRedless

/-! ## Section 2: `[SB22-E6]` Witness, Footnote 3 Lift, `RG^F_{a,b}` Trees, `Thm. 25`, `Cor. 26/28`, & `Prop. 29` -/

/-- **`[SB22-E6]` Formal Self-Star Conflict Counterexample (`Theorem 25`, Footnote 4):**
On the 3-variable `Σ^b_3` prefix `∃ x_0 ∀ u_1 ∃ t_2`, resolving `[t_2, u_1^*]` and `[¬t_2, u_1^*]`
on existential pivot `t_2` violates `ldResolveCompat` because `levelOf P u_1 < levelOf P t_2` and
both parents carry `u_1^*` (from the SAME gadget). Thus pairwise disjointness of `U_i^*` across
distinct indices `i ≠ j` is insufficient for syntactic `LD-Q-Res`; critical-clause cones must be
disjoint (`criticalCone.Nodup`). -/
theorem sb22_e6_ldResolveCompat_self_star_witness :
    let P : Prefix := [(.exist, 0), (.univ, 1), (.exist, 2)]
    let cL : LDClause := [⟨2, .pos⟩, ⟨1, .star⟩]
    let cR : LDClause := [⟨2, .neg⟩, ⟨1, .star⟩]
    isExistVar P 2 = true ∧
    isUnivVar P 1 = true ∧
    levelOf P 1 < levelOf P 2 ∧
    ldResolveCompat P 2 cL cR = false := by
  decide

/-! ### Footnote 3: General `Q-Res → Reductionless LD-Q-Res` Compilation on `Σ^b_2` Gadgets -/

private theorem sigma2_level_exist_lt_univ (g : Sigma2Gadget) {x u : Nat}
    (hx : x ∈ g.varsX) (hu : u ∈ g.varsU) :
    levelOf g.toPCNF.qprefix x < levelOf g.toPCNF.qprefix u := by
  have hpx : x ∈ prefixVars (g.varsX.map (Quant.exist, ·)) := by
    simpa only [prefixVars, List.map_map, Function.comp_def, List.map_id'] using hx
  have hpu : u ∉ prefixVars (g.varsX.map (Quant.exist, ·)) := by
    intro hm
    have hux : u ∈ g.varsX := by
      simpa only [prefixVars, List.map_map, Function.comp_def, List.map_id'] using hm
    exact (List.nodup_append.mp g.nodup_vars).2.2 u hux u hu rfl
  change levelOf (g.varsX.map (Quant.exist, ·) ++ g.varsU.map (Quant.univ, ·)) x <
    levelOf (g.varsX.map (Quant.exist, ·) ++ g.varsU.map (Quant.univ, ·)) u
  rw [levelOf_append_left hpx, levelOf_append_right hpu]
  have hlt := levelOf_lt_length_iff_mem_vars.mpr hpx
  omega

/-- State accumulator for Footnote 3 compilation of a `Q-Res` proof of a `Σ^b_2` gadget into a
reductionless `LD-Q-Res` derivation. -/
private structure Sigma2CompileState where
  ldSteps : List LDStep
  idxMap : List Nat

private def compileSigma2Step (st : Sigma2CompileState) : QBFResStep → Sigma2CompileState
  | .axiomClause c =>
      { ldSteps := st.ldSteps ++ [.axiomClause c]
        idxMap := st.idxMap ++ [st.ldSteps.length] }
  | .univRed _ idx _ =>
      { ldSteps := st.ldSteps
        idxMap := st.idxMap ++ [st.idxMap.getD idx 0] }
  | .resolve piv iL iR _ =>
      let jL := st.idxMap.getD iL 0
      let jR := st.idxMap.getD iR 0
      let cL := (st.ldSteps.getD jL (.axiomClause [])).clause
      let cR := (st.ldSteps.getD jR (.axiomClause [])).clause
      { ldSteps := st.ldSteps ++ [.ldResolve piv jL jR (ldMergeClauses cL cR piv)]
        idxMap := st.idxMap ++ [st.ldSteps.length] }

private def compileSigma2Steps (st : Sigma2CompileState) : List QBFResStep → Sigma2CompileState
  | [] => st
  | s :: rest => compileSigma2Steps (compileSigma2Step st s) rest

private theorem compileSigma2Steps_len_le (st : Sigma2CompileState) (steps : List QBFResStep) :
    (compileSigma2Steps st steps).ldSteps.length ≤ st.ldSteps.length + steps.length ∧
    (compileSigma2Steps st steps).idxMap.length = st.idxMap.length + steps.length := by
  induction steps generalizing st with
  | nil => simp [compileSigma2Steps]
  | cons s rest ih =>
      cases s with
      | axiomClause c =>
          obtain ⟨h1, h2⟩ := ih (compileSigma2Step st (.axiomClause c))
          simp only [compileSigma2Steps, compileSigma2Step, List.length_append,
            List.length_cons, List.length_nil] at h1 h2 ⊢
          exact ⟨by omega, by omega⟩
      | univRed u idx c =>
          obtain ⟨h1, h2⟩ := ih (compileSigma2Step st (.univRed u idx c))
          simp only [compileSigma2Steps, compileSigma2Step, List.length_append,
            List.length_cons, List.length_nil] at h1 h2 ⊢
          exact ⟨by omega, by omega⟩
      | resolve piv iL iR c =>
          obtain ⟨h1, h2⟩ := ih (compileSigma2Step st (.resolve piv iL iR c))
          simp only [compileSigma2Steps, compileSigma2Step, List.length_append,
            List.length_cons, List.length_nil] at h1 h2 ⊢
          exact ⟨by omega, by omega⟩

private theorem ldResolveCompat_pair_eq_piv {P : Prefix} {piv : Nat} {x y : LDLit}
    (hveq : x.var = y.var) (hvp : x.var = piv) :
    (if x.var != y.var then true else if x.var == piv then true
      else if isExistVar P x.var then x.pol != .star && y.pol != .star && x.pol == y.pol
      else if levelOf P x.var < levelOf P piv then x.pol != .star && y.pol != .star && x.pol == y.pol
      else true) = true := by
  have h1 : (x.var != y.var) = false := by rw [hveq]; simp
  have h2 : (x.var == piv) = true := beq_iff_eq.mpr hvp
  simp [h1, h2]

private theorem ldResolveCompat_pair_qLit {P : Prefix} {piv : Nat} {q₁ q₂ : QLit}
    (hveq : q₁.var = q₂.var) (hseq : q₁.sign = q₂.sign) :
    let x := ldLitFromQLit q₁; let y := ldLitFromQLit q₂
    (if x.var != y.var then true else if x.var == piv then true
      else if isExistVar P x.var then x.pol != .star && y.pol != .star && x.pol == y.pol
      else if levelOf P x.var < levelOf P piv then x.pol != .star && y.pol != .star && x.pol == y.pol
      else true) = true := by
  intro x y
  have h1 : (x.var != y.var) = false := by
    have : x.var = y.var := hveq
    rw [this]; simp
  have hp : x.pol = y.pol := by dsimp [x, y, ldLitFromQLit]; rw [hseq]
  have hns : x.pol ≠ .star := ldLitFromQLit_ne_star q₁
  have hbody : (x.pol != .star && y.pol != .star && x.pol == y.pol) = true := by
    rw [← hp]; simp [bne_iff_ne.mpr hns]
  rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte, hbody]
  split_ifs <;> rfl

private theorem ldResolveCompat_pair_univ_ge {P : Prefix} {piv : Nat} {x y : LDLit}
    (hex : isExistVar P x.var = false) (hge : ¬(levelOf P x.var < levelOf P piv)) :
    (if x.var != y.var then true else if x.var == piv then true
      else if isExistVar P x.var then x.pol != .star && y.pol != .star && x.pol == y.pol
      else if levelOf P x.var < levelOf P piv then x.pol != .star && y.pol != .star && x.pol == y.pol
      else true) = true := by
  simp only [hex, Bool.false_eq_true, ↓reduceIte, hge]
  split_ifs <;> rfl

private theorem ldResolveCompat_pair_exist_transfer {P₁ P₂ : Prefix} {piv : Nat} {x y : LDLit}
    (h1 : (if x.var != y.var then true else if x.var == piv then true
      else if isExistVar P₁ x.var then x.pol != .star && y.pol != .star && x.pol == y.pol
      else if levelOf P₁ x.var < levelOf P₁ piv then x.pol != .star && y.pol != .star && x.pol == y.pol
      else true) = true)
    (he1 : isExistVar P₁ x.var = true) (he2 : isExistVar P₂ x.var = true) :
    (if x.var != y.var then true else if x.var == piv then true
      else if isExistVar P₂ x.var then x.pol != .star && y.pol != .star && x.pol == y.pol
      else if levelOf P₂ x.var < levelOf P₂ piv then x.pol != .star && y.pol != .star && x.pol == y.pol
      else true) = true := by
  simp only [he1, he2, ↓reduceIte] at h1 ⊢
  exact h1

private theorem compileSigma2Steps_spec (g : Sigma2Gadget) (steps : List QBFResStep) :
    ∀ (prevQ : List QClause) (st : Sigma2CompileState),
      st.idxMap.length = prevQ.length →
      ldStepsValid g.toPCNF [] st.ldSteps = true →
      st.ldSteps.all LDStep.isReductionless = true →
      (∀ s ∈ st.ldSteps, (s.clause.map LDLit.var).Nodup ∧
        ldExistWellFormed g.toPCNF.qprefix s.clause = true ∧
        ∀ l ∈ s.clause, l.var ∈ prefixVars g.toPCNF.qprefix) →
      (∀ (i : Nat) (hi : i < prevQ.length),
        isNonTaut (prevQ[i]'hi) = true ∧
        ∃ hj : st.idxMap.getD i 0 < st.ldSteps.length,
          ∀ l : LDLit, isExistVar g.toPCNF.qprefix l.var = true →
            (l ∈ (st.ldSteps[st.idxMap.getD i 0]'hj).clause ↔
              l ∈ ldClauseFromQClause (prevQ[i]'hi))) →
      qbfStepsValid false g.toPCNF prevQ steps = true →
      let res := compileSigma2Steps st steps
      let allQ := prevQ ++ steps.map QBFResStep.clause
      res.idxMap.length = allQ.length ∧
      ldStepsValid g.toPCNF [] res.ldSteps = true ∧
      res.ldSteps.all LDStep.isReductionless = true ∧
      (∀ s ∈ res.ldSteps, (s.clause.map LDLit.var).Nodup ∧
        ldExistWellFormed g.toPCNF.qprefix s.clause = true ∧
        ∀ l ∈ s.clause, l.var ∈ prefixVars g.toPCNF.qprefix) ∧
      (∀ (i : Nat) (hi : i < allQ.length),
        isNonTaut (allQ[i]'hi) = true ∧
        ∃ hj : res.idxMap.getD i 0 < res.ldSteps.length,
          ∀ l : LDLit, isExistVar g.toPCNF.qprefix l.var = true →
            (l ∈ (res.ldSteps[res.idxMap.getD i 0]'hj).clause ↔
              l ∈ ldClauseFromQClause (allQ[i]'hi))) := by
  induction steps with
  | nil =>
      intro prevQ st hlen hval hred hwf hinv _
      simp only [compileSigma2Steps, List.map_nil, List.append_nil]
      exact ⟨hlen, hval, hred, hwf, hinv⟩
  | cons s rest ih =>
      intro prevQ st hlen hval hred hwf hinv hqval
      simp only [qbfStepsValid, Bool.and_eq_true] at hqval
      obtain ⟨hs_val, hrest_val⟩ := hqval
      let st' := compileSigma2Step st s
      let prevQ' := prevQ ++ [s.clause]
      have hgetD_append_lt : ∀ (xs : List Nat) (a i : Nat), i < xs.length →
          (xs ++ [a]).getD i 0 = xs.getD i 0 := by
        intro xs a i hi
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hgetD_append_eq : ∀ (xs : List Nat) (a : Nat),
          (xs ++ [a]).getD xs.length 0 = a := by
        intro xs a
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hstep : st'.idxMap.length = prevQ'.length ∧
          ldStepsValid g.toPCNF [] st'.ldSteps = true ∧
          st'.ldSteps.all LDStep.isReductionless = true ∧
          (∀ x ∈ st'.ldSteps, (x.clause.map LDLit.var).Nodup ∧
            ldExistWellFormed g.toPCNF.qprefix x.clause = true ∧
            ∀ l ∈ x.clause, l.var ∈ prefixVars g.toPCNF.qprefix) ∧
          (∀ (i : Nat) (hi : i < prevQ'.length),
            isNonTaut (prevQ'[i]'hi) = true ∧
            ∃ hj : st'.idxMap.getD i 0 < st'.ldSteps.length,
              ∀ l : LDLit, isExistVar g.toPCNF.qprefix l.var = true →
                (l ∈ (st'.ldSteps[st'.idxMap.getD i 0]'hj).clause ↔
                  l ∈ ldClauseFromQClause (prevQ'[i]'hi))) := by
        cases s with
        | axiomClause c =>
            simp only [QBFResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            obtain ⟨hmem, hnt⟩ := hs_val
            have hs_ld : (LDStep.axiomClause c).isValid g.toPCNF (st.ldSteps.map LDStep.clause) = true := by
              simp [LDStep.isValid, hmem, hnt]
            have hwf_new := ldStep_preserves_wf
              (fun cl hcl => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcl; exact hwf x hx) hs_ld
            refine ⟨by simp [st', prevQ', compileSigma2Step, hlen],
              ldStepsValid_append hval (by simpa [ldStepsValid] using hs_ld),
              by simp [st', compileSigma2Step, hred, LDStep.isReductionless],
              fun x hx => by
                rcases List.mem_append.mp hx with h1 | h2
                · exact hwf x h1
                · obtain rfl := List.mem_singleton.mp h2; exact hwf_new,
              fun i hi => ?_⟩
            by_cases hilt : i < prevQ.length
            · obtain ⟨hnt_i, hj_i, hiff_i⟩ := hinv i hilt
              have hmap_i : st'.idxMap.getD i 0 = st.idxMap.getD i 0 :=
                hgetD_append_lt st.idxMap st.ldSteps.length i (by omega)
              have hj' : st'.idxMap.getD i 0 < st'.ldSteps.length := by
                rw [hmap_i]; dsimp only [st', compileSigma2Step]
                rw [List.length_append, List.length_singleton]; omega
              refine ⟨by simpa [prevQ', List.getElem_append_left hilt] using hnt_i, hj', fun l hl => ?_⟩
              simp only [prevQ', List.getElem_append_left hilt]
              have hcl_eq : (st'.ldSteps[st'.idxMap.getD i 0]'hj').clause =
                  (st.ldSteps[st.idxMap.getD i 0]'hj_i).clause := by
                have hlt' : st'.idxMap.getD i 0 < st.ldSteps.length := hmap_i ▸ hj_i
                have hst_eq : st'.ldSteps = st.ldSteps ++ [LDStep.axiomClause c] := rfl
                have hge : st'.ldSteps[st'.idxMap.getD i 0]'hj' =
                    GetElem.getElem (st.ldSteps ++ [LDStep.axiomClause c])
                      (st'.idxMap.getD i 0) (hst_eq ▸ hj') := by cases hst_eq; rfl
                rw [hge, List.getElem_append_left hlt']
                congr 1; simp only [hmap_i]
              rw [hcl_eq]; exact hiff_i l hl
            · have hieq : i = prevQ.length := by
                simp only [prevQ', List.length_append, List.length_singleton] at hi; omega
              subst hieq
              have hmap_i : st'.idxMap.getD prevQ.length 0 = st.ldSteps.length := by
                dsimp only [st', compileSigma2Step]; rw [← hlen]; exact hgetD_append_eq _ _
              have hj' : st'.idxMap.getD prevQ.length 0 < st'.ldSteps.length := by
                rw [hmap_i]; dsimp only [st', compileSigma2Step]
                rw [List.length_append, List.length_singleton]; omega
              refine ⟨by simpa [prevQ', QBFResStep.clause] using hnt, hj', fun l _ => ?_⟩
              have hcl_eq : (st'.ldSteps[st'.idxMap.getD prevQ.length 0]'hj').clause =
                  normLDClause (ldClauseFromQClause c) := by
                have hst_eq : st'.ldSteps = st.ldSteps ++ [LDStep.axiomClause c] := rfl
                have hge : st'.ldSteps[st'.idxMap.getD prevQ.length 0]'hj' =
                    GetElem.getElem (st.ldSteps ++ [LDStep.axiomClause c])
                      (st'.idxMap.getD prevQ.length 0) (hst_eq ▸ hj') := by cases hst_eq; rfl
                rw [hge]
                simp only [hmap_i, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem_singleton, LDStep.clause]
              rw [hcl_eq]
              simpa [prevQ', QBFResStep.clause] using mem_normLDClause_of_nonTaut hnt l
        | univRed u idx c =>
            dsimp only [QBFResStep.isValid] at hs_val
            cases hq : prevQ[idx]? with
            | none => rw [hq] at hs_val; cases hs_val
            | some c₀ =>
                have hidx : idx < prevQ.length := (List.getElem?_eq_some_iff.mp hq).1
                have hc₀_eq : prevQ[idx]'hidx = c₀ := (List.getElem?_eq_some_iff.mp hq).2
                rw [hq] at hs_val
                simp only [Bool.and_eq_true] at hs_val
                obtain ⟨⟨⟨⟨hu, _⟩, hsub1⟩, hsub2⟩, hnt⟩ := hs_val
                obtain ⟨_, hj0, hiff0⟩ := hinv idx hidx
                refine ⟨by simp [st', prevQ', compileSigma2Step, hlen], hval, hred, hwf, fun i hi => ?_⟩
                by_cases hilt : i < prevQ.length
                · obtain ⟨hnt_i, hj_i, hiff_i⟩ := hinv i hilt
                  have hmap_i : st'.idxMap.getD i 0 = st.idxMap.getD i 0 :=
                    hgetD_append_lt st.idxMap (st.idxMap.getD idx 0) i (by omega)
                  have hj' : st'.idxMap.getD i 0 < st'.ldSteps.length := by
                    rw [hmap_i]; exact hj_i
                  refine ⟨by simpa [prevQ', List.getElem_append_left hilt] using hnt_i, hj', fun l hl => ?_⟩
                  simp only [prevQ', List.getElem_append_left hilt]
                  have hcl_eq : (st'.ldSteps[st'.idxMap.getD i 0]'hj').clause =
                      (st.ldSteps[st.idxMap.getD i 0]'hj_i).clause := by
                    change (st.ldSteps[st'.idxMap.getD i 0]'hj').clause = _
                    congr 1; simp only [hmap_i]
                  rw [hcl_eq]; exact hiff_i l hl
                · have hieq : i = prevQ.length := by
                    simp only [prevQ', List.length_append, List.length_singleton] at hi; omega
                  subst hieq
                  have hmap_i : st'.idxMap.getD prevQ.length 0 = st.idxMap.getD idx 0 := by
                    dsimp only [st', compileSigma2Step]; rw [← hlen]; exact hgetD_append_eq _ _
                  have hj' : st'.idxMap.getD prevQ.length 0 < st'.ldSteps.length := by
                    rw [hmap_i]; exact hj0
                  refine ⟨by simpa [prevQ', QBFResStep.clause] using hnt, hj', fun l hl => ?_⟩
                  have hcl_eq : (st'.ldSteps[st'.idxMap.getD prevQ.length 0]'hj').clause =
                      (st.ldSteps[st.idxMap.getD idx 0]'hj0).clause := by
                    change (st.ldSteps[st'.idxMap.getD prevQ.length 0]'hj').clause = _
                    congr 1; simp only [hmap_i]
                  rw [hcl_eq, hiff0 l hl, hc₀_eq]
                  simp only [prevQ', List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem_singleton, QBFResStep.clause]
                  have hne_u : l.var ≠ u := by
                    intro heq
                    rw [heq, isExistVar_false_of_isUnivVar (by simpa [isUnivVar] using hu)] at hl
                    cases hl
                  constructor
                  · intro hm
                    obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hm
                    have h1 := (List.all_eq_true.mp hsub1) ql hql
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
                    rcases h1 with hvu | hqc
                    · exact False.elim (hne_u hvu)
                    · exact List.mem_map_of_mem hqc
                  · intro hm
                    obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hm
                    have h2 := (List.all_eq_true.mp hsub2) ql hql
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                    exact List.mem_map_of_mem h2.1
        | resolve piv iL iR c =>
            dsimp only [QBFResStep.isValid] at hs_val
            cases hqL : prevQ[iL]? with
            | none => rw [hqL] at hs_val; cases hs_val
            | some cLQ =>
                cases hqR : prevQ[iR]? with
                | none => rw [hqL, hqR] at hs_val; cases hs_val
                | some cRQ =>
                    have hiL : iL < prevQ.length := (List.getElem?_eq_some_iff.mp hqL).1
                    have hiR : iR < prevQ.length := (List.getElem?_eq_some_iff.mp hqR).1
                    have hcL_eq : prevQ[iL]'hiL = cLQ := (List.getElem?_eq_some_iff.mp hqL).2
                    have hcR_eq : prevQ[iR]'hiR = cRQ := (List.getElem?_eq_some_iff.mp hqR).2
                    rw [hqL, hqR] at hs_val
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_val
                    obtain ⟨⟨⟨⟨⟨⟨hpiv, hpL⟩, hpR⟩, hsubL⟩, hsubR⟩, hsubC⟩, hnt⟩ := hs_val
                    obtain ⟨hntL, hjL, hiffL⟩ := hinv iL hiL
                    obtain ⟨hntR, hjR, hiffR⟩ := hinv iR hiR
                    rw [hcL_eq] at hntL hiffL
                    rw [hcR_eq] at hntR hiffR
                    let jL := st.idxMap.getD iL 0
                    let jR := st.idxMap.getD iR 0
                    let cLD_L := (st.ldSteps[jL]'hjL).clause
                    let cLD_R := (st.ldSteps[jR]'hjR).clause
                    have hiffL' : ∀ l : LDLit, isExistVar g.toPCNF.qprefix l.var = true →
                        (l ∈ cLD_L ↔ l ∈ ldClauseFromQClause cLQ) := hiffL
                    have hiffR' : ∀ l : LDLit, isExistVar g.toPCNF.qprefix l.var = true →
                        (l ∈ cLD_R ↔ l ∈ ldClauseFromQClause cRQ) := hiffR
                    have hcL_d : (st.ldSteps.getD jL (.axiomClause [])).clause = cLD_L := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
                    have hcR_d : (st.ldSteps.getD jR (.axiomClause [])).clause = cLD_R := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, Option.getD_some]
                    have hpivE : isExistVar g.toPCNF.qprefix piv = true := by
                      simpa [isExistVar] using hpiv
                    have hpivX : piv ∈ g.varsX := by
                      have hq := beq_iff_eq.mp hpiv
                      have hmem := mem_vars_of_quantOf_eq_some hq
                      change piv ∈ prefixVars (g.varsX.map (Quant.exist, ·) ++ g.varsU.map (Quant.univ, ·)) at hmem
                      have hmap : prefixVars (g.varsX.map (Quant.exist, ·) ++ g.varsU.map (Quant.univ, ·)) =
                          g.varsX ++ g.varsU := by
                        simp only [prefixVars, List.map_append, List.map_map]
                        congr 1 <;> exact List.map_id'' (fun _ => rfl) _
                      rw [hmap] at hmem
                      rcases List.mem_append.mp hmem with hx | hu
                      · exact hx
                      · exfalso
                        have hqu := (g.quantOf_vars.2 piv hu).2
                        rw [hqu] at hq; cases hq
                    have hwfL := hwf (st.ldSteps[jL]'hjL) (List.getElem_mem hjL)
                    have hwfR := hwf (st.ldSteps[jR]'hjR) (List.getElem_mem hjR)
                    have hposL : (⟨piv, .pos⟩ : LDLit) ∈ cLD_L :=
                      (hiffL' ⟨piv, .pos⟩ hpivE).mpr (List.mem_map.mpr ⟨⟨piv, true⟩, hpL, rfl⟩)
                    have hnegR : (⟨piv, .neg⟩ : LDLit) ∈ cLD_R :=
                      (hiffR' ⟨piv, .neg⟩ hpivE).mpr (List.mem_map.mpr ⟨⟨piv, false⟩, hpR, rfl⟩)
                    have hallL : cLD_L.all (fun l => l.var != piv || l.pol == .pos) = true := by
                      rw [List.all_eq_true]; intro l hl
                      by_cases hv : l.var = piv
                      · have heq := eq_of_mem_ld_nodup hwfL.1 hl hposL hv
                        simp [heq]
                      · simp [bne_iff_ne.mpr hv]
                    have hallR : cLD_R.all (fun l => l.var != piv || l.pol == .neg) = true := by
                      rw [List.all_eq_true]; intro l hl
                      by_cases hv : l.var = piv
                      · have heq := eq_of_mem_ld_nodup hwfR.1 hl hnegR hv
                        simp [heq]
                      · simp [bne_iff_ne.mpr hv]
                    have hcompat : ldResolveCompat g.toPCNF.qprefix piv cLD_L cLD_R = true := by
                      rw [ldResolveCompat, Bool.and_eq_true, Bool.and_eq_true]
                      refine ⟨⟨?_, hwfL.2.1⟩, hwfR.2.1⟩
                      rw [List.all_eq_true]; intro l hl
                      rw [List.all_eq_true]; intro l' hl'
                      by_cases hveq : l.var = l'.var
                      · by_cases hvp : l.var = piv
                        · exact ldResolveCompat_pair_eq_piv hveq hvp
                        · by_cases hex : isExistVar g.toPCNF.qprefix l.var = true
                          · have hlQ := (hiffL' l hex).mp hl
                            have hl'Q := (hiffR' l' (hveq ▸ hex)).mp hl'
                            obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hlQ
                            obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp hl'Q
                            have hq₁c : q₁ ∈ c := by
                              have h1 := (List.all_eq_true.mp hsubL) q₁ hq₁
                              simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
                              exact h1.resolve_left (fun heq => hvp (congrArg QLit.var heq))
                            have hq₂c : q₂ ∈ c := by
                              have h2 := (List.all_eq_true.mp hsubR) q₂ hq₂
                              simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
                              exact h2.resolve_left (fun heq => hvp (hveq.trans (congrArg QLit.var heq)))
                            have hseq := eq_sign_of_nonTaut hnt hq₁c hq₂c hveq
                            exact ldResolveCompat_pair_qLit hveq hseq
                          · have hlU : l.var ∈ g.varsU := by
                              have hm := hwfL.2.2 l hl
                              have hmap : prefixVars g.toPCNF.qprefix = g.varsX ++ g.varsU := by
                                simp only [Sigma2Gadget.toPCNF, sigma2Prefix, prefixVars,
                                  List.map_append, List.map_map]
                                congr 1 <;> exact List.map_id'' (fun _ => rfl) _
                              rw [hmap] at hm
                              rcases List.mem_append.mp hm with hx | hu
                              · exfalso
                                have hqx := (g.quantOf_vars.1 l.var hx).2
                                exact hex (by simp [isExistVar, hqx])
                              · exact hu
                            have hlt_false : ¬(levelOf g.toPCNF.qprefix l.var < levelOf g.toPCNF.qprefix piv) := by
                              have := sigma2_level_exist_lt_univ g hpivX hlU; omega
                            exact ldResolveCompat_pair_univ_ge (Bool.eq_false_of_ne_true hex) hlt_false
                      · simp [bne_iff_ne.mpr hveq]
                    let prevCl := st.ldSteps.map LDStep.clause
                    have hgL : prevCl[jL]? = some cLD_L := by
                      dsimp only [prevCl]
                      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hjL), List.getElem_map]
                    have hgR : prevCl[jR]? = some cLD_R := by
                      dsimp only [prevCl]
                      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hjR), List.getElem_map]
                    have hs_ld : (LDStep.ldResolve piv jL jR (ldMergeClauses cLD_L cLD_R piv)).isValid
                        g.toPCNF prevCl = true := by
                      simp [LDStep.isValid, hgL, hgR, hpivE, hposL, hnegR, hallL, hallR, hcompat]
                    have hwf_new := ldStep_preserves_wf
                      (fun cl hcl => by
                        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcl; exact hwf x hx) hs_ld
                    have hex_iff : ∀ l : LDLit, isExistVar g.toPCNF.qprefix l.var = true →
                        (l ∈ ldMergeClauses cLD_L cLD_R piv ↔ l ∈ ldClauseFromQClause c) := by
                      intro l hlE
                      have hvar_eq : ∀ x : LDLit, x.var = l.var →
                          (x ∈ cLD_L.filter (·.var != piv) ++ cLD_R.filter (·.var != piv) ↔
                            x ∈ ldClauseFromQClause c) := by
                        intro x hxv
                        have hxE : isExistVar g.toPCNF.qprefix x.var = true := hxv ▸ hlE
                        simp only [List.mem_append, List.mem_filter]
                        rw [hiffL' x hxE, hiffR' x hxE]
                        constructor
                        · rintro (⟨h1, hne⟩ | ⟨h2, hne⟩)
                          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
                            have hc' := (List.all_eq_true.mp hsubL) q hq
                            simp only [Bool.or_eq_true, decide_eq_true_eq] at hc'
                            exact List.mem_map_of_mem
                              (hc'.resolve_left (fun heq => (bne_iff_ne.mp hne) (congrArg QLit.var heq)))
                          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
                            have hc' := (List.all_eq_true.mp hsubR) q hq
                            simp only [Bool.or_eq_true, decide_eq_true_eq] at hc'
                            exact List.mem_map_of_mem
                              (hc'.resolve_left (fun heq => (bne_iff_ne.mp hne) (congrArg QLit.var heq)))
                        · intro h1
                          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
                          have hc' := (List.all_eq_true.mp hsubC) q hq
                          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc'
                          rcases hc' with ⟨hqL', hqne⟩ | ⟨hqR', hqne⟩
                          · have hvne : q.var ≠ piv := fun hveq => by
                              have hs := eq_sign_of_nonTaut hntL hqL' hpL hveq
                              exact hqne (by cases q; dsimp at hveq hs; subst hveq hs; rfl)
                            exact Or.inl ⟨List.mem_map_of_mem hqL', bne_iff_ne.mpr hvne⟩
                          · have hvne : q.var ≠ piv := fun hveq => by
                              have hs := eq_sign_of_nonTaut hntR hqR' hpR hveq
                              exact hqne (by cases q; dsimp at hveq hs; subst hveq hs; rfl)
                            exact Or.inr ⟨List.mem_map_of_mem hqR', bne_iff_ne.mpr hvne⟩
                      rw [ldMergeClauses, mem_normLDClause_iff_of_var_equiv hvar_eq l rfl,
                        mem_normLDClause_of_nonTaut hnt l]
                    have hst'_steps : st'.ldSteps =
                        st.ldSteps ++ [.ldResolve piv jL jR (ldMergeClauses cLD_L cLD_R piv)] := by
                      dsimp only [st', compileSigma2Step]
                      rw [hcL_d, hcR_d]
                    refine ⟨by simp [st', prevQ', compileSigma2Step, hlen],
                      by rw [hst'_steps]; exact ldStepsValid_append hval (by simpa [ldStepsValid] using hs_ld),
                      by rw [hst'_steps]; simp [hred, LDStep.isReductionless],
                      fun x hx => by
                        rw [hst'_steps] at hx
                        rcases List.mem_append.mp hx with h1 | h2
                        · exact hwf x h1
                        · obtain rfl := List.mem_singleton.mp h2; exact hwf_new,
                      fun i hi => ?_⟩
                    by_cases hilt : i < prevQ.length
                    · obtain ⟨hnt_i, hj_i, hiff_i⟩ := hinv i hilt
                      have hmap_i : st'.idxMap.getD i 0 = st.idxMap.getD i 0 :=
                        hgetD_append_lt st.idxMap st.ldSteps.length i (by omega)
                      have hj' : st'.idxMap.getD i 0 < st'.ldSteps.length := by
                        rw [hst'_steps, List.length_append, List.length_singleton, hmap_i]; omega
                      refine ⟨by simpa [prevQ', List.getElem_append_left hilt] using hnt_i, hj', fun l hl => ?_⟩
                      simp only [prevQ', List.getElem_append_left hilt]
                      have hcl_eq : (st'.ldSteps[st'.idxMap.getD i 0]'hj').clause =
                          (st.ldSteps[st.idxMap.getD i 0]'hj_i).clause := by
                        have hlt' : st'.idxMap.getD i 0 < st.ldSteps.length := hmap_i ▸ hj_i
                        have hcast : ∀ (xs ys : List LDStep) (he : xs = ys) (k : Nat) (hk : k < xs.length),
                            xs[k]'hk = ys[k]'(he ▸ hk) := fun _ _ he _ _ => by cases he; rfl
                        rw [hcast _ _ hst'_steps _ hj', List.getElem_append_left hlt']
                        congr 1; simp only [hmap_i]
                      rw [hcl_eq]; exact hiff_i l hl
                    · have hieq : i = prevQ.length := by
                        simp only [prevQ', List.length_append, List.length_singleton] at hi; omega
                      subst hieq
                      have hmap_i : st'.idxMap.getD prevQ.length 0 = st.ldSteps.length := by
                        dsimp only [st', compileSigma2Step]; rw [← hlen]; exact hgetD_append_eq _ _
                      have hj' : st'.idxMap.getD prevQ.length 0 < st'.ldSteps.length := by
                        rw [hst'_steps, List.length_append, List.length_singleton, hmap_i]; omega
                      refine ⟨by simpa [prevQ', QBFResStep.clause] using hnt, hj', fun l hl => ?_⟩
                      have hcl_eq : (st'.ldSteps[st'.idxMap.getD prevQ.length 0]'hj').clause =
                          ldMergeClauses cLD_L cLD_R piv := by
                        have hcast : ∀ (xs ys : List LDStep) (he : xs = ys) (k : Nat) (hk : k < xs.length),
                            xs[k]'hk = ys[k]'(he ▸ hk) := fun _ _ he _ _ => by cases he; rfl
                        rw [hcast _ _ hst'_steps _ hj']
                        simp only [hmap_i, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                          List.getElem_singleton, LDStep.clause]
                      rw [hcl_eq]
                      simpa [prevQ', QBFResStep.clause] using hex_iff l hl
      obtain ⟨hlen', hval', hred', hwf', hinv'⟩ := hstep
      have hih := ih prevQ' st' hlen' hval' hred' hwf' hinv' hrest_val
      simpa only [compileSigma2Steps, prevQ', List.map_cons, List.append_assoc, List.singleton_append]
        using hih

/-- **SB '22 Footnote 3 (`Σ^b_2` `Q-Res → Reductionless LD-Q-Res`):**
Every `QResProof g.toPCNF` of a `Sigma2Gadget` `g` compiles without blowup (`size ≤ π.size`) into
a `RedlessLDQResProof g.toPCNF` by dropping `.univRed` steps and deferring universal merges. -/
def sigma2_qRes_to_redlessLDQRes {g : Sigma2Gadget} (π : QResProof g.toPCNF) :
    RedlessLDQResProof g.toPCNF :=
  let res := compileSigma2Steps ⟨[], []⟩ π.steps
  have hspec := compileSigma2Steps_spec g π.steps [] ⟨[], []⟩ rfl rfl rfl
    (fun _ h => by cases h) (fun _ hi => by cases hi) π.valid
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < (π.steps.map QBFResStep.clause).length := by
    rw [List.length_map]; omega
  have hlast_inv := hspec.2.2.2.2 (π.steps.length - 1) (by simpa using hlast_lt)
  let jLast := res.idxMap.getD (π.steps.length - 1) 0
  have hjLast_lt : jLast < res.ldSteps.length := hlast_inv.2.choose
  have hjLast_iff := hlast_inv.2.choose_spec
  let cut := res.ldSteps.take (jLast + 1)
  have hcut_len : cut.length = jLast + 1 := by
    simp only [cut, List.length_take]; omega
  have hcut_ne : cut ≠ [] := by
    intro h; rw [h, List.length_nil] at hcut_len; omega
  have hcut_last : cut.getLast hcut_ne = res.ldSteps[jLast]'hjLast_lt := by
    rw [List.getLast_eq_getElem]
    simp only [cut, hcut_len, Nat.add_sub_cancel, List.getElem_take]
  { steps := cut
    nonempty := hcut_ne
    valid := ldStepsValid_take hspec.2.1 (jLast + 1)
    no_univRed := by
      rw [List.all_eq_true]
      intro s hs
      exact (List.all_eq_true.mp hspec.2.2.1) s (List.mem_of_mem_take hs)
    concludes_pureUniv := by
      rw [hcut_last, ldClausePureUniv, List.all_eq_true]
      intro l hl
      have hwf_last := hspec.2.2.2.1 (res.ldSteps[jLast]'hjLast_lt) (List.getElem_mem hjLast_lt)
      have hv_in := hwf_last.2.2 l hl
      have hmap : prefixVars g.toPCNF.qprefix = g.varsX ++ g.varsU := by
        simp only [Sigma2Gadget.toPCNF, sigma2Prefix, prefixVars, List.map_append, List.map_map]
        congr 1 <;> exact List.map_id'' (fun _ => rfl) _
      rw [hmap] at hv_in
      rcases List.mem_append.mp hv_in with hx | hu
      · exfalso
        have hex : isExistVar g.toPCNF.qprefix l.var = true := by
          simp [isExistVar, (g.quantOf_vars.1 l.var hx).2]
        have hm := (hjLast_iff l hex).mp hl
        have hnil : GetElem.getElem (π.steps.map QBFResStep.clause) (π.steps.length - 1) hlast_lt = [] := by
          rw [List.getElem_map, ← List.getLast_eq_getElem π.nonempty, π.last_nil]
        simp only [List.nil_append] at hm
        rw [hnil] at hm
        cases hm
      · simp [isUnivVar, (g.quantOf_vars.2 l.var hu).2] }

/-- Size bound for Footnote 3 compilation: `(sigma2_qRes_to_redlessLDQRes π).size ≤ π.size`. -/
theorem sigma2_qRes_to_redlessLDQRes_size_le {g : Sigma2Gadget} (π : QResProof g.toPCNF) :
    (sigma2_qRes_to_redlessLDQRes π).size ≤ π.size := by
  dsimp only [sigma2_qRes_to_redlessLDQRes, RedlessLDQResProof.size, QResProof.size]
  have h2 := (compileSigma2Steps_len_le ⟨[], []⟩ π.steps).1
  simp only [List.length_nil, Nat.zero_add] at h2
  rw [List.length_take]
  exact Nat.le_trans (Nat.min_le_right _ _) h2

/-! ### Explicit Treelike Reductionless `LD-Q-Res` Proofs of `rgGadget a b F hnc` & Renaming -/

/-- Recursively build a balanced binary treelike reductionless `LD-Q-Res` derivation resolving out
variables `k, k+1, ..., a-1` of `rgGadget a b F hnc` given fixed prefix bits `pref` of length `k`. -/
def rgGadgetTreeAux (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool)) :
    Nat → List Bool → TreeRedlessLDQResDeriv
  | 0, pref =>
      .axiomClause (rgClause a b pref (finBoolToList b (F (listToFinBool a pref))))
  | rem + 1, pref =>
      let tL := rgGadgetTreeAux a b F rem (pref ++ [false])
      let tR := rgGadgetTreeAux a b F rem (pref ++ [true])
      .ldResolve pref.length tL tR (ldMergeClauses tL.clause tR.clause pref.length)

private theorem rgGadgetTreeAux_size (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool)) :
    ∀ (rem : Nat) (pref : List Bool),
      (rgGadgetTreeAux a b F rem pref).size = 2 ^ (rem + 1) - 1 := by
  intro rem
  induction rem with
  | zero => intro _; rfl
  | succ rem ih =>
      intro pref
      simp only [rgGadgetTreeAux, TreeRedlessLDQResDeriv.size, ih]
      have hpos : 1 ≤ 2 ^ (rem + 1) := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

private theorem rgGadgetTreeAux_spec (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool))
    (hnc : ∃ x₀ x₁ : Fin a → Bool, F x₀ ≠ F x₁) :
    ∀ (rem : Nat) (pref : List Bool),
      pref.length + rem = a →
      let t := rgGadgetTreeAux a b F rem pref
      let g := rgGadget a b F hnc
      t.isValid g.toPCNF = true ∧
      (t.clause.map LDLit.var).Nodup ∧
      (∀ l ∈ t.clause, l.var < a + b) ∧
      (∀ l : LDLit, l.var < a →
        (l ∈ t.clause ↔ ∃ h : l.var < pref.length,
          l.pol = if !(pref[l.var]'h) then .pos else .neg)) := by
  intro rem
  induction rem with
  | zero =>
      intro pref hlen
      have hpa : pref.length = a := by omega
      let g := rgGadget a b F hnc
      let cl := rgClause a b pref (finBoolToList b (F (listToFinBool a pref)))
      have hmem : cl ∈ g.matrix :=
        List.mem_map_of_mem ((mem_wordsOfLen_iff a pref).mpr hpa)
      have hnt : isNonTaut cl = true := g.nonTaut_matrix cl hmem
      have hval : (TreeRedlessLDQResDeriv.axiomClause cl).isValid g.toPCNF = true := by
        simp [TreeRedlessLDQResDeriv.isValid, Sigma2Gadget.toPCNF, hmem, hnt]
      refine ⟨hval, (normLDClause_spec _).1, fun l hl => ?_, fun l hlt => ?_⟩
      · have hm := (mem_normLDClause_of_nonTaut hnt l).mp hl
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        rcases List.mem_append.mp (g.wf_matrix cl hmem q hq) with hx | hu
        · have := List.mem_range.mp hx; dsimp [ldLitFromQLit]; omega
        · obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hu
          have := List.mem_range.mp hj; dsimp [ldLitFromQLit]; omega
      · change l ∈ normLDClause (ldClauseFromQClause cl) ↔ _
        rw [mem_normLDClause_of_nonTaut hnt l]
        constructor
        · intro hm
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
          dsimp only [cl, rgClause] at hq
          rcases List.mem_append.mp hq with h1 | h2
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
            have hilt : i < a := List.mem_range.mp hi
            have hip : i < pref.length := by omega
            refine ⟨hip, ?_⟩
            simp [ldLitFromQLit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hip]
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h2
            dsimp [ldLitFromQLit] at hlt; omega
        · rintro ⟨hpl, hpol⟩
          have hmem_q : (⟨l.var, !(pref[l.var]'hpl)⟩ : QLit) ∈ cl := by
            apply List.mem_append_left
            refine List.mem_map.mpr ⟨l.var, List.mem_range.mpr hlt, ?_⟩
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpl]
          refine List.mem_map.mpr ⟨⟨l.var, !(pref[l.var]'hpl)⟩, hmem_q, ?_⟩
          cases l; dsimp [ldLitFromQLit] at hpol ⊢; rw [hpol]
  | succ rem ih =>
      intro pref hlen
      let g := rgGadget a b F hnc
      let k := pref.length
      have hk_lt : k < a := by omega
      have hlenL : (pref ++ [false]).length + rem = a := by simp; omega
      have hlenR : (pref ++ [true]).length + rem = a := by simp; omega
      obtain ⟨hvalL, hndL, hltL, hiffL⟩ := ih (pref ++ [false]) hlenL
      obtain ⟨hvalR, hndR, hltR, hiffR⟩ := ih (pref ++ [true]) hlenR
      let tL := rgGadgetTreeAux a b F rem (pref ++ [false])
      let tR := rgGadgetTreeAux a b F rem (pref ++ [true])
      have hk_ex : isExistVar g.toPCNF.qprefix k = true := by
        simp [isExistVar, (g.quantOf_vars.1 k (List.mem_range.mpr hk_lt)).2]
      have hposL : (⟨k, .pos⟩ : LDLit) ∈ tL.clause :=
        (hiffL ⟨k, .pos⟩ hk_lt).mpr ⟨by simp [k], by simp [k]⟩
      have hnegR : (⟨k, .neg⟩ : LDLit) ∈ tR.clause :=
        (hiffR ⟨k, .neg⟩ hk_lt).mpr ⟨by simp [k], by simp [k]⟩
      have hallL : tL.clause.all (fun x => x.var != k || x.pol == .pos) = true := by
        rw [List.all_eq_true]; intro x hx
        by_cases hv : x.var = k
        · simp [eq_of_mem_ld_nodup hndL hx hposL hv]
        · simp [bne_iff_ne.mpr hv]
      have hallR : tR.clause.all (fun x => x.var != k || x.pol == .neg) = true := by
        rw [List.all_eq_true]; intro x hx
        by_cases hv : x.var = k
        · simp [eq_of_mem_ld_nodup hndR hx hnegR hv]
        · simp [bne_iff_ne.mpr hv]
      have hwf_ex : ∀ (d : LDClause), (d.map LDLit.var).Nodup →
          (∀ x ∈ d, x.var < a → x.pol ≠ .star) → ldExistWellFormed g.toPCNF.qprefix d = true := by
        intro d hnd hns
        rw [ldExistWellFormed, List.all_eq_true]; intro x hx
        by_cases hex : isExistVar g.toPCNF.qprefix x.var = true
        · have hx_lt : x.var < a := by
            have hq := beq_iff_eq.mp hex
            have hmem := mem_vars_of_quantOf_eq_some hq
            have hmap : prefixVars g.toPCNF.qprefix = g.varsX ++ g.varsU := by
              simp only [Sigma2Gadget.toPCNF, sigma2Prefix, prefixVars, List.map_append, List.map_map]
              congr 1 <;> exact List.map_id'' (fun _ => rfl) _
            rw [hmap] at hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact List.mem_range.mp h1
            · exfalso; have := (g.quantOf_vars.2 x.var h2).2; rw [this] at hq; cases hq
          simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne]
          refine ⟨hns x hx hx_lt, List.all_eq_true.mpr fun y hy => ?_⟩
          by_cases hv : y.var = x.var
          · simp [eq_of_mem_ld_nodup hnd hy hx hv]
          · simp [bne_iff_ne.mpr hv]
        · simp [Bool.eq_false_of_ne_true hex]
      have hnsL : ∀ x ∈ tL.clause, x.var < a → x.pol ≠ .star := fun x hx hlt => by
        obtain ⟨h1, h2⟩ := (hiffL x hlt).mp hx
        rw [h2]; let pL := pref ++ [false]; cases pL[x.var]'h1 <;> decide
      have hnsR : ∀ x ∈ tR.clause, x.var < a → x.pol ≠ .star := fun x hx hlt => by
        obtain ⟨h1, h2⟩ := (hiffR x hlt).mp hx
        rw [h2]; let pR := pref ++ [true]; cases pR[x.var]'h1 <;> decide
      have hcompat : ldResolveCompat g.toPCNF.qprefix k tL.clause tR.clause = true := by
        rw [ldResolveCompat, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨?_, hwf_ex _ hndL hnsL⟩, hwf_ex _ hndR hnsR⟩
        rw [List.all_eq_true]; intro l hl
        rw [List.all_eq_true]; intro l' hl'
        by_cases hveq : l.var = l'.var
        · by_cases hvk : l.var = k
          · exact ldResolveCompat_pair_eq_piv hveq hvk
          · by_cases hex : isExistVar g.toPCNF.qprefix l.var = true
            · have hlt_a : l.var < a := by
                have hq := beq_iff_eq.mp hex
                have hm := mem_vars_of_quantOf_eq_some hq
                have hmap : prefixVars g.toPCNF.qprefix = g.varsX ++ g.varsU := by
                  simp only [Sigma2Gadget.toPCNF, sigma2Prefix, prefixVars, List.map_append, List.map_map]
                  congr 1 <;> exact List.map_id'' (fun _ => rfl) _
                rw [hmap] at hm
                rcases List.mem_append.mp hm with h1 | h2
                · exact List.mem_range.mp h1
                · exfalso; have := (g.quantOf_vars.2 l.var h2).2; rw [this] at hq; cases hq
              obtain ⟨h1, hp1⟩ := (hiffL l hlt_a).mp hl
              obtain ⟨h2, hp2⟩ := (hiffR l' (hveq ▸ hlt_a)).mp hl'
              have hlt_k : l.var < k := by simp at h1; omega
              have hb1 : GetElem.getElem (pref ++ [false]) l.var h1 = pref[l.var]'hlt_k :=
                List.getElem_append_left hlt_k
              have hb2 : GetElem.getElem (pref ++ [true]) l'.var h2 = pref[l.var]'hlt_k := by
                have hlt_k' : l'.var < pref.length := hveq ▸ hlt_k
                rw [List.getElem_append_left hlt_k']; congr 1; exact hveq.symm
              rw [hb1] at hp1; rw [hb2] at hp2
              have hpol_eq : l.pol = l'.pol := hp1.trans hp2.symm
              have hns1 : l.pol ≠ .star := by rw [hp1]; cases pref[l.var]'hlt_k <;> decide
              have hbody : (l.pol != .star && l'.pol != .star && l.pol == l'.pol) = true := by
                rw [← hpol_eq]; simp [bne_iff_ne.mpr hns1]
              have hv1 : (l.var != l'.var) = false := by rw [hveq]; simp
              rw [hv1]; simp only [Bool.false_eq_true, ↓reduceIte, hex, hbody]; split_ifs <;> rfl
            · have hlU : l.var ∈ g.varsU := by
                have hlt_ab := hltL l hl
                by_cases hlt_a : l.var < a
                · exfalso; exact hex (by simp [isExistVar, (g.quantOf_vars.1 l.var (List.mem_range.mpr hlt_a)).2])
                · exact List.mem_map.mpr ⟨l.var - a, List.mem_range.mpr (by omega), by omega⟩
              have hlt_false : ¬(levelOf g.toPCNF.qprefix l.var < levelOf g.toPCNF.qprefix k) := by
                have := sigma2_level_exist_lt_univ g (List.mem_range.mpr hk_lt) hlU; omega
              exact ldResolveCompat_pair_univ_ge (Bool.eq_false_of_ne_true hex) hlt_false
        · simp [bne_iff_ne.mpr hveq]
      have hvalL' : tL.isValid g.toPCNF = true := hvalL
      have hvalR' : tR.isValid g.toPCNF = true := hvalR
      have hval : (rgGadgetTreeAux a b F (rem + 1) pref).isValid g.toPCNF = true := by
        change (TreeRedlessLDQResDeriv.ldResolve k tL tR (ldMergeClauses tL.clause tR.clause k)).isValid
          g.toPCNF = true
        simp [TreeRedlessLDQResDeriv.isValid, hvalL', hvalR', hk_ex, hposL, hnegR,
          hallL, hallR, hcompat]
      have hiffL' : ∀ x : LDLit, x.var < a →
          (x ∈ tL.clause ↔ ∃ h : x.var < (pref ++ [false]).length,
            x.pol = if !(GetElem.getElem (pref ++ [false]) x.var h) then .pos else .neg) := hiffL
      have hiffR' : ∀ x : LDLit, x.var < a →
          (x ∈ tR.clause ↔ ∃ h : x.var < (pref ++ [true]).length,
            x.pol = if !(GetElem.getElem (pref ++ [true]) x.var h) then .pos else .neg) := hiffR
      refine ⟨hval, (normLDClause_spec _).1, fun l hl => ?_, fun l hlt_a => ?_⟩
      · obtain ⟨x, hx, hxv⟩ := ((normLDClause_spec _).2.2 l hl).1
        rcases List.mem_append.mp hx with h1 | h2
        · exact hxv ▸ hltL x (List.mem_filter.mp h1).1
        · exact hxv ▸ hltR x (List.mem_filter.mp h2).1
      · by_cases hlt_k : l.var < k
        · let targetLit : LDLit := ⟨l.var, if !(pref[l.var]'hlt_k) then .pos else .neg⟩
          have hveq : ∀ x : LDLit, x.var = l.var →
              (x ∈ tL.clause.filter (·.var != k) ++ tR.clause.filter (·.var != k) ↔
                x ∈ [targetLit]) := by
            intro x hxv
            have hx_lt_k : x.var < k := hxv ▸ hlt_k
            have hx_ne : (x.var != k) = true := bne_iff_ne.mpr (by omega)
            simp only [List.mem_append, List.mem_filter, hx_ne, and_true, List.mem_singleton]
            rw [hiffL' x (hxv ▸ hlt_a), hiffR' x (hxv ▸ hlt_a)]
            constructor
            · rintro (⟨h1, hp⟩ | ⟨h2, hp⟩)
              · have hb : GetElem.getElem (pref ++ [false]) x.var h1 = pref[x.var]'hx_lt_k :=
                  List.getElem_append_left hx_lt_k
                rw [hb] at hp
                cases x; dsimp [targetLit] at hxv hp ⊢; subst hxv; rw [hp]
              · have hb : GetElem.getElem (pref ++ [true]) x.var h2 = pref[x.var]'hx_lt_k :=
                  List.getElem_append_left hx_lt_k
                rw [hb] at hp
                cases x; dsimp [targetLit] at hxv hp ⊢; subst hxv; rw [hp]
            · rintro rfl
              left
              have hlt_L : targetLit.var < (pref ++ [false]).length := by
                dsimp only [targetLit]; rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hlt_k
              refine ⟨hlt_L, ?_⟩
              have hb : GetElem.getElem (pref ++ [false]) targetLit.var hlt_L = pref[l.var]'hlt_k :=
                List.getElem_append_left hlt_k
              rw [hb]
          change l ∈ ldMergeClauses tL.clause tR.clause k ↔ _
          rw [ldMergeClauses, mem_normLDClause_iff_of_var_equiv hveq l rfl]
          have hnorm1 : normLDClause [targetLit] = [targetLit] := rfl
          rw [hnorm1, List.mem_singleton]
          constructor
          · intro h; rw [h]; exact ⟨hlt_k, rfl⟩
          · rintro ⟨_, hp⟩; cases l; dsimp [targetLit] at hp ⊢; rw [hp]
        · constructor
          · intro hl
            obtain ⟨x, hx, hxv⟩ := ((normLDClause_spec _).2.2 l hl).1
            exfalso
            rcases List.mem_append.mp hx with h1 | h2
            · obtain ⟨hxL, hxne⟩ := List.mem_filter.mp h1
              obtain ⟨hx_lt, _⟩ := (hiffL' x (hxv ▸ hlt_a)).mp hxL
              rw [List.length_append, List.length_singleton] at hx_lt
              have := bne_iff_ne.mp hxne; omega
            · obtain ⟨hxR, hxne⟩ := List.mem_filter.mp h2
              obtain ⟨hx_lt, _⟩ := (hiffR' x (hxv ▸ hlt_a)).mp hxR
              rw [List.length_append, List.length_singleton] at hx_lt
              have := bne_iff_ne.mp hxne; omega
          · rintro ⟨h1, _⟩; omega

/-- **Explicit Treelike Reductionless `LD-Q-Res` Proof of Any `RG^F_{a,b}` Gadget:**
Every `rgGadget a b F hnc` admits a `TreeRedlessLDQResProof` of exact size `2 ^ (a + 1) - 1`
(`3` for `eqGadget`, `7` for `xorGadget` and every `F_{2,1}` random gadget). -/
def rgGadgetTreeRedless (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool))
    (hnc : ∃ x₀ x₁ : Fin a → Bool, F x₀ ≠ F x₁) :
    TreeRedlessLDQResProof (rgGadget a b F hnc).toPCNF :=
  have hsp := rgGadgetTreeAux_spec a b F hnc a [] (by simp)
  { root := rgGadgetTreeAux a b F a []
    valid := hsp.1
    concludes_pureUniv := by
      rw [ldClausePureUniv, List.all_eq_true]
      intro l hl
      have hlt_ab := hsp.2.2.1 l hl
      have hge_a : a ≤ l.var := by
        by_contra hlt
        obtain ⟨h0, _⟩ := (hsp.2.2.2 l (Nat.lt_of_not_ge hlt)).mp hl
        cases h0
      have hu : l.var ∈ (rgGadget a b F hnc).varsU :=
        List.mem_map.mpr ⟨l.var - a, List.mem_range.mpr (by omega), by omega⟩
      simp [isUnivVar, ((rgGadget a b F hnc).quantOf_vars.2 l.var hu).2] }

/-- Exact tree size of `rgGadgetTreeRedless a b F hnc`: `2 ^ (a + 1) - 1`. -/
theorem rgGadgetTreeRedless_size (a b : Nat) (F : (Fin a → Bool) → (Fin b → Bool))
    (hnc : ∃ x₀ x₁ : Fin a → Bool, F x₀ ≠ F x₁) :
    (rgGadgetTreeRedless a b F hnc).size = 2 ^ (a + 1) - 1 :=
  rgGadgetTreeAux_size a b F a []

/-- Rename an `LDLit` by `f`. -/
def renameLDLit (f : Nat → Nat) (l : LDLit) : LDLit :=
  ⟨f l.var, l.pol⟩

/-- Rename an `LDClause` by `f`. -/
def renameLDClause (f : Nat → Nat) (c : LDClause) : LDClause :=
  c.map (renameLDLit f)

private theorem renameLDLit_inj {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b)
    {l₁ l₂ : LDLit} (h : renameLDLit f l₁ = renameLDLit f l₂) : l₁ = l₂ := by
  cases l₁; cases l₂; dsimp [renameLDLit] at h
  have hv := hinj _ _ (congrArg LDLit.var h)
  have hp := congrArg LDLit.pol h
  subst hv hp; rfl

private theorem mergeLitInto_rename {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b)
    (acc : LDClause) (l : LDLit) :
    mergeLitInto (renameLDClause f acc) (renameLDLit f l) =
      renameLDClause f (mergeLitInto acc l) := by
  induction acc with
  | nil => rfl
  | cons h t ih =>
      rw [renameLDClause, List.map_cons, mergeLitInto, mergeLitInto]
      dsimp only [renameLDLit]
      by_cases hveq : h.var = l.var
      · simp only [hveq, beq_self_eq_true, ↓reduceIte, renameLDClause, List.map_cons, renameLDLit]
      · have hfne : f h.var ≠ f l.var := fun heq => hveq (hinj _ _ heq)
        simp only [beq_false_of_ne hveq, beq_false_of_ne hfne, Bool.false_eq_true, ↓reduceIte,
          renameLDClause, List.map_cons, renameLDLit]
        exact congrArg (⟨f h.var, h.pol⟩ :: ·) ih

private theorem normLDClause_rename {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b)
    (c : LDClause) :
    normLDClause (renameLDClause f c) = renameLDClause f (normLDClause c) := by
  suffices hgen : ∀ (xs acc : LDClause),
      (renameLDClause f xs).foldl mergeLitInto (renameLDClause f acc) =
        renameLDClause f (xs.foldl mergeLitInto acc) by
    simpa [normLDClause, renameLDClause] using hgen c []
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x rest ih =>
      intro acc
      simp only [renameLDClause, List.map_cons, List.foldl_cons]
      rw [show mergeLitInto (acc.map (renameLDLit f)) (renameLDLit f x) =
          renameLDClause f (mergeLitInto acc x) from mergeLitInto_rename hinj acc x]
      exact ih (mergeLitInto acc x)

private theorem ldMergeClauses_rename {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b)
    (cL cR : LDClause) (piv : Nat) :
    ldMergeClauses (renameLDClause f cL) (renameLDClause f cR) (f piv) =
      renameLDClause f (ldMergeClauses cL cR piv) := by
  have hfilt : ∀ c : LDClause,
      (renameLDClause f c).filter (fun l => l.var != f piv) =
        renameLDClause f (c.filter (fun l => l.var != piv)) := by
    intro c; induction c with
    | nil => rfl
    | cons x xs ih =>
        rw [renameLDClause, List.map_cons, List.filter_cons, List.filter_cons]
        dsimp only [renameLDLit]
        by_cases hv : x.var = piv
        · simp only [hv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · have hne : f x.var ≠ f piv := fun h => hv (hinj _ _ h)
          simp only [bne_iff_ne.mpr hv, bne_iff_ne.mpr hne, ↓reduceIte, renameLDClause, List.map_cons,
            renameLDLit]
          exact congrArg (⟨f x.var, x.pol⟩ :: ·) ih
  dsimp only [ldMergeClauses]
  rw [hfilt cL, hfilt cR]
  have happ : renameLDClause f (cL.filter (fun l => l.var != piv)) ++
      renameLDClause f (cR.filter (fun l => l.var != piv)) =
      renameLDClause f (cL.filter (fun l => l.var != piv) ++ cR.filter (fun l => l.var != piv)) := by
    simp [renameLDClause, List.map_append]
  rw [happ, normLDClause_rename hinj]

/-- Rename a `TreeRedlessLDQResDeriv` along an injective map `f`. -/
def renameTreeRedlessDeriv (f : Nat → Nat) : TreeRedlessLDQResDeriv → TreeRedlessLDQResDeriv
  | .axiomClause c => .axiomClause (renameClause f c)
  | .ldResolve piv l r c =>
      .ldResolve (f piv) (renameTreeRedlessDeriv f l) (renameTreeRedlessDeriv f r)
        (renameLDClause f c)

private theorem renameTreeRedlessDeriv_size (f : Nat → Nat) (t : TreeRedlessLDQResDeriv) :
    (renameTreeRedlessDeriv f t).size = t.size := by
  induction t with
  | axiomClause _ => rfl
  | ldResolve _ _ _ _ ihl ihr => simp [renameTreeRedlessDeriv, TreeRedlessLDQResDeriv.size, ihl, ihr]

private theorem renameTreeRedlessDeriv_clause {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b)
    (t : TreeRedlessLDQResDeriv) :
    (renameTreeRedlessDeriv f t).clause = renameLDClause f t.clause := by
  cases t with
  | axiomClause c =>
      dsimp only [renameTreeRedlessDeriv, TreeRedlessLDQResDeriv.clause]
      have hmap : ldClauseFromQClause (renameClause f c) = renameLDClause f (ldClauseFromQClause c) := by
        simp [ldClauseFromQClause, renameClause, renameLDClause, ldLitFromQLit, renameLDLit]
      rw [hmap, normLDClause_rename hinj]
  | ldResolve _ _ _ _ => rfl

private theorem quantOf_renameGadget {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b)
    (g : Sigma2Gadget) (v : Nat) :
    quantOf (renameGadget f hinj g).toPCNF.qprefix (f v) = quantOf g.toPCNF.qprefix v := by
  have haux : ∀ (P : Prefix), quantOf (P.map fun p => (p.1, f p.2)) (f v) = quantOf P v := by
    intro P; induction P with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨q, w⟩
        rw [List.map_cons, quantOf, quantOf]
        by_cases hv : v = w
        · simp only [hv, ↓reduceIte]
        · have hne : f v ≠ f w := fun h => hv (hinj _ _ h)
          simp only [hv, hne, ↓reduceIte]
          exact ih
  have hpre : (renameGadget f hinj g).toPCNF.qprefix =
      g.toPCNF.qprefix.map fun p => (p.1, f p.2) := by
    simp [renameGadget, Sigma2Gadget.toPCNF, sigma2Prefix, List.map_append, List.map_map,
      Function.comp_def]
  rw [hpre, haux]

private theorem levelOf_renameGadget {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b)
    (g : Sigma2Gadget) (v : Nat) :
    levelOf (renameGadget f hinj g).toPCNF.qprefix (f v) = levelOf g.toPCNF.qprefix v := by
  have haux : ∀ (P : Prefix), levelOf (P.map fun p => (p.1, f p.2)) (f v) = levelOf P v := by
    intro P; induction P with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨q, w⟩
        rw [List.map_cons, levelOf, levelOf]
        by_cases hv : v = w
        · simp only [hv, ↓reduceIte]
        · have hne : f v ≠ f w := fun h => hv (hinj _ _ h)
          simp only [hv, hne, ↓reduceIte]
          exact congrArg (1 + ·) ih
  have hpre : (renameGadget f hinj g).toPCNF.qprefix =
      g.toPCNF.qprefix.map fun p => (p.1, f p.2) := by
    simp [renameGadget, Sigma2Gadget.toPCNF, sigma2Prefix, List.map_append, List.map_map,
      Function.comp_def]
  rw [hpre, haux]

private theorem renameTreeRedlessDeriv_valid {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b)
    (g : Sigma2Gadget) (t : TreeRedlessLDQResDeriv) :
    t.isValid g.toPCNF = true →
    (renameTreeRedlessDeriv f t).isValid (renameGadget f hinj g).toPCNF = true := by
  induction t with
  | axiomClause c =>
      intro hv
      simp only [renameTreeRedlessDeriv, TreeRedlessLDQResDeriv.isValid, Bool.and_eq_true,
        decide_eq_true_eq] at hv ⊢
      refine ⟨List.mem_map_of_mem hv.1, (renameGadget f hinj g).nonTaut_matrix _ (List.mem_map_of_mem hv.1)⟩
  | ldResolve piv l r c ihl ihr =>
      intro hv
      simp only [TreeRedlessLDQResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlv, hrv⟩, hpiv⟩, hpos⟩, hneg⟩, hallL⟩, hallR⟩, hcompat⟩, rfl⟩ := hv
      simp only [renameTreeRedlessDeriv, TreeRedlessLDQResDeriv.isValid, Bool.and_eq_true,
        decide_eq_true_eq, renameTreeRedlessDeriv_clause hinj]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨ihl hlv, ihr hrv⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
        (ldMergeClauses_rename hinj l.clause r.clause piv).symm⟩
      · simpa [isExistVar, quantOf_renameGadget hinj g piv] using hpiv
      · exact List.mem_map.mpr ⟨⟨piv, .pos⟩, hpos, rfl⟩
      · exact List.mem_map.mpr ⟨⟨piv, .neg⟩, hneg, rfl⟩
      · rw [List.all_eq_true]; intro x hx
        obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
        have h1 := (List.all_eq_true.mp hallL) x₀ hx₀
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1 ⊢
        rcases h1 with hne | hpol
        · left; exact fun heq => hne (hinj _ _ heq)
        · right; exact hpol
      · rw [List.all_eq_true]; intro x hx
        obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
        have h1 := (List.all_eq_true.mp hallR) x₀ hx₀
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1 ⊢
        rcases h1 with hne | hpol
        · left; exact fun heq => hne (hinj _ _ heq)
        · right; exact hpol
      · rw [ldResolveCompat, Bool.and_eq_true, Bool.and_eq_true] at hcompat ⊢
        have hwf_ren : ∀ d : LDClause, ldExistWellFormed g.toPCNF.qprefix d = true →
            ldExistWellFormed (renameGadget f hinj g).toPCNF.qprefix (renameLDClause f d) = true := by
          intro d hd
          rw [ldExistWellFormed, List.all_eq_true]; intro x hx
          obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
          have h1 := (List.all_eq_true.mp hd) x₀ hx₀
          dsimp only [renameLDLit] at h1 ⊢
          have hex_eq : isExistVar (renameGadget f hinj g).toPCNF.qprefix (f x₀.var) =
              isExistVar g.toPCNF.qprefix x₀.var := by
            simp [isExistVar, quantOf_renameGadget hinj g]
          simp only [hex_eq]
          by_cases hex : isExistVar g.toPCNF.qprefix x₀.var = true
          · simp only [hex, ↓reduceIte, Bool.and_eq_true] at h1 ⊢
            refine ⟨h1.1, List.all_eq_true.mpr fun y hy => ?_⟩
            obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
            have h2 := (List.all_eq_true.mp h1.2) y₀ hy₀
            simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h2 ⊢
            rcases h2 with hne | hpol
            · left; exact fun heq => hne (hinj _ _ heq)
            · right; exact hpol
          · simp [Bool.eq_false_of_ne_true hex]
        refine ⟨⟨?_, hwf_ren _ hcompat.1.2⟩, hwf_ren _ hcompat.2⟩
        rw [List.all_eq_true]; intro x hx
        obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
        rw [List.all_eq_true]; intro y hy
        obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcompat.1.1 x₀ hx₀) y₀ hy₀
        dsimp only [renameLDLit]
        have hveq_iff : (f x₀.var != f y₀.var) = (x₀.var != y₀.var) := by
          by_cases h : x₀.var = y₀.var
          · simp [h]
          · simp [bne_iff_ne.mpr h, bne_iff_ne.mpr (fun heq => h (hinj _ _ heq))]
        have hvp_iff : (f x₀.var == f piv) = (x₀.var == piv) := by
          by_cases h : x₀.var = piv
          · simp [h]
          · simp [beq_false_of_ne h, beq_false_of_ne (fun heq => h (hinj _ _ heq))]
        have hex_eq : isExistVar (renameGadget f hinj g).toPCNF.qprefix (f x₀.var) =
            isExistVar g.toPCNF.qprefix x₀.var := by
          simp [isExistVar, quantOf_renameGadget hinj g]
        simp only [hveq_iff, hvp_iff, hex_eq, levelOf_renameGadget hinj g]
        exact h1

/-- Rename a `TreeRedlessLDQResProof g.toPCNF` along an injective map `f`, preserving exact size. -/
def renameTreeRedlessProof (f : Nat → Nat) (hinj : ∀ a b, f a = f b → a = b)
    {g : Sigma2Gadget} (π : TreeRedlessLDQResProof g.toPCNF) :
    TreeRedlessLDQResProof (renameGadget f hinj g).toPCNF where
  root := renameTreeRedlessDeriv f π.root
  valid := renameTreeRedlessDeriv_valid hinj g π.root π.valid
  concludes_pureUniv := by
    rw [renameTreeRedlessDeriv_clause hinj, ldClausePureUniv, List.all_eq_true]
    intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    have hu := (List.all_eq_true.mp π.concludes_pureUniv) l₀ hl₀
    simpa [renameLDLit, isUnivVar, quantOf_renameGadget hinj g] using hu

/-- Exact size preservation of `renameTreeRedlessProof`. -/
theorem renameTreeRedlessProof_size (f : Nat → Nat) (hinj : ∀ a b, f a = f b → a = b)
    {g : Sigma2Gadget} (π : TreeRedlessLDQResProof g.toPCNF) :
    (renameTreeRedlessProof f hinj π).size = π.size :=
  renameTreeRedlessDeriv_size f π.root

/-! ### Propositional Tree Resolution with `DisjointCriticalCones` (`[SB22-E6]` Repair) -/

/-- Propositional tree resolution derivation over critical clauses `cs` (`Fin n`) and remaining
clauses `ds`. -/
inductive PropTreeResDeriv (n : Nat) where
  | critLeaf (idx : Fin n) (c : QClause) : PropTreeResDeriv n
  | remLeaf (c : QClause) : PropTreeResDeriv n
  | resolve (piv : Nat) (left right : PropTreeResDeriv n) (c : QClause) : PropTreeResDeriv n
  deriving DecidableEq, Repr

/-- Clause derived at the root of a `PropTreeResDeriv`. -/
def PropTreeResDeriv.clause {n : Nat} : PropTreeResDeriv n → QClause
  | .critLeaf _ c => c
  | .remLeaf c => c
  | .resolve _ _ _ c => c

/-- Number of nodes in a `PropTreeResDeriv`. -/
def PropTreeResDeriv.size {n : Nat} : PropTreeResDeriv n → Nat
  | .critLeaf _ _ => 1
  | .remLeaf _ => 1
  | .resolve _ l r _ => l.size + r.size + 1

/-- Ordered multiset (list) of critical clause indices appearing as leaves in `t`. -/
def PropTreeResDeriv.criticalCone {n : Nat} : PropTreeResDeriv n → List (Fin n)
  | .critLeaf i _ => [i]
  | .remLeaf _ => []
  | .resolve _ l r _ => l.criticalCone ++ r.criticalCone

/-- **`[SB22-E6]` Disjoint-Critical-Cones Condition:** Every critical clause index `i : Fin n`
appears at most once as a leaf in the propositional tree resolution derivation `t`. -/
def PropTreeResDeriv.DisjointCriticalCones {n : Nat} (t : PropTreeResDeriv n) : Prop :=
  t.criticalCone.Nodup

/-- Local validity predicate for `PropTreeResDeriv n` against `(cs, ds)`. -/
def PropTreeResDeriv.isValid {n : Nat} (cs ds : List QClause) (hcs : cs.length = n) :
    PropTreeResDeriv n → Bool
  | .critLeaf i c => decide (c = cs[i.val]'(hcs ▸ i.isLt)) && isNonTaut c
  | .remLeaf c => decide (c ∈ ds) && isNonTaut c
  | .resolve piv l r c =>
      l.isValid cs ds hcs && r.isValid cs ds hcs &&
      decide (⟨piv, true⟩ ∈ l.clause) &&
      decide (⟨piv, false⟩ ∈ r.clause) &&
      l.clause.all (fun q => decide (q = ⟨piv, true⟩) || decide (q ∈ c)) &&
      r.clause.all (fun q => decide (q = ⟨piv, false⟩) || decide (q ∈ c)) &&
      c.all (fun q =>
        (decide (q ∈ l.clause) && decide (q ≠ ⟨piv, true⟩)) ||
        (decide (q ∈ r.clause) && decide (q ≠ ⟨piv, false⟩))) &&
      isNonTaut c

/-- Propositional tree resolution refutation of `cs ++ ds` with `DisjointCriticalCones`. -/
structure PropTreeResProof {n : Nat} (cs ds : List QClause) (hcs : cs.length = n) where
  -- Propositional resolution tree.
  root : PropTreeResDeriv n
  -- Local resolution validity.
  valid : root.isValid cs ds hcs = true
  -- Root derives the empty clause `[]`.
  concludes_empty : root.clause = []
  -- `[SB22-E6]` Repair: every critical clause index is used at most once.
  disjoint_cones : root.DisjointCriticalCones

/-- Node count of a `PropTreeResProof`. -/
def PropTreeResProof.size {n : Nat} {cs ds : List QClause} {hcs : cs.length = n}
    (R : PropTreeResProof cs ds hcs) : Nat :=
  R.root.size

private theorem propTreeResDeriv_nonTaut {n : Nat} {cs ds : List QClause} {hcs : cs.length = n}
    {t : PropTreeResDeriv n} (hv : t.isValid cs ds hcs = true) :
    isNonTaut t.clause = true := by
  cases t <;> simp only [PropTreeResDeriv.isValid, PropTreeResDeriv.clause, Bool.and_eq_true] at hv ⊢
  · exact hv.2
  · exact hv.2
  · exact hv.2

private theorem propTreeResDeriv_vars {n : Nat} {cs ds : List QClause} {hcs : cs.length = n}
    {varsT : List Nat} (hwf : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT) :
    ∀ t : PropTreeResDeriv n, t.isValid cs ds hcs = true →
      ∀ l ∈ t.clause, l.var ∈ varsT := by
  intro t
  induction t with
  | critLeaf i c =>
      intro hv l hl
      simp only [PropTreeResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨rfl, _⟩ := hv
      exact hwf _ (List.mem_append_left ds (List.getElem_mem (hcs ▸ i.isLt))) l hl
  | remLeaf c =>
      intro hv l hl
      simp only [PropTreeResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hwf c (List.mem_append_right cs hv.1) l hl
  | resolve piv l r c ihl ihr =>
      intro hv q hq
      simp only [PropTreeResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, _⟩, _⟩, hsubC⟩, _⟩ := hv
      have h1 := (List.all_eq_true.mp hsubC) q hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases h1 with ⟨hqL, _⟩ | ⟨hqR, _⟩
      · exact ihl hlv q hqL
      · exact ihr hrv q hqR

/-! ### `Theorem 25` Lifting Engine (Treelike & DAG) -/

/-- Appending two variable-disjoint non-tautological `QClause`s remains non-tautological. -/
theorem isNonTaut_append_disjoint {c₁ c₂ : QClause}
    (h1 : isNonTaut c₁ = true) (h2 : isNonTaut c₂ = true)
    (hdisj : ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, l₁.var ≠ l₂.var) :
    isNonTaut (c₁ ++ c₂) = true := by
  cases ht : isTautology (c₁ ++ c₂) with
  | false => simp [isNonTaut, ht]
  | true =>
      exfalso
      obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht
      have hcomp' : (⟨l.var, !l.sign⟩ : QLit) ∈ c₁ ++ c₂ := of_decide_eq_true hcomp
      rcases List.mem_append.mp hl with hl1 | hl2 <;> rcases List.mem_append.mp hcomp' with hc1 | hc2
      · exact nonTaut_no_complementary h1 hl1 hc1
      · exact hdisj l hl1 ⟨l.var, !l.sign⟩ hc2 rfl
      · exact hdisj ⟨l.var, !l.sign⟩ hc1 l hl2 rfl
      · exact nonTaut_no_complementary h2 hl2 hc2

private theorem chi_quantOf_blocks {n : Nat} (Φ : DisjointGadgetFamily n) (cs ds : List QClause)
    (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT) :
    let Ψ := chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
    (∀ x ∈ Φ.allVarsX, quantOf Ψ.qprefix x = some .exist) ∧
    (∀ u ∈ Φ.allVarsU, quantOf Ψ.qprefix u = some .univ) ∧
    (∀ t ∈ varsT, quantOf Ψ.qprefix t = some .exist) ∧
    (∀ x ∈ Φ.allVarsX, ∀ u ∈ Φ.allVarsU, levelOf Ψ.qprefix x < levelOf Ψ.qprefix u) := by
  intro Ψ
  let sp := chiGadgetComposeSplit Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
  have hqX : ∀ x ∈ Φ.allVarsX, quantOf Ψ.qprefix x = some .exist := fun x hx =>
    quantOf_eq_some_of_mem_prefix Ψ.wf_prefix
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hx)))
  have hqU : ∀ u ∈ Φ.allVarsU, quantOf Ψ.qprefix u = some .univ := fun u hu =>
    quantOf_eq_some_of_mem_prefix Ψ.wf_prefix
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hu)))
  have hqT : ∀ t ∈ varsT, quantOf Ψ.qprefix t = some .exist := fun t ht =>
    quantOf_eq_some_of_mem_prefix Ψ.wf_prefix
      (List.mem_append_right _ (List.mem_map_of_mem ht))
  have hlt : ∀ x ∈ Φ.allVarsX, ∀ u ∈ Φ.allVarsU, levelOf Ψ.qprefix x < levelOf Ψ.qprefix u := by
    intro x hx u hu
    have hpx : x ∈ prefixVars (Φ.allVarsX.map (Quant.exist, ·)) := by
      simpa only [prefixVars, List.map_map, Function.comp_def, List.map_id'] using hx
    have hpu : u ∉ prefixVars (Φ.allVarsX.map (Quant.exist, ·)) := by
      intro hm
      have hux : u ∈ Φ.allVarsX := by
        simpa only [prefixVars, List.map_map, Function.comp_def, List.map_id'] using hm
      exact (List.nodup_append.mp Φ.nodup_XU).2.2 u hux u hu rfl
    have hP : Ψ.qprefix = Φ.allVarsX.map (Quant.exist, ·) ++
        (Φ.allVarsU.map (Quant.univ, ·) ++ varsT.map (Quant.exist, ·)) := by
      change (_ ++ _) ++ _ = _ ++ (_ ++ _); exact List.append_assoc _ _ _
    rw [hP, levelOf_append_left hpx, levelOf_append_right hpu]
    have := levelOf_lt_length_iff_mem_vars.mpr hpx; omega
  exact ⟨hqX, hqU, hqT, hlt⟩

private theorem treeRedless_clause_wf {Φ : PCNF} (t : TreeRedlessLDQResDeriv)
    (hv : t.isValid Φ = true) :
    (t.clause.map LDLit.var).Nodup ∧
    ldExistWellFormed Φ.qprefix t.clause = true ∧
    ∀ l ∈ t.clause, l.var ∈ prefixVars Φ.qprefix := by
  induction t with
  | axiomClause c =>
      have hstep : (LDStep.axiomClause c).isValid Φ [] = true := by
        simpa [LDStep.isValid, TreeRedlessLDQResDeriv.isValid] using hv
      exact ldStep_preserves_wf (fun _ h => by cases h) hstep
  | ldResolve piv l r c ihl ihr =>
      simp only [TreeRedlessLDQResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlv, hrv⟩, hpiv⟩, hpos⟩, hneg⟩, hallL⟩, hallR⟩, hcompat⟩, rfl⟩ := hv
      have hwL := ihl hlv
      have hwR := ihr hrv
      have hstep : (LDStep.ldResolve piv 0 1 (ldMergeClauses l.clause r.clause piv)).isValid
          Φ [l.clause, r.clause] = true := by
        simp [LDStep.isValid, hpiv, hpos, hneg, hallL, hallR, hcompat]
      have hwf := ldStep_preserves_wf (fun cl hcl => by
        rcases List.mem_cons.mp hcl with rfl | hcl'
        · exact hwL
        · obtain rfl := List.mem_singleton.mp hcl'; exact hwR) hstep
      exact hwf

/-- Lift every clause of a `TreeRedlessLDQResDeriv` for gadget `i` by appending critical clause `C`. -/
def liftGadgetTree (C : QClause) : TreeRedlessLDQResDeriv → TreeRedlessLDQResDeriv
  | .axiomClause B => .axiomClause (B ++ C)
  | .ldResolve piv l r _ =>
      let l' := liftGadgetTree C l
      let r' := liftGadgetTree C r
      .ldResolve piv l' r' (ldMergeClauses l'.clause r'.clause piv)

private theorem liftGadgetTree_size (C : QClause) (t : TreeRedlessLDQResDeriv) :
    (liftGadgetTree C t).size = t.size := by
  induction t with
  | axiomClause _ => rfl
  | ldResolve _ _ _ _ ihl ihr => simp [liftGadgetTree, TreeRedlessLDQResDeriv.size, ihl, ihr]

private theorem liftGadgetTree_spec {n : Nat} (Φ : DisjointGadgetFamily n) (cs ds : List QClause)
    (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT)
    (i : Fin n) (hntC : isNonTaut (cs[i.val]'(hcs_len ▸ i.isLt)) = true)
    (t : TreeRedlessLDQResDeriv) :
    let Ψ := chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
    let C := cs[i.val]'(hcs_len ▸ i.isLt)
    t.isValid (Φ.gadgets i).toPCNF = true →
    (liftGadgetTree C t).isValid Ψ = true ∧
    ((liftGadgetTree C t).clause.map LDLit.var).Nodup ∧
    ∀ l : LDLit, l ∈ (liftGadgetTree C t).clause ↔ l ∈ t.clause ∨ l ∈ ldClauseFromQClause C := by
  intro Ψ C
  have hchi_q := chi_quantOf_blocks Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
  have hqX : ∀ x ∈ Φ.allVarsX, quantOf Ψ.qprefix x = some .exist := hchi_q.1
  have hqU : ∀ u ∈ Φ.allVarsU, quantOf Ψ.qprefix u = some .univ := hchi_q.2.1
  have hqT : ∀ t ∈ varsT, quantOf Ψ.qprefix t = some .exist := hchi_q.2.2.1
  have hltXU : ∀ x ∈ Φ.allVarsX, ∀ u ∈ Φ.allVarsU,
      levelOf Ψ.qprefix x < levelOf Ψ.qprefix u := hchi_q.2.2.2
  let g := Φ.gadgets i
  have hC_vars : ∀ l ∈ C, l.var ∈ varsT :=
    hwf_chi C (List.mem_append_left ds (List.getElem_mem (hcs_len ▸ i.isLt)))
  have hg_in_all : ∀ v ∈ g.varsX ++ g.varsU, v ∈ Φ.allVarsX ++ Φ.allVarsU := fun v hv => by
    rcases List.mem_append.mp hv with h1 | h2
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h1⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h2⟩)
  have hg_disj_T : ∀ v ∈ g.varsX ++ g.varsU, v ∉ varsT := fun v hv => hdisjT v (hg_in_all v hv)
  have hg_pref_eq : prefixVars g.toPCNF.qprefix = g.varsX ++ g.varsU := by
    simp only [Sigma2Gadget.toPCNF, sigma2Prefix, prefixVars, List.map_append, List.map_map]
    congr 1 <;> exact List.map_id'' (fun _ => rfl) _
  induction t with
  | axiomClause B =>
      intro hv
      simp only [TreeRedlessLDQResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hBC_mem : B ++ C ∈ Ψ.matrix := by
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem hv.1⟩
      have hBC_nt : isNonTaut (B ++ C) = true :=
        isNonTaut_append_disjoint hv.2 hntC fun l₁ hl₁ l₂ hl₂ heq =>
          hg_disj_T l₁.var (g.wf_matrix B hv.1 l₁ hl₁) (heq ▸ hC_vars l₂ hl₂)
      refine ⟨by simp [liftGadgetTree, TreeRedlessLDQResDeriv.isValid, hBC_mem, hBC_nt],
        (normLDClause_spec _).1, fun l => ?_⟩
      dsimp only [liftGadgetTree, TreeRedlessLDQResDeriv.clause]
      rw [mem_normLDClause_of_nonTaut hBC_nt l, mem_normLDClause_of_nonTaut hv.2 l]
      simp [ldClauseFromQClause]
  | ldResolve piv l r c ihl ihr =>
      intro hv
      have hv_orig := hv
      simp only [TreeRedlessLDQResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlv, hrv⟩, hpiv⟩, hpos⟩, hneg⟩, hallL⟩, hallR⟩, hcompat⟩, rfl⟩ := hv
      obtain ⟨hvalL', hndL', hiffL'⟩ := ihl hlv
      obtain ⟨hvalR', hndR', hiffR'⟩ := ihr hrv
      have hwfL := treeRedless_clause_wf l hlv
      have hwfR := treeRedless_clause_wf r hrv
      let l' := liftGadgetTree C l
      let r' := liftGadgetTree C r
      have hpivX : piv ∈ g.varsX := by
        have hq := beq_iff_eq.mp hpiv
        have hm := mem_vars_of_quantOf_eq_some hq
        rw [hg_pref_eq] at hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact h1
        · exfalso; have := (g.quantOf_vars.2 piv h2).2; rw [this] at hq; cases hq
      have hpiv_allX : piv ∈ Φ.allVarsX := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hpivX⟩
      have hpiv_nin_T : piv ∉ varsT := hdisjT piv (List.mem_append_left _ hpiv_allX)
      have hpiv_ex_Ψ : isExistVar Ψ.qprefix piv = true := by simp [isExistVar, hqX piv hpiv_allX]
      have hposL' : (⟨piv, .pos⟩ : LDLit) ∈ l'.clause := (hiffL' _).mpr (Or.inl hpos)
      have hnegR' : (⟨piv, .neg⟩ : LDLit) ∈ r'.clause := (hiffR' _).mpr (Or.inl hneg)
      have hallL' : l'.clause.all (fun x => x.var != piv || x.pol == .pos) = true := by
        rw [List.all_eq_true]; intro x hx
        by_cases hvx : x.var = piv
        · simp [eq_of_mem_ld_nodup hndL' hx hposL' hvx]
        · simp [bne_iff_ne.mpr hvx]
      have hallR' : r'.clause.all (fun x => x.var != piv || x.pol == .neg) = true := by
        rw [List.all_eq_true]; intro x hx
        by_cases hvx : x.var = piv
        · simp [eq_of_mem_ld_nodup hndR' hx hnegR' hvx]
        · simp [bne_iff_ne.mpr hvx]
      have hwf_ex' : ∀ (d d' : LDClause),
          (d'.map LDLit.var).Nodup →
          ldExistWellFormed g.toPCNF.qprefix d = true →
          (∀ x ∈ d, x.var ∈ g.varsX ++ g.varsU) →
          (∀ x, x ∈ d' ↔ x ∈ d ∨ x ∈ ldClauseFromQClause C) →
          ldExistWellFormed Ψ.qprefix d' = true := by
        intro d d' hnd' hwfD hvarsD hiffD
        rw [ldExistWellFormed, List.all_eq_true]; intro x hx
        by_cases hex : isExistVar Ψ.qprefix x.var = true
        · have hns : x.pol ≠ .star := by
            rcases (hiffD x).mp hx with hxD | hxC
            · rcases List.mem_append.mp (hvarsD x hxD) with hxX | hxU
              · exact ldExist_no_star hwfD hxD (by simp [isExistVar, (g.quantOf_vars.1 x.var hxX).2])
              · exfalso
                have hu := hqU x.var (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hxU⟩)
                simp [isExistVar, hu] at hex
            · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hxC
              exact ldLitFromQLit_ne_star q
          simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne]
          refine ⟨hns, List.all_eq_true.mpr fun y hy => ?_⟩
          by_cases hvxy : y.var = x.var
          · simp [eq_of_mem_ld_nodup hnd' hy hx hvxy]
          · simp [bne_iff_ne.mpr hvxy]
        · simp [Bool.eq_false_of_ne_true hex]
      have hcompat' : ldResolveCompat Ψ.qprefix piv l'.clause r'.clause = true := by
        rw [ldResolveCompat, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨?_, hwf_ex' _ _ hndL' hwfL.2.1 (fun x hx => hg_pref_eq ▸ hwfL.2.2 x hx) hiffL'⟩,
          hwf_ex' _ _ hndR' hwfR.2.1 (fun x hx => hg_pref_eq ▸ hwfR.2.2 x hx) hiffR'⟩
        rw [ldResolveCompat, Bool.and_eq_true, Bool.and_eq_true] at hcompat
        rw [List.all_eq_true]; intro x hx
        rw [List.all_eq_true]; intro y hy
        by_cases hveq : x.var = y.var
        · by_cases hvp : x.var = piv
          · exact ldResolveCompat_pair_eq_piv hveq hvp
          · rcases (hiffL' x).mp hx with hxL | hxC <;> rcases (hiffR' y).mp hy with hyR | hyC
            · rcases List.mem_append.mp (hg_pref_eq ▸ hwfL.2.2 x hxL) with hxX | hxU
              · have hx_allX : x.var ∈ Φ.allVarsX := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hxX⟩
                have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcompat.1.1 x hxL) y hyR
                have hgx : isExistVar g.toPCNF.qprefix x.var = true := by
                  simp [isExistVar, (g.quantOf_vars.1 x.var hxX).2]
                have hΨx : isExistVar Ψ.qprefix x.var = true := by simp [isExistVar, hqX x.var hx_allX]
                exact ldResolveCompat_pair_exist_transfer h1 hgx hΨx
              · have hx_allU : x.var ∈ Φ.allVarsU := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hxU⟩
                have hΨx : isExistVar Ψ.qprefix x.var = false := by simp [isExistVar, hqU x.var hx_allU]
                have hlt_false : ¬(levelOf Ψ.qprefix x.var < levelOf Ψ.qprefix piv) := by
                  have := hltXU piv hpiv_allX x.var hx_allU; omega
                exact ldResolveCompat_pair_univ_ge hΨx hlt_false
            · exfalso
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hyC
              exact hg_disj_T x.var (hg_pref_eq ▸ hwfL.2.2 x hxL) (hveq ▸ hC_vars q hq)
            · exfalso
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxC
              exact hg_disj_T y.var (hg_pref_eq ▸ hwfR.2.2 y hyR) (hveq.symm ▸ hC_vars q hq)
            · obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hxC
              obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp hyC
              have hseq := eq_sign_of_nonTaut hntC hq₁ hq₂ hveq
              exact ldResolveCompat_pair_qLit hveq hseq
        · simp [bne_iff_ne.mpr hveq]
      have hval' : (liftGadgetTree C (.ldResolve piv l r (ldMergeClauses l.clause r.clause piv))).isValid Ψ = true := by
        simp [liftGadgetTree, TreeRedlessLDQResDeriv.isValid, hvalL', hvalR', hpiv_ex_Ψ, hposL', hnegR',
          hallL', hallR', hcompat', l', r']
      refine ⟨hval', (normLDClause_spec _).1, fun x => ?_⟩
      change x ∈ ldMergeClauses l'.clause r'.clause piv ↔
        x ∈ ldMergeClauses l.clause r.clause piv ∨ x ∈ ldClauseFromQClause C
      have hiffL'' : ∀ y, y ∈ l'.clause ↔ y ∈ l.clause ∨ y ∈ ldClauseFromQClause C := hiffL'
      have hiffR'' : ∀ y, y ∈ r'.clause ↔ y ∈ r.clause ∨ y ∈ ldClauseFromQClause C := hiffR'
      by_cases hxT : x.var ∈ varsT
      · have hveq : ∀ y : LDLit, y.var = x.var →
            (y ∈ l'.clause.filter (·.var != piv) ++ r'.clause.filter (·.var != piv) ↔
              y ∈ ldClauseFromQClause C) := by
          intro y hyv
          have hyT : y.var ∈ varsT := hyv ▸ hxT
          have hyne : (y.var != piv) = true := bne_iff_ne.mpr (fun heq => hpiv_nin_T (heq ▸ hyT))
          simp only [List.mem_append, List.mem_filter, hyne, and_true, hiffL'' y, hiffR'' y]
          have hninL : y ∉ l.clause := fun h => hg_disj_T y.var (hg_pref_eq ▸ hwfL.2.2 y h) hyT
          have hninR : y ∉ r.clause := fun h => hg_disj_T y.var (hg_pref_eq ▸ hwfR.2.2 y h) hyT
          simp [hninL, hninR]
        rw [ldMergeClauses, mem_normLDClause_iff_of_var_equiv hveq x rfl,
          mem_normLDClause_of_nonTaut hntC x]
        have hnin_orig : x ∉ ldMergeClauses l.clause r.clause piv := by
          intro hm
          obtain ⟨y, hy, hyv⟩ := ((normLDClause_spec _).2.2 x hm).1
          rcases List.mem_append.mp hy with h1 | h2
          · exact hg_disj_T y.var (hg_pref_eq ▸ hwfL.2.2 y (List.mem_filter.mp h1).1) (hyv ▸ hxT)
          · exact hg_disj_T y.var (hg_pref_eq ▸ hwfR.2.2 y (List.mem_filter.mp h2).1) (hyv ▸ hxT)
        simp [hnin_orig]; exact Iff.rfl
      · have hveq : ∀ y : LDLit, y.var = x.var →
            (y ∈ l'.clause.filter (·.var != piv) ++ r'.clause.filter (·.var != piv) ↔
              y ∈ l.clause.filter (·.var != piv) ++ r.clause.filter (·.var != piv)) := by
          intro y hyv
          have hninC : y ∉ ldClauseFromQClause C := by
            intro hm; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
            exact hxT (hyv ▸ hC_vars q hq)
          simp only [List.mem_append, List.mem_filter, hiffL'' y, hiffR'' y, hninC, or_false]
        rw [ldMergeClauses, mem_normLDClause_iff_of_var_equiv hveq x rfl]
        have hninC : x ∉ ldClauseFromQClause C := by
          intro hm; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
          exact hxT (hC_vars q hq)
        simp [ldMergeClauses, hninC]

/-- Lift a propositional resolution tree `R : PropTreeResDeriv n` into a treelike reductionless
`LD-Q-Res` derivation of `chiGadgetCompose`, plugging in lifted gadget trees at `.critLeaf i`. -/
def liftPropTree {n : Nat} (cs : List QClause) (hcs : cs.length = n)
    (gadgetTrees : Fin n → TreeRedlessLDQResDeriv) :
    PropTreeResDeriv n → TreeRedlessLDQResDeriv
  | .critLeaf i _ => liftGadgetTree (cs[i.val]'(hcs ▸ i.isLt)) (gadgetTrees i)
  | .remLeaf d => .axiomClause d
  | .resolve piv l r _ =>
      let tl := liftPropTree cs hcs gadgetTrees l
      let tr := liftPropTree cs hcs gadgetTrees r
      .ldResolve piv tl tr (ldMergeClauses tl.clause tr.clause piv)

private theorem liftPropTree_size_le {n : Nat} (cs : List QClause) (hcs : cs.length = n)
    (gadgetTrees : Fin n → TreeRedlessLDQResDeriv) (R : PropTreeResDeriv n) :
    (liftPropTree cs hcs gadgetTrees R).size ≤
      R.size + (R.criticalCone.map fun i => (gadgetTrees i).size).sum := by
  induction R with
  | critLeaf i _ =>
      simp only [liftPropTree, PropTreeResDeriv.size, PropTreeResDeriv.criticalCone,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, liftGadgetTree_size]
      omega
  | remLeaf _ =>
      simp [liftPropTree, TreeRedlessLDQResDeriv.size, PropTreeResDeriv.size,
        PropTreeResDeriv.criticalCone]
  | resolve _ l r _ ihl ihr =>
      simp only [liftPropTree, TreeRedlessLDQResDeriv.size, PropTreeResDeriv.size,
        PropTreeResDeriv.criticalCone, List.map_append, List.sum_append]
      omega

private theorem sum_nodup_fin_le_finRange {n : Nat} (f : Fin n → Nat) :
    ∀ (xs : List (Fin n)), xs.Nodup → (xs.map f).sum ≤ ((List.finRange n).map f).sum := by
  have hremove : ∀ (x : Fin n) (ys : List (Fin n)), x ∈ ys →
      ∃ ys' : List (Fin n), (∀ z ∈ ys, z ≠ x → z ∈ ys') ∧
        f x + (ys'.map f).sum ≤ (ys.map f).sum := by
    intro x ys; induction ys with
    | nil => intro h; cases h
    | cons y yt ih =>
        intro hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact ⟨yt, fun z hz hne => (List.mem_cons.mp hz).resolve_left hne, by simp⟩
        · obtain ⟨yt', hsub', hsum'⟩ := ih hxt
          refine ⟨y :: yt', fun z hz hne => ?_, by simp; omega⟩
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub' z hzt hne)
  have hsub_sum : ∀ (xs ys : List (Fin n)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
      (xs.map f).sum ≤ (ys.map f).sum := by
    intro xs
    induction xs with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x rest ih =>
        intro ys hnd hsub
        obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        obtain ⟨ys', hrem, hsum'⟩ := hremove x ys (hsub x List.mem_cons_self)
        have hih := ih ys' hrest_nd fun z hz =>
          hrem z (hsub z (List.mem_cons_of_mem _ hz)) (fun heq => hx_nin (heq ▸ hz))
        simp only [List.map_cons, List.sum_cons]
        omega
  intro xs hnd
  exact hsub_sum xs (List.finRange n) hnd (fun x _ => List.mem_finRange x)

private theorem liftPropTree_spec {n : Nat} (Φ : DisjointGadgetFamily n) (cs ds : List QClause)
    (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT)
    (gProofs : ∀ i : Fin n, TreeRedlessLDQResProof (Φ.gadgets i).toPCNF)
    (R : PropTreeResDeriv n) :
    let Ψ := chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
    R.isValid cs ds hcs_len = true →
    R.DisjointCriticalCones →
    let t := liftPropTree cs hcs_len (fun i => (gProofs i).root) R
    t.isValid Ψ = true ∧
    (t.clause.map LDLit.var).Nodup ∧
    (∀ l : LDLit, l.var ∈ varsT → (l ∈ t.clause ↔ l ∈ ldClauseFromQClause R.clause)) ∧
    (∀ l ∈ t.clause, l.var ∈ varsT ∨ ∃ i ∈ R.criticalCone, l.var ∈ (Φ.gadgets i).varsU) := by
  intro Ψ
  have hchi_q := chi_quantOf_blocks Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
  have hqX : ∀ x ∈ Φ.allVarsX, quantOf Ψ.qprefix x = some .exist := hchi_q.1
  have hqU : ∀ u ∈ Φ.allVarsU, quantOf Ψ.qprefix u = some .univ := hchi_q.2.1
  have hqT : ∀ t ∈ varsT, quantOf Ψ.qprefix t = some .exist := hchi_q.2.2.1
  induction R with
  | critLeaf i c =>
      intro hv _
      simp only [PropTreeResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨rfl, hntC⟩ := hv
      obtain ⟨hval, hnd, hiff⟩ := liftGadgetTree_spec Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
        i hntC (gProofs i).root (gProofs i).valid
      have hg_wf := treeRedless_clause_wf (gProofs i).root (gProofs i).valid
      have hg_pure : ∀ l ∈ (gProofs i).root.clause, l.var ∈ (Φ.gadgets i).varsU := fun l hl => by
        have hu := (List.all_eq_true.mp (gProofs i).concludes_pureUniv) l hl
        have hm := hg_wf.2.2 l hl
        have hmap : prefixVars (Φ.gadgets i).toPCNF.qprefix =
            (Φ.gadgets i).varsX ++ (Φ.gadgets i).varsU := by
          simp only [Sigma2Gadget.toPCNF, sigma2Prefix, prefixVars, List.map_append, List.map_map]
          congr 1 <;> exact List.map_id'' (fun _ => rfl) _
        rw [hmap] at hm
        rcases List.mem_append.mp hm with hx | hmemU
        · exfalso
          have hqx := ((Φ.gadgets i).quantOf_vars.1 l.var hx).2
          simp [isUnivVar, hqx] at hu
        · exact hmemU
      refine ⟨hval, hnd, fun l hlT => ?_, fun l hl => ?_⟩
      · dsimp only [liftPropTree]; rw [hiff l]
        have hnin : l ∉ (gProofs i).root.clause := fun hm =>
          hdisjT l.var (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨i, List.mem_finRange i, hg_pure l hm⟩)) hlT
        simp [hnin, PropTreeResDeriv.clause]
      · dsimp only [liftPropTree] at hl
        rcases (hiff l).mp hl with hg | hC
        · exact Or.inr ⟨i, List.mem_cons_self, hg_pure l hg⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hC
          exact Or.inl (hwf_chi _ (List.mem_append_left ds (List.getElem_mem (hcs_len ▸ i.isLt))) q hq)
  | remLeaf d =>
      intro hv _
      simp only [PropTreeResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hd_mem : d ∈ Ψ.matrix := List.mem_append_right _ hv.1
      refine ⟨by simp [liftPropTree, TreeRedlessLDQResDeriv.isValid, hd_mem, hv.2],
        (normLDClause_spec _).1, fun l _ => ?_, fun l hl => ?_⟩
      · dsimp only [liftPropTree, TreeRedlessLDQResDeriv.clause, PropTreeResDeriv.clause]
        exact mem_normLDClause_of_nonTaut hv.2 l
      · have hm := (mem_normLDClause_of_nonTaut hv.2 l).mp hl
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact Or.inl (hwf_chi d (List.mem_append_right cs hv.1) q hq)
  | resolve piv l r c ihl ihr =>
      intro hv hcone
      have hv_orig := hv
      simp only [PropTreeResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨⟨hlv, hrv⟩, hpL⟩, hpR⟩, hsubL⟩, hsubR⟩, hsubC⟩, hnt⟩ := hv
      obtain ⟨hconeL, hconeR, hcone_disj⟩ := List.nodup_append.mp hcone
      obtain ⟨hvalL, hndL, hTiffL, hvarsL⟩ := ihl hlv hconeL
      obtain ⟨hvalR, hndR, hTiffR, hvarsR⟩ := ihr hrv hconeR
      let tl := liftPropTree cs hcs_len (fun i => (gProofs i).root) l
      let tr := liftPropTree cs hcs_len (fun i => (gProofs i).root) r
      have hpivT : piv ∈ varsT := propTreeResDeriv_vars hwf_chi l hlv ⟨piv, true⟩ hpL
      have hpiv_ex : isExistVar Ψ.qprefix piv = true := by simp [isExistVar, hqT piv hpivT]
      have hposL : (⟨piv, .pos⟩ : LDLit) ∈ tl.clause :=
        (hTiffL ⟨piv, .pos⟩ hpivT).mpr (List.mem_map.mpr ⟨⟨piv, true⟩, hpL, rfl⟩)
      have hnegR : (⟨piv, .neg⟩ : LDLit) ∈ tr.clause :=
        (hTiffR ⟨piv, .neg⟩ hpivT).mpr (List.mem_map.mpr ⟨⟨piv, false⟩, hpR, rfl⟩)
      have hallL : tl.clause.all (fun x => x.var != piv || x.pol == .pos) = true := by
        rw [List.all_eq_true]; intro x hx
        by_cases hvx : x.var = piv
        · simp [eq_of_mem_ld_nodup hndL hx hposL hvx]
        · simp [bne_iff_ne.mpr hvx]
      have hallR : tr.clause.all (fun x => x.var != piv || x.pol == .neg) = true := by
        rw [List.all_eq_true]; intro x hx
        by_cases hvx : x.var = piv
        · simp [eq_of_mem_ld_nodup hndR hx hnegR hvx]
        · simp [bne_iff_ne.mpr hvx]
      have hwf_ex : ∀ (d : LDClause) (cQ : QClause) (cone : List (Fin n)),
          (d.map LDLit.var).Nodup →
          (∀ x, x.var ∈ varsT → (x ∈ d ↔ x ∈ ldClauseFromQClause cQ)) →
          (∀ x ∈ d, x.var ∈ varsT ∨ ∃ i ∈ cone, x.var ∈ (Φ.gadgets i).varsU) →
          ldExistWellFormed Ψ.qprefix d = true := by
        intro d cQ cone hnd hTiff hvars
        rw [ldExistWellFormed, List.all_eq_true]; intro x hx
        by_cases hex : isExistVar Ψ.qprefix x.var = true
        · rcases hvars x hx with hxT | ⟨i, _, hxU⟩
          · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ((hTiff x hxT).mp hx)
            simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne]
            refine ⟨ldLitFromQLit_ne_star q, List.all_eq_true.mpr fun y hy => ?_⟩
            by_cases hvxy : y.var = q.var
            · simp [eq_of_mem_ld_nodup hnd hy hx hvxy]
            · simp [ldLitFromQLit, bne_iff_ne.mpr hvxy]
          · exfalso
            have hu := hqU x.var (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hxU⟩)
            simp [isExistVar, hu] at hex
        · simp [Bool.eq_false_of_ne_true hex]
      have hcompat : ldResolveCompat Ψ.qprefix piv tl.clause tr.clause = true := by
        rw [ldResolveCompat, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨?_, hwf_ex _ l.clause l.criticalCone hndL hTiffL hvarsL⟩,
          hwf_ex _ r.clause r.criticalCone hndR hTiffR hvarsR⟩
        rw [List.all_eq_true]; intro x hx
        rw [List.all_eq_true]; intro y hy
        by_cases hveq : x.var = y.var
        · by_cases hvp : x.var = piv
          · exact ldResolveCompat_pair_eq_piv hveq hvp
          · rcases hvarsL x hx with hxT | ⟨i, hi, hxU⟩
            · have hyT : y.var ∈ varsT := hveq ▸ hxT
              obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp ((hTiffL x hxT).mp hx)
              obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp ((hTiffR y hyT).mp hy)
              have hq₁c : q₁ ∈ c := by
                have h1 := (List.all_eq_true.mp hsubL) q₁ hq₁
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
                exact h1.resolve_left (fun heq => hvp (congrArg QLit.var heq))
              have hq₂c : q₂ ∈ c := by
                have h2 := (List.all_eq_true.mp hsubR) q₂ hq₂
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
                exact h2.resolve_left (fun heq => hvp (hveq.trans (congrArg QLit.var heq)))
              have hseq := eq_sign_of_nonTaut hnt hq₁c hq₂c hveq
              exact ldResolveCompat_pair_qLit hveq hseq
            · exfalso
              rcases hvarsR y hy with hyT | ⟨j, hj, hyU⟩
              · exact hdisjT x.var (List.mem_append_right _ (List.mem_flatMap.mpr
                  ⟨i, List.mem_finRange i, hxU⟩)) (hveq ▸ hyT)
              · have hij : i ≠ j := fun heq => hcone_disj i hi j hj heq
                exact Φ.disjoint i j hij x.var (List.mem_append_right _ hxU)
                  (List.mem_append_right _ (hveq ▸ hyU))
        · simp [bne_iff_ne.mpr hveq]
      have hval : (liftPropTree cs hcs_len (fun i => (gProofs i).root) (.resolve piv l r c)).isValid Ψ = true := by
        simp [liftPropTree, TreeRedlessLDQResDeriv.isValid, hvalL, hvalR, hpiv_ex, hposL, hnegR,
          hallL, hallR, hcompat, tl, tr]
      refine ⟨hval, (normLDClause_spec _).1, fun x hxT => ?_, fun x hx => ?_⟩
      · have hntL := propTreeResDeriv_nonTaut hlv
        have hntR := propTreeResDeriv_nonTaut hrv
        have hTiffL' : ∀ y : LDLit, y.var ∈ varsT → (y ∈ tl.clause ↔ y ∈ ldClauseFromQClause l.clause) := hTiffL
        have hTiffR' : ∀ y : LDLit, y.var ∈ varsT → (y ∈ tr.clause ↔ y ∈ ldClauseFromQClause r.clause) := hTiffR
        have hveq : ∀ y : LDLit, y.var = x.var →
            (y ∈ tl.clause.filter (·.var != piv) ++ tr.clause.filter (·.var != piv) ↔
              y ∈ ldClauseFromQClause c) := by
          intro y hyv
          have hyT : y.var ∈ varsT := hyv ▸ hxT
          simp only [List.mem_append, List.mem_filter, hTiffL' y hyT, hTiffR' y hyT]
          constructor
          · rintro (⟨h1, hne⟩ | ⟨h2, hne⟩)
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
              have h1' := (List.all_eq_true.mp hsubL) q hq
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h1'
              exact List.mem_map_of_mem
                (h1'.resolve_left (fun heq => (bne_iff_ne.mp hne) (congrArg QLit.var heq)))
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
              have h2' := (List.all_eq_true.mp hsubR) q hq
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h2'
              exact List.mem_map_of_mem
                (h2'.resolve_left (fun heq => (bne_iff_ne.mp hne) (congrArg QLit.var heq)))
          · intro h1
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
            have hc' := (List.all_eq_true.mp hsubC) q hq
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc'
            rcases hc' with ⟨hqL', hqne⟩ | ⟨hqR', hqne⟩
            · have hvne : q.var ≠ piv := fun hveq => by
                have hs := eq_sign_of_nonTaut hntL hqL' hpL hveq
                exact hqne (by cases q; dsimp at hveq hs; subst hveq hs; rfl)
              exact Or.inl ⟨List.mem_map_of_mem hqL', bne_iff_ne.mpr hvne⟩
            · have hvne : q.var ≠ piv := fun hveq => by
                have hs := eq_sign_of_nonTaut hntR hqR' hpR hveq
                exact hqne (by cases q; dsimp at hveq hs; subst hveq hs; rfl)
              exact Or.inr ⟨List.mem_map_of_mem hqR', bne_iff_ne.mpr hvne⟩
        change x ∈ ldMergeClauses tl.clause tr.clause piv ↔ x ∈ ldClauseFromQClause c
        rw [ldMergeClauses, mem_normLDClause_iff_of_var_equiv hveq x rfl,
          mem_normLDClause_of_nonTaut hnt x]
      · obtain ⟨y, hy, hyv⟩ := ((normLDClause_spec _).2.2 x hx).1
        rcases List.mem_append.mp hy with h1 | h2
        · rcases hvarsL y (List.mem_filter.mp h1).1 with hyT | ⟨i, hi, hyU⟩
          · exact Or.inl (hyv ▸ hyT)
          · exact Or.inr ⟨i, List.mem_append_left _ hi, hyv ▸ hyU⟩
        · rcases hvarsR y (List.mem_filter.mp h2).1 with hyT | ⟨j, hj, hyU⟩
          · exact Or.inl (hyv ▸ hyT)
          · exact Or.inr ⟨j, List.mem_append_right _ hj, hyv ▸ hyU⟩

/-- **SB '22 Theorem 25 (Treelike Reductionless `LD-Q-Res`, Repaired for `[SB22-E6]`):**
Given treelike reductionless `LD-Q-Res` refutations of all `n` gadgets and a propositional tree
resolution refutation `R` of `cs ++ ds` with `DisjointCriticalCones`, `chiGadgetCompose` admits a
`TreeRedlessLDQResProof` of size `≤ R.size + ∑_{i < n} (gProofs i).size`. -/
def sb22_theorem25_tree_redlessLDQRes {n : Nat} (Φ : DisjointGadgetFamily n)
    (cs ds : List QClause) (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT)
    (gProofs : ∀ i : Fin n, TreeRedlessLDQResProof (Φ.gadgets i).toPCNF)
    (R : PropTreeResProof cs ds hcs_len) :
    TreeRedlessLDQResProof (chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi) :=
  have hsp := liftPropTree_spec Φ cs ds hcs_len varsT hndT hdisjT hwf_chi gProofs R.root
    R.valid R.disjoint_cones
  have hq := chi_quantOf_blocks Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
  { root := liftPropTree cs hcs_len (fun i => (gProofs i).root) R.root
    valid := hsp.1
    concludes_pureUniv := by
      rw [ldClausePureUniv, List.all_eq_true]
      intro l hl
      rcases hsp.2.2.2 l hl with hlT | ⟨i, _, hlU⟩
      · exfalso
        have hm := (hsp.2.2.1 l hlT).mp hl
        rw [R.concludes_empty] at hm
        cases hm
      · simp [isUnivVar, hq.2.1 l.var (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hlU⟩)] }

/-- Exact upper bound for treelike `Theorem 25`. -/
theorem sb22_theorem25_tree_redlessLDQRes_size_le {n : Nat} (Φ : DisjointGadgetFamily n)
    (cs ds : List QClause) (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT)
    (gProofs : ∀ i : Fin n, TreeRedlessLDQResProof (Φ.gadgets i).toPCNF)
    (R : PropTreeResProof cs ds hcs_len) :
    (sb22_theorem25_tree_redlessLDQRes Φ cs ds hcs_len varsT hndT hdisjT hwf_chi gProofs R).size ≤
      R.size + ((List.finRange n).map fun i => (gProofs i).size).sum :=
  Nat.le_trans (liftPropTree_size_le cs hcs_len (fun i => (gProofs i).root) R.root)
    (Nat.add_le_add_left (sum_nodup_fin_le_finRange (fun i => (gProofs i).size)
      R.root.criticalCone R.disjoint_cones) R.size)

/-- Lift a DAG `RedlessLDQResProof` step sequence of gadget `i` by appending `C` to axioms and
shifting all parent indices by `base`. -/
private def liftGadgetStepsAux (C : QClause) (base : Nat) :
    List LDClause → List LDStep → List LDStep
  | _, [] => []
  | prev, .axiomClause B :: rest =>
      let s' := LDStep.axiomClause (B ++ C)
      s' :: liftGadgetStepsAux C base (prev ++ [s'.clause]) rest
  | prev, .univRed u idx _ :: rest =>
      let c₀ := prev.getD idx []
      let s' := LDStep.univRed u (base + idx) (c₀.filter (fun l => l.var != u))
      s' :: liftGadgetStepsAux C base (prev ++ [s'.clause]) rest
  | prev, .ldResolve piv iL iR _ :: rest =>
      let cL := prev.getD iL []
      let cR := prev.getD iR []
      let s' := LDStep.ldResolve piv (base + iL) (base + iR) (ldMergeClauses cL cR piv)
      s' :: liftGadgetStepsAux C base (prev ++ [s'.clause]) rest

private theorem liftGadgetStepsAux_length (C : QClause) (base : Nat) :
    ∀ (prev : List LDClause) (steps : List LDStep),
      (liftGadgetStepsAux C base prev steps).length = steps.length
  | _, [] => rfl
  | prev, .axiomClause B :: rest => by
      simp [liftGadgetStepsAux, liftGadgetStepsAux_length C base _ rest]
  | prev, .univRed u idx c :: rest => by
      simp [liftGadgetStepsAux, liftGadgetStepsAux_length C base _ rest]
  | prev, .ldResolve piv iL iR c :: rest => by
      simp [liftGadgetStepsAux, liftGadgetStepsAux_length C base _ rest]

private theorem liftGadgetStepsAux_reductionless (C : QClause) (base : Nat) :
    ∀ (prev : List LDClause) (steps : List LDStep),
      steps.all LDStep.isReductionless = true →
      (liftGadgetStepsAux C base prev steps).all LDStep.isReductionless = true
  | _, [], _ => rfl
  | prev, .axiomClause _ :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [liftGadgetStepsAux, LDStep.isReductionless,
        liftGadgetStepsAux_reductionless C base _ rest h.2]
  | _, .univRed _ _ _ :: _, h => by simp [LDStep.isReductionless] at h
  | prev, .ldResolve _ _ _ _ :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [liftGadgetStepsAux, LDStep.isReductionless,
        liftGadgetStepsAux_reductionless C base _ rest h.2]

private theorem liftGadgetStepsAux_spec {n : Nat} (Φ : DisjointGadgetFamily n)
    (cs ds : List QClause) (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT)
    (i : Fin n) (hntC : isNonTaut (cs[i.val]'(hcs_len ▸ i.isLt)) = true)
    (outer : List LDClause) :
    let Ψ := chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
    let C := cs[i.val]'(hcs_len ▸ i.isLt)
    let g := Φ.gadgets i
    ∀ (steps : List LDStep) (prevG prevL : List LDClause) (hlen : prevL.length = prevG.length),
      (∀ c ∈ prevG, (c.map LDLit.var).Nodup ∧ ldExistWellFormed g.toPCNF.qprefix c = true ∧
        ∀ l ∈ c, l.var ∈ prefixVars g.toPCNF.qprefix) →
      (∀ (k : Nat) (hk : k < prevG.length),
        ((prevL[k]'(by omega)).map LDLit.var).Nodup ∧
        ∀ l : LDLit, l ∈ prevL[k]'(by omega) ↔ l ∈ prevG[k]'hk ∨ l ∈ ldClauseFromQClause C) →
      ldStepsValid g.toPCNF prevG steps = true →
      steps.all LDStep.isReductionless = true →
      let lifted := liftGadgetStepsAux C outer.length prevL steps
      ldStepsValid Ψ (outer ++ prevL) lifted = true ∧
      ∀ (hne : steps ≠ []),
        have hneL : lifted ≠ [] := by
          intro h; apply hne; dsimp only [lifted] at h
          have := liftGadgetStepsAux_length C outer.length prevL steps
          rw [h, List.length_nil] at this; exact List.eq_nil_of_length_eq_zero this.symm
        ((lifted.getLast hneL).clause.map LDLit.var).Nodup ∧
        ∀ l : LDLit, l ∈ (lifted.getLast hneL).clause ↔
          l ∈ (steps.getLast hne).clause ∨ l ∈ ldClauseFromQClause C := by
  intro Ψ C g steps
  have hchi_q := chi_quantOf_blocks Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
  have hqX : ∀ x ∈ Φ.allVarsX, quantOf Ψ.qprefix x = some .exist := hchi_q.1
  have hqU : ∀ u ∈ Φ.allVarsU, quantOf Ψ.qprefix u = some .univ := hchi_q.2.1
  have hqT : ∀ t ∈ varsT, quantOf Ψ.qprefix t = some .exist := hchi_q.2.2.1
  have hltXU : ∀ x ∈ Φ.allVarsX, ∀ u ∈ Φ.allVarsU,
      levelOf Ψ.qprefix x < levelOf Ψ.qprefix u := hchi_q.2.2.2
  have hC_vars : ∀ l ∈ C, l.var ∈ varsT :=
    hwf_chi C (List.mem_append_left ds (List.getElem_mem (hcs_len ▸ i.isLt)))
  have hg_disj_T : ∀ v ∈ g.varsX ++ g.varsU, v ∉ varsT := fun v hv => by
    rcases List.mem_append.mp hv with h1 | h2
    · exact hdisjT v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h1⟩))
    · exact hdisjT v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h2⟩))
  have hg_pref_eq : prefixVars g.toPCNF.qprefix = g.varsX ++ g.varsU := by
    simp only [Sigma2Gadget.toPCNF, sigma2Prefix, prefixVars, List.map_append, List.map_map]
    congr 1 <;> exact List.map_id'' (fun _ => rfl) _
  induction steps with
  | nil =>
      intro prevG prevL _ _ _ _ _
      exact ⟨rfl, fun h => False.elim (h rfl)⟩
  | cons s rest ih =>
      intro prevG prevL hlen hwfG hinv hval hred
      simp only [ldStepsValid, Bool.and_eq_true] at hval
      simp only [List.all_cons, Bool.and_eq_true] at hred
      have hwf_s := ldStep_preserves_wf hwfG hval.1
      have hstep_ok : ∀ (s' : LDStep),
          (liftGadgetStepsAux C outer.length prevL (s :: rest) =
            s' :: liftGadgetStepsAux C outer.length (prevL ++ [s'.clause]) rest) →
          (s'.isValid Ψ (outer ++ prevL) = true ∧
           (s'.clause.map LDLit.var).Nodup ∧
           ∀ l : LDLit, l ∈ s'.clause ↔ l ∈ s.clause ∨ l ∈ ldClauseFromQClause C) →
          ldStepsValid Ψ (outer ++ prevL) (liftGadgetStepsAux C outer.length prevL (s :: rest)) = true ∧
          ∀ (hne : s :: rest ≠ []),
            have hneL : liftGadgetStepsAux C outer.length prevL (s :: rest) ≠ [] := by
              intro h; apply hne; have := liftGadgetStepsAux_length C outer.length prevL (s :: rest)
              rw [h, List.length_nil] at this; exact List.eq_nil_of_length_eq_zero this.symm
            (((liftGadgetStepsAux C outer.length prevL (s :: rest)).getLast hneL).clause.map LDLit.var).Nodup ∧
            ∀ l : LDLit, l ∈ ((liftGadgetStepsAux C outer.length prevL (s :: rest)).getLast hneL).clause ↔
              l ∈ ((s :: rest).getLast hne).clause ∨ l ∈ ldClauseFromQClause C := by
        intro s' hdef ⟨hs'_val, hs'_nd, hs'_iff⟩
        have hih := ih (prevG ++ [s.clause]) (prevL ++ [s'.clause]) (by simp [hlen])
          (fun c hc => by
            rcases List.mem_append.mp hc with h1 | h2
            · exact hwfG c h1
            · obtain rfl := List.mem_singleton.mp h2; exact hwf_s)
          (fun k hk => by
            by_cases hklt : k < prevG.length
            · simp only [List.getElem_append_left hklt, List.getElem_append_left (by omega : k < prevL.length)]
              exact hinv k hklt
            · have hkeq : k = prevG.length := by simp at hk; omega
              subst hkeq
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
              have hkL : GetElem.getElem (prevL ++ [s'.clause]) prevG.length (by simp [hlen]) = s'.clause := by
                simp [hlen]
              rw [hkL]; exact ⟨hs'_nd, hs'_iff⟩)
          hval.2 hred.2
        refine ⟨?_, fun hne => ?_⟩
        · rw [hdef]; simp only [ldStepsValid, Bool.and_eq_true]
          exact ⟨hs'_val, by simpa [List.append_assoc] using hih.1⟩
        · intro hneL
          have hne2' : s' :: liftGadgetStepsAux C outer.length (prevL ++ [s'.clause]) rest ≠ [] :=
            List.cons_ne_nil _ _
          have hgl_eq : (liftGadgetStepsAux C outer.length prevL (s :: rest)).getLast hneL =
              (s' :: liftGadgetStepsAux C outer.length (prevL ++ [s'.clause]) rest).getLast hne2' := by
            simp only [hdef]
          rw [hgl_eq]
          cases rest with
          | nil =>
              simp only [liftGadgetStepsAux, List.getLast_singleton]
              exact ⟨hs'_nd, hs'_iff⟩
          | cons s₂ ss =>
              have hne2 : s₂ :: ss ≠ [] := List.cons_ne_nil _ _
              have hneL2 : liftGadgetStepsAux C outer.length (prevL ++ [s'.clause]) (s₂ :: ss) ≠ [] := by
                intro h; have := liftGadgetStepsAux_length C outer.length (prevL ++ [s'.clause]) (s₂ :: ss)
                rw [h, List.length_nil] at this; simp at this
              have hgl := hih.2 hne2
              simpa [List.getLast_cons hneL2, List.getLast_cons hne2] using hgl
      cases s with
      | axiomClause B =>
          simp only [LDStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
          have hBC_mem : B ++ C ∈ Ψ.matrix :=
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem hval.1.1⟩)
          have hBC_nt : isNonTaut (B ++ C) = true :=
            isNonTaut_append_disjoint hval.1.2 hntC fun l₁ hl₁ l₂ hl₂ heq =>
              hg_disj_T l₁.var (g.wf_matrix B hval.1.1 l₁ hl₁) (heq ▸ hC_vars l₂ hl₂)
          refine hstep_ok (.axiomClause (B ++ C)) rfl ⟨by simp [LDStep.isValid, hBC_mem, hBC_nt],
            (normLDClause_spec _).1, fun l => ?_⟩
          dsimp only [LDStep.clause]
          rw [mem_normLDClause_of_nonTaut hBC_nt l, mem_normLDClause_of_nonTaut hval.1.2 l]
          simp [ldClauseFromQClause]
      | univRed _ _ _ => simp [LDStep.isReductionless] at hred
      | ldResolve piv iL iR c =>
          have hv1 := hval.1
          dsimp only [LDStep.isValid] at hv1
          cases hGL : prevG[iL]? with
          | none => rw [hGL] at hv1; cases hv1
          | some cL =>
              cases hGR : prevG[iR]? with
              | none => rw [hGL, hGR] at hv1; cases hv1
              | some cR =>
                  have hiL : iL < prevG.length := (List.getElem?_eq_some_iff.mp hGL).1
                  have hiR : iR < prevG.length := (List.getElem?_eq_some_iff.mp hGR).1
                  have hcL_eq : prevG[iL]'hiL = cL := (List.getElem?_eq_some_iff.mp hGL).2
                  have hcR_eq : prevG[iR]'hiR = cR := (List.getElem?_eq_some_iff.mp hGR).2
                  rw [hGL, hGR] at hv1
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv1
                  obtain ⟨⟨⟨⟨⟨⟨hpiv, hpos⟩, hneg⟩, hallL⟩, hallR⟩, hcompat⟩, rfl⟩ := hv1
                  obtain ⟨hndL', hiffL'⟩ := hinv iL hiL
                  obtain ⟨hndR', hiffR'⟩ := hinv iR hiR
                  rw [hcL_eq] at hiffL'; rw [hcR_eq] at hiffR'
                  let cL' := prevL[iL]'(by omega)
                  let cR' := prevL[iR]'(by omega)
                  have hcL'_d : prevL.getD iL [] = cL' := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                  have hcR'_d : prevL.getD iR [] = cR' := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                  have hwfL := hwfG cL (hcL_eq ▸ List.getElem_mem hiL)
                  have hwfR := hwfG cR (hcR_eq ▸ List.getElem_mem hiR)
                  have hpivX : piv ∈ g.varsX := by
                    have hq := beq_iff_eq.mp hpiv
                    have hm := mem_vars_of_quantOf_eq_some hq
                    rw [hg_pref_eq] at hm
                    rcases List.mem_append.mp hm with h1 | h2
                    · exact h1
                    · exfalso; have := (g.quantOf_vars.2 piv h2).2; rw [this] at hq; cases hq
                  have hpiv_allX : piv ∈ Φ.allVarsX := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hpivX⟩
                  have hpiv_nin_T : piv ∉ varsT := hdisjT piv (List.mem_append_left _ hpiv_allX)
                  have hpiv_ex_Ψ : isExistVar Ψ.qprefix piv = true := by simp [isExistVar, hqX piv hpiv_allX]
                  have hposL' : (⟨piv, .pos⟩ : LDLit) ∈ cL' := (hiffL' _).mpr (Or.inl hpos)
                  have hnegR' : (⟨piv, .neg⟩ : LDLit) ∈ cR' := (hiffR' _).mpr (Or.inl hneg)
                  have hndL'' : (cL'.map LDLit.var).Nodup := hndL'
                  have hndR'' : (cR'.map LDLit.var).Nodup := hndR'
                  have hallL' : cL'.all (fun x => x.var != piv || x.pol == .pos) = true := by
                    rw [List.all_eq_true]; intro x hx
                    by_cases hvx : x.var = piv
                    · simp [eq_of_mem_ld_nodup hndL'' hx hposL' hvx]
                    · simp [bne_iff_ne.mpr hvx]
                  have hallR' : cR'.all (fun x => x.var != piv || x.pol == .neg) = true := by
                    rw [List.all_eq_true]; intro x hx
                    by_cases hvx : x.var = piv
                    · simp [eq_of_mem_ld_nodup hndR'' hx hnegR' hvx]
                    · simp [bne_iff_ne.mpr hvx]
                  have hwf_ex' : ∀ (d d' : LDClause),
                      (d'.map LDLit.var).Nodup → ldExistWellFormed g.toPCNF.qprefix d = true →
                      (∀ x ∈ d, x.var ∈ g.varsX ++ g.varsU) →
                      (∀ x, x ∈ d' ↔ x ∈ d ∨ x ∈ ldClauseFromQClause C) →
                      ldExistWellFormed Ψ.qprefix d' = true := by
                    intro d d' hnd' hwfD hvarsD hiffD
                    rw [ldExistWellFormed, List.all_eq_true]; intro x hx
                    by_cases hex : isExistVar Ψ.qprefix x.var = true
                    · have hns : x.pol ≠ .star := by
                        rcases (hiffD x).mp hx with hxD | hxC
                        · rcases List.mem_append.mp (hvarsD x hxD) with hxX | hxU
                          · exact ldExist_no_star hwfD hxD (by simp [isExistVar, (g.quantOf_vars.1 x.var hxX).2])
                          · exfalso
                            have hu := hqU x.var (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hxU⟩)
                            simp [isExistVar, hu] at hex
                        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hxC
                          exact ldLitFromQLit_ne_star q
                      simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne]
                      refine ⟨hns, List.all_eq_true.mpr fun y hy => ?_⟩
                      by_cases hvxy : y.var = x.var
                      · simp [eq_of_mem_ld_nodup hnd' hy hx hvxy]
                      · simp [bne_iff_ne.mpr hvxy]
                    · simp [Bool.eq_false_of_ne_true hex]
                  have hcompat' : ldResolveCompat Ψ.qprefix piv cL' cR' = true := by
                    rw [ldResolveCompat, Bool.and_eq_true, Bool.and_eq_true] at hcompat ⊢
                    refine ⟨⟨?_, hwf_ex' _ _ hndL' hwfL.2.1 (fun x hx => hg_pref_eq ▸ hwfL.2.2 x hx) hiffL'⟩,
                      hwf_ex' _ _ hndR' hwfR.2.1 (fun x hx => hg_pref_eq ▸ hwfR.2.2 x hx) hiffR'⟩
                    rw [List.all_eq_true]; intro x hx
                    rw [List.all_eq_true]; intro y hy
                    by_cases hveq : x.var = y.var
                    · by_cases hvp : x.var = piv
                      · exact ldResolveCompat_pair_eq_piv hveq hvp
                      · rcases (hiffL' x).mp hx with hxL | hxC <;> rcases (hiffR' y).mp hy with hyR | hyC
                        · rcases List.mem_append.mp (hg_pref_eq ▸ hwfL.2.2 x hxL) with hxX | hxU
                          · have hx_allX : x.var ∈ Φ.allVarsX := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hxX⟩
                            have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcompat.1.1 x hxL) y hyR
                            have hgx : isExistVar g.toPCNF.qprefix x.var = true := by
                              simp [isExistVar, (g.quantOf_vars.1 x.var hxX).2]
                            have hΨx : isExistVar Ψ.qprefix x.var = true := by simp [isExistVar, hqX x.var hx_allX]
                            exact ldResolveCompat_pair_exist_transfer h1 hgx hΨx
                          · have hx_allU : x.var ∈ Φ.allVarsU := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hxU⟩
                            have hΨx : isExistVar Ψ.qprefix x.var = false := by simp [isExistVar, hqU x.var hx_allU]
                            have hlt_false : ¬(levelOf Ψ.qprefix x.var < levelOf Ψ.qprefix piv) := by
                              have := hltXU piv hpiv_allX x.var hx_allU; omega
                            exact ldResolveCompat_pair_univ_ge hΨx hlt_false
                        · exfalso; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hyC
                          exact hg_disj_T x.var (hg_pref_eq ▸ hwfL.2.2 x hxL) (hveq ▸ hC_vars q hq)
                        · exfalso; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxC
                          exact hg_disj_T y.var (hg_pref_eq ▸ hwfR.2.2 y hyR) (hveq.symm ▸ hC_vars q hq)
                        · obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hxC
                          obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp hyC
                          have hseq := eq_sign_of_nonTaut hntC hq₁ hq₂ hveq
                          exact ldResolveCompat_pair_qLit hveq hseq
                    · simp [bne_iff_ne.mpr hveq]
                  let op := outer ++ prevL
                  have hgetL' : op[outer.length + iL]? = some cL' := by
                    dsimp only [op]
                    rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
                      List.getElem_append_right (Nat.le_add_right _ _)]
                    simp [cL']
                  have hgetR' : op[outer.length + iR]? = some cR' := by
                    dsimp only [op]
                    rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
                      List.getElem_append_right (Nat.le_add_right _ _)]
                    simp [cR']
                  have hdef : liftGadgetStepsAux C outer.length prevL
                      (.ldResolve piv iL iR (ldMergeClauses cL cR piv) :: rest) =
                      .ldResolve piv (outer.length + iL) (outer.length + iR) (ldMergeClauses cL' cR' piv) ::
                      liftGadgetStepsAux C outer.length (prevL ++ [ldMergeClauses cL' cR' piv]) rest := by
                    rw [liftGadgetStepsAux, hcL'_d, hcR'_d]; rfl
                  have hgetL'' : GetElem?.getElem? (outer ++ prevL) (outer.length + iL) = some cL' := hgetL'
                  have hgetR'' : GetElem?.getElem? (outer ++ prevL) (outer.length + iR) = some cR' := hgetR'
                  refine hstep_ok _ hdef ⟨by
                    simp [LDStep.isValid, hgetL'', hgetR'', hpiv_ex_Ψ, hposL', hnegR',
                      hallL', hallR', hcompat'], (normLDClause_spec _).1, fun x => ?_⟩
                  dsimp only [LDStep.clause]
                  have hiffL'' : ∀ y, y ∈ cL' ↔ y ∈ cL ∨ y ∈ ldClauseFromQClause C := hiffL'
                  have hiffR'' : ∀ y, y ∈ cR' ↔ y ∈ cR ∨ y ∈ ldClauseFromQClause C := hiffR'
                  by_cases hxT : x.var ∈ varsT
                  · have hveq : ∀ y : LDLit, y.var = x.var →
                        (y ∈ cL'.filter (·.var != piv) ++ cR'.filter (·.var != piv) ↔
                          y ∈ ldClauseFromQClause C) := by
                      intro y hyv
                      have hyT : y.var ∈ varsT := hyv ▸ hxT
                      have hyne : (y.var != piv) = true := bne_iff_ne.mpr (fun heq => hpiv_nin_T (heq ▸ hyT))
                      simp only [List.mem_append, List.mem_filter, hyne, and_true, hiffL'' y, hiffR'' y]
                      have hninL : y ∉ cL := fun h => hg_disj_T y.var (hg_pref_eq ▸ hwfL.2.2 y h) hyT
                      have hninR : y ∉ cR := fun h => hg_disj_T y.var (hg_pref_eq ▸ hwfR.2.2 y h) hyT
                      simp [hninL, hninR]
                    rw [ldMergeClauses, mem_normLDClause_iff_of_var_equiv hveq x rfl,
                      mem_normLDClause_of_nonTaut hntC x]
                    have hnin_orig : x ∉ ldMergeClauses cL cR piv := by
                      intro hm
                      obtain ⟨y, hy, hyv⟩ := ((normLDClause_spec _).2.2 x hm).1
                      rcases List.mem_append.mp hy with h1 | h2
                      · exact hg_disj_T y.var (hg_pref_eq ▸ hwfL.2.2 y (List.mem_filter.mp h1).1) (hyv ▸ hxT)
                      · exact hg_disj_T y.var (hg_pref_eq ▸ hwfR.2.2 y (List.mem_filter.mp h2).1) (hyv ▸ hxT)
                    simp [hnin_orig]; exact Iff.rfl
                  · have hveq : ∀ y : LDLit, y.var = x.var →
                        (y ∈ cL'.filter (·.var != piv) ++ cR'.filter (·.var != piv) ↔
                          y ∈ cL.filter (·.var != piv) ++ cR.filter (·.var != piv)) := by
                      intro y hyv
                      have hninC : y ∉ ldClauseFromQClause C := by
                        intro hm; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
                        exact hxT (hyv ▸ hC_vars q hq)
                      simp only [List.mem_append, List.mem_filter, hiffL'' y, hiffR'' y, hninC, or_false]
                    rw [ldMergeClauses, mem_normLDClause_iff_of_var_equiv hveq x rfl]
                    have hninC : x ∉ ldClauseFromQClause C := by
                      intro hm; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
                      exact hxT (hC_vars q hq)
                    simp [ldMergeClauses, hninC]

/-- Linearize a `PropTreeResDeriv` directly over arbitrary DAG `RedlessLDQResProof` gadget proofs,
returning the emitted step list and the final clause. -/
private def liftPropTreeDAG {n : Nat} (cs : List QClause) (hcs : cs.length = n)
    (gSteps : Fin n → List LDStep) (base : Nat) :
    PropTreeResDeriv n → List LDStep × LDClause
  | .critLeaf i _ =>
      let ls := liftGadgetStepsAux (cs[i.val]'(hcs ▸ i.isLt)) base [] (gSteps i)
      (ls, (ls.getLast?).map LDStep.clause |>.getD [])
  | .remLeaf d =>
      ([.axiomClause d], normLDClause (ldClauseFromQClause d))
  | .resolve piv l r _ =>
      let (ls, cL) := liftPropTreeDAG cs hcs gSteps base l
      let (rs, cR) := liftPropTreeDAG cs hcs gSteps (base + ls.length) r
      let cNew := ldMergeClauses cL cR piv
      (ls ++ rs ++ [.ldResolve piv (base + ls.length - 1) (base + ls.length + rs.length - 1) cNew], cNew)

private theorem liftPropTreeDAG_spec {n : Nat} (Φ : DisjointGadgetFamily n)
    (cs ds : List QClause) (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT)
    (gProofs : ∀ i : Fin n, RedlessLDQResProof (Φ.gadgets i).toPCNF)
    (R : PropTreeResDeriv n) :
    let Ψ := chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
    ∀ (outer : List LDClause),
      R.isValid cs ds hcs_len = true →
      R.DisjointCriticalCones →
      let out := liftPropTreeDAG cs hcs_len (fun i => (gProofs i).steps) outer.length R
      out.1 ≠ [] ∧
      out.1.length ≤ R.size + (R.criticalCone.map fun i => (gProofs i).size).sum ∧
      out.1.all LDStep.isReductionless = true ∧
      ldStepsValid Ψ outer out.1 = true ∧
      (∀ hne : out.1 ≠ [], (out.1.getLast hne).clause = out.2) ∧
      (out.2.map LDLit.var).Nodup ∧
      (∀ l : LDLit, l.var ∈ varsT → (l ∈ out.2 ↔ l ∈ ldClauseFromQClause R.clause)) ∧
      (∀ l ∈ out.2, l.var ∈ varsT ∨ ∃ i ∈ R.criticalCone, l.var ∈ (Φ.gadgets i).varsU) := by
  intro Ψ
  have hchi_q := chi_quantOf_blocks Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
  have hqX : ∀ x ∈ Φ.allVarsX, quantOf Ψ.qprefix x = some .exist := hchi_q.1
  have hqU : ∀ u ∈ Φ.allVarsU, quantOf Ψ.qprefix u = some .univ := hchi_q.2.1
  have hqT : ∀ t ∈ varsT, quantOf Ψ.qprefix t = some .exist := hchi_q.2.2.1
  induction R with
  | critLeaf i c =>
      intro outer hv _
      simp only [PropTreeResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨rfl, hntC⟩ := hv
      have hsp := liftGadgetStepsAux_spec Φ cs ds hcs_len varsT hndT hdisjT hwf_chi i hntC outer
        (gProofs i).steps [] [] rfl (fun _ h => by cases h) (fun _ h => by cases h)
        (gProofs i).valid (gProofs i).no_univRed
      let ls := liftGadgetStepsAux (cs[i.val]'(hcs_len ▸ i.isLt)) outer.length [] (gProofs i).steps
      have hlen_ls : ls.length = (gProofs i).size :=
        liftGadgetStepsAux_length _ _ [] (gProofs i).steps
      have hne_ls : ls ≠ [] := by
        intro h; rw [h, List.length_nil] at hlen_ls
        exact (gProofs i).nonempty (List.eq_nil_of_length_eq_zero hlen_ls.symm)
      have hlast_opt : (ls.getLast?.map LDStep.clause).getD [] = (ls.getLast hne_ls).clause := by
        rw [List.getLast?_eq_some_getLast hne_ls]; rfl
      have hgl_sp := hsp.2 (gProofs i).nonempty
      have hg_pure : ∀ l ∈ ((gProofs i).steps.getLast (gProofs i).nonempty).clause,
          l.var ∈ (Φ.gadgets i).varsU := by
        have hstep_wf : ∀ (ss : List LDStep) (prev : List LDClause),
            (∀ cl ∈ prev, (cl.map LDLit.var).Nodup ∧
              ldExistWellFormed (Φ.gadgets i).toPCNF.qprefix cl = true ∧
              ∀ l ∈ cl, l.var ∈ prefixVars (Φ.gadgets i).toPCNF.qprefix) →
            ldStepsValid (Φ.gadgets i).toPCNF prev ss = true →
            ∀ s ∈ ss, ∀ l ∈ s.clause, l.var ∈ prefixVars (Φ.gadgets i).toPCNF.qprefix := by
          intro ss; induction ss with
          | nil => intro _ _ _ _ h; cases h
          | cons s0 rs ihs =>
              intro prev hprev hv0 s hs
              simp only [ldStepsValid, Bool.and_eq_true] at hv0
              have hw0 := ldStep_preserves_wf hprev hv0.1
              rcases List.mem_cons.mp hs with rfl | hrs
              · exact hw0.2.2
              · exact ihs (prev ++ [s0.clause]) (fun cl hcl => by
                  rcases List.mem_append.mp hcl with h1 | h2
                  · exact hprev cl h1
                  · obtain rfl := List.mem_singleton.mp h2; exact hw0) hv0.2 s hrs
        intro l hl
        have hm := hstep_wf (gProofs i).steps [] (fun _ h => by cases h) (gProofs i).valid
          ((gProofs i).steps.getLast (gProofs i).nonempty) (List.getLast_mem _) l hl
        have hmap : prefixVars (Φ.gadgets i).toPCNF.qprefix =
            (Φ.gadgets i).varsX ++ (Φ.gadgets i).varsU := by
          simp only [Sigma2Gadget.toPCNF, sigma2Prefix, prefixVars, List.map_append, List.map_map]
          congr 1 <;> exact List.map_id'' (fun _ => rfl) _
        rw [hmap] at hm
        rcases List.mem_append.mp hm with hx | hmemU
        · exfalso
          have hu := (List.all_eq_true.mp (gProofs i).concludes_pureUniv) l hl
          have hqx := ((Φ.gadgets i).quantOf_vars.1 l.var hx).2
          simp [isUnivVar, hqx] at hu
        · exact hmemU
      refine ⟨hne_ls, (by
        simp only [liftPropTreeDAG, PropTreeResDeriv.size, PropTreeResDeriv.criticalCone,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        change ls.length ≤ _; omega),
        liftGadgetStepsAux_reductionless _ _ [] _ (gProofs i).no_univRed,
        (by dsimp only [liftPropTreeDAG]; simpa only [List.append_nil] using hsp.1),
        fun _ => hlast_opt.symm,
        (by dsimp only [liftPropTreeDAG]; rw [hlast_opt]; exact hgl_sp.1),
        fun l hlT => ?_, fun l hl => ?_⟩
      · dsimp only [liftPropTreeDAG]; rw [hlast_opt, hgl_sp.2 l]
        have hnin : l ∉ ((gProofs i).steps.getLast (gProofs i).nonempty).clause := fun hm =>
          hdisjT l.var (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨i, List.mem_finRange i, hg_pure l hm⟩)) hlT
        simp [hnin, PropTreeResDeriv.clause]
      · dsimp only [liftPropTreeDAG] at hl; rw [hlast_opt] at hl
        rcases (hgl_sp.2 l).mp hl with hg | hC
        · exact Or.inr ⟨i, List.mem_cons_self, hg_pure l hg⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hC
          exact Or.inl (hwf_chi _ (List.mem_append_left ds (List.getElem_mem (hcs_len ▸ i.isLt))) q hq)
  | remLeaf d =>
      intro outer hv _
      simp only [PropTreeResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hd_mem : d ∈ Ψ.matrix := List.mem_append_right _ hv.1
      refine ⟨List.cons_ne_nil _ _, by simp [liftPropTreeDAG, PropTreeResDeriv.size,
        PropTreeResDeriv.criticalCone], rfl,
        by simp [liftPropTreeDAG, ldStepsValid, LDStep.isValid, hd_mem, hv.2],
        fun _ => rfl, (normLDClause_spec _).1,
        fun l _ => mem_normLDClause_of_nonTaut hv.2 l,
        fun l hl => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((mem_normLDClause_of_nonTaut hv.2 l).mp hl)
          exact Or.inl (hwf_chi d (List.mem_append_right cs hv.1) q hq)⟩
  | resolve piv l r c ihl ihr =>
      intro outer hv hcone
      simp only [PropTreeResDeriv.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨⟨hlv, hrv⟩, hpL⟩, hpR⟩, hsubL⟩, hsubR⟩, hsubC⟩, hnt⟩ := hv
      obtain ⟨hconeL, hconeR, hcone_disj⟩ := List.nodup_append.mp hcone
      obtain ⟨hneL, hlenL, hredL, hvalL, hlastL, hndL, hTiffL, hvarsL⟩ := ihl outer hlv hconeL
      let outL := liftPropTreeDAG cs hcs_len (fun i => (gProofs i).steps) outer.length l
      let outer2 := outer ++ outL.1.map LDStep.clause
      have hlen_o2 : outer2.length = outer.length + outL.1.length := by simp [outer2]
      obtain ⟨hneR, hlenR, hredR, hvalR, hlastR, hndR, hTiffR, hvarsR⟩ := ihr outer2 hrv hconeR
      rw [hlen_o2] at hneR hlenR hredR hvalR hlastR hndR hTiffR hvarsR
      let outR := liftPropTreeDAG cs hcs_len (fun i => (gProofs i).steps) (outer.length + outL.1.length) r
      have hpivT : piv ∈ varsT := propTreeResDeriv_vars hwf_chi l hlv ⟨piv, true⟩ hpL
      have hpiv_ex : isExistVar Ψ.qprefix piv = true := by simp [isExistVar, hqT piv hpivT]
      have hposL : (⟨piv, .pos⟩ : LDLit) ∈ outL.2 :=
        (hTiffL ⟨piv, .pos⟩ hpivT).mpr (List.mem_map.mpr ⟨⟨piv, true⟩, hpL, rfl⟩)
      have hnegR : (⟨piv, .neg⟩ : LDLit) ∈ outR.2 :=
        (hTiffR ⟨piv, .neg⟩ hpivT).mpr (List.mem_map.mpr ⟨⟨piv, false⟩, hpR, rfl⟩)
      have hallL : outL.2.all (fun x => x.var != piv || x.pol == .pos) = true := by
        rw [List.all_eq_true]; intro x hx
        by_cases hvx : x.var = piv
        · simp [eq_of_mem_ld_nodup hndL hx hposL hvx]
        · simp [bne_iff_ne.mpr hvx]
      have hallR : outR.2.all (fun x => x.var != piv || x.pol == .neg) = true := by
        rw [List.all_eq_true]; intro x hx
        by_cases hvx : x.var = piv
        · simp [eq_of_mem_ld_nodup hndR hx hnegR hvx]
        · simp [bne_iff_ne.mpr hvx]
      have hwf_ex : ∀ (d : LDClause) (cQ : QClause) (cone : List (Fin n)),
          (d.map LDLit.var).Nodup →
          (∀ x, x.var ∈ varsT → (x ∈ d ↔ x ∈ ldClauseFromQClause cQ)) →
          (∀ x ∈ d, x.var ∈ varsT ∨ ∃ i ∈ cone, x.var ∈ (Φ.gadgets i).varsU) →
          ldExistWellFormed Ψ.qprefix d = true := by
        intro d cQ cone hnd hTiff hvars
        rw [ldExistWellFormed, List.all_eq_true]; intro x hx
        by_cases hex : isExistVar Ψ.qprefix x.var = true
        · rcases hvars x hx with hxT | ⟨i, _, hxU⟩
          · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ((hTiff x hxT).mp hx)
            simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne]
            refine ⟨ldLitFromQLit_ne_star q, List.all_eq_true.mpr fun y hy => ?_⟩
            by_cases hvxy : y.var = q.var
            · simp [eq_of_mem_ld_nodup hnd hy hx hvxy]
            · simp [ldLitFromQLit, bne_iff_ne.mpr hvxy]
          · exfalso
            have hu := hqU x.var (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hxU⟩)
            simp [isExistVar, hu] at hex
        · simp [Bool.eq_false_of_ne_true hex]
      have hcompat : ldResolveCompat Ψ.qprefix piv outL.2 outR.2 = true := by
        rw [ldResolveCompat, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨?_, hwf_ex _ l.clause l.criticalCone hndL hTiffL hvarsL⟩,
          hwf_ex _ r.clause r.criticalCone hndR hTiffR hvarsR⟩
        rw [List.all_eq_true]; intro x hx
        rw [List.all_eq_true]; intro y hy
        by_cases hveq : x.var = y.var
        · by_cases hvp : x.var = piv
          · exact ldResolveCompat_pair_eq_piv hveq hvp
          · rcases hvarsL x hx with hxT | ⟨i, hi, hxU⟩
            · have hyT : y.var ∈ varsT := hveq ▸ hxT
              obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp ((hTiffL x hxT).mp hx)
              obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp ((hTiffR y hyT).mp hy)
              have hq₁c : q₁ ∈ c := by
                have h1 := (List.all_eq_true.mp hsubL) q₁ hq₁
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
                exact h1.resolve_left (fun heq => hvp (congrArg QLit.var heq))
              have hq₂c : q₂ ∈ c := by
                have h2 := (List.all_eq_true.mp hsubR) q₂ hq₂
                simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
                exact h2.resolve_left (fun heq => hvp (hveq.trans (congrArg QLit.var heq)))
              have hseq := eq_sign_of_nonTaut hnt hq₁c hq₂c hveq
              exact ldResolveCompat_pair_qLit hveq hseq
            · exfalso
              rcases hvarsR y hy with hyT | ⟨j, hj, hyU⟩
              · exact hdisjT x.var (List.mem_append_right _ (List.mem_flatMap.mpr
                  ⟨i, List.mem_finRange i, hxU⟩)) (hveq ▸ hyT)
              · have hij : i ≠ j := fun heq => hcone_disj i hi j hj heq
                exact Φ.disjoint i j hij x.var (List.mem_append_right _ hxU)
                  (List.mem_append_right _ (hveq ▸ hyU))
        · simp [bne_iff_ne.mpr hveq]
      let prevAll := outer ++ (outL.1 ++ outR.1).map LDStep.clause
      have hL_pos := List.length_pos_of_ne_nil hneL
      have hR_pos := List.length_pos_of_ne_nil hneR
      have hgetL : prevAll[outer.length + outL.1.length - 1]? = some outL.2 := by
        have hpa : prevAll = outer2 ++ outR.1.map LDStep.clause := by
          simp [prevAll, outer2, List.map_append, List.append_assoc]
        have hL_pos' : 0 < outL.1.length := hL_pos
        rw [hpa, List.getElem?_eq_getElem (by rw [List.length_append, hlen_o2]; omega),
          List.getElem_append_left (by rw [hlen_o2]; omega),
          List.getElem_append_right (by omega)]
        have hsub : outer.length + outL.1.length - 1 - outer.length = outL.1.length - 1 := by omega
        simp only [hsub, List.getElem_map]
        rw [← List.getLast_eq_getElem hneL]
        exact congrArg some (hlastL hneL)
      have hgetR : prevAll[outer.length + outL.1.length + outR.1.length - 1]? = some outR.2 := by
        have hpa : prevAll = outer2 ++ outR.1.map LDStep.clause := by
          simp [prevAll, outer2, List.map_append, List.append_assoc]
        have hR_pos' : 0 < outR.1.length := hR_pos
        rw [hpa, List.getElem?_eq_getElem (by rw [List.length_append, hlen_o2, List.length_map]; omega),
          List.getElem_append_right (by rw [hlen_o2]; omega)]
        have hsub : outer.length + outL.1.length + outR.1.length - 1 - outer2.length =
            outR.1.length - 1 := by rw [hlen_o2]; omega
        simp only [hsub, List.getElem_map]
        rw [← List.getLast_eq_getElem hneR]
        exact congrArg some (hlastR hneR)
      have hval12 : ldStepsValid Ψ outer (outL.1 ++ outR.1) = true :=
        ldStepsValid_append hvalL hvalR
      have hval_last : (LDStep.ldResolve piv (outer.length + outL.1.length - 1)
          (outer.length + outL.1.length + outR.1.length - 1)
          (ldMergeClauses outL.2 outR.2 piv)).isValid Ψ prevAll = true := by
        simp [LDStep.isValid, hgetL, hgetR, hpiv_ex, hposL, hnegR, hallL, hallR, hcompat]
      have hval_all : ldStepsValid Ψ outer
          (outL.1 ++ outR.1 ++ [.ldResolve piv (outer.length + outL.1.length - 1)
            (outer.length + outL.1.length + outR.1.length - 1)
            (ldMergeClauses outL.2 outR.2 piv)]) = true :=
        ldStepsValid_append hval12 (by simpa [ldStepsValid, prevAll] using hval_last)
      refine ⟨by simp [liftPropTreeDAG],
        (by
          simp only [liftPropTreeDAG, List.length_append, List.length_singleton,
            PropTreeResDeriv.size, PropTreeResDeriv.criticalCone, List.map_append, List.sum_append]
          have hlenL' : outL.1.length ≤ l.size + (l.criticalCone.map fun i => (gProofs i).size).sum := hlenL
          have hlenR' : outR.1.length ≤ r.size + (r.criticalCone.map fun i => (gProofs i).size).sum := hlenR
          change outL.1.length + outR.1.length + 1 ≤ _
          omega),
        (by
          simp only [liftPropTreeDAG, List.all_append, List.all_cons, List.all_nil,
            LDStep.isReductionless, Bool.and_true, Bool.and_eq_true]
          exact ⟨hredL, hredR⟩),
        hval_all, fun _ => by simp [liftPropTreeDAG, LDStep.clause],
        (normLDClause_spec _).1, fun x hxT => ?_, fun x hx => ?_⟩
      · have hntL := propTreeResDeriv_nonTaut hlv
        have hntR := propTreeResDeriv_nonTaut hrv
        have hTiffL' : ∀ y : LDLit, y.var ∈ varsT → (y ∈ outL.2 ↔ y ∈ ldClauseFromQClause l.clause) := hTiffL
        have hTiffR' : ∀ y : LDLit, y.var ∈ varsT → (y ∈ outR.2 ↔ y ∈ ldClauseFromQClause r.clause) := hTiffR
        have hveq : ∀ y : LDLit, y.var = x.var →
            (y ∈ outL.2.filter (·.var != piv) ++ outR.2.filter (·.var != piv) ↔
              y ∈ ldClauseFromQClause c) := by
          intro y hyv
          have hyT : y.var ∈ varsT := hyv ▸ hxT
          simp only [List.mem_append, List.mem_filter, hTiffL' y hyT, hTiffR' y hyT]
          constructor
          · rintro (⟨h1, hne⟩ | ⟨h2, hne⟩)
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
              have h1' := (List.all_eq_true.mp hsubL) q hq
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h1'
              exact List.mem_map_of_mem
                (h1'.resolve_left (fun heq => (bne_iff_ne.mp hne) (congrArg QLit.var heq)))
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
              have h2' := (List.all_eq_true.mp hsubR) q hq
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h2'
              exact List.mem_map_of_mem
                (h2'.resolve_left (fun heq => (bne_iff_ne.mp hne) (congrArg QLit.var heq)))
          · intro h1
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
            have hc' := (List.all_eq_true.mp hsubC) q hq
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc'
            rcases hc' with ⟨hqL', hqne⟩ | ⟨hqR', hqne⟩
            · have hvne : q.var ≠ piv := fun hveq => by
                have hs := eq_sign_of_nonTaut hntL hqL' hpL hveq
                exact hqne (by cases q; dsimp at hveq hs; subst hveq hs; rfl)
              exact Or.inl ⟨List.mem_map_of_mem hqL', bne_iff_ne.mpr hvne⟩
            · have hvne : q.var ≠ piv := fun hveq => by
                have hs := eq_sign_of_nonTaut hntR hqR' hpR hveq
                exact hqne (by cases q; dsimp at hveq hs; subst hveq hs; rfl)
              exact Or.inr ⟨List.mem_map_of_mem hqR', bne_iff_ne.mpr hvne⟩
        dsimp only [liftPropTreeDAG, PropTreeResDeriv.clause]
        change x ∈ ldMergeClauses outL.2 outR.2 piv ↔ _
        rw [ldMergeClauses, mem_normLDClause_iff_of_var_equiv hveq x rfl,
          mem_normLDClause_of_nonTaut hnt x]
      · dsimp only [liftPropTreeDAG] at hx
        change x ∈ ldMergeClauses outL.2 outR.2 piv at hx
        obtain ⟨y, hy, hyv⟩ := ((normLDClause_spec _).2.2 x hx).1
        rcases List.mem_append.mp hy with h1 | h2
        · rcases hvarsL y (List.mem_filter.mp h1).1 with hyT | ⟨i, hi, hyU⟩
          · exact Or.inl (hyv ▸ hyT)
          · exact Or.inr ⟨i, List.mem_append_left _ hi, hyv ▸ hyU⟩
        · rcases hvarsR y (List.mem_filter.mp h2).1 with hyT | ⟨j, hj, hyU⟩
          · exact Or.inl (hyv ▸ hyT)
          · exact Or.inr ⟨j, List.mem_append_right _ hj, hyv ▸ hyU⟩

/-- **SB '22 Theorem 25 (General DAG Reductionless `LD-Q-Res` from `Q-Res` Gadget Proofs,
Repaired for `[SB22-E6]`):**
Given arbitrary DAG `QResProof` refutations of the `n` gadgets (compiled via Footnote 3) and a
`PropTreeResProof` `R` of `cs ++ ds` with `DisjointCriticalCones`, `chiGadgetCompose` admits a
`RedlessLDQResProof` of size `≤ R.size + ∑_{i < n} (qProofs i).size`. -/
def sb22_theorem25_redlessLDQRes_of_qRes {n : Nat} (Φ : DisjointGadgetFamily n)
    (cs ds : List QClause) (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT)
    (qProofs : ∀ i : Fin n, QResProof (Φ.gadgets i).toPCNF)
    (R : PropTreeResProof cs ds hcs_len) :
    RedlessLDQResProof (chiGadgetCompose Φ cs ds hcs_len varsT hndT hdisjT hwf_chi) :=
  let gProofs := fun i => sigma2_qRes_to_redlessLDQRes (qProofs i)
  have hsp := liftPropTreeDAG_spec Φ cs ds hcs_len varsT hndT hdisjT hwf_chi gProofs R.root
    [] R.valid R.disjoint_cones
  have hq := chi_quantOf_blocks Φ cs ds hcs_len varsT hndT hdisjT hwf_chi
  let out := liftPropTreeDAG cs hcs_len (fun i => (gProofs i).steps) 0 R.root
  { steps := out.1
    nonempty := hsp.1
    valid := hsp.2.2.2.1
    no_univRed := hsp.2.2.1
    concludes_pureUniv := by
      have hlast : (out.1.getLast hsp.1).clause = out.2 := hsp.2.2.2.2.1 hsp.1
      rw [hlast, ldClausePureUniv, List.all_eq_true]
      intro l hl
      rcases hsp.2.2.2.2.2.2.2 l hl with hlT | ⟨i, _, hlU⟩
      · exfalso
        have hm := (hsp.2.2.2.2.2.2.1 l hlT).mp hl
        rw [R.concludes_empty] at hm
        cases hm
      · simp [isUnivVar, hq.2.1 l.var (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hlU⟩)] }

/-- Exact size upper bound for `sb22_theorem25_redlessLDQRes_of_qRes`. -/
theorem sb22_theorem25_redlessLDQRes_of_qRes_size_le {n : Nat} (Φ : DisjointGadgetFamily n)
    (cs ds : List QClause) (hcs_len : cs.length = n) (varsT : List Nat) (hndT : varsT.Nodup)
    (hdisjT : ∀ v ∈ Φ.allVarsX ++ Φ.allVarsU, v ∉ varsT)
    (hwf_chi : ∀ c ∈ cs ++ ds, ∀ l ∈ c, l.var ∈ varsT)
    (qProofs : ∀ i : Fin n, QResProof (Φ.gadgets i).toPCNF)
    (R : PropTreeResProof cs ds hcs_len) :
    (sb22_theorem25_redlessLDQRes_of_qRes Φ cs ds hcs_len varsT hndT hdisjT hwf_chi qProofs R).size ≤
      R.size + ((List.finRange n).map fun i => (qProofs i).size).sum := by
  let gProofs := fun i => sigma2_qRes_to_redlessLDQRes (qProofs i)
  have hsp := liftPropTreeDAG_spec Φ cs ds hcs_len varsT hndT hdisjT hwf_chi gProofs R.root
    [] R.valid R.disjoint_cones
  have hsum_le : ((List.finRange n).map fun i => (gProofs i).size).sum ≤
      ((List.finRange n).map fun i => (qProofs i).size).sum := by
    have hgen : ∀ (xs : List (Fin n)), (xs.map fun i => (gProofs i).size).sum ≤
        (xs.map fun i => (qProofs i).size).sum := by
      intro xs; induction xs with
      | nil => exact Nat.le_refl 0
      | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (sigma2_qRes_to_redlessLDQRes_size_le (qProofs x)) ih
    exact hgen (List.finRange n)
  exact Nat.le_trans hsp.2.1 (Nat.add_le_add_left
    (Nat.le_trans (sum_nodup_fin_le_finRange (fun i => (gProofs i).size)
      R.root.criticalCone R.disjoint_cones) hsum_le) R.size)


end PNP.SB22ReductionlessLDQResTheoremCore
