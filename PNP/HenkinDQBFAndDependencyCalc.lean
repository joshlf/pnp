/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFProofComplexityCore

/-!
# Henkin-Quantifier Dependency QBF (`DQBF`), Skolem Semantics, and Dependency Calculi

This module formalizes Dependency Quantified Boolean Formulas (`DQBF`) with explicit Henkin
dependency sets (Peterson–Reif–Azhar *FOCS 1979* / *Comput. Math. Appl.* 2001; Balabanov–Chiang–Jiang
*J. Artif. Intell. Res.* 2014; Beyersdorff–Blinkhorn–Mahajan *ICALP 2019* / *LMCS* 17(2), 2021)
together with faithful prenex embedding, decidable truth-table semantics, sound dependency-aware
refutation calculi (`DQ-Res`, `DQU-Res`, and complete `DQ-∀Exp+Res`), and an explicit non-linear
Henkin family separating dependency-aware expansion from `DQ-Res` and showing that dependency-blind
`Q-Res` universal reduction is unsound on `DQBF`.

## Main results

1. **Henkin `DQBF` semantics (`DQBF`, `DQBFTrue`, `DQBFFalse`):**
   each existential variable `y` carries an explicit dependency set `D(y) ⊆ univVars`; a `DQBF`
   is true iff there exist Skolem functions `f y` depending solely on `D(y)` that satisfy the
   matrix on every universal assignment.
2. **Faithful linear-prefix embedding (`prenexQBF_to_dqbf_iff`):**
   `pcnfToDQBF Φ` sets `D(y)` to the universal variables preceding `y` in `Φ.qprefix` (producing
   nested dependencies `D(y₁) ⊆ D(y₂)` along the prefix) and satisfies
   `DQBFTrue (pcnfToDQBF Φ) ↔ evalPCNF Φ = true`.
3. **Skolem truth-table bound & decidability (`dqbf_skolem_table_bound`, `evalDQBFBool_eq_true_iff`):**
   Skolem functions factor through binary truth tables of length `2 ^ |D(y)| ≤ 2 ^ |univVars|`
   (giving `NEXP` / `coNEXP` witness verification and computable `Decidable (DQBFTrue Φ)`).
4. **Dependency-aware refutation calculi (`DQResProof`, `DQUResProof`, `DQForallExpResProof`):**
   - `dqres_sound` and `dqures_sound`: dependency-respecting `∀-red` (`u ∉ D(y)` for every
     existential `y` in the clause) is sound for `DQBF`.
   - `dqForallExpRes_sound` and `dqForallExpRes_complete`: annotating existentials `y^{α|_{D(y)}}`
     yields a sound and refutationally complete expansion-resolution calculus for `DQBF`.
5. **Non-linear Henkin dependencies & unsoundness of naive `Q-Res`:**
   - `nonLinearEqDQBF n`: explicit `(4n + 2)`-clause false `DQBF` with incomparable dependency
     sets `D(y) = {x₀, …, x_{n-1}}` and `D(w) = {z₀, …, z_{n-1}}`.
   - `nonLinearEqDQBF_false`, `nonLinearEqDQBF_prenex_linearizations_true`: false under Henkin
     semantics yet true under every prenex linearization putting `y` after `z` or `w` after `x`.
   - `dqres_incomplete_on_nonLinearEqDQBF` vs. `dqForallExpRes_complete`: dependency-aware `DQ-Res`
     cannot refute `nonLinearEqDQBF n`, whereas `DQForallExpResProof` is refutationally complete.
   - `naive_qres_unsound_on_dqbf`: dependency-blind `Q-Res` universal reduction falsely derives the
     empty clause on the true non-linear formula `nonLinearEqTrueDQBF n`.
-/

namespace PNP.HenkinDQBFAndDependencyCalc

open PNP.QBFProofComplexityCore
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Henkin `DQBF` Syntax and Skolem Semantics -/

/-- Closed Dependency Quantified Boolean Formula (`DQBF`) with disjoint duplicate-free sets of
universal variables `univVars` and existential variables `existVars`, and explicit Henkin
dependency sets `depSet y ⊆ univVars` for each existential variable `y`. -/
structure DQBF where
  univVars : List Nat
  existVars : List Nat
  depSet : Nat → List Nat
  matrix : List QClause
  wf_univ : univVars.Nodup
  wf_exist : existVars.Nodup
  wf_disjoint : ∀ v, v ∈ univVars → v ∉ existVars
  wf_deps : ∀ y ∈ existVars, (depSet y).Nodup ∧ ∀ u ∈ depSet y, u ∈ univVars
  wf_matrix : ∀ c ∈ matrix, ∀ l ∈ c, l.var ∈ univVars ∨ l.var ∈ existVars

/-- Play assignment determined by existential Skolem family `f` and universal assignment `α`. -/
def DQBF.skolemPlay (Φ : DQBF) (f : Nat → QAssign → Bool) (α : QAssign) : QAssign :=
  fun v => if v ∈ Φ.existVars then f v α else α v

/-- Skolem family `f` respects the Henkin dependency sets of `Φ`: for every `y ∈ Φ.existVars`,
`f y α` depends only on `α u` for `u ∈ Φ.depSet y`. -/
def RespectsHenkinDeps (Φ : DQBF) (f : Nat → QAssign → Bool) : Prop :=
  ∀ y ∈ Φ.existVars, ∀ α₁ α₂ : QAssign,
    (∀ u ∈ Φ.depSet y, α₁ u = α₂ u) → f y α₁ = f y α₂

/-- Henkin Skolem semantics: `Φ` is true iff there exists a dependency-respecting Skolem family
satisfying `Φ.matrix` for every universal assignment `α`. -/
def DQBFTrue (Φ : DQBF) : Prop :=
  ∃ f : Nat → QAssign → Bool, RespectsHenkinDeps Φ f ∧
    ∀ α : QAssign, evalMatrix Φ.matrix (Φ.skolemPlay f α) = true

/-- Falsity of a `DQBF`. -/
def DQBFFalse (Φ : DQBF) : Prop := ¬ DQBFTrue Φ

/-- On existential variables, `skolemPlay` evaluates `f`. -/
theorem DQBF.skolemPlay_exist {Φ : DQBF} (f : Nat → QAssign → Bool) (α : QAssign) {y : Nat}
    (hy : y ∈ Φ.existVars) : Φ.skolemPlay f α y = f y α := by
  simp only [DQBF.skolemPlay, hy, ↓reduceIte]

/-- On non-existential (in particular, universal) variables, `skolemPlay` evaluates `α`. -/
theorem DQBF.skolemPlay_non_exist {Φ : DQBF} (f : Nat → QAssign → Bool) (α : QAssign) {u : Nat}
    (hu : u ∉ Φ.existVars) : Φ.skolemPlay f α u = α u := by
  simp only [DQBF.skolemPlay, hu, ↓reduceIte]

/-! ## Section 2: Faithful Linear-Prefix Embedding (`PCNF ↪ DQBF`) -/

private theorem nodup_map_filter_snd {P : Prefix} (p : Quant × Nat → Bool)
    (hnd : (prefixVars P).Nodup) : ((P.filter p).map Prod.snd).Nodup := by
  induction P with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
      cases hpa : p a
      · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]
        exact ih hrest
      · simp only [List.filter_cons, hpa, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hrest⟩
        obtain ⟨x, hx, hx2⟩ := List.mem_map.mp hm
        exact ha (hx2 ▸ List.mem_map_of_mem (List.mem_filter.mp hx).1)

private theorem mem_filter_map_snd {P : Prefix} {p : Quant × Nat → Bool} {v : Nat} :
    v ∈ (P.filter p).map Prod.snd ↔ ∃ q, (q, v) ∈ P ∧ p (q, v) = true := by
  simp only [List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨q, w, ⟨hm, hp⟩, rfl⟩; exact ⟨q, hm, hp⟩
  · rintro ⟨q, hm, hp⟩; exact ⟨q, v, ⟨hm, hp⟩, rfl⟩

private theorem quantOf_eq_of_mem_nodup {P : Prefix} (hnd : (prefixVars P).Nodup)
    {q : Quant} {v : Nat} (hm : (q, v) ∈ P) : quantOf P v = some q := by
  induction P with
  | nil => cases hm
  | cons hd rest ih =>
      rcases hd with ⟨q', w⟩
      obtain ⟨hw, hrest⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hm with h | h
      · cases h; simp [quantOf]
      · have hvw : v ≠ w := fun he => hw (he ▸ List.mem_map.mpr ⟨(q, v), h, rfl⟩)
        simp only [quantOf, hvw, ↓reduceIte]
        exact ih hrest h

private theorem mem_of_quantOf_eq_some {P : Prefix} {q : Quant} {v : Nat}
    (h : quantOf P v = some q) : (q, v) ∈ P := by
  induction P with
  | nil => cases h
  | cons hd rest ih =>
      rcases hd with ⟨q', w⟩
      simp only [quantOf] at h
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · simp only [hvw, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- Embed a closed prenex `PCNF` into `DQBF` by assigning to each existential variable `y` the
set of universal variables preceding `y` in `Φ.qprefix`. -/
def pcnfToDQBF (Φ : PCNF) : DQBF where
  univVars := (Φ.qprefix.filter fun p => p.1 == .univ).map Prod.snd
  existVars := (Φ.qprefix.filter fun p => p.1 == .exist).map Prod.snd
  depSet y := (Φ.qprefix.filter fun p =>
    (p.1 == .univ) && decide (levelOf Φ.qprefix p.2 < levelOf Φ.qprefix y)).map Prod.snd
  matrix := Φ.matrix
  wf_univ := nodup_map_filter_snd _ Φ.wf_prefix
  wf_exist := nodup_map_filter_snd _ Φ.wf_prefix
  wf_disjoint := by
    intro v hu he
    obtain ⟨qu, hmu, hpu⟩ := mem_filter_map_snd.mp hu
    obtain ⟨qe, hme, hpe⟩ := mem_filter_map_snd.mp he
    have h1 := quantOf_eq_of_mem_nodup Φ.wf_prefix hmu
    have h2 := quantOf_eq_of_mem_nodup Φ.wf_prefix hme
    have hqu : qu = .univ := by simpa using hpu
    have hqe : qe = .exist := by simpa using hpe
    rw [hqu] at h1
    rw [hqe] at h2
    rw [h1] at h2
    cases h2
  wf_deps := by
    intro y _
    refine ⟨nodup_map_filter_snd _ Φ.wf_prefix, fun u hu => ?_⟩
    obtain ⟨q, hm, hp⟩ := mem_filter_map_snd.mp hu
    rw [Bool.and_eq_true] at hp
    exact mem_filter_map_snd.mpr ⟨q, hm, hp.1⟩
  wf_matrix := by
    intro c hc l hl
    have hm := Φ.wf_matrix c hc l hl
    obtain ⟨p, hpP, hp2⟩ := List.mem_map.mp hm
    rcases p with ⟨q, w⟩
    dsimp only at hp2; subst hp2
    cases q with
    | univ => exact Or.inl (mem_filter_map_snd.mpr ⟨.univ, hpP, rfl⟩)
    | exist => exact Or.inr (mem_filter_map_snd.mpr ⟨.exist, hpP, rfl⟩)

/-- Nested dependency property of prenex QBFs: along `Φ.qprefix`, inner existentials inherit
all dependencies of outer existentials (`D(y₁) ⊆ D(y₂)` whenever `levelOf y₁ ≤ levelOf y₂`). -/
theorem pcnfToDQBF_nested_deps (Φ : PCNF) {y₁ y₂ : Nat}
    (hlev : levelOf Φ.qprefix y₁ ≤ levelOf Φ.qprefix y₂) :
    ∀ u ∈ (pcnfToDQBF Φ).depSet y₁, u ∈ (pcnfToDQBF Φ).depSet y₂ := by
  intro u hu
  obtain ⟨q, hm, hp⟩ := mem_filter_map_snd.mp hu
  rw [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact mem_filter_map_snd.mpr ⟨q, hm,
    Bool.and_eq_true_iff.mpr ⟨hp.1, decide_eq_true (Nat.lt_of_lt_of_le hp.2 hlev)⟩⟩

/-- **Faithful embedding theorem:** a closed prenex `PCNF` evaluates to `true` iff its
`DQBF` embedding is Henkin-satisfiable. -/
theorem prenexQBF_to_dqbf_iff (Φ : PCNF) : DQBFTrue (pcnfToDQBF Φ) ↔ evalPCNF Φ = true := by
  rw [evalPCNF_eq_true_iff_exists_existStrategy]
  have he_iff : ∀ y, y ∈ (pcnfToDQBF Φ).existVars ↔ quantOf Φ.qprefix y = some .exist := by
    intro y
    constructor
    · intro hy
      obtain ⟨q, hm, hp⟩ := mem_filter_map_snd.mp hy
      have hq : q = .exist := by simpa using hp
      subst hq; exact quantOf_eq_of_mem_nodup Φ.wf_prefix hm
    · intro hq
      exact mem_filter_map_snd.mpr ⟨.exist, mem_of_quantOf_eq_some hq, rfl⟩
  have hdep_iff : ∀ y u, u ∈ (pcnfToDQBF Φ).depSet y ↔
      quantOf Φ.qprefix u = some .univ ∧ levelOf Φ.qprefix u < levelOf Φ.qprefix y := by
    intro y u
    constructor
    · intro hu
      obtain ⟨q, hm, hp⟩ := mem_filter_map_snd.mp hu
      rw [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hq : q = .univ := by simpa using hp.1
      subst hq
      exact ⟨quantOf_eq_of_mem_nodup Φ.wf_prefix hm, hp.2⟩
    · rintro ⟨hq, hlt⟩
      exact mem_filter_map_snd.mpr ⟨.univ, mem_of_quantOf_eq_some hq,
        Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true hlt⟩⟩
  have hplay : ∀ f α v, (pcnfToDQBF Φ).skolemPlay f α v =
      (if quantOf Φ.qprefix v == some .exist then f v α else α v) := by
    intro f α v
    dsimp only [DQBF.skolemPlay]
    by_cases hv : v ∈ (pcnfToDQBF Φ).existVars
    · simp only [hv, ↓reduceIte, beq_iff_eq.mpr ((he_iff v).mp hv)]
    · have hne : quantOf Φ.qprefix v ≠ some .exist := fun h => hv ((he_iff v).mpr h)
      simp only [hv, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
  constructor
  · rintro ⟨f, hf, hsat⟩
    refine ⟨⟨f, fun x hx α₁ α₂ hag => hf x ((he_iff x).mpr hx) α₁ α₂ fun u hu => ?_⟩, fun α => ?_⟩
    · have h := (hdep_iff x u).mp hu
      exact hag u h.1 h.2
    · rw [← hsat α]
      refine evalMatrix_congr fun _ _ l _ => ?_
      rw [hplay f α l.var]
      rfl
  · rintro ⟨E, hE⟩
    refine ⟨E.resp, fun y hy α₁ α₂ hag => E.respects_prefix y ((he_iff y).mp hy) α₁ α₂
        fun u hu hlt => hag u ((hdep_iff y u).mpr ⟨hu, hlt⟩), fun α => ?_⟩
    rw [← hE α]
    refine evalMatrix_congr fun _ _ l _ => ?_
    rw [hplay E.resp α l.var]
    rfl

/-! ## Section 3: Skolem Truth-Table Semantics, Witness Bounds, and Decidability -/

/-- Encode the restriction of `α` to variable list `vs` as an index `< 2 ^ vs.length`. -/
def assignIndex : List Nat → QAssign → Nat
  | [], _ => 0
  | v :: vs, α => (if α v then 1 else 0) + 2 * assignIndex vs α

/-- Decode an index `k` into an assignment on variable list `vs`. -/
def indexAssign : List Nat → Nat → QAssign
  | [], _ => fun _ => false
  | v :: vs, k => updateAssign (indexAssign vs (k / 2)) v (k % 2 == 1)

/-- `assignIndex` is strictly bounded by `2 ^ vs.length`. -/
theorem assignIndex_lt (vs : List Nat) (α : QAssign) : assignIndex vs α < 2 ^ vs.length := by
  induction vs with
  | nil => simp [assignIndex]
  | cons v vs ih =>
      simp only [assignIndex, List.length_cons, Nat.pow_succ]
      cases α v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `assignIndex` depends only on the values of variables in `vs`. -/
theorem assignIndex_congr (vs : List Nat) {α₁ α₂ : QAssign} (h : ∀ v ∈ vs, α₁ v = α₂ v) :
    assignIndex vs α₁ = assignIndex vs α₂ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [assignIndex, h v List.mem_cons_self,
        ih fun w hw => h w (List.mem_cons_of_mem _ hw)]

/-- `indexAssign` reproduces `α` on every variable of a duplicate-free list `vs`. -/
theorem indexAssign_assignIndex (vs : List Nat) (hnd : vs.Nodup) (α : QAssign) :
    ∀ v ∈ vs, indexAssign vs (assignIndex vs α) v = α v := by
  induction vs with
  | nil => intro v hv; cases hv
  | cons w vs ih =>
      intro v hv
      obtain ⟨hwnin, hvsnd⟩ := List.nodup_cons.mp hnd
      dsimp only [assignIndex, indexAssign]
      have hdiv : ((if α w then 1 else 0) + 2 * assignIndex vs α) / 2 = assignIndex vs α := by
        cases α w <;> (simp; try omega)
      have hmod : (((if α w then 1 else 0) + 2 * assignIndex vs α) % 2 == 1) = α w := by
        cases α w <;> simp
      rcases List.mem_cons.mp hv with rfl | hv'
      · rw [updateAssign_self, hmod]
      · have hvw : v ≠ w := fun he => hwnin (he ▸ hv')
        rw [updateAssign_ne _ hvw, hdiv]
        exact ih hvsnd v hv'

/-- Evaluate a truth table `tbl` on `vs` at assignment `α`. -/
def evalTable (vs : List Nat) (tbl : List Bool) (α : QAssign) : Bool :=
  tbl.getD (assignIndex vs α) false

/-- Tabulate a function `g : QAssign → Bool` along variable list `vs`. -/
def mkTable (vs : List Nat) (g : QAssign → Bool) : List Bool :=
  (List.range (2 ^ vs.length)).map fun k => g (indexAssign vs k)

/-- Length of `mkTable vs g`. -/
theorem mkTable_length (vs : List Nat) (g : QAssign → Bool) :
    (mkTable vs g).length = 2 ^ vs.length := by
  simp [mkTable]

/-- `evalTable` recovers `g` whenever `g` depends only on `vs`. -/
theorem evalTable_mkTable (vs : List Nat) (hnd : vs.Nodup) (g : QAssign → Bool)
    (hdep : ∀ α₁ α₂, (∀ v ∈ vs, α₁ v = α₂ v) → g α₁ = g α₂) (α : QAssign) :
    evalTable vs (mkTable vs g) α = g α := by
  unfold evalTable mkTable
  have hlt := assignIndex_lt vs α
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  dsimp only [Option.map_some, Option.getD_some]
  exact hdep _ _ (indexAssign_assignIndex vs hnd α)

/-- Find the position of `y` in `ys`. -/
def indexOfNat? : List Nat → Nat → Option Nat
  | [], _ => none
  | w :: ws, y => if w = y then some 0 else (indexOfNat? ws y).map (· + 1)

/-- `indexOfNat?` on a duplicate-free list recovers the exact element index. -/
theorem indexOfNat?_getElem? : ∀ {ys : List Nat} {y i : Nat},
    ys.Nodup → ys[i]? = some y → indexOfNat? ys y = some i := by
  intro ys
  induction ys with
  | nil => intro _ _ _ h; cases h
  | cons w ws ih =>
      intro y i hnd hg
      obtain ⟨hwnin, hwsnd⟩ := List.nodup_cons.mp hnd
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          subst hg
          simp [indexOfNat?]
      | succ i =>
          simp only [List.getElem?_cons_succ] at hg
          have hy_mem : y ∈ ws := List.mem_of_getElem? hg
          have hyw : w ≠ y := fun he => hwnin (he ▸ hy_mem)
          simp only [indexOfNat?, hyw, ↓reduceIte, ih hwsnd hg, Option.map_some]

/-- Look up the Skolem table of existential variable `y` in `tbls`. -/
def lookupSkolemTable (Φ : DQBF) (tbls : List (List Bool)) (y : Nat) : List Bool :=
  match indexOfNat? Φ.existVars y with
  | some i => tbls.getD i []
  | none => []

/-- Skolem function decoded from truth-table list `tbls`. -/
def tablesToSkolem (Φ : DQBF) (tbls : List (List Bool)) : Nat → QAssign → Bool :=
  fun y α => evalTable (Φ.depSet y) (lookupSkolemTable Φ tbls y) α

/-- Every `tablesToSkolem` family respects `Φ`'s Henkin dependencies. -/
theorem tablesToSkolem_respects (Φ : DQBF) (tbls : List (List Bool)) :
    RespectsHenkinDeps Φ (tablesToSkolem Φ tbls) := by
  intro y _ α₁ α₂ hag
  simp only [tablesToSkolem, evalTable, assignIndex_congr (Φ.depSet y) hag]

/-- Encode a Henkin-respecting Skolem family `f` as a table list aligned with `Φ.existVars`. -/
def skolemToTables (Φ : DQBF) (f : Nat → QAssign → Bool) : List (List Bool) :=
  Φ.existVars.map fun y => mkTable (Φ.depSet y) (f y)

/-- `tablesToSkolem` of `skolemToTables Φ f` equals `f` on every existential variable. -/
theorem tablesToSkolem_skolemToTables (Φ : DQBF) {f : Nat → QAssign → Bool}
    (hf : RespectsHenkinDeps Φ f) {y : Nat} (hy : y ∈ Φ.existVars) (α : QAssign) :
    tablesToSkolem Φ (skolemToTables Φ f) y α = f y α := by
  obtain ⟨i, hi, hyi⟩ := List.mem_iff_getElem.mp hy
  have hget : Φ.existVars[i]? = some y := by rw [List.getElem?_eq_getElem hi, hyi]
  have hidx := indexOfNat?_getElem? Φ.wf_exist hget
  simp only [tablesToSkolem, lookupSkolemTable, hidx, skolemToTables, List.getD_eq_getElem?_getD,
    List.getElem?_map, hget, Option.map_some, Option.getD_some]
  exact evalTable_mkTable (Φ.depSet y) (Φ.wf_deps y hy).1 (f y) (hf y hy) α

/-- Check whether truth-table list `tbls` satisfies `Φ.matrix` on all `2 ^ |univVars|` universal
assignments. -/
def skolemTablesSatisfy (Φ : DQBF) (tbls : List (List Bool)) : Bool :=
  (List.range (2 ^ Φ.univVars.length)).all fun k =>
    evalMatrix Φ.matrix (Φ.skolemPlay (tablesToSkolem Φ tbls) (indexAssign Φ.univVars k))

/-- `skolemTablesSatisfy Φ tbls = true` iff `tablesToSkolem Φ tbls` satisfies `Φ.matrix` for
every universal assignment. -/
theorem skolemTablesSatisfy_iff (Φ : DQBF) (tbls : List (List Bool)) :
    skolemTablesSatisfy Φ tbls = true ↔
      ∀ α : QAssign, evalMatrix Φ.matrix (Φ.skolemPlay (tablesToSkolem Φ tbls) α) = true := by
  unfold skolemTablesSatisfy
  rw [List.all_eq_true]
  constructor
  · intro h α
    have hk := h (assignIndex Φ.univVars α) (List.mem_range.mpr (assignIndex_lt Φ.univVars α))
    rw [← hk]
    refine evalMatrix_congr fun c hc l hl => ?_
    rcases Φ.wf_matrix c hc l hl with hlu | hle
    · have hne : l.var ∉ Φ.existVars := Φ.wf_disjoint l.var hlu
      rw [DQBF.skolemPlay_non_exist _ _ hne, DQBF.skolemPlay_non_exist _ _ hne]
      exact (indexAssign_assignIndex Φ.univVars Φ.wf_univ α l.var hlu).symm
    · rw [DQBF.skolemPlay_exist _ _ hle, DQBF.skolemPlay_exist _ _ hle]
      simp only [tablesToSkolem, evalTable]
      congr 1
      refine assignIndex_congr (Φ.depSet l.var) fun u hu => ?_
      exact (indexAssign_assignIndex Φ.univVars Φ.wf_univ α u ((Φ.wf_deps l.var hle).2 u hu)).symm
  · intro h k _
    exact h (indexAssign Φ.univVars k)

private theorem sum_length_le_mul {xs : List (List Bool)} {B : Nat}
    (h : ∀ t ∈ xs, t.length ≤ B) : (xs.map List.length).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h t List.mem_cons_self
      have h2 := ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
      omega

/-- **Explicit Skolem truth-table witness & `NEXP` size bound (`dqbf_skolem_table_bound`):**
`Φ` is true iff there is a table list aligned with `Φ.existVars`, each of size `2 ^ |D(y)|`
(for total witness bit-length at most `|existVars| * 2 ^ |univVars|`), that passes the
universal evaluator `skolemTablesSatisfy`. -/
theorem dqbf_skolem_table_bound (Φ : DQBF) :
    (DQBFTrue Φ ↔ ∃ tbls : List (List Bool),
      tbls.length = Φ.existVars.length ∧
      (∀ (i : Nat) (hi : i < Φ.existVars.length),
        (tbls.getD i []).length = 2 ^ (Φ.depSet (Φ.existVars[i]'hi)).length) ∧
      skolemTablesSatisfy Φ tbls = true) ∧
    (∀ tbls : List (List Bool), tbls.length = Φ.existVars.length →
      (∀ (i : Nat) (hi : i < Φ.existVars.length),
        (tbls.getD i []).length = 2 ^ (Φ.depSet (Φ.existVars[i]'hi)).length) →
      (tbls.map List.length).sum ≤ Φ.existVars.length * 2 ^ Φ.univVars.length) := by
  constructor
  · constructor
    · rintro ⟨f, hf, hsat⟩
      refine ⟨skolemToTables Φ f, by simp [skolemToTables], fun i hi => ?_, ?_⟩
      · simp only [skolemToTables, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, mkTable_length]
      · refine (skolemTablesSatisfy_iff Φ _).mpr fun α => ?_
        rw [← hsat α]
        refine evalMatrix_congr fun c hc l hl => ?_
        rcases Φ.wf_matrix c hc l hl with hlu | hle
        · have hne : l.var ∉ Φ.existVars := Φ.wf_disjoint l.var hlu
          rw [DQBF.skolemPlay_non_exist _ _ hne, DQBF.skolemPlay_non_exist _ _ hne]
        · rw [DQBF.skolemPlay_exist _ _ hle, DQBF.skolemPlay_exist _ _ hle]
          exact tablesToSkolem_skolemToTables Φ hf hle α
    · rintro ⟨tbls, _, _, hsat⟩
      exact ⟨tablesToSkolem Φ tbls, tablesToSkolem_respects Φ tbls,
        (skolemTablesSatisfy_iff Φ tbls).mp hsat⟩
  · intro tbls hlen hdims
    rw [← hlen]
    refine sum_length_le_mul fun t ht => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    have hi' : i < Φ.existVars.length := hlen ▸ hi
    have hd := hdims i hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hd
    rw [hd]
    have hsub := PigeonholeTreeResolution.nodup_length_le_of_subset _ _
      (Φ.wf_deps _ (List.getElem_mem hi')).1 (Φ.wf_deps _ (List.getElem_mem hi')).2
    exact Nat.pow_le_pow_right (by omega) hsub

/-- All Boolean lists of exact length `m`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBoolLists m).map (false :: ·) ++ (allBoolLists m).map (true :: ·)

/-- `t ∈ allBoolLists m ↔ t.length = m`. -/
theorem mem_allBoolLists : ∀ {m : Nat} {t : List Bool}, t ∈ allBoolLists m ↔ t.length = m := by
  intro m
  induction m with
  | zero =>
      intro t
      simp only [allBoolLists, List.mem_singleton]
      exact ⟨fun h => h ▸ rfl, List.eq_nil_of_length_eq_zero⟩
  | succ m ih =>
      intro t
      simp only [allBoolLists, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;> simp [hs]
      · intro h
        cases t with
        | nil => cases h
        | cons b s =>
            have hs : s.length = m := by simpa using h
            cases b
            · exact Or.inl ⟨s, hs, rfl⟩
            · exact Or.inr ⟨s, hs, rfl⟩

/-- All Skolem table lists matching dimensions `[2 ^ |D(y)| | y ∈ ys]`. -/
def allSkolemTableLists (Φ : DQBF) : List Nat → List (List (List Bool))
  | [] => [[]]
  | y :: ys =>
      (allBoolLists (2 ^ (Φ.depSet y).length)).flatMap fun t =>
        (allSkolemTableLists Φ ys).map (t :: ·)

/-- Exact specification of `allSkolemTableLists`. -/
theorem mem_allSkolemTableLists (Φ : DQBF) :
    ∀ (ys : List Nat) (tbls : List (List Bool)),
      tbls ∈ allSkolemTableLists Φ ys ↔
        tbls.length = ys.length ∧
        ∀ (i : Nat) (hi : i < ys.length),
          (tbls.getD i []).length = 2 ^ (Φ.depSet (ys[i]'hi)).length := by
  intro ys
  induction ys with
  | nil =>
      intro tbls
      simp only [allSkolemTableLists, List.mem_singleton, List.length_nil]
      exact ⟨fun h => ⟨h ▸ rfl, fun _ hi => by cases hi⟩,
        fun h => List.eq_nil_of_length_eq_zero h.1⟩
  | cons y ys ih =>
      intro tbls
      simp only [allSkolemTableLists, List.mem_flatMap, List.mem_map, mem_allBoolLists, ih,
        List.length_cons]
      constructor
      · rintro ⟨t, ht, rest, ⟨hrest, hdims⟩, rfl⟩
        refine ⟨by simp [hrest], fun i hi => ?_⟩
        cases i with
        | zero => simpa using ht
        | succ i =>
            simpa only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem_cons_succ]
              using hdims i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨hlen, hdims⟩
        cases tbls with
        | nil => cases hlen
        | cons t rest =>
            refine ⟨t, ?_, rest, ⟨by simpa using hlen, fun i hi => ?_⟩, rfl⟩
            · simpa using hdims 0 (Nat.zero_lt_succ _)
            · simpa only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem_cons_succ]
                using hdims (i + 1) (Nat.succ_lt_succ hi)

/-- Computable Boolean decider for `DQBFTrue Φ`. -/
def evalDQBFBool (Φ : DQBF) : Bool :=
  (allSkolemTableLists Φ Φ.existVars).any (skolemTablesSatisfy Φ)

/-- **`evalDQBFBool` decides `DQBFTrue`.** -/
theorem evalDQBFBool_eq_true_iff (Φ : DQBF) : evalDQBFBool Φ = true ↔ DQBFTrue Φ := by
  rw [(dqbf_skolem_table_bound Φ).1]
  unfold evalDQBFBool
  simp only [List.any_eq_true, mem_allSkolemTableLists]
  constructor
  · rintro ⟨tbls, ⟨hlen, hdims⟩, hsat⟩; exact ⟨tbls, hlen, hdims, hsat⟩
  · rintro ⟨tbls, hlen, hdims, hsat⟩; exact ⟨tbls, ⟨hlen, hdims⟩, hsat⟩

/-- Decidability instance for `DQBFTrue`. -/
instance instDecidableDQBFTrue (Φ : DQBF) : Decidable (DQBFTrue Φ) :=
  decidable_of_iff (evalDQBFBool Φ = true) (evalDQBFBool_eq_true_iff Φ)

/-! ## Section 4: Dependency-Aware `DQBF` Calculi (`DQ-Res`, `DQU-Res`, `DQ-∀Exp+Res`) -/

/-- Inference step in `DQ-Res` / `DQU-Res`. -/
inductive DQResStep where
  | axiomClause (c : QClause)
  | univRed (u : Nat) (idx : Nat) (c : QClause)
  | resolve (pivot : Nat) (iL iR : Nat) (c : QClause)
  deriving DecidableEq, Repr

/-- Clause produced by a `DQResStep`. -/
def DQResStep.clause : DQResStep → QClause
  | .axiomClause c => c
  | .univRed _ _ c => c
  | .resolve _ _ _ c => c

/-- Check validity of a `DQResStep` (`allowUnivPivot = false` is `DQ-Res`, `true` is `DQU-Res`):
dependency-aware `∀-red` allows reducing universal `u` from `c₀` iff `u ∉ Φ.depSet y` for every
existential variable `y` occurring in `c₀`. -/
def DQResStep.isValid (allowUnivPivot : Bool) (Φ : DQBF) (prev : List QClause) :
    DQResStep → Bool
  | .axiomClause c => decide (c ∈ Φ.matrix) && isNonTaut c
  | .univRed u idx c =>
      match prev[idx]? with
      | none => false
      | some c₀ =>
          decide (u ∈ Φ.univVars) &&
          c₀.all (fun l => !decide (l.var ∈ Φ.existVars) || !decide (u ∈ Φ.depSet l.var)) &&
          c₀.all (fun l => decide (l.var = u) || decide (l ∈ c)) &&
          c.all (fun l => decide (l ∈ c₀) && decide (l.var ≠ u)) &&
          isNonTaut c
  | .resolve pivot iL iR c =>
      let pivotOk :=
        if allowUnivPivot then decide (pivot ∈ Φ.existVars ∨ pivot ∈ Φ.univVars)
        else decide (pivot ∈ Φ.existVars)
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          pivotOk &&
          decide (({ var := pivot, sign := true } : QLit) ∈ cL) &&
          decide (({ var := pivot, sign := false } : QLit) ∈ cR) &&
          cL.all (fun l => decide (l = ⟨pivot, true⟩) || decide (l ∈ c)) &&
          cR.all (fun l => decide (l = ⟨pivot, false⟩) || decide (l ∈ c)) &&
          c.all (fun l =>
            (decide (l ∈ cL) && decide (l ≠ ⟨pivot, true⟩)) ||
            (decide (l ∈ cR) && decide (l ≠ ⟨pivot, false⟩))) &&
          isNonTaut c
      | _, _ => false

/-- Sequential validity checker for `DQResStep` lists. -/
def dqStepsValid (allowUnivPivot : Bool) (Φ : DQBF) : List QClause → List DQResStep → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid allowUnivPivot Φ prev &&
      dqStepsValid allowUnivPivot Φ (prev ++ [s.clause]) ss

/-- **Dependency Q-Resolution (`DQ-Res`) Refutation:** existential resolution plus
dependency-respecting `∀-red` (`u ∉ D(y)`). -/
structure DQResProof (Φ : DQBF) where
  steps : List DQResStep
  valid : dqStepsValid false Φ [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size of a `DQResProof`. -/
def DQResProof.size {Φ : DQBF} (π : DQResProof Φ) : Nat := π.steps.length

/-- **Dependency QU-Resolution (`DQU-Res`) Refutation:** additionally permits universal pivots. -/
structure DQUResProof (Φ : DQBF) where
  steps : List DQResStep
  valid : dqStepsValid true Φ [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size of a `DQUResProof`. -/
def DQUResProof.size {Φ : DQBF} (π : DQUResProof Φ) : Nat := π.steps.length

private theorem dqStep_preserves_nonTaut {allow : Bool} {Φ : DQBF} {prev : List QClause}
    {s : DQResStep} (_hnt : ∀ d ∈ prev, isNonTaut d = true)
    (hv : s.isValid allow Φ prev = true) : isNonTaut s.clause = true := by
  cases s with
  | axiomClause c =>
      simp only [DQResStep.isValid, Bool.and_eq_true] at hv
      exact hv.2
  | univRed u idx c =>
      simp only [DQResStep.isValid] at hv
      rcases hget : prev[idx]? with _ | c₀ <;> rw [hget] at hv
      · cases hv
      · simp only [Bool.and_eq_true] at hv; exact hv.2
  | resolve p iL iR c =>
      simp only [DQResStep.isValid] at hv
      rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hv
      · cases hv
      · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hv
        · cases hv
        · simp only [Bool.and_eq_true] at hv; exact hv.2

private theorem dqStep_sound {allow : Bool} {Φ : DQBF} {f : Nat → QAssign → Bool}
    (hf : RespectsHenkinDeps Φ f) (hsat : ∀ α, evalMatrix Φ.matrix (Φ.skolemPlay f α) = true)
    {prev : List QClause} (hnt : ∀ d ∈ prev, isNonTaut d = true)
    (hp : ∀ d ∈ prev, ∀ α, QClause.eval d (Φ.skolemPlay f α) = true) {s : DQResStep}
    (hv : s.isValid allow Φ prev = true) :
    ∀ α, QClause.eval s.clause (Φ.skolemPlay f α) = true := by
  intro α
  cases s with
  | axiomClause c =>
      simp only [DQResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact (evalMatrix_eq_true_iff Φ.matrix _).mp (hsat α) c hv.1
  | univRed u idx c =>
      simp only [DQResStep.isValid] at hv
      rcases hget : prev[idx]? with _ | c₀ <;> rw [hget] at hv
      · cases hv
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at hv
        obtain ⟨⟨⟨⟨hu_u, hdep⟩, hc₀_sub⟩, _⟩, _⟩ := hv
        have hc₀_mem := List.mem_of_getElem? hget
        have hc₀_nt := hnt c₀ hc₀_mem
        let bBad : Bool := if decide (({ var := u, sign := true } : QLit) ∈ c₀) then false else true
        let α' : QAssign := updateAssign α u bBad
        obtain ⟨l, hl_c₀, hl_ev⟩ := (QClause.eval_eq_true_iff c₀ _).mp (hp c₀ hc₀_mem α')
        have hu_ne : u ∉ Φ.existVars := Φ.wf_disjoint u hu_u
        have hlu_ne : l.var ≠ u := by
          intro heq
          rcases l with ⟨lv, ls⟩
          dsimp only at heq; subst heq
          have hpu : Φ.skolemPlay f α' lv = bBad := by
            rw [DQBF.skolemPlay_non_exist _ _ hu_ne]
            exact updateAssign_self α lv bBad
          dsimp only [QLit.eval] at hl_ev
          rw [hpu] at hl_ev
          by_cases hpos : ({ var := lv, sign := true } : QLit) ∈ c₀
          · have hb : bBad = false := by simp [bBad, hpos]
            rw [hb] at hl_ev
            cases ls with
            | true => cases hl_ev
            | false => exact nonTaut_no_complementary hc₀_nt hpos hl_c₀
          · have hb : bBad = true := by simp [bBad, hpos]
            rw [hb] at hl_ev
            cases ls with
            | false => cases hl_ev
            | true => exact hpos hl_c₀
        have hl_c : l ∈ c := (hc₀_sub l hl_c₀).resolve_left hlu_ne
        have heq_l : Φ.skolemPlay f α' l.var = Φ.skolemPlay f α l.var := by
          by_cases hle : l.var ∈ Φ.existVars
          · rw [DQBF.skolemPlay_exist _ _ hle, DQBF.skolemPlay_exist _ _ hle]
            refine hf l.var hle α' α fun w hw => ?_
            have hunin : u ∉ Φ.depSet l.var := (hdep l hl_c₀).resolve_left (by simp [hle])
            have hwu : w ≠ u := fun he => hunin (he ▸ hw)
            exact updateAssign_ne α hwu bBad
          · rw [DQBF.skolemPlay_non_exist _ _ hle, DQBF.skolemPlay_non_exist _ _ hle]
            exact updateAssign_ne α hlu_ne bBad
        refine (QClause.eval_eq_true_iff c _).mpr ⟨l, hl_c, ?_⟩
        dsimp only [QLit.eval] at hl_ev ⊢
        rwa [← heq_l]
  | resolve p iL iR c =>
      simp only [DQResStep.isValid] at hv
      rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hv
      · cases hv
      · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hv
        · cases hv
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
          obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hsL⟩, hsR⟩, _⟩, _⟩ := hv
          cases hpiv : Φ.skolemPlay f α p with
          | false =>
              obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff cL _).mp
                (hp cL (List.mem_of_getElem? hL) α)
              rcases hsL l hl with rfl | hinc
              · simp only [QLit.eval, hpiv] at hev; cases hev
              · exact (QClause.eval_eq_true_iff c _).mpr ⟨l, hinc, hev⟩
          | true =>
              obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff cR _).mp
                (hp cR (List.mem_of_getElem? hR) α)
              rcases hsR l hl with rfl | hinc
              · simp only [QLit.eval, hpiv] at hev; cases hev
              · exact (QClause.eval_eq_true_iff c _).mpr ⟨l, hinc, hev⟩

private theorem dqStepsValid_sound {allow : Bool} {Φ : DQBF} {f : Nat → QAssign → Bool}
    (hf : RespectsHenkinDeps Φ f) (hsat : ∀ α, evalMatrix Φ.matrix (Φ.skolemPlay f α) = true) :
    ∀ (steps : List DQResStep) (prev : List QClause),
      (∀ d ∈ prev, isNonTaut d = true) →
      (∀ d ∈ prev, ∀ α, QClause.eval d (Φ.skolemPlay f α) = true) →
      dqStepsValid allow Φ prev steps = true →
      ∀ s ∈ steps, ∀ α, QClause.eval s.clause (Φ.skolemPlay f α) = true := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ _ hs; cases hs
  | cons s ss ih =>
      intro prev hnt hp hv s' hs' α
      simp only [dqStepsValid, Bool.and_eq_true] at hv
      have hs_nt := dqStep_preserves_nonTaut hnt hv.1
      have hs_sat := dqStep_sound hf hsat hnt hp hv.1
      rcases List.mem_cons.mp hs' with rfl | hm
      · exact hs_sat α
      · refine ih (prev ++ [s.clause]) ?_ ?_ hv.2 s' hm α
        · intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · exact hnt d h1
          · exact (List.mem_singleton.mp h2) ▸ hs_nt
        · intro d hd β
          rcases List.mem_append.mp hd with h1 | h2
          · exact hp d h1 β
          · exact (List.mem_singleton.mp h2) ▸ hs_sat β

/-- **Unconditional soundness of `DQU-Res` on `DQBF`.** -/
theorem dqures_sound {Φ : DQBF} (π : DQUResProof Φ) : DQBFFalse Φ := by
  rintro ⟨f, hf, hsat⟩
  have h := dqStepsValid_sound hf hsat π.steps [] (fun _ h => by cases h) (fun _ h => by cases h)
    π.valid (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty) (fun _ => false)
  rw [π.last_nil] at h
  cases h

/-- **Unconditional soundness of `DQ-Res` on `DQBF`.** -/
theorem dqres_sound {Φ : DQBF} (π : DQResProof Φ) : DQBFFalse Φ := by
  rintro ⟨f, hf, hsat⟩
  have h := dqStepsValid_sound hf hsat π.steps [] (fun _ h => by cases h) (fun _ h => by cases h)
    π.valid (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty) (fun _ => false)
  rw [π.last_nil] at h
  cases h

/-! ### Universal Expansion + Resolution for `DQBF` (`DQ-∀Exp+Res`), Sound and Complete -/

/-- Canonical Henkin annotation `y^{α|_{D(y)}}` for existential variable `y` under `uMap`. -/
def dqAnnotOf (Φ : DQBF) (y : Nat) (uMap : List (Nat × Bool)) : AnnVar :=
  { var := y, annot := (Φ.depSet y).map fun u => (u, lookupUAssign uMap u) }

/-- Check that all non-existential (universal) literals of `c` are falsified by `uMap`. -/
def dqUnivLitsFalsified (Φ : DQBF) (c : QClause) (uMap : List (Nat × Bool)) : Bool :=
  c.all fun l =>
    if l.var ∈ Φ.existVars then true else !(lookupUAssign uMap l.var == l.sign)

/-- Translate existential literals of `c` into annotated literals over `annVars`. -/
def dqExpandExistLits (Φ : DQBF) (annVars : List AnnVar) (c : QClause)
    (uMap : List (Nat × Bool)) : Option (PigeonholeTreeResolution.Clause annVars.length) :=
  match c with
  | [] => some []
  | l :: ls =>
      if l.var ∈ Φ.existVars then
        match indexOfAnnVar? annVars (dqAnnotOf Φ l.var uMap),
            dqExpandExistLits Φ annVars ls uMap with
        | some idx, some rest => some (⟨idx, l.sign⟩ :: rest)
        | _, _ => none
      else dqExpandExistLits Φ annVars ls uMap

/-- Expand a single `(c, uMap)` instantiation into a propositional clause. -/
def dqExpandAxiom (Φ : DQBF) (annVars : List AnnVar)
    (inst : QClause × List (Nat × Bool)) :
    Option (PigeonholeTreeResolution.Clause annVars.length) :=
  if decide (inst.1 ∈ Φ.matrix) && dqUnivLitsFalsified Φ inst.1 inst.2 then
    dqExpandExistLits Φ annVars inst.1 inst.2
  else none

/-- Propositional CNF obtained by expanding `Φ` on `instantiations`. -/
def dqExpandedCNF (Φ : DQBF) (annVars : List AnnVar)
    (instantiations : List (QClause × List (Nat × Bool))) :
    PigeonholeTreeResolution.CNF annVars.length :=
  instantiations.filterMap (dqExpandAxiom Φ annVars)

/-- **Henkin Universal-Expansion Resolution (`DQ-∀Exp+Res`) Refutation of `Φ : DQBF`:**
instantiates matrix clauses at universal maps `uMap`, annotating each existential `y` strictly by
its Henkin dependency set `Φ.depSet y`, and refutes the resulting propositional CNF via
`DAGResProof`. -/
structure DQForallExpResProof (Φ : DQBF) where
  annVars : List AnnVar
  instantiations : List (QClause × List (Nat × Bool))
  dagProof : DAGResProof (dqExpandedCNF Φ annVars instantiations)

/-- Proof size of a `DQForallExpResProof`. -/
def DQForallExpResProof.size {Φ : DQBF} (π : DQForallExpResProof Φ) : Nat :=
  π.dagProof.size

private theorem lookupUAssign_map_nodup' {us : List Nat} (g : Nat → Bool) {u : Nat} (hu : u ∈ us) :
    lookupUAssign (us.map fun w => (w, g w)) u = g u := by
  induction us with
  | nil => cases hu
  | cons w ws ih =>
      dsimp only [List.map, lookupUAssign, List.find?]
      cases hbeq : (w == u) <;> dsimp only
      · exact ih ((List.mem_cons.mp hu).resolve_left fun h => by subst h; simp at hbeq)
      · exact congrArg g (eq_of_beq hbeq)

private theorem dqExpandExistLits_eval_true {Φ : DQBF} {annVars : List AnnVar} {c : QClause}
    {uMap : List (Nat × Bool)} {ec : PigeonholeTreeResolution.Clause annVars.length}
    (hexp : dqExpandExistLits Φ annVars c uMap = some ec) {l : QLit} (hl : l ∈ c)
    (he : l.var ∈ Φ.existVars) {σ : Assignment annVars.length}
    (hσ : ∀ k : Fin annVars.length, annVars[k.val] = dqAnnotOf Φ l.var uMap →
      (σ k == l.sign) = true) :
    PigeonholeTreeResolution.Clause.eval ec σ = true := by
  induction c generalizing ec with
  | nil => cases hl
  | cons hd ls ih =>
      dsimp only [dqExpandExistLits] at hexp
      rcases List.mem_cons.mp hl with rfl | hls
      · simp only [he, ↓reduceIte] at hexp
        rcases hidx : indexOfAnnVar? annVars (dqAnnotOf Φ l.var uMap) with _ | idx <;>
          rw [hidx] at hexp
        · cases hexp
        · rcases hrest : dqExpandExistLits Φ annVars ls uMap with _ | rest <;> rw [hrest] at hexp
          · cases hexp
          · cases hexp
            simp only [PigeonholeTreeResolution.Clause.eval_cons,
              PigeonholeTreeResolution.Lit.eval, hσ idx (indexOfAnnVar?_getElem hidx), Bool.true_or]
      · by_cases hhd : hd.var ∈ Φ.existVars
        · simp only [hhd, ↓reduceIte] at hexp
          rcases hidx : indexOfAnnVar? annVars (dqAnnotOf Φ hd.var uMap) with _ | idx <;>
            rw [hidx] at hexp
          · cases hexp
          · rcases hrest : dqExpandExistLits Φ annVars ls uMap with _ | rest <;>
              rw [hrest] at hexp
            · cases hexp
            · cases hexp
              simp only [PigeonholeTreeResolution.Clause.eval_cons, ih hrest hls, Bool.or_true]
        · simp only [hhd, ↓reduceIte] at hexp
          exact ih hexp hls

/-- **Unconditional soundness of `DQ-∀Exp+Res` (`dqForallExpRes_sound`).** -/
theorem dqForallExpRes_sound {Φ : DQBF} (π : DQForallExpResProof Φ) : DQBFFalse Φ := by
  rintro ⟨f, hf, hsat⟩
  let σ : Assignment π.annVars.length := fun k =>
    f (π.annVars[k.val]).var (fun u => lookupUAssign (π.annVars[k.val]).annot u)
  have hcnf : PigeonholeTreeResolution.CNF.eval
      (dqExpandedCNF Φ π.annVars π.instantiations) σ = true := by
    refine (PigeonholeTreeResolution.CNF.eval_eq_true_iff _ σ).mpr fun ec hec => ?_
    obtain ⟨⟨c, uMap⟩, _, hax⟩ := List.mem_filterMap.mp hec
    dsimp only [dqExpandAxiom] at hax
    cases hcond : decide (c ∈ Φ.matrix) && dqUnivLitsFalsified Φ c uMap with
    | false => rw [hcond] at hax; cases hax
    | true =>
        simp only [hcond, ↓reduceIte] at hax
        obtain ⟨hc_mem, huniv_f⟩ := Bool.and_eq_true_iff.mp hcond
        have hc_in := of_decide_eq_true hc_mem
        let α : QAssign := fun u => lookupUAssign uMap u
        obtain ⟨l, hl_c, hl_ev⟩ := (QClause.eval_eq_true_iff c _).mp
          ((evalMatrix_eq_true_iff Φ.matrix _).mp (hsat α) c hc_in)
        by_cases hle : l.var ∈ Φ.existVars
        · refine dqExpandExistLits_eval_true hax hl_c hle fun k hk => ?_
          have h1 : σ k = f l.var α := by
            dsimp only [σ]
            rw [hk]
            refine hf l.var hle _ _ fun u hu => ?_
            exact lookupUAssign_map_nodup' α hu
          rw [h1, ← DQBF.skolemPlay_exist f α hle]
          exact hl_ev
        · exfalso
          have huf := List.all_eq_true.mp huniv_f l hl_c
          simp only [hle, ↓reduceIte, Bool.not_eq_true'] at huf
          have hplay_l : Φ.skolemPlay f α l.var = α l.var := DQBF.skolemPlay_non_exist f α hle
          dsimp only [QLit.eval] at hl_ev
          rw [hplay_l] at hl_ev
          dsimp only [α] at hl_ev
          rw [huf] at hl_ev
          cases hl_ev
  have hfalse := dagRes_sound π.dagProof σ
  rw [hcnf] at hfalse
  cases hfalse

/-- Construct a `DPLLTree` refuting an unsatisfiable propositional CNF by splitting on variables
`k, …, m - 1`. -/
def buildCompleteDPLL {m : Nat} (cnf : PigeonholeTreeResolution.CNF m) :
    Nat → PartialAssign m → DPLLTree m
  | k, ρ =>
      if hk : k < m then
        let v : Fin m := ⟨k, hk⟩
        if (ρ v).isNone then
          .branch v (buildCompleteDPLL cnf (k + 1) (assignSet ρ v false))
            (buildCompleteDPLL cnf (k + 1) (assignSet ρ v true))
        else buildCompleteDPLL cnf (k + 1) ρ
      else
        match cnf.find? (Clause.falsifiedBy ρ) with
        | some c => .falsified c
        | none => .falsified []
termination_by k _ => m - k

/-- Soundness/validity of `buildCompleteDPLL` whenever `cnf` is unsatisfiable. -/
theorem buildCompleteDPLL_valid {m : Nat} (cnf : PigeonholeTreeResolution.CNF m)
    (hunsat : CNF.Unsatisfiable cnf) :
    ∀ k (ρ : PartialAssign m),
      (∀ v : Fin m, v.val < k → (ρ v).isSome = true) →
      (buildCompleteDPLL cnf k ρ).isValid cnf ρ = true := by
  have hdec : ∀ d k (ρ : PartialAssign m), m - k = d →
      (∀ v : Fin m, v.val < k → (ρ v).isSome = true) →
      (buildCompleteDPLL cnf k ρ).isValid cnf ρ = true := by
    intro d
    induction d with
    | zero =>
        intro k ρ hkm hdone
        have hk : ¬ k < m := by omega
        unfold buildCompleteDPLL
        simp only [hk, ↓reduceDIte]
        let a : Assignment m := fun v => (ρ v).getD false
        have hfalse := hunsat a
        have hex : ∃ c ∈ cnf, Clause.eval c a = false := by
          cases hev : cnf.all (fun c => Clause.eval c a) with
          | true => rw [show cnf.eval a = true from hev] at hfalse; cases hfalse
          | false =>
              obtain ⟨c, hc, hcf⟩ := List.all_eq_false.mp hev
              exact ⟨c, hc, by simpa using hcf⟩
        obtain ⟨c, hc, hcf⟩ := hex
        have hfal : Clause.falsifiedBy ρ c = true := by
          refine (Clause.falsifiedBy_iff ρ c).mpr fun l hl => ?_
          have hll : l.eval a = false := by
            have := (Clause.eval_eq_true_iff c a).not.mp (by rw [hcf]; exact Bool.false_ne_true)
            cases hevl : l.eval a with
            | false => rfl
            | true => exact absurd ⟨l, hl, hevl⟩ this
          have hsome := hdone l.var (by omega)
          rcases Option.isSome_iff_exists.mp hsome with ⟨b, hb⟩
          have ha : a l.var = b := by simp [a, hb]
          dsimp only [Lit.eval] at hll
          rw [ha] at hll
          rw [hb]
          cases hls : l.sign <;> cases hbv : b
          · rw [hls, hbv] at hll; cases hll
          · rfl
          · rfl
          · rw [hls, hbv] at hll; cases hll
        have hfind : ∃ c', cnf.find? (Clause.falsifiedBy ρ) = some c' := by
          cases hf' : cnf.find? (Clause.falsifiedBy ρ) with
          | none =>
              have := List.find?_eq_none.mp hf' c hc
              exact absurd hfal this
          | some c' => exact ⟨c', rfl⟩
        obtain ⟨c', hc'⟩ := hfind
        have hc'_mem := List.mem_of_find?_eq_some hc'
        have hc'_fal := List.find?_some hc'
        rw [hc']
        simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true hc'_mem, hc'_fal,
          and_self]
    | succ d ih =>
        intro k ρ hkm hdone
        have hk : k < m := by omega
        unfold buildCompleteDPLL
        simp only [hk, ↓reduceDIte]
        let v : Fin m := ⟨k, hk⟩
        cases hnone : (ρ v).isNone with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hdone' : ∀ w : Fin m, w.val < k + 1 → (ρ w).isSome = true := by
              intro w hw
              by_cases hwk : w.val = k
              · have : w = v := Fin.ext hwk
                rw [this]
                cases hrv : ρ v with
                | none => rw [hrv] at hnone; cases hnone
                | some _ => rfl
              · exact hdone w (by omega)
            exact ih (k + 1) ρ (by omega) hdone'
        | true =>
            simp only [↓reduceIte]
            have hdoneF : ∀ w : Fin m, w.val < k + 1 → (assignSet ρ v false w).isSome = true := by
              intro w hw
              by_cases hwk : w.val = k
              · have : w = v := Fin.ext hwk; rw [this, assignSet_self]; rfl
              · rw [assignSet_ne ρ (fun h => hwk (congrArg Fin.val h))]; exact hdone w (by omega)
            have hdoneT : ∀ w : Fin m, w.val < k + 1 → (assignSet ρ v true w).isSome = true := by
              intro w hw
              by_cases hwk : w.val = k
              · have : w = v := Fin.ext hwk; rw [this, assignSet_self]; rfl
              · rw [assignSet_ne ρ (fun h => hwk (congrArg Fin.val h))]; exact hdone w (by omega)
            dsimp only [DPLLTree.isValid]
            rw [hnone, Bool.true_and, Bool.and_eq_true]
            exact ⟨ih (k + 1) (assignSet ρ v false) (by omega) hdoneF,
              ih (k + 1) (assignSet ρ v true) (by omega) hdoneT⟩
  intro k ρ hdone
  exact hdec (m - k) k ρ rfl hdone

/-- Every unsatisfiable propositional CNF admits a constructive `DAGResProof`. -/
def dagResOfUnsat {m : Nat} (cnf : PigeonholeTreeResolution.CNF m)
    (hunsat : CNF.Unsatisfiable cnf) : DAGResProof cnf :=
  let d : DPLLRefutation cnf :=
    { tree := buildCompleteDPLL cnf 0 (emptyAssign m)
      valid := buildCompleteDPLL_valid cnf hunsat 0 (emptyAssign m) fun v hv => by cases hv }
  treeResToDAGRes d.toTreeRes

/-- Exhaustive list of universal maps `uMap` over `Φ.univVars`. -/
def allDQUnivMaps (Φ : DQBF) : List (List (Nat × Bool)) :=
  (List.range (2 ^ Φ.univVars.length)).map fun k =>
    Φ.univVars.map fun u => (u, indexAssign Φ.univVars k u)

/-- Exhaustive list of Henkin-annotated existential variables `y^{α|_{D(y)}}`. -/
def allDQAnnVars (Φ : DQBF) : List AnnVar :=
  Φ.existVars.flatMap fun y => (allDQUnivMaps Φ).map fun uMap => dqAnnotOf Φ y uMap

/-- Exhaustive list of `(c, uMap)` instantiations for `Φ`. -/
def allDQInstantiations (Φ : DQBF) : List (QClause × List (Nat × Bool)) :=
  Φ.matrix.flatMap fun c => (allDQUnivMaps Φ).map fun uMap => (c, uMap)

private theorem indexOfAnnVar?_isSome_of_mem : ∀ (annVars : List AnnVar) {av : AnnVar},
    av ∈ annVars → ∃ idx, indexOfAnnVar? annVars av = some idx
  | [], _, h => by cases h
  | w :: ws, av, h => by
      dsimp only [indexOfAnnVar?]
      by_cases hwa : w = av
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp [hwa]⟩
      · have hws := (List.mem_cons.mp h).resolve_left (Ne.symm hwa)
        obtain ⟨idx, hidx⟩ := indexOfAnnVar?_isSome_of_mem ws hws
        exact ⟨⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩, by simp [hwa, hidx]⟩

/-- **Refutational completeness of `DQ-∀Exp+Res` (`dqForallExpRes_complete`):**
every false `DQBF` admits a `DQForallExpResProof`. -/
theorem dqForallExpRes_complete (Φ : DQBF) (hfalse : DQBFFalse Φ) :
    Nonempty (DQForallExpResProof Φ) := by
  let annVars := allDQAnnVars Φ
  let insts := allDQInstantiations Φ
  let cnf := dqExpandedCNF Φ annVars insts
  have hunsat : CNF.Unsatisfiable cnf := by
    intro σ
    cases hsat : cnf.eval σ with
    | false => rfl
    | true =>
        exfalso
        refine hfalse ?_
        let uMapOf : QAssign → List (Nat × Bool) := fun α =>
          let k := assignIndex Φ.univVars α
          Φ.univVars.map fun u => (u, indexAssign Φ.univVars k u)
        have huMap_mem : ∀ α, uMapOf α ∈ allDQUnivMaps Φ := fun α =>
          List.mem_map.mpr ⟨assignIndex Φ.univVars α,
            List.mem_range.mpr (assignIndex_lt Φ.univVars α), rfl⟩
        have huMap_eval : ∀ α u, u ∈ Φ.univVars → lookupUAssign (uMapOf α) u = α u := by
          intro α u hu
          dsimp only [uMapOf]
          rw [lookupUAssign_map_nodup' _ hu]
          exact indexAssign_assignIndex Φ.univVars Φ.wf_univ α u hu
        let f : Nat → QAssign → Bool := fun y α =>
          let α' : QAssign := fun u => if u ∈ Φ.depSet y then α u else false
          match indexOfAnnVar? annVars (dqAnnotOf Φ y (uMapOf α')) with
          | some idx => σ idx
          | none => false
        have hf_deps : RespectsHenkinDeps Φ f := by
          intro y _ α₁ α₂ hag
          have heq : (fun u => if u ∈ Φ.depSet y then α₁ u else false) =
              (fun u => if u ∈ Φ.depSet y then α₂ u else false) := by
            funext u
            by_cases hu : u ∈ Φ.depSet y
            · simp [hu, hag u hu]
            · simp [hu]
          simp only [f, heq]
        refine ⟨f, hf_deps, fun α => (evalMatrix_eq_true_iff Φ.matrix _).mpr fun c hc => ?_⟩
        by_cases huniv : dqUnivLitsFalsified Φ c (uMapOf α) = true
        · have hhex : ∀ ls : QClause, (∀ l ∈ ls, l ∈ c) →
              ∃ ec, dqExpandExistLits Φ annVars ls (uMapOf α) = some ec := by
            intro ls hls
            induction ls with
            | nil => exact ⟨[], rfl⟩
            | cons l ls ih =>
                obtain ⟨rest, hrest⟩ := ih fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')
                dsimp only [dqExpandExistLits]
                by_cases hle : l.var ∈ Φ.existVars
                · have hm : dqAnnotOf Φ l.var (uMapOf α) ∈ annVars :=
                    List.mem_flatMap.mpr ⟨l.var, hle, List.mem_map.mpr ⟨uMapOf α, huMap_mem α, rfl⟩⟩
                  obtain ⟨idx, hidx⟩ := indexOfAnnVar?_isSome_of_mem annVars hm
                  exact ⟨⟨idx, l.sign⟩ :: rest, by simp [hle, hidx, hrest]⟩
                · exact ⟨rest, by simp [hle, hrest]⟩
          obtain ⟨ec, hec⟩ := hhex c fun _ h => h
          have hec_mem : ec ∈ cnf := List.mem_filterMap.mpr ⟨(c, uMapOf α),
            List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨uMapOf α, huMap_mem α, rfl⟩⟩,
            by simp [dqExpandAxiom, hc, huniv, hec]⟩
          have hec_sat := (CNF.eval_eq_true_iff cnf σ).mp hsat ec hec_mem
          have hlift : ∀ ls : QClause, ∀ ec' : PigeonholeTreeResolution.Clause annVars.length,
              (∀ l ∈ ls, l ∈ c) →
              dqExpandExistLits Φ annVars ls (uMapOf α) = some ec' →
              PigeonholeTreeResolution.Clause.eval ec' σ = true →
              ∃ l ∈ ls, l.eval (Φ.skolemPlay f α) = true := by
            intro ls
            induction ls with
            | nil =>
                intro ec' _ h1 h2
                cases h1
                cases h2
            | cons l ls ih =>
                intro ec' hls h1 h2
                dsimp only [dqExpandExistLits] at h1
                by_cases hle : l.var ∈ Φ.existVars
                · simp only [hle, ↓reduceIte] at h1
                  rcases hidx : indexOfAnnVar? annVars (dqAnnotOf Φ l.var (uMapOf α)) with
                    _ | idx <;> rw [hidx] at h1
                  · cases h1
                  · rcases hrest : dqExpandExistLits Φ annVars ls (uMapOf α) with _ | rest <;>
                      rw [hrest] at h1
                    · cases h1
                    · cases h1
                      simp only [Clause.eval_cons, Bool.or_eq_true] at h2
                      rcases h2 with hhd | htl
                      · refine ⟨l, List.mem_cons_self, ?_⟩
                        rw [QLit.eval, DQBF.skolemPlay_exist _ _ hle]
                        have hcongr : dqAnnotOf Φ l.var (uMapOf
                            (fun u => if u ∈ Φ.depSet l.var then α u else false)) =
                            dqAnnotOf Φ l.var (uMapOf α) := by
                          dsimp only [dqAnnotOf]
                          congr 1
                          refine List.map_congr_left fun u hu => ?_
                          have huU := (Φ.wf_deps l.var hle).2 u hu
                          rw [huMap_eval _ u huU, huMap_eval _ u huU]
                          simp only [hu, ↓reduceIte]
                        have hidx' : indexOfAnnVar? annVars (dqAnnotOf Φ l.var (uMapOf
                            (fun u => if u ∈ Φ.depSet l.var then α u else false))) = some idx := by
                          rwa [hcongr]
                        have hfy : f l.var α = σ idx := by
                          dsimp only [f]
                          rw [hidx']
                        rw [hfy]
                        exact hhd
                      · obtain ⟨l', hl', hlev⟩ :=
                          ih rest (fun x hx => hls x (List.mem_cons_of_mem _ hx)) hrest htl
                        exact ⟨l', List.mem_cons_of_mem _ hl', hlev⟩
                · simp only [hle, ↓reduceIte] at h1
                  obtain ⟨l', hl', hlev⟩ :=
                    ih ec' (fun x hx => hls x (List.mem_cons_of_mem _ hx)) h1 h2
                  exact ⟨l', List.mem_cons_of_mem _ hl', hlev⟩
          obtain ⟨l, hl, hlev⟩ := hlift c ec (fun _ h => h) hec hec_sat
          exact (QClause.eval_eq_true_iff c _).mpr ⟨l, hl, hlev⟩
        · have hfals : dqUnivLitsFalsified Φ c (uMapOf α) = false := by
            cases h : dqUnivLitsFalsified Φ c (uMapOf α) <;> [rfl; exact absurd h huniv]
          obtain ⟨l, hl, hln⟩ := List.all_eq_false.mp hfals
          by_cases hle : l.var ∈ Φ.existVars
          · simp [hle] at hln
          · have hlu : l.var ∈ Φ.univVars := (Φ.wf_matrix c hc l hl).resolve_right hle
            simp only [hle, ↓reduceIte] at hln
            have hlt : (lookupUAssign (uMapOf α) l.var == l.sign) = true := by
              cases hb : (lookupUAssign (uMapOf α) l.var == l.sign) <;> simp_all
            refine (QClause.eval_eq_true_iff c _).mpr ⟨l, hl, ?_⟩
            rw [QLit.eval, DQBF.skolemPlay_non_exist _ _ hle, ← huMap_eval α l.var hlu]
            exact hlt
  exact ⟨{ annVars := annVars, instantiations := insts, dagProof := dagResOfUnsat cnf hunsat }⟩

/-! ## Section 5: Non-Linear Henkin Formulas (`nonLinearEqDQBF`) and `Q-Res` Unsoundness -/

/-- Matrix of the `(2n + 2)`-variable non-linear Henkin formula `nonLinearEqDQBF`:
universals `x₀,…,x_{n-1}` (`0..n-1`) and `z₀,…,z_{n-1}` (`n..2n-1`), existentials `y = 2n` and
`w = 2n + 1`, enforcing `x = 0ⁿ ∧ z = 0ⁿ → y ≠ w` and `(x ≠ 0ⁿ ∨ z ≠ 0ⁿ) → y = w`. -/
def nonLinearEqMatrix (n : Nat) : List QClause :=
  let allZeroPos : QClause :=
    (List.range (2 * n)).map (fun i => ⟨i, true⟩) ++ [⟨2 * n, true⟩, ⟨2 * n + 1, true⟩]
  let allZeroNeg : QClause :=
    (List.range (2 * n)).map (fun i => ⟨i, true⟩) ++ [⟨2 * n, false⟩, ⟨2 * n + 1, false⟩]
  let eqOfX : List QClause := (List.range n).flatMap fun i =>
    [[⟨i, false⟩, ⟨2 * n, false⟩, ⟨2 * n + 1, true⟩],
      [⟨i, false⟩, ⟨2 * n, true⟩, ⟨2 * n + 1, false⟩]]
  let eqOfZ : List QClause := (List.range n).flatMap fun i =>
    [[⟨n + i, false⟩, ⟨2 * n, false⟩, ⟨2 * n + 1, true⟩],
      [⟨n + i, false⟩, ⟨2 * n, true⟩, ⟨2 * n + 1, false⟩]]
  [allZeroPos, allZeroNeg] ++ eqOfX ++ eqOfZ

/-- Dependency sets of `nonLinearEqDQBF`: `D(2n) = {0,…,n-1}` and `D(2n + 1) = {n,…,2n-1}`. -/
def nonLinearEqDeps (n v : Nat) : List Nat :=
  if v = 2 * n then List.range n
  else if v = 2 * n + 1 then (List.range n).map (n + ·)
  else []

/-- **Non-Linear Henkin Equality `DQBF` (`nonLinearEqDQBF`):**
`D(y) = {x₀,…,x_{n-1}}` and `D(w) = {z₀,…,z_{n-1}}` are disjoint incomparable dependency sets. -/
def nonLinearEqDQBF (n : Nat) : DQBF where
  univVars := List.range (2 * n)
  existVars := [2 * n, 2 * n + 1]
  depSet := nonLinearEqDeps n
  matrix := nonLinearEqMatrix n
  wf_univ := List.nodup_range
  wf_exist := by simp [List.nodup_cons]
  wf_disjoint := by
    intro v hv
    have hvlt := List.mem_range.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  wf_deps := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · refine ⟨?_, fun u hu => ?_⟩
      · simp [nonLinearEqDeps, List.nodup_range]
      · simp only [nonLinearEqDeps, ↓reduceIte, List.mem_range] at hu ⊢
        omega
    · have hne : 2 * n + 1 ≠ 2 * n := by omega
      refine ⟨?_, fun u hu => ?_⟩
      · simp only [nonLinearEqDeps, hne, ↓reduceIte]
        exact (List.nodup_map_iff_inj_on List.nodup_range).mpr fun a _ b _ h => by omega
      · simp only [nonLinearEqDeps, hne, ↓reduceIte, List.mem_map, List.mem_range] at hu
        obtain ⟨i, hi, rfl⟩ := hu
        exact List.mem_range.mpr (by omega)
  wf_matrix := by
    intro c hc l hl
    simp only [nonLinearEqMatrix, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hc
    rcases hc with ((rfl | rfl) | ⟨i, hi, hci⟩) | ⟨i, hi, hci⟩
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
        have hjlt := List.mem_range.mp hj
        exact Or.inl (List.mem_range.mpr (by dsimp only; omega))
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inr List.mem_cons_self
        · rw [List.mem_singleton.mp hl]; exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
        have hjlt := List.mem_range.mp hj
        exact Or.inl (List.mem_range.mpr (by dsimp only; omega))
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inr List.mem_cons_self
        · rw [List.mem_singleton.mp hl]; exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases hci with rfl | rfl
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inl (List.mem_range.mpr (by dsimp only; omega))
        · rcases List.mem_cons.mp hl with rfl | hl
          · exact Or.inr List.mem_cons_self
          · rw [List.mem_singleton.mp hl]; exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inl (List.mem_range.mpr (by dsimp only; omega))
        · rcases List.mem_cons.mp hl with rfl | hl
          · exact Or.inr List.mem_cons_self
          · rw [List.mem_singleton.mp hl]; exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases hci with rfl | rfl
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inl (List.mem_range.mpr (by dsimp only; omega))
        · rcases List.mem_cons.mp hl with rfl | hl
          · exact Or.inr List.mem_cons_self
          · rw [List.mem_singleton.mp hl]; exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inl (List.mem_range.mpr (by dsimp only; omega))
        · rcases List.mem_cons.mp hl with rfl | hl
          · exact Or.inr List.mem_cons_self
          · rw [List.mem_singleton.mp hl]; exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **`nonLinearEqDQBF` is false (`1 ≤ n`):** no Henkin-respecting Skolem functions `y(x), w(z)`
can simultaneously enforce `y(0ⁿ) ≠ w(0ⁿ)` and `y(x) = w(z)` whenever `x ≠ 0ⁿ` or `z ≠ 0ⁿ`. -/
theorem nonLinearEqDQBF_false {n : Nat} (hn : 1 ≤ n) : DQBFFalse (nonLinearEqDQBF n) := by
  rintro ⟨f, hf, hsat⟩
  let α00 : QAssign := fun _ => false
  let α10 : QAssign := fun v => decide (v = 0)
  let α01 : QAssign := fun v => decide (v = n)
  let α11 : QAssign := fun v => decide (v = 0 ∨ v = n)
  have hy_mem : 2 * n ∈ (nonLinearEqDQBF n).existVars := List.mem_cons_self
  have hw_mem : 2 * n + 1 ∈ (nonLinearEqDQBF n).existVars :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hy0 : f (2 * n) α00 = f (2 * n) α01 := by
    refine hf _ hy_mem α00 α01 fun u hu => ?_
    simp only [nonLinearEqDQBF, nonLinearEqDeps, ↓reduceIte, List.mem_range] at hu
    simp [α00, α01, show u ≠ n from by omega]
  have hy1 : f (2 * n) α10 = f (2 * n) α11 := by
    refine hf _ hy_mem α10 α11 fun u hu => ?_
    simp only [nonLinearEqDQBF, nonLinearEqDeps, ↓reduceIte, List.mem_range] at hu
    simp [α10, α11, show u ≠ n from by omega]
  have hw0 : f (2 * n + 1) α00 = f (2 * n + 1) α10 := by
    refine hf _ hw_mem α00 α10 fun u hu => ?_
    have hne : 2 * n + 1 ≠ 2 * n := by omega
    simp only [nonLinearEqDQBF, nonLinearEqDeps, hne, ↓reduceIte, List.mem_map, List.mem_range] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    have hnz : n ≠ 0 := by omega
    simp [α00, α10, hnz]
  have hw1 : f (2 * n + 1) α01 = f (2 * n + 1) α11 := by
    refine hf _ hw_mem α01 α11 fun u hu => ?_
    have hne : 2 * n + 1 ≠ 2 * n := by omega
    simp only [nonLinearEqDQBF, nonLinearEqDeps, hne, ↓reduceIte, List.mem_map, List.mem_range] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    have hnz : n ≠ 0 := by omega
    simp [α01, α11, hnz]
  have h00p := (evalMatrix_eq_true_iff _ _).mp (hsat α00)
    ((List.range (2 * n)).map (fun i => ⟨i, true⟩) ++ [⟨2 * n, true⟩, ⟨2 * n + 1, true⟩])
    (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  have h00n := (evalMatrix_eq_true_iff _ _).mp (hsat α00)
    ((List.range (2 * n)).map (fun i => ⟨i, true⟩) ++ [⟨2 * n, false⟩, ⟨2 * n + 1, false⟩])
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hx0_1 : ∀ α : QAssign, α 0 = true → f (2 * n) α = f (2 * n + 1) α := by
    intro α hα0
    have ha := (evalMatrix_eq_true_iff _ _).mp (hsat α)
      [⟨0, false⟩, ⟨2 * n, false⟩, ⟨2 * n + 1, true⟩]
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hn, List.mem_cons_self⟩)))
    have hb := (evalMatrix_eq_true_iff _ _).mp (hsat α)
      [⟨0, false⟩, ⟨2 * n, true⟩, ⟨2 * n + 1, false⟩]
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hn,
          List.mem_cons_of_mem _ List.mem_cons_self⟩)))
    have h0ne : 0 ∉ (nonLinearEqDQBF n).existVars := by simp [nonLinearEqDQBF]; omega
    simp only [QClause.eval, List.any_cons, List.any_nil, Bool.or_false, QLit.eval,
      DQBF.skolemPlay_non_exist _ _ h0ne, hα0, DQBF.skolemPlay_exist _ _ hy_mem,
      DQBF.skolemPlay_exist _ _ hw_mem] at ha hb
    cases hy : f (2 * n) α <;> cases hw : f (2 * n + 1) α <;> simp_all
  have hz0_1 : ∀ α : QAssign, α n = true → f (2 * n) α = f (2 * n + 1) α := by
    intro α hαn
    have ha := (evalMatrix_eq_true_iff _ _).mp (hsat α)
      [⟨n + 0, false⟩, ⟨2 * n, false⟩, ⟨2 * n + 1, true⟩]
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hn, List.mem_cons_self⟩))
    have hb := (evalMatrix_eq_true_iff _ _).mp (hsat α)
      [⟨n + 0, false⟩, ⟨2 * n, true⟩, ⟨2 * n + 1, false⟩]
      (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨0, List.mem_range.mpr hn, List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have hn_ne : n ∉ (nonLinearEqDQBF n).existVars := by simp [nonLinearEqDQBF]; omega
    simp only [Nat.add_zero] at ha hb
    simp only [QClause.eval, List.any_cons, List.any_nil, Bool.or_false, QLit.eval,
      DQBF.skolemPlay_non_exist _ _ hn_ne, hαn, DQBF.skolemPlay_exist _ _ hy_mem,
      DQBF.skolemPlay_exist _ _ hw_mem] at ha hb
    cases hy : f (2 * n) α <;> cases hw : f (2 * n + 1) α <;> simp_all
  have h10 := hx0_1 α10 (by simp [α10])
  have h01 := hz0_1 α01 (by simp [α01])
  have h11 := hx0_1 α11 (by simp [α11])
  have hmap_f : ((List.range (2 * n)).map fun i => (⟨i, true⟩ : QLit)).any
      (fun l => l.eval ((nonLinearEqDQBF n).skolemPlay f α00)) = false := by
    rw [List.any_eq_false]
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    have hjne : j ∉ (nonLinearEqDQBF n).existVars := by
      simp [nonLinearEqDQBF]; have := List.mem_range.mp hj; omega
    simp [QLit.eval, DQBF.skolemPlay_non_exist _ _ hjne, α00]
  simp only [QClause.eval, List.any_append] at h00p h00n
  rw [hmap_f, Bool.false_or] at h00p h00n
  simp only [List.any_cons, List.any_nil, Bool.or_false, QLit.eval,
    DQBF.skolemPlay_exist _ _ hy_mem, DQBF.skolemPlay_exist _ _ hw_mem] at h00p h00n
  cases hyv : f (2 * n) α00 <;> cases hwv : f (2 * n + 1) α00 <;> simp_all

/-- Every clause of `nonLinearEqMatrix n` is non-tautological (`isNonTaut cl = true`). -/
theorem nonLinearEqMatrix_nonTaut (n : Nat) :
    ∀ cl ∈ nonLinearEqMatrix n, isNonTaut cl = true := by
  intro cl hcl
  unfold isNonTaut
  suffices hbot : isTautology cl = false by simp [hbot]
  by_contra ht
  have ht' : isTautology cl = true := Bool.eq_true_of_not_eq_false ht
  obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht'
  have hc := of_decide_eq_true hcomp
  simp only [nonLinearEqMatrix, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hcl
  rcases hcl with ((rfl | rfl) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩
  · rcases List.mem_append.mp hl with h1 | h1 <;> rcases List.mem_append.mp hc with h2 | h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨b, _, hb⟩ := List.mem_map.mp h2
      simp only [QLit.mk.injEq] at hb; cases hb.2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      have := List.mem_range.mp ha
      simp only [List.mem_cons, List.not_mem_nil, or_false, QLit.mk.injEq] at h2; omega
    · obtain ⟨b, hb, hb'⟩ := List.mem_map.mp h2
      have := List.mem_range.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> simp only [QLit.mk.injEq] at hb' <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp at h2
  · rcases List.mem_append.mp hl with h1 | h1 <;> rcases List.mem_append.mp hc with h2 | h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨b, _, hb⟩ := List.mem_map.mp h2
      simp only [QLit.mk.injEq] at hb; cases hb.2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      have := List.mem_range.mp ha
      simp only [List.mem_cons, List.not_mem_nil, or_false, QLit.mk.injEq] at h2; omega
    · obtain ⟨b, hb, hb'⟩ := List.mem_map.mp h2
      have := List.mem_range.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> simp only [QLit.mk.injEq] at hb' <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp at h2
  · rcases h with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hc
      rcases hl with rfl | rfl | rfl <;> rcases hc with hc | hc | hc <;>
        injection hc with hv hs <;> first | (cases hs; done) | (dsimp only at hv; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hc
      rcases hl with rfl | rfl | rfl <;> rcases hc with hc | hc | hc <;>
        injection hc with hv hs <;> first | (cases hs; done) | (dsimp only at hv; omega)
  · rcases h with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hc
      rcases hl with rfl | rfl | rfl <;> rcases hc with hc | hc | hc <;>
        injection hc with hv hs <;> first | (cases hs; done) | (dsimp only at hv; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hc
      rcases hl with rfl | rfl | rfl <;> rcases hc with hc | hc | hc <;>
        injection hc with hv hs <;> first | (cases hs; done) | (dsimp only at hv; omega)

/-- **Completeness separation on `nonLinearEqDQBF`:**
`DQForallExpResProof` refutes `nonLinearEqDQBF n` (`1 ≤ n`), whereas `DQResProof` (`DQ-Res`)
cannot refute `nonLinearEqDQBF n` at all because every existential resolution yields a tautology
and no `∀-red` step is permitted. -/
theorem dqres_incomplete_on_nonLinearEqDQBF {n : Nat} (hn : 1 ≤ n) :
    Nonempty (DQForallExpResProof (nonLinearEqDQBF n)) ∧
    (DQResProof (nonLinearEqDQBF n) → False) := by
  refine ⟨dqForallExpRes_complete (nonLinearEqDQBF n) (nonLinearEqDQBF_false hn), fun π => ?_⟩
  have honly : ∀ (ss : List DQResStep) (prev : List QClause),
      (∀ d ∈ prev, d ∈ nonLinearEqMatrix n) →
      dqStepsValid false (nonLinearEqDQBF n) prev ss = true →
      ∀ s ∈ ss, s.clause ∈ nonLinearEqMatrix n := by
    intro ss
    induction ss with
    | nil => intro _ _ _ _ hs; cases hs
    | cons s ss ih =>
        intro prev hp hv s' hs'
        simp only [dqStepsValid, Bool.and_eq_true] at hv
        have hs_in : s.clause ∈ nonLinearEqMatrix n := by
          have hs := hv.1
          cases s with
          | axiomClause c =>
              simp only [DQResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
              exact hs.1
          | univRed u idx c =>
              exfalso
              simp only [DQResStep.isValid] at hs
              rcases hget : prev[idx]? with _ | c₀ <;> rw [hget] at hs
              · cases hs
              · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
                  Bool.not_eq_true', decide_eq_false_iff_not] at hs
                have hu_lt : u < 2 * n :=
                  List.mem_range.mp (by simpa [nonLinearEqDQBF] using hs.1.1.1.1)
                have hc₀ := hp c₀ (List.mem_of_getElem? hget)
                have hdep := hs.1.1.1.2
                have hy_in : ∀ c₀ ∈ nonLinearEqMatrix n,
                    (∃ s, ⟨2 * n, s⟩ ∈ c₀) ∧ (∃ t, ⟨2 * n + 1, t⟩ ∈ c₀) := by
                  intro c₁ hc₁
                  simp only [nonLinearEqMatrix, List.mem_append, List.mem_cons, List.not_mem_nil,
                    or_false, List.mem_flatMap, List.mem_range] at hc₁
                  rcases hc₁ with ((rfl | rfl) | ⟨_, _, h⟩) | ⟨_, _, h⟩
                  · exact ⟨⟨true, by simp⟩, ⟨true, by simp⟩⟩
                  · exact ⟨⟨false, by simp⟩, ⟨false, by simp⟩⟩
                  · rcases h with rfl | rfl
                    · exact ⟨⟨false, by simp⟩, ⟨true, by simp⟩⟩
                    · exact ⟨⟨true, by simp⟩, ⟨false, by simp⟩⟩
                  · rcases h with rfl | rfl
                    · exact ⟨⟨false, by simp⟩, ⟨true, by simp⟩⟩
                    · exact ⟨⟨true, by simp⟩, ⟨false, by simp⟩⟩
                obtain ⟨⟨sy, hsy⟩, ⟨sw, hsw⟩⟩ := hy_in c₀ hc₀
                by_cases hun : u < n
                · rcases hdep ⟨2 * n, sy⟩ hsy with h | h
                  · simp [nonLinearEqDQBF] at h
                  · exact h (by simp [nonLinearEqDQBF, nonLinearEqDeps, hun])
                · rcases hdep ⟨2 * n + 1, sw⟩ hsw with h | h
                  · simp [nonLinearEqDQBF] at h
                  · have hne : 2 * n + 1 ≠ 2 * n := by omega
                    exact h (by
                      simp only [nonLinearEqDQBF, nonLinearEqDeps, hne, ↓reduceIte,
                        List.mem_map, List.mem_range]
                      exact ⟨u - n, by omega, by omega⟩)
          | resolve pivot iL iR c =>
              exfalso
              simp only [DQResStep.isValid] at hs
              rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hs
              · cases hs
              · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hs
                · cases hs
                · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hs
                  obtain ⟨⟨⟨⟨⟨⟨hpiv, hmL⟩, hmR⟩, hsL⟩, hsR⟩, _⟩, hnt⟩ := hs
                  have hcL := hp cL (List.mem_of_getElem? hL)
                  have hcR := hp cR (List.mem_of_getElem? hR)
                  have hpiv_eq : pivot = 2 * n ∨ pivot = 2 * n + 1 := by
                    simpa [nonLinearEqDQBF] using hpiv
                  -- Every `cL` containing `⟨pivot, true⟩` and `cR` containing `⟨pivot, false⟩`
                  -- produce a tautology on resolution.
                  have hclassify : ∀ cl ∈ nonLinearEqMatrix n,
                      ((∀ i < 2 * n, (⟨i, true⟩ : QLit) ∈ cl) ∧
                        ∃ b : Bool, (⟨2 * n, b⟩ : QLit) ∈ cl ∧ (⟨2 * n + 1, b⟩ : QLit) ∈ cl) ∨
                      (∃ i < 2 * n, (⟨i, false⟩ : QLit) ∈ cl ∧
                        ∃ b : Bool, (⟨2 * n, b⟩ : QLit) ∈ cl ∧ (⟨2 * n + 1, !b⟩ : QLit) ∈ cl) := by
                    intro cl hcl
                    simp only [nonLinearEqMatrix, List.mem_append, List.mem_cons, List.not_mem_nil,
                      or_false, List.mem_flatMap, List.mem_range] at hcl
                    rcases hcl with ((rfl | rfl) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩
                    · exact Or.inl ⟨fun i hi => List.mem_append_left _
                          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩),
                        true, by simp, by simp⟩
                    · exact Or.inl ⟨fun i hi => List.mem_append_left _
                          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩),
                        false, by simp, by simp⟩
                    · rcases h with rfl | rfl
                      · exact Or.inr ⟨i, by omega, by simp, false, by simp, by simp⟩
                      · exact Or.inr ⟨i, by omega, by simp, true, by simp, by simp⟩
                    · rcases h with rfl | rfl
                      · exact Or.inr ⟨n + i, by omega, by simp, false, by simp, by simp⟩
                      · exact Or.inr ⟨n + i, by omega, by simp, true, by simp, by simp⟩
                  have hconcl : ∀ {l : QLit}, l ∈ cL → l ≠ ⟨pivot, true⟩ → l ∈ c :=
                    fun {l} hl hne => (hsL l hl).resolve_left hne
                  have hconcr : ∀ {l : QLit}, l ∈ cR → l ≠ ⟨pivot, false⟩ → l ∈ c :=
                    fun {l} hl hne => (hsR l hl).resolve_left hne
                  have hno_both : ∀ {v : Nat} {b₁ b₂ : Bool}, b₁ ≠ b₂ →
                      (⟨v, b₁⟩ : QLit) ∈ c → (⟨v, b₂⟩ : QLit) ∈ c → False := by
                    intro v b₁ b₂ hne h1 h2
                    have hb : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
                    rw [hb] at h2
                    exact nonTaut_no_complementary hnt h1 h2
                  have hyw_ne : 2 * n ≠ 2 * n + 1 := by omega
                  have hcl_uniq : ∀ cl ∈ nonLinearEqMatrix n, ∀ {v : Nat} {b₁ b₂ : Bool},
                      (⟨v, b₁⟩ : QLit) ∈ cl → (⟨v, b₂⟩ : QLit) ∈ cl → b₁ = b₂ := by
                    intro cl hcl v b₁ b₂ h1 h2
                    by_contra hne
                    have hb : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
                    rw [hb] at h2
                    exact nonTaut_no_complementary (nonLinearEqMatrix_nonTaut n cl hcl) h1 h2
                  rcases hclassify cL hcL with ⟨hLall, bL, hLy, hLw⟩ | ⟨i, hi, hiL, bL, hLy, hLw⟩ <;>
                  rcases hclassify cR hcR with ⟨hRall, bR, hRy, hRw⟩ | ⟨j, hj, hjR, bR, hRy, hRw⟩
                  · have hne_b : bL ≠ bR := by
                      intro heq; subst heq
                      rcases hpiv_eq with rfl | rfl
                      · have : true = bL := hcl_uniq cL hcL hmL hLy
                        have : false = bL := hcl_uniq cR hcR hmR hRy
                        cases bL <;> simp_all
                      · have : true = bL := hcl_uniq cL hcL hmL hLw
                        have : false = bL := hcl_uniq cR hcR hmR hRw
                        cases bL <;> simp_all
                    rcases hpiv_eq with rfl | rfl
                    · exact hno_both hne_b (hconcl hLw (by simp))
                        (hconcr hRw (by simp))
                    · exact hno_both hne_b (hconcl hLy (by simp))
                        (hconcr hRy (by simp))
                  · have hne_j : j ≠ pivot := by rcases hpiv_eq with rfl | rfl <;> omega
                    exact hno_both (by simp) (hconcl (hLall j hj)
                        (fun h => hne_j (congrArg QLit.var h)))
                      (hconcr hjR (fun h => hne_j (congrArg QLit.var h)))
                  · have hne_i : i ≠ pivot := by rcases hpiv_eq with rfl | rfl <;> omega
                    exact hno_both (by simp) (hconcl hiL (fun h => hne_i (congrArg QLit.var h)))
                      (hconcr (hRall i hi) (fun h => hne_i (congrArg QLit.var h)))
                  · rcases hpiv_eq with rfl | rfl
                    · have hbL : bL = true := hcl_uniq cL hcL hLy hmL
                      have hbR : bR = false := hcl_uniq cR hcR hRy hmR
                      exact hno_both (by simp [hbL, hbR])
                        (hconcl hLw (by simp))
                        (hconcr hRw (by simp))
                    · have hne_b : bL ≠ bR := by
                        intro heq; subst heq
                        cases hbl : bL
                        · rw [hbl] at hRw
                          exact Bool.false_ne_true (hcl_uniq cR hcR hmR hRw)
                        · rw [hbl] at hLw
                          exact Bool.false_ne_true.symm (hcl_uniq cL hcL hmL hLw)
                      exact hno_both hne_b (hconcl hLy (by simp))
                        (hconcr hRy (by simp))
        rcases List.mem_cons.mp hs' with rfl | hsm
        · exact hs_in
        · exact ih (prev ++ [s.clause])
            (fun d hd => (List.mem_append.mp hd).elim (hp d)
              (fun h => (List.mem_singleton.mp h) ▸ hs_in))
            hv.2 s' hsm
  have hnil := honly π.steps [] (fun _ h => by cases h) π.valid (π.steps.getLast π.nonempty)
    (List.getLast_mem π.nonempty)
  rw [π.last_nil] at hnil
  simp [nonLinearEqMatrix] at hnil

/-- **Every prenex linearization of `nonLinearEqDQBF` is true:**
any `PCNF` with matrix `nonLinearEqMatrix n` whose prefix orders `x_i < y` (`i < 2n` or
`i < n < y`) and `z_i < w` (`n + i < w`) evaluates to `true`. -/
theorem nonLinearEqDQBF_prenex_linearizations_true {n : Nat} (Φ : PCNF)
    (hmat : Φ.matrix = nonLinearEqMatrix n)
    (hxy : ∀ i < n, levelOf Φ.qprefix i < levelOf Φ.qprefix (2 * n))
    (hzw : ∀ i < n, levelOf Φ.qprefix (n + i) < levelOf Φ.qprefix (2 * n + 1))
    (hyq : quantOf Φ.qprefix (2 * n) = some .exist)
    (hwq : quantOf Φ.qprefix (2 * n + 1) = some .exist) :
    evalPCNF Φ = true := by
  rw [evalPCNF_eq_true_iff_exists_existStrategy]
  have hstrat : ∀ (target other : Nat),
      (target = 2 * n ∧ other = 2 * n + 1 ∨ target = 2 * n + 1 ∧ other = 2 * n) →
      quantOf Φ.qprefix target = some .exist →
      quantOf Φ.qprefix other = some .exist →
      (∀ u < 2 * n, quantOf Φ.qprefix u = some .univ →
        levelOf Φ.qprefix u < levelOf Φ.qprefix target) →
      ∃ E : ExistStrategy Φ, E.satisfies := by
    intro target other hpair htq hoq hprev
    have hne_to : target ≠ other := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    let pred (α : QAssign) : Bool := (List.range (2 * n)).all fun u =>
      if quantOf Φ.qprefix u == some .univ then !α u else true
    let resp : Nat → QAssign → Bool := fun v α =>
      if v = target then pred α else false
    have hresp : ∀ v, quantOf Φ.qprefix v = some .exist →
        ∀ a₁ a₂, AgreeBeforeUniv Φ.qprefix v a₁ a₂ → resp v a₁ = resp v a₂ := by
      intro v _ a₁ a₂ hag
      by_cases hv : v = target
      · subst hv
        simp only [resp, pred, ↓reduceIte]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [List.all_eq_true, List.mem_range]
        constructor <;> intro hall u hult
        · by_cases hqu : quantOf Φ.qprefix u = some .univ
          · have hu1 := hall u hult
            simpa [hqu, hag u hqu (hprev u hult hqu)] using hu1
          · simp [beq_false_of_ne hqu]
        · by_cases hqu : quantOf Φ.qprefix u = some .univ
          · have hu2 := hall u hult
            simpa [hqu, hag u hqu (hprev u hult hqu)] using hu2
          · simp [beq_false_of_ne hqu]
      · simp [resp, hv]
    let E : ExistStrategy Φ := ⟨resp, hresp⟩
    refine ⟨E, fun α => (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_⟩
    rw [hmat] at hc
    have hi_mem : ∀ i < 2 * n, i ∈ prefixVars Φ.qprefix := by
      intro i hi
      by_cases hin : i < n
      · refine Φ.wf_matrix [⟨i, false⟩, ⟨2 * n, false⟩, ⟨2 * n + 1, true⟩] ?_ ⟨i, false⟩
          List.mem_cons_self
        rw [hmat]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr hin, List.mem_cons_self⟩))
      · have hmem := Φ.wf_matrix [⟨n + (i - n), false⟩, ⟨2 * n, false⟩, ⟨2 * n + 1, true⟩]
          (by rw [hmat]; exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨i - n, List.mem_range.mpr (by omega), List.mem_cons_self⟩))
          ⟨n + (i - n), false⟩ List.mem_cons_self
        dsimp only at hmem
        rwa [show n + (i - n) = i by omega] at hmem
    have hplay_i : ∀ i < 2 * n, E.playAssign α i =
        (if quantOf Φ.qprefix i == some .univ then α i else false) := by
      intro i hi
      have hine : i ≠ target := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      dsimp only [ExistStrategy.playAssign]
      cases hq : quantOf Φ.qprefix i with
      | none =>
          exfalso
          obtain ⟨⟨q₀, v₀⟩, hmem₀, hv₀⟩ := List.mem_map.mp (hi_mem i hi)
          dsimp only at hv₀; subst hv₀
          have hq₀ := quantOf_eq_of_mem_nodup Φ.wf_prefix hmem₀
          rw [hq] at hq₀; cases hq₀
      | some q =>
          cases q
          · simp [E, resp, hine]
          · simp
    have htarget_val : E.playAssign α target = pred α := by
      simp [ExistStrategy.playAssign, htq, E, resp]
    have hother_val : E.playAssign α other = false := by
      simp [ExistStrategy.playAssign, hoq, E, resp, hne_to.symm]
    simp only [nonLinearEqMatrix, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hc
    by_cases hall : pred α = true
    · have hfalse : ∀ i < 2 * n, E.playAssign α i = false := fun i hi => by
        have hia := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
        rw [hplay_i i hi]
        cases hq : (quantOf Φ.qprefix i == some .univ) <;> simp_all
      have htt : E.playAssign α target = true := by rw [htarget_val, hall]
      rcases hc with ((rfl | rfl) | ⟨i, _, h⟩) | ⟨i, _, h⟩
      · refine (QClause.eval_eq_true_iff _ _).mpr ⟨⟨target, true⟩, List.mem_append_right _ ?_,
          by simp [QLit.eval, htt]⟩
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      · refine (QClause.eval_eq_true_iff _ _).mpr ⟨⟨other, false⟩, List.mem_append_right _ ?_,
          by simp [QLit.eval, hother_val]⟩
        rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
      · exact (QClause.eval_eq_true_iff _ _).mpr ⟨⟨i, false⟩, by
          rcases h with rfl | rfl <;> exact List.mem_cons_self,
          by simp [QLit.eval, hfalse i (by omega)]⟩
      · exact (QClause.eval_eq_true_iff _ _).mpr ⟨⟨n + i, false⟩, by
          rcases h with rfl | rfl <;> exact List.mem_cons_self,
          by simp [QLit.eval, hfalse (n + i) (by omega)]⟩
    · have hex : ∃ j < 2 * n, E.playAssign α j = true := by
        by_contra hno
        apply hall
        refine List.all_eq_true.mpr fun j hj => ?_
        have hjlt := List.mem_range.mp hj
        have hjf : E.playAssign α j = false := by
          cases hv : E.playAssign α j
          · rfl
          · exact False.elim (hno ⟨j, hjlt, hv⟩)
        rw [hplay_i j hjlt] at hjf
        cases hq : (quantOf Φ.qprefix j == some .univ) <;> simp_all
      have htf : E.playAssign α target = false := by
        rw [htarget_val]; exact Bool.eq_false_iff.mpr hall
      have h2nf : E.playAssign α (2 * n) = false := by
        rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
      have h2n1f : E.playAssign α (2 * n + 1) = false := by
        rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
      obtain ⟨j, hj, hjt⟩ := hex
      rcases hc with ((rfl | rfl) | ⟨_, _, h⟩) | ⟨_, _, h⟩
      · exact (QClause.eval_eq_true_iff _ _).mpr ⟨⟨j, true⟩,
          List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩),
          by simp [QLit.eval, hjt]⟩
      · exact (QClause.eval_eq_true_iff _ _).mpr ⟨⟨2 * n, false⟩,
          List.mem_append_right _ List.mem_cons_self, by simp [QLit.eval, h2nf]⟩
      · rcases h with rfl | rfl
        · exact (QClause.eval_eq_true_iff _ _).mpr ⟨⟨2 * n, false⟩,
            List.mem_cons_of_mem _ List.mem_cons_self, by simp [QLit.eval, h2nf]⟩
        · exact (QClause.eval_eq_true_iff _ _).mpr ⟨⟨2 * n + 1, false⟩,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            by simp [QLit.eval, h2n1f]⟩
      · rcases h with rfl | rfl
        · exact (QClause.eval_eq_true_iff _ _).mpr ⟨⟨2 * n, false⟩,
            List.mem_cons_of_mem _ List.mem_cons_self, by simp [QLit.eval, h2nf]⟩
        · exact (QClause.eval_eq_true_iff _ _).mpr ⟨⟨2 * n + 1, false⟩,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            by simp [QLit.eval, h2n1f]⟩
  by_cases hyw : levelOf Φ.qprefix (2 * n + 1) < levelOf Φ.qprefix (2 * n)
  · exact hstrat (2 * n) (2 * n + 1) (Or.inl ⟨rfl, rfl⟩) hyq hwq fun u hu _ => by
      by_cases hun : u < n
      · exact hxy u hun
      · have hzu := hzw (u - n) (by omega)
        rw [show n + (u - n) = u by omega] at hzu
        exact Nat.lt_trans hzu hyw
  · have hne : levelOf Φ.qprefix (2 * n) ≠ levelOf Φ.qprefix (2 * n + 1) := fun heq => by
      have hy_mem : 2 * n ∈ prefixVars Φ.qprefix :=
        List.mem_map.mpr ⟨(.exist, 2 * n), mem_of_quantOf_eq_some hyq, rfl⟩
      have hw_mem : 2 * n + 1 ∈ prefixVars Φ.qprefix :=
        List.mem_map.mpr ⟨(.exist, 2 * n + 1), mem_of_quantOf_eq_some hwq, rfl⟩
      have := levelOf_inj_of_nodup Φ.wf_prefix hy_mem hw_mem heq
      omega
    have hyw' : levelOf Φ.qprefix (2 * n) < levelOf Φ.qprefix (2 * n + 1) := by omega
    exact hstrat (2 * n + 1) (2 * n) (Or.inr ⟨rfl, rfl⟩) hwq hyq fun u hu _ => by
      by_cases hun : u < n
      · exact Nat.lt_trans (hxy u hun) hyw'
      · rw [show u = n + (u - n) by omega]
        exact hzw (u - n) (by omega)

/-- **Dependency-blind (naive) `Q-Res` is unsound on `DQBF` (`naive_qres_unsound_on_dqbf`):**
dropping universal literals without verifying `u ∉ Φ.depSet y` derives the empty clause from
a Henkin-satisfiable `DQBF`. -/
inductive NaiveQResStep where
  | axiomClause (c : QClause)
  | naiveUnivRed (u : Nat) (idx : Nat) (c : QClause)
  | resolve (pivot : Nat) (iL iR : Nat) (c : QClause)
  deriving DecidableEq, Repr

/-- Clause produced by a `NaiveQResStep`. -/
def NaiveQResStep.clause : NaiveQResStep → QClause
  | .axiomClause c => c
  | .naiveUnivRed _ _ c => c
  | .resolve _ _ _ c => c

/-- Validity checker for `NaiveQResStep` (omits the `u ∉ Φ.depSet y` check in `∀-red`). -/
def NaiveQResStep.isValid (Φ : DQBF) (prev : List QClause) : NaiveQResStep → Bool
  | .axiomClause c => decide (c ∈ Φ.matrix) && isNonTaut c
  | .naiveUnivRed u idx c =>
      match prev[idx]? with
      | none => false
      | some c₀ =>
          decide (u ∈ Φ.univVars) &&
          c₀.all (fun l => decide (l.var = u) || decide (l ∈ c)) &&
          c.all (fun l => decide (l ∈ c₀) && decide (l.var ≠ u)) &&
          isNonTaut c
  | .resolve pivot iL iR c =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          decide (pivot ∈ Φ.existVars) &&
          decide (({ var := pivot, sign := true } : QLit) ∈ cL) &&
          decide (({ var := pivot, sign := false } : QLit) ∈ cR) &&
          cL.all (fun l => decide (l = ⟨pivot, true⟩) || decide (l ∈ c)) &&
          cR.all (fun l => decide (l = ⟨pivot, false⟩) || decide (l ∈ c)) &&
          c.all (fun l =>
            (decide (l ∈ cL) && decide (l ≠ ⟨pivot, true⟩)) ||
            (decide (l ∈ cR) && decide (l ≠ ⟨pivot, false⟩))) &&
          isNonTaut c
      | _, _ => false

/-- Sequential validity for `NaiveQResStep` lists. -/
def naiveQStepsValid (Φ : DQBF) : List QClause → List NaiveQResStep → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid Φ prev && naiveQStepsValid Φ (prev ++ [s.clause]) ss

/-- Dependency-blind `Q-Res` refutation structure. -/
structure NaiveQResProof (Φ : DQBF) where
  steps : List NaiveQResStep
  valid : naiveQStepsValid Φ [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- **True non-linear `DQBF` family (`nonLinearEqTrueDQBF n`):**
universals `x₀,…,x_{n-1}` (`0..n-1`) and `z₀,…,z_{n-1}` (`n..2n-1`), existentials `y_i` (`2n+i`,
`D(y_i) = {x_i}`) and `w_i` (`3n+i`, `D(w_i) = {z_i}`), asserting `y_i ≠ x_i` and `w_i ≠ z_i`. -/
def nonLinearEqTrueDQBF (n : Nat) : DQBF where
  univVars := List.range (2 * n)
  existVars := (List.range n).map (2 * n + ·) ++ (List.range n).map (3 * n + ·)
  depSet v :=
    if 2 * n ≤ v ∧ v < 3 * n then [v - 2 * n]
    else if 3 * n ≤ v ∧ v < 4 * n then [v - 2 * n]
    else []
  matrix :=
    ((List.range n).flatMap fun i =>
      [[⟨i, true⟩, ⟨2 * n + i, true⟩], [⟨i, false⟩, ⟨2 * n + i, false⟩]]) ++
    ((List.range n).flatMap fun i =>
      [[⟨n + i, true⟩, ⟨3 * n + i, true⟩], [⟨n + i, false⟩, ⟨3 * n + i, false⟩]])
  wf_univ := List.nodup_range
  wf_exist := by
    refine List.nodup_append.mpr
      ⟨(List.nodup_map_iff_inj_on List.nodup_range).mpr fun a _ b _ h => by omega,
       (List.nodup_map_iff_inj_on List.nodup_range).mpr fun a _ b _ h => by omega, ?_⟩
    intro a ha b hb heq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have := List.mem_range.mp hi; have := List.mem_range.mp hj; omega
  wf_disjoint := by
    intro v hv hm
    have hvlt := List.mem_range.mp hv
    rcases List.mem_append.mp hm with hm | hm <;> obtain ⟨i, _, hi⟩ := List.mem_map.mp hm <;> omega
  wf_deps := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy <;>
      have hilt := List.mem_range.mp hi
    · refine ⟨?_, fun u hu => ?_⟩
      · split
        · exact List.nodup_singleton _
        · split <;> [exact List.nodup_singleton _; exact List.nodup_nil]
      · split at hu
        · rw [List.mem_singleton.mp hu]; exact List.mem_range.mpr (by omega)
        · exfalso; omega
    · refine ⟨?_, fun u hu => ?_⟩
      · split
        · exact List.nodup_singleton _
        · split <;> [exact List.nodup_singleton _; exact List.nodup_nil]
      · split at hu
        · exfalso; omega
        · split at hu
          · rw [List.mem_singleton.mp hu]; exact List.mem_range.mpr (by omega)
          · exfalso; omega
  wf_matrix := by
    intro c hc l hl
    rcases List.mem_append.mp hc with hc | hc <;>
      obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc <;> have hilt := List.mem_range.mp hi
    · rcases List.mem_cons.mp hci with rfl | hci
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inl (List.mem_range.mpr (by dsimp only; omega))
        · rw [List.mem_singleton.mp hl]
          exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
      · rw [List.mem_singleton.mp hci] at hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inl (List.mem_range.mpr (by dsimp only; omega))
        · rw [List.mem_singleton.mp hl]
          exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
    · rcases List.mem_cons.mp hci with rfl | hci
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inl (List.mem_range.mpr (by dsimp only; omega))
        · rw [List.mem_singleton.mp hl]
          exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
      · rw [List.mem_singleton.mp hci] at hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inl (List.mem_range.mpr (by dsimp only; omega))
        · rw [List.mem_singleton.mp hl]
          exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩))

/-- **`nonLinearEqTrueDQBF n` is Henkin-satisfiable (`DQBFTrue`), yet dependency-blind `Q-Res`
falsely refutes it (`naive_qres_unsound_on_dqbf`).** -/
theorem naive_qres_unsound_on_dqbf {n : Nat} (hn : 1 ≤ n) :
    DQBFTrue (nonLinearEqTrueDQBF n) ∧ Nonempty (NaiveQResProof (nonLinearEqTrueDQBF n)) := by
  refine ⟨⟨fun y α => !α (y - 2 * n), ?_, ?_⟩, ⟨?_⟩⟩
  · intro y hy α₁ α₂ hag
    rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy <;>
      have hilt := List.mem_range.mp hi
    · dsimp only; rw [show 2 * n + i - 2 * n = i by omega]
      refine congrArg Bool.not (hag i ?_)
      dsimp only [nonLinearEqTrueDQBF]
      split
      · rw [show 2 * n + i - 2 * n = i by omega]; exact List.mem_cons_self
      · exfalso; omega
    · dsimp only; rw [show 3 * n + i - 2 * n = n + i by omega]
      refine congrArg Bool.not (hag (n + i) ?_)
      dsimp only [nonLinearEqTrueDQBF]
      split
      · exfalso; omega
      · split
        · rw [show 3 * n + i - 2 * n = n + i by omega]; exact List.mem_cons_self
        · exfalso; omega
  · intro α
    refine (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_
    rcases List.mem_append.mp hc with hc | hc <;>
      obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc <;> have hilt := List.mem_range.mp hi
    · have hne : i ∉ (nonLinearEqTrueDQBF n).existVars := by
        intro h; rcases List.mem_append.mp h with h | h <;>
          obtain ⟨j, _, hj⟩ := List.mem_map.mp h <;> omega
      have he : 2 * n + i ∈ (nonLinearEqTrueDQBF n).existVars :=
        List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
      rcases List.mem_cons.mp hci with rfl | hci
      · simp [QClause.eval, QLit.eval, DQBF.skolemPlay_non_exist _ _ hne,
          DQBF.skolemPlay_exist _ _ he]
      · rw [List.mem_singleton.mp hci]
        simp [QClause.eval, QLit.eval, DQBF.skolemPlay_non_exist _ _ hne,
          DQBF.skolemPlay_exist _ _ he]
    · have hne : n + i ∉ (nonLinearEqTrueDQBF n).existVars := by
        intro h; rcases List.mem_append.mp h with h | h <;>
          obtain ⟨j, _, hj⟩ := List.mem_map.mp h <;> omega
      have he : 3 * n + i ∈ (nonLinearEqTrueDQBF n).existVars :=
        List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
      rcases List.mem_cons.mp hci with rfl | hci
      · simp [QClause.eval, QLit.eval, DQBF.skolemPlay_non_exist _ _ hne,
          DQBF.skolemPlay_exist _ _ he, show 3 * n + i - 2 * n = n + i from by omega]
      · rw [List.mem_singleton.mp hci]
        simp [QClause.eval, QLit.eval, DQBF.skolemPlay_non_exist _ _ hne,
          DQBF.skolemPlay_exist _ _ he, show 3 * n + i - 2 * n = n + i from by omega]
  · exact
      { steps :=
          [ .axiomClause [⟨0, true⟩, ⟨2 * n, true⟩]
          , .axiomClause [⟨0, false⟩, ⟨2 * n, false⟩]
          , .naiveUnivRed 0 0 [⟨2 * n, true⟩]
          , .naiveUnivRed 0 1 [⟨2 * n, false⟩]
          , .resolve (2 * n) 2 3 []
          ]
        valid := by
          have h0 : 0 < n := hn
          have h0u : 0 ∈ (nonLinearEqTrueDQBF n).univVars := List.mem_range.mpr (by omega)
          have h2ne : 2 * n ∈ (nonLinearEqTrueDQBF n).existVars :=
            List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_range.mpr h0, rfl⟩)
          have hc1 : [⟨0, true⟩, ⟨2 * n, true⟩] ∈ (nonLinearEqTrueDQBF n).matrix :=
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0,
              List.mem_cons_self⟩)
          have hc2 : [⟨0, false⟩, ⟨2 * n, false⟩] ∈ (nonLinearEqTrueDQBF n).matrix :=
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h0,
              List.mem_cons_of_mem _ List.mem_cons_self⟩)
          have hne0 : 0 ≠ 2 * n := by omega
          have hne0' : 2 * n ≠ 0 := by omega
          simp [naiveQStepsValid, NaiveQResStep.isValid, NaiveQResStep.clause,
            hc1, hc2, h0u, h2ne, isNonTaut, isTautology, hne0, hne0']
        nonempty := by simp
        last_nil := rfl }

end PNP.HenkinDQBFAndDependencyCalc

