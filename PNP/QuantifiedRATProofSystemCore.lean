/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFProofComplexityCore

/-!
# Quantified Resolution Asymmetric Tautology (`QRAT`) and Its Soundness

This module formalizes the clausal `QRAT` proof system of Heule, Seidl, and Biere
(*IJCAR 2014* / *J. Autom. Reason.* 58(1), 2017) over the prenex CNF QBFs (`PCNF`) of
`PNP.QBFProofComplexityCore`, and proves that every rule preserves QBF truth, so that every
`QRAT` derivation of the empty clause certifies falsity.

## Rules

A `QRAT` proof transforms the matrix `F` of a QBF with fixed prefix `P` step by step:

* `ATA` (`QRATStep.atAdd`): add a clause `C` that is an asymmetric tautology w.r.t. `F`, i.e.
  unit propagation on `F ∧ ¬C` reaches a conflict (`F ∧ ¬C ⊢₁ ⊥`).
* `QRATA` (`QRATStep.qratAdd`): add a clause `C` containing an existential literal `l` such that
  for every `D ∈ F` with `¬l ∈ D` the *outer resolvent* `C ∪ O_D` is an asymmetric tautology,
  where `O_D` keeps the literals of `D` quantified strictly to the left of `l`.
* `QRATE` (`QRATStep.qratElim`): delete a clause that has `QRAT` on an existential literal with
  respect to the remaining clauses (an equivalence-preserving elimination).
* `QRATU` (`QRATStep.qratUniv`): derive `C` from a clause `C ∨ l` with universal `l` when, for
  every `D ∈ F` with `¬l ∈ D`, the outer resolvent `C ∪ O_D` is an asymmetric tautology.
* `UR` (`QRATStep.univRed`): ordinary universal reduction (`∀-red`) as in `Q-Res`.
  Both universal rules *add* the reduced clause; the original can be removed by deletion.
* clause deletion (`QRATStep.delete`).

Asymmetric-tautology checks are certified by hint-guided unit propagation (`rupCheck`): the proof
names the clauses that become unit (or conflicting) in order, as in `LRAT`-style checkers.
Tautological clauses are accepted outright. Hints are referenced by clause *value* and must occur
in the current matrix, so the checker is a total computable function (`runQRAT`).

## Main results

* `rupCheck_sound`, `atCheck_sound`, `hasQRAT_sound`: soundness of the propagation certificates.
* `skolemModel_qrata`, `skolemModel_qratu`, `skolemModel_univRed`: every rule maps an existential
  Skolem model of the old matrix to one of the new matrix by an explicit *strategy repair*.
  For `QRATA` the repaired Skolem function for `var l` forces `l` true exactly when every clause
  containing `¬l` is already satisfied by the outer part of the play; for `QRATU` the existential
  player pretends that the universal player set `l` false under the same outer condition.
* `qrat_step_preserves_sat`, `runQRAT_preserves_sat`: truth preservation for steps and runs.
* `qrata_equiv`, `qrate_equiv`: `QRATA` and `QRATE` are truth *equivalences*.
* `qratProof_sound`: a `QRATProof Φ` (derivation of the empty clause) forces `evalPCNF Φ = false`.
* `paddedQRATProof_sound`: the same for refutations over a prefix padded with fresh existential
  variables at an arbitrary position (`PaddedQRATProof`), the convention used to introduce
  extension variables (`evalPrefixAux_insert_exist`, `evalPCNF_padded`).
-/

namespace PNP.QuantifiedRATProofSystemCore

open PNP.QBFProofComplexityCore

/-! ## Section 1: Literals and Hint-Guided Unit Propagation -/

/-- Complement of a QBF literal. -/
def qlitNeg (l : QLit) : QLit := ⟨l.var, !l.sign⟩

/-- The complement keeps the variable. -/
@[simp] theorem qlitNeg_var (l : QLit) : (qlitNeg l).var = l.var := rfl

/-- Complementation is an involution. -/
@[simp] theorem qlitNeg_qlitNeg (l : QLit) : qlitNeg (qlitNeg l) = l := by
  cases l with
  | mk v s => simp only [qlitNeg, Bool.not_not]

/-- A complemented literal evaluates to the negation of the literal. -/
theorem eval_qlitNeg (l : QLit) (a : QAssign) : (qlitNeg l).eval a = !(l.eval a) := by
  cases l with
  | mk v s =>
      show (a v == !s) = !(a v == s)
      cases a v <;> cases s <;> rfl

/-- A literal is never complementary to itself. -/
theorem qlitNeg_ne_self (l : QLit) : qlitNeg l ≠ l := by
  intro h
  cases l with
  | mk v s =>
      have hs := congrArg QLit.sign h
      cases s <;> cases hs

/-- Two literals on the same variable are equal or complementary. -/
theorem eq_or_eq_qlitNeg_of_var_eq {k l : QLit} (h : k.var = l.var) : k = l ∨ k = qlitNeg l := by
  cases k with
  | mk kv ks =>
      cases l with
      | mk lv ls =>
          simp only at h
          subst h
          cases ks <;> cases ls
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inl rfl

/-- Evaluating a clause on a concatenation splits into a disjunction. -/
theorem QClause.eval_append (c d : QClause) (a : QAssign) :
    QClause.eval (c ++ d) a = (QClause.eval c a || QClause.eval d a) := by
  simp only [QClause.eval, List.any_append]

/-- Literal `k` is falsified by the trail `A` (a list of literals assumed true). -/
def litFalsified (A : List QLit) (k : QLit) : Bool := decide (qlitNeg k ∈ A)

/-- Hint-guided unit propagation from trail `A`: each hint clause must belong to `F`; its
literals not falsified by `A` are computed; if none remain the check succeeds (conflict), if all
remaining literals coincide with one literal `k` it is propagated, and otherwise the check fails. -/
def rupCheck (F : List QClause) : List QLit → List QClause → Bool
  | _, [] => false
  | A, D :: hs =>
      decide (D ∈ F) &&
        match D.filter (fun k => !litFalsified A k) with
        | [] => true
        | k :: ks => ks.all (fun k' => decide (k' = k)) && rupCheck F (k :: A) hs

/-- **Soundness of hint-guided unit propagation:** no assignment satisfying `F` and every literal
of the trail `A` can make `rupCheck F A hs` succeed. -/
theorem rupCheck_sound {F : List QClause} {a : QAssign} (hF : evalMatrix F a = true) :
    ∀ (hs : List QClause) (A : List QLit), (∀ k ∈ A, k.eval a = true) →
      rupCheck F A hs = false := by
  intro hs
  induction hs with
  | nil => intro _ _; rfl
  | cons D hs ih =>
      intro A hA
      by_cases hD : D ∈ F
      · have hDe : QClause.eval D a = true := (evalMatrix_eq_true_iff F a).mp hF D hD
        obtain ⟨k₀, hk₀D, hk₀⟩ := (QClause.eval_eq_true_iff D a).mp hDe
        have hk₀nf : litFalsified A k₀ = false := by
          unfold litFalsified
          refine decide_eq_false fun hm => ?_
          have h := hA _ hm
          rw [eval_qlitNeg, hk₀] at h
          cases h
        have hk₀f : k₀ ∈ D.filter (fun k => !litFalsified A k) :=
          List.mem_filter.mpr ⟨hk₀D, by rw [hk₀nf]; rfl⟩
        simp only [rupCheck, decide_eq_true hD, Bool.true_and]
        generalize D.filter (fun k => !litFalsified A k) = fl at hk₀f ⊢
        cases fl with
        | nil => cases hk₀f
        | cons k ks =>
            dsimp only
            cases hall : ks.all (fun k' => decide (k' = k)) with
            | false => rfl
            | true =>
                have hkk : k₀ = k := by
                  rcases List.mem_cons.mp hk₀f with h | h
                  · exact h
                  · exact of_decide_eq_true (List.all_eq_true.mp hall _ h)
                subst hkk
                rw [Bool.true_and]
                exact ih (k₀ :: A) fun k hk =>
                  (List.mem_cons.mp hk).elim (fun h => h ▸ hk₀) (hA k)
      · simp only [rupCheck, decide_eq_false hD, Bool.false_and]

/-- Asymmetric-tautology (`AT`) check: `C` is tautological, or hint-guided unit propagation on
`F ∧ ¬C` reaches a conflict. -/
def atCheck (F : List QClause) (C : QClause) (hints : List QClause) : Bool :=
  isTautology C || rupCheck F (C.map qlitNeg) hints

/-- A tautological clause is satisfied by every assignment. -/
theorem eval_of_isTautology {C : QClause} (h : isTautology C = true) (a : QAssign) :
    QClause.eval C a = true := by
  obtain ⟨l, hl, hneg⟩ := List.any_eq_true.mp h
  have hneg' : qlitNeg l ∈ C := of_decide_eq_true hneg
  cases hle : l.eval a with
  | true => exact (QClause.eval_eq_true_iff C a).mpr ⟨l, hl, hle⟩
  | false =>
      refine (QClause.eval_eq_true_iff C a).mpr ⟨qlitNeg l, hneg', ?_⟩
      rw [eval_qlitNeg, hle]
      rfl

/-- **Soundness of `AT`:** an asymmetric tautology w.r.t. `F` is satisfied by every model of
`F`. -/
theorem atCheck_sound {F : List QClause} {C : QClause} {hints : List QClause}
    (h : atCheck F C hints = true) {a : QAssign} (hF : evalMatrix F a = true) :
    QClause.eval C a = true := by
  unfold atCheck at h
  rcases Bool.or_eq_true_iff.mp h with ht | hr
  · exact eval_of_isTautology ht a
  · cases hc : QClause.eval C a with
    | true => rfl
    | false =>
        have hall := (QClause.eval_eq_false_iff C a).mp hc
        have hA : ∀ k ∈ C.map qlitNeg, k.eval a = true := by
          intro k hk
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
          rw [eval_qlitNeg, hall l hl]
          rfl
        rw [rupCheck_sound hF hints _ hA] at hr
        cases hr

/-! ## Section 2: Outer Clauses and the `QRAT` Side Condition -/

/-- Outer part `O_D` of clause `D` relative to variable `x`: literals of `D` whose variables are
quantified strictly before `x` in prefix `P`. -/
def outerPart (P : Prefix) (x : Nat) (D : QClause) : QClause :=
  D.filter fun k => decide (levelOf P k.var < levelOf P x)

/-- Every literal of the outer part lies strictly before `x`. -/
theorem levelOf_lt_of_mem_outerPart {P : Prefix} {x : Nat} {D : QClause} {k : QLit}
    (hk : k ∈ outerPart P x D) : levelOf P k.var < levelOf P x :=
  of_decide_eq_true (List.mem_filter.mp hk).2

/-- The outer part is a subclause. -/
theorem mem_of_mem_outerPart {P : Prefix} {x : Nat} {D : QClause} {k : QLit}
    (hk : k ∈ outerPart P x D) : k ∈ D :=
  (List.mem_filter.mp hk).1

/-- Look up the propagation hints attached to clause `D` (empty if absent). -/
def lookupHints (H : List (QClause × List QClause)) (D : QClause) : List QClause :=
  match H.find? (fun p => decide (p.1 = D)) with
  | some p => p.2
  | none => []

/-- `C` has `QRAT` on literal `l` w.r.t. `F`: every outer resolvent `C ∪ O_D` with a clause
`D ∈ F` containing `¬l` is an asymmetric tautology w.r.t. `F`. -/
def hasQRAT (P : Prefix) (F : List QClause) (C : QClause) (l : QLit)
    (H : List (QClause × List QClause)) : Bool :=
  F.all fun D => !(decide (qlitNeg l ∈ D)) || atCheck F (C ++ outerPart P l.var D) (lookupHints H D)

/-- **Soundness of the `QRAT` side condition:** for every model `a` of `F` and every `D ∈ F`
containing `¬l`, `a` satisfies `C` or the outer part `O_D`. -/
theorem hasQRAT_sound {P : Prefix} {F : List QClause} {C : QClause} {l : QLit}
    {H : List (QClause × List QClause)} (h : hasQRAT P F C l H = true) {a : QAssign}
    (hF : evalMatrix F a = true) {D : QClause} (hD : D ∈ F) (hlD : qlitNeg l ∈ D) :
    QClause.eval C a = true ∨ QClause.eval (outerPart P l.var D) a = true := by
  have hD' := List.all_eq_true.mp h D hD
  rw [decide_eq_true hlD, Bool.not_true, Bool.false_or] at hD'
  have hat := atCheck_sound hD' hF
  rw [QClause.eval_append] at hat
  exact Bool.or_eq_true_iff.mp hat

/-- Outer-satisfaction condition: every clause of `F` containing `¬l` has its outer part
satisfied by `σ`. -/
def kCond (P : Prefix) (F : List QClause) (l : QLit) (σ : QAssign) : Bool :=
  F.all fun D => !(decide (qlitNeg l ∈ D)) || QClause.eval (outerPart P l.var D) σ

/-- `kCond` depends only on the values of variables quantified strictly before `var l`. -/
theorem kCond_congr {P : Prefix} {F : List QClause} {l : QLit} {σ₁ σ₂ : QAssign}
    (h : ∀ w, levelOf P w < levelOf P l.var → σ₁ w = σ₂ w) :
    kCond P F l σ₁ = kCond P F l σ₂ := by
  unfold kCond
  congr 1
  funext D
  rw [QClause.eval_congr fun k hk => h k.var (levelOf_lt_of_mem_outerPart hk)]

/-- If `kCond` fails, some clause containing `¬l` has a falsified outer part. -/
theorem exists_of_kCond_false {P : Prefix} {F : List QClause} {l : QLit} {σ : QAssign}
    (h : kCond P F l σ = false) :
    ∃ D ∈ F, qlitNeg l ∈ D ∧ QClause.eval (outerPart P l.var D) σ = false := by
  unfold kCond at h
  obtain ⟨D, hD, hfalse⟩ := List.all_eq_false.mp h
  refine ⟨D, hD, ?_⟩
  cases hm : decide (qlitNeg l ∈ D) with
  | false => rw [hm] at hfalse; exact (hfalse (by rw [Bool.not_false, Bool.true_or])).elim
  | true =>
      rw [hm, Bool.not_true, Bool.false_or] at hfalse
      exact ⟨of_decide_eq_true hm, by simpa only [Bool.not_eq_true] using hfalse⟩

/-- If `kCond` holds, each clause containing `¬l` has its outer part satisfied. -/
theorem outer_of_kCond_true {P : Prefix} {F : List QClause} {l : QLit} {σ : QAssign}
    (h : kCond P F l σ = true) {D : QClause} (hD : D ∈ F) (hlD : qlitNeg l ∈ D) :
    QClause.eval (outerPart P l.var D) σ = true := by
  have hD' := List.all_eq_true.mp h D hD
  rwa [decide_eq_true hlD, Bool.not_true, Bool.false_or] at hD'

/-! ## Section 3: Skolem Models and Prefix Bookkeeping -/

/-- A Skolem-function family `f` respects prefix `P`: the response of each existential `x`
depends only on universal variables quantified before `x`. -/
def RespectsPrefix (P : Prefix) (f : Nat → QAssign → Bool) : Prop :=
  ∀ x, quantOf P x = some .exist → ∀ a₁ a₂ : QAssign, AgreeBeforeUniv P x a₁ a₂ → f x a₁ = f x a₂

/-- Play induced by Skolem family `f` against universal assignment `α`. -/
def skolemPlay (P : Prefix) (f : Nat → QAssign → Bool) (α : QAssign) : QAssign :=
  fun v => if quantOf P v == some .exist then f v α else α v

/-- `SkolemModel P F`: some prefix-respecting Skolem family satisfies `F` on every play. -/
def SkolemModel (P : Prefix) (F : List QClause) : Prop :=
  ∃ f : Nat → QAssign → Bool, RespectsPrefix P f ∧ ∀ α, evalMatrix F (skolemPlay P f α) = true

/-- **Bridge to `evalPCNF`:** a closed PCNF is true iff its matrix has a Skolem model over its
prefix. -/
theorem skolemModel_iff_evalPCNF (Φ : PCNF) :
    SkolemModel Φ.qprefix Φ.matrix ↔ evalPCNF Φ = true := by
  rw [evalPCNF_eq_true_iff_exists_existStrategy]
  exact ⟨fun ⟨f, hf, hsat⟩ => ⟨⟨f, hf⟩, hsat⟩, fun ⟨E, hE⟩ => ⟨E.resp, E.respects_prefix, hE⟩⟩

/-- Skolem models are inherited by sub-matrices. -/
theorem SkolemModel.mono {P : Prefix} {F G : List QClause} (hsub : ∀ c ∈ G, c ∈ F) :
    SkolemModel P F → SkolemModel P G := by
  rintro ⟨f, hf, hsat⟩
  refine ⟨f, hf, fun α => (evalMatrix_eq_true_iff G _).mpr fun c hc => ?_⟩
  exact (evalMatrix_eq_true_iff F _).mp (hsat α) c (hsub c hc)

/-- A matrix containing the empty clause has no Skolem model. -/
theorem not_skolemModel_of_nil_mem {P : Prefix} {F : List QClause} (h : [] ∈ F) :
    ¬ SkolemModel P F := by
  rintro ⟨f, _, hsat⟩
  have h0 := (evalMatrix_eq_true_iff F _).mp (hsat fun _ => false) [] h
  cases h0

/-- Levels never exceed the prefix length. -/
theorem levelOf_le_length (P : Prefix) (v : Nat) : levelOf P v ≤ P.length := by
  induction P with
  | nil => exact Nat.le_refl 0
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      simp only [levelOf, List.length_cons]
      split
      · exact Nat.zero_le _
      · have := ih; omega

/-- Two variables of the prefix with the same level coincide (levels are first-occurrence
indices, so no duplicate-freeness is needed). -/
theorem eq_of_levelOf_eq {P : Prefix} {u v : Nat} (hu : u ∈ prefixVars P)
    (h : levelOf P u = levelOf P v) : u = v := by
  induction P with
  | nil => cases hu
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      simp only [prefixVars, List.map_cons, List.mem_cons] at hu
      simp only [levelOf] at h
      by_cases huw : u = w
      · by_cases hvw : v = w
        · rw [huw, hvw]
        · simp only [huw, hvw, ↓reduceIte] at h
          omega
      · by_cases hvw : v = w
        · simp only [huw, hvw, ↓reduceIte] at h
          omega
        · simp only [huw, hvw, ↓reduceIte] at h
          exact ih (hu.resolve_left huw) (by omega)

/-- Distinct quantifier kinds force distinct levels. -/
theorem levelOf_ne_of_quant_ne {P : Prefix} {u v : Nat} {qu qv : Quant}
    (hu : quantOf P u = some qu) (hv : quantOf P v = some qv) (hne : qu ≠ qv) :
    levelOf P u ≠ levelOf P v := by
  intro h
  have heq := eq_of_levelOf_eq (mem_vars_of_quantOf_eq_some hu) h
  subst heq
  rw [hu] at hv
  exact hne (Option.some.inj hv)

/-- Plays of a prefix-respecting family agree on every variable quantified before level `L`
whenever the universal assignments agree on the universals before `L`. -/
theorem skolemPlay_agree_outer {P : Prefix} {f : Nat → QAssign → Bool} (hf : RespectsPrefix P f)
    {L : Nat} {α₁ α₂ : QAssign} (hL : L ≤ P.length)
    (hag : ∀ w, quantOf P w = some .univ → levelOf P w < L → α₁ w = α₂ w) :
    ∀ w, levelOf P w < L → skolemPlay P f α₁ w = skolemPlay P f α₂ w := by
  intro w hw
  have hmem : w ∈ prefixVars P := levelOf_lt_length_iff_mem_vars.mp (Nat.lt_of_lt_of_le hw hL)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (quantOf_isSome_iff_mem_vars.mpr hmem)
  cases q with
  | exist =>
      simp only [skolemPlay, hq, beq_self_eq_true, ↓reduceIte]
      exact hf w hq α₁ α₂ fun u hu hlt => hag u hu (Nat.lt_trans hlt hw)
  | univ =>
      have hne : (quantOf P w == some .exist) = false := by rw [hq]; rfl
      simp only [skolemPlay, hne, Bool.false_eq_true, ↓reduceIte]
      exact hag w hq hw

/-- Plays agree on non-existential variables where the universal assignments agree. -/
theorem skolemPlay_of_not_exist {P : Prefix} {f : Nat → QAssign → Bool} {α : QAssign} {v : Nat}
    (hv : quantOf P v ≠ some .exist) : skolemPlay P f α v = α v := by
  have hne : (quantOf P v == some .exist) = false := beq_false_of_ne hv
  simp only [skolemPlay, hne, Bool.false_eq_true, ↓reduceIte]

/-- Plays of existential variables are the Skolem responses. -/
theorem skolemPlay_of_exist {P : Prefix} {f : Nat → QAssign → Bool} {α : QAssign} {v : Nat}
    (hv : quantOf P v = some .exist) : skolemPlay P f α v = f v α := by
  simp only [skolemPlay, hv, beq_self_eq_true, ↓reduceIte]

/-! ## Section 4: Strategy Repair for Each Rule -/

/-- **`ATA` preserves models:** asymmetric tautologies hold in every model of `F`. -/
theorem skolemModel_atAdd {P : Prefix} {F : List QClause} {C : QClause} {hints : List QClause}
    (hat : atCheck F C hints = true) : SkolemModel P F → SkolemModel P (F ++ [C]) := by
  rintro ⟨f, hf, hsat⟩
  refine ⟨f, hf, fun α => (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hcF | hcC
  · exact (evalMatrix_eq_true_iff F _).mp (hsat α) c hcF
  · rw [List.mem_singleton.mp hcC]
    exact atCheck_sound hat (hsat α)

/-- **`QRATA` strategy repair:** if `C` contains the existential literal `l` and has `QRAT` on `l`
w.r.t. `F`, then every Skolem model of `F` repairs to one of `F ∧ C`. The repaired response for
`var l` forces `l` true exactly when every clause containing `¬l` is satisfied by the outer part
of the original play. -/
theorem skolemModel_qrata {P : Prefix} {F : List QClause} {C : QClause} {l : QLit}
    {H : List (QClause × List QClause)} (hex : quantOf P l.var = some .exist) (hlC : l ∈ C)
    (hq : hasQRAT P F C l H = true) : SkolemModel P F → SkolemModel P (F ++ [C]) := by
  rintro ⟨f, hf, hsat⟩
  let f' : Nat → QAssign → Bool := fun y α =>
    if y = l.var then (if kCond P F l (skolemPlay P f α) then l.sign else f l.var α) else f y α
  have hresp : RespectsPrefix P f' := by
    intro y hy a₁ a₂ hag
    by_cases hyx : y = l.var
    · subst hyx
      have hk : kCond P F l (skolemPlay P f a₁) = kCond P F l (skolemPlay P f a₂) :=
        kCond_congr (skolemPlay_agree_outer hf (levelOf_le_length P l.var) hag)
      simp only [f', ↓reduceIte, hk, hf l.var hy a₁ a₂ hag]
    · simp only [f', hyx, ↓reduceIte]
      exact hf y hy a₁ a₂ hag
  refine ⟨f', hresp, fun α => ?_⟩
  have hσF := (evalMatrix_eq_true_iff F _).mp (hsat α)
  have hoff : ∀ v, v ≠ l.var → skolemPlay P f' α v = skolemPlay P f α v := by
    intro v hv
    by_cases hve : quantOf P v = some .exist
    · rw [skolemPlay_of_exist hve, skolemPlay_of_exist hve]
      simp only [f', hv, ↓reduceIte]
    · rw [skolemPlay_of_not_exist hve, skolemPlay_of_not_exist hve]
  have hon : skolemPlay P f' α l.var =
      if kCond P F l (skolemPlay P f α) then l.sign else skolemPlay P f α l.var := by
    rw [skolemPlay_of_exist hex, skolemPlay_of_exist hex]
    simp only [f', ↓reduceIte]
  refine (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_
  cases hK : kCond P F l (skolemPlay P f α) with
  | true =>
      rw [hK] at hon
      simp only [↓reduceIte] at hon
      rcases List.mem_append.mp hc with hcF | hcC
      · by_cases hlc : qlitNeg l ∈ c
        · obtain ⟨k, hk, hke⟩ :=
            (QClause.eval_eq_true_iff _ _).mp (outer_of_kCond_true hK hcF hlc)
          have hlt := levelOf_lt_of_mem_outerPart hk
          have hkx : k.var ≠ l.var := fun h =>
            Nat.lt_irrefl (levelOf P l.var) (by rw [h] at hlt; exact hlt)
          refine (QClause.eval_eq_true_iff _ _).mpr ⟨k, mem_of_mem_outerPart hk, ?_⟩
          simp only [QLit.eval] at hke ⊢
          rw [hoff k.var hkx]
          exact hke
        · obtain ⟨k, hk, hke⟩ := (QClause.eval_eq_true_iff _ _).mp (hσF c hcF)
          refine (QClause.eval_eq_true_iff _ _).mpr ⟨k, hk, ?_⟩
          by_cases hkx : k.var = l.var
          · rcases eq_or_eq_qlitNeg_of_var_eq hkx with rfl | rfl
            · simp only [QLit.eval, hon, beq_self_eq_true]
            · exact absurd hk hlc
          · simp only [QLit.eval] at hke ⊢
            rw [hoff k.var hkx]
            exact hke
      · rw [List.mem_singleton.mp hcC]
        refine (QClause.eval_eq_true_iff _ _).mpr ⟨l, hlC, ?_⟩
        simp only [QLit.eval, hon, beq_self_eq_true]
  | false =>
      rw [hK] at hon
      simp only [Bool.false_eq_true, ↓reduceIte] at hon
      have heq : skolemPlay P f' α = skolemPlay P f α := by
        funext v
        by_cases hvx : v = l.var
        · rw [hvx, hon]
        · exact hoff v hvx
      rw [heq]
      rcases List.mem_append.mp hc with hcF | hcC
      · exact hσF c hcF
      · rw [List.mem_singleton.mp hcC]
        obtain ⟨D, hD, hlD, hO⟩ := exists_of_kCond_false hK
        rcases hasQRAT_sound hq (hsat α) hD hlD with hC | hC
        · exact hC
        · rw [hO] at hC; cases hC

/-- Remove every occurrence of literal `l` from clause `C`. -/
def reduceLit (C : QClause) (l : QLit) : QClause := C.filter fun k => decide (k ≠ l)

/-- Membership in `reduceLit C l`. -/
theorem mem_reduceLit {C : QClause} {l k : QLit} : k ∈ reduceLit C l ↔ k ∈ C ∧ k ≠ l := by
  simp only [reduceLit, List.mem_filter, decide_eq_true_eq]

/-- If the play makes `l` false and `¬l ∉ C`, every satisfied literal of `C` avoids `var l`. -/
theorem var_ne_of_eval_of_lit_false {C : QClause} {l k : QLit} {ρ : QAssign}
    (hnl : qlitNeg l ∉ C) (hlf : l.eval ρ = false) (hk : k ∈ C) (hke : k.eval ρ = true) :
    k.var ≠ l.var := by
  intro hkv
  rcases eq_or_eq_qlitNeg_of_var_eq hkv with rfl | rfl
  · rw [hlf] at hke; cases hke
  · exact hnl hk

/-- Setting variable `var l` to `!l.sign` makes `l` false. -/
theorem eval_update_neg_sign (l : QLit) (α : QAssign) :
    l.eval (updateAssign α l.var (!l.sign)) = false := by
  simp only [QLit.eval, updateAssign_self]
  cases l.sign <;> rfl

/-- **`QRATU` strategy repair:** if `C` contains the universal literal `l`, `¬l ∉ C`, and
`reduceLit C l` has `QRAT` on `l` w.r.t. `F ∋ C`, then every Skolem model of `F` repairs to one of
`F ∧ reduceLit C l`. Inner existential responses pretend that `l` was played false whenever every
clause containing `¬l` is satisfied by the outer part of the play. -/
theorem skolemModel_qratu {P : Prefix} {F : List QClause} {C : QClause} {l : QLit}
    {H : List (QClause × List QClause)} (huniv : quantOf P l.var = some .univ) (hCF : C ∈ F)
    (hnl : qlitNeg l ∉ C) (hq : hasQRAT P F (reduceLit C l) l H = true) :
    SkolemModel P F → SkolemModel P (F ++ [reduceLit C l]) := by
  rintro ⟨f, hf, hsat⟩
  let f'' : Nat → QAssign → Bool := fun y α =>
    if levelOf P l.var < levelOf P y then
      (if kCond P F l (skolemPlay P f α) then f y (updateAssign α l.var (!l.sign)) else f y α)
    else f y α
  have hagree_outer : ∀ α : QAssign, ∀ w, levelOf P w < levelOf P l.var →
      skolemPlay P f α w = skolemPlay P f (updateAssign α l.var (!l.sign)) w := by
    intro α
    refine skolemPlay_agree_outer hf (levelOf_le_length P l.var) fun w _ hw => ?_
    have hwu : w ≠ l.var := fun h => Nat.lt_irrefl _ (h ▸ hw)
    rw [updateAssign_ne _ hwu]
  have hupd_agree : ∀ α : QAssign, ∀ y, ¬ levelOf P l.var < levelOf P y →
      AgreeBeforeUniv P y α (updateAssign α l.var (!l.sign)) := by
    intro α y hy w _ hw
    have hwu : w ≠ l.var := fun h => hy (h ▸ hw)
    rw [updateAssign_ne _ hwu]
  have hresp : RespectsPrefix P f'' := by
    intro y hy a₁ a₂ hag
    by_cases hlev : levelOf P l.var < levelOf P y
    · have hk : kCond P F l (skolemPlay P f a₁) = kCond P F l (skolemPlay P f a₂) :=
        kCond_congr (skolemPlay_agree_outer hf (levelOf_le_length P l.var)
          fun w hw hwl => hag w hw (Nat.lt_trans hwl hlev))
      have hupd : f y (updateAssign a₁ l.var (!l.sign)) = f y (updateAssign a₂ l.var (!l.sign)) := by
        refine hf y hy _ _ fun w hw hwl => ?_
        by_cases hwu : w = l.var
        · rw [hwu, updateAssign_self, updateAssign_self]
        · rw [updateAssign_ne _ hwu, updateAssign_ne _ hwu]
          exact hag w hw hwl
      simp only [f'', hlev, ↓reduceIte, hk, hupd, hf y hy a₁ a₂ hag]
    · simp only [f'', hlev, ↓reduceIte]
      exact hf y hy a₁ a₂ hag
  refine ⟨f'', hresp, fun α => ?_⟩
  have hσF := (evalMatrix_eq_true_iff F _).mp (hsat α)
  have hρF := (evalMatrix_eq_true_iff F _).mp (hsat (updateAssign α l.var (!l.sign)))
  have hune : quantOf P l.var ≠ some .exist := by rw [huniv]; exact fun h => by cases h
  refine (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_
  cases hK : kCond P F l (skolemPlay P f α) with
  | false =>
      have heq : skolemPlay P f'' α = skolemPlay P f α := by
        funext v
        by_cases hve : quantOf P v = some .exist
        · rw [skolemPlay_of_exist hve, skolemPlay_of_exist hve]
          by_cases hlev : levelOf P l.var < levelOf P v
          · simp only [f'', hlev, ↓reduceIte, hK, Bool.false_eq_true]
          · simp only [f'', hlev, ↓reduceIte]
        · rw [skolemPlay_of_not_exist hve, skolemPlay_of_not_exist hve]
      rw [heq]
      rcases List.mem_append.mp hc with hcF | hcC
      · exact hσF c hcF
      · rw [List.mem_singleton.mp hcC]
        obtain ⟨D, hD, hlD, hO⟩ := exists_of_kCond_false hK
        rcases hasQRAT_sound hq (hsat α) hD hlD with hC | hC
        · exact hC
        · rw [hO] at hC; cases hC
  | true =>
      have hoff : ∀ v, v ≠ l.var →
          skolemPlay P f'' α v = skolemPlay P f (updateAssign α l.var (!l.sign)) v := by
        intro v hvu
        by_cases hve : quantOf P v = some .exist
        · rw [skolemPlay_of_exist hve, skolemPlay_of_exist hve]
          by_cases hlev : levelOf P l.var < levelOf P v
          · simp only [f'', hlev, ↓reduceIte, hK]
          · simp only [f'', hlev, ↓reduceIte]
            exact hf v hve _ _ (hupd_agree α v hlev)
        · rw [skolemPlay_of_not_exist hve, skolemPlay_of_not_exist hve, updateAssign_ne _ hvu]
      have hlρ : l.eval (skolemPlay P f (updateAssign α l.var (!l.sign))) = false := by
        rw [QLit.eval, skolemPlay_of_not_exist hune, updateAssign_self]
        cases l.sign <;> rfl
      rcases List.mem_append.mp hc with hcF | hcC
      · by_cases hlc : qlitNeg l ∈ c
        · obtain ⟨k, hk, hke⟩ :=
            (QClause.eval_eq_true_iff _ _).mp (outer_of_kCond_true hK hcF hlc)
          have hlt := levelOf_lt_of_mem_outerPart hk
          have hku : k.var ≠ l.var := fun h => Nat.lt_irrefl (levelOf P l.var) (h ▸ hlt)
          refine (QClause.eval_eq_true_iff _ _).mpr ⟨k, mem_of_mem_outerPart hk, ?_⟩
          simp only [QLit.eval] at hke ⊢
          rw [hoff k.var hku, ← hagree_outer α k.var hlt]
          exact hke
        · obtain ⟨k, hk, hke⟩ := (QClause.eval_eq_true_iff _ _).mp (hρF c hcF)
          have hku : k.var ≠ l.var := var_ne_of_eval_of_lit_false hlc hlρ hk hke
          refine (QClause.eval_eq_true_iff _ _).mpr ⟨k, hk, ?_⟩
          simp only [QLit.eval] at hke ⊢
          rw [hoff k.var hku]
          exact hke
      · rw [List.mem_singleton.mp hcC]
        obtain ⟨k, hk, hke⟩ := (QClause.eval_eq_true_iff _ _).mp (hρF C hCF)
        have hku : k.var ≠ l.var := var_ne_of_eval_of_lit_false hnl hlρ hk hke
        have hkl : k ≠ l := fun h => hku (h ▸ rfl)
        refine (QClause.eval_eq_true_iff _ _).mpr ⟨k, mem_reduceLit.mpr ⟨hk, hkl⟩, ?_⟩
        simp only [QLit.eval] at hke ⊢
        rw [hoff k.var hku]
        exact hke

/-- **Universal reduction preserves models:** if every existential literal of `C ∈ F` lies before
the universal literal `l` and `¬l ∉ C`, then `reduceLit C l` holds in every Skolem model of `F`
(the same Skolem family works). -/
theorem skolemModel_univRed {P : Prefix} {F : List QClause} {C : QClause} {l : QLit}
    (huniv : quantOf P l.var = some .univ) (hCF : C ∈ F) (hnl : qlitNeg l ∉ C)
    (hlev : ∀ k ∈ C, quantOf P k.var = some .exist → levelOf P k.var < levelOf P l.var) :
    SkolemModel P F → SkolemModel P (F ++ [reduceLit C l]) := by
  rintro ⟨f, hf, hsat⟩
  refine ⟨f, hf, fun α => (evalMatrix_eq_true_iff _ _).mpr fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hcF | hcC
  · exact (evalMatrix_eq_true_iff F _).mp (hsat α) c hcF
  · rw [List.mem_singleton.mp hcC]
    have hune : quantOf P l.var ≠ some .exist := by rw [huniv]; exact fun h => by cases h
    have hlρ : l.eval (skolemPlay P f (updateAssign α l.var (!l.sign))) = false := by
      rw [QLit.eval, skolemPlay_of_not_exist hune, updateAssign_self]
      cases l.sign <;> rfl
    obtain ⟨k, hk, hke⟩ := (QClause.eval_eq_true_iff _ _).mp
      ((evalMatrix_eq_true_iff F _).mp (hsat (updateAssign α l.var (!l.sign))) C hCF)
    have hku : k.var ≠ l.var := var_ne_of_eval_of_lit_false hnl hlρ hk hke
    have hkl : k ≠ l := fun h => hku (h ▸ rfl)
    refine (QClause.eval_eq_true_iff _ _).mpr ⟨k, mem_reduceLit.mpr ⟨hk, hkl⟩, ?_⟩
    have hval : skolemPlay P f α k.var =
        skolemPlay P f (updateAssign α l.var (!l.sign)) k.var := by
      by_cases hke' : quantOf P k.var = some .exist
      · rw [skolemPlay_of_exist hke', skolemPlay_of_exist hke']
        refine hf k.var hke' _ _ fun w _ hw => ?_
        have hwu : w ≠ l.var := fun h =>
          Nat.lt_irrefl _ (Nat.lt_trans (h ▸ hw) (hlev k hk hke'))
        rw [updateAssign_ne _ hwu]
      · rw [skolemPlay_of_not_exist hke', skolemPlay_of_not_exist hke', updateAssign_ne _ hku]
    simp only [QLit.eval] at hke ⊢
    rw [hval]
    exact hke

/-- `F.erase C` keeps every clause of `F` other than (one copy of) `C`. -/
theorem mem_of_mem_erase {F : List QClause} {C c : QClause} (h : c ∈ F.erase C) : c ∈ F :=
  List.mem_of_mem_erase h

/-- **`QRATA` / `QRATE` equivalence:** if `C` contains the existential literal `l` and has `QRAT`
on `l` w.r.t. `F`, then `F ∧ C` and `F` have exactly the same Skolem models up to existence. -/
theorem qrata_equiv {P : Prefix} {F : List QClause} {C : QClause} {l : QLit}
    {H : List (QClause × List QClause)} (hex : quantOf P l.var = some .exist) (hlC : l ∈ C)
    (hq : hasQRAT P F C l H = true) : SkolemModel P (F ++ [C]) ↔ SkolemModel P F :=
  ⟨SkolemModel.mono fun _ hc => List.mem_append_left _ hc, skolemModel_qrata hex hlC hq⟩

/-- **`QRATE` equivalence:** deleting a clause `C ∈ F` that has `QRAT` on an existential literal
w.r.t. the remaining clauses `F.erase C` neither creates nor destroys Skolem models. -/
theorem qrate_equiv {P : Prefix} {F : List QClause} {C : QClause} {l : QLit}
    {H : List (QClause × List QClause)} (hex : quantOf P l.var = some .exist)
    (hlC : l ∈ C) (hq : hasQRAT P (F.erase C) C l H = true) :
    SkolemModel P (F.erase C) ↔ SkolemModel P F := by
  constructor
  · intro h
    refine SkolemModel.mono (fun c hc => ?_) (skolemModel_qrata hex hlC hq h)
    by_cases hcC : c = C
    · exact List.mem_append_right _ (List.mem_singleton.mpr hcC)
    · exact List.mem_append_left _ ((List.mem_erase_of_ne hcC).mpr hc)
  · exact SkolemModel.mono fun c hc => mem_of_mem_erase hc

/-! ## Section 5: `QRAT` Steps, Runs, Proofs, and Soundness -/

/-- One `QRAT` inference step (clauses are referenced by value). -/
inductive QRATStep where
  | atAdd (C : QClause) (hints : List QClause)
  | qratAdd (C : QClause) (l : QLit) (H : List (QClause × List QClause))
  | qratElim (C : QClause) (l : QLit) (H : List (QClause × List QClause))
  | qratUniv (C : QClause) (l : QLit) (H : List (QClause × List QClause))
  | univRed (C : QClause) (l : QLit)
  | delete (C : QClause)

/-- Universal-reduction side condition: every existential literal of `C` lies before `var l`. -/
def univRedOk (P : Prefix) (C : QClause) (l : QLit) : Bool :=
  C.all fun k => !(quantOf P k.var == some .exist) || decide (levelOf P k.var < levelOf P l.var)

/-- Apply one step to the current matrix `F` (returns `none` if the step is invalid). -/
def QRATStep.apply (P : Prefix) (F : List QClause) : QRATStep → Option (List QClause)
  | .atAdd C hs => if atCheck F C hs then some (F ++ [C]) else none
  | .qratAdd C l H =>
      if (quantOf P l.var == some .exist) && decide (l ∈ C) && hasQRAT P F C l H
      then some (F ++ [C]) else none
  | .qratElim C l H =>
      if decide (C ∈ F) && (quantOf P l.var == some .exist) && decide (l ∈ C) &&
          hasQRAT P (F.erase C) C l H
      then some (F.erase C) else none
  | .qratUniv C l H =>
      if decide (C ∈ F) && (quantOf P l.var == some .univ) && !decide (qlitNeg l ∈ C) &&
          hasQRAT P F (reduceLit C l) l H
      then some (F ++ [reduceLit C l]) else none
  | .univRed C l =>
      if decide (C ∈ F) && (quantOf P l.var == some .univ) && !decide (qlitNeg l ∈ C) &&
          univRedOk P C l
      then some (F ++ [reduceLit C l]) else none
  | .delete C => some (F.erase C)

/-- **Step soundness (`qrat_step_preserves_sat`):** every valid `QRAT` step maps a matrix with a
Skolem model to a matrix with a Skolem model. -/
theorem qrat_step_preserves_sat {P : Prefix} {F F' : List QClause} {s : QRATStep}
    (h : s.apply P F = some F') (hF : SkolemModel P F) : SkolemModel P F' := by
  cases s with
  | atAdd C hs =>
      simp only [QRATStep.apply] at h
      split at h
      · cases h; exact skolemModel_atAdd (by assumption) hF
      · cases h
  | qratAdd C l H =>
      simp only [QRATStep.apply] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        cases h
        exact skolemModel_qrata hc.1.1 hc.1.2 hc.2 hF
      · cases h
  | qratElim C l H =>
      simp only [QRATStep.apply] at h
      split at h
      · cases h
        exact SkolemModel.mono (fun c hc => mem_of_mem_erase hc) hF
      · cases h
  | qratUniv C l H =>
      simp only [QRATStep.apply] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hc
        cases h
        exact skolemModel_qratu hc.1.1.2 hc.1.1.1 hc.1.2 hc.2 hF
      · cases h
  | univRed C l =>
      simp only [QRATStep.apply] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hc
        have hlev : ∀ k ∈ C, quantOf P k.var = some .exist → levelOf P k.var < levelOf P l.var := by
          intro k hk hke
          have hk' := List.all_eq_true.mp hc.2 k hk
          simp only [hke, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hk'
          exact hk'
        cases h
        exact skolemModel_univRed hc.1.1.2 hc.1.1.1 hc.1.2 hlev hF
      · cases h
  | delete C =>
      simp only [QRATStep.apply] at h
      cases h
      exact SkolemModel.mono (fun c hc => mem_of_mem_erase hc) hF

/-- Run a list of `QRAT` steps from matrix `F` (returns `none` at the first invalid step). -/
def runQRAT (P : Prefix) : List QClause → List QRATStep → Option (List QClause)
  | F, [] => some F
  | F, s :: ss =>
      match s.apply P F with
      | some F' => runQRAT P F' ss
      | none => none

/-- **Run soundness:** a successful run maps Skolem models to Skolem models. -/
theorem runQRAT_preserves_sat {P : Prefix} :
    ∀ (ss : List QRATStep) {F F' : List QClause}, runQRAT P F ss = some F' →
      SkolemModel P F → SkolemModel P F' := by
  intro ss
  induction ss with
  | nil => intro F F' h hF; simp only [runQRAT, Option.some.injEq] at h; exact h ▸ hF
  | cons s ss ih =>
      intro F F' h hF
      simp only [runQRAT] at h
      split at h
      · rename_i G hG
        exact ih h (qrat_step_preserves_sat hG hF)
      · cases h

/-- Running `ss ++ ts` runs `ss` and then `ts`. -/
theorem runQRAT_append (P : Prefix) :
    ∀ (ss ts : List QRATStep) (F : List QClause),
      runQRAT P F (ss ++ ts) = (runQRAT P F ss).bind fun G => runQRAT P G ts := by
  intro ss
  induction ss with
  | nil => intro ts F; rfl
  | cons s ss ih =>
      intro ts F
      simp only [List.cons_append, runQRAT]
      split
      · exact ih ts _
      · rfl

/-- `QRAT` refutation check: the run succeeds and its final matrix contains the empty clause. -/
def qratRefutes (P : Prefix) (F : List QClause) (ss : List QRATStep) : Bool :=
  match runQRAT P F ss with
  | some F' => decide ([] ∈ F')
  | none => false

/-- A successful refutation check yields a final matrix containing the empty clause. -/
theorem exists_of_qratRefutes {P : Prefix} {F : List QClause} {ss : List QRATStep}
    (h : qratRefutes P F ss = true) : ∃ F', runQRAT P F ss = some F' ∧ [] ∈ F' := by
  unfold qratRefutes at h
  split at h
  · rename_i F' hF'
    exact ⟨F', hF', of_decide_eq_true h⟩
  · cases h

/-- No refuted matrix has a Skolem model. -/
theorem not_skolemModel_of_qratRefutes {P : Prefix} {F : List QClause} {ss : List QRATStep}
    (h : qratRefutes P F ss = true) : ¬ SkolemModel P F := by
  intro hF
  obtain ⟨F', hrun, hnil⟩ := exists_of_qratRefutes h
  exact not_skolemModel_of_nil_mem hnil (runQRAT_preserves_sat ss hrun hF)

/-- **`QRAT` refutation** of a closed PCNF `Φ`: a step list whose run over `Φ.qprefix`, starting
from `Φ.matrix`, derives the empty clause. -/
structure QRATProof (Φ : PCNF) where
  steps : List QRATStep
  refutes : qratRefutes Φ.qprefix Φ.matrix steps = true

/-- Proof size (number of steps) of a `QRATProof`. -/
def QRATProof.size {Φ : PCNF} (π : QRATProof Φ) : Nat := π.steps.length

/-- **Refutational soundness of `QRAT` (`qratProof_sound`).** -/
theorem qratProof_sound {Φ : PCNF} (π : QRATProof Φ) : evalPCNF Φ = false := by
  cases h : evalPCNF Φ with
  | false => rfl
  | true =>
      exact absurd ((skolemModel_iff_evalPCNF Φ).mpr h) (not_skolemModel_of_qratRefutes π.refutes)

/-! ## Section 6: Fresh Existential Padding -/

/-- Prefix `pre`, then fresh existential variables `zs`, then `post`. -/
def padPrefix (pre post : Prefix) (zs : List Nat) : Prefix :=
  pre ++ (zs.map (fun z => (Quant.exist, z)) ++ post)

/-- Inserting an existential quantifier on a variable absent from the matrix, at any position,
does not change the truth value. -/
theorem evalPrefixAux_insert_exist (P₁ P₂ : Prefix) (M : List QClause) (z : Nat)
    (hz : ∀ c ∈ M, ∀ k ∈ c, k.var ≠ z) (a : QAssign) :
    evalPrefixAux (P₁ ++ (Quant.exist, z) :: P₂) M a = evalPrefixAux (P₁ ++ P₂) M a := by
  induction P₁ generalizing a with
  | nil =>
      have hb : ∀ b, evalPrefixAux P₂ M (updateAssign a z b) = evalPrefixAux P₂ M a := fun b =>
        evalPrefixAux_congr P₂ M fun c hc k hk _ => updateAssign_ne a (hz c hc k hk) b
      simp only [List.nil_append, evalPrefixAux, hb, Bool.or_self]
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      cases q <;> simp only [List.cons_append, evalPrefixAux, ih]

/-- Inserting a whole block of existential quantifiers on fresh variables preserves truth. -/
theorem evalPrefixAux_padPrefix (pre post : Prefix) (M : List QClause) :
    ∀ (zs : List Nat), (∀ z ∈ zs, ∀ c ∈ M, ∀ k ∈ c, k.var ≠ z) → ∀ a : QAssign,
      evalPrefixAux (padPrefix pre post zs) M a = evalPrefixAux (pre ++ post) M a := by
  intro zs
  induction zs with
  | nil => intro _ a; rfl
  | cons z zs ih =>
      intro hz a
      have h1 := evalPrefixAux_insert_exist pre (zs.map (fun z => (Quant.exist, z)) ++ post) M z
        (hz z List.mem_cons_self) a
      simp only [padPrefix, List.map_cons, List.cons_append] at h1 ⊢
      rw [h1]
      exact ih (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz')) a

/-- Variables of the padded prefix. -/
theorem prefixVars_padPrefix (pre post : Prefix) (zs : List Nat) :
    prefixVars (padPrefix pre post zs) = prefixVars pre ++ (zs ++ prefixVars post) := by
  simp only [padPrefix, prefixVars, List.map_append, List.map_map]
  congr 2
  exact List.map_id'' (fun _ => rfl) zs

/-- The padded PCNF: same matrix as `Φ`, prefix `pre ++ zs ++ post` with fresh existentials. -/
def padPCNF (Φ : PCNF) (pre post : Prefix) (zs : List Nat) (hsplit : Φ.qprefix = pre ++ post)
    (hnd : zs.Nodup) (hfresh : ∀ z ∈ zs, z ∉ prefixVars Φ.qprefix) : PCNF where
  qprefix := padPrefix pre post zs
  matrix := Φ.matrix
  wf_prefix := by
    have h0 := Φ.wf_prefix
    have hvars := prefixVars_padPrefix pre post zs
    simp only [prefixVars] at hvars
    rw [hvars]
    rw [hsplit, List.map_append] at h0
    rw [hsplit, prefixVars, List.map_append] at hfresh
    obtain ⟨hA, hB, hAB⟩ := List.nodup_append.mp h0
    refine List.nodup_append.mpr ⟨hA, List.nodup_append.mpr ⟨hnd, hB, ?_⟩, ?_⟩
    · intro z hz w hw heq
      subst heq
      exact hfresh z hz (List.mem_append_right _ hw)
    · intro w hw z hz heq
      subst heq
      rcases List.mem_append.mp hz with hz | hz
      · exact hfresh w hz (List.mem_append_left _ hw)
      · exact hAB w hw w hz rfl
  wf_matrix := by
    intro c hc k hk
    have h := Φ.wf_matrix c hc k hk
    have hvars := prefixVars_padPrefix pre post zs
    simp only [prefixVars] at hvars
    rw [hvars]
    rw [hsplit, List.map_append] at h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_right _ h)

/-- **Padding preserves truth:** `evalPCNF` of the padded PCNF equals `evalPCNF Φ`. -/
theorem evalPCNF_padded (Φ : PCNF) (pre post : Prefix) (zs : List Nat)
    (hsplit : Φ.qprefix = pre ++ post) (hnd : zs.Nodup)
    (hfresh : ∀ z ∈ zs, z ∉ prefixVars Φ.qprefix) :
    evalPCNF (padPCNF Φ pre post zs hsplit hnd hfresh) = evalPCNF Φ := by
  unfold evalPCNF
  show evalPrefixAux (padPrefix pre post zs) Φ.matrix _ = evalPrefixAux Φ.qprefix Φ.matrix _
  rw [hsplit]
  refine evalPrefixAux_padPrefix pre post Φ.matrix zs (fun z hz c hc k hk heq => ?_) _
  exact hfresh z hz (heq ▸ Φ.wf_matrix c hc k hk)

/-- **Padded `QRAT` refutation:** a `QRAT` refutation of `Φ.matrix` over the prefix obtained by
inserting the fresh existential variables `fresh` between `pre` and `post`, where
`Φ.qprefix = pre ++ post`. Fresh variables carry extension definitions. -/
structure PaddedQRATProof (Φ : PCNF) where
  pre : Prefix
  post : Prefix
  fresh : List Nat
  split : Φ.qprefix = pre ++ post
  fresh_nodup : fresh.Nodup
  fresh_new : ∀ z ∈ fresh, z ∉ prefixVars Φ.qprefix
  steps : List QRATStep
  refutes : qratRefutes (padPrefix pre post fresh) Φ.matrix steps = true

/-- Proof size (number of steps) of a `PaddedQRATProof`. -/
def PaddedQRATProof.size {Φ : PCNF} (π : PaddedQRATProof Φ) : Nat := π.steps.length

/-- **Refutational soundness of padded `QRAT`.** -/
theorem paddedQRATProof_sound {Φ : PCNF} (π : PaddedQRATProof Φ) : evalPCNF Φ = false := by
  cases h : evalPCNF Φ with
  | false => rfl
  | true =>
      let Ψ := padPCNF Φ π.pre π.post π.fresh π.split π.fresh_nodup π.fresh_new
      have hΨ : evalPCNF Ψ = true := (evalPCNF_padded Φ _ _ _ _ _ _).trans h
      exact absurd ((skolemModel_iff_evalPCNF Ψ).mpr hΨ) (not_skolemModel_of_qratRefutes π.refutes)

/-- Every unpadded `QRATProof` is a padded one with no fresh variables and the same size. -/
def QRATProof.toPadded {Φ : PCNF} (π : QRATProof Φ) : PaddedQRATProof Φ where
  pre := Φ.qprefix
  post := []
  fresh := []
  split := (List.append_nil _).symm
  fresh_nodup := List.nodup_nil
  fresh_new := fun _ h => by cases h
  steps := π.steps
  refutes := by
    have h := π.refutes
    have hp : padPrefix Φ.qprefix [] [] = Φ.qprefix := by
      simp only [padPrefix, List.map_nil, List.append_nil]
    rw [hp]
    exact h

/-- `QRATProof.toPadded` preserves size. -/
theorem QRATProof.toPadded_size {Φ : PCNF} (π : QRATProof Φ) : π.toPadded.size = π.size := rfl

/-- Check whether `P'` is obtained from `P` by inserting existential quantifiers `(Quant.exist, z)`. -/
def isExistPrefixExt : Prefix → Prefix → Bool
  | [], [] => true
  | [], (.exist, _) :: P' => isExistPrefixExt [] P'
  | [], (.univ, _) :: _ => false
  | _ :: _, [] => false
  | p :: P, q :: P' =>
      if p == q then isExistPrefixExt P P'
      else match q with
        | (.exist, _) => isExistPrefixExt (p :: P) P'
        | (.univ, _) => false

/-- If `isExistPrefixExt P P' = true`, then `P` is a sublist of `P'`. -/
theorem isExistPrefixExt_sublist : ∀ {P P' : Prefix},
    isExistPrefixExt P P' = true → P.Sublist P' := by
  intro P P'
  induction P' generalizing P with
  | nil =>
      intro h
      cases P with
      | nil => exact List.Sublist.slnil
      | cons _ _ => cases h
  | cons q P' ih =>
      intro h
      cases P with
      | nil =>
          cases q with
          | mk qk w =>
              cases qk with
              | exist => exact List.Sublist.cons _ (ih h)
              | univ => cases h
      | cons p P =>
          simp only [isExistPrefixExt] at h
          split at h
          · rename_i heq
            have hpq : p = q := beq_iff_eq.mp heq
            subst hpq
            exact List.Sublist.cons_cons _ (ih h)
          · cases q with
            | mk qk w =>
                cases qk with
                | exist => exact List.Sublist.cons _ (ih h)
                | univ => cases h

/-- Auxiliary generalization of `evalPrefixAux_existPrefixExt` tracking only that inserted variables
do not occur in `M`. -/
private theorem evalPrefixAux_existPrefixExt_aux : ∀ (P' P : Prefix) (M : List QClause),
    isExistPrefixExt P P' = true →
    (prefixVars P').Nodup →
    (∀ c ∈ M, ∀ l ∈ c, l.var ∈ prefixVars P' → l.var ∈ prefixVars P) →
    ∀ a : QAssign, evalPrefixAux P' M a = evalPrefixAux P M a := by
  intro P'
  induction P' with
  | nil =>
      intro P M h _ _ a
      cases P with
      | nil => rfl
      | cons _ _ => cases h
  | cons q P' ih =>
      intro P M h hnd hM a
      have hnd' : (prefixVars P').Nodup := (List.nodup_cons.mp hnd).2
      have hnin : q.2 ∉ prefixVars P' := (List.nodup_cons.mp hnd).1
      cases P with
      | nil =>
          cases q with
          | mk qk z =>
              cases qk with
              | univ => cases h
              | exist =>
                  have hM0 : ∀ c ∈ M, ∀ l ∈ c, l.var ≠ z := fun c hc l hl he => by
                    have hm := hM c hc l hl (by rw [he]; exact List.mem_cons_self)
                    cases hm
                  simpa only [List.nil_append] using
                    (evalPrefixAux_insert_exist [] P' M z hM0 a).trans
                      (ih [] M h hnd' (fun c hc l hl hm => hM c hc l hl (List.mem_cons_of_mem _ hm)) a)
      | cons p P =>
          simp only [isExistPrefixExt] at h
          split at h
          · rename_i heq
            have hpq : p = q := beq_iff_eq.mp heq
            subst hpq
            rcases p with ⟨qk, w⟩
            have hM' : ∀ c ∈ M, ∀ l ∈ c, l.var ∈ prefixVars P' → l.var ∈ prefixVars P := by
              intro c hc l hl hm
              have hne : l.var ≠ w := fun he => hnin (he ▸ hm)
              exact (List.mem_cons.mp (hM c hc l hl (List.mem_cons_of_mem _ hm))).resolve_left hne
            have hstep : ∀ b, evalPrefixAux P' M (updateAssign a w b) =
                evalPrefixAux P M (updateAssign a w b) := fun b => ih P M h hnd' hM' _
            cases qk <;> simp only [evalPrefixAux, hstep]
          · cases q with
            | mk qk z =>
                cases qk with
                | univ => cases h
                | exist =>
                    have hsub := isExistPrefixExt_sublist h
                    have hM0 : ∀ c ∈ M, ∀ l ∈ c, l.var ≠ z := by
                      intro c hc l hl he
                      subst he
                      have hzP : l.var ∈ prefixVars (p :: P) :=
                        hM c hc l hl List.mem_cons_self
                      exact hnin (List.mem_map.mpr
                        (let ⟨x, hx1, hx2⟩ := List.mem_map.mp hzP
                         ⟨x, hsub.subset hx1, hx2⟩))
                    have hM' : ∀ c ∈ M, ∀ l ∈ c,
                        l.var ∈ prefixVars P' → l.var ∈ prefixVars (p :: P) :=
                      fun c hc l hl hm => hM c hc l hl (List.mem_cons_of_mem _ hm)
                    simpa only [List.nil_append] using
                      (evalPrefixAux_insert_exist [] P' M z hM0 a).trans (ih (p :: P) M h hnd' hM' a)

/-- Inserting fresh existential quantifiers at arbitrary positions in the prefix preserves
`evalPrefixAux`. -/
theorem evalPrefixAux_existPrefixExt (P' P : Prefix) (M : List QClause)
    (hext : isExistPrefixExt P P' = true) (hnd : (prefixVars P').Nodup)
    (hM : ∀ c ∈ M, ∀ l ∈ c, l.var ∈ prefixVars P) (a : QAssign) :
    evalPrefixAux P' M a = evalPrefixAux P M a :=
  evalPrefixAux_existPrefixExt_aux P' P M hext hnd (fun c hc l hl _ => hM c hc l hl) a

/-- **`QRAT` refutation with dependency-ordered existential prefix extensions (`ExtQRATProof`):**
extends `Φ.qprefix` by inserting fresh existential quantifiers `(Quant.exist, z)` at arbitrary
quantifier depths while preserving the relative order of `Φ.qprefix` and duplicate-freeness. -/
structure ExtQRATProof (Φ : PCNF) where
  extPrefix : Prefix
  prefix_nodup : (prefixVars extPrefix).Nodup
  prefix_ext : isExistPrefixExt Φ.qprefix extPrefix = true
  steps : List QRATStep
  refutes : qratRefutes extPrefix Φ.matrix steps = true

/-- Proof size (number of steps) of an `ExtQRATProof`. -/
def ExtQRATProof.size {Φ : PCNF} (π : ExtQRATProof Φ) : Nat := π.steps.length

/-- Extended PCNF underlying an `ExtQRATProof`. -/
def extPCNF (Φ : PCNF) (P' : Prefix) (hnd : (prefixVars P').Nodup)
    (hext : isExistPrefixExt Φ.qprefix P' = true) : PCNF where
  qprefix := P'
  matrix := Φ.matrix
  wf_prefix := hnd
  wf_matrix := fun c hc l hl =>
    have hm := Φ.wf_matrix c hc l hl
    let ⟨x, hx1, hx2⟩ := List.mem_map.mp hm
    List.mem_map.mpr ⟨x, (isExistPrefixExt_sublist hext).subset hx1, hx2⟩

/-- **Refutational soundness of `ExtQRATProof`.** -/
theorem extQRATProof_sound {Φ : PCNF} (π : ExtQRATProof Φ) : evalPCNF Φ = false := by
  cases h : evalPCNF Φ with
  | false => rfl
  | true =>
      let Ψ := extPCNF Φ π.extPrefix π.prefix_nodup π.prefix_ext
      have hΨ : evalPCNF Ψ = true := by
        unfold evalPCNF
        show evalPrefixAux π.extPrefix Φ.matrix _ = true
        rw [evalPrefixAux_existPrefixExt π.extPrefix Φ.qprefix Φ.matrix π.prefix_ext
          π.prefix_nodup Φ.wf_matrix]
        exact h
      exact absurd ((skolemModel_iff_evalPCNF Ψ).mpr hΨ) (not_skolemModel_of_qratRefutes π.refutes)

/-- `padPrefix pre post zs` is an existential prefix extension of `pre ++ post` when `zs` avoids
`post`. -/
theorem isExistPrefixExt_padPrefix : ∀ (pre post : Prefix) (zs : List Nat),
    (∀ z ∈ zs, z ∉ prefixVars post) →
    isExistPrefixExt (pre ++ post) (padPrefix pre post zs) = true := by
  intro pre
  induction pre with
  | nil =>
      intro post zs hdisj
      simp only [List.nil_append, padPrefix]
      induction zs with
      | nil =>
          simp only [List.map_nil, List.nil_append]
          induction post with
          | nil => rfl
          | cons q qs ih =>
              simp only [isExistPrefixExt, beq_self_eq_true, ↓reduceIte]
              exact ih (fun _ h => by cases h)
      | cons z zs ih =>
          have ih' := ih fun w hw => hdisj w (List.mem_cons_of_mem _ hw)
          simp only [List.map_cons, List.cons_append]
          cases post with
          | nil => exact ih'
          | cons q qs =>
              have hne : q ≠ (Quant.exist, z) := fun heq =>
                hdisj z List.mem_cons_self (by
                  show z ∈ q.2 :: prefixVars qs
                  rw [heq]; exact List.mem_cons_self)
              simp only [isExistPrefixExt, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              exact ih'
  | cons p pre ih =>
      intro post zs hdisj
      simp only [List.cons_append, padPrefix, isExistPrefixExt, beq_self_eq_true, ↓reduceIte]
      exact ih post zs hdisj

/-- Every `PaddedQRATProof` embeds into `ExtQRATProof` with identical steps and size. -/
def PaddedQRATProof.toExtQRAT {Φ : PCNF} (π : PaddedQRATProof Φ) : ExtQRATProof Φ where
  extPrefix := padPrefix π.pre π.post π.fresh
  prefix_nodup := (padPCNF Φ π.pre π.post π.fresh π.split π.fresh_nodup π.fresh_new).wf_prefix
  prefix_ext := by
    have h := isExistPrefixExt_padPrefix π.pre π.post π.fresh fun z hz hm =>
      π.fresh_new z hz (by rw [π.split, prefixVars, List.map_append]; exact List.mem_append_right _ hm)
    rwa [← π.split] at h
  steps := π.steps
  refutes := π.refutes

/-- `PaddedQRATProof.toExtQRAT` preserves size. -/
theorem PaddedQRATProof.toExtQRAT_size {Φ : PCNF} (π : PaddedQRATProof Φ) :
    π.toExtQRAT.size = π.size := rfl

/-- Every unpadded `QRATProof` embeds into `ExtQRATProof` with identical steps and size. -/
def QRATProof.toExtQRAT {Φ : PCNF} (π : QRATProof Φ) : ExtQRATProof Φ :=
  π.toPadded.toExtQRAT

/-- `QRATProof.toExtQRAT` preserves size. -/
theorem QRATProof.toExtQRAT_size {Φ : PCNF} (π : QRATProof Φ) :
    π.toExtQRAT.size = π.size := rfl

/-! ## Section 7: Propagation-Certificate Toolkit

Syntactic lemmas for *constructing* valid hint lists: monotonicity in the clause database,
conflict and unit steps, and the two- and three-hint chains used to certify resolvents. -/

/-- Literals of `C` are falsified by the negated trail `C.map qlitNeg`. -/
theorem qlitNeg_mem_map {C : QClause} {k : QLit} (hk : k ∈ C) : qlitNeg k ∈ C.map qlitNeg :=
  List.mem_map_of_mem hk

/-- `litFalsified` from membership of the complement. -/
theorem litFalsified_of_neg_mem {A : List QLit} {k : QLit} (h : qlitNeg k ∈ A) :
    litFalsified A k = true :=
  decide_eq_true h

/-- The complement of a trail literal is falsified. -/
theorem litFalsified_neg_of_mem {A : List QLit} {m : QLit} (h : m ∈ A) :
    litFalsified A (qlitNeg m) = true := by
  unfold litFalsified
  rw [qlitNeg_qlitNeg]
  exact decide_eq_true h

/-- Falsification persists when the trail grows. -/
theorem litFalsified_cons {A : List QLit} {m k : QLit} (h : litFalsified A k = true) :
    litFalsified (m :: A) k = true :=
  decide_eq_true (List.mem_cons_of_mem _ (of_decide_eq_true h))

/-- A clause containing a literal and its complement is tautological. -/
theorem isTautology_of_mem {C : QClause} {k : QLit} (hk : k ∈ C) (hnk : qlitNeg k ∈ C) :
    isTautology C = true :=
  List.any_eq_true.mpr ⟨k, hk, decide_eq_true hnk⟩

/-- `rupCheck` is monotone in the clause database. -/
theorem rupCheck_mono {F F' : List QClause} (hsub : ∀ D ∈ F, D ∈ F') :
    ∀ (hs : List QClause) (A : List QLit), rupCheck F A hs = true → rupCheck F' A hs = true := by
  intro hs
  induction hs with
  | nil => intro A h; exact h
  | cons D hs ih =>
      intro A h
      simp only [rupCheck, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      obtain ⟨hD, hm⟩ := h
      refine ⟨hsub D hD, ?_⟩
      generalize D.filter (fun k => !litFalsified A k) = fl at hm ⊢
      cases fl with
      | nil => exact hm
      | cons k ks =>
          dsimp only at hm ⊢
          rw [Bool.and_eq_true] at hm ⊢
          exact ⟨hm.1, ih _ hm.2⟩

/-- `atCheck` is monotone in the clause database. -/
theorem atCheck_mono {F F' : List QClause} (hsub : ∀ D ∈ F, D ∈ F') {C : QClause}
    {hs : List QClause} (h : atCheck F C hs = true) : atCheck F' C hs = true := by
  unfold atCheck at h ⊢
  rcases Bool.or_eq_true_iff.mp h with ht | hr
  · rw [ht, Bool.true_or]
  · rw [rupCheck_mono hsub hs _ hr, Bool.or_true]

/-- **Conflict step:** a hint clause all of whose literals are falsified closes the check. -/
theorem rupCheck_conflict {F : List QClause} {A : List QLit} {D : QClause} {hs : List QClause}
    (hD : D ∈ F) (hall : ∀ k ∈ D, litFalsified A k = true) : rupCheck F A (D :: hs) = true := by
  have hnil : D.filter (fun k => !litFalsified A k) = [] := by
    refine List.filter_eq_nil_iff.mpr fun k hk => ?_
    rw [hall k hk]
    exact Bool.false_ne_true
  simp only [rupCheck, decide_eq_true hD, Bool.true_and, hnil]

/-- **Conflict step from trail membership:** a hint clause whose complements all lie in `A`. -/
theorem rupCheck_step_conflict {F : List QClause} {A : List QLit} {D : QClause} {hs : List QClause}
    (hD : D ∈ F) (hall : ∀ k ∈ D, qlitNeg k ∈ A) : rupCheck F A (D :: hs) = true :=
  rupCheck_conflict hD fun k hk => litFalsified_of_neg_mem (hall k hk)

/-- **Unit step:** a hint clause whose literals are falsified except possibly `m` propagates
`m`. -/
theorem rupCheck_cons_unit {F : List QClause} {A : List QLit} {D : QClause} {hs : List QClause}
    {m : QLit} (hD : D ∈ F) (hsub : ∀ k ∈ D, k = m ∨ litFalsified A k = true)
    (hrest : rupCheck F (m :: A) hs = true) : rupCheck F A (D :: hs) = true := by
  have hfil : ∀ k ∈ D.filter (fun k => !litFalsified A k), k = m := by
    intro k hk
    obtain ⟨hkD, hkf⟩ := List.mem_filter.mp hk
    rcases hsub k hkD with h | h
    · exact h
    · rw [h] at hkf; cases hkf
  simp only [rupCheck, decide_eq_true hD, Bool.true_and]
  generalize D.filter (fun k => !litFalsified A k) = fl at hfil ⊢
  cases fl with
  | nil => rfl
  | cons k ks =>
      dsimp only
      have hkm : k = m := hfil k List.mem_cons_self
      subst hkm
      have hall : (ks.all fun k' => decide (k' = k)) = true :=
        List.all_eq_true.mpr fun k' hk' => decide_eq_true (hfil k' (List.mem_cons_of_mem _ hk'))
      rw [hall, Bool.true_and]
      exact hrest

/-- **Unit step from trail membership:** propagate `m` from a hint clause whose other literals'
complements lie in `A`. -/
theorem rupCheck_step_unit {F : List QClause} {A : List QLit} {D : QClause} {hs : List QClause}
    {m : QLit} (hD : D ∈ F) (hsub : ∀ k ∈ D, k = m ∨ qlitNeg k ∈ A)
    (hrest : rupCheck F (m :: A) hs = true) : rupCheck F A (D :: hs) = true :=
  rupCheck_cons_unit hD (fun k hk => (hsub k hk).imp id litFalsified_of_neg_mem) hrest

/-- **Two-hint chain (resolvent certificate):** if `D₁ ⊆ C ∪ {m}` and `D₂ ⊆ C ∪ {¬m}`, unit
propagation on `¬C` with hints `[D₁, D₂]` reaches a conflict. -/
theorem rupCheck_chain2 {F : List QClause} {C D₁ D₂ : QClause} {m : QLit}
    (h₁ : D₁ ∈ F) (h₂ : D₂ ∈ F) (hs₁ : ∀ k ∈ D₁, k = m ∨ k ∈ C)
    (hs₂ : ∀ k ∈ D₂, k = qlitNeg m ∨ k ∈ C) : rupCheck F (C.map qlitNeg) [D₁, D₂] = true := by
  refine rupCheck_cons_unit h₁
    (fun k hk => (hs₁ k hk).imp id fun h => litFalsified_of_neg_mem (qlitNeg_mem_map h)) ?_
  refine rupCheck_conflict h₂ fun k hk => ?_
  rcases hs₂ k hk with h | h
  · rw [h]; exact litFalsified_neg_of_mem List.mem_cons_self
  · exact litFalsified_cons (litFalsified_of_neg_mem (qlitNeg_mem_map h))

/-- **Three-hint chain:** if `D₁ ⊆ C ∪ {m₁}`, `D₂ ⊆ C ∪ {¬m₁, m₂}`, and `D₃ ⊆ C ∪ {¬m₂}`, unit
propagation on `¬C` with hints `[D₁, D₂, D₃]` reaches a conflict. -/
theorem rupCheck_chain3 {F : List QClause} {C D₁ D₂ D₃ : QClause} {m₁ m₂ : QLit}
    (h₁ : D₁ ∈ F) (h₂ : D₂ ∈ F) (h₃ : D₃ ∈ F) (hs₁ : ∀ k ∈ D₁, k = m₁ ∨ k ∈ C)
    (hs₂ : ∀ k ∈ D₂, k = qlitNeg m₁ ∨ k = m₂ ∨ k ∈ C)
    (hs₃ : ∀ k ∈ D₃, k = qlitNeg m₂ ∨ k ∈ C) :
    rupCheck F (C.map qlitNeg) [D₁, D₂, D₃] = true := by
  refine rupCheck_cons_unit h₁
    (fun k hk => (hs₁ k hk).imp id fun h => litFalsified_of_neg_mem (qlitNeg_mem_map h)) ?_
  refine rupCheck_cons_unit (m := m₂) h₂ (fun k hk => ?_) ?_
  · rcases hs₂ k hk with h | h | h
    · exact Or.inr (by rw [h]; exact litFalsified_neg_of_mem List.mem_cons_self)
    · exact Or.inl h
    · exact Or.inr (litFalsified_cons (litFalsified_of_neg_mem (qlitNeg_mem_map h)))
  · refine rupCheck_conflict h₃ fun k hk => ?_
    rcases hs₃ k hk with h | h
    · rw [h]; exact litFalsified_neg_of_mem List.mem_cons_self
    · exact litFalsified_cons (litFalsified_cons (litFalsified_of_neg_mem (qlitNeg_mem_map h)))

/-- A clause subsumed by a database clause is an asymmetric tautology. -/
theorem atCheck_of_subsumed {F : List QClause} {C D : QClause} (hD : D ∈ F)
    (hsub : ∀ k ∈ D, k ∈ C) : atCheck F C [D] = true := by
  unfold atCheck
  rw [rupCheck_conflict hD fun k hk => litFalsified_of_neg_mem (qlitNeg_mem_map (hsub k hk)),
    Bool.or_true]

/-- **`QRATA` with tautological outer resolvents:** if every clause `D ∈ F` containing `¬l` has a
literal `k` strictly before `var l` whose complement lies in `C`, then `QRATA` of `C` on the
existential literal `l ∈ C` succeeds with no hints. This covers every definitional (extension)
clause set on a fresh existential variable. -/
theorem apply_qratAdd_of_taut {P : Prefix} {F : List QClause} {C : QClause} {l : QLit}
    (hex : quantOf P l.var = some .exist) (hlC : l ∈ C)
    (htaut : ∀ D ∈ F, qlitNeg l ∈ D → ∃ k ∈ D, levelOf P k.var < levelOf P l.var ∧ qlitNeg k ∈ C) :
    (QRATStep.qratAdd C l []).apply P F = some (F ++ [C]) := by
  have hq : hasQRAT P F C l [] = true := by
    refine List.all_eq_true.mpr fun D hD => ?_
    by_cases hlD : qlitNeg l ∈ D
    · obtain ⟨k, hkD, hlev, hnk⟩ := htaut D hD hlD
      have hkO : k ∈ outerPart P l.var D := List.mem_filter.mpr ⟨hkD, decide_eq_true hlev⟩
      have ht : isTautology (C ++ outerPart P l.var D) = true :=
        isTautology_of_mem (List.mem_append_right _ hkO) (List.mem_append_left _ hnk)
      simp only [atCheck, ht, Bool.true_or, Bool.or_true]
    · simp only [decide_eq_false hlD, Bool.not_false, Bool.true_or]
  simp only [QRATStep.apply, hex, beq_self_eq_true, decide_eq_true hlC, hq, Bool.and_self,
    ↓reduceIte]

/-- An `atAdd` step whose check passes appends its clause. -/
theorem apply_atAdd {P : Prefix} {F : List QClause} {C : QClause} {hs : List QClause}
    (h : atCheck F C hs = true) : (QRATStep.atAdd C hs).apply P F = some (F ++ [C]) := by
  simp only [QRATStep.apply, h, ↓reduceIte]

/-- Running a single step. -/
theorem runQRAT_singleton {P : Prefix} {F F' : List QClause} {s : QRATStep}
    (h : s.apply P F = some F') : runQRAT P F [s] = some F' := by
  simp only [runQRAT, h]

/-- Running a step followed by more steps. -/
theorem runQRAT_cons_of_apply {P : Prefix} {F F' : List QClause} {s : QRATStep}
    {ss : List QRATStep} (h : s.apply P F = some F') : runQRAT P F (s :: ss) = runQRAT P F' ss := by
  simp only [runQRAT, h]

/-! ## Section 7: Multi-Literal RUP Combinators and Existential Prefix Interleaving -/

/-- Two-literal unit propagation step inside `rupCheck`. -/
theorem rupCheck_step_unit2 {F : List QClause} {A : List QLit} {a b m : QLit} {hs : List QClause}
    (hD : [a, b] ∈ F) (ha : a = m ∨ qlitNeg a ∈ A) (hb : b = m ∨ qlitNeg b ∈ A)
    (hr : rupCheck F (m :: A) hs = true) : rupCheck F A ([a, b] :: hs) = true :=
  rupCheck_step_unit hD (fun k hk => by
    rcases List.mem_cons.mp hk with rfl | hk; exact ha; exact List.mem_singleton.mp hk ▸ hb) hr

/-- Three-literal unit propagation step inside `rupCheck`. -/
theorem rupCheck_step_unit3 {F : List QClause} {A : List QLit} {a b c m : QLit}
    {hs : List QClause} (hD : [a, b, c] ∈ F) (ha : a = m ∨ qlitNeg a ∈ A)
    (hb : b = m ∨ qlitNeg b ∈ A) (hc : c = m ∨ qlitNeg c ∈ A)
    (hr : rupCheck F (m :: A) hs = true) : rupCheck F A ([a, b, c] :: hs) = true :=
  rupCheck_step_unit hD (fun k hk => by
    rcases List.mem_cons.mp hk with rfl | hk; exact ha
    rcases List.mem_cons.mp hk with rfl | hk; exact hb
    exact List.mem_singleton.mp hk ▸ hc) hr

/-- Two-literal conflict step inside `rupCheck`. -/
theorem rupCheck_conflict2 {F : List QClause} {A : List QLit} {a b : QLit} {hs : List QClause}
    (hD : [a, b] ∈ F) (ha : qlitNeg a ∈ A) (hb : qlitNeg b ∈ A) :
    rupCheck F A ([a, b] :: hs) = true :=
  rupCheck_step_conflict hD fun k hk => by
    rcases List.mem_cons.mp hk with rfl | hk; exact ha; exact List.mem_singleton.mp hk ▸ hb

/-- Three-literal conflict step inside `rupCheck`. -/
theorem rupCheck_conflict3 {F : List QClause} {A : List QLit} {a b c : QLit} {hs : List QClause}
    (hD : [a, b, c] ∈ F) (ha : qlitNeg a ∈ A) (hb : qlitNeg b ∈ A) (hc : qlitNeg c ∈ A) :
    rupCheck F A ([a, b, c] :: hs) = true :=
  rupCheck_step_conflict hD fun k hk => by
    rcases List.mem_cons.mp hk with rfl | hk; exact ha
    rcases List.mem_cons.mp hk with rfl | hk; exact hb
    exact List.mem_singleton.mp hk ▸ hc

/-- Decidable lexicographic `≤` on triple dependency keys `(depth, maxVar, size)`. -/
def simKeyLe (a b : Nat × Nat × Nat) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2))))

/-- Strict lexicographic `<` on triple dependency keys `(depth, maxVar, size)`. -/
def simKeyLt (a b : Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- Totality of `simKeyLe`. -/
theorem simKeyLe_total (a b : Nat × Nat × Nat) (h : simKeyLe a b = false) :
    simKeyLe b a = true := by
  simp only [simKeyLe, decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢; omega

/-- Transitivity of `simKeyLe`. -/
theorem simKeyLe_trans {a b c : Nat × Nat × Nat}
    (h1 : simKeyLe a b = true) (h2 : simKeyLe b c = true) : simKeyLe a c = true := by
  simp only [simKeyLe, decide_eq_true_eq] at h1 h2 ⊢; omega

/-- Asymmetry relating `simKeyLt` and `simKeyLe`. -/
theorem simKeyLt_not_le {a b : Nat × Nat × Nat} (h : simKeyLt a b) :
    simKeyLe b a = false := by
  simp only [simKeyLt] at h; simp only [simKeyLe, decide_eq_false_iff_not]; omega

/-- Ordered insertion into a `simKeyLe`-sorted list. -/
def insertByKey {α : Type} (key : α → Nat × Nat × Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if simKeyLe (key x) (key y) then x :: y :: ys else y :: insertByKey key x ys

/-- Insertion sort under `key : α → Nat × Nat × Nat`. -/
def sortByKey {α : Type} (key : α → Nat × Nat × Nat) : List α → List α
  | [] => []
  | x :: xs => insertByKey key x (sortByKey key xs)

/-- Length preservation for `insertByKey`. -/
theorem insertByKey_length {α : Type} (key : α → Nat × Nat × Nat) (x : α) (xs : List α) :
    (insertByKey key x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => dsimp only [insertByKey]; cases simKeyLe (key x) (key y) <;> simp [ih]

/-- Length preservation for `sortByKey`. -/
theorem sortByKey_length {α : Type} (key : α → Nat × Nat × Nat) (xs : List α) :
    (sortByKey key xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortByKey, insertByKey_length, ih]

/-- Membership specification of `insertByKey`. -/
theorem mem_insertByKey {α : Type} (key : α → Nat × Nat × Nat) (x a : α) (xs : List α) :
    a ∈ insertByKey key x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertByKey]
  | cons y ys ih =>
      dsimp only [insertByKey]
      cases h : simKeyLe (key x) (key y)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]; tauto
      · simp [↓reduceIte, List.mem_cons]

/-- Membership preservation for `sortByKey`. -/
theorem mem_sortByKey {α : Type} (key : α → Nat × Nat × Nat) (a : α) (xs : List α) :
    a ∈ sortByKey key xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [sortByKey]
  | cons x xs ih => simp [sortByKey, mem_insertByKey, ih]

/-- Duplicate-freeness preservation for `insertByKey`. -/
theorem nodup_insertByKey {α : Type} (key : α → Nat × Nat × Nat) {x : α} {xs : List α}
    (hx : x ∉ xs) (hnd : xs.Nodup) : (insertByKey key x xs).Nodup := by
  induction xs with
  | nil => simp [insertByKey]
  | cons y ys ih =>
      dsimp only [insertByKey]
      obtain ⟨hyn, hnd_ys⟩ := List.nodup_cons.mp hnd
      have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
      have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
      cases h : simKeyLe (key x) (key y)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨fun hm =>
          ((mem_insertByKey key x y ys).mp hm).elim (fun heq => hxy heq.symm) hyn, ih hxys hnd_ys⟩
      · simp only [↓reduceIte]; exact List.nodup_cons.mpr ⟨hx, hnd⟩

/-- Duplicate-freeness preservation for `sortByKey`. -/
theorem nodup_sortByKey {α : Type} (key : α → Nat × Nat × Nat) {xs : List α}
    (hnd : xs.Nodup) : (sortByKey key xs).Nodup := by
  induction xs with
  | nil => simp [sortByKey]
  | cons x xs ih =>
      obtain ⟨hx, hnd_xs⟩ := List.nodup_cons.mp hnd
      exact nodup_insertByKey key (fun hm => hx ((mem_sortByKey key x xs).mp hm)) (ih hnd_xs)

/-- Sortedness preservation for `insertByKey`. -/
theorem pairwise_insertByKey {α : Type} (key : α → Nat × Nat × Nat) (x : α) (xs : List α)
    (hpw : xs.Pairwise fun a b => simKeyLe (key a) (key b) = true) :
    (insertByKey key x xs).Pairwise fun a b => simKeyLe (key a) (key b) = true := by
  induction xs with
  | nil => simp [insertByKey]
  | cons y ys ih =>
      dsimp only [insertByKey]
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hpw
      cases h : simKeyLe (key x) (key y)
      · have htot : simKeyLe (key y) (key x) = true := simKeyLe_total _ _ h
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih hys⟩
        rcases (mem_insertByKey key x b ys).mp hb with rfl | hby
        · exact htot
        · exact hy b hby
      · simp only [↓reduceIte]
        refine List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
        rcases List.mem_cons.mp hb with rfl | hby
        · exact h
        · exact simKeyLe_trans h (hy b hby)

/-- `sortByKey` produces a `simKeyLe`-sorted list. -/
theorem pairwise_sortByKey {α : Type} (key : α → Nat × Nat × Nat) (xs : List α) :
    (sortByKey key xs).Pairwise fun a b => simKeyLe (key a) (key b) = true := by
  induction xs with
  | nil => simp [sortByKey]
  | cons x xs ih => exact pairwise_insertByKey key x (sortByKey key xs) ih

/-- Deduplicate a list while keeping first-seen order from the tail. -/
def qratDedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => let r := qratDedup xs; if x ∈ r then r else x :: r

/-- Membership preservation for `qratDedup`. -/
theorem mem_qratDedup {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    a ∈ qratDedup xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [qratDedup]
  | cons x xs ih =>
      dsimp only [qratDedup]
      by_cases h : x ∈ qratDedup xs
      · simp only [h, ↓reduceIte, List.mem_cons]
        exact ⟨fun ha => Or.inr (ih.mp ha), fun hm => hm.elim (fun hax => hax ▸ h) ih.mpr⟩
      · simp [h, ih]

/-- Duplicate-freeness of `qratDedup`. -/
theorem nodup_qratDedup {α : Type} [DecidableEq α] (xs : List α) : (qratDedup xs).Nodup := by
  induction xs with
  | nil => simp [qratDedup]
  | cons x xs ih =>
      dsimp only [qratDedup]
      by_cases h : x ∈ qratDedup xs <;> simp [h, ih]

/-- Length bound for `qratDedup`. -/
theorem qratDedup_length_le {α : Type} [DecidableEq α] (xs : List α) :
    (qratDedup xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [qratDedup]
  | cons x xs ih =>
      dsimp only [qratDedup]
      by_cases h : x ∈ qratDedup xs <;>
        simp only [h, ↓reduceIte, List.length_cons] <;> omega

/-- First index of `a` in `xs` (`xs.length` if absent). -/
def listIdx {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => if a = x then 0 else listIdx a xs + 1

/-- Index bound for members of `xs`. -/
theorem listIdx_lt_length {α : Type} [DecidableEq α] {a : α} {xs : List α}
    (ha : a ∈ xs) : listIdx a xs < xs.length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      dsimp only [listIdx, List.length_cons]
      by_cases hax : a = x
      · simp [hax]
      · simp only [hax, ↓reduceIte]; have := ih ((List.mem_cons.mp ha).resolve_left hax); omega

/-- Injectivity of `listIdx` on members of `xs`. -/
theorem listIdx_inj {α : Type} [DecidableEq α] {xs : List α} {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (heq : listIdx a xs = listIdx b xs) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      dsimp only [listIdx] at heq
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact hax.trans hbx.symm
      · simp [hax, hbx] at heq
      · simp [hax, hbx] at heq
      · simp only [hax, hbx, ↓reduceIte] at heq
        exact ih ((List.mem_cons.mp ha).resolve_left hax)
          ((List.mem_cons.mp hb).resolve_left hbx) (by omega)

/-- `listIdx` on an appended list when the element lies in the left prefix. -/
theorem listIdx_append_left {α : Type} [DecidableEq α] {a : α} {l r : List α}
    (ha : a ∈ l) : listIdx a (l ++ r) = listIdx a l := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      dsimp only [List.cons_append, listIdx]
      by_cases hax : a = x
      · simp [hax]
      · simp only [hax, ↓reduceIte, ih ((List.mem_cons.mp ha).resolve_left hax)]

/-- `listIdx` on an appended list when the element avoids the left prefix. -/
theorem listIdx_append_right {α : Type} [DecidableEq α] {a : α} {l r : List α}
    (ha : a ∉ l) : listIdx a (l ++ r) = l.length + listIdx a r := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hax : a ≠ x := fun h => ha (h ▸ List.mem_cons_self)
      have haxs : a ∉ xs := fun h => ha (List.mem_cons_of_mem _ h)
      simp only [List.cons_append, listIdx, hax, ↓reduceIte, List.length_cons, ih haxs]; omega

/-- Index comparison from a `Pairwise` ordering relation. -/
theorem listIdx_lt_of_pairwise {α : Type} [DecidableEq α] {R : α → α → Prop}
    {xs : List α} (hpw : xs.Pairwise R) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (hne : a ≠ b) (hnba : ¬ R b a) : listIdx a xs < listIdx b xs := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hx, hxs⟩
      dsimp only [listIdx]
      by_cases hax : a = x
      · have hbx : b ≠ x := fun h => hne (hax.trans h.symm)
        simp [hax, hbx]
      · by_cases hbx : b = x
        · exact False.elim (hnba (hbx ▸ hx a ((List.mem_cons.mp ha).resolve_left hax)))
        · simp only [hax, hbx, ↓reduceIte]
          have := ih hxs ((List.mem_cons.mp ha).resolve_left hax)
            ((List.mem_cons.mp hb).resolve_left hbx)
          omega

/-- Split a `dep`-monotone list at threshold `k` into `(dep ≤ k)` prefix and suffix. -/
def splitDepLe {ι : Type} (dep : ι → Nat) (k : Nat) : List ι → List ι × List ι
  | [] => ([], [])
  | x :: xs =>
      if dep x ≤ k then
        let lr := splitDepLe dep k xs
        (x :: lr.1, lr.2)
      else ([], x :: xs)

/-- `splitDepLe` partitions `xs` without reordering. -/
theorem splitDepLe_append {ι : Type} (dep : ι → Nat) (k : Nat) (xs : List ι) :
    (splitDepLe dep k xs).1 ++ (splitDepLe dep k xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [splitDepLe]
      by_cases h : dep x ≤ k
      · simp only [h, ↓reduceIte, List.cons_append, ih]
      · simp [h]

/-- Every element in `(splitDepLe dep k xs).1` satisfies `dep x ≤ k`. -/
theorem splitDepLe_fst_le {ι : Type} (dep : ι → Nat) (k : Nat) (xs : List ι)
    {x : ι} (hx : x ∈ (splitDepLe dep k xs).1) : dep x ≤ k := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      dsimp only [splitDepLe] at hx
      by_cases h : dep y ≤ k
      · simp only [h, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact h
        · exact ih hx'
      · simp [h] at hx

/-- Every element in `(splitDepLe dep k xs).2` satisfies `k < dep x` when `xs` is `dep`-sorted. -/
theorem splitDepLe_snd_gt {ι : Type} (dep : ι → Nat) (k : Nat) (xs : List ι)
    (hpw : xs.Pairwise fun a b => dep a ≤ dep b) {x : ι}
    (hx : x ∈ (splitDepLe dep k xs).2) : k < dep x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hy, hys⟩
      dsimp only [splitDepLe] at hx
      by_cases h : dep y ≤ k
      · simp only [h, ↓reduceIte] at hx; exact ih hys hx
      · simp only [h, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hxy
        · omega
        · have := hy x hxy; omega

/-- Sortedness is preserved on `(splitDepLe dep k xs).2`. -/
theorem splitDepLe_pairwise {ι : Type} {dep : ι → Nat} {k : Nat} {xs : List ι}
    (hpw : xs.Pairwise fun a b => dep a ≤ dep b) :
    (splitDepLe dep k xs).2.Pairwise fun a b => dep a ≤ dep b := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hy, hys⟩
      dsimp only [splitDepLe]
      by_cases h : dep y ≤ k
      · simp only [h, ↓reduceIte]; exact ih hys
      · simp only [h, ↓reduceIte]; exact List.pairwise_cons.mpr ⟨hy, hys⟩

/-- Interleave `dep`-sorted existential items `rest` into prefix `P` at their dependency depths. -/
def interleavePrefix {ι : Type} (dep : ι → Nat) (varOf : ι → Nat) :
    Nat → Prefix → List ι → Prefix
  | _, [], rest => rest.map fun it => (Quant.exist, varOf it)
  | idx, qv :: P, rest =>
      let lr := splitDepLe dep idx rest
      (lr.1.map fun it => (Quant.exist, varOf it)) ++
        qv :: interleavePrefix dep varOf (idx + 1) P lr.2

private theorem isExistPrefixExt_exist_prepend {ι : Type} (qv : Quant × Nat) (P P' : Prefix) :
    ∀ ls : List ι, ∀ varOf : ι → Nat,
      (∀ it ∈ ls, varOf it ≠ qv.2) →
      isExistPrefixExt (qv :: P) P' = true →
      isExistPrefixExt (qv :: P) ((ls.map fun it => (Quant.exist, varOf it)) ++ P') = true := by
  intro ls varOf hne hext
  induction ls with
  | nil => exact hext
  | cons it ls ih =>
      simp only [List.map_cons, List.cons_append, isExistPrefixExt]
      have hne_it : (qv == (Quant.exist, varOf it)) = false :=
        beq_false_of_ne fun h => hne it List.mem_cons_self (congrArg Prod.snd h).symm
      rw [hne_it]
      exact ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))

/-- `interleavePrefix` is always an existential prefix extension of `P` when items avoid `P`. -/
theorem isExistPrefixExt_interleavePrefix {ι : Type} (dep : ι → Nat) (varOf : ι → Nat) :
    ∀ (idx : Nat) (P : Prefix) (rest : List ι),
      (∀ it ∈ rest, varOf it ∉ prefixVars P) →
      isExistPrefixExt P (interleavePrefix dep varOf idx P rest) = true := by
  intro idx P
  induction P generalizing idx with
  | nil =>
      intro rest hdisj; clear hdisj; dsimp only [interleavePrefix]
      induction rest with
      | nil => rfl
      | cons _ _ ih => exact ih
  | cons qv P ih =>
      intro rest hdisj; dsimp only [interleavePrefix]
      refine isExistPrefixExt_exist_prepend qv P _ (splitDepLe dep idx rest).1 varOf ?_ ?_
      · intro it hit heq
        have hit_rest : it ∈ rest := by
          rw [← splitDepLe_append dep idx rest]; exact List.mem_append_left _ hit
        exact hdisj it hit_rest (heq ▸ List.mem_cons_self)
      · simp only [isExistPrefixExt, beq_self_eq_true, ↓reduceIte]
        refine ih (idx + 1) (splitDepLe dep idx rest).2 fun it hit hP => ?_
        have hit_rest : it ∈ rest := by
          rw [← splitDepLe_append dep idx rest]; exact List.mem_append_right _ hit
        exact hdisj it hit_rest (List.mem_cons_of_mem _ hP)

/-- Variable membership of `interleavePrefix`. -/
theorem mem_prefixVars_interleavePrefix {ι : Type} (dep : ι → Nat) (varOf : ι → Nat) :
    ∀ (idx : Nat) (P : Prefix) (rest : List ι) (v : Nat),
      v ∈ prefixVars (interleavePrefix dep varOf idx P rest) ↔
        v ∈ prefixVars P ∨ v ∈ rest.map varOf := by
  intro idx P
  induction P generalizing idx with
  | nil => intro rest v; simp [interleavePrefix, prefixVars]
  | cons qv P ih =>
      intro rest v; dsimp only [interleavePrefix]
      have hsplit : rest.map varOf =
          (splitDepLe dep idx rest).1.map varOf ++ (splitDepLe dep idx rest).2.map varOf := by
        rw [← List.map_append, splitDepLe_append]
      rw [prefixVars, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      change v ∈ prefixVars ((splitDepLe dep idx rest).1.map fun it => (Quant.exist, varOf it)) ∨
        v = qv.2 ∨ v ∈ prefixVars (interleavePrefix dep varOf (idx + 1) P (splitDepLe dep idx rest).2) ↔ _
      have h1 : prefixVars ((splitDepLe dep idx rest).1.map fun it => (Quant.exist, varOf it)) =
          (splitDepLe dep idx rest).1.map varOf := by simp [prefixVars]
      rw [h1, ih, hsplit, List.mem_append]
      simp only [prefixVars, List.map_cons, List.mem_cons]
      tauto

/-- Duplicate-freeness of `interleavePrefix`. -/
theorem nodup_interleavePrefix {ι : Type} (dep : ι → Nat) (varOf : ι → Nat) :
    ∀ (idx : Nat) (P : Prefix) (rest : List ι),
      (prefixVars P).Nodup → (rest.map varOf).Nodup →
      (∀ it ∈ rest, varOf it ∉ prefixVars P) →
      (prefixVars (interleavePrefix dep varOf idx P rest)).Nodup := by
  intro idx P
  induction P generalizing idx with
  | nil =>
      intro rest _ hnd _
      simpa only [interleavePrefix, prefixVars, List.map_map, Function.comp_def] using hnd
  | cons qv P ih =>
      intro rest hndP hndR hdisj
      rcases List.nodup_cons.mp hndP with ⟨hqv, hndP'⟩
      have hsplit : rest.map varOf =
          (splitDepLe dep idx rest).1.map varOf ++ (splitDepLe dep idx rest).2.map varOf := by
        rw [← List.map_append, splitDepLe_append]
      rw [hsplit] at hndR
      obtain ⟨hnd1, hnd2, hdisj12⟩ := List.nodup_append.mp hndR
      dsimp only [interleavePrefix]
      change (prefixVars ((splitDepLe dep idx rest).1.map (fun it => (Quant.exist, varOf it)) ++
        qv :: interleavePrefix dep varOf (idx + 1) P (splitDepLe dep idx rest).2)).Nodup
      rw [prefixVars, List.map_append, List.map_cons]
      have hp1 : List.map Prod.snd
          ((splitDepLe dep idx rest).1.map fun it => (Quant.exist, varOf it)) =
          (splitDepLe dep idx rest).1.map varOf := by simp
      rw [hp1]
      refine List.nodup_append.mpr ⟨hnd1, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, ih (idx + 1) _ hndP' hnd2 fun it hit hP => ?_⟩
        · have hmem_eq : List.map Prod.snd (interleavePrefix dep varOf (idx + 1) P (splitDepLe dep idx rest).2) =
              prefixVars (interleavePrefix dep varOf (idx + 1) P (splitDepLe dep idx rest).2) := rfl
          rw [hmem_eq, mem_prefixVars_interleavePrefix]
          rintro (hqP | hq2)
          · exact hqv hqP
          · obtain ⟨it, hit, hveq⟩ := List.mem_map.mp hq2
            have hit_rest : it ∈ rest := by
              rw [← splitDepLe_append dep idx rest]; exact List.mem_append_right _ hit
            exact hdisj it hit_rest (hveq ▸ List.mem_cons_self)
        · have hit_rest : it ∈ rest := by
            rw [← splitDepLe_append dep idx rest]; exact List.mem_append_right _ hit
          exact hdisj it hit_rest (List.mem_cons_of_mem _ hP)
      · intro a ha b hb heq
        subst heq
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
        have hit_rest : it ∈ rest := by
          rw [← splitDepLe_append dep idx rest]; exact List.mem_append_left _ hit
        rcases List.mem_cons.mp hb with hveq | hvtail
        · exact hdisj it hit_rest (hveq ▸ List.mem_cons_self)
        · change varOf it ∈ prefixVars (interleavePrefix dep varOf (idx + 1) P (splitDepLe dep idx rest).2) at hvtail
          rw [mem_prefixVars_interleavePrefix] at hvtail
          rcases hvtail with hP | h2
          · exact hdisj it hit_rest (List.mem_cons_of_mem _ hP)
          · exact hdisj12 (varOf it) (List.mem_map_of_mem hit) (varOf it) h2 rfl

private theorem quantOf_map_exist {ι : Type} {xs : List ι} {varOf : ι → Nat} {v : Nat}
    (hv : v ∈ xs.map varOf) : quantOf (xs.map fun it => (Quant.exist, varOf it)) v = some .exist := by
  induction xs with
  | nil => cases hv
  | cons x xs ih =>
      simp only [List.map_cons, List.mem_cons] at hv
      simp only [List.map_cons, quantOf]
      by_cases hvx : v = varOf x
      · simp [hvx]
      · simp only [hvx, ↓reduceIte]; exact ih (hv.resolve_left hvx)

/-- `quantOf` of an original variable is preserved under `interleavePrefix`. -/
theorem quantOf_interleavePrefix_orig {ι : Type} (dep : ι → Nat) (varOf : ι → Nat) :
    ∀ (idx : Nat) (P : Prefix) (rest : List ι) {v : Nat},
      (∀ it ∈ rest, varOf it ∉ prefixVars P) → v ∈ prefixVars P →
      quantOf (interleavePrefix dep varOf idx P rest) v = quantOf P v := by
  intro idx P
  induction P generalizing idx with
  | nil => intro _ _ _ hv; cases hv
  | cons qv P ih =>
      intro rest v hdisj hv
      rcases qv with ⟨q, w⟩
      dsimp only [interleavePrefix]
      have hnin1 : v ∉ prefixVars ((splitDepLe dep idx rest).1.map fun it => (Quant.exist, varOf it)) := by
        simp only [prefixVars, List.map_map, Function.comp_def, List.mem_map]
        rintro ⟨it, hit, rfl⟩
        have hit_rest : it ∈ rest := by
          rw [← splitDepLe_append dep idx rest]; exact List.mem_append_left _ hit
        exact hdisj it hit_rest hv
      rw [quantOf_append_right hnin1]
      simp only [quantOf]
      by_cases hvw : v = w
      · simp [hvw]
      · simp only [hvw, ↓reduceIte]
        refine ih (idx + 1) _ (fun it hit hP => ?_) ((List.mem_cons.mp hv).resolve_left hvw)
        have hit_rest : it ∈ rest := by
          rw [← splitDepLe_append dep idx rest]; exact List.mem_append_right _ hit
        exact hdisj it hit_rest (List.mem_cons_of_mem _ hP)

/-- Every interleaved item has existential quantifier in `interleavePrefix`. -/
theorem quantOf_interleavePrefix_item {ι : Type} (dep : ι → Nat) (varOf : ι → Nat) :
    ∀ (idx : Nat) (P : Prefix) (rest : List ι) {it : ι},
      (∀ j ∈ rest, varOf j ∉ prefixVars P) → it ∈ rest →
      quantOf (interleavePrefix dep varOf idx P rest) (varOf it) = some .exist := by
  intro idx P
  induction P generalizing idx with
  | nil => intro rest it _ hit; exact quantOf_map_exist (List.mem_map_of_mem hit)
  | cons qv P ih =>
      intro rest it hdisj hit
      rcases qv with ⟨q, w⟩
      dsimp only [interleavePrefix]
      have hsplit : it ∈ (splitDepLe dep idx rest).1 ∨ it ∈ (splitDepLe dep idx rest).2 := by
        rw [← List.mem_append, splitDepLe_append]; exact hit
      rcases hsplit with h1 | h2
      · have hmem1 : varOf it ∈
            prefixVars ((splitDepLe dep idx rest).1.map fun j => (Quant.exist, varOf j)) := by
          simp only [prefixVars, List.map_map, Function.comp_def]; exact List.mem_map_of_mem h1
        rw [quantOf_append_left hmem1]
        exact quantOf_map_exist (List.mem_map_of_mem h1)
      · have hne : varOf it ≠ w := fun h => hdisj it hit (h ▸ List.mem_cons_self)
        by_cases hm1 : varOf it ∈
            prefixVars ((splitDepLe dep idx rest).1.map fun j => (Quant.exist, varOf j))
        · rw [quantOf_append_left hm1]
          simp only [prefixVars, List.map_map, Function.comp_def] at hm1
          exact quantOf_map_exist hm1
        · rw [quantOf_append_right hm1]
          simp only [quantOf, hne, ↓reduceIte]
          refine ih (idx + 1) _ (fun j hj hP => ?_) h2
          have hj_rest : j ∈ rest := by
            rw [← splitDepLe_append dep idx rest]; exact List.mem_append_right _ hj
          exact hdisj j hj_rest (List.mem_cons_of_mem _ hP)

/-- An item of dependency depth `≤ idx + levelOf P v` precedes original variable `v`. -/
theorem levelOf_interleavePrefix_item_before_orig {ι : Type} (dep : ι → Nat) (varOf : ι → Nat) :
    ∀ (idx : Nat) (P : Prefix) (rest : List ι) {it : ι} {v : Nat},
      rest.Pairwise (fun a b => dep a ≤ dep b) →
      (∀ j ∈ rest, varOf j ∉ prefixVars P) →
      it ∈ rest → v ∈ prefixVars P → dep it ≤ idx + levelOf P v →
      levelOf (interleavePrefix dep varOf idx P rest) (varOf it) <
        levelOf (interleavePrefix dep varOf idx P rest) v := by
  intro idx P
  induction P generalizing idx with
  | nil => intro _ _ _ _ _ _ hv; cases hv
  | cons qv P ih =>
      intro rest it v hpw hdisj hit hv hdep
      rcases qv with ⟨q, w⟩
      dsimp only [interleavePrefix]
      let p1 := (splitDepLe dep idx rest).1.map fun j => (Quant.exist, varOf j)
      have hvp1 : v ∉ prefixVars p1 := by
        simp only [p1, prefixVars, List.map_map, Function.comp_def, List.mem_map]
        rintro ⟨j, hj, rfl⟩
        have hj_rest : j ∈ rest := by
          rw [← splitDepLe_append dep idx rest]; exact List.mem_append_left _ hj
        exact hdisj j hj_rest hv
      rw [levelOf_append_right hvp1]
      by_cases hip1 : varOf it ∈ prefixVars p1
      · rw [levelOf_append_left hip1]; have := levelOf_lt_length_iff_mem_vars.mpr hip1; omega
      · rw [levelOf_append_right hip1]
        have hit2 : it ∈ (splitDepLe dep idx rest).2 := by
          have : it ∈ (splitDepLe dep idx rest).1 ∨ it ∈ (splitDepLe dep idx rest).2 := by
            rw [← List.mem_append, splitDepLe_append]; exact hit
          refine this.resolve_left fun h => hip1 ?_
          simp only [p1, prefixVars, List.map_map, Function.comp_def]; exact List.mem_map_of_mem h
        have hgt := splitDepLe_snd_gt dep idx rest hpw hit2
        by_cases hvw : v = w
        · simp only [levelOf, hvw, ↓reduceIte] at hdep; omega
        · simp only [levelOf, hvw, ↓reduceIte] at hdep ⊢
          have hne_it : varOf it ≠ w := fun h => hdisj it hit (h ▸ List.mem_cons_self)
          simp only [hne_it, ↓reduceIte]
          have hih := ih (idx + 1) (splitDepLe dep idx rest).2 (splitDepLe_pairwise hpw)
            (fun j hj hP => by
              have hj_rest : j ∈ rest := by
                rw [← splitDepLe_append dep idx rest]; exact List.mem_append_right _ hj
              exact hdisj j hj_rest (List.mem_cons_of_mem _ hP))
            hit2 ((List.mem_cons.mp hv).resolve_left hvw) (by omega)
          omega

private theorem mem_map_eq_of_nodup {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {a b : α}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hnd, a, b, ha, hb, heq => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact False.elim (hnd.1 ⟨b, hb', heq.symm⟩)
      · exact False.elim (hnd.1 ⟨a, ha', heq⟩)
      · exact mem_map_eq_of_nodup hnd.2 ha' hb' heq

/-- An original variable `v` with `idx + levelOf P v < dep it` precedes `it` in `interleavePrefix`. -/
theorem levelOf_interleavePrefix_orig_before_item {ι : Type} (dep : ι → Nat) (varOf : ι → Nat) :
    ∀ (idx : Nat) (P : Prefix) (rest : List ι) {v : Nat} {it : ι},
      (rest.map varOf).Nodup →
      (∀ j ∈ rest, varOf j ∉ prefixVars P) →
      v ∈ prefixVars P → it ∈ rest → idx + levelOf P v < dep it →
      levelOf (interleavePrefix dep varOf idx P rest) v <
        levelOf (interleavePrefix dep varOf idx P rest) (varOf it) := by
  intro idx P
  induction P generalizing idx with
  | nil => intro _ _ _ _ _ hv; cases hv
  | cons qv P ih =>
      intro rest v it hndR hdisj hv hit hdep
      rcases qv with ⟨q, w⟩
      have hsplit : rest.map varOf =
          (splitDepLe dep idx rest).1.map varOf ++ (splitDepLe dep idx rest).2.map varOf := by
        rw [← List.map_append, splitDepLe_append]
      rw [hsplit] at hndR
      obtain ⟨_, hnd2, _⟩ := List.nodup_append.mp hndR
      dsimp only [interleavePrefix]
      let p1 := (splitDepLe dep idx rest).1.map fun j => (Quant.exist, varOf j)
      have hvp1 : v ∉ prefixVars p1 := by
        simp only [p1, prefixVars, List.map_map, Function.comp_def, List.mem_map]
        rintro ⟨j, hj, rfl⟩
        have hj_rest : j ∈ rest := by
          rw [← splitDepLe_append dep idx rest]; exact List.mem_append_left _ hj
        exact hdisj j hj_rest hv
      have hit1 : varOf it ∉ prefixVars p1 := by
        simp only [p1, prefixVars, List.map_map, Function.comp_def, List.mem_map]
        rintro ⟨j, hj, hj_eq⟩
        have hj_rest : j ∈ rest := by
          rw [← splitDepLe_append dep idx rest]; exact List.mem_append_left _ hj
        have hji : j = it := mem_map_eq_of_nodup (by simpa [hsplit] using hndR) hj_rest hit hj_eq
        subst hji
        have hle := splitDepLe_fst_le dep idx rest hj
        omega
      have hit2 : it ∈ (splitDepLe dep idx rest).2 := by
        have : it ∈ (splitDepLe dep idx rest).1 ∨ it ∈ (splitDepLe dep idx rest).2 := by
          rw [← List.mem_append, splitDepLe_append]; exact hit
        refine this.resolve_left fun h => hit1 ?_
        simp only [p1, prefixVars, List.map_map, Function.comp_def]; exact List.mem_map_of_mem h
      rw [levelOf_append_right hvp1, levelOf_append_right hit1]
      have hne_it : varOf it ≠ w := fun h => hdisj it hit (h ▸ List.mem_cons_self)
      by_cases hvw : v = w
      · simp only [levelOf, hvw, hne_it, ↓reduceIte]; omega
      · simp only [levelOf, hvw, hne_it, ↓reduceIte] at hdep ⊢
        have hih := ih (idx + 1) _ hnd2 (fun j hj hP => by
          have hj_rest : j ∈ rest := by
            rw [← splitDepLe_append dep idx rest]; exact List.mem_append_right _ hj
          exact hdisj j hj_rest (List.mem_cons_of_mem _ hP))
          ((List.mem_cons.mp hv).resolve_left hvw) hit2 (by omega)
        omega

/-- Relative ordering of original variables is preserved by `interleavePrefix`. -/
theorem levelOf_interleavePrefix_orig_orig {ι : Type} (dep : ι → Nat) (varOf : ι → Nat) :
    ∀ (idx : Nat) (P : Prefix) (rest : List ι) {u v : Nat},
      (∀ j ∈ rest, varOf j ∉ prefixVars P) →
      u ∈ prefixVars P → v ∈ prefixVars P → levelOf P u < levelOf P v →
      levelOf (interleavePrefix dep varOf idx P rest) u <
        levelOf (interleavePrefix dep varOf idx P rest) v := by
  intro idx P
  induction P generalizing idx with
  | nil => intro _ _ _ _ hu; cases hu
  | cons qv P ih =>
      intro rest u v hdisj hu hv hlt
      rcases qv with ⟨q, w⟩
      dsimp only [interleavePrefix]
      let p1 := (splitDepLe dep idx rest).1.map fun j => (Quant.exist, varOf j)
      have hup1 : u ∉ prefixVars p1 := by
        simp only [p1, prefixVars, List.map_map, Function.comp_def, List.mem_map]
        rintro ⟨j, hj, rfl⟩
        have hj_rest : j ∈ rest := by
          rw [← splitDepLe_append dep idx rest]; exact List.mem_append_left _ hj
        exact hdisj j hj_rest hu
      have hvp1 : v ∉ prefixVars p1 := by
        simp only [p1, prefixVars, List.map_map, Function.comp_def, List.mem_map]
        rintro ⟨j, hj, rfl⟩
        have hj_rest : j ∈ rest := by
          rw [← splitDepLe_append dep idx rest]; exact List.mem_append_left _ hj
        exact hdisj j hj_rest hv
      rw [levelOf_append_right hup1, levelOf_append_right hvp1]
      by_cases huw : u = w
      · have hvw : v ≠ w := fun heq => by simp only [levelOf, huw, heq, ↓reduceIte] at hlt; omega
        simp only [levelOf, huw, hvw, ↓reduceIte]; omega
      · have hvw : v ≠ w := fun heq => by simp only [levelOf, huw, heq, ↓reduceIte] at hlt; omega
        simp only [levelOf, huw, hvw, ↓reduceIte] at hlt ⊢
        have hih := ih (idx + 1) _ (fun j hj hP => by
          have hj_rest : j ∈ rest := by
            rw [← splitDepLe_append dep idx rest]; exact List.mem_append_right _ hj
          exact hdisj j hj_rest (List.mem_cons_of_mem _ hP))
          ((List.mem_cons.mp hu).resolve_left huw) ((List.mem_cons.mp hv).resolve_left hvw) (by omega)
        omega

private theorem levelOf_map_exist_eq_listIdx {ι : Type} [DecidableEq ι] (varOf : ι → Nat) :
    ∀ (xs : List ι) {it : ι},
      (xs.map varOf).Nodup → it ∈ xs →
      levelOf (xs.map fun j => (Quant.exist, varOf j)) (varOf it) = listIdx it xs := by
  intro xs it hnd hit
  induction xs with
  | nil => cases hit
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      simp only [List.map_cons, levelOf, listIdx]
      by_cases hix : it = x
      · subst hix; simp
      · have hne : varOf it ≠ varOf x := fun h =>
          hnd.1 ⟨it, (List.mem_cons.mp hit).resolve_left hix, h⟩
        simp only [hne, hix, ↓reduceIte, ih hnd.2 ((List.mem_cons.mp hit).resolve_left hix)]; omega

/-- Relative order of interleaved items in `rest` is preserved by `interleavePrefix`. -/
theorem levelOf_interleavePrefix_items {ι : Type} [DecidableEq ι]
    (dep : ι → Nat) (varOf : ι → Nat) :
    ∀ (idx : Nat) (P : Prefix) (rest : List ι) {it₁ it₂ : ι},
      (rest.map varOf).Nodup →
      (∀ j ∈ rest, varOf j ∉ prefixVars P) →
      it₁ ∈ rest → it₂ ∈ rest → listIdx it₁ rest < listIdx it₂ rest →
      levelOf (interleavePrefix dep varOf idx P rest) (varOf it₁) <
        levelOf (interleavePrefix dep varOf idx P rest) (varOf it₂) := by
  intro idx P
  induction P generalizing idx with
  | nil =>
      intro rest it₁ it₂ hnd _ h1 h2 hlt
      dsimp only [interleavePrefix]
      rw [levelOf_map_exist_eq_listIdx varOf rest hnd h1,
        levelOf_map_exist_eq_listIdx varOf rest hnd h2]
      exact hlt
  | cons qv P ih =>
      intro rest it₁ it₂ hndR hdisj h1 h2 hlt
      rcases qv with ⟨q, w⟩
      have hsplit : rest = (splitDepLe dep idx rest).1 ++ (splitDepLe dep idx rest).2 :=
        (splitDepLe_append dep idx rest).symm
      have hsplit_map : rest.map varOf =
          (splitDepLe dep idx rest).1.map varOf ++ (splitDepLe dep idx rest).2.map varOf := by
        conv_lhs => rw [hsplit]
        exact List.map_append
      rw [hsplit_map] at hndR
      obtain ⟨hnd1, hnd2, hdisj12⟩ := List.nodup_append.mp hndR
      have hnot1 : ∀ x ∈ (splitDepLe dep idx rest).2, varOf x ∉ (splitDepLe dep idx rest).1.map varOf :=
        fun x hx hm => hdisj12 (varOf x) hm (varOf x) (List.mem_map_of_mem (f := varOf) hx) rfl
      have hnot1_item : ∀ x ∈ (splitDepLe dep idx rest).2, x ∉ (splitDepLe dep idx rest).1 :=
        fun x hx hm => hnot1 x hx (List.mem_map_of_mem (f := varOf) hm)
      dsimp only [interleavePrefix]
      let p1 := (splitDepLe dep idx rest).1.map fun j => (Quant.exist, varOf j)
      have hp1v : prefixVars p1 = (splitDepLe dep idx rest).1.map varOf := by simp [p1, prefixVars]
      have hs1 : it₁ ∈ (splitDepLe dep idx rest).1 ∨ it₁ ∈ (splitDepLe dep idx rest).2 := by
        rw [← List.mem_append, ← hsplit]; exact h1
      have hs2 : it₂ ∈ (splitDepLe dep idx rest).1 ∨ it₂ ∈ (splitDepLe dep idx rest).2 := by
        rw [← List.mem_append, ← hsplit]; exact h2
      rcases hs1 with h1a | h1b <;> rcases hs2 with h2a | h2b
      · rw [levelOf_append_left (by rw [hp1v]; exact List.mem_map_of_mem h1a),
          levelOf_append_left (by rw [hp1v]; exact List.mem_map_of_mem h2a)]
        rw [levelOf_map_exist_eq_listIdx varOf _ hnd1 h1a,
          levelOf_map_exist_eq_listIdx varOf _ hnd1 h2a]
        rw [hsplit, listIdx_append_left h1a, listIdx_append_left h2a] at hlt
        exact hlt
      · rw [levelOf_append_left (by rw [hp1v]; exact List.mem_map_of_mem h1a),
          levelOf_append_right (by rw [hp1v]; exact hnot1 _ h2b)]
        have hlt1 : levelOf p1 (varOf it₁) < p1.length := levelOf_lt_length_iff_mem_vars.mpr
          (by rw [hp1v]; exact List.mem_map_of_mem h1a)
        dsimp only [p1] at hlt1; omega
      · exfalso
        rw [hsplit, listIdx_append_right (hnot1_item _ h1b), listIdx_append_left h2a] at hlt
        have := listIdx_lt_length h2a; omega
      · rw [levelOf_append_right (by rw [hp1v]; exact hnot1 _ h1b),
          levelOf_append_right (by rw [hp1v]; exact hnot1 _ h2b)]
        have hne1 : varOf it₁ ≠ w := fun h => hdisj it₁ h1 (h ▸ List.mem_cons_self)
        have hne2 : varOf it₂ ≠ w := fun h => hdisj it₂ h2 (h ▸ List.mem_cons_self)
        simp only [levelOf, hne1, hne2, ↓reduceIte]
        rw [hsplit, listIdx_append_right (hnot1_item _ h1b),
          listIdx_append_right (hnot1_item _ h2b)] at hlt
        have hih := ih (idx + 1) (splitDepLe dep idx rest).2 hnd2 (fun j hj hP => by
          have hj_rest : j ∈ rest := by rw [hsplit]; exact List.mem_append_right _ hj
          exact hdisj j hj_rest (List.mem_cons_of_mem _ hP)) h1b h2b (by omega)
        omega

/-- Map-injectivity preserves `Nodup`. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} :
    ∀ {xs : List α}, xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
      rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
      refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hnd' fun a ha b hb =>
        hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
      rintro hmem
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
      exact hx ((hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hyx) ▸ hy)

end PNP.QuantifiedRATProofSystemCore
