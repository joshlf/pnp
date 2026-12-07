import PNP.QBFProofComplexityCore
import PNP.QBFStrategyLowerBounds
import PNP.QBFStrategyAndSeparations

/-!
# Long-Distance Q-Resolution (`LD-Q-Res`) and Instantiation-Resolution Calculi (`IR-calc`, `IR(M)-calc`)

This module formalizes the three QBF resolution–expansion calculi completing the 6-system QBF
proof-complexity lattice:

1. **Long-Distance Q-Resolution (`LDQResProof`):** Extends `Q-Res` with merged universal literals
   `u^*` (`LDPol.star`), allowing existential resolution on pivot `piv` to merge complementary or
   merged universal occurrences right of `piv` (`levelOf P piv < levelOf P u`) into `u^*`, while
   strictly forbidding merging or combining `.star` on universal literals left of `piv`.
2. **Instantiation-Resolution (`IRCalcProof`):** Formalizes Beyersdorff–Chew–Janota's `IR-calc`
   over existential literals annotated by partial universal assignments (`x^τ`), with axiom
   instantiation, explicit substitution `inst`, and existential resolution.
3. **Instantiation-Resolution with Merge (`IRMCalcProof`):** Extends `IR-calc` with `.star`
   annotations and the `merge` rule (`b^μ, b^σ → b^ξ`).

We establish round-by-round winning strategy extraction, unconditional soundness, polynomial-size
Boolean circuit strategy extraction on `∃ X ∀ z ∃ T` prefixes, and all five polynomial
`p`-simulations (`Q-Res ≤_p LD-Q-Res`, `∀Exp+Res ≤_p IR-calc`, `Q-Res ≤_p IR-calc`,
`IR-calc ≤_p IR(M)-calc`, and `LD-Q-Res ≤_p IR(M)-calc`).
-/

namespace PNP.LongDistanceQResCore

open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations

/-! ## Section 1: Long-Distance Q-Resolution (`LD-Q-Res`) -/

/-- Polarity of a literal in Long-Distance Q-Resolution: positive, negative, or merged (`*`). -/
inductive LDPol where
  | pos : LDPol
  | neg : LDPol
  | star : LDPol
  deriving DecidableEq, Repr

/-- Literal in a Long-Distance Q-Resolution clause. -/
structure LDLit where
  -- Underlying variable index from the QBF prefix.
  var : Nat
  -- Literal polarity (`.pos`, `.neg`, or merged `.star`).
  pol : LDPol
  deriving DecidableEq, Repr

/-- A Long-Distance Q-Resolution clause is a list of `LDLit` literals. -/
abbrev LDClause := List LDLit

/-- Convert a Boolean `QLit` into an `LDLit` (`.pos` or `.neg`). -/
def ldLitFromQLit (l : QLit) : LDLit :=
  ⟨l.var, if l.sign then .pos else .neg⟩

/-- Convert a `QClause` into an `LDClause` by lifting each literal. -/
def ldClauseFromQClause (c : QClause) : LDClause :=
  c.map ldLitFromQLit

/-- Combine two `LDPol` values for the same variable during clause merging: identical non-star
polarities stay unchanged, whereas differing polarities or any `.star` produce `.star`. -/
def mergeLDPol : LDPol → LDPol → LDPol
  | .pos, .pos => .pos
  | .neg, .neg => .neg
  | _, _ => .star

/-- Insert or merge a single literal `l` into an accumulator `LDClause`, keeping at most one
occurrence per variable when starting from a variable-unique list. -/
def mergeLitInto (acc : LDClause) (l : LDLit) : LDClause :=
  match acc with
  | [] => [l]
  | h :: t =>
      if h.var == l.var then ⟨h.var, mergeLDPol h.pol l.pol⟩ :: t
      else h :: mergeLitInto t l

/-- Normalize an `LDClause` by folding literals with `mergeLitInto`, coalescing matching
variables and merging differing universal polarities into `.star`. -/
def normLDClause (c : LDClause) : LDClause :=
  c.foldl mergeLitInto []

/-- Merge the non-pivot literals of `cL` and `cR` upon resolving on `piv`. -/
def ldMergeClauses (cL cR : LDClause) (piv : Nat) : LDClause :=
  normLDClause (cL.filter (fun l => l.var != piv) ++ cR.filter (fun l => l.var != piv))

/-- Check that every existential literal in `c` has non-star polarity and no existential variable
occurs with both `.pos` and `.neg`. -/
def ldExistWellFormed (P : Prefix) (c : LDClause) : Bool :=
  c.all fun l =>
    if isExistVar P l.var then
      l.pol != .star &&
      c.all fun l' => l'.var != l.var || l'.pol == l.pol
    else true

/-- Check the Long-Distance Q-Resolution side conditions for resolving `cL` and `cR` on existential
variable `piv`: no existential `.star`/tautology across parents, and every universal variable `u`
appearing in both `cL` and `cR` with `levelOf P u < levelOf P piv` has identical non-star polarity
in both parents. -/
def ldResolveCompat (P : Prefix) (piv : Nat) (cL cR : LDClause) : Bool :=
  cL.all (fun l =>
    cR.all fun l' =>
      if l.var != l'.var then true
      else if l.var == piv then true
      else if isExistVar P l.var then
        l.pol != .star && l'.pol != .star && l.pol == l'.pol
      else if levelOf P l.var < levelOf P piv then
        l.pol != .star && l'.pol != .star && l.pol == l'.pol
      else true) &&
  ldExistWellFormed P cL && ldExistWellFormed P cR

/-- Derivation steps in Long-Distance Q-Resolution (`LD-Q-Res`). -/
inductive LDStep where
  -- Introduce a non-tautological matrix clause lifted to normalized `LDClause`.
  | axiomClause (c : QClause) : LDStep
  -- Universal reduction of variable `u` (`.pos`, `.neg`, or `.star`) from step `idx`.
  | univRed (u : Nat) (idx : Nat) (c : LDClause) : LDStep
  -- Long-distance existential resolution on existential pivot `piv` from `iL` and `iR`.
  | ldResolve (piv : Nat) (iL iR : Nat) (c : LDClause) : LDStep
  deriving DecidableEq, Repr

/-- Extract the derived `LDClause` of an `LDStep`. -/
def LDStep.clause : LDStep → LDClause
  | .axiomClause c => normLDClause (ldClauseFromQClause c)
  | .univRed _ _ c => c
  | .ldResolve _ _ _ c => c

/-- Literal cost of an `LDStep` (accounting for axiom width and derived clause width). -/
def LDStep.litCost : LDStep → Nat
  | .axiomClause c => c.length + 1
  | .univRed _ _ c => c.length + 1
  | .ldResolve _ _ _ c => c.length + 1

/-- Local step validity predicate for `LD-Q-Res`. -/
def LDStep.isValid (Φ : PCNF) (prev : List LDClause) : LDStep → Bool
  | .axiomClause c =>
      decide (c ∈ Φ.matrix) && isNonTaut c
  | .univRed u idx c =>
      match prev[idx]? with
      | none => false
      | some c₀ =>
          isUnivVar Φ.qprefix u &&
          c₀.all (fun l =>
            !isExistVar Φ.qprefix l.var ||
            decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)) &&
          decide (c = c₀.filter (fun l => l.var != u))
  | .ldResolve piv iL iR c =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          isExistVar Φ.qprefix piv &&
          decide (⟨piv, .pos⟩ ∈ cL) &&
          decide (⟨piv, .neg⟩ ∈ cR) &&
          cL.all (fun l => l.var != piv || l.pol == .pos) &&
          cR.all (fun l => l.var != piv || l.pol == .neg) &&
          ldResolveCompat Φ.qprefix piv cL cR &&
          decide (c = ldMergeClauses cL cR piv)
      | _, _ => false

/-- Validate a sequence of `LDStep`s sequentially against `Φ` starting from `prev`. -/
def ldStepsValid (Φ : PCNF) : List LDClause → List LDStep → Bool
  | _, [] => true
  | prev, s :: rest => s.isValid Φ prev && ldStepsValid Φ (prev ++ [s.clause]) rest

/-- A Long-Distance Q-Resolution (`LD-Q-Res`) refutation of a `PCNF` `Φ`. -/
structure LDQResProof (Φ : PCNF) where
  -- Ordered list of derivation steps.
  steps : List LDStep
  -- The derivation contains at least one step.
  nonempty : steps ≠ []
  -- Every step is locally valid given all preceding steps.
  valid : ldStepsValid Φ [] steps = true
  -- The final derived clause is empty (`[]`).
  concludes_empty : (steps.getLast nonempty).clause = []

/-- Proof size (number of derivation steps) of an `LDQResProof`. -/
def LDQResProof.size {Φ : PCNF} (π : LDQResProof Φ) : Nat :=
  π.steps.length

/-- Every `LDQResProof` has size at least `1`. -/
theorem LDQResProof.one_le_size {Φ : PCNF} (π : LDQResProof Φ) : 1 ≤ π.size :=
  List.length_pos_of_ne_nil π.nonempty

/-- Total literal cost of an `LDQResProof`. -/
def LDQResProof.litSize {Φ : PCNF} (π : LDQResProof Φ) : Nat :=
  π.steps.foldl (fun acc s => acc + s.litCost) 0

/-! ### `Q-Res ≤_p LD-Q-Res` Simulation -/

/-- Structural helpers for `normLDClause` and `mergeLitInto`. -/
theorem mem_mergeLitInto_vars {acc : LDClause} {l : LDLit} {v : Nat} :
    (∃ l' ∈ mergeLitInto acc l, l'.var = v) ↔
    (∃ l' ∈ acc, l'.var = v) ∨ l.var = v := by
  induction acc with
  | nil => simp [mergeLitInto]
  | cons h t ih =>
      dsimp only [mergeLitInto]
      by_cases hveq : h.var = l.var
      · simp only [beq_iff_eq.mpr hveq, ↓reduceIte, List.mem_cons]
        constructor
        · rintro ⟨l', hmem, hlv⟩
          rcases hmem with rfl | hmem
          · exact Or.inl ⟨h, Or.inl rfl, hlv⟩
          · exact Or.inl ⟨l', Or.inr hmem, hlv⟩
        · rintro (⟨x, hxmem, hxv⟩ | hlv)
          · rcases hxmem with rfl | hx
            · exact ⟨_, Or.inl rfl, hxv⟩
            · exact ⟨x, Or.inr hx, hxv⟩
          · exact ⟨_, Or.inl rfl, hveq.trans hlv⟩
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        constructor
        · rintro ⟨l', hmem, hlv⟩
          rcases hmem with rfl | hmem
          · exact Or.inl ⟨l', Or.inl rfl, hlv⟩
          · rcases ih.mp ⟨l', hmem, hlv⟩ with ⟨x, hx, hxv⟩ | hlv'
            · exact Or.inl ⟨x, Or.inr hx, hxv⟩
            · exact Or.inr hlv'
        · rintro (⟨x, hxmem, hxv⟩ | hlv)
          · rcases hxmem with rfl | hx
            · exact ⟨x, Or.inl rfl, hxv⟩
            · obtain ⟨l', hl', hlv⟩ := ih.mpr (Or.inl ⟨x, hx, hxv⟩)
              exact ⟨l', Or.inr hl', hlv⟩
          · obtain ⟨l', hl', hlv⟩ := ih.mpr (Or.inr hlv)
            exact ⟨l', Or.inr hl', hlv⟩

/-- If every pair of literals in `acc` with the same variable has the same non-star polarity,
and `l` has non-star polarity compatible with `acc`, then `mergeLitInto acc l` preserves literal
membership iff in `acc` or `= l`. -/
theorem mem_mergeLitInto_compat {acc : LDClause} {l : LDLit}
    (hl : l.pol ≠ .star)
    (hacc : ∀ x ∈ acc, x.pol ≠ .star ∧ (x.var = l.var → x.pol = l.pol)) :
    (∀ y ∈ mergeLitInto acc l, y ∈ acc ∨ y = l) ∧
    (∀ x ∈ acc, x ∈ mergeLitInto acc l) ∧
    l ∈ mergeLitInto acc l := by
  induction acc with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro y hy; simp [mergeLitInto] at hy; exact Or.inr hy
      · intro x hx; cases hx
      · simp [mergeLitInto]
  | cons h t ih =>
      have ht : ∀ x ∈ t, x.pol ≠ .star ∧ (x.var = l.var → x.pol = l.pol) :=
        fun x hx => hacc x (List.mem_cons_of_mem _ hx)
      obtain ⟨ih1, ih2, ih3⟩ := ih ht
      dsimp only [mergeLitInto]
      by_cases hveq : h.var = l.var
      · have hpol : h.pol = l.pol := (hacc h List.mem_cons_self).2 hveq
        have hmerge : mergeLDPol h.pol l.pol = h.pol := by
          cases hp : h.pol with
          | pos => rw [← hpol, hp]; rfl
          | neg => rw [← hpol, hp]; rfl
          | star => exact False.elim ((hacc h List.mem_cons_self).1 hp)
        simp only [beq_iff_eq.mpr hveq, ↓reduceIte, hmerge]
        have heq : (⟨h.var, h.pol⟩ : LDLit) = h := by cases h; rfl
        have heql : (⟨h.var, h.pol⟩ : LDLit) = l := by
          cases h; cases l; dsimp at hveq hpol; subst hveq hpol; rfl
        rw [heq]
        refine ⟨?_, ?_, ?_⟩
        · intro y hy; exact Or.inl hy
        · intro x hx; exact hx
        · rw [← heq, heql]; exact List.mem_cons_self
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inl List.mem_cons_self
          · rcases ih1 y hy' with hy'' | rfl
            · exact Or.inl (List.mem_cons_of_mem _ hy'')
            · exact Or.inr rfl
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih2 x hx')
        · exact List.mem_cons_of_mem _ ih3

/-- General membership characterization for `c.foldl mergeLitInto acc` when `c ++ acc` has
no `.star` literals and no complementary polarities on the same variable. -/
theorem mem_foldl_mergeLitInto_compat (c acc : LDClause)
    (hc : ∀ x ∈ c, x.pol ≠ .star)
    (hacc : ∀ x ∈ acc, x.pol ≠ .star)
    (hcompat : ∀ x ∈ c ++ acc, ∀ y ∈ c ++ acc, x.var = y.var → x.pol = y.pol) :
    ∀ y, y ∈ c.foldl mergeLitInto acc ↔ y ∈ c ∨ y ∈ acc := by
  induction c generalizing acc with
  | nil => intro y; simp
  | cons a cs ih =>
      have ha_ns : a.pol ≠ .star := hc a List.mem_cons_self
      have hacc_c : ∀ x ∈ acc, x.pol ≠ .star ∧ (x.var = a.var → x.pol = a.pol) := by
        intro x hx
        refine ⟨hacc x hx, fun hxv => hcompat x (by simp [hx]) a (by simp) hxv⟩
      obtain ⟨m1, m2, m3⟩ := mem_mergeLitInto_compat ha_ns hacc_c
      have hm_ns : ∀ x ∈ mergeLitInto acc a, x.pol ≠ .star := by
        intro x hx
        rcases m1 x hx with hx' | rfl
        · exact hacc x hx'
        · exact ha_ns
      have hm_compat : ∀ x ∈ cs ++ mergeLitInto acc a, ∀ y ∈ cs ++ mergeLitInto acc a,
          x.var = y.var → x.pol = y.pol := by
        intro x hx y hy hxy
        have hsub : ∀ z ∈ cs ++ mergeLitInto acc a, z ∈ (a :: cs) ++ acc := by
          intro z hz
          rcases List.mem_append.mp hz with hz' | hz'
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ hz')
          · rcases m1 z hz' with hz'' | rfl
            · exact List.mem_append_right _ hz''
            · exact List.mem_append_left _ List.mem_cons_self
        exact hcompat x (hsub x hx) y (hsub y hy) hxy
      have ih' := ih (mergeLitInto acc a)
        (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hm_ns hm_compat
      intro y
      dsimp only [List.foldl]
      rw [ih']
      constructor
      · rintro (hy | hy)
        · exact Or.inl (List.mem_cons_of_mem _ hy)
        · rcases m1 y hy with hy' | rfl
          · exact Or.inr hy'
          · exact Or.inl List.mem_cons_self
      · rintro (hy | hy)
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inr m3
          · exact Or.inl hy'
        · exact Or.inr (m2 y hy)

/-- `ldLitFromQLit` never produces `.star` polarity. -/
theorem ldLitFromQLit_ne_star (l : QLit) : (ldLitFromQLit l).pol ≠ .star := by
  dsimp [ldLitFromQLit]; split <;> decide

/-- `ldLitFromQLit` is injective. -/
theorem ldLitFromQLit_inj {l₁ l₂ : QLit} (h : ldLitFromQLit l₁ = ldLitFromQLit l₂) :
    l₁ = l₂ := by
  cases l₁ with | mk v₁ s₁ => cases l₂ with | mk v₂ s₂ =>
  dsimp [ldLitFromQLit] at h
  have hv : v₁ = v₂ := congrArg LDLit.var h
  have hp := congrArg LDLit.pol h
  subst hv
  cases s₁ <;> cases s₂ <;> simp_all

/-- Two literals in a non-tautological `QClause` sharing the same variable must share the same
sign. -/
theorem eq_sign_of_nonTaut {c : QClause} (hnt : isNonTaut c = true) {q₁ q₂ : QLit}
    (h₁ : q₁ ∈ c) (h₂ : q₂ ∈ c) (hv : q₁.var = q₂.var) : q₁.sign = q₂.sign := by
  by_cases hs : q₁.sign = q₂.sign
  · exact hs
  · exfalso
    cases q₁ with | mk v₁ s₁ => cases q₂ with | mk v₂ s₂ =>
    dsimp at hv hs
    subst hv
    have hs2 : s₂ = !s₁ := by cases s₁ <;> cases s₂ <;> simp_all
    subst hs2
    exact nonTaut_no_complementary hnt h₁ h₂

/-- Any `LDClause` whose literals belong to `ldClauseFromQClause c` with `isNonTaut c` satisfies
`ldExistWellFormed`. -/
theorem ldExistWellFormed_of_nonTaut (P : Prefix) {cLD : LDClause} {cQ : QClause}
    (hnt : isNonTaut cQ = true) (hsub : ∀ l ∈ cLD, l ∈ ldClauseFromQClause cQ) :
    ldExistWellFormed P cLD = true := by
  rw [ldExistWellFormed, List.all_eq_true]
  intro l hl
  split
  · rcases List.mem_map.mp (hsub l hl) with ⟨q₁, hq₁, rfl⟩
    have hns : (ldLitFromQLit q₁).pol != .star := bne_iff_ne.mpr (ldLitFromQLit_ne_star q₁)
    rw [Bool.and_eq_true]
    refine ⟨hns, List.all_eq_true.mpr fun l' hl' => ?_⟩
    by_cases hveq : l'.var = (ldLitFromQLit q₁).var
    · rcases List.mem_map.mp (hsub l' hl') with ⟨q₂, hq₂, rfl⟩
      have hs := eq_sign_of_nonTaut hnt hq₂ hq₁ hveq
      simp [ldLitFromQLit, hs]
    · simp [bne_iff_ne.mpr hveq]
  · rfl

/-- Non-tautological `QClause`s lift to compatible `LDClause`s with exact membership under
`normLDClause`. -/
theorem mem_normLDClause_of_nonTaut {c : QClause} (hnt : isNonTaut c = true) (l : LDLit) :
    l ∈ normLDClause (ldClauseFromQClause c) ↔ l ∈ ldClauseFromQClause c := by
  have hc_ns : ∀ x ∈ ldClauseFromQClause c, x.pol ≠ .star := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
    exact ldLitFromQLit_ne_star q
  have hcompat : ∀ x ∈ ldClauseFromQClause c ++ [], ∀ y ∈ ldClauseFromQClause c ++ [],
      x.var = y.var → x.pol = y.pol := by
    intro x hx y hy hxy
    rw [List.append_nil] at hx hy
    rcases List.mem_map.mp hx with ⟨q₁, hq₁, rfl⟩
    rcases List.mem_map.mp hy with ⟨q₂, hq₂, rfl⟩
    simp [ldLitFromQLit, eq_sign_of_nonTaut hnt hq₁ hq₂ hxy]
  have hm := mem_foldl_mergeLitInto_compat (ldClauseFromQClause c) []
    hc_ns (fun _ h => by cases h) hcompat l
  simpa [normLDClause] using hm

/-- Translate a single `QBFResStep` into an `LDStep` relative to prior `LDClause`s `prevLD`. -/
def translateQResStep (prevLD : List LDClause) : QBFResStep → LDStep
  | .axiomClause c => .axiomClause c
  | .univRed u idx _ =>
      match prevLD[idx]? with
      | some c₀ => .univRed u idx (c₀.filter (fun l => l.var != u))
      | none => .univRed u idx []
  | .resolve piv iL iR _ =>
      match prevLD[iL]?, prevLD[iR]? with
      | some cL, some cR => .ldResolve piv iL iR (ldMergeClauses cL cR piv)
      | _, _ => .ldResolve piv iL iR []

/-- Translate a sequence of `QBFResStep`s into matching `LDStep`s accumulating normalized
`LDClause`s in `prevLD`. -/
def translateQResSteps : List LDClause → List QBFResStep → List LDStep
  | _, [] => []
  | prevLD, s :: rest =>
      let s' := translateQResStep prevLD s
      s' :: translateQResSteps (prevLD ++ [s'.clause]) rest

/-- Length preservation for `translateQResSteps`. -/
@[simp] theorem translateQResSteps_length (prevLD : List LDClause) (steps : List QBFResStep) :
    (translateQResSteps prevLD steps).length = steps.length := by
  induction steps generalizing prevLD with
  | nil => rfl
  | cons s rest ih => simp [translateQResSteps, ih]

/-- Nonemptiness preservation for `translateQResSteps`. -/
theorem translateQResSteps_ne_nil (prevLD : List LDClause) {steps : List QBFResStep}
    (hne : steps ≠ []) : translateQResSteps prevLD steps ≠ [] := by
  cases steps with
  | nil => contradiction
  | cons s rest => simp [translateQResSteps]

/-- Single-step correctness for `translateQResStep`. -/
theorem translateQResStep_spec (Φ : PCNF) (prevQ : List QClause) (prevLD : List LDClause)
    (s : QBFResStep) (hlen : prevLD.length = prevQ.length)
    (hprev : ∀ (i : Nat) (hi : i < prevQ.length),
      isNonTaut (prevQ[i]) = true ∧
      ∀ l : LDLit, l ∈ prevLD[i]'(hlen ▸ hi) ↔ l ∈ ldClauseFromQClause (prevQ[i]))
    (hs_val : s.isValid false Φ prevQ = true) :
    let s' := translateQResStep prevLD s
    s'.isValid Φ prevLD = true ∧
    isNonTaut s.clause = true ∧
    (∀ l : LDLit, l ∈ s'.clause ↔ l ∈ ldClauseFromQClause s.clause) := by
  cases s with
  | axiomClause c =>
      simp only [QBFResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
      obtain ⟨hmem, hnt⟩ := hs_val
      refine ⟨?_, hnt, fun l => mem_normLDClause_of_nonTaut hnt l⟩
      simp [translateQResStep, LDStep.isValid, hmem, hnt]
  | univRed u idx c =>
      dsimp only [QBFResStep.isValid] at hs_val
      cases hq : prevQ[idx]? with
      | none => simp [hq] at hs_val
      | some c₀Q =>
          have hidxQ : idx < prevQ.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq
            cases hq
          have hc₀Q_eq : prevQ[idx] = c₀Q := by
            rw [List.getElem?_eq_getElem hidxQ] at hq
            exact Option.some.inj hq
          have hidxLD : idx < prevLD.length := hlen ▸ hidxQ
          simp only [hq, Bool.and_eq_true] at hs_val
          obtain ⟨⟨⟨⟨hu, hlev⟩, hsub1⟩, hsub2⟩, hnt⟩ := hs_val
          have ⟨hnt₀, hmem₀⟩ := hprev idx hidxQ
          rw [hc₀Q_eq] at hmem₀
          have hlevLD : prevLD[idx].all (fun l =>
              !isExistVar Φ.qprefix l.var ||
              decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)) = true := by
            rw [List.all_eq_true]
            intro l hl
            rcases List.mem_map.mp ((hmem₀ l).mp hl) with ⟨ql, hql, rfl⟩
            have hlevq := (List.all_eq_true.mp hlev) ql hql
            dsimp only [ldLitFromQLit, isExistVar]
            exact hlevq
          have huLD : isUnivVar Φ.qprefix u = true := by
            simpa [isUnivVar] using hu
          have hmem_res : ∀ l : LDLit,
              l ∈ prevLD[idx].filter (fun l => l.var != u) ↔ l ∈ ldClauseFromQClause c := by
            intro l
            rw [List.mem_filter, hmem₀]
            constructor
            · rintro ⟨hl, hne⟩
              rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
              have hqlc := (List.all_eq_true.mp hsub1) ql hql
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hqlc
              rcases hqlc with hvu | hqc
              · exact False.elim ((bne_iff_ne.mp hne) hvu)
              · exact List.mem_map.mpr ⟨ql, hqc, rfl⟩
            · intro hl
              rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
              have hqc₀ := (List.all_eq_true.mp hsub2) ql hql
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hqc₀
              exact ⟨List.mem_map.mpr ⟨ql, hqc₀.1, rfl⟩, bne_iff_ne.mpr hqc₀.2⟩
          refine ⟨?_, hnt, ?_⟩
          · simp [translateQResStep, LDStep.isValid, List.getElem?_eq_getElem hidxLD, huLD, hlevLD]
          · simpa [translateQResStep, LDStep.clause, QBFResStep.clause,
              List.getElem?_eq_getElem hidxLD] using hmem_res
  | resolve piv iL iR c =>
      dsimp only [QBFResStep.isValid] at hs_val
      cases hqL : prevQ[iL]? with
      | none => simp [hqL] at hs_val
      | some cLQ =>
          cases hqR : prevQ[iR]? with
          | none => simp [hqL, hqR] at hs_val
          | some cRQ =>
              have hiLQ : iL < prevQ.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hqL
                cases hqL
              have hiRQ : iR < prevQ.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hqR
                cases hqR
              have hcLQ_eq : prevQ[iL] = cLQ := by
                rw [List.getElem?_eq_getElem hiLQ] at hqL
                exact Option.some.inj hqL
              have hcRQ_eq : prevQ[iR] = cRQ := by
                rw [List.getElem?_eq_getElem hiRQ] at hqR
                exact Option.some.inj hqR
              have hiLLD : iL < prevLD.length := hlen ▸ hiLQ
              have hiRLD : iR < prevLD.length := hlen ▸ hiRQ
              simp only [hqL, hqR, Bool.and_eq_true, decide_eq_true_eq] at hs_val
              obtain ⟨⟨⟨⟨⟨⟨hpiv, hpL⟩, hpR⟩, hsubL⟩, hsubR⟩, hsubC⟩, hnt⟩ := hs_val
              have ⟨hntL, hmemL⟩ := hprev iL hiLQ
              have ⟨hntR, hmemR⟩ := hprev iR hiRQ
              rw [hcLQ_eq] at hntL hmemL
              rw [hcRQ_eq] at hntR hmemR
              have hpivE : isExistVar Φ.qprefix piv = true := by
                simpa [isExistVar] using hpiv
              have hposL : (⟨piv, .pos⟩ : LDLit) ∈ prevLD[iL] := by
                rw [hmemL]; exact List.mem_map.mpr ⟨⟨piv, true⟩, hpL, rfl⟩
              have hnegR : (⟨piv, .neg⟩ : LDLit) ∈ prevLD[iR] := by
                rw [hmemR]; exact List.mem_map.mpr ⟨⟨piv, false⟩, hpR, rfl⟩
              have hL_piv : prevLD[iL].all (fun l => l.var != piv || l.pol == .pos) = true := by
                rw [List.all_eq_true]
                intro l hl
                rcases List.mem_map.mp ((hmemL l).mp hl) with ⟨ql, hql, rfl⟩
                by_cases hv : ql.var = piv
                · have hsign : ql.sign = true :=
                    eq_sign_of_nonTaut hntL hql hpL hv
                  simp [ldLitFromQLit, hsign]
                · simp [ldLitFromQLit, bne_iff_ne.mpr hv]
              have hR_piv : prevLD[iR].all (fun l => l.var != piv || l.pol == .neg) = true := by
                rw [List.all_eq_true]
                intro l hl
                rcases List.mem_map.mp ((hmemR l).mp hl) with ⟨ql, hql, rfl⟩
                by_cases hv : ql.var = piv
                · have hsign : ql.sign = false :=
                    eq_sign_of_nonTaut hntR hql hpR hv
                  simp [ldLitFromQLit, hsign]
                · simp [ldLitFromQLit, bne_iff_ne.mpr hv]
              let combined :=
                prevLD[iL].filter (fun l => l.var != piv) ++
                prevLD[iR].filter (fun l => l.var != piv)
              have hcomb_mem : ∀ l : LDLit,
                  l ∈ combined ↔ l ∈ ldClauseFromQClause c := by
                intro l
                simp only [combined, List.mem_append, List.mem_filter, hmemL, hmemR]
                constructor
                · rintro (⟨hl, hne⟩ | ⟨hl, hne⟩)
                  · rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                    have hqc := (List.all_eq_true.mp hsubL) ql hql
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hqc
                    rcases hqc with rfl | hmemc
                    · exact False.elim ((bne_iff_ne.mp hne) rfl)
                    · exact List.mem_map.mpr ⟨ql, hmemc, rfl⟩
                  · rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                    have hqc := (List.all_eq_true.mp hsubR) ql hql
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hqc
                    rcases hqc with rfl | hmemc
                    · exact False.elim ((bne_iff_ne.mp hne) rfl)
                    · exact List.mem_map.mpr ⟨ql, hmemc, rfl⟩
                · intro hl
                  rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                  have hqLR := (List.all_eq_true.mp hsubC) ql hql
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hqLR
                  rcases hqLR with ⟨hqlL, hqne⟩ | ⟨hqlR, hqne⟩
                  · have hvne : ql.var ≠ piv := by
                      intro hveq
                      have hsign := eq_sign_of_nonTaut hntL hqlL hpL hveq
                      exact hqne (by cases ql; simp_all)
                    exact Or.inl ⟨List.mem_map.mpr ⟨ql, hqlL, rfl⟩, bne_iff_ne.mpr hvne⟩
                  · have hvne : ql.var ≠ piv := by
                      intro hveq
                      have hsign := eq_sign_of_nonTaut hntR hqlR hpR hveq
                      exact hqne (by cases ql; simp_all)
                    exact Or.inr ⟨List.mem_map.mpr ⟨ql, hqlR, rfl⟩, bne_iff_ne.mpr hvne⟩
              have hcomb_ns : ∀ x ∈ combined, x.pol ≠ .star := by
                intro x hx
                rcases List.mem_map.mp ((hcomb_mem x).mp hx) with ⟨ql, _, rfl⟩
                exact ldLitFromQLit_ne_star ql
              have hcomb_compat : ∀ x ∈ combined ++ [], ∀ y ∈ combined ++ [],
                  x.var = y.var → x.pol = y.pol := by
                intro x hx y hy hxy
                rw [List.append_nil] at hx hy
                rcases List.mem_map.mp ((hcomb_mem x).mp hx) with ⟨q₁, hq₁, rfl⟩
                rcases List.mem_map.mp ((hcomb_mem y).mp hy) with ⟨q₂, hq₂, rfl⟩
                simp [ldLitFromQLit, eq_sign_of_nonTaut hnt hq₁ hq₂ hxy]
              have hwfL := ldExistWellFormed_of_nonTaut Φ.qprefix hntL (fun l hl => (hmemL l).mp hl)
              have hwfR := ldExistWellFormed_of_nonTaut Φ.qprefix hntR (fun l hl => (hmemR l).mp hl)
              have hcompatLR : ldResolveCompat Φ.qprefix piv prevLD[iL] prevLD[iR] = true := by
                rw [ldResolveCompat, Bool.and_eq_true, Bool.and_eq_true]
                refine ⟨⟨?_, hwfL⟩, hwfR⟩
                rw [List.all_eq_true]; intro l hl
                rw [List.all_eq_true]; intro l' hl'
                by_cases hveq : l.var = l'.var
                · by_cases hvp : l.var = piv
                  · have hvp' : l'.var = piv := hveq.symm.trans hvp
                    simp only [hveq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hvp',
                      beq_self_eq_true]
                  · have hl_c : l ∈ combined :=
                      List.mem_append_left _ (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hvp⟩)
                    have hl'_c : l' ∈ combined :=
                      List.mem_append_right _ (List.mem_filter.mpr
                        ⟨hl', bne_iff_ne.mpr (fun h => hvp (hveq.trans h))⟩)
                    have hns1 := bne_iff_ne.mpr (hcomb_ns l hl_c)
                    have hns2 := bne_iff_ne.mpr (hcomb_ns l' hl'_c)
                    have hpeq := beq_iff_eq.mpr (hcomb_compat l (by simp [hl_c]) l' (by simp [hl'_c]) hveq)
                    simp only [hveq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                      beq_false_of_ne (hveq ▸ hvp)]
                    split
                    · simp [hns1, hns2, hpeq]
                    · split
                      · simp [hns1, hns2, hpeq]
                      · rfl
                · simp [bne_iff_ne.mpr hveq]
              have hnorm_mem : ∀ l : LDLit,
                  l ∈ ldMergeClauses prevLD[iL] prevLD[iR] piv ↔ l ∈ ldClauseFromQClause c := by
                intro l
                dsimp only [ldMergeClauses, normLDClause]
                rw [mem_foldl_mergeLitInto_compat combined [] hcomb_ns (fun _ h => by cases h)
                  hcomb_compat l]
                simp [hcomb_mem]
              refine ⟨?_, hnt, ?_⟩
              · simp [translateQResStep, LDStep.isValid, List.getElem?_eq_getElem hiLLD,
                  List.getElem?_eq_getElem hiRLD, hpivE, hposL, hnegR, hL_piv, hR_piv, hcompatLR]
              · simpa [translateQResStep, LDStep.clause, QBFResStep.clause,
                  List.getElem?_eq_getElem hiLLD, List.getElem?_eq_getElem hiRLD] using hnorm_mem

/-- Membership preservation and validity invariant for `translateQResSteps`. -/
theorem translateQResSteps_spec (Φ : PCNF) (prevQ : List QClause) (prevLD : List LDClause)
    (steps : List QBFResStep)
    (hlen : prevLD.length = prevQ.length)
    (hprev : ∀ (i : Nat) (hi : i < prevQ.length),
      isNonTaut (prevQ[i]) = true ∧
      ∀ l : LDLit, l ∈ prevLD[i]'(hlen ▸ hi) ↔ l ∈ ldClauseFromQClause (prevQ[i]))
    (hvalid : qbfStepsValid false Φ prevQ steps = true) :
    ldStepsValid Φ prevLD (translateQResSteps prevLD steps) = true ∧
    (∀ hneQ : steps ≠ [],
      ∀ l : LDLit,
        l ∈ ((translateQResSteps prevLD steps).getLast (translateQResSteps_ne_nil prevLD hneQ)).clause ↔
        l ∈ ldClauseFromQClause (steps.getLast hneQ).clause) := by
  induction steps generalizing prevQ prevLD with
  | nil =>
      refine ⟨rfl, fun hne => False.elim (hne rfl)⟩
  | cons s rest ih =>
      simp only [qbfStepsValid, Bool.and_eq_true] at hvalid
      obtain ⟨hs_val, hrest_val⟩ := hvalid
      have hstep := translateQResStep_spec Φ prevQ prevLD s hlen hprev hs_val
      let s' := translateQResStep prevLD s
      let prevQ' := prevQ ++ [s.clause]
      let prevLD' := prevLD ++ [s'.clause]
      have hlen' : prevLD'.length = prevQ'.length := by simp [prevLD', prevQ', hlen]
      have hprev' : ∀ (i : Nat) (hi : i < prevQ'.length),
          isNonTaut (prevQ'[i]) = true ∧
          ∀ l : LDLit, l ∈ prevLD'[i]'(hlen' ▸ hi) ↔ l ∈ ldClauseFromQClause (prevQ'[i]) := by
        intro i hi
        by_cases hilt : i < prevQ.length
        · have hiLD : i < prevLD.length := hlen ▸ hilt
          simp only [prevQ', prevLD', List.getElem_append_left hilt, List.getElem_append_left hiLD]
          exact hprev i hilt
        · have hieq : i = prevQ.length := by
            simp only [prevQ', List.length_append, List.length_singleton] at hi
            omega
          subst hieq
          have hiLD_eq : prevQ.length = prevLD.length := hlen.symm
          simp only [prevQ', prevLD', List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_singleton]
          have hgoal_right : prevLD'[prevQ.length]'(hlen' ▸ hi) = s'.clause := by
            simp [prevLD', hiLD_eq]
          rw [hgoal_right]
          exact ⟨hstep.2.1, hstep.2.2⟩
      obtain ⟨ih_val, ih_last⟩ := ih prevQ' prevLD' hlen' hprev' hrest_val
      refine ⟨?_, ?_⟩
      · simp only [translateQResSteps, ldStepsValid, Bool.and_eq_true]
        exact ⟨hstep.1, ih_val⟩
      · intro hne l
        cases rest with
        | nil =>
            simp only [translateQResSteps, List.getLast_singleton]
            exact hstep.2.2 l
        | cons s₂ ss =>
            have hne1 : translateQResSteps prevLD (s :: s₂ :: ss) ≠ [] :=
              translateQResSteps_ne_nil prevLD (List.cons_ne_nil _ _)
            have hne2 : translateQResSteps prevLD' (s₂ :: ss) ≠ [] :=
              translateQResSteps_ne_nil prevLD' (List.cons_ne_nil _ _)
            have hgl : (translateQResSteps prevLD (s :: s₂ :: ss)).getLast hne1 =
                (translateQResSteps prevLD' (s₂ :: ss)).getLast hne2 := by
              change (s' :: translateQResSteps prevLD' (s₂ :: ss)).getLast _ = _
              exact List.getLast_cons hne2
            rw [hgl, List.getLast_cons (List.cons_ne_nil _ _)]
            exact ih_last (List.cons_ne_nil _ _) l

/-- **Simulation Theorem (`Q-Res ≤_p LD-Q-Res`):** Every `QResProof Φ` compiles cleanly in
linear time and identical step count to an `LDQResProof Φ` with `(qResToLDQRes π).size = π.size`. -/
def qResToLDQRes {Φ : PCNF} (π : QResProof Φ) : LDQResProof Φ :=
  have hspec :=
    translateQResSteps_spec Φ [] [] π.steps rfl (fun i hi => by simp at hi) π.valid
  { steps := translateQResSteps [] π.steps
    nonempty := translateQResSteps_ne_nil [] π.nonempty
    valid := hspec.1
    concludes_empty := by
      have hm := hspec.2 π.nonempty
      cases heq : ((translateQResSteps [] π.steps).getLast (translateQResSteps_ne_nil [] π.nonempty)).clause with
      | nil => rfl
      | cons l ls =>
          exfalso
          have hin : l ∈ ldClauseFromQClause (π.steps.getLast π.nonempty).clause :=
            (hm l).mp (by rw [heq]; exact List.mem_cons_self)
          rw [π.last_nil] at hin
          cases hin }

/-- Exact step-count preservation for `qResToLDQRes`. -/
theorem ldQRes_p_simulates_qRes {Φ : PCNF} (π : QResProof Φ) :
    ∃ π' : LDQResProof Φ, π'.size = π.size :=
  ⟨qResToLDQRes π, translateQResSteps_length [] π.steps⟩

/-! ### `LD-Q-Res` Strategy Extraction and Unconditional Soundness -/

/-- Polarity weakening relation on `LDLit`: `ldLitSub l₁ l₂` holds when both reference the same
variable and either agree on polarity or `l₂` is `.star`. -/
def ldLitSub (l₁ l₂ : LDLit) : Prop :=
  l₁.var = l₂.var ∧ (l₁.pol = l₂.pol ∨ l₂.pol = .star)

/-- Reflexivity of `ldLitSub`. -/
theorem ldLitSub_refl (l : LDLit) : ldLitSub l l :=
  ⟨rfl, Or.inl rfl⟩

/-- Transitivity of `ldLitSub`. -/
theorem ldLitSub_trans {l₁ l₂ l₃ : LDLit} (h₁ : ldLitSub l₁ l₂) (h₂ : ldLitSub l₂ l₃) :
    ldLitSub l₁ l₃ := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  rcases h₂.2 with h23 | hstar
  · rcases h₁.2 with h12 | h2star
    · exact Or.inl (h12.trans h23)
    · rw [← h23]; exact Or.inr h2star
  · exact Or.inr hstar

/-- Any member of `mergeLitInto acc l` was either already in `acc`, equals `l`, or resulted
from merging some `a ∈ acc` with `l` on the same variable. -/
theorem mem_mergeLitInto_cases {acc : LDClause} {l x : LDLit}
    (hx : x ∈ mergeLitInto acc l) :
    x ∈ acc ∨ x = l ∨ (∃ a ∈ acc, a.var = l.var ∧ x = ⟨a.var, mergeLDPol a.pol l.pol⟩) := by
  induction acc with
  | nil =>
      simp only [mergeLitInto, List.mem_singleton] at hx
      exact Or.inr (Or.inl hx)
  | cons h t ih =>
      dsimp only [mergeLitInto] at hx
      by_cases hveq : h.var = l.var
      · simp only [beq_iff_eq.mpr hveq, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact Or.inr (Or.inr ⟨h, List.mem_cons_self, hveq, rfl⟩)
        · exact Or.inl (List.mem_cons_of_mem _ hxt)
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact Or.inl List.mem_cons_self
        · rcases ih hxt with hxt' | rfl | ⟨a, ha, hav, hxa⟩
          · exact Or.inl (List.mem_cons_of_mem _ hxt')
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨a, List.mem_cons_of_mem _ ha, hav, hxa⟩)

/-- Every literal already in `acc` is approximated (`ldLitSub`) in `mergeLitInto acc l`. -/
theorem mem_mergeLitInto_acc_sub (acc : LDClause) (l : LDLit) {a : LDLit} (ha : a ∈ acc) :
    ∃ y ∈ mergeLitInto acc l, ldLitSub a y := by
  induction acc with
  | nil => cases ha
  | cons h t ih =>
      dsimp only [mergeLitInto]
      by_cases hveq : h.var = l.var
      · simp only [beq_iff_eq.mpr hveq, ↓reduceIte]
        rcases List.mem_cons.mp ha with rfl | hat
        · refine ⟨⟨a.var, mergeLDPol a.pol l.pol⟩, List.mem_cons_self, rfl, ?_⟩
          cases a.pol <;> cases l.pol <;> simp [mergeLDPol]
        · exact ⟨a, List.mem_cons_of_mem _ hat, ldLitSub_refl a⟩
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp ha with rfl | hat
        · exact ⟨a, List.mem_cons_self, ldLitSub_refl a⟩
        · obtain ⟨y, hy, hay⟩ := ih hat
          exact ⟨y, List.mem_cons_of_mem _ hy, hay⟩

/-- The newly inserted literal `l` is approximated (`ldLitSub`) in `mergeLitInto acc l`. -/
theorem mem_mergeLitInto_self_sub (acc : LDClause) (l : LDLit) :
    ∃ y ∈ mergeLitInto acc l, ldLitSub l y := by
  induction acc with
  | nil => exact ⟨l, by simp [mergeLitInto], ldLitSub_refl l⟩
  | cons h t ih =>
      dsimp only [mergeLitInto]
      by_cases hveq : h.var = l.var
      · simp only [beq_iff_eq.mpr hveq, ↓reduceIte]
        refine ⟨⟨h.var, mergeLDPol h.pol l.pol⟩, List.mem_cons_self, hveq.symm, ?_⟩
        cases h.pol <;> cases l.pol <;> simp [mergeLDPol]
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨y, hy, hly⟩ := ih
        exact ⟨y, List.mem_cons_of_mem _ hy, hly⟩

/-- `mergeLitInto` preserves `Nodup` on the underlying variable list. -/
theorem mergeLitInto_vars_nodup {acc : LDClause} {l : LDLit}
    (hnd : (acc.map LDLit.var).Nodup) :
    ((mergeLitInto acc l).map LDLit.var).Nodup := by
  induction acc with
  | nil => simp [mergeLitInto]
  | cons h t ih =>
      obtain ⟨hnotin, htnd⟩ := List.nodup_cons.mp hnd
      dsimp only [mergeLitInto]
      by_cases hveq : h.var = l.var
      · simp only [beq_iff_eq.mpr hveq, ↓reduceIte, List.map_cons]
        exact List.nodup_cons.mpr ⟨hnotin, htnd⟩
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, ih htnd⟩
        intro hin
        rcases List.mem_map.mp hin with ⟨x, hx, hxv⟩
        rcases mem_mergeLitInto_cases hx with hxt | rfl | ⟨a, ha, _, hxa⟩
        · exact hnotin (List.mem_map.mpr ⟨x, hxt, hxv⟩)
        · exact hveq hxv.symm
        · subst hxa; exact hnotin (List.mem_map.mpr ⟨a, ha, hxv⟩)

/-- Folding `mergeLitInto` preserves variable `Nodup`, approximates every input literal,
traces every non-star output literal back to an identical input literal, and traces any `.star`
output literal back to either an input `.star` or two differing polarities on that variable. -/
theorem foldl_mergeLitInto_spec (c acc : LDClause) (hnd : (acc.map LDLit.var).Nodup) :
    ((c.foldl mergeLitInto acc).map LDLit.var).Nodup ∧
    (∀ a ∈ c ++ acc, ∃ y ∈ c.foldl mergeLitInto acc, ldLitSub a y) ∧
    (∀ x ∈ c.foldl mergeLitInto acc,
      (∃ a ∈ c ++ acc, a.var = x.var) ∧
      (x.pol ≠ .star → ∃ a ∈ c ++ acc, a = x) ∧
      (x.pol = .star →
        (∃ a ∈ c ++ acc, a.var = x.var ∧ a.pol = .star) ∨
        (∃ a ∈ c ++ acc, ∃ b ∈ c ++ acc, a.var = x.var ∧ b.var = x.var ∧ a.pol ≠ b.pol))) := by
  induction c generalizing acc with
  | nil =>
      refine ⟨hnd, fun a ha => ⟨a, by simpa using ha, ldLitSub_refl a⟩, fun x hx => ?_⟩
      simp only [List.foldl_nil, List.nil_append] at hx ⊢
      exact ⟨⟨x, hx, rfl⟩, fun _ => ⟨x, hx, rfl⟩, fun hstar => Or.inl ⟨x, hx, rfl, hstar⟩⟩
  | cons hd tl ih =>
      have hnd1 := mergeLitInto_vars_nodup (l := hd) hnd
      obtain ⟨ih_nd, ih_sub, ih_elim⟩ := ih (mergeLitInto acc hd) hnd1
      have hm_sub : ∀ a ∈ (hd :: tl) ++ acc, ∃ z ∈ tl ++ mergeLitInto acc hd, ldLitSub a z := by
        intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases List.mem_cons.mp ha1 with rfl | hatl
          · obtain ⟨y, hy, hay⟩ := mem_mergeLitInto_self_sub acc a
            exact ⟨y, List.mem_append_right _ hy, hay⟩
          · exact ⟨a, List.mem_append_left _ hatl, ldLitSub_refl a⟩
        · obtain ⟨y, hy, hay⟩ := mem_mergeLitInto_acc_sub acc hd ha2
          exact ⟨y, List.mem_append_right _ hy, hay⟩
      refine ⟨ih_nd, ?_, ?_⟩
      · intro a ha
        obtain ⟨z, hz, haz⟩ := hm_sub a ha
        obtain ⟨y, hy, hzy⟩ := ih_sub z hz
        exact ⟨y, hy, ldLitSub_trans haz hzy⟩
      · intro x hx
        obtain ⟨⟨a, ha, hax⟩, hns_fn, hstar_fn⟩ := ih_elim x hx
        have hlift : ∀ z ∈ tl ++ mergeLitInto acc hd,
            (∃ b ∈ (hd :: tl) ++ acc, b.var = z.var) ∧
            (z.pol ≠ .star → ∃ b ∈ (hd :: tl) ++ acc, b = z) ∧
            (z.pol = .star →
              (∃ b ∈ (hd :: tl) ++ acc, b.var = z.var ∧ b.pol = .star) ∨
              (∃ b₁ ∈ (hd :: tl) ++ acc, ∃ b₂ ∈ (hd :: tl) ++ acc,
                b₁.var = z.var ∧ b₂.var = z.var ∧ b₁.pol ≠ b₂.pol)) := by
          intro z hz
          rcases List.mem_append.mp hz with hztl | hzacc
          · refine ⟨⟨z, List.mem_append_left _ (List.mem_cons_of_mem _ hztl), rfl⟩,
              fun _ => ⟨z, List.mem_append_left _ (List.mem_cons_of_mem _ hztl), rfl⟩, ?_⟩
            intro hzst
            exact Or.inl ⟨z, List.mem_append_left _ (List.mem_cons_of_mem _ hztl), rfl, hzst⟩
          · rcases mem_mergeLitInto_cases hzacc with hz_in | rfl | ⟨a₀, ha₀, hav, hza₀⟩
            · refine ⟨⟨z, List.mem_append_right _ hz_in, rfl⟩,
                fun _ => ⟨z, List.mem_append_right _ hz_in, rfl⟩, ?_⟩
              intro hzst
              exact Or.inl ⟨z, List.mem_append_right _ hz_in, rfl, hzst⟩
            · refine ⟨⟨z, List.mem_append_left _ List.mem_cons_self, rfl⟩,
                fun _ => ⟨z, List.mem_append_left _ List.mem_cons_self, rfl⟩, ?_⟩
              intro hzst
              exact Or.inl ⟨z, List.mem_append_left _ List.mem_cons_self, rfl, hzst⟩
            · refine ⟨⟨a₀, List.mem_append_right _ ha₀, hza₀ ▸ rfl⟩, ?_, ?_⟩
              · intro hzns
                rw [hza₀]
                dsimp
                have hpol : mergeLDPol a₀.pol hd.pol = a₀.pol := by
                  rw [hza₀] at hzns
                  cases hp1 : a₀.pol <;> cases hp2 : hd.pol <;>
                    simp [hp1, hp2, mergeLDPol] at hzns ⊢
                simp only [hpol]
                exact ⟨a₀, List.mem_append_right (hd :: tl) ha₀, by cases a₀; rfl⟩
              · intro hzst
                rw [hza₀] at hzst
                dsimp at hzst
                cases hp1 : a₀.pol <;> cases hp2 : hd.pol <;>
                  simp [hp1, hp2, mergeLDPol] at hzst
                · exact Or.inr ⟨a₀, List.mem_append_right _ ha₀,
                    hd, List.mem_append_left _ List.mem_cons_self,
                    by rw [hza₀], by rw [hza₀, hav], by rw [hp1, hp2]; decide⟩
                · exact Or.inl ⟨hd, List.mem_append_left _ List.mem_cons_self,
                    by rw [hza₀, hav], hp2⟩
                · exact Or.inr ⟨a₀, List.mem_append_right _ ha₀,
                    hd, List.mem_append_left _ List.mem_cons_self,
                    by rw [hza₀], by rw [hza₀, hav], by rw [hp1, hp2]; decide⟩
                · exact Or.inl ⟨hd, List.mem_append_left _ List.mem_cons_self,
                    by rw [hza₀, hav], hp2⟩
                · exact Or.inl ⟨a₀, List.mem_append_right _ ha₀, by rw [hza₀], hp1⟩
                · exact Or.inl ⟨a₀, List.mem_append_right _ ha₀, by rw [hza₀], hp1⟩
                · exact Or.inl ⟨a₀, List.mem_append_right _ ha₀, by rw [hza₀], hp1⟩
        refine ⟨?_, ?_, fun hxst => ?_⟩
        · obtain ⟨b, hb, hbv⟩ := (hlift a ha).1
          exact ⟨b, hb, hbv.trans hax⟩
        · intro hxns
          obtain ⟨a₀, ha₀, ha₀_eq⟩ := hns_fn hxns
          subst ha₀_eq
          exact (hlift a₀ ha₀).2.1 hxns
        · rcases hstar_fn hxst with ⟨a₁, ha₁, ha₁v, ha₁st⟩ | ⟨a₁, ha₁, a₂, ha₂, hv₁, hv₂, hne⟩
          · rcases (hlift a₁ ha₁).2.2 ha₁st with ⟨b, hb, hbv, hbst⟩ | ⟨b₁, hb₁, b₂, hb₂, h₁, h₂, hbne⟩
            · exact Or.inl ⟨b, hb, hbv.trans ha₁v, hbst⟩
            · exact Or.inr ⟨b₁, hb₁, b₂, hb₂, h₁.trans ha₁v, h₂.trans ha₁v, hbne⟩
          · by_cases ha₁st : a₁.pol = .star
            · rcases (hlift a₁ ha₁).2.2 ha₁st with ⟨b, hb, hbv, hbst⟩ | ⟨b₁, hb₁, b₂, hb₂, h₁, h₂, hbne⟩
              · exact Or.inl ⟨b, hb, hbv.trans hv₁, hbst⟩
              · exact Or.inr ⟨b₁, hb₁, b₂, hb₂, h₁.trans hv₁, h₂.trans hv₁, hbne⟩
            · by_cases ha₂st : a₂.pol = .star
              · rcases (hlift a₂ ha₂).2.2 ha₂st with ⟨b, hb, hbv, hbst⟩ | ⟨b₁, hb₁, b₂, hb₂, h₁, h₂, hbne⟩
                · exact Or.inl ⟨b, hb, hbv.trans hv₂, hbst⟩
                · exact Or.inr ⟨b₁, hb₁, b₂, hb₂, h₁.trans hv₂, h₂.trans hv₂, hbne⟩
              · obtain ⟨b₁, hb₁, rfl⟩ := (hlift a₁ ha₁).2.1 ha₁st
                obtain ⟨b₂, hb₂, rfl⟩ := (hlift a₂ ha₂).2.1 ha₂st
                exact Or.inr ⟨b₁, hb₁, b₂, hb₂, hv₁, hv₂, hne⟩

/-- Convenience specialization of `foldl_mergeLitInto_spec` to `normLDClause`. -/
theorem normLDClause_spec (c : LDClause) :
    ((normLDClause c).map LDLit.var).Nodup ∧
    (∀ a ∈ c, ∃ y ∈ normLDClause c, ldLitSub a y) ∧
    (∀ x ∈ normLDClause c,
      (∃ a ∈ c, a.var = x.var) ∧
      (x.pol ≠ .star → ∃ a ∈ c, a = x) ∧
      (x.pol = .star →
        (∃ a ∈ c, a.var = x.var ∧ a.pol = .star) ∨
        (∃ a ∈ c, ∃ b ∈ c, a.var = x.var ∧ b.var = x.var ∧ a.pol ≠ b.pol))) := by
  simpa [normLDClause] using foldl_mergeLitInto_spec c [] List.nodup_nil

/-- Variable-`Nodup` implies unique lookup: two members of a variable-unique `LDClause` with
the same variable are equal. -/
theorem eq_of_mem_ld_nodup {c : LDClause} (hnd : (c.map LDLit.var).Nodup) {x y : LDLit}
    (hx : x ∈ c) (hy : y ∈ c) (hv : x.var = y.var) : x = y := by
  induction c with
  | nil => cases hx
  | cons h t ih =>
      obtain ⟨hnotin, htnd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hxt
      · rcases List.mem_cons.mp hy with rfl | hyt
        · rfl
        · exfalso; exact hnotin (List.mem_map.mpr ⟨y, hyt, hv.symm⟩)
      · rcases List.mem_cons.mp hy with rfl | hyt
        · exfalso; exact hnotin (List.mem_map.mpr ⟨x, hxt, hv⟩)
        · exact ih htnd hxt hyt

/-- Monotonicity of `normLDClause` with respect to `ldLitSub` approximation. -/
theorem normLDClause_mono {c₁ c₂ : LDClause} (hsub : ∀ x ∈ c₁, ∃ y ∈ c₂, ldLitSub x y) :
    ∀ z ∈ normLDClause c₁, ∃ w ∈ normLDClause c₂, ldLitSub z w := by
  intro z hz
  obtain ⟨⟨a, ha, hav⟩, hns, hst⟩ := (normLDClause_spec c₁).2.2 z hz
  by_cases hzst : z.pol = .star
  · rcases hst hzst with ⟨a₀, ha₀, hav₀, hast⟩ | ⟨a₁, ha₁, a₂, ha₂, hv₁, hv₂, hne⟩
    · obtain ⟨y, hy, hay⟩ := hsub a₀ ha₀
      obtain ⟨w, hw, hyw⟩ := (normLDClause_spec c₂).2.1 y hy
      have hsub_star : ldLitSub z w := by
        have hy_st : y.pol = .star := by
          rcases hay.2 with h1 | h2
          · rw [← h1, hast]
          · exact h2
        have hw_st : w.pol = .star := by
          rcases hyw.2 with h1 | h2
          · rw [← h1, hy_st]
          · exact h2
        exact ⟨hav₀.symm.trans (hay.1.trans hyw.1), Or.inr hw_st⟩
      exact ⟨w, hw, hsub_star⟩
    · obtain ⟨y₁, hy₁, hay₁⟩ := hsub a₁ ha₁
      obtain ⟨y₂, hy₂, hay₂⟩ := hsub a₂ ha₂
      obtain ⟨w₁, hw₁, hyw₁⟩ := (normLDClause_spec c₂).2.1 y₁ hy₁
      obtain ⟨w₂, hw₂, hyw₂⟩ := (normLDClause_spec c₂).2.1 y₂ hy₂
      have hvw : w₁.var = w₂.var := by
        calc w₁.var = y₁.var := hyw₁.1.symm
          _ = a₁.var := hay₁.1.symm
          _ = z.var := hv₁
          _ = a₂.var := hv₂.symm
          _ = y₂.var := hay₂.1
          _ = w₂.var := hyw₂.1
      have hw_eq : w₁ = w₂ := eq_of_mem_ld_nodup (normLDClause_spec c₂).1 hw₁ hw₂ hvw
      subst hw_eq
      have hw_st : w₁.pol = .star := by
        have hsub1 := ldLitSub_trans hay₁ hyw₁
        have hsub2 := ldLitSub_trans hay₂ hyw₂
        rcases hsub1.2 with hp1 | hp1
        · rcases hsub2.2 with hp2 | hp2
          · exfalso; exact hne (hp1.trans hp2.symm)
          · exact hp2
        · exact hp1
      exact ⟨w₁, hw₁, hv₁.symm.trans (hay₁.1.trans hyw₁.1), Or.inr hw_st⟩
  · obtain ⟨a₀, ha₀, rfl⟩ := hns hzst
    obtain ⟨y, hy, hay⟩ := hsub a₀ ha₀
    obtain ⟨w, hw, hyw⟩ := (normLDClause_spec c₂).2.1 y hy
    exact ⟨w, hw, ldLitSub_trans hay hyw⟩

/-- Literal evaluation at a single Boolean variable assignment (`true`/`false`), treating `.star`
as satisfied (`true`). -/
def ldLitSat (b : Bool) (l : LDLit) : Bool :=
  match l.pol with
  | .pos => b
  | .neg => !b
  | .star => true

/-- Active state of a single derivation step during round-by-round restriction of an `LD-Q-Res`
proof: `core = none` records that the active clause was satisfied, `core = some d` holds the
active clause over remaining variables, and `lock` records whether a `.ldResolve` step has
permanently committed to its left (`some false`) or right (`some true`) parent. -/
structure LDStepState where
  -- Active restricted clause, or `none` once satisfied.
  core : Option LDClause
  -- Permanent branch commitment (`some false` = left, `some true` = right, `none` = active).
  lock : Option Bool
  deriving DecidableEq, Repr

/-- Initialize a single `LDStepState` at round `0` from previously initialized states `acc`. -/
def stepInitLDState (P : Prefix) (acc : List LDStepState) : LDStep → LDStepState
  | .axiomClause c =>
      ⟨some (normLDClause (ldClauseFromQClause c)), none⟩
  | .univRed u₀ idx _ =>
      let core :=
        match (acc[idx]?).bind LDStepState.core with
        | none => none
        | some d₀ =>
            some (d₀.filter fun l =>
              !(isUnivVar P l.var && decide (levelOf P u₀ ≤ levelOf P l.var)))
      ⟨core, none⟩
  | .ldResolve piv iL iR _ =>
      match (acc[iL]?).bind LDStepState.core, (acc[iR]?).bind LDStepState.core with
      | some dL, some dR =>
          if !(⟨piv, .pos⟩ ∈ dL) then ⟨some dL, some false⟩
          else if !(⟨piv, .neg⟩ ∈ dR) then ⟨some dR, some true⟩
          else ⟨some (ldMergeClauses dL dR piv), none⟩
      | some dL, none =>
          if !(⟨piv, .pos⟩ ∈ dL) then ⟨some dL, some false⟩ else ⟨none, none⟩
      | none, some dR =>
          if !(⟨piv, .neg⟩ ∈ dR) then ⟨some dR, some true⟩ else ⟨none, none⟩
      | none, none => ⟨none, none⟩

/-- Build the round-`0` list of `LDStepState`s across all steps of an `LD-Q-Res` proof. -/
def initLDState (P : Prefix) (steps : List LDStep) : List LDStepState :=
  steps.foldl (fun acc s => acc ++ [stepInitLDState P acc s]) []

/-- Update one step's `LDStepState` when restricting variable `v₀` to Boolean value `b`. -/
def stepRestrictLDState (P : Prefix) (v₀ : Nat) (b : Bool) (acc : List LDStepState)
    (s : LDStep) (prevSt : LDStepState) : LDStepState :=
  match s with
  | .axiomClause _ =>
      match prevSt.core with
      | none => ⟨none, none⟩
      | some dPrev =>
          if dPrev.any (fun l => decide (l.var = v₀) && ldLitSat b l) then ⟨none, none⟩
          else ⟨some (dPrev.filter (fun l => l.var != v₀)), none⟩
  | .univRed u₀ idx _ =>
      let core :=
        match (acc[idx]?).bind LDStepState.core with
        | none => none
        | some d₀ =>
            some (d₀.filter fun l =>
              !(isUnivVar P l.var && decide (levelOf P u₀ ≤ levelOf P l.var)))
      ⟨core, none⟩
  | .ldResolve piv iL iR _ =>
      match prevSt.core with
      | none => ⟨none, none⟩
      | some _ =>
          match prevSt.lock with
          | some dir =>
              let tgt := if dir then iR else iL
              match (acc[tgt]?).bind LDStepState.core with
              | none => ⟨none, none⟩
              | some d => ⟨some d, some dir⟩
          | none =>
              if piv = v₀ then
                let tgt := if b then iR else iL
                match (acc[tgt]?).bind LDStepState.core with
                | none => ⟨none, none⟩
                | some d => ⟨some d, some b⟩
              else
                match (acc[iL]?).bind LDStepState.core, (acc[iR]?).bind LDStepState.core with
                | some dL, some dR =>
                    if !(⟨piv, .pos⟩ ∈ dL) then ⟨some dL, some false⟩
                    else if !(⟨piv, .neg⟩ ∈ dR) then ⟨some dR, some true⟩
                    else ⟨some (ldMergeClauses dL dR piv), none⟩
                | some dL, none =>
                    if !(⟨piv, .pos⟩ ∈ dL) then ⟨some dL, some false⟩ else ⟨none, none⟩
                | none, some dR =>
                    if !(⟨piv, .neg⟩ ∈ dR) then ⟨some dR, some true⟩ else ⟨none, none⟩
                | none, none => ⟨none, none⟩

/-- Advance all step states across one round setting variable `v₀ := b`. -/
def restrictLDRound (P : Prefix) (v₀ : Nat) (b : Bool) (steps : List LDStep)
    (prev : List LDStepState) : List LDStepState :=
  (steps.zip prev).foldl (fun acc sp => acc ++ [stepRestrictLDState P v₀ b acc sp.1 sp.2]) []

/-- Causal decision rule for universal variable `u` in `LD-Q-Res` given the current prefix
state `st`: locate the first step with `core = some []`; if it is `.univRed u₀ idx _` with
`levelOf P u₀ ≤ levelOf P u`, falsify `u`'s literal in `st[idx]`. -/
def evalLDQResDecision (P : Prefix) (steps : List LDStep) (st : List LDStepState) (u : Nat) :
    Bool :=
  match (List.range steps.length).find? (fun k =>
      match st[k]? with
      | some sk => decide (sk.core = some [])
      | none => false) with
  | some k =>
      match steps[k]? with
      | some (.univRed u₀ idx _) =>
          if decide (levelOf P u₀ ≤ levelOf P u) then
            match (st[idx]?).bind LDStepState.core with
            | some d₀ => !decide (⟨u, .pos⟩ ∈ d₀)
            | none => false
          else false
      | _ => false
  | none => false

/-- Causal prefix runner evaluating `evalLDQResDecision` from outermost to innermost variable. -/
def runLDQResStrategyAux (PFull : Prefix) (steps : List LDStep) :
    Prefix → List LDStepState → Nat → QAssign → Bool
  | [], _, _, _ => false
  | (.exist, x) :: rest, st, targetU, e =>
      runLDQResStrategyAux PFull steps rest (restrictLDRound PFull x (e x) steps st) targetU e
  | (.univ, v) :: rest, st, targetU, e =>
      let b := evalLDQResDecision PFull steps st v
      if targetU = v then b
      else runLDQResStrategyAux PFull steps rest (restrictLDRound PFull v b steps st) targetU e

private theorem runLDQResStrategyAux_congr (PFull : Prefix) (steps : List LDStep)
    (P : Prefix) (hnd : (prefixVars P).Nodup)
    (st : List LDStepState) {targetU : Nat} (hu : quantOf P targetU = some .univ)
    {e₁ e₂ : QAssign} (he : AgreeBeforeExist P targetU e₁ e₂) :
    runLDQResStrategyAux PFull steps P st targetU e₁ =
      runLDQResStrategyAux PFull steps P st targetU e₂ := by
  induction P generalizing st with
  | nil => cases hu
  | cons hd rest ih =>
      obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨(_ | _), w⟩
      · have htu_ne : targetU ≠ w := fun heq => by
          subst heq; simp only [quantOf, ↓reduceIte] at hu; cases hu
        have hu_rest : quantOf rest targetU = some .univ := by
          simpa only [quantOf, htu_ne, ↓reduceIte] using hu
        have he_w : e₁ w = e₂ w := by
          apply he w (by simp only [quantOf, ↓reduceIte])
          simp only [levelOf, ↓reduceIte, htu_ne]
          omega
        dsimp only [runLDQResStrategyAux]
        rw [he_w]
        apply ih hrest_nd (restrictLDRound PFull w (e₂ w) steps st) hu_rest
        intro x hx hlt
        have hxw : x ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hx)
        apply he x (by simp only [quantOf, hxw, ↓reduceIte]; exact hx)
        simp only [levelOf, hxw, htu_ne, ↓reduceIte]
        omega
      · dsimp only [runLDQResStrategyAux]
        by_cases htu_eq : targetU = w
        · simp only [htu_eq, ↓reduceIte]
        · simp only [htu_eq, ↓reduceIte]
          have hu_rest : quantOf rest targetU = some .univ := by
            simpa only [quantOf, htu_eq, ↓reduceIte] using hu
          apply ih hrest_nd _ hu_rest
          intro x hx hlt
          have hxw : x ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hx)
          apply he x (by simp only [quantOf, hxw, ↓reduceIte]; exact hx)
          simp only [levelOf, hxw, htu_eq, ↓reduceIte]
          omega

/-- **Constructive `LD-Q-Res` Strategy Extractor:**
Extracts a causal `UnivStrategy Φ` directly from any `LDQResProof Φ`. -/
def extractLDQResStrategy {Φ : PCNF} (π : LDQResProof Φ) : UnivStrategy Φ where
  resp u e :=
    runLDQResStrategyAux Φ.qprefix π.steps Φ.qprefix (initLDState Φ.qprefix π.steps) u e
  respects_prefix _u hu _a₁ _a₂ he :=
    runLDQResStrategyAux_congr Φ.qprefix π.steps Φ.qprefix Φ.wf_prefix
      (initLDState Φ.qprefix π.steps) hu he

/-- An existential literal cannot match a `.star` literal under `ldLitSub` when the target
clause satisfies `ldExistWellFormed`. -/
theorem ldExist_no_star {P : Prefix} {c : LDClause} (hwf : ldExistWellFormed P c = true)
    {l : LDLit} (hl : l ∈ c) (hex : isExistVar P l.var = true) :
    l.pol ≠ .star := by
  have h1 := (List.all_eq_true.mp hwf) l hl
  simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h1
  exact h1.1

/-- In an existentially well-formed clause `c`, any two existential literals sharing a variable
must share the same polarity. -/
theorem ldExist_unique_pol {P : Prefix} {c : LDClause} (hwf : ldExistWellFormed P c = true)
    {l₁ l₂ : LDLit} (h₁ : l₁ ∈ c) (h₂ : l₂ ∈ c)
    (hex : isExistVar P l₁.var = true) (hv : l₁.var = l₂.var) :
    l₁.pol = l₂.pol := by
  have h1 := (List.all_eq_true.mp hwf) l₁ h₁
  simp only [hex, ↓reduceIte, Bool.and_eq_true] at h1
  have h2 := (List.all_eq_true.mp h1.2) l₂ h₂
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h2
  rcases h2 with hne | heq
  · exact False.elim (hne hv.symm)
  · exact heq.symm

/-- Every `LDStep` preserves variable `Nodup`, `ldExistWellFormed`, and prefix variable
containment. -/
theorem ldStep_preserves_wf {Φ : PCNF} {prev : List LDClause} {s : LDStep}
    (hprev : ∀ c ∈ prev, (c.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix c = true ∧
      ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix)
    (hval : s.isValid Φ prev = true) :
    (s.clause.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix s.clause = true ∧
      ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix := by
  cases s with
  | axiomClause c =>
      simp only [LDStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hmem, hnt⟩ := hval
      have hsub : ∀ l ∈ normLDClause (ldClauseFromQClause c), l ∈ ldClauseFromQClause c :=
        fun l hl => (mem_normLDClause_of_nonTaut hnt l).mp hl
      refine ⟨(normLDClause_spec _).1,
        ldExistWellFormed_of_nonTaut Φ.qprefix hnt hsub, fun l hl => ?_⟩
      rcases List.mem_map.mp (hsub l hl) with ⟨ql, hql, rfl⟩
      exact Φ.wf_matrix c hmem ql hql
  | univRed u idx c =>
      dsimp only [LDStep.isValid] at hval
      cases hget : prev[idx]? with
      | none => rw [hget] at hval; cases hval
      | some c₀ =>
          have hc₀_in : c₀ ∈ prev := List.mem_of_getElem? hget
          obtain ⟨hnd₀, hwf₀, hvars₀⟩ := hprev c₀ hc₀_in
          simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hval
          rcases hval with ⟨⟨_, _⟩, rfl⟩
          dsimp only [LDStep.clause]
          refine ⟨(List.Nodup.sublist (_root_.List.Sublist.map _ (List.filter_sublist)) hnd₀), ?_, ?_⟩
          · rw [ldExistWellFormed, List.all_eq_true]
            intro l hl
            have hl₀ := (List.mem_filter.mp hl).1
            split
            · next hex =>
              rw [Bool.and_eq_true]
              refine ⟨bne_iff_ne.mpr (ldExist_no_star hwf₀ hl₀ hex), List.all_eq_true.mpr fun l' hl' => ?_⟩
              by_cases hveq : l'.var = l.var
              · simp [ldExist_unique_pol hwf₀ hl₀ (List.mem_filter.mp hl').1 hex hveq.symm]
              · simp [bne_iff_ne.mpr hveq]
            · rfl
          · intro l hl
            exact hvars₀ l (List.mem_filter.mp hl).1
  | ldResolve piv iL iR c =>
      dsimp only [LDStep.isValid] at hval
      cases hL : prev[iL]? with
      | none => rw [hL] at hval; cases hval
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hval; cases hval
          | some cR =>
              obtain ⟨_, hwfL, hvarsL⟩ := hprev cL (List.mem_of_getElem? hL)
              obtain ⟨_, hwfR, hvarsR⟩ := hprev cR (List.mem_of_getElem? hR)
              simp only [hL, hR, Bool.and_eq_true, decide_eq_true_eq] at hval
              obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hcompat⟩, rfl⟩ := hval
              dsimp only [LDStep.clause, ldMergeClauses]
              refine ⟨(normLDClause_spec _).1, ?_, ?_⟩
              · rw [ldExistWellFormed, List.all_eq_true]
                intro l hl
                split
                · next hex =>
                  dsimp only [ldResolveCompat] at hcompat
                  rw [Bool.and_eq_true, Bool.and_eq_true] at hcompat
                  have hcompat_pair := hcompat.1.1
                  have hcompat' := hcompat_pair
                  have hns : l.pol ≠ .star := by
                    intro hst
                    rcases (normLDClause_spec _).2.2 l hl |>.2.2 hst with
                      ⟨a, ha, hav, hast⟩ | ⟨a, ha, b, hb, hav, hbv, hne⟩
                    · rcases List.mem_append.mp ha with haL | haR
                      · have haL' := List.mem_filter.mp haL
                        exact ldExist_no_star hwfL haL'.1 (hav ▸ hex) hast
                      · have haR' := List.mem_filter.mp haR
                        exact ldExist_no_star hwfR haR'.1 (hav ▸ hex) hast
                    · rcases List.mem_append.mp ha with haL | haR <;>
                        rcases List.mem_append.mp hb with hbL | hbR
                      · exact hne (ldExist_unique_pol hwfL
                          (List.mem_filter.mp haL).1 (List.mem_filter.mp hbL).1
                          (hav ▸ hex) (hav.trans hbv.symm))
                      · have haL' := List.mem_filter.mp haL
                        have hbR' := List.mem_filter.mp hbR
                        have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcompat' a haL'.1) b hbR'.1
                        have hveq : a.var = b.var := hav.trans hbv.symm
                        have hvp : b.var ≠ piv := fun h => (bne_iff_ne.mp haL'.2) (hveq.trans h)
                        have hex_b : isExistVar Φ.qprefix b.var = true := hveq ▸ hav ▸ hex
                        simp only [hveq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                          beq_false_of_ne hvp, hex_b, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
                        exact hne hcc.2
                      · have haR' := List.mem_filter.mp haR
                        have hbL' := List.mem_filter.mp hbL
                        have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcompat' b hbL'.1) a haR'.1
                        have hveq : b.var = a.var := hbv.trans hav.symm
                        have hvp : a.var ≠ piv := fun h => (bne_iff_ne.mp hbL'.2) (hveq.trans h)
                        have hex_a : isExistVar Φ.qprefix a.var = true := hveq ▸ hbv ▸ hex
                        simp only [hveq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                          beq_false_of_ne hvp, hex_a, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
                        exact hne hcc.2.symm
                      · exact hne (ldExist_unique_pol hwfR
                          (List.mem_filter.mp haR).1 (List.mem_filter.mp hbR).1
                          (hav ▸ hex) (hav.trans hbv.symm))
                  rw [Bool.and_eq_true]
                  refine ⟨bne_iff_ne.mpr hns, List.all_eq_true.mpr fun l' hl' => ?_⟩
                  by_cases hveq : l'.var = l.var
                  · have heq := eq_of_mem_ld_nodup (normLDClause_spec _).1 hl' hl hveq
                    simp [heq]
                  · simp [bne_iff_ne.mpr hveq]
                · rfl
              · intro l hl
                obtain ⟨a, ha, hav⟩ := ((normLDClause_spec _).2.2 l hl).1
                rcases List.mem_append.mp ha with haL | haR
                · exact hav ▸ hvarsL a (List.mem_filter.mp haL).1
                · exact hav ▸ hvarsR a (List.mem_filter.mp haR).1

/-- Helper lemma: `foldl` appending one element per step preserves earlier entries. -/
theorem foldl_append_getElem?_lt {α β : Type} (f : List α → β → α) (xs : List β) (acc : List α)
    {k : Nat} (hk : k < acc.length) :
    let res := xs.foldl (fun cs x => cs ++ [f cs x]) acc
    res[k]? = acc[k]? := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
      dsimp only [List.foldl_cons]
      have hk' : k < (acc ++ [f acc x]).length := by simp; omega
      rw [ih (acc ++ [f acc x]) hk', List.getElem?_append_left hk]

/-- Helper lemma: length of `foldl` appending one element per step. -/
theorem foldl_append_length {α β : Type} (f : List α → β → α) (xs : List β) (acc : List α) :
    (xs.foldl (fun cs x => cs ++ [f cs x]) acc).length = acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
      simp [List.foldl_cons, ih]; omega

/-- Length of `foldl` over zipped lists appending one element per pair. -/
theorem foldl_zip_append_length {α β γ : Type} (f : List α → β × γ → α)
    (xs : List (β × γ)) (acc : List α) :
    (xs.foldl (fun cs x => cs ++ [f cs x]) acc).length = acc.length + xs.length :=
  foldl_append_length f xs acc

/-- Level index formula for any variable at position `t` in a `Nodup` prefix. -/
theorem levelOf_getElem_eq {P : Prefix} (hnd : (prefixVars P).Nodup) {t : Nat} (ht : t < P.length) :
    levelOf P (P[t]'ht).2 = t := by
  induction P generalizing t with
  | nil => cases ht
  | cons hd tl ih =>
      obtain ⟨hnotin, htnd⟩ := List.nodup_cons.mp hnd
      cases t with
      | zero => simp [levelOf]
      | succ t' =>
          have ht' : t' < tl.length := Nat.lt_of_succ_lt_succ ht
          have hne : (tl[t']'ht').2 ≠ hd.2 := fun heq =>
            hnotin (heq ▸ List.mem_map.mpr ⟨tl[t'], List.getElem_mem ht', rfl⟩)
          dsimp only [List.getElem_cons_succ, levelOf]
          simp only [hne, ↓reduceIte, ih htnd ht']
          omega

/-- Indexed local validity extracted from `ldStepsValid Φ [] steps = true`. -/
theorem ldStepsValid_indexed {Φ : PCNF} {steps : List LDStep}
    (hv : ldStepsValid Φ [] steps = true) :
    ∀ (k : Nat) (hk : k < steps.length),
      (steps[k]'hk).isValid Φ ((steps.take k).map LDStep.clause) = true := by
  suffices hgen : ∀ (ss acc : List LDStep),
      ldStepsValid Φ (acc.map LDStep.clause) ss = true →
      ∀ (k : Nat) (hk : k < ss.length),
        (ss[k]'hk).isValid Φ (((acc ++ ss.take k)).map LDStep.clause) = true by
    intro k hk
    simpa using hgen steps [] hv k hk
  intro ss
  induction ss with
  | nil => intro acc _ k hk; cases hk
  | cons s rest ih =>
      intro acc hval k hk
      simp only [ldStepsValid, Bool.and_eq_true] at hval
      cases k with
      | zero => simpa using hval.1
      | succ k' =>
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          have h1 := ih (acc ++ [s]) (by simpa [List.map_append] using hval.2) k' hk'
          simpa [List.append_assoc] using h1

/-- Clause approximation relation: every literal of `d₁` is approximated (`ldLitSub`) by some
literal of `d₂`. -/
def ldClauseApprox (d₁ d₂ : LDClause) : Prop :=
  ∀ l ∈ d₁, ∃ l' ∈ d₂, ldLitSub l l'

/-- Transitivity of `ldClauseApprox`. -/
theorem ldClauseApprox_trans {d₁ d₂ d₃ : LDClause}
    (h12 : ldClauseApprox d₁ d₂) (h23 : ldClauseApprox d₂ d₃) :
    ldClauseApprox d₁ d₃ := fun l hl => by
  obtain ⟨l₂, hl₂, hsub12⟩ := h12 l hl
  obtain ⟨l₃, hl₃, hsub23⟩ := h23 l₂ hl₂
  exact ⟨l₃, hl₃, ldLitSub_trans hsub12 hsub23⟩

/-- Taking `p + 1` elements splits into `take p` followed by `[xs[p]]`. -/
theorem list_take_succ_append {α : Type*} (xs : List α) {p : Nat} (hp : p < xs.length) :
    xs.take (p + 1) = xs.take p ++ [xs[p]'hp] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp]; rfl

/-- Guard condition for restricting variable `v₀` to Boolean value `b`: no literal of `d` on
`v₀` is satisfied by `b`. -/
def noSatAt (v₀ : Nat) (b : Bool) (d : LDClause) : Prop :=
  ∀ l ∈ d, l.var = v₀ → ldLitSat b l = false

/-- Live-axiom invariant: whenever step `k` has `core.isSome = true`, some earlier or equal step
`j ≤ k` is an `.axiomClause` with `core.isSome = true`. -/
def ldStateHasLiveAxiom (steps : List LDStep) (st : List LDStepState) : Prop :=
  ∀ (k : Nat) (_hk : k < steps.length) (hsk : k < st.length),
    (st[k]'hsk).core.isSome = true →
    ∃ (j : Nat) (_hj : j ≤ k) (hj' : j < steps.length) (hj'' : j < st.length) (c : QClause),
      steps[j]'hj' = .axiomClause c ∧ (st[j]'hj'').core.isSome = true

/-- Complete state invariant for `LD-Q-Res` strategy extraction across prefix depth `t`. -/
def ldRoundInv (Φ : PCNF) (t : Nat) (a : QAssign) (steps : List LDStep)
    (st : List LDStepState) : Prop :=
  ∃ hlen : st.length = steps.length,
  ldStateHasLiveAxiom steps st ∧
  ∀ (k : Nat) (hk : k < steps.length),
    let cK := (steps[k]'hk).clause
    let sk := st[k]'(hlen ▸ hk)
    ((cK.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix cK = true ∧
      ∀ l ∈ cK, l.var ∈ prefixVars Φ.qprefix) ∧
    (∀ u₀ idx qc, steps[k]'hk = .univRed u₀ idx qc →
      ∃ hidx : idx < k, isUnivVar Φ.qprefix u₀ = true ∧
      (∀ l ∈ cK, isExistVar Φ.qprefix l.var = true →
        levelOf Φ.qprefix l.var < levelOf Φ.qprefix u₀) ∧
      (sk.core = ((st[idx]'(hlen ▸ Nat.lt_trans hidx hk)).core.map fun d₀ =>
        d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
          decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))))) ∧
    (∀ piv iL iR qc, steps[k]'hk = .ldResolve piv iL iR qc →
      ∃ hiL : iL < k, ∃ hiR : iR < k, isExistVar Φ.qprefix piv = true ∧
      (sk.core.isSome = true → sk.lock = none → t ≤ levelOf Φ.qprefix piv ∧
        ∃ dL dR, (st[iL]'(hlen ▸ Nat.lt_trans hiL hk)).core = some dL ∧
          (st[iR]'(hlen ▸ Nat.lt_trans hiR hk)).core = some dR ∧
          ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
          sk.core = some (ldMergeClauses dL dR piv)) ∧
      (sk.lock = some false → sk.core = (st[iL]'(hlen ▸ Nat.lt_trans hiL hk)).core) ∧
      (sk.lock = some true → sk.core = (st[iR]'(hlen ▸ Nat.lt_trans hiR hk)).core)) ∧
    (∀ dK, sk.core = some dK →
      (∀ l ∈ dK, t ≤ levelOf Φ.qprefix l.var) ∧
      ldClauseApprox dK cK ∧
      (∀ l ∈ dK, levelOf Φ.qprefix l.var = t → l.pol ≠ .star) ∧
      (dK.map LDLit.var).Nodup ∧
      (∀ l ∈ dK, isExistVar Φ.qprefix l.var = true → l.pol ≠ .star)) ∧
    (∀ c, steps[k]'hk = .axiomClause c → sk.core.isSome = true →
      (∀ ql ∈ c, levelOf Φ.qprefix ql.var < t → ql.eval a = false) ∧
      (∀ l ∈ normLDClause (ldClauseFromQClause c),
        t ≤ levelOf Φ.qprefix l.var → ∃ dK, sk.core = some dK ∧ l ∈ dK))

/-- Single-step invariant lemma for `stepInitLDState` at round `0`. -/
private theorem stepInitLDState_props {Φ : PCNF} {accSteps : List LDStep} {a : QAssign}
    {st : List LDStepState} {s : LDStep}
    (hs_val : s.isValid Φ (accSteps.map LDStep.clause) = true)
    (hinv : ldRoundInv Φ 0 a accSteps st)
    (hsome : ∀ (j : Nat) (hj : j < accSteps.length), ∃ stj, st[j]? = some stj ∧
      ∃ dj, stj.core = some dj ∧ ldClauseApprox dj (accSteps[j]'hj).clause) :
    let stNew := stepInitLDState Φ.qprefix st s
    let hlen := hinv.1
    ((s.clause.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix s.clause = true ∧
      ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix) ∧
    (∀ u₀ idx qc, s = .univRed u₀ idx qc →
      idx < accSteps.length ∧ isUnivVar Φ.qprefix u₀ = true ∧
      (∀ l ∈ s.clause, isExistVar Φ.qprefix l.var = true →
        levelOf Φ.qprefix l.var < levelOf Φ.qprefix u₀) ∧
      (∀ hidx : idx < st.length, stNew.core = ((st[idx]'hidx).core.map fun d₀ =>
        d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
          decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))))) ∧
    (∀ piv iL iR qc, s = .ldResolve piv iL iR qc →
      ∃ hiL : iL < accSteps.length, ∃ hiR : iR < accSteps.length,
        isExistVar Φ.qprefix piv = true ∧
        (stNew.core.isSome = true → stNew.lock = none → 0 ≤ levelOf Φ.qprefix piv ∧
          ∃ dL dR, (st[iL]'(hlen ▸ hiL)).core = some dL ∧
            (st[iR]'(hlen ▸ hiR)).core = some dR ∧
            ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
            stNew.core = some (ldMergeClauses dL dR piv)) ∧
        (stNew.lock = some false → stNew.core = (st[iL]'(hlen ▸ hiL)).core) ∧
        (stNew.lock = some true → stNew.core = (st[iR]'(hlen ▸ hiR)).core)) ∧
    (∃ d, stNew.core = some d ∧
      (∀ l ∈ d, 0 ≤ levelOf Φ.qprefix l.var) ∧
      ldClauseApprox d s.clause ∧
      (∀ l ∈ d, levelOf Φ.qprefix l.var = 0 → l.pol ≠ .star) ∧
      (d.map LDLit.var).Nodup ∧
      (∀ l ∈ d, isExistVar Φ.qprefix l.var = true → l.pol ≠ .star)) := by
  intro stNew hlen
  obtain ⟨_, hax, hacc⟩ := hinv
  let prevCl := accSteps.map LDStep.clause
  have hprev_wf : ∀ c ∈ prevCl, (c.map LDLit.var).Nodup ∧
      ldExistWellFormed Φ.qprefix c = true ∧ ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨st0, hst0, rfl⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hst0
    exact (hacc idx hidx).1
  have hs_wf := ldStep_preserves_wf hprev_wf hs_val
  refine ⟨hs_wf, ?_⟩
  cases s with
  | axiomClause c =>
      simp only [LDStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
      obtain ⟨_, hnt⟩ := hs_val
      have hns : ∀ l ∈ normLDClause (ldClauseFromQClause c), l.pol ≠ .star := by
        intro l hl
        rcases List.mem_map.mp ((mem_normLDClause_of_nonTaut hnt l).mp hl) with ⟨ql, _, rfl⟩
        exact ldLitFromQLit_ne_star ql
      refine ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), ?_⟩
      exact ⟨normLDClause (ldClauseFromQClause c), rfl, fun _ _ => Nat.zero_le _,
        fun l hl => ⟨l, hl, ldLitSub_refl l⟩, fun l hl _ => hns l hl,
        (normLDClause_spec _).1, fun l hl _ => hns l hl⟩
  | univRed u₀ idx qc =>
      dsimp only [LDStep.isValid] at hs_val
      cases hget : prevCl[idx]? with
      | none => rw [hget] at hs_val; cases hs_val
      | some c₀ =>
          have hidx : idx < accSteps.length := by
            have h1 := (List.getElem?_eq_some_iff.mp hget).1
            dsimp only [prevCl] at h1; rwa [List.length_map] at h1
          have hc₀ : accSteps[idx].clause = c₀ := by
            have h2 := (List.getElem?_eq_some_iff.mp hget).2
            dsimp only [prevCl] at h2; rwa [List.getElem_map] at h2
          rw [hget] at hs_val
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_val
          obtain ⟨⟨hu₀, hlev⟩, rfl⟩ := hs_val
          obtain ⟨st₀, hst₀, d₀, hd₀, ha₀⟩ := hsome idx hidx
          have hlt_st : idx < st.length := hlen ▸ hidx
          have hst₀_eq : st[idx]'hlt_st = st₀ := by
            rw [List.getElem?_eq_getElem hlt_st] at hst₀; exact Option.some.inj hst₀
          have hinv₀ := (hacc idx hidx).2.2.2.1 d₀ (hst₀_eq ▸ hd₀)
          dsimp only [stNew, stepInitLDState]
          rw [hst₀, Option.bind_some, hd₀]
          refine ⟨fun u' i' q' h => ?_, fun _ _ _ _ h => (nomatch h), ?_⟩
          · injection h with hu' hi' hq'; subst hu' hi' hq'
            refine ⟨hidx, hu₀, fun l hl hex => ?_, fun _ => ?_⟩
            · have hl₀ := (List.mem_filter.mp hl).1
              have h1 := (List.all_eq_true.mp hlev) l hl₀
              simp only [hex, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
              exact h1
            · rw [hst₀_eq, hd₀]; rfl
          · refine ⟨d₀.filter (fun l =>
                !(isUnivVar Φ.qprefix l.var &&
                  decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))),
              rfl, fun _ _ => Nat.zero_le _, ?_,
              fun l hl => hinv₀.2.2.1 l (List.mem_filter.mp hl).1,
              List.Nodup.sublist (_root_.List.Sublist.map _ List.filter_sublist) hinv₀.2.2.2.1,
              fun l hl => hinv₀.2.2.2.2 l (List.mem_filter.mp hl).1⟩
            intro l hl
            obtain ⟨hl₀, hkeep⟩ := List.mem_filter.mp hl
            obtain ⟨l', hl'c, hsub⟩ := ha₀ l hl₀
            rw [hc₀] at hl'c
            refine ⟨l', List.mem_filter.mpr ⟨hl'c, ?_⟩, hsub⟩
            have hneq : l'.var ≠ u₀ := fun heq => by
              have hlv : l.var = u₀ := hsub.1.trans heq
              rw [hlv] at hkeep
              simp [hu₀] at hkeep
            exact bne_iff_ne.mpr hneq
  | ldResolve piv iL iR qc =>
      dsimp only [LDStep.isValid] at hs_val
      cases hL : prevCl[iL]? with
      | none => rw [hL] at hs_val; cases hs_val
      | some cL =>
          cases hR : prevCl[iR]? with
          | none => rw [hL, hR] at hs_val; cases hs_val
          | some cR =>
              have hiL : iL < accSteps.length := by
                have h1 := (List.getElem?_eq_some_iff.mp hL).1
                dsimp only [prevCl] at h1; rwa [List.length_map] at h1
              have hiR : iR < accSteps.length := by
                have h1 := (List.getElem?_eq_some_iff.mp hR).1
                dsimp only [prevCl] at h1; rwa [List.length_map] at h1
              have hcL : accSteps[iL].clause = cL := by
                have h2 := (List.getElem?_eq_some_iff.mp hL).2
                dsimp only [prevCl] at h2; rwa [List.getElem_map] at h2
              have hcR : accSteps[iR].clause = cR := by
                have h2 := (List.getElem?_eq_some_iff.mp hR).2
                dsimp only [prevCl] at h2; rwa [List.getElem_map] at h2
              rw [hL, hR] at hs_val
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_val
              obtain ⟨⟨⟨⟨⟨⟨hpivE, _⟩, _⟩, hLp⟩, hRp⟩, hcompat⟩, rfl⟩ := hs_val
              obtain ⟨stL, hstL, dL, hdL, haL⟩ := hsome iL hiL
              obtain ⟨stR, hstR, dR, hdR, haR⟩ := hsome iR hiR
              have hltL_st : iL < st.length := hlen ▸ hiL
              have hltR_st : iR < st.length := hlen ▸ hiR
              have hstL_eq : st[iL]'hltL_st = stL := by
                rw [List.getElem?_eq_getElem hltL_st] at hstL; exact Option.some.inj hstL
              have hstR_eq : st[iR]'hltR_st = stR := by
                rw [List.getElem?_eq_getElem hltR_st] at hstR; exact Option.some.inj hstR
              have hinvL := (hacc iL hiL).2.2.2.1 dL (hstL_eq ▸ hdL)
              have hinvR := (hacc iR hiR).2.2.2.1 dR (hstR_eq ▸ hdR)
              rw [hcL] at haL; rw [hcR] at haR
              refine ⟨fun _ _ _ h => (nomatch h), fun p' l' r' q' h => ?_, ?_⟩
              · injection h with hp hl hr hq; subst hp hl hr hq
                have hlock_specs :
                    (stNew.core.isSome = true → stNew.lock = none → 0 ≤ levelOf Φ.qprefix piv ∧
                      ∃ dL' dR', (st[iL]'(hlen ▸ hiL)).core = some dL' ∧
                        (st[iR]'(hlen ▸ hiR)).core = some dR' ∧
                        ⟨piv, .pos⟩ ∈ dL' ∧ ⟨piv, .neg⟩ ∈ dR' ∧
                        stNew.core = some (ldMergeClauses dL' dR' piv)) ∧
                    (stNew.lock = some false → stNew.core = (st[iL]'(hlen ▸ hiL)).core) ∧
                    (stNew.lock = some true → stNew.core = (st[iR]'(hlen ▸ hiR)).core) := by
                  dsimp only [stNew, stepInitLDState]
                  rw [hstL, hstR, Option.bind_some, Option.bind_some, hdL, hdR]
                  by_cases hpos : (⟨piv, .pos⟩ ∈ dL)
                  · by_cases hneg : (⟨piv, .neg⟩ ∈ dR)
                    · simp only [decide_eq_true hpos, decide_eq_true hneg,
                        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨fun _ _ => ⟨Nat.zero_le _, dL, dR, hstL_eq ▸ hdL,
                        hstR_eq ▸ hdR, hpos, hneg, rfl⟩,
                        fun h => by { cases h }, fun h => by { cases h }⟩
                    · simp only [decide_eq_true hpos, decide_eq_false hneg,
                        Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                      exact ⟨fun _ h => by { cases h }, fun h => by { cases h },
                        fun _ => by rw [hstR_eq, hdR]⟩
                  · simp only [decide_eq_false hpos, Bool.not_false, ↓reduceIte]
                    exact ⟨fun _ h => by { cases h }, fun _ => by rw [hstL_eq, hdL],
                      fun h => by { cases h }⟩
                exact ⟨hiL, hiR, hpivE, hlock_specs⟩
              · dsimp only [stNew, stepInitLDState]
                rw [hstL, hstR, Option.bind_some, Option.bind_some, hdL, hdR]
                by_cases hpos : (⟨piv, .pos⟩ ∈ dL)
                · by_cases hneg : (⟨piv, .neg⟩ ∈ dR)
                  · simp only [decide_eq_true hpos, decide_eq_true hneg,
                      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    refine ⟨ldMergeClauses dL dR piv, rfl, fun _ _ => Nat.zero_le _,
                      normLDClause_mono fun x hx => ?_, ?_, (normLDClause_spec _).1, ?_⟩
                    · rcases List.mem_append.mp hx with hxL | hxR
                      · obtain ⟨hxL', hne⟩ := List.mem_filter.mp hxL
                        obtain ⟨y, hyc, hxy⟩ := haL x hxL'
                        exact ⟨y, List.mem_append_left _
                          (List.mem_filter.mpr ⟨hyc, by simpa [hxy.1] using hne⟩), hxy⟩
                      · obtain ⟨hxR', hne⟩ := List.mem_filter.mp hxR
                        obtain ⟨y, hyc, hxy⟩ := haR x hxR'
                        exact ⟨y, List.mem_append_right _
                          (List.mem_filter.mpr ⟨hyc, by simpa [hxy.1] using hne⟩), hxy⟩
                    · intro l hl hlev0 hst
                      rcases ((normLDClause_spec _).2.2 l hl).2.2 hst with
                        ⟨a₀, ha₀, hav, hast⟩ | ⟨a₁, ha₁, a₂, ha₂, hv₁, hv₂, hne⟩
                      · rcases List.mem_append.mp ha₀ with haL0 | haR0
                        · exact hinvL.2.2.1 a₀ (List.mem_filter.mp haL0).1 (hav ▸ hlev0) hast
                        · exact hinvR.2.2.1 a₀ (List.mem_filter.mp haR0).1 (hav ▸ hlev0) hast
                      · have h_ne0 : ∀ (xL xR : LDLit), xL ∈ dL → xR ∈ dR →
                            xL.var = l.var → xR.var = l.var → xL.var ≠ piv →
                            xL.pol ≠ xR.pol → False := by
                          intro xL xR hxL hxR hvL hvR hnpiv0 hxne
                          have hxL_lev : levelOf Φ.qprefix xL.var = 0 := hvL ▸ hlev0
                          have hxL_ns : xL.pol ≠ .star := hinvL.2.2.1 xL hxL hxL_lev
                          obtain ⟨cxL, hcxL, hsxL⟩ := haL xL hxL
                          obtain ⟨cxR, hcxR, hsxR⟩ := haR xR hxR
                          have hvcx : cxL.var = cxR.var := by rw [← hsxL.1, ← hsxR.1, hvL, hvR]
                          have hvp_cx : cxL.var ≠ piv := by
                            rw [← hsxL.1]; exact hnpiv0
                          dsimp only [ldResolveCompat] at hcompat
                          rw [Bool.and_eq_true, Bool.and_eq_true] at hcompat
                          have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcompat.1.1 cxL hcxL) cxR hcxR
                          have h1 : (cxL.var != cxR.var) = false := by
                            rw [hvcx, bne_self_eq_false]
                          have h2 : (cxL.var == piv) = false := beq_false_of_ne hvp_cx
                          rw [h1, h2] at hcc
                          simp only [Bool.false_eq_true, ↓reduceIte] at hcc
                          by_cases hex_c : isExistVar Φ.qprefix cxL.var = true
                          · simp only [hex_c, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
                            have p1 := hsxL.2.elim id (fun h => absurd h hcc.1.1)
                            have p2 := hsxR.2.elim id (fun h => absurd h hcc.1.2)
                            exact hxne (p1.trans (hcc.2.trans p2.symm))
                          · simp only [Bool.eq_false_of_ne_true hex_c, Bool.false_eq_true, ↓reduceIte] at hcc
                            by_cases hlt_c : levelOf Φ.qprefix cxL.var < levelOf Φ.qprefix piv
                            · simp only [hlt_c, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
                              have p1 := hsxL.2.elim id (fun h => absurd h hcc.1.1)
                              have p2 := hsxR.2.elim id (fun h => absurd h hcc.1.2)
                              exact hxne (p1.trans (hcc.2.trans p2.symm))
                            · exfalso
                              have hcxl_mem : cxL.var ∈ prefixVars Φ.qprefix :=
                                (hacc iL hiL).1.2.2 cxL (hcL ▸ hcxL)
                              have hpiv_mem : piv ∈ prefixVars Φ.qprefix :=
                                mem_vars_of_quantOf_eq_some (by simpa [isExistVar] using hpivE)
                              have hcxl_0 : levelOf Φ.qprefix cxL.var = 0 := hsxL.1 ▸ hvL ▸ hlev0
                              have hpiv_0 : levelOf Φ.qprefix piv = 0 := by omega
                              exact hvp_cx (levelOf_inj_of_nodup Φ.wf_prefix hcxl_mem hpiv_mem
                                (hcxl_0.trans hpiv_0.symm))
                        rcases List.mem_append.mp ha₁ with ha1L | ha1R <;>
                          rcases List.mem_append.mp ha₂ with ha2L | ha2R
                        · exact hne (congrArg LDLit.pol (eq_of_mem_ld_nodup hinvL.2.2.2.1
                            (List.mem_filter.mp ha1L).1 (List.mem_filter.mp ha2L).1 (hv₁.trans hv₂.symm)))
                        · exact h_ne0 a₁ a₂ (List.mem_filter.mp ha1L).1 (List.mem_filter.mp ha2R).1
                            hv₁ hv₂ (bne_iff_ne.mp (List.mem_filter.mp ha1L).2) hne
                        · exact h_ne0 a₂ a₁ (List.mem_filter.mp ha2L).1 (List.mem_filter.mp ha1R).1
                            hv₂ hv₁ (bne_iff_ne.mp (List.mem_filter.mp ha2L).2) hne.symm
                        · exact hne (congrArg LDLit.pol (eq_of_mem_ld_nodup hinvR.2.2.2.1
                            (List.mem_filter.mp ha1R).1 (List.mem_filter.mp ha2R).1 (hv₁.trans hv₂.symm)))
                    · intro l hl hex
                      obtain ⟨d_p, hd_p_mem, hd_p_sub⟩ :=
                        (normLDClause_mono
                          (c₂ := cL.filter (fun y => y.var != piv) ++ cR.filter (fun y => y.var != piv))
                          (fun x hx => by
                            rcases List.mem_append.mp hx with hxL | hxR
                            · obtain ⟨hxL', hne⟩ := List.mem_filter.mp hxL
                              obtain ⟨y, hyc, hxy⟩ := haL x hxL'
                              exact ⟨y, List.mem_append_left _
                                (List.mem_filter.mpr ⟨hyc, bne_iff_ne.mpr (hxy.1 ▸ bne_iff_ne.mp hne)⟩), hxy⟩
                            · obtain ⟨hxR', hne⟩ := List.mem_filter.mp hxR
                              obtain ⟨y, hyc, hxy⟩ := haR x hxR'
                              exact ⟨y, List.mem_append_right _
                                (List.mem_filter.mpr ⟨hyc, bne_iff_ne.mpr (hxy.1 ▸ bne_iff_ne.mp hne)⟩), hxy⟩)) l hl
                      have hns_p := ldExist_no_star hs_wf.2.1 hd_p_mem (hd_p_sub.1 ▸ hex)
                      exact hd_p_sub.2.elim (· ▸ hns_p) (fun h => absurd h hns_p)
                  · simp only [decide_eq_true hpos, decide_eq_false hneg,
                      Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                    have hnp : ∀ l ∈ dR, l.var ≠ piv := fun l hl hlv => by
                      obtain ⟨l', hl'c, hll'⟩ := haR l hl
                      have hlp := (List.all_eq_true.mp hRp) l' hl'c
                      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hlp
                      rcases hlp with hne | hpol
                      · exact hne (hll'.1 ▸ hlv)
                      · have hln : l.pol = .neg :=
                          hll'.2.elim (·.trans hpol) (fun hs => by rw [hpol] at hs; cases hs)
                        exact hneg (by cases l; dsimp at hlv hln; subst hlv hln; exact hl)
                    refine ⟨dR, rfl, fun _ _ => Nat.zero_le _, fun l hl => ?_,
                      hinvR.2.2.1, hinvR.2.2.2.1, hinvR.2.2.2.2⟩
                    obtain ⟨l', hl'c, hll'⟩ := haR l hl
                    have hmem_filt : l' ∈ cL.filter (·.var != piv) ++ cR.filter (·.var != piv) :=
                      List.mem_append_right _ (List.mem_filter.mpr
                        ⟨hl'c, bne_iff_ne.mpr (fun heq => hnp l hl (hll'.1.trans heq))⟩)
                    obtain ⟨l'', hl''⟩ := (normLDClause_spec _).2.1 l' hmem_filt
                    exact ⟨l'', hl''.1, ldLitSub_trans hll' hl''.2⟩
                · simp only [decide_eq_false hpos, Bool.not_false, ↓reduceIte]
                  have hnp : ∀ l ∈ dL, l.var ≠ piv := fun l hl hlv => by
                    obtain ⟨l', hl'c, hll'⟩ := haL l hl
                    have hlp := (List.all_eq_true.mp hLp) l' hl'c
                    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hlp
                    rcases hlp with hne | hpol
                    · exact hne (hll'.1 ▸ hlv)
                    · have hns_l := hinvL.2.2.2.2 l hl (hlv ▸ hpivE)
                      have hlp_eq : l.pol = .pos :=
                        hll'.2.elim (·.trans hpol) (fun hs => by rw [hpol] at hs; cases hs)
                      exact hpos (by cases l; dsimp at hlv hlp_eq; subst hlv hlp_eq; exact hl)
                  refine ⟨dL, rfl, fun _ _ => Nat.zero_le _, fun l hl => ?_,
                    hinvL.2.2.1, hinvL.2.2.2.1, hinvL.2.2.2.2⟩
                  obtain ⟨l', hl'c, hll'⟩ := haL l hl
                  have hmem_filt : l' ∈ cL.filter (·.var != piv) ++ cR.filter (·.var != piv) :=
                    List.mem_append_left _ (List.mem_filter.mpr
                      ⟨hl'c, bne_iff_ne.mpr (fun heq => hnp l hl (hll'.1.trans heq))⟩)
                  obtain ⟨l'', hl''⟩ := (normLDClause_spec _).2.1 l' hmem_filt
                  exact ⟨l'', hl''.1, ldLitSub_trans hll' hl''.2⟩

/-- Step-0 initialization establishes `ldRoundInv Φ 0 a steps (initLDState Φ.qprefix steps)` AND
places `core = some []` at the final step when the last step derives `[]`. -/
theorem initLDState_inv {Φ : PCNF} {steps : List LDStep}
    (hv : ldStepsValid Φ [] steps = true) (a : QAssign) :
    ldRoundInv Φ 0 a steps (initLDState Φ.qprefix steps) ∧
    (∀ hne : steps ≠ [], (steps.getLast hne).clause = [] →
      let st0 := initLDState Φ.qprefix steps
      ∃ stLast, st0[steps.length - 1]? = some stLast ∧
        stLast.core = some []) := by
  suffices hgen : ∀ (ss : List LDStep) (accSteps : List LDStep) (st : List LDStepState),
      ldStepsValid Φ (accSteps.map LDStep.clause) ss = true →
      ldRoundInv Φ 0 a accSteps st →
      (∀ (j : Nat) (hj : j < accSteps.length), ∃ stj, st[j]? = some stj ∧
        ∃ dj, stj.core = some dj ∧ ldClauseApprox dj (accSteps[j]'hj).clause) →
      let stOut := ss.foldl (fun acc s => acc ++ [stepInitLDState Φ.qprefix acc s]) st
      ldRoundInv Φ 0 a (accSteps ++ ss) stOut ∧
      (∀ (k : Nat) (hk : k < (accSteps ++ ss).length),
        let allSteps := accSteps ++ ss
        let stepK := allSteps[k]'(hk)
        ∃ stk, stOut[k]? = some stk ∧ ∃ dk, stk.core = some dk ∧
          ldClauseApprox dk stepK.clause) by
    have h0 := hgen steps [] [] hv
      ⟨rfl, fun _ hk _ => False.elim (Nat.not_lt_zero _ hk),
        fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
      (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
    refine ⟨by simpa [initLDState] using h0.1, fun hne hlast => ?_⟩
    have hm := h0.2 (steps.length - 1)
      (by simpa using Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
    obtain ⟨stLast, hst, dk, hdk, happrox⟩ := hm
    have hcl_last :
        (steps[steps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)).clause =
        [] := by
      rw [List.getLast_eq_getElem hne] at hlast; exact hlast
    have hdk_nil : dk = [] := by
      cases dk with
      | nil => rfl
      | cons l ls =>
          exfalso
          obtain ⟨l', hl', _⟩ := happrox l List.mem_cons_self
          simp only [List.nil_append] at hl'
          rw [hcl_last] at hl'
          cases hl'
    refine ⟨stLast, by simpa [initLDState] using hst, by simpa [hdk_nil] using hdk⟩
  intro ss
  induction ss with
  | nil =>
      intro accSteps st _ hinv hsome
      simpa using ⟨hinv, hsome⟩
  | cons s rest ih =>
      intro accSteps st hv' hinv hsome
      simp only [ldStepsValid, Bool.and_eq_true] at hv'
      obtain ⟨hs_val, hrest_val⟩ := hv'
      let stNew := stepInitLDState Φ.qprefix st s
      obtain ⟨hs_wf, h_univ, h_res, dNew, hdNew, hdNew_props⟩ :=
        stepInitLDState_props hs_val hinv hsome
      obtain ⟨hlen, hax, hacc⟩ := hinv
      have hax' : ldStateHasLiveAxiom (accSteps ++ [s]) (st ++ [stNew]) := by
        intro k hk hsk hsome_k
        by_cases hkt : k < accSteps.length
        · have hsk0 : k < st.length := hlen ▸ hkt
          simp only [List.getElem_append_left hsk0] at hsome_k
          obtain ⟨j, hjk, hj1, hj2, c, hjc, hjs⟩ := hax k hkt hsk0 hsome_k
          exact ⟨j, hjk, Nat.lt_of_lt_of_le hj1 (by simp), Nat.lt_of_lt_of_le hj2 (by simp), c,
            by simpa [List.getElem_append_left hj1] using hjc,
            by simpa [List.getElem_append_left hj2] using hjs⟩
        · have hkeq : k = accSteps.length := by simp at hk; omega
          subst hkeq
          have hst_len : accSteps.length < (st ++ [stNew]).length := by simp [hlen]
          cases hs_case : s with
          | axiomClause c =>
              refine ⟨accSteps.length, Nat.le_refl _, by simp, hst_len, c,
                by simp, ?_⟩
              rw [List.getElem_append_right (Nat.le_of_eq hlen)]
              simp only [hlen, Nat.sub_self, List.getElem_singleton]
              dsimp only [stNew]
              rw [hs_case]; rfl
          | univRed u₀ idx qc =>
              have hidx : idx < accSteps.length := (h_univ u₀ idx qc hs_case).1
              have hidx_st : idx < st.length := hlen ▸ hidx
              have hsome_idx : (st[idx]'hidx_st).core.isSome = true := by
                rcases hsome idx hidx with ⟨st0, hst0, dj, hdj, _⟩
                rw [List.getElem?_eq_getElem hidx_st] at hst0
                injection hst0 with h; rw [← h] at hdj; simp [hdj]
              obtain ⟨j, hji, hj1, hj2, c, hjc, hjs⟩ := hax idx hidx hidx_st hsome_idx
              exact ⟨j, Nat.le_trans hji (by omega), Nat.lt_of_lt_of_le hj1 (by simp),
                Nat.lt_of_lt_of_le hj2 (by simp), c,
                by simpa [List.getElem_append_left hj1] using hjc,
                by simpa [List.getElem_append_left hj2] using hjs⟩
          | ldResolve piv iL iR qc =>
              have hiL : iL < accSteps.length := (h_res piv iL iR qc hs_case).1
              have hiL_st : iL < st.length := hlen ▸ hiL
              have hsome_iL : (st[iL]'hiL_st).core.isSome = true := by
                rcases hsome iL hiL with ⟨st0, hst0, dj, hdj, _⟩
                rw [List.getElem?_eq_getElem hiL_st] at hst0
                injection hst0 with h; rw [← h] at hdj; simp [hdj]
              obtain ⟨j, hji, hj1, hj2, c, hjc, hjs⟩ := hax iL hiL hiL_st hsome_iL
              exact ⟨j, Nat.le_trans hji (by omega), Nat.lt_of_lt_of_le hj1 (by simp),
                Nat.lt_of_lt_of_le hj2 (by simp), c,
                by simpa [List.getElem_append_left hj1] using hjc,
                by simpa [List.getElem_append_left hj2] using hjs⟩
      have hinv_next : ldRoundInv Φ 0 a (accSteps ++ [s]) (st ++ [stNew]) := by
        refine ⟨by simp [hlen], hax', fun k hk => ?_⟩
        by_cases hkt : k < accSteps.length
        · have hks : k < st.length := hlen ▸ hkt
          simp only [List.getElem_append_left hkt, List.getElem_append_left hks]
          have h0 := hacc k hkt
          refine ⟨h0.1, fun u₀ idx qc h => ?_, fun piv iL iR qc h => ?_, h0.2.2.2.1, h0.2.2.2.2⟩
          · have hu := h0.2.1 u₀ idx qc h
            refine ⟨hu.1, hu.2.1, hu.2.2.1, ?_⟩
            have hidx_st : idx < st.length := Nat.lt_trans hu.1 hks
            simpa [List.getElem_append_left hidx_st] using hu.2.2.2
          · have hp := h0.2.2.1 piv iL iR qc h
            have hiL_st : iL < st.length := Nat.lt_trans hp.1 hks
            have hiR_st : iR < st.length := Nat.lt_trans hp.2.1 hks
            refine ⟨hp.1, hp.2.1, hp.2.2.1, fun hsome hlock => ?_, fun hl => ?_, fun hl => ?_⟩
            · obtain ⟨h0l, dL, dR, h1, h2, h3, h4, h5⟩ := hp.2.2.2.1 hsome hlock
              exact ⟨h0l, dL, dR, by simpa [List.getElem_append_left hiL_st] using h1,
                by simpa [List.getElem_append_left hiR_st] using h2, h3, h4, h5⟩
            · simpa [List.getElem_append_left hiL_st] using hp.2.2.2.2.1 hl
            · simpa [List.getElem_append_left hiR_st] using hp.2.2.2.2.2 hl
        · have hkeq : k = accSteps.length := by simp at hk; omega
          subst hkeq
          let st' := st ++ [stNew]
          have hst_at : st'[accSteps.length]'(by simp [st', hlen]) = stNew := by
            simp [st', List.getElem_append_right (Nat.le_of_eq hlen), hlen]
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
          refine ⟨hs_wf, fun u₀ idx qc h => ?_, fun piv iL iR qc h => ?_, fun d hd => ?_, fun c hsc _ => ?_⟩
          · have hu := h_univ u₀ idx qc h
            have hidx_st : idx < st.length := hlen ▸ hu.1
            refine ⟨hu.1, hu.2.1, hu.2.2.1, ?_⟩
            rw [hst_at]
            simpa [List.getElem_append_left hidx_st] using hu.2.2.2 hidx_st
          · obtain ⟨hiL, hiR, hpivE, hnone, hfl, htr⟩ := h_res piv iL iR qc h
            have hiL_st : iL < st.length := hlen ▸ hiL
            have hiR_st : iR < st.length := hlen ▸ hiR
            refine ⟨hiL, hiR, hpivE, fun hsome hlock => ?_, fun hl => ?_, fun hl => ?_⟩
            · rw [hst_at] at hsome hlock ⊢
              obtain ⟨h0l, dL, dR, h1, h2, h3, h4, h5⟩ := hnone hsome hlock
              exact ⟨h0l, dL, dR, by simpa [List.getElem_append_left hiL_st] using h1,
                by simpa [List.getElem_append_left hiR_st] using h2, h3, h4, h5⟩
            · rw [hst_at] at hl ⊢
              simpa [List.getElem_append_left hiL_st] using hfl hl
            · rw [hst_at] at hl ⊢
              simpa [List.getElem_append_left hiR_st] using htr hl
          · rw [hst_at, hdNew] at hd; injection hd with hd_eq; subst hd_eq
            exact hdNew_props
          · refine ⟨fun ql _ hlt => by omega, fun l hl _ => ?_⟩
            have hc_core : stNew.core = some (normLDClause (ldClauseFromQClause c)) := by
              dsimp only [stNew]; rw [hsc]; rfl
            rw [hst_at]
            exact ⟨_, hc_core, hl⟩
      have hsome_next : ∀ (j : Nat) (hj : j < (accSteps ++ [s]).length),
          let st' := st ++ [stNew]
          let ss' := accSteps ++ [s]
          ∃ stj, st'[j]? = some stj ∧
            ∃ dj, stj.core = some dj ∧ ldClauseApprox dj (ss'[j]'hj).clause := by
        intro j hj st' ss'
        by_cases hjt : j < accSteps.length
        · have hjs : j < st.length := hlen ▸ hjt
          dsimp only [st', ss']
          simp only [List.getElem_append_left hjt, List.getElem?_append_left hjs]
          exact hsome j hjt
        · have hjeq : j = accSteps.length := by simp at hj; omega
          subst hjeq
          dsimp only [st', ss']
          refine ⟨stNew, by simp [hlen], dNew, hdNew, ?_⟩
          simpa [List.getElem_append_right (Nat.le_refl _)] using hdNew_props.2.1
      have hnext := ih (accSteps ++ [s]) (st ++ [stNew])
        (by simpa [List.map_append] using hrest_val) hinv_next hsome_next
      have hstep_fold : (s :: rest).foldl (fun acc s => acc ++ [stepInitLDState Φ.qprefix acc s]) st =
          rest.foldl (fun acc s => acc ++ [stepInitLDState Φ.qprefix acc s]) (st ++ [stNew]) := rfl
      have h_assoc : (accSteps ++ [s]) ++ rest = accSteps ++ s :: rest :=
        List.append_assoc accSteps [s] rest
      rw [hstep_fold, ← h_assoc]
      exact hnext

/-- Single-step prefix induction helper for `restrictLDRound_step` operating on an abstract
prefix state accumulator `accP`. -/
private theorem restrictLD_stepProps {Φ : PCNF} {steps : List LDStep}
    (hv : ldStepsValid Φ [] steps = true)
    {t : Nat} (ht : t < Φ.qprefix.length) (a : QAssign) (b : Bool)
    {st : List LDStepState} (hst_len : st.length = steps.length)
    (hst_k : ∀ (k : Nat) (hk : k < steps.length),
      let cK := (steps[k]'hk).clause
      let sk := st[k]'(hst_len ▸ hk)
      ((cK.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix cK = true ∧
        ∀ l ∈ cK, l.var ∈ prefixVars Φ.qprefix) ∧
      (∀ u₀ idx qc, steps[k]'hk = .univRed u₀ idx qc →
        ∃ hidx : idx < k, isUnivVar Φ.qprefix u₀ = true ∧
        (∀ l ∈ cK, isExistVar Φ.qprefix l.var = true →
          levelOf Φ.qprefix l.var < levelOf Φ.qprefix u₀) ∧
        (sk.core = ((st[idx]'(hst_len ▸ Nat.lt_trans hidx hk)).core.map fun d₀ =>
          d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
            decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))))) ∧
      (∀ piv iL iR qc, steps[k]'hk = .ldResolve piv iL iR qc →
        ∃ hiL : iL < k, ∃ hiR : iR < k, isExistVar Φ.qprefix piv = true ∧
        (sk.core.isSome = true → sk.lock = none → t ≤ levelOf Φ.qprefix piv ∧
          ∃ dL dR, (st[iL]'(hst_len ▸ Nat.lt_trans hiL hk)).core = some dL ∧
            (st[iR]'(hst_len ▸ Nat.lt_trans hiR hk)).core = some dR ∧
            ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
            sk.core = some (ldMergeClauses dL dR piv)) ∧
        (sk.lock = some false → sk.core = (st[iL]'(hst_len ▸ Nat.lt_trans hiL hk)).core) ∧
        (sk.lock = some true → sk.core = (st[iR]'(hst_len ▸ Nat.lt_trans hiR hk)).core)) ∧
      (∀ dK, sk.core = some dK →
        (∀ l ∈ dK, t ≤ levelOf Φ.qprefix l.var) ∧
        ldClauseApprox dK cK ∧
        (∀ l ∈ dK, levelOf Φ.qprefix l.var = t → l.pol ≠ .star) ∧
        (dK.map LDLit.var).Nodup ∧
        (∀ l ∈ dK, isExistVar Φ.qprefix l.var = true → l.pol ≠ .star)) ∧
      (∀ c, steps[k]'hk = .axiomClause c → sk.core.isSome = true →
        (∀ ql ∈ c, levelOf Φ.qprefix ql.var < t → ql.eval a = false) ∧
        (∀ l ∈ normLDClause (ldClauseFromQClause c),
          t ≤ levelOf Φ.qprefix l.var → ∃ dK, sk.core = some dK ∧ l ∈ dK)))
    {m p : Nat} (hm : m < steps.length) (hp_lt : p < steps.length)
    (hmin : ∀ j < m, ∀ sj, st[j]? = some sj → sj.core ≠ some [])
    (huniv_m : ∀ u₀ idx qc, steps[m]'hm = .univRed u₀ idx qc →
      levelOf Φ.qprefix u₀ ≤ t →
      ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ →
        noSatAt (Φ.qprefix[t]'ht).2 b d₀)
    {accP : List LDStepState} (ih_len : accP.length = p)
    (ih_ax : ldStateHasLiveAxiom (steps.take p) accP)
    (ih_k : ∀ (k : Nat) (hk : k < p),
      let hk_steps : k < steps.length := Nat.lt_trans hk hp_lt
      let hk_st : k < st.length := hst_len ▸ hk_steps
      let sk := st[k]'hk_st
      let sk' := accP[k]'(ih_len ▸ hk)
      let cK := (steps[k]'hk_steps).clause
      (∀ u₀ idx qc, steps[k]'hk_steps = .univRed u₀ idx qc →
        ∃ hidx : idx < k,
          sk'.core = ((accP[idx]'(ih_len ▸ Nat.lt_trans hidx hk)).core.map fun d₀ =>
            d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
              decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var)))) ∧
      (∀ piv iL iR qc, steps[k]'hk_steps = .ldResolve piv iL iR qc →
        ∃ hiL : iL < k, ∃ hiR : iR < k,
          (sk'.core.isSome = true → sk'.lock = none → t + 1 ≤ levelOf Φ.qprefix piv ∧
            ∃ dL dR, (accP[iL]'(ih_len ▸ Nat.lt_trans hiL hk)).core = some dL ∧
              (accP[iR]'(ih_len ▸ Nat.lt_trans hiR hk)).core = some dR ∧
              ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
              sk'.core = some (ldMergeClauses dL dR piv)) ∧
          (sk'.lock = some false → sk'.core = (accP[iL]'(ih_len ▸ Nat.lt_trans hiL hk)).core) ∧
          (sk'.lock = some true → sk'.core = (accP[iR]'(ih_len ▸ Nat.lt_trans hiR hk)).core)) ∧
      (∀ dK', sk'.core = some dK' →
        (∀ l ∈ dK', t + 1 ≤ levelOf Φ.qprefix l.var) ∧
        ldClauseApprox dK' cK ∧
        (∀ l ∈ dK', levelOf Φ.qprefix l.var = t + 1 → l.pol ≠ .star) ∧
        (dK'.map LDLit.var).Nodup ∧
        (∀ l ∈ dK', isExistVar Φ.qprefix l.var = true → l.pol ≠ .star) ∧
        (∃ dK, sk.core = some dK ∧ ldClauseApprox dK' dK)) ∧
      (∀ c, steps[k]'hk_steps = .axiomClause c → sk'.core.isSome = true →
        (∀ ql ∈ c, levelOf Φ.qprefix ql.var < t + 1 →
          ql.eval (updateAssign a (Φ.qprefix[t]'ht).2 b) = false) ∧
        (∀ l ∈ normLDClause (ldClauseFromQClause c),
          t + 1 ≤ levelOf Φ.qprefix l.var → ∃ dK', sk'.core = some dK' ∧ l ∈ dK')) ∧
      (k ≤ m → ∀ dK, sk.core = some dK → noSatAt (Φ.qprefix[t]'ht).2 b dK →
        ∃ dK', sk'.core = some dK' ∧ ldClauseApprox dK' dK)) :
    let v₀ := (Φ.qprefix[t]'ht).2
    let hp_st : p < st.length := hst_len ▸ hp_lt
    let stP := stepRestrictLDState Φ.qprefix v₀ b accP (steps[p]'hp_lt) (st[p]'hp_st)
    (∀ u₀ idx qc, steps[p]'hp_lt = .univRed u₀ idx qc →
      ∃ hidx : idx < p,
        stP.core = ((accP[idx]'(ih_len ▸ hidx)).core.map fun d₀ =>
          d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
            decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var)))) ∧
    (∀ piv iL iR qc, steps[p]'hp_lt = .ldResolve piv iL iR qc →
      ∃ hiL : iL < p, ∃ hiR : iR < p,
        (stP.core.isSome = true → stP.lock = none → t + 1 ≤ levelOf Φ.qprefix piv ∧
          ∃ dL dR, (accP[iL]'(ih_len ▸ hiL)).core = some dL ∧
            (accP[iR]'(ih_len ▸ hiR)).core = some dR ∧
            ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
            stP.core = some (ldMergeClauses dL dR piv)) ∧
        (stP.lock = some false → stP.core = (accP[iL]'(ih_len ▸ hiL)).core) ∧
        (stP.lock = some true → stP.core = (accP[iR]'(ih_len ▸ hiR)).core)) ∧
    (∀ dP, stP.core = some dP →
      (∀ l ∈ dP, t + 1 ≤ levelOf Φ.qprefix l.var) ∧
      ldClauseApprox dP (steps[p]'hp_lt).clause ∧
      (∀ l ∈ dP, levelOf Φ.qprefix l.var = t + 1 → l.pol ≠ .star) ∧
      (dP.map LDLit.var).Nodup ∧
      (∀ l ∈ dP, isExistVar Φ.qprefix l.var = true → l.pol ≠ .star) ∧
      (∃ dK, (st[p]'hp_st).core = some dK ∧ ldClauseApprox dP dK)) ∧
    (∀ c, steps[p]'hp_lt = .axiomClause c → stP.core.isSome = true →
      (∀ ql ∈ c, levelOf Φ.qprefix ql.var < t + 1 → ql.eval (updateAssign a v₀ b) = false) ∧
      (∀ l ∈ normLDClause (ldClauseFromQClause c),
        t + 1 ≤ levelOf Φ.qprefix l.var → ∃ dP, stP.core = some dP ∧ l ∈ dP)) ∧
    (p ≤ m → ∀ dK, (st[p]'hp_st).core = some dK → noSatAt v₀ b dK →
      ∃ dP, stP.core = some dP ∧ ldClauseApprox dP dK) ∧
    (stP.core.isSome = true → ∃ (j : Nat) (_hj : j ≤ p) (hj' : j < steps.length) (c : QClause),
      steps[j]'hj' = .axiomClause c ∧
      ((∃ (hj_p : j < p), (accP[j]'(ih_len ▸ hj_p)).core.isSome = true) ∨ j = p)) := by
  intro v₀ hp_st stP
  have hval_at := ldStepsValid_indexed hv
  have hlev_v₀ : levelOf Φ.qprefix v₀ = t := levelOf_getElem_eq Φ.wf_prefix ht
  have hv₀_mem : v₀ ∈ prefixVars Φ.qprefix :=
    List.mem_map.mpr ⟨Φ.qprefix[t], List.getElem_mem ht, rfl⟩
  have hinvP := hst_k p hp_lt
  have hvP := hval_at p hp_lt
  cases hs_eq : steps[p]'hp_lt with
  | axiomClause c =>
      rw [hs_eq] at hvP
      simp only [LDStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvP
      obtain ⟨_, hnt⟩ := hvP
      refine ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), ?_, ?_, ?_, fun hsome => ?_⟩
      · intro dP hdP
        dsimp only [stP, stepRestrictLDState] at hdP
        rw [hs_eq] at hdP
        cases hprev : (st[p]'hp_st).core with
        | none => rw [hprev] at hdP; cases hdP
        | some dPrev =>
            rw [hprev] at hdP; dsimp only at hdP
            split at hdP
            · cases hdP
            · injection hdP with hd_eq; subst hd_eq
              have hprev_inv := hinvP.2.2.2.1 dPrev hprev
              have hno_v₀ : ∀ l ∈ dPrev.filter (fun l => l.var != v₀),
                  t + 1 ≤ levelOf Φ.qprefix l.var := by
                intro l hl
                obtain ⟨hlp, hne⟩ := List.mem_filter.mp hl
                have hge := hprev_inv.1 l hlp
                have hmem_v : l.var ∈ prefixVars Φ.qprefix := by
                  obtain ⟨l', hl'c, hll'⟩ := hprev_inv.2.1 l hlp
                  rw [hll'.1]; exact hinvP.1.2.2 l' hl'c
                have hne_lev : levelOf Φ.qprefix l.var ≠ t := fun heq =>
                  (bne_iff_ne.mp hne) (levelOf_inj_of_nodup Φ.wf_prefix hmem_v hv₀_mem
                    (heq.trans hlev_v₀.symm))
                omega
              have hns : ∀ l ∈ dPrev.filter (fun l => l.var != v₀), l.pol ≠ .star := by
                intro l hl
                obtain ⟨l', hl'c, hll'⟩ := hprev_inv.2.1 l (List.mem_filter.mp hl).1
                rw [hs_eq] at hl'c
                rcases List.mem_map.mp ((mem_normLDClause_of_nonTaut hnt l').mp hl'c) with
                  ⟨ql, _, rfl⟩
                have hns_ql := ldLitFromQLit_ne_star ql
                exact hll'.2.elim (· ▸ hns_ql) (fun h => absurd h hns_ql)
              rw [hs_eq] at hprev_inv
              exact ⟨hno_v₀, fun l hl => hprev_inv.2.1 l (List.mem_filter.mp hl).1,
                fun l hl _ => hns l hl,
                List.Nodup.sublist (_root_.List.Sublist.map _ List.filter_sublist)
                  hprev_inv.2.2.2.1,
                fun l hl _ => hns l hl,
                ⟨dPrev, rfl, fun l hl => ⟨l, (List.mem_filter.mp hl).1, ldLitSub_refl l⟩⟩⟩
      · intro c' hc' hsome
        injection hc' with hcc; subst hcc
        dsimp only [stP, stepRestrictLDState] at hsome ⊢
        rw [hs_eq] at hsome ⊢
        cases hprev : (st[p]'hp_st).core with
        | none => rw [hprev] at hsome; simp at hsome
        | some dPrev =>
            simp only [hprev] at hsome ⊢
            split at hsome
            · simp at hsome
            · next hnany =>
              simp only [hnany]
              have hprev_ax := hinvP.2.2.2.2 c hs_eq (by simp [hprev])
              refine ⟨fun ql hql hlt1 => ?_, fun l hl hge1 => ?_⟩
              · by_cases hlt0 : levelOf Φ.qprefix ql.var < t
                · have hne0 : ql.var ≠ v₀ := fun heq => by
                    rw [heq, hlev_v₀] at hlt0; exact Nat.lt_irrefl _ hlt0
                  simpa [QLit.eval, updateAssign, hne0] using hprev_ax.1 ql hql hlt0
                · have hlev_ql : levelOf Φ.qprefix ql.var = t := by omega
                  have hql_mem : ql.var ∈ prefixVars Φ.qprefix := by
                    obtain ⟨_, _, hvm⟩ := hinvP.1
                    have hlm : ldLitFromQLit ql ∈ (steps[p]'hp_lt).clause := by
                      rw [hs_eq]
                      exact (mem_normLDClause_of_nonTaut hnt _).mpr
                        (List.mem_map.mpr ⟨ql, hql, rfl⟩)
                    exact hvm _ hlm
                  have hveq : ql.var = v₀ :=
                    levelOf_inj_of_nodup Φ.wf_prefix hql_mem hv₀_mem
                      (hlev_ql.trans hlev_v₀.symm)
                  have hlev_ld : t ≤ levelOf Φ.qprefix (ldLitFromQLit ql).var := by
                    dsimp [ldLitFromQLit]; omega
                  obtain ⟨d0, hd0, hlin⟩ := hprev_ax.2 (ldLitFromQLit ql)
                    ((mem_normLDClause_of_nonTaut hnt _).mpr
                      (List.mem_map.mpr ⟨ql, hql, rfl⟩)) hlev_ld
                  rw [hprev] at hd0; injection hd0 with hd0_eq; subst hd0_eq
                  have hsat_f : ldLitSat b (ldLitFromQLit ql) = false := by
                    by_contra hst
                    have hst' : ldLitSat b (ldLitFromQLit ql) = true :=
                      Bool.eq_true_of_not_eq_false hst
                    exact hnany (List.any_eq_true.mpr ⟨ldLitFromQLit ql, hlin, by
                      simp only [Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨hveq, hst'⟩⟩)
                  cases hqs : ql.sign <;>
                    simp only [QLit.eval, updateAssign, hveq, hqs, ldLitFromQLit, ldLitSat,
                      Bool.false_eq_true, ↓reduceIte] at hsat_f ⊢ <;>
                    simpa using hsat_f
              · obtain ⟨d0, hd0, hlin⟩ := hprev_ax.2 l hl (by omega)
                rw [hprev] at hd0; injection hd0 with hd0_eq; subst hd0_eq
                have hne0 : l.var ≠ v₀ := fun heq => by rw [heq, hlev_v₀] at hge1; omega
                exact ⟨_, rfl, List.mem_filter.mpr ⟨hlin, bne_iff_ne.mpr hne0⟩⟩
      · intro _ dK hdK hns
        dsimp only [stP, stepRestrictLDState]
        rw [hs_eq, hdK]; dsimp only
        have hany : dK.any (fun l => decide (l.var = v₀) && ldLitSat b l) = false := by
          rw [Bool.eq_false_iff]; intro ht'
          rcases List.any_eq_true.mp ht' with ⟨l, hl, hbad⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
          have := hns l hl hbad.1
          rw [this] at hbad; cases hbad.2
        simp only [hany, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, fun l hl => ⟨l, (List.mem_filter.mp hl).1, ldLitSub_refl l⟩⟩
      · exact ⟨p, Nat.le_refl _, hp_lt, c, hs_eq, Or.inr rfl⟩
  | univRed u₀ idx qc =>
      have hidx_inv := hinvP.2.1 u₀ idx qc hs_eq
      have hidx_lt : idx < p := hidx_inv.1
      have hidx_ih := ih_k idx hidx_lt
      have hidx_acc : idx < accP.length := ih_len ▸ hidx_lt
      have hidx_st : idx < st.length := Nat.lt_trans hidx_lt hp_st
      have hidx_steps : idx < steps.length := Nat.lt_trans hidx_lt hp_lt
      refine ⟨fun u' i' q' h => ?_, fun _ _ _ _ h => (nomatch h), ?_,
        fun _ h => (nomatch h), ?_, fun hsome => ?_⟩
      · injection h with hu' hi' hq'; subst hu' hi' hq'
        refine ⟨hidx_lt, ?_⟩
        dsimp only [stP, stepRestrictLDState]
        rw [hs_eq]; dsimp only
        rw [List.getElem?_eq_getElem hidx_acc, Option.bind_some]
        cases (accP[idx]'hidx_acc).core <;> rfl
      · intro dP hdP
        dsimp only [stP, stepRestrictLDState] at hdP
        rw [hs_eq] at hdP; dsimp only at hdP
        rw [List.getElem?_eq_getElem hidx_acc, Option.bind_some] at hdP
        cases hcore₀ : (accP[idx]'hidx_acc).core with
        | none => rw [hcore₀] at hdP; cases hdP
        | some d₀ =>
            rw [hcore₀] at hdP; injection hdP with hd_eq; subst hd_eq
            have hd₀_inv := hidx_ih.2.2.1 d₀ hcore₀
            obtain ⟨d₀_old, hd₀_old, happrox_old⟩ := hd₀_inv.2.2.2.2.2
            let prevClP := (steps.take p).map LDStep.clause
            have hget_c : prevClP[idx]? =
                some (steps[idx]'hidx_steps).clause := by
              dsimp only [prevClP]
              rw [List.getElem?_map, List.getElem?_take_of_lt hidx_lt,
                List.getElem?_eq_getElem hidx_steps]
              rfl
            have hvP_u : LDStep.isValid Φ prevClP (.univRed u₀ idx qc) = true := by
              simpa [prevClP, ← hs_eq] using hvP
            simp only [LDStep.isValid, hget_c, Bool.and_eq_true, decide_eq_true_eq] at hvP_u
            have hcl_eq : (LDStep.univRed u₀ idx qc).clause =
                (steps[idx]'hidx_steps).clause.filter (fun l => l.var != u₀) := hvP_u.2
            have hdK_old : (st[p]'hp_st).core = some (d₀_old.filter fun l =>
                !(isUnivVar Φ.qprefix l.var &&
                  decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))) := by
              have h1 := hidx_inv.2.2.2
              simpa [hd₀_old] using h1
            refine ⟨fun l hl => hd₀_inv.1 l (List.mem_filter.mp hl).1, fun l hl => ?_,
              fun l hl hlev => hd₀_inv.2.2.1 l (List.mem_filter.mp hl).1 hlev,
              List.Nodup.sublist (_root_.List.Sublist.map _ List.filter_sublist)
                hd₀_inv.2.2.2.1,
              fun l hl hex => hd₀_inv.2.2.2.2.1 l (List.mem_filter.mp hl).1 hex,
              ⟨_, hdK_old, fun l hl => ?_⟩⟩
            · obtain ⟨hl₀, hkeep⟩ := List.mem_filter.mp hl
              obtain ⟨l', hl'c, hll'⟩ := hd₀_inv.2.1 l hl₀
              rw [hcl_eq]
              have hneq : l'.var ≠ u₀ := fun heq => by
                have hlv : l.var = u₀ := hll'.1.trans heq
                rw [hlv] at hkeep; simp [hidx_inv.2.1] at hkeep
              exact ⟨l', List.mem_filter.mpr ⟨hl'c, bne_iff_ne.mpr hneq⟩, hll'⟩
            · obtain ⟨hl₀, hkeep⟩ := List.mem_filter.mp hl
              obtain ⟨l', hl'o, hll'⟩ := happrox_old l hl₀
              exact ⟨l', List.mem_filter.mpr ⟨hl'o, by simpa [hll'.1] using hkeep⟩, hll'⟩
      · intro hpm dK hdK hns
        have hcore_eq := hidx_inv.2.2.2
        rw [hdK] at hcore_eq
        cases hcore₀ : (st[idx]'hidx_st).core with
        | none => rw [hcore₀] at hcore_eq; cases hcore_eq
        | some d₀ =>
            rw [hcore₀, Option.map_some] at hcore_eq
            injection hcore_eq with hd₀_eq
            have hno₀ : noSatAt v₀ b d₀ := by
              by_cases hle_u₀ : levelOf Φ.qprefix u₀ ≤ t
              · by_cases hpeq : p = m
                · subst hpeq
                  exact huniv_m u₀ idx qc hs_eq hle_u₀ (st[idx]'hidx_st) d₀
                    (List.getElem?_eq_getElem hidx_st) hcore₀
                · exfalso
                  have hplt : p < m := Nat.lt_of_le_of_ne hpm hpeq
                  have hne_nil := hmin p hplt (st[p]'hp_st) (List.getElem?_eq_getElem hp_st)
                  have hdK_nil : dK = [] := by
                    rw [hd₀_eq]
                    cases hf : d₀.filter (fun l => !(isUnivVar Φ.qprefix l.var &&
                        decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))) with
                    | nil => rfl
                    | cons x xs =>
                        exfalso
                        have hx_in : x ∈ d₀.filter _ := hf ▸ List.mem_cons_self
                        obtain ⟨hx₀, hx_keep⟩ := List.mem_filter.mp hx_in
                        have hd₀_inv := (hst_k idx hidx_steps).2.2.2.1 d₀ hcore₀
                        have hge_t := hd₀_inv.1 x hx₀
                        obtain ⟨l', hl'c, hxx'⟩ := hd₀_inv.2.1 x hx₀
                        by_cases hex_x : isExistVar Φ.qprefix x.var = true
                        · have hl'ex : isExistVar Φ.qprefix l'.var = true := hxx'.1 ▸ hex_x
                          have hlt_u₀ : levelOf Φ.qprefix l'.var < levelOf Φ.qprefix u₀ := by
                            let prevClP := (steps.take p).map LDStep.clause
                            have hgc : prevClP[idx]? =
                                some (steps[idx]'hidx_steps).clause := by
                              dsimp only [prevClP]
                              rw [List.getElem?_map, List.getElem?_take_of_lt hidx_lt,
                                List.getElem?_eq_getElem hidx_steps]; rfl
                            have hvP_u : LDStep.isValid Φ prevClP (.univRed u₀ idx qc) = true := by
                              simpa [prevClP, ← hs_eq] using hvP
                            simp only [LDStep.isValid, hgc, Bool.and_eq_true,
                              decide_eq_true_eq] at hvP_u
                            have h1 := (List.all_eq_true.mp hvP_u.1.2) l' hl'c
                            simp only [hl'ex, Bool.not_true, Bool.false_or,
                              decide_eq_true_eq] at h1
                            exact h1
                          rw [← hxx'.1] at hlt_u₀
                          omega
                        · have hx_mem : x.var ∈ prefixVars Φ.qprefix :=
                            hxx'.1 ▸ (hst_k idx hidx_steps).1.2.2 l' hl'c
                          have hu_x : isUnivVar Φ.qprefix x.var = true := by
                            obtain ⟨q, hq⟩ :=
                              Option.isSome_iff_exists.mp (quantOf_isSome_iff_mem_vars.mpr hx_mem)
                            cases q with
                            | exist => exact absurd (by simp [isExistVar, hq]) hex_x
                            | univ => simp [isUnivVar, hq]
                          have hlt_u₀ : levelOf Φ.qprefix x.var < levelOf Φ.qprefix u₀ := by
                            simp [hu_x] at hx_keep; exact hx_keep
                          omega
                  exact hne_nil (hdK ▸ congrArg some hdK_nil)
              · intro l hl hlv
                have hkeep : !(isUnivVar Φ.qprefix l.var &&
                    decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var)) = true := by
                  have hnotle : ¬(levelOf Φ.qprefix u₀ ≤ t) := by omega
                  simp [hlv, hlev_v₀, hnotle]
                have hl_f : l ∈ d₀.filter (fun l' => !(isUnivVar Φ.qprefix l'.var &&
                    decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l'.var))) :=
                  List.mem_filter.mpr ⟨hl, by simpa only [Bool.decide_coe] using hkeep⟩
                have hl_dK : l ∈ dK := by rw [hd₀_eq]; exact hl_f
                exact hns l hl_dK hlv
            obtain ⟨d₀', hd₀', ha₀'⟩ :=
              hidx_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hidx_lt) hpm) d₀ hcore₀ hno₀
            dsimp only [stP, stepRestrictLDState]
            rw [hs_eq]; dsimp only
            rw [List.getElem?_eq_getElem hidx_acc, Option.bind_some, hd₀']
            refine ⟨_, rfl, fun l hl => ?_⟩
            obtain ⟨hl₀, hkeep⟩ := List.mem_filter.mp hl
            obtain ⟨l', hl'd₀, hll'⟩ := ha₀' l hl₀
            have hkeep' : !(isUnivVar Φ.qprefix l'.var &&
                decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l'.var)) = true := by
              simpa only [Bool.decide_coe, ← hll'.1] using hkeep
            refine ⟨l', ?_, hll'⟩
            rw [hd₀_eq]
            exact List.mem_filter.mpr ⟨hl'd₀, by simpa only [Bool.decide_coe] using hkeep'⟩
      · dsimp only [stP, stepRestrictLDState] at hsome
        rw [hs_eq] at hsome; dsimp only at hsome
        rw [List.getElem?_eq_getElem hidx_acc, Option.bind_some] at hsome
        cases hcore₀ : (accP[idx]'hidx_acc).core with
        | none => rw [hcore₀] at hsome; simp at hsome
        | some d₀ =>
            have hidx_take : idx < (steps.take p).length := by
              rw [List.length_take]; exact Nat.lt_min.mpr ⟨hidx_lt, hidx_steps⟩
            obtain ⟨j, hji, hj1, hj2, c, hjc, hjs⟩ :=
              ih_ax idx hidx_take hidx_acc (by rw [hcore₀]; rfl)
            have hj_p : j < p := Nat.lt_of_le_of_lt hji hidx_lt
            rw [List.getElem_take] at hjc
            exact ⟨j, Nat.le_of_lt hj_p, Nat.lt_trans hj_p hp_lt, c, hjc, Or.inl ⟨hj_p, hjs⟩⟩
  | ldResolve piv iL iR qc =>
      have hres_inv := hinvP.2.2.1 piv iL iR qc hs_eq
      obtain ⟨hiL_lt, hiR_lt, hpiv_ex, hnone_old, hlockF_old, hlockT_old⟩ := hres_inv
      have hiL_ih := ih_k iL hiL_lt
      have hiR_ih := ih_k iR hiR_lt
      have hiL_acc : iL < accP.length := ih_len ▸ hiL_lt
      have hiR_acc : iR < accP.length := ih_len ▸ hiR_lt
      have hiL_steps : iL < steps.length := Nat.lt_trans hiL_lt hp_lt
      have hiR_steps : iR < steps.length := Nat.lt_trans hiR_lt hp_lt
      let prevClP := (steps.take p).map LDStep.clause
      have hgL : prevClP[iL]? = some (steps[iL]'hiL_steps).clause := by
        dsimp only [prevClP]
        rw [List.getElem?_map, List.getElem?_take_of_lt hiL_lt,
          List.getElem?_eq_getElem hiL_steps]; rfl
      have hgR : prevClP[iR]? = some (steps[iR]'hiR_steps).clause := by
        dsimp only [prevClP]
        rw [List.getElem?_map, List.getElem?_take_of_lt hiR_lt,
          List.getElem?_eq_getElem hiR_steps]; rfl
      have hval_res : LDStep.isValid Φ prevClP (.ldResolve piv iL iR qc) = true := by
        simpa [prevClP, ← hs_eq] using hvP
      dsimp only [LDStep.isValid] at hval_res
      rw [hgL, hgR] at hval_res
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval_res
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hLonly⟩, hRonly⟩, hcompat⟩, hcl_eq⟩ := hval_res
      have hlock_specs :
          (stP.core.isSome = true → stP.lock = none → t + 1 ≤ levelOf Φ.qprefix piv ∧
            ∃ dL dR, (accP[iL]'hiL_acc).core = some dL ∧
              (accP[iR]'hiR_acc).core = some dR ∧
              ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
              stP.core = some (ldMergeClauses dL dR piv)) ∧
          (stP.lock = some false → stP.core = (accP[iL]'hiL_acc).core) ∧
          (stP.lock = some true → stP.core = (accP[iR]'hiR_acc).core) := by
        dsimp only [stP, stepRestrictLDState]
        rw [hs_eq]
        cases hprev_core : (st[p]'hp_st).core with
        | none =>
            exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
        | some dPrev =>
            have hprev_some : (st[p]'hp_st).core.isSome = true := by rw [hprev_core]; rfl
            cases hprev_lk : (st[p]'hp_st).lock with
            | some dir =>
                cases dir with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte,
                      List.getElem?_eq_getElem hiL_acc, Option.bind_some]
                    cases hL' : (accP[iL]'hiL_acc).core with
                    | none => exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                    | some dL => exact ⟨fun _ h => by { cases h }, fun _ => rfl, fun h => by { cases h }⟩
                | true =>
                    simp only [↓reduceIte, List.getElem?_eq_getElem hiR_acc, Option.bind_some]
                    cases hR' : (accP[iR]'hiR_acc).core with
                    | none => exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                    | some dR => exact ⟨fun _ h => by { cases h }, fun h => by { cases h }, fun _ => rfl⟩
            | none =>
                have hpiv_ge_t := (hnone_old hprev_some hprev_lk).1
                by_cases hpiv_v₀ : piv = v₀
                · simp only [hpiv_v₀, ↓reduceIte]
                  cases hb : b with
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte,
                        List.getElem?_eq_getElem hiL_acc, Option.bind_some]
                      cases hL' : (accP[iL]'hiL_acc).core with
                      | none => exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                      | some dL => exact ⟨fun _ h => by { cases h }, fun _ => rfl, fun h => by { cases h }⟩
                  | true =>
                      simp only [↓reduceIte, List.getElem?_eq_getElem hiR_acc, Option.bind_some]
                      cases hR' : (accP[iR]'hiR_acc).core with
                      | none => exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                      | some dR => exact ⟨fun _ h => by { cases h }, fun h => by { cases h }, fun _ => rfl⟩
                · have hpiv_mem : piv ∈ prefixVars Φ.qprefix :=
                    mem_vars_of_quantOf_eq_some (by simpa [isExistVar] using hpiv_ex)
                  have hpiv_ne_t : levelOf Φ.qprefix piv ≠ t := fun heq =>
                    hpiv_v₀ (levelOf_inj_of_nodup Φ.wf_prefix hpiv_mem hv₀_mem
                      (heq.trans hlev_v₀.symm))
                  have hpiv_gt : t + 1 ≤ levelOf Φ.qprefix piv := by omega
                  simp only [hpiv_v₀, ↓reduceIte, List.getElem?_eq_getElem hiL_acc,
                    List.getElem?_eq_getElem hiR_acc, Option.bind_some]
                  cases hL' : (accP[iL]'hiL_acc).core <;> cases hR' : (accP[iR]'hiR_acc).core
                  · exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                  · next dR =>
                    by_cases hneg : (⟨piv, .neg⟩ ∈ dR)
                    · simp only [decide_eq_true hneg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                    · simp only [decide_eq_false hneg, Bool.not_false, ↓reduceIte]
                      exact ⟨fun _ h => by { cases h }, fun h => by { cases h }, fun _ => trivial⟩
                  · next dL =>
                    by_cases hpos : (⟨piv, .pos⟩ ∈ dL)
                    · simp only [decide_eq_true hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                    · simp only [decide_eq_false hpos, Bool.not_false, ↓reduceIte]
                      exact ⟨fun _ h => by { cases h }, fun _ => trivial, fun h => by { cases h }⟩
                  · next dL dR =>
                    by_cases hpos : (⟨piv, .pos⟩ ∈ dL)
                    · by_cases hneg : (⟨piv, .neg⟩ ∈ dR)
                      · simp only [decide_eq_true hpos, decide_eq_true hneg,
                          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨fun _ _ => ⟨hpiv_gt, dL, dR, rfl, rfl, hpos, hneg, rfl⟩,
                          fun h => by { cases h }, fun h => by { cases h }⟩
                      · simp only [decide_eq_true hpos, decide_eq_false hneg,
                          Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                        exact ⟨fun _ h => by { cases h }, fun h => by { cases h }, fun _ => trivial⟩
                    · simp only [decide_eq_false hpos, Bool.not_false, ↓reduceIte]
                      exact ⟨fun _ h => by { cases h }, fun _ => trivial, fun h => by { cases h }⟩
      have hcL_no_piv_diff : ∀ l ∈ (steps[iL]'hiL_steps).clause, l.var = piv → l.pol = .pos :=
        fun l hl hv => by
          have h1 := (List.all_eq_true.mp hLonly) l hl
          simp only [hv, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1
          exact h1
      have hcR_no_piv_diff : ∀ l ∈ (steps[iR]'hiR_steps).clause, l.var = piv → l.pol = .neg :=
        fun l hl hv => by
          have h1 := (List.all_eq_true.mp hRonly) l hl
          simp only [hv, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1
          exact h1
      have hcompat_core : ∀ l ∈ (steps[iL]'hiL_steps).clause,
          ∀ r ∈ (steps[iR]'hiR_steps).clause,
          l.var = r.var → l.var ≠ piv →
          (isExistVar Φ.qprefix l.var = true ∨ levelOf Φ.qprefix l.var < levelOf Φ.qprefix piv) →
          l.pol ≠ .star ∧ r.pol ≠ .star ∧ l.pol = r.pol := by
        intro l hl r hr hveq hnpiv hcond
        dsimp only [ldResolveCompat] at hcompat
        rw [Bool.and_eq_true, Bool.and_eq_true] at hcompat
        have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcompat.1.1 l hl) r hr
        have h1 : (l.var != r.var) = false := by rw [hveq, bne_self_eq_false]
        have h2 : (l.var == piv) = false := beq_false_of_ne hnpiv
        rw [h1, h2] at hcc
        simp only [Bool.false_eq_true, ↓reduceIte] at hcc
        rcases hcond with hex | hlt
        · simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
          exact ⟨hcc.1.1, hcc.1.2, hcc.2⟩
        · by_cases hex' : isExistVar Φ.qprefix l.var = true
          · simp only [hex', ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
            exact ⟨hcc.1.1, hcc.1.2, hcc.2⟩
          · simp only [Bool.eq_false_of_ne_true hex', Bool.false_eq_true, ↓reduceIte] at hcc
            simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
            exact ⟨hcc.1.1, hcc.1.2, hcc.2⟩
      have hdP_core : ∀ dP, stP.core = some dP →
          (∀ l ∈ dP, t + 1 ≤ levelOf Φ.qprefix l.var) ∧
          ldClauseApprox dP (LDStep.ldResolve piv iL iR qc).clause ∧
          (∀ l ∈ dP, levelOf Φ.qprefix l.var = t + 1 → l.pol ≠ .star) ∧
          (dP.map LDLit.var).Nodup ∧
          (∀ l ∈ dP, isExistVar Φ.qprefix l.var = true → l.pol ≠ .star) ∧
          (∃ dK, (st[p]'hp_st).core = some dK ∧ ldClauseApprox dP dK) := by
        intro dP hdP
        have hP_some : stP.core.isSome = true := by rw [hdP]; rfl
        have hprev_some : (st[p]'hp_st).core.isSome = true := by
          cases hpc : (st[p]'hp_st).core with
          | none =>
              dsimp only [stP, stepRestrictLDState] at hdP
              rw [hs_eq, hpc] at hdP; cases hdP
          | some _ => rfl
        obtain ⟨dPrev, hprev_core⟩ := Option.isSome_iff_exists.mp hprev_some
        cases hlk : stP.lock with
        | some dir =>
            cases dir with
            | false =>
                have hcore_L := (hlock_specs.2.1 hlk).symm.trans hdP
                have hdL_inv := hiL_ih.2.2.1 dP hcore_L
                obtain ⟨dL_old, hdL_old, happrox_dL⟩ := hdL_inv.2.2.2.2.2
                have hdK_approx : ∃ dK, (st[p]'hp_st).core = some dK ∧ ldClauseApprox dP dK := by
                  dsimp only [stP, stepRestrictLDState] at hlk
                  rw [hs_eq, hprev_core] at hlk
                  cases hprev_lk : (st[p]'hp_st).lock with
                  | some dir0 =>
                      have hdir0 : dir0 = false := by
                        rw [hprev_lk] at hlk
                        cases dir0 with
                        | false => rfl
                        | true =>
                            exfalso
                            simp only [↓reduceIte] at hlk
                            cases hR'' : ((accP[iR]?.bind LDStepState.core)) <;>
                              simp [hR''] at hlk
                      subst hdir0
                      have hst_p := hlockF_old hprev_lk
                      rw [hdL_old] at hst_p
                      exact ⟨dL_old, hst_p, happrox_dL⟩
                  | none =>
                      obtain ⟨_, dL0, dR0, hdL0, _, _, _, hdK0⟩ :=
                        hnone_old hprev_some hprev_lk
                      rw [hdL0] at hdL_old; injection hdL_old with hdL_eq
                      rcases hdL_eq with rfl
                      refine ⟨ldMergeClauses dL0 dR0 piv, hdK0, fun l hl => ?_⟩
                      obtain ⟨l', hl'0, hll'⟩ := happrox_dL l hl
                      have hnpiv : l'.var ≠ piv := by
                        intro hlv
                        by_cases hpiv_v₀ : piv = v₀
                        · have := hdL_inv.1 l hl
                          have hlv' : l.var = v₀ := hll'.1.trans (hlv.trans hpiv_v₀)
                          rw [hlv', hlev_v₀] at this; omega
                        · dsimp only [stP, stepRestrictLDState] at hdP
                          rw [hprev_lk] at hlk
                          rw [hs_eq, hprev_core, hprev_lk] at hdP
                          simp only [hpiv_v₀, ↓reduceIte, List.getElem?_eq_getElem hiL_acc,
                            List.getElem?_eq_getElem hiR_acc, Option.bind_some] at hlk hdP
                          have hnot_pos : ⟨piv, .pos⟩ ∉ dP := by
                            cases hL'' : (accP[iL]'hiL_acc).core with
                            | none => rw [hL''] at hcore_L; cases hcore_L
                            | some dL' =>
                                rw [hL''] at hcore_L; injection hcore_L with hdeq
                                rcases hdeq.symm with rfl
                                by_cases hpos' : (⟨piv, .pos⟩ ∈ dP)
                                · exfalso
                                  cases hR'' : (accP[iR]'hiR_acc).core with
                                  | none =>
                                      simp [hL'', hR'', decide_eq_true hpos'] at hlk
                                  | some dR' =>
                                      by_cases hneg' : (⟨piv, .neg⟩ ∈ dR') <;>
                                        simp [hL'', hR'', decide_eq_true hpos', hneg'] at hlk
                                · exact hpos'
                          obtain ⟨cl', hcl', hsl'⟩ := hdL_inv.2.1 l hl
                          have hc_pos := hcL_no_piv_diff cl' hcl' (by rw [← hsl'.1, hll'.1, hlv])
                          have hl_pos : l.pol = .pos :=
                            hsl'.2.elim (fun h => h.trans hc_pos) (fun hstar => by rw [hc_pos] at hstar; cases hstar)
                          have hreq : l = ⟨piv, .pos⟩ := by
                            cases l; dsimp at hll' hlv hl_pos; subst hl_pos
                            exact congrArg (fun v => LDLit.mk v .pos) (hll'.1.trans hlv)
                          exact hnot_pos (hreq ▸ hl)
                      have hmem_f : l' ∈ dL0.filter (fun l => l.var != piv) ++
                          dR0.filter (fun l => l.var != piv) :=
                        List.mem_append_left _ (List.mem_filter.mpr ⟨hl'0, bne_iff_ne.mpr hnpiv⟩)
                      obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_f
                      exact ⟨z, hz, ldLitSub_trans hll' hlz⟩
                obtain ⟨dK, hdK, happrox_dK⟩ := hdK_approx
                have happrox_cP :=
                  hs_eq ▸ ldClauseApprox_trans happrox_dK (hinvP.2.2.2.1 dK hdK).2.1
                exact ⟨hdL_inv.1, happrox_cP, hdL_inv.2.2.1, hdL_inv.2.2.2.1,
                  hdL_inv.2.2.2.2.1, ⟨dK, hdK, happrox_dK⟩⟩
            | true =>
                have hcore_R := (hlock_specs.2.2 hlk).symm.trans hdP
                have hdR_inv := hiR_ih.2.2.1 dP hcore_R
                obtain ⟨dR_old, hdR_old, happrox_dR⟩ := hdR_inv.2.2.2.2.2
                have hdK_approx : ∃ dK, (st[p]'hp_st).core = some dK ∧ ldClauseApprox dP dK := by
                  dsimp only [stP, stepRestrictLDState] at hlk
                  rw [hs_eq, hprev_core] at hlk
                  cases hprev_lk : (st[p]'hp_st).lock with
                  | some dir0 =>
                      have hdir0 : dir0 = true := by
                        rw [hprev_lk] at hlk
                        cases dir0 with
                        | false =>
                            exfalso
                            simp only [Bool.false_eq_true, ↓reduceIte] at hlk
                            cases hL'' : ((accP[iL]?.bind LDStepState.core)) <;>
                              simp [hL''] at hlk
                        | true => rfl
                      subst hdir0
                      have hst_p := hlockT_old hprev_lk
                      rw [hdR_old] at hst_p
                      exact ⟨dR_old, hst_p, happrox_dR⟩
                  | none =>
                      obtain ⟨_, dL0, dR0, _, hdR0, _, _, hdK0⟩ :=
                        hnone_old hprev_some hprev_lk
                      rw [hdR0] at hdR_old; injection hdR_old with hdR_eq
                      rcases hdR_eq with rfl
                      refine ⟨ldMergeClauses dL0 dR0 piv, hdK0, fun l hl => ?_⟩
                      obtain ⟨l', hl'0, hll'⟩ := happrox_dR l hl
                      have hnpiv : l'.var ≠ piv := by
                        intro hlv
                        by_cases hpiv_v₀ : piv = v₀
                        · have := hdR_inv.1 l hl
                          have hlv' : l.var = v₀ := hll'.1.trans (hlv.trans hpiv_v₀)
                          rw [hlv', hlev_v₀] at this; omega
                        · dsimp only [stP, stepRestrictLDState] at hdP
                          rw [hprev_lk] at hlk
                          rw [hs_eq, hprev_core, hprev_lk] at hdP
                          simp only [hpiv_v₀, ↓reduceIte, List.getElem?_eq_getElem hiL_acc,
                            List.getElem?_eq_getElem hiR_acc, Option.bind_some] at hlk hdP
                          have hnot_neg : ⟨piv, .neg⟩ ∉ dP := by
                            cases hR'' : (accP[iR]'hiR_acc).core with
                            | none => rw [hR''] at hcore_R; cases hcore_R
                            | some dR' =>
                                rw [hR''] at hcore_R; injection hcore_R with hdeq
                                rcases hdeq.symm with rfl
                                by_cases hneg' : (⟨piv, .neg⟩ ∈ dP)
                                · exfalso
                                  cases hL'' : (accP[iL]'hiL_acc).core with
                                  | none =>
                                      simp [hL'', hR'', decide_eq_true hneg'] at hlk
                                  | some dL' =>
                                      by_cases hpos' : (⟨piv, .pos⟩ ∈ dL') <;>
                                        simp [hL'', hR'', decide_eq_true hneg', hpos'] at hlk
                                · exact hneg'
                          obtain ⟨cr', hcr', hsr'⟩ := hdR_inv.2.1 l hl
                          have hc_neg := hcR_no_piv_diff cr' hcr' (by rw [← hsr'.1, hll'.1, hlv])
                          have hl_neg : l.pol = .neg :=
                            hsr'.2.elim (fun h => h.trans hc_neg) (fun hstar => by rw [hc_neg] at hstar; cases hstar)
                          have hreq : l = ⟨piv, .neg⟩ := by
                            cases l; dsimp at hll' hlv hl_neg; subst hl_neg
                            exact congrArg (fun v => LDLit.mk v .neg) (hll'.1.trans hlv)
                          exact hnot_neg (hreq ▸ hl)
                      have hmem_f : l' ∈ dL0.filter (fun l => l.var != piv) ++
                          dR0.filter (fun l => l.var != piv) :=
                        List.mem_append_right _ (List.mem_filter.mpr ⟨hl'0, bne_iff_ne.mpr hnpiv⟩)
                      obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_f
                      exact ⟨z, hz, ldLitSub_trans hll' hlz⟩
                obtain ⟨dK, hdK, happrox_dK⟩ := hdK_approx
                have happrox_cP :=
                  hs_eq ▸ ldClauseApprox_trans happrox_dK (hinvP.2.2.2.1 dK hdK).2.1
                exact ⟨hdR_inv.1, happrox_cP, hdR_inv.2.2.1, hdR_inv.2.2.2.1,
                  hdR_inv.2.2.2.2.1, ⟨dK, hdK, happrox_dK⟩⟩
        | none =>
            obtain ⟨hpiv_gt, dL, dR, hL', hR', _, _, hdP_eq⟩ := hlock_specs.1 hP_some hlk
            rw [hdP_eq] at hdP; injection hdP with hd_eq; subst hd_eq
            have hdL_inv := hiL_ih.2.2.1 dL hL'
            have hdR_inv := hiR_ih.2.2.1 dR hR'
            obtain ⟨dL_old, hdL_old, happrox_dL⟩ := hdL_inv.2.2.2.2.2
            obtain ⟨dR_old, hdR_old, happrox_dR⟩ := hdR_inv.2.2.2.2.2
            have hprev_lk : (st[p]'hp_st).lock = none := by
              cases hpl : (st[p]'hp_st).lock with
              | none => rfl
              | some dir0 =>
                  exfalso
                  dsimp only [stP, stepRestrictLDState] at hlk hP_some
                  rw [hs_eq, hprev_core, hpl] at hlk hP_some
                  cases dir0 with
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte,
                        List.getElem?_eq_getElem hiL_acc, Option.bind_some] at hlk hP_some
                      cases hL'' : (accP[iL]'hiL_acc).core with
                      | none => rw [hL''] at hP_some; simp at hP_some
                      | some _ => rw [hL''] at hlk; cases hlk
                  | true =>
                      simp only [↓reduceIte, List.getElem?_eq_getElem hiR_acc,
                        Option.bind_some] at hlk hP_some
                      cases hR'' : (accP[iR]'hiR_acc).core with
                      | none => rw [hR''] at hP_some; simp at hP_some
                      | some _ => rw [hR''] at hlk; cases hlk
            obtain ⟨_, dL0, dR0, hdL0, hdR0, _, _, hdK0⟩ := hnone_old hprev_some hprev_lk
            rw [hdL0] at hdL_old; injection hdL_old with hL0; rcases hL0 with rfl
            rw [hdR0] at hdR_old; injection hdR_old with hR0; rcases hR0 with rfl
            have happrox_dK : ldClauseApprox (ldMergeClauses dL dR piv)
                (ldMergeClauses dL0 dR0 piv) := by
              intro l hl
              by_cases hstar : l.pol = .star
              · rcases ((normLDClause_spec _).2.2 l hl).2.2 hstar with
                    ⟨a, ha, hav, hastar⟩ | ⟨a, ha, b₀, hb₀, hav, hbv, hab_ne⟩
                · rcases List.mem_append.mp ha with haL | haR
                  · obtain ⟨aL, hne⟩ := List.mem_filter.mp haL
                    obtain ⟨l', hl'0, hll'⟩ := happrox_dL a aL
                    have hls : l'.pol = .star := hll'.2.elim (fun h => h ▸ hastar) id
                    have hmem_l' : l' ∈ dL0.filter (fun x => x.var != piv) ++
                        dR0.filter (fun x => x.var != piv) :=
                      List.mem_append_left _ (List.mem_filter.mpr
                        ⟨hl'0, bne_iff_ne.mpr (hll'.1 ▸ bne_iff_ne.mp hne)⟩)
                    obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_l'
                    have hzs : z.pol = .star := hlz.2.elim (fun h => h ▸ hls) id
                    exact ⟨z, hz, hav.symm.trans (hll'.1.trans hlz.1), Or.inr hzs⟩
                  · obtain ⟨aR, hne⟩ := List.mem_filter.mp haR
                    obtain ⟨l', hl'0, hll'⟩ := happrox_dR a aR
                    have hls : l'.pol = .star := hll'.2.elim (fun h => h ▸ hastar) id
                    have hmem_l' : l' ∈ dL0.filter (fun x => x.var != piv) ++
                        dR0.filter (fun x => x.var != piv) :=
                      List.mem_append_right _ (List.mem_filter.mpr
                        ⟨hl'0, bne_iff_ne.mpr (hll'.1 ▸ bne_iff_ne.mp hne)⟩)
                    obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_l'
                    have hzs : z.pol = .star := hlz.2.elim (fun h => h ▸ hls) id
                    exact ⟨z, hz, hav.symm.trans (hll'.1.trans hlz.1), Or.inr hzs⟩
                · have hmap : ∀ (x y : LDLit),
                      x ∈ dL.filter (·.var != piv) → y ∈ dR.filter (·.var != piv) →
                      x.var = l.var → y.var = l.var → x.pol ≠ y.pol →
                      ∃ z ∈ ldMergeClauses dL0 dR0 piv, ldLitSub l z := by
                    intro x y hx hy hxv hyv hxy_ne
                    obtain ⟨hxL, hxn⟩ := List.mem_filter.mp hx
                    obtain ⟨hyR, hyn⟩ := List.mem_filter.mp hy
                    obtain ⟨x₀, hx₀, hxx₀⟩ := happrox_dL x hxL
                    obtain ⟨y₀, hy₀, hyy₀⟩ := happrox_dR y hyR
                    have hmem_x₀ : x₀ ∈ dL0.filter (fun z => z.var != piv) ++
                        dR0.filter (fun z => z.var != piv) :=
                      List.mem_append_left _ (List.mem_filter.mpr
                        ⟨hx₀, bne_iff_ne.mpr (hxx₀.1 ▸ bne_iff_ne.mp hxn)⟩)
                    have hmem_y₀ : y₀ ∈ dL0.filter (fun z => z.var != piv) ++
                        dR0.filter (fun z => z.var != piv) :=
                      List.mem_append_right _ (List.mem_filter.mpr
                        ⟨hy₀, bne_iff_ne.mpr (hyy₀.1 ▸ bne_iff_ne.mp hyn)⟩)
                    obtain ⟨z₁, hz₁, hxz⟩ := (normLDClause_spec _).2.1 x₀ hmem_x₀
                    obtain ⟨z₂, hz₂, hyz⟩ := (normLDClause_spec _).2.1 y₀ hmem_y₀
                    have hxz' := ldLitSub_trans hxx₀ hxz
                    have hyz' := ldLitSub_trans hyy₀ hyz
                    have hz_eq : z₁ = z₂ := eq_of_mem_ld_nodup (normLDClause_spec _).1 hz₁ hz₂
                      (hxz'.1.symm.trans (hxv.trans (hyv.symm.trans hyz'.1)))
                    subst hz_eq
                    have hzs : z₁.pol = .star := by
                      by_contra hns
                      exact hxy_ne ((hxz'.2.elim id (fun hs => absurd hs hns)).trans
                        (hyz'.2.elim id (fun hs => absurd hs hns)).symm)
                    exact ⟨z₁, hz₁, hxv.symm.trans hxz'.1, Or.inr hzs⟩
                  rcases List.mem_append.mp ha with haL | haR <;>
                    rcases List.mem_append.mp hb₀ with hbL | hbR
                  · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdL_inv.2.2.2.1
                      (List.mem_filter.mp haL).1 (List.mem_filter.mp hbL).1
                      (hav.trans hbv.symm))) hab_ne
                  · exact hmap a b₀ haL hbR hav hbv hab_ne
                  · exact hmap b₀ a hbL haR hbv hav hab_ne.symm
                  · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdR_inv.2.2.2.1
                      (List.mem_filter.mp haR).1 (List.mem_filter.mp hbR).1
                      (hav.trans hbv.symm))) hab_ne
              · obtain ⟨a, ha, rfl⟩ := ((normLDClause_spec _).2.2 l hl).2.1 hstar
                rcases List.mem_append.mp ha with haL | haR
                · obtain ⟨aL, hne⟩ := List.mem_filter.mp haL
                  obtain ⟨l', hl'0, hll'⟩ := happrox_dL a aL
                  have hmem_l' : l' ∈ dL0.filter (fun x => x.var != piv) ++
                      dR0.filter (fun x => x.var != piv) :=
                    List.mem_append_left _ (List.mem_filter.mpr
                      ⟨hl'0, bne_iff_ne.mpr (hll'.1 ▸ bne_iff_ne.mp hne)⟩)
                  obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_l'
                  exact ⟨z, hz, ldLitSub_trans hll' hlz⟩
                · obtain ⟨aR, hne⟩ := List.mem_filter.mp haR
                  obtain ⟨l', hl'0, hll'⟩ := happrox_dR a aR
                  have hmem_l' : l' ∈ dL0.filter (fun x => x.var != piv) ++
                      dR0.filter (fun x => x.var != piv) :=
                    List.mem_append_right _ (List.mem_filter.mpr
                      ⟨hl'0, bne_iff_ne.mpr (hll'.1 ▸ bne_iff_ne.mp hne)⟩)
                  obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_l'
                  exact ⟨z, hz, ldLitSub_trans hll' hlz⟩
            have happrox_cP : ldClauseApprox (ldMergeClauses dL dR piv)
                (LDStep.ldResolve piv iL iR qc).clause := by
              rw [← hs_eq]
              exact ldClauseApprox_trans happrox_dK (hinvP.2.2.2.1 _ hdK0).2.1
            refine ⟨fun l hl => ?_, happrox_cP, fun l hl hlev => ?_,
              (normLDClause_spec _).1, fun l hl hex => ?_, ⟨_, hdK0, happrox_dK⟩⟩
            · obtain ⟨a, ha, hav⟩ := ((normLDClause_spec _).2.2 l hl).1
              rcases List.mem_append.mp ha with haL | haR
              · exact hav ▸ hdL_inv.1 a (List.mem_filter.mp haL).1
              · exact hav ▸ hdR_inv.1 a (List.mem_filter.mp haR).1
            · by_contra hstar
              rcases ((normLDClause_spec _).2.2 l hl).2.2 hstar with
                  ⟨a, ha, hav, hastar⟩ | ⟨a, ha, b₀, hb₀, hav, hbv, hab_ne⟩
              · rcases List.mem_append.mp ha with haL | haR
                · exact hdL_inv.2.2.1 a (List.mem_filter.mp haL).1 (hav ▸ hlev) hastar
                · exact hdR_inv.2.2.1 a (List.mem_filter.mp haR).1 (hav ▸ hlev) hastar
              · have h_ne1 : ∀ (xL xR : LDLit),
                    xL ∈ dL.filter (·.var != piv) → xR ∈ dR.filter (·.var != piv) →
                    xL.var = l.var → xR.var = l.var → xL.pol ≠ xR.pol → False := by
                  intro xL xR hxL hxR hvL hvR hxne
                  obtain ⟨hxL', hxLn⟩ := List.mem_filter.mp hxL
                  obtain ⟨hxR', _⟩ := List.mem_filter.mp hxR
                  have hnpiv : l.var ≠ piv := hvL ▸ bne_iff_ne.mp hxLn
                  have hxL_ns := hdL_inv.2.2.1 xL hxL' (hvL ▸ hlev)
                  have hxR_ns := hdR_inv.2.2.1 xR hxR' (hvR ▸ hlev)
                  obtain ⟨cxL, hcxL, hsxL⟩ := hdL_inv.2.1 xL hxL'
                  obtain ⟨cxR, hcxR, hsxR⟩ := hdR_inv.2.1 xR hxR'
                  have hcond : isExistVar Φ.qprefix cxL.var = true ∨
                      levelOf Φ.qprefix cxL.var < levelOf Φ.qprefix piv := by
                    rw [← hsxL.1, hvL]
                    by_cases hex : isExistVar Φ.qprefix l.var = true
                    · exact Or.inl hex
                    · right
                      have hpiv_mem : piv ∈ prefixVars Φ.qprefix :=
                        mem_vars_of_quantOf_eq_some (by simpa [isExistVar] using hpiv_ex)
                      have hl_mem : l.var ∈ prefixVars Φ.qprefix := by
                        rw [← hvL, hsxL.1]; exact (hst_k iL hiL_steps).1.2.2 cxL hcxL
                      have hne_lev : levelOf Φ.qprefix l.var ≠ levelOf Φ.qprefix piv :=
                        fun heq => hnpiv (levelOf_inj_of_nodup Φ.wf_prefix hl_mem hpiv_mem heq)
                      omega
                  have hcc := hcompat_core cxL hcxL cxR hcxR
                    (by rw [← hsxL.1, ← hsxR.1, hvL, hvR]) (by rw [← hsxL.1, hvL]; exact hnpiv)
                    hcond
                  have p1 : xL.pol = cxL.pol := hsxL.2.elim id (fun h => absurd h hcc.1)
                  have p2 : xR.pol = cxR.pol := hsxR.2.elim id (fun h => absurd h hcc.2.1)
                  exact hxne (p1.trans (hcc.2.2.trans p2.symm))
                rcases List.mem_append.mp ha with haL | haR <;>
                  rcases List.mem_append.mp hb₀ with hbL | hbR
                · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdL_inv.2.2.2.1
                    (List.mem_filter.mp haL).1 (List.mem_filter.mp hbL).1
                    (hav.trans hbv.symm))) hab_ne
                · exact h_ne1 a b₀ haL hbR hav hbv hab_ne
                · exact h_ne1 b₀ a hbL haR hbv hav hab_ne.symm
                · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdR_inv.2.2.2.1
                    (List.mem_filter.mp haR).1 (List.mem_filter.mp hbR).1
                    (hav.trans hbv.symm))) hab_ne
            · by_contra hstar
              rcases ((normLDClause_spec _).2.2 l hl).2.2 hstar with
                  ⟨a, ha, hav, hastar⟩ | ⟨a, ha, b₀, hb₀, hav, hbv, hab_ne⟩
              · rcases List.mem_append.mp ha with haL | haR
                · exact hdL_inv.2.2.2.2.1 a (List.mem_filter.mp haL).1 (hav ▸ hex) hastar
                · exact hdR_inv.2.2.2.2.1 a (List.mem_filter.mp haR).1 (hav ▸ hex) hastar
              · have h_neE : ∀ (xL xR : LDLit),
                    xL ∈ dL.filter (·.var != piv) → xR ∈ dR.filter (·.var != piv) →
                    xL.var = l.var → xR.var = l.var → xL.pol ≠ xR.pol → False := by
                  intro xL xR hxL hxR hvL hvR hxne
                  obtain ⟨hxL', hxLn⟩ := List.mem_filter.mp hxL
                  obtain ⟨hxR', _⟩ := List.mem_filter.mp hxR
                  have hnpiv : l.var ≠ piv := hvL ▸ bne_iff_ne.mp hxLn
                  obtain ⟨cxL, hcxL, hsxL⟩ := hdL_inv.2.1 xL hxL'
                  obtain ⟨cxR, hcxR, hsxR⟩ := hdR_inv.2.1 xR hxR'
                  have hcc := hcompat_core cxL hcxL cxR hcxR
                    (by rw [← hsxL.1, ← hsxR.1, hvL, hvR]) (by rw [← hsxL.1, hvL]; exact hnpiv)
                    (Or.inl (by rw [← hsxL.1, hvL]; exact hex))
                  exact hxne ((hsxL.2.elim id (fun h => absurd h hcc.1)).trans
                    (hcc.2.2.trans (hsxR.2.elim id (fun h => absurd h hcc.2.1)).symm))
                rcases List.mem_append.mp ha with haL | haR <;>
                  rcases List.mem_append.mp hb₀ with hbL | hbR
                · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdL_inv.2.2.2.1
                    (List.mem_filter.mp haL).1 (List.mem_filter.mp hbL).1
                    (hav.trans hbv.symm))) hab_ne
                · exact h_neE a b₀ haL hbR hav hbv hab_ne
                · exact h_neE b₀ a hbL haR hbv hav hab_ne.symm
                · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdR_inv.2.2.2.1
                    (List.mem_filter.mp haR).1 (List.mem_filter.mp hbR).1
                    (hav.trans hbv.symm))) hab_ne
      refine ⟨fun _ _ _ h => (nomatch h), fun p' l' r' q' h => ?_, hdP_core,
        fun _ h => (nomatch h), ?_, fun hsome => ?_⟩
      · injection h with hp' hl' hr' hq'; subst hp' hl' hr' hq'
        exact ⟨hiL_lt, hiR_lt, hlock_specs⟩
      · intro hpm dK hdK hns
        have hprev_some : (st[p]'hp_st).core.isSome = true := by rw [hdK]; rfl
        have hres_one : ∀ (dP : LDClause), stP.core = some dP →
            ∃ dP', stP.core = some dP' ∧ ldClauseApprox dP' dK := by
          intro dP hdP
          obtain ⟨dK₁, hdK₁, happrox⟩ := (hdP_core dP hdP).2.2.2.2.2
          rw [hdK] at hdK₁; injection hdK₁ with heq; subst heq
          exact ⟨dP, hdP, happrox⟩
        cases hprev_lk : (st[p]'hp_st).lock with
        | some dir =>
            cases dir with
            | false =>
                have hdL := (hlockF_old hprev_lk).symm.trans hdK
                obtain ⟨dL', hdL', _⟩ :=
                  hiL_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiL_lt) hpm) dK hdL hns
                have hstP_core : stP.core = some dL' := by
                  dsimp only [stP, stepRestrictLDState]
                  rw [hs_eq, hdK, hprev_lk]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hiL_acc,
                    Option.bind_some, hdL']
                exact hres_one dL' hstP_core
            | true =>
                have hdR := (hlockT_old hprev_lk).symm.trans hdK
                obtain ⟨dR', hdR', _⟩ :=
                  hiR_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiR_lt) hpm) dK hdR hns
                have hstP_core : stP.core = some dR' := by
                  dsimp only [stP, stepRestrictLDState]
                  rw [hs_eq, hdK, hprev_lk]
                  simp only [↓reduceIte, List.getElem?_eq_getElem hiR_acc, Option.bind_some, hdR']
                exact hres_one dR' hstP_core
        | none =>
            obtain ⟨_, dL, dR, hdL, hdR, hpos, hneg, hdK_eq⟩ := hnone_old hprev_some hprev_lk
            rw [hdK] at hdK_eq; injection hdK_eq with hdK_eq'; subst hdK_eq'
            by_cases hpiv_v₀ : piv = v₀
            · cases hb : b with
              | false =>
                  have hnoL : noSatAt v₀ false dL := fun l hl hlv => by
                    have hndL := ((hst_k iL hiL_steps).2.2.2.1 dL hdL).2.2.2.1
                    have hleq := eq_of_mem_ld_nodup hndL hl hpos (hlv.trans hpiv_v₀.symm)
                    rw [hleq]; rfl
                  obtain ⟨dL', hdL', _⟩ :=
                    hiL_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiL_lt) hpm) dL hdL (hb ▸ hnoL)
                  have hstP_core : stP.core = some dL' := by
                    dsimp only [stP, stepRestrictLDState]
                    rw [hs_eq, hdK, hprev_lk, hpiv_v₀, hb]
                    simp only [↓reduceIte, Bool.false_eq_true, List.getElem?_eq_getElem hiL_acc,
                      Option.bind_some, hdL']
                  exact hres_one dL' hstP_core
              | true =>
                  have hnoR : noSatAt v₀ true dR := fun l hl hlv => by
                    have hndR := ((hst_k iR hiR_steps).2.2.2.1 dR hdR).2.2.2.1
                    have hleq := eq_of_mem_ld_nodup hndR hl hneg (hlv.trans hpiv_v₀.symm)
                    rw [hleq]; rfl
                  obtain ⟨dR', hdR', _⟩ :=
                    hiR_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiR_lt) hpm) dR hdR (hb ▸ hnoR)
                  have hstP_core : stP.core = some dR' := by
                    dsimp only [stP, stepRestrictLDState]
                    rw [hs_eq, hdK, hprev_lk, hpiv_v₀, hb]
                    simp only [↓reduceIte, List.getElem?_eq_getElem hiR_acc, Option.bind_some, hdR']
                  exact hres_one dR' hstP_core
            · have hdk_ns := (hinvP.2.2.2.1 (ldMergeClauses dL dR piv) hdK).2.2.1
              have noSat_side : ∀ (dSide : LDClause),
                  (∀ x ∈ dSide.filter (fun z => z.var != piv),
                    x ∈ dL.filter (fun z => z.var != piv) ++
                      dR.filter (fun z => z.var != piv)) →
                  noSatAt v₀ b dSide := fun dSide hmem_sub l hl hlv => by
                by_contra hsat
                have hmem_f : l ∈ dL.filter (·.var != piv) ++ dR.filter (·.var != piv) :=
                  hmem_sub l (List.mem_filter.mpr
                    ⟨hl, bne_iff_ne.mpr (fun heq => hpiv_v₀ (heq.symm.trans hlv))⟩)
                obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l hmem_f
                have hz_ns : z.pol ≠ .star := hdk_ns z hz (by rw [← hlz.1, hlv, hlev_v₀])
                have hz_eq : z = l := by
                  rcases z with ⟨vz, pz⟩
                  rcases l with ⟨vl, pl⟩
                  obtain ⟨hveq, hp⟩ := hlz
                  dsimp only at hveq hp; subst hveq
                  rcases hp with rfl | hbad
                  · rfl
                  · exact absurd hbad hz_ns
                exact hsat (hz_eq ▸ hns z hz (hlz.1.symm.trans hlv))
              have hnoL := noSat_side dL (fun _ hx => List.mem_append_left _ hx)
              have hnoR := noSat_side dR (fun _ hx => List.mem_append_right _ hx)
              obtain ⟨dL', hdL', _⟩ :=
                hiL_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiL_lt) hpm) dL hdL hnoL
              obtain ⟨dR', hdR', _⟩ :=
                hiR_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiR_lt) hpm) dR hdR hnoR
              have hsome_core : stP.core.isSome = true := by
                dsimp only [stP, stepRestrictLDState]
                rw [hs_eq, hdK, hprev_lk]
                simp only [hpiv_v₀, ↓reduceIte, List.getElem?_eq_getElem hiL_acc,
                  List.getElem?_eq_getElem hiR_acc, Option.bind_some, hdL', hdR']
                split <;> (try split) <;> simp
              obtain ⟨dP, hdP⟩ := Option.isSome_iff_exists.mp hsome_core
              exact hres_one dP hdP
      · have hax_par : ∀ {idx : Nat} (hi_lt : idx < p) (hi_acc : idx < accP.length)
            (hnon : (accP[idx]'hi_acc).core ≠ none),
            ∃ (j : Nat) (_hj : j ≤ p) (hj' : j < steps.length) (c : QClause),
              steps[j]'hj' = .axiomClause c ∧
              ((∃ (hj_p : j < p), (accP[j]'(ih_len ▸ hj_p)).core.isSome = true) ∨ j = p) := by
          intro idx hi_lt hi_acc hnon
          have hidx_take : idx < (steps.take p).length := by
            rw [List.length_take]; exact Nat.lt_min.mpr ⟨hi_lt, Nat.lt_trans hi_lt hp_lt⟩
          have hsome_idx : (accP[idx]'hi_acc).core.isSome = true := by
            cases hc : (accP[idx]'hi_acc).core with
            | none => exact absurd hc hnon
            | some _ => rfl
          obtain ⟨j, hji, hj1, _, c, hjc, hjs⟩ := ih_ax idx hidx_take hi_acc hsome_idx
          have hj_p : j < p := Nat.lt_of_le_of_lt hji hi_lt
          rw [List.getElem_take] at hjc
          exact ⟨j, Nat.le_of_lt hj_p, Nat.lt_trans hj_p hp_lt, c, hjc, Or.inl ⟨hj_p, hjs⟩⟩
        cases hlk : stP.lock with
        | some dir =>
            cases dir with
            | false =>
                rw [hlock_specs.2.1 hlk] at hsome
                exact hax_par hiL_lt hiL_acc (fun h => by rw [h] at hsome; cases hsome)
            | true =>
                rw [hlock_specs.2.2 hlk] at hsome
                exact hax_par hiR_lt hiR_acc (fun h => by rw [h] at hsome; cases hsome)
        | none =>
            obtain ⟨_, dL, _, hL', _, _, _, _⟩ := hlock_specs.1 hsome hlk
            exact hax_par hiL_lt hiL_acc (fun h => by rw [h] at hL'; cases hL')

/-- **Single-Round Transition (`t → t + 1`) for `restrictLDRound`:**
Restricting `v₀ := Φ.qprefix[t].2` (`levelOf Φ.qprefix v₀ = t`) to `b` preserves `ldRoundInv`
at `t + 1` and keeps `st'[m].core = some []` at the minimal empty step `m`. -/
theorem restrictLDRound_step {Φ : PCNF} {steps : List LDStep}
    (hv : ldStepsValid Φ [] steps = true)
    {t : Nat} (ht : t < Φ.qprefix.length) (a : QAssign) (b : Bool)
    {st : List LDStepState} (hst : ldRoundInv Φ t a steps st)
    {m : Nat} (hm : m < steps.length)
    (hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [])
    (hmin : ∀ j < m, ∀ sj, st[j]? = some sj → sj.core ≠ some [])
    (huniv_m : ∀ u₀ idx qc, steps[m]'hm = .univRed u₀ idx qc →
      levelOf Φ.qprefix u₀ ≤ t →
      ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ →
        noSatAt (Φ.qprefix[t]'ht).2 b d₀) :
    let v₀ := (Φ.qprefix[t]'ht).2
    let st' := restrictLDRound Φ.qprefix v₀ b steps st
    ldRoundInv Φ (t + 1) (updateAssign a v₀ b) steps st' ∧
    (∃ sm', st'[m]? = some sm' ∧ sm'.core = some []) := by
  intro v₀ st'
  obtain ⟨hst_len, hst_ax, hst_k⟩ := hst
  let f := fun acc (sp : LDStep × LDStepState) =>
    acc ++ [stepRestrictLDState Φ.qprefix v₀ b acc sp.1 sp.2]
  have hlen_zip : (steps.zip st).length = steps.length := by simp [hst_len]
  have hlen_st' : st'.length = steps.length := by
    dsimp only [st', restrictLDRound]
    rw [foldl_zip_append_length]; simp [hst_len]
  suffices hprefix : ∀ (prefixLen : Nat) (hle : prefixLen ≤ steps.length),
      let acc := ((steps.zip st).take prefixLen).foldl f []
      ∃ hlen_acc : acc.length = prefixLen,
      ldStateHasLiveAxiom (steps.take prefixLen) acc ∧
      (∀ (k : Nat) (hk : k < prefixLen),
        let hk_steps : k < steps.length := Nat.lt_of_lt_of_le hk hle
        let hk_st : k < st.length := hst_len ▸ hk_steps
        let sk := st[k]'hk_st
        let sk' := acc[k]'(hlen_acc ▸ hk)
        let cK := (steps[k]'hk_steps).clause
        (∀ u₀ idx qc, steps[k]'hk_steps = .univRed u₀ idx qc →
          ∃ hidx : idx < k,
            sk'.core = ((acc[idx]'(hlen_acc ▸ Nat.lt_trans hidx hk)).core.map fun d₀ =>
              d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
                decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var)))) ∧
        (∀ piv iL iR qc, steps[k]'hk_steps = .ldResolve piv iL iR qc →
          ∃ hiL : iL < k, ∃ hiR : iR < k,
            (sk'.core.isSome = true → sk'.lock = none → t + 1 ≤ levelOf Φ.qprefix piv ∧
              ∃ dL dR, (acc[iL]'(hlen_acc ▸ Nat.lt_trans hiL hk)).core = some dL ∧
                (acc[iR]'(hlen_acc ▸ Nat.lt_trans hiR hk)).core = some dR ∧
                ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
                sk'.core = some (ldMergeClauses dL dR piv)) ∧
            (sk'.lock = some false → sk'.core = (acc[iL]'(hlen_acc ▸ Nat.lt_trans hiL hk)).core) ∧
            (sk'.lock = some true → sk'.core = (acc[iR]'(hlen_acc ▸ Nat.lt_trans hiR hk)).core)) ∧
        (∀ dK', sk'.core = some dK' →
          (∀ l ∈ dK', t + 1 ≤ levelOf Φ.qprefix l.var) ∧
          ldClauseApprox dK' cK ∧
          (∀ l ∈ dK', levelOf Φ.qprefix l.var = t + 1 → l.pol ≠ .star) ∧
          (dK'.map LDLit.var).Nodup ∧
          (∀ l ∈ dK', isExistVar Φ.qprefix l.var = true → l.pol ≠ .star) ∧
          (∃ dK, sk.core = some dK ∧ ldClauseApprox dK' dK)) ∧
        (∀ c, steps[k]'hk_steps = .axiomClause c → sk'.core.isSome = true →
          (∀ ql ∈ c, levelOf Φ.qprefix ql.var < t + 1 →
            ql.eval (updateAssign a v₀ b) = false) ∧
          (∀ l ∈ normLDClause (ldClauseFromQClause c),
            t + 1 ≤ levelOf Φ.qprefix l.var → ∃ dK', sk'.core = some dK' ∧ l ∈ dK')) ∧
        (k ≤ m → ∀ dK, sk.core = some dK → noSatAt v₀ b dK →
          ∃ dK', sk'.core = some dK' ∧ ldClauseApprox dK' dK)) by
    have hfull := hprefix steps.length (Nat.le_refl _)
    have htake : (steps.zip st).take steps.length = steps.zip st := List.take_of_length_le (by omega)
    have htake_s : steps.take steps.length = steps := List.take_of_length_le (Nat.le_refl _)
    rw [htake, htake_s] at hfull
    rcases hfull with ⟨hfl, hfax, hk_full⟩
    refine ⟨⟨hlen_st', hfax, fun k hk => ?_⟩, ?_⟩
    · have h1 := hst_k k hk
      have h2 := hk_full k hk
      refine ⟨h1.1,
        fun u₀ idx qc h =>
          ⟨(h1.2.1 u₀ idx qc h).1, (h1.2.1 u₀ idx qc h).2.1, (h1.2.1 u₀ idx qc h).2.2.1,
           (h2.1 u₀ idx qc h).2⟩,
        fun piv iL iR qc h =>
          ⟨(h1.2.2.1 piv iL iR qc h).1, (h1.2.2.1 piv iL iR qc h).2.1,
           (h1.2.2.1 piv iL iR qc h).2.2.1, (h2.2.1 piv iL iR qc h).2.2⟩,
        fun dK' hdK' => ?_,
        h2.2.2.2.1⟩
      have hd := h2.2.2.1 dK' hdK'
      exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1⟩
    · obtain ⟨sm, hsm, hsm_core⟩ := hm_empty
      have hm_st : m < st.length := hst_len ▸ hm
      rw [List.getElem?_eq_getElem hm_st] at hsm
      injection hsm with hsm_eq
      rw [← hsm_eq] at hsm_core
      have hno : noSatAt v₀ b [] := fun _ hx => by cases hx
      obtain ⟨d', hd', happrox⟩ := (hk_full m hm).2.2.2.2 (Nat.le_refl _) [] hsm_core hno
      have hd'_nil : d' = [] := by
        cases d' with
        | nil => rfl
        | cons x xs => exfalso; obtain ⟨_, hy, _⟩ := happrox x List.mem_cons_self; cases hy
      rw [hd'_nil] at hd'
      exact ⟨_, List.getElem?_eq_getElem (by omega : m < st'.length), hd'⟩
  intro prefixLen
  induction prefixLen with
  | zero =>
      intro _
      exact ⟨rfl, fun _ hk => by simp at hk, fun _ hk => by cases hk⟩
  | succ p ih =>
      intro hle
      have hle_p : p ≤ steps.length := Nat.le_of_succ_le hle
      obtain ⟨ih_len, ih_ax, ih_k⟩ := ih hle_p
      have hp_lt : p < steps.length := Nat.lt_of_succ_le hle
      have hp_st : p < st.length := hst_len ▸ hp_lt
      have hp_zip : p < (steps.zip st).length := by omega
      have htake_succ : (steps.zip st).take (p + 1) =
          (steps.zip st).take p ++ [(steps[p]'hp_lt, st[p]'hp_st)] := by
        simp [list_take_succ_append (steps.zip st) hp_zip]
      let accP := ((steps.zip st).take p).foldl f []
      let stP := stepRestrictLDState Φ.qprefix v₀ b accP (steps[p]'hp_lt) (st[p]'hp_st)
      let accNext := accP ++ [stP]
      have hacc_eq : ((steps.zip st).take (p + 1)).foldl f [] = accNext := by
        rw [htake_succ, List.foldl_append]; rfl
      have hacc_p : accP.length = p := ih_len
      have hacc_len : accNext.length = p + 1 := by simp [accNext, hacc_p]
      have hstP_props := restrictLD_stepProps hv ht a b hst_len hst_k hm hp_lt hmin huniv_m
        ih_len ih_ax (fun k hk => ih_k k hk)
      have hacc_eq' : ((steps.zip st).take (p + 1)).foldl f [] = accNext := hacc_eq
      refine ⟨by rw [hacc_eq']; exact hacc_len, ?_, ?_⟩
      · intro k hk hsk hsome_k
        have hsk_next : k < accNext.length := hacc_eq' ▸ hsk
        have hsome_next : (accNext[k]'hsk_next).core.isSome = true := by
          have h1 : ∀ (l : List LDStepState) (hl : l = accNext) (hk1 : k < l.length),
              (l[k]'hk1).core.isSome = true → (accNext[k]'hsk_next).core.isSome = true := by
            intro l hl hk1 hs; subst hl; exact hs
          exact h1 _ hacc_eq' hsk hsome_k
        by_cases hkp : k < p
        · have hk_take : k < (steps.take p).length := by simp; omega
          have hk_acc : k < accP.length := by omega
          dsimp only [accNext] at hsome_next
          rw [List.getElem_append_left hk_acc] at hsome_next
          obtain ⟨j, hjk, hj1, hj2, c, hjc, hjs⟩ := ih_ax k hk_take hk_acc hsome_next
          have hj_take : j < (steps.take (p + 1)).length := by simp at hj1 ⊢; omega
          rw [List.getElem_take] at hjc
          have hj_acc_next : j < accNext.length := by simp [accNext]; omega
          have hj_res : j < (((steps.zip st).take (p + 1)).foldl f []).length := by
            rw [hacc_eq']; exact hj_acc_next
          refine ⟨j, hjk, hj_take, hj_res, c, by rw [List.getElem_take]; exact hjc, ?_⟩
          have h2 : ∀ (l : List LDStepState) (hl : accNext = l) (hk2 : j < l.length),
              (accNext[j]'hj_acc_next).core.isSome = true → (l[j]'hk2).core.isSome = true := by
            intro l hl hk2 hs; subst hl; exact hs
          exact h2 _ hacc_eq'.symm hj_res
            (by dsimp only [accNext]; rw [List.getElem_append_left hj2]; exact hjs)
        · have hkeq : k = p := by rw [List.length_take] at hk; omega
          rcases hkeq.symm with rfl
          have hsomeP : stP.core.isSome = true := by
            dsimp only [accNext] at hsome_next
            rw [List.getElem_append_right (Nat.le_of_eq hacc_p)] at hsome_next
            simpa [hacc_p] using hsome_next
          obtain ⟨j, hjp, hj', c, hjc, hcase⟩ := hstP_props.2.2.2.2.2 hsomeP
          have hj_take : j < (steps.take (p + 1)).length := by simp; omega
          have hj_acc_next : j < accNext.length := by simp [accNext]; omega
          have hj_res : j < (((steps.zip st).take (p + 1)).foldl f []).length := by
            rw [hacc_eq']; exact hj_acc_next
          refine ⟨j, hjp, hj_take, hj_res, c, by rw [List.getElem_take]; exact hjc, ?_⟩
          have hjs : (accNext[j]'hj_acc_next).core.isSome = true := by
            rcases hcase with ⟨hj_p, hjs0⟩ | hjp_eq
            · dsimp only [accNext]; rw [List.getElem_append_left (ih_len ▸ hj_p)]; exact hjs0
            · subst hjp_eq
              dsimp only [accNext]; rw [List.getElem_append_right (Nat.le_of_eq hacc_p)]
              simpa [hacc_p] using hsomeP
          have h2 : ∀ (l : List LDStepState) (hl : accNext = l) (hk2 : j < l.length),
              (accNext[j]'hj_acc_next).core.isSome = true → (l[j]'hk2).core.isSome = true := by
            intro l hl hk2 hs; subst hl; exact hs
          exact h2 _ hacc_eq'.symm hj_res hjs
      · intro k hk
        by_cases hkp : k < p
        · have hk_ih := ih_k k hkp
          have hk_acc : k < accP.length := ih_len ▸ hkp
          let accRes := ((steps.zip st).take (p + 1)).foldl f []
          have hget_acc : ∀ (x : Nat) (_hx : x ≤ k) (hx1 : x < accP.length)
              (hx2 : x < accRes.length),
              accRes[x]'hx2 = accP[x]'hx1 := by
            intro x _hx hx1 hx2
            have hget_eq : ∀ (l : List LDStepState) (hl : l = accNext) (hlx : x < l.length),
                l[x]'hlx = accP[x]'hx1 := by
              intro l hl hlx; subst hl
              dsimp only [accNext]; rw [List.getElem_append_left hx1]
            exact hget_eq accRes (show accRes = accNext from hacc_eq') hx2
          refine ⟨fun u₀ idx qc h => ?_, fun piv iL iR qc h => ?_,
            fun dK' hdK' => ?_, fun c hc hsome => ?_, fun hkm dK hdK hns => ?_⟩
          · obtain ⟨hidx, heq⟩ := hk_ih.1 u₀ idx qc h
            have hidx_acc : idx < accP.length := ih_len ▸ Nat.lt_trans hidx hkp
            refine ⟨hidx, ?_⟩
            rw [hget_acc k (Nat.le_refl _) hk_acc, hget_acc idx (Nat.le_of_lt hidx) hidx_acc]
            exact heq
          · obtain ⟨hiL, hiR, h1, h2, h3⟩ := hk_ih.2.1 piv iL iR qc h
            have hiL_acc : iL < accP.length := ih_len ▸ Nat.lt_trans hiL hkp
            have hiR_acc : iR < accP.length := ih_len ▸ Nat.lt_trans hiR hkp
            refine ⟨hiL, hiR, fun hsome hl => ?_, fun hl => ?_, fun hl => ?_⟩
            · rw [hget_acc k (Nat.le_refl _) hk_acc] at hsome hl ⊢
              rw [hget_acc iL (Nat.le_of_lt hiL) hiL_acc, hget_acc iR (Nat.le_of_lt hiR) hiR_acc]
              exact h1 hsome hl
            · rw [hget_acc k (Nat.le_refl _) hk_acc] at hl ⊢
              rw [hget_acc iL (Nat.le_of_lt hiL) hiL_acc]
              exact h2 hl
            · rw [hget_acc k (Nat.le_refl _) hk_acc] at hl ⊢
              rw [hget_acc iR (Nat.le_of_lt hiR) hiR_acc]
              exact h3 hl
          · rw [hget_acc k (Nat.le_refl _) hk_acc] at hdK'
            exact hk_ih.2.2.1 dK' hdK'
          · rw [hget_acc k (Nat.le_refl _) hk_acc] at hsome ⊢
            exact hk_ih.2.2.2.1 c hc hsome
          · rw [hget_acc k (Nat.le_refl _) hk_acc]
            exact hk_ih.2.2.2.2 hkm dK hdK hns
        · have hkeq : k = p := by omega
          rcases hkeq.symm with rfl
          let accRes := ((steps.zip st).take (p + 1)).foldl f []
          have hgetP : accRes[p]'(by dsimp only [accRes]; rw [hacc_eq']; exact hacc_len ▸ Nat.lt_succ_self p) =
              stP := by
            have hget_at : ∀ (l : List LDStepState) (hl : l = accNext) (hlt : p < l.length),
                l[p]'hlt = stP := by
              intro l hl hlt; subst hl
              dsimp only [accNext]
              rw [List.getElem_append_right (Nat.le_of_eq hacc_p)]
              simp [hacc_p]
            exact hget_at accRes (show accRes = accNext from hacc_eq') _
          have hget_sub : ∀ (x : Nat) (_hx : x < p) (hx1 : x < accP.length)
              (hx2 : x < accRes.length),
              accRes[x]'hx2 = accP[x]'hx1 := by
            intro x _hx hx1 hx2
            have hget_eq : ∀ (l : List LDStepState) (hl : l = accNext) (hlx : x < l.length),
                l[x]'hlx = accP[x]'hx1 := by
              intro l hl hlx; subst hl
              dsimp only [accNext]; rw [List.getElem_append_left hx1]
            exact hget_eq accRes (show accRes = accNext from hacc_eq') hx2
          refine ⟨fun u₀ idx qc h => ?_, fun piv iL iR qc h => ?_,
            fun dK' hdK' => ?_, fun c hc hsome => ?_, fun hkm dK hdK hns => ?_⟩
          · obtain ⟨hidx, heq⟩ := hstP_props.1 u₀ idx qc h
            refine ⟨hidx, ?_⟩
            rw [hgetP, hget_sub idx hidx (ih_len ▸ hidx)]
            exact heq
          · obtain ⟨hiL, hiR, h1, h2, h3⟩ := hstP_props.2.1 piv iL iR qc h
            refine ⟨hiL, hiR, fun hsome hl => ?_, fun hl => ?_, fun hl => ?_⟩
            · rw [hgetP] at hsome hl ⊢
              rw [hget_sub iL hiL (ih_len ▸ hiL), hget_sub iR hiR (ih_len ▸ hiR)]
              exact h1 hsome hl
            · rw [hgetP] at hl ⊢
              rw [hget_sub iL hiL (ih_len ▸ hiL)]
              exact h2 hl
            · rw [hgetP] at hl ⊢
              rw [hget_sub iR hiR (ih_len ▸ hiR)]
              exact h3 hl
          · rw [hgetP] at hdK'
            exact hstP_props.2.2.1 dK' hdK'
          · rw [hgetP] at hsome ⊢
            exact hstP_props.2.2.2.1 c hc hsome
          · rw [hgetP]
            exact hstP_props.2.2.2.2.1 hkm dK hdK hns

/-- In a duplicate-free prefix `P`, `quantOf P (P[t].2) = some (P[t].1)`. -/
theorem quantOf_getElem_eq {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} (ht : t < P.length) :
    quantOf P (P[t]'ht).2 = some (P[t]'ht).1 := by
  induction P generalizing t with
  | nil => cases ht
  | cons hd tl ih =>
      obtain ⟨hnotin, htnd⟩ := List.nodup_cons.mp hnd
      cases t with
      | zero => simp [quantOf]
      | succ t' =>
          have ht' : t' < tl.length := Nat.lt_of_succ_lt_succ ht
          have hne : (tl[t']'ht').2 ≠ hd.2 := fun heq =>
            hnotin (heq ▸ List.mem_map.mpr ⟨tl[t'], List.getElem_mem ht', rfl⟩)
          dsimp only [List.getElem_cons_succ, quantOf]
          simp only [hne, ↓reduceIte, ih htnd ht']

/-- Finding the minimal index `m < n` satisfying Boolean predicate `p` via `(List.range n).find? p`. -/
theorem list_range_find_min {n : Nat} {p : Nat → Bool}
    (hex : ∃ k < n, p k = true) :
    ∃ (m : Nat) (_hm : m < n), (List.range n).find? p = some m ∧ p m = true ∧
      ∀ j < m, p j = false := by
  have hsome : ((List.range n).find? p).isSome = true := by
    obtain ⟨k, hk, hpk⟩ := hex
    rw [List.find?_isSome]
    exact ⟨k, List.mem_range.mpr hk, hpk⟩
  obtain ⟨m, hm_eq⟩ := Option.isSome_iff_exists.mp hsome
  have hmem := List.find?_some hm_eq
  have hm_lt : m < n := List.mem_range.mp (List.mem_of_find?_eq_some hm_eq)
  obtain ⟨hpm, as, bs, hsplit, hprev⟩ := List.find?_eq_some_iff_append.mp hm_eq
  let rList := List.range n
  let comb := as ++ m :: bs
  have has_len : as.length = m := by
    by_cases hlt : as.length < n
    · have hidx := congrArg (·[as.length]?) hsplit
      have hr : rList[as.length]? = some as.length := by
        dsimp only [rList]; exact List.getElem?_range hlt
      have ha : comb[as.length]? = some m := by
        dsimp only [comb]; simp
      change rList[as.length]? = comb[as.length]? at hidx
      rw [hr, ha] at hidx
      exact Option.some.inj hidx
    · exfalso
      have hlen_eq : n = as.length + (bs.length + 1) := by
        simpa [List.length_range, List.length_append] using congrArg List.length hsplit
      omega
  refine ⟨m, hm_lt, hm_eq, hpm, fun j hjm => ?_⟩
  have hjin : j ∈ as := by
    have h1 := congrArg (·[j]?) hsplit
    have hj_lt_n : j < n := Nat.lt_trans hjm hm_lt
    have hr : rList[j]? = some j := by dsimp only [rList]; simp [hj_lt_n]
    have ha : comb[j]? = some (as[j]'(has_len ▸ hjm)) := by
      dsimp only [comb]
      rw [List.getElem?_append_left (has_len ▸ hjm), List.getElem?_eq_getElem (has_len ▸ hjm)]
    change rList[j]? = comb[j]? at h1
    rw [hr, ha] at h1
    injection h1 with hjeq
    rw [hjeq]
    exact List.getElem_mem (has_len ▸ hjm)
  exact Bool.eq_false_iff.mpr fun hpt => by
    have hp := hprev j hjin
    simp [hpt] at hp

/-- Auxiliary soundness induction over the remaining quantifier prefix `P_rem` at offset `t`:
following `runLDQResStrategyAux` keeps `ldRoundInv Φ t a π.steps st` and preserves `core = some []`
at the minimal empty step `m < π.steps.length`, terminating at a falsified matrix clause when
`P_rem = []`. -/
theorem ldQRes_strategy_aux_sound {Φ : PCNF} {π : LDQResProof Φ} (e : QAssign) :
    ∀ (P_rem : Prefix) (t : Nat) (a : QAssign) (st : List LDStepState),
      (∀ (i : Nat) (hi : i < P_rem.length),
        ∃ ht : t + i < Φ.qprefix.length, Φ.qprefix[t + i]'ht = P_rem[i]'hi) →
      t + P_rem.length = Φ.qprefix.length →
      ldRoundInv Φ t a π.steps st →
      (∃ (m : Nat) (_hm : m < π.steps.length), ∃ sm, st[m]? = some sm ∧ sm.core = some []) →
      (∀ v ∈ prefixVars Φ.qprefix, levelOf Φ.qprefix v < t →
        a v = (extractLDQResStrategy π).playAssign e v) →
      (∀ u, quantOf P_rem u = some .univ →
        (extractLDQResStrategy π).resp u e =
          runLDQResStrategyAux Φ.qprefix π.steps P_rem st u e) →
      evalMatrix Φ.matrix ((extractLDQResStrategy π).playAssign e) = false := by
  intro P_rem
  induction P_rem with
  | nil =>
      intro t a st _ hlen hinv hm_ex hagree _
      simp only [List.length_nil, Nat.add_zero] at hlen
      obtain ⟨m, hm, sm, hsm, hsm_core⟩ := hm_ex
      have hm_st : m < st.length := hinv.1 ▸ hm
      have hsm_some : (st[m]'hm_st).core.isSome = true := by
        rw [List.getElem?_eq_getElem hm_st] at hsm
        injection hsm with heq; rw [heq, hsm_core]; rfl
      obtain ⟨j, _, hj', hj'', c, hjc, hjs⟩ := hinv.2.1 m hm hm_st hsm_some
      have hj_val := ldStepsValid_indexed π.valid j hj'
      rw [hjc] at hj_val
      simp only [LDStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hj_val
      have hc_ax := (hinv.2.2 j hj').2.2.2.2 c hjc hjs
      have hc_false : QClause.eval c a = false := by
        rw [QClause.eval_eq_false_iff]
        intro ql hql
        have hql_mem : ql.var ∈ prefixVars Φ.qprefix := Φ.wf_matrix c hj_val.1 ql hql
        have hlt : levelOf Φ.qprefix ql.var < t :=
          hlen ▸ levelOf_lt_length_iff_mem_vars.mpr hql_mem
        exact hc_ax.1 ql hql hlt
      have heq_eval := evalMatrix_congr (matrix := Φ.matrix)
        (a₁ := (extractLDQResStrategy π).playAssign e) (a₂ := a) fun c' hc' l hl => by
          have hmem := Φ.wf_matrix c' hc' l hl
          have hlt := hlen ▸ levelOf_lt_length_iff_mem_vars.mpr hmem
          exact (hagree l.var hmem hlt).symm
      rw [heq_eval, evalMatrix_eq_false_iff]
      exact ⟨c, hj_val.1, hc_false⟩
  | cons hd tl ih =>
      intro t a st hmatch hlen hinv hm_ex hagree hresp
      obtain ⟨ht0, hq0⟩ := hmatch 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at ht0 hq0
      have hmatch_tl : ∀ (i : Nat) (hi : i < tl.length),
          ∃ ht : (t + 1) + i < Φ.qprefix.length, Φ.qprefix[(t + 1) + i]'ht = tl[i]'hi := by
        intro i hi
        obtain ⟨ht', hq'⟩ := hmatch (i + 1) (Nat.succ_lt_succ hi)
        exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hq'⟩
      have hlen_tl : (t + 1) + tl.length = Φ.qprefix.length := by
        simp only [List.length_cons] at hlen; omega
      let pMin : Nat → Bool := fun k =>
        match st[k]? with
        | some sk => decide (sk.core = some [])
        | none => false
      have hex_pMin : ∃ k < π.steps.length, pMin k = true := by
        obtain ⟨m₀, hm₀, sm₀, hsm₀, hc₀⟩ := hm_ex
        exact ⟨m₀, hm₀, by simp [pMin, hsm₀, hc₀]⟩
      obtain ⟨m, hm, hfind_m, hpm_true, hmin_lt⟩ := list_range_find_min hex_pMin
      have hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [] := by
        dsimp only [pMin] at hpm_true
        cases hsm : st[m]? with
        | none => rw [hsm] at hpm_true; cases hpm_true
        | some sm => rw [hsm] at hpm_true; exact ⟨sm, rfl, decide_eq_true_eq.mp hpm_true⟩
      have hmin_props : ∀ j < m, ∀ sj, st[j]? = some sj → sj.core ≠ some [] := by
        intro j hjm sj hsj hbad
        have hf := hmin_lt j hjm
        dsimp only [pMin] at hf
        rw [hsj] at hf; simp [hbad] at hf
      let v₀ := (Φ.qprefix[t]'ht0).2
      have hv₀_eq : hd.2 = v₀ := by rw [← hq0]
      have hlev_v₀ : levelOf Φ.qprefix v₀ = t := levelOf_getElem_eq Φ.wf_prefix ht0
      have hv₀_mem : v₀ ∈ prefixVars Φ.qprefix :=
        List.mem_map.mpr ⟨Φ.qprefix[t], List.getElem_mem ht0, rfl⟩
      have hv₀_quant : quantOf Φ.qprefix v₀ = some hd.1 := by
        have h1 := quantOf_getElem_eq Φ.wf_prefix ht0
        exact h1.trans (congrArg (fun x => some x.1) hq0)
      have htl_ne_v₀ : ∀ u, quantOf tl u = some .univ → u ≠ hd.2 := by
        intro u hu heq
        have hu_mem : u ∈ prefixVars tl := mem_vars_of_quantOf_eq_some hu
        rcases List.mem_map.mp hu_mem with ⟨⟨q', u'⟩, hmem_tl, rfl⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem_tl
        obtain ⟨ht_idx, hq_idx⟩ := hmatch_tl idx hidx
        have hlev_idx : levelOf Φ.qprefix (Φ.qprefix[t + 1 + idx]'ht_idx).2 = t + 1 + idx :=
          levelOf_getElem_eq Φ.wf_prefix ht_idx
        have hvar_eq : (Φ.qprefix[t + 1 + idx]'ht_idx).2 = hd.2 := by
          rw [hq_idx, hidx_eq]; exact heq
        have hlev_eq := congrArg (levelOf Φ.qprefix) (hvar_eq.trans hv₀_eq)
        rw [hlev_idx, hlev_v₀] at hlev_eq
        omega
      cases hq : hd.1 with
      | exist =>
          let b := e v₀
          let st' := restrictLDRound Φ.qprefix v₀ b π.steps st
          have huniv_m : ∀ u₀ idx qc, π.steps[m]'hm = .univRed u₀ idx qc →
              levelOf Φ.qprefix u₀ ≤ t →
              ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ → noSatAt v₀ b d₀ := by
            intro u₀ idx qc hm_eq _ st₀ d₀ hst₀ hd₀ l hl hlv
            have hidx_inv := (hinv.2.2 m hm).2.1 u₀ idx qc hm_eq
            have hi_st : idx < st.length := hinv.1 ▸ Nat.lt_trans hidx_inv.1 hm
            have hm_st : m < st.length := hinv.1 ▸ hm
            have hcore_m : (st[m]'hm_st).core = some [] := by
              obtain ⟨sm', hsm', hc'⟩ := hm_empty
              rw [List.getElem?_eq_getElem hm_st] at hsm'
              injection hsm' with hmeq; rw [hmeq]; exact hc'
            have hcore_idx : (st[idx]'hi_st).core = some d₀ := by
              rw [List.getElem?_eq_getElem hi_st] at hst₀
              injection hst₀ with hieq; rw [hieq]; exact hd₀
            have hfilt_eq : d₀.filter (fun l' => !(isUnivVar Φ.qprefix l'.var &&
                decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l'.var))) = [] := by
              have h1 := hidx_inv.2.2.2
              rw [hcore_m, hcore_idx] at h1
              exact Option.some.inj h1.symm
            have hne_u₀ : isExistVar Φ.qprefix v₀ = true := by
              simp [isExistVar, hv₀_quant, hq]
            have hnot_u : isUnivVar Φ.qprefix l.var = false := by
              have hqe : quantOf Φ.qprefix l.var = some .exist := by
                rw [hlv]; exact hv₀_quant.trans (congrArg some hq)
              simp [isUnivVar, hqe]
            have hsurv : l ∈ d₀.filter (fun l' => !(isUnivVar Φ.qprefix l'.var &&
                decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l'.var))) :=
              List.mem_filter.mpr ⟨hl, by simp [hnot_u]⟩
            rw [hfilt_eq] at hsurv
            cases hsurv
          have hstep := restrictLDRound_step π.valid ht0 a b hinv hm hm_empty hmin_props huniv_m
          refine ih (t + 1) (updateAssign a v₀ b) st' hmatch_tl hlen_tl hstep.1
            ⟨m, hm, hstep.2⟩ ?_ ?_
          · intro v hv hlt
            by_cases hvv₀ : v = v₀
            · subst hvv₀
              simp only [updateAssign_self, UnivStrategy.playAssign, hv₀_quant, hq]
              rfl
            · have hlt_t : levelOf Φ.qprefix v < t := by
                have hne_t : levelOf Φ.qprefix v ≠ t := fun heq =>
                  hvv₀ (levelOf_inj_of_nodup Φ.wf_prefix hv hv₀_mem (heq.trans hlev_v₀.symm))
                omega
              rw [updateAssign_ne _ hvv₀]
              exact hagree v hv hlt_t
          · intro u hu
            have hne_hd : u ≠ hd.2 := htl_ne_v₀ u hu
            have hu_cons : quantOf (hd :: tl) u = some .univ := by
              rcases hd with ⟨q1, w1⟩
              simp only [quantOf, hne_hd, ↓reduceIte]; exact hu
            have h1 := hresp u hu_cons
            rcases hd with ⟨q1, w1⟩
            dsimp only at hq hv₀_eq
            subst hq
            dsimp only [st', b]
            simpa only [runLDQResStrategyAux, ← hv₀_eq, hne_hd] using h1
      | univ =>
          let b := evalLDQResDecision Φ.qprefix π.steps st v₀
          let st' := restrictLDRound Φ.qprefix v₀ b π.steps st
          have huniv_m : ∀ u₀ idx qc, π.steps[m]'hm = .univRed u₀ idx qc →
              levelOf Φ.qprefix u₀ ≤ t →
              ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ → noSatAt v₀ b d₀ := by
            intro u₀ idx qc hm_eq hle_u₀ st₀ d₀ hst₀ hd₀ l hl hlv
            have hidx_inv := (hinv.2.2 m hm).2.1 u₀ idx qc hm_eq
            have hd₀_inv := (hinv.2.2 idx (Nat.lt_trans hidx_inv.1 hm)).2.2.2.1 d₀
              (by
                have hi_st : idx < st.length := hinv.1 ▸ Nat.lt_trans hidx_inv.1 hm
                rw [List.getElem?_eq_getElem hi_st] at hst₀
                injection hst₀ with heq; rw [heq]; exact hd₀)
            have hns_t : l.pol ≠ .star := hd₀_inv.2.2.1 l hl (hlv ▸ hlev_v₀)
            have hb_eq : b = !decide (⟨v₀, .pos⟩ ∈ d₀) := by
              dsimp only [b, evalLDQResDecision]
              rw [hfind_m]; dsimp only
              rw [List.getElem?_eq_getElem hm, hm_eq]; dsimp only
              have hcond : decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix v₀) = true :=
                decide_eq_true (by rw [hlev_v₀]; exact hle_u₀)
              simp only [hcond, ↓reduceIte]
              rw [hst₀, Option.bind_some, hd₀]
            rw [hb_eq]
            by_cases hpos : ⟨v₀, .pos⟩ ∈ d₀
            · have hleq := eq_of_mem_ld_nodup hd₀_inv.2.2.2.1 hl hpos hlv
              simp [hpos, hleq, ldLitSat]
            · have hneg : l = ⟨v₀, .neg⟩ := by
                cases l with | mk lv lp =>
                dsimp only at hlv hns_t
                subst hlv
                cases lp with
                | pos => exact absurd hl hpos
                | neg => rfl
                | star => exact absurd rfl hns_t
              simp [hpos, hneg, ldLitSat]
          have hstep := restrictLDRound_step π.valid ht0 a b hinv hm hm_empty hmin_props huniv_m
          refine ih (t + 1) (updateAssign a v₀ b) st' hmatch_tl hlen_tl hstep.1
            ⟨m, hm, hstep.2⟩ ?_ ?_
          · intro v hv hlt
            by_cases hvv₀ : v = v₀
            · subst hvv₀
              have hq_cons : quantOf (hd :: tl) v₀ = some .univ := by
                rcases hd with ⟨q1, w1⟩
                dsimp only at hq hv₀_eq
                subst hq; simp [quantOf, hv₀_eq]
              have hr := hresp v₀ hq_cons
              have hb_resp : (extractLDQResStrategy π).resp v₀ e = b := by
                rw [hr]
                rcases hd with ⟨q1, w1⟩
                dsimp only at hq hv₀_eq
                subst hq
                simp [runLDQResStrategyAux, ← hv₀_eq, b]
              simp only [updateAssign_self, UnivStrategy.playAssign, hv₀_quant, hq,
                beq_self_eq_true, ↓reduceIte]
              exact hb_resp.symm
            · have hlt_t : levelOf Φ.qprefix v < t := by
                have hne_t : levelOf Φ.qprefix v ≠ t := fun heq =>
                  hvv₀ (levelOf_inj_of_nodup Φ.wf_prefix hv hv₀_mem (heq.trans hlev_v₀.symm))
                omega
              rw [updateAssign_ne _ hvv₀]
              exact hagree v hv hlt_t
          · intro u hu
            have hne_hd : u ≠ hd.2 := htl_ne_v₀ u hu
            have hu_cons : quantOf (hd :: tl) u = some .univ := by
              rcases hd with ⟨q1, w1⟩
              simp only [quantOf, hne_hd, ↓reduceIte]; exact hu
            have h1 := hresp u hu_cons
            rcases hd with ⟨q1, w1⟩
            dsimp only at hv₀_eq
            subst hq
            have hneq_u : u ≠ w1 := hne_hd
            dsimp only [st', b]
            simpa only [runLDQResStrategyAux, ← hv₀_eq, hneq_u, ↓reduceIte] using h1

/-- **Soundness and Polynomial-Time Causal Strategy Extraction (`LD-Q-Res`):**
Any `LD-Q-Res` refutation `π : LDQResProof Φ` constructively yields a winning countermodel
strategy `extractLDQResStrategy π` falsifying `Φ` against every existential assignment `e`. -/
theorem ldQRes_extracts_winning_strategy {Φ : PCNF} (π : LDQResProof Φ) :
    (extractLDQResStrategy π).falsifies := by
  intro e
  have hinit := initLDState_inv π.valid (fun _ => false)
  obtain ⟨stL, hstL, hcoreL⟩ := hinit.2 π.nonempty π.concludes_empty
  have hm_lt : π.steps.length - 1 < π.steps.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos
  exact ldQRes_strategy_aux_sound e Φ.qprefix 0 (fun _ => false) (initLDState Φ.qprefix π.steps)
    (fun i hi => ⟨by omega, by simp⟩) (by simp) hinit.1 ⟨π.steps.length - 1, hm_lt, stL, hstL, hcoreL⟩
    (fun _ _ hlt => False.elim (Nat.not_lt_zero _ hlt)) (fun _ _ => rfl)

/-- **Unconditional Soundness of `LD-Q-Res`:**
Every valid `LDQResProof Φ` certifies `evalPCNF Φ = false`. -/
theorem ldQRes_sound {Φ : PCNF} (π : LDQResProof Φ) : evalPCNF Φ = false :=
  (evalPCNF_eq_false_iff_exists_strategy Φ).mpr
    ⟨extractLDQResStrategy π, ldQRes_extracts_winning_strategy π⟩

end PNP.LongDistanceQResCore
