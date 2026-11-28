import PNP.ExtendedFregeTFNPWitnessing

/-!
# Propositional Reflection Principles for Extended Frege (Core)

This module develops the constructive propositional core of Cook (1975) and Krajíček–Pudlák (1989)
for propositional reflection principles `RFN(P)` and self-reflection of Extended Frege (`EF`):

1. **Cost-Indexed Hilbert Calculus with Sharing (`Der`) & Choice-Free Compiler (`Der.toEFDeriv`):**
   A lightweight Hilbert calculus supporting shared lemmas (`Der.cut`), deduction (`Der.ded`),
   replaying derivations under substitutions (`replay`), and compiling directly into
   `ExtendedFregeTFNPWitnessing.EFDeriv` using only `[propext, Quot.sound]`.
2. **Propositional Reflection Principles (`rfnFormula P n m`) & Soundness Equivalence
   (`rfnFormula_tautology_iff_sound`):** For any circuit-presented propositional proof system
   `P : CircuitProofSystem`, constructs the propositional reflection formula
   `V_P(φ, π) → EvalCirc(φ, α)` over a universal Boolean formula/circuit evaluator `evalFormCirc`
   and proves constructively that `rfnFormula P n m` is a tautology for all `n, m` if and only if
   `P` is sound (`P.Sound`).
3. **Universal Circuit Evaluation in `EF` (`ef_proves_eval_universal_circuit`):** Proves inside
   `EF` the inductive gate-evaluation laws for variables, implications, extensions, and falsum,
   together with soundness of the Frege axiom schemes `K`, `S`, double negation, and modus ponens.
4. **Cook (1975) / Krajíček–Pudlák (1989) Self-Reflection of `EF`
   (`ef_proves_own_reflection_poly_size`, `ef_proves_own_reflection_cubic`):** Formalizes the
   concrete coded Extended Frege verifier `efVerifierCirc n m` (`efCodeSystem`) and constructs an
   explicit polynomial-size (`≤ 15000000 * (n + m + 2) ^ 3`) `EFDeriv` of
   `rfnFormula efCodeSystem n m` by extending the assignment `α` across extension definitions in
   topological order and proving by induction that every proof line evaluates to `true`.

All declarations in this module are proved constructively using only `[propext, Quot.sound]`
with zero `Classical.choice` and zero `sorry`.
-/

set_option linter.unusedSectionVars false

namespace PNP.EFReflectionPrinciple

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 1: A Cost-Indexed Hilbert Calculus with Shared Lemmas (`Der`) -/

/-- `Der T Γ φ c`: the formula `φ` has a Hilbert-style derivation of at most `c` proof lines from
the theory `T` (lines available by a single primitive step), the Frege axiom schemes `K`, `S`,
double-negation elimination, and modus ponens, given that every formula of the context `Γ` has
already been derived. The `cut` rule records sharing: a lemma is derived once and then used as
a context formula at unit cost. -/
inductive Der {W : Nat} (T : FregeFormula W → Prop) :
    (FregeFormula W → Prop) → FregeFormula W → Nat → Prop
  | thy {Γ : FregeFormula W → Prop} {φ : FregeFormula W} : T φ → Der T Γ φ 1
  | asm {Γ : FregeFormula W → Prop} {φ : FregeFormula W} : Γ φ → Der T Γ φ 1
  | axK {Γ : FregeFormula W → Prop} (φ ψ : FregeFormula W) : Der T Γ (.imp φ (.imp ψ φ)) 1
  | axS {Γ : FregeFormula W → Prop} (φ ψ χ : FregeFormula W) :
      Der T Γ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) 1
  | axDN {Γ : FregeFormula W → Prop} (φ : FregeFormula W) : Der T Γ (.imp φ.neg.neg φ) 1
  | mp {Γ : FregeFormula W → Prop} {φ ψ : FregeFormula W} {c₁ c₂ : Nat} :
      Der T Γ φ c₁ → Der T Γ (.imp φ ψ) c₂ → Der T Γ ψ (c₁ + c₂ + 1)
  | cut {Γ : FregeFormula W → Prop} {φ ψ : FregeFormula W} {c₁ c₂ : Nat} :
      Der T Γ φ c₁ → Der T (fun x => x = φ ∨ Γ x) ψ c₂ → Der T Γ ψ (c₁ + c₂)
  | le {Γ : FregeFormula W → Prop} {φ : FregeFormula W} {c c' : Nat} :
      Der T Γ φ c → c ≤ c' → Der T Γ φ c'

namespace Der

variable {W : Nat} {T T' Γ Γ' : FregeFormula W → Prop}

/-- Monotonicity of `Der` in the theory and the context: every theory or context formula of the
source may be re-read as a theory or context formula of the target at the same unit cost. -/
theorem mono {φ : FregeFormula W} {c : Nat} (h : Der T Γ φ c) :
    ∀ {Γ' : FregeFormula W → Prop}, (∀ γ, T γ → T' γ ∨ Γ' γ) → (∀ γ, Γ γ → T' γ ∨ Γ' γ) →
      Der T' Γ' φ c := by
  induction h with
  | thy t => intro Γ' hT _; exact (hT _ t).elim Der.thy Der.asm
  | asm g => intro Γ' _ hΓ; exact (hΓ _ g).elim Der.thy Der.asm
  | axK φ ψ => intro Γ' _ _; exact Der.axK φ ψ
  | axS φ ψ χ => intro Γ' _ _; exact Der.axS φ ψ χ
  | axDN φ => intro Γ' _ _; exact Der.axDN φ
  | mp _ _ ih₁ ih₂ => intro Γ' hT hΓ; exact Der.mp (ih₁ hT hΓ) (ih₂ hT hΓ)
  | cut _ _ ih₁ ih₂ =>
      intro Γ' hT hΓ
      refine Der.cut (ih₁ hT hΓ) (ih₂ (fun γ t => (hT γ t).imp id Or.inr) (fun γ g => ?_))
      rcases g with rfl | g
      · exact Or.inr (Or.inl rfl)
      · exact (hΓ γ g).imp id Or.inr
  | le _ hle ih => intro Γ' hT hΓ; exact Der.le (ih hT hΓ) hle

/-- Context weakening for `Der`. -/
theorem wk {φ : FregeFormula W} {c : Nat} (h : Der T Γ φ c) (hΓ : ∀ γ, Γ γ → Γ' γ) :
    Der T Γ' φ c :=
  h.mono (fun _ t => Or.inl t) (fun γ g => Or.inr (hΓ γ g))

/-- Weakening of `Der` by one additional context formula. -/
theorem wk1 {φ ψ : FregeFormula W} {c : Nat} (h : Der T Γ φ c) :
    Der T (fun x => x = ψ ∨ Γ x) φ c :=
  h.wk (fun _ g => Or.inr g)

/-- The identity implication `φ → φ` in five lines. -/
theorem idI (φ : FregeFormula W) : Der T Γ (.imp φ φ) 5 :=
  Der.mp (Der.axK φ φ) (Der.mp (Der.axK φ (.imp φ φ)) (Der.axS φ (.imp φ φ) φ))

/-- Weakening of a derived formula by an arbitrary antecedent: from `φ` derive `ψ → φ`. -/
theorem weak {φ : FregeFormula W} {c : Nat} (h : Der T Γ φ c) (ψ : FregeFormula W) :
    Der T Γ (.imp ψ φ) (c + 2) :=
  Der.mp h (Der.axK φ ψ)

/-- Generalized deduction theorem for `Der`: a derivation whose context formulas are the
discharged hypothesis `H`, formulas available in guarded form `H → γ`, or formulas available
outright becomes a derivation of `H → X` with a fivefold line count. -/
theorem dedAux {Γ₁ : FregeFormula W → Prop} {X : FregeFormula W} {c : Nat} (h : Der T Γ₁ X c)
    (H : FregeFormula W) :
    ∀ {Γ₂ : FregeFormula W → Prop}, (∀ γ, Γ₁ γ → γ = H ∨ Γ₂ (.imp H γ) ∨ Γ₂ γ) →
      Der T Γ₂ (.imp H X) (5 * c) := by
  induction h with
  | thy t => intro Γ₂ _; exact Der.le (Der.weak (Der.thy t) H) (by omega)
  | @asm Γ₁ φ g =>
      intro Γ₂ hΓ
      rcases hΓ φ g with rfl | g' | g'
      · exact Der.le (Der.idI φ) (by omega)
      · exact Der.le (Der.asm g') (by omega)
      · exact Der.le (Der.weak (Der.asm g') H) (by omega)
  | axK φ ψ => intro Γ₂ _; exact Der.le (Der.weak (Der.axK φ ψ) H) (by omega)
  | axS φ ψ χ => intro Γ₂ _; exact Der.le (Der.weak (Der.axS φ ψ χ) H) (by omega)
  | axDN φ => intro Γ₂ _; exact Der.le (Der.weak (Der.axDN φ) H) (by omega)
  | @mp Γ₁ φ ψ c₁ c₂ _ _ ih₁ ih₂ =>
      intro Γ₂ hΓ
      exact Der.le (Der.mp (ih₁ hΓ) (Der.mp (ih₂ hΓ) (Der.axS H φ ψ))) (by omega)
  | @cut Γ₁ φ ψ c₁ c₂ _ _ ih₁ ih₂ =>
      intro Γ₂ hΓ
      refine Der.le (Der.cut (ih₁ hΓ) (ih₂ (fun γ g => ?_))) (by omega)
      rcases g with rfl | g
      · exact Or.inr (Or.inl (Or.inl rfl))
      · rcases hΓ γ g with rfl | g' | g'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr g'))
        · exact Or.inr (Or.inr (Or.inr g'))
  | le _ hle ih => intro Γ₂ hΓ; exact Der.le (ih hΓ) (by omega)

/-- Deduction theorem for `Der`: discharging the most recent context formula `H` multiplies the
line count by five. -/
theorem ded {H X : FregeFormula W} {c : Nat} (h : Der T (fun x => x = H ∨ Γ x) X c) :
    Der T Γ (.imp H X) (5 * c) :=
  h.dedAux H (fun _ g => g.elim Or.inl (fun g' => Or.inr (Or.inr g')))

end Der

/-! ## Section 2: Interpreting `Der` Inside Extended Frege and Replaying `EFDeriv` -/

section Interp

variable {n m : Nat} {hyps : List (FregeFormula n)} {D : List (FregeFormula (n + m))}

/-- Primitive lines of an Extended Frege derivation with hypotheses `hyps` and extension
definitions `D`: lifted hypotheses and the two halves `e_i → D_i`, `D_i → e_i` of each extension
axiom. Each is available by a single `EFStep`. -/
inductive Prim (hyps : List (FregeFormula n)) (D : List (FregeFormula (n + m))) :
    FregeFormula (n + m) → Prop
  | hyp {h : FregeFormula n} : h ∈ hyps → Prim hyps D (liftFormula m h)
  | extFwd (i : Nat) (hi : i < m) (hl : i < D.length) :
      Prim hyps D ((FregeFormula.var ⟨n + i, Nat.add_lt_add_left hi n⟩).imp (D.getD i .falsum))
  | extBwd (i : Nat) (hi : i < m) (hl : i < D.length) :
      Prim hyps D ((D.getD i .falsum).imp (.var ⟨n + i, Nat.add_lt_add_left hi n⟩))

/-- The builder `b'` retains every line of the builder `b` at the same index. -/
def Keeps (b b' : EFBuilder hyps D) : Prop :=
  ∀ k χ, b.HasLine k χ → b'.HasLine k χ

/-- Some line of the builder `b` is the formula `φ`. -/
def Has (b : EFBuilder hyps D) (φ : FregeFormula (n + m)) : Prop :=
  ∃ i, b.HasLine i φ

/-- The builder `b` can be extended by at most `c` further lines so that `φ` is one of its lines. -/
def Reach (b : EFBuilder hyps D) (c : Nat) (φ : FregeFormula (n + m)) : Prop :=
  ∃ b' : EFBuilder hyps D, Keeps b b' ∧ b'.lines.length ≤ b.lines.length + c ∧ Has b' φ

/-- After pushing a valid step, its formula sits at the previous end of the line list. -/
theorem hasLine_push_new (b : EFBuilder hyps D) (s : EFStep n m)
    (hs : s.isValid hyps D b.lines = true) :
    (b.push s hs).HasLine b.lines.length (s.formula D b.lines) := by
  refine ⟨?_, ?_⟩
  · show b.lines.length < (b.lines ++ [s.formula D b.lines]).length
    rw [List.length_append, List.length_singleton]
    exact Nat.lt_succ_self _
  · show (b.lines ++ [s.formula D b.lines]).getD b.lines.length .falsum = _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]

/-- A single valid step extends a builder by one line carrying that step's formula. -/
theorem reach_push (b : EFBuilder hyps D) (s : EFStep n m)
    (hs : s.isValid hyps D b.lines = true) : Reach b 1 (s.formula D b.lines) :=
  ⟨b.push s hs, fun _ _ h => b.hasLine_push_old s hs h,
    Nat.le_of_eq (b.push_lines_length s hs), ⟨_, hasLine_push_new b s hs⟩⟩

/-- Validity of a modus ponens step whose premises are existing lines `i` and `j`. -/
theorem mp_isValid (b : EFBuilder hyps D) {i j : Nat} {φ ψ : FregeFormula (n + m)}
    (hi : b.HasLine i φ) (hj : b.HasLine j (.imp φ ψ)) :
    (EFStep.mp i j : EFStep n m).isValid hyps D b.lines = true := by
  simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hi.1, hj.1⟩, ?_⟩
  rw [hj.2, hi.2]
  exact decide_eq_true rfl

/-- The formula produced by a modus ponens step from an implication line `j`. -/
theorem mp_formula (b : EFBuilder hyps D) {i j : Nat} {φ ψ : FregeFormula (n + m)}
    (hj : b.HasLine j (.imp φ ψ)) :
    (EFStep.mp i j : EFStep n m).formula D b.lines = ψ := by
  simp only [EFStep.formula, hj.2]

/-- Soundness of `Der` for Extended Frege: a `Der` derivation over the primitive lines of
`(hyps, D)` extends any `EFBuilder` in which the context formulas are present by at most `c`
lines so as to contain the derived formula. -/
theorem Der.run {Γ : FregeFormula (n + m) → Prop} {φ : FregeFormula (n + m)} {c : Nat}
    (h : Der (Prim hyps D) Γ φ c) :
    ∀ b : EFBuilder hyps D, (∀ γ, Γ γ → Has b γ) → Reach b c φ := by
  induction h with
  | thy t =>
      intro b _
      cases t with
      | hyp hmem => exact reach_push b (.hyp _) (decide_eq_true hmem)
      | extFwd i hi hl =>
          have hs : (EFStep.extFwd i : EFStep n m).isValid hyps D b.lines = true := by
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hi, hl⟩
          have hr := reach_push b (.extFwd i) hs
          simp only [EFStep.formula, hi, ↓reduceDIte] at hr
          exact hr
      | extBwd i hi hl =>
          have hs : (EFStep.extBwd i : EFStep n m).isValid hyps D b.lines = true := by
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hi, hl⟩
          have hr := reach_push b (.extBwd i) hs
          simp only [EFStep.formula, hi, ↓reduceDIte] at hr
          exact hr
  | asm g => intro b hΓ; exact ⟨b, fun _ _ h => h, Nat.le_add_right _ _, hΓ _ g⟩
  | axK φ ψ => intro b _; exact reach_push b (.axK φ ψ) rfl
  | axS φ ψ χ => intro b _; exact reach_push b (.axS φ ψ χ) rfl
  | axDN φ => intro b _; exact reach_push b (.axDN φ) rfl
  | @mp Γ φ ψ c₁ c₂ _ _ ih₁ ih₂ =>
      intro b hΓ
      obtain ⟨b₁, k₁, l₁, i, hi⟩ := ih₁ b hΓ
      obtain ⟨b₂, k₂, l₂, j, hj⟩ := ih₂ b₁ (fun γ g => (hΓ γ g).elim fun t ht => ⟨t, k₁ _ _ ht⟩)
      have hi₂ := k₂ _ _ hi
      obtain ⟨b₃, k₃, l₃, hh⟩ := reach_push b₂ (.mp i j) (mp_isValid b₂ hi₂ hj)
      rw [mp_formula b₂ hj] at hh
      exact ⟨b₃, fun t χ h => k₃ _ _ (k₂ _ _ (k₁ _ _ h)), by omega, hh⟩
  | @cut Γ φ ψ c₁ c₂ _ _ ih₁ ih₂ =>
      intro b hΓ
      obtain ⟨b₁, k₁, l₁, hφ⟩ := ih₁ b hΓ
      obtain ⟨b₂, k₂, l₂, hψ⟩ := ih₂ b₁ (fun γ g => by
        rcases g with rfl | g
        · exact hφ
        · exact (hΓ γ g).elim fun t ht => ⟨t, k₁ _ _ ht⟩)
      exact ⟨b₂, fun t χ h => k₂ _ _ (k₁ _ _ h), by omega, hψ⟩
  | le _ hle ih =>
      intro b hΓ
      obtain ⟨b₁, k₁, l₁, hφ⟩ := ih b hΓ
      exact ⟨b₁, k₁, by omega, hφ⟩

/-- Packaging a closed `Der` derivation of a lifted goal as a genuine `EFDeriv`: the result has
`m` extension definitions and at most `c + 6` proof lines. -/
theorem Der.toEFDeriv {goal : FregeFormula n} {c : Nat} (hLen : D.length = m)
    (hVal : extDefsValid n m 0 D = true)
    (h : Der (Prim hyps D) (fun _ => False) (liftFormula m goal) c) :
    ∃ π : EFDeriv hyps goal, π.size ≤ m + (c + 6) := by
  obtain ⟨b₁, _, l₁, i, hi⟩ := h.run (EFBuilder.empty hyps D) (fun _ g => g.elim)
  obtain ⟨b₂, k₂, l₂, j, hj⟩ :=
    (Der.idI (T := Prim hyps D) (Γ := fun _ => False) (liftFormula m goal)).run b₁
      (fun _ g => g.elim)
  have hi₂ := k₂ _ _ hi
  have hs := mp_isValid b₂ hi₂ hj
  have hnew := hasLine_push_new b₂ (.mp i j) hs
  rw [mp_formula b₂ hj] at hnew
  have hlen := b₂.push_lines_length (.mp i j) hs
  have hlast : (b₂.push (.mp i j) hs).HasLine ((b₂.push (.mp i j) hs).lines.length - 1)
      (liftFormula m goal) := by
    rw [hlen, Nat.add_sub_cancel]
    exact hnew
  have hne : (b₂.push (.mp i j) hs).steps ≠ [] := by
    intro h0
    have h1 := (b₂.push (.mp i j) hs).lines_length
    rw [h0, hlen] at h1
    exact Nat.succ_ne_zero _ h1
  refine ⟨(b₂.push (.mp i j) hs).toDeriv hLen hVal hne hlast, ?_⟩
  show m + (b₂.push (.mp i j) hs).steps.length ≤ _
  rw [← (b₂.push (.mp i j) hs).lines_length, hlen]
  have h0 : (EFBuilder.empty hyps D).lines.length = 0 := rfl
  omega

end Interp

/-- An in-range `getD` lookup returns a member of the list. -/
theorem getD_mem_of_lt {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

section Replay

variable {nA K W : Nat} {hypsA : List (FregeFormula nA)} {DA : List (FregeFormula (nA + K))}
  {T Γ : FregeFormula W → Prop}

/-- Replay of a valid `EFStep` list under a substitution `σ` of all source variables (base and
extension) by target formulas: once the images of the source hypotheses and extension axioms are
context formulas, every source line's image costs at most three target lines. -/
theorem replayAux (σ : Fin (nA + K) → FregeFormula W)
    (hHyp : ∀ h, h ∈ hypsA → Γ (substFormula σ (liftFormula K h)))
    (hFwd : ∀ (i : Nat) (hi : i < K), i < DA.length →
      Γ ((σ ⟨nA + i, Nat.add_lt_add_left hi nA⟩).imp (substFormula σ (DA.getD i .falsum))))
    (hBwd : ∀ (i : Nat) (hi : i < K), i < DA.length →
      Γ ((substFormula σ (DA.getD i .falsum)).imp (σ ⟨nA + i, Nat.add_lt_add_left hi nA⟩))) :
    ∀ (steps : List (EFStep nA K)) (prev : List (FregeFormula (nA + K))) (X : FregeFormula W)
      (c : Nat), efStepsValid hypsA DA prev steps = true →
      Der T (fun x => (∃ χ, χ ∈ efRun DA prev steps ∧ x = substFormula σ χ) ∨ Γ x) X c →
      Der T (fun x => (∃ χ, χ ∈ prev ∧ x = substFormula σ χ) ∨ Γ x) X (c + 3 * steps.length)
  | [], _, _, _, _, h => h
  | s :: ss, prev, X, c, hv, h => by
      simp only [efStepsValid, Bool.and_eq_true] at hv
      have ih := replayAux σ hHyp hFwd hBwd ss (prev ++ [s.formula DA prev]) X c hv.2 h
      have hline : Der T (fun x => (∃ χ, χ ∈ prev ∧ x = substFormula σ χ) ∨ Γ x)
          (substFormula σ (s.formula DA prev)) 3 := by
        have hs := hv.1
        cases s with
        | hyp h0 =>
            exact Der.le (Der.asm (Or.inr (hHyp h0 (of_decide_eq_true hs)))) (by omega)
        | extFwd i =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            simp only [EFStep.formula, hs.1, ↓reduceDIte]
            exact Der.le (Der.asm (Or.inr (hFwd i hs.1 hs.2))) (by omega)
        | extBwd i =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            simp only [EFStep.formula, hs.1, ↓reduceDIte]
            exact Der.le (Der.asm (Or.inr (hBwd i hs.1 hs.2))) (by omega)
        | axK φ ψ => exact Der.le (Der.axK _ _) (by omega)
        | axS φ ψ χ => exact Der.le (Der.axS _ _ _) (by omega)
        | axDN φ => exact Der.le (Der.axDN (substFormula σ φ)) (by omega)
        | mp i j =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have hmi := getD_mem_of_lt prev i .falsum hs.1.1
            have hmj := getD_mem_of_lt prev j .falsum hs.1.2
            have hm := hs.2
            simp only [EFStep.formula]
            cases hpj : prev.getD j .falsum with
            | var _ => rw [hpj] at hm; cases hm
            | falsum => rw [hpj] at hm; cases hm
            | imp φ ψ =>
                rw [hpj] at hm hmj
                have hpi : prev.getD i .falsum = φ := of_decide_eq_true hm
                rw [hpi] at hmi
                exact Der.mp (Der.asm (Or.inl ⟨φ, hmi, rfl⟩)) (Der.asm (Or.inl ⟨.imp φ ψ, hmj, rfl⟩))
      refine Der.le (Der.cut hline (ih.wk ?_)) (by simp only [List.length_cons]; omega)
      rintro γ (⟨χ, hχ, rfl⟩ | g)
      · rcases List.mem_append.mp hχ with h1 | h1
        · exact Or.inr (Or.inl ⟨χ, h1, rfl⟩)
        · rw [List.mem_singleton.mp h1]
          exact Or.inl rfl
      · exact Or.inr (Or.inr g)

/-- Replay theorem: an `EFDeriv` becomes a `Der` derivation of the substituted goal over any
target calculus whose context contains the substituted hypotheses and extension axioms, at a cost
of three target lines per source line (plus one). -/
theorem replay {goalA : FregeFormula nA} (π : EFDeriv hypsA goalA)
    (σ : Fin (nA + π.extCount) → FregeFormula W)
    (hHyp : ∀ h, h ∈ hypsA → Γ (substFormula σ (liftFormula π.extCount h)))
    (hFwd : ∀ (i : Nat) (hi : i < π.extCount), i < π.extDefs.length →
      Γ ((σ ⟨nA + i, Nat.add_lt_add_left hi nA⟩).imp
        (substFormula σ (π.extDefs.getD i .falsum))))
    (hBwd : ∀ (i : Nat) (hi : i < π.extCount), i < π.extDefs.length →
      Γ ((substFormula σ (π.extDefs.getD i .falsum)).imp
        (σ ⟨nA + i, Nat.add_lt_add_left hi nA⟩))) :
    Der T Γ (substFormula σ (liftFormula π.extCount goalA)) (3 * π.steps.length + 1) := by
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (efRun π.extDefs [] π.steps).length := by
    rw [efRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hmem := getD_mem_of_lt (efRun π.extDefs [] π.steps) (π.steps.length - 1) .falsum hlt
  rw [π.last_eq] at hmem
  have h0 : Der T (fun x => (∃ χ, χ ∈ efRun π.extDefs [] π.steps ∧ x = substFormula σ χ) ∨ Γ x)
      (substFormula σ (liftFormula π.extCount goalA)) 1 :=
    Der.asm (Or.inl ⟨_, hmem, rfl⟩)
  have h1 := replayAux (T := T) σ hHyp hFwd hBwd π.steps [] _ 1 π.valid h0
  refine Der.le (h1.wk ?_) (by omega)
  rintro γ (⟨χ, hχ, _⟩ | g)
  · cases hχ
  · exact g

end Replay

/-! ## Section 3: Derived Propositional Rules and Bounded Connectives -/

namespace Der

variable {W : Nat} {T Γ : FregeFormula W → Prop} {A A' B B' C Q : FregeFormula W}

/-- Lift a one-premise rule stated for context formulas to a rule on derivations. -/
theorem app1 {k c : Nat} (r : ∀ Γ' : FregeFormula W → Prop, Γ' A → Der T Γ' B k)
    (h : Der T Γ A c) : Der T Γ B (c + k) :=
  Der.cut h (r _ (Or.inl rfl))

/-- Lift a two-premise rule stated for context formulas to a rule on derivations. -/
theorem app2 {k c₁ c₂ : Nat}
    (r : ∀ Γ' : FregeFormula W → Prop, Γ' A → Γ' B → Der T Γ' C k)
    (hA : Der T Γ A c₁) (hB : Der T Γ B c₂) : Der T Γ C (c₁ + c₂ + k) :=
  Der.le (Der.cut hA (Der.cut hB.wk1 (r _ (Or.inr (Or.inl rfl)) (Or.inl rfl)))) (by omega)

/-- Ex falso quodlibet as a rule. -/
theorem exFalso {c : Nat} (h : Der T Γ .falsum c) (φ : FregeFormula W) : Der T Γ φ (c + 4) :=
  Der.le (Der.mp (Der.weak h φ.neg) (Der.axDN φ)) (by omega)

/-- Ex falso quodlibet as an implication `⊥ → φ`. -/
theorem exFalsoI (φ : FregeFormula W) : Der T Γ (.imp .falsum φ) 25 :=
  Der.le (Der.ded (Der.exFalso (Der.asm (Or.inl rfl)) φ)) (by omega)

/-- Hypothetical syllogism. -/
theorem syll {c₁ c₂ : Nat} (h₁ : Der T Γ (A.imp B) c₁) (h₂ : Der T Γ (B.imp C) c₂) :
    Der T Γ (A.imp C) (c₁ + c₂ + 25) :=
  Der.le (app2 (fun _ g₁ g₂ => Der.ded (Der.mp (Der.mp (Der.asm (Or.inl rfl))
    (Der.asm (Or.inr g₁))) (Der.asm (Or.inr g₂)))) h₁ h₂) (by omega)

/-- Conjunction introduction. -/
theorem andI {c₁ c₂ : Nat} (h₁ : Der T Γ A c₁) (h₂ : Der T Γ B c₂) :
    Der T Γ (fregeAnd A B) (c₁ + c₂ + 25) :=
  Der.le (app2 (fun _ g₁ g₂ => Der.ded (H := A.imp B.neg) (X := .falsum)
    (Der.mp (Der.asm (Or.inr g₂)) (Der.mp (Der.asm (Or.inr g₁)) (Der.asm (Or.inl rfl)))))
    h₁ h₂) (by omega)

/-- Right conjunction elimination. -/
theorem andER {c : Nat} (h : Der T Γ (fregeAnd A B) c) : Der T Γ B (c + 27) :=
  Der.le (app1 (fun _ g => Der.mp (Der.ded (H := B.neg) (X := .falsum)
    (Der.mp (Der.weak (Der.asm (Or.inl rfl)) A) (Der.asm (Or.inr g)))) (Der.axDN B)) h) (by omega)

/-- Left conjunction elimination. -/
theorem andEL {c : Nat} (h : Der T Γ (fregeAnd A B) c) : Der T Γ A (c + 187) :=
  Der.le (app1 (fun _ g => Der.mp (Der.ded (H := A.neg) (X := .falsum)
    (Der.mp (Der.ded (H := A) (X := B.neg) (Der.exFalso (Der.mp (Der.asm (Or.inl rfl))
      (Der.asm (Or.inr (Or.inl rfl)))) B.neg)) (Der.asm (Or.inr g)))) (Der.axDN A)) h) (by omega)

/-- Left disjunction introduction. -/
theorem orIL {c : Nat} (h : Der T Γ A c) (B : FregeFormula W) : Der T Γ (fregeOr A B) (c + 35) :=
  Der.le (app1 (fun _ g => Der.ded (H := A.neg) (X := B)
    (Der.exFalso (Der.mp (Der.asm (Or.inr g)) (Der.asm (Or.inl rfl))) B)) h) (by omega)

/-- Right disjunction introduction. -/
theorem orIR {c : Nat} (A : FregeFormula W) (h : Der T Γ B c) : Der T Γ (fregeOr A B) (c + 2) :=
  Der.weak h A.neg

/-- Disjunction elimination in implicational form. -/
theorem orE {c₁ c₂ : Nat} (h₁ : Der T Γ (A.imp Q) c₁) (h₂ : Der T Γ (B.imp Q) c₂) :
    Der T Γ ((fregeOr A B).imp Q) (c₁ + c₂ + 785) :=
  Der.le (app2 (fun _ g₁ g₂ => Der.ded (H := fregeOr A B) (X := Q)
    (Der.mp (Der.ded (H := Q.neg) (X := .falsum)
      (Der.mp (Der.mp (Der.mp (Der.ded (H := A) (X := .falsum)
        (Der.mp (Der.mp (Der.asm (Or.inl rfl)) (Der.asm (Or.inr (Or.inr (Or.inr g₁)))))
          (Der.asm (Or.inr (Or.inl rfl)))))
        (Der.asm (Or.inr (Or.inl rfl)))) (Der.asm (Or.inr (Or.inr g₂))))
        (Der.asm (Or.inl rfl)))) (Der.axDN Q))) h₁ h₂) (by omega)

/-- Forward direction of a derived biconditional. -/
theorem iffL {c : Nat} (h : Der T Γ (fregeIff A B) c) : Der T Γ (A.imp B) (c + 187) := andEL h

/-- Backward direction of a derived biconditional. -/
theorem iffR {c : Nat} (h : Der T Γ (fregeIff A B) c) : Der T Γ (B.imp A) (c + 27) := andER h

/-- Reflexivity of the biconditional. -/
theorem iffRefl (A : FregeFormula W) : Der T Γ (fregeIff A A) 35 := andI (idI A) (idI A)

/-- Symmetry of the biconditional. -/
theorem iffSymm {c : Nat} (h : Der T Γ (fregeIff A B) c) : Der T Γ (fregeIff B A) (c + 241) :=
  Der.le (app1 (fun _ g => andI (iffR (Der.asm g)) (iffL (Der.asm g))) h) (by omega)

/-- Transitivity of the biconditional. -/
theorem iffTrans {c₁ c₂ : Nat} (h₁ : Der T Γ (fregeIff A B) c₁) (h₂ : Der T Γ (fregeIff B C) c₂) :
    Der T Γ (fregeIff A C) (c₁ + c₂ + 507) :=
  Der.le (app2 (fun _ g₁ g₂ => andI (syll (iffL (Der.asm g₁)) (iffL (Der.asm g₂)))
    (syll (iffR (Der.asm g₂)) (iffR (Der.asm g₁)))) h₁ h₂) (by omega)

/-- Modus ponens along a derived biconditional. -/
theorem iffMP {c₁ c₂ : Nat} (h₁ : Der T Γ (fregeIff A B) c₁) (h₂ : Der T Γ A c₂) :
    Der T Γ B (c₁ + c₂ + 188) :=
  Der.le (Der.mp h₂ (iffL h₁)) (by omega)

/-- Reverse modus ponens along a derived biconditional. -/
theorem iffMPR {c₁ c₂ : Nat} (h₁ : Der T Γ (fregeIff A B) c₁) (h₂ : Der T Γ B c₂) :
    Der T Γ A (c₁ + c₂ + 28) :=
  Der.le (Der.mp h₂ (iffR h₁)) (by omega)

/-- One direction of implication congruence from context implications. -/
theorem impCongrCore {Γ' : FregeFormula W → Prop} (g₁ : Γ' (A'.imp A)) (g₂ : Γ' (B.imp B')) :
    Der T Γ' ((A.imp B).imp (A'.imp B')) 175 :=
  Der.le (Der.ded (Der.ded (Der.mp (Der.mp (Der.mp (Der.asm (Or.inl rfl))
    (Der.asm (Or.inr (Or.inr g₁)))) (Der.asm (Or.inr (Or.inl rfl))))
    (Der.asm (Or.inr (Or.inr g₂)))))) (by omega)

/-- Congruence of the biconditional under implication. -/
theorem iffCongrImp {c₁ c₂ : Nat} (h₁ : Der T Γ (fregeIff A A') c₁)
    (h₂ : Der T Γ (fregeIff B B') c₂) :
    Der T Γ (fregeIff (A.imp B) (A'.imp B')) (c₁ + c₂ + 807) :=
  Der.le (app2 (fun _ g₁ g₂ => andI
    (app2 (fun _ a b => impCongrCore a b) (iffR (Der.asm g₁)) (iffL (Der.asm g₂)))
    (app2 (fun _ a b => impCongrCore a b) (iffL (Der.asm g₁)) (iffR (Der.asm g₂)))) h₁ h₂)
    (by omega)

/-- Congruence of the biconditional under negation. -/
theorem iffCongrNeg {c : Nat} (h : Der T Γ (fregeIff A A') c) :
    Der T Γ (fregeIff A.neg A'.neg) (c + 842) :=
  Der.le (iffCongrImp h (iffRefl .falsum)) (by omega)

/-- Congruence of the biconditional under disjunction. -/
theorem iffCongrOr {c₁ c₂ : Nat} (h₁ : Der T Γ (fregeIff A A') c₁)
    (h₂ : Der T Γ (fregeIff B B') c₂) :
    Der T Γ (fregeIff (fregeOr A B) (fregeOr A' B')) (c₁ + c₂ + 1649) :=
  Der.le (iffCongrImp (iffCongrNeg h₁) h₂) (by omega)

/-- Congruence of the biconditional under conjunction. -/
theorem iffCongrAnd {c₁ c₂ : Nat} (h₁ : Der T Γ (fregeIff A A') c₁)
    (h₂ : Der T Γ (fregeIff B B') c₂) :
    Der T Γ (fregeIff (fregeAnd A B) (fregeAnd A' B')) (c₁ + c₂ + 2491) :=
  Der.le (iffCongrNeg (iffCongrImp h₁ (iffCongrNeg h₂))) (by omega)

/-- A conjunction with a refuted left conjunct is refuted. -/
theorem andFalseL {c : Nat} (h : Der T Γ A.neg c) (B : FregeFormula W) :
    Der T Γ (fregeAnd A B).neg (c + 50) :=
  Der.le (app1 (fun _ g => Der.cut
    (Der.ded (H := A) (X := B.neg)
      (Der.exFalso (Der.mp (Der.asm (Or.inl rfl)) (Der.asm (Or.inr g))) B.neg))
    (Der.ded (H := fregeAnd A B) (X := .falsum)
      (Der.mp (Der.asm (Or.inr (Or.inl rfl))) (Der.asm (Or.inl rfl))))) h) (by omega)

/-- A conjunction with a derived left conjunct is equivalent to its right conjunct. -/
theorem andTrueL {c : Nat} (h : Der T Γ A c) (B : FregeFormula W) :
    Der T Γ (fregeIff (fregeAnd A B) B) (c + 300) :=
  Der.le (app1 (fun _ g => andI
    (Der.ded (H := fregeAnd A B) (andER (Der.asm (Or.inl rfl))))
    (Der.ded (H := B) (andI (Der.asm (Or.inr g)) (Der.asm (Or.inl rfl))))) h) (by omega)

/-- A disjunction with a refuted left disjunct is equivalent to its right disjunct. -/
theorem orFalseL {c : Nat} (h : Der T Γ A.neg c) (B : FregeFormula W) :
    Der T Γ (fregeIff (fregeOr A B) B) (c + 41) :=
  Der.le (app1 (fun _ g => andI
    (Der.ded (H := fregeOr A B) (X := B) (Der.mp (Der.asm (Or.inr g)) (Der.asm (Or.inl rfl))))
    (Der.axK B A.neg)) h) (by omega)

/-- A disjunction with a refuted right disjunct is equivalent to its left disjunct. -/
theorem orFalseR {c : Nat} (A : FregeFormula W) (h : Der T Γ B.neg c) :
    Der T Γ (fregeIff (fregeOr A B) A) (c + 335) :=
  Der.le (app1 (fun _ g => andI
    (Der.ded (H := fregeOr A B) (X := A) (Der.mp (Der.ded (H := A.neg) (X := .falsum)
      (Der.mp (Der.mp (Der.asm (Or.inl rfl)) (Der.asm (Or.inr (Or.inl rfl))))
        (Der.asm (Or.inr (Or.inr g))))) (Der.axDN A)))
    (Der.ded (H := A) (X := fregeOr A B) (Der.ded (H := A.neg) (X := B)
      (Der.exFalso (Der.mp (Der.asm (Or.inr (Or.inl rfl))) (Der.asm (Or.inl rfl))) B)))) h)
    (by omega)

/-- A disjunction of two refuted formulas is refuted. -/
theorem notOr {c₁ c₂ : Nat} (h₁ : Der T Γ A.neg c₁) (h₂ : Der T Γ B.neg c₂) :
    Der T Γ (fregeOr A B).neg (c₁ + c₂ + 25) :=
  Der.le (app2 (fun _ g₁ g₂ => Der.ded (H := fregeOr A B) (X := .falsum)
    (Der.mp (Der.mp (Der.asm (Or.inr g₁)) (Der.asm (Or.inl rfl))) (Der.asm (Or.inr g₂))))
    h₁ h₂) (by omega)

/-- A refuted formula is equivalent to falsum. -/
theorem iffFalse {c : Nat} (h : Der T Γ A.neg c) : Der T Γ (fregeIff A .falsum) (c + 50) :=
  Der.le (andI h (exFalsoI A)) (by omega)

end Der

/-- Bounded disjunction `f (b - 1) ∨ (f (b - 2) ∨ ... ∨ (f 0 ∨ ⊥))` of the first `b` members of
a family of formulas. -/
def bigOr {W : Nat} : Nat → (Nat → FregeFormula W) → FregeFormula W
  | 0, _ => .falsum
  | b + 1, f => fregeOr (f b) (bigOr b f)

/-- Bounded conjunction `f (b - 1) ∧ (f (b - 2) ∧ ... ∧ (f 0 ∧ ⊤))` of the first `b` members of
a family of formulas. -/
def bigAnd {W : Nat} : Nat → (Nat → FregeFormula W) → FregeFormula W
  | 0, _ => fregeTop
  | b + 1, f => fregeAnd (f b) (bigAnd b f)

/-- A bounded disjunction depends only on the family members below the bound. -/
theorem bigOr_congr {W : Nat} {b : Nat} {f g : Nat → FregeFormula W}
    (h : ∀ j, j < b → f j = g j) : bigOr b f = bigOr b g := by
  induction b with
  | zero => rfl
  | succ b ih =>
      show fregeOr (f b) (bigOr b f) = fregeOr (g b) (bigOr b g)
      rw [h b (Nat.lt_succ_self b), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

/-- A bounded conjunction depends only on the family members below the bound. -/
theorem bigAnd_congr {W : Nat} {b : Nat} {f g : Nat → FregeFormula W}
    (h : ∀ j, j < b → f j = g j) : bigAnd b f = bigAnd b g := by
  induction b with
  | zero => rfl
  | succ b ih =>
      show fregeAnd (f b) (bigAnd b f) = fregeAnd (g b) (bigAnd b g)
      rw [h b (Nat.lt_succ_self b), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

namespace Der

variable {W : Nat} {T Γ : FregeFormula W → Prop}

/-- Elimination of a bounded disjunction: if every member implies `Q`, so does the disjunction. -/
theorem bigOrE {b c e : Nat} {f : Nat → FregeFormula W} {Q : FregeFormula W}
    (h : ∀ j, j < b → Der T Γ ((f j).imp Q) c) (he : c + 785 ≤ e) :
    Der T Γ ((bigOr b f).imp Q) (b * e + 25) := by
  induction b with
  | zero => exact Der.le (Der.exFalsoI Q) (by omega)
  | succ b ih =>
      have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      exact Der.le (Der.orE (h b (Nat.lt_succ_self b)) h1) (by rw [Nat.succ_mul]; omega)

/-- Introduction of a bounded disjunction from its `j`-th member. -/
theorem bigOrI {b j : Nat} (hj : j < b) (f : Nat → FregeFormula W) :
    Der T Γ ((f j).imp (bigOr b f)) (26 * b + 180) := by
  induction b with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact Der.le (Der.syll (ih hlt) (Der.axK (bigOr b f) (f b).neg)) (by omega)
      · exact Der.le (Der.ded (H := f j) (Der.orIL (Der.asm (Or.inl rfl)) (bigOr j f))) (by omega)

/-- Projection of the `j`-th member out of a bounded conjunction. -/
theorem bigAndE {b j : Nat} (hj : j < b) (f : Nat → FregeFormula W) :
    Der T Γ ((bigAnd b f).imp (f j)) (165 * b + 940) := by
  induction b with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact Der.le (Der.syll (Der.ded (H := fregeAnd (f b) (bigAnd b f))
          (Der.andER (Der.asm (Or.inl rfl)))) (ih hlt)) (by omega)
      · exact Der.le (Der.ded (H := fregeAnd (f j) (bigAnd j f))
          (Der.andEL (Der.asm (Or.inl rfl)))) (by omega)

/-- Introduction of a bounded conjunction from derivations of all its members. -/
theorem bigAndI {b c e : Nat} {f : Nat → FregeFormula W} (h : ∀ j, j < b → Der T Γ (f j) c)
    (he : c + 25 ≤ e) : Der T Γ (bigAnd b f) (b * e + 5) := by
  induction b with
  | zero => exact Der.le (Der.idI .falsum) (by omega)
  | succ b ih =>
      have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      exact Der.le (Der.andI (h b (Nat.lt_succ_self b)) h1) (by rw [Nat.succ_mul]; omega)

/-- Selector congruence: pointwise equivalent selector vectors `p`, `q` select equivalent
disjunctions `⋁ (p j ∧ X j)` and `⋁ (q j ∧ X j)`. -/
theorem selCongr (b : Nat) (p q X : Nat → FregeFormula W) :
    Der T Γ ((bigAnd b (fun j => fregeIff (p j) (q j))).imp
      (fregeIff (bigOr b (fun j => fregeAnd (p j) (X j))) (bigOr b (fun j => fregeAnd (q j) (X j)))))
      (21965 * b + 40) := by
  induction b with
  | zero => exact Der.le (Der.weak (Der.iffRefl .falsum) fregeTop) (by omega)
  | succ b ih =>
      refine Der.le (Der.cut ih (Der.ded
        (H := fregeAnd (fregeIff (p b) (q b)) (bigAnd b (fun j => fregeIff (p j) (q j))))
        (Der.iffCongrOr (Der.iffCongrAnd (Der.andEL (Der.asm (Or.inl rfl))) (Der.iffRefl (X b)))
          (Der.mp (Der.andER (Der.asm (Or.inl rfl))) (Der.asm (Or.inr (Or.inl rfl))))))) (by omega)

/-- Selector truncation: if the selector bits `y u, ..., y (u + d - 1)` are all refuted, the
disjunction `⋁ (y j ∧ X j)` over `u + d` indices is equivalent to the one over the first `u`. -/
theorem selDrop (u d : Nat) (y X : Nat → FregeFormula W) :
    Der T Γ ((bigAnd d (fun j => (y (u + j)).neg)).imp
      (fregeIff (bigOr (u + d) (fun j => fregeAnd (y j) (X j)))
        (bigOr u (fun j => fregeAnd (y j) (X j))))) (4080 * d + 40) := by
  induction d with
  | zero => exact Der.le (Der.weak (Der.iffRefl _) fregeTop) (by omega)
  | succ d ih =>
      refine Der.le (Der.cut ih (Der.ded
        (H := fregeAnd (y (u + d)).neg (bigAnd d (fun j => (y (u + j)).neg)))
        (Der.iffTrans
          (Der.orFalseL (Der.andFalseL (Der.andEL (Der.asm (Or.inl rfl))) (X (u + d)))
            (bigOr (u + d) (fun j => fregeAnd (y j) (X j))))
          (Der.mp (Der.andER (Der.asm (Or.inl rfl))) (Der.asm (Or.inr (Or.inl rfl))))))) (by omega)

end Der

/-! ## Section 4: The Universal Evaluator Gate and Its Evaluation Rules Inside `EF` -/

/-- Gate formula of the universal formula evaluator for one node of an encoded formula table:
`(tV ∧ rv) ∨ ((tI ∧ (L → R)) ∨ (tE ∧ L))`, where `tV`, `tI`, `tE` flag the node as a variable,
an implication, or an alias (extension) node, `rv` reads the selected input variable, and `L`,
`R` are the values of the selected left and right child nodes. A node with no flag set denotes
falsum. -/
def gateF {W : Nat} (tV tI tE rv L R : FregeFormula W) : FregeFormula W :=
  fregeOr (fregeAnd tV rv) (fregeOr (fregeAnd tI (L.imp R)) (fregeAnd tE L))

/-- Row-pointer check: the selector row `row` of node `u` (which has `u` usable positions)
agrees with the `S`-position pointer `y`, i.e. `row j ↔ y j` for `j < u` and `¬ y j` for
`u ≤ j < S`. -/
def rowPtr {W : Nat} (S u : Nat) (row y : Nat → FregeFormula W) : FregeFormula W :=
  fregeAnd (bigAnd u (fun j => fregeIff (row j) (y j))) (bigAnd (S - u) (fun j => (y (u + j)).neg))

namespace Der

variable {W : Nat} {T Γ : FregeFormula W → Prop} {tV tI tE rv L R : FregeFormula W}

/-- Implication rule of the evaluator: the gate of an implication node is equivalent to the
implication between its child values. -/
theorem gateImp {c₁ c₂ c₃ : Nat} (hI : Der T Γ tI c₁) (hV : Der T Γ tV.neg c₂)
    (hE : Der T Γ tE.neg c₃) :
    Der T Γ (fregeIff (gateF tV tI tE rv L R) (L.imp R)) (c₁ + c₂ + c₃ + 1800) :=
  Der.le (Der.iffTrans (Der.orFalseL (Der.andFalseL hV rv) _)
    (Der.iffTrans (Der.orFalseR (fregeAnd tI (L.imp R)) (Der.andFalseL hE L))
      (Der.andTrueL hI (L.imp R)))) (by omega)

/-- Alias rule of the evaluator: the gate of an alias (extension) node is equivalent to the
value of the node it points to. -/
theorem gateExt {c₁ c₂ c₃ : Nat} (hE : Der T Γ tE c₁) (hV : Der T Γ tV.neg c₂)
    (hI : Der T Γ tI.neg c₃) :
    Der T Γ (fregeIff (gateF tV tI tE rv L R) L) (c₁ + c₂ + c₃ + 1500) :=
  Der.le (Der.iffTrans (Der.orFalseL (Der.andFalseL hV rv) _)
    (Der.iffTrans (Der.orFalseL (Der.andFalseL hI (L.imp R)) (fregeAnd tE L))
      (Der.andTrueL hE L))) (by omega)

/-- Variable rule of the evaluator: the gate of a variable node is equivalent to the value read
from the assignment. -/
theorem gateVar {c₁ c₂ c₃ : Nat} (hV : Der T Γ tV c₁) (hI : Der T Γ tI.neg c₂)
    (hE : Der T Γ tE.neg c₃) :
    Der T Γ (fregeIff (gateF tV tI tE rv L R) rv) (c₁ + c₂ + c₃ + 1300) :=
  Der.le (Der.iffTrans (Der.orFalseR (fregeAnd tV rv)
    (Der.notOr (Der.andFalseL hI (L.imp R)) (Der.andFalseL hE L))) (Der.andTrueL hV rv)) (by omega)

/-- Constant rule of the evaluator: the gate of a node with no flag set is refuted. -/
theorem gateBot {c₁ c₂ c₃ : Nat} (hV : Der T Γ tV.neg c₁) (hI : Der T Γ tI.neg c₂)
    (hE : Der T Γ tE.neg c₃) :
    Der T Γ (gateF tV tI tE rv L R).neg (c₁ + c₂ + c₃ + 200) :=
  Der.le (Der.notOr (Der.andFalseL hV rv)
    (Der.notOr (Der.andFalseL hI (L.imp R)) (Der.andFalseL hE L))) (by omega)

/-- A row-pointer check makes the row's selection `⋁_{j<u} (row j ∧ X j)` equivalent to the
pointer's selection `⋁_{j<S} (y j ∧ X j)`. -/
theorem rowPtrSel {S u : Nat} (hu : u ≤ S) (row y X : Nat → FregeFormula W) :
    Der T Γ ((rowPtr S u row y).imp (fregeIff (bigOr u (fun j => fregeAnd (row j) (X j)))
      (bigOr S (fun j => fregeAnd (y j) (X j))))) (21965 * S + 5000) := by
  have hS : u + (S - u) = S := by omega
  have h1 := selCongr (T := T) (Γ := Γ) u row y X
  have h2 := selDrop (T := T) (Γ := Γ) u (S - u) y X
  rw [hS] at h2
  exact Der.le (Der.cut h1 (Der.cut h2.wk1 (Der.ded (H := rowPtr S u row y)
    (Der.iffTrans
      (Der.mp (Der.andEL (Der.asm (Or.inl rfl))) (Der.asm (Or.inr (Or.inr (Or.inl rfl)))))
      (Der.iffSymm (Der.mp (Der.andER (Der.asm (Or.inl rfl)))
        (Der.asm (Or.inr (Or.inl rfl))))))))) (by omega)

/-- Uniform selection: if each selected row check `R u` forces `v u ↔ Y`, then a nonempty
pointer `x` all of whose selected nodes pass the row check selects a value equivalent to `Y`. -/
theorem selUniform {S c : Nat} (x v R : Nat → FregeFormula W) (Y : FregeFormula W)
    (h : ∀ u, u < S → Der T Γ ((R u).imp (fregeIff (v u) Y)) c) :
    Der T Γ ((fregeAnd (bigOr S x) (bigAnd S (fun u => (x u).imp (R u)))).imp
      (fregeIff (bigOr S (fun u => fregeAnd (x u) (v u))) Y))
      (2 * (S * (c + 300 * S + 13000)) + 2100) := by
  have hC : ∀ u, u < S → Der T Γ ((bigAnd S (fun u => (x u).imp (R u))).imp
      ((x u).imp (fregeIff (v u) Y))) (c + 165 * S + 1100) := fun u hu =>
    Der.le (Der.syll (Der.bigAndE hu (fun u => (x u).imp (R u)))
      (Der.app1 (fun _ g => Der.ded (H := (x u).imp (R u)) (Der.ded (H := x u)
        (Der.mp (Der.mp (Der.asm (Or.inl rfl)) (Der.asm (Or.inr (Or.inl rfl))))
          (Der.asm (Or.inr (Or.inr g)))))) (h u hu))) (by omega)
  have hF : ∀ u, u < S → Der T Γ ((fregeAnd (x u) (v u)).imp
      ((bigAnd S (fun u => (x u).imp (R u))).imp Y)) (c + 300 * S + 12000) := fun u hu =>
    Der.le (Der.app1 (fun _ g => Der.ded (H := fregeAnd (x u) (v u))
      (Der.ded (H := bigAnd S (fun u => (x u).imp (R u)))
        (Der.iffMP (Der.mp (Der.andEL (Der.asm (Or.inr (Or.inl rfl))))
          (Der.mp (Der.asm (Or.inl rfl)) (Der.asm (Or.inr (Or.inr g)))))
          (Der.andER (Der.asm (Or.inr (Or.inl rfl))))))) (hC u hu)) (by omega)
  have hB : ∀ u, u < S → Der T Γ ((x u).imp ((bigAnd S (fun u => (x u).imp (R u))).imp
      (Y.imp (bigOr S (fun u => fregeAnd (x u) (v u)))))) (c + 300 * S + 12000) := fun u hu =>
    Der.le (Der.app2 (fun _ gC gI => Der.ded (H := x u)
      (Der.ded (H := bigAnd S (fun u => (x u).imp (R u))) (Der.ded (H := Y)
        (Der.mp (Der.andI (Der.asm (Or.inr (Or.inr (Or.inl rfl))))
          (Der.iffMPR (Der.mp (Der.asm (Or.inr (Or.inr (Or.inl rfl))))
            (Der.mp (Der.asm (Or.inr (Or.inl rfl))) (Der.asm (Or.inr (Or.inr (Or.inr gC))))))
            (Der.asm (Or.inl rfl))))
          (Der.asm (Or.inr (Or.inr (Or.inr gI)))))))) (hC u hu)
      (Der.bigOrI hu (fun u => fregeAnd (x u) (v u)))) (by omega)
  have hFall := Der.bigOrE (e := c + 300 * S + 13000) hF (by omega)
  have hBall := Der.bigOrE (e := c + 300 * S + 13000) hB (by omega)
  exact Der.le (Der.app2 (fun _ gF gB => Der.ded
    (H := fregeAnd (bigOr S x) (bigAnd S (fun u => (x u).imp (R u))))
    (Der.andI
      (Der.ded (H := bigOr S (fun u => fregeAnd (x u) (v u)))
        (Der.mp (Der.andER (Der.asm (Or.inr (Or.inl rfl))))
          (Der.mp (Der.asm (Or.inl rfl)) (Der.asm (Or.inr (Or.inr gF))))))
      (Der.mp (Der.andER (Der.asm (Or.inl rfl)))
        (Der.mp (Der.andEL (Der.asm (Or.inl rfl))) (Der.asm (Or.inr gB)))))) hFall hBall)
    (by omega)

end Der

/-! ## Section 5: Node Tables and the Evaluator's Structural Rules Inside `EF` -/

namespace Der

variable {W : Nat} {T Γ : FregeFormula W → Prop} {φ φ₁ φ₂ φ₃ φ₄ φ₅ φ₆ φ₇ : FregeFormula W}

/-- The most recent context formula. -/
theorem a0 : Der T (fun x => x = φ ∨ Γ x) φ 1 := Der.asm (Or.inl rfl)

/-- The context formula one position below the most recent one. -/
theorem a1 : Der T (fun x => x = φ₁ ∨ (x = φ ∨ Γ x)) φ 1 := Der.asm (Or.inr (Or.inl rfl))

/-- The context formula two positions below the most recent one. -/
theorem a2 : Der T (fun x => x = φ₁ ∨ (x = φ₂ ∨ (x = φ ∨ Γ x))) φ 1 :=
  Der.asm (Or.inr (Or.inr (Or.inl rfl)))

/-- The context formula three positions below the most recent one. -/
theorem a3 : Der T (fun x => x = φ₁ ∨ (x = φ₂ ∨ (x = φ₃ ∨ (x = φ ∨ Γ x)))) φ 1 :=
  Der.asm (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- The context formula four positions below the most recent one. -/
theorem a4 : Der T (fun x => x = φ₁ ∨ (x = φ₂ ∨ (x = φ₃ ∨ (x = φ₄ ∨ (x = φ ∨ Γ x))))) φ 1 :=
  Der.asm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- The context formula five positions below the most recent one. -/
theorem a5 :
    Der T (fun x => x = φ₁ ∨ (x = φ₂ ∨ (x = φ₃ ∨ (x = φ₄ ∨ (x = φ₅ ∨ (x = φ ∨ Γ x)))))) φ 1 :=
  Der.asm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

/-- The context formula six positions below the most recent one. -/
theorem a6 : Der T (fun x => x = φ₁ ∨ (x = φ₂ ∨ (x = φ₃ ∨ (x = φ₄ ∨ (x = φ₅ ∨ (x = φ₆ ∨
    (x = φ ∨ Γ x))))))) φ 1 :=
  Der.asm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))

end Der

/-- Formulas describing the rows of a table of formula nodes: `tV u`, `tI u`, `tE u` flag node
`u` as a variable, an implication, or an alias (extension) node, and `pl u j`, `pr u j` (`j < u`)
select the left and right child of node `u` among the earlier nodes. -/
structure RowAtoms (W : Nat) where
  -- Flag: node `u` is a variable node.
  tV : Nat → FregeFormula W
  -- Flag: node `u` is an implication node.
  tI : Nat → FregeFormula W
  -- Flag: node `u` is an alias (extension-variable) node.
  tE : Nat → FregeFormula W
  -- Left-child selector `pl u j` of node `u` over earlier nodes `j < u`.
  pl : Nat → Nat → FregeFormula W
  -- Right-child selector `pr u j` of node `u` over earlier nodes `j < u`.
  pr : Nat → Nat → FregeFormula W

/-- Row formulas of a node table together with the value `rv u` that a variable node `u` reads
from the assignment and a value `v u` for every node `u`. -/
structure NodeAtoms (W : Nat) extends RowAtoms W where
  -- Value read from the assignment by a variable node `u`.
  rv : Nat → FregeFormula W
  -- Value of node `u`.
  v : Nat → FregeFormula W

namespace RowAtoms

variable {W : Nat} (R : RowAtoms W)

/-- Row check: node `u` is exactly the implication node with left child `y` and right child `z`. -/
def rowImp (S u : Nat) (y z : Nat → FregeFormula W) : FregeFormula W :=
  fregeAnd (R.tI u) (fregeAnd (R.tV u).neg (fregeAnd (R.tE u).neg
    (fregeAnd (rowPtr S u (R.pl u) y) (rowPtr S u (R.pr u) z))))

/-- Pointer check: `x` is nonempty and every node it selects is the implication `y → z`. -/
def isImp (S : Nat) (x y z : Nat → FregeFormula W) : FregeFormula W :=
  fregeAnd (bigOr S x) (bigAnd S (fun u => (x u).imp (R.rowImp S u y z)))

/-- Row check: node `u` is exactly the alias node pointing to `y`. -/
def rowExt (S u : Nat) (y : Nat → FregeFormula W) : FregeFormula W :=
  fregeAnd (R.tE u) (fregeAnd (R.tV u).neg (fregeAnd (R.tI u).neg (rowPtr S u (R.pl u) y)))

/-- Pointer check: `x` is nonempty and every node it selects is an alias of `y`. -/
def isExt (S : Nat) (x y : Nat → FregeFormula W) : FregeFormula W :=
  fregeAnd (bigOr S x) (bigAnd S (fun u => (x u).imp (R.rowExt S u y)))

/-- Row check: node `u` carries no flag, i.e. it denotes falsum. -/
def rowBot (u : Nat) : FregeFormula W :=
  fregeAnd (R.tV u).neg (fregeAnd (R.tI u).neg (R.tE u).neg)

/-- Pointer check: every node selected by `f` denotes falsum. -/
def isBot (S : Nat) (f : Nat → FregeFormula W) : FregeFormula W :=
  bigAnd S (fun u => (f u).imp (R.rowBot u))

/-- Row check: node `u` is flagged as a variable node only. -/
def rowVar (u : Nat) : FregeFormula W :=
  fregeAnd (R.tV u) (fregeAnd (R.tI u).neg (R.tE u).neg)

end RowAtoms

namespace NodeAtoms

variable {W : Nat} (A : NodeAtoms W)

/-- Value selected by an `S`-position pointer `p`: `⋁_{u<S} (p u ∧ v u)`. -/
def sel (S : Nat) (p : Nat → FregeFormula W) : FregeFormula W :=
  bigOr S (fun u => fregeAnd (p u) (A.v u))

/-- Universal evaluator gate of node `u`, reading the values of earlier nodes only. -/
def gate (u : Nat) : FregeFormula W :=
  gateF (A.tV u) (A.tI u) (A.tE u) (A.rv u) (bigOr u (fun j => fregeAnd (A.pl u j) (A.v j)))
    (bigOr u (fun j => fregeAnd (A.pr u j) (A.v j)))

end NodeAtoms

/-- Line bound for `isImp_sound` at table size `S` when each gate definition costs `cD` lines. -/
def impCost (S cD : Nat) : Nat :=
  2 * (S * (cD + 43930 * S + 34000 + 300 * S + 13000)) + 2100

/-- Line bound for `isExt_sound` at table size `S` when each gate definition costs `cD` lines. -/
def extCost (S cD : Nat) : Nat :=
  2 * (S * (cD + 21965 * S + 22000 + 300 * S + 13000)) + 2100

/-- Line bound for `isBot_sound` at table size `S` when each gate definition costs `cD` lines. -/
def botCost (S cD : Nat) : Nat :=
  S * (cD + 165 * S + 12000) + 200

section NodeRules

variable {W : Nat} {T : FregeFormula W → Prop} (A : NodeAtoms W) {S cD : Nat}
  (hD : ∀ (Γ : FregeFormula W → Prop) (u : Nat), u < S →
    Der T Γ (fregeIff (A.v u) (A.gate u)) cD)
include hD

/-- Node rule for implications: a node passing the row check for `y → z` has a value equivalent
to the implication between the values selected by `y` and `z`. -/
theorem nodeImp (Γ : FregeFormula W → Prop) {u : Nat} (hu : u < S)
    (y z : Nat → FregeFormula W) :
    Der T Γ ((A.rowImp S u y z).imp (fregeIff (A.v u) ((A.sel S y).imp (A.sel S z))))
      (cD + 43930 * S + 34000) :=
  Der.le (Der.cut (hD _ u hu) (Der.cut (Der.rowPtrSel (Nat.le_of_lt hu) (A.pl u) y A.v)
    (Der.cut (Der.rowPtrSel (Nat.le_of_lt hu) (A.pr u) z A.v)
      (Der.ded (H := A.rowImp S u y z)
        (Der.iffTrans Der.a3
          (Der.iffTrans
            (Der.gateImp (Der.andEL Der.a0) (Der.andEL (Der.andER Der.a0))
              (Der.andEL (Der.andER (Der.andER Der.a0))))
            (Der.iffCongrImp
              (Der.mp (Der.andEL (Der.andER (Der.andER (Der.andER Der.a0)))) Der.a2)
              (Der.mp (Der.andER (Der.andER (Der.andER (Der.andER Der.a0)))) Der.a1))))))))
    (by omega)

/-- Node rule for aliases: a node passing the row check for an alias of `y` has a value
equivalent to the value selected by `y`. -/
theorem nodeExt (Γ : FregeFormula W → Prop) {u : Nat} (hu : u < S) (y : Nat → FregeFormula W) :
    Der T Γ ((A.rowExt S u y).imp (fregeIff (A.v u) (A.sel S y))) (cD + 21965 * S + 22000) :=
  Der.le (Der.cut (hD _ u hu) (Der.cut (Der.rowPtrSel (Nat.le_of_lt hu) (A.pl u) y A.v)
    (Der.ded (H := A.rowExt S u y)
      (Der.iffTrans Der.a2
        (Der.iffTrans
          (Der.gateExt (R := bigOr u (fun j => fregeAnd (A.pr u j) (A.v j)))
            (Der.andEL Der.a0) (Der.andEL (Der.andER Der.a0))
            (Der.andEL (Der.andER (Der.andER Der.a0))))
          (Der.mp (Der.andER (Der.andER (Der.andER Der.a0))) Der.a1)))))) (by omega)

/-- Node rule for falsum: a node passing the falsum row check has a refuted value. -/
theorem nodeBot (Γ : FregeFormula W → Prop) {u : Nat} (hu : u < S) :
    Der T Γ ((A.rowBot u).imp (A.v u).neg) (cD + 4400) :=
  Der.le (Der.cut (hD _ u hu) (Der.ded (H := A.rowBot u)
    (Der.syll (Der.iffL Der.a1)
      (Der.gateBot (Der.andEL Der.a0) (Der.andEL (Der.andER Der.a0))
        (Der.andER (Der.andER Der.a0)))))) (by omega)

/-- Node rule for variables: a node passing the variable row check has a value equivalent to
the value it reads from the assignment. -/
theorem nodeVar (Γ : FregeFormula W → Prop) {u : Nat} (hu : u < S) :
    Der T Γ ((A.rowVar u).imp (fregeIff (A.v u) (A.rv u))) (cD + 12000) :=
  Der.le (Der.cut (hD _ u hu) (Der.ded (H := A.rowVar u)
    (Der.iffTrans Der.a1
      (Der.gateVar (Der.andEL Der.a0) (Der.andEL (Der.andER Der.a0))
        (Der.andER (Der.andER Der.a0)))))) (by omega)

/-- Implication rule for pointers: if `x` passes the pointer check for `y → z`, the value it
selects is equivalent to the implication between the values selected by `y` and `z`. -/
theorem isImp_sound (Γ : FregeFormula W → Prop) (x y z : Nat → FregeFormula W) :
    Der T Γ ((A.isImp S x y z).imp (fregeIff (A.sel S x) ((A.sel S y).imp (A.sel S z))))
      (impCost S cD) :=
  Der.selUniform x A.v (fun u => A.rowImp S u y z) _ (fun _ hu => nodeImp A hD Γ hu y z)

/-- Alias rule for pointers: if `x` passes the pointer check for an alias of `y`, the values
selected by `x` and `y` are equivalent. -/
theorem isExt_sound (Γ : FregeFormula W → Prop) (x y : Nat → FregeFormula W) :
    Der T Γ ((A.isExt S x y).imp (fregeIff (A.sel S x) (A.sel S y))) (extCost S cD) :=
  Der.selUniform x A.v (fun u => A.rowExt S u y) _ (fun _ hu => nodeExt A hD Γ hu y)

/-- Falsum rule for pointers: if every node selected by `f` denotes falsum, the value selected
by `f` is refuted. -/
theorem isBot_sound (Γ : FregeFormula W → Prop) (f : Nat → FregeFormula W) :
    Der T Γ ((A.isBot S f).imp (A.sel S f).neg) (botCost S cD) := by
  have hU : ∀ u, u < S → Der T Γ ((fregeAnd (f u) (A.v u)).imp ((A.isBot S f).imp .falsum))
      (cD + 165 * S + 11000) := fun u hu =>
    Der.le (Der.cut (Der.bigAndE hu (fun u => (f u).imp (A.rowBot u)))
      (Der.cut (nodeBot A hD _ hu)
        (Der.ded (H := fregeAnd (f u) (A.v u)) (Der.ded (H := A.isBot S f)
          (Der.mp (Der.andER Der.a1)
            (Der.mp (Der.mp (Der.andEL Der.a1) (Der.mp Der.a0 Der.a3)) Der.a2))))))
      (by omega)
  have hall := Der.bigOrE (e := cD + 165 * S + 12000) hU (by omega)
  exact Der.le (Der.app1 (fun _ g => Der.ded (H := A.isBot S f) (Der.ded (H := A.sel S f)
    (Der.mp Der.a1 (Der.mp Der.a0 (Der.asm (Or.inr (Or.inr g))))))) hall)
    (by unfold botCost; omega)

end NodeRules

/-! ## Section 6: The Coded Extended Frege Checker and Its Reflection Inside `EF` -/

/-- Formulas describing the proof steps of a coded Extended Frege proof: `ty k t` (`t < 6`) flags
step `k` as an instance of axiom `K`, axiom `S`, double-negation elimination, modus ponens, or a
forward / backward extension axiom, and `q k r u` is position `u` of pointer register `r < 9` of
step `k` (register `0` points to the node of the derived line). -/
structure StepAtoms (W : Nat) where
  -- Step-type flag `ty k t`.
  ty : Nat → Nat → FregeFormula W
  -- Pointer register bit `q k r u`.
  q : Nat → Nat → Nat → FregeFormula W

/-- Pointer equality: the `S`-position pointers `p` and `y` agree bit by bit. -/
def ptrEq {W : Nat} (S : Nat) (p y : Nat → FregeFormula W) : FregeFormula W :=
  bigAnd S (fun u => fregeIff (p u) (y u))

/-- Marker formula for the root node: `⊤` at position `root` and `⊥` elsewhere. -/
def rootFlag {W : Nat} (root u : Nat) : FregeFormula W :=
  if u = root then fregeTop else .falsum

namespace StepAtoms

variable {W : Nat} (B : StepAtoms W) (R : RowAtoms W)

/-- Some step before step `k` derived the line pointed to by `y`. -/
def earlier (S k : Nat) (y : Nat → FregeFormula W) : FregeFormula W :=
  bigOr k (fun i => ptrEq S (B.q i 0) y)

/-- Check for an axiom `K` step: line `= a → (b → a)` with registers `1 = a`, `2 = b`,
`3 = b → a`. -/
def chkK (S k : Nat) : FregeFormula W :=
  fregeAnd (R.isImp S (B.q k 0) (B.q k 1) (B.q k 3)) (R.isImp S (B.q k 3) (B.q k 2) (B.q k 1))

/-- Check for an axiom `S` step: line `= (a → (b → c)) → ((a → b) → (a → c))` with registers
`1 = a`, `2 = b`, `3 = c`, `4 = b → c`, `5 = a → (b → c)`, `6 = a → b`, `7 = a → c`,
`8 = (a → b) → (a → c)`. -/
def chkS (S k : Nat) : FregeFormula W :=
  fregeAnd (R.isImp S (B.q k 0) (B.q k 5) (B.q k 8))
    (fregeAnd (R.isImp S (B.q k 5) (B.q k 1) (B.q k 4))
      (fregeAnd (R.isImp S (B.q k 4) (B.q k 2) (B.q k 3))
        (fregeAnd (R.isImp S (B.q k 8) (B.q k 6) (B.q k 7))
          (fregeAnd (R.isImp S (B.q k 6) (B.q k 1) (B.q k 2))
            (R.isImp S (B.q k 7) (B.q k 1) (B.q k 3))))))

/-- Check for a double-negation step: line `= ((a → ⊥) → ⊥) → a` with registers `1 = a`,
`2 = a → ⊥`, `3 = (a → ⊥) → ⊥`, `4 = ⊥`. -/
def chkDN (S k : Nat) : FregeFormula W :=
  fregeAnd (R.isImp S (B.q k 0) (B.q k 3) (B.q k 1))
    (fregeAnd (R.isImp S (B.q k 3) (B.q k 2) (B.q k 4))
      (fregeAnd (R.isImp S (B.q k 2) (B.q k 1) (B.q k 4)) (R.isBot S (B.q k 4))))

/-- Check for a modus ponens step: registers `1 = a` and `2 = a → line` were both derived by
earlier steps. -/
def chkMP (S k : Nat) : FregeFormula W :=
  fregeAnd (B.earlier S k (B.q k 1))
    (fregeAnd (B.earlier S k (B.q k 2)) (R.isImp S (B.q k 2) (B.q k 1) (B.q k 0)))

/-- Check for a forward extension axiom `e → D`: register `1 = e` is an alias node of register
`2 = D`. -/
def chkExtF (S k : Nat) : FregeFormula W :=
  fregeAnd (R.isImp S (B.q k 0) (B.q k 1) (B.q k 2)) (R.isExt S (B.q k 1) (B.q k 2))

/-- Check for a backward extension axiom `D → e`: register `1 = e` is an alias node of register
`2 = D`. -/
def chkExtB (S k : Nat) : FregeFormula W :=
  fregeAnd (R.isImp S (B.q k 0) (B.q k 2) (B.q k 1)) (R.isExt S (B.q k 1) (B.q k 2))

/-- Step `k` is justified by one of the six rules, selected by its type flags. -/
def stepOK (S k : Nat) : FregeFormula W :=
  fregeOr (fregeAnd (B.ty k 0) (B.chkK R S k)) (fregeOr (fregeAnd (B.ty k 1) (B.chkS R S k))
    (fregeOr (fregeAnd (B.ty k 2) (B.chkDN R S k)) (fregeOr (fregeAnd (B.ty k 3) (B.chkMP R S k))
      (fregeOr (fregeAnd (B.ty k 4) (B.chkExtF R S k)) (fregeAnd (B.ty k 5) (B.chkExtB R S k))))))

/-- The last step's line pointer selects no node other than the root. -/
def finalOK (S root m : Nat) : FregeFormula W :=
  bigAnd S (fun u => (B.q (m - 1) 0 u).imp (rootFlag root u))

/-- Verifier formula of the coded Extended Frege checker with `m` steps over a table of `S`
nodes: every step is justified and the last line is the root node (no proof has zero steps). -/
def verifierF (S root m : Nat) : FregeFormula W :=
  if m = 0 then .falsum
  else fregeAnd (bigAnd m (fun k => B.stepOK R S k)) (B.finalOK S root m)

end StepAtoms

/-- Line bound for the soundness of one coded proof step at table size `S` with at most `k`
earlier steps. -/
def stepCost (S k cD : Nat) : Nat :=
  14 * impCost S cD + 2 * extCost S cD + botCost S cD + 2 * (k * (21965 * S + 2000)) + 80000

/-- Line bound for the reflection engine `verifier_sound`. -/
def engineCost (S m cD cV : Nat) : Nat :=
  m * (stepCost S m cD + (cV + 187) + 165 * m + 1000) + S * (165 * S + 7000) + cV + 1000

section StepRules

variable {W : Nat} {T : FregeFormula W → Prop} (A : NodeAtoms W) (B : StepAtoms W) {S cD : Nat}
  (hD : ∀ (Γ : FregeFormula W → Prop) (u : Nat), u < S →
    Der T Γ (fregeIff (A.v u) (A.gate u)) cD)
include hD

/-- Axiom soundness (`K`): a step passing the `K` check has a true line value. -/
theorem chkK_sound (Γ : FregeFormula W → Prop) (k : Nat) :
    Der T Γ ((B.chkK A.toRowAtoms S k).imp (A.sel S (B.q k 0))) (2 * impCost S cD + 8000) :=
  Der.le (Der.cut (isImp_sound A hD _ (B.q k 0) (B.q k 1) (B.q k 3))
    (Der.cut (isImp_sound A hD _ (B.q k 3) (B.q k 2) (B.q k 1))
      (Der.ded (H := B.chkK A.toRowAtoms S k)
        (Der.iffMPR
          (Der.iffTrans (Der.mp (Der.andEL Der.a0) Der.a2)
            (Der.iffCongrImp (Der.iffRefl (A.sel S (B.q k 1)))
              (Der.mp (Der.andER Der.a0) Der.a1)))
          (Der.axK _ _))))) (by omega)

/-- Axiom soundness (`S`): a step passing the `S` check has a true line value. -/
theorem chkS_sound (Γ : FregeFormula W → Prop) (k : Nat) :
    Der T Γ ((B.chkS A.toRowAtoms S k).imp (A.sel S (B.q k 0))) (6 * impCost S cD + 27000) :=
  Der.le (Der.cut (isImp_sound A hD _ (B.q k 0) (B.q k 5) (B.q k 8))
    (Der.cut (isImp_sound A hD _ (B.q k 5) (B.q k 1) (B.q k 4))
    (Der.cut (isImp_sound A hD _ (B.q k 4) (B.q k 2) (B.q k 3))
    (Der.cut (isImp_sound A hD _ (B.q k 8) (B.q k 6) (B.q k 7))
    (Der.cut (isImp_sound A hD _ (B.q k 6) (B.q k 1) (B.q k 2))
    (Der.cut (isImp_sound A hD _ (B.q k 7) (B.q k 1) (B.q k 3))
      (Der.ded (H := B.chkS A.toRowAtoms S k)
        (Der.iffMPR
          (Der.iffTrans (Der.mp (Der.andEL Der.a0) Der.a6)
            (Der.iffCongrImp
              (Der.iffTrans (Der.mp (Der.andEL (Der.andER Der.a0)) Der.a5)
                (Der.iffCongrImp (Der.iffRefl (A.sel S (B.q k 1)))
                  (Der.mp (Der.andEL (Der.andER (Der.andER Der.a0))) Der.a4)))
              (Der.iffTrans (Der.mp (Der.andEL (Der.andER (Der.andER (Der.andER Der.a0)))) Der.a3)
                (Der.iffCongrImp
                  (Der.mp (Der.andEL (Der.andER (Der.andER (Der.andER (Der.andER Der.a0))))) Der.a2)
                  (Der.mp (Der.andER (Der.andER (Der.andER (Der.andER (Der.andER Der.a0)))))
                    Der.a1)))))
          (Der.axS _ _ _))))))))) (by omega)

/-- Axiom soundness (double negation): a step passing the double-negation check has a true line
value. -/
theorem chkDN_sound (Γ : FregeFormula W → Prop) (k : Nat) :
    Der T Γ ((B.chkDN A.toRowAtoms S k).imp (A.sel S (B.q k 0)))
      (3 * impCost S cD + botCost S cD + 25000) :=
  Der.le (Der.cut (isImp_sound A hD _ (B.q k 0) (B.q k 3) (B.q k 1))
    (Der.cut (isImp_sound A hD _ (B.q k 3) (B.q k 2) (B.q k 4))
    (Der.cut (isImp_sound A hD _ (B.q k 2) (B.q k 1) (B.q k 4))
    (Der.cut (isBot_sound A hD _ (B.q k 4))
      (Der.ded (H := B.chkDN A.toRowAtoms S k)
        (Der.iffMPR
          (Der.iffTrans (Der.mp (Der.andEL Der.a0) Der.a4)
            (Der.iffCongrImp
              (Der.iffTrans (Der.mp (Der.andEL (Der.andER Der.a0)) Der.a3)
                (Der.iffCongrImp
                  (Der.iffTrans (Der.mp (Der.andEL (Der.andER (Der.andER Der.a0))) Der.a2)
                    (Der.iffCongrImp (Der.iffRefl (A.sel S (B.q k 1)))
                      (Der.iffFalse (Der.mp (Der.andER (Der.andER (Der.andER Der.a0))) Der.a1))))
                  (Der.iffFalse (Der.mp (Der.andER (Der.andER (Der.andER Der.a0))) Der.a1))))
              (Der.iffRefl (A.sel S (B.q k 1)))))
          (Der.axDN _))))))) (by omega)

/-- If the lines of all steps before `k` have true values, any pointer equal to one of those
line pointers selects a true value. -/
theorem earlier_sound (Γ : FregeFormula W → Prop) {k : Nat}
    (hPrev : ∀ i, i < k → Γ (A.sel S (B.q i 0))) (y : Nat → FregeFormula W) :
    Der T Γ ((B.earlier S k y).imp (A.sel S y)) (k * (21965 * S + 2000) + 25) :=
  Der.bigOrE (c := 21965 * S + 1000) (fun i hi =>
    Der.le (Der.cut (Der.selCongr S (B.q i 0) y A.v)
      (Der.ded (H := ptrEq S (B.q i 0) y)
        (Der.iffMP (Der.mp Der.a0 Der.a1) (Der.asm (Or.inr (Or.inr (hPrev i hi)))))))
      (by omega)) (by omega)

/-- Modus ponens preservation: a step passing the modus ponens check has a true line value,
given that the lines of all earlier steps have true values. -/
theorem chkMP_sound (Γ : FregeFormula W → Prop) {k : Nat}
    (hPrev : ∀ i, i < k → Γ (A.sel S (B.q i 0))) :
    Der T Γ ((B.chkMP A.toRowAtoms S k).imp (A.sel S (B.q k 0)))
      (impCost S cD + 2 * (k * (21965 * S + 2000)) + 4000) :=
  Der.le (Der.cut (earlier_sound A B hD Γ hPrev (B.q k 1))
    (Der.cut (earlier_sound A B hD _ (fun i hi => Or.inr (hPrev i hi)) (B.q k 2))
    (Der.cut (isImp_sound A hD _ (B.q k 2) (B.q k 1) (B.q k 0))
      (Der.ded (H := B.chkMP A.toRowAtoms S k)
        (Der.mp (Der.mp (Der.andEL Der.a0) Der.a3)
          (Der.iffMP (Der.mp (Der.andER (Der.andER Der.a0)) Der.a1)
            (Der.mp (Der.andEL (Der.andER Der.a0)) Der.a2))))))) (by omega)

/-- Extension soundness (forward): a step passing the forward extension check has a true line
value, because an alias node has the value of the node it points to. -/
theorem chkExtF_sound (Γ : FregeFormula W → Prop) (k : Nat) :
    Der T Γ ((B.chkExtF A.toRowAtoms S k).imp (A.sel S (B.q k 0))) (impCost S cD + extCost S cD + 3000) :=
  Der.le (Der.cut (isImp_sound A hD _ (B.q k 0) (B.q k 1) (B.q k 2))
    (Der.cut (isExt_sound A hD _ (B.q k 1) (B.q k 2))
      (Der.ded (H := B.chkExtF A.toRowAtoms S k)
        (Der.iffMPR (Der.mp (Der.andEL Der.a0) Der.a2)
          (Der.iffL (Der.mp (Der.andER Der.a0) Der.a1)))))) (by omega)

/-- Extension soundness (backward): a step passing the backward extension check has a true line
value. -/
theorem chkExtB_sound (Γ : FregeFormula W → Prop) (k : Nat) :
    Der T Γ ((B.chkExtB A.toRowAtoms S k).imp (A.sel S (B.q k 0))) (impCost S cD + extCost S cD + 3000) :=
  Der.le (Der.cut (isImp_sound A hD _ (B.q k 0) (B.q k 2) (B.q k 1))
    (Der.cut (isExt_sound A hD _ (B.q k 1) (B.q k 2))
      (Der.ded (H := B.chkExtB A.toRowAtoms S k)
        (Der.iffMPR (Der.mp (Der.andEL Der.a0) Der.a2)
          (Der.iffR (Der.mp (Der.andER Der.a0) Der.a1)))))) (by omega)

omit hD in
/-- Discarding a guard flag: from `C → Q` derive `(t ∧ C) → Q`. -/
theorem guardImp {Γ : FregeFormula W → Prop} {C Q : FregeFormula W} {c : Nat}
    (h : Der T Γ (C.imp Q) c) (t : FregeFormula W) : Der T Γ ((fregeAnd t C).imp Q) (c + 165) :=
  Der.le (Der.syll (Der.ded (H := fregeAnd t C) (Der.andER Der.a0)) h) (by omega)

/-- Step soundness: a justified step has a true line value, given that the lines of all earlier
steps have true values. -/
theorem stepOK_sound (Γ : FregeFormula W → Prop) {k : Nat}
    (hPrev : ∀ i, i < k → Γ (A.sel S (B.q i 0))) :
    Der T Γ ((B.stepOK A.toRowAtoms S k).imp (A.sel S (B.q k 0))) (stepCost S k cD) :=
  Der.le (Der.orE (guardImp (chkK_sound A B hD Γ k) (B.ty k 0))
    (Der.orE (guardImp (chkS_sound A B hD Γ k) (B.ty k 1))
    (Der.orE (guardImp (chkDN_sound A B hD Γ k) (B.ty k 2))
    (Der.orE (guardImp (chkMP_sound A B hD Γ hPrev) (B.ty k 3))
    (Der.orE (guardImp (chkExtF_sound A B hD Γ k) (B.ty k 4))
      (guardImp (chkExtB_sound A B hD Γ k) (B.ty k 5))))))) (by unfold stepCost; omega)

omit hD in
/-- Root check soundness: if the final line pointer selects only the root node, a true line
value makes the root value true. -/
theorem finalOK_sound (Γ : FregeFormula W → Prop) (root m : Nat) :
    Der T Γ ((B.finalOK S root m).imp ((A.sel S (B.q (m - 1) 0)).imp (A.v root)))
      (S * (165 * S + 7000) + 200) := by
  have hU : ∀ u, u < S → Der T Γ ((fregeAnd (B.q (m - 1) 0 u) (A.v u)).imp
      ((B.finalOK S root m).imp (A.v root))) (165 * S + 6000) := by
    intro u hu
    have hf := Der.bigAndE (T := T) (Γ := Γ) hu
      (fun u => (B.q (m - 1) 0 u).imp (rootFlag root u))
    by_cases h : u = root
    · subst h
      exact Der.le (Der.ded (H := fregeAnd (B.q (m - 1) 0 u) (A.v u))
        (Der.ded (H := B.finalOK S u m) (Der.andER Der.a1))) (by omega)
    · have hrf : rootFlag (W := W) root u = .falsum := by
        simp only [rootFlag, h, ↓reduceIte]
      rw [hrf] at hf
      exact Der.le (Der.cut hf (Der.ded (H := fregeAnd (B.q (m - 1) 0 u) (A.v u))
        (Der.ded (H := B.finalOK S root m)
          (Der.exFalso (Der.mp (Der.andEL Der.a1) (Der.mp Der.a0 Der.a2)) (A.v root)))))
        (by omega)
  have hall := Der.bigOrE (e := 165 * S + 7000) hU (by omega)
  exact Der.le (Der.app1 (fun _ g => Der.ded (H := B.finalOK S root m)
    (Der.ded (H := A.sel S (B.q (m - 1) 0))
      (Der.mp Der.a1 (Der.mp Der.a0 (Der.asm (Or.inr (Or.inr g))))))) hall) (by omega)

/-- Line-by-line induction of the reflection argument: once the first `k` line values are
derived they may be used as context formulas, at the cost of one step-soundness derivation per
line. -/
theorem lines_true {m cV : Nat}
    (hSteps : ∀ Γ : FregeFormula W → Prop, Der T Γ (bigAnd m (fun k => B.stepOK A.toRowAtoms S k)) cV)
    (Γ : FregeFormula W → Prop) :
    ∀ k, k ≤ m → ∀ (X : FregeFormula W) (c : Nat),
      Der T (fun x => (∃ i, i < k ∧ x = A.sel S (B.q i 0)) ∨ Γ x) X c →
      Der T Γ X (c + k * (stepCost S m cD + cV + 165 * m + 1000))
  | 0, _, X, c, h => Der.le (h.wk (fun γ g => g.elim (fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _))
      id)) (by omega)
  | k + 1, hk, X, c, h => by
      have hklt : k < m := hk
      have hstep : Der T (fun x => (∃ i, i < k ∧ x = A.sel S (B.q i 0)) ∨ Γ x)
          (A.sel S (B.q k 0)) (stepCost S m cD + cV + 165 * m + 1000) := by
        have hs := stepOK_sound A B hD
          (fun x => (∃ i, i < k ∧ x = A.sel S (B.q i 0)) ∨ Γ x) (k := k)
          (fun i hi => Or.inl ⟨i, hi, rfl⟩)
        have hmono : stepCost S k cD ≤ stepCost S m cD := by
          have := Nat.mul_le_mul_right (21965 * S + 2000) (Nat.le_of_lt hklt)
          unfold stepCost
          omega
        exact Der.le (Der.mp (Der.mp (hSteps _) (Der.bigAndE hklt (fun k => B.stepOK A.toRowAtoms S k))) hs)
          (by omega)
      have hcut := Der.cut hstep (h.wk (fun γ g => by
        rcases g with ⟨i, hi, rfl⟩ | g
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact Or.inr (Or.inl ⟨i, hlt, rfl⟩)
          · exact Or.inl rfl
        · exact Or.inr (Or.inr g)))
      have hE := Nat.add_mul k 1 (stepCost S m cD + cV + 165 * m + 1000)
      exact Der.le (lines_true hSteps Γ k (Nat.le_of_lt hklt) X _ hcut) (by omega)

/-- Reflection engine: from the gate definitions of all `S` nodes and the verifier formula of the
coded Extended Frege checker, `EF`-style reasoning derives the value of the root node. -/
theorem verifier_sound {root m cV : Nat}
    (hV : ∀ Γ : FregeFormula W → Prop, Der T Γ (B.verifierF A.toRowAtoms S root m) cV)
    (Γ : FregeFormula W → Prop) : Der T Γ (A.v root) (engineCost S m cD cV) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : B.verifierF A.toRowAtoms S root 0 = .falsum := rfl
    have hV0 := hV Γ
    rw [h0] at hV0
    exact Der.le (Der.exFalso hV0 (A.v root)) (by unfold engineCost; omega)
  · have hne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
    have hVF : B.verifierF A.toRowAtoms S root m =
        fregeAnd (bigAnd m (fun k => B.stepOK A.toRowAtoms S k)) (B.finalOK S root m) := by
      simp only [StepAtoms.verifierF, hne, ↓reduceIte]
    have hSteps : ∀ Γ : FregeFormula W → Prop,
        Der T Γ (bigAnd m (fun k => B.stepOK A.toRowAtoms S k)) (cV + 187) := fun Γ' => by
      have h := hV Γ'
      rw [hVF] at h
      exact Der.andEL h
    have hFin : ∀ Γ : FregeFormula W → Prop, Der T Γ (B.finalOK S root m) (cV + 27) := fun Γ' => by
      have h := hV Γ'
      rw [hVF] at h
      exact Der.andER h
    have hlast : Der T (fun x => (∃ i, i < m ∧ x = A.sel S (B.q i 0)) ∨ Γ x) (A.v root)
        (S * (165 * S + 7000) + cV + 300) :=
      Der.le (Der.mp (Der.asm (Or.inl ⟨m - 1, Nat.sub_lt hm Nat.one_pos, rfl⟩))
        (Der.mp (hFin _) (finalOK_sound A B _ root m))) (by omega)
    exact Der.le (lines_true A B hD hSteps Γ m (Nat.le_refl m) _ _ hlast)
      (by unfold engineCost; omega)

end StepRules

/-! ## Section 7: Formula Homomorphisms, Variable Blocks, and Valuations -/

/-- A map between formula algebras that commutes with falsum and implication (for example
variable lifting `liftFormula` and substitution `substFormula`). -/
structure IsHom {a b : Nat} (h : FregeFormula a → FregeFormula b) : Prop where
  -- The map preserves falsum.
  bot : h .falsum = .falsum
  -- The map commutes with implication.
  imp : ∀ x y, h (.imp x y) = .imp (h x) (h y)

/-- Variable lifting is a formula homomorphism. -/
theorem isHom_lift (a K : Nat) : IsHom (liftFormula (n := a) K) := ⟨rfl, fun _ _ => rfl⟩

/-- Substitution is a formula homomorphism. -/
theorem isHom_subst {a b : Nat} (σ : Fin a → FregeFormula b) : IsHom (substFormula σ) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Formula homomorphisms compose. -/
theorem IsHom.comp {a b c : Nat} {h : FregeFormula a → FregeFormula b}
    {g : FregeFormula b → FregeFormula c} (hh : IsHom h) (hg : IsHom g) :
    IsHom (fun x => g (h x)) :=
  ⟨by rw [hh.bot, hg.bot], fun x y => by rw [hh.imp, hg.imp]⟩

/-- Image of a row-atom family under a formula map. -/
def RowAtoms.map {a b : Nat} (R : RowAtoms a) (h : FregeFormula a → FregeFormula b) :
    RowAtoms b where
  tV := fun u => h (R.tV u)
  tI := fun u => h (R.tI u)
  tE := fun u => h (R.tE u)
  pl := fun u j => h (R.pl u j)
  pr := fun u j => h (R.pr u j)

/-- Image of a step-atom family under a formula map. -/
def StepAtoms.map {a b : Nat} (B : StepAtoms a) (h : FregeFormula a → FregeFormula b) :
    StepAtoms b where
  ty := fun k t => h (B.ty k t)
  q := fun k r u => h (B.q k r u)

namespace IsHom

variable {a b : Nat} {h : FregeFormula a → FregeFormula b} (hh : IsHom h)
include hh

/-- Homomorphisms commute with negation. -/
theorem map_neg (x : FregeFormula a) : h x.neg = (h x).neg := by
  show h (.imp x .falsum) = _
  rw [hh.imp, hh.bot]
  rfl

/-- Homomorphisms preserve the constant `⊤`. -/
theorem map_top : h fregeTop = fregeTop := by
  show h (.imp .falsum .falsum) = _
  rw [hh.imp, hh.bot]
  rfl

/-- Homomorphisms commute with conjunction. -/
theorem map_and (x y : FregeFormula a) : h (fregeAnd x y) = fregeAnd (h x) (h y) := by
  show h (.imp (.imp x (.imp y .falsum)) .falsum) = _
  rw [hh.imp, hh.imp, hh.imp, hh.bot]
  rfl

/-- Homomorphisms commute with disjunction. -/
theorem map_or (x y : FregeFormula a) : h (fregeOr x y) = fregeOr (h x) (h y) := by
  show h (.imp (.imp x .falsum) y) = _
  rw [hh.imp, hh.imp, hh.bot]
  rfl

/-- Homomorphisms commute with the biconditional. -/
theorem map_iff (x y : FregeFormula a) : h (fregeIff x y) = fregeIff (h x) (h y) := by
  unfold fregeIff
  rw [hh.map_and, hh.imp, hh.imp]

/-- Homomorphisms commute with bounded disjunction. -/
theorem map_bigOr (k : Nat) (f : Nat → FregeFormula a) :
    h (bigOr k f) = bigOr k (fun j => h (f j)) := by
  induction k with
  | zero => exact hh.bot
  | succ k ih =>
      show h (fregeOr (f k) (bigOr k f)) = fregeOr (h (f k)) (bigOr k (fun j => h (f j)))
      rw [hh.map_or, ih]

/-- Homomorphisms commute with bounded conjunction. -/
theorem map_bigAnd (k : Nat) (f : Nat → FregeFormula a) :
    h (bigAnd k f) = bigAnd k (fun j => h (f j)) := by
  induction k with
  | zero => exact hh.map_top
  | succ k ih =>
      show h (fregeAnd (f k) (bigAnd k f)) = fregeAnd (h (f k)) (bigAnd k (fun j => h (f j)))
      rw [hh.map_and, ih]

/-- Homomorphisms commute with the evaluator gate formula. -/
theorem map_gateF (tV tI tE rv L R : FregeFormula a) :
    h (gateF tV tI tE rv L R) = gateF (h tV) (h tI) (h tE) (h rv) (h L) (h R) := by
  simp only [gateF, hh.map_or, hh.map_and, hh.imp]

/-- Homomorphisms commute with the row-pointer check. -/
theorem map_rowPtr (S u : Nat) (row y : Nat → FregeFormula a) :
    h (rowPtr S u row y) = rowPtr S u (fun j => h (row j)) (fun j => h (y j)) := by
  simp only [rowPtr, hh.map_and, hh.map_bigAnd, hh.map_iff, hh.map_neg]

/-- Homomorphisms commute with the implication pointer check. -/
theorem map_isImp (R : RowAtoms a) (S : Nat) (x y z : Nat → FregeFormula a) :
    h (R.isImp S x y z) =
      (R.map h).isImp S (fun u => h (x u)) (fun u => h (y u)) (fun u => h (z u)) := by
  simp only [RowAtoms.isImp, RowAtoms.rowImp, RowAtoms.map, hh.map_and, hh.map_bigOr,
    hh.map_bigAnd, hh.imp, hh.map_neg, hh.map_rowPtr]

/-- Homomorphisms commute with the alias pointer check. -/
theorem map_isExt (R : RowAtoms a) (S : Nat) (x y : Nat → FregeFormula a) :
    h (R.isExt S x y) = (R.map h).isExt S (fun u => h (x u)) (fun u => h (y u)) := by
  simp only [RowAtoms.isExt, RowAtoms.rowExt, RowAtoms.map, hh.map_and, hh.map_bigOr,
    hh.map_bigAnd, hh.imp, hh.map_neg, hh.map_rowPtr]

/-- Homomorphisms commute with the falsum pointer check. -/
theorem map_isBot (R : RowAtoms a) (S : Nat) (f : Nat → FregeFormula a) :
    h (R.isBot S f) = (R.map h).isBot S (fun u => h (f u)) := by
  simp only [RowAtoms.isBot, RowAtoms.rowBot, RowAtoms.map, hh.map_and, hh.map_bigAnd, hh.imp,
    hh.map_neg]

/-- Homomorphisms preserve the root marker formula. -/
theorem map_rootFlag (root u : Nat) : h (rootFlag root u) = rootFlag root u := by
  unfold rootFlag
  by_cases hu : u = root
  · simp only [hu, ↓reduceIte, hh.map_top]
  · simp only [hu, ↓reduceIte, hh.bot]

/-- Homomorphisms commute with the step-justification formula. -/
theorem map_stepOK (B : StepAtoms a) (R : RowAtoms a) (S k : Nat) :
    h (B.stepOK R S k) = (B.map h).stepOK (R.map h) S k := by
  simp only [StepAtoms.stepOK, StepAtoms.chkK, StepAtoms.chkS, StepAtoms.chkDN, StepAtoms.chkMP,
    StepAtoms.chkExtF, StepAtoms.chkExtB, StepAtoms.earlier, ptrEq, StepAtoms.map, hh.map_or,
    hh.map_and, hh.map_bigOr, hh.map_bigAnd, hh.map_iff, hh.map_isImp, hh.map_isExt,
    hh.map_isBot]

/-- Homomorphisms commute with the verifier formula of the coded Extended Frege checker. -/
theorem map_verifierF (B : StepAtoms a) (R : RowAtoms a) (S root m : Nat) :
    h (B.verifierF R S root m) = (B.map h).verifierF (R.map h) S root m := by
  unfold StepAtoms.verifierF
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte, hh.bot]
  · simp only [hm, ↓reduceIte, hh.map_and, hh.map_bigAnd, hh.map_stepOK, StepAtoms.finalOK,
      hh.imp, hh.map_rootFlag, StepAtoms.map]

end IsHom

/-- A conditional with a refuted condition takes its `else` branch. -/
theorem ifNeg {c : Prop} [Decidable c] {α : Type} {t e : α} (h : ¬ c) :
    (if c then t else e) = e := by
  simp only [h, ↓reduceIte]

/-- A conditional with a true condition takes its `then` branch. -/
theorem ifPos {c : Prop} [Decidable c] {α : Type} {t e : α} (h : c) :
    (if c then t else e) = t := by
  simp only [h, ↓reduceIte]

/-- The variable with index `i` over `W` variables, or falsum when `i` is out of range. -/
def mkVar (W i : Nat) : FregeFormula W :=
  if h : i < W then .var ⟨i, h⟩ else .falsum

/-- Bit `i` of a block of `lim` consecutive variables starting at index `base` (falsum outside
the block). -/
def bit (W base lim i : Nat) : FregeFormula W :=
  if i < lim then mkVar W (base + i) else .falsum

/-- An in-range `mkVar` is a genuine variable. -/
theorem mkVar_of_lt {W i : Nat} (h : i < W) : mkVar W i = .var ⟨i, h⟩ := by
  simp only [mkVar, h, ↓reduceDIte]

/-- Inside its block, `bit` is the corresponding variable. -/
theorem bit_of_lt {W base lim i : Nat} (h : i < lim) : bit W base lim i = mkVar W (base + i) :=
  ifPos h

/-- Outside its block, `bit` is falsum. -/
theorem bit_of_ge {W base lim i : Nat} (h : ¬ i < lim) : bit W base lim i = .falsum :=
  ifNeg h

/-- Lifting an in-range variable keeps its index. -/
theorem lift_mkVar {W i : Nat} (K : Nat) (h : i < W) :
    liftFormula K (mkVar W i) = mkVar (W + K) i := by
  rw [mkVar_of_lt h, mkVar_of_lt (Nat.lt_add_right K h)]
  rfl

/-- Lifting a bit of a block lying inside the variable range keeps its position. -/
theorem lift_bit {W base lim : Nat} (K i : Nat) (h : base + lim ≤ W) :
    liftFormula K (bit W base lim i) = bit (W + K) base lim i := by
  by_cases hi : i < lim
  · rw [bit_of_lt hi, bit_of_lt hi]
    exact lift_mkVar K (by omega)
  · rw [bit_of_ge hi, bit_of_ge hi]
    rfl

section UsesLt

variable {W k : Nat} {x y : FregeFormula W}

/-- A variable with index below `k` only uses variables below `k`. -/
theorem usesLt_mkVar {i : Nat} (h : i < k) : formulaUsesVarsLt k (mkVar W i) = true := by
  by_cases hi : i < W
  · rw [mkVar_of_lt hi]
    exact decide_eq_true h
  · simp only [mkVar, hi, ↓reduceDIte]
    rfl

/-- A block bit only uses variables below `k` when its in-block position lies below `k`. -/
theorem usesLt_bit {base lim i : Nat} (h : i < lim → base + i < k) :
    formulaUsesVarsLt k (bit W base lim i) = true := by
  by_cases hi : i < lim
  · rw [bit_of_lt hi]
    exact usesLt_mkVar (h hi)
  · rw [bit_of_ge hi]
    rfl

/-- Variable-range bound for an implication. -/
theorem usesLt_imp (hx : formulaUsesVarsLt k x = true) (hy : formulaUsesVarsLt k y = true) :
    formulaUsesVarsLt k (.imp x y) = true := by
  show (formulaUsesVarsLt k x && formulaUsesVarsLt k y) = true
  rw [hx, hy]
  rfl

/-- Variable-range bound for a negation. -/
theorem usesLt_neg (hx : formulaUsesVarsLt k x = true) : formulaUsesVarsLt k x.neg = true :=
  usesLt_imp hx rfl

/-- Variable-range bound for a conjunction. -/
theorem usesLt_and (hx : formulaUsesVarsLt k x = true) (hy : formulaUsesVarsLt k y = true) :
    formulaUsesVarsLt k (fregeAnd x y) = true :=
  usesLt_neg (usesLt_imp hx (usesLt_neg hy))

/-- Variable-range bound for a disjunction. -/
theorem usesLt_or (hx : formulaUsesVarsLt k x = true) (hy : formulaUsesVarsLt k y = true) :
    formulaUsesVarsLt k (fregeOr x y) = true :=
  usesLt_imp (usesLt_neg hx) hy

/-- Variable-range bound for a biconditional. -/
theorem usesLt_iff (hx : formulaUsesVarsLt k x = true) (hy : formulaUsesVarsLt k y = true) :
    formulaUsesVarsLt k (fregeIff x y) = true :=
  usesLt_and (usesLt_imp hx hy) (usesLt_imp hy hx)

/-- Variable-range bound for a bounded disjunction. -/
theorem usesLt_bigOr {b : Nat} {f : Nat → FregeFormula W}
    (h : ∀ j, j < b → formulaUsesVarsLt k (f j) = true) :
    formulaUsesVarsLt k (bigOr b f) = true := by
  induction b with
  | zero => rfl
  | succ b ih =>
      exact usesLt_or (h b (Nat.lt_succ_self b)) (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))

/-- Variable-range bound for an evaluator gate: it suffices that the row formulas of node `u`
and the values of the earlier nodes stay below `k`. -/
theorem usesLt_gate (A : NodeAtoms W) {u : Nat} (h1 : formulaUsesVarsLt k (A.tV u) = true)
    (h2 : formulaUsesVarsLt k (A.tI u) = true) (h3 : formulaUsesVarsLt k (A.tE u) = true)
    (h4 : formulaUsesVarsLt k (A.rv u) = true)
    (hl : ∀ j, j < u → formulaUsesVarsLt k (A.pl u j) = true)
    (hr : ∀ j, j < u → formulaUsesVarsLt k (A.pr u j) = true)
    (hv : ∀ j, j < u → formulaUsesVarsLt k (A.v j) = true) :
    formulaUsesVarsLt k (A.gate u) = true :=
  usesLt_or (usesLt_and h1 h4)
    (usesLt_or (usesLt_and h2 (usesLt_imp
      (usesLt_bigOr (fun j hj => usesLt_and (hl j hj) (hv j hj)))
      (usesLt_bigOr (fun j hj => usesLt_and (hr j hj) (hv j hj)))))
      (usesLt_and h3 (usesLt_bigOr (fun j hj => usesLt_and (hl j hj) (hv j hj)))))

end UsesLt

/-- Truth value of a formula under a valuation of variable indices. -/
def evalN {W : Nat} (s : Nat → Bool) (φ : FregeFormula W) : Bool :=
  φ.eval (fun v => s v.val)

/-- Bounded Boolean disjunction mirroring `bigOr`. -/
def bOr : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | b + 1, f => f b || bOr b f

section EvalN

variable {W : Nat} (s : Nat → Bool)

/-- Valuation of an implication. -/
theorem evalN_imp (x y : FregeFormula W) : evalN s (.imp x y) = (!evalN s x || evalN s y) := rfl

/-- Valuation of a conjunction. -/
theorem evalN_and (x y : FregeFormula W) : evalN s (fregeAnd x y) = (evalN s x && evalN s y) :=
  fregeAnd_eval x y _

/-- Valuation of a disjunction. -/
theorem evalN_or (x y : FregeFormula W) : evalN s (fregeOr x y) = (evalN s x || evalN s y) :=
  fregeOr_eval x y _

/-- Valuation of a biconditional. -/
theorem evalN_iff (x y : FregeFormula W) : evalN s (fregeIff x y) = (evalN s x == evalN s y) :=
  fregeIff_eval x y _

/-- Valuation of a bounded disjunction. -/
theorem evalN_bigOr (b : Nat) (f : Nat → FregeFormula W) :
    evalN s (bigOr b f) = bOr b (fun j => evalN s (f j)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      show evalN s (fregeOr (f b) (bigOr b f)) = (evalN s (f b) || bOr b (fun j => evalN s (f j)))
      rw [evalN_or, ih]

/-- Valuation of an in-range variable. -/
theorem evalN_mkVar {i : Nat} (h : i < W) : evalN s (mkVar W i) = s i := by
  rw [mkVar_of_lt h]
  rfl

/-- Valuation of a block bit whose block lies inside the variable range. -/
theorem evalN_bit {base lim : Nat} (i : Nat) (h : base + lim ≤ W) :
    evalN s (bit W base lim i) = (decide (i < lim) && s (base + i)) := by
  by_cases hi : i < lim
  · rw [bit_of_lt hi, evalN_mkVar s (by omega), decide_eq_true hi, Bool.true_and]
  · rw [bit_of_ge hi, decide_eq_false hi, Bool.false_and]
    rfl

/-- Lifting a formula does not change its valuation. -/
theorem evalN_lift (K : Nat) (φ : FregeFormula W) : evalN s (liftFormula K φ) = evalN s φ := by
  unfold evalN
  rw [liftFormula_eval]
  rfl

/-- Valuations agreeing on all variables below `k` agree on formulas using only those. -/
theorem evalN_congr_lt {t : Nat → Bool} {k : Nat} {φ : FregeFormula W}
    (hk : formulaUsesVarsLt k φ = true) (h : ∀ j, j < k → s j = t j) :
    evalN s φ = evalN t φ :=
  formulaUsesVarsLt_eval_congr hk (fun v hv => h v.val hv)

/-- Valuations agreeing on all `W` variable indices agree on every formula over `W` variables. -/
theorem evalN_congr {t : Nat → Bool} (φ : FregeFormula W) (h : ∀ j, j < W → s j = t j) :
    evalN s φ = evalN t φ := by
  induction φ with
  | var v => exact h v.val v.isLt
  | falsum => rfl
  | imp x y ih₁ ih₂ => rw [evalN_imp, evalN_imp, ih₁, ih₂]

end EvalN

/-- A Boolean circuit over `N` input variables whose gates are formulas: gate `i` is defined by a
formula over the inputs and the earlier gates, and the output is a formula over inputs and all
gates. The gate variables are the indices `N, ..., N + gateCount - 1`. -/
structure GateCircuit (N : Nat) where
  -- Number of gates.
  gateCount : Nat
  -- Defining formula of gate `i`.
  gates : Nat → FregeFormula (N + gateCount)
  -- Gate `i` only reads the inputs and gates `0, ..., i - 1`.
  gates_valid : ∀ i, i < gateCount → formulaUsesVarsLt (N + i) (gates i) = true
  -- Output formula.
  out : FregeFormula (N + gateCount)

namespace GateCircuit

variable {N : Nat} (C : GateCircuit N)

/-- Valuation after evaluating the first `i` gates on the input valuation `s`. -/
def run (C : GateCircuit N) : Nat → (Nat → Bool) → Nat → Bool
  | 0, s => s
  | i + 1, s => fun j => if j = N + i then evalN (run C i s) (C.gates i) else run C i s j

/-- Output value of the circuit on the input valuation `s`. -/
def eval (s : Nat → Bool) : Bool :=
  evalN (C.run C.gateCount s) C.out

/-- Evaluating further gates does not change the values below the first of them. -/
theorem run_stable {i i' : Nat} (h : i ≤ i') (s : Nat → Bool) {j : Nat} (hj : j < N + i) :
    C.run i' s j = C.run i s j := by
  induction i' with
  | zero =>
      have h0 : i = 0 := Nat.le_zero.mp h
      rw [h0]
  | succ i' ih =>
      rcases Nat.lt_or_eq_of_le h with hlt | rfl
      · show (if j = N + i' then _ else C.run i' s j) = _
        rw [ifNeg (by omega)]
        exact ih (Nat.le_of_lt_succ hlt)
      · rfl

/-- After its evaluation, every gate variable carries the value of its defining formula. -/
theorem run_gate {i i' : Nat} (h : i < i') (hi' : i' ≤ C.gateCount) (s : Nat → Bool) :
    C.run i' s (N + i) = evalN (C.run i' s) (C.gates i) := by
  have h1 : C.run i' s (N + i) = C.run (i + 1) s (N + i) := C.run_stable h s (by omega)
  have h2 : C.run (i + 1) s (N + i) = evalN (C.run i s) (C.gates i) := by
    show (if N + i = N + i then _ else _) = _
    rw [ifPos rfl]
  rw [h1, h2]
  exact evalN_congr_lt _ (C.gates_valid i (by omega))
    (fun j hj => (C.run_stable (Nat.le_of_lt h) s hj).symm)

/-- Uniqueness of circuit evaluation: a valuation agreeing with the input and satisfying the
first `i` gate equations agrees with the run on the inputs and the first `i` gate variables. -/
theorem run_unique {i : Nat} (hi : i ≤ C.gateCount) (s t : Nat → Bool)
    (hbase : ∀ j, j < N → t j = s j)
    (hg : ∀ i', i' < i → t (N + i') = evalN t (C.gates i')) :
    ∀ j, j < N + i → t j = C.run i s j := by
  induction i with
  | zero => intro j hj; exact hbase j hj
  | succ i ih =>
      intro j hj
      have ih' := ih (by omega) (fun i' hi' => hg i' (by omega))
      show t j = (if j = N + i then _ else C.run i s j)
      by_cases hji : j = N + i
      · rw [ifPos hji, hji, hg i (Nat.lt_succ_self i)]
        exact evalN_congr_lt _ (C.gates_valid i (by omega)) ih'
      · rw [ifNeg hji]
        exact ih' j (by omega)

end GateCircuit

/-! ## Section 8: Formula Codes, Circuit Proof Systems, and the Reflection Formula -/

/-- Number of bits in one row of a formula code of size parameter `n`: three type flags, `n`
variable selectors, and two child selectors of `n + 1` positions each. -/
def rowWidth (n : Nat) : Nat := 3 + n + 2 * (n + 1)

/-- Number of bits of a formula code of size parameter `n`: a table of `n + 1` nodes (node `n`
is the root) over the propositional variables `x_0, ..., x_{n-1}`. -/
def codeLen (n : Nat) : Nat := (n + 1) * rowWidth n

/-- Row formulas of the formula code stored in the first `codeLen n` variables. -/
def codeRows (W n : Nat) : RowAtoms W where
  tV := fun u => bit W 0 (codeLen n) (u * rowWidth n)
  tI := fun u => bit W 0 (codeLen n) (u * rowWidth n + 1)
  tE := fun u => bit W 0 (codeLen n) (u * rowWidth n + 2)
  pl := fun u j => bit W 0 (codeLen n) (u * rowWidth n + 3 + n + j)
  pr := fun u j => bit W 0 (codeLen n) (u * rowWidth n + 3 + n + (n + 1) + j)

/-- Variable selector `i` of node `u` in the formula code. -/
def codeSelV (W n u i : Nat) : FregeFormula W :=
  bit W 0 (codeLen n) (u * rowWidth n + 3 + i)

/-- Atoms of the universal formula evaluator: the formula code occupies variables
`0, ..., codeLen n - 1`, the assignment `α` the `n` variables from `offA`, and the node values
the `n + 1` variables from `offA + n`. -/
def evalAtoms (W n offA : Nat) : NodeAtoms W where
  toRowAtoms := codeRows W n
  rv := fun u => bigOr n (fun i => fregeAnd (codeSelV W n u i) (bit W offA n i))
  v := fun u => bit W (offA + n) (n + 1) u

/-- The universal formula evaluator `evalFormCirc n`: a circuit with inputs `(φ_bits, α_bits)`
and one gate per node of the formula code, whose output is the value of the root node `n`. -/
def evalFormCirc (n : Nat) : GateCircuit (codeLen n + n) where
  gateCount := n + 1
  gates := fun u => (evalAtoms (codeLen n + n + (n + 1)) n (codeLen n)).gate u
  gates_valid := fun u _ => usesLt_gate _
    (usesLt_bit (fun h => by omega)) (usesLt_bit (fun h => by omega))
    (usesLt_bit (fun h => by omega))
    (usesLt_bigOr (fun i _ => usesLt_and (usesLt_bit (fun h => by omega))
      (usesLt_bit (fun h => by omega))))
    (fun j _ => usesLt_bit (fun h => by omega)) (fun j _ => usesLt_bit (fun h => by omega))
    (fun j hj => usesLt_bit (fun h => by omega))
  out := (evalAtoms (codeLen n + n + (n + 1)) n (codeLen n)).v n

/-- Valuation reading a bit string (positions beyond its length read `false`). -/
def bitsVal (w : List Bool) : Nat → Bool := fun i => w.getD i false

/-- Concatenation of two valuations: the first `len` indices read `s`, the rest read `t`. -/
def joinVal (len : Nat) (s t : Nat → Bool) : Nat → Bool :=
  fun i => if i < len then s i else t (i - len)

/-- Standard-model evaluation of the formula coded by the bit string `c` (size parameter `n`)
under the assignment `α`, computed by the universal evaluator `evalFormCirc n`. -/
def codeEval (n : Nat) (c α : List Bool) : Bool :=
  (evalFormCirc n).eval (joinVal (codeLen n) (bitsVal c) (bitsVal α))

/-- A propositional proof system presented by a family of verifier circuits: `verifier n m`
reads a formula code of size parameter `n` and a proof of `proofLen n m` bits. -/
structure CircuitProofSystem where
  -- Number of proof bits at size parameters `(n, m)`.
  proofLen : Nat → Nat → Nat
  -- Verifier circuit on inputs `(φ_bits, π_bits)`.
  verifier : (n m : Nat) → GateCircuit (codeLen n + proofLen n m)

namespace CircuitProofSystem

/-- The verifier accepts the proof `π` of the formula code `c` at size parameters `(n, m)`. -/
def accepts (P : CircuitProofSystem) (n m : Nat) (c π : List Bool) : Bool :=
  (P.verifier n m).eval (joinVal (codeLen n) (bitsVal c) (bitsVal π))

/-- Soundness: every accepted formula code evaluates to `true` under every assignment. -/
def Sound (P : CircuitProofSystem) : Prop :=
  ∀ (n m : Nat) (c π : List Bool), P.accepts n m c π = true → ∀ α : List Bool, codeEval n c α = true

end CircuitProofSystem

/-- Number of variables of the verifier part of the reflection formula: formula code, proof,
and verifier gates. -/
abbrev rfnBase (P : CircuitProofSystem) (n m : Nat) : Nat :=
  codeLen n + P.proofLen n m + (P.verifier n m).gateCount

/-- Number of variables of the reflection formula: the verifier part followed by the assignment
`α` (`n` variables) and the evaluator's node values (`n + 1` variables). -/
abbrev rfnW (P : CircuitProofSystem) (n m : Nat) : Nat :=
  rfnBase P n m + (n + (n + 1))

/-- Evaluator atoms placed in the variable layout of the reflection formula. -/
def rfnAtoms (P : CircuitProofSystem) (n m : Nat) : NodeAtoms (rfnW P n m) :=
  evalAtoms (rfnW P n m) n (rfnBase P n m)

/-- Hypotheses of the reflection principle: the gate definitions of the verifier, its output
("`π` is a `P`-proof of `φ`"), and the gate definitions of the evaluator on `(φ, α)`. -/
def rfnHyps (P : CircuitProofSystem) (n m : Nat) : List (FregeFormula (rfnW P n m)) :=
  (List.range (P.verifier n m).gateCount).map (fun i => liftFormula (n + (n + 1))
      (fregeIff (mkVar _ (codeLen n + P.proofLen n m + i)) ((P.verifier n m).gates i)))
    ++ (liftFormula (n + (n + 1)) (P.verifier n m).out ::
      (List.range (n + 1)).map
        (fun u => fregeIff ((rfnAtoms P n m).v u) ((rfnAtoms P n m).gate u)))

/-- Conclusion of the reflection principle: the evaluator's root value ("`α` satisfies `φ`"). -/
def rfnGoal (P : CircuitProofSystem) (n m : Nat) : FregeFormula (rfnW P n m) :=
  (rfnAtoms P n m).v n

/-- The propositional reflection formula `rfnFormula P n m` over the variables
`(φ_bits, π_bits, verifier gates, α_bits, evaluator gates)`: if the gate variables carry the
computations of the verifier and the evaluator and the verifier accepts `(φ, π)`, then `α`
satisfies `φ`. -/
def rfnFormula (P : CircuitProofSystem) (n m : Nat) : FregeFormula (rfnW P n m) :=
  (fregeConj (rfnHyps P n m)).imp (rfnGoal P n m)

/-- Extended Frege proves the reflection formula of `P` at `(n, m)` within size `s`. -/
def EFProvesRfn (P : CircuitProofSystem) (n m s : Nat) : Prop :=
  ∃ π : EFDeriv [] (rfnFormula P n m), π.size ≤ s

/-- Unpacking a lifted hypothesis conjunction: a derivation using the lifted members of `hs` as
context formulas can use the lifted conjunction `fregeConj hs` instead. -/
theorem conjUnpack {W K : Nat} {T : FregeFormula (W + K) → Prop} :
    ∀ (hs : List (FregeFormula W)) (Γ : FregeFormula (W + K) → Prop) (X : FregeFormula (W + K))
      (c : Nat), Der T (fun x => (∃ h, h ∈ hs ∧ x = liftFormula K h) ∨ Γ x) X c →
      Der T (fun x => x = liftFormula K (fregeConj hs) ∨ Γ x) X (c + 220 * hs.length)
  | [], Γ, X, c, h => Der.le (h.wk (fun γ g => g.elim
      (fun ⟨_, hm, _⟩ => absurd hm List.not_mem_nil) Or.inr)) (Nat.le_add_right _ _)
  | h0 :: rest, Γ, X, c, h => by
      have e1 : Der T (fun x => x = liftFormula K (fregeConj (h0 :: rest)) ∨ Γ x)
          (liftFormula K h0) 188 :=
        Der.andEL (A := liftFormula K h0) (B := liftFormula K (fregeConj rest))
          (Der.asm (Or.inl rfl))
      have e2 : Der T (fun x => x = liftFormula K h0 ∨
          (x = liftFormula K (fregeConj (h0 :: rest)) ∨ Γ x))
          (liftFormula K (fregeConj rest)) 28 :=
        Der.andER (A := liftFormula K h0) (B := liftFormula K (fregeConj rest))
          (Der.asm (Or.inr (Or.inl rfl)))
      have ih := conjUnpack rest (fun x => x = liftFormula K h0 ∨
          (x = liftFormula K (fregeConj (h0 :: rest)) ∨ Γ x)) X c (h.wk (fun γ g => by
        rcases g with ⟨h', hm, rfl⟩ | g
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨h', hm', rfl⟩
        · exact Or.inr (Or.inr (Or.inr g))))
      exact Der.le (Der.cut e1 (Der.cut e2 ih)) (by simp only [List.length_cons]; omega)

/-- Deduction theorem for whole hypothesis lists: a `Der` derivation of a lifted goal from the
primitive lines of `(hyps, D)` yields a hypothesis-free derivation of the lifted implication
`fregeConj hyps → goal` over the same extension definitions. -/
theorem der_conj_deduction {W K : Nat} {hyps : List (FregeFormula W)}
    {D : List (FregeFormula (W + K))} {goal : FregeFormula W} {c : Nat}
    (h : Der (Prim hyps D) (fun _ => False) (liftFormula K goal) c) :
    Der (Prim ([] : List (FregeFormula W)) D) (fun _ => False)
      (liftFormula K ((fregeConj hyps).imp goal)) (5 * (c + 220 * hyps.length)) := by
  have h1 : Der (Prim ([] : List (FregeFormula W)) D)
      (fun x => (∃ h, h ∈ hyps ∧ x = liftFormula K h) ∨ False) (liftFormula K goal) c :=
    h.mono (fun γ t => by
      cases t with
      | hyp hm => exact Or.inr (Or.inl ⟨_, hm, rfl⟩)
      | extFwd i hi hl => exact Or.inl (Prim.extFwd i hi hl)
      | extBwd i hi hl => exact Or.inl (Prim.extBwd i hi hl)) (fun γ g => g.elim)
  exact Der.ded (conjUnpack hyps (fun _ => False) _ _ h1)

/-! ## Section 9: The Coded Extended Frege System and Its Self-Reflection -/

/-- Number of bits in one proof-node row of a coded Extended Frege proof with `m` extra nodes:
three type flags, `n` variable selectors, and two child selectors over all `n + 1 + m` nodes. -/
def rowWidthP (n m : Nat) : Nat := 3 + n + 2 * (n + 1 + m)

/-- Number of bits of one proof step: six type flags and nine node pointers. -/
def stepWidth (n m : Nat) : Nat := 6 + 9 * (n + 1 + m)

/-- Number of bits of a coded Extended Frege proof with `m` extra table nodes and `m` steps. -/
def efProofLen (n m : Nat) : Nat := m * rowWidthP n m + m * stepWidth n m

/-- Row formulas of the full node table of a coded Extended Frege proof: nodes `u ≤ n` are the
rows of the formula code, nodes `n + 1 + t` (`t < m`) are rows stored in the proof. -/
def efRows (W n m : Nat) : RowAtoms W where
  tV := fun u => if u ≤ n then (codeRows W n).tV u
    else bit W (codeLen n) (efProofLen n m) ((u - (n + 1)) * rowWidthP n m)
  tI := fun u => if u ≤ n then (codeRows W n).tI u
    else bit W (codeLen n) (efProofLen n m) ((u - (n + 1)) * rowWidthP n m + 1)
  tE := fun u => if u ≤ n then (codeRows W n).tE u
    else bit W (codeLen n) (efProofLen n m) ((u - (n + 1)) * rowWidthP n m + 2)
  pl := fun u j => if u ≤ n then (codeRows W n).pl u j
    else bit W (codeLen n) (efProofLen n m) ((u - (n + 1)) * rowWidthP n m + 3 + n + j)
  pr := fun u j => if u ≤ n then (codeRows W n).pr u j
    else bit W (codeLen n) (efProofLen n m)
      ((u - (n + 1)) * rowWidthP n m + 3 + n + (n + 1 + m) + j)

/-- Variable selector `i` of node `u` in the full node table of a coded proof. -/
def efSelV (W n m u i : Nat) : FregeFormula W :=
  if u ≤ n then codeSelV W n u i
  else bit W (codeLen n) (efProofLen n m) ((u - (n + 1)) * rowWidthP n m + 3 + i)

/-- Step formulas of a coded Extended Frege proof, stored after the `m` proof-node rows. -/
def efSteps (W n m : Nat) : StepAtoms W where
  ty := fun k t => bit W (codeLen n) (efProofLen n m)
    (m * rowWidthP n m + k * stepWidth n m + t)
  q := fun k r u => bit W (codeLen n) (efProofLen n m)
    (m * rowWidthP n m + k * stepWidth n m + 6 + r * (n + 1 + m) + u)

/-- Verifier formula of the coded Extended Frege checker on `(φ_bits, π_bits)`: every one of the
`m` steps is a Frege axiom instance, modus ponens from two earlier lines, or an extension axiom,
and the last line is the root node of `φ`. -/
def efVerifierFormula (n m : Nat) : FregeFormula (codeLen n + efProofLen n m + 0) :=
  (efSteps _ n m).verifierF (efRows _ n m) (n + 1 + m) n m

/-- The Extended Frege proof checker `efVerifierCirc n m` as a (gate-free) verifier circuit. -/
def efVerifierCirc (n m : Nat) : GateCircuit (codeLen n + efProofLen n m) where
  gateCount := 0
  gates := fun _ => .falsum
  gates_valid := fun i hi => absurd hi (Nat.not_lt_zero i)
  out := efVerifierFormula n m

/-- Extended Frege on coded formulas and coded proofs, as a circuit proof system. -/
def efCodeSystem : CircuitProofSystem where
  proofLen := efProofLen
  verifier := efVerifierCirc

/-- Number of variables of the reflection formula of the coded Extended Frege system. -/
abbrev efW (n m : Nat) : Nat := rfnW efCodeSystem n m

/-- Lifting from the verifier's variables to the derivation's variables (reflection variables
followed by `m` extension variables). -/
def efLift (n m : Nat) (x : FregeFormula (codeLen n + efProofLen n m + 0)) :
    FregeFormula (efW n m + m) :=
  liftFormula m (liftFormula (n + (n + 1)) x)

/-- `efLift` is a formula homomorphism. -/
theorem efLift_isHom (n m : Nat) : IsHom (efLift n m) :=
  IsHom.comp (h := liftFormula (n := codeLen n + efProofLen n m + 0) (n + (n + 1)))
    (g := liftFormula (n := efW n m) m) (isHom_lift _ _) (isHom_lift _ _)

/-- Node atoms used by the self-reflection derivation: rows of the full table, assignment bits,
the evaluator's value variables for the nodes of `φ`, and one fresh extension variable for the
value of each of the `m` proof nodes. -/
def efNodeAtoms (n m : Nat) : NodeAtoms (efW n m + m) where
  toRowAtoms := (efRows _ n m).map (efLift n m)
  rv := fun u => bigOr n (fun i => fregeAnd (efLift n m (efSelV _ n m u i))
    (liftFormula m (bit (efW n m) (rfnBase efCodeSystem n m) n i)))
  v := fun u => if u ≤ n
    then liftFormula m (bit (efW n m) (rfnBase efCodeSystem n m + n) (n + 1) u)
    else mkVar (efW n m + m) (efW n m + (u - (n + 1)))

/-- Extension definitions of the self-reflection derivation: the value of proof node
`n + 1 + t` is defined by its evaluator gate over the earlier node values. -/
def efExtDefs (n m : Nat) : List (FregeFormula (efW n m + m)) :=
  (List.range m).map (fun t => (efNodeAtoms n m).gate (n + 1 + t))

/-- Size bound for the Extended Frege proof of its own reflection formula at `(n, m)`. -/
def efRfnSize (n m : Nat) : Nat :=
  m + (5 * (engineCost (n + 1 + m) m 30 1 + 220 * (n + 2)) + 6)

/-- The extension-definition list has one entry per proof node. -/
theorem efExtDefs_length (n m : Nat) : (efExtDefs n m).length = m := by
  simp only [efExtDefs, List.length_map, List.length_range]

/-- Entry `t` of the extension-definition list is the evaluator gate of proof node `n + 1 + t`. -/
theorem efExtDefs_getD (n m : Nat) {t : Nat} (ht : t < m) :
    (efExtDefs n m).getD t .falsum = (efNodeAtoms n m).gate (n + 1 + t) := by
  simp only [efExtDefs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
    Option.map_some, Option.getD_some]

/-- Acyclicity of a list of extension definitions given as a function on an index range. -/
theorem extDefsValid_range {W K : Nat} (f : Nat → FregeFormula (W + K)) :
    ∀ (len idx : Nat), (∀ t, t < len → formulaUsesVarsLt (W + (idx + t)) (f (idx + t)) = true) →
      extDefsValid W K idx ((List.range' idx len).map f) = true
  | 0, _, _ => rfl
  | len + 1, idx, h => by
      rw [List.range'_succ, List.map_cons]
      show (formulaUsesVarsLt (W + idx) (f idx) &&
        extDefsValid W K (idx + 1) ((List.range' (idx + 1) len).map f)) = true
      have h0 : formulaUsesVarsLt (W + idx) (f idx) = true := h 0 (Nat.succ_pos len)
      rw [h0, Bool.true_and]
      refine extDefsValid_range f len (idx + 1) (fun t ht => ?_)
      have hidx : idx + (t + 1) = idx + 1 + t := by omega
      rw [← hidx]
      exact h (t + 1) (Nat.succ_lt_succ ht)

/-- The extension definitions of the self-reflection derivation are acyclic. -/
theorem efExtDefs_valid (n m : Nat) : extDefsValid (efW n m) m 0 (efExtDefs n m) = true := by
  unfold efExtDefs
  rw [List.range_eq_range']
  refine extDefsValid_range _ m 0 (fun t _ => ?_)
  have hk : efW n m ≤ efW n m + (0 + t) := Nat.le_add_right _ _
  refine usesLt_gate _ (formulaUsesVarsLt_lift _ hk) (formulaUsesVarsLt_lift _ hk)
    (formulaUsesVarsLt_lift _ hk)
    (usesLt_bigOr (fun i _ => usesLt_and (formulaUsesVarsLt_lift _ hk)
      (formulaUsesVarsLt_lift _ hk)))
    (fun j _ => formulaUsesVarsLt_lift _ hk) (fun j _ => formulaUsesVarsLt_lift _ hk)
    (fun j hj => ?_)
  show formulaUsesVarsLt _ (if j ≤ n then _ else _) = true
  by_cases hjn : j ≤ n
  · rw [ifPos hjn]
    exact formulaUsesVarsLt_lift _ hk
  · rw [ifNeg hjn]
    exact usesLt_mkVar (by omega)

/-- The verifier's output formula is one of the reflection hypotheses. -/
theorem rfnHyps_out_mem (P : CircuitProofSystem) (n m : Nat) :
    liftFormula (n + (n + 1)) (P.verifier n m).out ∈ rfnHyps P n m :=
  List.mem_append_right _ List.mem_cons_self

/-- Every evaluator gate definition is one of the reflection hypotheses. -/
theorem rfnHyps_gate_mem (P : CircuitProofSystem) (n m : Nat) {u : Nat} (hu : u ≤ n) :
    fregeIff ((rfnAtoms P n m).v u) ((rfnAtoms P n m).gate u) ∈ rfnHyps P n m :=
  List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨u, List.mem_range.mpr (Nat.lt_succ_of_le hu), rfl⟩))

/-- Every verifier gate definition is one of the reflection hypotheses. -/
theorem rfnHyps_def_mem (P : CircuitProofSystem) (n m : Nat) {i : Nat}
    (hi : i < (P.verifier n m).gateCount) :
    liftFormula (n + (n + 1)) (fregeIff (mkVar _ (codeLen n + P.proofLen n m + i))
      ((P.verifier n m).gates i)) ∈ rfnHyps P n m :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- Number of reflection hypotheses. -/
theorem rfnHyps_length (P : CircuitProofSystem) (n m : Nat) :
    (rfnHyps P n m).length = (P.verifier n m).gateCount + (n + 2) := by
  simp only [rfnHyps, List.length_append, List.length_map, List.length_range, List.length_cons]

/-- Lifting a formula-code bit from the verifier's variables to the derivation's variables. -/
theorem efLift_codeBit (n m idx : Nat) :
    efLift n m (bit _ 0 (codeLen n) idx) = liftFormula m (bit (efW n m) 0 (codeLen n) idx) :=
  congrArg (liftFormula m) (lift_bit (n + (n + 1)) idx
    (show 0 + codeLen n ≤ codeLen n + efProofLen n m + 0 by omega))

/-- On the nodes of `φ`, the gates of the self-reflection atoms are the lifted evaluator gates of
the reflection formula. -/
theorem efGate_lift {n m u : Nat} (hu : u ≤ n) :
    liftFormula m ((rfnAtoms efCodeSystem n m).gate u) = (efNodeAtoms n m).gate u := by
  have hh := isHom_lift (efW n m) m
  have e1 : (efNodeAtoms n m).tV u = liftFormula m ((rfnAtoms efCodeSystem n m).tV u) := by
    show efLift n m (if u ≤ n then _ else _) = _
    rw [ifPos hu]
    exact efLift_codeBit n m _
  have e2 : (efNodeAtoms n m).tI u = liftFormula m ((rfnAtoms efCodeSystem n m).tI u) := by
    show efLift n m (if u ≤ n then _ else _) = _
    rw [ifPos hu]
    exact efLift_codeBit n m _
  have e3 : (efNodeAtoms n m).tE u = liftFormula m ((rfnAtoms efCodeSystem n m).tE u) := by
    show efLift n m (if u ≤ n then _ else _) = _
    rw [ifPos hu]
    exact efLift_codeBit n m _
  have e4 : (efNodeAtoms n m).rv u = liftFormula m ((rfnAtoms efCodeSystem n m).rv u) := by
    show bigOr n _ = liftFormula m (bigOr n _)
    rw [hh.map_bigOr]
    refine bigOr_congr (fun i _ => ?_)
    rw [hh.map_and]
    show fregeAnd (efLift n m (if u ≤ n then _ else _)) _ = _
    rw [ifPos hu]
    exact congrArg (fun z => fregeAnd z _) (efLift_codeBit n m _)
  have e5 : ∀ j, (efNodeAtoms n m).pl u j =
      liftFormula m ((rfnAtoms efCodeSystem n m).pl u j) := by
    intro j
    show efLift n m (if u ≤ n then _ else _) = _
    rw [ifPos hu]
    exact efLift_codeBit n m _
  have e6 : ∀ j, (efNodeAtoms n m).pr u j =
      liftFormula m ((rfnAtoms efCodeSystem n m).pr u j) := by
    intro j
    show efLift n m (if u ≤ n then _ else _) = _
    rw [ifPos hu]
    exact efLift_codeBit n m _
  have e7 : ∀ j, j < u → (efNodeAtoms n m).v j =
      liftFormula m ((rfnAtoms efCodeSystem n m).v j) := by
    intro j hj
    show (if j ≤ n then _ else _) = _
    rw [ifPos (by omega)]
    rfl
  have eL : liftFormula m (bigOr u (fun j => fregeAnd ((rfnAtoms efCodeSystem n m).pl u j)
      ((rfnAtoms efCodeSystem n m).v j))) =
      bigOr u (fun j => fregeAnd ((efNodeAtoms n m).pl u j) ((efNodeAtoms n m).v j)) := by
    rw [hh.map_bigOr]
    exact bigOr_congr (fun j hj => by rw [hh.map_and, e5 j, e7 j hj])
  have eR : liftFormula m (bigOr u (fun j => fregeAnd ((rfnAtoms efCodeSystem n m).pr u j)
      ((rfnAtoms efCodeSystem n m).v j))) =
      bigOr u (fun j => fregeAnd ((efNodeAtoms n m).pr u j) ((efNodeAtoms n m).v j)) := by
    rw [hh.map_bigOr]
    exact bigOr_congr (fun j hj => by rw [hh.map_and, e6 j, e7 j hj])
  show liftFormula m (gateF _ _ _ _ _ _) = gateF _ _ _ _ _ _
  rw [hh.map_gateF, eL, eR, e1, e2, e3, e4]

/-- Reflection derivation for the coded Extended Frege system in hypothesis form: from the
reflection hypotheses, with one extension variable per proof node, the evaluator's root value
is derivable within the engine's line bound. -/
theorem ef_reflection_der (n m : Nat) (Γ : FregeFormula (efW n m + m) → Prop) :
    Der (Prim (rfnHyps efCodeSystem n m) (efExtDefs n m)) Γ
      (liftFormula m (rfnGoal efCodeSystem n m)) (engineCost (n + 1 + m) m 30 1) := by
  have hD : ∀ (Γ : FregeFormula (efW n m + m) → Prop) (u : Nat), u < n + 1 + m →
      Der (Prim (rfnHyps efCodeSystem n m) (efExtDefs n m)) Γ
        (fregeIff ((efNodeAtoms n m).v u) ((efNodeAtoms n m).gate u)) 30 := by
    intro Γ u hu
    by_cases hun : u ≤ n
    · have h1 := Der.thy (T := Prim (rfnHyps efCodeSystem n m) (efExtDefs n m)) (Γ := Γ)
        (Prim.hyp (rfnHyps_gate_mem efCodeSystem n m hun))
      have hvv : (efNodeAtoms n m).v u = liftFormula m ((rfnAtoms efCodeSystem n m).v u) := by
        show (if u ≤ n then _ else _) = _
        rw [ifPos hun]
        rfl
      rw [(isHom_lift (efW n m) m).map_iff, efGate_lift hun, ← hvv] at h1
      exact Der.le h1 (by omega)
    · have ht : u - (n + 1) < m := by omega
      have hv : (efNodeAtoms n m).v u =
          .var ⟨efW n m + (u - (n + 1)), Nat.add_lt_add_left ht _⟩ := by
        show (if u ≤ n then _ else mkVar _ _) = _
        rw [ifNeg hun]
        exact mkVar_of_lt _
      have hg : (efExtDefs n m).getD (u - (n + 1)) .falsum = (efNodeAtoms n m).gate u := by
        rw [efExtDefs_getD n m ht]
        congr 1
        omega
      have hl : u - (n + 1) < (efExtDefs n m).length := by
        rw [efExtDefs_length]
        exact ht
      have hF := Der.thy (T := Prim (rfnHyps efCodeSystem n m) (efExtDefs n m)) (Γ := Γ)
        (Prim.extFwd (u - (n + 1)) ht hl)
      have hB := Der.thy (T := Prim (rfnHyps efCodeSystem n m) (efExtDefs n m)) (Γ := Γ)
        (Prim.extBwd (u - (n + 1)) ht hl)
      rw [hg, ← hv] at hF hB
      exact Der.le (Der.andI hF hB) (by omega)
  have hV : ∀ Γ : FregeFormula (efW n m + m) → Prop,
      Der (Prim (rfnHyps efCodeSystem n m) (efExtDefs n m)) Γ
        (((efSteps _ n m).map (efLift n m)).verifierF (efNodeAtoms n m).toRowAtoms
          (n + 1 + m) n m) 1 := by
    intro Γ
    have h1 := Der.thy (T := Prim (rfnHyps efCodeSystem n m) (efExtDefs n m)) (Γ := Γ)
      (Prim.hyp (rfnHyps_out_mem efCodeSystem n m))
    have heq : liftFormula m (liftFormula (n + (n + 1)) (efCodeSystem.verifier n m).out) =
        ((efSteps _ n m).map (efLift n m)).verifierF ((efRows _ n m).map (efLift n m))
          (n + 1 + m) n m :=
      (efLift_isHom n m).map_verifierF (efSteps _ n m) (efRows _ n m) (n + 1 + m) n m
    rw [heq] at h1
    exact h1
  have h := verifier_sound (efNodeAtoms n m) ((efSteps _ n m).map (efLift n m)) hD hV Γ
  have hgoal : (efNodeAtoms n m).v n = liftFormula m (rfnGoal efCodeSystem n m) := by
    show (if n ≤ n then _ else _) = _
    rw [ifPos (Nat.le_refl n)]
    rfl
  rw [hgoal] at h
  exact h

/-- **Theorem 1 (Cook 1975; Krajíček–Pudlák 1989): Extended Frege proves its own reflection
principle.** For all size parameters `(n, m)` there is an explicit `EFDeriv` of the reflection
formula `rfnFormula efCodeSystem n m` ("if `π` is an accepted coded `EF`-proof of `φ`, then every
assignment `α` satisfies `φ`") of size at most `efRfnSize n m`. The derivation introduces one
extension variable per proof node for its value under the extended assignment, proves line by
line that every proof line is true, and reads off the value of `φ`. -/
theorem ef_proves_own_reflection_poly_size (n m : Nat) :
    EFProvesRfn efCodeSystem n m (efRfnSize n m) := by
  have h2 := der_conj_deduction (ef_reflection_der n m (fun _ => False))
  obtain ⟨π, hπ⟩ := Der.toEFDeriv (efExtDefs_length n m) (efExtDefs_valid n m) h2
  refine ⟨π, Nat.le_trans hπ ?_⟩
  rw [rfnHyps_length]
  show m + (5 * (engineCost (n + 1 + m) m 30 1 + 220 * (0 + (n + 2))) + 6) ≤ efRfnSize n m
  unfold efRfnSize
  omega

/-- Arithmetic helper: `x * (a * y + b) ≤ a * N² + b * N` for `x, y ≤ N`. -/
theorem mul_lin_le {x y N a b : Nat} (hx : x ≤ N) (hy : y ≤ N) :
    x * (a * y + b) ≤ a * (N * N) + b * N :=
  calc x * (a * y + b) ≤ N * (a * N + b) :=
        Nat.mul_le_mul hx (Nat.add_le_add_right (Nat.mul_le_mul_left a hy) b)
    _ = a * (N * N) + b * N := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm N b]

/-- Linear-arithmetic core of `impCost_le`. -/
theorem arith_imp {Y X N : Nat} (h2 : Y ≤ 44230 * X + 47030 * N) (h3 : N ≤ X) (hN : 1 ≤ N) :
    2 * Y + 2100 ≤ 184620 * X := by
  omega

/-- Linear-arithmetic core of `extCost_le`. -/
theorem arith_ext {Y X N : Nat} (h2 : Y ≤ 22265 * X + 35030 * N) (h3 : N ≤ X) (hN : 1 ≤ N) :
    2 * Y + 2100 ≤ 116690 * X := by
  omega

/-- Linear-arithmetic core of `botCost_le`. -/
theorem arith_bot {Y X N : Nat} (h2 : Y ≤ 165 * X + 12030 * N) (h3 : N ≤ X) (hN : 1 ≤ N) :
    Y + 200 ≤ 12400 * X := by
  omega

/-- Linear-arithmetic core of `stepCost_le`. -/
theorem arith_step {I E B Y X N : Nat} (h1 : I ≤ 184620 * X) (h2 : E ≤ 116690 * X)
    (h3 : B ≤ 12400 * X) (h4 : Y ≤ 21965 * X + 2000 * N) (h5 : N ≤ X) (hN : 1 ≤ N) :
    14 * I + 2 * E + B + 2 * Y + 80000 ≤ 2960000 * X := by
  omega

/-- Linear-arithmetic core of `engineCost_le`. -/
theorem arith_engine {Y Z N X X3 : Nat} (hY : Y ≤ 2960000 * X3 + 165 * X + 1188 * N)
    (hZ : Z ≤ 165 * X + 7000 * N) (h5 : N ≤ X) (h6 : X ≤ X3) (hN : 1 ≤ N) :
    Y + Z + 1 + 1000 ≤ 2970000 * X3 := by
  omega

/-- Linear-arithmetic core of `efRfnSize_le`. -/
theorem arith_final {E N X X3 n m : Nat} (h1 : E ≤ 2970000 * X3) (hn : n + m + 2 ≤ N)
    (h5 : N ≤ X) (h6 : X ≤ X3) : m + (5 * (E + 220 * (n + 2)) + 6) ≤ 15000000 * X3 := by
  omega

/-- Quadratic bound for `impCost` at gate-definition cost `30`. -/
theorem impCost_le {S N : Nat} (hS : S ≤ N) (hN : 1 ≤ N) : impCost S 30 ≤ 184620 * (N * N) := by
  have h1 : 30 + 43930 * S + 34000 + 300 * S + 13000 = 44230 * S + 47030 := by omega
  unfold impCost
  rw [h1]
  exact arith_imp (mul_lin_le hS hS) (Nat.le_mul_of_pos_left N hN) hN

/-- Quadratic bound for `extCost` at gate-definition cost `30`. -/
theorem extCost_le {S N : Nat} (hS : S ≤ N) (hN : 1 ≤ N) : extCost S 30 ≤ 116690 * (N * N) := by
  have h1 : 30 + 21965 * S + 22000 + 300 * S + 13000 = 22265 * S + 35030 := by omega
  unfold extCost
  rw [h1]
  exact arith_ext (mul_lin_le hS hS) (Nat.le_mul_of_pos_left N hN) hN

/-- Quadratic bound for `botCost` at gate-definition cost `30`. -/
theorem botCost_le {S N : Nat} (hS : S ≤ N) (hN : 1 ≤ N) : botCost S 30 ≤ 12400 * (N * N) := by
  have h1 : 30 + 165 * S + 12000 = 165 * S + 12030 := by omega
  unfold botCost
  rw [h1]
  exact arith_bot (mul_lin_le hS hS) (Nat.le_mul_of_pos_left N hN) hN

/-- Quadratic bound for `stepCost` at gate-definition cost `30`. -/
theorem stepCost_le {S m N : Nat} (hS : S ≤ N) (hm : m ≤ N) (hN : 1 ≤ N) :
    stepCost S m 30 ≤ 2960000 * (N * N) :=
  arith_step (impCost_le hS hN) (extCost_le hS hN) (botCost_le hS hN) (mul_lin_le hm hS)
    (Nat.le_mul_of_pos_left N hN) hN

/-- Cubic bound for `engineCost` at gate-definition cost `30` and verifier-hypothesis cost `1`. -/
theorem engineCost_le {S m N : Nat} (hS : S ≤ N) (hm : m ≤ N) (hN : 1 ≤ N) :
    engineCost S m 30 1 ≤ 2970000 * (N * (N * N)) := by
  have h1 := stepCost_le hS hm hN
  have h5 : N ≤ N * N := Nat.le_mul_of_pos_left N hN
  have h7 : m * (stepCost S m 30 + (1 + 187) + 165 * m + 1000) ≤
      N * (2960000 * (N * N) + 165 * N + 1188) :=
    Nat.mul_le_mul hm (by omega)
  have h8 : N * (2960000 * (N * N) + 165 * N + 1188) =
      2960000 * (N * (N * N)) + 165 * (N * N) + 1188 * N := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm N 2960000, Nat.mul_left_comm N 165,
      Nat.mul_comm N 1188]
  exact arith_engine (Nat.le_trans h7 (Nat.le_of_eq h8)) (mul_lin_le hS hS) h5
    (Nat.mul_le_mul_left N h5) hN

/-- **Polynomial size of the self-reflection proofs:** the bound `efRfnSize n m` is at most
`15000000 * (n + m + 2) ^ 3`. -/
theorem efRfnSize_le (n m : Nat) : efRfnSize n m ≤ 15000000 * (n + m + 2) ^ 3 := by
  have hN : 1 ≤ n + m + 2 := by omega
  have h1 := engineCost_le (S := n + 1 + m) (m := m) (N := n + m + 2) (by omega) (by omega) hN
  have h5 : n + m + 2 ≤ (n + m + 2) * (n + m + 2) := Nat.le_mul_of_pos_left _ hN
  have h3 : (n + m + 2) ^ 3 = (n + m + 2) * ((n + m + 2) * (n + m + 2)) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_comm]
  rw [h3]
  exact arith_final h1 (Nat.le_refl _) h5 (Nat.mul_le_mul_left _ h5)

/-- **Extended Frege has polynomial-size proofs of its own reflection formulas.** -/
theorem ef_proves_own_reflection_cubic (n m : Nat) :
    EFProvesRfn efCodeSystem n m (15000000 * (n + m + 2) ^ 3) := by
  obtain ⟨π, hπ⟩ := ef_proves_own_reflection_poly_size n m
  exact ⟨π, Nat.le_trans hπ (efRfnSize_le n m)⟩

/-! ## Section 10: The Reflection Formula Is a Tautology Exactly for Sound Proof Systems -/

/-- Re-indexing of a valuation of the reflection variables to the evaluator's standalone layout:
the formula code stays in place, and the assignment and node-value blocks move from offset `bs`
down to offset `cl`. -/
def stdVal (cl bs : Nat) (s : Nat → Bool) : Nat → Bool :=
  fun j => if j < cl then s j else s (j - cl + bs)

/-- Formula-code bits have the same value in both layouts. -/
theorem evalN_codeBit {W W' cl bs : Nat} (s : Nat → Bool) (idx : Nat) (hW : cl ≤ W)
    (hW' : cl ≤ W') :
    evalN s (bit W 0 cl idx) = evalN (stdVal cl bs s) (bit W' 0 cl idx) := by
  rw [evalN_bit s idx (by omega), evalN_bit _ idx (by omega)]
  by_cases h : idx < cl
  · have h1 : stdVal cl bs s (0 + idx) = s (0 + idx) := ifPos (by omega)
    rw [h1]
  · rw [decide_eq_false h, Bool.false_and, Bool.false_and]

/-- Assignment and node-value bits have the same value in both layouts. -/
theorem evalN_shiftBit {W W' cl bs off lim : Nat} (s : Nat → Bool) (i : Nat)
    (hW : bs + off + lim ≤ W) (hW' : cl + off + lim ≤ W') :
    evalN s (bit W (bs + off) lim i) = evalN (stdVal cl bs s) (bit W' (cl + off) lim i) := by
  rw [evalN_bit s i hW, evalN_bit _ i hW']
  have h1 : stdVal cl bs s (cl + off + i) = s (cl + off + i - cl + bs) := ifNeg (by omega)
  have h2 : cl + off + i - cl + bs = bs + off + i := by omega
  rw [h1, h2]

/-- The value of an evaluator gate depends only on the values of its atoms. -/
theorem evalN_gate_congr {W W' : Nat} (s t : Nat → Bool) (A : NodeAtoms W) (A' : NodeAtoms W')
    (u : Nat) (h1 : evalN s (A.tV u) = evalN t (A'.tV u))
    (h2 : evalN s (A.tI u) = evalN t (A'.tI u)) (h3 : evalN s (A.tE u) = evalN t (A'.tE u))
    (h4 : evalN s (A.rv u) = evalN t (A'.rv u))
    (hl : ∀ j, evalN s (A.pl u j) = evalN t (A'.pl u j))
    (hr : ∀ j, evalN s (A.pr u j) = evalN t (A'.pr u j))
    (hv : ∀ j, evalN s (A.v j) = evalN t (A'.v j)) :
    evalN s (A.gate u) = evalN t (A'.gate u) := by
  simp only [NodeAtoms.gate, gateF, evalN_or, evalN_and, evalN_imp, evalN_bigOr, h1, h2, h3, h4,
    hl, hr, hv]

/-- Evaluator gates have the same value in the reflection layout and the standalone layout. -/
theorem evalN_gate_std {W n bs : Nat} (s : Nat → Bool) (hbs : codeLen n ≤ bs)
    (hW : bs + (n + (n + 1)) ≤ W) (u : Nat) :
    evalN s ((evalAtoms W n bs).gate u) = evalN (stdVal (codeLen n) bs s)
      ((evalAtoms (codeLen n + n + (n + 1)) n (codeLen n)).gate u) := by
  refine evalN_gate_congr _ _ _ _ u (evalN_codeBit s _ (by omega) (by omega))
    (evalN_codeBit s _ (by omega) (by omega)) (evalN_codeBit s _ (by omega) (by omega)) ?_
    (fun j => evalN_codeBit s _ (by omega) (by omega))
    (fun j => evalN_codeBit s _ (by omega) (by omega))
    (fun j => evalN_shiftBit s j (off := n) (by omega) (by omega))
  show evalN s (bigOr n _) = evalN _ (bigOr n _)
  rw [evalN_bigOr, evalN_bigOr]
  refine congrArg (bOr n) (funext (fun i => ?_))
  rw [evalN_and, evalN_and]
  have e1 : evalN s (codeSelV W n u i) = evalN (stdVal (codeLen n) bs s)
      (codeSelV (codeLen n + n + (n + 1)) n u i) := evalN_codeBit s _ (by omega) (by omega)
  have e2 : evalN s (bit W bs n i) = evalN (stdVal (codeLen n) bs s)
      (bit (codeLen n + n + (n + 1)) (codeLen n) n i) :=
    evalN_shiftBit s i (off := 0) (by omega) (by omega)
  rw [e1, e2]

/-- Reading back a bit string built from a function. -/
theorem bitsVal_map_range (f : Nat → Bool) {L i : Nat} (hi : i < L) :
    bitsVal ((List.range L).map f) i = f i := by
  simp only [bitsVal, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- Truth of the reflection formula under a valuation, in terms of its hypotheses and goal. -/
theorem evalN_rfnFormula (P : CircuitProofSystem) (n m : Nat) (s : Nat → Bool) :
    evalN s (rfnFormula P n m) = true ↔
      ((∀ φ, φ ∈ rfnHyps P n m → evalN s φ = true) → evalN s (rfnGoal P n m) = true) := by
  have hc : evalN s (fregeConj (rfnHyps P n m)) = (rfnHyps P n m).all (fun φ => evalN s φ) :=
    fregeConj_eval _ _
  unfold rfnFormula
  rw [evalN_imp, hc]
  constructor
  · intro h hall
    have hx : (rfnHyps P n m).all (fun φ => evalN s φ) = true := List.all_eq_true.mpr hall
    rw [hx, Bool.not_true, Bool.false_or] at h
    exact h
  · intro h
    cases hx : (rfnHyps P n m).all (fun φ => evalN s φ) with
    | false => rfl
    | true =>
        rw [h (List.all_eq_true.mp hx)]
        rfl

/-- Value of the reflection goal: the evaluator's root variable. -/
theorem evalN_rfnGoal (P : CircuitProofSystem) (n m : Nat) (s : Nat → Bool) :
    evalN s (rfnGoal P n m) = s (rfnBase P n m + n + n) := by
  show evalN s (bit _ (rfnBase P n m + n) (n + 1) n) = _
  rw [evalN_bit s n (show rfnBase P n m + n + (n + 1) ≤ rfnBase P n m + (n + (n + 1)) by omega),
    decide_eq_true (Nat.lt_succ_self n), Bool.true_and]

/-- Value of an evaluator gate-definition hypothesis. -/
theorem evalN_rfnGateHyp (P : CircuitProofSystem) (n m : Nat) (s : Nat → Bool) {u : Nat}
    (hu : u ≤ n) :
    evalN s (fregeIff ((rfnAtoms P n m).v u) ((rfnAtoms P n m).gate u)) = true ↔
      s (rfnBase P n m + n + u) = evalN s ((rfnAtoms P n m).gate u) := by
  have hv : evalN s ((rfnAtoms P n m).v u) = s (rfnBase P n m + n + u) := by
    show evalN s (bit _ (rfnBase P n m + n) (n + 1) u) = _
    rw [evalN_bit s u (show rfnBase P n m + n + (n + 1) ≤ rfnBase P n m + (n + (n + 1)) by omega),
      decide_eq_true (Nat.lt_succ_of_le hu), Bool.true_and]
  rw [evalN_iff, hv]
  exact beq_iff_eq

/-- Value of a verifier gate-definition hypothesis. -/
theorem evalN_rfnDefHyp (P : CircuitProofSystem) (n m : Nat) (s : Nat → Bool) {i : Nat}
    (hi : i < (P.verifier n m).gateCount) :
    evalN s (liftFormula (n + (n + 1)) (fregeIff (mkVar _ (codeLen n + P.proofLen n m + i))
      ((P.verifier n m).gates i))) = true ↔
      s (codeLen n + P.proofLen n m + i) = evalN s ((P.verifier n m).gates i) := by
  rw [evalN_lift, evalN_iff, evalN_mkVar s (by omega)]
  exact beq_iff_eq

/-- Every reflection hypothesis is a verifier gate definition, the verifier output, or an
evaluator gate definition. -/
theorem rfnHyps_cases (P : CircuitProofSystem) (n m : Nat) {φ : FregeFormula (rfnW P n m)}
    (h : φ ∈ rfnHyps P n m) :
    (∃ i, i < (P.verifier n m).gateCount ∧ φ = liftFormula (n + (n + 1))
        (fregeIff (mkVar _ (codeLen n + P.proofLen n m + i)) ((P.verifier n m).gates i))) ∨
      φ = liftFormula (n + (n + 1)) (P.verifier n m).out ∨
      (∃ u, u ≤ n ∧ φ = fregeIff ((rfnAtoms P n m).v u) ((rfnAtoms P n m).gate u)) := by
  rcases List.mem_append.mp h with h1 | h1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
    exact Or.inl ⟨i, List.mem_range.mp hi, rfl⟩
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      exact Or.inr (Or.inr ⟨u, Nat.le_of_lt_succ (List.mem_range.mp hu), rfl⟩)

/-- Soundness direction at fixed size parameters: if `P` accepts no code that some assignment
falsifies, the reflection formula holds under every valuation. -/
theorem rfn_true_of_sound (P : CircuitProofSystem) (n m : Nat)
    (hS : ∀ c π : List Bool, P.accepts n m c π = true → ∀ α : List Bool, codeEval n c α = true)
    (s : Nat → Bool) : evalN s (rfnFormula P n m) = true := by
  rw [evalN_rfnFormula]
  intro hall
  have hV : ∀ i, i < (P.verifier n m).gateCount →
      s (codeLen n + P.proofLen n m + i) = evalN s ((P.verifier n m).gates i) := fun i hi =>
    (evalN_rfnDefHyp P n m s hi).mp (hall _ (rfnHyps_def_mem P n m hi))
  have hO : evalN s (P.verifier n m).out = true := by
    have h := hall _ (rfnHyps_out_mem P n m)
    rw [evalN_lift] at h
    exact h
  have hE : ∀ u, u ≤ n → s (rfnBase P n m + n + u) = evalN s ((rfnAtoms P n m).gate u) :=
    fun u hu => (evalN_rfnGateHyp P n m s hu).mp (hall _ (rfnHyps_gate_mem P n m hu))
  rw [evalN_rfnGoal]
  -- The code, proof, and assignment read off the valuation.
  let c : List Bool := (List.range (codeLen n)).map s
  let π : List Bool := (List.range (P.proofLen n m)).map (fun j => s (codeLen n + j))
  let α : List Bool := (List.range n).map (fun i => s (rfnBase P n m + i))
  have hinp : ∀ j, j < codeLen n + P.proofLen n m →
      s j = joinVal (codeLen n) (bitsVal c) (bitsVal π) j := by
    intro j hj
    by_cases hjc : j < codeLen n
    · show s j = (if j < codeLen n then _ else _)
      rw [ifPos hjc, bitsVal_map_range s hjc]
    · show s j = (if j < codeLen n then _ else _)
      rw [ifNeg hjc, bitsVal_map_range _ (by omega)]
      exact congrArg s (by omega)
  have hrun := (P.verifier n m).run_unique (Nat.le_refl _)
    (joinVal (codeLen n) (bitsVal c) (bitsVal π)) s hinp hV
  have hacc : P.accepts n m c π = true := by
    show evalN _ (P.verifier n m).out = true
    rw [← evalN_congr s (P.verifier n m).out hrun]
    exact hO
  have hce := hS c π hacc α
  -- The evaluator's run agrees with the valuation re-indexed to the standalone layout.
  have hbs : codeLen n ≤ rfnBase P n m := by
    show codeLen n ≤ codeLen n + P.proofLen n m + (P.verifier n m).gateCount
    omega
  have hinp2 : ∀ j, j < codeLen n + n → stdVal (codeLen n) (rfnBase P n m) s j =
      joinVal (codeLen n) (bitsVal c) (bitsVal α) j := by
    intro j hj
    by_cases hjc : j < codeLen n
    · show (if j < codeLen n then _ else _) = (if j < codeLen n then _ else _)
      rw [ifPos hjc, ifPos hjc, bitsVal_map_range s hjc]
    · show (if j < codeLen n then _ else _) = (if j < codeLen n then _ else _)
      rw [ifNeg hjc, ifNeg hjc, bitsVal_map_range _ (by omega)]
      exact congrArg s (by omega)
  have hg2 : ∀ u, u < n + 1 → stdVal (codeLen n) (rfnBase P n m) s (codeLen n + n + u) =
      evalN (stdVal (codeLen n) (rfnBase P n m) s) ((evalFormCirc n).gates u) := by
    intro u hu
    have h1 : stdVal (codeLen n) (rfnBase P n m) s (codeLen n + n + u) =
        s (codeLen n + n + u - codeLen n + rfnBase P n m) := ifNeg (by omega)
    have h2 : codeLen n + n + u - codeLen n + rfnBase P n m = rfnBase P n m + n + u := by omega
    rw [h1, h2, hE u (Nat.le_of_lt_succ hu)]
    exact evalN_gate_std s hbs (Nat.le_refl _) u
  have hrun2 := (evalFormCirc n).run_unique (Nat.le_refl _)
    (joinVal (codeLen n) (bitsVal c) (bitsVal α)) (stdVal (codeLen n) (rfnBase P n m) s)
    hinp2 hg2
  have hroot : codeEval n c α = stdVal (codeLen n) (rfnBase P n m) s (codeLen n + n + n) := by
    show evalN _ (bit (codeLen n + n + (n + 1)) (codeLen n + n) (n + 1) n) = _
    rw [evalN_bit _ n (Nat.le_refl _), decide_eq_true (Nat.lt_succ_self n), Bool.true_and]
    exact (hrun2 _ (show codeLen n + n + n < codeLen n + n + (n + 1) by omega)).symm
  have h1 : stdVal (codeLen n) (rfnBase P n m) s (codeLen n + n + n) =
      s (codeLen n + n + n - codeLen n + rfnBase P n m) := ifNeg (by omega)
  have h2 : codeLen n + n + n - codeLen n + rfnBase P n m = rfnBase P n m + n + n := by omega
  rw [hroot, h1, h2] at hce
  exact hce

/-- Tautology direction at fixed size parameters: if the reflection formula holds under every
valuation, then every accepted code evaluates to `true` under every assignment. -/
theorem sound_of_rfn_true (P : CircuitProofSystem) (n m : Nat)
    (hT : ∀ s : Nat → Bool, evalN s (rfnFormula P n m) = true) (c π : List Bool)
    (hacc : P.accepts n m c π = true) (α : List Bool) : codeEval n c α = true := by
  have hbs : codeLen n ≤ rfnBase P n m := by
    show codeLen n ≤ codeLen n + P.proofLen n m + (P.verifier n m).gateCount
    omega
  -- Runs of the verifier and of the evaluator.
  let r1 : Nat → Bool := (P.verifier n m).run (P.verifier n m).gateCount
    (joinVal (codeLen n) (bitsVal c) (bitsVal π))
  let r2 : Nat → Bool := (evalFormCirc n).run (n + 1)
    (joinVal (codeLen n) (bitsVal c) (bitsVal α))
  let s : Nat → Bool := fun j => if j < rfnBase P n m then r1 j else r2 (j - rfnBase P n m + codeLen n)
  have hs1 : ∀ j, j < rfnBase P n m → s j = r1 j := fun j hj => ifPos hj
  have hs2 : ∀ j, ¬ j < rfnBase P n m → s j = r2 (j - rfnBase P n m + codeLen n) :=
    fun j hj => ifNeg hj
  have hr1 : ∀ j, j < codeLen n → r1 j = bitsVal c j := by
    intro j hj
    have h := (P.verifier n m).run_stable (Nat.zero_le (P.verifier n m).gateCount)
      (joinVal (codeLen n) (bitsVal c) (bitsVal π)) (j := j) (by omega)
    exact h.trans (ifPos hj)
  have hr2 : ∀ j, j < codeLen n → r2 j = bitsVal c j := by
    intro j hj
    have h := (evalFormCirc n).run_stable (Nat.zero_le (n + 1))
      (joinVal (codeLen n) (bitsVal c) (bitsVal α)) (j := j) (by omega)
    exact h.trans (ifPos hj)
  have hstd : ∀ j, stdVal (codeLen n) (rfnBase P n m) s j = r2 j := by
    intro j
    by_cases hjc : j < codeLen n
    · have h1 : stdVal (codeLen n) (rfnBase P n m) s j = s j := ifPos hjc
      rw [h1, hs1 j (by omega), hr1 j hjc, hr2 j hjc]
    · have h1 : stdVal (codeLen n) (rfnBase P n m) s j = s (j - codeLen n + rfnBase P n m) :=
        ifNeg hjc
      rw [h1, hs2 _ (by omega)]
      exact congrArg r2 (by omega)
  have hgoal := (evalN_rfnFormula P n m s).mp (hT s) (fun φ hφ => by
    rcases rfnHyps_cases P n m hφ with ⟨i, hi, rfl⟩ | rfl | ⟨u, hu, rfl⟩
    · rw [evalN_rfnDefHyp P n m s hi, hs1 _ (by
        show codeLen n + P.proofLen n m + i <
          codeLen n + P.proofLen n m + (P.verifier n m).gateCount
        omega)]
      have h := (P.verifier n m).run_gate hi (Nat.le_refl _)
        (joinVal (codeLen n) (bitsVal c) (bitsVal π))
      exact h.trans (evalN_congr _ _ (fun j hj => (hs1 j hj).symm))
    · rw [evalN_lift, evalN_congr s _ hs1]
      exact hacc
    · rw [evalN_rfnGateHyp P n m s hu, hs2 _ (by omega)]
      have hidx : rfnBase P n m + n + u - rfnBase P n m + codeLen n = codeLen n + n + u := by
        omega
      rw [hidx]
      have h := (evalFormCirc n).run_gate (Nat.lt_succ_of_le hu) (Nat.le_refl _)
        (joinVal (codeLen n) (bitsVal c) (bitsVal α))
      exact (h.trans (evalN_congr _ _ (fun j _ => (hstd j).symm))).trans
        (evalN_gate_std s hbs (Nat.le_refl _) u).symm)
  rw [evalN_rfnGoal, hs2 _ (by omega)] at hgoal
  have hidx : rfnBase P n m + n + n - rfnBase P n m + codeLen n = codeLen n + n + n := by omega
  rw [hidx] at hgoal
  show evalN r2 (bit (codeLen n + n + (n + 1)) (codeLen n + n) (n + 1) n) = true
  rw [evalN_bit _ n (Nat.le_refl _), decide_eq_true (Nat.lt_succ_self n), Bool.true_and]
  exact hgoal

/-- Valuation by natural-number indices induced by an assignment of the `W` variables. -/
def valOf {W : Nat} (a : Assignment W) : Nat → Bool :=
  fun j => if h : j < W then a ⟨j, h⟩ else false

/-- Evaluation under an assignment agrees with evaluation under its induced valuation. -/
theorem eval_eq_evalN {W : Nat} (a : Assignment W) (φ : FregeFormula W) :
    φ.eval a = evalN (valOf a) φ := by
  have h : (fun v : Fin W => valOf a v.val) = a := by
    funext v
    show (if h : v.val < W then a ⟨v.val, h⟩ else false) = a v
    simp only [v.isLt, ↓reduceDIte]
  unfold evalN
  rw [h]

/-- **Reflection is tautological exactly for sound systems (fixed size parameters):** the formula
`rfnFormula P n m` is a propositional tautology if and only if `P` accepts, at size parameters
`(n, m)`, only codes of formulas that are true under every assignment. -/
theorem rfnFormula_tautology_iff_sound_at (P : CircuitProofSystem) (n m : Nat) :
    (∀ a : Assignment (rfnW P n m), (rfnFormula P n m).eval a = true) ↔
      (∀ c π : List Bool, P.accepts n m c π = true → ∀ α : List Bool, codeEval n c α = true) := by
  constructor
  · intro hT c π hacc α
    exact sound_of_rfn_true P n m (fun s => hT (fun v => s v.val)) c π hacc α
  · intro hS a
    rw [eval_eq_evalN]
    exact rfn_true_of_sound P n m hS _

/-- **`rfnFormula_tautology_iff_sound`:** the reflection formulas `rfnFormula P n m` are
propositional tautologies for all size parameters if and only if `P` is a sound propositional
proof system. -/
theorem rfnFormula_tautology_iff_sound (P : CircuitProofSystem) :
    (∀ (n m : Nat) (a : Assignment (rfnW P n m)), (rfnFormula P n m).eval a = true) ↔ P.Sound :=
  ⟨fun h n m c π hacc α => (rfnFormula_tautology_iff_sound_at P n m).mp (h n m) c π hacc α,
    fun h n m => (rfnFormula_tautology_iff_sound_at P n m).mpr (h n m)⟩

/-! ## Section 11: Soundness of Extended Frege for Valuations and of the Coded Checker -/

/-- Soundness of `Der`: if the theory and the context hold under a valuation, so does the
derived formula. -/
theorem Der.sound {W : Nat} {T Γ : FregeFormula W → Prop} {φ : FregeFormula W} {c : Nat}
    (h : Der T Γ φ c) (t : Nat → Bool) (hT : ∀ γ, T γ → evalN t γ = true) :
    (∀ γ, Γ γ → evalN t γ = true) → evalN t φ = true := by
  induction h with
  | thy g => intro _; exact hT _ g
  | asm g => intro hΓ; exact hΓ _ g
  | axK φ ψ =>
      intro _
      show (!evalN t φ || (!evalN t ψ || evalN t φ)) = true
      cases evalN t φ <;> cases evalN t ψ <;> rfl
  | axS φ ψ χ =>
      intro _
      show (!(!evalN t φ || (!evalN t ψ || evalN t χ)) ||
        (!(!evalN t φ || evalN t ψ) || (!evalN t φ || evalN t χ))) = true
      cases evalN t φ <;> cases evalN t ψ <;> cases evalN t χ <;> rfl
  | axDN φ =>
      intro _
      show (!(!(!evalN t φ || false) || false) || evalN t φ) = true
      cases evalN t φ <;> rfl
  | @mp Γ φ ψ c₁ c₂ _ _ ih₁ ih₂ =>
      intro hΓ
      have h1 := ih₁ hΓ
      have h2 : (!evalN t φ || evalN t ψ) = true := ih₂ hΓ
      rw [h1] at h2
      exact h2
  | @cut Γ φ ψ c₁ c₂ _ _ ih₁ ih₂ =>
      intro hΓ
      exact ih₂ (fun γ g => by
        rcases g with rfl | g
        · exact ih₁ hΓ
        · exact hΓ γ g)
  | le _ _ ih => exact ih

/-- Substituting every variable by itself is the identity. -/
theorem substFormula_var_id {W : Nat} (φ : FregeFormula W) :
    substFormula (fun v => FregeFormula.var v) φ = φ := by
  induction φ with
  | var v => rfl
  | falsum => rfl
  | imp x y ih₁ ih₂ =>
      show FregeFormula.imp (substFormula _ x) (substFormula _ y) = _
      rw [ih₁, ih₂]

/-- Pointwise form of the acyclicity check on extension definitions. -/
theorem extDefsValid_getD {n m : Nat} :
    ∀ (D : List (FregeFormula (n + m))) (idx i : Nat), extDefsValid n m idx D = true →
      i < D.length → formulaUsesVarsLt (n + (idx + i)) (D.getD i .falsum) = true
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | φ :: rest, idx, i, hv, hi => by
      have hv' : (formulaUsesVarsLt (n + idx) φ && extDefsValid n m (idx + 1) rest) = true := hv
      rw [Bool.and_eq_true] at hv'
      cases i with
      | zero => exact hv'.1
      | succ i =>
          have h := extDefsValid_getD rest (idx + 1) i hv'.2 (Nat.lt_of_succ_lt_succ hi)
          have hidx : idx + 1 + i = idx + (i + 1) := by omega
          rw [hidx] at h
          exact h

/-- The extension definitions of an `EFDeriv`, read as a circuit over its base variables. -/
def extCircuit {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (π : EFDeriv hyps goal) : GateCircuit n where
  gateCount := π.extCount
  gates := fun i => π.extDefs.getD i .falsum
  gates_valid := fun i hi => by
    have h := extDefsValid_getD π.extDefs 0 i π.extValid (by rw [π.extLen]; exact hi)
    rw [Nat.zero_add] at h
    exact h
  out := liftFormula π.extCount goal

/-- **Soundness of Extended Frege for valuations:** if every hypothesis of an `EFDeriv` holds
under a valuation of the base variables, so does its goal. The extension variables are
interpreted by evaluating their definitions in order. -/
theorem efDeriv_sound_evalN {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (π : EFDeriv hyps goal) (s : Nat → Bool) (hs : ∀ h, h ∈ hyps → evalN s h = true) :
    evalN s goal = true := by
  have hagree : ∀ j, j < n → (extCircuit π).run π.extCount s j = s j := fun j hj =>
    (extCircuit π).run_stable (Nat.zero_le _) s (by omega)
  have hgate : ∀ i, i < π.extCount → (extCircuit π).run π.extCount s (n + i) =
      evalN ((extCircuit π).run π.extCount s) (π.extDefs.getD i .falsum) := fun i hi =>
    (extCircuit π).run_gate hi (Nat.le_refl _) s
  have hd := replay (T := fun _ => False)
    (Γ := fun γ => evalN ((extCircuit π).run π.extCount s) γ = true) π
    (fun v => FregeFormula.var v)
    (fun h hm => by
      show evalN _ (substFormula _ _) = true
      rw [substFormula_var_id, evalN_lift, evalN_congr _ h hagree]
      exact hs h hm)
    (fun i hi _ => by
      show (!((extCircuit π).run π.extCount s (n + i)) || evalN _ (substFormula _ _)) = true
      rw [substFormula_var_id, hgate i hi]
      cases evalN ((extCircuit π).run π.extCount s) (π.extDefs.getD i .falsum) <;> rfl)
    (fun i hi _ => by
      show (!evalN _ (substFormula _ _) || (extCircuit π).run π.extCount s (n + i)) = true
      rw [substFormula_var_id, hgate i hi]
      cases evalN ((extCircuit π).run π.extCount s) (π.extDefs.getD i .falsum) <;> rfl)
  have ht := hd.sound _ (fun _ g => g.elim) (fun _ g => g)
  rw [substFormula_var_id, evalN_lift, evalN_congr _ goal hagree] at ht
  exact ht

/-- Provability of the reflection formula in Extended Frege forces soundness at those size
parameters. -/
theorem efProvesRfn_sound_at {P : CircuitProofSystem} {n m s : Nat} (h : EFProvesRfn P n m s)
    (c π : List Bool) (hacc : P.accepts n m c π = true) (α : List Bool) :
    codeEval n c α = true := by
  obtain ⟨δ, _⟩ := h
  exact sound_of_rfn_true P n m
    (fun t => efDeriv_sound_evalN δ t (fun _ hm => absurd hm List.not_mem_nil)) c π hacc α

/-- **The coded Extended Frege checker is sound:** every formula code with an accepted coded
`EF`-proof is true under every assignment. -/
theorem efCodeSystem_sound : efCodeSystem.Sound :=
  fun n m c π hacc α => efProvesRfn_sound_at (ef_proves_own_reflection_poly_size n m) c π hacc α

/-- **`ef_proves_eval_universal_circuit`: inductive correctness of the universal evaluator
inside Extended Frege.** For any node table whose gate definitions `v u ↔ gate u` are derivable
(as they are from the reflection hypotheses), `EF`-style reasoning derives, with polynomial line
counts: the implication rule, the alias rule (extension-variable invariance), the falsum rule,
and the variable rule for single nodes; soundness of the three Frege axiom schemes; and
preservation of truth under modus ponens from earlier true lines. -/
theorem ef_proves_eval_universal_circuit {W : Nat} {T : FregeFormula W → Prop}
    (A : NodeAtoms W) (B : StepAtoms W) {S cD : Nat}
    (hD : ∀ (Γ : FregeFormula W → Prop) (u : Nat), u < S →
      Der T Γ (fregeIff (A.v u) (A.gate u)) cD) (Γ : FregeFormula W → Prop) :
    (∀ u, u < S → ∀ y z : Nat → FregeFormula W, Der T Γ ((A.rowImp S u y z).imp
        (fregeIff (A.v u) ((A.sel S y).imp (A.sel S z)))) (cD + 43930 * S + 34000)) ∧
      (∀ u, u < S → ∀ y : Nat → FregeFormula W, Der T Γ ((A.rowExt S u y).imp
        (fregeIff (A.v u) (A.sel S y))) (cD + 21965 * S + 22000)) ∧
      (∀ u, u < S → Der T Γ ((A.rowBot u).imp (A.v u).neg) (cD + 4400)) ∧
      (∀ u, u < S → Der T Γ ((A.rowVar u).imp (fregeIff (A.v u) (A.rv u))) (cD + 12000)) ∧
      (∀ k, Der T Γ ((B.chkK A.toRowAtoms S k).imp (A.sel S (B.q k 0)))
        (2 * impCost S cD + 8000)) ∧
      (∀ k, Der T Γ ((B.chkS A.toRowAtoms S k).imp (A.sel S (B.q k 0)))
        (6 * impCost S cD + 27000)) ∧
      (∀ k, Der T Γ ((B.chkDN A.toRowAtoms S k).imp (A.sel S (B.q k 0)))
        (3 * impCost S cD + botCost S cD + 25000)) ∧
      (∀ k, (∀ i, i < k → Γ (A.sel S (B.q i 0))) →
        Der T Γ ((B.chkMP A.toRowAtoms S k).imp (A.sel S (B.q k 0)))
          (impCost S cD + 2 * (k * (21965 * S + 2000)) + 4000)) :=
  ⟨fun _ hu y z => nodeImp A hD Γ hu y z, fun _ hu y => nodeExt A hD Γ hu y,
    fun _ hu => nodeBot A hD Γ hu, fun _ hu => nodeVar A hD Γ hu,
    fun k => chkK_sound A B hD Γ k, fun k => chkS_sound A B hD Γ k,
    fun k => chkDN_sound A B hD Γ k, fun _ hPrev => chkMP_sound A B hD Γ hPrev⟩

end PNP.EFReflectionPrinciple
