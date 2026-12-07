import PNP.RelativizedBoundedArithmeticCore

/-!
# Relativized Bounded Arithmetic Witnessing Theorems (`S¹₂(α)` Buss & `PV₁(α)` KPT)

This module establishes constructive witnessing theorems for relativized bounded arithmetic
over arbitrary total oracles `α : Nat → Nat`:

1. **Constructive Fresh-Index Selection (`findFreshIn`, `findFresh`)**:
   Pigeonhole guarantees on finite `List Nat` lists, supporting adversarial oracle
   constructions without `Classical.choice`.
2. **Decidable Syntactic Equality & `Σ₀ᵇ(α)` Boolean Compilation**:
   Decidable structural equality on `RelPV1Func`, `RelPV1Term`, and `RelBussForm`, together
   with a `{0, 1}`-valued `RelPV1Func` compiler `relSigma0bFunc` for every `Σ₀ᵇ(α)` formula.
3. **`Σ₁ᵇ(α)` Witness Semantics, Polynomial Bounds & Trimming**:
   Defines `RelWitnessSat` on `Σ₁ᵇ(α)` formulas together with polynomial size bounds
   `relWitBoundPoly`, idempotent witness trimming `relTrimWitnessFn`, and decidable witness
   checking `relWitnessCheckFn`.
4. **Relativized Buss (1986) Witnessing (`s12Alpha_sigma1b_witnessing_relPV1`)**:
   Every `S12AlphaProof` of a `Σ₁ᵇ(α)` sequent constructively extracts a deterministic
   `RelPV1Func` witness with explicit `poly(|x|)` query complexity across all oracles `α`,
   and yields exact `∀Σ₁ᵇ(α)` witness conservativity over `PV₁(α)`.
-/

namespace PNP.RelativizedBoundedArithmetic

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ### Section 1: Constructive Finite-List Fresh Element Selection -/

/-- Constructively locate the smallest natural number in `[a, b)` not belonging to `Q`. -/
def findFreshIn (Q : List Nat) (a b : Nat) : Nat :=
  if a < b then
    if a ∈ Q then findFreshIn Q (a + 1) b else a
  else b
termination_by b - a

private theorem findFreshIn_erase_of_lt (Q : List Nat) (x : Nat) :
    ∀ (a b : Nat), x < a → findFreshIn (Q.erase x) a b = findFreshIn Q a b
  | a, b, hlt => by
      unfold findFreshIn
      by_cases hab : a < b
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hab), ite_eq_left_of_eq_true _ _ (eq_true hab)]
        have hmem : (a ∈ Q.erase x) ↔ (a ∈ Q) :=
          ⟨List.mem_of_mem_erase, (List.mem_erase_of_ne (by omega)).mpr⟩
        by_cases ha : a ∈ Q
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true (hmem.mpr ha))]
          exact findFreshIn_erase_of_lt Q x (a + 1) b (by omega)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ha),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h => ha (hmem.mp h)))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hab), ite_eq_right_of_eq_false _ _ (eq_false hab)]
termination_by a b _ => b - a

private theorem findFreshIn_spec_aux (b : Nat) :
    ∀ (d a : Nat) (Q : List Nat),
      b - a = d → Q.length < b - a →
      a ≤ findFreshIn Q a b ∧ findFreshIn Q a b < b ∧ findFreshIn Q a b ∉ Q
  | 0, a, Q, hd, hlen => by omega
  | d + 1, a, Q, hd, hlen => by
      have hab : a < b := by omega
      unfold findFreshIn
      rw [ite_eq_left_of_eq_true _ _ (eq_true hab)]
      by_cases ha : a ∈ Q
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
        have hpos : 0 < Q.length := List.length_pos_of_mem ha
        have hlen' : (Q.erase a).length < b - (a + 1) := by
          have he := List.length_erase_of_mem ha
          omega
        have ih := findFreshIn_spec_aux b d (a + 1) (Q.erase a) (by omega) hlen'
        rw [findFreshIn_erase_of_lt Q a (a + 1) b (by omega)] at ih
        exact ⟨by omega, ih.2.1, fun hmem => ih.2.2 ((List.mem_erase_of_ne (by omega)).mpr hmem)⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
        exact ⟨le_rfl, hab, ha⟩

/-- Constructive pigeonhole guarantee: if `Q.length < b - a`, `findFreshIn Q a b` lies in
`[a, b)` and is absent from `Q`. -/
theorem findFreshIn_spec (Q : List Nat) (a b : Nat) (h : Q.length < b - a) :
    a ≤ findFreshIn Q a b ∧ findFreshIn Q a b < b ∧ findFreshIn Q a b ∉ Q :=
  findFreshIn_spec_aux b (b - a) a Q rfl h

/-- Constructively pick a fresh natural number `≤ Q.length` absent from `Q`. -/
def findFresh (Q : List Nat) : Nat :=
  findFreshIn Q 0 (Q.length + 1)

/-- `findFresh Q` satisfies `findFresh Q ≤ Q.length` and `findFresh Q ∉ Q`. -/
theorem findFresh_spec (Q : List Nat) : findFresh Q ≤ Q.length ∧ findFresh Q ∉ Q := by
  have h := findFreshIn_spec Q 0 (Q.length + 1) (by omega)
  exact ⟨Nat.lt_succ_iff.mp h.2.1, h.2.2⟩

/-! ### Section 2: Decidable Syntactic Equality & Combinator Utilities -/

/-- Structural AST depth of `RelPV1Func k` for termination proofs. -/
private def relPV1FuncDepth : ∀ {k : Nat}, RelPV1Func k → Nat
  | _, .comp (m := m) g hs =>
      1 + max (relPV1FuncDepth g)
        ((List.finRange m).foldl (fun acc j => max acc (relPV1FuncDepth (hs j))) 0)
  | _, .lrn b step0 step1 bd =>
      1 + max (max (relPV1FuncDepth b) (relPV1FuncDepth step0))
        (max (relPV1FuncDepth step1) (relPV1FuncDepth bd))
  | _, _ => 1

private theorem foldl_max_le {α : Type} (f : α → Nat) :
    ∀ (L : List α) (init : Nat) (x : α), x ∈ L →
      f x ≤ L.foldl (fun acc y => max acc (f y)) init
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | a :: L, init, x, hx => by
      simp only [List.foldl_cons]
      have hmono : ∀ (L' : List α) (u v : Nat), u ≤ v →
          L'.foldl (fun acc y => max acc (f y)) u ≤ L'.foldl (fun acc y => max acc (f y)) v := by
        intro L'
        induction L' with
        | nil => intro u v huv; exact huv
        | cons z zs ih =>
            intro u v huv
            simp only [List.foldl_cons]
            exact ih _ _ (Nat.max_le.mpr ⟨Nat.le_trans huv (Nat.le_max_left _ _),
              Nat.le_max_right _ _⟩)
      have hbase : ∀ (L' : List α) (u : Nat), u ≤ L'.foldl (fun acc y => max acc (f y)) u := by
        intro L'
        induction L' with
        | nil => intro _; exact le_rfl
        | cons z zs ih =>
            intro u
            simp only [List.foldl_cons]
            exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_trans (Nat.le_max_right _ _) (hbase L _)
      · exact foldl_max_le f L (max init (f a)) x hx'

private theorem relPV1FuncDepth_comp_lt {m k : Nat} (g : RelPV1Func m)
    (hs : Fin m → RelPV1Func k) (j : Fin m) :
    relPV1FuncDepth (hs j) < relPV1FuncDepth (.comp g hs) := by
  rw [relPV1FuncDepth]
  have hmem := foldl_max_le (fun idx => relPV1FuncDepth (hs idx)) (List.finRange m) 0 j
    (List.mem_finRange j)
  omega

private theorem relPV1FuncDepth_comp_g_lt {m k : Nat} (g : RelPV1Func m)
    (hs : Fin m → RelPV1Func k) :
    relPV1FuncDepth g < relPV1FuncDepth (.comp g hs) := by
  rw [relPV1FuncDepth]; omega

/-- Heterogeneously arity-indexed Boolean equality on `RelPV1Func`. -/
private def beqRelPV1FuncDep : ∀ {k₁ k₂ : Nat}, RelPV1Func k₁ → RelPV1Func k₂ → Bool
  | k₁, k₂, .zero _, b => match b with
      | .zero _ => decide (k₁ = k₂)
      | _ => false
  | k₁, k₂, .proj i, b => match b with
      | .proj j => decide (k₁ = k₂) && decide (i.1 = j.1)
      | _ => false
  | _, _, .s0, b => match b with | .s0 => true | _ => false
  | _, _, .s1, b => match b with | .s1 => true | _ => false
  | _, _, .half, b => match b with | .half => true | _ => false
  | _, _, .smash, b => match b with | .smash => true | _ => false
  | _, _, .cond, b => match b with | .cond => true | _ => false
  | _, _, .eqB, b => match b with | .eqB => true | _ => false
  | _, _, .leB, b => match b with | .leB => true | _ => false
  | _, _, .oracle, b => match b with | .oracle => true | _ => false
  | k₁, k₂, .comp (m := m₁) g₁ hs₁, b => match b with
      | .comp (m := m₂) g₂ hs₂ =>
          decide (k₁ = k₂) && decide (m₁ = m₂) && beqRelPV1FuncDep g₁ g₂ &&
            (List.finRange m₁).all (fun j =>
              if h : j.1 < m₂ then beqRelPV1FuncDep (hs₁ j) (hs₂ ⟨j.1, h⟩) else false)
      | _ => false
  | n₁ + 1, k₂, .lrn b₁ step0₁ step1₁ bd₁, b => match k₂, b with
      | n₂ + 1, .lrn b₂ step0₂ step1₂ bd₂ =>
          decide (n₁ = n₂) && beqRelPV1FuncDep b₁ b₂ && beqRelPV1FuncDep step0₁ step0₂ &&
            beqRelPV1FuncDep step1₁ step1₂ && beqRelPV1FuncDep bd₁ bd₂
      | _, _ => false
termination_by _ _ a _ => relPV1FuncDepth a
decreasing_by
  all_goals first
    | exact relPV1FuncDepth_comp_g_lt _ _
    | exact relPV1FuncDepth_comp_lt _ _ _
    | (rw [relPV1FuncDepth]; omega)

private theorem beqRelPV1FuncDep_eq_true :
    ∀ {k : Nat} (a b : RelPV1Func k), beqRelPV1FuncDep a b = true ↔ a = b
  | _, .zero _, b => by cases b <;> simp [beqRelPV1FuncDep]
  | _, .proj i, b => by
      cases b with
      | proj j => simp [beqRelPV1FuncDep, Fin.ext_iff]
      | _ => simp [beqRelPV1FuncDep]
  | _, .s0, b => by cases b <;> simp [beqRelPV1FuncDep]
  | _, .s1, b => by cases b <;> simp [beqRelPV1FuncDep]
  | _, .half, b => by cases b <;> simp [beqRelPV1FuncDep]
  | _, .smash, b => by cases b <;> simp [beqRelPV1FuncDep]
  | _, .cond, b => by cases b <;> simp [beqRelPV1FuncDep]
  | _, .eqB, b => by cases b <;> simp [beqRelPV1FuncDep]
  | _, .leB, b => by cases b <;> simp [beqRelPV1FuncDep]
  | _, .oracle, b => by cases b <;> simp [beqRelPV1FuncDep]
  | _, .comp (m := m₁) g₁ hs₁, b => by
      cases b with
      | @comp m₂ _ g₂ hs₂ =>
          by_cases hm : m₁ = m₂
          · subst hm
            rw [beqRelPV1FuncDep]
            simp only [decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
              List.mem_finRange, true_implies]
            have hdep : ∀ j : Fin m₁, (if h : j.1 < m₁ then
                beqRelPV1FuncDep (hs₁ j) (hs₂ ⟨j.1, h⟩) else false) =
                beqRelPV1FuncDep (hs₁ j) (hs₂ j) := fun j => by simp [j.isLt]
            simp only [hdep]
            constructor
            · rintro ⟨hg, hhs⟩
              have hg' := (beqRelPV1FuncDep_eq_true g₁ g₂).mp hg
              have hhs' : hs₁ = hs₂ :=
                funext fun j => (beqRelPV1FuncDep_eq_true (hs₁ j) (hs₂ j)).mp (hhs j)
              subst hg'; subst hhs'; rfl
            · intro heq; cases heq
              exact ⟨(beqRelPV1FuncDep_eq_true g₁ g₁).mpr rfl,
                fun j => (beqRelPV1FuncDep_eq_true (hs₁ j) (hs₁ j)).mpr rfl⟩
          · rw [beqRelPV1FuncDep]
            simp only [decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun h => False.elim (hm h.1.1), fun h => by cases h; exact False.elim (hm rfl)⟩
      | _ => simp [beqRelPV1FuncDep]
  | _ + 1, .lrn b₁ step0₁ step1₁ bd₁, b => by
      cases b with
      | lrn b₂ step0₂ step1₂ bd₂ =>
          rw [beqRelPV1FuncDep]
          simp only [decide_true, Bool.true_and, Bool.and_eq_true, and_assoc]
          constructor
          · rintro ⟨hb, hs0, hs1, hbd⟩
            rw [(beqRelPV1FuncDep_eq_true b₁ b₂).mp hb,
              (beqRelPV1FuncDep_eq_true step0₁ step0₂).mp hs0,
              (beqRelPV1FuncDep_eq_true step1₁ step1₂).mp hs1,
              (beqRelPV1FuncDep_eq_true bd₁ bd₂).mp hbd]
          · intro heq; cases heq
            exact ⟨(beqRelPV1FuncDep_eq_true _ _).mpr rfl,
              (beqRelPV1FuncDep_eq_true _ _).mpr rfl,
              (beqRelPV1FuncDep_eq_true _ _).mpr rfl,
              (beqRelPV1FuncDep_eq_true _ _).mpr rfl⟩
      | _ => simp [beqRelPV1FuncDep]
termination_by _ a _ => relPV1FuncDepth a
decreasing_by
  all_goals first
    | exact relPV1FuncDepth_comp_g_lt _ _
    | exact relPV1FuncDepth_comp_lt _ _ _
    | (rw [relPV1FuncDepth]; omega)

/-- Structural Boolean equality on `RelPV1Func k`. -/
def beqRelPV1Func {k : Nat} (a b : RelPV1Func k) : Bool :=
  beqRelPV1FuncDep a b

/-- Correctness of `beqRelPV1Func` against propositional equality. -/
theorem beqRelPV1Func_eq_true {k : Nat} (a b : RelPV1Func k) :
    beqRelPV1Func a b = true ↔ a = b :=
  beqRelPV1FuncDep_eq_true a b

instance instDecidableEqRelPV1Func {k : Nat} : DecidableEq (RelPV1Func k) :=
  fun a b => decidable_of_iff (beqRelPV1Func a b = true) (beqRelPV1Func_eq_true a b)

/-- Structural AST depth of `RelPV1Term ctx` for termination proofs. -/
private def relPV1TermDepth {ctx : Nat} : RelPV1Term ctx → Nat
  | .var _ => 1
  | .app (m := m) _ args =>
      1 + (List.finRange m).foldl (fun acc j => max acc (relPV1TermDepth (args j))) 0

private theorem relPV1TermDepth_app_lt {ctx m : Nat} (f : RelPV1Func m)
    (args : Fin m → RelPV1Term ctx) (j : Fin m) :
    relPV1TermDepth (args j) < relPV1TermDepth (.app f args) := by
  rw [relPV1TermDepth]
  have hmem := foldl_max_le (fun idx => relPV1TermDepth (args idx)) (List.finRange m) 0 j
    (List.mem_finRange j)
  omega

/-- Structural Boolean equality on `RelPV1Term ctx`. -/
def beqRelPV1Term {ctx : Nat} : RelPV1Term ctx → RelPV1Term ctx → Bool
  | .var i, .var j => decide (i = j)
  | .app (m := m₁) f₁ as₁, .app (m := m₂) f₂ as₂ =>
      decide (m₁ = m₂) && beqRelPV1FuncDep f₁ f₂ &&
        (List.finRange m₁).all (fun j =>
          if h : j.1 < m₂ then beqRelPV1Term (as₁ j) (as₂ ⟨j.1, h⟩) else false)
  | _, _ => false
termination_by a => relPV1TermDepth a
decreasing_by all_goals exact relPV1TermDepth_app_lt _ _ _

/-- Correctness of `beqRelPV1Term` against propositional equality. -/
theorem beqRelPV1Term_eq_true {ctx : Nat} :
    ∀ (a b : RelPV1Term ctx), beqRelPV1Term a b = true ↔ a = b
  | .var i, b => by
      cases b with
      | var j => simp [beqRelPV1Term]
      | app _ _ => simp [beqRelPV1Term]
  | .app (m := m₁) f₁ as₁, b => by
      cases b with
      | var _ => simp [beqRelPV1Term]
      | @app m₂ f₂ as₂ =>
          by_cases hm : m₁ = m₂
          · subst hm
            rw [beqRelPV1Term]
            simp only [decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
              List.mem_finRange, true_implies]
            have hdep : ∀ j : Fin m₁, (if h : j.1 < m₁ then
                beqRelPV1Term (as₁ j) (as₂ ⟨j.1, h⟩) else false) =
                beqRelPV1Term (as₁ j) (as₂ j) := fun j => by simp [j.isLt]
            simp only [hdep]
            constructor
            · rintro ⟨hf, has⟩
              have hf' := (beqRelPV1FuncDep_eq_true f₁ f₂).mp hf
              have has' : as₁ = as₂ :=
                funext fun j => (beqRelPV1Term_eq_true (as₁ j) (as₂ j)).mp (has j)
              subst hf'; subst has'; rfl
            · intro heq; cases heq
              exact ⟨(beqRelPV1FuncDep_eq_true f₁ f₁).mpr rfl,
                fun j => (beqRelPV1Term_eq_true (as₁ j) (as₁ j)).mpr rfl⟩
          · rw [beqRelPV1Term]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun h => False.elim (hm h.1.1), fun h => by cases h; exact False.elim (hm rfl)⟩
termination_by a _ => relPV1TermDepth a
decreasing_by all_goals exact relPV1TermDepth_app_lt _ _ _

instance instDecidableEqRelPV1Term {ctx : Nat} : DecidableEq (RelPV1Term ctx) :=
  fun a b => decidable_of_iff (beqRelPV1Term a b = true) (beqRelPV1Term_eq_true a b)

/-- Structural Boolean equality on `RelBussForm ctx`. -/
def beqRelBussForm : ∀ {ctx : Nat}, RelBussForm ctx → RelBussForm ctx → Bool
  | _, .bot, b => match b with | .bot => true | _ => false
  | _, .top, b => match b with | .top => true | _ => false
  | _, .eq a₁ b₁, b => match b with | .eq a₂ b₂ => decide (a₁ = a₂) && decide (b₁ = b₂) | _ => false
  | _, .le a₁ b₁, b => match b with | .le a₂ b₂ => decide (a₁ = a₂) && decide (b₁ = b₂) | _ => false
  | _, .neg φ₁, b => match b with | .neg φ₂ => beqRelBussForm φ₁ φ₂ | _ => false
  | _, .conj φ₁ ψ₁, b => match b with
      | .conj φ₂ ψ₂ => beqRelBussForm φ₁ φ₂ && beqRelBussForm ψ₁ ψ₂ | _ => false
  | _, .disj φ₁ ψ₁, b => match b with
      | .disj φ₂ ψ₂ => beqRelBussForm φ₁ φ₂ && beqRelBussForm ψ₁ ψ₂ | _ => false
  | _, .impl φ₁ ψ₁, b => match b with
      | .impl φ₂ ψ₂ => beqRelBussForm φ₁ φ₂ && beqRelBussForm ψ₁ ψ₂ | _ => false
  | _, .exB t₁ φ₁, b => match b with
      | .exB t₂ φ₂ => decide (t₁ = t₂) && beqRelBussForm φ₁ φ₂ | _ => false
  | _, .allB t₁ φ₁, b => match b with
      | .allB t₂ φ₂ => decide (t₁ = t₂) && beqRelBussForm φ₁ φ₂ | _ => false
  | _, .exSharp t₁ φ₁, b => match b with
      | .exSharp t₂ φ₂ => decide (t₁ = t₂) && beqRelBussForm φ₁ φ₂ | _ => false
  | _, .allSharp t₁ φ₁, b => match b with
      | .allSharp t₂ φ₂ => decide (t₁ = t₂) && beqRelBussForm φ₁ φ₂ | _ => false

/-- Correctness of `beqRelBussForm` against propositional equality. -/
theorem beqRelBussForm_eq_true :
    ∀ {ctx : Nat} (a b : RelBussForm ctx), beqRelBussForm a b = true ↔ a = b
  | _, .bot, b => by
      cases b <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .top, b => by
      cases b <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .eq a₁ a₂, b => by
      cases b with
      | eq b₁ b₂ => simp [beqRelBussForm]
      | _ => exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .le a₁ a₂, b => by
      cases b with
      | le b₁ b₂ => simp [beqRelBussForm]
      | _ => exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .neg φ, b => by
      cases b with
      | neg ψ => simpa [beqRelBussForm] using beqRelBussForm_eq_true φ ψ
      | _ => exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .conj φ ψ, b => by
      cases b with
      | conj φ' ψ' => simp [beqRelBussForm, beqRelBussForm_eq_true φ φ', beqRelBussForm_eq_true ψ ψ']
      | _ => exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .disj φ ψ, b => by
      cases b with
      | disj φ' ψ' => simp [beqRelBussForm, beqRelBussForm_eq_true φ φ', beqRelBussForm_eq_true ψ ψ']
      | _ => exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .impl φ ψ, b => by
      cases b with
      | impl φ' ψ' => simp [beqRelBussForm, beqRelBussForm_eq_true φ φ', beqRelBussForm_eq_true ψ ψ']
      | _ => exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .exB t φ, b => by
      cases b with
      | exB t' φ' => simp [beqRelBussForm, beqRelBussForm_eq_true φ φ']
      | _ => exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .allB t φ, b => by
      cases b with
      | allB t' φ' => simp [beqRelBussForm, beqRelBussForm_eq_true φ φ']
      | _ => exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .exSharp t φ, b => by
      cases b with
      | exSharp t' φ' => simp [beqRelBussForm, beqRelBussForm_eq_true φ φ']
      | _ => exact ⟨Bool.noConfusion, fun h => by cases h⟩
  | _, .allSharp t φ, b => by
      cases b with
      | allSharp t' φ' => simp [beqRelBussForm, beqRelBussForm_eq_true φ φ']
      | _ => exact ⟨Bool.noConfusion, fun h => by cases h⟩

instance instDecidableEqRelBussForm {ctx : Nat} : DecidableEq (RelBussForm ctx) :=
  fun a b => decidable_of_iff (beqRelBussForm a b = true) (beqRelBussForm_eq_true a b)
/-- Coordinate projection `consEnv v ρ i.succ = ρ i`. -/
@[simp] theorem consEnv_succ {k : Nat} (v : Nat) (ρ : Fin k → Nat) (i : Fin k) :
    consEnv v ρ i.succ = ρ i := rfl

/-- Lift a `k`-ary `RelPV1Func` to `k + 1` inputs by ignoring coordinate `0`. -/
def relLift0Fn {k : Nat} (f : RelPV1Func k) : RelPV1Func (k + 1) :=
  .comp f (fun i => .proj i.succ)

/-- Evaluation of `relLift0Fn f` ignores coordinate `0`. -/
@[simp] theorem evalRelPV1_relLift0Fn (α : Oracle) {k : Nat} (f : RelPV1Func k)
    (v : Nat) (xs : Fin k → Nat) :
    evalRelPV1 α (relLift0Fn f) (consEnv v xs) = evalRelPV1 α f xs := by
  rw [relLift0Fn, evalRelPV1_comp]
  congr 1

/-- Lift a `k`-ary `RelPV1Func` to `k + 2` inputs by ignoring coordinates `0` and `1`. -/
def relLift2Fn {k : Nat} (f : RelPV1Func k) : RelPV1Func (k + 2) :=
  .comp f (fun i => .proj i.succ.succ)

/-- Evaluation of `relLift2Fn f` ignores coordinates `0` and `1`. -/
@[simp] theorem evalRelPV1_relLift2Fn (α : Oracle) {k : Nat} (f : RelPV1Func k)
    (u v : Nat) (xs : Fin k → Nat) :
    evalRelPV1 α (relLift2Fn f) (consEnv u (consEnv v xs)) = evalRelPV1 α f xs := by
  rw [relLift2Fn, evalRelPV1_comp]
  congr 1

/-- Apply `relSndFn` `n` times to `f`. -/
def relSndPowFn {k : Nat} : Nat → RelPV1Func k → RelPV1Func k
  | 0, f => f
  | n + 1, f => relSndFn (relSndPowFn n f)

/-- Evaluation of `relSndPowFn`. -/
@[simp] theorem evalRelPV1_relSndPowFn (α : Oracle) {k : Nat} :
    ∀ (n : Nat) (f : RelPV1Func k) (xs : Fin k → Nat),
      evalRelPV1 α (relSndPowFn n f) xs = Nat.iterate sndNat n (evalRelPV1 α f xs)
  | 0, _, _ => rfl
  | n + 1, f, xs => by
      simp only [relSndPowFn, evalRelPV1_relSndFn, evalRelPV1_relSndPowFn α n f xs,
        Function.iterate_succ_apply']

/-- Extract the top `n` nested-pair prefix of `f` (terminated by `0`). -/
def relTakePairFn {k : Nat} : Nat → RelPV1Func k → RelPV1Func k
  | 0, _ => .zero k
  | n + 1, f => relPairFn (relFstFn f) (relTakePairFn n (relSndFn f))

/-- Evaluation of `relTakePairFn` on `0` gives `0`. -/
@[simp] theorem evalRelPV1_relTakePairFn_zero (α : Oracle) {k : Nat}
    (f : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relTakePairFn 0 f) xs = 0 := rfl

/-- Evaluation of `relTakePairFn (n + 1)` peels one `pairNat` coordinate. -/
@[simp] theorem evalRelPV1_relTakePairFn_succ (α : Oracle) {k : Nat} (n : Nat)
    (f : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relTakePairFn (n + 1) f) xs =
      pairNat (fstNat (evalRelPV1 α f xs)) (evalRelPV1 α (relTakePairFn n (relSndFn f)) xs) := by
  simp only [relTakePairFn, evalRelPV1_relPairFn, evalRelPV1_relFstFn]

/-- Constructive equivalence between bounded existential and negated universal over `Nat → Bool`. -/
private theorem dec_exists_le_iff_not_forall (L : Nat) (P : Nat → Bool) :
    (∃ y ≤ L, P y = true) ↔ ¬ (∀ y ≤ L, P y = false) := by
  induction L with
  | zero => cases h0 : P 0 <;> simp [h0]
  | succ k ih =>
      cases hk : P (k + 1)
      · constructor
        · rintro ⟨y, hy, hpy⟩ hall
          have hy' : y ≤ k := by
            rcases Nat.eq_or_lt_of_le hy with rfl | hlt
            · simp [hk] at hpy
            · exact Nat.lt_succ_iff.mp hlt
          exact ih.mp ⟨y, hy', hpy⟩ (fun z hz => hall z (by omega))
        · intro hnot
          have hnot' : ¬ (∀ y ≤ k, P y = false) := fun hall => hnot fun y hy => by
            rcases Nat.eq_or_lt_of_le hy with rfl | hlt
            · exact hk
            · exact hall y (Nat.lt_succ_iff.mp hlt)
          rcases ih.mpr hnot' with ⟨y, hy, hpy⟩
          exact ⟨y, by omega, hpy⟩
      · exact ⟨fun _ hall => by simpa [hk] using hall (k + 1) le_rfl,
          fun _ => ⟨k + 1, le_rfl, hk⟩⟩

/-- Bounded universal quantifier combinator `∀ y ≤ |t|, B (y :: xs) ≠ 0` in `RelPV1Func k`. -/
def relAllSharpFn {k : Nat} (t : RelPV1Func k) (B : RelPV1Func (k + 1)) : RelPV1Func k :=
  let base : RelPV1Func k :=
    relIteFn (.comp B (Fin.cases (.zero k) .proj)) (relOneFn k) (.zero k)
  let step : RelPV1Func (k + 2) :=
    relAndBoolFn (.proj 1)
      (relIteFn (.comp B (Fin.cases (relBitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
        (relOneFn (k + 2)) (.zero (k + 2)))
  .comp (.lrn base step step (relOneFn (k + 1))) (Fin.cases t .proj)

private theorem evalLRN_relAllSharp_aux (α : Oracle) {k : Nat} (B : RelPV1Func (k + 1))
    (xs : Fin k → Nat) :
    ∀ c : Nat,
      let baseVal := if evalRelPV1 α B (consEnv 0 xs) = 0 then 0 else 1
      let stepFn := fun cur prev =>
        if prev = 0 then 0
        else if evalRelPV1 α B (consEnv (bitLen cur) xs) = 0 then 0 else 1
      let r := evalLRN baseVal stepFn stepFn (fun _ => 1) c
      r ≤ 1 ∧ (r = 1 ↔ ∀ y ≤ bitLen c, evalRelPV1 α B (consEnv y xs) ≠ 0) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero =>
          simp only [evalLRN, bitLen_zero]
          by_cases h0 : evalRelPV1 α B (consEnv 0 xs) = 0
          · simp only [h0, ↓reduceIte]
            exact ⟨Nat.zero_le 1, ⟨fun h => by omega, fun hall => False.elim (hall 0 le_rfl h0)⟩⟩
          · simp only [h0, ↓reduceIte]
            exact ⟨le_rfl, ⟨fun _ y hy => by
              have : y = 0 := Nat.le_zero.mp hy; subst this; exact h0, fun _ => trivial⟩⟩
      | succ m =>
          let cur := m + 1
          have hlt : cur / 2 < cur := by omega
          have hih := ih (cur / 2) hlt
          have hbl : bitLen cur = bitLen (cur / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          let baseVal := if evalRelPV1 α B (consEnv 0 xs) = 0 then 0 else 1
          let stepFn := fun cur prev =>
            if prev = 0 then 0
            else if evalRelPV1 α B (consEnv (bitLen cur) xs) = 0 then 0 else 1
          dsimp only
          rw [evalLRN]
          have heqStep :
              (if cur % 2 = 0 then stepFn cur (evalLRN baseVal stepFn stepFn (fun _ => 1) (cur / 2))
               else stepFn cur (evalLRN baseVal stepFn stepFn (fun _ => 1) (cur / 2))) =
              stepFn cur (evalLRN baseVal stepFn stepFn (fun _ => 1) (cur / 2)) := by
            split_ifs <;> rfl
          rw [heqStep]
          set prev := evalLRN baseVal stepFn stepFn (fun _ => 1) (cur / 2)
          by_cases hp : prev = 0
          · simp only [stepFn, hp, ↓reduceIte, Nat.min_eq_left (Nat.zero_le 1)]
            refine ⟨Nat.zero_le 1, ⟨fun h => by omega, fun hall => ?_⟩⟩
            have hp1 : prev = 1 := hih.2.mpr (fun y hy => hall y (by rw [hbl]; omega))
            omega
          · have hprev_le : prev ≤ 1 := hih.1
            have hp1 : prev = 1 := by omega
            by_cases hc : evalRelPV1 α B (consEnv (bitLen cur) xs) = 0
            · simp only [stepFn, hp, hc, ↓reduceIte, Nat.min_eq_left (Nat.zero_le 1)]
              exact ⟨Nat.zero_le 1,
                ⟨fun h => by omega, fun hall => False.elim (hall (bitLen cur) le_rfl hc)⟩⟩
            · simp only [stepFn, hp, hc, ↓reduceIte, Nat.min_self]
              refine ⟨le_rfl, ⟨fun _ y hy => ?_, fun _ => trivial⟩⟩
              rw [hbl] at hy
              rcases Nat.eq_or_lt_of_le hy with htop | hlt'
              · rw [htop, ← hbl]; exact hc
              · exact hih.2.mp hp1 y (Nat.lt_succ_iff.mp hlt')

/-- `relAllSharpFn` evaluates to `≤ 1` and equals `1` iff `B (y :: xs) ≠ 0` for all `y ≤ |t xs|`. -/
theorem evalRelPV1_relAllSharpFn (α : Oracle) {k : Nat} (t : RelPV1Func k)
    (B : RelPV1Func (k + 1)) (xs : Fin k → Nat) :
    evalRelPV1 α (relAllSharpFn t B) xs ≤ 1 ∧
      (evalRelPV1 α (relAllSharpFn t B) xs = 1 ↔
        ∀ y ≤ bitLen (evalRelPV1 α t xs), evalRelPV1 α B (consEnv y xs) ≠ 0) := by
  have haux := evalLRN_relAllSharp_aux α B xs (evalRelPV1 α t xs)
  have heq : evalRelPV1 α (relAllSharpFn t B) xs =
      evalLRN (if evalRelPV1 α B (consEnv 0 xs) = 0 then 0 else 1)
        (fun cur prev => if prev = 0 then 0
          else if evalRelPV1 α B (consEnv (bitLen cur) xs) = 0 then 0 else 1)
        (fun cur prev => if prev = 0 then 0
          else if evalRelPV1 α B (consEnv (bitLen cur) xs) = 0 then 0 else 1)
        (fun _ => 1) (evalRelPV1 α t xs) := by
    rw [relAllSharpFn, evalRelPV1_comp_cons, evalRelPV1_lrn]
    simp only [tailEnv_consEnv, consEnv_zero, evalRelPV1_proj]
    have hbase : evalRelPV1 α (relIteFn (.comp B (Fin.cases (.zero k) .proj)) (relOneFn k) (.zero k))
        (fun i => xs i) = if evalRelPV1 α B (consEnv 0 xs) = 0 then 0 else 1 := by
      simp only [evalRelPV1_relIteFn, evalRelPV1_comp_cons, evalRelPV1_zero, evalRelPV1_proj,
        evalRelPV1_relOneFn]
    have hstep : ∀ cur prev,
        evalRelPV1 α (relAndBoolFn (.proj 1)
          (relIteFn (.comp B (Fin.cases (relBitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
            (relOneFn (k + 2)) (.zero (k + 2))))
          (consEnv cur (consEnv prev (fun i => xs i))) =
        (if prev = 0 then 0
         else if evalRelPV1 α B (consEnv (bitLen cur) xs) = 0 then 0 else 1) := by
      intro cur prev
      simp only [relAndBoolFn, evalRelPV1_relIteFn, evalRelPV1_proj, consEnv_zero, consEnv_succ,
        evalRelPV1_comp_cons, evalRelPV1_relBitLenFn, evalRelPV1_relOneFn, evalRelPV1_zero]
      rfl
    simp only [hbase, hstep, evalRelPV1_relOneFn]
  rw [heq]
  exact haux

/-- Bounded existential quantifier combinator `∃ y ≤ |t|, B (y :: xs) ≠ 0` in `RelPV1Func k`. -/
def relExSharpFn {k : Nat} (t : RelPV1Func k) (B : RelPV1Func (k + 1)) : RelPV1Func k :=
  relNotBoolFn (relAllSharpFn t (relNotBoolFn B))

/-- `relExSharpFn` evaluates to `≤ 1` and equals `1` iff `B (y :: xs) ≠ 0` for some `y ≤ |t xs|`. -/
theorem evalRelPV1_relExSharpFn (α : Oracle) {k : Nat} (t : RelPV1Func k)
    (B : RelPV1Func (k + 1)) (xs : Fin k → Nat) :
    evalRelPV1 α (relExSharpFn t B) xs ≤ 1 ∧
      (evalRelPV1 α (relExSharpFn t B) xs = 1 ↔
        ∃ y ≤ bitLen (evalRelPV1 α t xs), evalRelPV1 α B (consEnv y xs) ≠ 0) := by
  have hall := evalRelPV1_relAllSharpFn α t (relNotBoolFn B) xs
  have hle0 : evalRelPV1 α (relAllSharpFn t (relNotBoolFn B)) xs ≤ 1 := hall.1
  rw [relExSharpFn, relNotBoolFn, evalRelPV1_relIteFn, evalRelPV1_zero,
    evalRelPV1_relOneFn]
  by_cases ha : evalRelPV1 α (relAllSharpFn t (relNotBoolFn B)) xs = 0
  · simp only [ha, ↓reduceIte]
    refine ⟨le_rfl, ⟨fun _ => ?_, fun _ => trivial⟩⟩
    have hnot : ¬ ∀ y ≤ bitLen (evalRelPV1 α t xs),
        evalRelPV1 α (relNotBoolFn B) (consEnv y xs) ≠ 0 := fun h => by
      have h1 := hall.2.mpr h
      omega
    have hnot' : ¬ ∀ y ≤ bitLen (evalRelPV1 α t xs),
        decide (evalRelPV1 α B (consEnv y xs) ≠ 0) = false := fun h => hnot fun y hy => by
      have hb0 : evalRelPV1 α B (consEnv y xs) = 0 := by
        have := h y hy; simpa using this
      simp only [relNotBoolFn, evalRelPV1_relIteFn, hb0, ↓reduceIte, evalRelPV1_relOneFn]
      omega
    rcases (dec_exists_le_iff_not_forall (bitLen (evalRelPV1 α t xs))
      (fun y => decide (evalRelPV1 α B (consEnv y xs) ≠ 0))).mpr hnot' with ⟨y, hy, hdec⟩
    exact ⟨y, hy, of_decide_eq_true hdec⟩
  · have ha1 : evalRelPV1 α (relAllSharpFn t (relNotBoolFn B)) xs = 1 := by omega
    simp only [ha, ↓reduceIte]
    refine ⟨Nat.zero_le 1, ⟨fun h => by omega, ?_⟩⟩
    rintro ⟨y, hy, hby⟩
    have hnb := hall.2.mp ha1 y hy
    simp only [relNotBoolFn, evalRelPV1_relIteFn, hby, ↓reduceIte, evalRelPV1_zero] at hnb
    exact False.elim (hnb rfl)

/-- Search `y ∈ [0, |t xs|]` returning `y ≤ |t xs|` with `B (y :: xs) ≠ 0` if one exists. -/
def relFindExSharpFn {k : Nat} (t : RelPV1Func k) (B : RelPV1Func (k + 1)) : RelPV1Func k :=
  let step : RelPV1Func (k + 2) :=
    relIteFn (.comp B (Fin.cases (.proj 1) (fun i => .proj i.succ.succ))) (.proj 1)
      (relIteFn (.comp B (Fin.cases (relBitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
        (relBitLenFn (.proj 0)) (.zero (k + 2)))
  .comp (.lrn (.zero k) step step (relBitLenFn (.proj 0))) (Fin.cases t .proj)

private theorem evalLRN_relFindExSharp_aux (α : Oracle) {k : Nat} (B : RelPV1Func (k + 1))
    (xs : Fin k → Nat) :
    ∀ c : Nat,
      let stepFn := fun cur prev =>
        if evalRelPV1 α B (consEnv prev xs) = 0 then
          if evalRelPV1 α B (consEnv (bitLen cur) xs) = 0 then 0 else bitLen cur
        else prev
      let r := evalLRN 0 stepFn stepFn bitLen c
      r ≤ bitLen c ∧
        ((∃ y ≤ bitLen c, evalRelPV1 α B (consEnv y xs) ≠ 0) →
          evalRelPV1 α B (consEnv r xs) ≠ 0) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero =>
          simp only [evalLRN, bitLen_zero]
          refine ⟨le_rfl, ?_⟩
          rintro ⟨y, hy, hne⟩
          have : y = 0 := Nat.le_zero.mp hy
          subst this; exact hne
      | succ m =>
          let cur := m + 1
          have hlt : cur / 2 < cur := by omega
          have hih := ih (cur / 2) hlt
          have hbl : bitLen cur = bitLen (cur / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          let stepFn := fun cur prev =>
            if evalRelPV1 α B (consEnv prev xs) = 0 then
              if evalRelPV1 α B (consEnv (bitLen cur) xs) = 0 then 0 else bitLen cur
            else prev
          dsimp only
          rw [evalLRN]
          have hstep :
              (if cur % 2 = 0 then stepFn cur (evalLRN 0 stepFn stepFn bitLen (cur / 2))
               else stepFn cur (evalLRN 0 stepFn stepFn bitLen (cur / 2))) =
              stepFn cur (evalLRN 0 stepFn stepFn bitLen (cur / 2)) := by
            split_ifs <;> rfl
          rw [hstep]
          set prev := evalLRN 0 stepFn stepFn bitLen (cur / 2)
          by_cases hp : evalRelPV1 α B (consEnv prev xs) = 0
          · by_cases hc : evalRelPV1 α B (consEnv (bitLen cur) xs) = 0
            · simp only [stepFn, hp, hc, ↓reduceIte, min_eq_left (Nat.zero_le _)]
              refine ⟨Nat.zero_le _, ?_⟩
              rintro ⟨y, hy, hne⟩
              rw [hbl] at hy
              rcases Nat.eq_or_lt_of_le hy with htop | hlt'
              · have hc' : evalRelPV1 α B (consEnv (bitLen (cur / 2) + 1) xs) = 0 := by
                  rwa [← hbl]
                rw [← htop] at hc'
                exact False.elim (hne hc')
              · exact False.elim ((hih.2 ⟨y, Nat.lt_succ_iff.mp hlt', hne⟩) hp)
            · simp only [stepFn, hp, hc, ↓reduceIte]
              have hmin : (bitLen cur).min (bitLen (m + 1)) = bitLen cur := min_self _
              rw [hmin]
              exact ⟨le_rfl, fun _ => hc⟩
          · have hih1 : prev ≤ bitLen (cur / 2) := hih.1
            have hple : prev ≤ bitLen (m + 1) := by
              change prev ≤ bitLen cur; rw [hbl]; omega
            simp only [stepFn, hp, ↓reduceIte]
            have hmin : prev.min (bitLen (m + 1)) = prev := min_eq_left hple
            rw [hmin]
            exact ⟨hple, fun _ => hp⟩

/-- `relFindExSharpFn` finds a witness `y ≤ |t xs|` whenever one satisfies `B (y :: xs) ≠ 0`. -/
theorem evalRelPV1_relFindExSharpFn (α : Oracle) {k : Nat} (t : RelPV1Func k)
    (B : RelPV1Func (k + 1)) (xs : Fin k → Nat) :
    evalRelPV1 α (relFindExSharpFn t B) xs ≤ bitLen (evalRelPV1 α t xs) ∧
      ((∃ y ≤ bitLen (evalRelPV1 α t xs), evalRelPV1 α B (consEnv y xs) ≠ 0) →
        evalRelPV1 α B (consEnv (evalRelPV1 α (relFindExSharpFn t B) xs) xs) ≠ 0) := by
  have haux := evalLRN_relFindExSharp_aux α B xs (evalRelPV1 α t xs)
  have heq : evalRelPV1 α (relFindExSharpFn t B) xs =
      evalLRN 0
        (fun cur prev => if evalRelPV1 α B (consEnv prev xs) = 0 then
          if evalRelPV1 α B (consEnv (bitLen cur) xs) = 0 then 0 else bitLen cur else prev)
        (fun cur prev => if evalRelPV1 α B (consEnv prev xs) = 0 then
          if evalRelPV1 α B (consEnv (bitLen cur) xs) = 0 then 0 else bitLen cur else prev)
        bitLen (evalRelPV1 α t xs) := by
    rw [relFindExSharpFn, evalRelPV1_comp_cons, evalRelPV1_lrn]
    simp only [tailEnv_consEnv, consEnv_zero, evalRelPV1_zero, evalRelPV1_proj]
    have hstep : ∀ cur prev,
        evalRelPV1 α
          (relIteFn (.comp B (Fin.cases (.proj 1) (fun i => .proj i.succ.succ))) (.proj 1)
            (relIteFn (.comp B (Fin.cases (relBitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
              (relBitLenFn (.proj 0)) (.zero (k + 2))))
          (consEnv cur (consEnv prev (fun i => xs i))) =
        (if evalRelPV1 α B (consEnv prev xs) = 0 then
          if evalRelPV1 α B (consEnv (bitLen cur) xs) = 0 then 0 else bitLen cur else prev) := by
      intro cur prev
      simp only [evalRelPV1_relIteFn, evalRelPV1_comp_cons, evalRelPV1_proj, consEnv_zero,
        consEnv_succ, evalRelPV1_relBitLenFn, evalRelPV1_zero]
      rfl
    have hbd : ∀ cur, evalRelPV1 α (relBitLenFn (.proj 0)) (consEnv cur (fun i => xs i)) =
        bitLen cur := fun _ => by simp
    simp only [hstep, hbd]
  rw [heq]
  exact haux

/-- Compile any `Σ₀ᵇ(α)` formula into a Boolean `RelPV1Func ctx` evaluator. -/
def relSigma0bFunc : ∀ {ctx : Nat}, RelBussForm ctx → RelPV1Func ctx
  | ctx, .bot => .zero ctx
  | ctx, .top => relOneFn ctx
  | _, .eq t₁ t₂ => .comp .eqB (relVec2 t₁.toFunc t₂.toFunc)
  | _, .le t₁ t₂ => .comp .leB (relVec2 t₁.toFunc t₂.toFunc)
  | _, .neg φ => relNotBoolFn (relSigma0bFunc φ)
  | _, .conj φ ψ => relAndBoolFn (relSigma0bFunc φ) (relSigma0bFunc ψ)
  | _, .disj φ ψ => relOrBoolFn (relSigma0bFunc φ) (relSigma0bFunc ψ)
  | _, .impl φ ψ => relOrBoolFn (relNotBoolFn (relSigma0bFunc φ)) (relSigma0bFunc ψ)
  | _, .exSharp t φ => relExSharpFn t.toFunc (relSigma0bFunc φ)
  | _, .allSharp t φ => relAllSharpFn t.toFunc (relSigma0bFunc φ)
  | ctx, .exB _ _ | ctx, .allB _ _ => .zero ctx

/-- Soundness and `{0, 1}` range of `relSigma0bFunc` on all `Σ₀ᵇ(α)` formulas. -/
theorem evalRelPV1_relSigma0bFunc (α : Oracle) :
    ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : RelBussForm ctx),
      IsRelSigma0b φ = true →
      evalRelPV1 α (relSigma0bFunc φ) ρ ≤ 1 ∧
        (evalRelPV1 α (relSigma0bFunc φ) ρ = 1 ↔ RelSat α ρ φ)
  | _, _, .bot, _ => ⟨Nat.zero_le 1, by simp [relSigma0bFunc, RelSat]⟩
  | _, _, .top, _ => ⟨le_rfl, by simp [relSigma0bFunc, RelSat]⟩
  | _, ρ, .eq t₁ t₂, _ => by
      simp only [relSigma0bFunc, evalRelPV1_comp, evalRelPV1_eqB, relVec2, vec2_zero, vec2_one,
        evalRelPV1_termToFunc, RelSat]
      by_cases h : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ <;> simp [h]
  | _, ρ, .le t₁ t₂, _ => by
      simp only [relSigma0bFunc, evalRelPV1_comp, evalRelPV1_leB, relVec2, vec2_zero, vec2_one,
        evalRelPV1_termToFunc, RelSat]
      by_cases h : evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂ <;> simp [h]
  | _, ρ, .neg φ, h => by
      have ih := evalRelPV1_relSigma0bFunc α ρ φ h
      simp only [relSigma0bFunc, relNotBoolFn, evalRelPV1_relIteFn, evalRelPV1_zero,
        evalRelPV1_relOneFn, RelSat]
      by_cases hv : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
      · simp only [hv, ↓reduceIte]
        exact ⟨le_rfl, ⟨fun _ hsat => by have := ih.2.mpr hsat; omega, fun _ => trivial⟩⟩
      · have hv1 : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by have := ih.1; omega
        simp only [hv, ↓reduceIte]
        exact ⟨Nat.zero_le 1, ⟨fun h0 => by omega, fun hn => False.elim (hn (ih.2.mp hv1))⟩⟩
  | _, ρ, .conj φ ψ, h => by
      have ⟨hφ, hψ⟩ := Bool.and_eq_true _ _ |>.mp h
      have ih₁ := evalRelPV1_relSigma0bFunc α ρ φ hφ
      have ih₂ := evalRelPV1_relSigma0bFunc α ρ ψ hψ
      simp only [relSigma0bFunc, relAndBoolFn, evalRelPV1_relIteFn, evalRelPV1_zero, RelSat]
      by_cases h1 : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
      · simp only [h1, ↓reduceIte]
        exact ⟨Nat.zero_le 1,
          ⟨fun h0 => by omega, fun ⟨hs1, _⟩ => by have := ih₁.2.mpr hs1; omega⟩⟩
      · have h1' : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by have := ih₁.1; omega
        simp only [h1, ↓reduceIte]
        exact ⟨ih₂.1, ⟨fun h2 => ⟨ih₁.2.mp h1', ih₂.2.mp h2⟩, fun ⟨_, hs2⟩ => ih₂.2.mpr hs2⟩⟩
  | _, ρ, .disj φ ψ, h => by
      have ⟨hφ, hψ⟩ := Bool.and_eq_true _ _ |>.mp h
      have ih₁ := evalRelPV1_relSigma0bFunc α ρ φ hφ
      have ih₂ := evalRelPV1_relSigma0bFunc α ρ ψ hψ
      simp only [relSigma0bFunc, relOrBoolFn, evalRelPV1_relIteFn, evalRelPV1_relOneFn, RelSat]
      by_cases h1 : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
      · simp only [h1, ↓reduceIte]
        refine ⟨ih₂.1, ⟨fun h2 => Or.inr (ih₂.2.mp h2), fun hor => ?_⟩⟩
        rcases hor with hs1 | hs2
        · have := ih₁.2.mpr hs1; omega
        · exact ih₂.2.mpr hs2
      · have h1' : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by have := ih₁.1; omega
        simp only [h1, ↓reduceIte]
        exact ⟨le_rfl, ⟨fun _ => Or.inl (ih₁.2.mp h1'), fun _ => trivial⟩⟩
  | _, ρ, .impl φ ψ, h => by
      have ⟨hφ, hψ⟩ := Bool.and_eq_true _ _ |>.mp h
      have ih₁ := evalRelPV1_relSigma0bFunc α ρ φ hφ
      have ih₂ := evalRelPV1_relSigma0bFunc α ρ ψ hψ
      simp only [relSigma0bFunc, relOrBoolFn, relNotBoolFn, evalRelPV1_relIteFn,
        evalRelPV1_relOneFn, evalRelPV1_zero, RelSat]
      by_cases h1 : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
      · simp only [h1, ↓reduceIte, Nat.one_ne_zero]
        exact ⟨le_rfl, ⟨fun _ hsat => by have := ih₁.2.mpr hsat; omega, fun _ => trivial⟩⟩
      · have h1' : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by have := ih₁.1; omega
        simp only [h1, ↓reduceIte]
        exact ⟨ih₂.1, ⟨fun h2 _ => ih₂.2.mp h2, fun himp => ih₂.2.mpr (himp (ih₁.2.mp h1'))⟩⟩
  | _, ρ, .exSharp t φ, h => by
      have ih := fun y => evalRelPV1_relSigma0bFunc α (consEnv y ρ) φ h
      have hex := evalRelPV1_relExSharpFn α t.toFunc (relSigma0bFunc φ) ρ
      simp only [relSigma0bFunc, evalRelPV1_termToFunc, RelSat] at hex ⊢
      refine ⟨hex.1, hex.2.trans ⟨?_, ?_⟩⟩
      · rintro ⟨y, hy, hne⟩
        have hy1 : evalRelPV1 α (relSigma0bFunc φ) (consEnv y ρ) = 1 := by
          have := (ih y).1; omega
        exact ⟨y, hy, (ih y).2.mp hy1⟩
      · rintro ⟨y, hy, hsat⟩
        have hy1 := (ih y).2.mpr hsat
        exact ⟨y, hy, by omega⟩
  | _, ρ, .allSharp t φ, h => by
      have ih := fun y => evalRelPV1_relSigma0bFunc α (consEnv y ρ) φ h
      have hall := evalRelPV1_relAllSharpFn α t.toFunc (relSigma0bFunc φ) ρ
      simp only [relSigma0bFunc, evalRelPV1_termToFunc, RelSat] at hall ⊢
      refine ⟨hall.1, hall.2.trans ⟨?_, ?_⟩⟩
      · intro hne y hy
        have hne_y := hne y hy
        have hy1 : evalRelPV1 α (relSigma0bFunc φ) (consEnv y ρ) = 1 := by
          have := (ih y).1; omega
        exact (ih y).2.mp hy1
      · intro hall' y hy
        have hy1 := (ih y).2.mpr (hall' y hy)
        omega
  | _, _, .exB _ _, h | _, _, .allB _ _, h => False.elim (Bool.false_ne_true h)

/-! ### Section 3: Relativized `Σ₁ᵇ(α)` Witness Semantics, Trimming & Checking -/

private theorem consEnv_one {k : Nat} (a b : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b ρ) 1 = b := rfl

private theorem consEnv_two {k : Nat} (a b c : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b (consEnv c ρ)) 2 = c := rfl

private theorem evalRelPV1_comp_cons2_shift (α : Oracle) {k : Nat} (f : RelPV1Func (k + 2))
    (g₁ g₂ : RelPV1Func (k + 1)) (w : Nat) (ρ : Fin k → Nat) :
    evalRelPV1 α (.comp f (Fin.cases g₁ (Fin.cases g₂ (fun i => .proj i.succ)))) (consEnv w ρ) =
      evalRelPV1 α f
        (consEnv (evalRelPV1 α g₁ (consEnv w ρ))
          (consEnv (evalRelPV1 α g₂ (consEnv w ρ)) ρ)) := by
  rw [evalRelPV1_comp]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
      rw [Fin.cases_succ, consEnv_succ]
      cases j using Fin.cases <;> rfl

private theorem evalRelPV1_comp_cons2_shift2 (α : Oracle) {k : Nat} (f : RelPV1Func (k + 2))
    (g₁ g₂ : RelPV1Func (k + 2)) (a b : Nat) (ρ : Fin k → Nat) :
    evalRelPV1 α (.comp f (Fin.cases g₁ (Fin.cases g₂ (fun i => .proj i.succ.succ))))
        (consEnv a (consEnv b ρ)) =
      evalRelPV1 α f
        (consEnv (evalRelPV1 α g₁ (consEnv a (consEnv b ρ)))
          (consEnv (evalRelPV1 α g₂ (consEnv a (consEnv b ρ))) ρ)) := by
  rw [evalRelPV1_comp]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
      rw [Fin.cases_succ, consEnv_succ]
      cases j using Fin.cases <;> rfl

private theorem evalRelPV1_comp_cons2_shift3 (α : Oracle) {k : Nat} (f : RelPV1Func (k + 2))
    (g₁ g₂ : RelPV1Func (k + 3)) (a b c : Nat) (ρ : Fin k → Nat) :
    evalRelPV1 α (.comp f (Fin.cases g₁ (Fin.cases g₂ (fun i => .proj i.succ.succ.succ))))
        (consEnv a (consEnv b (consEnv c ρ))) =
      evalRelPV1 α f
        (consEnv (evalRelPV1 α g₁ (consEnv a (consEnv b (consEnv c ρ))))
          (consEnv (evalRelPV1 α g₂ (consEnv a (consEnv b (consEnv c ρ)))) ρ)) := by
  rw [evalRelPV1_comp]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
      rw [Fin.cases_succ, consEnv_succ]
      cases j using Fin.cases <;> rfl

private theorem evalRelPV1_comp_cons1_shift3 (α : Oracle) {k : Nat} (f : RelPV1Func (k + 1))
    (g : RelPV1Func (k + 3)) (a b c : Nat) (ρ : Fin k → Nat) :
    evalRelPV1 α (.comp f (Fin.cases g (fun i => .proj i.succ.succ.succ)))
        (consEnv a (consEnv b (consEnv c ρ))) =
      evalRelPV1 α f (consEnv (evalRelPV1 α g (consEnv a (consEnv b (consEnv c ρ)))) ρ) := by
  rw [evalRelPV1_comp]
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

/-- Witness satisfaction `RelWitnessSat α ρ φ w` for `Σ₁ᵇ(α)` formulas under oracle `α`.
For `Σ₀ᵇ(α)` formulas no witness data is inspected; strictly `Σ₁ᵇ(α)` existentials
use `pairNat y v` and sharp universals use fixed-width sequence arrays `seqGetNat w y`. -/
def RelWitnessSat (α : Oracle) :
    ∀ {ctx : Nat}, (Fin ctx → Nat) → RelBussForm ctx → Nat → Prop
  | _, ρ, .bot, _ => RelSat α ρ .bot
  | _, ρ, .top, _ => RelSat α ρ .top
  | _, ρ, .eq t₁ t₂, _ => RelSat α ρ (.eq t₁ t₂)
  | _, ρ, .le t₁ t₂, _ => RelSat α ρ (.le t₁ t₂)
  | _, ρ, .neg ψ, _ => if IsRelSigma0b ψ = true then RelSat α ρ (.neg ψ) else False
  | _, ρ, .conj ψ₁ ψ₂, w =>
      if IsRelSigma0b (.conj ψ₁ ψ₂) = true then RelSat α ρ (.conj ψ₁ ψ₂)
      else RelWitnessSat α ρ ψ₁ (fstNat w) ∧ RelWitnessSat α ρ ψ₂ (sndNat w)
  | _, ρ, .disj ψ₁ ψ₂, w =>
      if IsRelSigma0b (.disj ψ₁ ψ₂) = true then RelSat α ρ (.disj ψ₁ ψ₂)
      else RelWitnessSat α ρ ψ₁ (fstNat w) ∨ RelWitnessSat α ρ ψ₂ (sndNat w)
  | _, ρ, .impl ψ₁ ψ₂, w =>
      if IsRelSigma0b (.impl ψ₁ ψ₂) = true then RelSat α ρ (.impl ψ₁ ψ₂)
      else RelSat α ρ ψ₁ → RelWitnessSat α ρ ψ₂ w
  | _, ρ, .exB t ψ, w =>
      fstNat w ≤ evalRelTerm α ρ t ∧ RelWitnessSat α (consEnv (fstNat w) ρ) ψ (sndNat w)
  | _, ρ, .exSharp t ψ, w =>
      if IsRelSigma0b (.exSharp t ψ) = true then RelSat α ρ (.exSharp t ψ)
      else fstNat w ≤ bitLen (evalRelTerm α ρ t) ∧
        RelWitnessSat α (consEnv (fstNat w) ρ) ψ (sndNat w)
  | _, ρ, .allSharp t ψ, w =>
      if IsRelSigma0b (.allSharp t ψ) = true then RelSat α ρ (.allSharp t ψ)
      else ∀ y ≤ bitLen (evalRelTerm α ρ t), RelWitnessSat α (consEnv y ρ) ψ (seqGetNat w y)
  | _, _, .allB _ _, _ => False

/-- Structural witness satisfaction on strictly non-`Σ₀ᵇ(α)` `Σ₁ᵇ(α)` formulas. -/
def RelWitnessSatStrict (α : Oracle) :
    ∀ {ctx : Nat}, (Fin ctx → Nat) → RelBussForm ctx → Nat → Prop
  | _, ρ, .conj ψ₁ ψ₂, w => RelWitnessSat α ρ ψ₁ (fstNat w) ∧ RelWitnessSat α ρ ψ₂ (sndNat w)
  | _, ρ, .disj ψ₁ ψ₂, w => RelWitnessSat α ρ ψ₁ (fstNat w) ∨ RelWitnessSat α ρ ψ₂ (sndNat w)
  | _, ρ, .impl ψ₁ ψ₂, w => RelSat α ρ ψ₁ → RelWitnessSat α ρ ψ₂ w
  | _, ρ, .exB t ψ, w =>
      fstNat w ≤ evalRelTerm α ρ t ∧ RelWitnessSat α (consEnv (fstNat w) ρ) ψ (sndNat w)
  | _, ρ, .exSharp t ψ, w =>
      fstNat w ≤ bitLen (evalRelTerm α ρ t) ∧
        RelWitnessSat α (consEnv (fstNat w) ρ) ψ (sndNat w)
  | _, ρ, .allSharp t ψ, w =>
      ∀ y ≤ bitLen (evalRelTerm α ρ t), RelWitnessSat α (consEnv y ρ) ψ (seqGetNat w y)
  | _, _, _, _ => False

/-- `RelWitnessSat` simplifies to `RelSat` whenever `IsRelSigma0b φ = true`. -/
theorem relWitnessSat_pos (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : RelBussForm ctx} (w : Nat) (h : IsRelSigma0b φ = true) :
    RelWitnessSat α ρ φ w ↔ RelSat α ρ φ := by
  cases φ with
  | bot | top | eq _ _ | le _ _ => rfl
  | neg ψ => have h' : IsRelSigma0b ψ = true := h; simp only [RelWitnessSat, h', ↓reduceIte]
  | conj ψ₁ ψ₂ | disj ψ₁ ψ₂ | impl ψ₁ ψ₂ | exSharp _ ψ | allSharp _ ψ =>
      simp only [RelWitnessSat, h, ↓reduceIte]
  | exB _ _ | allB _ _ => exact False.elim (Bool.false_ne_true h)

private theorem relWitnessSat_neg (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : RelBussForm ctx} (w : Nat) (h : IsRelSigma0b φ = false) :
    RelWitnessSat α ρ φ w ↔ RelWitnessSatStrict α ρ φ w := by
  cases φ with
  | bot | top | eq _ _ | le _ _ => exact Bool.noConfusion h
  | neg ψ =>
      have h' : IsRelSigma0b ψ = false := h
      simp [RelWitnessSat, RelWitnessSatStrict, h']
  | conj ψ₁ ψ₂ | disj ψ₁ ψ₂ | impl ψ₁ ψ₂ | exSharp _ ψ | allSharp _ ψ =>
      simp [RelWitnessSat, RelWitnessSatStrict, h]
  | exB _ _ | allB _ _ => rfl

/-- Any valid witness implies truth in `RelSat α ρ φ`. -/
theorem relWitnessSat_sound (α : Oracle) :
    ∀ {ctx : Nat} (ρ : Fin ctx → Nat) {φ : RelBussForm ctx} {w : Nat},
      IsRelSigma1b φ = true → RelWitnessSat α ρ φ w → RelSat α ρ φ
  | _, ρ, φ, w, hσ, hw => by
      by_cases h0 : IsRelSigma0b φ = true
      · exact (relWitnessSat_pos α ρ w h0).mp hw
      · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
        rw [relWitnessSat_neg α ρ w h0f] at hw
        cases φ with
        | bot | top | eq _ _ | le _ _ => exact Bool.noConfusion h0f
        | neg ψ =>
            simp only [IsRelSigma1b] at hσ
            exact False.elim (h0 (by simpa [IsRelSigma0b] using hσ))
        | conj φ₁ φ₂ =>
            simp only [RelWitnessSatStrict] at hw
            have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hσ
            exact ⟨relWitnessSat_sound α ρ h1 hw.1, relWitnessSat_sound α ρ h2 hw.2⟩
        | disj φ₁ φ₂ =>
            simp only [RelWitnessSatStrict] at hw
            have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hσ
            rcases hw with hw1 | hw2
            · exact Or.inl (relWitnessSat_sound α ρ h1 hw1)
            · exact Or.inr (relWitnessSat_sound α ρ h2 hw2)
        | impl φ₁ φ₂ =>
            simp only [RelWitnessSatStrict] at hw
            have ⟨_, h2⟩ := Bool.and_eq_true _ _ |>.mp hσ
            exact fun hs1 => relWitnessSat_sound α ρ h2 (hw hs1)
        | exB t ψ | exSharp t ψ =>
            simp only [RelWitnessSatStrict] at hw
            exact ⟨fstNat w, hw.1, relWitnessSat_sound α _ hσ hw.2⟩
        | allSharp t ψ =>
            simp only [RelWitnessSatStrict] at hw
            exact fun y hy => relWitnessSat_sound α _ hσ (hw y hy)
        | allB _ _ => simp [IsRelSigma1b] at hσ

private theorem polyBound_le_eval_mul (p q : PolyBound) (M : Nat) :
    p.eval M * q.eval M ≤ (p.mul q).eval M := by
  unfold PolyBound.eval PolyBound.mul
  rw [Nat.pow_add]
  nlinarith

/-- Polynomial bit-length envelope bounding canonical trimmed witnesses of `φ : RelBussForm ctx`. -/
def relWitBoundPoly : ∀ {ctx : Nat}, RelBussForm ctx → PolyBound
  | _, .conj ψ₁ ψ₂ =>
      if IsRelSigma0b (.conj ψ₁ ψ₂) = true then PolyBound.const 0
      else
        let m := (relWitBoundPoly ψ₁).max (relWitBoundPoly ψ₂)
        m.add (m.add (PolyBound.const 0))
  | _, .disj ψ₁ ψ₂ =>
      if IsRelSigma0b (.disj ψ₁ ψ₂) = true then PolyBound.const 0
      else
        let m := (relWitBoundPoly ψ₁).max (relWitBoundPoly ψ₂)
        m.add (m.add (PolyBound.const 0))
  | _, .impl ψ₁ ψ₂ =>
      if IsRelSigma0b (.impl ψ₁ ψ₂) = true then PolyBound.const 0
      else relWitBoundPoly ψ₂
  | _, .exB t ψ =>
      let lt := relLenPoly t.toFunc
      let p₁ := (relWitBoundPoly ψ).comp (lt.max PolyBound.id)
      let m := lt.max p₁
      m.add (m.add (PolyBound.const 0))
  | _, .exSharp t ψ =>
      if IsRelSigma0b (.exSharp t ψ) = true then PolyBound.const 0
      else
        let lt := relLenPoly t.toFunc
        let p₁ := (relWitBoundPoly ψ).comp (lt.max PolyBound.id)
        let m := lt.max p₁
        m.add (m.add (PolyBound.const 0))
  | ctx, .allSharp t ψ =>
      if IsRelSigma0b (.allSharp t ψ) = true then PolyBound.const 0
      else
        let L := relLenPoly t.toFunc
        let p₁ := (relWitBoundPoly ψ).comp (L.max PolyBound.id)
        let Bp := relLenPoly (relPolyBoundFn ctx p₁)
        let s1 := (Bp.max L).add ((Bp.max L).add (PolyBound.const 0))
        let s2 := (L.add (PolyBound.const 0)).mul Bp
        let mx := s1.max s2
        mx.add (mx.add (PolyBound.const 0))
  | _, _ => PolyBound.const 0

/-- Structural polynomial envelope on strictly non-`Σ₀ᵇ(α)` `Σ₁ᵇ(α)` formulas. -/
def relWitBoundStrict : ∀ {ctx : Nat}, RelBussForm ctx → PolyBound
  | _, .conj ψ₁ ψ₂ | _, .disj ψ₁ ψ₂ =>
      let m := (relWitBoundPoly ψ₁).max (relWitBoundPoly ψ₂)
      m.add (m.add (PolyBound.const 0))
  | _, .impl _ ψ₂ => relWitBoundPoly ψ₂
  | _, .exB t ψ | _, .exSharp t ψ =>
      let lt := relLenPoly t.toFunc
      let p₁ := (relWitBoundPoly ψ).comp (lt.max PolyBound.id)
      let m := lt.max p₁
      m.add (m.add (PolyBound.const 0))
  | ctx, .allSharp t ψ =>
      let L := relLenPoly t.toFunc
      let p₁ := (relWitBoundPoly ψ).comp (L.max PolyBound.id)
      let Bp := relLenPoly (relPolyBoundFn ctx p₁)
      let s1 := (Bp.max L).add ((Bp.max L).add (PolyBound.const 0))
      let s2 := (L.add (PolyBound.const 0)).mul Bp
      let mx := s1.max s2
      mx.add (mx.add (PolyBound.const 0))
  | _, _ => PolyBound.const 0

private theorem relWitBoundPoly_pos {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = true) : relWitBoundPoly φ = PolyBound.const 0 := by
  cases φ with
  | bot | top | eq _ _ | le _ _ | neg _ => rfl
  | conj _ _ | disj _ _ | impl _ _ | exSharp _ _ | allSharp _ _ =>
      simp only [relWitBoundPoly, h, ↓reduceIte]
  | exB _ _ | allB _ _ => exact False.elim (Bool.false_ne_true h)

private theorem relWitBoundPoly_neg {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = false) : relWitBoundPoly φ = relWitBoundStrict φ := by
  cases φ with
  | bot | top | eq _ _ | le _ _ => exact Bool.noConfusion h
  | neg _ | exB _ _ | allB _ _ => rfl
  | conj _ _ | disj _ _ | impl _ _ | exSharp _ _ | allSharp _ _ =>
      simp [relWitBoundPoly, relWitBoundStrict, h]

/-- Idempotent witness trimmer `relTrimWitnessFn φ : RelPV1Func (ctx + 1)` taking `(w :: ρ)` and
outputting an equivalent witness whose bit-length depends only on `φ` and `maxBitLen ρ`. -/
def relTrimWitnessFn : ∀ {ctx : Nat}, RelBussForm ctx → RelPV1Func (ctx + 1)
  | _, .conj ψ₁ ψ₂ =>
      if IsRelSigma0b (.conj ψ₁ ψ₂) = true then .zero _
      else
        relPairFn
          (.comp (relTrimWitnessFn ψ₁) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
          (.comp (relTrimWitnessFn ψ₂) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .disj ψ₁ ψ₂ =>
      if IsRelSigma0b (.disj ψ₁ ψ₂) = true then .zero _
      else
        relPairFn
          (.comp (relTrimWitnessFn ψ₁) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
          (.comp (relTrimWitnessFn ψ₂) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .impl ψ₁ ψ₂ =>
      if IsRelSigma0b (.impl ψ₁ ψ₂) = true then .zero _ else relTrimWitnessFn ψ₂
  | _, .exB t ψ =>
      let yFn := relMinFn (relFstFn (.proj 0)) (relLift0Fn t.toFunc)
      relPairFn yFn
        (.comp (relTrimWitnessFn ψ)
          (Fin.cases (relSndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ))))
  | _, .exSharp t ψ =>
      if IsRelSigma0b (.exSharp t ψ) = true then .zero _
      else
        let yFn := relMinFn (relFstFn (.proj 0)) (relBitLenFn (relLift0Fn t.toFunc))
        relPairFn yFn
          (.comp (relTrimWitnessFn ψ)
            (Fin.cases (relSndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ))))
  | ctx, .allSharp t ψ =>
      if IsRelSigma0b (.allSharp t ψ) = true then .zero _
      else
        let L := relLenPoly t.toFunc
        let p₁ := (relWitBoundPoly ψ).comp (L.max PolyBound.id)
        let entryFn : RelPV1Func (ctx + 2) :=
          .comp (relTrimWitnessFn ψ)
            (Fin.cases (relSeqGetFn (.proj 1) (.proj 0))
              (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
        relBuildSeqFunc (relLift0Fn t.toFunc) (relLift0Fn (relPolyBoundFn ctx p₁)) entryFn
  | ctx, _ => .zero (ctx + 1)

/-- Structural witness trimmer on strictly non-`Σ₀ᵇ(α)` `Σ₁ᵇ(α)` formulas. -/
def relTrimWitnessStrict : ∀ {ctx : Nat}, RelBussForm ctx → RelPV1Func (ctx + 1)
  | _, .conj ψ₁ ψ₂ | _, .disj ψ₁ ψ₂ =>
      relPairFn
        (.comp (relTrimWitnessFn ψ₁) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (relTrimWitnessFn ψ₂) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .impl _ ψ₂ => relTrimWitnessFn ψ₂
  | _, .exB t ψ =>
      let yFn := relMinFn (relFstFn (.proj 0)) (relLift0Fn t.toFunc)
      relPairFn yFn
        (.comp (relTrimWitnessFn ψ)
          (Fin.cases (relSndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ))))
  | _, .exSharp t ψ =>
      let yFn := relMinFn (relFstFn (.proj 0)) (relBitLenFn (relLift0Fn t.toFunc))
      relPairFn yFn
        (.comp (relTrimWitnessFn ψ)
          (Fin.cases (relSndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ))))
  | ctx, .allSharp t ψ =>
      let L := relLenPoly t.toFunc
      let p₁ := (relWitBoundPoly ψ).comp (L.max PolyBound.id)
      let entryFn : RelPV1Func (ctx + 2) :=
        .comp (relTrimWitnessFn ψ)
          (Fin.cases (relSeqGetFn (.proj 1) (.proj 0))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      relBuildSeqFunc (relLift0Fn t.toFunc) (relLift0Fn (relPolyBoundFn ctx p₁)) entryFn
  | ctx, _ => .zero (ctx + 1)

private theorem relTrimWitnessFn_pos {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = true) : relTrimWitnessFn φ = .zero (ctx + 1) := by
  cases φ with
  | bot | top | eq _ _ | le _ _ | neg _ => rfl
  | conj _ _ | disj _ _ | impl _ _ | exSharp _ _ | allSharp _ _ =>
      simp only [relTrimWitnessFn, h, ↓reduceIte]
  | exB _ _ | allB _ _ => exact False.elim (Bool.false_ne_true h)

private theorem relTrimWitnessFn_neg {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = false) : relTrimWitnessFn φ = relTrimWitnessStrict φ := by
  cases φ with
  | bot | top | eq _ _ | le _ _ => exact Bool.noConfusion h
  | neg _ | exB _ _ | allB _ _ => rfl
  | conj _ _ | disj _ _ | impl _ _ | exSharp _ _ | allSharp _ _ =>
      simp [relTrimWitnessFn, relTrimWitnessStrict, h]

/-- Decidable Boolean witness checker `relWitnessCheckFn φ : RelPV1Func (ctx + 1)` returning `1`
iff `RelWitnessSat α ρ φ w` holds, and `0` otherwise. -/
def relWitnessCheckFn : ∀ {ctx : Nat}, RelBussForm ctx → RelPV1Func (ctx + 1)
  | _, .bot => relLift0Fn (relSigma0bFunc .bot)
  | _, .top => relLift0Fn (relSigma0bFunc .top)
  | _, .eq t₁ t₂ => relLift0Fn (relSigma0bFunc (.eq t₁ t₂))
  | _, .le t₁ t₂ => relLift0Fn (relSigma0bFunc (.le t₁ t₂))
  | ctx, .neg ψ =>
      if IsRelSigma0b (.neg ψ) = true then relLift0Fn (relSigma0bFunc (.neg ψ)) else .zero (ctx + 1)
  | _, .conj ψ₁ ψ₂ =>
      if IsRelSigma0b (.conj ψ₁ ψ₂) = true then relLift0Fn (relSigma0bFunc (.conj ψ₁ ψ₂))
      else
        relAndBoolFn
          (.comp (relWitnessCheckFn ψ₁) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
          (.comp (relWitnessCheckFn ψ₂) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .disj ψ₁ ψ₂ =>
      if IsRelSigma0b (.disj ψ₁ ψ₂) = true then relLift0Fn (relSigma0bFunc (.disj ψ₁ ψ₂))
      else
        relOrBoolFn
          (.comp (relWitnessCheckFn ψ₁) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
          (.comp (relWitnessCheckFn ψ₂) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .impl ψ₁ ψ₂ =>
      if IsRelSigma0b (.impl ψ₁ ψ₂) = true then relLift0Fn (relSigma0bFunc (.impl ψ₁ ψ₂))
      else relOrBoolFn (relNotBoolFn (relLift0Fn (relSigma0bFunc ψ₁))) (relWitnessCheckFn ψ₂)
  | _, .exB t ψ =>
      relAndBoolFn
        (.comp .leB (relVec2 (relFstFn (.proj 0)) (relLift0Fn t.toFunc)))
        (.comp (relWitnessCheckFn ψ)
          (Fin.cases (relSndFn (.proj 0))
            (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ))))
  | _, .exSharp t ψ =>
      if IsRelSigma0b (.exSharp t ψ) = true then relLift0Fn (relSigma0bFunc (.exSharp t ψ))
      else
        relAndBoolFn
          (.comp .leB (relVec2 (relFstFn (.proj 0)) (relBitLenFn (relLift0Fn t.toFunc))))
          (.comp (relWitnessCheckFn ψ)
            (Fin.cases (relSndFn (.proj 0))
              (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ))))
  | _, .allSharp t ψ =>
      if IsRelSigma0b (.allSharp t ψ) = true then relLift0Fn (relSigma0bFunc (.allSharp t ψ))
      else
        relAllSharpFn (relLift0Fn t.toFunc)
          (.comp (relWitnessCheckFn ψ)
            (Fin.cases (relSeqGetFn (.proj 1) (.proj 0))
              (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))))
  | ctx, .allB _ _ => .zero (ctx + 1)

/-- Structural witness checker on strictly non-`Σ₀ᵇ(α)` `Σ₁ᵇ(α)` formulas. -/
def relWitnessCheckStrict : ∀ {ctx : Nat}, RelBussForm ctx → RelPV1Func (ctx + 1)
  | _, .conj ψ₁ ψ₂ =>
      relAndBoolFn
        (.comp (relWitnessCheckFn ψ₁) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (relWitnessCheckFn ψ₂) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .disj ψ₁ ψ₂ =>
      relOrBoolFn
        (.comp (relWitnessCheckFn ψ₁) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (relWitnessCheckFn ψ₂) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .impl ψ₁ ψ₂ =>
      relOrBoolFn (relNotBoolFn (relLift0Fn (relSigma0bFunc ψ₁))) (relWitnessCheckFn ψ₂)
  | _, .exB t ψ =>
      relAndBoolFn
        (.comp .leB (relVec2 (relFstFn (.proj 0)) (relLift0Fn t.toFunc)))
        (.comp (relWitnessCheckFn ψ)
          (Fin.cases (relSndFn (.proj 0))
            (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ))))
  | _, .exSharp t ψ =>
      relAndBoolFn
        (.comp .leB (relVec2 (relFstFn (.proj 0)) (relBitLenFn (relLift0Fn t.toFunc))))
        (.comp (relWitnessCheckFn ψ)
          (Fin.cases (relSndFn (.proj 0))
            (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ))))
  | _, .allSharp t ψ =>
      relAllSharpFn (relLift0Fn t.toFunc)
        (.comp (relWitnessCheckFn ψ)
          (Fin.cases (relSeqGetFn (.proj 1) (.proj 0))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))))
  | ctx, _ => .zero (ctx + 1)

private theorem relWitnessCheckFn_pos {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = true) : relWitnessCheckFn φ = relLift0Fn (relSigma0bFunc φ) := by
  cases φ with
  | bot | top | eq _ _ | le _ _ => rfl
  | neg _ | conj _ _ | disj _ _ | impl _ _ | exSharp _ _ | allSharp _ _ =>
      simp only [relWitnessCheckFn, h, ↓reduceIte]
  | exB _ _ | allB _ _ => exact False.elim (Bool.false_ne_true h)

private theorem relWitnessCheckFn_neg {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = false) : relWitnessCheckFn φ = relWitnessCheckStrict φ := by
  cases φ with
  | bot | top | eq _ _ | le _ _ => exact Bool.noConfusion h
  | neg _ | conj _ _ | disj _ _ | impl _ _ | exSharp _ _ | allSharp _ _ =>
      simp [relWitnessCheckFn, relWitnessCheckStrict, h]
  | exB _ _ | allB _ _ => rfl

/-- Correctness and `{0, 1}` range of `relWitnessCheckFn` on all `Σ₁ᵇ(α)` formulas. -/
theorem evalRelPV1_relWitnessCheckFn (α : Oracle) :
    ∀ {ctx : Nat} (ρ : Fin ctx → Nat) {φ : RelBussForm ctx} (w : Nat),
      IsRelSigma1b φ = true →
      evalRelPV1 α (relWitnessCheckFn φ) (consEnv w ρ) ≤ 1 ∧
        (evalRelPV1 α (relWitnessCheckFn φ) (consEnv w ρ) = 1 ↔ RelWitnessSat α ρ φ w)
  | _, ρ, φ, w, hσ => by
      by_cases h0 : IsRelSigma0b φ = true
      · rw [relWitnessCheckFn_pos h0, relWitnessSat_pos α ρ w h0, evalRelPV1_relLift0Fn]
        exact evalRelPV1_relSigma0bFunc α ρ φ h0
      · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
        rw [relWitnessCheckFn_neg h0f, relWitnessSat_neg α ρ w h0f]
        cases φ with
        | bot | top | eq _ _ | le _ _ => exact Bool.noConfusion h0f
        | neg ψ =>
            simp only [IsRelSigma1b] at hσ
            exact False.elim (h0 (by simpa [IsRelSigma0b] using hσ))
        | conj φ₁ φ₂ =>
            have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hσ
            have ih1 := evalRelPV1_relWitnessCheckFn α ρ (fstNat w) h1
            have ih2 := evalRelPV1_relWitnessCheckFn α ρ (sndNat w) h2
            simp only [relWitnessCheckStrict, RelWitnessSatStrict, relAndBoolFn,
              evalRelPV1_relIteFn, evalRelPV1_zero, evalRelPV1_comp_cons_succ,
              evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
            by_cases ha : evalRelPV1 α (relWitnessCheckFn φ₁) (consEnv (fstNat w) ρ) = 0
            · simp only [ha, ↓reduceIte]
              exact ⟨Nat.zero_le 1, ⟨fun h => by omega,
                fun ⟨hw1, _⟩ => by have := ih1.2.mpr hw1; omega⟩⟩
            · have ha1 : evalRelPV1 α (relWitnessCheckFn φ₁) (consEnv (fstNat w) ρ) = 1 := by
                have := ih1.1; omega
              simp only [ha, ↓reduceIte]
              exact ⟨ih2.1, ⟨fun hb => ⟨ih1.2.mp ha1, ih2.2.mp hb⟩,
                fun ⟨_, hw2⟩ => ih2.2.mpr hw2⟩⟩
        | disj φ₁ φ₂ =>
            have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hσ
            have ih1 := evalRelPV1_relWitnessCheckFn α ρ (fstNat w) h1
            have ih2 := evalRelPV1_relWitnessCheckFn α ρ (sndNat w) h2
            simp only [relWitnessCheckStrict, RelWitnessSatStrict, relOrBoolFn,
              evalRelPV1_relIteFn, evalRelPV1_relOneFn, evalRelPV1_comp_cons_succ,
              evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
            by_cases ha : evalRelPV1 α (relWitnessCheckFn φ₁) (consEnv (fstNat w) ρ) = 0
            · simp only [ha, ↓reduceIte]
              refine ⟨ih2.1, ⟨fun hb => Or.inr (ih2.2.mp hb), fun hor => ?_⟩⟩
              rcases hor with hw1 | hw2
              · have := ih1.2.mpr hw1; omega
              · exact ih2.2.mpr hw2
            · have ha1 : evalRelPV1 α (relWitnessCheckFn φ₁) (consEnv (fstNat w) ρ) = 1 := by
                have := ih1.1; omega
              simp only [ha, ↓reduceIte]
              exact ⟨le_rfl, ⟨fun _ => Or.inl (ih1.2.mp ha1), fun _ => trivial⟩⟩
        | impl φ₁ φ₂ =>
            have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hσ
            have ih1 := evalRelPV1_relSigma0bFunc α ρ φ₁ h1
            have ih2 := evalRelPV1_relWitnessCheckFn α ρ w h2
            simp only [relWitnessCheckStrict, RelWitnessSatStrict, relOrBoolFn, relNotBoolFn,
              evalRelPV1_relIteFn, evalRelPV1_relOneFn, evalRelPV1_zero, evalRelPV1_relLift0Fn]
            by_cases hs1 : evalRelPV1 α (relSigma0bFunc φ₁) ρ = 0
            · simp only [hs1, ↓reduceIte, Nat.one_ne_zero]
              exact ⟨le_rfl, ⟨fun _ hsat => by have := ih1.2.mpr hsat; omega, fun _ => trivial⟩⟩
            · have hs1' : evalRelPV1 α (relSigma0bFunc φ₁) ρ = 1 := by have := ih1.1; omega
              simp only [hs1, ↓reduceIte]
              exact ⟨ih2.1, ⟨fun hw2 _ => ih2.2.mp hw2, fun himp => ih2.2.mpr (himp (ih1.2.mp hs1'))⟩⟩
        | exB t ψ =>
            have ih := evalRelPV1_relWitnessCheckFn α (consEnv (fstNat w) ρ) (sndNat w) hσ
            simp only [relWitnessCheckStrict, RelWitnessSatStrict, relAndBoolFn,
              evalRelPV1_relIteFn, evalRelPV1_zero, evalRelPV1_comp, evalRelPV1_leB,
              relVec2, vec2_zero, vec2_one, evalRelPV1_relFstFn,
              evalRelPV1_proj, evalRelPV1_relLift0Fn, evalRelPV1_termToFunc, consEnv_zero]
            rw [← evalRelPV1_comp,
              evalRelPV1_comp_cons2_shift α (relWitnessCheckFn ψ) (relSndFn (.proj 0)) (relFstFn (.proj 0)) w ρ]
            simp only [evalRelPV1_relSndFn, evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero]
            by_cases hle : fstNat w ≤ evalRelTerm α ρ t
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hle),
                ite_eq_right_of_eq_false _ _ (eq_false Nat.one_ne_zero)]
              exact ⟨ih.1, ⟨fun h => ⟨hle, ih.2.mp h⟩, fun ⟨_, hw⟩ => ih.2.mpr hw⟩⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hle),
                ite_eq_left_of_eq_true _ _ (eq_true rfl)]
              exact ⟨Nat.zero_le 1, ⟨fun h => by omega, fun ⟨hle', _⟩ => False.elim (hle hle')⟩⟩
        | exSharp t ψ =>
            have ih := evalRelPV1_relWitnessCheckFn α (consEnv (fstNat w) ρ) (sndNat w) hσ
            simp only [relWitnessCheckStrict, RelWitnessSatStrict, relAndBoolFn,
              evalRelPV1_relIteFn, evalRelPV1_zero, evalRelPV1_comp, evalRelPV1_leB,
              relVec2, vec2_zero, vec2_one, evalRelPV1_relFstFn,
              evalRelPV1_proj, evalRelPV1_relBitLenFn, evalRelPV1_relLift0Fn,
              evalRelPV1_termToFunc, consEnv_zero]
            rw [← evalRelPV1_comp,
              evalRelPV1_comp_cons2_shift α (relWitnessCheckFn ψ) (relSndFn (.proj 0)) (relFstFn (.proj 0)) w ρ]
            simp only [evalRelPV1_relSndFn, evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero]
            by_cases hle : fstNat w ≤ bitLen (evalRelTerm α ρ t)
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hle),
                ite_eq_right_of_eq_false _ _ (eq_false Nat.one_ne_zero)]
              exact ⟨ih.1, ⟨fun h => ⟨hle, ih.2.mp h⟩, fun ⟨_, hw⟩ => ih.2.mpr hw⟩⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hle),
                ite_eq_left_of_eq_true _ _ (eq_true rfl)]
              exact ⟨Nat.zero_le 1, ⟨fun h => by omega, fun ⟨hle', _⟩ => False.elim (hle hle')⟩⟩
        | allSharp t ψ =>
            have hall := evalRelPV1_relAllSharpFn α (relLift0Fn t.toFunc)
              (.comp (relWitnessCheckFn ψ)
                (Fin.cases (relSeqGetFn (.proj 1) (.proj 0))
                  (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))))
              (consEnv w ρ)
            simp only [relWitnessCheckStrict, RelWitnessSatStrict,
              evalRelPV1_relLift0Fn, evalRelPV1_termToFunc] at hall ⊢
            refine ⟨hall.1, hall.2.trans ⟨?_, ?_⟩⟩
            · intro hne y hy
              have ih := evalRelPV1_relWitnessCheckFn α (consEnv y ρ) (seqGetNat w y) hσ
              have hne' := hne y hy
              rw [evalRelPV1_comp_cons2_shift2] at hne'
              simp only [evalRelPV1_relSeqGetFn, evalRelPV1_proj, consEnv_zero, consEnv_one] at hne'
              have hy1 : evalRelPV1 α (relWitnessCheckFn ψ)
                  (consEnv (seqGetNat w y) (consEnv y ρ)) = 1 := by
                have := ih.1; omega
              exact ih.2.mp hy1
            · intro hall' y hy
              have ih := evalRelPV1_relWitnessCheckFn α (consEnv y ρ) (seqGetNat w y) hσ
              rw [evalRelPV1_comp_cons2_shift2]
              simp only [evalRelPV1_relSeqGetFn, evalRelPV1_proj, consEnv_zero, consEnv_one]
              have := ih.2.mpr (hall' y hy)
              omega
        | allB _ _ => simp [IsRelSigma1b] at hσ

private theorem eval_le_bitLen_relPolyBoundFn (α : Oracle) (k : Nat) (p : PolyBound)
    (xs : Fin k → Nat) :
    p.eval (maxBitLen xs) ≤ bitLen (evalRelPV1 α (relPolyBoundFn k p) xs) := by
  have h1 := two_pow_le_evalRelPV1_polyBoundFn α k p xs
  have h2 : evalRelPV1 α (relPolyBoundFn k p) xs <
      2 ^ bitLen (evalRelPV1 α (relPolyBoundFn k p) xs) :=
    bitLen_le_iff_lt_two_pow.mp le_rfl
  rcases Nat.lt_or_ge (bitLen (evalRelPV1 α (relPolyBoundFn k p) xs)) (p.eval (maxBitLen xs)) with
    hlt | hge
  · have hpow : 2 ^ bitLen (evalRelPV1 α (relPolyBoundFn k p) xs) < 2 ^ p.eval (maxBitLen xs) :=
      Nat.pow_lt_pow_right (by omega) hlt
    omega
  · exact hge

private theorem pair_bitLen_bound_helper (a b : Nat) (m : PolyBound) (M : Nat)
    (ha : a ≤ m.eval M) (hb : b ≤ m.eval M) :
    2 * max a b + 1 ≤ (m.add (m.add (PolyBound.const 0))).eval M := by
  have h1 := PolyBound.le_eval_add m (PolyBound.const 0) M
  have h2 := PolyBound.le_eval_add m (m.add (PolyBound.const 0)) M
  rw [PolyBound.eval_const] at h1
  have hmax : max a b ≤ m.eval M := Nat.max_le.mpr ⟨ha, hb⟩
  omega

/-- Combined preservation and uniform `φ`-only bit-length bound of `relTrimWitnessFn`. -/
theorem relTrimWitnessFn_spec (α : Oracle) :
    ∀ {ctx : Nat} (ρ : Fin ctx → Nat) {φ : RelBussForm ctx} (w : Nat),
      IsRelSigma1b φ = true →
      bitLen (evalRelPV1 α (relTrimWitnessFn φ) (consEnv w ρ)) ≤
          (relWitBoundPoly φ).eval (maxBitLen ρ) ∧
        (RelWitnessSat α ρ φ w →
          RelWitnessSat α ρ φ (evalRelPV1 α (relTrimWitnessFn φ) (consEnv w ρ)))
  | ctx, ρ, φ, w, hσ => by
      by_cases h0 : IsRelSigma0b φ = true
      · rw [relTrimWitnessFn_pos h0, relWitBoundPoly_pos h0, relWitnessSat_pos α ρ _ h0,
          relWitnessSat_pos α ρ _ h0]
        simp only [evalRelPV1_zero, bitLen_zero, PolyBound.eval_const]
        exact ⟨Nat.zero_le _, id⟩
      · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
        rw [relTrimWitnessFn_neg h0f, relWitBoundPoly_neg h0f,
          relWitnessSat_neg α ρ _ h0f, relWitnessSat_neg α ρ _ h0f]
        cases φ with
        | bot | top | eq _ _ | le _ _ => exact Bool.noConfusion h0f
        | neg ψ =>
            simp only [IsRelSigma1b] at hσ
            exact False.elim (h0 (by simpa [IsRelSigma0b] using hσ))
        | conj φ₁ φ₂ =>
            have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hσ
            have ih1 := relTrimWitnessFn_spec α ρ (fstNat w) h1
            have ih2 := relTrimWitnessFn_spec α ρ (sndNat w) h2
            simp only [relTrimWitnessStrict, relWitBoundStrict, RelWitnessSatStrict,
              evalRelPV1_relPairFn, evalRelPV1_comp_cons_succ, evalRelPV1_relFstFn,
              evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero, bitLen_pairNat_eq_max,
              fstNat_pairNat, sndNat_pairNat]
            exact ⟨pair_bitLen_bound_helper _ _ _ _
              (Nat.le_trans ih1.1 (PolyBound.le_eval_max_left _ _ _))
              (Nat.le_trans ih2.1 (PolyBound.le_eval_max_right _ _ _)),
              fun ⟨hw1, hw2⟩ => ⟨ih1.2 hw1, ih2.2 hw2⟩⟩
        | disj φ₁ φ₂ =>
            have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hσ
            have ih1 := relTrimWitnessFn_spec α ρ (fstNat w) h1
            have ih2 := relTrimWitnessFn_spec α ρ (sndNat w) h2
            simp only [relTrimWitnessStrict, relWitBoundStrict, RelWitnessSatStrict,
              evalRelPV1_relPairFn, evalRelPV1_comp_cons_succ, evalRelPV1_relFstFn,
              evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero, bitLen_pairNat_eq_max,
              fstNat_pairNat, sndNat_pairNat]
            refine ⟨pair_bitLen_bound_helper _ _ _ _
              (Nat.le_trans ih1.1 (PolyBound.le_eval_max_left _ _ _))
              (Nat.le_trans ih2.1 (PolyBound.le_eval_max_right _ _ _)), fun hor => ?_⟩
            rcases hor with hw1 | hw2
            · exact Or.inl (ih1.2 hw1)
            · exact Or.inr (ih2.2 hw2)
        | impl φ₁ φ₂ =>
            have ⟨_, h2⟩ := Bool.and_eq_true _ _ |>.mp hσ
            have ih2 := relTrimWitnessFn_spec α ρ w h2
            simp only [relTrimWitnessStrict, relWitBoundStrict, RelWitnessSatStrict]
            exact ⟨ih2.1, fun himp hs1 => ih2.2 (himp hs1)⟩
        | exB t ψ =>
            set y := min (fstNat w) (evalRelTerm α ρ t)
            have ih := relTrimWitnessFn_spec α (consEnv y ρ) (sndNat w) hσ
            have heqArg :
                evalRelPV1 α (.comp (relTrimWitnessFn ψ)
                  (Fin.cases (relSndFn (.proj 0))
                    (Fin.cases (relMinFn (relFstFn (.proj 0)) (relLift0Fn t.toFunc))
                      (fun i => .proj i.succ)))) (consEnv w ρ) =
                evalRelPV1 α (relTrimWitnessFn ψ) (consEnv (sndNat w) (consEnv y ρ)) := by
              rw [evalRelPV1_comp_cons2_shift]
              simp only [evalRelPV1_relSndFn, evalRelPV1_relMinFn, evalRelPV1_relFstFn,
                evalRelPV1_proj, consEnv_zero, evalRelPV1_relLift0Fn, evalRelPV1_termToFunc, y]
            simp only [relTrimWitnessStrict, relWitBoundStrict, RelWitnessSatStrict,
              evalRelPV1_relPairFn, evalRelPV1_relMinFn, evalRelPV1_relFstFn, evalRelPV1_proj,
              evalRelPV1_relLift0Fn, evalRelPV1_termToFunc, consEnv_zero, heqArg,
              bitLen_pairNat_eq_max, fstNat_pairNat, sndNat_pairNat]
            have hlt : bitLen y ≤ (relLenPoly t.toFunc).eval (maxBitLen ρ) := by
              have h1 : bitLen y ≤ bitLen (evalRelTerm α ρ t) := bitLen_mono (Nat.min_le_right _ _)
              have h2 : bitLen (evalRelTerm α ρ t) ≤ (relLenPoly t.toFunc).eval (maxBitLen ρ) := by
                rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α t.toFunc ρ
              exact Nat.le_trans h1 h2
            have hmb : maxBitLen (consEnv y ρ) ≤
                ((relLenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
              rw [maxBitLen_consEnv]
              exact Nat.max_le.mpr
                ⟨Nat.le_trans hlt (PolyBound.le_eval_max_left _ _ _),
                 Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                   (PolyBound.le_eval_max_right _ _ _)⟩
            have hp1 : bitLen (evalRelPV1 α (relTrimWitnessFn ψ) (consEnv (sndNat w) (consEnv y ρ))) ≤
                ((relWitBoundPoly ψ).comp ((relLenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ) :=
              Nat.le_trans ih.1 (Nat.le_trans (PolyBound.eval_mono _ hmb)
                (PolyBound.le_eval_comp _ _ _))
            refine ⟨pair_bitLen_bound_helper _ _ _ _
              (Nat.le_trans hlt (PolyBound.le_eval_max_left _ _ _))
              (Nat.le_trans hp1 (PolyBound.le_eval_max_right _ _ _)),
              fun ⟨hle, hw⟩ => ⟨Nat.min_le_right _ _, ?_⟩⟩
            have hy : y = fstNat w := Nat.min_eq_left hle
            exact ih.2 (by rwa [hy])
        | exSharp t ψ =>
            set y := min (fstNat w) (bitLen (evalRelTerm α ρ t))
            have ih := relTrimWitnessFn_spec α (consEnv y ρ) (sndNat w) hσ
            have heqArg :
                evalRelPV1 α (.comp (relTrimWitnessFn ψ)
                  (Fin.cases (relSndFn (.proj 0))
                    (Fin.cases (relMinFn (relFstFn (.proj 0)) (relBitLenFn (relLift0Fn t.toFunc)))
                      (fun i => .proj i.succ)))) (consEnv w ρ) =
                evalRelPV1 α (relTrimWitnessFn ψ) (consEnv (sndNat w) (consEnv y ρ)) := by
              rw [evalRelPV1_comp_cons2_shift]
              simp only [evalRelPV1_relSndFn, evalRelPV1_relMinFn, evalRelPV1_relFstFn,
                evalRelPV1_proj, consEnv_zero, evalRelPV1_relBitLenFn, evalRelPV1_relLift0Fn,
                evalRelPV1_termToFunc, y]
            simp only [relTrimWitnessStrict, relWitBoundStrict, RelWitnessSatStrict,
              evalRelPV1_relPairFn, evalRelPV1_relMinFn, evalRelPV1_relFstFn, evalRelPV1_proj,
              evalRelPV1_relBitLenFn, evalRelPV1_relLift0Fn, evalRelPV1_termToFunc, consEnv_zero,
              heqArg, bitLen_pairNat_eq_max, fstNat_pairNat, sndNat_pairNat]
            have hlt : bitLen y ≤ (relLenPoly t.toFunc).eval (maxBitLen ρ) := by
              have h1 : bitLen y ≤ bitLen (bitLen (evalRelTerm α ρ t)) :=
                bitLen_mono (Nat.min_le_right _ _)
              have h2 : bitLen (bitLen (evalRelTerm α ρ t)) ≤ bitLen (evalRelTerm α ρ t) :=
                bitLen_le_self _
              have h3 : bitLen (evalRelTerm α ρ t) ≤ (relLenPoly t.toFunc).eval (maxBitLen ρ) := by
                rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α t.toFunc ρ
              exact Nat.le_trans h1 (Nat.le_trans h2 h3)
            have hmb : maxBitLen (consEnv y ρ) ≤
                ((relLenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
              rw [maxBitLen_consEnv]
              exact Nat.max_le.mpr
                ⟨Nat.le_trans hlt (PolyBound.le_eval_max_left _ _ _),
                 Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                   (PolyBound.le_eval_max_right _ _ _)⟩
            have hp1 : bitLen (evalRelPV1 α (relTrimWitnessFn ψ) (consEnv (sndNat w) (consEnv y ρ))) ≤
                ((relWitBoundPoly ψ).comp ((relLenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ) :=
              Nat.le_trans ih.1 (Nat.le_trans (PolyBound.eval_mono _ hmb)
                (PolyBound.le_eval_comp _ _ _))
            refine ⟨pair_bitLen_bound_helper _ _ _ _
              (Nat.le_trans hlt (PolyBound.le_eval_max_left _ _ _))
              (Nat.le_trans hp1 (PolyBound.le_eval_max_right _ _ _)),
              fun ⟨hle, hw⟩ => ⟨Nat.min_le_right _ _, ?_⟩⟩
            have hy : y = fstNat w := Nat.min_eq_left hle
            exact ih.2 (by rwa [hy])
        | allSharp t ψ =>
            set L := relLenPoly t.toFunc
            set p₁ := (relWitBoundPoly ψ).comp (L.max PolyBound.id)
            set lenFn := relLift0Fn t.toFunc
            set maskFn := relLift0Fn (relPolyBoundFn ctx p₁)
            set entryFn : RelPV1Func (ctx + 2) :=
              .comp (relTrimWitnessFn ψ)
                (Fin.cases (relSeqGetFn (.proj 1) (.proj 0))
                  (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
            have hseq_bd := bitLen_relBuildSeqFunc_le α lenFn maskFn entryFn (consEnv w ρ)
            dsimp only at hseq_bd
            simp only [lenFn, maskFn, evalRelPV1_relLift0Fn, evalRelPV1_termToFunc] at hseq_bd
            have hB : bitLen (evalRelPV1 α (relPolyBoundFn ctx p₁) ρ) ≤
                (relLenPoly (relPolyBoundFn ctx p₁)).eval (maxBitLen ρ) :=
              relPV1_poly_bitLen α (relPolyBoundFn ctx p₁) ρ
            have hL : bitLen (evalRelTerm α ρ t) ≤ L.eval (maxBitLen ρ) := by
              rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α t.toFunc ρ
            refine ⟨?_, ?_⟩
            · simp only [relTrimWitnessStrict, relWitBoundStrict]
              set Bp := relLenPoly (relPolyBoundFn ctx p₁)
              set B := bitLen (evalRelPV1 α (relPolyBoundFn ctx p₁) ρ)
              set L' := bitLen (evalRelTerm α ρ t)
              set s1 := (Bp.max L).add ((Bp.max L).add (PolyBound.const 0))
              set s2 := (L.add (PolyBound.const 0)).mul Bp
              set mx := s1.max s2
              have hs1 : 2 * max B L' + 1 ≤ s1.eval (maxBitLen ρ) :=
                pair_bitLen_bound_helper B L' (Bp.max L) (maxBitLen ρ)
                  (Nat.le_trans hB (PolyBound.le_eval_max_left _ _ _))
                  (Nat.le_trans hL (PolyBound.le_eval_max_right _ _ _))
              have hs2 : (L' + 1) * B ≤ s2.eval (maxBitLen ρ) := by
                have hL1 : L' + 1 ≤ (L.add (PolyBound.const 0)).eval (maxBitLen ρ) := by
                  have := PolyBound.le_eval_add L (PolyBound.const 0) (maxBitLen ρ)
                  rw [PolyBound.eval_const] at this; omega
                exact Nat.le_trans (Nat.mul_le_mul hL1 hB) (polyBound_le_eval_mul _ _ _)
              have hfin : 2 * max (2 * max B L' + 1) ((L' + 1) * B) + 1 ≤
                  (mx.add (mx.add (PolyBound.const 0))).eval (maxBitLen ρ) :=
                pair_bitLen_bound_helper (2 * max B L' + 1) ((L' + 1) * B) mx (maxBitLen ρ)
                  (Nat.le_trans hs1 (PolyBound.le_eval_max_left _ _ _))
                  (Nat.le_trans hs2 (PolyBound.le_eval_max_right _ _ _))
              exact Nat.le_trans hseq_bd hfin
            · intro hall
              simp only [relTrimWitnessStrict, RelWitnessSatStrict] at hall ⊢
              intro y hy
              have heqE :
                  evalRelPV1 α entryFn (consEnv y (consEnv w ρ)) =
                  evalRelPV1 α (relTrimWitnessFn ψ) (consEnv (seqGetNat w y) (consEnv y ρ)) := by
                simp only [entryFn, evalRelPV1_comp_cons2_shift2, evalRelPV1_relSeqGetFn,
                  evalRelPV1_proj, consEnv_zero, consEnv_one]
              have hfit : bitLen (evalRelPV1 α entryFn (consEnv y (consEnv w ρ))) ≤
                  bitLen (evalRelPV1 α maskFn (consEnv w ρ)) := by
                have ih := relTrimWitnessFn_spec α (consEnv y ρ) (seqGetNat w y) hσ
                rw [heqE]
                have hy_bl : bitLen y ≤ L.eval (maxBitLen ρ) :=
                  Nat.le_trans (bitLen_mono hy) (Nat.le_trans (bitLen_le_self _) hL)
                have hmb : maxBitLen (consEnv y ρ) ≤ (L.max PolyBound.id).eval (maxBitLen ρ) := by
                  rw [maxBitLen_consEnv]
                  exact Nat.max_le.mpr
                    ⟨Nat.le_trans hy_bl (PolyBound.le_eval_max_left _ _ _),
                     Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                       (PolyBound.le_eval_max_right _ _ _)⟩
                have hp1' : bitLen (evalRelPV1 α (relTrimWitnessFn ψ)
                    (consEnv (seqGetNat w y) (consEnv y ρ))) ≤ p₁.eval (maxBitLen ρ) :=
                  Nat.le_trans ih.1 (Nat.le_trans (PolyBound.eval_mono _ hmb)
                    (PolyBound.le_eval_comp _ _ _))
                simpa only [maskFn, evalRelPV1_relLift0Fn] using
                  Nat.le_trans hp1' (eval_le_bitLen_relPolyBoundFn α ctx p₁ ρ)
              have hy' : y ≤ bitLen (evalRelPV1 α lenFn (consEnv w ρ)) := by
                simpa only [lenFn, evalRelPV1_relLift0Fn, evalRelPV1_termToFunc] using hy
              rw [seqGetNat_relBuildSeqFunc α lenFn maskFn entryFn (consEnv w ρ) y hy' hfit, heqE]
              exact (relTrimWitnessFn_spec α (consEnv y ρ) (seqGetNat w y) hσ).2 (hall y hy)
        | allB _ _ => simp [IsRelSigma1b] at hσ

private theorem consEnv_evalRelTerm_liftRelSubst (α : Oracle) {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) (ρ : Fin ctx₂ → Nat) (y : Nat) :
    (fun i : Fin (ctx₁ + 1) => evalRelTerm α (consEnv y ρ) (liftRelSubst σ i)) =
      consEnv y (fun i => evalRelTerm α ρ (σ i)) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => simp [liftRelSubst, evalRelTerm_weaken]

private theorem consEnv_liftRen {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) (y : Nat) :
    (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun i => ρ (r i)) := by
  funext i; cases i using Fin.cases <;> rfl

/-- Renaming invariance of `RelWitnessSat`. -/
theorem relWitnessSat_rename (α : Oracle) :
    ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat)
      (φ : RelBussForm ctx₁) (w : Nat),
      RelWitnessSat α ρ (φ.rename r) w ↔ RelWitnessSat α (fun i => ρ (r i)) φ w
  | _, _, r, ρ, φ, w => by
      by_cases h0 : IsRelSigma0b φ = true
      · have h0r : IsRelSigma0b (φ.rename r) = true := by rw [isRelSigma0b_rename]; exact h0
        rw [relWitnessSat_pos α ρ w h0r, relWitnessSat_pos α _ w h0, relSat_rename]
      · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
        have h0rf : IsRelSigma0b (φ.rename r) = false := by rw [isRelSigma0b_rename]; exact h0f
        rw [relWitnessSat_neg α ρ w h0rf, relWitnessSat_neg α _ w h0f]
        cases φ with
        | bot | top | eq _ _ | le _ _ => exact Bool.noConfusion h0f
        | neg _ | allB _ _ => rfl
        | conj φ₁ φ₂ =>
            exact and_congr (relWitnessSat_rename α r ρ φ₁ (fstNat w))
              (relWitnessSat_rename α r ρ φ₂ (sndNat w))
        | disj φ₁ φ₂ =>
            exact or_congr (relWitnessSat_rename α r ρ φ₁ (fstNat w))
              (relWitnessSat_rename α r ρ φ₂ (sndNat w))
        | impl φ₁ φ₂ =>
            exact imp_congr (relSat_rename α r ρ φ₁) (relWitnessSat_rename α r ρ φ₂ w)
        | exB t ψ =>
            change fstNat w ≤ evalRelTerm α ρ (t.rename r) ∧ _ ↔ _
            rw [evalRelTerm_rename]
            exact and_congr Iff.rfl (by
              have ih := relWitnessSat_rename α (liftRen r) (consEnv (fstNat w) ρ) ψ (sndNat w)
              rwa [consEnv_liftRen] at ih)
        | exSharp t ψ =>
            change fstNat w ≤ bitLen (evalRelTerm α ρ (t.rename r)) ∧ _ ↔ _
            rw [evalRelTerm_rename]
            exact and_congr Iff.rfl (by
              have ih := relWitnessSat_rename α (liftRen r) (consEnv (fstNat w) ρ) ψ (sndNat w)
              rwa [consEnv_liftRen] at ih)
        | allSharp t ψ =>
            change (∀ y ≤ bitLen (evalRelTerm α ρ (t.rename r)), _) ↔ _
            rw [evalRelTerm_rename]
            exact forall_congr' fun y => imp_congr_right fun _ => by
              have ih := relWitnessSat_rename α (liftRen r) (consEnv y ρ) ψ (seqGetNat w y)
              rwa [consEnv_liftRen] at ih

/-- Substitution invariance of `RelWitnessSat`. -/
theorem relWitnessSat_subst (α : Oracle) :
    ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂) (ρ : Fin ctx₂ → Nat)
      (φ : RelBussForm ctx₁) (w : Nat),
      RelWitnessSat α ρ (φ.subst σ) w ↔ RelWitnessSat α (fun i => evalRelTerm α ρ (σ i)) φ w
  | _, _, σ, ρ, φ, w => by
      by_cases h0 : IsRelSigma0b φ = true
      · have h0s : IsRelSigma0b (φ.subst σ) = true := by rw [isRelSigma0b_subst]; exact h0
        rw [relWitnessSat_pos α ρ w h0s, relWitnessSat_pos α _ w h0, relSat_subst]
      · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
        have h0sf : IsRelSigma0b (φ.subst σ) = false := by rw [isRelSigma0b_subst]; exact h0f
        rw [relWitnessSat_neg α ρ w h0sf, relWitnessSat_neg α _ w h0f]
        cases φ with
        | bot | top | eq _ _ | le _ _ => exact Bool.noConfusion h0f
        | neg _ | allB _ _ => rfl
        | conj φ₁ φ₂ =>
            exact and_congr (relWitnessSat_subst α σ ρ φ₁ (fstNat w))
              (relWitnessSat_subst α σ ρ φ₂ (sndNat w))
        | disj φ₁ φ₂ =>
            exact or_congr (relWitnessSat_subst α σ ρ φ₁ (fstNat w))
              (relWitnessSat_subst α σ ρ φ₂ (sndNat w))
        | impl φ₁ φ₂ =>
            exact imp_congr (relSat_subst α σ ρ φ₁) (relWitnessSat_subst α σ ρ φ₂ w)
        | exB t ψ =>
            change fstNat w ≤ evalRelTerm α ρ (t.subst σ) ∧ _ ↔ _
            rw [evalRelTerm_subst]
            exact and_congr Iff.rfl (by
              have ih := relWitnessSat_subst α (liftRelSubst σ) (consEnv (fstNat w) ρ) ψ (sndNat w)
              rwa [consEnv_evalRelTerm_liftRelSubst] at ih)
        | exSharp t ψ =>
            change fstNat w ≤ bitLen (evalRelTerm α ρ (t.subst σ)) ∧ _ ↔ _
            rw [evalRelTerm_subst]
            exact and_congr Iff.rfl (by
              have ih := relWitnessSat_subst α (liftRelSubst σ) (consEnv (fstNat w) ρ) ψ (sndNat w)
              rwa [consEnv_evalRelTerm_liftRelSubst] at ih)
        | allSharp t ψ =>
            change (∀ y ≤ bitLen (evalRelTerm α ρ (t.subst σ)), _) ↔ _
            rw [evalRelTerm_subst]
            exact forall_congr' fun y => imp_congr_right fun _ => by
              have ih := relWitnessSat_subst α (liftRelSubst σ) (consEnv y ρ) ψ (seqGetNat w y)
              rwa [consEnv_evalRelTerm_liftRelSubst] at ih

/-- Single-variable substitution invariance of `RelWitnessSat`. -/
theorem relWitnessSat_substOne (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (s : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (w : Nat) :
    RelWitnessSat α ρ (φ.subst (relSubstOne s)) w ↔
      RelWitnessSat α (consEnv (evalRelTerm α ρ s) ρ) φ w := by
  have heq : (fun i : Fin (ctx + 1) => evalRelTerm α ρ (relSubstOne s i)) =
      consEnv (evalRelTerm α ρ s) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  have h := relWitnessSat_subst α (relSubstOne s) ρ φ w
  rwa [heq] at h

/-- Single-variable in-place substitution invariance of `RelWitnessSat`. -/
theorem relWitnessSat_substZeroInPlace (α : Oracle) {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat)
    (s : RelPV1Term (ctx + 1)) (φ : RelBussForm (ctx + 1)) (w : Nat) :
    RelWitnessSat α (consEnv x ρ) (φ.subst (relSubstZeroInPlace s)) w ↔
      RelWitnessSat α (consEnv (evalRelTerm α (consEnv x ρ) s) ρ) φ w := by
  have heq : (fun i : Fin (ctx + 1) => evalRelTerm α (consEnv x ρ) (relSubstZeroInPlace s i)) =
      consEnv (evalRelTerm α (consEnv x ρ) s) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  have h := relWitnessSat_subst α (relSubstZeroInPlace s) (consEnv x ρ) φ w
  rwa [heq] at h

/-- Weakening invariance of `RelWitnessSat`. -/
theorem relWitnessSat_weaken (α : Oracle) {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    (φ : RelBussForm ctx) (w : Nat) :
    RelWitnessSat α (consEnv y ρ) (weakenRelForm φ) w ↔ RelWitnessSat α ρ φ w := by
  have heq : (fun i : Fin ctx => consEnv y ρ (Fin.succ i)) = ρ := funext fun _ => rfl
  have h := relWitnessSat_rename α Fin.succ (consEnv y ρ) φ w
  rw [heq] at h
  exact h
/-! ### Section 4: Relativized Buss (1986) Witnessing for `S¹₂(α)` -/

/-- Conjunctive witness satisfaction over a `List (RelBussForm ctx)` packed as nested pairs. -/
def RelWitnessAll (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    List (RelBussForm ctx) → Nat → Prop
  | [], _ => True
  | φ :: Γ, w => RelWitnessSat α ρ φ (fstNat w) ∧ RelWitnessAll α ρ Γ (sndNat w)

/-- Disjunctive witness satisfaction over a `List (RelBussForm ctx)` packed as nested pairs. -/
def RelWitnessAny (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    List (RelBussForm ctx) → Nat → Prop
  | [], _ => False
  | φ :: Δ, w => RelWitnessSat α ρ φ (fstNat w) ∨ RelWitnessAny α ρ Δ (sndNat w)

/-- Weakening invariance of `RelWitnessAll` across weakened contexts. -/
theorem relWitnessAll_map_weaken (α : Oracle) {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) :
    ∀ (Γ : List (RelBussForm ctx)) (w : Nat),
      RelWitnessAll α (consEnv y ρ) (Γ.map weakenRelForm) w ↔ RelWitnessAll α ρ Γ w
  | [], _ => Iff.rfl
  | φ :: Γ, w => by
      simp only [List.map_cons, RelWitnessAll, relWitnessSat_weaken]
      exact and_congr Iff.rfl (relWitnessAll_map_weaken α y ρ Γ (sndNat w))

/-- Weakening invariance of `RelWitnessAny` across weakened contexts. -/
theorem relWitnessAny_map_weaken (α : Oracle) {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat) :
    ∀ (Δ : List (RelBussForm ctx)) (w : Nat),
      RelWitnessAny α (consEnv y ρ) (Δ.map weakenRelForm) w ↔ RelWitnessAny α ρ Δ w
  | [], _ => Iff.rfl
  | φ :: Δ, w => by
      simp only [List.map_cons, RelWitnessAny, relWitnessSat_weaken]
      exact or_congr Iff.rfl (relWitnessAny_map_weaken α y ρ Δ (sndNat w))

/-- Polynomial bit-length envelope for trimmed `RelWitnessAny` tuples over `Δ`. -/
def relAnyBoundPoly {ctx : Nat} : List (RelBussForm ctx) → PolyBound
  | [] => PolyBound.const 0
  | φ :: Δ =>
      let m := (relWitBoundPoly φ).max (relAnyBoundPoly Δ)
      m.add (m.add (PolyBound.const 0))

/-- Trim a disjunctive witness tuple for `Δ` so its bit-length is bounded by `relAnyBoundPoly Δ`. -/
def relTrimAnyFn {ctx : Nat} : List (RelBussForm ctx) → RelPV1Func (ctx + 1)
  | [] => .zero (ctx + 1)
  | φ :: Δ =>
      relPairFn
        (.comp (relTrimWitnessFn φ) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (relTrimAnyFn Δ) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))

/-- Decidable Boolean checker for `RelWitnessAny α ρ Δ w` over `Σ₁ᵇ(α)` lists `Δ`. -/
def relCheckAnyFn {ctx : Nat} : List (RelBussForm ctx) → RelPV1Func (ctx + 1)
  | [] => .zero (ctx + 1)
  | φ :: Δ =>
      relOrBoolFn
        (.comp (relWitnessCheckFn φ) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (relCheckAnyFn Δ) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))

/-- Correctness and `{0, 1}` range of `relCheckAnyFn`. -/
theorem evalRelPV1_relCheckAnyFn (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (Δ : List (RelBussForm ctx)) (w : Nat),
      AllRelSigma1b Δ →
      evalRelPV1 α (relCheckAnyFn Δ) (consEnv w ρ) ≤ 1 ∧
        (evalRelPV1 α (relCheckAnyFn Δ) (consEnv w ρ) = 1 ↔ RelWitnessAny α ρ Δ w)
  | [], _, _ => ⟨Nat.zero_le 1, by simp [relCheckAnyFn, RelWitnessAny]⟩
  | φ :: Δ, w, hΔ => by
      have hφ : IsRelSigma1b φ = true := hΔ φ List.mem_cons_self
      have hΔ' : AllRelSigma1b Δ := fun ψ hm => hΔ ψ (.tail _ hm)
      have ih1 := evalRelPV1_relWitnessCheckFn α ρ (fstNat w) hφ
      have ih2 := evalRelPV1_relCheckAnyFn α ρ Δ (sndNat w) hΔ'
      simp only [relCheckAnyFn, RelWitnessAny, relOrBoolFn, evalRelPV1_relIteFn,
        evalRelPV1_relOneFn, evalRelPV1_comp_cons_succ, evalRelPV1_relFstFn, evalRelPV1_relSndFn,
        evalRelPV1_proj, consEnv_zero]
      by_cases ha : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat w) ρ) = 0
      · simp only [ha, ↓reduceIte]
        refine ⟨ih2.1, ⟨fun hb => Or.inr (ih2.2.mp hb), fun hor => ?_⟩⟩
        rcases hor with hw1 | hw2
        · have := ih1.2.mpr hw1; omega
        · exact ih2.2.mpr hw2
      · have ha1 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat w) ρ) = 1 := by
          have := ih1.1; omega
        simp only [ha, ↓reduceIte]
        exact ⟨le_rfl, ⟨fun _ => Or.inl (ih1.2.mp ha1), fun _ => trivial⟩⟩

/-- Combined preservation and uniform `Δ`-only bit-length bound of `relTrimAnyFn`. -/
theorem relTrimAnyFn_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (Δ : List (RelBussForm ctx)) (w : Nat),
      AllRelSigma1b Δ →
      bitLen (evalRelPV1 α (relTrimAnyFn Δ) (consEnv w ρ)) ≤ (relAnyBoundPoly Δ).eval (maxBitLen ρ) ∧
        (RelWitnessAny α ρ Δ w →
          RelWitnessAny α ρ Δ (evalRelPV1 α (relTrimAnyFn Δ) (consEnv w ρ)))
  | [], _, _ => by
      simp only [relTrimAnyFn, relAnyBoundPoly, evalRelPV1_zero, bitLen_zero,
        PolyBound.eval_const, RelWitnessAny]
      exact ⟨Nat.zero_le _, id⟩
  | φ :: Δ, w, hΔ => by
      have hφ : IsRelSigma1b φ = true := hΔ φ List.mem_cons_self
      have hΔ' : AllRelSigma1b Δ := fun ψ hm => hΔ ψ (.tail _ hm)
      have ih1 := relTrimWitnessFn_spec α ρ (fstNat w) hφ
      have ih2 := relTrimAnyFn_spec α ρ Δ (sndNat w) hΔ'
      simp only [relTrimAnyFn, relAnyBoundPoly, evalRelPV1_relPairFn, evalRelPV1_comp_cons_succ,
        evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
        bitLen_pairNat_eq_max, RelWitnessAny, fstNat_pairNat, sndNat_pairNat]
      refine ⟨pair_bitLen_bound_helper _ _ _ _
        (Nat.le_trans ih1.1 (PolyBound.le_eval_max_left _ _ _))
        (Nat.le_trans ih2.1 (PolyBound.le_eval_max_right _ _ _)), fun hor => ?_⟩
      rcases hor with h1 | h2
      · exact Or.inl (ih1.2 h1)
      · exact Or.inr (ih2.2 h2)

/-- Combined bound on `sndNat` of trimmed `RelWitnessAny` output (useful for PIND loops). -/
private theorem relTrimAnyFn_self_le (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (Δ : List (RelBussForm ctx)) (w : Nat) (hΔ : AllRelSigma1b Δ) :
    bitLen (evalRelPV1 α (relTrimAnyFn Δ) (consEnv w ρ)) ≤ (relAnyBoundPoly Δ).eval (maxBitLen ρ) :=
  (relTrimAnyFn_spec α ρ Δ w hΔ).1

/-- Extract witness of `φ ∈ Γ` from a nested pair satisfying `RelWitnessAll α ρ Γ w`. -/
private def relLookupWitness {ctx : Nat} (φ : RelBussForm ctx) :
    ∀ (_Γ : List (RelBussForm ctx)), RelPV1Func (ctx + 1)
  | [] => .zero (ctx + 1)
  | ψ :: Γ =>
      if φ = ψ then relFstFn (.proj 0)
      else .comp (relLookupWitness φ Γ) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ))

private theorem relLookupWitness_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : RelBussForm ctx) :
    ∀ (Γ : List (RelBussForm ctx)) (w : Nat),
      φ ∈ Γ → RelWitnessAll α ρ Γ w →
      RelWitnessSat α ρ φ (evalRelPV1 α (relLookupWitness φ Γ) (consEnv w ρ))
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | ψ :: Γ, w, hmem, hw => by
      simp only [relLookupWitness]
      by_cases heq : φ = ψ
      · subst heq; simp only [↓reduceIte, evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero]
        exact hw.1
      · simp only [heq, ↓reduceIte, evalRelPV1_comp_cons_succ, evalRelPV1_relSndFn,
          evalRelPV1_proj, consEnv_zero]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact False.elim (heq rfl)
        · exact relLookupWitness_spec α ρ φ Γ (sndNat w) hmem' hw.2

/-- Inject witness produced by `vFn : RelPV1Func (ctx + 1)` for formula `φ ∈ Δ` into a
disjunctive tuple for `Δ`. -/
private def relInjectWitness {ctx : Nat} (φ : RelBussForm ctx) (vFn : RelPV1Func (ctx + 1)) :
    ∀ (_Δ : List (RelBussForm ctx)), RelPV1Func (ctx + 1)
  | [] => .zero (ctx + 1)
  | ψ :: Δ =>
      if φ = ψ then relPairFn vFn (.zero (ctx + 1))
      else relPairFn (.zero (ctx + 1)) (relInjectWitness φ vFn Δ)

private theorem relInjectWitness_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : RelBussForm ctx) (vFn : RelPV1Func (ctx + 1)) :
    ∀ (Δ : List (RelBussForm ctx)) (w : Nat),
      φ ∈ Δ → RelWitnessSat α ρ φ (evalRelPV1 α vFn (consEnv w ρ)) →
      RelWitnessAny α ρ Δ (evalRelPV1 α (relInjectWitness φ vFn Δ) (consEnv w ρ))
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | ψ :: Δ, w, hmem, hv => by
      simp only [relInjectWitness]
      by_cases heq : φ = ψ
      · subst heq
        simp only [↓reduceIte, evalRelPV1_relPairFn, RelWitnessAny, fstNat_pairNat]
        exact Or.inl hv
      · simp only [heq, ↓reduceIte, evalRelPV1_relPairFn, RelWitnessAny, sndNat_pairNat]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact False.elim (heq rfl)
        · exact Or.inr (relInjectWitness_spec α ρ φ vFn Δ w hmem' hv)

/-- Pack witnesses for every formula of `Γ₁` from a witness tuple for `Γ₂` whenever `∀ φ ∈ Γ₁, φ ∈ Γ₂`. -/
private def relPermAllFn {ctx : Nat} :
    List (RelBussForm ctx) → List (RelBussForm ctx) → RelPV1Func (ctx + 1)
  | [], _ => .zero (ctx + 1)
  | φ :: Γ₁, Γ₂ => relPairFn (relLookupWitness φ Γ₂) (relPermAllFn Γ₁ Γ₂)

private theorem relPermAllFn_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (Γ₁ Γ₂ : List (RelBussForm ctx)) (w : Nat),
      (∀ φ ∈ Γ₁, φ ∈ Γ₂) → RelWitnessAll α ρ Γ₂ w →
      RelWitnessAll α ρ Γ₁ (evalRelPV1 α (relPermAllFn Γ₁ Γ₂) (consEnv w ρ))
  | [], _, _, _, _ => trivial
  | φ :: Γ₁, Γ₂, w, hsub, hw => by
      simp only [relPermAllFn, evalRelPV1_relPairFn, RelWitnessAll, fstNat_pairNat, sndNat_pairNat]
      exact ⟨relLookupWitness_spec α ρ φ Γ₂ w (hsub φ List.mem_cons_self) hw,
        relPermAllFn_spec α ρ Γ₁ Γ₂ w (fun ψ hm => hsub ψ (.tail _ hm)) hw⟩

/-- Transport a `RelWitnessAny` tuple for `Δ₁` to a `RelWitnessAny` tuple for `Δ₂` whenever
`∀ φ ∈ Δ₁, φ ∈ Δ₂`. -/
private def relPermAnyFn {ctx : Nat} (Δ₁ Δ₂ : List (RelBussForm ctx)) : RelPV1Func (ctx + 1) :=
  match Δ₁ with
  | [] => .zero (ctx + 1)
  | φ :: Δ₁' =>
      relIteFn
        (.comp (relWitnessCheckFn φ) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (relInjectWitness φ (relFstFn (.proj 0)) Δ₂)
        (.comp (relPermAnyFn Δ₁' Δ₂) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))

private theorem relPermAnyFn_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (Δ₁ Δ₂ : List (RelBussForm ctx)) (w : Nat),
      AllRelSigma1b Δ₁ → (∀ φ ∈ Δ₁, φ ∈ Δ₂) → RelWitnessAny α ρ Δ₁ w →
      RelWitnessAny α ρ Δ₂ (evalRelPV1 α (relPermAnyFn Δ₁ Δ₂) (consEnv w ρ))
  | [], _, _, _, _, h => False.elim h
  | φ :: Δ₁, Δ₂, w, hΔ, hsub, hor => by
      have hφ : IsRelSigma1b φ = true := hΔ φ List.mem_cons_self
      have hΔ' : AllRelSigma1b Δ₁ := fun ψ hm => hΔ ψ (.tail _ hm)
      have hchk := evalRelPV1_relWitnessCheckFn α ρ (fstNat w) hφ
      simp only [relPermAnyFn, evalRelPV1_relIteFn, evalRelPV1_comp_cons_succ,
        evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
      by_cases hc : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat w) ρ) = 0
      · simp only [hc, ↓reduceIte]
        rcases hor with hw1 | hw2
        · have := hchk.2.mpr hw1; omega
        · exact relPermAnyFn_spec α ρ Δ₁ Δ₂ (sndNat w) hΔ' (fun ψ hm => hsub ψ (.tail _ hm)) hw2
      · have hc1 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat w) ρ) = 1 := by
          have := hchk.1; omega
        simp only [hc, ↓reduceIte]
        exact relInjectWitness_spec α ρ φ (relFstFn (.proj 0)) Δ₂ w
          (hsub φ List.mem_cons_self) (by simpa using hchk.2.mp hc1)

private theorem relWitnessSat_conj_iff (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ ψ : RelBussForm ctx) (w : Nat) :
    RelWitnessSat α ρ (.conj φ ψ) w ↔
      RelWitnessSat α ρ φ (fstNat w) ∧ RelWitnessSat α ρ ψ (sndNat w) := by
  by_cases h0 : IsRelSigma0b (.conj φ ψ) = true
  · have hφ : IsRelSigma0b φ = true := (Bool.and_eq_true _ _ |>.mp h0).1
    have hψ : IsRelSigma0b ψ = true := (Bool.and_eq_true _ _ |>.mp h0).2
    rw [relWitnessSat_pos α ρ w h0, relWitnessSat_pos α ρ (fstNat w) hφ,
      relWitnessSat_pos α ρ (sndNat w) hψ]
    rfl
  · have h0f : IsRelSigma0b (.conj φ ψ) = false := Bool.eq_false_iff.mpr h0
    rw [relWitnessSat_neg α ρ w h0f]
    simp only [RelWitnessSatStrict]

private theorem relWitnessSat_disj_iff (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ ψ : RelBussForm ctx) (w : Nat) :
    RelWitnessSat α ρ (.disj φ ψ) w ↔
      RelWitnessSat α ρ φ (fstNat w) ∨ RelWitnessSat α ρ ψ (sndNat w) := by
  by_cases h0 : IsRelSigma0b (.disj φ ψ) = true
  · have hφ : IsRelSigma0b φ = true := (Bool.and_eq_true _ _ |>.mp h0).1
    have hψ : IsRelSigma0b ψ = true := (Bool.and_eq_true _ _ |>.mp h0).2
    rw [relWitnessSat_pos α ρ w h0, relWitnessSat_pos α ρ (fstNat w) hφ,
      relWitnessSat_pos α ρ (sndNat w) hψ]
    rfl
  · have h0f : IsRelSigma0b (.disj φ ψ) = false := Bool.eq_false_iff.mpr h0
    rw [relWitnessSat_neg α ρ w h0f]
    simp only [RelWitnessSatStrict]

private theorem relWitnessSat_impl_iff (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ ψ : RelBussForm ctx} (hφ : IsRelSigma0b φ = true) (w : Nat) :
    RelWitnessSat α ρ (.impl φ ψ) w ↔ (RelSat α ρ φ → RelWitnessSat α ρ ψ w) := by
  by_cases hψ : IsRelSigma0b ψ = true
  · have h0 : IsRelSigma0b (.impl φ ψ) = true := Bool.and_eq_true _ _ |>.mpr ⟨hφ, hψ⟩
    rw [relWitnessSat_pos α ρ w h0, relWitnessSat_pos α ρ w hψ]
    rfl
  · have h0f : IsRelSigma0b (.impl φ ψ) = false := by
      simp [IsRelSigma0b, hφ, Bool.eq_false_iff.mpr hψ]
    rw [relWitnessSat_neg α ρ w h0f]
    simp only [RelWitnessSatStrict]

private theorem evalRelTerm_relZeroTerm (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalRelTerm α ρ (relZeroTerm : RelPV1Term ctx) = 0 := rfl

private theorem evalRelTerm_relOneTerm (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalRelTerm α ρ (relOneTerm : RelPV1Term ctx) = 1 := rfl

private theorem evalRelTerm_relHalfTerm (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) :
    evalRelTerm α ρ (relHalfTerm t) = evalRelTerm α ρ t / 2 := rfl

private theorem maxBitLen_consEnv_le_insert {ctx : Nat} (c w : Nat) (ρ : Fin ctx → Nat) :
    maxBitLen (consEnv c ρ) ≤ maxBitLen (consEnv c (consEnv w ρ)) := by
  rw [maxBitLen_consEnv, maxBitLen_consEnv, maxBitLen_consEnv]
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩

private theorem evalLRN_allSharpR_escape (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (Δ : List (RelBussForm ctx)) (hΔ : AllRelSigma1b Δ) (g : Nat → Nat)
    (hg_bd : ∀ y, bitLen (g y) ≤ (relAnyBoundPoly Δ).eval (maxBitLen ρ))
    (bdFn : Nat → Nat)
    (hbd : ∀ cur, 2 ^ ((relAnyBoundPoly Δ).eval (maxBitLen ρ)) ≤ bdFn cur) :
    ∀ c : Nat,
      let stepFn := fun cur prev =>
        if evalRelPV1 α (relCheckAnyFn Δ) (consEnv prev ρ) = 0 then g (bitLen cur) else prev
      let r := evalLRN (g 0) stepFn stepFn bdFn c
      bitLen r ≤ (relAnyBoundPoly Δ).eval (maxBitLen ρ) ∧
        (RelWitnessAny α ρ Δ r ↔ ∃ y ≤ bitLen c, RelWitnessAny α ρ Δ (g y)) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero =>
          simp only [evalLRN, bitLen_zero]
          refine ⟨hg_bd 0, ⟨fun hr => ⟨0, le_rfl, hr⟩, fun ⟨y, hy, hyr⟩ => by
            have : y = 0 := Nat.le_zero.mp hy; subst this; exact hyr⟩⟩
      | succ m =>
          let cur := m + 1
          have hlt : cur / 2 < cur := by omega
          have hih := ih (cur / 2) hlt
          have hbl : bitLen cur = bitLen (cur / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          let stepFn := fun cur prev =>
            if evalRelPV1 α (relCheckAnyFn Δ) (consEnv prev ρ) = 0 then g (bitLen cur) else prev
          dsimp only
          rw [evalLRN]
          have heqStep :
              (if cur % 2 = 0 then stepFn cur (evalLRN (g 0) stepFn stepFn bdFn (cur / 2))
               else stepFn cur (evalLRN (g 0) stepFn stepFn bdFn (cur / 2))) =
              stepFn cur (evalLRN (g 0) stepFn stepFn bdFn (cur / 2)) := by
            split_ifs <;> rfl
          rw [heqStep]
          set prev := evalLRN (g 0) stepFn stepFn bdFn (cur / 2)
          have hchk := evalRelPV1_relCheckAnyFn α ρ Δ prev hΔ
          by_cases hp : evalRelPV1 α (relCheckAnyFn Δ) (consEnv prev ρ) = 0
          · simp only [stepFn, hp, ↓reduceIte]
            have hle_bd : g (bitLen cur) ≤ bdFn (m + 1) :=
              Nat.le_trans
                (Nat.le_of_lt (bitLen_le_iff_lt_two_pow.mp (hg_bd (bitLen cur))))
                (hbd (m + 1))
            have hmin : (g (bitLen cur)).min (bdFn (m + 1)) = g (bitLen cur) :=
              Nat.min_eq_left hle_bd
            rw [hmin]
            refine ⟨hg_bd (bitLen cur), ⟨fun hr => ⟨bitLen cur, le_rfl, hr⟩, ?_⟩⟩
            rintro ⟨y, hy, hyr⟩
            rw [hbl] at hy
            rcases Nat.eq_or_lt_of_le hy with htop | hlt'
            · rwa [hbl, ← htop]
            · have hp_wit : RelWitnessAny α ρ Δ prev := hih.2.mpr ⟨y, Nat.lt_succ_iff.mp hlt', hyr⟩
              have := hchk.2.mpr hp_wit
              omega
          · simp only [stepFn, hp, ↓reduceIte]
            have hp1 : evalRelPV1 α (relCheckAnyFn Δ) (consEnv prev ρ) = 1 := by
              have := hchk.1; omega
            have hle_bd : prev ≤ bdFn (m + 1) :=
              Nat.le_trans (Nat.le_of_lt (bitLen_le_iff_lt_two_pow.mp hih.1)) (hbd (m + 1))
            have hmin : prev.min (bdFn (m + 1)) = prev := Nat.min_eq_left hle_bd
            rw [hmin]
            have hprev_wit : RelWitnessAny α ρ Δ prev := hchk.2.mp hp1
            refine ⟨hih.1, ⟨fun _ => ?_, fun _ => hprev_wit⟩⟩
            rcases hih.2.mp hprev_wit with ⟨y, hy, hyr⟩
            exact ⟨y, by rw [hbl]; omega, hyr⟩

/-- Structural depth of a `RelProof` derivation, invariant under context shifts. -/
def relProofDepth {sys : RelProofSys} {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : RelProof sys ctx Γ Δ) : Nat :=
  match π with
  | .ax _ _ _ _ _ _ _ | .botL _ _ _ | .topR _ _ _ | .basicAx _ _ _ _ | .eqSubst _ _ _ _ => 1
  | .weakenL _ _ _ _ h | .weakenR _ _ _ _ h | .exchangeL _ _ h | .exchangeR _ _ h
  | .contractL _ _ _ h | .contractR _ _ _ h | .negL _ _ _ _ h | .negR _ _ _ _ h
  | .conjL _ _ _ _ h | .disjR _ _ _ _ _ h | .implR _ _ _ _ _ h | .exBL _ _ _ _ _ h
  | .allBR _ _ _ _ _ h | .exSharpL _ _ _ _ _ h | .allSharpR _ _ _ _ _ h =>
      relProofDepth h + 1
  | .conjR _ _ _ _ _ h₁ h₂ | .disjL _ _ _ _ _ h₁ h₂ | .implL _ _ _ _ _ h₁ h₂
  | .cut _ _ _ _ h₁ h₂ | .pind _ _ _ _ _ h₁ h₂ | .ind _ _ _ _ _ h₁ h₂
  | .exBR _ _ _ _ _ _ h₁ h₂ | .exSharpR _ _ _ _ _ _ h₁ h₂ | .allSharpL _ _ _ _ _ _ h₁ h₂ =>
      max (relProofDepth h₁) (relProofDepth h₂) + 1

private theorem relProofDepth_pos :
    ∀ {sys : RelProofSys} {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (π : RelProof sys ctx Γ Δ),
      1 ≤ relProofDepth π :=
  fun {sys} {ctx} {Γ} {Δ} π =>
    @RelProof.rec sys (fun _ _ _ π => 1 ≤ relProofDepth π)
      (fun _ _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ => le_rfl)
      (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      ctx Γ Δ π

private theorem allRelSigma1b_tail {ctx : Nat} {φ : RelBussForm ctx} {Γ : List (RelBussForm ctx)}
    (hΓ : AllRelSigma1b (φ :: Γ)) : AllRelSigma1b Γ :=
  fun ψ hm => hΓ ψ (.tail _ hm)

private theorem allRelSigma1b_perm {ctx : Nat} {Γ₁ Γ₂ : List (RelBussForm ctx)}
    (hp : List.Perm Γ₁ Γ₂) (hΓ₂ : AllRelSigma1b Γ₂) : AllRelSigma1b Γ₁ :=
  fun ψ hm => hΓ₂ ψ (hp.mem_iff.mp hm)

private theorem allRelSigma1b_cons {ctx : Nat} {φ : RelBussForm ctx} {Γ : List (RelBussForm ctx)}
    (hφ : IsRelSigma1b φ = true) (hΓ : AllRelSigma1b Γ) : AllRelSigma1b (φ :: Γ) := by
  intro χ hm
  rcases List.mem_cons.mp hm with rfl | hm'
  · exact hφ
  · exact hΓ χ hm'

private theorem allRelSigma1b_cons2 {ctx : Nat} {φ ψ : RelBussForm ctx}
    {Γ : List (RelBussForm ctx)} (hφ : IsRelSigma1b φ = true) (hψ : IsRelSigma1b ψ = true)
    (hΓ : AllRelSigma1b Γ) : AllRelSigma1b (φ :: ψ :: Γ) :=
  allRelSigma1b_cons hφ (allRelSigma1b_cons hψ hΓ)

private theorem allRelSigma1b_map_weaken {ctx : Nat} {Γ : List (RelBussForm ctx)}
    (hΓ : AllRelSigma1b Γ) : AllRelSigma1b (Γ.map weakenRelForm) := by
  intro χ hm
  rcases List.mem_map.mp hm with ⟨ψ, hψ, rfl⟩
  rw [weakenRelForm, isRelSigma1b_rename]
  exact hΓ ψ hψ

private theorem allRelSigma1b_pind_lhs {ctx : Nat} {φ : RelBussForm (ctx + 1)}
    {Γ : List (RelBussForm ctx)} (hσ : IsRelSigma1b φ = true) (hΓ : AllRelSigma1b Γ) :
    AllRelSigma1b
      ((.le relOneTerm (.var 0)) ::
        (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))) :: Γ.map weakenRelForm) :=
  allRelSigma1b_cons2 rfl (by rw [isRelSigma1b_subst]; exact hσ) (allRelSigma1b_map_weaken hΓ)

private theorem allRelSigma1b_exBL_lhs {ctx : Nat} {b : RelPV1Term (ctx + 1)}
    {φ : RelBussForm (ctx + 1)} {Γ : List (RelBussForm ctx)}
    (hσ : IsRelSigma1b φ = true) (hΓ : AllRelSigma1b Γ) :
    AllRelSigma1b ((.le (.var 0) b) :: φ :: Γ.map weakenRelForm) :=
  allRelSigma1b_cons2 rfl hσ (allRelSigma1b_map_weaken hΓ)

private def extractPindFn {ctx : Nat} (Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) (f0 : RelPV1Func (ctx + 1)) (fstep : RelPV1Func (ctx + 2)) :
    RelPV1Func (ctx + 1) :=
  let baseW : RelPV1Func (ctx + 1) := .comp (relTrimWitnessFn (φ.subst (relSubstOne relZeroTerm)))
    (Fin.cases (relFstFn f0) (fun i => .proj i.succ))
  let baseD : RelPV1Func (ctx + 1) := .comp (relTrimAnyFn Δ) (Fin.cases (relSndFn f0) (fun i => .proj i.succ))
  let baseFn : RelPV1Func (ctx + 1) := relPairFn baseW baseD
  let dPrev : RelPV1Func (ctx + 3) := relSndFn (.proj 1)
  let wPrev : RelPV1Func (ctx + 3) := relFstFn (.proj 1)
  let chkD : RelPV1Func (ctx + 3) := .comp (relCheckAnyFn Δ) (Fin.cases dPrev (fun i => .proj i.succ.succ.succ))
  let stepCall : RelPV1Func (ctx + 3) := .comp fstep
    (Fin.cases (relPairFn (.zero (ctx + 3)) (relPairFn wPrev (.proj 2)))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let trimmedStepW : RelPV1Func (ctx + 3) := .comp (relTrimWitnessFn φ)
    (Fin.cases (relFstFn stepCall) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let trimmedStepD : RelPV1Func (ctx + 3) := .comp (relTrimAnyFn Δ)
    (Fin.cases (relSndFn stepCall) (fun i => .proj i.succ.succ.succ))
  let stepFn : RelPV1Func (ctx + 3) :=
    relIteFn chkD (relPairFn (.zero (ctx + 3)) dPrev) (relPairFn trimmedStepW trimmedStepD)
  let b0 := relWitBoundPoly (φ.subst (relSubstOne relZeroTerm))
  let mAll := b0.max ((relWitBoundPoly φ).max (relAnyBoundPoly Δ))
  let boundFn := relPolyBoundFn (ctx + 2) (mAll.add (mAll.add (PolyBound.const 0)))
  .comp (.lrn baseFn stepFn stepFn boundFn) (Fin.cases (relLift0Fn t.toFunc) .proj)

private def extractAllSharpRFn {ctx : Nat} (Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) (f : RelPV1Func (ctx + 2)) : RelPV1Func (ctx + 1) :=
  let callF : RelPV1Func (ctx + 2) :=
    .comp f (Fin.cases (relPairFn (.zero (ctx + 2)) (.proj 1))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let entrySeq : RelPV1Func (ctx + 2) :=
    .comp (relTrimWitnessFn φ)
      (Fin.cases (relFstFn callF) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let p₁ := (relWitBoundPoly φ).comp ((relLenPoly t.toFunc).max PolyBound.id)
  let wSeq := relBuildSeqFunc (relLift0Fn t.toFunc) (relLift0Fn (relPolyBoundFn ctx p₁)) entrySeq
  let dAt0 : RelPV1Func (ctx + 1) :=
    .comp (relTrimAnyFn Δ)
      (Fin.cases (relSndFn (.comp f (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0))
        (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))))
        (fun i => .proj i.succ))
  let callCur : RelPV1Func (ctx + 3) :=
    .comp f (Fin.cases (relPairFn (.zero (ctx + 3)) (.proj 2))
      (Fin.cases (relBitLenFn (.proj 0)) (fun i => .proj i.succ.succ.succ)))
  let dAtCur : RelPV1Func (ctx + 3) :=
    .comp (relTrimAnyFn Δ) (Fin.cases (relSndFn callCur) (fun i => .proj i.succ.succ.succ))
  let chkPrev : RelPV1Func (ctx + 3) :=
    .comp (relCheckAnyFn Δ) (Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ))
  let dStep : RelPV1Func (ctx + 3) := relIteFn chkPrev (.proj 1) dAtCur
  let dBound := relPolyBoundFn (ctx + 2) (relAnyBoundPoly Δ)
  let dFound : RelPV1Func (ctx + 1) :=
    .comp (.lrn dAt0 dStep dStep dBound) (Fin.cases (relLift0Fn t.toFunc) .proj)
  relPairFn wSeq dFound

/-- Structural fuel-indexed Buss witnessing extractor on `S12AlphaProof ctx Γ Δ`, guaranteeing
100% pure computable structural recursion on `n : Nat` with definitional unfolding. -/
private def s12AlphaWitnessExtractorFuel :
    Nat → ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      S12AlphaProof ctx Γ Δ → AllRelSigma1b Γ → AllRelSigma1b Δ → RelPV1Func (ctx + 1)
  | 0, ctx, _, _, _ => fun _ _ => .zero (ctx + 1)
  | n + 1, ctx, _, _, π =>
      match π with
  | .ax Γ Δ φ _ _ _ _ => fun _ _ => relInjectWitness φ (relLookupWitness φ Γ) Δ
  | .botL _ _ _ => fun _ _ => .zero (ctx + 1)
  | .topR _ _ _ | .basicAx _ _ _ _ => fun _ _ => relPairFn (.zero (ctx + 1)) (.zero (ctx + 1))
  | .weakenL _ _ _ _ h => fun hΓ hΔ =>
      .comp (s12AlphaWitnessExtractorFuel n h (allRelSigma1b_tail hΓ) hΔ)
        (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ))
  | .weakenR _ _ _ _ h => fun hΓ hΔ =>
      relPairFn (.zero (ctx + 1)) (s12AlphaWitnessExtractorFuel n h hΓ (allRelSigma1b_tail hΔ))
  | .exchangeL (Γ := Γ₁) (Γ' := Γ₂) _ hp h => fun hΓ hΔ =>
      .comp (s12AlphaWitnessExtractorFuel n h (allRelSigma1b_perm hp hΓ) hΔ)
        (Fin.cases (relPermAllFn Γ₁ Γ₂) (fun i => .proj i.succ))
  | .exchangeR (Δ := Δ₁) (Δ' := Δ₂) _ hp h => fun hΓ hΔ =>
      .comp (relPermAnyFn Δ₁ Δ₂)
        (Fin.cases (s12AlphaWitnessExtractorFuel n h hΓ (allRelSigma1b_perm hp hΔ))
          (fun i => .proj i.succ))
  | .contractL _ _ φ h => fun hΓ hΔ =>
      let f := s12AlphaWitnessExtractorFuel n h
        (allRelSigma1b_cons (hΓ _ List.mem_cons_self) hΓ) hΔ
      .comp f (Fin.cases (relPairFn (relFstFn (.proj 0)) (.proj 0)) (fun i => .proj i.succ))
  | .contractR _ _ φ h => fun hΓ hΔ =>
      let f := s12AlphaWitnessExtractorFuel n h hΓ
        (allRelSigma1b_cons (hΔ _ List.mem_cons_self) hΔ)
      let v1 := relFstFn f
      let v2 := relFstFn (relSndFn f)
      let c1 := .comp (relWitnessCheckFn φ) (Fin.cases v1 (fun i => .proj i.succ))
      relPairFn (relIteFn c1 v1 v2) (relSndFn (relSndFn f))
  | .negL _ _ φ hσ h => fun hΓ hΔ =>
      let f := s12AlphaWitnessExtractorFuel n h (allRelSigma1b_tail hΓ)
        (allRelSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΔ)
      relSndFn (.comp f (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))
  | .negR _ _ φ hσ h => fun hΓ hΔ =>
      let f := s12AlphaWitnessExtractorFuel n h
        (allRelSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΓ) (allRelSigma1b_tail hΔ)
      relIteFn (relLift0Fn (relSigma0bFunc φ))
        (relPairFn (.zero (ctx + 1)) (.comp f (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0))
          (fun i => .proj i.succ))))
        (relPairFn (.zero (ctx + 1)) (.zero (ctx + 1)))
  | .conjL _ _ φ ψ h => fun hΓ hΔ =>
      let hcp := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
      let f := s12AlphaWitnessExtractorFuel n h
        (allRelSigma1b_cons2 hcp.1 hcp.2 (allRelSigma1b_tail hΓ)) hΔ
      let w0 := relPairFn (relFstFn (relFstFn (.proj 0)))
        (relPairFn (relSndFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
      .comp f (Fin.cases w0 (fun i => .proj i.succ))
  | .conjR _ _ φ ψ _ h₁ h₂ => fun hΓ hΔ =>
      let hcp := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
      let hΔt := allRelSigma1b_tail hΔ
      let f1 := s12AlphaWitnessExtractorFuel n h₁ hΓ (allRelSigma1b_cons hcp.1 hΔt)
      let f2 := s12AlphaWitnessExtractorFuel n h₂ hΓ (allRelSigma1b_cons hcp.2 hΔt)
      let c1 := .comp (relWitnessCheckFn φ) (Fin.cases (relFstFn f1) (fun i => .proj i.succ))
      let c2 := .comp (relWitnessCheckFn ψ) (Fin.cases (relFstFn f2) (fun i => .proj i.succ))
      relIteFn c1
        (relIteFn c2 (relPairFn (relPairFn (relFstFn f1) (relFstFn f2)) (relSndFn f1))
          (relPairFn (.zero _) (relSndFn f2)))
        (relPairFn (.zero _) (relSndFn f1))
  | .disjL _ _ φ ψ _ h₁ h₂ => fun hΓ hΔ =>
      let hdp := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
      let hΓt := allRelSigma1b_tail hΓ
      let f1 := s12AlphaWitnessExtractorFuel n h₁ (allRelSigma1b_cons hdp.1 hΓt) hΔ
      let f2 := s12AlphaWitnessExtractorFuel n h₂ (allRelSigma1b_cons hdp.2 hΓt) hΔ
      let c1 := .comp (relWitnessCheckFn φ)
        (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ))
      relIteFn c1
        (.comp f1 (Fin.cases (relPairFn (relFstFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
          (fun i => .proj i.succ)))
        (.comp f2 (Fin.cases (relPairFn (relSndFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
          (fun i => .proj i.succ)))
  | .disjR _ _ φ ψ _ h => fun hΓ hΔ =>
      let hdp := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
      let f := s12AlphaWitnessExtractorFuel n h hΓ
        (allRelSigma1b_cons2 hdp.1 hdp.2 (allRelSigma1b_tail hΔ))
      relPairFn (relPairFn (relFstFn f) (relFstFn (relSndFn f))) (relSndFn (relSndFn f))
  | .implL _ _ φ ψ hσ h₁ h₂ => fun hΓ hΔ =>
      let hip := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
      let f1 := s12AlphaWitnessExtractorFuel n h₁ (allRelSigma1b_tail hΓ)
        (allRelSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΔ)
      let f2 := s12AlphaWitnessExtractorFuel n h₂
        (allRelSigma1b_cons hip.2 (allRelSigma1b_tail hΓ)) hΔ
      relIteFn (relLift0Fn (relSigma0bFunc φ))
        (.comp f2 (Fin.cases (.proj 0) (fun i => .proj i.succ)))
        (relSndFn (.comp f1 (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ))))
  | .implR _ _ φ ψ hσ h => fun hΓ hΔ =>
      let hip := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
      let f := s12AlphaWitnessExtractorFuel n h
        (allRelSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΓ)
        (allRelSigma1b_cons hip.2 (allRelSigma1b_tail hΔ))
      relIteFn (relLift0Fn (relSigma0bFunc φ))
        (.comp f (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0)) (fun i => .proj i.succ)))
        (relPairFn (.zero (ctx + 1)) (.zero (ctx + 1)))
  | .eqSubst _ _ _ _ => fun _ _ => relPairFn (relFstFn (relSndFn (.proj 0))) (.zero _)
  | .cut _ _ χ hχ h₁ h₂ => fun hΓ hΔ =>
      let f1 := s12AlphaWitnessExtractorFuel n h₁ hΓ (allRelSigma1b_cons hχ hΔ)
      let f2 := s12AlphaWitnessExtractorFuel n h₂ (allRelSigma1b_cons hχ hΓ) hΔ
      let c := .comp (relWitnessCheckFn χ) (Fin.cases (relFstFn f1) (fun i => .proj i.succ))
      relIteFn c
        (.comp f2 (Fin.cases (relPairFn (relFstFn f1) (.proj 0)) (fun i => .proj i.succ)))
        (relSndFn f1)
  | .pind _ Δ φ hσ t h0 hs => fun hΓ hΔ =>
      let hΔbase := allRelSigma1b_tail hΔ
      let hφ0 : IsRelSigma1b (φ.subst (relSubstOne relZeroTerm)) = true := by
        rw [isRelSigma1b_subst]; exact hσ
      let f0 := s12AlphaWitnessExtractorFuel n h0 hΓ (allRelSigma1b_cons hφ0 hΔbase)
      let fstep := s12AlphaWitnessExtractorFuel n hs (allRelSigma1b_pind_lhs hσ hΓ)
        (allRelSigma1b_cons hσ (allRelSigma1b_map_weaken hΔbase))
      extractPindFn Δ t φ f0 fstep
  | .ind _ _ _ hok _ _ _ => fun _ _ => False.elim (by cases hok.1)
  | .exBL _ _ t φ _ h => fun hΓ hΔ =>
      let f := s12AlphaWitnessExtractorFuel n h
        (allRelSigma1b_exBL_lhs (hΓ _ List.mem_cons_self) (allRelSigma1b_tail hΓ))
        (allRelSigma1b_map_weaken hΔ)
      let w0 := relPairFn (.zero _)
        (relPairFn (relSndFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
      .comp f (Fin.cases w0 (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ)))
  | .exBR _ _ t u φ _ h₁ h₂ => fun hΓ hΔ =>
      let hex := hΔ _ List.mem_cons_self
      let hΔt := allRelSigma1b_tail hΔ
      let f1 := s12AlphaWitnessExtractorFuel n h₁ hΓ (allRelSigma1b_cons rfl hΔt)
      let f2 := s12AlphaWitnessExtractorFuel n h₂ hΓ
        (allRelSigma1b_cons (by rw [isRelSigma1b_subst]; exact hex) hΔt)
      relIteFn (relLift0Fn (relSigma0bFunc (.le u t)))
        (relPairFn (relPairFn (relLift0Fn u.toFunc) (relFstFn f2)) (relSndFn f2))
        (relPairFn (.zero _) (relSndFn f1))
  | .allBR _ _ _ _ _ _ => fun _ hΔ => False.elim (Bool.false_ne_true (hΔ _ List.mem_cons_self))
  | .exSharpL _ _ t φ _ h => fun hΓ hΔ =>
      let f := s12AlphaWitnessExtractorFuel n h
        (allRelSigma1b_exBL_lhs (hΓ _ List.mem_cons_self) (allRelSigma1b_tail hΓ))
        (allRelSigma1b_map_weaken hΔ)
      let yChoice :=
        if IsRelSigma0b φ then relLift0Fn (relFindExSharpFn t.toFunc (relSigma0bFunc φ))
        else relFstFn (relFstFn (.proj 0))
      let vChoice :=
        if IsRelSigma0b φ then .zero (ctx + 1) else relSndFn (relFstFn (.proj 0))
      let w0 := relPairFn (.zero (ctx + 1)) (relPairFn vChoice (relSndFn (.proj 0)))
      .comp f (Fin.cases w0 (Fin.cases yChoice (fun i => .proj i.succ)))
  | .exSharpR _ _ t u φ _ h₁ h₂ => fun hΓ hΔ =>
      let hex := hΔ _ List.mem_cons_self
      let hΔt := allRelSigma1b_tail hΔ
      let f1 := s12AlphaWitnessExtractorFuel n h₁ hΓ (allRelSigma1b_cons rfl hΔt)
      let f2 := s12AlphaWitnessExtractorFuel n h₂ hΓ
        (allRelSigma1b_cons (by rw [isRelSigma1b_subst]; exact hex) hΔt)
      relIteFn (relLift0Fn (relSigma0bFunc (.le u (relBitLenTerm t))))
        (relPairFn (relPairFn (relLift0Fn u.toFunc) (relFstFn f2)) (relSndFn f2))
        (relPairFn (.zero _) (relSndFn f1))
  | .allSharpL _ _ t u φ _ h₁ h₂ => fun hΓ hΔ =>
      let hall := hΓ _ List.mem_cons_self
      let hΓt := allRelSigma1b_tail hΓ
      let f1 := s12AlphaWitnessExtractorFuel n h₁ hΓt (allRelSigma1b_cons rfl hΔ)
      let f2 := s12AlphaWitnessExtractorFuel n h₂
        (allRelSigma1b_cons (by rw [isRelSigma1b_subst]; exact hall) hΓt) hΔ
      let vu :=
        if IsRelSigma0b φ then .zero (ctx + 1)
        else relSeqGetFn (relFstFn (.proj 0)) (relLift0Fn u.toFunc)
      relIteFn (relLift0Fn (relSigma0bFunc (.le u (relBitLenTerm t))))
        (.comp f2 (Fin.cases (relPairFn vu (relSndFn (.proj 0))) (fun i => .proj i.succ)))
        (relSndFn (.comp f1 (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ))))
  | .allSharpR _ Δ t φ _ h => fun hΓ hΔ =>
      let hall := hΔ _ List.mem_cons_self
      let hΔbase := allRelSigma1b_tail hΔ
      let f := s12AlphaWitnessExtractorFuel n h
        (allRelSigma1b_cons rfl (allRelSigma1b_map_weaken hΓ))
        (allRelSigma1b_cons hall (allRelSigma1b_map_weaken hΔbase))
      extractAllSharpRFn Δ t φ f

/-- Constructive Buss witnessing extractor on `S12AlphaProof ctx Γ Δ` for `Σ₁ᵇ(α)` sequents. -/
def s12AlphaWitnessExtractor {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : S12AlphaProof ctx Γ Δ) (hΓ : AllRelSigma1b Γ) (hΔ : AllRelSigma1b Δ) :
    RelPV1Func (ctx + 1) :=
  s12AlphaWitnessExtractorFuel (relProofDepth π) π hΓ hΔ

private theorem extractPindFn_sound (α : Oracle) {ctx : Nat} (Δ : List (RelBussForm ctx))
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (hσ : IsRelSigma1b φ = true)
    (hΔbase : AllRelSigma1b Δ)
    (f0 : RelPV1Func (ctx + 1)) (fstep : RelPV1Func (ctx + 2))
    (ρ : Fin ctx → Nat) (wΓ : Nat)
    (hf0 : RelWitnessAny α ρ (φ.subst (relSubstOne relZeroTerm) :: Δ) (evalRelPV1 α f0 (consEnv wΓ ρ)))
    (hfstep : ∀ cur wPrev, 1 ≤ cur →
      RelWitnessSat α (consEnv (cur / 2) ρ) φ wPrev →
      RelWitnessAny α (consEnv cur ρ) (φ :: Δ.map weakenRelForm)
        (evalRelPV1 α fstep (consEnv (pairNat 0 (pairNat wPrev wΓ)) (consEnv cur ρ)))) :
    RelWitnessAny α ρ (φ.subst (relSubstOne t) :: Δ)
      (evalRelPV1 α (extractPindFn Δ t φ f0 fstep) (consEnv wΓ ρ)) := by
  have hφ0 : IsRelSigma1b (φ.subst (relSubstOne relZeroTerm)) = true := by
    rw [isRelSigma1b_subst]; exact hσ
  let baseW : RelPV1Func (ctx + 1) := .comp (relTrimWitnessFn (φ.subst (relSubstOne relZeroTerm)))
    (Fin.cases (relFstFn f0) (fun i => .proj i.succ))
  let baseD : RelPV1Func (ctx + 1) := .comp (relTrimAnyFn Δ) (Fin.cases (relSndFn f0) (fun i => .proj i.succ))
  let baseFn : RelPV1Func (ctx + 1) := relPairFn baseW baseD
  let dPrev : RelPV1Func (ctx + 3) := relSndFn (.proj 1)
  let wPrev : RelPV1Func (ctx + 3) := relFstFn (.proj 1)
  let chkD : RelPV1Func (ctx + 3) := .comp (relCheckAnyFn Δ) (Fin.cases dPrev (fun i => .proj i.succ.succ.succ))
  let stepCall : RelPV1Func (ctx + 3) := .comp fstep
    (Fin.cases (relPairFn (.zero (ctx + 3)) (relPairFn wPrev (.proj 2)))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let trimmedStepW : RelPV1Func (ctx + 3) := .comp (relTrimWitnessFn φ)
    (Fin.cases (relFstFn stepCall) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let trimmedStepD : RelPV1Func (ctx + 3) := .comp (relTrimAnyFn Δ)
    (Fin.cases (relSndFn stepCall) (fun i => .proj i.succ.succ.succ))
  let stepFn : RelPV1Func (ctx + 3) :=
    relIteFn chkD (relPairFn (.zero (ctx + 3)) dPrev) (relPairFn trimmedStepW trimmedStepD)
  let b0 := relWitBoundPoly (φ.subst (relSubstOne relZeroTerm))
  let mAll := b0.max ((relWitBoundPoly φ).max (relAnyBoundPoly Δ))
  let pLrn := mAll.add (mAll.add (PolyBound.const 0))
  let boundFn := relPolyBoundFn (ctx + 2) pLrn
  let baseVal := evalRelPV1 α baseFn (consEnv wΓ ρ)
  let stepSem := fun cur prev => evalRelPV1 α stepFn (consEnv cur (consEnv prev (consEnv wΓ ρ)))
  let bdSem := fun cur => evalRelPV1 α boundFn (consEnv cur (consEnv wΓ ρ))
  have hlrn_spec : ∀ c : Nat,
      let r := evalLRN baseVal stepSem stepSem bdSem c
      bitLen (sndNat r) ≤ (relAnyBoundPoly Δ).eval (maxBitLen ρ) ∧
        (RelWitnessSat α (consEnv c ρ) φ (fstNat r) ∨ RelWitnessAny α ρ Δ (sndNat r)) := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ihc =>
        cases c with
        | zero =>
            simp only [evalLRN]
            have htrimW := relTrimWitnessFn_spec α ρ (fstNat (evalRelPV1 α f0 (consEnv wΓ ρ))) hφ0
            have htrimD := relTrimAnyFn_spec α ρ Δ (sndNat (evalRelPV1 α f0 (consEnv wΓ ρ))) hΔbase
            simp only [baseVal, baseFn, baseW, baseD, evalRelPV1_relPairFn,
              evalRelPV1_comp_cons_succ, evalRelPV1_relFstFn, evalRelPV1_relSndFn,
              fstNat_pairNat, sndNat_pairNat]
            refine ⟨htrimD.1, ?_⟩
            rcases hf0 with hφbase | hΔres
            · have htw := htrimW.2 hφbase
              rw [relWitnessSat_substOne α ρ relZeroTerm φ, evalRelTerm_relZeroTerm] at htw
              exact Or.inl htw
            · exact Or.inr (htrimD.2 hΔres)
        | succ m =>
            let cur := m + 1
            have hih := ihc (cur / 2) (by omega)
            dsimp only
            rw [evalLRN]
            have heqStep :
                (if cur % 2 = 0 then stepSem cur (evalLRN baseVal stepSem stepSem bdSem (cur / 2))
                 else stepSem cur (evalLRN baseVal stepSem stepSem bdSem (cur / 2))) =
                stepSem cur (evalLRN baseVal stepSem stepSem bdSem (cur / 2)) := by
              split_ifs <;> rfl
            rw [heqStep]
            set prev := evalLRN baseVal stepSem stepSem bdSem (cur / 2)
            have hchk := evalRelPV1_relCheckAnyFn α ρ Δ (sndNat prev) hΔbase
            have hmb_rho : maxBitLen ρ ≤ maxBitLen (consEnv cur (consEnv wΓ ρ)) := by
              rw [maxBitLen_consEnv, maxBitLen_consEnv]
              exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            have hmb_cur : maxBitLen (consEnv cur ρ) ≤ maxBitLen (consEnv cur (consEnv wΓ ρ)) :=
              maxBitLen_consEnv_le_insert cur wΓ ρ
            have hpow_bd : ∀ v, bitLen v ≤ pLrn.eval (maxBitLen (consEnv cur (consEnv wΓ ρ))) →
                v ≤ bdSem (m + 1) := fun v hv =>
              Nat.le_trans (Nat.le_of_lt (bitLen_le_iff_lt_two_pow.mp hv))
                (two_pow_le_evalRelPV1_polyBoundFn α (ctx + 2) pLrn (consEnv (m + 1) (consEnv wΓ ρ)))
            have hchk_eq : evalRelPV1 α chkD (consEnv cur (consEnv prev (consEnv wΓ ρ))) =
                evalRelPV1 α (relCheckAnyFn Δ) (consEnv (sndNat prev) ρ) := by
              simp only [chkD, dPrev, evalRelPV1_comp_cons1_shift3, evalRelPV1_relSndFn,
                evalRelPV1_proj, consEnv_one]
            have hstep_eq :
                stepSem cur prev =
                  if evalRelPV1 α (relCheckAnyFn Δ) (consEnv (sndNat prev) ρ) = 0 then
                    pairNat
                      (evalRelPV1 α trimmedStepW (consEnv cur (consEnv prev (consEnv wΓ ρ))))
                      (evalRelPV1 α trimmedStepD (consEnv cur (consEnv prev (consEnv wΓ ρ))))
                  else
                    pairNat 0 (sndNat prev) := by
              have hdprev : evalRelPV1 α dPrev (consEnv cur (consEnv prev (consEnv wΓ ρ))) =
                  sndNat prev := by
                simp only [dPrev, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_one]
              simp only [stepSem, stepFn, evalRelPV1_relIteFn, hchk_eq,
                evalRelPV1_relPairFn, evalRelPV1_zero, hdprev]
            rw [hstep_eq]
            by_cases hc : evalRelPV1 α (relCheckAnyFn Δ) (consEnv (sndNat prev) ρ) = 0
            · simp only [hc, ↓reduceIte]
              have hprev_wit : RelWitnessSat α (consEnv (cur / 2) ρ) φ (fstNat prev) := by
                rcases hih.2 with hsat | hΔprev
                · exact hsat
                · have := hchk.2.mpr hΔprev; omega
              have hcall_eq :
                  evalRelPV1 α stepCall (consEnv cur (consEnv prev (consEnv wΓ ρ))) =
                  evalRelPV1 α fstep (consEnv (pairNat 0 (pairNat (fstNat prev) wΓ)) (consEnv cur ρ)) := by
                simp only [stepCall, wPrev, evalRelPV1_comp_cons2_shift3, evalRelPV1_relPairFn,
                  evalRelPV1_zero, evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero, consEnv_one,
                  consEnv_two]
              have hw_eq :
                  evalRelPV1 α trimmedStepW (consEnv cur (consEnv prev (consEnv wΓ ρ))) =
                  evalRelPV1 α (relTrimWitnessFn φ)
                    (consEnv (fstNat (evalRelPV1 α fstep
                      (consEnv (pairNat 0 (pairNat (fstNat prev) wΓ)) (consEnv cur ρ))))
                      (consEnv cur ρ)) := by
                simp only [trimmedStepW, evalRelPV1_comp_cons2_shift3, evalRelPV1_relFstFn,
                  evalRelPV1_proj, consEnv_zero, hcall_eq]
              have hd_eq :
                  evalRelPV1 α trimmedStepD (consEnv cur (consEnv prev (consEnv wΓ ρ))) =
                  evalRelPV1 α (relTrimAnyFn Δ)
                    (consEnv (sndNat (evalRelPV1 α fstep
                      (consEnv (pairNat 0 (pairNat (fstNat prev) wΓ)) (consEnv cur ρ)))) ρ) := by
                simp only [trimmedStepD, evalRelPV1_comp_cons1_shift3, evalRelPV1_relSndFn, hcall_eq]
              rw [hw_eq, hd_eq]
              have htrimW := relTrimWitnessFn_spec α (consEnv cur ρ)
                (fstNat (evalRelPV1 α fstep
                  (consEnv (pairNat 0 (pairNat (fstNat prev) wΓ)) (consEnv cur ρ)))) hσ
              have htrimD := relTrimAnyFn_spec α ρ Δ
                (sndNat (evalRelPV1 α fstep
                  (consEnv (pairNat 0 (pairNat (fstNat prev) wΓ)) (consEnv cur ρ)))) hΔbase
              have hleW : bitLen (evalRelPV1 α (relTrimWitnessFn φ) _) ≤
                  mAll.eval (maxBitLen (consEnv cur (consEnv wΓ ρ))) :=
                Nat.le_trans htrimW.1 (Nat.le_trans (PolyBound.eval_mono _ hmb_cur)
                  (Nat.le_trans (PolyBound.le_eval_max_left _ _ _)
                    (PolyBound.le_eval_max_right _ _ _)))
              have hleD : bitLen (evalRelPV1 α (relTrimAnyFn Δ) _) ≤
                  mAll.eval (maxBitLen (consEnv cur (consEnv wΓ ρ))) :=
                Nat.le_trans htrimD.1 (Nat.le_trans (PolyBound.eval_mono _ hmb_rho)
                  (Nat.le_trans (PolyBound.le_eval_max_right _ _ _)
                    (PolyBound.le_eval_max_right _ _ _)))
              have hfit :
                  pairNat
                    (evalRelPV1 α (relTrimWitnessFn φ)
                      (consEnv (fstNat (evalRelPV1 α fstep
                        (consEnv (pairNat 0 (pairNat (fstNat prev) wΓ)) (consEnv cur ρ))))
                        (consEnv cur ρ)))
                    (evalRelPV1 α (relTrimAnyFn Δ)
                      (consEnv (sndNat (evalRelPV1 α fstep
                        (consEnv (pairNat 0 (pairNat (fstNat prev) wΓ)) (consEnv cur ρ)))) ρ)) ≤
                  bdSem (m + 1) := by
                apply hpow_bd
                rw [bitLen_pairNat_eq_max]
                exact pair_bitLen_bound_helper _ _ mAll _ hleW hleD
              have hmin : (pairNat _ _).min (bdSem (m + 1)) = pairNat _ _ := Nat.min_eq_left hfit
              rw [hmin, fstNat_pairNat, sndNat_pairNat]
              refine ⟨htrimD.1, ?_⟩
              rcases hfstep cur (fstNat prev) (Nat.succ_pos m) hprev_wit with hφcur | hΔcur
              · exact Or.inl (htrimW.2 hφcur)
              · exact Or.inr (htrimD.2 ((relWitnessAny_map_weaken α cur ρ Δ _).mp hΔcur))
            · have hc1 : evalRelPV1 α (relCheckAnyFn Δ) (consEnv (sndNat prev) ρ) = 1 := by
                have := hchk.1; omega
              simp only [hc, ↓reduceIte]
              have hleD : bitLen (sndNat prev) ≤
                  mAll.eval (maxBitLen (consEnv cur (consEnv wΓ ρ))) :=
                Nat.le_trans hih.1 (Nat.le_trans (PolyBound.eval_mono _ hmb_rho)
                  (Nat.le_trans (PolyBound.le_eval_max_right _ _ _)
                    (PolyBound.le_eval_max_right _ _ _)))
              have hfit : pairNat 0 (sndNat prev) ≤ bdSem (m + 1) := by
                apply hpow_bd
                rw [bitLen_pairNat_eq_max]
                exact pair_bitLen_bound_helper _ _ mAll _
                  (by rw [bitLen_zero]; exact Nat.zero_le _) hleD
              have hmin : (pairNat 0 (sndNat prev)).min (bdSem (m + 1)) = pairNat 0 (sndNat prev) :=
                Nat.min_eq_left hfit
              rw [hmin, sndNat_pairNat]
              exact ⟨hih.1, Or.inr (hchk.2.mp hc1)⟩
  simp only [extractPindFn, evalRelPV1_comp_cons, evalRelPV1_lrn,
    evalRelPV1_relLift0Fn, evalRelPV1_termToFunc, evalRelPV1_proj, tailEnv_consEnv]
  have hfin := (hlrn_spec (evalRelTerm α ρ t)).2
  simp only [RelWitnessAny]
  rw [relWitnessSat_substOne α ρ t φ]
  exact hfin

private theorem extractAllSharpRFn_sound (α : Oracle) {ctx : Nat} (Δ : List (RelBussForm ctx))
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (hσ : IsRelSigma1b φ = true)
    (hΔbase : AllRelSigma1b Δ) (f : RelPV1Func (ctx + 2)) (ρ : Fin ctx → Nat) (wΓ : Nat)
    (hf : ∀ y, y ≤ bitLen (evalRelTerm α ρ t) →
      RelWitnessAny α (consEnv y ρ) (φ :: Δ.map weakenRelForm)
        (evalRelPV1 α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)))) :
    RelWitnessAny α ρ (.allSharp t φ :: Δ)
      (evalRelPV1 α (extractAllSharpRFn Δ t φ f) (consEnv wΓ ρ)) := by
  let callF : RelPV1Func (ctx + 2) :=
    .comp f (Fin.cases (relPairFn (.zero (ctx + 2)) (.proj 1))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let entrySeq : RelPV1Func (ctx + 2) :=
    .comp (relTrimWitnessFn φ)
      (Fin.cases (relFstFn callF) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let p₁ := (relWitBoundPoly φ).comp ((relLenPoly t.toFunc).max PolyBound.id)
  let wSeq := relBuildSeqFunc (relLift0Fn t.toFunc) (relLift0Fn (relPolyBoundFn ctx p₁)) entrySeq
  let dAt0 : RelPV1Func (ctx + 1) :=
    .comp (relTrimAnyFn Δ)
      (Fin.cases (relSndFn (.comp f (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0))
        (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))))
        (fun i => .proj i.succ))
  let callCur : RelPV1Func (ctx + 3) :=
    .comp f (Fin.cases (relPairFn (.zero (ctx + 3)) (.proj 2))
      (Fin.cases (relBitLenFn (.proj 0)) (fun i => .proj i.succ.succ.succ)))
  let dAtCur : RelPV1Func (ctx + 3) :=
    .comp (relTrimAnyFn Δ) (Fin.cases (relSndFn callCur) (fun i => .proj i.succ.succ.succ))
  let chkPrev : RelPV1Func (ctx + 3) :=
    .comp (relCheckAnyFn Δ) (Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ))
  let dStep : RelPV1Func (ctx + 3) := relIteFn chkPrev (.proj 1) dAtCur
  let dBound := relPolyBoundFn (ctx + 2) (relAnyBoundPoly Δ)
  let dFound : RelPV1Func (ctx + 1) :=
    .comp (.lrn dAt0 dStep dStep dBound) (Fin.cases (relLift0Fn t.toFunc) .proj)
  let g : Nat → Nat := fun y =>
    evalRelPV1 α (relTrimAnyFn Δ)
      (consEnv (sndNat (evalRelPV1 α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)))) ρ)
  have hg_bd : ∀ y, bitLen (g y) ≤ (relAnyBoundPoly Δ).eval (maxBitLen ρ) := fun y =>
    relTrimAnyFn_self_le α ρ Δ _ hΔbase
  let bdFn : Nat → Nat := fun cur => evalRelPV1 α dBound (consEnv cur (consEnv wΓ ρ))
  have hbd : ∀ cur, 2 ^ ((relAnyBoundPoly Δ).eval (maxBitLen ρ)) ≤ bdFn cur := by
    intro cur
    have hpow := two_pow_le_evalRelPV1_polyBoundFn α (ctx + 2) (relAnyBoundPoly Δ)
      (consEnv cur (consEnv wΓ ρ))
    have hmb : maxBitLen ρ ≤ maxBitLen (consEnv cur (consEnv wΓ ρ)) := by
      rw [maxBitLen_consEnv, maxBitLen_consEnv]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    exact Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) (PolyBound.eval_mono _ hmb)) hpow
  have hesc := evalLRN_allSharpR_escape α ρ Δ hΔbase g hg_bd bdFn hbd (evalRelTerm α ρ t)
  have hd_eq : evalRelPV1 α dFound (consEnv wΓ ρ) =
      evalLRN (g 0)
        (fun cur prev =>
          if evalRelPV1 α (relCheckAnyFn Δ) (consEnv prev ρ) = 0 then g (bitLen cur) else prev)
        (fun cur prev =>
          if evalRelPV1 α (relCheckAnyFn Δ) (consEnv prev ρ) = 0 then g (bitLen cur) else prev)
        bdFn (evalRelTerm α ρ t) := by
    rw [evalRelPV1_comp_cons, evalRelPV1_lrn]
    simp only [evalRelPV1_relLift0Fn, evalRelPV1_termToFunc, evalRelPV1_proj, tailEnv_consEnv]
    have hd0 : evalRelPV1 α dAt0 (consEnv wΓ ρ) = g 0 := by
      have hcall0 : evalRelPV1 α (RelPV1Func.comp f
          (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0))
            (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ))))
          (consEnv wΓ ρ) = evalRelPV1 α f (consEnv (pairNat 0 wΓ) (consEnv 0 ρ)) := by
        simp only [evalRelPV1_comp_cons2_shift, evalRelPV1_relPairFn, evalRelPV1_zero,
          evalRelPV1_proj, consEnv_zero]
      simp only [dAt0, g, evalRelPV1_comp_cons_succ, evalRelPV1_relSndFn, hcall0]
    have hdstep : ∀ cur prev,
        evalRelPV1 α dStep (consEnv cur (consEnv prev (consEnv wΓ ρ))) =
        if evalRelPV1 α (relCheckAnyFn Δ) (consEnv prev ρ) = 0 then g (bitLen cur) else prev := by
      intro cur prev
      have hchkEq : evalRelPV1 α chkPrev (consEnv cur (consEnv prev (consEnv wΓ ρ))) =
          evalRelPV1 α (relCheckAnyFn Δ) (consEnv prev ρ) := by
        simp only [chkPrev, evalRelPV1_comp_cons1_shift3]; rfl
      have hcurEq : evalRelPV1 α dAtCur (consEnv cur (consEnv prev (consEnv wΓ ρ))) =
          g (bitLen cur) := by
        have hcallc : evalRelPV1 α callCur (consEnv cur (consEnv prev (consEnv wΓ ρ))) =
            evalRelPV1 α f (consEnv (pairNat 0 wΓ) (consEnv (bitLen cur) ρ)) := by
          simp only [callCur, evalRelPV1_comp_cons2_shift3, evalRelPV1_relPairFn,
            evalRelPV1_zero, evalRelPV1_proj, evalRelPV1_relBitLenFn, consEnv_zero, consEnv_two]
        simp only [dAtCur, g, evalRelPV1_comp_cons1_shift3, evalRelPV1_relSndFn, hcallc]
      simp only [dStep, evalRelPV1_relIteFn, evalRelPV1_proj, hchkEq, hcurEq]
      rfl
    simp only [hd0, hdstep, consEnv_zero]; rfl
  simp only [extractAllSharpRFn, evalRelPV1_relPairFn, RelWitnessAny, fstNat_pairNat, sndNat_pairNat]
  by_cases hΔsat : RelWitnessAny α ρ Δ (evalRelPV1 α dFound (consEnv wΓ ρ))
  · exact Or.inr hΔsat
  · refine Or.inl ?_
    have hno : ∀ y ≤ bitLen (evalRelTerm α ρ t), ¬ RelWitnessAny α ρ Δ (g y) := fun y hy hgy =>
      hΔsat (hd_eq ▸ hesc.2.mpr ⟨y, hy, hgy⟩)
    have hall_wit : ∀ y ≤ bitLen (evalRelTerm α ρ t),
        RelWitnessSat α (consEnv y ρ) φ (seqGetNat (evalRelPV1 α wSeq (consEnv wΓ ρ)) y) := by
      intro y hy
      have hL : bitLen (evalRelTerm α ρ t) ≤ (relLenPoly t.toFunc).eval (maxBitLen ρ) := by
        rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α t.toFunc ρ
      have hy_bl : bitLen y ≤ (relLenPoly t.toFunc).eval (maxBitLen ρ) :=
        Nat.le_trans (bitLen_mono hy) (Nat.le_trans (bitLen_le_self _) hL)
      have hmb : maxBitLen (consEnv y ρ) ≤
          ((relLenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
        rw [maxBitLen_consEnv]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans hy_bl (PolyBound.le_eval_max_left _ _ _),
           Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
             (PolyBound.le_eval_max_right _ _ _)⟩
      have heqCall : evalRelPV1 α callF (consEnv y (consEnv wΓ ρ)) =
          evalRelPV1 α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)) := by
        simp only [callF, evalRelPV1_comp_cons2_shift2, evalRelPV1_relPairFn, evalRelPV1_zero,
          evalRelPV1_proj, consEnv_zero, consEnv_one]
      have heqEntry : evalRelPV1 α entrySeq (consEnv y (consEnv wΓ ρ)) =
          evalRelPV1 α (relTrimWitnessFn φ)
            (consEnv (fstNat (evalRelPV1 α f (consEnv (pairNat 0 wΓ) (consEnv y ρ))))
              (consEnv y ρ)) := by
        simp only [entrySeq, evalRelPV1_comp_cons2_shift2, evalRelPV1_relFstFn,
          evalRelPV1_proj, consEnv_zero, heqCall]
      have htrimW := relTrimWitnessFn_spec α (consEnv y ρ)
        (fstNat (evalRelPV1 α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)))) hσ
      have hfit : bitLen (evalRelPV1 α entrySeq (consEnv y (consEnv wΓ ρ))) ≤
          bitLen (evalRelPV1 α (relLift0Fn (relPolyBoundFn ctx p₁)) (consEnv wΓ ρ)) := by
        rw [heqEntry, evalRelPV1_relLift0Fn]
        have hp1 : bitLen (evalRelPV1 α (relTrimWitnessFn φ)
            (consEnv (fstNat (evalRelPV1 α f (consEnv (pairNat 0 wΓ) (consEnv y ρ))))
              (consEnv y ρ))) ≤ p₁.eval (maxBitLen ρ) :=
          Nat.le_trans htrimW.1 (Nat.le_trans (PolyBound.eval_mono _ hmb)
            (PolyBound.le_eval_comp _ _ _))
        exact Nat.le_trans hp1 (eval_le_bitLen_relPolyBoundFn α ctx p₁ ρ)
      have hy' : y ≤ bitLen (evalRelPV1 α (relLift0Fn t.toFunc) (consEnv wΓ ρ)) := by
        simpa only [evalRelPV1_relLift0Fn, evalRelPV1_termToFunc] using hy
      rw [seqGetNat_relBuildSeqFunc α (relLift0Fn t.toFunc)
          (relLift0Fn (relPolyBoundFn ctx p₁)) entrySeq (consEnv wΓ ρ) y hy' hfit,
        heqEntry]
      rcases hf y hy with hφy | hΔy
      · exact htrimW.2 hφy
      · have hΔy' := (relWitnessAny_map_weaken α y ρ Δ _).mp hΔy
        exact False.elim (hno y hy ((relTrimAnyFn_spec α ρ Δ _ hΔbase).2 hΔy'))
    by_cases h0 : IsRelSigma0b φ = true
    · exact (relWitnessSat_pos α ρ _ h0).mpr fun y hy =>
        (relWitnessSat_pos α (consEnv y ρ) _ h0).mp (hall_wit y hy)
    · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
      rw [relWitnessSat_neg α ρ _ h0f]
      exact hall_wit

private theorem s12AlphaWitnessExtractorFuel_sound (α : Oracle) :
    ∀ (n : Nat) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (π : S12AlphaProof ctx Γ Δ),
      relProofDepth π ≤ n →
      ∀ (hΓ : AllRelSigma1b Γ) (hΔ : AllRelSigma1b Δ) (ρ : Fin ctx → Nat) (wΓ : Nat),
        RelWitnessAll α ρ Γ wΓ →
        RelWitnessAny α ρ Δ
          (evalRelPV1 α (s12AlphaWitnessExtractorFuel n π hΓ hΔ) (consEnv wΓ ρ))
  | 0, _, _, _, π, hle => False.elim (by have := relProofDepth_pos π; omega)
  | n + 1, ctx, _, _, π, hle =>
      match π with
  | .ax Γ Δ φ _ _ hΓmem hΔmem => fun _ _ ρ wΓ hwΓ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      exact relInjectWitness_spec α ρ φ (relLookupWitness φ Γ) Δ wΓ hΔmem
        (relLookupWitness_spec α ρ φ Γ wΓ hΓmem hwΓ)
  | .botL _ _ _ => fun _ _ ρ wΓ hwΓ => by
      have hbot : RelWitnessSat α ρ .bot (fstNat wΓ) := hwΓ.1
      rw [relWitnessSat_pos α ρ _ rfl] at hbot
      exact False.elim hbot
  | .topR _ _ _ => fun _ _ ρ wΓ _ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relPairFn, evalRelPV1_zero, RelWitnessAny, fstNat_pairNat]
      exact Or.inl ((relWitnessSat_pos α ρ 0 rfl).mpr trivial)
  | .basicAx _ _ hb _ => fun _ _ ρ wΓ _ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relPairFn, evalRelPV1_zero, RelWitnessAny, fstNat_pairNat]
      exact Or.inl ((relWitnessSat_pos α ρ 0 (relBasicAx_isRelSigma0b hb)).mpr
        ((relEvalSigma0b_iff_relSat α ρ (relBasicAx_isRelSigma0b hb)).mp (relBasicAx_sound α ρ hb)))
  | .weakenL _ _ _ _ h => fun hΓ hΔ ρ wΓ hwΓ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      simpa only [evalRelPV1_comp_cons_succ, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
        using s12AlphaWitnessExtractorFuel_sound α n h
          (Nat.le_of_succ_le_succ hle) (allRelSigma1b_tail hΓ) hΔ
          ρ (sndNat wΓ) hwΓ.2
  | .weakenR _ _ _ _ h => fun hΓ hΔ ρ wΓ hwΓ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relPairFn, evalRelPV1_zero, RelWitnessAny, sndNat_pairNat]
      exact Or.inr (s12AlphaWitnessExtractorFuel_sound α n h
        (Nat.le_of_succ_le_succ hle) hΓ (allRelSigma1b_tail hΔ) ρ wΓ hwΓ)
  | .exchangeL (Γ := Γ₁) (Γ' := Γ₂) _ hp h => fun hΓ hΔ ρ wΓ hwΓ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      rw [evalRelPV1_comp_cons_succ]
      exact s12AlphaWitnessExtractorFuel_sound α n h
        (Nat.le_of_succ_le_succ hle) (allRelSigma1b_perm hp hΓ) hΔ
        ρ _ (relPermAllFn_spec α ρ Γ₁ Γ₂ wΓ (fun ψ hm => hp.mem_iff.mp hm) hwΓ)
  | .exchangeR (Δ := Δ₁) (Δ' := Δ₂) _ hp h => fun hΓ hΔ ρ wΓ hwΓ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      rw [evalRelPV1_comp_cons_succ]
      let hΔ1 := allRelSigma1b_perm hp hΔ
      exact relPermAnyFn_spec α ρ Δ₁ Δ₂ _ hΔ1 (fun ψ hm => hp.mem_iff.mp hm)
        (s12AlphaWitnessExtractorFuel_sound α n h
          (Nat.le_of_succ_le_succ hle) hΓ hΔ1 ρ wΓ hwΓ)
  | .contractL _ _ φ h => fun hΓ hΔ ρ wΓ hwΓ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_comp_cons_succ, evalRelPV1_relPairFn, evalRelPV1_relFstFn,
        evalRelPV1_proj, consEnv_zero]
      exact s12AlphaWitnessExtractorFuel_sound α n h (Nat.le_of_succ_le_succ hle)
        (allRelSigma1b_cons (hΓ _ List.mem_cons_self) hΓ) hΔ ρ (pairNat (fstNat wΓ) wΓ)
        ⟨by rw [fstNat_pairNat]; exact hwΓ.1, by rw [sndNat_pairNat]; exact hwΓ⟩
  | .contractR _ _ φ h => fun hΓ hΔ ρ wΓ hwΓ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      have hφ : IsRelSigma1b φ = true := hΔ _ List.mem_cons_self
      let hΔ' := allRelSigma1b_cons hφ hΔ
      set f := s12AlphaWitnessExtractorFuel n h hΓ hΔ'
      have hres := s12AlphaWitnessExtractorFuel_sound α n h
        (Nat.le_of_succ_le_succ hle) hΓ hΔ' ρ wΓ hwΓ
      have hchk := evalRelPV1_relWitnessCheckFn α ρ (fstNat (evalRelPV1 α f (consEnv wΓ ρ))) hφ
      simp only [evalRelPV1_relPairFn, evalRelPV1_relIteFn, evalRelPV1_comp_cons_succ,
        fstNat_pairNat, sndNat_pairNat, evalRelPV1_relFstFn, evalRelPV1_relSndFn, RelWitnessAny]
      simp only [RelWitnessAny] at hres
      by_cases hc : evalRelPV1 α (relWitnessCheckFn φ)
          (consEnv (fstNat (evalRelPV1 α f (consEnv wΓ ρ))) ρ) = 0
      · simp only [hc, ↓reduceIte]
        rcases hres with h1 | h2 | h3
        · have := hchk.2.mpr h1; omega
        · exact Or.inl h2
        · exact Or.inr h3
      · have hc1 : evalRelPV1 α (relWitnessCheckFn φ)
            (consEnv (fstNat (evalRelPV1 α f (consEnv wΓ ρ))) ρ) = 1 := by
          have := hchk.1; omega
        simp only [hc, ↓reduceIte]
        exact Or.inl (hchk.2.mp hc1)
  | .negL _ _ φ hσ h => fun hΓ hΔ ρ wΓ hwΓ => by
      have hneg : RelSat α ρ (.neg φ) :=
        (relWitnessSat_pos α ρ (φ := .neg φ) (fstNat wΓ) hσ).mp hwΓ.1
      have hres := s12AlphaWitnessExtractorFuel_sound α n h
        (Nat.le_of_succ_le_succ hle) (allRelSigma1b_tail hΓ)
        (allRelSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΔ) ρ (sndNat wΓ) hwΓ.2
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relSndFn, evalRelPV1_comp_cons_succ, evalRelPV1_proj, consEnv_zero]
      rcases hres with hφ | hΔres
      · rw [relWitnessSat_pos α ρ _ hσ] at hφ
        exact False.elim (hneg hφ)
      · exact hΔres
  | .negR _ _ φ hσ h => fun hΓ hΔ ρ wΓ hwΓ => by
      have hev := evalRelPV1_relSigma0bFunc α ρ φ hσ
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relIteFn, evalRelPV1_relLift0Fn]
      by_cases hc : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
      · simp only [hc, ↓reduceIte, evalRelPV1_relPairFn, evalRelPV1_zero, RelWitnessAny, fstNat_pairNat]
        refine Or.inl ((relWitnessSat_pos α ρ (φ := .neg φ) 0 hσ).mpr ?_)
        intro hsat; have := hev.2.mpr hsat; omega
      · have hc1 : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by have := hev.1; omega
        simp only [hc, ↓reduceIte, evalRelPV1_relPairFn, evalRelPV1_zero,
          evalRelPV1_comp_cons_succ, evalRelPV1_proj, consEnv_zero, RelWitnessAny, sndNat_pairNat,
          fstNat_pairNat]
        exact Or.inr (s12AlphaWitnessExtractorFuel_sound α n h
          (Nat.le_of_succ_le_succ hle)
          (allRelSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΓ) (allRelSigma1b_tail hΔ)
          ρ (pairNat 0 wΓ)
          ⟨by rw [fstNat_pairNat]; exact (relWitnessSat_pos α ρ 0 hσ).mpr (hev.2.mp hc1),
           by rw [sndNat_pairNat]; exact hwΓ⟩)
  | .conjL _ _ φ ψ h => fun hΓ hΔ ρ wΓ hwΓ => by
      have hcp := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
      have hhw := (relWitnessSat_conj_iff α ρ φ ψ (fstNat wΓ)).mp hwΓ.1
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_comp_cons_succ, evalRelPV1_relPairFn, evalRelPV1_relFstFn,
        evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
      exact s12AlphaWitnessExtractorFuel_sound α n h
        (Nat.le_of_succ_le_succ hle)
        (allRelSigma1b_cons2 hcp.1 hcp.2 (allRelSigma1b_tail hΓ)) hΔ ρ
        (pairNat (fstNat (fstNat wΓ)) (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)))
        ⟨by rw [fstNat_pairNat]; exact hhw.1,
         ⟨by rw [sndNat_pairNat, fstNat_pairNat]; exact hhw.2,
          by rw [sndNat_pairNat, sndNat_pairNat]; exact hwΓ.2⟩⟩
  | .conjR _ _ φ ψ _ h₁ h₂ => fun hΓ hΔ ρ wΓ hwΓ => by
      have hcp := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
      let hΔt := allRelSigma1b_tail hΔ
      let hΔ1 := allRelSigma1b_cons hcp.1 hΔt
      let hΔ2 := allRelSigma1b_cons hcp.2 hΔt
      dsimp only [s12AlphaWitnessExtractorFuel]
      set f1 := s12AlphaWitnessExtractorFuel n h₁ hΓ hΔ1
      set f2 := s12AlphaWitnessExtractorFuel n h₂ hΓ hΔ2
      have hc1 := evalRelPV1_relWitnessCheckFn α ρ (fstNat (evalRelPV1 α f1 (consEnv wΓ ρ))) hcp.1
      have hc2 := evalRelPV1_relWitnessCheckFn α ρ (fstNat (evalRelPV1 α f2 (consEnv wΓ ρ))) hcp.2
      have hr1 := s12AlphaWitnessExtractorFuel_sound α n h₁
        (le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) hΓ hΔ1 ρ wΓ hwΓ
      have hr2 := s12AlphaWitnessExtractorFuel_sound α n h₂
        (le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) hΓ hΔ2 ρ wΓ hwΓ
      simp only [evalRelPV1_relIteFn, evalRelPV1_comp_cons_succ, evalRelPV1_relFstFn]
      by_cases h1c : evalRelPV1 α (relWitnessCheckFn φ)
          (consEnv (fstNat (evalRelPV1 α f1 (consEnv wΓ ρ))) ρ) = 0
      · simp only [h1c, ↓reduceIte, evalRelPV1_relPairFn, evalRelPV1_relSndFn, RelWitnessAny, sndNat_pairNat]
        rcases hr1 with hφ | hΔres
        · have := hc1.2.mpr hφ; omega
        · exact Or.inr hΔres
      · have h1c' : evalRelPV1 α (relWitnessCheckFn φ)
            (consEnv (fstNat (evalRelPV1 α f1 (consEnv wΓ ρ))) ρ) = 1 := by
          have := hc1.1; omega
        simp only [h1c, ↓reduceIte]
        by_cases h2c : evalRelPV1 α (relWitnessCheckFn ψ)
            (consEnv (fstNat (evalRelPV1 α f2 (consEnv wΓ ρ))) ρ) = 0
        · simp only [h2c, ↓reduceIte, evalRelPV1_relPairFn, evalRelPV1_relSndFn, RelWitnessAny, sndNat_pairNat]
          rcases hr2 with hψ | hΔres
          · have := hc2.2.mpr hψ; omega
          · exact Or.inr hΔres
        · have h2c' : evalRelPV1 α (relWitnessCheckFn ψ)
              (consEnv (fstNat (evalRelPV1 α f2 (consEnv wΓ ρ))) ρ) = 1 := by
            have := hc2.1; omega
          simp only [h2c, ↓reduceIte, evalRelPV1_relPairFn, evalRelPV1_relFstFn, RelWitnessAny,
            fstNat_pairNat, sndNat_pairNat, relWitnessSat_conj_iff]
          exact Or.inl ⟨hc1.2.mp h1c', hc2.2.mp h2c'⟩
  | .disjL _ _ φ ψ _ h₁ h₂ => fun hΓ hΔ ρ wΓ hwΓ => by
      have hdp := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
      let hΓt := allRelSigma1b_tail hΓ
      have hhw := (relWitnessSat_disj_iff α ρ φ ψ (fstNat wΓ)).mp hwΓ.1
      have hchk := evalRelPV1_relWitnessCheckFn α ρ (fstNat (fstNat wΓ)) hdp.1
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relIteFn, evalRelPV1_comp_cons_succ, evalRelPV1_relPairFn,
        evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
      by_cases hc : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat (fstNat wΓ)) ρ) = 0
      · simp only [hc, ↓reduceIte]
        rcases hhw with hφ | hψ
        · have := hchk.2.mpr hφ; omega
        · exact s12AlphaWitnessExtractorFuel_sound α n h₂
            (le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) (allRelSigma1b_cons hdp.2 hΓt) hΔ ρ
            (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ))
            ⟨by rw [fstNat_pairNat]; exact hψ, by rw [sndNat_pairNat]; exact hwΓ.2⟩
      · have hc1 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat (fstNat wΓ)) ρ) = 1 := by
          have := hchk.1; omega
        simp only [hc, ↓reduceIte]
        exact s12AlphaWitnessExtractorFuel_sound α n h₁
          (le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) (allRelSigma1b_cons hdp.1 hΓt) hΔ ρ
          (pairNat (fstNat (fstNat wΓ)) (sndNat wΓ))
          ⟨by rw [fstNat_pairNat]; exact hchk.2.mp hc1, by rw [sndNat_pairNat]; exact hwΓ.2⟩
  | .disjR _ _ φ ψ _ h => fun hΓ hΔ ρ wΓ hwΓ => by
      have hdp := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
      have hres := s12AlphaWitnessExtractorFuel_sound α n h
        (Nat.le_of_succ_le_succ hle) hΓ
        (allRelSigma1b_cons2 hdp.1 hdp.2 (allRelSigma1b_tail hΔ)) ρ wΓ hwΓ
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relPairFn, evalRelPV1_relFstFn, evalRelPV1_relSndFn, RelWitnessAny,
        fstNat_pairNat, sndNat_pairNat, relWitnessSat_disj_iff]
      simp only [RelWitnessAny] at hres
      rcases hres with hφ | hψ | hΔres
      · exact Or.inl (Or.inl hφ)
      · exact Or.inl (Or.inr hψ)
      · exact Or.inr hΔres
  | .implL _ _ φ ψ hσ h₁ h₂ => fun hΓ hΔ ρ wΓ hwΓ => by
      have hip := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
      have hev := evalRelPV1_relSigma0bFunc α ρ φ hσ
      have himp : RelSat α ρ φ → RelWitnessSat α ρ ψ (fstNat wΓ) :=
        (relWitnessSat_impl_iff α ρ hσ (fstNat wΓ)).mp hwΓ.1
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relIteFn, evalRelPV1_relLift0Fn, evalRelPV1_relSndFn,
        evalRelPV1_comp_cons_succ, evalRelPV1_proj, consEnv_zero]
      by_cases hc : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
      · simp only [hc, ↓reduceIte]
        rcases s12AlphaWitnessExtractorFuel_sound α n h₁
            (le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) (allRelSigma1b_tail hΓ)
            (allRelSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΔ)
            ρ (sndNat wΓ) hwΓ.2 with hφ | hΔres
        · rw [relWitnessSat_pos α ρ _ hσ] at hφ
          have := hev.2.mpr hφ; omega
        · exact hΔres
      · have hc1 : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by have := hev.1; omega
        simp only [hc, ↓reduceIte]
        exact s12AlphaWitnessExtractorFuel_sound α n h₂
          (le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle))
          (allRelSigma1b_cons hip.2 (allRelSigma1b_tail hΓ)) hΔ ρ wΓ ⟨himp (hev.2.mp hc1), hwΓ.2⟩
  | .implR _ _ φ ψ hσ h => fun hΓ hΔ ρ wΓ hwΓ => by
      have hip := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
      have hev := evalRelPV1_relSigma0bFunc α ρ φ hσ
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relIteFn, evalRelPV1_relLift0Fn, evalRelPV1_comp_cons_succ,
        evalRelPV1_relPairFn, evalRelPV1_zero, evalRelPV1_proj, consEnv_zero, RelWitnessAny,
        relWitnessSat_impl_iff _ _ hσ]
      by_cases hc : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
      · simp only [hc, ↓reduceIte, fstNat_pairNat]
        refine Or.inl fun hsat => ?_
        have := hev.2.mpr hsat; omega
      · have hc1 : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by have := hev.1; omega
        simp only [hc, ↓reduceIte]
        rcases s12AlphaWitnessExtractorFuel_sound α n h
            (Nat.le_of_succ_le_succ hle)
            (allRelSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΓ)
            (allRelSigma1b_cons hip.2 (allRelSigma1b_tail hΔ)) ρ (pairNat 0 wΓ)
            ⟨by rw [fstNat_pairNat]; exact (relWitnessSat_pos α ρ 0 hσ).mpr (hev.2.mp hc1),
             by rw [sndNat_pairNat]; exact hwΓ⟩ with hψ | hΔres
        · exact Or.inl (fun _ => hψ)
        · exact Or.inr hΔres
  | .eqSubst t₁ t₂ φ _ => fun _ _ ρ wΓ hwΓ => by
      have heq : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ :=
        (relWitnessSat_pos α ρ (fstNat wΓ) rfl).mp hwΓ.1
      have hφ : RelWitnessSat α ρ (φ.subst (relSubstOne t₁)) (fstNat (sndNat wΓ)) := hwΓ.2.1
      rw [relWitnessSat_substOne α ρ t₁ φ (fstNat (sndNat wΓ)), heq,
        ← relWitnessSat_substOne α ρ t₂ φ (fstNat (sndNat wΓ))] at hφ
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relPairFn, evalRelPV1_relFstFn, evalRelPV1_relSndFn,
        evalRelPV1_proj, consEnv_zero, RelWitnessAny, fstNat_pairNat]
      exact Or.inl hφ
  | .cut _ _ χ hχ h₁ h₂ => fun hΓ hΔ ρ wΓ hwΓ => by
      let hΔ1 := allRelSigma1b_cons hχ hΔ
      let hΓ2 := allRelSigma1b_cons hχ hΓ
      dsimp only [s12AlphaWitnessExtractorFuel]
      set f1 := s12AlphaWitnessExtractorFuel n h₁ hΓ hΔ1
      have hchk := evalRelPV1_relWitnessCheckFn α ρ (fstNat (evalRelPV1 α f1 (consEnv wΓ ρ))) hχ
      simp only [evalRelPV1_relIteFn, evalRelPV1_comp_cons_succ, evalRelPV1_relPairFn,
        evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
      by_cases hc : evalRelPV1 α (relWitnessCheckFn χ)
          (consEnv (fstNat (evalRelPV1 α f1 (consEnv wΓ ρ))) ρ) = 0
      · simp only [hc, ↓reduceIte]
        rcases s12AlphaWitnessExtractorFuel_sound α n h₁
            (le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) hΓ hΔ1 ρ wΓ hwΓ with hcut | hΔres
        · have := hchk.2.mpr hcut; omega
        · exact hΔres
      · have hc1 : evalRelPV1 α (relWitnessCheckFn χ)
            (consEnv (fstNat (evalRelPV1 α f1 (consEnv wΓ ρ))) ρ) = 1 := by
          have := hchk.1; omega
        simp only [hc, ↓reduceIte]
        exact s12AlphaWitnessExtractorFuel_sound α n h₂
          (le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) hΓ2 hΔ ρ
          (pairNat (fstNat (evalRelPV1 α f1 (consEnv wΓ ρ))) wΓ)
          ⟨by rw [fstNat_pairNat]; exact hchk.2.mp hc1, by rw [sndNat_pairNat]; exact hwΓ⟩
  | .pind _ Δ φ hσ t h0 hs => fun hΓ hΔ ρ wΓ hwΓ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      have hΔbase := allRelSigma1b_tail hΔ
      have hφ0 : IsRelSigma1b (φ.subst (relSubstOne relZeroTerm)) = true := by
        rw [isRelSigma1b_subst]; exact hσ
      refine extractPindFn_sound α Δ t φ hσ hΔbase _ _ ρ wΓ
        (s12AlphaWitnessExtractorFuel_sound α n h0 (le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle))
          hΓ (allRelSigma1b_cons hφ0 hΔbase) ρ wΓ hwΓ)
        (fun cur wPrev hcur hprev => s12AlphaWitnessExtractorFuel_sound α n hs
          (le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle))
          (allRelSigma1b_pind_lhs hσ hΓ) (allRelSigma1b_cons hσ (allRelSigma1b_map_weaken hΔbase))
          (consEnv cur ρ) (pairNat 0 (pairNat wPrev wΓ))
          ⟨by rw [fstNat_pairNat]
              exact (relWitnessSat_pos α (consEnv cur ρ)
                (φ := .le relOneTerm (.var 0)) 0 rfl).mpr
                (by simp only [RelSat, evalRelTerm_relOneTerm, evalRelTerm, consEnv_zero]
                    exact hcur),
           ⟨by rw [sndNat_pairNat, fstNat_pairNat]
               exact (relWitnessSat_substZeroInPlace α cur ρ (relHalfTerm (.var 0)) φ wPrev).mpr
                 (by simpa only [evalRelTerm_relHalfTerm, evalRelTerm, consEnv_zero] using hprev),
            by rw [sndNat_pairNat, sndNat_pairNat]
               exact (relWitnessAll_map_weaken α cur ρ _ wΓ).mpr hwΓ⟩⟩)
  | .ind _ _ _ hok _ _ _ => fun _ _ _ _ _ => False.elim (by cases hok.1)
  | .exBL _ _ t φ _ h => fun hΓ hΔ ρ wΓ hwΓ => by
      have hhex := hwΓ.1
      rw [relWitnessSat_neg α ρ _ rfl] at hhex
      simp only [RelWitnessSatStrict] at hhex
      dsimp only [s12AlphaWitnessExtractorFuel]
      rw [evalRelPV1_comp_cons2_shift]
      simp only [evalRelPV1_relPairFn, evalRelPV1_zero, evalRelPV1_relFstFn,
        evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
      have hres := s12AlphaWitnessExtractorFuel_sound α n h
        (Nat.le_of_succ_le_succ hle)
        (allRelSigma1b_exBL_lhs (hΓ _ List.mem_cons_self) (allRelSigma1b_tail hΓ))
        (allRelSigma1b_map_weaken hΔ)
        (consEnv (fstNat (fstNat wΓ)) ρ)
        (pairNat 0 (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)))
        ⟨by rw [fstNat_pairNat]
            exact (relWitnessSat_pos α (consEnv (fstNat (fstNat wΓ)) ρ)
              (φ := .le (.var 0) (weakenRelTerm t)) 0 rfl).mpr
              (by simpa [RelSat, weakenRelTerm, evalRelTerm, evalRelTerm_weaken] using hhex.1),
         ⟨by rw [sndNat_pairNat, fstNat_pairNat]; exact hhex.2,
          by rw [sndNat_pairNat, sndNat_pairNat]
             exact (relWitnessAll_map_weaken α (fstNat (fstNat wΓ)) ρ _ (sndNat wΓ)).mpr hwΓ.2⟩⟩
      exact (relWitnessAny_map_weaken α (fstNat (fstNat wΓ)) ρ _ _).mp hres
  | .exBR _ _ t u φ _ h₁ h₂ => fun hΓ hΔ ρ wΓ hwΓ => by
      have hex := hΔ _ List.mem_cons_self
      let hΔt := allRelSigma1b_tail hΔ
      have hev := evalRelPV1_relSigma0bFunc α ρ (.le u t) rfl
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relIteFn, evalRelPV1_relLift0Fn]
      by_cases hc : evalRelPV1 α (relSigma0bFunc (.le u t)) ρ = 0
      · simp only [hc, ↓reduceIte, evalRelPV1_relPairFn, evalRelPV1_relSndFn, RelWitnessAny, sndNat_pairNat]
        rcases s12AlphaWitnessExtractorFuel_sound α n h₁
            (le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) hΓ (allRelSigma1b_cons rfl hΔt) ρ wΓ hwΓ with hle | hΔres
        · rw [relWitnessSat_pos α ρ _ rfl] at hle
          have := hev.2.mpr hle; omega
        · exact Or.inr hΔres
      · have hc1 : evalRelPV1 α (relSigma0bFunc (.le u t)) ρ = 1 := by have := hev.1; omega
        simp only [hc, ↓reduceIte, evalRelPV1_relPairFn, evalRelPV1_relLift0Fn,
          evalRelPV1_termToFunc, evalRelPV1_relFstFn, evalRelPV1_relSndFn, RelWitnessAny,
          fstNat_pairNat, sndNat_pairNat]
        have hu_le : evalRelTerm α ρ u ≤ evalRelTerm α ρ t := hev.2.mp hc1
        rcases s12AlphaWitnessExtractorFuel_sound α n h₂
            (le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) hΓ
            (allRelSigma1b_cons (by rw [isRelSigma1b_subst]; exact hex) hΔt) ρ wΓ hwΓ with hφu | hΔres
        · refine Or.inl ?_
          rw [relWitnessSat_neg α ρ _ rfl]
          simp only [RelWitnessSatStrict, fstNat_pairNat, sndNat_pairNat]
          rw [relWitnessSat_substOne α ρ u φ _] at hφu
          exact ⟨hu_le, hφu⟩
        · exact Or.inr hΔres
  | .allBR _ _ _ _ _ _ => fun _ hΔ _ _ _ =>
      False.elim (Bool.false_ne_true (hΔ _ List.mem_cons_self))
  | .exSharpL _ _ t φ _ h => fun hΓ hΔ ρ wΓ hwΓ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      rw [evalRelPV1_comp_cons2_shift]
      by_cases h0 : IsRelSigma0b φ = true
      · have hsat : RelSat α ρ (.exSharp t φ) := (relWitnessSat_pos α ρ (fstNat wΓ) h0).mp hwΓ.1
        have hfind := evalRelPV1_relFindExSharpFn α t.toFunc (relSigma0bFunc φ) ρ
        set y := evalRelPV1 α (relFindExSharpFn t.toFunc (relSigma0bFunc φ)) ρ
        have hy_le : y ≤ bitLen (evalRelTerm α ρ t) := by
          simpa [y, evalRelPV1_termToFunc] using hfind.1
        have hy_ne : evalRelPV1 α (relSigma0bFunc φ) (consEnv y ρ) ≠ 0 := by
          apply hfind.2
          rcases hsat with ⟨y', hy', hsat'⟩
          have hy1 := (evalRelPV1_relSigma0bFunc α (consEnv y' ρ) φ h0).2.mpr hsat'
          exact ⟨y', by simpa [evalRelPV1_termToFunc] using hy', by omega⟩
        have hy1 : evalRelPV1 α (relSigma0bFunc φ) (consEnv y ρ) = 1 := by
          have := (evalRelPV1_relSigma0bFunc α (consEnv y ρ) φ h0).1; omega
        have hφy : RelWitnessSat α (consEnv y ρ) φ 0 :=
          (relWitnessSat_pos α (consEnv y ρ) 0 h0).mpr
            ((evalRelPV1_relSigma0bFunc α (consEnv y ρ) φ h0).2.mp hy1)
        simp only [h0, ↓reduceIte, evalRelPV1_relPairFn, evalRelPV1_zero,
          evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero, evalRelPV1_relLift0Fn]
        have hres := s12AlphaWitnessExtractorFuel_sound α n h
          (Nat.le_of_succ_le_succ hle)
          (allRelSigma1b_exBL_lhs (hΓ _ List.mem_cons_self) (allRelSigma1b_tail hΓ))
          (allRelSigma1b_map_weaken hΔ) (consEnv y ρ) (pairNat 0 (pairNat 0 (sndNat wΓ)))
          ⟨by rw [fstNat_pairNat]
              exact (relWitnessSat_pos α (consEnv y ρ)
                (φ := .le (.var 0) (relBitLenTerm (weakenRelTerm t))) 0 rfl).mpr
                (by simpa [RelSat, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure,
                  evalPV1Pure_bitLenFunc, weakenRelTerm, evalRelTerm_weaken] using hy_le),
           ⟨by rw [sndNat_pairNat, fstNat_pairNat]; exact hφy,
            by rw [sndNat_pairNat, sndNat_pairNat]
               exact (relWitnessAll_map_weaken α y ρ _ (sndNat wΓ)).mpr hwΓ.2⟩⟩
        exact (relWitnessAny_map_weaken α y ρ _ _).mp hres
      · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
        have hhex := hwΓ.1
        rw [relWitnessSat_neg α ρ _ h0f] at hhex
        simp only [RelWitnessSatStrict] at hhex
        simp only [h0f, Bool.false_eq_true, ↓reduceIte, evalRelPV1_relPairFn,
          evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
        have hres := s12AlphaWitnessExtractorFuel_sound α n h
          (Nat.le_of_succ_le_succ hle)
          (allRelSigma1b_exBL_lhs (hΓ _ List.mem_cons_self) (allRelSigma1b_tail hΓ))
          (allRelSigma1b_map_weaken hΔ)
          (consEnv (fstNat (fstNat wΓ)) ρ)
          (pairNat 0 (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)))
          ⟨by rw [fstNat_pairNat]
              exact (relWitnessSat_pos α (consEnv (fstNat (fstNat wΓ)) ρ)
                (φ := .le (.var 0) (relBitLenTerm (weakenRelTerm t))) 0 rfl).mpr
                (by simpa [RelSat, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure,
                  evalPV1Pure_bitLenFunc, weakenRelTerm, evalRelTerm_weaken] using hhex.1),
           ⟨by rw [sndNat_pairNat, fstNat_pairNat]; exact hhex.2,
            by rw [sndNat_pairNat, sndNat_pairNat]
               exact (relWitnessAll_map_weaken α (fstNat (fstNat wΓ)) ρ _ (sndNat wΓ)).mpr hwΓ.2⟩⟩
        exact (relWitnessAny_map_weaken α (fstNat (fstNat wΓ)) ρ _ _).mp hres
  | .exSharpR _ _ t u φ _ h₁ h₂ => fun hΓ hΔ ρ wΓ hwΓ => by
      have hex := hΔ _ List.mem_cons_self
      let hΔt := allRelSigma1b_tail hΔ
      have hev := evalRelPV1_relSigma0bFunc α ρ (.le u (relBitLenTerm t)) rfl
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relIteFn, evalRelPV1_relLift0Fn]
      by_cases hc : evalRelPV1 α (relSigma0bFunc (.le u (relBitLenTerm t))) ρ = 0
      · simp only [hc, ↓reduceIte, evalRelPV1_relPairFn, evalRelPV1_relSndFn, RelWitnessAny, sndNat_pairNat]
        rcases s12AlphaWitnessExtractorFuel_sound α n h₁
            (le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) hΓ (allRelSigma1b_cons rfl hΔt) ρ wΓ hwΓ with hle | hΔres
        · rw [relWitnessSat_pos α ρ _ rfl] at hle
          have := hev.2.mpr hle; omega
        · exact Or.inr hΔres
      · have hc1 : evalRelPV1 α (relSigma0bFunc (.le u (relBitLenTerm t))) ρ = 1 := by
          have := hev.1; omega
        simp only [hc, ↓reduceIte, evalRelPV1_relPairFn, evalRelPV1_relLift0Fn,
          evalRelPV1_termToFunc, evalRelPV1_relFstFn, evalRelPV1_relSndFn, RelWitnessAny,
          fstNat_pairNat, sndNat_pairNat]
        have hu_le : evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t) := by
          simpa [RelSat, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure,
            evalPV1Pure_bitLenFunc] using hev.2.mp hc1
        rcases s12AlphaWitnessExtractorFuel_sound α n h₂
            (le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) hΓ
            (allRelSigma1b_cons (by rw [isRelSigma1b_subst]; exact hex) hΔt) ρ wΓ hwΓ with hφu | hΔres
        · refine Or.inl ?_
          rw [relWitnessSat_substOne α ρ u φ _] at hφu
          by_cases h0 : IsRelSigma0b φ = true
          · exact (relWitnessSat_pos α ρ _ h0).mpr ⟨evalRelTerm α ρ u, hu_le,
              (relWitnessSat_pos α _ _ h0).mp hφu⟩
          · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
            rw [relWitnessSat_neg α ρ _ h0f]
            simp only [RelWitnessSatStrict, fstNat_pairNat, sndNat_pairNat]
            exact ⟨hu_le, hφu⟩
        · exact Or.inr hΔres
  | .allSharpL _ _ t u φ _ h₁ h₂ => fun hΓ hΔ ρ wΓ hwΓ => by
      have hall := hΓ _ List.mem_cons_self
      let hΓt := allRelSigma1b_tail hΓ
      have hev := evalRelPV1_relSigma0bFunc α ρ (.le u (relBitLenTerm t)) rfl
      dsimp only [s12AlphaWitnessExtractorFuel]
      simp only [evalRelPV1_relIteFn, evalRelPV1_relLift0Fn, evalRelPV1_relSndFn,
        evalRelPV1_comp_cons_succ, evalRelPV1_relPairFn, evalRelPV1_proj, consEnv_zero]
      by_cases hc : evalRelPV1 α (relSigma0bFunc (.le u (relBitLenTerm t))) ρ = 0
      · simp only [hc, ↓reduceIte]
        rcases s12AlphaWitnessExtractorFuel_sound α n h₁
            (le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) hΓt (allRelSigma1b_cons rfl hΔ)
            ρ (sndNat wΓ) hwΓ.2 with hle_u | hΔres
        · rw [relWitnessSat_pos α ρ _ rfl] at hle_u
          have := hev.2.mpr hle_u; omega
        · exact hΔres
      · have hc1 : evalRelPV1 α (relSigma0bFunc (.le u (relBitLenTerm t))) ρ = 1 := by
          have := hev.1; omega
        simp only [hc, ↓reduceIte]
        have hu_le : evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t) := by
          simpa [RelSat, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure,
            evalPV1Pure_bitLenFunc] using hev.2.mp hc1
        let vu : RelPV1Func (ctx + 1) :=
          if IsRelSigma0b φ then .zero (ctx + 1)
          else relSeqGetFn (relFstFn (.proj 0)) (relLift0Fn u.toFunc)
        refine s12AlphaWitnessExtractorFuel_sound α n h₂
          (le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle))
          (allRelSigma1b_cons (by rw [isRelSigma1b_subst]; exact hall) hΓt) hΔ ρ
          (pairNat (evalRelPV1 α vu (consEnv wΓ ρ)) (sndNat wΓ))
          ⟨?_, by rw [sndNat_pairNat]; exact hwΓ.2⟩
        rw [fstNat_pairNat, relWitnessSat_substOne α ρ u φ _]
        by_cases h0 : IsRelSigma0b φ = true
        · have hsat : RelSat α ρ (.allSharp t φ) :=
            (relWitnessSat_pos α ρ (fstNat wΓ) h0).mp hwΓ.1
          simp only [vu, h0, ↓reduceIte, evalRelPV1_zero]
          exact (relWitnessSat_pos α (consEnv (evalRelTerm α ρ u) ρ) _ h0).mpr
            (hsat (evalRelTerm α ρ u) hu_le)
        · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
          simp only [vu, h0f, Bool.false_eq_true, ↓reduceIte, evalRelPV1_relSeqGetFn,
            evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero, evalRelPV1_relLift0Fn,
            evalRelPV1_termToFunc]
          have hhw := hwΓ.1
          rw [relWitnessSat_neg α ρ (fstNat wΓ) h0f] at hhw
          exact hhw (evalRelTerm α ρ u) hu_le
  | .allSharpR _ Δ t φ _ h => fun hΓ hΔ ρ wΓ hwΓ => by
      dsimp only [s12AlphaWitnessExtractorFuel]
      have hall := hΔ _ List.mem_cons_self
      have hΔbase := allRelSigma1b_tail hΔ
      refine extractAllSharpRFn_sound α Δ t φ hall hΔbase _ ρ wΓ (fun y hy =>
        s12AlphaWitnessExtractorFuel_sound α n h (Nat.le_of_succ_le_succ hle)
          (allRelSigma1b_cons rfl (allRelSigma1b_map_weaken hΓ))
          (allRelSigma1b_cons hall (allRelSigma1b_map_weaken hΔbase))
          (consEnv y ρ) (pairNat 0 wΓ)
          ⟨by rw [fstNat_pairNat]
              exact (relWitnessSat_pos α (consEnv y ρ)
                (φ := .le (.var 0) (relBitLenTerm (weakenRelTerm t))) 0 rfl).mpr
                (by simpa only [RelSat, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure,
                      evalPV1Pure_bitLenFunc, weakenRelTerm, evalRelTerm_weaken, consEnv_zero] using hy),
           by rw [sndNat_pairNat]; exact (relWitnessAll_map_weaken α y ρ _ wΓ).mpr hwΓ⟩)
/-- Correctness of `s12AlphaWitnessExtractor`: every `S12AlphaProof` of a `Σ₁ᵇ(α)` sequent is
constructively witnessed by a `RelPV1Func` across all oracles `α`. -/
theorem s12AlphaWitnessExtractor_sound (α : Oracle) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : S12AlphaProof ctx Γ Δ) (hΓ : AllRelSigma1b Γ) (hΔ : AllRelSigma1b Δ)
    (ρ : Fin ctx → Nat) (wΓ : Nat) (hwΓ : RelWitnessAll α ρ Γ wΓ) :
    RelWitnessAny α ρ Δ (evalRelPV1 α (s12AlphaWitnessExtractor π hΓ hΔ) (consEnv wΓ ρ)) :=
  s12AlphaWitnessExtractorFuel_sound α (relProofDepth π) π le_rfl hΓ hΔ ρ wΓ hwΓ

/-- Relativized Buss (1986) Witnessing for single `Σ₁ᵇ(α)` goals: every `S12AlphaProof` of
`⊢ ∃y ≤ t(x), θ(x, y)` (with `θ` in `Σ₁ᵇ(α)`) constructively extracts a deterministic
`RelPV1Func` witness `w` with explicit `poly(|x|)` query complexity across all oracles `α`. -/
def s12Alpha_sigma1b_witnessing_relPV1 {ctx : Nat} (t : RelPV1Term ctx)
    (θ : RelBussForm (ctx + 1)) (hθ : IsRelSigma1b θ = true)
    (π : S12AlphaProof ctx [] [.exB t θ]) :
    { w : RelPV1Func ctx //
      (∀ (α : Oracle) (ρ : Fin ctx → Nat),
        evalRelPV1 α w ρ ≤ evalRelTerm α ρ t ∧
        RelSat α (consEnv (evalRelPV1 α w ρ) ρ) θ) ∧
      (∃ c d : Nat, ∀ (α : Oracle) (ρ : Fin ctx → Nat),
        (evalRelPV1WithQueries w α ρ).2.length ≤ c * (maxBitLen ρ + 2) ^ d) } := by
  have hΓ : AllRelSigma1b ([] : List (RelBussForm ctx)) :=
    fun _ hm => False.elim (List.not_mem_nil hm)
  have hΔ : AllRelSigma1b [RelBussForm.exB t θ] := fun χ hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hθ
    · exact False.elim (List.not_mem_nil hm')
  let f := s12AlphaWitnessExtractor π hΓ hΔ
  let w : RelPV1Func ctx := .comp (relFstFn (relFstFn f)) (Fin.cases (.zero ctx) .proj)
  refine ⟨w, ?_, ?_⟩
  · intro α ρ
    have hsat := s12AlphaWitnessExtractor_sound α π hΓ hΔ ρ 0 trivial
    have heq : evalRelPV1 α w ρ = fstNat (fstNat (evalRelPV1 α f (consEnv 0 ρ))) := by
      simp only [w, evalRelPV1_comp_cons, evalRelPV1_relFstFn, evalRelPV1_zero, evalRelPV1_proj]
    rw [heq]
    simp only [RelWitnessAny] at hsat
    rcases hsat with hbox | hf
    · rw [relWitnessSat_neg α ρ _ (by rfl)] at hbox
      simp only [RelWitnessSatStrict] at hbox
      exact ⟨hbox.1, relWitnessSat_sound α _ hθ hbox.2⟩
    · exact False.elim hf
  · exact ⟨(relQueryPoly w).coeff, (relQueryPoly w).deg,
      fun α ρ => (relPV1_query_count_poly w).2 α ρ⟩

/-- `∀Σ₁ᵇ(α)` witness conservativity of `S¹₂(α)` over `PV₁(α)`: every `S¹₂(α)`-provable
`∀Σ₁ᵇ(α)` goal `⊢ ∃y ≤ t(x), θ(x, y)` is explicitly witnessed by a `RelPV1Func` term of `PV₁(α)`
with `poly(|x|)` oracle queries across all oracles `α`, reducing `PV1AlphaSeqProof` derivability
of `∃y ≤ t, θ` to checking `u ≤ t` and `θ[u]` for `u := .app w .var`. -/
def s12Alpha_forall_sigma1b_conservative_over_pv1Alpha {ctx : Nat} (t : RelPV1Term ctx)
    (θ : RelBussForm (ctx + 1)) (hθ : IsRelSigma1b θ = true)
    (π : S12AlphaProof ctx [] [.exB t θ]) :
    { w : RelPV1Func ctx //
      (∀ (α : Oracle) (ρ : Fin ctx → Nat),
        evalRelPV1 α w ρ ≤ evalRelTerm α ρ t ∧
        RelSat α (consEnv (evalRelPV1 α w ρ) ρ) θ) ∧
      (∃ c d : Nat, ∀ (α : Oracle) (ρ : Fin ctx → Nat),
        (evalRelPV1WithQueries w α ρ).2.length ≤ c * (maxBitLen ρ + 2) ^ d) ∧
      (IsRelSigma0b θ = true →
        let u : RelPV1Term ctx := .app w .var
        ∀ {Γ Δ : List (RelBussForm ctx)},
          Nonempty (PV1AlphaSeqProof ctx Γ (.le u t :: Δ)) →
          Nonempty (PV1AlphaSeqProof ctx Γ (θ.subst (relSubstOne u) :: Δ)) →
          Nonempty (PV1AlphaSeqProof ctx Γ (.exB t θ :: Δ))) } := by
  rcases s12Alpha_sigma1b_witnessing_relPV1 t θ hθ π with ⟨w, hw, hq⟩
  exact ⟨w, hw, hq, fun h0 _ _ ⟨h₁⟩ ⟨h₂⟩ =>
    ⟨RelProof.exBR _ _ t (.app w .var) θ (isRelKPTPi1_of_isRelSigma0b h0) h₁ h₂⟩⟩

end PNP.RelativizedBoundedArithmetic
