import PNP.PigeonholeTreeResolution
import PNP.CoNPQuestionsAndKPT

/-!
# General DAG Resolution Width-to-Size, Tseitin Expander Lower Bounds, & Parity-Extended Resolution Separation

Formalizes general DAG Resolution lower bounds and the parity-extended resolution separation
strictly within `[propext, Quot.sound]` (`100%` `Classical.choice`-free):

1. **General DAG Resolution & Ben-Sasson–Wigderson (2001) Width-to-Size:**
   - `DAGResStep`, `DAGResProof cnf` (allowing arbitrary clause reuse), `clauseWidth`,
     `dagResWidth`, `dagResSize`, `dagRes_sound`, `dagRes_sound_unSatWord`, and
     `treeRes_embeds_in_dagRes`.
   - Tree-like BSW (`bsw_tree_width_to_size`: `2 ^ (w - w₀) ≤ t.tree.leaves` and `w - w₀ ≤ log₂ S`)
     and general DAG BSW (`bsw_dag_width_to_size`: `2 ^ ((w - w₀) ^ 2 / (8 * n)) ≤ π.size`)
     proved via pure integer restriction-width induction over the `2 * n` literals.

2. **Tseitin Formulas, Expansion-to-Width, & Constructive `2^Ω(√N)` DAG Lower Bound:**
   - `tseitinCNF G charge`, `tseitinCNF_unsat` (via cut-parity double counting), and
     `tseitin_width_ge_expansion` (via constructive subadditive charge measure `mu`).
   - Instantiated on explicit 4D grids `grid4Graph m` (`N = m^4` vertices, max degree `≤ 8`,
     elementary canonical-path edge expansion `e ≥ m^3 / 9 = Ω(N^{3/4})`), yielding
     `gridTseitin_unsat`, `gridTseitin_dag_width_lower_bound`,
     `gridTseitin_dag_resolution_lower_bound` (`2 ^ Ω(√N)`), `checkDAGResProof` (`Primrec₂`),
     and `cookReckhow_dagRes_lower_bound` wired directly to `OptimalProofSystems`.

3. **Tseitin Parity Shortcut (`Res(⊕)` Separation) & `KPT` Unbounded-Alternation Frontier:**
   - `ParityExtendedResProof` adding linear `𝔽₂` parity sums refutes `tseitinCNF G charge`
     in `≤ 2 * G.numV + 1` steps (`tseitin_parity_refutation_linear`), exponentially separating
     general DAG Resolution (`2^Ω(√N)`) from Parity-Extended Resolution / `Frege` (`O(N)`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DAGResolutionWidthSize

open PNP.FiniteSearch PNP.SATCertificate PNP.PigeonholeTreeResolution
open PNP.OptimalProofSystems PNP.CoNPQuestionsAndKPT

/-! ## Section 1: Clause Width, General DAG Resolution, Soundness, & `TreeRes` Embedding -/

private theorem nat_div_lt_of_lt_mul {a b c : Nat} (h : a < b * c) : a / b < c := by
  by_cases hlt : a / b < c
  · exact hlt
  · exfalso
    have hge : c ≤ a / b := Nat.le_of_not_lt hlt
    have hmul : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hge
    have hdiv : b * (a / b) ≤ a := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self a b
    omega

private theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : a * b < a * c) : b < c := by
  rcases Nat.lt_or_ge b c with hlt | hge
  · exact hlt
  · exfalso; have := Nat.mul_le_mul_left a hge; omega

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · exfalso; have := Nat.mul_le_mul_right c hge; omega

private theorem bool_beq_eq {a b : Bool} : (a == b) = true ↔ a = b :=
  Iff.intro
    (fun h => by cases a <;> cases b <;> first | rfl | cases h)
    (fun h => by subst h; cases a <;> rfl)

private theorem list_eq_nil_iff_forall_not_mem {α : Type} {xs : List α} :
    xs = [] ↔ ∀ x, x ∉ xs :=
  match xs with
  | [] => Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | y :: _ys => Iff.intro (fun h => nomatch h) (fun h => False.elim (h y List.mem_cons_self))

private theorem list_nodup_range (k : Nat) : (List.range k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
      rw [List.range_succ]
      refine List.nodup_append.mpr ⟨ih, List.nodup_singleton k, fun a ha b hb heq => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb; subst heq
      exact Nat.lt_irrefl a (List.mem_range.mp ha)

/-- Decidable list membership using `DecidableEq` directly (avoids `LawfulBEq` on `Fin`). -/
def memBool {α : Type} [DecidableEq α] (x : α) (xs : List α) : Bool :=
  xs.any fun y => decide (x = y)

private theorem memBool_eq_true {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem memBool_eq_false {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs with
  | false =>
      exact Iff.intro
        (fun _ h => by have := memBool_eq_true.mpr h; rw [hm] at this; cases this)
        (fun _ => rfl)
  | true =>
      exact Iff.intro
        (fun h => by cases h)
        (fun h => False.elim (h (memBool_eq_true.mp hm)))

/-- Remove the first occurrence of `x` from a list using `DecidableEq`. -/
def removeFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: removeFirst x ys

private theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {x y : α} {xs : List α}
    (hne : y ≠ x) : y ∈ removeFirst x xs ↔ y ∈ xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons z zs ih =>
      dsimp only [removeFirst]
      split_ifs with hzx
      · subst hzx
        rw [List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun hyz => False.elim (hne hyz)) id⟩
      · rw [List.mem_cons, List.mem_cons, ih]

private theorem length_removeFirst_of_mem {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∈ xs) : (removeFirst x xs).length = xs.length - 1 := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
      dsimp only [removeFirst]
      split_ifs with hzx
      · rw [List.length_cons, Nat.add_sub_cancel]
      · rcases List.mem_cons.mp hx with rfl | hzs
        · exact False.elim (hzx rfl)
        · have hpos : 0 < zs.length := List.length_pos_of_mem hzs
          rw [List.length_cons, List.length_cons, ih hzs]
          omega

/-- Decidable element count using `DecidableEq` directly (avoids `LawfulBEq` on `Fin`). -/
def countEq {α : Type} [DecidableEq α] (xs : List α) (x : α) : Nat :=
  match xs with
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + countEq ys x

private theorem countEq_append {α : Type} [DecidableEq α] (xs ys : List α) (x : α) :
    countEq (xs ++ ys) x = countEq xs x + countEq ys x := by
  induction xs with
  | nil => dsimp only [List.nil_append, countEq]; rw [Nat.zero_add]
  | cons y ys' ih => dsimp only [List.cons_append, countEq]; rw [ih, Nat.add_assoc]

private theorem ite_true_val {α : Type} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem ite_false_val {α : Type} {c : Prop} [Decidable c] {a b : α} (hc : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem countEq_filter_nodup {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (p : α → Bool) (x : α) :
    countEq (l.filter p) x = if memBool x l = true ∧ p x = true then 1 else 0 := by
  induction l with
  | nil => dsimp only [List.filter_nil, countEq, memBool, List.any_nil]; rfl
  | cons y ys ih =>
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      have hmem_eq : x ≠ y → memBool x (y :: ys) = memBool x ys := fun hne => by
        dsimp only [memBool, List.any_cons]
        rw [decide_eq_false hne, Bool.false_or]
      cases hp : p y with
      | true =>
          have hf : (y :: ys).filter p = y :: ys.filter p := by rw [List.filter_cons, hp]; rfl
          rw [hf]; dsimp only [countEq]; rw [ih hys_nd]
          by_cases hxy : y = x
          · subst hxy
            have hnin : memBool y ys = false := memBool_eq_false.mpr hy_nin
            have hmem : memBool y (y :: ys) = true := memBool_eq_true.mpr List.mem_cons_self
            have hyy : (if y = y then 1 else 0) = 1 := ite_true_val rfl
            have hrem : (if memBool y ys = true ∧ p y = true then 1 else 0) = 0 := by
              rw [hnin]; exact ite_false_val (fun h => Bool.false_ne_true h.1)
            have htot : (if memBool y (y :: ys) = true ∧ p y = true then 1 else 0) = 1 := by
              rw [hmem, hp]; exact ite_true_val ⟨rfl, rfl⟩
            rw [hyy, hrem, htot]
          · rw [ite_false_val hxy, hmem_eq (Ne.symm hxy), Nat.zero_add]
      | false =>
          have hf : (y :: ys).filter p = ys.filter p := by rw [List.filter_cons, hp]; rfl
          rw [hf, ih hys_nd]
          by_cases hxy : y = x
          · subst hxy
            have hnin : memBool y ys = false := memBool_eq_false.mpr hy_nin
            have hL : (if memBool y ys = true ∧ p y = true then 1 else 0) = 0 := by
              rw [hnin]; exact ite_false_val (fun h => Bool.false_ne_true h.1)
            have hR : (if memBool y (y :: ys) = true ∧ p y = true then 1 else 0) = 0 := by
              rw [hp]; exact ite_false_val (fun h => Bool.false_ne_true h.2)
            rw [hL, hR]
          · rw [hmem_eq (Ne.symm hxy)]

/-- Deduplicate a list preserving membership and order of last occurrence (computable, 0-axiom). -/
def dedupLits {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if memBool x xs = true then dedupLits xs else x :: dedupLits xs

/-- Membership invariance of `dedupLits`: `x ∈ dedupLits l ↔ x ∈ l`. -/
theorem mem_dedupLits {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ dedupLits l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: xs => by
      dsimp only [dedupLits]
      split_ifs with h
      · have ha : a ∈ xs := memBool_eq_true.mp h
        rw [mem_dedupLits, List.mem_cons]
        exact ⟨fun hx => Or.inr hx, fun hx => hx.elim (fun he => he ▸ ha) id⟩
      · simp only [List.mem_cons, mem_dedupLits]

/-- `dedupLits l` has no duplicate elements. -/
theorem nodup_dedupLits {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupLits l).Nodup
  | [] => List.nodup_nil
  | a :: xs => by
      dsimp only [dedupLits]
      split_ifs with h
      · exact nodup_dedupLits xs
      · exact List.nodup_cons.mpr ⟨fun ha => h (memBool_eq_true.mpr (mem_dedupLits.mp ha)), nodup_dedupLits xs⟩

/-- Deduplicating a list never increases its length. -/
theorem length_dedupLits_le {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupLits l).length ≤ l.length
  | [] => Nat.le_refl 0
  | _ :: xs => by
      dsimp only [dedupLits]
      split_ifs
      · exact Nat.le_trans (length_dedupLits_le xs) (Nat.le_succ _)
      · simp only [List.length_cons]; exact Nat.succ_le_succ (length_dedupLits_le xs)

/-- Number of distinct literals in clause `c`. -/
def clauseWidth {n : Nat} (c : Clause n) : Nat :=
  (dedupLits c).length

/-- The empty clause has width `0`. -/
@[simp] theorem clauseWidth_nil {n : Nat} : clauseWidth ([] : Clause n) = 0 := rfl

/-- A singleton clause has width `1`. -/
theorem clauseWidth_singleton {n : Nat} (l : Lit n) : clauseWidth [l] = 1 := rfl

/-- Clause width is monotone under literal-set inclusion. -/
theorem clauseWidth_subset_le {n : Nat} {c₁ c₂ : Clause n}
    (h : ∀ l ∈ c₁, l ∈ c₂) : clauseWidth c₁ ≤ clauseWidth c₂ :=
  nodup_length_le_of_subset (dedupLits c₁) (dedupLits c₂) (nodup_dedupLits c₁)
    fun x hx => mem_dedupLits.mpr (h x (mem_dedupLits.mp hx))

/-- Filtering literals from a clause never increases `clauseWidth`. -/
theorem clauseWidth_filter_le {n : Nat} (c : Clause n) (p : Lit n → Bool) :
    clauseWidth (c.filter p) ≤ clauseWidth c :=
  clauseWidth_subset_le fun _ hl => (List.mem_filter.mp hl).1

/-- Filtering out a literal `l ∈ c` strictly decreases `clauseWidth` by at least `1`. -/
theorem clauseWidth_filter_lt_of_mem {n : Nat} {c : Clause n} {p : Lit n → Bool} {l : Lit n}
    (hl : l ∈ c) (hpf : p l = false) :
    clauseWidth (c.filter p) + 1 ≤ clauseWidth c := by
  have h1 : (dedupLits (c.filter p)).length ≤ (removeFirst l (dedupLits c)).length := by
    refine nodup_length_le_of_subset _ _ (nodup_dedupLits _) fun x hx => ?_
    have hxf := List.mem_filter.mp (mem_dedupLits.mp hx)
    have hne : x ≠ l := by
      intro heq; subst heq; rw [hxf.2] at hpf; cases hpf
    exact (mem_removeFirst_of_ne hne).mpr (mem_dedupLits.mpr hxf.1)
  have hlin : l ∈ dedupLits c := mem_dedupLits.mpr hl
  have her : (removeFirst l (dedupLits c)).length = (dedupLits c).length - 1 :=
    length_removeFirst_of_mem hlin
  have hpos : 0 < (dedupLits c).length := List.length_pos_of_mem hlin
  dsimp only [clauseWidth]
  omega

/-- Subadditivity of clause width under concatenation `c₁ ++ c₂`. -/
theorem clauseWidth_append_le {n : Nat} (c₁ c₂ : Clause n) :
    clauseWidth (c₁ ++ c₂) ≤ clauseWidth c₁ + clauseWidth c₂ := by
  have hsub : ∀ l ∈ dedupLits (c₁ ++ c₂), l ∈ dedupLits c₁ ++ dedupLits c₂ := fun l hl => by
    rcases List.mem_append.mp (mem_dedupLits.mp hl) with h | h
    · exact List.mem_append_left _ (mem_dedupLits.mpr h)
    · exact List.mem_append_right _ (mem_dedupLits.mpr h)
  have hle := nodup_length_le_of_subset (dedupLits (c₁ ++ c₂)) (dedupLits c₁ ++ dedupLits c₂)
    (nodup_dedupLits _) hsub
  simp only [clauseWidth, List.length_append] at hle ⊢
  exact hle

/-- Any clause over `n` Boolean variables has width at most `2 * n`. -/
theorem clauseWidth_le_two_mul {n : Nat} (c : Clause n) : clauseWidth c ≤ 2 * n := by
  let all : List (Lit n) := (List.finRange n).flatMap fun v => [⟨v, true⟩, ⟨v, false⟩]
  have hsub : ∀ l ∈ dedupLits c, l ∈ all := fun l _ => by
    refine List.mem_flatMap.mpr ⟨l.var, List.mem_finRange _, ?_⟩
    rcases l with ⟨v, (_ | _)⟩
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
  have hle := nodup_length_le_of_subset (dedupLits c) all (nodup_dedupLits c) hsub
  have hall : all.length = 2 * n := by
    dsimp only [all]
    have hm : ∀ (vs : List (Fin n)),
        (vs.flatMap fun v => ([⟨v, true⟩, ⟨v, false⟩] : List (Lit n))).length = 2 * vs.length := by
      intro vs; induction vs with
      | nil => rfl
      | cons v vs ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons,
            List.length_nil, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hm, List.length_finRange]
  dsimp only [clauseWidth]
  omega

/-- Maximum clause width in a CNF (0 for empty CNF). -/
def cnfWidth {n : Nat} (cnf : CNF n) : Nat :=
  cnf.foldl (fun m c => max m (clauseWidth c)) 0

/-- Every clause in `cnf` has width at most `cnfWidth cnf`. -/
theorem clauseWidth_le_cnfWidth {n : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    clauseWidth c ≤ cnfWidth cnf := by
  suffices h : ∀ (cs : CNF n) (init : Nat),
      (∀ x ∈ cs, clauseWidth x ≤ cs.foldl (fun m d => max m (clauseWidth d)) init) ∧
      init ≤ cs.foldl (fun m d => max m (clauseWidth d)) init from
    (h cnf 0).1 c hc
  intro cs
  induction cs with
  | nil => intro init; refine ⟨(fun _ hx => False.elim (by cases hx)), Nat.le_refl init⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (clauseWidth d))
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

/-- If every clause of `cnf` has width `≤ w`, then `cnfWidth cnf ≤ w`. -/
theorem cnfWidth_le_of_all {n : Nat} {cnf : CNF n} {w : Nat}
    (h : ∀ c ∈ cnf, clauseWidth c ≤ w) : cnfWidth cnf ≤ w := by
  suffices hgen : ∀ (cs : CNF n) (init : Nat), init ≤ w → (∀ c ∈ cs, clauseWidth c ≤ w) →
      cs.foldl (fun m d => max m (clauseWidth d)) init ≤ w from
    hgen cnf 0 (Nat.zero_le w) h
  intro cs
  induction cs with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hcs
      apply ih (max init (clauseWidth d))
      · exact Nat.max_le.mpr ⟨hi, hcs d List.mem_cons_self⟩
      · exact fun c hc => hcs c (List.mem_cons_of_mem _ hc)

/-- A single step in a general DAG Resolution derivation over `n` variables. -/
inductive DAGResStep (n : Nat) where
  | axiomClause (c : Clause n)
  | weaken (idx : Nat) (c : Clause n)
  | resolve (v : Fin n) (iL iR : Nat) (c : Clause n)
  deriving DecidableEq, Repr

/-- Extract the clause derived by a single `DAGResStep`. -/
def DAGResStep.clause {n : Nat} : DAGResStep n → Clause n
  | .axiomClause c => c
  | .weaken _ c => c
  | .resolve _ _ _ c => c

/-- Check validity of a single step relative to `cnf` and previously derived clauses `prev`. -/
def DAGResStep.isValid {n : Nat} (cnf : CNF n) (prev : List (Clause n)) : DAGResStep n → Bool
  | .axiomClause c => decide (c ∈ cnf)
  | .weaken idx c =>
      match prev[idx]? with
      | none => false
      | some c₀ => c₀.all (fun lt => decide (lt ∈ c))
  | .resolve v iL iR c =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR) &&
          cL.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
          cR.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))
      | _, _ => false

/-- Check validity of an entire step sequence by accumulating derived clauses. -/
def dagStepsValid {n : Nat} (cnf : CNF n) : List (Clause n) → List (DAGResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid cnf prev && dagStepsValid cnf (prev ++ [s.clause]) ss

/-- Valid general DAG Resolution refutation deriving `[]` from `cnf`. -/
structure DAGResProof {n : Nat} (cnf : CNF n) where
  steps : List (DAGResStep n)
  valid : dagStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size (`π.steps.length`) of a `DAGResProof`. -/
def DAGResProof.size {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : Nat :=
  π.steps.length

/-- Maximum `clauseWidth` attained across a list of `DAGResStep`s. -/
def dagStepsWidth {n : Nat} (steps : List (DAGResStep n)) : Nat :=
  steps.foldl (fun m s => max m (clauseWidth s.clause)) 0

/-- Proof width (`dagStepsWidth π.steps`) of a `DAGResProof`. -/
def DAGResProof.width {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : Nat :=
  dagStepsWidth π.steps

/-- Every step's clause width is bounded by `dagStepsWidth steps`. -/
theorem clauseWidth_le_dagStepsWidth {n : Nat} {steps : List (DAGResStep n)} {s : DAGResStep n}
    (hs : s ∈ steps) : clauseWidth s.clause ≤ dagStepsWidth steps := by
  suffices h : ∀ (ss : List (DAGResStep n)) (init : Nat),
      (∀ x ∈ ss, clauseWidth x.clause ≤ ss.foldl (fun m d => max m (clauseWidth d.clause)) init) ∧
      init ≤ ss.foldl (fun m d => max m (clauseWidth d.clause)) init from
    (h steps 0).1 s hs
  intro ss
  induction ss with
  | nil => intro init; refine ⟨(fun _ hx => False.elim (by cases hx)), Nat.le_refl init⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (clauseWidth d.clause))
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

/-- If every step in `steps` has clause width `≤ w`, then `dagStepsWidth steps ≤ w`. -/
theorem dagStepsWidth_le_of_all {n : Nat} {steps : List (DAGResStep n)} {w : Nat}
    (h : ∀ s ∈ steps, clauseWidth s.clause ≤ w) : dagStepsWidth steps ≤ w := by
  suffices hgen : ∀ (ss : List (DAGResStep n)) (init : Nat), init ≤ w →
      (∀ s ∈ ss, clauseWidth s.clause ≤ w) →
      ss.foldl (fun m d => max m (clauseWidth d.clause)) init ≤ w from
    hgen steps 0 (Nat.zero_le w) h
  intro ss
  induction ss with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hss
      apply ih (max init (clauseWidth d.clause))
      · exact Nat.max_le.mpr ⟨hi, hss d List.mem_cons_self⟩
      · exact fun s hs => hss s (List.mem_cons_of_mem _ hs)

/-- Every `DAGResProof` over `n` variables has width at most `2 * n`. -/
theorem DAGResProof.width_le_two_mul {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    π.width ≤ 2 * n :=
  dagStepsWidth_le_of_all fun s _ => clauseWidth_le_two_mul s.clause

/-- Every `DAGResProof` has at least `1` step. -/
theorem DAGResProof.one_le_size {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    1 ≤ π.size :=
  List.length_pos_of_ne_nil π.nonempty

private theorem dagStep_sound_eval {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s : DAGResStep n} (a : Assignment n) (ha : CNF.eval cnf a = true)
    (hprev : ∀ c ∈ prev, Clause.eval c a = true)
    (hv : s.isValid cnf prev = true) : Clause.eval s.clause a = true := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      exact (CNF.eval_eq_true_iff cnf a).mp ha c hc
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hv; cases hv
      · rw [hget] at hv
        have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
          of_decide_eq_true (List.all_eq_true.mp hv lt hlt)
        have hc₀ := hprev c₀ (List.mem_of_getElem? hget)
        obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c₀ a).mp hc₀
        exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hsub lt hlt, hev⟩
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
          obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hv
          have hcL := hprev cL (List.mem_of_getElem? hL)
          have hcR := hprev cR (List.mem_of_getElem? hR)
          cases hav : a v with
          | false =>
              obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff cL a).mp hcL
              rcases hsubL lt hmem with heq | hinc
              · simp only [heq, Lit.eval, hav] at hev; cases hev
              · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev⟩
          | true =>
              obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff cR a).mp hcR
              rcases hsubR lt hmem with heq | hinc
              · simp only [heq, Lit.eval, hav] at hev; cases hev
              · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hev⟩

/-- Inductive soundness of `dagStepsValid`: every derived clause is satisfied by any model of `cnf`. -/
theorem dagStepsValid_sound_eval {n : Nat} {cnf : CNF n} {steps : List (DAGResStep n)}
    (a : Assignment n) (ha : CNF.eval cnf a = true) :
    ∀ {prev : List (Clause n)}, (∀ c ∈ prev, Clause.eval c a = true) →
      dagStepsValid cnf prev steps = true →
      ∀ s ∈ steps, Clause.eval s.clause a = true := by
  induction steps with
  | nil => intro _ _ _ _ hs; cases hs
  | cons s ss ih =>
      intro prev hprev hv s' hs'
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hs := dagStep_sound_eval a ha hprev hv.1
      rcases List.mem_cons.mp hs' with rfl | hmem
      · exact hs
      · refine ih (prev := prev ++ [s.clause]) (fun c hc => ?_) hv.2 s' hmem
        rcases List.mem_append.mp hc with h | h
        · exact hprev c h
        · obtain rfl := List.mem_singleton.mp h; exact hs

/-- **Soundness of General DAG Resolution:**
Any valid `DAGResProof cnf` deriving `[]` proves `CNF.Unsatisfiable cnf` (`[propext, Quot.sound]`). -/
theorem dagRes_sound {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    CNF.Unsatisfiable cnf := by
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      exfalso
      have hlast := dagStepsValid_sound_eval a ha (fun _ h => by cases h) π.valid
        (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
      rw [π.last_nil] at hlast
      cases hlast

/-- Wiring DAG Resolution soundness directly to `OptimalProofSystems.unSatWord`. -/
theorem dagRes_sound_unSatWord {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (dagRes_sound π)

/-! ### Embedding `TreeResProof` into `DAGResProof` -/

/-- Shift all premise indices inside a `DAGResStep` upward by `off`. -/
def shiftDAGStep {n : Nat} (off : Nat) : DAGResStep n → DAGResStep n
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken (off + idx) c
  | .resolve v iL iR c => .resolve v (off + iL) (off + iR) c

/-- Shifting step indices preserves the derived clause. -/
@[simp] theorem shiftDAGStep_clause {n : Nat} (off : Nat) (s : DAGResStep n) :
    (shiftDAGStep off s).clause = s.clause := by
  cases s <;> rfl

private theorem shiftDAGStep_valid {n : Nat} {cnf : CNF n} {pref prev : List (Clause n)}
    {s : DAGResStep n} (hv : s.isValid cnf prev = true) :
    (shiftDAGStep pref.length s).isValid cnf (pref ++ prev) = true := by
  let p := pref ++ prev
  cases s with
  | axiomClause c => exact hv
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hv; cases hv
      · rw [hget] at hv
        have hlt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
        have hget' : p[pref.length + idx]? = some c₀ := by
          dsimp only [p]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact hget
        dsimp only [shiftDAGStep, DAGResStep.isValid, p]
        rw [hget']
        exact hv
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          have hL' : p[pref.length + iL]? = some cL := by
            dsimp only [p]
            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            exact hL
          have hR' : p[pref.length + iR]? = some cR := by
            dsimp only [p]
            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            exact hR
          dsimp only [shiftDAGStep, DAGResStep.isValid, p]
          rw [hL', hR']
          exact hv

private theorem dagStepsValid_append {n : Nat} {cnf : CNF n} {s₁ s₂ : List (DAGResStep n)} :
    ∀ {prev : List (Clause n)},
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp only [List.nil_append, dagStepsValid, List.map_nil, List.append_nil, Bool.true_and]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
        List.singleton_append, Bool.and_assoc]
      rfl

private theorem dagStepsValid_shift {n : Nat} {cnf : CNF n} (pref : List (Clause n))
    (ss : List (DAGResStep n)) :
    ∀ {prev : List (Clause n)}, dagStepsValid cnf prev ss = true →
      dagStepsValid cnf (pref ++ prev) (ss.map (shiftDAGStep pref.length)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
      refine ⟨shiftDAGStep_valid hv.1, ?_⟩
      have h := ih hv.2
      rwa [← List.append_assoc, ← shiftDAGStep_clause] at h

/-- Width of a `TreeResTree n`. -/
def treeResWidth {n : Nat} : TreeResTree n → Nat
  | .leaf c => clauseWidth c
  | .resolve _ c l r => max (clauseWidth c) (max (treeResWidth l) (treeResWidth r))

/-- Linearize a `TreeResTree n` into a post-order sequence of `DAGResStep n`s. -/
def treeResToDAGSteps {n : Nat} : TreeResTree n → List (DAGResStep n)
  | .leaf c => [.axiomClause c]
  | .resolve v c l r =>
      let sl := treeResToDAGSteps l
      let sr := treeResToDAGSteps r
      sl ++ sr.map (shiftDAGStep sl.length) ++ [.resolve v (sl.length - 1) (sl.length + sr.length - 1) c]

/-- Number of DAG steps emitted by `treeResToDAGSteps t` equals `t.size`. -/
theorem treeResToDAGSteps_length {n : Nat} (t : TreeResTree n) :
    (treeResToDAGSteps t).length = t.size := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ l r ihL ihR =>
      simp only [treeResToDAGSteps, List.length_append, List.length_map, List.length_cons,
        List.length_nil, TreeResTree.size, ihL, ihR]
      omega

/-- `treeResToDAGSteps t` is always nonempty. -/
theorem treeResToDAGSteps_ne_nil {n : Nat} (t : TreeResTree n) :
    treeResToDAGSteps t ≠ [] := by
  intro h
  have hl := congrArg List.length h
  rw [treeResToDAGSteps_length] at hl
  cases t with
  | leaf _ => cases hl
  | resolve _ _ _ _ => simp only [TreeResTree.size, List.length_nil] at hl; clear * - hl; omega

/-- The final step of `treeResToDAGSteps t` derives `t.rootClause`. -/
theorem treeResToDAGSteps_getLast {n : Nat} (t : TreeResTree n) :
    ((treeResToDAGSteps t).getLast (treeResToDAGSteps_ne_nil t)).clause = t.rootClause := by
  cases t with
  | leaf c => rfl
  | resolve v c l r =>
      simp only [treeResToDAGSteps, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_singleton, DAGResStep.clause, TreeResTree.rootClause]

/-- Linearizing `TreeResTree` via `treeResToDAGSteps` preserves width exactly (`treeResWidth t`). -/
theorem treeResToDAGSteps_width {n : Nat} (t : TreeResTree n) :
    dagStepsWidth (treeResToDAGSteps t) = treeResWidth t := by
  apply Nat.le_antisymm
  · refine dagStepsWidth_le_of_all fun s hs => ?_
    induction t generalizing s with
    | leaf c =>
        simp only [treeResToDAGSteps, List.mem_singleton] at hs
        subst hs; exact Nat.le_refl _
    | resolve v c l r ihL ihR =>
        simp only [treeResToDAGSteps, List.mem_append, List.mem_map, List.mem_singleton,
          treeResWidth] at hs
        rcases hs with (hl | ⟨s', hs', rfl⟩) | rfl
        · exact Nat.le_trans (ihL s hl) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        · rw [shiftDAGStep_clause]
          exact Nat.le_trans (ihR s' hs') (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        · exact Nat.le_max_left _ _
  · induction t with
    | leaf c =>
        exact clauseWidth_le_dagStepsWidth (s := .axiomClause c)
          (by simp only [treeResToDAGSteps, List.mem_singleton])
    | resolve v c l r ihL ihR =>
        simp only [treeResWidth, Nat.max_le]
        refine ⟨?_, ?_, ?_⟩
        · exact clauseWidth_le_dagStepsWidth
            (s := .resolve v ((treeResToDAGSteps l).length - 1)
              ((treeResToDAGSteps l).length + (treeResToDAGSteps r).length - 1) c)
            (List.mem_append_right _ List.mem_cons_self)
        · refine Nat.le_trans ihL (dagStepsWidth_le_of_all fun s hs => ?_)
          exact clauseWidth_le_dagStepsWidth
            (List.mem_append_left _ (List.mem_append_left _ hs))
        · refine Nat.le_trans ihR (dagStepsWidth_le_of_all fun s hs => ?_)
          have hmem : shiftDAGStep (treeResToDAGSteps l).length s ∈
              treeResToDAGSteps (.resolve v c l r) :=
            List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
          simpa only [shiftDAGStep_clause] using clauseWidth_le_dagStepsWidth hmem

private theorem treeResToDAGSteps_valid {n : Nat} {cnf : CNF n} (t : TreeResTree n)
    (ht : t.isValid cnf = true) :
    dagStepsValid cnf [] (treeResToDAGSteps t) = true := by
  induction t with
  | leaf c =>
      simp only [TreeResTree.isValid] at ht
      simp only [treeResToDAGSteps, dagStepsValid, DAGResStep.isValid, ht, Bool.and_self]
  | resolve v c l r ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, hltL⟩, hltR⟩, hsubL⟩, hsubR⟩ := ht
      have hL := ihL hlv
      have hR := ihR hrv
      let sl := treeResToDAGSteps l
      let sr := treeResToDAGSteps r
      let pL := sl.map DAGResStep.clause
      let pR := (sr.map (shiftDAGStep sl.length)).map DAGResStep.clause
      let pLR := pL ++ pR
      have hlenL : pL.length = sl.length := List.length_map _
      have hlenR : pR.length = sr.length := by rw [List.length_map, List.length_map]
      have hpL_ne : pL ≠ [] := fun h => treeResToDAGSteps_ne_nil l (List.map_eq_nil_iff.mp h)
      have hpR_ne : pR ≠ [] := fun h =>
        treeResToDAGSteps_ne_nil r (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp h))
      have hgetL : pLR[sl.length - 1]? = some l.rootClause := by
        have hlt : sl.length - 1 < pL.length := by
          rw [hlenL]; exact Nat.sub_lt (List.length_pos_of_ne_nil (treeResToDAGSteps_ne_nil l)) Nat.one_pos
        dsimp only [pLR]
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
        congr 1
        have hlast : pL[sl.length - 1]'hlt = pL.getLast hpL_ne := by
          rw [List.getLast_eq_getElem hpL_ne]; simp only [hlenL]
        rw [hlast]
        dsimp only [pL]
        rw [List.getLast_map]
        exact treeResToDAGSteps_getLast l
      have hgetR : pLR[sl.length + sr.length - 1]? = some r.rootClause := by
        have hposR : 0 < pR.length := List.length_pos_of_ne_nil hpR_ne
        have hge : pL.length ≤ sl.length + sr.length - 1 := by rw [hlenL, hlenR] at *; omega
        have hlt : sl.length + sr.length - 1 - pL.length < pR.length := by rw [hlenL, hlenR] at *; omega
        dsimp only [pLR]
        rw [List.getElem?_append_right hge, List.getElem?_eq_getElem hlt]
        congr 1
        have hidx : sl.length + sr.length - 1 - pL.length = pR.length - 1 := by rw [hlenL, hlenR]; omega
        have hlast : pR[sl.length + sr.length - 1 - pL.length]'hlt = pR.getLast hpR_ne := by
          rw [List.getLast_eq_getElem hpR_ne]; simp only [hidx]
        rw [hlast]
        have hpR_eq : pR = sr.map DAGResStep.clause := by
          dsimp only [pR]; rw [List.map_map]
          congr 1; funext x; exact shiftDAGStep_clause sl.length x
        simp only [hpR_eq]
        rw [List.getLast_map]
        exact treeResToDAGSteps_getLast r
      have hR_shift : dagStepsValid cnf pL (sr.map (shiftDAGStep sl.length)) = true := by
        have h := dagStepsValid_shift pL sr (prev := []) hR
        rwa [hlenL, List.append_nil] at h
      dsimp only [treeResToDAGSteps]
      rw [dagStepsValid_append, dagStepsValid_append, List.nil_append, List.map_append,
        Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hL, hR_shift⟩, ?_⟩
      change dagStepsValid cnf pLR [.resolve v (sl.length - 1) (sl.length + sr.length - 1) c] = true
      simp only [dagStepsValid, Bool.and_true, DAGResStep.isValid, hgetL, hgetR,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      exact ⟨⟨⟨hltL, hltR⟩, hsubL⟩, hsubR⟩

/-- **Embedding `TreeResProof` into `DAGResProof`:**
Every `TreeResProof cnf` linearizes into a `DAGResProof cnf` of exact size `t.tree.size`
and exact width `treeResWidth t.tree`. -/
def treeResToDAGRes {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) : DAGResProof cnf where
  steps := treeResToDAGSteps t.tree
  valid := treeResToDAGSteps_valid t.tree t.valid
  nonempty := treeResToDAGSteps_ne_nil t.tree
  last_nil := by rw [treeResToDAGSteps_getLast, t.root_nil]

/-- Existence form of `TreeResProof` embedding into `DAGResProof` preserving size bound and width. -/
theorem treeRes_embeds_in_dagRes {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) :
    ∃ π : DAGResProof cnf, π.size ≤ t.tree.size ∧ π.width = treeResWidth t.tree :=
  ⟨treeResToDAGRes t, Nat.le_of_eq (treeResToDAGSteps_length t.tree),
    treeResToDAGSteps_width t.tree⟩

/-! ## Section 2: Ben-Sasson–Wigderson (`2001`) Width-to-Size Theorems -/

/-- Complement literal `⟨l.var, !l.sign⟩`. -/
def negLit {n : Nat} (l : Lit n) : Lit n :=
  ⟨l.var, !l.sign⟩

/-- Involution identity `negLit (negLit l) = l`. -/
@[simp] theorem negLit_negLit {n : Nat} (l : Lit n) : negLit (negLit l) = l := by
  rcases l with ⟨v, (_ | _)⟩ <;> rfl

/-- `negLit` preserves the underlying variable index. -/
@[simp] theorem negLit_var {n : Nat} (l : Lit n) : (negLit l).var = l.var := rfl

/-- No literal equals its own negation (`negLit l ≠ l`). -/
theorem negLit_ne_self {n : Nat} (l : Lit n) : negLit l ≠ l := by
  intro h
  rcases l with ⟨v, (_ | _)⟩ <;> cases h

/-- Restrict `cnf` by setting literal `l = true`: delete clauses containing `l` and
remove `negLit l` from remaining clauses. -/
def restrictedCNF {n : Nat} (cnf : CNF n) (l : Lit n) : CNF n :=
  (cnf.filter (fun c => decide (l ∉ c))).map
    (fun c => c.filter (fun x => decide (x ≠ negLit l)))

/-- Membership characterization for `restrictedCNF cnf l`. -/
theorem mem_restrictedCNF_iff {n : Nat} {cnf : CNF n} {l : Lit n} {c' : Clause n} :
    c' ∈ restrictedCNF cnf l ↔
      ∃ c ∈ cnf, l ∉ c ∧ c' = c.filter (fun x => decide (x ≠ negLit l)) := by
  simp only [restrictedCNF, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc, hnl⟩, rfl⟩; exact ⟨c, hc, hnl, rfl⟩
  · rintro ⟨c, hc, hnl, rfl⟩; exact ⟨c, ⟨hc, hnl⟩, rfl⟩

/-- Restricting a CNF never increases `cnfWidth`. -/
theorem restrictedCNF_width_le {n : Nat} (cnf : CNF n) (l : Lit n) :
    cnfWidth (restrictedCNF cnf l) ≤ cnfWidth cnf := by
  refine cnfWidth_le_of_all fun c' hc' => ?_
  obtain ⟨c, hc, _, rfl⟩ := mem_restrictedCNF_iff.mp hc'
  exact Nat.le_trans (clauseWidth_filter_le c _) (clauseWidth_le_cnfWidth hc)

/-- Predicate asserting every literal of clause `c` uses a variable in `S`. -/
def VarsIn {n : Nat} (S : List (Fin n)) (c : Clause n) : Prop :=
  ∀ lt ∈ c, lt.var ∈ S

/-- Predicate asserting every clause of `cnf` uses only variables in `S`. -/
def CNFVarsIn {n : Nat} (S : List (Fin n)) (cnf : CNF n) : Prop :=
  ∀ c ∈ cnf, VarsIn S c

/-- Predicate asserting every derived clause in `steps` uses only variables in `S`. -/
def StepsVarsIn {n : Nat} (S : List (Fin n)) (steps : List (DAGResStep n)) : Prop :=
  ∀ s ∈ steps, VarsIn S s.clause

/-- Restricting `cnf` by `l` eliminates `l.var` from `CNFVarsIn`. -/
theorem restrictedCNF_varsIn {n : Nat} {S : List (Fin n)} {cnf : CNF n} (l : Lit n)
    (hS : CNFVarsIn S cnf) :
    CNFVarsIn (S.filter (fun v => decide (v ≠ l.var))) (restrictedCNF cnf l) := by
  intro c' hc' x hx
  obtain ⟨c, hc, hnl, rfl⟩ := mem_restrictedCNF_iff.mp hc'
  obtain ⟨hx_c, hne_neg⟩ := List.mem_filter.mp hx
  have hne : x ≠ negLit l := of_decide_eq_true hne_neg
  have hne_l : x ≠ l := fun heq => hnl (heq ▸ hx_c)
  have hvar : x.var ≠ l.var := by
    intro hv
    rcases x with ⟨vx, sx⟩; rcases l with ⟨vl, sl⟩
    dsimp only at hv; subst hv
    cases sx <;> cases sl
    · exact hne_l rfl
    · exact hne rfl
    · exact hne rfl
    · exact hne_l rfl
  exact List.mem_filter.mpr ⟨hS c hc x hx_c, decide_eq_true hvar⟩

/-- Filtering `negLit l` from a clause `c` with `l ∉ c` eliminates `l.var` from `VarsIn`. -/
theorem varsIn_filter_erase {n : Nat} {S : List (Fin n)} {c : Clause n} {l : Lit n}
    (hS : VarsIn S c) (hnl : l ∉ c) :
    VarsIn (S.filter (fun v => decide (v ≠ l.var))) (c.filter (fun x => decide (x ≠ negLit l))) := by
  intro x hx
  obtain ⟨hx_c, hne_neg⟩ := List.mem_filter.mp hx
  have hne : x ≠ negLit l := of_decide_eq_true hne_neg
  have hne_l : x ≠ l := fun heq => hnl (heq ▸ hx_c)
  have hvar : x.var ≠ l.var := by
    intro hv
    rcases x with ⟨vx, sx⟩; rcases l with ⟨vl, sl⟩
    dsimp only at hv; subst hv
    cases sx <;> cases sl
    · exact hne_l rfl
    · exact hne rfl
    · exact hne rfl
    · exact hne_l rfl
  exact List.mem_filter.mpr ⟨hS x hx_c, decide_eq_true hvar⟩

/-- Filtering an element `a ∈ S` out of `S` strictly reduces list length by at least `1`. -/
theorem length_filter_ne_lt {α : Type} [DecidableEq α] (S : List α) {a : α} (ha : a ∈ S) :
    (S.filter (fun v => decide (v ≠ a))).length + 1 ≤ S.length := by
  induction S with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.succ_le_succ (List.length_filter_le _ _)
      · have ih' := ih hmem
        split_ifs
        · simp only [List.length_cons]; omega
        · omega

/-- Find the original clause in `cnf` generating `c' ∈ restrictedCNF cnf l`. -/
def findOrigin {n : Nat} (cnf : CNF n) (l : Lit n) (c' : Clause n) : Clause n :=
  match cnf.find? (fun c => decide (l ∉ c) && decide (c.filter (fun x => decide (x ≠ negLit l)) = c')) with
  | some c => c
  | none => c'

/-- Specification of `findOrigin`: locates a clause in `cnf` not containing `l` whose restriction equals `c'`. -/
theorem findOrigin_spec {n : Nat} {cnf : CNF n} {l : Lit n} {c' : Clause n}
    (hc' : c' ∈ restrictedCNF cnf l) :
    findOrigin cnf l c' ∈ cnf ∧ l ∉ findOrigin cnf l c' ∧
      (findOrigin cnf l c').filter (fun x => decide (x ≠ negLit l)) = c' := by
  obtain ⟨c₀, hc₀, hnl₀, rfl⟩ := mem_restrictedCNF_iff.mp hc'
  dsimp only [findOrigin]
  cases hf : cnf.find? (fun c => decide (l ∉ c) &&
      decide (c.filter (fun x => decide (x ≠ negLit l)) = c₀.filter (fun x => decide (x ≠ negLit l)))) with
  | some c =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      exact ⟨hmem, hpred.1, hpred.2⟩
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf c₀ hc₀
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hnone
      exact hnone hnl₀ trivial

/-! ### Restricting a General `DAGResProof` -/

/-- Transform a single `DAGResStep` under literal restriction `l = true` using the index map `mapped`. -/
def restrictStepEmit {n : Nat} (l : Lit n) (origPrev : List (Clause n))
    (mapped : List (Option Nat)) (s : DAGResStep n) : DAGResStep n :=
  let c' := s.clause.filter (fun x => decide (x ≠ negLit l))
  match s with
  | .axiomClause _ => .axiomClause c'
  | .weaken idx _ =>
      match mapped[idx]? with
      | some (some j) => .weaken j c'
      | _ => .weaken 0 c'
  | .resolve v iL iR _ =>
      let cL := origPrev[iL]?.getD []
      let cR := origPrev[iR]?.getD []
      match mapped[iL]?, mapped[iR]? with
      | some (some jL), some (some jR) =>
          if decide (⟨v, true⟩ ∈ cL.filter (fun x => decide (x ≠ negLit l))) then
            if decide (⟨v, false⟩ ∈ cR.filter (fun x => decide (x ≠ negLit l))) then
              .resolve v jL jR c'
            else .weaken jR c'
          else .weaken jL c'
      | some none, some (some jR) => .weaken jR c'
      | some (some jL), some none => .weaken jL c'
      | _, _ => .weaken 0 c'

/-- Clause derived by `restrictStepEmit` is `s.clause` with `negLit l` removed. -/
@[simp] theorem restrictStepEmit_clause {n : Nat} (l : Lit n) (origPrev : List (Clause n))
    (mapped : List (Option Nat)) (s : DAGResStep n) :
    (restrictStepEmit l origPrev mapped s).clause =
      s.clause.filter (fun x => decide (x ≠ negLit l)) := by
  cases s with
  | axiomClause c => rfl
  | weaken idx c =>
      dsimp only [restrictStepEmit]
      cases mapped[idx]? with
      | none => rfl
      | some o => cases o <;> rfl
  | resolve v iL iR c =>
      dsimp only [restrictStepEmit]
      cases mapped[iL]? with
      | none => cases mapped[iR]? <;> rfl
      | some oL =>
          cases oL with
          | none =>
              cases mapped[iR]? with
              | none => rfl
              | some oR => cases oR <;> rfl
          | some jL =>
              cases mapped[iR]? with
              | none => rfl
              | some oR =>
                  cases oR with
                  | none => rfl
                  | some jR => dsimp only; split_ifs <;> rfl

/-- Tail-recursive worker restricting a sequence of `DAGResStep`s under `l = true`. -/
def restrictStepsAux {n : Nat} (l : Lit n) :
    List (Clause n) → List (Option Nat) → List (DAGResStep n) →
    List (DAGResStep n) → List (DAGResStep n)
  | _, _, acc, [] => acc
  | origPrev, mapped, acc, s :: ss =>
      if l ∈ s.clause then
        restrictStepsAux l (origPrev ++ [s.clause]) (mapped ++ [none]) acc ss
      else
        let newStep := restrictStepEmit l origPrev mapped s
        restrictStepsAux l (origPrev ++ [s.clause]) (mapped ++ [some acc.length])
          (acc ++ [newStep]) ss

/-- Restrict an entire list of `DAGResStep`s under `l = true`, dropping satisfied clauses and shortening others. -/
def restrictSteps {n : Nat} (l : Lit n) (steps : List (DAGResStep n)) : List (DAGResStep n) :=
  restrictStepsAux l [] [] [] steps

private theorem restrictStepsAux_clauses {n : Nat} (l : Lit n) :
    ∀ (origPrev : List (Clause n)) (mapped : List (Option Nat))
      (acc ss : List (DAGResStep n)),
      (restrictStepsAux l origPrev mapped acc ss).map DAGResStep.clause =
        acc.map DAGResStep.clause ++
          (ss.filter (fun s => decide (l ∉ s.clause))).map
            (fun s => s.clause.filter (fun x => decide (x ≠ negLit l))) := by
  intro origPrev mapped acc ss
  induction ss generalizing origPrev mapped acc with
  | nil => exact (List.append_nil _).symm
  | cons s ss ih =>
      dsimp only [restrictStepsAux]
      split_ifs with hmem
      · rw [ih]
        have hd : decide (l ∉ s.clause) = false := decide_eq_false (fun h => h hmem)
        simp only [List.filter_cons, hd, Bool.false_eq_true, ↓reduceIte]
      · rw [ih]
        simp only [List.map_append, List.map_cons, List.map_nil, restrictStepEmit_clause,
          List.filter_cons, decide_eq_true hmem, ↓reduceIte, List.append_assoc, List.cons_append,
          List.nil_append]

/-- Exact list of clauses produced by `restrictSteps l steps`. -/
theorem restrictSteps_clauses {n : Nat} (l : Lit n) (steps : List (DAGResStep n)) :
    (restrictSteps l steps).map DAGResStep.clause =
      (steps.filter (fun s => decide (l ∉ s.clause))).map
        (fun s => s.clause.filter (fun x => decide (x ≠ negLit l))) :=
  restrictStepsAux_clauses l [] [] [] steps

/-- Restricting a proof never increases its step count. -/
theorem restrictSteps_length_le {n : Nat} (l : Lit n) (steps : List (DAGResStep n)) :
    (restrictSteps l steps).length ≤ steps.length := by
  have h := congrArg List.length (restrictSteps_clauses l steps)
  simp only [List.length_map] at h
  rw [h]
  exact List.length_filter_le _ _

/-- `restrictSteps l` eliminates `l.var` from `StepsVarsIn`. -/
theorem restrictSteps_varsIn {n : Nat} {S : List (Fin n)} {steps : List (DAGResStep n)}
    (l : Lit n) (hS : StepsVarsIn S steps) :
    StepsVarsIn (S.filter (fun v => decide (v ≠ l.var))) (restrictSteps l steps) := by
  intro s hs
  have hcmem : s.clause ∈ (restrictSteps l steps).map DAGResStep.clause :=
    List.mem_map.mpr ⟨s, hs, rfl⟩
  rw [restrictSteps_clauses] at hcmem
  obtain ⟨s₀, hs₀, heq⟩ := List.mem_map.mp hcmem
  obtain ⟨hs₀_in, hnl⟩ := List.mem_filter.mp hs₀
  rw [← heq]
  exact varsIn_filter_erase (hS s₀ hs₀_in) (of_decide_eq_true hnl)

/-- Loop invariant tracking clause correspondence between original and restricted DAG steps. -/
def RestrictInv {n : Nat} (l : Lit n) (origPrev : List (Clause n))
    (mapped : List (Option Nat)) (acc : List (DAGResStep n)) : Prop :=
  mapped.length = origPrev.length ∧
  ∀ i (hi : i < origPrev.length),
    match mapped[i]? with
    | some none => l ∈ origPrev[i]
    | some (some j) =>
        j < acc.length ∧ l ∉ origPrev[i] ∧
        (acc[j]?.map DAGResStep.clause) =
          some (origPrev[i].filter (fun x => decide (x ≠ negLit l)))
    | none => False

private theorem restrictStepEmit_valid {n : Nat} {cnf : CNF n} {l : Lit n}
    {origPrev : List (Clause n)} {mapped : List (Option Nat)} {acc : List (DAGResStep n)}
    {s : DAGResStep n}
    (hinv : RestrictInv l origPrev mapped acc)
    (hs : s.isValid cnf origPrev = true)
    (hnl : l ∉ s.clause) :
    (restrictStepEmit l origPrev mapped s).isValid (restrictedCNF cnf l)
      (acc.map DAGResStep.clause) = true := by
  let accP := acc.map DAGResStep.clause
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      exact decide_eq_true (mem_restrictedCNF_iff.mpr ⟨c, hc, hnl, rfl⟩)
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hs
      rcases hget : origPrev[idx]? with _ | c₀
      · rw [hget] at hs; cases hs
      · rw [hget] at hs
        have hlt : idx < origPrev.length := (List.getElem?_eq_some_iff.mp hget).1
        have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt0 =>
          of_decide_eq_true (List.all_eq_true.mp hs lt hlt0)
        have hc₀_eq : origPrev[idx] = c₀ := by
          rw [List.getElem?_eq_some_iff] at hget; exact hget.2
        have hi := hinv.2 idx hlt
        rw [hc₀_eq] at hi
        rcases hm : mapped[idx]? with _ | o
        · rw [hm] at hi; cases hi
        · rw [hm] at hi
          rcases o with _ | j
          · exact False.elim (hnl (hsub l hi))
          · obtain ⟨_, _, hacc⟩ := hi
            dsimp only [restrictStepEmit]
            rw [hm]
            dsimp only [DAGResStep.isValid]
            rw [List.getElem?_map, hacc]
            refine List.all_eq_true.mpr fun lt hltf => ?_
            obtain ⟨hlt0, hne⟩ := List.mem_filter.mp hltf
            exact decide_eq_true (List.mem_filter.mpr ⟨hsub lt hlt0, hne⟩)
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hs
      rcases hL : origPrev[iL]? with _ | cL
      · rw [hL] at hs; cases hs
      · rcases hR : origPrev[iR]? with _ | cR
        · rw [hL, hR] at hs; cases hs
        · rw [hL, hR] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
          obtain ⟨⟨⟨hvT, hvF⟩, hsubL⟩, hsubR⟩ := hs
          have hltL : iL < origPrev.length := (List.getElem?_eq_some_iff.mp hL).1
          have hltR : iR < origPrev.length := (List.getElem?_eq_some_iff.mp hR).1
          have hcL_eq : origPrev[iL] = cL := (List.getElem?_eq_some_iff.mp hL).2
          have hcR_eq : origPrev[iR] = cR := (List.getElem?_eq_some_iff.mp hR).2
          have hiL := hinv.2 iL hltL
          have hiR := hinv.2 iR hltR
          rw [hcL_eq] at hiL
          rw [hcR_eq] at hiR
          dsimp only [restrictStepEmit]
          rw [hL, hR]
          dsimp only [Option.getD]
          rcases hmL : mapped[iL]? with _ | oL <;> [ (rw [hmL] at hiL; exact False.elim hiL); skip ]
          rcases hmR : mapped[iR]? with _ | oR <;> [ (rw [hmR] at hiR; exact False.elim hiR); skip ]
          rw [hmL] at hiL; rw [hmR] at hiR
          have h_weaken_L : ⟨v, true⟩ ∉ cL.filter (fun x => decide (x ≠ negLit l)) →
              ∀ lt ∈ cL.filter (fun x => decide (x ≠ negLit l)),
                lt ∈ c.filter (fun x => decide (x ≠ negLit l)) := fun hnT lt hmem => by
            obtain ⟨hlt, hne⟩ := List.mem_filter.mp hmem
            rcases hsubL lt hlt with rfl | hinc
            · exact False.elim (hnT hmem)
            · exact List.mem_filter.mpr ⟨hinc, hne⟩
          have h_weaken_R : ⟨v, false⟩ ∉ cR.filter (fun x => decide (x ≠ negLit l)) →
              ∀ lt ∈ cR.filter (fun x => decide (x ≠ negLit l)),
                lt ∈ c.filter (fun x => decide (x ≠ negLit l)) := fun hnF lt hmem => by
            obtain ⟨hlt, hne⟩ := List.mem_filter.mp hmem
            rcases hsubR lt hlt with rfl | hinc
            · exact False.elim (hnF hmem)
            · exact List.mem_filter.mpr ⟨hinc, hne⟩
          cases oL with
          | none =>
              have hlT : l = ⟨v, true⟩ := by
                rcases hsubL l hiL with heq | hinc
                · exact heq
                · exact False.elim (hnl hinc)
              cases oR with
              | none =>
                  have hlF : l = ⟨v, false⟩ := by
                    rcases hsubR l hiR with heq | hinc
                    · exact heq
                    · exact False.elim (hnl hinc)
                  rw [hlT] at hlF; cases hlF
              | some jR =>
                  obtain ⟨_, _, haccR⟩ := hiR
                  have hnF : ⟨v, false⟩ ∉ cR.filter (fun x => decide (x ≠ negLit l)) := by
                    intro hmem
                    have hne : (⟨v, false⟩ : Lit n) ≠ negLit l :=
                      of_decide_eq_true (List.mem_filter.mp hmem).2
                    apply hne
                    rw [hlT]; rfl
                  dsimp only [DAGResStep.isValid]
                  rw [List.getElem?_map, haccR]
                  exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (h_weaken_R hnF lt hlt)
          | some jL =>
              obtain ⟨_, _, haccL⟩ := hiL
              cases oR with
              | none =>
                  have hlF : l = ⟨v, false⟩ := by
                    rcases hsubR l hiR with heq | hinc
                    · exact heq
                    · exact False.elim (hnl hinc)
                  have hnT : ⟨v, true⟩ ∉ cL.filter (fun x => decide (x ≠ negLit l)) := by
                    intro hmem
                    have hne : (⟨v, true⟩ : Lit n) ≠ negLit l :=
                      of_decide_eq_true (List.mem_filter.mp hmem).2
                    apply hne
                    rw [hlF]; rfl
                  dsimp only [DAGResStep.isValid]
                  rw [List.getElem?_map, haccL]
                  exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (h_weaken_L hnT lt hlt)
              | some jR =>
                  obtain ⟨_, _, haccR⟩ := hiR
                  by_cases hcT : ⟨v, true⟩ ∈ cL.filter (fun x => decide (x ≠ negLit l))
                  · simp only [decide_eq_true hcT, ↓reduceIte]
                    by_cases hcF : ⟨v, false⟩ ∈ cR.filter (fun x => decide (x ≠ negLit l))
                    · simp only [decide_eq_true hcF, ↓reduceIte, DAGResStep.isValid]
                      rw [List.getElem?_map, List.getElem?_map, haccL, haccR]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                      refine ⟨⟨⟨hcT, hcF⟩, ?_⟩, ?_⟩
                      · intro lt hmem
                        obtain ⟨hlt, hne⟩ := List.mem_filter.mp hmem
                        rcases hsubL lt hlt with heq | hinc
                        · exact Or.inl heq
                        · exact Or.inr (List.mem_filter.mpr ⟨hinc, hne⟩)
                      · intro lt hmem
                        obtain ⟨hlt, hne⟩ := List.mem_filter.mp hmem
                        rcases hsubR lt hlt with heq | hinc
                        · exact Or.inl heq
                        · exact Or.inr (List.mem_filter.mpr ⟨hinc, hne⟩)
                    · simp only [decide_eq_false hcF, Bool.false_eq_true, ↓reduceIte, DAGResStep.isValid]
                      rw [List.getElem?_map, haccR]
                      exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (h_weaken_R hcF lt hlt)
                  · simp only [decide_eq_false hcT, Bool.false_eq_true, ↓reduceIte, DAGResStep.isValid]
                    rw [List.getElem?_map, haccL]
                    exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (h_weaken_L hcT lt hlt)

private theorem restrictStepsAux_valid {n : Nat} {cnf : CNF n} (l : Lit n) :
    ∀ (ss : List (DAGResStep n)) (origPrev : List (Clause n)) (mapped : List (Option Nat)) (acc : List (DAGResStep n)),
      RestrictInv l origPrev mapped acc →
      dagStepsValid (restrictedCNF cnf l) [] acc = true →
      dagStepsValid cnf origPrev ss = true →
      dagStepsValid (restrictedCNF cnf l) [] (restrictStepsAux l origPrev mapped acc ss) = true := by
  intro ss
  induction ss with
  | nil =>
      intro origPrev mapped acc _ hacc _
      exact hacc
  | cons s ss ih =>
      intro origPrev mapped acc hinv hacc hss
      simp only [dagStepsValid, Bool.and_eq_true] at hss
      dsimp only [restrictStepsAux]
      split_ifs with hmem
      · refine ih (origPrev ++ [s.clause]) (mapped ++ [none]) acc ?_ hacc hss.2
        refine ⟨by rw [List.length_append, List.length_append, List.length_singleton,
          List.length_singleton, hinv.1], fun i hi => ?_⟩
        rw [List.length_append, List.length_singleton] at hi
        let orig' := origPrev ++ [s.clause]
        let map' := mapped ++ [none]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · have hprev_i : orig'[i] = origPrev[i] := List.getElem_append_left hlt
          have hm_i : map'[i]? = mapped[i]? := List.getElem?_append_left (by rw [hinv.1]; exact hlt)
          change (match map'[i]? with | some none => l ∈ orig'[i] | some (some j) => _ | none => False)
          rw [hm_i, hprev_i]
          exact hinv.2 i hlt
        · subst heq
          have hm_i : map'[origPrev.length]? = some none := by
            dsimp only [map']
            rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self]
            rfl
          have hprev_i : orig'[origPrev.length] = s.clause := by
            dsimp only [orig']
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
          change (match map'[origPrev.length]? with | some none => l ∈ orig'[origPrev.length] | some (some j) => _ | none => False)
          rw [hm_i, hprev_i]
          exact hmem
      · let newStep := restrictStepEmit l origPrev mapped s
        have hstep_v := restrictStepEmit_valid hinv hss.1 hmem
        have hacc' : dagStepsValid (restrictedCNF cnf l) [] (acc ++ [newStep]) = true := by
          rw [dagStepsValid_append, List.nil_append, Bool.and_eq_true]
          exact ⟨hacc, by dsimp only [dagStepsValid]; rw [hstep_v]; rfl⟩
        refine ih (origPrev ++ [s.clause]) (mapped ++ [some acc.length]) (acc ++ [newStep]) ?_ hacc' hss.2
        refine ⟨by rw [List.length_append, List.length_append, List.length_singleton,
          List.length_singleton, hinv.1], fun i hi => ?_⟩
        rw [List.length_append, List.length_singleton] at hi
        let orig' := origPrev ++ [s.clause]
        let map' := mapped ++ [some acc.length]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · have hprev_i : orig'[i] = origPrev[i] := List.getElem_append_left hlt
          have hm_i : map'[i]? = mapped[i]? := List.getElem?_append_left (by rw [hinv.1]; exact hlt)
          change (match map'[i]? with | some none => l ∈ orig'[i] | some (some j) => _ | none => False)
          rw [hm_i, hprev_i]
          have hi0 := hinv.2 i hlt
          rcases hm0 : mapped[i]? with _ | o
          · rw [hm0] at hi0; cases hi0
          · rw [hm0] at hi0
            rcases o with _ | j
            · exact hi0
            · obtain ⟨hj, hnl, heq_c⟩ := hi0
              refine ⟨by rw [List.length_append, List.length_singleton]; omega, hnl, ?_⟩
              rw [List.getElem?_append_left hj]
              exact heq_c
        · subst heq
          have hm_i : map'[origPrev.length]? = some (some acc.length) := by
            dsimp only [map']
            rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self]
            rfl
          have hprev_i : orig'[origPrev.length] = s.clause := by
            dsimp only [orig']
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
          change (match map'[origPrev.length]? with | some none => l ∈ orig'[origPrev.length] | some (some j) => _ | none => False)
          rw [hm_i, hprev_i]
          refine ⟨by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, hmem, ?_⟩
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          dsimp only [List.getElem?_cons_zero, Option.map_some, newStep]
          exact congrArg some (restrictStepEmit_clause l origPrev mapped s)

/-- Restrict a valid `DAGResProof cnf` under `l = true` into a `DAGResProof (restrictedCNF cnf l)`. -/
def restrictProof {n : Nat} {cnf : CNF n} (l : Lit n) (π : DAGResProof cnf) :
    DAGResProof (restrictedCNF cnf l) where
  steps := restrictSteps l π.steps
  valid := restrictStepsAux_valid l π.steps [] [] []
    ⟨rfl, fun _ hi => by cases hi⟩ rfl π.valid
  nonempty := by
    intro hemp
    have hmap := congrArg (List.map DAGResStep.clause) hemp
    rw [restrictSteps_clauses, List.map_nil] at hmap
    have hlast : π.steps.getLast π.nonempty ∈
        π.steps.filter (fun s => decide (l ∉ s.clause)) :=
      List.mem_filter.mpr ⟨List.getLast_mem π.nonempty,
        decide_eq_true (by rw [π.last_nil]; exact fun h => by cases h)⟩
    have hne : (π.steps.filter (fun s => decide (l ∉ s.clause))).map
        (fun s => s.clause.filter (fun x => decide (x ≠ negLit l))) ≠ [] := by
      intro hz
      have hm : (π.steps.getLast π.nonempty).clause.filter (fun x => decide (x ≠ negLit l)) ∈
          (π.steps.filter (fun s => decide (l ∉ s.clause))).map
            (fun s => s.clause.filter (fun x => decide (x ≠ negLit l))) :=
        List.mem_map.mpr ⟨π.steps.getLast π.nonempty, hlast, rfl⟩
      rw [hz] at hm; cases hm
    exact hne hmap
  last_nil := by
    have hcl := restrictSteps_clauses l π.steps
    have hlast_mem : π.steps.getLast π.nonempty ∈
        π.steps.filter (fun s => decide (l ∉ s.clause)) :=
      List.mem_filter.mpr ⟨List.getLast_mem π.nonempty,
        decide_eq_true (by rw [π.last_nil]; exact fun h => by cases h)⟩
    have hf_ne : π.steps.filter (fun s => decide (l ∉ s.clause)) ≠ [] :=
      List.ne_nil_of_mem hlast_mem
    have hf_last : (π.steps.filter (fun s => decide (l ∉ s.clause))).getLast hf_ne =
        π.steps.getLast π.nonempty := by
      have h_eq : ∀ (xs : List (DAGResStep n)) (p : DAGResStep n → Bool) (hne : xs ≠ [])
          (hp : p (xs.getLast hne) = true) (hf : xs.filter p ≠ []),
          (xs.filter p).getLast hf = xs.getLast hne := by
        intro xs p
        induction xs with
        | nil => intro hne _ _; exact False.elim (hne rfl)
        | cons y ys ih =>
            intro hne hp hf
            cases ys with
            | nil =>
                have hpy : p y = true := hp
                have hfilt : [y].filter p = [y] := by
                  simp only [List.filter_cons, List.filter_nil, hpy, ↓reduceIte]
                have hf1 : [y] ≠ [] := List.cons_ne_nil _ _
                calc ([y].filter p).getLast hf = [y].getLast hf1 := by congr 1
                  _ = y := rfl
            | cons z zs =>
                have hne' : z :: zs ≠ [] := List.cons_ne_nil _ _
                have hp' : p ((z :: zs).getLast hne') = true := by
                  rwa [← List.getLast_cons hne']
                have hmem' : (z :: zs).getLast hne' ∈ (z :: zs).filter p :=
                  List.mem_filter.mpr ⟨List.getLast_mem hne', hp'⟩
                have hf' : (z :: zs).filter p ≠ [] := List.ne_nil_of_mem hmem'
                have ih' := ih hne' hp' hf'
                rw [List.getLast_cons hne']
                cases hpy : p y
                · have hfilt : (y :: z :: zs).filter p = (z :: zs).filter p := by
                    simp only [List.filter_cons, hpy, Bool.false_eq_true, ↓reduceIte]
                  calc ((y :: z :: zs).filter p).getLast hf = ((z :: zs).filter p).getLast hf' := by
                        congr 1
                    _ = (z :: zs).getLast hne' := ih'
                · have hfilt : (y :: z :: zs).filter p = y :: (z :: zs).filter p := by
                    simp only [List.filter_cons, hpy, ↓reduceIte]
                  have hf1 : y :: (z :: zs).filter p ≠ [] := List.cons_ne_nil _ _
                  calc ((y :: z :: zs).filter p).getLast hf =
                        (y :: (z :: zs).filter p).getLast hf1 := by congr 1
                    _ = ((z :: zs).filter p).getLast hf' := List.getLast_cons hf'
                    _ = (z :: zs).getLast hne' := ih'
      exact h_eq π.steps (fun s => decide (l ∉ s.clause)) π.nonempty
        (decide_eq_true (by rw [π.last_nil]; exact fun h => by cases h)) hf_ne
    have hmap_ne : (restrictSteps l π.steps).map DAGResStep.clause ≠ [] := by
      intro h; apply hf_ne
      have := congrArg List.length h
      rw [hcl, List.length_map] at this
      exact List.eq_nil_of_length_eq_zero this
    have hres_ne : restrictSteps l π.steps ≠ [] := fun h => hmap_ne (by rw [h, List.map_nil])
    calc ((restrictSteps l π.steps).getLast hres_ne).clause
        = ((restrictSteps l π.steps).map DAGResStep.clause).getLast hmap_ne := by
          rw [List.getLast_map]
      _ = ((π.steps.filter (fun s => decide (l ∉ s.clause))).map
            (fun s => s.clause.filter (fun x => decide (x ≠ negLit l)))).getLast
            (by rw [← hcl]; exact hmap_ne) := by
          congr 1
      _ = ((π.steps.filter (fun s => decide (l ∉ s.clause))).getLast hf_ne).clause.filter
            (fun x => decide (x ≠ negLit l)) := by
          rw [List.getLast_map]
      _ = (π.steps.getLast π.nonempty).clause.filter (fun x => decide (x ≠ negLit l)) := by
          rw [hf_last]
      _ = [] := by rw [π.last_nil]; rfl

/-! ### Lifting and Stitching Restricted Proofs -/

/-- Tail-recursive worker lifting a restricted proof back over `cnf` with `negLit l` restored. -/
def liftStepsAux {n : Nat} (cnf : CNF n) (l : Lit n) :
    List (DAGResStep n) → List Nat → List (DAGResStep n) → List (DAGResStep n)
  | [], _, acc => acc
  | s :: ss, mapped, acc =>
      match s with
      | .axiomClause c' =>
          let c := findOrigin cnf l c'
          let k := acc.length
          liftStepsAux cnf l ss (mapped ++ [k + 1])
            (acc ++ [.axiomClause c, .weaken k (c' ++ [negLit l])])
      | .weaken idx c' =>
          let k := acc.length
          liftStepsAux cnf l ss (mapped ++ [k])
            (acc ++ [.weaken (mapped[idx]?.getD 0) (c' ++ [negLit l])])
      | .resolve v iL iR c' =>
          let k := acc.length
          liftStepsAux cnf l ss (mapped ++ [k])
            (acc ++ [.resolve v (mapped[iL]?.getD 0) (mapped[iR]?.getD 0) (c' ++ [negLit l])])

/-- Lift restricted DAG steps over `restrictedCNF cnf l` back to derivations over `cnf`. -/
def liftSteps {n : Nat} (cnf : CNF n) (l : Lit n) (steps : List (DAGResStep n)) :
    List (DAGResStep n) :=
  liftStepsAux cnf l steps [] []

/-- Loop invariant for `liftStepsAux`: every lifted clause equals the restricted clause optionally extended by `negLit l`. -/
def LiftInv {n : Nat} (l : Lit n) (origPrev : List (Clause n))
    (mapped : List Nat) (acc : List (DAGResStep n)) : Prop :=
  mapped.length = origPrev.length ∧
  ∀ i (hi : i < origPrev.length),
    ∃ j, mapped[i]? = some j ∧ j < acc.length ∧
      (acc[j]?.map DAGResStep.clause) = some (origPrev[i] ++ [negLit l])

private theorem liftStepsAux_spec {n : Nat} (cnf : CNF n) (l : Lit n) :
    ∀ (ss : List (DAGResStep n)) (origPrev : List (Clause n))
      (mapped : List Nat) (acc : List (DAGResStep n)),
      LiftInv l origPrev mapped acc →
      dagStepsValid cnf [] acc = true →
      dagStepsValid (restrictedCNF cnf l) origPrev ss = true →
      ∀ (hss_ne : ss ≠ []),
        let res := liftStepsAux cnf l ss mapped acc
        res ≠ [] ∧
        dagStepsValid cnf [] res = true ∧
        (∀ s ∈ res, s ∈ acc ∨
          (∃ c ∈ cnf, s.clause = c) ∨
          (∃ s₀ ∈ ss, s.clause = s₀.clause ++ [negLit l])) ∧
        ∀ hne : res ≠ [],
          (res.getLast hne).clause = (ss.getLast hss_ne).clause ++ [negLit l] := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ _ _ hne; exact False.elim (hne rfl)
  | cons s ss ih =>
      intro origPrev mapped acc hinv hacc hss _
      simp only [dagStepsValid, Bool.and_eq_true] at hss
      have finish_of_step : ∀ (added : List (DAGResStep n)) (hne_add : added ≠ []),
          ((added.getLast hne_add).clause = s.clause ++ [negLit l]) →
          dagStepsValid cnf (acc.map DAGResStep.clause) added = true →
          (∀ a ∈ added, (∃ c ∈ cnf, a.clause = c) ∨ a.clause = s.clause ++ [negLit l]) →
          ∀ idxNew : Nat, ∀ (hidx_lt : idxNew < added.length),
          (added[idxNew]'hidx_lt).clause = s.clause ++ [negLit l] →
          let res := liftStepsAux cnf l ss (mapped ++ [acc.length + idxNew]) (acc ++ added)
          res ≠ [] ∧
          dagStepsValid cnf [] res = true ∧
          (∀ x ∈ res, x ∈ acc ∨ (∃ c ∈ cnf, x.clause = c) ∨
            (∃ s₀ ∈ s :: ss, x.clause = s₀.clause ++ [negLit l])) ∧
          ∀ hne : res ≠ [],
            (res.getLast hne).clause = ((s :: ss).getLast (List.cons_ne_nil _ _)).clause ++ [negLit l] := by
        intro added hne_add hlast_add hadd_v hadd_cl idxNew hidx_lt hcl_idx
        have hinv' : LiftInv l (origPrev ++ [s.clause]) (mapped ++ [acc.length + idxNew])
            (acc ++ added) := by
          refine ⟨by rw [List.length_append, List.length_append, List.length_singleton,
            List.length_singleton, hinv.1], fun i hi => ?_⟩
          rw [List.length_append, List.length_singleton] at hi
          let orig' := origPrev ++ [s.clause]
          let map' := mapped ++ [acc.length + idxNew]
          let acc' := acc ++ added
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · obtain ⟨j, hmj, hj_lt, hcj⟩ := hinv.2 i hlt
            refine ⟨j, ?_, by rw [List.length_append]; exact Nat.lt_of_lt_of_le hj_lt (Nat.le_add_right _ _), ?_⟩
            · rw [List.getElem?_append_left (by rw [hinv.1]; exact hlt)]; exact hmj
            · change (acc'[j]?.map DAGResStep.clause) = some (orig'[i] ++ [negLit l])
              dsimp only [acc', orig']
              rw [List.getElem?_append_left hj_lt, List.getElem_append_left hlt]
              exact hcj
          · subst heq
            refine ⟨acc.length + idxNew, ?_, by rw [List.length_append]; exact Nat.add_lt_add_left hidx_lt _, ?_⟩
            · rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self]; rfl
            · change (acc'[acc.length + idxNew]?.map DAGResStep.clause) =
                some (orig'[origPrev.length] ++ [negLit l])
              dsimp only [acc', orig']
              rw [List.getElem?_append_right (Nat.le_add_right acc.length _)]
              simp only [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hidx_lt, Option.map_some,
                hcl_idx, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        have hacc' : dagStepsValid cnf [] (acc ++ added) = true := by
          rw [dagStepsValid_append, List.nil_append, Bool.and_eq_true]
          exact ⟨hacc, hadd_v⟩
        have hcl' : ∀ a ∈ added, (∃ c ∈ cnf, a.clause = c) ∨
            (∃ s₀ ∈ s :: ss, a.clause = s₀.clause ++ [negLit l]) := fun a ha => by
          rcases hadd_cl a ha with h | h
          · exact Or.inl h
          · exact Or.inr ⟨s, List.mem_cons_self, h⟩
        cases ss with
        | nil =>
            dsimp only [liftStepsAux]
            have hne_res : acc ++ added ≠ [] := List.append_ne_nil_of_right_ne_nil acc hne_add
            refine ⟨hne_res, hacc', ?_, fun _ => ?_⟩
            · intro x hx
              rcases List.mem_append.mp hx with h | h
              · exact Or.inl h
              · exact Or.inr (hcl' x h)
            · rw [List.getLast_append_of_ne_nil _ hne_add, hlast_add]
              rfl
        | cons s2 ss2 =>
            obtain ⟨hne_r, hv_r, hmem_r, hlast_r⟩ :=
              ih (origPrev ++ [s.clause]) (mapped ++ [acc.length + idxNew]) (acc ++ added)
                hinv' hacc' hss.2 (List.cons_ne_nil _ _)
            refine ⟨hne_r, hv_r, ?_, fun hne => ?_⟩
            · intro x hx
              rcases hmem_r x hx with hx_acc | hcnf | ⟨s₀, hs₀, hcl₀⟩
              · rcases List.mem_append.mp hx_acc with h | h
                · exact Or.inl h
                · exact Or.inr (hcl' x h)
              · exact Or.inr (Or.inl hcnf)
              · exact Or.inr (Or.inr ⟨s₀, List.mem_cons_of_mem _ hs₀, hcl₀⟩)
            · rw [hlast_r hne, List.getLast_cons (List.cons_ne_nil _ _)]
      cases s with
      | axiomClause c' =>
          have hc' : c' ∈ restrictedCNF cnf l := of_decide_eq_true hss.1
          obtain ⟨hc_mem, _, hc_filt⟩ := findOrigin_spec hc'
          let c := findOrigin cnf l c'
          have hc_mem' : c ∈ cnf := hc_mem
          let added : List (DAGResStep n) := [.axiomClause c, .weaken acc.length (c' ++ [negLit l])]
          have hadd_v : dagStepsValid cnf (acc.map DAGResStep.clause) added = true := by
            simp only [added, dagStepsValid, DAGResStep.isValid, DAGResStep.clause,
              decide_eq_true hc_mem', Bool.and_true, Bool.true_and]
            let prev1 := acc.map DAGResStep.clause ++ [c]
            have hget : prev1[acc.length]? = some c := by
              dsimp only [prev1]
              rw [List.getElem?_append_right (by rw [List.length_map]),
                List.length_map, Nat.sub_self]
              rfl
            change (match prev1[acc.length]? with
              | none => false
              | some c₀ => c₀.all fun lt => decide (lt ∈ c' ++ [negLit l])) = true
            rw [hget]
            refine List.all_eq_true.mpr fun lt hlt => decide_eq_true ?_
            by_cases heq : lt = negLit l
            · exact List.mem_append_right _ (List.mem_singleton.mpr heq)
            · exact List.mem_append_left _ (hc_filt ▸ List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩)
          exact finish_of_step added (List.cons_ne_nil _ _) rfl hadd_v
            (fun a ha => by
              simp only [added, List.mem_cons, List.mem_nil_iff, or_false] at ha
              rcases ha with rfl | rfl
              · exact Or.inl ⟨c, hc_mem, rfl⟩
              · exact Or.inr rfl)
            1 (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) rfl
      | weaken idx c' =>
          dsimp only [DAGResStep.isValid] at hss
          rcases hget : origPrev[idx]? with _ | c₀
          · have hv := hss.1; rw [hget] at hv; cases hv
          · have hv := hss.1; rw [hget] at hv
            have hlt : idx < origPrev.length := (List.getElem?_eq_some_iff.mp hget).1
            have hc₀_eq : origPrev[idx] = c₀ := (List.getElem?_eq_some_iff.mp hget).2
            obtain ⟨j, hmj, _, hcj⟩ := hinv.2 idx hlt
            rw [hc₀_eq] at hcj
            have hsub : ∀ lt ∈ c₀, lt ∈ c' := fun lt hlt0 =>
              of_decide_eq_true (List.all_eq_true.mp hv lt hlt0)
            let added : List (DAGResStep n) := [.weaken j (c' ++ [negLit l])]
            have hadd_v : dagStepsValid cnf (acc.map DAGResStep.clause) added = true := by
              simp only [added, dagStepsValid, DAGResStep.isValid, List.getElem?_map, hcj, Bool.and_true]
              refine List.all_eq_true.mpr fun lt hlt0 => decide_eq_true ?_
              rcases List.mem_append.mp hlt0 with h | h
              · exact List.mem_append_left _ (hsub lt h)
              · exact List.mem_append_right _ h
            dsimp only [liftStepsAux]
            rw [hmj, Option.getD_some]
            exact finish_of_step added (List.cons_ne_nil _ _) rfl hadd_v
              (fun a ha => Or.inr (by simp only [added, List.mem_singleton] at ha; subst ha; rfl))
              0 (Nat.zero_lt_succ 0) rfl
      | resolve v iL iR c' =>
          dsimp only [DAGResStep.isValid] at hss
          rcases hL : origPrev[iL]? with _ | cL
          · have hv := hss.1; rw [hL] at hv; cases hv
          · rcases hR : origPrev[iR]? with _ | cR
            · have hv := hss.1; rw [hL, hR] at hv; cases hv
            · have hv := hss.1; rw [hL, hR] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
              obtain ⟨⟨⟨hvT, hvF⟩, hsubL⟩, hsubR⟩ := hv
              have hltL : iL < origPrev.length := (List.getElem?_eq_some_iff.mp hL).1
              have hltR : iR < origPrev.length := (List.getElem?_eq_some_iff.mp hR).1
              have hcL_eq : origPrev[iL] = cL := (List.getElem?_eq_some_iff.mp hL).2
              have hcR_eq : origPrev[iR] = cR := (List.getElem?_eq_some_iff.mp hR).2
              obtain ⟨jL, hmL, _, hcL⟩ := hinv.2 iL hltL
              obtain ⟨jR, hmR, _, hcR⟩ := hinv.2 iR hltR
              rw [hcL_eq] at hcL; rw [hcR_eq] at hcR
              let added : List (DAGResStep n) := [.resolve v jL jR (c' ++ [negLit l])]
              have hadd_v : dagStepsValid cnf (acc.map DAGResStep.clause) added = true := by
                simp only [added, dagStepsValid, DAGResStep.isValid, List.getElem?_map,
                  hcL, hcR, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true, Bool.or_eq_true, List.mem_append, List.mem_singleton]
                refine ⟨⟨⟨Or.inl hvT, Or.inl hvF⟩, ?_⟩, ?_⟩
                · intro lt hlt0
                  rcases hlt0 with h | rfl
                  · rcases hsubL lt h with rfl | hinc
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl hinc)
                  · exact Or.inr (Or.inr rfl)
                · intro lt hlt0
                  rcases hlt0 with h | rfl
                  · rcases hsubR lt h with rfl | hinc
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl hinc)
                  · exact Or.inr (Or.inr rfl)
              dsimp only [liftStepsAux]
              rw [hmL, hmR, Option.getD_some, Option.getD_some]
              exact finish_of_step added (List.cons_ne_nil _ _) rfl hadd_v
                (fun a ha => Or.inr (by simp only [added, List.mem_singleton] at ha; subst ha; rfl))
                0 (Nat.zero_lt_succ 0) rfl

/-- Lift a `DAGResProof` of `restrictedCNF cnf l` back to `cnf`, deriving `[negLit l]`
with width `≤ max (cnfWidth cnf) (π.width + 1)`. -/
theorem liftProof_spec {n : Nat} {cnf : CNF n} (l : Lit n)
    (π : DAGResProof (restrictedCNF cnf l)) :
    let res := liftSteps cnf l π.steps
    ∃ (hne : res ≠ []),
      dagStepsValid cnf [] res = true ∧
      (res.getLast hne).clause = [negLit l] ∧
      dagStepsWidth res ≤ max (cnfWidth cnf) (π.width + 1) := by
  dsimp only
  obtain ⟨hne, hv, hcl, hlast⟩ :=
    liftStepsAux_spec cnf l π.steps [] [] [] ⟨rfl, fun _ hi => by cases hi⟩ rfl π.valid π.nonempty
  refine ⟨hne, hv, ?_, ?_⟩
  · dsimp only [liftSteps]
    rw [hlast hne, π.last_nil]; rfl
  · refine dagStepsWidth_le_of_all fun s hs => ?_
    rcases hcl s hs with hs_acc | ⟨c, hc, heq⟩ | ⟨s₀, hs₀, heq⟩
    · cases hs_acc
    · rw [heq]; exact Nat.le_trans (clauseWidth_le_cnfWidth hc) (Nat.le_max_left _ _)
    · rw [heq]
      have hle := Nat.le_trans (clauseWidth_append_le s₀.clause [negLit l])
        (Nat.add_le_add (clauseWidth_le_dagStepsWidth hs₀) (by rw [clauseWidth_singleton]))
      exact Nat.le_trans hle (Nat.le_max_right _ _)

/-! ### Stitching Restricted DAG Proofs Together -/

/-- Tail-recursive worker stitching a proof of `restrictedCNF cnf (negLit l)` onto a lifted proof of `[negLit l]`. -/
def stitchStepsAux {n : Nat} (cnf : CNF n) (l : Lit n) (jNeg : Nat) :
    List (DAGResStep n) → List Nat → List (DAGResStep n) → List (DAGResStep n)
  | [], _, acc => acc
  | s :: ss, mapped, acc =>
      match s with
      | .axiomClause c' =>
          let c := findOrigin cnf (negLit l) c'
          let k := acc.length
          if l ∈ c then
            let resStep :=
              if l.sign then DAGResStep.resolve l.var k jNeg c'
              else DAGResStep.resolve l.var jNeg k c'
            stitchStepsAux cnf l jNeg ss (mapped ++ [k + 1]) (acc ++ [.axiomClause c, resStep])
          else
            stitchStepsAux cnf l jNeg ss (mapped ++ [k]) (acc ++ [.axiomClause c])
      | .weaken idx c' =>
          let k := acc.length
          stitchStepsAux cnf l jNeg ss (mapped ++ [k]) (acc ++ [.weaken (mapped[idx]?.getD 0) c'])
      | .resolve v iL iR c' =>
          let k := acc.length
          stitchStepsAux cnf l jNeg ss (mapped ++ [k])
            (acc ++ [.resolve v (mapped[iL]?.getD 0) (mapped[iR]?.getD 0) c'])

/-- Loop invariant for `stitchStepsAux` tracking clause correspondence while resolving away `l`. -/
def StitchInv {n : Nat} (origPrev : List (Clause n))
    (mapped : List Nat) (acc : List (DAGResStep n)) : Prop :=
  mapped.length = origPrev.length ∧
  ∀ i (hi : i < origPrev.length),
    ∃ j, mapped[i]? = some j ∧ j < acc.length ∧
      (acc[j]?.map DAGResStep.clause) = some origPrev[i]

private theorem stitchStepsAux_spec {n : Nat} (cnf : CNF n) (l : Lit n) (jNeg : Nat) :
    ∀ (ss : List (DAGResStep n)) (origPrev : List (Clause n))
      (mapped : List Nat) (acc : List (DAGResStep n)),
      jNeg < acc.length →
      (acc[jNeg]?.map DAGResStep.clause) = some [negLit l] →
      StitchInv origPrev mapped acc →
      dagStepsValid cnf [] acc = true →
      dagStepsValid (restrictedCNF cnf (negLit l)) origPrev ss = true →
      ∀ (hss_ne : ss ≠ []),
        let res := stitchStepsAux cnf l jNeg ss mapped acc
        res ≠ [] ∧
        dagStepsValid cnf [] res = true ∧
        (∀ s ∈ res, s ∈ acc ∨ (∃ c ∈ cnf, s.clause = c) ∨ (∃ s₀ ∈ ss, s.clause = s₀.clause)) ∧
        ∀ hne : res ≠ [], (res.getLast hne).clause = (ss.getLast hss_ne).clause := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ _ _ _ _ hne; exact False.elim (hne rfl)
  | cons s ss ih =>
      intro origPrev mapped acc hjNeg_lt hjNeg_cl hinv hacc hss hss_ne
      simp only [dagStepsValid, Bool.and_eq_true] at hss
      have finish_step : ∀ (added : List (DAGResStep n)) (hne_add : added ≠ []),
          ((added.getLast hne_add).clause = s.clause) →
          dagStepsValid cnf (acc.map DAGResStep.clause) added = true →
          (∀ a ∈ added, (∃ c ∈ cnf, a.clause = c) ∨ a.clause = s.clause) →
          ∀ idxNew : Nat, ∀ (hidx_lt : idxNew < added.length),
          (added[idxNew]'hidx_lt).clause = s.clause →
          let res := stitchStepsAux cnf l jNeg ss (mapped ++ [acc.length + idxNew]) (acc ++ added)
          res ≠ [] ∧ dagStepsValid cnf [] res = true ∧
          (∀ x ∈ res, x ∈ acc ∨ (∃ c ∈ cnf, x.clause = c) ∨ (∃ s₀ ∈ s :: ss, x.clause = s₀.clause)) ∧
          ∀ hne : res ≠ [], (res.getLast hne).clause = ((s :: ss).getLast hss_ne).clause := by
        intro added hne_add hlast_add hadd_v hadd_cl idxNew hidx_lt hcl_idx
        let acc' := acc ++ added
        have hjNeg_lt' : jNeg < acc'.length := Nat.lt_of_lt_of_le hjNeg_lt (by dsimp only [acc']; rw [List.length_append]; exact Nat.le_add_right _ _)
        have hjNeg_cl' : (acc'[jNeg]?.map DAGResStep.clause) = some [negLit l] := by
          dsimp only [acc']; rw [List.getElem?_append_left hjNeg_lt]; exact hjNeg_cl
        have hinv' : StitchInv (origPrev ++ [s.clause]) (mapped ++ [acc.length + idxNew]) (acc ++ added) := by
          refine ⟨by rw [List.length_append, List.length_append, List.length_singleton,
            List.length_singleton, hinv.1], fun i hi => ?_⟩
          rw [List.length_append, List.length_singleton] at hi
          let orig' := origPrev ++ [s.clause]
          let acc' := acc ++ added
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · obtain ⟨j, hmj, hj_lt, hcj⟩ := hinv.2 i hlt
            refine ⟨j, ?_, by rw [List.length_append]; exact Nat.lt_of_lt_of_le hj_lt (Nat.le_add_right _ _), ?_⟩
            · rw [List.getElem?_append_left (by rw [hinv.1]; exact hlt)]; exact hmj
            · change (acc'[j]?.map DAGResStep.clause) = some orig'[i]
              dsimp only [acc', orig']
              rw [List.getElem?_append_left hj_lt, List.getElem_append_left hlt]
              exact hcj
          · subst heq
            refine ⟨acc.length + idxNew, ?_, by rw [List.length_append]; exact Nat.add_lt_add_left hidx_lt _, ?_⟩
            · rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self]; rfl
            · change (acc'[acc.length + idxNew]?.map DAGResStep.clause) = some orig'[origPrev.length]
              dsimp only [acc', orig']
              rw [List.getElem?_append_right (Nat.le_add_right acc.length _)]
              simp only [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hidx_lt, Option.map_some,
                hcl_idx, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        have hacc' : dagStepsValid cnf [] (acc ++ added) = true := by
          rw [dagStepsValid_append, List.nil_append, Bool.and_eq_true]
          exact ⟨hacc, hadd_v⟩
        have hcl' : ∀ a ∈ added, (∃ c ∈ cnf, a.clause = c) ∨ (∃ s₀ ∈ s :: ss, a.clause = s₀.clause) :=
          fun a ha => (hadd_cl a ha).elim Or.inl (fun h => Or.inr ⟨s, List.mem_cons_self, h⟩)
        cases ss with
        | nil =>
            dsimp only [stitchStepsAux]
            have hne_res : acc ++ added ≠ [] := List.append_ne_nil_of_right_ne_nil acc hne_add
            refine ⟨hne_res, hacc', ?_, ?_⟩
            · intro x hx
              rcases List.mem_append.mp hx with h | h
              · exact Or.inl h
              · exact Or.inr (hcl' x h)
            · intro hne
              rw [List.getLast_append_of_ne_nil _ hne_add, hlast_add, List.getLast_singleton]
        | cons s2 ss2 =>
            obtain ⟨hne_r, hv_r, hmem_r, hlast_r⟩ :=
              ih (origPrev ++ [s.clause]) (mapped ++ [acc.length + idxNew]) (acc ++ added)
                hjNeg_lt' hjNeg_cl' hinv' hacc' hss.2 (List.cons_ne_nil _ _)
            refine ⟨hne_r, hv_r, ?_, ?_⟩
            · intro x hx
              rcases hmem_r x hx with hx_acc | hcnf | ⟨s₀, hs₀, hcl₀⟩
              · rcases List.mem_append.mp hx_acc with h | h
                · exact Or.inl h
                · exact Or.inr (hcl' x h)
              · exact Or.inr (Or.inl hcnf)
              · exact Or.inr (Or.inr ⟨s₀, List.mem_cons_of_mem _ hs₀, hcl₀⟩)
            · intro hne
              rw [hlast_r hne, List.getLast_cons (List.cons_ne_nil _ _)]
      cases s with
      | axiomClause c' =>
          have hc' : c' ∈ restrictedCNF cnf (negLit l) := of_decide_eq_true hss.1
          obtain ⟨hc_mem, hc_nneg, hc_filt⟩ := findOrigin_spec hc'
          rw [negLit_negLit] at hc_filt
          let c := findOrigin cnf (negLit l) c'
          have hc_mem' : c ∈ cnf := hc_mem
          dsimp only [stitchStepsAux]
          by_cases hlin : l ∈ c
          · have hlin' : l ∈ findOrigin cnf (negLit l) c' := hlin
            simp only [hlin', ↓reduceIte]
            let resStep := if l.sign then DAGResStep.resolve l.var acc.length jNeg c'
                           else DAGResStep.resolve l.var jNeg acc.length c'
            let added : List (DAGResStep n) := [.axiomClause c, resStep]
            have hadd_v : dagStepsValid cnf (acc.map DAGResStep.clause) added = true := by
              simp only [added, dagStepsValid, DAGResStep.isValid, DAGResStep.clause,
                decide_eq_true hc_mem', Bool.and_true, Bool.true_and]
              let prev1 := acc.map DAGResStep.clause ++ [c]
              have hk : prev1[acc.length]? = some c := by
                dsimp only [prev1]
                rw [List.getElem?_append_right (by rw [List.length_map]),
                  List.length_map, Nat.sub_self]
                rfl
              have hjN : prev1[jNeg]? = some [negLit l] := by
                dsimp only [prev1]
                rw [List.getElem?_append_left (by rw [List.length_map]; exact hjNeg_lt),
                  List.getElem?_map, hjNeg_cl]
              have hsub_c : ∀ lt ∈ c, lt = l ∨ lt ∈ c' := fun lt hlt => by
                by_cases heq : lt = l
                · exact Or.inl heq
                · exact Or.inr (hc_filt ▸ List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩)
              have hres_go : ∀ {iL iR : Nat} {cL cR : Clause n},
                  prev1[iL]? = some cL → prev1[iR]? = some cR →
                  cL = (if l.sign then c else [negLit l]) →
                  cR = (if l.sign then [negLit l] else c) →
                  (DAGResStep.resolve l.var iL iR c').isValid cnf prev1 = true := by
                intro iL iR cL cR hL hR hcL hcR
                dsimp only [DAGResStep.isValid]
                rw [hL, hR, hcL, hcR]
                cases hsign : l.sign
                · have hl_eq : l = ⟨l.var, false⟩ := by rcases l with ⟨_, _⟩; dsimp only at hsign; rw [hsign]
                  have hnl_eq : negLit l = ⟨l.var, true⟩ := by rw [hl_eq]; rfl
                  simp only [Bool.false_eq_true, ↓reduceIte, hnl_eq, List.mem_singleton, decide_true,
                    Bool.and_eq_true, decide_eq_true (hl_eq ▸ hlin), List.all_cons, List.all_nil,
                    Bool.or_false, Bool.and_true, List.all_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq, true_or, or_true, and_true, true_and]
                  intro lt hlt; exact hl_eq ▸ hsub_c lt hlt
                · have hl_eq : l = ⟨l.var, true⟩ := by rcases l with ⟨_, _⟩; dsimp only at hsign; rw [hsign]
                  have hnl_eq : negLit l = ⟨l.var, false⟩ := by rw [hl_eq]; rfl
                  simp only [↓reduceIte, hnl_eq, List.mem_singleton, decide_true,
                    Bool.and_eq_true, decide_eq_true (hl_eq ▸ hlin), List.all_cons, List.all_nil,
                    Bool.or_false, Bool.and_true, List.all_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq, true_or, or_true, and_true, true_and]
                  intro lt hlt; exact hl_eq ▸ hsub_c lt hlt
              cases hsign : l.sign
              · simp only [resStep, hsign, Bool.false_eq_true, ↓reduceIte]
                exact hres_go hjN hk (by rw [hsign]; rfl) (by rw [hsign]; rfl)
              · simp only [resStep, hsign, ↓reduceIte]
                exact hres_go hk hjN (by rw [hsign]; rfl) (by rw [hsign]; rfl)
            have hres_cl : resStep.clause = c' := by dsimp only [resStep]; cases l.sign <;> rfl
            exact finish_step added (List.cons_ne_nil _ _)
              (by dsimp only [added]; rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hres_cl)
              hadd_v
              (fun a ha => by
                simp only [added, List.mem_cons, List.mem_nil_iff, or_false] at ha
                rcases ha with rfl | rfl
                · exact Or.inl ⟨c, hc_mem, rfl⟩
                · exact Or.inr hres_cl)
              1 (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) (by dsimp only [added]; exact hres_cl)
          · have hlin' : l ∉ findOrigin cnf (negLit l) c' := hlin
            simp only [hlin', ↓reduceIte]
            have hceq : c = c' := by
              rw [← hc_filt]
              symm; exact List.filter_eq_self.mpr fun lt hlt => decide_eq_true fun heq => hlin (heq ▸ hlt)
            let added : List (DAGResStep n) := [.axiomClause c]
            have hadd_v : dagStepsValid cnf (acc.map DAGResStep.clause) added = true := by
              simp only [added, dagStepsValid, DAGResStep.isValid, decide_eq_true hc_mem', Bool.and_true]
            exact finish_step added (List.cons_ne_nil _ _)
              (by dsimp only [added]; rw [List.getLast_singleton]; exact hceq) hadd_v
              (fun a ha => Or.inl ⟨c, hc_mem, by simp only [added, List.mem_singleton] at ha; subst ha; rfl⟩)
              0 (Nat.zero_lt_succ 0) (by dsimp only [added]; exact hceq)
      | weaken idx c' =>
          dsimp only [DAGResStep.isValid] at hss
          rcases hget : origPrev[idx]? with _ | c₀
          · have hv := hss.1; rw [hget] at hv; cases hv
          · have hv := hss.1; rw [hget] at hv
            have hlt : idx < origPrev.length := (List.getElem?_eq_some_iff.mp hget).1
            have hc₀_eq : origPrev[idx] = c₀ := (List.getElem?_eq_some_iff.mp hget).2
            obtain ⟨j, hmj, _, hcj⟩ := hinv.2 idx hlt
            rw [hc₀_eq] at hcj
            let added : List (DAGResStep n) := [.weaken j c']
            have hadd_v : dagStepsValid cnf (acc.map DAGResStep.clause) added = true := by
              simp only [added, dagStepsValid, DAGResStep.isValid, List.getElem?_map, hcj, hv, Bool.and_self]
            have hstep : stitchStepsAux cnf l jNeg (.weaken idx c' :: ss) mapped acc =
                stitchStepsAux cnf l jNeg ss (mapped ++ [acc.length + 0]) (acc ++ added) := by
              simp only [stitchStepsAux, hmj, Option.getD_some, Nat.add_zero, added]
            rw [hstep]
            exact finish_step added (List.cons_ne_nil _ _) rfl hadd_v
              (fun a ha => Or.inr (by simp only [added, List.mem_singleton] at ha; subst ha; rfl))
              0 (Nat.zero_lt_succ 0) rfl
      | resolve v iL iR c' =>
          dsimp only [DAGResStep.isValid] at hss
          rcases hL : origPrev[iL]? with _ | cL
          · have hv := hss.1; rw [hL] at hv; cases hv
          · rcases hR : origPrev[iR]? with _ | cR
            · have hv := hss.1; rw [hL, hR] at hv; cases hv
            · have hv := hss.1; rw [hL, hR] at hv
              have hltL : iL < origPrev.length := (List.getElem?_eq_some_iff.mp hL).1
              have hltR : iR < origPrev.length := (List.getElem?_eq_some_iff.mp hR).1
              obtain ⟨jL, hmL, _, hcL⟩ := hinv.2 iL hltL
              obtain ⟨jR, hmR, _, hcR⟩ := hinv.2 iR hltR
              rw [(List.getElem?_eq_some_iff.mp hL).2] at hcL
              rw [(List.getElem?_eq_some_iff.mp hR).2] at hcR
              let added : List (DAGResStep n) := [.resolve v jL jR c']
              have hadd_v : dagStepsValid cnf (acc.map DAGResStep.clause) added = true := by
                simp only [added, dagStepsValid, DAGResStep.isValid, List.getElem?_map,
                  hcL, hcR, hv, Bool.and_self]
              have hstep : stitchStepsAux cnf l jNeg (.resolve v iL iR c' :: ss) mapped acc =
                  stitchStepsAux cnf l jNeg ss (mapped ++ [acc.length + 0]) (acc ++ added) := by
                simp only [stitchStepsAux, hmL, hmR, Option.getD_some, Nat.add_zero, added]
              rw [hstep]
              exact finish_step added (List.cons_ne_nil _ _) rfl hadd_v
                (fun a ha => Or.inr (by simp only [added, List.mem_singleton] at ha; subst ha; rfl))
                0 (Nat.zero_lt_succ 0) rfl

/-- Stitching restricted DAG proofs for `l` and `negLit l` yields a `DAGResProof cnf` of width `≤ max (cnfWidth cnf) (max (pf1.width + 1) pf0.width)`. -/
theorem stitch_restricted_proofs {n : Nat} {cnf : CNF n} (l : Lit n)
    (pf1 : DAGResProof (restrictedCNF cnf l))
    (pf0 : DAGResProof (restrictedCNF cnf (negLit l))) :
    ∃ π : DAGResProof cnf, π.width ≤ max (cnfWidth cnf) (max (pf1.width + 1) pf0.width) := by
  obtain ⟨hne1, hv1, hlast1, hw1⟩ := liftProof_spec l pf1
  let pref := liftSteps cnf l pf1.steps
  have hjNeg_lt : pref.length - 1 < pref.length := Nat.sub_lt (List.length_pos_of_ne_nil hne1) Nat.one_pos
  have hjNeg_cl : (pref[pref.length - 1]?.map DAGResStep.clause) = some [negLit l] := by
    rw [List.getElem?_eq_getElem hjNeg_lt, Option.map_some, ← List.getLast_eq_getElem hne1, hlast1]
  obtain ⟨hne2, hv2, hcl2, hlast2⟩ :=
    stitchStepsAux_spec cnf l (pref.length - 1) pf0.steps [] [] pref hjNeg_lt hjNeg_cl
      ⟨rfl, fun _ hi => by cases hi⟩ hv1 pf0.valid pf0.nonempty
  refine ⟨⟨stitchStepsAux cnf l (pref.length - 1) pf0.steps [] pref, hv2, hne2, ?_⟩, ?_⟩
  · rw [hlast2 hne2, pf0.last_nil]
  · refine dagStepsWidth_le_of_all fun s hs => ?_
    rcases hcl2 s hs with hs_pref | ⟨c, hc, heq⟩ | ⟨s₀, hs₀, heq⟩
    · exact Nat.le_trans (clauseWidth_le_dagStepsWidth hs_pref)
        (Nat.le_trans hw1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩))
    · rw [heq]; exact Nat.le_trans (clauseWidth_le_cnfWidth hc) (Nat.le_max_left _ _)
    · rw [heq]; exact Nat.le_trans (clauseWidth_le_dagStepsWidth hs₀)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-! ### Tree-Like Ben-Sasson–Wigderson Width-to-Size (`bsw_tree_width_to_size`) -/

/-- Restrict a `TreeResTree` under literal `l = true`, pruning subtrees satisfied by `l`. -/
def restrictTree {n : Nat} (l : Lit n) : TreeResTree n → TreeResTree n
  | .leaf c => .leaf (c.filter (fun x => decide (x ≠ negLit l)))
  | .resolve v c tL tR =>
      if l ∈ tL.rootClause then restrictTree l tR
      else if l ∈ tR.rootClause then restrictTree l tL
      else
        let sL := restrictTree l tL
        let sR := restrictTree l tR
        let c' := c.filter (fun x => decide (x ≠ negLit l))
        if !decide (⟨v, true⟩ ∈ sL.rootClause) then sL
        else if !decide (⟨v, false⟩ ∈ sR.rootClause) then sR
        else .resolve v c' sL sR

private theorem restrictTree_spec {n : Nat} {cnf : CNF n} (l : Lit n) (t : TreeResTree n)
    (ht : t.isValid cnf = true) (hnl : l ∉ t.rootClause) :
    (restrictTree l t).isValid (restrictedCNF cnf l) = true ∧
    (∀ x ∈ (restrictTree l t).rootClause, x ∈ t.rootClause.filter (fun y => decide (y ≠ negLit l))) ∧
    (restrictTree l t).leaves ≤ t.leaves := by
  induction t with
  | leaf c =>
      have hc : c ∈ cnf := of_decide_eq_true ht
      refine ⟨decide_eq_true (mem_restrictedCNF_iff.mpr ⟨c, hc, hnl, rfl⟩),
        fun _ hx => hx, Nat.le_refl 1⟩
  | resolve v c tL tR ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := ht
      dsimp only [TreeResTree.rootClause] at hnl
      dsimp only [restrictTree, TreeResTree.leaves]
      by_cases hL : l ∈ tL.rootClause
      · simp only [hL, ↓reduceIte]
        have hlT : l = ⟨v, true⟩ := (hsubL l hL).elim id (fun hc => False.elim (hnl hc))
        have hnR : l ∉ tR.rootClause := fun hR => by
          rcases hsubR l hR with heq | hc
          · rw [hlT] at heq; cases heq
          · exact hnl hc
        obtain ⟨hvr, hsubr, hle⟩ := ihR hvR hnR
        refine ⟨hvr, fun x hx => ?_, Nat.le_trans hle (Nat.le_add_left _ _)⟩
        obtain ⟨hxR, hne⟩ := List.mem_filter.mp (hsubr x hx)
        rcases hsubR x hxR with rfl | hc
        · exact False.elim ((of_decide_eq_true hne) (by rw [hlT]; rfl))
        · exact List.mem_filter.mpr ⟨hc, hne⟩
      · simp only [hL, ↓reduceIte]
        by_cases hR : l ∈ tR.rootClause
        · simp only [hR, ↓reduceIte]
          have hlF : l = ⟨v, false⟩ := (hsubR l hR).elim id (fun hc => False.elim (hnl hc))
          obtain ⟨hvl, hsubl, hle⟩ := ihL hvL hL
          refine ⟨hvl, fun x hx => ?_, Nat.le_trans hle (Nat.le_add_right _ _)⟩
          obtain ⟨hxL, hne⟩ := List.mem_filter.mp (hsubl x hx)
          rcases hsubL x hxL with rfl | hc
          · exact False.elim ((of_decide_eq_true hne) (by rw [hlF]; rfl))
          · exact List.mem_filter.mpr ⟨hc, hne⟩
        · simp only [hR, ↓reduceIte]
          obtain ⟨hvl, hsubl, hleL⟩ := ihL hvL hL
          obtain ⟨hvr, hsubr, hleR⟩ := ihR hvR hR
          have htoC : ∀ {b : Bool} {s : TreeResTree n} {tOrig : TreeResTree n},
              (∀ x ∈ tOrig.rootClause, x = ⟨v, b⟩ ∨ x ∈ c) →
              (∀ x ∈ s.rootClause, x ∈ tOrig.rootClause.filter (fun y => decide (y ≠ negLit l))) →
              ∀ x ∈ s.rootClause, x = ⟨v, b⟩ ∨ x ∈ c.filter (fun y => decide (y ≠ negLit l)) := by
            intro b s tOrig hsub hsr x hx
            obtain ⟨hxO, hne⟩ := List.mem_filter.mp (hsr x hx)
            rcases hsub x hxO with rfl | hc
            · exact Or.inl rfl
            · exact Or.inr (List.mem_filter.mpr ⟨hc, hne⟩)
          by_cases hT : ⟨v, true⟩ ∈ (restrictTree l tL).rootClause
          · simp only [decide_eq_true hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hF : ⟨v, false⟩ ∈ (restrictTree l tR).rootClause
            · simp only [decide_eq_true hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true]
              refine ⟨⟨⟨⟨⟨⟨hvl, hvr⟩, hT⟩, trivial⟩, htoC hsubL hsubl⟩, htoC hsubR hsubr⟩,
                fun _ hx => hx, Nat.add_le_add hleL hleR⟩
            · simp only [decide_eq_false hF, Bool.not_false, ↓reduceIte]
              refine ⟨hvr, fun x hx => ?_, Nat.le_trans hleR (Nat.le_add_left _ _)⟩
              rcases htoC hsubR hsubr x hx with rfl | hc
              · exact False.elim (hF hx)
              · exact hc
          · simp only [decide_eq_false hT, Bool.not_false, ↓reduceIte]
            refine ⟨hvl, fun x hx => ?_, Nat.le_trans hleL (Nat.le_add_right _ _)⟩
            rcases htoC hsubL hsubl x hx with rfl | hc
            · exact False.elim (hT hx)
            · exact hc

/-- Lift a `TreeResTree` of `restrictedCNF cnf l` back over `cnf` by adjoining `negLit l` to derived clauses. -/
def liftTree {n : Nat} (cnf : CNF n) (l : Lit n) : TreeResTree n → TreeResTree n
  | .leaf c' => .leaf (findOrigin cnf l c')
  | .resolve v c tL tR => .resolve v (c ++ [negLit l]) (liftTree cnf l tL) (liftTree cnf l tR)

private theorem liftTree_spec {n : Nat} (cnf : CNF n) (l : Lit n) (t : TreeResTree n)
    (ht : t.isValid (restrictedCNF cnf l) = true) :
    (liftTree cnf l t).isValid cnf = true ∧
    (∀ x ∈ (liftTree cnf l t).rootClause, x ∈ t.rootClause ++ [negLit l]) ∧
    treeResWidth (liftTree cnf l t) ≤ max (cnfWidth cnf) (treeResWidth t + 1) := by
  induction t with
  | leaf c' =>
      have hc' : c' ∈ restrictedCNF cnf l := of_decide_eq_true ht
      obtain ⟨hc_mem, _, hc_filt⟩ := findOrigin_spec hc'
      refine ⟨decide_eq_true hc_mem, fun x hx => ?_, ?_⟩
      · by_cases heq : x = negLit l
        · exact List.mem_append_right _ (List.mem_singleton.mpr heq)
        · exact List.mem_append_left _ (hc_filt ▸ List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩)
      · exact Nat.le_trans (clauseWidth_le_cnfWidth hc_mem) (Nat.le_max_left _ _)
  | resolve v c tL tR ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, hT⟩, hF⟩, hsubL⟩, hsubR⟩ := ht
      obtain ⟨hvl, hrl, hwl⟩ := ihL hvL
      obtain ⟨hvr, hrr, hwr⟩ := ihR hvR
      have hsub_lift : ∀ {b : Bool} {tl : TreeResTree n} {tOrig : TreeResTree n},
          (∀ x ∈ tl.rootClause, x ∈ tOrig.rootClause ++ [negLit l]) →
          (∀ x ∈ tOrig.rootClause, x = ⟨v, b⟩ ∨ x ∈ c) →
          ∀ x ∈ tl.rootClause, x = ⟨v, b⟩ ∨ x ∈ c ++ [negLit l] := fun h1 h2 x hx => by
        rcases List.mem_append.mp (h1 x hx) with h | h
        · rcases h2 x h with rfl | hc
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_left _ hc)
        · exact Or.inr (List.mem_append_right _ h)
      have hT' : ⟨v, true⟩ ∈ (liftTree cnf l tL).rootClause := by
        have hv_l := hsubL ⟨v, true⟩ hT
        rcases hv_l with _ | hc
        · cases tL with
          | leaf c' =>
              have hc' := of_decide_eq_true hvL
              obtain ⟨_, _, hfc⟩ := findOrigin_spec hc'
              rw [← hfc] at hT
              exact (List.mem_filter.mp hT).1
          | resolve _ _ _ _ => exact List.mem_append_left _ hT
        · cases tL with
          | leaf c' =>
              obtain ⟨_, _, hfc⟩ := findOrigin_spec (of_decide_eq_true hvL)
              rw [← hfc] at hT; exact (List.mem_filter.mp hT).1
          | resolve _ _ _ _ => exact List.mem_append_left _ hT
      have hF' : ⟨v, false⟩ ∈ (liftTree cnf l tR).rootClause := by
        cases tR with
        | leaf c' =>
            obtain ⟨_, _, hfc⟩ := findOrigin_spec (of_decide_eq_true hvR)
            rw [← hfc] at hF; exact (List.mem_filter.mp hF).1
        | resolve _ _ _ _ => exact List.mem_append_left _ hF
      refine ⟨?_, fun _ hx => hx, ?_⟩
      · simp only [liftTree, TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.or_eq_true]
        exact ⟨⟨⟨⟨⟨hvl, hvr⟩, hT'⟩, hF'⟩, hsub_lift hrl hsubL⟩, hsub_lift hrr hsubR⟩
      · dsimp only [liftTree, treeResWidth]
        have hwc : clauseWidth (c ++ [negLit l]) ≤ treeResWidth (.resolve v c tL tR) + 1 := by
          have := clauseWidth_append_le c [negLit l]
          rw [clauseWidth_singleton] at this
          exact Nat.le_trans this (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
        refine Nat.max_le.mpr ⟨Nat.le_trans hwc (Nat.le_max_right _ _),
          Nat.max_le.mpr ⟨Nat.le_trans hwl (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
              Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) 1)
                (Nat.le_max_right _ _)⟩),
            Nat.le_trans hwr (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
              Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) 1)
                (Nat.le_max_right _ _)⟩)⟩⟩

/-- Plug a `TreeResTree` deriving `[negLit l]` into a `TreeResTree` of `restrictedCNF cnf (negLit l)` to refute `cnf`. -/
def plugTree {n : Nat} (cnf : CNF n) (l : Lit n) (tNeg : TreeResTree n) :
    TreeResTree n → TreeResTree n
  | .leaf c' =>
      let c := findOrigin cnf (negLit l) c'
      if l ∈ c then
        if l.sign then .resolve l.var c' (.leaf c) tNeg
        else .resolve l.var c' tNeg (.leaf c)
      else .leaf c
  | .resolve v c tL tR => .resolve v c (plugTree cnf l tNeg tL) (plugTree cnf l tNeg tR)

private theorem plugTree_spec {n : Nat} (cnf : CNF n) (l : Lit n) (tNeg : TreeResTree n)
    (htN_v : tNeg.isValid cnf = true) (htN_mem : negLit l ∈ tNeg.rootClause)
    (htN_sub : ∀ x ∈ tNeg.rootClause, x = negLit l)
    (t : TreeResTree n) (ht : t.isValid (restrictedCNF cnf (negLit l)) = true) :
    (plugTree cnf l tNeg t).isValid cnf = true ∧
    (plugTree cnf l tNeg t).rootClause = t.rootClause ∧
    treeResWidth (plugTree cnf l tNeg t) ≤
      max (cnfWidth cnf) (max (treeResWidth tNeg) (treeResWidth t)) := by
  induction t with
  | leaf c' =>
      have hc' : c' ∈ restrictedCNF cnf (negLit l) := of_decide_eq_true ht
      obtain ⟨hc_mem, _, hc_filt⟩ := findOrigin_spec hc'
      rw [negLit_negLit] at hc_filt
      let c := findOrigin cnf (negLit l) c'
      have hsub_c : ∀ lt ∈ c, lt = l ∨ lt ∈ c' := fun lt hlt => by
        by_cases heq : lt = l
        · exact Or.inl heq
        · exact Or.inr (hc_filt ▸ List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩)
      dsimp only [plugTree]
      by_cases hlin : l ∈ c
      · have hlin' : l ∈ findOrigin cnf (negLit l) c' := hlin
        simp only [hlin', ↓reduceIte]
        have hwc' : clauseWidth c' ≤ cnfWidth cnf := by
          rw [← hc_filt]
          exact Nat.le_trans (clauseWidth_filter_le c _) (clauseWidth_le_cnfWidth hc_mem)
        cases hsign : l.sign
        · have hl_eq : l = ⟨l.var, false⟩ := by
            rcases l with ⟨lv, ls⟩; dsimp only at hsign; rw [hsign]
          have hnl_eq : negLit l = ⟨l.var, true⟩ := by rw [hl_eq]; rfl
          refine ⟨?_, ?_, ?_⟩
          · simp only [hsign, Bool.false_eq_true, ↓reduceIte, TreeResTree.isValid,
              Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
            refine ⟨⟨⟨⟨⟨htN_v, hc_mem⟩, hnl_eq ▸ htN_mem⟩, hl_eq ▸ hlin⟩, ?_⟩, ?_⟩
            · intro x hx; exact Or.inl (hnl_eq ▸ htN_sub x hx)
            · intro x hx; exact hl_eq ▸ hsub_c x hx
          · simp only [hsign, Bool.false_eq_true, ↓reduceIte, TreeResTree.rootClause]
          · simp only [hsign, Bool.false_eq_true, ↓reduceIte, treeResWidth]
            exact Nat.max_le.mpr ⟨Nat.le_trans hwc' (Nat.le_max_left _ _),
              Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
                Nat.le_trans (clauseWidth_le_cnfWidth hc_mem) (Nat.le_max_left _ _)⟩⟩
        · have hl_eq : l = ⟨l.var, true⟩ := by
            rcases l with ⟨lv, ls⟩; dsimp only at hsign; rw [hsign]
          have hnl_eq : negLit l = ⟨l.var, false⟩ := by rw [hl_eq]; rfl
          refine ⟨?_, ?_, ?_⟩
          · simp only [hsign, ↓reduceIte, TreeResTree.isValid, Bool.and_eq_true,
              decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
            refine ⟨⟨⟨⟨⟨hc_mem, htN_v⟩, hl_eq ▸ hlin⟩, hnl_eq ▸ htN_mem⟩, ?_⟩, ?_⟩
            · intro x hx; exact hl_eq ▸ hsub_c x hx
            · intro x hx; exact Or.inl (hnl_eq ▸ htN_sub x hx)
          · simp only [hsign, ↓reduceIte, TreeResTree.rootClause]
          · simp only [hsign, ↓reduceIte, treeResWidth]
            exact Nat.max_le.mpr ⟨Nat.le_trans hwc' (Nat.le_max_left _ _),
              Nat.max_le.mpr ⟨Nat.le_trans (clauseWidth_le_cnfWidth hc_mem) (Nat.le_max_left _ _),
                Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩⟩
      · have hlin' : l ∉ findOrigin cnf (negLit l) c' := hlin
        simp only [hlin', ↓reduceIte]
        have hceq : c = c' := by
          rw [← hc_filt]
          symm; exact List.filter_eq_self.mpr fun lt hlt => decide_eq_true fun heq => hlin (heq ▸ hlt)
        refine ⟨decide_eq_true hc_mem, hceq,
          Nat.le_trans (clauseWidth_le_cnfWidth hc_mem) (Nat.le_max_left _ _)⟩
  | resolve v c tL tR ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, hT⟩, hF⟩, hsubL⟩, hsubR⟩ := ht
      obtain ⟨hvl, hrl, hwl⟩ := ihL hvL
      obtain ⟨hvr, hrr, hwr⟩ := ihR hvR
      refine ⟨?_, rfl, ?_⟩
      · simp only [plugTree, TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.or_eq_true, hrl, hrr]
        exact ⟨⟨⟨⟨⟨hvl, hvr⟩, hT⟩, hF⟩, hsubL⟩, hsubR⟩
      · dsimp only [plugTree, treeResWidth]
        exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
          Nat.max_le.mpr ⟨Nat.le_trans hwl (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
              Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
                Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩),
            Nat.le_trans hwr (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
              Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
                Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩)⟩⟩

private theorem bsw_tree_narrow_aux :
    ∀ (L : Nat) (b : Nat) {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
      t.tree.leaves ≤ L → 1 ≤ b → t.tree.leaves < 2 ^ b →
      ∃ t' : TreeResProof cnf, treeResWidth t'.tree ≤ cnfWidth cnf + (b - 1) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
      intro b n cnf t hL hb hpow
      cases hb_eq : b with
      | zero => exact False.elim (by omega)
      | succ b' =>
          cases ht_eq : t.tree with
          | leaf c =>
              have hnil : c = [] := by
                have hr := t.root_nil
                rw [ht_eq] at hr
                exact hr
              subst hnil
              exact ⟨t, by rw [ht_eq]; dsimp only [treeResWidth]; exact Nat.zero_le _⟩
          | resolve v c tL tR =>
              have hcnil : c = [] := by
                have hr := t.root_nil
                rw [ht_eq] at hr
                exact hr
              subst hcnil
              have hval := t.valid
              rw [ht_eq] at hval
              simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hval
              obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, hT⟩, hF⟩, hsubL⟩, hsubR⟩ := hval
              have hl_sum : tL.leaves + tR.leaves ≤ L := by
                rw [ht_eq] at hL; exact hL
              have hl_lt : tL.leaves < L := by
                have := tR.one_le_leaves; omega
              have hr_lt : tR.leaves < L := by
                have := tL.one_le_leaves; omega
              cases hb' : b' with
              | zero =>
                  exfalso
                  have h1 : tL.leaves + tR.leaves < 2 := by
                    have hp' := hpow
                    rw [hb_eq, hb', Nat.pow_one, ht_eq] at hp'
                    exact hp'
                  have := tL.one_le_leaves; have := tR.one_le_leaves; omega
              | succ b'' =>
                  have hsum_pow : tL.leaves + tR.leaves < 2 ^ b' + 2 ^ b' := by
                    have hp : 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' := by rw [Nat.pow_succ]; omega
                    have htp : t.tree.leaves < 2 ^ (b' + 1) := hb_eq ▸ hpow
                    rw [ht_eq] at htp
                    rw [← hp]
                    exact htp
                  have stitch_side : ∀ (l : Lit n) (tA tB : TreeResTree n),
                      tA.isValid cnf = true → tB.isValid cnf = true →
                      tA.leaves < L → tB.leaves < L →
                      tA.leaves < 2 ^ b' → tB.leaves < 2 ^ (b' + 1) →
                      l ∉ tA.rootClause → (negLit l) ∉ tB.rootClause →
                      (∀ x ∈ tA.rootClause, x = negLit l) → (∀ x ∈ tB.rootClause, x = l) →
                      ∃ t' : TreeResProof cnf, treeResWidth t'.tree ≤ cnfWidth cnf + b' := by
                    intro l tA tB hvA hvB hLA hLB hApow hBpow_in hnA hnB hsubA hsubB
                    obtain ⟨hvRA, hsubRA, hleA⟩ := restrictTree_spec l tA hvA hnA
                    have hrootA : (restrictTree l tA).rootClause = [] := by
                      cases hrc : (restrictTree l tA).rootClause with
                      | nil => rfl
                      | cons x xs =>
                          exfalso
                          have hmem := List.mem_filter.mp (hsubRA x (hrc ▸ List.mem_cons_self))
                          exact (of_decide_eq_true hmem.2) (hsubA x hmem.1)
                    let pA : TreeResProof (restrictedCNF cnf l) := ⟨restrictTree l tA, hvRA, hrootA⟩
                    obtain ⟨tA', hwA'⟩ := ih tA.leaves hLA b' pA (Nat.le_trans hleA (Nat.le_refl _))
                      (hb' ▸ Nat.succ_le_succ (Nat.zero_le _)) (Nat.lt_of_le_of_lt hleA hApow)
                    have hcwA : cnfWidth (restrictedCNF cnf l) ≤ cnfWidth cnf := restrictedCNF_width_le cnf l
                    have hwA_le : treeResWidth tA'.tree + 1 ≤ cnfWidth cnf + b' := by
                      clear * - hwA' hcwA hb'; omega
                    obtain ⟨hvl, hrl, hwl⟩ := liftTree_spec cnf l tA'.tree tA'.valid
                    let tNeg := liftTree cnf l tA'.tree
                    have hwNeg : treeResWidth tNeg ≤ cnfWidth cnf + b' :=
                      Nat.le_trans hwl (Nat.max_le.mpr ⟨Nat.le_add_right _ _, hwA_le⟩)
                    have hsubNeg : ∀ x ∈ tNeg.rootClause, x = negLit l := fun x hx => by
                      have := hrl x hx
                      rw [tA'.root_nil, List.nil_append, List.mem_singleton] at this
                      exact this
                    cases hrcN : tNeg.rootClause with
                    | nil => exact ⟨⟨tNeg, hvl, hrcN⟩, hwNeg⟩
                    | cons x xs =>
                        have hmemN : negLit l ∈ tNeg.rootClause := by
                          have : x ∈ tNeg.rootClause := hrcN ▸ List.mem_cons_self
                          rw [hsubNeg x this] at this; exact this
                        obtain ⟨hvRB, hsubRB, hleB⟩ := restrictTree_spec (negLit l) tB hvB hnB
                        have hrootB : (restrictTree (negLit l) tB).rootClause = [] := by
                          cases hrc2 : (restrictTree (negLit l) tB).rootClause with
                          | nil => rfl
                          | cons y ys =>
                              exfalso
                              have hmem := List.mem_filter.mp (hsubRB y (hrc2 ▸ List.mem_cons_self))
                              rw [negLit_negLit] at hmem
                              exact (of_decide_eq_true hmem.2) (hsubB y hmem.1)
                        let pB : TreeResProof (restrictedCNF cnf (negLit l)) :=
                          ⟨restrictTree (negLit l) tB, hvRB, hrootB⟩
                        have hBpow : pB.tree.leaves < 2 ^ (b' + 1) := Nat.lt_of_le_of_lt hleB hBpow_in
                        obtain ⟨tB', hwB'⟩ := ih tB.leaves hLB (b' + 1) pB hleB (Nat.succ_le_succ (Nat.zero_le _)) hBpow
                        have hcwB : cnfWidth (restrictedCNF cnf (negLit l)) ≤ cnfWidth cnf :=
                          restrictedCNF_width_le cnf (negLit l)
                        have hwB_le : treeResWidth tB'.tree ≤ cnfWidth cnf + b' := by
                          clear * - hwB' hcwB hb'; omega
                        obtain ⟨hvp, hrp, hwp⟩ := plugTree_spec cnf l tNeg hvl hmemN hsubNeg tB'.tree tB'.valid
                        refine ⟨⟨plugTree cnf l tNeg tB'.tree, hvp, hrp.trans tB'.root_nil⟩, ?_⟩
                        exact Nat.le_trans hwp (Nat.max_le.mpr ⟨Nat.le_add_right _ _,
                          Nat.max_le.mpr ⟨hwNeg, hwB_le⟩⟩)
                  have hsubL' : ∀ x ∈ tL.rootClause, x = ⟨v, true⟩ := fun x hx =>
                    (hsubL x hx).elim id (fun hc => by cases hc)
                  have hsubR' : ∀ x ∈ tR.rootClause, x = ⟨v, false⟩ := fun x hx =>
                    (hsubR x hx).elim id (fun hc => by cases hc)
                  have hnL : (⟨v, false⟩ : Lit n) ∉ tL.rootClause := fun h => by
                    have heq := hsubL' _ h; cases heq
                  have hnR : (⟨v, true⟩ : Lit n) ∉ tR.rootClause := fun h => by
                    have heq := hsubR' _ h; cases heq
                  have hL_pow2 : tL.leaves < 2 ^ (b' + 1) := by
                    have hp : t.tree.leaves < 2 ^ (b' + 1) := hb_eq ▸ hpow
                    rw [ht_eq, TreeResTree.leaves] at hp
                    have hR1 := tR.one_le_leaves; clear * - hp hR1; omega
                  have hR_pow2 : tR.leaves < 2 ^ (b' + 1) := by
                    have hp : t.tree.leaves < 2 ^ (b' + 1) := hb_eq ▸ hpow
                    rw [ht_eq, TreeResTree.leaves] at hp
                    have hL1 := tL.one_le_leaves; clear * - hp hL1; omega
                  by_cases hL_lt : tL.leaves < 2 ^ b'
                  · have hs := stitch_side ⟨v, false⟩ tL tR hvL hvR hl_lt hr_lt hL_lt hR_pow2 hnL hnR hsubL' hsubR'
                    rw [Nat.add_sub_cancel, ← hb']; exact hs
                  · have hR_lt : tR.leaves < 2 ^ b' := by clear * - hsum_pow hL_lt; omega
                    have hs := stitch_side ⟨v, true⟩ tR tL hvR hvL hr_lt hl_lt hR_lt hL_pow2 hnR hnL hsubR' hsubL'
                    rw [Nat.add_sub_cancel, ← hb']; exact hs

private theorem lt_two_pow_log2_succ (m : Nat) (hm : 0 < m) : m < 2 ^ (Nat.log2 m + 1) :=
  (Nat.log2_lt (Nat.ne_of_gt hm)).mp (Nat.lt_succ_self _)

/-- **Tree-Like BSW (`2001`) Width-to-Size Theorem:**
If every `TreeResProof` of `cnf` has width `≥ w`, then every `t : TreeResProof cnf`
satisfies `2 ^ (w - cnfWidth cnf) ≤ t.tree.leaves ≤ t.tree.size` and
`w - cnfWidth cnf ≤ Nat.log2 t.tree.size` (`[propext, Quot.sound]`). -/
theorem bsw_tree_width_to_size {n : Nat} {cnf : CNF n} {w : Nat}
    (hmin : ∀ t' : TreeResProof cnf, w ≤ treeResWidth t'.tree) (t : TreeResProof cnf) :
    2 ^ (w - cnfWidth cnf) ≤ t.tree.leaves ∧
    2 ^ (w - cnfWidth cnf) ≤ t.tree.size ∧
    w - cnfWidth cnf ≤ Nat.log2 t.tree.size := by
  have hpow : 2 ^ (w - cnfWidth cnf) ≤ t.tree.leaves := by
    by_cases hw : cnfWidth cnf < w
    · rcases Nat.lt_or_ge t.tree.leaves (2 ^ (w - cnfWidth cnf)) with hlt' | hle
      · exfalso
        obtain ⟨t', hw'⟩ := bsw_tree_narrow_aux t.tree.leaves (w - cnfWidth cnf) t (Nat.le_refl _)
          (Nat.sub_pos_of_lt hw) hlt'
        have hmt := hmin t'
        clear * - hw hw' hmt; omega
      · exact hle
    · have hz : w - cnfWidth cnf = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hw)
      rw [hz, Nat.pow_zero]
      exact t.tree.one_le_leaves
  have hsize : 2 ^ (w - cnfWidth cnf) ≤ t.tree.size := Nat.le_trans hpow t.tree.leaves_le_size
  have hlog : w - cnfWidth cnf ≤ Nat.log2 t.tree.size := by
    have hpos : 0 < t.tree.size :=
      Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_trans t.tree.one_le_leaves t.tree.leaves_le_size)
    have hlt := Nat.lt_of_le_of_lt hsize (lt_two_pow_log2_succ t.tree.size hpos)
    have hpow_lt : ∀ a b : Nat, 2 ^ a < 2 ^ b → a < b := fun a b hab => by
      rcases Nat.lt_or_ge a b with hlt' | hge
      · exact hlt'
      · exfalso
        exact absurd (Nat.pow_le_pow_right Nat.two_pos hge) (Nat.not_le_of_lt hab)
    exact Nat.lt_succ_iff.mp (hpow_lt _ _ hlt)
  exact ⟨hpow, hsize, hlog⟩

/-! ### Pigeonhole Counting Over `2 * |S|` Literals & General DAG BSW (`bsw_dag_width_to_size`) -/

/-- List of all `2 * S.length` literals (positive and negative) over variable subset `S`. -/
def allLits {n : Nat} (S : List (Fin n)) : List (Lit n) :=
  S.flatMap fun v => [⟨v, true⟩, ⟨v, false⟩]

/-- Number of literals in `allLits S` equals `2 * S.length`. -/
theorem allLits_length {n : Nat} (S : List (Fin n)) : (allLits S).length = 2 * S.length := by
  dsimp only [allLits]
  induction S with
  | nil => rfl
  | cons v vs ih => rw [List.flatMap_cons, List.length_append, ih]; dsimp only [List.length]; omega

/-- Filter `steps` to fat steps whose clause width strictly exceeds `d`. -/
def fatSteps {n : Nat} (steps : List (DAGResStep n)) (d : Nat) : List (DAGResStep n) :=
  steps.filter fun s => decide (d < clauseWidth s.clause)

/-- Count of fat steps (width `> d`) in `steps`. -/
def fatCount {n : Nat} (steps : List (DAGResStep n)) (d : Nat) : Nat :=
  (fatSteps steps d).length

/-- Number of fat steps (width `> d`) containing literal `l`. -/
def litHits {n : Nat} (steps : List (DAGResStep n)) (d : Nat) (l : Lit n) : Nat :=
  ((fatSteps steps d).filter fun s => decide (l ∈ s.clause)).length

/-- `fatCount steps d` is bounded above by `steps.length`. -/
theorem fatCount_le_length {n : Nat} (steps : List (DAGResStep n)) (d : Nat) :
    fatCount steps d ≤ steps.length :=
  List.length_filter_le _ _

/-- Having `fatCount steps d = 0` implies `dagStepsWidth steps ≤ d`. -/
theorem fatCount_eq_zero_imp_width_le {n : Nat} {steps : List (DAGResStep n)} {d : Nat}
    (hz : fatCount steps d = 0) : dagStepsWidth steps ≤ d := by
  refine dagStepsWidth_le_of_all fun s hs => ?_
  rcases Nat.lt_or_ge d (clauseWidth s.clause) with hgt | hle
  · exfalso
    have hmem : s ∈ fatSteps steps d := List.mem_filter.mpr ⟨hs, decide_eq_true hgt⟩
    have hpos := List.length_pos_of_mem hmem
    change 0 < fatCount steps d at hpos
    omega
  · exact hle

private theorem filter_length_add_filter_not {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hx : p x <;>
        simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
        (clear * - ih; omega)

/-- Restricting by `l` kills at least `litHits steps d l` fat clauses (`fatCount (restrictSteps l steps) d + litHits ≤ fatCount`). -/
theorem fatCount_restrict_le {n : Nat} (steps : List (DAGResStep n)) (d : Nat) (l : Lit n) :
    fatCount (restrictSteps l steps) d + litHits steps d l ≤ fatCount steps d := by
  have hfat_res : fatCount (restrictSteps l steps) d ≤
      ((fatSteps steps d).filter (fun s => decide (l ∉ s.clause))).length := by
    let cs := (restrictSteps l steps).map DAGResStep.clause
    have h1 : fatCount (restrictSteps l steps) d =
        (cs.filter (fun c => decide (d < clauseWidth c))).length := by
      dsimp only [fatCount, fatSteps, cs]
      induction (restrictSteps l steps) with
      | nil => rfl
      | cons s ss ih =>
          simp only [List.map_cons, List.filter_cons]
          cases decide (d < clauseWidth s.clause) <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]
    have h2 : cs = (steps.filter (fun s => decide (l ∉ s.clause))).map
        (fun s => s.clause.filter (fun x => decide (x ≠ negLit l))) :=
      restrictSteps_clauses l steps
    rw [h1, h2]
    clear h1 h2 cs
    induction steps with
    | nil => rfl
    | cons s ss ih =>
        dsimp only [fatSteps] at ih ⊢
        simp only [List.filter_cons]
        by_cases hnl : l ∉ s.clause <;> by_cases hfat : d < clauseWidth s.clause
        · simp only [decide_eq_true hnl, decide_eq_true hfat, ↓reduceIte, List.map_cons, List.filter_cons]
          cases hc' : decide (d < clauseWidth (s.clause.filter (fun x => decide (x ≠ negLit l))))
          · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; exact Nat.le_succ_of_le ih
          · simp only [↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ih
        · have hnf' : ¬ (d < clauseWidth (s.clause.filter (fun x => decide (x ≠ negLit l)))) := by
            have := clauseWidth_filter_le s.clause (fun x => decide (x ≠ negLit l))
            clear * - hfat this; omega
          simp only [decide_eq_true hnl, decide_eq_false hfat, decide_eq_false hnf',
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.filter_cons]
          exact ih
        · simp only [decide_eq_false hnl, decide_eq_true hfat, Bool.false_eq_true, ↓reduceIte,
            List.filter_cons]
          exact ih
        · simp only [decide_eq_false hnl, decide_eq_false hfat, Bool.false_eq_true, ↓reduceIte]
          exact ih
  have hsum := filter_length_add_filter_not (fatSteps steps d) (fun s => decide (l ∈ s.clause))
  have hnot_eq : (fun s : DAGResStep n => decide (l ∉ s.clause)) = (fun s => !decide (l ∈ s.clause)) :=
    funext fun _ => decide_not
  dsimp only [fatCount, litHits] at hfat_res hsum ⊢
  rw [hnot_eq] at hfat_res; clear * - hfat_res hsum; omega

/-- Restricting by `l` never increases `fatCount`. -/
theorem fatCount_restrict_le_orig {n : Nat} (steps : List (DAGResStep n)) (d : Nat) (l : Lit n) :
    fatCount (restrictSteps l steps) d ≤ fatCount steps d :=
  Nat.le_trans (Nat.le_add_right _ _) (fatCount_restrict_le steps d l)

private theorem list_sum_map_swap {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    (ys.map fun y => (xs.filter fun x => p x y).length).sum =
      (xs.map fun x => (ys.filter fun y => p x y).length).sum := by
  induction xs with
  | nil =>
      simp only [List.filter_nil, List.length_nil, List.map_nil, List.sum_nil]
      induction ys with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      have hsplit : (ys.map fun y => ((if p x y then x :: xs.filter (fun x' => p x' y) else xs.filter (fun x' => p x' y))).length).sum =
          (ys.filter fun y => p x y).length + (ys.map fun y => (xs.filter fun x' => p x' y).length).sum := by
        clear ih
        induction ys with
        | nil => rfl
        | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            cases p x y
            · simp only [Bool.false_eq_true, ↓reduceIte, ihy]; exact Nat.add_left_comm _ _ _
            · simp only [↓reduceIte, List.length_cons, ihy]; clear * -; omega
      rw [hsplit, ih]

private theorem exists_max_in_list {α : Type} (L : List α) (hne : L ≠ []) (f : α → Nat) :
    ∃ x ∈ L, ∀ y ∈ L, f y ≤ f x := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
      cases xs with
      | nil => exact ⟨x, List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]⟩
      | cons y ys =>
          obtain ⟨z, hz_mem, hz_max⟩ := ih (List.cons_ne_nil _ _)
          by_cases hxz : f x ≤ f z
          · refine ⟨z, List.mem_cons_of_mem _ hz_mem, fun w hw => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hxz
            · exact hz_max w hw'
          · refine ⟨x, List.mem_cons_self, fun w hw => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact Nat.le_refl _
            · exact Nat.le_trans (hz_max w hw') (Nat.le_of_not_ge hxz)

private theorem sum_map_le_length_mul_max {α : Type} (L : List α) (f : α → Nat) (M : Nat)
    (hmax : ∀ y ∈ L, f y ≤ M) : (L.map f).sum ≤ L.length * M := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      have h1 := hmax x List.mem_cons_self
      have h2 := ih (fun y hy => hmax y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      clear * - h1 h2; omega

private theorem exists_heavy_in_list {α : Type} (L : List α) (hne : L ≠ []) (f : α → Nat) (M : Nat)
    (hsum : M ≤ (L.map f).sum) : ∃ x ∈ L, M ≤ L.length * f x := by
  obtain ⟨x, hx_mem, hx_max⟩ := exists_max_in_list L hne f
  exact ⟨x, hx_mem, Nat.le_trans hsum (sum_map_le_length_mul_max L f (f x) hx_max)⟩

/-- Pigeonhole averaging lemma: when `fatCount steps d > 0`, some literal `l ∈ allLits S` hits at least `(d + 1) / (2 * |S|)` of fat clauses. -/
theorem exists_heavy_lit {n : Nat} {S : List (Fin n)} {steps : List (DAGResStep n)} {d : Nat}
    (hS_pos : 0 < S.length) (hVars : StepsVarsIn S steps) (_hfat : 0 < fatCount steps d) :
    ∃ l ∈ allLits S, (d + 1) * fatCount steps d ≤ 2 * S.length * litHits steps d l := by
  have hne : allLits S ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [allLits_length] at hl
    simp only [List.length_nil] at hl
    clear * - hS_pos hl; omega
  have hcov : ∀ s ∈ fatSteps steps d,
      d + 1 ≤ ((allLits S).filter fun l => decide (l ∈ s.clause)).length := fun s hs => by
    have hs_in := (List.mem_filter.mp hs).1
    have hwd : d + 1 ≤ (dedupLits s.clause).length := of_decide_eq_true (List.mem_filter.mp hs).2
    have hsub : ∀ l ∈ dedupLits s.clause, l ∈ (allLits S).filter (fun l => decide (l ∈ s.clause)) :=
      fun l hl => by
        have hlc := mem_dedupLits.mp hl
        refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨l.var, hVars s hs_in l hlc, ?_⟩, decide_eq_true hlc⟩
        rcases l with ⟨v, (_ | _)⟩
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
    exact Nat.le_trans hwd (nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub)
  have hsum_rows : (d + 1) * fatCount steps d ≤
      ((fatSteps steps d).map fun s => ((allLits S).filter fun l => decide (l ∈ s.clause)).length).sum := by
    have hlist : ∀ (ls : List (DAGResStep n)),
        (∀ s ∈ ls, d + 1 ≤ ((allLits S).filter fun l => decide (l ∈ s.clause)).length) →
        (d + 1) * ls.length ≤
          (ls.map fun s => ((allLits S).filter fun l => decide (l ∈ s.clause)).length).sum := by
      intro ls hls
      induction ls with
      | nil => exact Nat.zero_le _
      | cons s ss ih =>
          have h1 := hls s List.mem_cons_self
          have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
          clear * - h1 h2; omega
    exact hlist (fatSteps steps d) hcov
  rw [← list_sum_map_swap] at hsum_rows
  obtain ⟨l, hl_mem, hl_ge⟩ := exists_heavy_in_list (allLits S) hne (litHits steps d)
    ((d + 1) * fatCount steps d) hsum_rows
  rw [allLits_length] at hl_ge
  exact ⟨l, hl_mem, hl_ge⟩

/-! ### General DAG BSW Induction & Exact Integer Exponential Bound (`bsw_dag_width_to_size`) -/

private theorem ratio_pow_le {m n c b : Nat} (hm : m ≤ n) :
    (2 * m - c) ^ b * (2 * n) ^ b ≤ (2 * n - c) ^ b * (2 * m) ^ b := by
  have h1 : (2 * m - c) * (2 * n) ≤ (2 * n - c) * (2 * m) := by
    by_cases hc : c ≤ 2 * m
    · have hmn : 2 * m * c ≤ 2 * n * c := Nat.mul_le_mul_right c (by omega)
      have h1_eq : (2 * m - c) * (2 * n) + c * (2 * n) = 2 * m * (2 * n) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hc]
      have h2_eq : (2 * n - c) * (2 * m) + c * (2 * m) = 2 * n * (2 * m) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hmul_eq : 2 * m * (2 * n) = 2 * n * (2 * m) := Nat.mul_comm _ _
      have hc_le : c * (2 * m) ≤ c * (2 * n) := Nat.mul_le_mul_left c (by omega)
      omega
    · have hz : 2 * m - c = 0 := by omega
      rw [hz, Nat.zero_mul]; exact Nat.zero_le _
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h1 b

private theorem bsw_dag_narrow_aux (w₀ d : Nat) :
    ∀ (m b : Nat) {n : Nat} {cnf : CNF n} {S : List (Fin n)} (π : DAGResProof cnf),
      S.length ≤ m → CNFVarsIn S cnf → StepsVarsIn S π.steps → cnfWidth cnf ≤ w₀ →
      (0 < S.length → fatCount π.steps d * (2 * S.length - (d + 1)) ^ b < (2 * S.length) ^ b) →
      ∃ π' : DAGResProof cnf, π'.width ≤ max w₀ d + b := by
  have of_nil : ∀ {n : Nat} {cnf : CNF n} (b : Nat) (π : DAGResProof cnf),
      StepsVarsIn ([] : List (Fin n)) π.steps → ∃ π' : DAGResProof cnf, π'.width ≤ max w₀ d + b := fun _ π hVars => by
    refine ⟨π, Nat.le_trans (dagStepsWidth_le_of_all fun s hs => ?_) (Nat.zero_le _)⟩
    cases hc : s.clause with
    | nil => exact Nat.le_refl 0
    | cons lt _ => exact False.elim (by cases (hVars s hs lt (hc ▸ List.mem_cons_self)))
  intro m
  induction m with
  | zero =>
      intro b n cnf S π hSm _ hVars _ _
      have hS0 : S = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hSm)
      subst hS0; exact of_nil b π hVars
  | succ m ih =>
      intro b n cnf S π hSm hCNF hVars hw₀ hfat
      by_cases hS0 : S.length = 0
      · have hSnil : S = [] := List.eq_nil_of_length_eq_zero hS0
        subst hSnil; exact of_nil b π hVars
      · have hSpos : 0 < S.length := Nat.pos_of_ne_zero hS0
        have hfat_pos := hfat hSpos
        clear hfat
        cases b with
        | zero =>
            have hf0 : fatCount π.steps d = 0 := by
              have h := hfat_pos
              rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one] at h
              exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
            exact ⟨π, Nat.le_trans (fatCount_eq_zero_imp_width_le hf0) (Nat.le_max_right _ _)⟩
        | succ b' =>
            by_cases hf0 : fatCount π.steps d = 0
            · exact ⟨π, Nat.le_trans (fatCount_eq_zero_imp_width_le hf0)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _))⟩
            · have hfpos : 0 < fatCount π.steps d := Nat.pos_of_ne_zero hf0
              obtain ⟨l, hl_mem, hl_heavy⟩ := exists_heavy_lit hSpos hVars hfpos
              have hl_var : l.var ∈ S := by
                obtain ⟨v, hv, hpair⟩ := List.mem_flatMap.mp hl_mem
                rcases List.mem_cons.mp hpair with rfl | h2
                · exact hv
                · obtain rfl := List.mem_singleton.mp h2; exact hv
              let S' := S.filter (fun v => decide (v ≠ l.var))
              have hS'_len : S'.length + 1 ≤ S.length := length_filter_ne_lt S hl_var
              have hS'_m : S'.length ≤ m := by clear * - hSm hS'_len; omega
              let pf1 := restrictProof l π
              have hCNF1 : CNFVarsIn S' (restrictedCNF cnf l) := restrictedCNF_varsIn l hCNF
              have hVars1 : StepsVarsIn S' pf1.steps := restrictSteps_varsIn l hVars
              have hw1 : cnfWidth (restrictedCNF cnf l) ≤ w₀ :=
                Nat.le_trans (restrictedCNF_width_le cnf l) hw₀
              have hfat1 : 0 < S'.length →
                  fatCount pf1.steps d * (2 * S'.length - (d + 1)) ^ b' < (2 * S'.length) ^ b' := by
                intro hS'pos
                have hred := fatCount_restrict_le π.steps d l
                have h2n_F1 : 2 * S.length * fatCount pf1.steps d ≤
                    (2 * S.length - (d + 1)) * fatCount π.steps d := by
                  dsimp only [pf1, restrictProof]
                  have hmul := Nat.mul_le_mul_left (2 * S.length) hred
                  rw [Nat.mul_add] at hmul
                  have h1 : (d + 1) * fatCount π.steps d ≤ 2 * S.length * litHits π.steps d l := hl_heavy
                  have hsub : 2 * S.length * fatCount π.steps d - (d + 1) * fatCount π.steps d =
                      (2 * S.length - (d + 1)) * fatCount π.steps d :=
                    (Nat.sub_mul (2 * S.length) (d + 1) (fatCount π.steps d)).symm
                  clear * - hmul h1 hsub; omega
                have hpow_n : fatCount pf1.steps d * (2 * S.length - (d + 1)) ^ b' < (2 * S.length) ^ b' := by
                  have hstep : 2 * S.length * (fatCount pf1.steps d * (2 * S.length - (d + 1)) ^ b') <
                      2 * S.length * (2 * S.length) ^ b' := by
                    calc 2 * S.length * (fatCount pf1.steps d * (2 * S.length - (d + 1)) ^ b')
                        = (2 * S.length * fatCount pf1.steps d) * (2 * S.length - (d + 1)) ^ b' :=
                          (Nat.mul_assoc _ _ _).symm
                      _ ≤ ((2 * S.length - (d + 1)) * fatCount π.steps d) * (2 * S.length - (d + 1)) ^ b' :=
                          Nat.mul_le_mul_right _ h2n_F1
                      _ = (fatCount π.steps d * (2 * S.length - (d + 1))) * (2 * S.length - (d + 1)) ^ b' := by
                          rw [Nat.mul_comm _ (fatCount π.steps d)]
                      _ = fatCount π.steps d * ((2 * S.length - (d + 1)) * (2 * S.length - (d + 1)) ^ b') :=
                          Nat.mul_assoc _ _ _
                      _ = fatCount π.steps d * (2 * S.length - (d + 1)) ^ (b' + 1) := by
                          rw [← Nat.pow_succ']
                      _ < (2 * S.length) ^ (b' + 1) := hfat_pos
                      _ = 2 * S.length * (2 * S.length) ^ b' := by rw [Nat.pow_succ']
                  exact nat_lt_of_mul_lt_mul_left hstep
                have hratio : (2 * S'.length - (d + 1)) ^ b' * (2 * S.length) ^ b' ≤
                    (2 * S.length - (d + 1)) ^ b' * (2 * S'.length) ^ b' :=
                  ratio_pow_le (Nat.le_trans (Nat.le_add_right _ 1) hS'_len)
                have hpos_n : 0 < (2 * S.length) ^ b' := Nat.pow_pos (Nat.mul_pos Nat.two_pos hSpos)
                have hfinal : (fatCount pf1.steps d * (2 * S'.length - (d + 1)) ^ b') * (2 * S.length) ^ b' <
                    (2 * S'.length) ^ b' * (2 * S.length) ^ b' := by
                  calc (fatCount pf1.steps d * (2 * S'.length - (d + 1)) ^ b') * (2 * S.length) ^ b'
                      = fatCount pf1.steps d * ((2 * S'.length - (d + 1)) ^ b' * (2 * S.length) ^ b') :=
                        Nat.mul_assoc _ _ _
                    _ ≤ fatCount pf1.steps d * ((2 * S.length - (d + 1)) ^ b' * (2 * S'.length) ^ b') :=
                        Nat.mul_le_mul_left _ hratio
                    _ = (fatCount pf1.steps d * (2 * S.length - (d + 1)) ^ b') * (2 * S'.length) ^ b' := by
                        rw [Nat.mul_assoc]
                    _ < (2 * S.length) ^ b' * (2 * S'.length) ^ b' :=
                        Nat.mul_lt_mul_of_pos_right hpow_n (Nat.pow_pos (Nat.mul_pos Nat.two_pos hS'pos))
                    _ = (2 * S'.length) ^ b' * (2 * S.length) ^ b' := Nat.mul_comm _ _
                exact nat_lt_of_mul_lt_mul_right hfinal
              obtain ⟨pf1', hw1'⟩ := ih b' pf1 hS'_m hCNF1 hVars1 hw1 hfat1
              clear hfat1
              let pf0 := restrictProof (negLit l) π
              have hS'_eq : S.filter (fun v => decide (v ≠ (negLit l).var)) = S' := rfl
              have hCNF0 : CNFVarsIn S' (restrictedCNF cnf (negLit l)) :=
                hS'_eq ▸ restrictedCNF_varsIn (negLit l) hCNF
              have hVars0 : StepsVarsIn S' pf0.steps :=
                hS'_eq ▸ restrictSteps_varsIn (negLit l) hVars
              have hw0 : cnfWidth (restrictedCNF cnf (negLit l)) ≤ w₀ :=
                Nat.le_trans (restrictedCNF_width_le cnf (negLit l)) hw₀
              have hfat0 : 0 < S'.length →
                  fatCount pf0.steps d * (2 * S'.length - (d + 1)) ^ (b' + 1) < (2 * S'.length) ^ (b' + 1) := by
                intro hS'pos
                have hred0 := fatCount_restrict_le_orig π.steps d (negLit l)
                have hratio := ratio_pow_le (c := d + 1) (b := b' + 1) (Nat.le_trans (Nat.le_add_right _ 1) hS'_len)
                have hfinal : (fatCount pf0.steps d * (2 * S'.length - (d + 1)) ^ (b' + 1)) * (2 * S.length) ^ (b' + 1) <
                    (2 * S'.length) ^ (b' + 1) * (2 * S.length) ^ (b' + 1) := by
                  calc (fatCount pf0.steps d * (2 * S'.length - (d + 1)) ^ (b' + 1)) * (2 * S.length) ^ (b' + 1)
                      ≤ (fatCount π.steps d * (2 * S'.length - (d + 1)) ^ (b' + 1)) * (2 * S.length) ^ (b' + 1) :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hred0)
                    _ = fatCount π.steps d * ((2 * S'.length - (d + 1)) ^ (b' + 1) * (2 * S.length) ^ (b' + 1)) :=
                        Nat.mul_assoc _ _ _
                    _ ≤ fatCount π.steps d * ((2 * S.length - (d + 1)) ^ (b' + 1) * (2 * S'.length) ^ (b' + 1)) :=
                        Nat.mul_le_mul_left _ hratio
                    _ = (fatCount π.steps d * (2 * S.length - (d + 1)) ^ (b' + 1)) * (2 * S'.length) ^ (b' + 1) := by
                        rw [Nat.mul_assoc]
                    _ < (2 * S.length) ^ (b' + 1) * (2 * S'.length) ^ (b' + 1) :=
                        Nat.mul_lt_mul_of_pos_right hfat_pos (Nat.pow_pos (Nat.mul_pos Nat.two_pos hS'pos))
                    _ = (2 * S'.length) ^ (b' + 1) * (2 * S.length) ^ (b' + 1) := Nat.mul_comm _ _
                exact nat_lt_of_mul_lt_mul_right hfinal
              obtain ⟨pf0', hw0'⟩ := ih (b' + 1) pf0 hS'_m hCNF0 hVars0 hw0 hfat0
              clear hfat0
              obtain ⟨π', hw'⟩ := stitch_restricted_proofs l pf1' pf0'
              clear hCNF hCNF1 hCNF0 hVars hVars1 hVars0 hS'_m hS'_len
              exact ⟨π', Nat.le_trans hw' (Nat.max_le.mpr ⟨Nat.le_trans hw₀ (Nat.le_trans (Nat.le_max_left w₀ d) (Nat.le_add_right _ _)),
                Nat.max_le.mpr ⟨Nat.succ_le_succ hw1', hw0'⟩⟩)⟩

private theorem pow_add_ge_bernoulli (x c t : Nat) (ht : 1 ≤ t) :
    x ^ t + t * c * x ^ (t - 1) ≤ (x + c) ^ t := by
  induction t with
  | zero => cases ht
  | succ t ih =>
      cases t with
      | zero => simp only [Nat.zero_add, Nat.pow_one, Nat.one_mul, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.le_refl]
      | succ t' =>
          have ih' := ih (Nat.succ_le_succ (Nat.zero_le _))
          have hm := Nat.mul_le_mul_left (x + c) ih'
          rw [← Nat.pow_succ', show t' + 1 - 1 = t' from rfl] at hm
          have h0 : x * x ^ (t' + 1) = x ^ (t' + 2) := by rw [← Nat.pow_succ']
          have h1 : x * ((t' + 1) * c * x ^ t') = (t' + 1) * c * x ^ (t' + 1) := by
            rw [Nat.mul_left_comm, ← Nat.pow_succ']
          have h2 : c * x ^ (t' + 1) + (t' + 1) * c * x ^ (t' + 1) = (t' + 2) * c * x ^ (t' + 1) := by
            rw [show t' + 2 = 1 + (t' + 1) by omega, Nat.add_mul 1 (t' + 1) c, Nat.one_mul,
              Nat.add_mul c ((t' + 1) * c) (x ^ (t' + 1))]
          have h3 : c * ((t' + 1) * c * x ^ t') = (t' + 1) * c * c * x ^ t' := by
            rw [Nat.mul_left_comm, ← Nat.mul_assoc]
          have hexp : (x + c) * (x ^ (t' + 1) + (t' + 1) * c * x ^ t') =
              x ^ (t' + 2) + (t' + 2) * c * x ^ (t' + 1) + (t' + 1) * c * c * x ^ t' := by
            calc (x + c) * (x ^ (t' + 1) + (t' + 1) * c * x ^ t')
                = (x * x ^ (t' + 1) + c * x ^ (t' + 1)) +
                  (x * ((t' + 1) * c * x ^ t') + c * ((t' + 1) * c * x ^ t')) := by
                    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
              _ = x ^ (t' + 2) + c * x ^ (t' + 1) +
                  ((t' + 1) * c * x ^ (t' + 1) + (t' + 1) * c * c * x ^ t') := by
                    rw [h0, h1, h3]
              _ = x ^ (t' + 2) + (c * x ^ (t' + 1) + (t' + 1) * c * x ^ (t' + 1)) +
                  (t' + 1) * c * c * x ^ t' := by omega
              _ = x ^ (t' + 2) + (t' + 2) * c * x ^ (t' + 1) + (t' + 1) * c * c * x ^ t' := by
                    rw [h2]
          rw [hexp, show Nat.succ (t' + 1) = t' + 2 from rfl] at hm
          change x ^ (t' + 2) + (t' + 2) * c * x ^ (t' + 1) ≤ (x + c) ^ (t' + 2)
          omega

private theorem two_mul_pow_le_of_mul_ge {n c t : Nat} (hcn : c ≤ 2 * n) (ht : 1 ≤ t)
    (hge : 2 * n ≤ (t + 1) * c) : 2 * (2 * n - c) ^ t ≤ (2 * n) ^ t := by
  let x := 2 * n - c
  have hxc : x + c = 2 * n := Nat.sub_add_cancel hcn
  have htc : x ≤ t * c := by
    rw [Nat.add_mul, Nat.one_mul] at hge
    dsimp only [x]; omega
  have hpow : x ^ t = x * x ^ (t - 1) := by
    cases t with
    | zero => omega
    | succ t' => rw [Nat.pow_succ']; rfl
  have h1 : 2 * x ^ t = x ^ t + x * x ^ (t - 1) := by rw [← hpow]; omega
  have h2 : x * x ^ (t - 1) ≤ t * c * x ^ (t - 1) := Nat.mul_le_mul_right _ htc
  have h3 := pow_add_ge_bernoulli x c t ht
  rw [hxc] at h3
  change 2 * x ^ t ≤ (2 * n) ^ t
  omega

/-- **General DAG Ben-Sasson–Wigderson (`2001`) Width-to-Size Exponential Lower Bound:**
If `cnf` over `n` variables has initial width `≤ cnfWidth cnf` and every `DAGResProof cnf`
has width `≥ w`, then every `π : DAGResProof cnf` satisfies
`2 ^ ((w - cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size` (`[propext, Quot.sound]`). -/
theorem bsw_dag_width_to_size {n : Nat} {cnf : CNF n} {w : Nat}
    (hmin : ∀ π' : DAGResProof cnf, w ≤ π'.width) (π : DAGResProof cnf) :
    2 ^ ((w - cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size := by
  by_cases hn : n = 0
  · subst hn
    have hw : w ≤ 0 := Nat.le_trans (hmin π) (by have h := π.width_le_two_mul; rw [Nat.mul_zero] at h; exact h)
    have hz : (w - cnfWidth cnf) ^ 2 / (8 * 0) = 0 := by rw [Nat.mul_zero, Nat.div_zero]
    rw [hz, Nat.pow_zero]; exact π.one_le_size
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    set w₀ := cnfWidth cnf
    set Δ := w - w₀
    set K := Δ ^ 2 / (8 * n)
    by_cases hK0 : K = 0
    · rw [hK0, Nat.pow_zero]; exact π.one_le_size
    · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
      have hw_gt : w₀ < w := by
        rcases Nat.lt_or_ge w₀ w with hlt | hle
        · exact hlt
        · exfalso
          have hΔ0 : Δ = 0 := by dsimp only [Δ]; omega
          have : K = 0 := by dsimp only [K]; rw [hΔ0, Nat.zero_pow (Nat.succ_pos 1), Nat.zero_div]
          exact hK0 this
      have hw_le_2n : w ≤ 2 * n := Nat.le_trans (hmin π) π.width_le_two_mul
      have hΔ_ge2 : 2 ≤ Δ := by
        rcases Nat.lt_or_ge Δ 2 with hlt | hge
        · exfalso
          have hΔ1 : Δ = 1 := by dsimp only [Δ]; omega
          have h8n : 8 * n ≤ 1 := by
            have h1 : 8 * n ≤ K * (8 * n) := Nat.le_mul_of_pos_left (8 * n) hK_pos
            have hd : K * (8 * n) ≤ Δ ^ 2 := Nat.div_mul_le_self (Δ ^ 2) (8 * n)
            rw [hΔ1, Nat.one_pow] at hd
            omega
          omega
        · exact hge
      let a := (Δ - 1) / 2
      let b := Δ - 1 - a
      let d := w₀ + a
      let c := d + 1
      have ha_b : a + b = Δ - 1 := Nat.add_sub_cancel' (Nat.div_le_self _ 2)
      have hb_pos : 1 ≤ b := by
        have h2a : 2 * a ≤ Δ - 1 := Nat.mul_div_le (Δ - 1) 2
        dsimp only [b]; clear * - h2a hΔ_ge2; omega
      have hdb : d + b = w - 1 := by dsimp only [d, Δ]; clear * - ha_b hw_gt; omega
      have hc_lt : c < 2 * n := by dsimp only [c, d, Δ]; clear * - hw_le_2n hw_gt ha_b hΔ_ge2; omega
      have hcd_le : c ≤ 2 * n := Nat.le_of_lt hc_lt
      have h4bc : Δ ^ 2 < 4 * (b + 1) * c := by
        have hc_ge : a + 1 ≤ c := Nat.succ_le_succ (Nat.le_add_left a w₀)
        have h2a_eq : 2 * a + (Δ - 1) % 2 = Δ - 1 := Nat.div_add_mod (Δ - 1) 2
        have h_mod : (Δ - 1) % 2 = 0 ∨ (Δ - 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        have h4sq : 4 * (a + 1) * (a + 1) = (2 * (a + 1)) ^ 2 := by
          calc 4 * (a + 1) * (a + 1)
              = (2 * 2) * ((a + 1) * (a + 1)) := by rw [Nat.mul_assoc]
            _ = 2 * (2 * ((a + 1) * (a + 1))) := Nat.mul_assoc 2 2 _
            _ = 2 * ((a + 1) * (2 * (a + 1))) := by rw [Nat.mul_left_comm 2 (a + 1) (a + 1)]
            _ = (2 * (a + 1)) * (2 * (a + 1)) := (Nat.mul_assoc 2 (a + 1) (2 * (a + 1))).symm
            _ = (2 * (a + 1)) ^ 2 := (Nat.pow_two _).symm
        rcases h_mod with hm0 | hm1
        · have hb_eq : b = a := by clear * - ha_b hm0 h2a_eq; omega
          have hΔ_lt : Δ < 2 * (a + 1) := by clear * - hm0 h2a_eq hΔ_ge2; omega
          have hsq_lt : Δ ^ 2 < 4 * (a + 1) * (a + 1) := by
            rw [h4sq, Nat.pow_two, Nat.pow_two]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left Δ (Nat.le_of_lt hΔ_lt))
              (Nat.mul_lt_mul_of_pos_right hΔ_lt (Nat.succ_pos _))
          have hle : 4 * (a + 1) * (a + 1) ≤ 4 * (b + 1) * c := by
            rw [hb_eq]; exact Nat.mul_le_mul_left _ hc_ge
          exact Nat.lt_of_lt_of_le hsq_lt hle
        · have hb_eq : b = a + 1 := by clear * - ha_b hm1 h2a_eq; omega
          have hΔ_eq : Δ = 2 * (a + 1) := by clear * - hm1 h2a_eq hΔ_ge2; omega
          have hsq_eq : Δ ^ 2 = 4 * (a + 1) * (a + 1) := by rw [hΔ_eq, ← h4sq]
          have hlt1 : 4 * (a + 1) * (a + 1) < 4 * (a + 2) * (a + 1) := by
            have h4pos : 0 < 4 * (a + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
            have h2 : 4 * (a + 2) * (a + 1) = 4 * (a + 1) * (a + 2) := Nat.mul_right_comm 4 (a + 2) (a + 1)
            rw [h2]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) h4pos
          have hle2 : 4 * (a + 2) * (a + 1) ≤ 4 * (b + 1) * c := by
            rw [hb_eq]; exact Nat.mul_le_mul_left _ hc_ge
          exact Nat.lt_of_lt_of_le (hsq_eq ▸ hlt1) hle2
      have h2nK : 2 * n * K < (b + 1) * c := by
        have hdm := Nat.div_mul_le_self (Δ ^ 2) (8 * n)
        have h8 : 8 * n * K ≤ Δ ^ 2 := by dsimp only [K]; rw [Nat.mul_comm]; exact hdm
        have h4 : 4 * (2 * n * K) < 4 * ((b + 1) * c) := by
          have hl : 4 * (2 * n * K) = 8 * n * K := by
            rw [← Nat.mul_assoc 4 (2 * n) K, ← Nat.mul_assoc 4 2 n, show 4 * 2 = 8 from rfl]
          have hr : 4 * ((b + 1) * c) = 4 * (b + 1) * c := (Nat.mul_assoc 4 (b + 1) c).symm
          rw [hl, hr]
          exact Nat.lt_of_le_of_lt h8 h4bc
        clear * - h4; omega
      let t := b / K
      have hbt : b < K * (t + 1) := by
        have hdm := Nat.div_add_mod b K
        have hmod := Nat.mod_lt b hK_pos
        dsimp only [t]; rw [Nat.mul_add, Nat.mul_one]; clear * - hdm hmod; omega
      have htc_ge : 2 * n ≤ (t + 1) * c := by
        have hmul : 2 * n * K < K * (t + 1) * c :=
          Nat.lt_of_lt_of_le h2nK (Nat.mul_le_mul_right c hbt)
        rw [Nat.mul_comm (2 * n) K, Nat.mul_assoc] at hmul
        exact Nat.le_of_lt (nat_lt_of_mul_lt_mul_left hmul)
      have ht_pos : 1 ≤ t := by
        rcases Nat.lt_or_ge t 1 with hlt | hge
        · exfalso
          have ht0 : t = 0 := Nat.lt_one_iff.mp hlt
          rw [ht0, Nat.zero_add, Nat.one_mul] at htc_ge
          exact Nat.not_lt_of_le htc_ge hc_lt
        · exact hge
      have htwo_t : 2 * (2 * n - c) ^ t ≤ (2 * n) ^ t :=
        two_mul_pow_le_of_mul_ge hcd_le ht_pos htc_ge
      have hpow_tK : 2 ^ K * (2 * n - c) ^ (t * K) ≤ (2 * n) ^ (t * K) := by
        have h1 : (2 * (2 * n - c) ^ t) ^ K ≤ ((2 * n) ^ t) ^ K := Nat.pow_le_pow_left htwo_t K
        rwa [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
      have htk_le : t * K ≤ b := Nat.div_mul_le_self b K
      have hpow_b : 2 ^ K * (2 * n - c) ^ b ≤ (2 * n) ^ b := by
        let r := b - t * K
        have hbr : t * K + r = b := Nat.add_sub_cancel' htk_le
        have hr_le : (2 * n - c) ^ r ≤ (2 * n) ^ r := Nat.pow_le_pow_left (Nat.sub_le (2 * n) c) r
        calc 2 ^ K * (2 * n - c) ^ b
            = 2 ^ K * ((2 * n - c) ^ (t * K) * (2 * n - c) ^ r) := by rw [← hbr, Nat.pow_add]
          _ = (2 ^ K * (2 * n - c) ^ (t * K)) * (2 * n - c) ^ r := (Nat.mul_assoc _ _ _).symm
          _ ≤ (2 * n) ^ (t * K) * (2 * n) ^ r := Nat.mul_le_mul hpow_tK hr_le
          _ = (2 * n) ^ b := by rw [← Nat.pow_add, hbr]
      rcases Nat.lt_or_ge π.size (2 ^ K) with hS_lt | hge
      · exfalso
        let S := List.finRange n
        have hS_len : S.length = n := List.length_finRange
        have hCNF_S : CNFVarsIn S cnf := fun _ _ lt _ => List.mem_finRange lt.var
        have hVars_S : StepsVarsIn S π.steps := fun _ _ lt _ => List.mem_finRange lt.var
        have hfat_cond : 0 < S.length →
            fatCount π.steps d * (2 * S.length - (d + 1)) ^ b < (2 * S.length) ^ b := fun _ => by
          rw [hS_len]
          have hfc_le : fatCount π.steps d ≤ π.size := fatCount_le_length π.steps d
          have h1 : fatCount π.steps d * (2 * n - c) ^ b < 2 ^ K * (2 * n - c) ^ b := by
            have hpos_r : 0 < (2 * n - c) ^ b := Nat.pow_pos (Nat.sub_pos_of_lt hc_lt)
            exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hfc_le hS_lt) hpos_r
          exact Nat.lt_of_lt_of_le h1 hpow_b
        obtain ⟨π', hw'⟩ := bsw_dag_narrow_aux w₀ d n b π (by rw [hS_len]) hCNF_S hVars_S (Nat.le_refl _) hfat_cond
        have hmin_π' := hmin π'
        have hmax : max w₀ d = d := Nat.max_eq_right (Nat.le_add_right w₀ a)
        rw [hmax, hdb] at hw'
        exact Nat.not_lt_of_le (Nat.le_trans hmin_π' hw')
          (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hw_gt) Nat.one_pos)
      · exact hge

/-! ## Section 3: Tseitin Parity Formulas, Expansion-to-Width, & Explicit Expander Lower Bound -/

/-! ### Finite Word Enumeration & Bitwise XOR Infrastructure (`Classical.choice`-Free) -/

/-- Enumerate all `2 ^ k` Boolean words of length `k`. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allWords k).map (false :: ·) ++ (allWords k).map (true :: ·)

private theorem mem_allWords_iff (k : Nat) (w : List Bool) : w ∈ allWords k ↔ w.length = k := by
  induction k generalizing w with
  | zero =>
      cases w with
      | nil => exact Iff.intro (fun _ => rfl) (fun _ => List.mem_cons_self)
      | cons _ _ =>
          exact Iff.intro
            (fun h => by cases (List.mem_singleton.mp h))
            (fun h => by cases h)
  | succ k ih =>
      cases w with
      | nil =>
          dsimp only [allWords]
          constructor
          · intro h
            rcases List.mem_append.mp h with h1 | h2
            · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
            · obtain ⟨_, _, hc⟩ := List.mem_map.mp h2; cases hc
          · intro h; cases h
      | cons b bs =>
          simp only [allWords, List.mem_append, List.mem_map, List.cons.injEq, List.length_cons]
          constructor
          · rintro (⟨xs, hx, rfl, rfl⟩ | ⟨xs, hx, rfl, rfl⟩) <;> exact congrArg Nat.succ ((ih xs).mp hx)
          · intro h
            have hbs : bs ∈ allWords k := (ih bs).mpr (Nat.succ.inj h)
            cases b
            · exact Or.inl ⟨bs, hbs, rfl, rfl⟩
            · exact Or.inr ⟨bs, hbs, rfl, rfl⟩

/-- View a Boolean word `w` as an `Assignment n` (padding out-of-range coordinates with `false`). -/
def wordAssign {n : Nat} (w : List Bool) : Assignment n :=
  fun i => w[i.val]?.getD false

/-- Serialize an `Assignment n` into a length-`n` Boolean word. -/
def assignToWord {n : Nat} (a : Assignment n) : List Bool :=
  (List.finRange n).map a

private theorem assignToWord_length {n : Nat} (a : Assignment n) : (assignToWord a).length = n := by
  rw [assignToWord, List.length_map, List.length_finRange]

private theorem wordAssign_assignToWord {n : Nat} (a : Assignment n) (i : Fin n) :
    wordAssign (assignToWord a) i = a i := by
  dsimp only [wordAssign, assignToWord]
  have hi : i.val < ((List.finRange n).map a).length := by
    rw [List.length_map, List.length_finRange]; exact i.isLt
  rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map, List.getElem_finRange]
  rfl

/-- Fold XOR over `f` applied to every element of a list. -/
def xorList {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => xor (f x) (xorList f xs)

private theorem xorList_append {α : Type} (f : α → Bool) (xs ys : List α) :
    xorList f (xs ++ ys) = xor (xorList f xs) (xorList f ys) := by
  induction xs with
  | nil => rw [List.nil_append, xorList, Bool.false_xor]
  | cons x xs ih =>
      simp only [List.cons_append, xorList, ih]
      cases f x <;> cases xorList f xs <;> cases xorList f ys <;> rfl

private theorem xorList_filter {α : Type} (f : α → Bool) (p : α → Bool) (xs : List α) :
    xorList f (xs.filter p) = xorList (fun x => if p x then f x else false) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases hp : p x <;> simp only [xorList, hp, Bool.false_eq_true, ↓reduceIte, ih, Bool.false_xor]

private theorem xorList_false {α : Type} (xs : List α) : xorList (fun _ => false) xs = false := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [xorList, Bool.false_xor, ih]

private theorem xorList_xor {α : Type} (g h : α → Bool) (xs : List α) :
    xor (xorList g xs) (xorList h xs) = xorList (fun x => xor (g x) (h x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [xorList, ← ih]
      cases g x <;> cases h x <;> cases xorList g xs <;> cases xorList h xs <;> rfl

private theorem xorList_swap {α β : Type} (f : α → β → Bool) (xs : List α) (ys : List β) :
    xorList (fun x => xorList (f x) ys) xs = xorList (fun y => xorList (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (xorList_false ys).symm
  | cons x xs ihx => simp only [xorList, ihx, xorList_xor]

/-! ### Tseitin Graphs, Cut-Parity Double Counting, & Unsatisfiability -/

/-- Finite undirected loopless multigraph for Tseitin parity formulas. -/
structure TseitinGraph where
  numV : Nat
  numE : Nat
  endpoints : Fin numE → Fin numV × Fin numV
  no_self_loop : ∀ e, (endpoints e).1 ≠ (endpoints e).2

/-- List of edges incident to vertex `v` in `TseitinGraph G`. -/
def incEdges (G : TseitinGraph) (v : Fin G.numV) : List (Fin G.numE) :=
  (List.finRange G.numE).filter fun e => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v)

private theorem mem_incEdges {G : TseitinGraph} {v : Fin G.numV} {e : Fin G.numE} :
    e ∈ incEdges G v ↔ (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v := by
  simp only [incEdges, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Bool.or_eq_true]

/-- List of boundary edges crossing between vertex set `S` and its complement in `G`. -/
def cutEdges (G : TseitinGraph) (S : List (Fin G.numV)) : List (Fin G.numE) :=
  (List.finRange G.numE).filter fun e =>
    xor (memBool (G.endpoints e).1 S) (memBool (G.endpoints e).2 S)

private theorem nodup_cutEdges (G : TseitinGraph) (S : List (Fin G.numV)) :
    (cutEdges G S).Nodup :=
  (List.nodup_finRange G.numE).filter _

private theorem mem_cutEdges {G : TseitinGraph} {S : List (Fin G.numV)} {e : Fin G.numE} :
    e ∈ cutEdges G S ↔
      xor (memBool (G.endpoints e).1 S) (memBool (G.endpoints e).2 S) = true := by
  dsimp only [cutEdges]
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange e, h⟩⟩

/-- Parity (XOR) of edge assignment `a` across all edges incident to vertex `v`. -/
def parityAt (G : TseitinGraph) (v : Fin G.numV) (a : Assignment G.numE) : Bool :=
  xorList a (incEdges G v)

/-- Global parity (XOR) of vertex charges across all vertices of `G`. -/
def totalCharge (G : TseitinGraph) (charge : Fin G.numV → Bool) : Bool :=
  xorList charge (List.finRange G.numV)

/-- **Double-Counting Cut-Parity Lemma:**
For any duplicate-free vertex set `S`, the XOR of vertex parities in `S` equals the XOR of edge
values crossing the boundary `cutEdges G S`. -/
theorem xor_parityAt_eq_cutEdges (G : TseitinGraph) (S : List (Fin G.numV)) (hnd : S.Nodup)
    (a : Assignment G.numE) :
    xorList (fun v => parityAt G v a) S = xorList a (cutEdges G S) := by
  have h1 : xorList (fun v => parityAt G v a) S =
      xorList (fun v => xorList (fun e =>
        if decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) then a e else false)
        (List.finRange G.numE)) S := by
    congr 1; funext v; exact xorList_filter a _ (List.finRange G.numE)
  rw [h1, xorList_swap]
  have hinner : ∀ (e : Fin G.numE) (vs : List (Fin G.numV)), vs.Nodup →
      xorList (fun v => if decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) then a e else false) vs =
        if xor (memBool (G.endpoints e).1 vs) (memBool (G.endpoints e).2 vs) then a e else false := by
    intro e vs hvs
    induction vs with
    | nil => dsimp only [xorList, memBool, List.any_nil]; rfl
    | cons v vs ih =>
        have hv_nin : v ∉ vs := (List.nodup_cons.mp hvs).1
        have hvs_nd : vs.Nodup := (List.nodup_cons.mp hvs).2
        dsimp only [xorList]
        rw [ih hvs_nd]
        by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
        · exact False.elim (G.no_self_loop e (h1.trans h2.symm))
        · have hm1c : memBool (G.endpoints e).1 (v :: vs) = true := by
            dsimp only [memBool, List.any_cons]; rw [decide_eq_true h1, Bool.true_or]
          have hm2c : memBool (G.endpoints e).2 (v :: vs) = memBool (G.endpoints e).2 vs := by
            dsimp only [memBool, List.any_cons]; rw [decide_eq_false h2, Bool.false_or]
          have hm1v : memBool (G.endpoints e).1 vs = false := memBool_eq_false.mpr (h1 ▸ hv_nin)
          have hcond : decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) = true := by
            rw [decide_eq_true h1, Bool.true_or]; rfl
          rw [hcond, hm1c, hm2c, hm1v, ite_true_val rfl, Bool.false_xor, Bool.true_xor]
          cases a e <;> cases memBool (G.endpoints e).2 vs <;> rfl
        · have hm1c : memBool (G.endpoints e).1 (v :: vs) = memBool (G.endpoints e).1 vs := by
            dsimp only [memBool, List.any_cons]; rw [decide_eq_false h1, Bool.false_or]
          have hm2c : memBool (G.endpoints e).2 (v :: vs) = true := by
            dsimp only [memBool, List.any_cons]; rw [decide_eq_true h2, Bool.true_or]
          have hm2v : memBool (G.endpoints e).2 vs = false := memBool_eq_false.mpr (h2 ▸ hv_nin)
          have hcond : decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) = true := by
            rw [decide_eq_true h2, Bool.or_true]; rfl
          rw [hcond, hm1c, hm2c, hm2v, ite_true_val rfl, Bool.xor_false, Bool.xor_true]
          cases a e <;> cases memBool (G.endpoints e).1 vs <;> rfl
        · have hm1c : memBool (G.endpoints e).1 (v :: vs) = memBool (G.endpoints e).1 vs := by
            dsimp only [memBool, List.any_cons]; rw [decide_eq_false h1, Bool.false_or]
          have hm2c : memBool (G.endpoints e).2 (v :: vs) = memBool (G.endpoints e).2 vs := by
            dsimp only [memBool, List.any_cons]; rw [decide_eq_false h2, Bool.false_or]
          have hcond : decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) = false := by
            rw [decide_eq_false h1, decide_eq_false h2]; rfl
          rw [hcond, hm1c, hm2c, ite_false_val Bool.false_ne_true, Bool.false_xor]
  have h2 : xorList (fun e => xorList (fun v =>
      if decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) then a e else false) S)
      (List.finRange G.numE) =
      xorList (fun e =>
        if xor (memBool (G.endpoints e).1 S) (memBool (G.endpoints e).2 S) then a e else false)
        (List.finRange G.numE) := by
    congr 1; funext e; exact hinner e S hnd
  rw [h2, ← xorList_filter]
  rfl

/-- All-vertices XOR of edge parities is always `false`. -/
theorem xor_parityAt_all_false (G : TseitinGraph) (a : Assignment G.numE) :
    xorList (fun v => parityAt G v a) (List.finRange G.numV) = false := by
  rw [xor_parityAt_eq_cutEdges G (List.finRange G.numV) (List.nodup_finRange G.numV) a]
  have hcut : cutEdges G (List.finRange G.numV) = [] := by
    apply list_eq_nil_iff_forall_not_mem.mpr
    intro e he
    rw [mem_cutEdges] at he
    have hm1 : memBool (G.endpoints e).1 (List.finRange G.numV) = true :=
      memBool_eq_true.mpr (List.mem_finRange _)
    have hm2 : memBool (G.endpoints e).2 (List.finRange G.numV) = true :=
      memBool_eq_true.mpr (List.mem_finRange _)
    rw [hm1, hm2] at he
    cases he
  rw [hcut]; rfl

/-- Exact CNF encoding of `xorList a vs = target`. -/
def parityClausesAux {n : Nat} : List (Fin n) → Bool → CNF n
  | [], target => if target then [[]] else []
  | v :: vs, target =>
      (parityClausesAux vs (!target)).map (fun c => ⟨v, false⟩ :: c) ++
      (parityClausesAux vs target).map (fun c => ⟨v, true⟩ :: c)

private theorem cnf_eval_map_cons {n : Nat} (lt : Lit n) (cnf : CNF n) (a : Assignment n) :
    CNF.eval (cnf.map (fun c => lt :: c)) a = (Lit.eval lt a || CNF.eval cnf a) := by
  induction cnf with
  | nil => dsimp only [List.map_nil, CNF.eval, List.all_nil]; cases Lit.eval lt a <;> rfl
  | cons c cs ih =>
      have hsplit : CNF.eval ((c :: cs).map (fun c => lt :: c)) a =
          ((Lit.eval lt a || Clause.eval c a) && CNF.eval (cs.map (fun c => lt :: c)) a) := rfl
      have hcons : CNF.eval (c :: cs) a = (Clause.eval c a && CNF.eval cs a) := rfl
      rw [hsplit, ih, hcons]
      cases Lit.eval lt a <;> cases Clause.eval c a <;> cases CNF.eval cs a <;> rfl

/-- `parityClausesAux vs target` evaluates to `true` iff `xorList a vs == target`. -/
theorem parityClausesAux_eval {n : Nat} (vs : List (Fin n)) (target : Bool) (a : Assignment n) :
    (parityClausesAux vs target).eval a = (xorList a vs == target) := by
  induction vs generalizing target with
  | nil =>
      cases target <;>
        dsimp only [parityClausesAux, CNF.eval, List.all_cons, List.all_nil,
          Clause.eval, List.any_nil, xorList] <;> rfl
  | cons v vs ih =>
      simp only [parityClausesAux, CNF.eval, List.all_append]
      change (CNF.eval ((parityClausesAux vs (!target)).map (fun c => ⟨v, false⟩ :: c)) a &&
              CNF.eval ((parityClausesAux vs target).map (fun c => ⟨v, true⟩ :: c)) a) =
        (xor (a v) (xorList a vs) == target)
      rw [cnf_eval_map_cons, cnf_eval_map_cons, ih (!target), ih target]
      dsimp only [Lit.eval]
      cases a v <;> cases xorList a vs <;> cases target <;> rfl

private theorem parityClausesAux_len_le {n : Nat} (vs : List (Fin n)) (target : Bool) :
    ∀ c ∈ parityClausesAux vs target, c.length ≤ vs.length := by
  induction vs generalizing target with
  | nil =>
      intro c hc
      cases target with
      | false => cases hc
      | true =>
          dsimp only [parityClausesAux, ite_true] at hc
          rcases List.mem_singleton.mp hc with rfl
          exact Nat.le_refl 0
  | cons v vs ih =>
      intro c hc
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · have h := ih (!target) c₀ hc₀
        rw [List.length_cons, List.length_cons]
        exact Nat.succ_le_succ h
      · have h := ih target c₀ hc₀
        rw [List.length_cons, List.length_cons]
        exact Nat.succ_le_succ h

/-- Full Tseitin CNF encoding `parityAt G v a = charge v` for every vertex `v` of `G`. -/
def tseitinCNF (G : TseitinGraph) (charge : Fin G.numV → Bool) : CNF G.numE :=
  (List.finRange G.numV).flatMap fun v => parityClausesAux (incEdges G v) (charge v)

/-- Maximum degree `D` of `G` bounds `cnfWidth (tseitinCNF G charge) ≤ D`. -/
theorem tseitinCNF_width_le (G : TseitinGraph) (charge : Fin G.numV → Bool) (D : Nat)
    (hdeg : ∀ v, (incEdges G v).length ≤ D) :
    cnfWidth (tseitinCNF G charge) ≤ D := by
  apply cnfWidth_le_of_all
  intro c hc
  rw [tseitinCNF, List.mem_flatMap] at hc
  obtain ⟨v, _, hcv⟩ := hc
  have hcw_le : clauseWidth c ≤ c.length :=
    nodup_length_le_of_subset _ _ (nodup_dedupLits c) (fun x hx => mem_dedupLits.mp hx)
  exact Nat.le_trans hcw_le (Nat.le_trans (parityClausesAux_len_le _ _ c hcv) (hdeg v))

/-- `tseitinCNF G charge` is satisfied by `a` iff every vertex `v` satisfies `parityAt G v a = charge v`. -/
theorem tseitinCNF_eval_iff (G : TseitinGraph) (charge : Fin G.numV → Bool) (a : Assignment G.numE) :
    (tseitinCNF G charge).eval a = true ↔ ∀ v, parityAt G v a = charge v := by
  simp only [tseitinCNF, CNF.eval, List.all_eq_true, List.mem_flatMap]
  constructor
  · intro h v
    have hev : (parityClausesAux (incEdges G v) (charge v)).eval a = true := by
      simp only [CNF.eval, List.all_eq_true]
      intro c hc
      exact h c ⟨v, List.mem_finRange v, hc⟩
    rw [parityClausesAux_eval] at hev
    exact bool_beq_eq.mp hev
  · intro h c ⟨v, _, hcv⟩
    have hev : (parityClausesAux (incEdges G v) (charge v)).eval a = true := by
      rw [parityClausesAux_eval]; exact bool_beq_eq.mpr (h v)
    simp only [CNF.eval, List.all_eq_true] at hev
    exact hev c hcv

/-- **Tseitin Parity Unsatisfiability:**
If `totalCharge G charge = true` (odd number of odd-charged vertices), `tseitinCNF G charge`
is unsatisfiable and maps to `OptimalProofSystems.unSatWord ... = true` (`[propext, Quot.sound]`). -/
theorem tseitinCNF_unsat (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) :
    (tseitinCNF G charge).Unsatisfiable := by
  intro a
  cases ha : CNF.eval (tseitinCNF G charge) a with
  | false => rfl
  | true =>
      exfalso
      have hall := (tseitinCNF_eval_iff G charge a).mp ha
      have hxor : totalCharge G charge = xorList (fun v => parityAt G v a) (List.finRange G.numV) := by
        dsimp only [totalCharge]
        congr 1; funext v; exact (hall v).symm
      rw [xor_parityAt_all_false, hodd] at hxor
      cases hxor

/-- Word-level unsatisfiability: odd `totalCharge` implies `unSatWord (encodeFormula (tseitinCNF G charge).toFormula) = true`. -/
theorem tseitinFormula_unsat (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) :
    OptimalProofSystems.unSatWord (encodeFormula (tseitinCNF G charge).toFormula) = true :=
  (CNF.unsat_iff_unSatWord (tseitinCNF G charge)).mp (tseitinCNF_unsat G charge hodd)

/-! ### Graph Connectedness, Path Flipping, & BSW Charge Measure `μ` -/

/-- Undirected walk between vertices `u` and `v` in `TseitinGraph G`. -/
inductive Walk (G : TseitinGraph) : Fin G.numV → Fin G.numV → Prop
  | nil (u : Fin G.numV) : Walk G u u
  | step {u m v : Fin G.numV} (e : Fin G.numE) :
      (G.endpoints e = (u, m) ∨ G.endpoints e = (m, u)) → Walk G m v → Walk G u v

/-- Graph connectedness: every pair of vertices is joined by a `Walk`. -/
def IsConnected (G : TseitinGraph) : Prop :=
  ∀ u v : Fin G.numV, Walk G u v

/-- Concatenation of two walks `Walk G u m` and `Walk G m v`. -/
theorem walk_trans {G : TseitinGraph} {u m v : Fin G.numV}
    (h1 : Walk G u m) (h2 : Walk G m v) : Walk G u v := by
  induction h1 with
  | nil _ => exact h2
  | step e he _ ih => exact .step e he (ih h2)

/-- Flip the Boolean assignment of a single edge `e`. -/
def flipEdge {n : Nat} (a : Assignment n) (e : Fin n) : Assignment n :=
  fun x => if x = e then !a x else a x

private theorem xorList_flipEdge {n : Nat} (a : Assignment n) (e : Fin n) (xs : List (Fin n))
    (hnd : xs.Nodup) :
    xorList (flipEdge a e) xs = xor (memBool e xs) (xorList a xs) := by
  induction xs with
  | nil => dsimp only [xorList, memBool, List.any_nil]; rfl
  | cons x xs ih =>
      have hx_nin : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
      dsimp only [xorList]
      rw [ih hxs_nd]
      by_cases hxe : x = e
      · subst hxe
        have hm1 : memBool x (x :: xs) = true := by
          dsimp only [memBool, List.any_cons]; rw [decide_eq_true rfl, Bool.true_or]
        have hm2 : memBool x xs = false := memBool_eq_false.mpr hx_nin
        have hfx : flipEdge a x x = !a x := by
          dsimp only [flipEdge]; rw [ite_true_val rfl]
        rw [hm1, hm2, hfx]
        cases a x <;> cases xorList a xs <;> rfl
      · have hex : e ≠ x := fun h => hxe h.symm
        have hm1 : memBool e (x :: xs) = memBool e xs := by
          dsimp only [memBool, List.any_cons]; rw [decide_eq_false hex, Bool.false_or]
        have hfx : flipEdge a e x = a x := by
          dsimp only [flipEdge]; rw [ite_false_val hxe]
        rw [hm1, hfx]
        cases a x <;> cases memBool e xs <;> cases xorList a xs <;> rfl

/-- Flipping edge `e` toggles `parityAt G v` exactly at the two endpoints of `e`. -/
theorem parityAt_flipEdge (G : TseitinGraph) (a : Assignment G.numE) (e : Fin G.numE)
    (v : Fin G.numV) :
    parityAt G v (flipEdge a e) =
      xor (xor (decide ((G.endpoints e).1 = v)) (decide ((G.endpoints e).2 = v))) (parityAt G v a) := by
  dsimp only [parityAt]
  have hnd : (incEdges G v).Nodup := (List.nodup_finRange G.numE).filter _
  rw [xorList_flipEdge a e (incEdges G v) hnd]
  have hmem : memBool e (incEdges G v) =
      xor (decide ((G.endpoints e).1 = v)) (decide ((G.endpoints e).2 = v)) := by
    by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
    · exact False.elim (G.no_self_loop e (h1.trans h2.symm))
    · have hm : e ∈ incEdges G v := List.mem_filter.mpr
        ⟨List.mem_finRange e, by rw [decide_eq_true h1, Bool.true_or]; decide⟩
      rw [memBool_eq_true.mpr hm, decide_eq_true h1, decide_eq_false h2]; rfl
    · have hm : e ∈ incEdges G v := List.mem_filter.mpr
        ⟨List.mem_finRange e, by rw [decide_eq_true h2, Bool.or_true]; decide⟩
      rw [memBool_eq_true.mpr hm, decide_eq_false h1, decide_eq_true h2]; rfl
    · have hm : e ∉ incEdges G v := by
        intro hin
        have h2' := (List.mem_filter.mp hin).2
        rw [decide_eq_false h1, decide_eq_false h2] at h2'
        cases h2'
      rw [memBool_eq_false.mpr hm, decide_eq_false h1, decide_eq_false h2]; rfl
  rw [hmem]

private theorem walk_flip {G : TseitinGraph} {u v : Fin G.numV} (hw : Walk G u v) :
    ∀ a : Assignment G.numE, ∃ a' : Assignment G.numE,
      ∀ w, parityAt G w a' = xor (xor (decide (w = u)) (decide (w = v))) (parityAt G w a) := by
  induction hw with
  | nil u =>
      intro a
      refine ⟨a, fun w => ?_⟩
      rw [Bool.xor_self, Bool.false_xor]
  | @step u m v e he hrest ih =>
      intro a
      obtain ⟨a₁, ha₁⟩ := ih a
      refine ⟨flipEdge a₁ e, fun w => ?_⟩
      rw [parityAt_flipEdge, ha₁ w]
      have hpar : xor (decide ((G.endpoints e).1 = w)) (decide ((G.endpoints e).2 = w)) =
          xor (decide (w = u)) (decide (w = m)) := by
        rcases he with h | h <;> rw [h] <;> dsimp only <;>
          by_cases hwu : w = u <;> by_cases hwm : w = m
        · subst hwu; subst hwm; rfl
        · subst hwu; simp only [hwm, Ne.symm hwm, decide_true, decide_false, Bool.xor_false, Bool.false_xor]
        · subst hwm; simp only [hwu, Ne.symm hwu, decide_true, decide_false, Bool.xor_false, Bool.false_xor]
        · simp only [hwu, hwm, Ne.symm hwu, Ne.symm hwm, decide_false, Bool.false_xor]
        · subst hwu; subst hwm; rfl
        · subst hwu; simp only [hwm, Ne.symm hwm, decide_true, decide_false, Bool.xor_false, Bool.false_xor]
        · subst hwm; simp only [hwu, Ne.symm hwu, decide_true, decide_false, Bool.xor_false, Bool.false_xor]
        · simp only [hwu, hwm, Ne.symm hwu, Ne.symm hwm, decide_false, Bool.false_xor]
      rw [hpar]
      cases decide (w = u) <;> cases decide (w = m) <;> cases decide (w = v) <;>
        cases parityAt G w a <;> rfl

/-- Boolean test checking whether assignment `a` satisfies the Tseitin parity constraints on every vertex in `S`. -/
def satSubset (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (S : List (Fin G.numV)) (a : Assignment G.numE) : Bool :=
  S.all fun v => decide (parityAt G v a = charge v)

private theorem filter_length_le_of_imp {α : Type} (xs : List α) (p p' : α → Bool)
    (himp : ∀ x ∈ xs, p' x = true → p x = true) :
    (xs.filter p').length ≤ (xs.filter p).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
      simp only [List.filter_cons]
      have hy := himp y List.mem_cons_self
      have ih' := ih (fun z hz => himp z (List.mem_cons_of_mem _ hz))
      cases hp'y : p' y <;> cases hpy : p y
      · simp only [hp'y, hpy, Bool.false_eq_true, ↓reduceIte]; exact ih'
      · simp only [hp'y, hpy, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.le_trans ih' (Nat.le_succ _)
      · rw [hp'y, hpy] at hy; exact False.elim (Bool.false_ne_true (hy rfl))
      · simp only [hp'y, hpy, ↓reduceIte, List.length_cons]
        exact Nat.add_le_add_right ih' 1

private theorem filter_strict_dec {α : Type} (xs : List α) (p p' : α → Bool)
    (himp : ∀ x ∈ xs, p' x = true → p x = true)
    (hdrop : ∃ u ∈ xs, p u = true ∧ p' u = false) :
    (xs.filter p').length < (xs.filter p).length := by
  induction xs with
  | nil => obtain ⟨_, h, _⟩ := hdrop; cases h
  | cons x xs ih =>
      simp only [List.filter_cons]
      have himp' : ∀ y ∈ xs, p' y = true → p y = true := fun y hy => himp y (List.mem_cons_of_mem _ hy)
      rcases hdrop with ⟨u, hu, hpu, hp'u⟩
      rcases List.mem_cons.mp hu with rfl | hu_xs
      · simp only [hpu, hp'u, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.lt_succ_of_le (filter_length_le_of_imp xs p p' himp')
      · have ih' := ih himp' ⟨u, hu_xs, hpu, hp'u⟩
        have hx := himp x List.mem_cons_self
        cases hp'x : p' x <;> cases hpx : p x
        · simp only [hp'x, hpx, Bool.false_eq_true, ↓reduceIte]; exact ih'
        · simp only [hp'x, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact Nat.lt_trans ih' (Nat.lt_succ_self _)
        · rw [hp'x, hpx] at hx; exact False.elim (Bool.false_ne_true (hx rfl))
        · simp only [hp'x, hpx, ↓reduceIte, List.length_cons]
          exact Nat.add_lt_add_right ih' 1

/-- In a connected graph, any proper subset of vertices `S` (`∃ v₀ ∉ S`) admits a satisfying edge assignment for `satSubset G charge S`. -/
theorem connected_subcharge_sat (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (S : List (Fin G.numV)) (hprop : ∃ v₀, v₀ ∉ S) :
    ∃ a : Assignment G.numE, satSubset G charge S a = true := by
  obtain ⟨v₀, hv₀⟩ := hprop
  let badCount (a : Assignment G.numE) : Nat :=
    (S.filter fun v => decide (parityAt G v a ≠ charge v)).length
  have hsat_of_nil : ∀ a : Assignment G.numE,
      S.filter (fun v => decide (parityAt G v a ≠ charge v)) = [] →
      ∃ a' : Assignment G.numE, satSubset G charge S a' = true := by
    intro a hemp
    refine ⟨a, List.all_eq_true.mpr fun v hv => decide_eq_true ?_⟩
    cases hdec : decide (parityAt G v a = charge v) with
    | true => exact of_decide_eq_true hdec
    | false =>
        exfalso
        have hmem : v ∈ S.filter (fun v => decide (parityAt G v a ≠ charge v)) :=
          List.mem_filter.mpr ⟨hv, decide_eq_true (of_decide_eq_false hdec)⟩
        rw [hemp] at hmem; cases hmem
  have haux : ∀ k : Nat, ∀ a : Assignment G.numE, badCount a ≤ k →
      ∃ a' : Assignment G.numE, satSubset G charge S a' = true := by
    intro k
    induction k with
    | zero =>
        intro a hk
        exact hsat_of_nil a (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk))
    | succ k ih =>
        intro a hk
        cases hfilt : S.filter (fun v => decide (parityAt G v a ≠ charge v)) with
        | nil => exact hsat_of_nil a hfilt
        | cons u rest =>
            have hu_mem : u ∈ S.filter (fun v => decide (parityAt G v a ≠ charge v)) := by
              rw [hfilt]; exact List.mem_cons_self
            obtain ⟨hu_S, hu_bad⟩ := List.mem_filter.mp hu_mem
            have hu_neq : parityAt G u a ≠ charge u := of_decide_eq_true hu_bad
            obtain ⟨a', ha'⟩ := walk_flip (hconn u v₀) a
            have huv₀ : u ≠ v₀ := fun h => hv₀ (h ▸ hu_S)
            have hdec : badCount a' < badCount a := by
              apply filter_strict_dec S
              · intro w hw hbad'
                have hwv₀ : w ≠ v₀ := fun h => hv₀ (h ▸ hw)
                have hneq' : parityAt G w a' ≠ charge w := of_decide_eq_true hbad'
                rw [ha' w] at hneq'
                by_cases hwu : w = u
                · subst hwu
                  simp only [decide_true, decide_eq_false huv₀, Bool.xor_false, Bool.true_xor] at hneq'
                  cases hp : parityAt G w a <;> cases hc : charge w <;> rw [hp, hc] at hu_neq hneq' <;>
                    first | exact False.elim (hu_neq rfl) | exact False.elim (hneq' rfl)
                · simp only [decide_eq_false hwu, decide_eq_false hwv₀, Bool.xor_false, Bool.false_xor] at hneq'
                  exact decide_eq_true hneq'
              · refine ⟨u, hu_S, hu_bad, decide_eq_false ?_⟩
                rw [ha' u]
                simp only [decide_true, decide_eq_false huv₀, Bool.xor_false, Bool.true_xor]
                cases hp : parityAt G u a <;> cases hc : charge u <;> simp only [hp, hc] at hu_neq <;>
                  first | exact absurd rfl hu_neq | exact fun h => h rfl
            exact ih a' (by clear * - hk hdec; omega)
  exact haux (badCount (fun _ => false)) (fun _ => false) (Nat.le_refl _)

/-! ### Constructive BSW Charge Measure `mu` & Expansion-to-Width Theorem -/

/-- Decode a Boolean bitmask `w` into the corresponding subset of `Fin m`. -/
def maskVerts (m : Nat) (w : List Bool) : List (Fin m) :=
  (List.finRange m).filter fun v => w[v.val]?.getD false

private theorem nodup_maskVerts (m : Nat) (w : List Bool) : (maskVerts m w).Nodup :=
  (List.nodup_finRange m).filter _

/-- Semantic implication predicate: every edge assignment satisfying vertex constraints on `S` satisfies clause `C`. -/
def ImpliesSub (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (C : Clause G.numE) (S : List (Fin G.numV)) : Prop :=
  ∀ a : Assignment G.numE, satSubset G charge S a = true → C.eval a = true

/-- Computable Boolean checker for `ImpliesSub` on bitmask `wm` by enumerating all edge assignments. -/
def impliesSubBool (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (C : Clause G.numE) (wm : List Bool) : Bool :=
  (allWords G.numE).all fun wa =>
    !(satSubset G charge (maskVerts G.numV wm) (wordAssign wa)) || C.eval (wordAssign wa)

private theorem impliesSubBool_iff (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (C : Clause G.numE) (wm : List Bool) :
    impliesSubBool G charge C wm = true ↔ ImpliesSub G charge C (maskVerts G.numV wm) := by
  simp only [impliesSubBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h a hsat
    have hwa : assignToWord a ∈ allWords G.numE :=
      (mem_allWords_iff G.numE _).mpr (assignToWord_length a)
    have hspec := h (assignToWord a) hwa
    have hweq : wordAssign (assignToWord a) = a := funext (wordAssign_assignToWord a)
    rw [hweq] at hspec
    rcases hspec with hfalse | htrue
    · rw [hsat] at hfalse; cases hfalse
    · exact htrue
  · intro h wa _
    cases hs : satSubset G charge (maskVerts G.numV wm) (wordAssign wa)
    · exact Or.inl rfl
    · exact Or.inr (h (wordAssign wa) hs)

/-- Computable Boolean test checking whether some vertex subset of size `≤ k` implies clause `C`. -/
def impliesSubOfSizeBool (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (C : Clause G.numE) (k : Nat) : Bool :=
  (allWords G.numV).any fun wm =>
    decide ((maskVerts G.numV wm).length ≤ k) && impliesSubBool G charge C wm

private theorem impliesSubOfSizeBool_iff (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (C : Clause G.numE) (k : Nat) :
    impliesSubOfSizeBool G charge C k = true ↔
      ∃ S : List (Fin G.numV), S.Nodup ∧ S.length ≤ k ∧ ImpliesSub G charge C S := by
  simp only [impliesSubOfSizeBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    impliesSubBool_iff]
  constructor
  · rintro ⟨wm, _, hlen, himp⟩
    exact ⟨maskVerts G.numV wm, nodup_maskVerts G.numV wm, hlen, himp⟩
  · rintro ⟨S, hnd, hlen, himp⟩
    let wm : List Bool := (List.finRange G.numV).map fun v => memBool v S
    have hwm_len : wm.length = G.numV := by
      dsimp only [wm]; rw [List.length_map, List.length_finRange]
    have hmem_iff : ∀ v : Fin G.numV, v ∈ maskVerts G.numV wm ↔ v ∈ S := fun v => by
      dsimp only [maskVerts, wm]
      rw [List.mem_filter]
      have hv : v.val < ((List.finRange G.numV).map fun x => memBool x S).length := by
        rw [List.length_map, List.length_finRange]; exact v.isLt
      rw [List.getElem?_eq_getElem hv, Option.getD_some, List.getElem_map, List.getElem_finRange]
      exact ⟨fun h => memBool_eq_true.mp h.2, fun h => ⟨List.mem_finRange v, memBool_eq_true.mpr h⟩⟩
    have hmv_len : (maskVerts G.numV wm).length ≤ S.length :=
      nodup_length_le_of_subset _ _ (nodup_maskVerts G.numV wm) fun v hv => (hmem_iff v).mp hv
    refine ⟨wm, (mem_allWords_iff G.numV wm).mpr hwm_len, Nat.le_trans hmv_len hlen, fun a hsat => ?_⟩
    apply himp a
    simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsat ⊢
    intro v hv
    exact hsat v ((hmem_iff v).mpr hv)

/-- Constructive Ben-Sasson–Wigderson charge complexity `mu G charge C`: minimum `|S|` with `ImpliesSub G charge C S`. -/
def mu (G : TseitinGraph) (charge : Fin G.numV → Bool) (C : Clause G.numE) : Nat :=
  ((List.range (G.numV + 1)).find? (impliesSubOfSizeBool G charge C)).getD G.numV

private theorem impliesSub_all (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (C : Clause G.numE) :
    ImpliesSub G charge C (List.finRange G.numV) := by
  intro a hsat
  exfalso
  simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsat
  have hall : ∀ v : Fin G.numV, parityAt G v a = charge v := fun v => hsat v (List.mem_finRange v)
  have hxor : totalCharge G charge = xorList (fun v => parityAt G v a) (List.finRange G.numV) := by
    dsimp only [totalCharge]; congr 1; funext v; exact (hall v).symm
  rw [xor_parityAt_all_false, hodd] at hxor
  cases hxor

private theorem list_find?_concat {α : Type} (xs : List α) (y : α) (p : α → Bool) :
    (xs ++ [y]).find? p =
      match xs.find? p with
      | some a => some a
      | none => if p y then some y else none := by
  induction xs with
  | nil => simp only [List.nil_append, List.find?]; cases p y <;> rfl
  | cons x xs ih =>
      simp only [List.cons_append, List.find?]
      cases p x
      · exact ih
      · rfl

private theorem list_find?_range_min (n : Nat) (p : Nat → Bool) {k : Nat}
    (hf : (List.range n).find? p = some k) :
    k < n ∧ p k = true ∧ ∀ j < k, p j = false := by
  induction n with
  | zero => cases hf
  | succ n ih =>
      rw [List.range_succ, list_find?_concat] at hf
      cases hprev : (List.range n).find? p with
      | some k₀ =>
          rw [hprev] at hf; cases hf
          obtain ⟨hlt, hpk, hmin⟩ := ih hprev
          exact ⟨Nat.lt_succ_of_lt hlt, hpk, hmin⟩
      | none =>
          rw [hprev] at hf
          cases hpn : p n
          · rw [hpn] at hf; cases hf
          · simp only [hpn, ↓reduceIte, Option.some.injEq] at hf
            subst hf
            refine ⟨Nat.lt_succ_self _, hpn, fun j hjn => ?_⟩
            exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hprev j (List.mem_range.mpr hjn))

private theorem mu_spec (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (C : Clause G.numE) :
    (∃ S : List (Fin G.numV), S.Nodup ∧ S.length = mu G charge C ∧ ImpliesSub G charge C S) ∧
    (∀ S : List (Fin G.numV), S.Nodup → ImpliesSub G charge C S → mu G charge C ≤ S.length) ∧
    (∀ j < mu G charge C, impliesSubOfSizeBool G charge C j = false) := by
  have hex : ∃ k ∈ List.range (G.numV + 1), impliesSubOfSizeBool G charge C k = true := by
    refine ⟨G.numV, List.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    rw [impliesSubOfSizeBool_iff]
    exact ⟨List.finRange G.numV, List.nodup_finRange _, Nat.le_of_eq List.length_finRange,
      impliesSub_all G charge hodd C⟩
  have hfind : ∃ k, (List.range (G.numV + 1)).find? (impliesSubOfSizeBool G charge C) = some k := by
    cases hf : (List.range (G.numV + 1)).find? (impliesSubOfSizeBool G charge C) with
    | none =>
        obtain ⟨k, hk_mem, hk_t⟩ := hex
        exact False.elim (List.find?_eq_none.mp hf k hk_mem hk_t)
    | some k => exact ⟨k, rfl⟩
  obtain ⟨k, hk⟩ := hfind
  obtain ⟨hk_lt, hk_true, hk_min⟩ := list_find?_range_min (G.numV + 1) (impliesSubOfSizeBool G charge C) hk
  have hk_eq : mu G charge C = k := by dsimp only [mu]; rw [hk]; rfl
  rw [hk_eq]
  obtain ⟨S, hS_nd, hS_len, hS_imp⟩ := (impliesSubOfSizeBool_iff G charge C k).mp hk_true
  have hmin : ∀ S' : List (Fin G.numV), S'.Nodup → ImpliesSub G charge C S' → k ≤ S'.length := by
    intro S' hS'_nd hS'_imp
    rcases Nat.lt_or_ge S'.length k with hlt' | hle
    · exfalso
      have hf := hk_min S'.length hlt'
      have ht := (impliesSubOfSizeBool_iff G charge C S'.length).mpr ⟨S', hS'_nd, Nat.le_refl _, hS'_imp⟩
      rw [hf] at ht; cases ht
    · exact hle
  refine ⟨⟨S, hS_nd, ?_, hS_imp⟩, hmin, hk_min⟩
  have hle := hmin S hS_nd hS_imp
  omega

/-- Minimality bound: any duplicate-free `S` implying `C` satisfies `mu G charge C ≤ S.length`. -/
theorem mu_le_of_impliesSub (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (C : Clause G.numE)
    (S : List (Fin G.numV)) (hnd : S.Nodup) (himp : ImpliesSub G charge C S) :
    mu G charge C ≤ S.length :=
  (mu_spec G charge hodd C).2.1 S hnd himp

/-- Every axiom clause of `tseitinCNF G charge` depends on a single vertex (`mu ≤ 1`). -/
theorem mu_axiom_le_one (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) {c : Clause G.numE} (hc : c ∈ tseitinCNF G charge) :
    mu G charge c ≤ 1 := by
  rw [tseitinCNF, List.mem_flatMap] at hc
  obtain ⟨v, _, hcv⟩ := hc
  have himp : ImpliesSub G charge c [v] := by
    intro a hsat
    simp only [satSubset, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hsat
    have hev : (parityClausesAux (incEdges G v) (charge v)).eval a = true := by
      rw [parityClausesAux_eval]; exact bool_beq_eq.mpr hsat
    simp only [CNF.eval, List.all_eq_true] at hev
    exact hev c hcv
  exact Nat.le_trans (mu_le_of_impliesSub G charge hodd c [v] (List.nodup_singleton v) himp) (Nat.le_refl 1)

/-- On a connected odd-charged graph, the empty clause requires all vertices (`mu G charge [] = G.numV`). -/
theorem mu_nil (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) :
    mu G charge [] = G.numV := by
  obtain ⟨S, hnd, hlen, himp⟩ := (mu_spec G charge hodd []).1
  have hle : G.numV ≤ S.length := by
    rcases Nat.lt_or_ge S.length G.numV with hlt' | hle'
    · exfalso
      have hprop : ∃ v₀ : Fin G.numV, v₀ ∉ S := by
        cases hf : (List.finRange G.numV).find? (fun v => !memBool v S) with
        | some v₀ =>
            have hsome := List.find?_some (p := fun v => !memBool v S) hf
            have hmf : memBool v₀ S = false := by
              cases hm : memBool v₀ S with
              | false => rfl
              | true => rw [hm] at hsome; cases hsome
            exact ⟨v₀, memBool_eq_false.mp hmf⟩
        | none =>
            exfalso
            have hsub : ∀ v ∈ List.finRange G.numV, v ∈ S := fun v hv =>
              memBool_eq_true.mp (by
                have hnone := List.find?_eq_none.mp hf v hv
                cases hm : memBool v S with
                | false => rw [hm] at hnone; exact False.elim (hnone rfl)
                | true => rfl)
            have hlen2 : (List.finRange G.numV).length ≤ S.length :=
              nodup_length_le_of_subset _ _ (List.nodup_finRange G.numV) hsub
            rw [List.length_finRange] at hlen2
            omega
      obtain ⟨a, ha⟩ := connected_subcharge_sat G charge hconn S hprop
      have hf := himp a ha
      cases hf
    · exact hle'
  have hle_numV : S.length ≤ G.numV := by
    have := nodup_length_le_of_subset S (List.finRange G.numV) hnd (fun v _ => List.mem_finRange v)
    rwa [List.length_finRange] at this
  omega

/-- Weakening a clause (`c₁ ⊆ c₂`) never increases `mu`. -/
theorem mu_weaken (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) {c₁ c₂ : Clause G.numE}
    (hsub : ∀ lt ∈ c₁, lt ∈ c₂) :
    mu G charge c₂ ≤ mu G charge c₁ := by
  obtain ⟨S, hnd, hlen, himp⟩ := (mu_spec G charge hodd c₁).1
  have himp2 : ImpliesSub G charge c₂ S := fun a hsat => by
    obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c₁ a).mp (himp a hsat)
    exact (Clause.eval_eq_true_iff c₂ a).mpr ⟨lt, hsub lt hlt, hev⟩
  rw [← hlen]
  exact mu_le_of_impliesSub G charge hodd c₂ S hnd himp2

/-- Subadditivity of `mu` under sound binary resolution (`mu c' ≤ mu cL + mu cR`). -/
theorem mu_resolve (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) {cL cR c' : Clause G.numE}
    (hsem : ∀ a : Assignment G.numE, cL.eval a = true → cR.eval a = true → c'.eval a = true) :
    mu G charge c' ≤ mu G charge cL + mu G charge cR := by
  obtain ⟨S₁, hnd₁, hlen₁, himp₁⟩ := (mu_spec G charge hodd cL).1
  obtain ⟨S₂, hnd₂, hlen₂, himp₂⟩ := (mu_spec G charge hodd cR).1
  let S := dedupLits (S₁ ++ S₂)
  have hnd : S.Nodup := nodup_dedupLits (S₁ ++ S₂)
  have himp : ImpliesSub G charge c' S := by
    intro a hsat
    simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsat
    have hsat1 : satSubset G charge S₁ a = true :=
      List.all_eq_true.mpr fun v hv => decide_eq_true (hsat v (mem_dedupLits.mpr (List.mem_append_left _ hv)))
    have hsat2 : satSubset G charge S₂ a = true :=
      List.all_eq_true.mpr fun v hv => decide_eq_true (hsat v (mem_dedupLits.mpr (List.mem_append_right _ hv)))
    exact hsem a (himp₁ a hsat1) (himp₂ a hsat2)
  have hlen_le : S.length ≤ S₁.length + S₂.length := by
    have hs1 : S.length ≤ (S₁ ++ S₂).length := length_dedupLits_le (S₁ ++ S₂)
    rw [List.length_append] at hs1; exact hs1
  rw [← hlen₁, ← hlen₂]
  exact Nat.le_trans (mu_le_of_impliesSub G charge hodd c' S hnd himp) hlen_le

private theorem neg_all_eq_false_iff_any {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p = false ↔ ∃ x ∈ xs, p x = false := by
  induction xs with
  | nil => exact Iff.intro (fun h => by cases h) (fun ⟨_, hx, _⟩ => by cases hx)
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_false_iff, List.mem_cons]
      constructor
      · intro h
        rcases h with hx | hxs
        · exact ⟨x, Or.inl rfl, hx⟩
        · obtain ⟨y, hy, hpy⟩ := ih.mp hxs
          exact ⟨y, Or.inr hy, hpy⟩
      · rintro ⟨y, rfl | hy, hpy⟩
        · exact Or.inl hpy
        · exact Or.inr (ih.mpr ⟨y, hy, hpy⟩)

private theorem clause_eval_flipEdge_diff {n : Nat} (C : Clause n) (a : Assignment n) (e : Fin n)
    (h0 : C.eval a = false) (h1 : C.eval (flipEdge a e) = true) :
    ∃ lt ∈ C, lt.var = e := by
  induction C with
  | nil => cases h1
  | cons lt lts ih =>
      simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff] at h0
      simp only [Clause.eval, List.any_cons, Bool.or_eq_true] at h1
      rcases h1 with hlt | hlts
      · refine ⟨lt, List.mem_cons_self, ?_⟩
        by_cases heq : lt.var = e
        · exact heq
        · exfalso
          have hev : Lit.eval lt (flipEdge a e) = Lit.eval lt a := by
            dsimp only [Lit.eval, flipEdge]
            rw [ite_false_val heq]
          rw [hev, h0.1] at hlt
          cases hlt
      · obtain ⟨x, hx, hvar⟩ := ih h0.2 hlts
        exact ⟨x, List.mem_cons_of_mem _ hx, hvar⟩

/-- **Boundary-Touch Lemma (`mu_boundary_width`):**
If `S` is a minimal implying subset (`|S| = mu G charge C`), then every boundary edge
`e ∈ cutEdges G S` must appear as a variable in `C`, forcing `(cutEdges G S).length ≤ clauseWidth C`. -/
theorem mu_boundary_width (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (C : Clause G.numE)
    (S : List (Fin G.numV)) (hnd : S.Nodup) (hlen : S.length = mu G charge C)
    (himp : ImpliesSub G charge C S) :
    (cutEdges G S).length ≤ clauseWidth C := by
  have htouch : ∀ e ∈ cutEdges G S, e ∈ (dedupLits C).map Lit.var := by
    intro e he
    rw [mem_cutEdges] at he
    have hsplit : ∃ u w : Fin G.numV, u ∈ S ∧ w ∉ S ∧
        (G.endpoints e = (u, w) ∨ G.endpoints e = (w, u)) := by
      cases hm1 : memBool (G.endpoints e).1 S with
      | true =>
          cases hm2 : memBool (G.endpoints e).2 S with
          | true => rw [hm1, hm2] at he; cases he
          | false =>
              exact ⟨(G.endpoints e).1, (G.endpoints e).2,
                memBool_eq_true.mp hm1, memBool_eq_false.mp hm2, Or.inl (Prod.eta (G.endpoints e)).symm⟩
      | false =>
          cases hm2 : memBool (G.endpoints e).2 S with
          | true =>
              exact ⟨(G.endpoints e).2, (G.endpoints e).1,
                memBool_eq_true.mp hm2, memBool_eq_false.mp hm1, Or.inr (Prod.eta (G.endpoints e)).symm⟩
          | false => rw [hm1, hm2] at he; cases he
    obtain ⟨u, w, hu_S, hw_nS, hep⟩ := hsplit
    let S' := S.filter fun v => decide (v ≠ u)
    have hS'_nd : S'.Nodup := hnd.filter _
    have hS'_lt : S'.length + 1 ≤ S.length := length_filter_ne_lt S hu_S
    have hS'_lt_mu : S'.length < mu G charge C := by omega
    let wm' : List Bool := (List.finRange G.numV).map fun v => memBool v S'
    have hwm'_len : wm'.length = G.numV := by
      dsimp only [wm']; rw [List.length_map, List.length_finRange]
    have hmem_wm' : ∀ v : Fin G.numV, v ∈ maskVerts G.numV wm' ↔ v ∈ S' := fun v => by
      dsimp only [maskVerts, wm']
      rw [List.mem_filter]
      have hv : v.val < ((List.finRange G.numV).map fun x => memBool x S').length := by
        rw [List.length_map, List.length_finRange]; exact v.isLt
      rw [List.getElem?_eq_getElem hv, Option.getD_some, List.getElem_map, List.getElem_finRange]
      exact ⟨fun h => memBool_eq_true.mp h.2, fun h => ⟨List.mem_finRange v, memBool_eq_true.mpr h⟩⟩
    have hlen_wm' : (maskVerts G.numV wm').length ≤ S'.length :=
      nodup_length_le_of_subset _ _ (nodup_maskVerts G.numV wm') fun v hv => (hmem_wm' v).mp hv
    have hmin_f : impliesSubOfSizeBool G charge C S'.length = false :=
      (mu_spec G charge hodd C).2.2 S'.length hS'_lt_mu
    have himpBool_f : impliesSubBool G charge C wm' = false := by
      cases himpb : impliesSubBool G charge C wm' with
      | false => rfl
      | true =>
          exfalso
          have hsz_t : impliesSubOfSizeBool G charge C S'.length = true := by
            simp only [impliesSubOfSizeBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨wm', (mem_allWords_iff G.numV _).mpr hwm'_len, hlen_wm', himpb⟩
          rw [hmin_f] at hsz_t; cases hsz_t
    dsimp only [impliesSubBool] at himpBool_f
    obtain ⟨wa, _, hbad⟩ := (neg_all_eq_false_iff_any _ _).mp himpBool_f
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
    let a : Assignment G.numE := wordAssign wa
    have hsatS' : satSubset G charge S' a = true := by
      simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hbad ⊢
      intro v hv
      exact hbad.1 v ((hmem_wm' v).mpr hv)
    have hCa0 : C.eval a = false := hbad.2
    have hu_bad : parityAt G u a ≠ charge u := by
      intro heq
      have hsatS : satSubset G charge S a = true := by
        simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsatS' ⊢
        intro v hv
        by_cases hvu : v = u
        · subst hvu; exact heq
        · exact hsatS' v (List.mem_filter.mpr ⟨hv, decide_eq_true hvu⟩)
      have := himp a hsatS
      rw [hCa0] at this; cases this
    let a' := flipEdge a e
    have hsatS_a' : satSubset G charge S a' = true := by
      simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsatS' ⊢
      intro v hv
      rw [parityAt_flipEdge]
      have hpar : xor (decide ((G.endpoints e).1 = v)) (decide ((G.endpoints e).2 = v)) =
          decide (v = u) := by
        have hvw : v ≠ w := fun h => hw_nS (h ▸ hv)
        have hwu : w ≠ u := fun h => hw_nS (h ▸ hu_S)
        rcases hep with h | h <;> rw [h] <;> dsimp only <;> by_cases hvu : v = u
        · subst hvu
          simp only [decide_true, decide_eq_false hwu, decide_eq_false (Ne.symm hwu), Bool.xor_false]
        · simp only [decide_eq_false hvu, decide_eq_false (Ne.symm hvu),
            decide_eq_false hvw, decide_eq_false (Ne.symm hvw), Bool.xor_false]
        · subst hvu
          simp only [decide_true, decide_eq_false hwu, decide_eq_false (Ne.symm hwu), Bool.false_xor]
        · simp only [decide_eq_false hvu, decide_eq_false (Ne.symm hvu),
            decide_eq_false hvw, decide_eq_false (Ne.symm hvw), Bool.xor_false]
      rw [hpar]
      by_cases hvu : v = u
      · subst hvu
        rw [decide_eq_true rfl, Bool.true_xor]
        cases hp : parityAt G v a <;> cases hc : charge v
        · exact False.elim (hu_bad (hp.trans hc.symm))
        · rfl
        · rfl
        · exact False.elim (hu_bad (hp.trans hc.symm))
      · rw [decide_eq_false hvu, Bool.false_xor]
        exact hsatS' v (List.mem_filter.mpr ⟨hv, decide_eq_true hvu⟩)
    have hCa'1 : C.eval a' = true := himp a' hsatS_a'
    obtain ⟨lt, hlt_C, hlt_var⟩ := clause_eval_flipEdge_diff C a e hCa0 hCa'1
    exact List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hlt_C, hlt_var⟩
  exact Nat.le_trans (nodup_length_le_of_subset _ _ (nodup_cutEdges G S) htouch)
    (Nat.le_of_eq (List.length_map _))

/-- **Ben-Sasson–Wigderson (`2001`) Expansion-to-Width Lower Bound (`tseitin_width_ge_expansion`):**
On any connected `G` (`|V| ≥ 3`) with odd `totalCharge` and boundary edge expansion `≥ E_exp`
on vertex sets `S` with `|V|/3 < |S| ≤ 2|V|/3`, every `DAGResProof` of `tseitinCNF G charge`
has width `≥ E_exp` (`100%` `[propext, Quot.sound]`). -/
theorem tseitin_width_ge_expansion (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) (hV : 3 ≤ G.numV)
    (E_exp : Nat)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → E_exp ≤ (cutEdges G S).length)
    (π : DAGResProof (tseitinCNF G charge)) :
    E_exp ≤ π.width := by
  let T := G.numV / 3
  have hT_pos : 1 ≤ T := by dsimp only [T]; omega
  have h2T_lt : 2 * T < G.numV := by dsimp only [T]; omega
  have h2T_le : 2 * T ≤ 2 * G.numV / 3 := by dsimp only [T]; omega
  have hex_mid : ∀ (ss : List (DAGResStep G.numE)) (prev : List (Clause G.numE)),
      dagStepsValid (tseitinCNF G charge) prev ss = true →
      (∀ c ∈ prev, mu G charge c ≤ T) →
      ∀ (hne : ss ≠ []),
      (ss.getLast hne).clause = [] →
      ∃ s ∈ ss, T < mu G charge s.clause ∧ mu G charge s.clause ≤ 2 * T := by
    intro ss
    induction ss with
    | nil => intro _ _ _ hne _; exact False.elim (hne rfl)
    | cons s ss ih =>
        intro prev hval hprev hne hlast
        by_cases hgt : T < mu G charge s.clause
        · cases s with
          | axiomClause c =>
              exfalso
              simp only [dagStepsValid, Bool.and_eq_true, DAGResStep.isValid, decide_eq_true_eq] at hval
              have hmu := mu_axiom_le_one G charge hodd hval.1
              dsimp only [DAGResStep.clause] at hgt
              omega
          | weaken idx c' =>
              exfalso
              simp only [dagStepsValid, Bool.and_eq_true, DAGResStep.isValid] at hval
              rcases hget : prev[idx]? with _ | c₀
              · have hv := hval.1; rw [hget] at hv; cases hv
              · have hc₀ : c₀ ∈ prev := List.mem_of_getElem? hget
                have hv := hval.1; rw [hget] at hv
                have hsub : ∀ lt ∈ c₀, lt ∈ c' := by
                  simp only [List.all_eq_true, decide_eq_true_eq] at hv; exact hv
                have hmu := Nat.le_trans (mu_weaken G charge hodd hsub) (hprev c₀ hc₀)
                dsimp only [DAGResStep.clause] at hgt
                omega
          | resolve v iL iR c' =>
              simp only [dagStepsValid, Bool.and_eq_true, DAGResStep.isValid] at hval
              rcases hL : prev[iL]? with _ | cL
              · have hv := hval.1; rw [hL] at hv; cases hv
              · rcases hR : prev[iR]? with _ | cR
                · have hv := hval.1; rw [hL, hR] at hv; cases hv
                · have hcL : cL ∈ prev := List.mem_of_getElem? hL
                  have hcR : cR ∈ prev := List.mem_of_getElem? hR
                  have hv := hval.1; rw [hL, hR] at hv
                  have hsem : ∀ a : Assignment G.numE,
                      cL.eval a = true → cR.eval a = true → c'.eval a = true := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hv
                    intro a haL haR
                    cases hav : a v with
                    | false =>
                        obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff cL a).mp haL
                        rcases hv.1.2 lt hmem with heq | hinc
                        · simp only [heq, Lit.eval, hav] at hev; cases hev
                        · exact (Clause.eval_eq_true_iff c' a).mpr ⟨lt, hinc, hev⟩
                    | true =>
                        obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff cR a).mp haR
                        rcases hv.2 lt hmem with heq | hinc
                        · simp only [heq, Lit.eval, hav] at hev; cases hev
                        · exact (Clause.eval_eq_true_iff c' a).mpr ⟨lt, hinc, hev⟩
                  have hmu := Nat.le_trans (mu_resolve G charge hodd hsem)
                    (Nat.add_le_add (hprev cL hcL) (hprev cR hcR))
                  exact ⟨.resolve v iL iR c', List.mem_cons_self, hgt, by
                    dsimp only [DAGResStep.clause] at hmu ⊢; omega⟩
        · have hle : mu G charge s.clause ≤ T := Nat.le_of_not_lt hgt
          cases ss with
          | nil =>
              exfalso
              have hs_nil : s.clause = [] := hlast
              rw [hs_nil, mu_nil G charge hconn hodd] at hle
              omega
          | cons s2 ss2 =>
              dsimp only [dagStepsValid] at hval
              rw [Bool.and_eq_true] at hval
              have hprev' : ∀ c ∈ prev ++ [s.clause], mu G charge c ≤ T := fun c hc => by
                rcases List.mem_append.mp hc with h | h
                · exact hprev c h
                · rw [List.mem_singleton.mp h]; exact hle
              have hlast' : ((s2 :: ss2).getLast (List.cons_ne_nil _ _)).clause = [] := by
                simpa only [List.getLast_cons (List.cons_ne_nil s2 ss2)] using hlast
              obtain ⟨s_star, hs_star, h1, h2⟩ := ih (prev ++ [s.clause]) hval.2 hprev'
                (List.cons_ne_nil _ _) hlast'
              exact ⟨s_star, List.mem_cons_of_mem _ hs_star, h1, h2⟩
  obtain ⟨s, hs_mem, h1, h2⟩ := hex_mid π.steps [] π.valid (fun _ h => by cases h)
    π.nonempty π.last_nil
  obtain ⟨S, hnd, hlen, himp⟩ := (mu_spec G charge hodd s.clause).1
  have hex_cut : E_exp ≤ (cutEdges G S).length := hexp S hnd (by omega) (by omega)
  exact Nat.le_trans hex_cut
    (Nat.le_trans (mu_boundary_width G charge hodd s.clause S hnd hlen himp)
      (clauseWidth_le_dagStepsWidth hs_mem))

/-- **General Tseitin Expander Exponential DAG Resolution Lower Bound:**
Combining `tseitin_width_ge_expansion` with `bsw_dag_width_to_size` yields an explicit
`2 ^ ((E_exp - D) ^ 2 / (8 * G.numE)) ≤ π.size` lower bound (`[propext, Quot.sound]`). -/
theorem tseitin_dag_resolution_exp_lower_bound (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) (hV : 3 ≤ G.numV)
    (D E_exp : Nat) (hdeg : ∀ v, (incEdges G v).length ≤ D)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → E_exp ≤ (cutEdges G S).length)
    (π : DAGResProof (tseitinCNF G charge)) :
    2 ^ ((E_exp - D) ^ 2 / (8 * G.numE)) ≤ π.size := by
  have hcw : cnfWidth (tseitinCNF G charge) ≤ D := tseitinCNF_width_le G charge D hdeg
  have hmin : ∀ π' : DAGResProof (tseitinCNF G charge), E_exp ≤ π'.width :=
    tseitin_width_ge_expansion G charge hconn hodd hV E_exp hexp
  have hbsw := bsw_dag_width_to_size hmin π
  have hexp_le : (E_exp - D) ^ 2 / (8 * G.numE) ≤ (E_exp - cnfWidth (tseitinCNF G charge)) ^ 2 / (8 * G.numE) := by
    apply Nat.div_le_div_right
    have hle : E_exp - D ≤ E_exp - cnfWidth (tseitinCNF G charge) := Nat.sub_le_sub_left hcw E_exp
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul hle hle
  exact Nat.le_trans (Nat.pow_le_pow_right Nat.two_pos hexp_le) hbsw

/-- Exponential Tree-Resolution lower bound `2 ^ (E_exp - D)` on connected odd-charged Tseitin expanders. -/
theorem tseitin_tree_resolution_exp_lower_bound (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) (hV : 3 ≤ G.numV)
    (D E_exp : Nat) (hdeg : ∀ v, (incEdges G v).length ≤ D)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → E_exp ≤ (cutEdges G S).length)
    (t : TreeResProof (tseitinCNF G charge)) :
    2 ^ (E_exp - D) ≤ t.tree.leaves ∧ 2 ^ (E_exp - D) ≤ t.tree.size := by
  have hcw : cnfWidth (tseitinCNF G charge) ≤ D := tseitinCNF_width_le G charge D hdeg
  have hmin : ∀ t' : TreeResProof (tseitinCNF G charge), E_exp ≤ treeResWidth t'.tree := fun t' => by
    obtain ⟨π', _, hπ_w⟩ := treeRes_embeds_in_dagRes t'
    have hw := tseitin_width_ge_expansion G charge hconn hodd hV E_exp hexp π'
    exact Nat.le_trans hw (Nat.le_of_eq hπ_w)
  have hbsw := bsw_tree_width_to_size hmin t
  have hle : E_exp - D ≤ E_exp - cnfWidth (tseitinCNF G charge) := Nat.sub_le_sub_left hcw E_exp
  have hpow : 2 ^ (E_exp - D) ≤ 2 ^ (E_exp - cnfWidth (tseitinCNF G charge)) :=
    Nat.pow_le_pow_right Nat.two_pos hle
  exact ⟨Nat.le_trans hpow hbsw.1, Nat.le_trans hpow hbsw.2.1⟩

/-! ### Explicit 4D Grid Expander `grid4Graph m` & `2 ^ Ω(√N)` DAG Resolution Lower Bound -/

private theorem mul_add_lt {a b m k : Nat} (ha : a < m) (hb : b < k) : a * k + b < m * k := by
  have h1 : (a + 1) * k ≤ m * k := Nat.mul_le_mul_right k ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Bijective encoding of 4D grid coordinates `(c₀, c₁, c₂, c₃) ∈ (Fin m)^4` into `Fin (m ^ 4)`. -/
def vOfCoords (m : Nat) (c0 c1 c2 c3 : Fin m) : Fin (m ^ 4) :=
  ⟨((c0.val * m + c1.val) * m + c2.val) * m + c3.val, by
    have h01 : c0.val * m + c1.val < m * m := mul_add_lt c0.isLt c1.isLt
    have h012 : (c0.val * m + c1.val) * m + c2.val < m * m * m := mul_add_lt h01 c2.isLt
    have h0123 : ((c0.val * m + c1.val) * m + c2.val) * m + c3.val < m * m * m * m :=
      mul_add_lt h012 c3.isLt
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using h0123⟩

/-- Coordinate `0` of vertex `v : Fin (m ^ 4)` in the 4D grid `[m]^4`. -/
def vCoord0 (m : Nat) (_hm : 0 < m) (v : Fin (m ^ 4)) : Fin m :=
  ⟨v.val / (m * m * m), by
    have hlt : v.val < m * (m * m * m) := by
      simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] using v.isLt
    have hlt' : v.val < (m * m * m) * m := by
      rwa [Nat.mul_comm] at hlt
    exact nat_div_lt_of_lt_mul hlt'⟩

/-- Coordinate `1` of vertex `v : Fin (m ^ 4)` in the 4D grid `[m]^4`. -/
def vCoord1 (m : Nat) (hm : 0 < m) (v : Fin (m ^ 4)) : Fin m :=
  ⟨(v.val / (m * m)) % m, Nat.mod_lt _ hm⟩

/-- Coordinate `2` of vertex `v : Fin (m ^ 4)` in the 4D grid `[m]^4`. -/
def vCoord2 (m : Nat) (hm : 0 < m) (v : Fin (m ^ 4)) : Fin m :=
  ⟨(v.val / m) % m, Nat.mod_lt _ hm⟩

/-- Coordinate `3` of vertex `v : Fin (m ^ 4)` in the 4D grid `[m]^4`. -/
def vCoord3 (m : Nat) (hm : 0 < m) (v : Fin (m ^ 4)) : Fin m :=
  ⟨v.val % m, Nat.mod_lt _ hm⟩

private theorem div_mul_add_lt {a b k : Nat} (hb : b < k) : (a * k + b) / k = a := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mod_mul_add_lt {a b k : Nat} (hb : b < k) : (a * k + b) % k = b := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem vOfCoords_inj {m : Nat} {a0 a1 a2 a3 b0 b1 b2 b3 : Fin m}
    (h : vOfCoords m a0 a1 a2 a3 = vOfCoords m b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have hv := congrArg Fin.val h
  dsimp only [vOfCoords] at hv
  have ha3 := a3.isLt; have hb3 := b3.isLt
  have hq3 : ((a0.val * m + a1.val) * m + a2.val) = ((b0.val * m + b1.val) * m + b2.val) := by
    have := congrArg (· / m) hv
    rwa [div_mul_add_lt ha3, div_mul_add_lt hb3] at this
  have hr3 : a3.val = b3.val := by
    have := congrArg (· % m) hv
    rwa [mod_mul_add_lt ha3, mod_mul_add_lt hb3] at this
  have ha2 := a2.isLt; have hb2 := b2.isLt
  have hq2 : a0.val * m + a1.val = b0.val * m + b1.val := by
    have := congrArg (· / m) hq3
    rwa [div_mul_add_lt ha2, div_mul_add_lt hb2] at this
  have hr2 : a2.val = b2.val := by
    have := congrArg (· % m) hq3
    rwa [mod_mul_add_lt ha2, mod_mul_add_lt hb2] at this
  have ha1 := a1.isLt; have hb1 := b1.isLt
  have hq1 : a0.val = b0.val := by
    have := congrArg (· / m) hq2
    rwa [div_mul_add_lt ha1, div_mul_add_lt hb1] at this
  have hr1 : a1.val = b1.val := by
    have := congrArg (· % m) hq2
    rwa [mod_mul_add_lt ha1, mod_mul_add_lt hb1] at this
  exact ⟨Fin.ext hq1, Fin.ext hr1, Fin.ext hr2, Fin.ext hr3⟩

private theorem vOfCoords_coords {m : Nat} (hm : 0 < m) (v : Fin (m ^ 4)) :
    vOfCoords m (vCoord0 m hm v) (vCoord1 m hm v) (vCoord2 m hm v) (vCoord3 m hm v) = v := by
  apply Fin.ext
  dsimp only [vOfCoords, vCoord0, vCoord1, vCoord2, vCoord3]
  have h1 : v.val / m * m + v.val % m = v.val := by rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : (v.val / m / m) * m + (v.val / m) % m = v.val / m := by rw [Nat.mul_comm, Nat.div_add_mod]
  have h3 : v.val / (m * m) / m * m + v.val / (m * m) % m = v.val / (m * m) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [Nat.div_div_eq_div_mul] at h2 h3
  rw [h3, h2, h1]

private theorem coords_vOfCoords {m : Nat} (hm : 0 < m) (c0 c1 c2 c3 : Fin m) :
    vCoord0 m hm (vOfCoords m c0 c1 c2 c3) = c0 ∧
    vCoord1 m hm (vOfCoords m c0 c1 c2 c3) = c1 ∧
    vCoord2 m hm (vOfCoords m c0 c1 c2 c3) = c2 ∧
    vCoord3 m hm (vOfCoords m c0 c1 c2 c3) = c3 := by
  have h : vOfCoords m (vCoord0 m hm (vOfCoords m c0 c1 c2 c3))
      (vCoord1 m hm (vOfCoords m c0 c1 c2 c3))
      (vCoord2 m hm (vOfCoords m c0 c1 c2 c3))
      (vCoord3 m hm (vOfCoords m c0 c1 c2 c3)) = vOfCoords m c0 c1 c2 c3 :=
    vOfCoords_coords hm _
  exact vOfCoords_inj h

/-- Number of edges in the `m × m × m × m` 4D grid (`4 * m ^ 3 * (m - 1)`). -/
def grid4NumE (m : Nat) : Nat := 4 * (m * (m * (m * (m - 1))))

/-- Bijective encoding of a 4D grid edge `(axis, i0, i1, i2, pos)` into `Fin (grid4NumE m)`. -/
def eOfCoords (m : Nat) (axis : Fin 4) (i0 i1 i2 : Fin m) (pos : Fin (m - 1)) : Fin (grid4NumE m) :=
  ⟨(((axis.val * m + i0.val) * m + i1.val) * m + i2.val) * (m - 1) + pos.val, by
    have h1 : axis.val * m + i0.val < 4 * m := mul_add_lt axis.isLt i0.isLt
    have h2 : (axis.val * m + i0.val) * m + i1.val < (4 * m) * m := mul_add_lt h1 i1.isLt
    have h3 : ((axis.val * m + i0.val) * m + i1.val) * m + i2.val < ((4 * m) * m) * m :=
      mul_add_lt h2 i2.isLt
    have h4 := mul_add_lt h3 pos.isLt
    simpa only [grid4NumE, Nat.mul_assoc] using h4⟩

/-- Axis coordinate (`Fin 4`) of 4D grid edge `e`. -/
def eAxis (m : Nat) (_hm : 2 ≤ m) (e : Fin (grid4NumE m)) : Fin 4 :=
  ⟨e.val / (m * (m * (m * (m - 1)))),
    nat_div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e.isLt (Nat.mul_comm 4 _))⟩

/-- First transverse coordinate (`Fin m`) of 4D grid edge `e`. -/
def eI0 (m : Nat) (hm : 2 ≤ m) (e : Fin (grid4NumE m)) : Fin m :=
  ⟨(e.val / (m * (m * (m - 1)))) % m, Nat.mod_lt _ (by omega)⟩

/-- Second transverse coordinate (`Fin m`) of 4D grid edge `e`. -/
def eI1 (m : Nat) (hm : 2 ≤ m) (e : Fin (grid4NumE m)) : Fin m :=
  ⟨(e.val / (m * (m - 1))) % m, Nat.mod_lt _ (by omega)⟩

/-- Third transverse coordinate (`Fin m`) of 4D grid edge `e`. -/
def eI2 (m : Nat) (hm : 2 ≤ m) (e : Fin (grid4NumE m)) : Fin m :=
  ⟨(e.val / (m - 1)) % m, Nat.mod_lt _ (by omega)⟩

/-- Axial position (`Fin (m - 1)`) of 4D grid edge `e`. -/
def ePos (m : Nat) (hm : 2 ≤ m) (e : Fin (grid4NumE m)) : Fin (m - 1) :=
  ⟨e.val % (m - 1), Nat.mod_lt _ (by omega)⟩

private theorem eOfCoords_inj {m : Nat} {a a' : Fin 4} {i0 i0' i1 i1' i2 i2' : Fin m}
    {p p' : Fin (m - 1)} (h : eOfCoords m a i0 i1 i2 p = eOfCoords m a' i0' i1' i2' p') :
    a = a' ∧ i0 = i0' ∧ i1 = i1' ∧ i2 = i2' ∧ p = p' := by
  have hv := congrArg Fin.val h
  dsimp only [eOfCoords] at hv
  have hp := p.isLt; have hp' := p'.isLt
  have hq3 : ((a.val * m + i0.val) * m + i1.val) * m + i2.val =
      ((a'.val * m + i0'.val) * m + i1'.val) * m + i2'.val := by
    have := congrArg (· / (m - 1)) hv
    rwa [div_mul_add_lt hp, div_mul_add_lt hp'] at this
  have hr3 : p.val = p'.val := by
    have := congrArg (· % (m - 1)) hv
    rwa [mod_mul_add_lt hp, mod_mul_add_lt hp'] at this
  have hi2 := i2.isLt; have hi2' := i2'.isLt
  have hq2 : (a.val * m + i0.val) * m + i1.val = (a'.val * m + i0'.val) * m + i1'.val := by
    have := congrArg (· / m) hq3
    rwa [div_mul_add_lt hi2, div_mul_add_lt hi2'] at this
  have hr2 : i2.val = i2'.val := by
    have := congrArg (· % m) hq3
    rwa [mod_mul_add_lt hi2, mod_mul_add_lt hi2'] at this
  have hi1 := i1.isLt; have hi1' := i1'.isLt
  have hq1 : a.val * m + i0.val = a'.val * m + i0'.val := by
    have := congrArg (· / m) hq2
    rwa [div_mul_add_lt hi1, div_mul_add_lt hi1'] at this
  have hr1 : i1.val = i1'.val := by
    have := congrArg (· % m) hq2
    rwa [mod_mul_add_lt hi1, mod_mul_add_lt hi1'] at this
  have hi0 := i0.isLt; have hi0' := i0'.isLt
  have hq0 : a.val = a'.val := by
    have := congrArg (· / m) hq1
    rwa [div_mul_add_lt hi0, div_mul_add_lt hi0'] at this
  have hr0 : i0.val = i0'.val := by
    have := congrArg (· % m) hq1
    rwa [mod_mul_add_lt hi0, mod_mul_add_lt hi0'] at this
  exact ⟨Fin.ext hq0, Fin.ext hr0, Fin.ext hr1, Fin.ext hr2, Fin.ext hr3⟩

private theorem eOfCoords_decode {m : Nat} (hm : 2 ≤ m) (e : Fin (grid4NumE m)) :
    eOfCoords m (eAxis m hm e) (eI0 m hm e) (eI1 m hm e) (eI2 m hm e) (ePos m hm e) = e := by
  apply Fin.ext
  dsimp only [eOfCoords, eAxis, eI0, eI1, eI2, ePos]
  have hp : e.val / (m - 1) * (m - 1) + e.val % (m - 1) = e.val := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : e.val / (m - 1) / m * m + e.val / (m - 1) % m = e.val / (m - 1) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h1 : e.val / (m * (m - 1)) / m * m + e.val / (m * (m - 1)) % m = e.val / (m * (m - 1)) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h0 : e.val / (m * (m * (m - 1))) / m * m + e.val / (m * (m * (m - 1))) % m =
      e.val / (m * (m * (m - 1))) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hd2 : e.val / (m - 1) / m = e.val / (m * (m - 1)) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm (m - 1) m]
  have hd1 : e.val / (m * (m - 1)) / m = e.val / (m * (m * (m - 1))) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm (m * (m - 1)) m]
  have hd0 : e.val / (m * (m * (m - 1))) / m = e.val / (m * (m * (m * (m - 1)))) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm (m * (m * (m - 1))) m]
  rw [hd2] at h2; rw [hd1] at h1; rw [hd0] at h0
  rw [h0, h1, h2, hp]

private theorem eDecode_eOfCoords {m : Nat} (hm : 2 ≤ m) (a : Fin 4) (i0 i1 i2 : Fin m)
    (p : Fin (m - 1)) :
    eAxis m hm (eOfCoords m a i0 i1 i2 p) = a ∧
    eI0 m hm (eOfCoords m a i0 i1 i2 p) = i0 ∧
    eI1 m hm (eOfCoords m a i0 i1 i2 p) = i1 ∧
    eI2 m hm (eOfCoords m a i0 i1 i2 p) = i2 ∧
    ePos m hm (eOfCoords m a i0 i1 i2 p) = p :=
  eOfCoords_inj (eOfCoords_decode hm _)

/-- Ordered endpoint pair `(u, v)` of 4D grid edge `e`. -/
def grid4Endpoints (m : Nat) (hm : 2 ≤ m) (e : Fin (grid4NumE m)) : Fin (m ^ 4) × Fin (m ^ 4) :=
  let a := eAxis m hm e
  let i0 := eI0 m hm e
  let i1 := eI1 m hm e
  let i2 := eI2 m hm e
  let p := ePos m hm e
  let p0 : Fin m := ⟨p.val, by omega⟩
  let p1 : Fin m := ⟨p.val + 1, by omega⟩
  match a.val with
  | 0 => (vOfCoords m p0 i0 i1 i2, vOfCoords m p1 i0 i1 i2)
  | 1 => (vOfCoords m i0 p0 i1 i2, vOfCoords m i0 p1 i1 i2)
  | 2 => (vOfCoords m i0 i1 p0 i2, vOfCoords m i0 i1 p1 i2)
  | _ => (vOfCoords m i0 i1 i2 p0, vOfCoords m i0 i1 i2 p1)

/-- Explicit 4D grid graph `G(m) = [m]^4` (`N = m ^ 4` vertices, max degree `≤ 8`). -/
def grid4Graph (m : Nat) (hm : 2 ≤ m) : TseitinGraph where
  numV := m ^ 4
  numE := grid4NumE m
  endpoints := grid4Endpoints m hm
  no_self_loop := by
    intro e h
    dsimp only [grid4Endpoints] at h
    rcases ha : (eAxis m hm e).val with _ | _ | _ | _ <;> simp only [ha] at h
    · have h0 := congrArg Fin.val (vOfCoords_inj h).1; dsimp only at h0; omega
    · have h1 := congrArg Fin.val (vOfCoords_inj h).2.1; dsimp only at h1; omega
    · have h2 := congrArg Fin.val (vOfCoords_inj h).2.2.1; dsimp only at h2; omega
    · have h3 := congrArg Fin.val (vOfCoords_inj h).2.2.2; dsimp only at h3; omega

private theorem grid4Endpoints_eOfCoords {m : Nat} (hm : 2 ≤ m) (a : Fin 4)
    (i0 i1 i2 : Fin m) (p : Fin (m - 1)) :
    (grid4Graph m hm).endpoints (eOfCoords m a i0 i1 i2 p) =
      let p0 : Fin m := ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.sub_le m 1)⟩
      let p1 : Fin m := ⟨p.val + 1, Nat.add_lt_of_lt_sub p.isLt⟩
      match a.val with
      | 0 => (vOfCoords m p0 i0 i1 i2, vOfCoords m p1 i0 i1 i2)
      | 1 => (vOfCoords m i0 p0 i1 i2, vOfCoords m i0 p1 i1 i2)
      | 2 => (vOfCoords m i0 i1 p0 i2, vOfCoords m i0 i1 p1 i2)
      | _ => (vOfCoords m i0 i1 i2 p0, vOfCoords m i0 i1 i2 p1) := by
  dsimp only [grid4Graph, grid4Endpoints]
  obtain ⟨ha, h0, h1, h2, hp⟩ := eDecode_eOfCoords hm a i0 i1 i2 p
  rw [ha, h0, h1, h2]
  have hpv : (ePos m hm (eOfCoords m a i0 i1 i2 p)).val = p.val := congrArg Fin.val hp
  simp only [hpv]

/-- Every vertex of `grid4Graph m hm` has degree at most `8`. -/
theorem grid4_maxDeg_le_8 (m : Nat) (hm : 2 ≤ m) (v : Fin (grid4Graph m hm).numV) :
    (incEdges (grid4Graph m hm) v).length ≤ 8 := by
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.two_pos hm
  let c0 := vCoord0 m hm_pos v
  let c1 := vCoord1 m hm_pos v
  let c2 := vCoord2 m hm_pos v
  let c3 := vCoord3 m hm_pos v
  let mkCand (a : Fin 4) (i0 i1 i2 x : Fin m) : List (Fin (grid4NumE m)) :=
    (if h : x.val < m - 1 then [eOfCoords m a i0 i1 i2 ⟨x.val, h⟩] else []) ++
    (if h : 0 < x.val then [eOfCoords m a i0 i1 i2 ⟨x.val - 1, by clear * - x h; omega⟩] else [])
  let cands : List (Fin (grid4NumE m)) :=
    mkCand 0 c1 c2 c3 c0 ++ mkCand 1 c0 c2 c3 c1 ++
    mkCand 2 c0 c1 c3 c2 ++ mkCand 3 c0 c1 c2 c3
  have hcands_len : cands.length ≤ 8 := by
    have hmk : ∀ a i0 i1 i2 x, (mkCand a i0 i1 i2 x).length ≤ 2 := fun a i0 i1 i2 x => by
      dsimp only [mkCand]
      rw [List.length_append]
      by_cases h1 : x.val < m - 1 <;> by_cases h2 : 0 < x.val <;>
        simp only [h1, h2, ↓reduceDIte, List.length_cons, List.length_nil] <;>
        (clear * -; omega)
    dsimp only [cands]; simp only [List.length_append]
    have h0 := hmk 0 c1 c2 c3 c0
    have h1 := hmk 1 c0 c2 c3 c1
    have h2 := hmk 2 c0 c1 c3 c2
    have h3 := hmk 3 c0 c1 c2 c3
    clear * - h0 h1 h2 h3; omega
  have hsub : (incEdges (grid4Graph m hm) v : List (Fin (grid4NumE m))) ⊆ cands := fun e he => by
    rw [mem_incEdges] at he
    dsimp only [grid4Graph, grid4Endpoints] at he
    have hv_eq : v = vOfCoords m c0 c1 c2 c3 := (vOfCoords_coords hm_pos v).symm
    have he_eq : e = eOfCoords m (eAxis m hm e) (eI0 m hm e) (eI1 m hm e) (eI2 m hm e) (ePos m hm e) :=
      (eOfCoords_decode hm e).symm
    let p := ePos m hm e
    have hin_mk : ∀ (a : Fin 4) (i0 i1 i2 x : Fin m),
        (p.val = x.val ∨ p.val + 1 = x.val) →
        eOfCoords m a i0 i1 i2 p ∈ mkCand a i0 i1 i2 x := fun a i0 i1 i2 x hpx => by
      dsimp only [mkCand]
      rw [List.mem_append]
      rcases hpx with h | h
      · refine Or.inl ?_
        have hlt : x.val < m - 1 := h ▸ p.isLt
        simp only [hlt, ↓reduceDIte, List.mem_singleton]
        exact congrArg (eOfCoords m a i0 i1 i2) (Fin.ext h)
      · refine Or.inr ?_
        have hpos : 0 < x.val := h ▸ Nat.succ_pos _
        simp only [hpos, ↓reduceDIte, List.mem_singleton]
        exact congrArg (eOfCoords m a i0 i1 i2) (Fin.ext (Nat.eq_sub_of_add_eq h))
    have hmem_ax : ∀ (a : Fin 4) (i0 i1 i2 x : Fin m),
        eAxis m hm e = a → eI0 m hm e = i0 → eI1 m hm e = i1 → eI2 m hm e = i2 →
        (p.val = x.val ∨ p.val + 1 = x.val) → e ∈ mkCand a i0 i1 i2 x :=
      fun a i0 i1 i2 x ha' h0 h1 h2 hpx => by rw [he_eq, ha', h0, h1, h2]; exact hin_mk a i0 i1 i2 x hpx
    rcases ha : (eAxis m hm e).val with _ | _ | _ | k
    · have ha0 : eAxis m hm e = 0 := Fin.ext ha
      simp only [ha] at he
      rcases he with h | h <;>
        (rw [hv_eq] at h; obtain ⟨hx, hi0, hi1, hi2⟩ := vOfCoords_inj h)
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (hmem_ax _ _ _ _ _ ha0 hi0 hi1 hi2 (Or.inl (congrArg Fin.val hx)))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (hmem_ax _ _ _ _ _ ha0 hi0 hi1 hi2 (Or.inr (congrArg Fin.val hx)))))
    · have ha1 : eAxis m hm e = 1 := Fin.ext ha
      simp only [ha] at he
      rcases he with h | h <;>
        (rw [hv_eq] at h; obtain ⟨hi0, hx, hi1, hi2⟩ := vOfCoords_inj h)
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (hmem_ax _ _ _ _ _ ha1 hi0 hi1 hi2 (Or.inl (congrArg Fin.val hx)))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (hmem_ax _ _ _ _ _ ha1 hi0 hi1 hi2 (Or.inr (congrArg Fin.val hx)))))
    · have ha2 : eAxis m hm e = 2 := Fin.ext ha
      simp only [ha] at he
      rcases he with h | h <;>
        (rw [hv_eq] at h; obtain ⟨hi0, hi1, hx, hi2⟩ := vOfCoords_inj h)
      · exact List.mem_append_left _ (List.mem_append_right _
          (hmem_ax _ _ _ _ _ ha2 hi0 hi1 hi2 (Or.inl (congrArg Fin.val hx))))
      · exact List.mem_append_left _ (List.mem_append_right _
          (hmem_ax _ _ _ _ _ ha2 hi0 hi1 hi2 (Or.inr (congrArg Fin.val hx))))
    · have ha3_v : k = 0 := by have hlt := (eAxis m hm e).isLt; clear * - ha hlt; omega
      subst ha3_v
      have ha3 : eAxis m hm e = 3 := Fin.ext ha
      simp only [ha] at he
      rcases he with h | h <;>
        (rw [hv_eq] at h; obtain ⟨hi0, hi1, hi2, hx⟩ := vOfCoords_inj h)
      · exact List.mem_append_right _ (hmem_ax _ _ _ _ _ ha3 hi0 hi1 hi2 (Or.inl (congrArg Fin.val hx)))
      · exact List.mem_append_right _ (hmem_ax _ _ _ _ _ ha3 hi0 hi1 hi2 (Or.inr (congrArg Fin.val hx)))
  exact Nat.le_trans (nodup_length_le_of_subset
    (incEdges (grid4Graph m hm) v : List (Fin (grid4NumE m))) cands
    ((List.nodup_finRange _).filter _) hsub) hcands_len

private theorem grid4_walk_line (m : Nat) (hm : 2 ≤ m) (f : Fin m → Fin (m ^ 4))
    (hf : ∀ p : Fin (m - 1), ∃ e : Fin (grid4Graph m hm).numE,
      (grid4Graph m hm).endpoints e = (f ⟨p.val, by omega⟩, f ⟨p.val + 1, by omega⟩)) :
    ∀ a b : Fin m, Walk (grid4Graph m hm) (f a) (f b) := by
  have hup : ∀ d a b : Nat, (ha : a < m) → (hb : b < m) → a + d = b →
      Walk (grid4Graph m hm) (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
    intro d
    induction d with
    | zero => intro a b ha hb heq; obtain rfl : a = b := (by omega); exact .nil _
    | succ d ih =>
        intro a b ha hb heq
        have ha1 : a + 1 < m := by omega
        have hp : a < m - 1 := by omega
        obtain ⟨e, he⟩ := hf ⟨a, hp⟩
        exact .step e (Or.inl he) (ih (a + 1) b ha1 hb (by omega))
  have hdn : ∀ d a b : Nat, (ha : a < m) → (hb : b < m) → b + d = a →
      Walk (grid4Graph m hm) (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
    intro d
    induction d with
    | zero => intro a b ha hb heq; obtain rfl : a = b := (by omega); exact .nil _
    | succ d ih =>
        intro a b ha hb heq
        have ha1 : a - 1 < m := by omega
        have hp : a - 1 < m - 1 := by omega
        obtain ⟨e, he⟩ := hf ⟨a - 1, hp⟩
        have heq1 : (⟨(a - 1) + 1, by omega⟩ : Fin m) = ⟨a, ha⟩ := Fin.ext (by dsimp only; omega)
        rw [heq1] at he
        exact .step e (Or.inr he) (ih (a - 1) b ha1 hb (by omega))
  intro a b
  by_cases hab : a.val ≤ b.val
  · exact hup (b.val - a.val) a.val b.val a.isLt b.isLt (by omega)
  · exact hdn (a.val - b.val) a.val b.val a.isLt b.isLt (by omega)

/-- Every 4D grid `grid4Graph m hm` (`m ≥ 2`) is connected. -/
theorem grid4Graph_connected (m : Nat) (hm : 2 ≤ m) : IsConnected (grid4Graph m hm) := by
  intro u v
  have hm_pos : 0 < m := by omega
  let u0 := vCoord0 m hm_pos u; let u1 := vCoord1 m hm_pos u
  let u2 := vCoord2 m hm_pos u; let u3 := vCoord3 m hm_pos u
  let v0 := vCoord0 m hm_pos v; let v1 := vCoord1 m hm_pos v
  let v2 := vCoord2 m hm_pos v; let v3 := vCoord3 m hm_pos v
  have hu : u = vOfCoords m u0 u1 u2 u3 := (vOfCoords_coords hm_pos u).symm
  have hv : v = vOfCoords m v0 v1 v2 v3 := (vOfCoords_coords hm_pos v).symm
  rw [hu, hv]
  have w0 : Walk (grid4Graph m hm) (vOfCoords m u0 u1 u2 u3) (vOfCoords m v0 u1 u2 u3) :=
    grid4_walk_line m hm (fun x => vOfCoords m x u1 u2 u3)
      (fun p => ⟨eOfCoords m 0 u1 u2 u3 p, grid4Endpoints_eOfCoords hm 0 u1 u2 u3 p⟩) u0 v0
  have w1 : Walk (grid4Graph m hm) (vOfCoords m v0 u1 u2 u3) (vOfCoords m v0 v1 u2 u3) :=
    grid4_walk_line m hm (fun x => vOfCoords m v0 x u2 u3)
      (fun p => ⟨eOfCoords m 1 v0 u2 u3 p, grid4Endpoints_eOfCoords hm 1 v0 u2 u3 p⟩) u1 v1
  have w2 : Walk (grid4Graph m hm) (vOfCoords m v0 v1 u2 u3) (vOfCoords m v0 v1 v2 u3) :=
    grid4_walk_line m hm (fun x => vOfCoords m v0 v1 x u3)
      (fun p => ⟨eOfCoords m 2 v0 v1 u3 p, grid4Endpoints_eOfCoords hm 2 v0 v1 u3 p⟩) u2 v2
  have w3 : Walk (grid4Graph m hm) (vOfCoords m v0 v1 v2 u3) (vOfCoords m v0 v1 v2 v3) :=
    grid4_walk_line m hm (fun x => vOfCoords m v0 v1 v2 x)
      (fun p => ⟨eOfCoords m 3 v0 v1 v2 p, grid4Endpoints_eOfCoords hm 3 v0 v1 v2 p⟩) u3 v3
  exact walk_trans w0 (walk_trans w1 (walk_trans w2 w3))

/-! ### Elementary Canonical-Path Isoperimetric Expansion of `grid4Graph m` -/

private def lineEdgesAux (m : Nat) (hm : 2 ≤ m) (a : Fin 4) (i0 i1 i2 : Fin m) :
    Nat → Nat → List (Fin (grid4NumE m))
  | _, 0 => []
  | pos, d + 1 =>
      if h : pos < m - 1 then
        eOfCoords m a i0 i1 i2 ⟨pos, h⟩ :: lineEdgesAux m hm a i0 i1 i2 (pos + 1) d
      else []

private def lineEdges (m : Nat) (hm : 2 ≤ m) (a : Fin 4) (i0 i1 i2 x y : Fin m) :
    List (Fin (grid4NumE m)) :=
  if x.val ≤ y.val then lineEdgesAux m hm a i0 i1 i2 x.val (y.val - x.val)
  else (lineEdgesAux m hm a i0 i1 i2 y.val (x.val - y.val)).reverse

private theorem lineEdges_props (m : Nat) (hm : 2 ≤ m) (a : Fin 4) (i0 i1 i2 x y : Fin m) :
    ∀ e ∈ lineEdges m hm a i0 i1 i2 x y, eAxis m hm e = a ∧ eI0 m hm e = i0 ∧
      eI1 m hm e = i1 ∧ eI2 m hm e = i2 := by
  have haux : ∀ pos d e, e ∈ lineEdgesAux m hm a i0 i1 i2 pos d →
      eAxis m hm e = a ∧ eI0 m hm e = i0 ∧ eI1 m hm e = i1 ∧ eI2 m hm e = i2 := by
    intro pos d
    induction d generalizing pos with
    | zero => intro _ h; cases h
    | succ d ih =>
        intro e he
        dsimp only [lineEdgesAux] at he
        split_ifs at he with h
        · rcases List.mem_cons.mp he with rfl | he'
          · obtain ⟨ha, h0, h1, h2, _⟩ := eDecode_eOfCoords hm a i0 i1 i2 ⟨pos, h⟩
            exact ⟨ha, h0, h1, h2⟩
          · exact ih (pos + 1) e he'
        · cases he
  intro e he
  dsimp only [lineEdges] at he
  split_ifs at he
  · exact haux x.val (y.val - x.val) e he
  · exact haux y.val (x.val - y.val) e (List.mem_reverse.mp he)

private theorem mem_cutEdges_g4 {m : Nat} (hm : 2 ≤ m) (S : List (Fin (m ^ 4)))
    (e : Fin (grid4NumE m)) :
    e ∈ (cutEdges (grid4Graph m hm) S : List (Fin (grid4NumE m))) ↔
      (((grid4Graph m hm).endpoints e).1 ∈ S ∧ ((grid4Graph m hm).endpoints e).2 ∉ S) ∨
      (((grid4Graph m hm).endpoints e).1 ∉ S ∧ ((grid4Graph m hm).endpoints e).2 ∈ S) := by
  let e' : Fin (grid4Graph m hm).numE := e
  let S' : List (Fin (grid4Graph m hm).numV) := S
  have he : (e ∈ (cutEdges (grid4Graph m hm) S : List (Fin (grid4NumE m)))) =
      (e' ∈ cutEdges (grid4Graph m hm) S') := rfl
  rw [he, mem_cutEdges]
  cases hm1 : memBool ((grid4Graph m hm).endpoints e').1 S' <;>
    cases hm2 : memBool ((grid4Graph m hm).endpoints e').2 S'
  · have h1 := memBool_eq_false.mp hm1
    have h2 := memBool_eq_false.mp hm2
    exact Iff.intro (fun h => by cases h)
      (fun h => by rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩ <;> [exact absurd h1' h1; exact absurd h2' h2])
  · have h1 := memBool_eq_false.mp hm1
    have h2 := memBool_eq_true.mp hm2
    exact Iff.intro (fun _ => Or.inr ⟨h1, h2⟩) (fun _ => rfl)
  · have h1 := memBool_eq_true.mp hm1
    have h2 := memBool_eq_false.mp hm2
    exact Iff.intro (fun _ => Or.inl ⟨h1, h2⟩) (fun _ => rfl)
  · have h1 := memBool_eq_true.mp hm1
    have h2 := memBool_eq_true.mp hm2
    exact Iff.intro (fun h => by cases h)
      (fun h => by rcases h with ⟨_, h2'⟩ | ⟨h1', _⟩ <;> [exact absurd h2 h2'; exact absurd h1 h1'])

private theorem lineEdges_crosses_cut (m : Nat) (hm : 2 ≤ m) (S : List (Fin (m ^ 4)))
    (a : Fin 4) (i0 i1 i2 : Fin m) (f : Fin m → Fin (m ^ 4))
    (hf : ∀ p : Fin (m - 1),
      (grid4Graph m hm).endpoints (eOfCoords m a i0 i1 i2 p) =
        (f ⟨p.val, by omega⟩, f ⟨p.val + 1, by omega⟩))
    (x y : Fin m) (hx : f x ∈ S) (hy : f y ∉ S) :
    ∃ e ∈ lineEdges m hm a i0 i1 i2 x y,
      e ∈ (cutEdges (grid4Graph m hm) S : List (Fin (grid4NumE m))) := by
  have hup : ∀ d pos : Nat, (hp : pos + d < m) → f ⟨pos, by omega⟩ ∈ S →
      f ⟨pos + d, hp⟩ ∉ S →
      ∃ e ∈ lineEdgesAux m hm a i0 i1 i2 pos d,
        e ∈ (cutEdges (grid4Graph m hm) S : List (Fin (grid4NumE m))) := by
    intro d
    induction d with
    | zero => intro pos hp hin hout; exact False.elim (hout hin)
    | succ d ih =>
        intro pos hp hin hout
        have hlt : pos < m - 1 := by omega
        have hpos1 : pos + 1 < m := by omega
        cases hm1 : memBool (f ⟨pos + 1, hpos1⟩) S with
        | true =>
            have hm1' := memBool_eq_true.mp hm1
            have heq : pos + 1 + d = pos + (d + 1) := by omega
            have hout' : f ⟨pos + 1 + d, by omega⟩ ∉ S := by
              have : (⟨pos + 1 + d, by omega⟩ : Fin m) = ⟨pos + (d + 1), hp⟩ := Fin.ext heq
              rwa [this]
            obtain ⟨e, he_in, he_cut⟩ := ih (pos + 1) (by omega) hm1' hout'
            exact ⟨e, by simp only [lineEdgesAux, hlt, ↓reduceDIte, List.mem_cons]; exact Or.inr he_in,
              he_cut⟩
        | false =>
            have hm1' := memBool_eq_false.mp hm1
            refine ⟨eOfCoords m a i0 i1 i2 ⟨pos, hlt⟩, ?_, ?_⟩
            · simp only [lineEdgesAux, hlt, ↓reduceDIte]; exact List.mem_cons_self
            · rw [mem_cutEdges_g4, hf ⟨pos, hlt⟩]; exact Or.inl ⟨hin, hm1'⟩
  have hdn : ∀ d pos : Nat, (hp : pos + d < m) → f ⟨pos, by omega⟩ ∉ S →
      f ⟨pos + d, hp⟩ ∈ S →
      ∃ e ∈ lineEdgesAux m hm a i0 i1 i2 pos d,
        e ∈ (cutEdges (grid4Graph m hm) S : List (Fin (grid4NumE m))) := by
    intro d
    induction d with
    | zero => intro pos hp hout hin; exact False.elim (hout hin)
    | succ d ih =>
        intro pos hp hout hin
        have hlt : pos < m - 1 := by omega
        have hpos1 : pos + 1 < m := by omega
        cases hm1 : memBool (f ⟨pos + 1, hpos1⟩) S with
        | true =>
            have hm1' := memBool_eq_true.mp hm1
            refine ⟨eOfCoords m a i0 i1 i2 ⟨pos, hlt⟩, ?_, ?_⟩
            · simp only [lineEdgesAux, hlt, ↓reduceDIte]; exact List.mem_cons_self
            · rw [mem_cutEdges_g4, hf ⟨pos, hlt⟩]; exact Or.inr ⟨hout, hm1'⟩
        | false =>
            have hm1' := memBool_eq_false.mp hm1
            have heq : pos + 1 + d = pos + (d + 1) := by omega
            have hin' : f ⟨pos + 1 + d, by omega⟩ ∈ S := by
              have : (⟨pos + 1 + d, by omega⟩ : Fin m) = ⟨pos + (d + 1), hp⟩ := Fin.ext heq
              rwa [this]
            obtain ⟨e, he_in, he_cut⟩ := ih (pos + 1) (by omega) hm1' hin'
            exact ⟨e, by simp only [lineEdgesAux, hlt, ↓reduceDIte, List.mem_cons]; exact Or.inr he_in,
              he_cut⟩
  dsimp only [lineEdges]
  by_cases hxy : x.val ≤ y.val
  · simp only [hxy, ↓reduceIte]
    have hx' : f ⟨x.val, x.isLt⟩ ∈ S := hx
    have hy' : f ⟨x.val + (y.val - x.val), by omega⟩ ∉ S := by
      have : (⟨x.val + (y.val - x.val), by omega⟩ : Fin m) = y := Fin.ext (by dsimp only; omega)
      rwa [this]
    exact hup (y.val - x.val) x.val (by omega) hx' hy'
  · simp only [hxy, ↓reduceIte]
    have hy' : f ⟨y.val, y.isLt⟩ ∉ S := hy
    have hx' : f ⟨y.val + (x.val - y.val), by omega⟩ ∈ S := by
      have : (⟨y.val + (x.val - y.val), by omega⟩ : Fin m) = x := Fin.ext (by dsimp only; omega)
      rwa [this]
    obtain ⟨e, he1, he2⟩ := hdn (x.val - y.val) y.val (by omega) hy' hx'
    exact ⟨e, List.mem_reverse.mpr he1, he2⟩

private theorem list_inj_length_le {α β : Type} [DecidableEq β] (xs : List α) (ys : List β) (hnd : xs.Nodup)
    (φ : α → β) (hmem : ∀ x ∈ xs, φ x ∈ ys) (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, φ x₁ = φ x₂ → x₁ = x₂) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      have hx_nin : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hxy : φ x ∈ ys := hmem x List.mem_cons_self
      let ys' := removeFirst (φ x) ys
      have hys'_len := length_removeFirst_of_mem hxy
      have hpos : 0 < ys.length := List.length_pos_of_mem hxy
      have hmem' : ∀ z ∈ xs, φ z ∈ ys' := fun z hz => by
        have hne : φ z ≠ φ x := fun heq => hx_nin ((hinj z (List.mem_cons_of_mem _ hz) x List.mem_cons_self heq) ▸ hz)
        exact (mem_removeFirst_of_ne hne).mpr (hmem z (List.mem_cons_of_mem _ hz))
      have hinj' : ∀ z₁ ∈ xs, ∀ z₂ ∈ xs, φ z₁ = φ z₂ → z₁ = z₂ :=
        fun z₁ h1 z₂ h2 => hinj z₁ (List.mem_cons_of_mem _ h1) z₂ (List.mem_cons_of_mem _ h2)
      have hle := ih ys' hxs_nd hmem' hinj'
      rw [List.length_cons]
      dsimp only [ys'] at hle
      omega

private def prodList {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun a => ys.map fun b => (a, b)

private theorem mem_prodList {α β : Type} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ prodList xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  simp only [prodList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, Prod.mk.eta⟩

private theorem prodList_length {α β : Type} (xs : List α) (ys : List β) :
    (prodList xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
      simp only [prodList, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      have : xs.flatMap (fun a => ys.map fun b => (a, b)) = prodList xs ys := rfl
      rw [this, ih, Nat.succ_mul, Nat.add_comm]

private theorem nodup_prodList {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (prodList xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      obtain ⟨hx_nin, hxs⟩ := List.nodup_cons.mp hx
      simp only [prodList, List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hy.map (fun _ _ h => (Prod.mk.inj h).2), ih hxs, ?_⟩
      intro ⟨a, b⟩ h1 ⟨a', b'⟩ h2 heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [List.mem_map] at h1
      rcases h1 with ⟨b'', _, heq'⟩
      have ha : a = x := (congrArg Prod.fst heq').symm
      change (a, b) ∈ prodList xs ys at h2
      rw [mem_prodList] at h2
      exact hx_nin (ha ▸ h2.1)

/-- **4D Grid Isoperimetric Edge Expansion (`grid4_expansion`):**
Every vertex cut `S` of size `m^4 / 3 < |S| ≤ 2 * m^4 / 3` (`m ≥ 2`) has at least
`m ^ 3 / 9` boundary edges in `cutEdges (grid4Graph m hm) S` (`[propext, Quot.sound]`). -/
theorem grid4_expansion (m : Nat) (hm : 2 ≤ m) (S : List (Fin (m ^ 4))) (hnd : S.Nodup)
    (hlo : m ^ 4 / 3 < S.length) (hhi : S.length ≤ 2 * m ^ 4 / 3) :
    m ^ 3 / 9 ≤ (cutEdges (grid4Graph m hm) S).length := by
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.two_pos hm
  let compS := (List.finRange (m ^ 4)).filter fun v => !memBool v S
  have hcomp_nd : compS.Nodup := (List.nodup_finRange _).filter _
  have hcomp_len : compS.length = m ^ 4 - S.length := by
    have hS_eq : ((List.finRange (m ^ 4)).filter (fun v => memBool v S)).length = S.length :=
      Nat.le_antisymm
        (nodup_length_le_of_subset _ S ((List.nodup_finRange _).filter _)
          (fun v hv => memBool_eq_true.mp (List.mem_filter.mp hv).2))
        (nodup_length_le_of_subset S _ hnd
          (fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v, memBool_eq_true.mpr hv⟩))
    have htot := filter_length_add_filter_not (List.finRange (m ^ 4)) (fun v => memBool v S)
    rw [hS_eq, List.length_finRange] at htot
    dsimp only [compS]; clear * - htot; omega
  let pairs := prodList S compS
  have hpairs_nd : pairs.Nodup := nodup_prodList hnd hcomp_nd
  have hpairs_len : pairs.length = S.length * (m ^ 4 - S.length) := by
    simp only [pairs, prodList_length, hcomp_len]
  let finM5 := prodList (List.finRange m) (prodList (List.finRange m)
    (prodList (List.finRange m) (prodList (List.finRange m) (List.finRange m))))
  have hfinM5_len : finM5.length = m ^ 5 := by
    simp only [finM5, prodList_length, List.length_finRange,
      Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  let cuts : List (Fin (grid4NumE m)) := cutEdges (grid4Graph m hm) S
  let target := prodList cuts finM5
  have htarget_len : target.length = (cutEdges (grid4Graph m hm) S).length * m ^ 5 := by
    simp only [target, prodList_length, hfinM5_len]; rfl
  let φ : Fin (m ^ 4) × Fin (m ^ 4) → Fin (grid4NumE m) × (Fin m × Fin m × Fin m × Fin m × Fin m) :=
    fun ⟨x, y⟩ =>
      let x0 := vCoord0 m hm_pos x; let x1 := vCoord1 m hm_pos x
      let x2 := vCoord2 m hm_pos x; let x3 := vCoord3 m hm_pos x
      let y0 := vCoord0 m hm_pos y; let y1 := vCoord1 m hm_pos y
      let y2 := vCoord2 m hm_pos y; let y3 := vCoord3 m hm_pos y
      let fallback := eOfCoords m 0 x0 x0 x0 ⟨0, Nat.sub_pos_of_lt hm⟩
      if memBool (vOfCoords m y0 x1 x2 x3) S then
        if memBool (vOfCoords m y0 y1 x2 x3) S then
          if memBool (vOfCoords m y0 y1 y2 x3) S then
            (((lineEdges m hm 3 y0 y1 y2 x3 y3).find? (fun e => memBool e cuts)).getD fallback, (x0, x1, x2, x3, y3))
          else
            (((lineEdges m hm 2 y0 y1 x3 x2 y2).find? (fun e => memBool e cuts)).getD fallback, (x0, x1, x2, y2, y3))
        else
          (((lineEdges m hm 1 y0 x2 x3 x1 y1).find? (fun e => memBool e cuts)).getD fallback, (x0, x1, y1, y2, y3))
      else
        (((lineEdges m hm 0 x1 x2 x3 x0 y0).find? (fun e => memBool e cuts)).getD fallback, (x0, y0, y1, y2, y3))
  let ψ : Fin (grid4NumE m) × (Fin m × Fin m × Fin m × Fin m × Fin m) → Fin (m ^ 4) × Fin (m ^ 4) :=
    fun ⟨e, (r0, r1, r2, r3, r4)⟩ =>
      let i0 := eI0 m hm e; let i1 := eI1 m hm e; let i2 := eI2 m hm e
      match (eAxis m hm e).val with
      | 0 => (vOfCoords m r0 i0 i1 i2, vOfCoords m r1 r2 r3 r4)
      | 1 => (vOfCoords m r0 r1 i1 i2, vOfCoords m i0 r2 r3 r4)
      | 2 => (vOfCoords m r0 r1 r2 i2, vOfCoords m i0 i1 r3 r4)
      | _ => (vOfCoords m r0 r1 r2 r3, vOfCoords m i0 i1 i2 r4)
  have hmem_φ : ∀ p ∈ pairs, φ p ∈ target ∧ ψ (φ p) = p := by
    intro ⟨x, y⟩ hp
    rw [mem_prodList] at hp
    have hxS : x ∈ S := hp.1
    have hyN : y ∉ S := memBool_eq_false.mp (Bool.eq_false_of_not_eq_true fun h =>
      by have hn := (List.mem_filter.mp hp.2).2; rw [h] at hn; cases hn)
    have hmem_M5 : ∀ r0 r1 r2 r3 r4 : Fin m, (r0, r1, r2, r3, r4) ∈ finM5 := fun _ _ _ _ _ => by
      simp only [finM5, mem_prodList, List.mem_finRange, and_self]
    let x0 := vCoord0 m hm_pos x; let x1 := vCoord1 m hm_pos x
    let x2 := vCoord2 m hm_pos x; let x3 := vCoord3 m hm_pos x
    let y0 := vCoord0 m hm_pos y; let y1 := vCoord1 m hm_pos y
    let y2 := vCoord2 m hm_pos y; let y3 := vCoord3 m hm_pos y
    have hx_eq : vOfCoords m x0 x1 x2 x3 = x := vOfCoords_coords hm_pos x
    have hy_eq : vOfCoords m y0 y1 y2 y3 = y := vOfCoords_coords hm_pos y
    have hfind_cut : ∀ (a : Fin 4) (i0 i1 i2 : Fin m) (f : Fin m → Fin (m ^ 4))
        (hf : ∀ p : Fin (m - 1),
          (grid4Graph m hm).endpoints (eOfCoords m a i0 i1 i2 p) =
            (f ⟨p.val, by omega⟩, f ⟨p.val + 1, by omega⟩))
        (u v r0 r1 r2 r3 r4 : Fin m), f u ∈ S → f v ∉ S →
        let es := lineEdges m hm a i0 i1 i2 u v
        let e₀ := (es.find? (fun e => memBool e cuts)).getD
          (eOfCoords m 0 x0 x0 x0 ⟨0, Nat.sub_pos_of_lt hm⟩)
        (e₀, (r0, r1, r2, r3, r4)) ∈ target ∧
          (eAxis m hm e₀).val = a.val ∧ eI0 m hm e₀ = i0 ∧ eI1 m hm e₀ = i1 ∧ eI2 m hm e₀ = i2 := by
      intro a i0 i1 i2 f hf u v r0 r1 r2 r3 r4 hu hv
      obtain ⟨e1, he1_in, he1_cut⟩ := lineEdges_crosses_cut m hm S a i0 i1 i2 f hf u v hu hv
      have hfind : ∃ e₀, (lineEdges m hm a i0 i1 i2 u v).find? (fun e => memBool e cuts) = some e₀ := by
        cases hf' : (lineEdges m hm a i0 i1 i2 u v).find? (fun e => memBool e cuts) with
        | none => exfalso; exact List.find?_eq_none.mp hf' e1 he1_in (memBool_eq_true.mpr he1_cut)
        | some e₀ => exact ⟨e₀, rfl⟩
      obtain ⟨e₀, he₀⟩ := hfind
      obtain ⟨ha, h0, h1, h2⟩ := lineEdges_props m hm a i0 i1 i2 u v e₀ (List.mem_of_find?_eq_some he₀)
      dsimp only; rw [he₀]
      exact ⟨mem_prodList.mpr ⟨memBool_eq_true.mp (List.find?_some (p := fun e => memBool e cuts) he₀),
        hmem_M5 _ _ _ _ _⟩, congrArg Fin.val ha, h0, h1, h2⟩
    dsimp only [φ]
    cases hm1 : memBool (vOfCoords m y0 x1 x2 x3) S
    · rw [ite_false_val Bool.false_ne_true]
      obtain ⟨htgt, ha, h0, h1', h2'⟩ := hfind_cut 0 x1 x2 x3 (fun t => vOfCoords m t x1 x2 x3)
        (fun p => grid4Endpoints_eOfCoords hm 0 _ _ _ p) x0 y0 _ _ _ _ _ (by rw [hx_eq]; exact hxS) (memBool_eq_false.mp hm1)
      refine ⟨htgt, by dsimp only [ψ]; rw [ha, h0, h1', h2']; exact Prod.ext hx_eq hy_eq⟩
    · have h1s := memBool_eq_true.mp hm1
      rw [ite_true_val rfl]
      cases hm2 : memBool (vOfCoords m y0 y1 x2 x3) S
      · rw [ite_false_val Bool.false_ne_true]
        obtain ⟨htgt, ha, h0, h1', h2'⟩ := hfind_cut 1 y0 x2 x3 (fun t => vOfCoords m y0 t x2 x3)
          (fun p => grid4Endpoints_eOfCoords hm 1 _ _ _ p) x1 y1 _ _ _ _ _ h1s (memBool_eq_false.mp hm2)
        refine ⟨htgt, by dsimp only [ψ]; rw [ha, h0, h1', h2']; exact Prod.ext hx_eq hy_eq⟩
      · have h2s := memBool_eq_true.mp hm2
        rw [ite_true_val rfl]
        cases hm3 : memBool (vOfCoords m y0 y1 y2 x3) S
        · rw [ite_false_val Bool.false_ne_true]
          obtain ⟨htgt, ha, h0, h1', h2'⟩ := hfind_cut 2 y0 y1 x3 (fun t => vOfCoords m y0 y1 t x3)
            (fun p => grid4Endpoints_eOfCoords hm 2 _ _ _ p) x2 y2 _ _ _ _ _ h2s (memBool_eq_false.mp hm3)
          refine ⟨htgt, by dsimp only [ψ]; rw [ha, h0, h1', h2']; exact Prod.ext hx_eq hy_eq⟩
        · have h3s := memBool_eq_true.mp hm3
          rw [ite_true_val rfl]
          obtain ⟨htgt, ha, h0, h1', h2'⟩ := hfind_cut 3 y0 y1 y2 (fun t => vOfCoords m y0 y1 y2 t)
            (fun p => grid4Endpoints_eOfCoords hm 3 _ _ _ p) x3 y3 _ _ _ _ _ h3s (by rw [hy_eq]; exact hyN)
          refine ⟨htgt, by dsimp only [ψ]; rw [ha, h0, h1', h2']; exact Prod.ext hx_eq hy_eq⟩
  have hle_prod := list_inj_length_le pairs target hpairs_nd φ
    (fun p hp => (hmem_φ p hp).1)
    (fun p1 hp1 p2 hp2 heq => by rw [← (hmem_φ p1 hp1).2, ← (hmem_φ p2 hp2).2, heq])
  rw [hpairs_len, htarget_len] at hle_prod
  have h3lo : m ^ 4 ≤ 3 * S.length := by clear * - hlo; omega
  have h3hi : m ^ 4 ≤ 3 * (m ^ 4 - S.length) := by clear * - hhi; omega
  have hm8_le : m ^ 8 ≤ 9 * ((cutEdges (grid4Graph m hm) S).length * m ^ 5) := by
    calc m ^ 8
        = m ^ 4 * m ^ 4 := by rw [← Nat.pow_add]
      _ ≤ (3 * S.length) * (3 * (m ^ 4 - S.length)) := Nat.mul_le_mul h3lo h3hi
      _ = (3 * 3) * (S.length * (m ^ 4 - S.length)) := Nat.mul_mul_mul_comm 3 S.length 3 (m ^ 4 - S.length)
      _ = 9 * (S.length * (m ^ 4 - S.length)) := rfl
      _ ≤ 9 * ((cutEdges (grid4Graph m hm) S).length * m ^ 5) := Nat.mul_le_mul_left 9 hle_prod
  have hm3_le : m ^ 3 ≤ 9 * (cutEdges (grid4Graph m hm) S).length := by
    have hm8_eq : m ^ 8 = m ^ 3 * m ^ 5 := by rw [← Nat.pow_add]
    have h9_eq : 9 * ((cutEdges (grid4Graph m hm) S).length * m ^ 5) =
        (9 * (cutEdges (grid4Graph m hm) S).length) * m ^ 5 := (Nat.mul_assoc _ _ _).symm
    rw [hm8_eq, h9_eq] at hm8_le
    exact Nat.le_of_mul_le_mul_right hm8_le (Nat.pow_pos hm_pos)
  clear * - hm3_le; omega

/-- Canonical odd charge on `grid4Graph m`: vertex `0` has charge `true`, all others `false`. -/
def grid4OddCharge (m : Nat) (hm : 2 ≤ m) : Fin (grid4Graph m hm).numV → Bool :=
  fun v => decide (v.val = 0)

/-- `grid4OddCharge m hm` has odd total charge (`= true`). -/
theorem grid4OddCharge_total (m : Nat) (hm : 2 ≤ m) :
    totalCharge (grid4Graph m hm) (grid4OddCharge m hm) = true := by
  dsimp only [totalCharge]
  have h0 : 0 < (grid4Graph m hm).numV := by
    have : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
    dsimp only [grid4Graph]; omega
  have hzero : ∀ (xs : List (Fin (grid4Graph m hm).numV)),
      (∀ v ∈ xs, v.val ≠ 0) → xorList (grid4OddCharge m hm) xs = false := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        have hnx : grid4OddCharge m hm x = false :=
          decide_eq_false (hxs x List.mem_cons_self)
        simp only [xorList, hnx, Bool.false_xor, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
  have hhead : (List.finRange (grid4Graph m hm).numV) =
      ⟨0, h0⟩ :: (List.finRange (grid4Graph m hm).numV).tail := by
    cases hfr : List.finRange (grid4Graph m hm).numV with
    | nil =>
        have hl := congrArg List.length hfr
        rw [List.length_finRange, List.length_nil] at hl
        exact False.elim (Nat.ne_of_gt h0 hl)
    | cons x xs =>
        have hx0 : x = ⟨0, h0⟩ := by
          have hget := congrArg List.head? hfr.symm
          have hfin : (List.finRange (grid4Graph m hm).numV).head? = some ⟨0, h0⟩ := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact h0),
              List.getElem_finRange]
            rfl
          rw [hfin] at hget
          exact Option.some.inj hget
        subst hx0; rfl
  rw [hhead, xorList]
  have htail_nz : ∀ v ∈ (List.finRange (grid4Graph m hm).numV).tail, v.val ≠ 0 := by
    intro v hv hzv
    have hv0 : v = ⟨0, h0⟩ := Fin.ext hzv
    have hnd := List.nodup_finRange (grid4Graph m hm).numV
    rw [hhead, List.nodup_cons] at hnd
    exact hnd.1 (hv0 ▸ hv)
  rw [hzero _ htail_nz]
  rfl

/-- Concrete unsatisfiable Tseitin CNF on the 4D grid `grid4Graph m hm` with `grid4OddCharge`. -/
def gridTseitinCNF (m : Nat) (hm : 2 ≤ m) : CNF (grid4Graph m hm).numE :=
  tseitinCNF (grid4Graph m hm) (grid4OddCharge m hm)

/-- Unsatisfiability (both `CNF.Unsatisfiable` and `unSatWord`) of `gridTseitinCNF m hm`. -/
theorem gridTseitin_unsat (m : Nat) (hm : 2 ≤ m) :
    (gridTseitinCNF m hm).Unsatisfiable ∧
    OptimalProofSystems.unSatWord (encodeFormula (gridTseitinCNF m hm).toFormula) = true :=
  ⟨tseitinCNF_unsat _ _ (grid4OddCharge_total m hm),
   tseitinFormula_unsat _ _ (grid4OddCharge_total m hm)⟩

/-- Every general `DAGResProof` of `gridTseitinCNF m hm` has width at least `m ^ 3 / 9`. -/
theorem gridTseitin_dag_width_lower_bound (m : Nat) (hm : 2 ≤ m)
    (π : DAGResProof (gridTseitinCNF m hm)) :
    m ^ 3 / 9 ≤ π.width :=
  tseitin_width_ge_expansion (grid4Graph m hm) (grid4OddCharge m hm)
    (grid4Graph_connected m hm) (grid4OddCharge_total m hm)
    (by have : 16 ≤ m ^ 4 := by
          have := Nat.pow_le_pow_left hm 4
          exact Nat.le_trans (by decide) this
        dsimp only [grid4Graph]; omega)
    (m ^ 3 / 9) (grid4_expansion m hm) π

private theorem grid4Graph_numE_le (m : Nat) (hm : 2 ≤ m) :
    (grid4Graph m hm).numE ≤ 4 * m ^ 4 := by
  dsimp only [grid4Graph, grid4NumE]
  have h2 := Nat.mul_le_mul_left (4 * (m * (m * m))) (Nat.sub_le m 1)
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at h2 ⊢
  exact h2

/-- **Unconditional `2 ^ Ω(√N)` DAG Resolution Lower Bound (`100%` `[propext, Quot.sound]`):**
On the constructive `N = m^4`-vertex, degree-`≤ 8` 4D grid `grid4Graph m` (`m ≥ 2`), every general
DAG Resolution refutation `π` of `gridTseitinCNF m hm` has size `≥ 2 ^ (m ^ 2 / 4096) = 2 ^ Ω(√N)`. -/
theorem gridTseitin_dag_resolution_lower_bound (m : Nat) (hm : 2 ≤ m)
    (π : DAGResProof (gridTseitinCNF m hm)) :
    2 ^ (m ^ 2 / 4096) ≤ π.size := by
  by_cases hm64 : m < 64
  · have hm2 : m ^ 2 < 4096 := by
      have : m ^ 2 < 64 * 64 := by
        rw [Nat.pow_two]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm64 (by clear * - hm; omega))
          (Nat.mul_le_mul_left 64 (Nat.le_of_lt hm64))
      exact this
    rw [Nat.div_eq_of_lt hm2, Nat.pow_zero]
    exact π.one_le_size
  · have hm_ge : 64 ≤ m := Nat.le_of_not_lt hm64
    have hV : 3 ≤ (grid4Graph m hm).numV := by
      have := Nat.pow_le_pow_left hm 4
      dsimp only [grid4Graph]; clear * - this; omega
    have hgen := tseitin_dag_resolution_exp_lower_bound (grid4Graph m hm) (grid4OddCharge m hm)
      (grid4Graph_connected m hm) (grid4OddCharge_total m hm) hV 8 (m ^ 3 / 9)
      (grid4_maxDeg_le_8 m hm) (grid4_expansion m hm) π
    have hm3 : 262144 ≤ m ^ 3 := Nat.le_trans (show 262144 ≤ 64 ^ 3 from Nat.le_refl _) (Nat.pow_le_pow_left hm_ge 3)
    have hsub : m ^ 3 / 10 ≤ m ^ 3 / 9 - 8 := by clear * - hm3; omega
    have hm3_11 : m ^ 3 ≤ 11 * (m ^ 3 / 10) := by clear * - hm3; omega
    have hm6_121 : m ^ 6 ≤ 121 * (m ^ 3 / 10) ^ 2 := by
      calc m ^ 6
          = m ^ 3 * m ^ 3 := by rw [← Nat.pow_add]
        _ ≤ (11 * (m ^ 3 / 10)) * (11 * (m ^ 3 / 10)) := Nat.mul_le_mul hm3_11 hm3_11
        _ = (11 * 11) * ((m ^ 3 / 10) * (m ^ 3 / 10)) := Nat.mul_mul_mul_comm 11 (m ^ 3 / 10) 11 (m ^ 3 / 10)
        _ = 121 * (m ^ 3 / 10) ^ 2 := by rw [← Nat.pow_two (m ^ 3 / 10)]
    have h8E : 8 * (grid4Graph m hm).numE ≤ 32 * m ^ 4 := by
      have hnumE := grid4Graph_numE_le m hm; clear * - hnumE; omega
    have hmul_num : m ^ 2 / 4096 * (8 * (grid4Graph m hm).numE) ≤ (m ^ 3 / 9 - 8) ^ 2 := by
      calc m ^ 2 / 4096 * (8 * (grid4Graph m hm).numE)
          ≤ m ^ 2 / 4096 * (32 * m ^ 4) := Nat.mul_le_mul_left _ h8E
        _ = 32 * (m ^ 2 / 4096 * m ^ 4) := by rw [Nat.mul_left_comm 32]
        _ ≤ 32 * (m ^ 6 / 4096) := by
            have h6 : (m ^ 2 / 4096 * m ^ 4) * 4096 ≤ m ^ 6 := by
              have hl : (m ^ 2 / 4096 * m ^ 4) * 4096 = (m ^ 2 / 4096 * 4096) * m ^ 4 :=
                Nat.mul_right_comm (m ^ 2 / 4096) (m ^ 4) 4096
              rw [hl, show m ^ 6 = m ^ 2 * m ^ 4 by rw [← Nat.pow_add]]
              exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self (m ^ 2) 4096)
            exact Nat.mul_le_mul_left 32 ((Nat.le_div_iff_mul_le (Nat.zero_lt_succ 4095)).mpr h6)
        _ ≤ (m ^ 3 / 10) ^ 2 := by clear * - hm6_121; omega
        _ ≤ (m ^ 3 / 9 - 8) ^ 2 := by
            rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hsub hsub
    have hexp_le : m ^ 2 / 4096 ≤ (m ^ 3 / 9 - 8) ^ 2 / (8 * (grid4Graph m hm).numE) := by
      have hpos : 0 < 8 * (grid4Graph m hm).numE := by
        dsimp only [grid4Graph, grid4NumE]
        have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.two_pos hm
        have hm1 : 0 < m - 1 := Nat.sub_pos_of_lt hm
        exact Nat.mul_pos (Nat.zero_lt_succ 7) (Nat.mul_pos (Nat.zero_lt_succ 3)
          (Nat.mul_pos hm_pos (Nat.mul_pos hm_pos (Nat.mul_pos hm_pos hm1))))
      exact (Nat.le_div_iff_mul_le hpos).mpr hmul_num
    exact Nat.le_trans (Nat.pow_le_pow_right Nat.two_pos hexp_le) hgen

/-! ### `Primrec₂` General DAG Resolution Verifier & `CookReckhowSystem` Lower Bound -/

/-- Encoded step `(tag, a0, a1, a2, clause)`:
- `tag = 0`: `axiomClause c` (`a0 = a1 = a2 = 0`)
- `tag = 1`: `weaken a0 c` (`a1 = a2 = 0`)
- `tag ≥ 2`: `resolve a0 a1 a2 c` -/
abbrev RawDAGStep := Nat × Nat × Nat × Nat × RawClause

/-- Safe list indexing via `(xs.drop i).head?` (convenient for `Primrec` proofs). -/
def listGet? {α : Type} (xs : List α) (i : Nat) : Option α :=
  (xs.drop i).head?

private theorem listGet?_eq_getElem? {α : Type} (xs : List α) (i : Nat) :
    listGet? xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => dsimp only [listGet?]; rw [List.drop_nil]; rfl
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => dsimp only [listGet?, List.drop_succ_cons]; exact ih i

/-- Convert a `RawDAGStep` into a typed `DAGResStep n` (`0 < n`). -/
def rawDAGStepToStep (n : Nat) (hn : 0 < n) (s : RawDAGStep) : DAGResStep n :=
  match s.1 with
  | 0 => .axiomClause (rawClauseToClause n s.2.2.2.2)
  | 1 => .weaken s.2.1 (rawClauseToClause n s.2.2.2.2)
  | _ => .resolve ⟨s.2.1 % n, Nat.mod_lt _ hn⟩ s.2.2.1 s.2.2.2.1 (rawClauseToClause n s.2.2.2.2)

/-- Forget `Fin n` proofs on a typed `DAGResStep n` to obtain a `RawDAGStep`. -/
def stepToRawDAGStep {n : Nat} : DAGResStep n → RawDAGStep
  | .axiomClause c => (0, 0, 0, 0, clauseToRaw c)
  | .weaken idx c => (1, idx, 0, 0, clauseToRaw c)
  | .resolve v iL iR c => (2, v.val, iL, iR, clauseToRaw c)

/-- Execute one unserialized DAG Resolution verification step on `(prevClauses, ok)`. -/
def evalDAGStepRaw (n : Nat) (cnf : RawCNF) (st : List RawClause × Bool) (s : RawDAGStep) :
    List RawClause × Bool :=
  let prev := st.1
  let ok := st.2
  let tag := s.1
  let a0 := s.2.1
  let a1 := s.2.2.1
  let a2 := s.2.2.2.1
  let c := s.2.2.2.2
  if !ok then ([], false)
  else if !c.all (fun l => decide (l.1 < n)) then ([], false)
  else
    match tag with
    | 0 =>
        if decide (c ∈ cnf) then (prev ++ [c], true) else ([], false)
    | 1 =>
        match listGet? prev a0 with
        | none => ([], false)
        | some c0 =>
            if c0.all (fun l => decide (l ∈ c)) then (prev ++ [c], true) else ([], false)
    | _ =>
        if decide (a0 < n) then
          match listGet? prev a1, listGet? prev a2 with
          | some cL, some cR =>
              if decide ((a0, true) ∈ cL) && decide ((a0, false) ∈ cR) &&
                  cL.all (fun l => decide (l = (a0, true)) || decide (l ∈ c)) &&
                  cR.all (fun l => decide (l = (a0, false)) || decide (l ∈ c))
              then (prev ++ [c], true) else ([], false)
          | _, _ => ([], false)
        else ([], false)

/-- Verify a list of `RawDAGStep`s and check that the last derived clause is `[]`. -/
def checkDAGStepsRaw (n : Nat) (cnf : RawCNF) (steps : List RawDAGStep) : Bool :=
  let st := steps.foldl (evalDAGStepRaw n cnf) ([], true)
  st.2 && decide (st.1.reverse.head? = some [])

/-- Unserialized DAG Resolution verifier checking variable bounds, formula match `encodeRawCNF n cnf = x`, and `checkDAGStepsRaw`. -/
def checkDAGResRaw (x : List Bool) (n : Nat) (cnf : RawCNF) (steps : List RawDAGStep) : Bool :=
  decide (n > 0) &&
  cnf.all (fun c => c.all (fun l => decide (l.1 < n))) &&
  decide (encodeRawCNF n cnf = x) &&
  checkDAGStepsRaw n cnf steps

/-- Encode a `RawLit` into a token `≥ 3` (reserving `0, 1, 2` for step-type delimiters). -/
def encDAGLitTok (l : RawLit) : Nat :=
  (2 * l.1 + if l.2 then 1 else 0) + 3

/-- Encode a `RawClause` as a list of literal tokens. -/
def encDAGClauseToks (c : RawClause) : List Nat := c.map encDAGLitTok

/-- Encode a `RawDAGStep` as literal tokens followed by step tag and premise indices. -/
def encDAGStepToks : RawDAGStep → List Nat
  | (0, _, _, _, c) => encDAGClauseToks c ++ [0]
  | (1, idx, _, _, c) => encDAGClauseToks c ++ [1, idx]
  | (_, v, iL, iR, c) => encDAGClauseToks c ++ [2, v, iL, iR]

/-- Serialize `(n, cnf, steps)` into a binary proof word via unary token encoding. -/
def encodeDAGProofWord (n : Nat) (cnf : RawCNF) (steps : List RawDAGStep) : List Bool :=
  (n :: encCNFToks cnf ++ steps.flatMap encDAGStepToks).flatMap unary

/-- State tuple for the single-pass DAG proof-word decoder `dagDecStep`. -/
abbrev DAGDecSt := Nat × Nat × RawClause × RawCNF × List RawDAGStep × Nat × Nat × Nat

/-- Single-token transition of the DAG proof-word state-machine decoder. -/
def dagDecStep (st : DAGDecSt) (t : Nat) : DAGDecSt :=
  let ph := st.1
  let n := st.2.1
  let cur := st.2.2.1
  let cnfR := st.2.2.2.1
  let stR := st.2.2.2.2.1
  let a0 := st.2.2.2.2.2.1
  let a1 := st.2.2.2.2.2.2.1
  match ph with
  | 0 => (1, t, cur, cnfR, stR, 0, 0, 0)
  | 1 =>
      match t with
      | 0 => (2, n, [], cnfR, stR, 0, 0, 0)
      | 1 => (1, n, [], cur.reverse :: cnfR, stR, 0, 0, 0)
      | k + 2 => (1, n, (k / 2, decide (k % 2 = 1)) :: cur, cnfR, stR, 0, 0, 0)
  | 2 =>
      match t with
      | 0 => (2, n, [], cnfR, (0, 0, 0, 0, cur.reverse) :: stR, 0, 0, 0)
      | 1 => (3, n, cur, cnfR, stR, 0, 0, 0)
      | 2 => (4, n, cur, cnfR, stR, 0, 0, 0)
      | k + 3 => (2, n, (k / 2, decide (k % 2 = 1)) :: cur, cnfR, stR, 0, 0, 0)
  | 3 => (2, n, [], cnfR, (1, t, 0, 0, cur.reverse) :: stR, 0, 0, 0)
  | 4 => (5, n, cur, cnfR, stR, t, 0, 0)
  | 5 => (6, n, cur, cnfR, stR, a0, t, 0)
  | _ => (2, n, [], cnfR, (2, a0, a1, t, cur.reverse) :: stR, 0, 0, 0)

/-- Decode a binary proof word into `((n, cnf), steps)`. -/
def decodeDAGProofWord (xs : List Bool) : (Nat × RawCNF) × List RawDAGStep :=
  let st := (decodeUnaryTokens xs).foldl dagDecStep (0, 0, [], [], [], 0, 0, 0)
  ((st.2.1, st.2.2.2.1.reverse), st.2.2.2.2.1.reverse)

/-- Explicit `Primrec₂` general DAG Resolution verifier for `OptimalProofSystems.unSatWord`. -/
def checkDAGResProof (x pf : List Bool) : Bool :=
  let ((n, cnf), steps) := decodeDAGProofWord pf
  checkDAGResRaw x n cnf steps

private theorem evalDAGStepRaw_sound (n : Nat) (cnf : RawCNF) (a : Nat → Bool)
    (ha : cnf.all (fun c => rawClauseEval c a) = true) :
    ∀ (steps : List RawDAGStep) (st : List RawClause × Bool),
      (st.2 = true → ∀ c ∈ st.1, rawClauseEval c a = true) →
      (steps.foldl (evalDAGStepRaw n cnf) st).2 = true →
      ∀ c ∈ (steps.foldl (evalDAGStepRaw n cnf) st).1, rawClauseEval c a = true := by
  intro steps
  induction steps with
  | nil => intro st hinv hok c hc; exact hinv hok c hc
  | cons s ss ih =>
      intro st hinv hok c hc
      apply ih (evalDAGStepRaw n cnf st s) _ hok c hc
      intro hok1 c1 hc1
      rcases st with ⟨prev, ok⟩
      rcases s with ⟨tag, a0, a1, a2, c_s⟩
      cases ok with
      | false => dsimp only [evalDAGStepRaw] at hok1; cases hok1
      | true =>
          dsimp only [evalDAGStepRaw] at hok1 hc1
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1 hc1
          by_cases hwf : c_s.all (fun l => decide (l.1 < n)) = true
          · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1 hc1
            have hprev : ∀ p ∈ prev, rawClauseEval p a = true := hinv rfl
            rcases tag with _ | _ | k
            · by_cases hmem : c_s ∈ cnf
              · simp only [decide_eq_true hmem, ↓reduceIte] at hc1
                rcases List.mem_append.mp hc1 with hp | hp
                · exact hprev c1 hp
                · rw [List.mem_singleton.mp hp]
                  exact (List.all_eq_true.mp ha) c_s hmem
              · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte] at hok1
            · rw [listGet?_eq_getElem?] at hok1 hc1
              cases hget : prev[a0]? with
              | none => simp only [hget] at hok1; cases hok1
              | some c0 =>
                  simp only [hget] at hok1 hc1
                  by_cases hsub : c0.all (fun l => decide (l ∈ c_s)) = true
                  · simp only [hsub, ↓reduceIte] at hc1
                    rcases List.mem_append.mp hc1 with hp | hp
                    · exact hprev c1 hp
                    · rw [List.mem_singleton.mp hp]
                      have hc0 := hprev c0 (List.mem_of_getElem? hget)
                      obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp hc0
                      exact List.any_eq_true.mpr ⟨l, of_decide_eq_true ((List.all_eq_true.mp hsub) l hl), hlev⟩
                  · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hok1
            · by_cases ha0 : a0 < n
              · simp only [decide_eq_true ha0, ↓reduceIte, listGet?_eq_getElem?] at hok1 hc1
                cases hL : prev[a1]? with
                | none => simp only [hL] at hok1; cases hok1
                | some cL =>
                    cases hR : prev[a2]? with
                    | none => simp only [hL, hR] at hok1; cases hok1
                    | some cR =>
                        simp only [hL, hR] at hok1 hc1
                        by_cases hcond : (decide ((a0, true) ∈ cL) && decide ((a0, false) ∈ cR) &&
                            cL.all (fun l => decide (l = (a0, true)) || decide (l ∈ c_s)) &&
                            cR.all (fun l => decide (l = (a0, false)) || decide (l ∈ c_s))) = true
                        · simp only [hcond, ↓reduceIte] at hc1
                          rcases List.mem_append.mp hc1 with hp | hp
                          · exact hprev c1 hp
                          · rw [List.mem_singleton.mp hp]
                            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                              Bool.or_eq_true] at hcond
                            have hside : ∀ {cS : RawClause} {b : Bool}, cS ∈ prev →
                                (∀ l ∈ cS, l = (a0, b) ∨ l ∈ c_s) → a a0 = !b → rawClauseEval c_s a = true := by
                              intro cS b hcSm hcSub ha0b
                              obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp (hprev cS hcSm)
                              rcases hcSub l hl with heq | hinc
                              · rw [heq, rawLitEval, ha0b] at hlev; cases b <;> cases hlev
                              · exact List.any_eq_true.mpr ⟨l, hinc, hlev⟩
                            cases hav : a a0
                            · exact hside (List.mem_of_getElem? hL) hcond.1.2 (by rw [hav]; rfl)
                            · exact hside (List.mem_of_getElem? hR) hcond.2 (by rw [hav]; rfl)
                        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hok1
              · simp only [decide_eq_false ha0, Bool.false_eq_true, ↓reduceIte] at hok1
          · simp only [hwf, Bool.not_false, ↓reduceIte] at hok1; cases hok1

/-- Soundness of `checkDAGResRaw`: acceptance certifies `OptimalProofSystems.unSatWord x = true`. -/
theorem checkDAGResRaw_sound {x : List Bool} {n : Nat} {cnf : RawCNF} {steps : List RawDAGStep}
    (h : checkDAGResRaw x n cnf steps = true) :
    OptimalProofSystems.unSatWord x = true := by
  simp only [checkDAGResRaw, checkDAGStepsRaw, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hwf⟩, hxeq⟩, hok, hhead⟩ := h
  rw [← hxeq, encodeRawCNF_eq cnf hwf]
  refine (CNF.unsat_iff_unSatWord (rawCNFToCNF n cnf)).mp fun a => ?_
  cases ha : CNF.eval (rawCNFToCNF n cnf) a with
  | false => rfl
  | true =>
      exfalso
      let a' : Nat → Bool := fun k => if hk : k < n then a ⟨k, hk⟩ else false
      have ha' : cnf.all (fun c => rawClauseEval c a') = true := by
        have heq := rawCNFEval_eq (n := n) cnf a hwf
        rw [ha] at heq
        exact heq
      have hnil_mem : [] ∈ (steps.foldl (evalDAGStepRaw n cnf) ([], true)).1 := by
        have hhd := List.mem_of_mem_head? hhead
        exact List.mem_reverse.mp hhd
      have hfalse := evalDAGStepRaw_sound n cnf a' ha' steps ([], true) (fun _ _ hc => by cases hc) hok [] hnil_mem
      cases hfalse

/-- **Soundness of `checkDAGResProof`:**
Every proof accepted by `checkDAGResProof` certifies `OptimalProofSystems.unSatWord x = true`. -/
theorem checkDAGResProof_sound {x pf : List Bool} (h : checkDAGResProof x pf = true) :
    OptimalProofSystems.unSatWord x = true :=
  checkDAGResRaw_sound h

private theorem decodeDAGProofWord_steps_le_length (pf : List Bool) :
    (decodeDAGProofWord pf).2.length ≤ pf.length := by
  have htoks : (decodeUnaryTokens pf).length ≤ pf.length := by
    have hacc : ∀ (xs : List Bool) (k : Nat) (acc : List Nat),
        (xs.foldl unaryTokStep (k, acc)).2.length ≤ acc.length + xs.length := by
      intro xs
      induction xs with
      | nil => intro k acc; rw [List.length_nil, Nat.add_zero]; exact Nat.le_refl _
      | cons b bs ih =>
          intro k acc
          cases b
          · simp only [List.foldl_cons, unaryTokStep, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have := ih 0 (k :: acc); rw [List.length_cons] at this; omega
          · simp only [List.foldl_cons, unaryTokStep, ↓reduceIte, List.length_cons]
            have := ih (k + 1) acc; omega
    dsimp only [decodeUnaryTokens]
    rw [List.length_reverse]
    have h := hacc pf 0 []
    rw [List.length_nil, Nat.zero_add] at h
    exact h
  have hdec : ∀ (ts : List Nat) (st : DAGDecSt),
      (ts.foldl dagDecStep st).2.2.2.2.1.length ≤ st.2.2.2.2.1.length + ts.length := by
    intro ts
    induction ts with
    | nil => intro st; rw [List.length_nil, Nat.add_zero]; exact Nat.le_refl _
    | cons t ts ih =>
        intro ⟨ph, n, cur, cnfR, stR, a0, a1, a2⟩
        simp only [List.foldl_cons, List.length_cons]
        have hstep : (dagDecStep (ph, n, cur, cnfR, stR, a0, a1, a2) t).2.2.2.2.1.length ≤
            stR.length + 1 := by
          dsimp only [dagDecStep]
          split
          all_goals
            (try dsimp only)
            first
              | exact Nat.le_succ _
              | exact Nat.le_of_eq (List.length_cons ..)
              | (split <;> (try dsimp only) <;> first | exact Nat.le_succ _ | exact Nat.le_of_eq (List.length_cons ..))
        have ih' := ih (dagDecStep (ph, n, cur, cnfR, stR, a0, a1, a2) t)
        omega
  dsimp only [decodeDAGProofWord]
  rw [List.length_reverse]
  have := hdec (decodeUnaryTokens pf) (0, 0, [], [], [], 0, 0, 0)
  simp only [List.length_nil, Nat.zero_add] at this
  exact Nat.le_trans this htoks

private theorem lit_toFormula_inj {n : Nat} {l₁ l₂ : Lit n}
    (h : l₁.toFormula = l₂.toFormula) : l₁ = l₂ := by
  rcases l₁ with ⟨v₁, b₁⟩; rcases l₂ with ⟨v₂, b₂⟩
  cases b₁ <;> cases b₂ <;> simp only [Lit.toFormula, Formula.neg.injEq, Formula.var.injEq, reduceCtorEq] at h
  · exact congrArg (fun v : Fin n => Lit.mk v false) h
  · exact congrArg (fun v : Fin n => Lit.mk v true) h

private theorem clause_toFormula_inj {n : Nat} {c₁ c₂ : Clause n}
    (h : c₁.toFormula = c₂.toFormula) : c₁ = c₂ := by
  induction c₁ generalizing c₂ with
  | nil =>
      cases c₂ with
      | nil => rfl
      | cons l ls => cases h
  | cons l₁ ls₁ ih =>
      cases c₂ with
      | nil => cases h
      | cons l₂ ls₂ =>
          simp only [Clause.toFormula, orFormula, Formula.neg.injEq, Formula.conj.injEq] at h
          rw [lit_toFormula_inj h.1, ih h.2]

private theorem cnf_toFormula_inj {n : Nat} {cnf₁ cnf₂ : CNF n}
    (h : cnf₁.toFormula = cnf₂.toFormula) : cnf₁ = cnf₂ := by
  induction cnf₁ generalizing cnf₂ with
  | nil =>
      cases cnf₂ with
      | nil => rfl
      | cons c cs => cases h
  | cons c₁ cs₁ ih =>
      cases cnf₂ with
      | nil => cases h
      | cons c₂ cs₂ =>
          simp only [CNF.toFormula, Formula.conj.injEq] at h
          rw [clause_toFormula_inj h.1, ih h.2]

private theorem unary_prefix_inj : ∀ {n₁ n₂ : Nat} {r₁ r₂ : SATCertificate.Word},
    unary n₁ ++ r₁ = unary n₂ ++ r₂ → n₁ = n₂ ∧ r₁ = r₂ := by
  intro n₁
  induction n₁ with
  | zero =>
      intro n₂ r₁ r₂ h
      cases n₂ with
      | zero => exact ⟨rfl, (List.cons.inj h).2⟩
      | succ _ => cases h
  | succ n₁' ih =>
      intro n₂ r₁ r₂ h
      cases n₂ with
      | zero => cases h
      | succ n₂' =>
          have h' := (List.cons.inj h).2
          obtain ⟨hn, hr⟩ := ih h'
          exact ⟨congrArg Nat.succ hn, hr⟩

private theorem encodeBody_prefix_inj : ∀ {n : Nat} {f₁ f₂ : Formula n} {r₁ r₂ : SATCertificate.Word},
    encodeBody f₁ ++ r₁ = encodeBody f₂ ++ r₂ → f₁ = f₂ ∧ r₁ = r₂ := by
  intro n f₁
  induction f₁ with
  | falsum =>
      intro f₂ r₁ r₂ h
      cases f₂ with
      | falsum => exact ⟨rfl, (List.cons.inj (List.cons.inj h).2).2⟩
      | neg => cases h
      | conj => cases h
      | var => cases h
  | neg g₁ ih =>
      intro f₂ r₁ r₂ h
      cases f₂ with
      | falsum => cases h
      | neg g₂ =>
          have h' := (List.cons.inj (List.cons.inj h).2).2
          obtain ⟨hg, hr⟩ := ih h'
          exact ⟨congrArg Formula.neg hg, hr⟩
      | conj => cases h
      | var => cases h
  | conj g₁₁ g₁₂ ih₁ ih₂ =>
      intro f₂ r₁ r₂ h
      cases f₂ with
      | falsum => cases h
      | neg => cases h
      | conj g₂₁ g₂₂ =>
          have h0 := (List.cons.inj (List.cons.inj h).2).2
          change encodeBody g₁₁ ++ encodeBody g₁₂ ++ r₁ = encodeBody g₂₁ ++ encodeBody g₂₂ ++ r₂ at h0
          rw [List.append_assoc, List.append_assoc] at h0
          obtain ⟨h1, hr1⟩ := ih₁ h0
          obtain ⟨h2, hr2⟩ := ih₂ hr1
          exact ⟨congrArg₂ Formula.conj h1 h2, hr2⟩
      | var => cases h
  | var i₁ =>
      intro f₂ r₁ r₂ h
      cases f₂ with
      | falsum => cases h
      | neg => cases h
      | conj => cases h
      | var i₂ =>
          have h' := (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2
          obtain ⟨hi, hr⟩ := unary_prefix_inj h'
          exact ⟨congrArg Formula.var (Fin.ext hi), hr⟩

private theorem encodeFormula_inj {n₁ n₂ : Nat} {f₁ : Formula n₁} {f₂ : Formula n₂}
    (h : encodeFormula f₁ = encodeFormula f₂) : ∃ hnm : n₁ = n₂, hnm ▸ f₁ = f₂ := by
  dsimp only [encodeFormula] at h
  obtain ⟨hn, hb⟩ := unary_prefix_inj h
  subst hn
  have hb' : encodeBody f₁ ++ [] = encodeBody f₂ ++ [] := by
    rw [List.append_nil, List.append_nil]; exact hb
  exact ⟨rfl, (encodeBody_prefix_inj hb').1⟩

private theorem encodeRawCNF_eq_encodeFormula_iff {n m : Nat} {cnfR : RawCNF} {cnf : CNF m}
    (hwf : cnfR.all (fun c => c.all (fun l => decide (l.1 < n))) = true)
    (heq : encodeRawCNF n cnfR = encodeFormula cnf.toFormula) :
    ∃ hnm : n = m, hnm ▸ rawCNFToCNF n cnfR = cnf := by
  rw [encodeRawCNF_eq cnfR hwf] at heq
  obtain ⟨hnm, hfeq⟩ := encodeFormula_inj heq
  subst hnm
  exact ⟨rfl, cnf_toFormula_inj hfeq⟩

private theorem rawLitToLit_mem_iff {n : Nat} {rl : RawLit} {c : RawClause}
    (hwf : c.all (fun l => decide (l.1 < n)) = true) (hr : rl.1 < n) :
    (⟨⟨rl.1, hr⟩, rl.2⟩ : Lit n) ∈ rawClauseToClause n c ↔ rl ∈ c := by
  induction c with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons l ls ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [rawClauseToClause, List.filterMap_cons, rawLitToLit, hwf.1, ↓reduceDIte,
        Option.toList_some, List.cons_append, List.nil_append, List.mem_cons]
      have hl : (⟨⟨l.1, hwf.1⟩, l.2⟩ : Lit n) = ⟨⟨rl.1, hr⟩, rl.2⟩ ↔ l = rl := by
        constructor
        · intro h; rcases l with ⟨a, b⟩; rcases rl with ⟨a', b'⟩
          simp only [Lit.mk.injEq, Fin.mk.injEq] at h; exact Prod.ext h.1 h.2
        · intro h; subst h; rfl
      dsimp only [rawClauseToClause] at ih
      rw [eq_comm (a := (⟨⟨rl.1, hr⟩, rl.2⟩ : Lit n)), hl, eq_comm (a := l), ih hwf.2]

private theorem mem_rawClauseToClause_iff {n : Nat} {c : RawClause} {lt : Lit n}
    (hwf : c.all (fun l => decide (l.1 < n)) = true) :
    lt ∈ rawClauseToClause n c ↔ (lt.var.val, lt.sign) ∈ c := by
  have heq : lt = ⟨⟨lt.var.val, lt.var.isLt⟩, lt.sign⟩ := by rcases lt with ⟨⟨_, _⟩, _⟩; rfl
  conv_lhs => rw [heq]
  exact rawLitToLit_mem_iff (rl := (lt.var.val, lt.sign)) hwf lt.var.isLt

private theorem foldl_evalDAGStepRaw_false (n : Nat) (cnf : RawCNF) (ss : List RawDAGStep) :
    (ss.foldl (evalDAGStepRaw n cnf) ([], false)).2 = false := by
  induction ss with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem evalDAGStepRaw_toStep (n : Nat) (hn : 0 < n) (cnfR : RawCNF)
    (_hwfC : cnfR.all (fun c => c.all (fun l => decide (l.1 < n))) = true)
    (steps : List RawDAGStep) :
    ∀ (prev : List RawClause), (∀ c ∈ prev, c.all (fun l => decide (l.1 < n)) = true) →
      (steps.foldl (evalDAGStepRaw n cnfR) (prev, true)).2 = true →
      steps ≠ [] →
      (steps.foldl (evalDAGStepRaw n cnfR) (prev, true)).1.reverse.head? = some [] →
      let dsteps := steps.map (rawDAGStepToStep n hn)
      dagStepsValid (rawCNFToCNF n cnfR) (prev.map (rawClauseToClause n)) dsteps = true ∧
      dsteps ≠ [] ∧
      ∀ hne : dsteps ≠ [], (dsteps.getLast hne).clause = [] := by
  intro prev hwfP hok hne hhead
  induction steps generalizing prev with
  | nil => exact False.elim (hne rfl)
  | cons s ss ih =>
      rcases s with ⟨tag, a0, a1, a2, c_s⟩
      simp only [List.foldl_cons] at hok hhead
      have hok1 := hok
      dsimp only [evalDAGStepRaw] at hok1
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      have hwf_s : c_s.all (fun l => decide (l.1 < n)) = true := by
        cases hcs : c_s.all (fun l => decide (l.1 < n))
        · simp only [hcs, Bool.not_false, ↓reduceIte, foldl_evalDAGStepRaw_false, Bool.false_eq_true] at hok1
        · rfl
      simp only [hwf_s, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      have hstep_ok :
          (evalDAGStepRaw n cnfR (prev, true) (tag, a0, a1, a2, c_s) = (prev ++ [c_s], true)) ∧
          (rawDAGStepToStep n hn (tag, a0, a1, a2, c_s)).isValid
            (rawCNFToCNF n cnfR) (prev.map (rawClauseToClause n)) = true ∧
          (rawDAGStepToStep n hn (tag, a0, a1, a2, c_s)).clause = rawClauseToClause n c_s := by
        rcases tag with _ | _ | k
        · by_cases hmem : c_s ∈ cnfR
          · refine ⟨by simp only [evalDAGStepRaw, hwf_s, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true hmem], ?_, rfl⟩
            dsimp only [rawDAGStepToStep, DAGResStep.isValid, rawCNFToCNF]
            exact decide_eq_true (List.mem_map.mpr ⟨c_s, hmem, rfl⟩)
          · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte, foldl_evalDAGStepRaw_false] at hok1
        · rw [listGet?_eq_getElem?] at hok1
          cases hget : prev[a0]? with
          | none => simp only [hget, foldl_evalDAGStepRaw_false, Bool.false_eq_true] at hok1
          | some c0 =>
              simp only [hget] at hok1
              by_cases hsub : c0.all (fun l => decide (l ∈ c_s)) = true
              · refine ⟨by simp only [evalDAGStepRaw, hwf_s, Bool.not_true, Bool.false_eq_true, ↓reduceIte, listGet?_eq_getElem?, hget, hsub], ?_, rfl⟩
                have hc0_wf := hwfP c0 (List.mem_of_getElem? hget)
                simp only [rawDAGStepToStep, DAGResStep.isValid, List.getElem?_map, hget, Option.map_some,
                  List.all_eq_true, decide_eq_true_eq] at hsub ⊢
                intro lt hlt
                rw [mem_rawClauseToClause_iff hwf_s]
                exact hsub _ ((mem_rawClauseToClause_iff hc0_wf).mp hlt)
              · simp only [hsub, Bool.false_eq_true, ↓reduceIte, foldl_evalDAGStepRaw_false] at hok1
        · by_cases ha0 : a0 < n
          · simp only [decide_eq_true ha0, ↓reduceIte, listGet?_eq_getElem?] at hok1
            cases hL : prev[a1]? with
            | none => simp only [hL, foldl_evalDAGStepRaw_false, Bool.false_eq_true] at hok1
            | some cL =>
                cases hR : prev[a2]? with
                | none => simp only [hL, hR, foldl_evalDAGStepRaw_false, Bool.false_eq_true] at hok1
                | some cR =>
                    simp only [hL, hR] at hok1
                    by_cases hcond : (decide ((a0, true) ∈ cL) && decide ((a0, false) ∈ cR) &&
                        cL.all (fun l => decide (l = (a0, true)) || decide (l ∈ c_s)) &&
                        cR.all (fun l => decide (l = (a0, false)) || decide (l ∈ c_s))) = true
                    · refine ⟨by simp only [evalDAGStepRaw, hwf_s, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true ha0, listGet?_eq_getElem?, hL, hR, hcond], ?_, rfl⟩
                      have hcL_wf := hwfP cL (List.mem_of_getElem? hL)
                      have hcR_wf := hwfP cR (List.mem_of_getElem? hR)
                      have hmod : a0 % n = a0 := Nat.mod_eq_of_lt ha0
                      have hsub_side : ∀ {cS : RawClause} {b : Bool},
                          cS.all (fun l => decide (l.1 < n)) = true →
                          (∀ l ∈ cS, l = (a0, b) ∨ l ∈ c_s) →
                          ∀ lt ∈ rawClauseToClause n cS,
                            lt = ⟨⟨a0, hmod ▸ Nat.mod_lt a0 hn⟩, b⟩ ∨ lt ∈ rawClauseToClause n c_s := by
                        intro cS b hcSwf hcSub lt hlt
                        rw [mem_rawClauseToClause_iff hcSwf] at hlt
                        rcases hcSub _ hlt with heq | hinc
                        · left; rcases lt with ⟨⟨_, _⟩, _⟩; simp only [Prod.mk.injEq] at heq
                          simp only [Lit.mk.injEq, Fin.mk.injEq, hmod]; exact heq
                        · right; exact (mem_rawClauseToClause_iff hwf_s).mpr hinc
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hcond
                      simp only [rawDAGStepToStep, DAGResStep.isValid, List.getElem?_map, hL, hR,
                        Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true, hmod]
                      exact ⟨⟨⟨(mem_rawClauseToClause_iff hcL_wf).mpr (by simpa only [hmod] using hcond.1.1.1),
                        (mem_rawClauseToClause_iff hcR_wf).mpr (by simpa only [hmod] using hcond.1.1.2)⟩,
                        hsub_side hcL_wf hcond.1.2⟩, hsub_side hcR_wf hcond.2⟩
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, foldl_evalDAGStepRaw_false] at hok1
          · simp only [decide_eq_false ha0, Bool.false_eq_true, ↓reduceIte, foldl_evalDAGStepRaw_false] at hok1
      obtain ⟨heval, hval_s, hcl_s⟩ := hstep_ok
      rw [heval] at hok hhead
      cases ss with
      | nil =>
          simp only [List.foldl_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp only [List.map_cons, List.map_nil, dagStepsValid, hval_s, Bool.true_and,
            ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]
          intro _
          exact hcl_s
      | cons s2 ss2 =>
          have hwfP' : ∀ c ∈ prev ++ [c_s], c.all (fun l => decide (l.1 < n)) = true := fun c hc => by
            rcases List.mem_append.mp hc with h | h
            · exact hwfP c h
            · rw [List.mem_singleton.mp h]; exact hwf_s
          obtain ⟨hv_ss, _, hlast_ss⟩ := ih (prev ++ [c_s]) hwfP' hok (List.cons_ne_nil _ _) hhead
          simp only [List.map_cons]
          have hv1 : dagStepsValid (rawCNFToCNF n cnfR) (prev.map (rawClauseToClause n))
              (rawDAGStepToStep n hn (tag, a0, a1, a2, c_s) ::
                (rawDAGStepToStep n hn s2 :: ss2.map (rawDAGStepToStep n hn))) = true := by
            have hd_cons : ∀ (cnf : CNF n) (p : List (Clause n)) (s : DAGResStep n) (ss : List (DAGResStep n)),
                dagStepsValid cnf p (s :: ss) = (s.isValid cnf p && dagStepsValid cnf (p ++ [s.clause]) ss) :=
              fun _ _ _ _ => rfl
            rw [hd_cons, Bool.and_eq_true]
            refine ⟨hval_s, ?_⟩
            rw [hcl_s]
            rwa [← List.map_singleton, ← List.map_append]
          refine ⟨hv1, List.cons_ne_nil _ _, fun _ => ?_⟩
          have hne_tail : rawDAGStepToStep n hn s2 :: List.map (rawDAGStepToStep n hn) ss2 ≠ [] :=
            List.cons_ne_nil _ _
          rw [List.getLast_cons hne_tail]
          have hl := hlast_ss (List.cons_ne_nil _ _)
          simp only [List.map_cons] at hl
          exact hl

/-- Extraction theorem: any proof word `pf` accepted by `checkDAGResProof` yields a typed `DAGResProof` of size `≤ pf.length`. -/
theorem checkDAGResProof_extract {n : Nat} {cnf : CNF n} {pf : List Bool}
    (h : checkDAGResProof (encodeFormula cnf.toFormula) pf = true) :
    ∃ π : DAGResProof cnf, π.size ≤ pf.length := by
  dsimp only [checkDAGResProof] at h
  rcases hdec : decodeDAGProofWord pf with ⟨⟨n', cnfR⟩, steps⟩
  rw [hdec] at h
  simp only [checkDAGResRaw, checkDAGStepsRaw, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn', hwfC⟩, hxeq⟩, hok, hhead⟩ := h
  obtain ⟨rfl, rfl⟩ := encodeRawCNF_eq_encodeFormula_iff hwfC hxeq
  have hne : steps ≠ [] := by
    intro hnil
    rw [hnil, List.foldl_nil] at hhead
    cases hhead
  obtain ⟨hv, hne', hlast⟩ := evalDAGStepRaw_toStep n' hn' cnfR hwfC steps [] (fun _ h => by cases h) hok hne hhead
  refine ⟨⟨steps.map (rawDAGStepToStep n' hn'), hv, hne', hlast hne'⟩, ?_⟩
  have hlen := decodeDAGProofWord_steps_le_length pf
  rw [hdec] at hlen
  rw [DAGResProof.size, List.length_map]
  exact hlen

private theorem foldl_dagDecStep_clause (c : RawClause) (ph n : Nat)
    (cur : RawClause) (cnfR : RawCNF) (stR : List RawDAGStep)
    (hph : ph = 1 ∨ ph = 2) :
    (if ph = 1 then (encClauseToks c).foldl dagDecStep (ph, n, cur, cnfR, stR, 0, 0, 0)
     else (encDAGClauseToks c).foldl dagDecStep (ph, n, cur, cnfR, stR, 0, 0, 0)) =
      (ph, n, c.reverse ++ cur, cnfR, stR, 0, 0, 0) := by
  induction c generalizing cur with
  | nil => split_ifs <;> rfl
  | cons l ls ih =>
      have hdiv : (2 * l.1 + if l.2 then 1 else 0) / 2 = l.1 := by
        cases l.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> clear * - <;> omega
      have hmod : decide ((2 * l.1 + if l.2 then 1 else 0) % 2 = 1) = l.2 := by
        cases l.2 <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero,
          Nat.mul_mod_right, Nat.mul_add_mod_self_left] <;> rfl
      rcases hph with rfl | rfl
      · simp only [↓reduceIte, encClauseToks, List.map_cons, List.foldl_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        dsimp only [encLitTok, dagDecStep]
        rw [hdiv, hmod]
        simpa only [encClauseToks, ↓reduceIte] using ih (l :: cur)
      · simp only [OfNat.ofNat_ne_one, ↓reduceIte, encDAGClauseToks, List.map_cons, List.foldl_cons,
          List.reverse_cons, List.append_assoc, List.singleton_append]
        dsimp only [encDAGLitTok, dagDecStep]
        rw [hdiv, hmod]
        simpa only [encDAGClauseToks, OfNat.ofNat_ne_one, ↓reduceIte] using ih (l :: cur)

private theorem cnfToRaw_wf {n : Nat} (cnf : CNF n) :
    (cnfToRaw cnf).all (fun c => c.all (fun l => decide (l.1 < n))) = true := by
  simp only [cnfToRaw, List.all_eq_true, List.mem_map, decide_eq_true_eq]
  rintro c ⟨cl, _, rfl⟩ l hl
  obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hl
  exact lt.var.isLt

private theorem rawClauseToClause_clauseToRaw {n : Nat} (c : Clause n) :
    rawClauseToClause n (clauseToRaw c) = c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rcases l with ⟨⟨v, hv⟩, s⟩
      have hdec : rawLitToLit n (litToRaw ⟨⟨v, hv⟩, s⟩) = some ⟨⟨v, hv⟩, s⟩ := by
        dsimp only [litToRaw, rawLitToLit]
        simp only [hv, ↓reduceDIte]
      simp only [clauseToRaw, rawClauseToClause, List.map_cons, List.filterMap_cons, hdec]
      exact congrArg (List.cons ⟨⟨v, hv⟩, s⟩) ih

private theorem rawCNFToCNF_cnfToRaw {n : Nat} (cnf : CNF n) :
    rawCNFToCNF n (cnfToRaw cnf) = cnf := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [cnfToRaw, rawCNFToCNF] at ih ⊢
      rw [List.map_cons, List.map_cons, rawClauseToClause_clauseToRaw, ih]

private theorem encodeRawCNF_cnfToRaw {n : Nat} (cnf : CNF n) :
    encodeRawCNF n (cnfToRaw cnf) = encodeFormula cnf.toFormula := by
  rw [encodeRawCNF_eq _ (cnfToRaw_wf cnf), rawCNFToCNF_cnfToRaw cnf]

/-- Round-trip decoding identity `decodeDAGProofWord (encodeDAGProofWord n cnf steps) = ((n, cnf), steps)` on canonical steps. -/
theorem decodeDAGProofWord_encodeDAGProofWord (n : Nat) (cnf : RawCNF) (steps : List RawDAGStep)
    (hcanon : ∀ s ∈ steps,
      (s.1 = 0 → s.2.1 = 0 ∧ s.2.2.1 = 0 ∧ s.2.2.2.1 = 0) ∧
      (s.1 = 1 → s.2.2.1 = 0 ∧ s.2.2.2.1 = 0) ∧
      (2 ≤ s.1 → s.1 = 2)) :
    decodeDAGProofWord (encodeDAGProofWord n cnf steps) = ((n, cnf), steps) := by
  dsimp only [decodeDAGProofWord, encodeDAGProofWord]
  rw [decodeUnaryTokens_flatMap_unary]
  simp only [List.cons_append, List.foldl_cons, List.foldl_append]
  rw [show dagDecStep (0, 0, [], [], [], 0, 0, 0) n = (1, n, [], [], [], 0, 0, 0) from rfl]
  have hcnf : ∀ (cs : RawCNF) (cnfR : RawCNF),
      (cs.flatMap (fun c => encClauseToks c ++ [1])).foldl dagDecStep (1, n, [], cnfR, [], 0, 0, 0) =
        (1, n, [], cs.reverse ++ cnfR, [], 0, 0, 0) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c cs ih =>
        intro cnfR
        simp only [List.flatMap_cons, List.append_assoc, List.foldl_append, List.foldl_cons,
          List.foldl_nil, List.reverse_cons]
        have hf := foldl_dagDecStep_clause c 1 n [] cnfR [] (Or.inl rfl)
        simp only [↓reduceIte, List.append_nil] at hf
        rw [hf]
        rw [show dagDecStep (1, n, c.reverse, cnfR, [], 0, 0, 0) 1 =
          (1, n, [], c.reverse.reverse :: cnfR, [], 0, 0, 0) from rfl]
        rw [List.reverse_reverse, ih (c :: cnfR)]
        simp only [List.append_assoc, List.singleton_append]
  have hencCnf : (encCNFToks cnf).foldl dagDecStep (1, n, [], [], [], 0, 0, 0) =
      (2, n, [], cnf.reverse, [], 0, 0, 0) := by
    dsimp only [encCNFToks]
    rw [List.foldl_append, hcnf cnf [], List.append_nil]
    rfl
  rw [hencCnf]
  have hst : ∀ (ss : List RawDAGStep) (stR : List RawDAGStep),
      (∀ s ∈ ss,
        (s.1 = 0 → s.2.1 = 0 ∧ s.2.2.1 = 0 ∧ s.2.2.2.1 = 0) ∧
        (s.1 = 1 → s.2.2.1 = 0 ∧ s.2.2.2.1 = 0) ∧
        (2 ≤ s.1 → s.1 = 2)) →
      (ss.flatMap encDAGStepToks).foldl dagDecStep (2, n, [], cnf.reverse, stR, 0, 0, 0) =
        (2, n, [], cnf.reverse, ss.reverse ++ stR, 0, 0, 0) := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s ss ih =>
        intro stR hss
        have hs := hss s List.mem_cons_self
        have htail : ∀ s' ∈ ss, _ := fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')
        rcases s with ⟨tag, a0, a1, a2, c⟩
        have hf := foldl_dagDecStep_clause c 2 n [] cnf.reverse stR (Or.inr rfl)
        simp only [OfNat.ofNat_ne_one, ↓reduceIte, List.append_nil] at hf
        rcases tag with _ | _ | k
        · obtain ⟨rfl, rfl, rfl⟩ := hs.1 rfl
          simp only [List.flatMap_cons, encDAGStepToks, List.foldl_append, List.foldl_cons,
            List.foldl_nil, List.reverse_cons]
          rw [hf]
          rw [show dagDecStep (2, n, c.reverse, cnf.reverse, stR, 0, 0, 0) 0 =
            (2, n, [], cnf.reverse, (0, 0, 0, 0, c.reverse.reverse) :: stR, 0, 0, 0) from rfl]
          rw [List.reverse_reverse, ih _ htail]
          simp only [List.append_assoc, List.singleton_append]
        · obtain ⟨rfl, rfl⟩ := hs.2.1 rfl
          simp only [List.flatMap_cons, encDAGStepToks, List.foldl_append, List.foldl_cons,
            List.foldl_nil, List.reverse_cons]
          rw [hf]
          rw [show dagDecStep (2, n, c.reverse, cnf.reverse, stR, 0, 0, 0) 1 =
            (3, n, c.reverse, cnf.reverse, stR, 0, 0, 0) from rfl]
          rw [show dagDecStep (3, n, c.reverse, cnf.reverse, stR, 0, 0, 0) a0 =
            (2, n, [], cnf.reverse, (1, a0, 0, 0, c.reverse.reverse) :: stR, 0, 0, 0) from rfl]
          rw [List.reverse_reverse, ih _ htail]
          simp only [List.append_assoc, List.singleton_append]
        · have hk : k = 0 := by have h2 := hs.2.2 (Nat.le_add_left 2 k); clear * - h2; omega
          subst hk
          simp only [List.flatMap_cons, encDAGStepToks, List.foldl_append, List.foldl_cons,
            List.foldl_nil, List.reverse_cons]
          rw [hf]
          rw [show dagDecStep (2, n, c.reverse, cnf.reverse, stR, 0, 0, 0) 2 =
            (4, n, c.reverse, cnf.reverse, stR, 0, 0, 0) from rfl]
          rw [show dagDecStep (4, n, c.reverse, cnf.reverse, stR, 0, 0, 0) a0 =
            (5, n, c.reverse, cnf.reverse, stR, a0, 0, 0) from rfl]
          rw [show dagDecStep (5, n, c.reverse, cnf.reverse, stR, a0, 0, 0) a1 =
            (6, n, c.reverse, cnf.reverse, stR, a0, a1, 0) from rfl]
          rw [show dagDecStep (6, n, c.reverse, cnf.reverse, stR, a0, a1, 0) a2 =
            (2, n, [], cnf.reverse, (2, a0, a1, a2, c.reverse.reverse) :: stR, 0, 0, 0) from rfl]
          rw [List.reverse_reverse, ih _ htail]
          simp only [List.append_assoc, List.singleton_append]
  rw [hst steps [] hcanon]
  simp only [List.append_nil, List.reverse_reverse]

private theorem dagStepsValid_toRaw {n : Nat} (_hn : 0 < n) (cnf : CNF n) :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev steps = true →
      (steps.map stepToRawDAGStep).foldl (evalDAGStepRaw n (cnfToRaw cnf))
        (prev.map clauseToRaw, true) =
        ((prev ++ steps.map DAGResStep.clause).map clauseToRaw, true) := by
  intro steps
  induction steps with
  | nil => intro prev _; simp only [List.map_nil, List.foldl_nil, List.append_nil]
  | cons s ss ih =>
      intro prev hval
      dsimp only [dagStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have hvs := hval.1
      have hstep : evalDAGStepRaw n (cnfToRaw cnf) (prev.map clauseToRaw, true) (stepToRawDAGStep s) =
          ((prev ++ [s.clause]).map clauseToRaw, true) := by
        have hwf_cl : ∀ cls : Clause n,
            (clauseToRaw cls).all (fun l => decide (l.1 < n)) = true := fun cls => by
          simp only [clauseToRaw, List.all_eq_true, List.mem_map, decide_eq_true_eq]
          rintro _ ⟨lt, _, rfl⟩; exact lt.var.isLt
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hvs
            have hmem : clauseToRaw c ∈ cnfToRaw cnf := List.mem_map.mpr ⟨c, hc, rfl⟩
            dsimp only [stepToRawDAGStep, evalDAGStepRaw, DAGResStep.clause]
            simp only [hwf_cl c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split_ifs with hc'
            · rw [List.map_append, List.map_singleton]
            · exact absurd (decide_eq_true_eq.mpr hmem) hc'
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hvs
            rcases hget : prev[idx]? with _ | c₀
            · rw [hget] at hvs; cases hvs
            · have hsub : ∀ lt ∈ c₀, lt ∈ c := by
                rw [hget] at hvs; simp only [List.all_eq_true, decide_eq_true_eq] at hvs; exact hvs
              have hgetR : listGet? (prev.map clauseToRaw) idx = some (clauseToRaw c₀) := by
                rw [listGet?_eq_getElem?, List.getElem?_map, hget]; rfl
              dsimp only [stepToRawDAGStep, evalDAGStepRaw, DAGResStep.clause]
              simp only [hwf_cl c, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgetR]
              split_ifs with hsub'
              · rw [List.map_append, List.map_singleton]
              · exfalso; apply hsub'
                simp only [List.all_eq_true, decide_eq_true_eq, clauseToRaw, List.mem_map]
                rintro _ ⟨lt, hlt, rfl⟩; exact ⟨lt, hsub lt hlt, rfl⟩
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hvs
            rcases hL : prev[iL]? with _ | cL
            · rw [hL] at hvs; cases hvs
            · rcases hR : prev[iR]? with _ | cR
              · rw [hL, hR] at hvs; cases hvs
              · rw [hL, hR] at hvs
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hvs
                have hLR : listGet? (prev.map clauseToRaw) iL = some (clauseToRaw cL) := by
                  rw [listGet?_eq_getElem?, List.getElem?_map, hL]; rfl
                have hRR : listGet? (prev.map clauseToRaw) iR = some (clauseToRaw cR) := by
                  rw [listGet?_eq_getElem?, List.getElem?_map, hR]; rfl
                dsimp only [stepToRawDAGStep, evalDAGStepRaw, DAGResStep.clause]
                simp only [hwf_cl c, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true v.isLt, hLR, hRR]
                split_ifs with hres'
                · rw [List.map_append, List.map_singleton]
                · exfalso; apply hres'
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
                    clauseToRaw, List.mem_map]
                  refine ⟨⟨⟨⟨⟨v, true⟩, hvs.1.1.1, rfl⟩, ⟨⟨v, false⟩, hvs.1.1.2, rfl⟩⟩, ?_⟩, ?_⟩
                  · rintro _ ⟨lt, hlt, rfl⟩
                    rcases hvs.1.2 lt hlt with rfl | hinc
                    · left; rfl
                    · right; exact ⟨lt, hinc, rfl⟩
                  · rintro _ ⟨lt, hlt, rfl⟩
                    rcases hvs.2 lt hlt with rfl | hinc
                    · left; rfl
                    · right; exact ⟨lt, hinc, rfl⟩
      simp only [List.map_cons, List.foldl_cons, hstep]
      have hrec := ih (prev ++ [s.clause]) hval.2
      simp only [List.append_assoc, List.singleton_append] at hrec
      exact hrec

/-- **Completeness of `checkDAGResProof`:**
Every `DAGResProof cnf` (`0 < n`) compiles to a proof word accepted by `checkDAGResProof`. -/
theorem checkDAGResProof_complete {n : Nat} (hn : 0 < n) {cnf : CNF n} (π : DAGResProof cnf) :
    checkDAGResProof (encodeFormula cnf.toFormula)
      (encodeDAGProofWord n (cnfToRaw cnf) (π.steps.map stepToRawDAGStep)) = true := by
  dsimp only [checkDAGResProof]
  rw [decodeDAGProofWord_encodeDAGProofWord n (cnfToRaw cnf) (π.steps.map stepToRawDAGStep)
    (fun _ h => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      cases s <;> dsimp only [stepToRawDAGStep]
      · exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => (by cases h), fun h => (by omega)⟩
      · exact ⟨fun h => (by cases h), fun _ => ⟨rfl, rfl⟩, fun h => (by omega)⟩
      · exact ⟨fun h => (by cases h), fun h => (by cases h), fun _ => rfl⟩)]
  simp only [checkDAGResRaw, checkDAGStepsRaw, Bool.and_eq_true, decide_eq_true_eq,
    cnfToRaw_wf cnf, encodeRawCNF_cnfToRaw cnf, true_and, and_true]
  refine ⟨hn, ?_⟩
  have hfold := dagStepsValid_toRaw hn cnf π.steps [] π.valid
  simp only [List.map_nil, List.nil_append] at hfold
  rw [hfold]
  refine ⟨rfl, ?_⟩
  have hne_map : (π.steps.map DAGResStep.clause).map clauseToRaw ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [List.length_map, List.length_map, List.length_nil] at hlen
    exact π.nonempty (List.eq_nil_of_length_eq_zero hlen)
  rw [List.head?_reverse, List.getLast?_eq_some_getLast hne_map]
  congr 1
  rw [List.getLast_map, List.getLast_map, π.last_nil]
  rfl

private theorem primrec_list_all_local {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun x => (f x).all (fun y => p (x, y))) := by
  have hstep : Primrec (fun st : α × (Bool × β) => st.2.1 && p (st.1, st.2.2)) :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (hp.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (Primrec.const false)).of_eq fun ⟨_, ⟨acc, _⟩⟩ => by cases acc <;> rfl
  have hfold : Primrec (fun x => (f x).foldl (fun acc y => acc && p (x, y)) true) :=
    Primrec.list_foldl hf (Primrec.const true) hstep.to₂
  refine hfold.of_eq fun x => ?_
  suffices h : ∀ (l : List β) (b : Bool),
      l.foldl (fun acc y => acc && p (x, y)) b = (b && l.all (fun y => p (x, y))) from
    (h (f x) true).trans (Bool.true_and _)
  intro l
  induction l with
  | nil => intro b; cases b <;> rfl
  | cons y ys ih => intro b; simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

private theorem primrec_list_mem_local {α β : Type} [Primcodable α] [Primcodable β]
    [DecidableEq β] {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => decide (f x ∈ g x)) := by
  have hstep : Primrec (fun st : α × (Bool × β) => st.2.1 || decide (st.2.2 = f st.1)) :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const true)
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (hf.comp Primrec.fst)).decide)).of_eq
      fun ⟨_, ⟨acc, _⟩⟩ => by cases acc <;> rfl
  have hfold : Primrec (fun x => (g x).foldl (fun acc y => acc || decide (y = f x)) false) :=
    Primrec.list_foldl hg (Primrec.const false) hstep.to₂
  refine hfold.of_eq fun x => ?_
  suffices h : ∀ (l : List β) (b : Bool),
      l.foldl (fun acc y => acc || decide (y = f x)) b = (b || decide (f x ∈ l)) from
    (h (g x) false).trans (Bool.false_or _)
  intro l
  induction l with
  | nil => intro b; cases b <;> rfl
  | cons y ys ih =>
      intro b; simp only [List.foldl_cons, ih, List.mem_cons]
      cases hdec : decide (y = f x)
      · have hne : f x ≠ y := fun h => Bool.false_ne_true (hdec ▸ decide_eq_true h.symm)
        cases b <;> simp only [hne, false_or, true_or, decide_false, Bool.false_or, Bool.true_or]
      · have heq : y = f x := of_decide_eq_true hdec
        cases b <;> simp only [heq, or_true, true_or, decide_true, Bool.false_or, Bool.true_or]

private theorem primrec_mem_rawLit {α : Type} [Primcodable α] {f : α → RawLit} {g : α → RawClause}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => decide (f x ∈ g x)) :=
  (primrec_list_mem_local hf hg).of_eq fun _ => decide_eq_decide.mpr Iff.rfl

private theorem primrec_mem_rawClause {α : Type} [Primcodable α] {f : α → RawClause} {g : α → RawCNF}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => decide (f x ∈ g x)) :=
  (primrec_list_mem_local hf hg).of_eq fun _ => decide_eq_decide.mpr Iff.rfl

private theorem primrec_bool_and {α : Type} [Primcodable α] {p q : α → Bool}
    (hp : Primrec p) (hq : Primrec q) : Primrec (fun x => p x && q x) :=
  (Primrec.cond hp hq (Primrec.const false)).of_eq fun x => by cases p x <;> rfl

private theorem primrec_bool_or {α : Type} [Primcodable α] {p q : α → Bool}
    (hp : Primrec p) (hq : Primrec q) : Primrec (fun x => p x || q x) :=
  (Primrec.cond hp (Primrec.const true) hq).of_eq fun x => by cases p x <;> rfl

private theorem primrec_bool_not {α : Type} [Primcodable α] {p : α → Bool}
    (hp : Primrec p) : Primrec (fun x => !p x) :=
  (Primrec.cond hp (Primrec.const false) (Primrec.const true)).of_eq fun x => by cases p x <;> rfl

private theorem rawClause_wf_primrec :
    Primrec (fun q : Nat × RawClause => q.2.all (fun l => decide (l.1 < q.1))) :=
  primrec_list_all_local Primrec.snd
    ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).decide)

private theorem rawClause_sub_primrec :
    Primrec (fun q : RawClause × RawClause => q.1.all (fun l => decide (l ∈ q.2))) :=
  primrec_list_all_local Primrec.fst (primrec_mem_rawLit Primrec.snd (Primrec.snd.comp Primrec.fst))

private theorem rawClause_subExcept_primrec :
    Primrec (fun q : (Nat × Bool) × (RawClause × RawClause) =>
      q.2.1.all (fun l => decide (l = q.1) || decide (l ∈ q.2.2))) :=
  primrec_list_all_local (Primrec.fst.comp Primrec.snd)
    (primrec_bool_or
      ((Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide)
      (primrec_mem_rawLit Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))

private theorem rawResCond_primrec :
    Primrec (fun q : (Nat × RawClause) × (RawClause × RawClause) =>
      decide ((q.1.1, true) ∈ q.2.1) && decide ((q.1.1, false) ∈ q.2.2) &&
        q.2.1.all (fun l => decide (l = (q.1.1, true)) || decide (l ∈ q.1.2)) &&
        q.2.2.all (fun l => decide (l = (q.1.1, false)) || decide (l ∈ q.1.2))) := by
  let Q := (Nat × RawClause) × (RawClause × RawClause)
  have qa0 : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have qc : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have qcL : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have qcR : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
  have hT := primrec_mem_rawLit (qa0.pair (Primrec.const true)) qcL
  have hF := primrec_mem_rawLit (qa0.pair (Primrec.const false)) qcR
  have hSL := rawClause_subExcept_primrec.comp ((qa0.pair (Primrec.const true)).pair (qcL.pair qc))
  have hSR := rawClause_subExcept_primrec.comp ((qa0.pair (Primrec.const false)).pair (qcR.pair qc))
  exact primrec_bool_and (primrec_bool_and (primrec_bool_and hT hF) hSL) hSR

private theorem list_reverse_foldl_prepend {α β : Type} (f : α → List β)
    (init : List β) (xs : List α) :
    xs.reverse.foldl (fun acc x => f x ++ acc) init = xs.foldr (fun x acc => f x ++ acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldr_cons, ih]

private theorem encodeRawCNF_primrec2 : Primrec₂ encodeRawCNF := by
  have hEncodeLit : Primrec encodeRawLit :=
    (Primrec.cond Primrec.snd
      (Primrec.list_append.comp (Primrec.const [true, true, true]) (unary_primrec.comp Primrec.fst))
      (Primrec.list_append.comp (Primrec.const [false, true, true, true, true]) (unary_primrec.comp Primrec.fst))).of_eq
      fun ⟨_, b⟩ => by cases b <;> rfl
  have hEncodeClause : Primrec encodeRawClause := by
    have hstep : Primrec (fun p : List Bool × RawLit =>
        [false, true, true, false, false, true] ++ encodeRawLit p.2 ++ [false, true] ++ p.1) :=
      Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp (Primrec.const [false, true, true, false, false, true])
            (hEncodeLit.comp Primrec.snd))
          (Primrec.const [false, true]))
        Primrec.fst
    refine (Primrec.list_foldl Primrec.list_reverse (Primrec.const [false, false])
      (hstep.comp Primrec.snd).to₂).of_eq fun c => ?_
    rw [list_reverse_foldl_prepend (fun l => [false, true, true, false, false, true] ++ encodeRawLit l ++ [false, true])]
    induction c with
    | nil => rfl
    | cons l ls ih => simp only [encodeRawClause, List.foldr_cons, ih]
  have hstep : Primrec (fun p : List Bool × RawClause => [true, false] ++ encodeRawClause p.2 ++ p.1) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const [true, false]) (hEncodeClause.comp Primrec.snd))
      Primrec.fst
  have hbody : Primrec encodeRawCNFBody := by
    refine (Primrec.list_foldl Primrec.list_reverse (Primrec.const [false, true, false, false])
      (hstep.comp Primrec.snd).to₂).of_eq fun cnf => ?_
    rw [list_reverse_foldl_prepend (fun c => [true, false] ++ encodeRawClause c)]
    induction cnf with
    | nil => rfl
    | cons c cs ih => simp only [encodeRawCNFBody, List.foldr_cons, ih]
  exact (Primrec.list_append.comp (unary_primrec.comp Primrec.fst) (hbody.comp Primrec.snd)).to₂

private theorem listGet?_rawClause_primrec2 : Primrec₂ (listGet? (α := RawClause)) :=
  (Primrec.list_head?.comp (Primrec.list_drop.comp Primrec.snd Primrec.fst)).to₂.of_eq fun _ _ => rfl

private theorem evalDAGStepRaw_primrec :
    Primrec (fun p : (Nat × RawCNF) × ((List RawClause × Bool) × RawDAGStep) =>
      evalDAGStepRaw p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := (Nat × RawCNF) × ((List RawClause × Bool) × RawDAGStep)
  have pn : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have pcnf : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have pprev : Primrec (fun p : P => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have pok : Primrec (fun p : P => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have ptag : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pa0 : Primrec (fun p : P => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have pa1 : Primrec (fun p : P => p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have pa2 : Primrec (fun p : P => p.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have pc : Primrec (fun p : P => p.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hfail : Primrec (fun _ : P => (([] : List RawClause), false)) := Primrec.const ([], false)
  have hpush : Primrec (fun p : P => (p.2.1.1 ++ [p.2.2.2.2.2.2], true)) :=
    (Primrec.list_append.comp pprev (Primrec.list_cons.comp pc (Primrec.const []))).pair (Primrec.const true)
  have hwfC : Primrec (fun p : P => p.2.2.2.2.2.2.all (fun l => decide (l.1 < p.1.1))) :=
    rawClause_wf_primrec.comp (pn.pair pc)
  have hbr0 : Primrec (fun p : P =>
      if decide (p.2.2.2.2.2.2 ∈ p.1.2) then (p.2.1.1 ++ [p.2.2.2.2.2.2], true) else ([], false)) :=
    (Primrec.cond (primrec_mem_rawClause pc pcnf) hpush hfail).of_eq fun p => by
      cases h : decide (p.2.2.2.2.2.2 ∈ p.1.2) <;>
        simp only [h, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
  have hsub01 : Primrec (fun q : P × RawClause => q.2.all (fun l => decide (l ∈ q.1.2.2.2.2.2.2))) :=
    rawClause_sub_primrec.comp (Primrec.snd.pair (pc.comp Primrec.fst))
  have hbr1 : Primrec (fun p : P =>
      match listGet? p.2.1.1 p.2.2.2.1 with
      | none => ([], false)
      | some c0 => if c0.all (fun l => decide (l ∈ p.2.2.2.2.2.2)) then (p.2.1.1 ++ [p.2.2.2.2.2.2], true) else ([], false)) :=
    (Primrec.option_casesOn (listGet?_rawClause_primrec2.comp pprev pa0) hfail
      (Primrec.cond hsub01 (hpush.comp Primrec.fst) (hfail.comp Primrec.fst)).to₂).of_eq fun p => by
      cases listGet? p.2.1.1 p.2.2.2.1 with
      | none => rfl
      | some c0 => dsimp only; cases c0.all (fun l => decide (l ∈ p.2.2.2.2.2.2)) <;> rfl
  have hresInner : Primrec (fun q : (P × RawClause) × RawClause =>
      let p := q.1.1; let cL := q.1.2; let cR := q.2
      let a0 := p.2.2.2.1; let c := p.2.2.2.2.2.2
      if decide ((a0, true) ∈ cL) && decide ((a0, false) ∈ cR) &&
          cL.all (fun l => decide (l = (a0, true)) || decide (l ∈ c)) &&
          cR.all (fun l => decide (l = (a0, false)) || decide (l ∈ c))
      then (p.2.1.1 ++ [c], true) else ([], false)) := by
    let Q := (P × RawClause) × RawClause
    have qp : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
    have qcL : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
    have qcR : Primrec (fun q : Q => q.2) := Primrec.snd
    have hcond := rawResCond_primrec.comp (((pa0.comp qp).pair (pc.comp qp)).pair (qcL.pair qcR))
    exact (Primrec.cond hcond (hpush.comp qp) (hfail.comp qp)).of_eq fun ⟨⟨p, cL⟩, cR⟩ => by
      dsimp only
      cases hcondv : (decide ((p.2.2.2.1, true) ∈ cL) && decide ((p.2.2.2.1, false) ∈ cR) &&
          cL.all (fun l => decide (l = (p.2.2.2.1, true)) || decide (l ∈ p.2.2.2.2.2.2)) &&
          cR.all (fun l => decide (l = (p.2.2.2.1, false)) || decide (l ∈ p.2.2.2.2.2.2))) <;>
        simp only [hcondv, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
  have hbr2 : Primrec (fun p : P =>
      if decide (p.2.2.2.1 < p.1.1) then
        match listGet? p.2.1.1 p.2.2.2.2.1, listGet? p.2.1.1 p.2.2.2.2.2.1 with
        | some cL, some cR =>
            if decide ((p.2.2.2.1, true) ∈ cL) && decide ((p.2.2.2.1, false) ∈ cR) &&
                cL.all (fun l => decide (l = (p.2.2.2.1, true)) || decide (l ∈ p.2.2.2.2.2.2)) &&
                cR.all (fun l => decide (l = (p.2.2.2.1, false)) || decide (l ∈ p.2.2.2.2.2.2))
            then (p.2.1.1 ++ [p.2.2.2.2.2.2], true) else ([], false)
        | _, _ => ([], false)
      else ([], false)) :=
    (Primrec.cond ((Primrec.nat_lt.comp pa0 pn).decide)
      (Primrec.option_casesOn (listGet?_rawClause_primrec2.comp pprev pa1) hfail
        (Primrec.option_casesOn (listGet?_rawClause_primrec2.comp (pprev.comp Primrec.fst) (pa2.comp Primrec.fst))
          (hfail.comp Primrec.fst) hresInner.to₂).to₂)
      hfail).of_eq fun p => by
      cases decide (p.2.2.2.1 < p.1.1) with
      | false => rfl
      | true => cases listGet? p.2.1.1 p.2.2.2.2.1 with
          | none => rfl
          | some _ => dsimp only; cases listGet? p.2.1.1 p.2.2.2.2.2.1 <;> rfl
  have heq0 := (Primrec.eq.comp ptag (Primrec.const 0)).decide
  have heq1 := (Primrec.eq.comp ptag (Primrec.const 1)).decide
  exact (Primrec.cond (primrec_bool_not pok) hfail
    (Primrec.cond (primrec_bool_not hwfC) hfail
      (Primrec.cond heq0 hbr0 (Primrec.cond heq1 hbr1 hbr2)))).of_eq fun p => by
    rcases p with ⟨⟨n, cnf⟩, ⟨⟨prev, ok⟩, ⟨tag, a0, a1, a2, c⟩⟩⟩
    cases ok
    · rfl
    · simp only [evalDAGStepRaw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      cases hc : c.all (fun l => decide (l.1 < n))
      · simp only [hc, Bool.cond_true, Bool.not_false, ↓reduceIte]
      · simp only [hc, Bool.not_true, ↓reduceIte, Bool.cond_false]
        rcases tag with _ | _ | k <;> rfl

private theorem dagDecStep_primrec : Primrec₂ dagDecStep := by
  let P := DAGDecSt × Nat
  have pph : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have pn : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pcur : Primrec (fun p : P => p.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have pcnfR : Primrec (fun p : P => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have pstR : Primrec (fun p : P => p.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have pa0 : Primrec (fun p : P => p.1.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
  have pa1 : Primrec (fun p : P => p.1.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))
  have pt : Primrec (fun p : P => p.2) := Primrec.snd
  let mkSt {cph cn ccur ccnfR cstR ca0 ca1 ca2}
      (hph : Primrec (cph : P → Nat)) (hn : Primrec (cn : P → Nat)) (hcur : Primrec (ccur : P → RawClause))
      (hcnfR : Primrec (ccnfR : P → RawCNF)) (hstR : Primrec (cstR : P → List RawDAGStep))
      (ha0 : Primrec (ca0 : P → Nat)) (ha1 : Primrec (ca1 : P → Nat)) (ha2 : Primrec (ca2 : P → Nat)) :=
    hph.pair (hn.pair (hcur.pair (hcnfR.pair (hstR.pair (ha0.pair (ha1.pair ha2))))))
  let peq {f : P → Nat} (k : Nat) (hf : Primrec f) := (Primrec.eq.comp hf (Primrec.const k)).decide
  have z : Primrec (fun _ : P => 0) := Primrec.const 0
  have nilC : Primrec (fun _ : P => ([] : RawClause)) := Primrec.const []
  have pcurRev := Primrec.list_reverse.comp pcur
  have ptm2 := Primrec.nat_sub.comp pt (Primrec.const 2)
  have plit2 := (Primrec.nat_div.comp ptm2 (Primrec.const 2)).pair (peq 1 (Primrec.nat_mod.comp ptm2 (Primrec.const 2)))
  have ptm3 := Primrec.nat_sub.comp pt (Primrec.const 3)
  have plit3 := (Primrec.nat_div.comp ptm3 (Primrec.const 2)).pair (peq 1 (Primrec.nat_mod.comp ptm3 (Primrec.const 2)))
  have br1 := Primrec.cond (peq 0 pt) (mkSt (Primrec.const 2) pn nilC pcnfR pstR z z z)
    (Primrec.cond (peq 1 pt) (mkSt (Primrec.const 1) pn nilC (Primrec.list_cons.comp pcurRev pcnfR) pstR z z z)
      (mkSt (Primrec.const 1) pn (Primrec.list_cons.comp plit2 pcur) pcnfR pstR z z z))
  have mkStep0 : Primrec (fun p : P => ((0, 0, 0, 0, p.1.2.2.1.reverse) : RawDAGStep)) :=
    z.pair (z.pair (z.pair (z.pair pcurRev)))
  have mkStep1 : Primrec (fun p : P => ((1, p.2, 0, 0, p.1.2.2.1.reverse) : RawDAGStep)) :=
    (Primrec.const 1).pair (pt.pair (z.pair (z.pair pcurRev)))
  have mkStep2 : Primrec (fun p : P => ((2, p.1.2.2.2.2.2.1, p.1.2.2.2.2.2.2.1, p.2, p.1.2.2.1.reverse) : RawDAGStep)) :=
    (Primrec.const 2).pair (pa0.pair (pa1.pair (pt.pair pcurRev)))
  have br2 := Primrec.cond (peq 0 pt) (mkSt (Primrec.const 2) pn nilC pcnfR (Primrec.list_cons.comp mkStep0 pstR) z z z)
    (Primrec.cond (peq 1 pt) (mkSt (Primrec.const 3) pn pcur pcnfR pstR z z z)
      (Primrec.cond (peq 2 pt) (mkSt (Primrec.const 4) pn pcur pcnfR pstR z z z)
        (mkSt (Primrec.const 2) pn (Primrec.list_cons.comp plit3 pcur) pcnfR pstR z z z)))
  have br3 := mkSt (Primrec.const 2) pn nilC pcnfR (Primrec.list_cons.comp mkStep1 pstR) z z z
  have br4 := mkSt (Primrec.const 5) pn pcur pcnfR pstR pt z z
  have br5 := mkSt (Primrec.const 6) pn pcur pcnfR pstR pa0 pt z
  have br6 := mkSt (Primrec.const 2) pn nilC pcnfR (Primrec.list_cons.comp mkStep2 pstR) z z z
  have hstep : Primrec (fun p : DAGDecSt × Nat => dagDecStep p.1 p.2) :=
    (Primrec.cond (peq 0 pph) (mkSt (Primrec.const 1) pt pcur pcnfR pstR z z z)
      (Primrec.cond (peq 1 pph) br1
        (Primrec.cond (peq 2 pph) br2
          (Primrec.cond (peq 3 pph) br3
            (Primrec.cond (peq 4 pph) br4
              (Primrec.cond (peq 5 pph) br5 br6)))))).of_eq fun ⟨⟨ph, n, cur, cnfR, stR, a0, a1, a2⟩, t⟩ => by
      dsimp only [dagDecStep]
      rcases ph with _ | _ | _ | _ | _ | _ | _ <;>
        first | rfl | (rcases t with _ | _ | _ | k <;> rfl)
  exact hstep.to₂

/-- Binary primitive-recursiveness of the concrete general DAG Resolution verifier `checkDAGResProof`. -/
theorem checkDAGResProof_primrec : Primrec₂ checkDAGResProof := by
  have hcheckSteps : Primrec (fun a : Nat × (RawCNF × List RawDAGStep) =>
      checkDAGStepsRaw a.1 a.2.1 a.2.2) := by
    have hfold := Primrec.list_foldl (Primrec.snd.comp Primrec.snd) (Primrec.const ([], true))
      (evalDAGStepRaw_primrec.comp (((Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).comp Primrec.fst).pair Primrec.snd)).to₂
    exact (primrec_bool_and (Primrec.snd.comp hfold)
      ((Primrec.eq.comp (Primrec.list_head?.comp (Primrec.list_reverse.comp (Primrec.fst.comp hfold)))
        (Primrec.const (some ([] : RawClause)))).decide)).of_eq fun _ => rfl
  have hcheckRaw : Primrec (fun a : List Bool × ((Nat × RawCNF) × List RawDAGStep) =>
      checkDAGResRaw a.1 a.2.1.1 a.2.1.2 a.2.2) := by
    let A := List Bool × ((Nat × RawCNF) × List RawDAGStep)
    have pn : Primrec (fun a : A => a.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have pcnf : Primrec (fun a : A => a.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hwfAll := primrec_list_all_local pcnf (rawClause_wf_primrec.comp ((pn.comp Primrec.fst).pair Primrec.snd))
    have heqX := (Primrec.eq.comp (encodeRawCNF_primrec2.comp pn pcnf) (Primrec.fst : Primrec (fun a : A => a.1))).decide
    exact (primrec_bool_and (primrec_bool_and (primrec_bool_and ((Primrec.nat_lt.comp (Primrec.const 0) pn).decide) hwfAll) heqX)
      (hcheckSteps.comp (pn.pair (pcnf.pair (Primrec.snd.comp Primrec.snd))))).of_eq fun _ => rfl
  have hdecUnary : Primrec decodeUnaryTokens := by
    have hstep : Primrec (fun p : (Nat × List Nat) × Bool => unaryTokStep p.1 p.2) :=
      (Primrec.cond Primrec.snd
        ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)).pair (Primrec.snd.comp Primrec.fst))
        ((Primrec.const 0).pair (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))).of_eq
        fun ⟨⟨_, _⟩, b⟩ => by cases b <;> rfl
    exact Primrec.list_reverse.comp (Primrec.snd.comp
      (Primrec.list_foldl Primrec.id (Primrec.const (0, [])) (hstep.comp Primrec.snd).to₂))
  have hdec : Primrec decodeDAGProofWord := by
    have hfold := Primrec.list_foldl hdecUnary (Primrec.const (0, 0, [], [], [], 0, 0, 0))
      (dagDecStep_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    exact ((Primrec.fst.comp (Primrec.snd.comp hfold)).pair
        (Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hfold)))))).pair
      (Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hfold))))))
  exact (hcheckRaw.comp (Primrec.fst.pair (hdec.comp Primrec.snd))).to₂

private theorem gridTseitin_encode_length_le (m : Nat) (hm : 2 ≤ m) :
    (encodeFormula (gridTseitinCNF m hm).toFormula).length ≤ 100000 * m ^ 8 := by
  have h1m : 1 ≤ m := by omega
  have hm4 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m h1m
  have hlen_body : ∀ {k : Nat} (c : Clause k),
      (∀ lt ∈ c, lt.var.val ≤ 4 * m ^ 4) → (encodeBody c.toFormula).length ≤ (8 * m ^ 4 + 16) * c.length + 2 := by
    intro k c hc
    induction c with
    | nil =>
        have h0 : (encodeBody (Clause.toFormula ([] : Clause k))).length = 2 := rfl
        rw [h0]; exact Nat.le_add_left _ _
    | cons lt lts ih =>
        rcases lt with ⟨v, s⟩
        have hlt : v.val ≤ 4 * m ^ 4 := hc ⟨v, s⟩ List.mem_cons_self
        have hlts := ih (fun l hl => hc l (List.mem_cons_of_mem _ hl))
        have hlt_len : (encodeBody (Lit.mk v s).toFormula).length ≤ 2 * (4 * m ^ 4 + 1) + 4 := by
          cases s <;>
            simp only [Lit.toFormula, encodeBody, List.length_append, List.length_cons,
              List.length_nil, unary_length] <;> omega
        simp only [Clause.toFormula, orFormula, encodeBody, List.length_append,
          List.length_cons, List.length_nil, Nat.mul_add, Nat.mul_one]
        omega
  have hcnf_len : ∀ {k : Nat} (cnf : CNF k),
      (∀ c ∈ cnf, c.length ≤ 8 ∧ ∀ lt ∈ c, lt.var.val ≤ 4 * m ^ 4) →
      (encodeBody cnf.toFormula).length ≤ (80 * m ^ 4 + 140) * cnf.length + 4 := by
    intro k cnf hcnf
    induction cnf with
    | nil =>
        have h0 : (encodeBody (CNF.toFormula ([] : CNF k))).length = 4 := rfl
        rw [h0]; exact Nat.le_add_left _ _
    | cons c cs ih =>
        have hc := hcnf c List.mem_cons_self
        have hcs := ih (fun c' hc' => hcnf c' (List.mem_cons_of_mem _ hc'))
        have hb := hlen_body c hc.2
        have hcb : (encodeBody c.toFormula).length ≤ 80 * m ^ 4 + 130 := by
          have : (8 * m ^ 4 + 16) * c.length ≤ (8 * m ^ 4 + 16) * 8 := Nat.mul_le_mul_left _ hc.1
          omega
        simp only [CNF.toFormula, encodeBody, List.length_append, List.length_cons, List.length_nil,
          Nat.mul_add, Nat.mul_one]
        omega
  have hp_len : ∀ {k : Nat} (vs : List (Fin k)) (t : Bool),
      (parityClausesAux vs t).length ≤ 2 ^ vs.length := by
    intro k vs
    induction vs with
    | nil =>
        intro t
        cases t
        · have h0 : (parityClausesAux ([] : List (Fin k)) false).length = 0 := rfl
          rw [h0]; exact Nat.zero_le _
        · have h1 : (parityClausesAux ([] : List (Fin k)) true).length = 1 := rfl
          rw [h1]; exact Nat.le_refl _
    | cons v vs ih =>
        intro t
        simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
        have h1 := ih (!t); have h2 := ih t
        omega
  have hflat : (gridTseitinCNF m hm).length ≤ 256 * m ^ 4 := by
    dsimp only [gridTseitinCNF, tseitinCNF]
    have hsum : ∀ (vs : List (Fin (grid4Graph m hm).numV)),
        (vs.flatMap fun v => parityClausesAux (incEdges (grid4Graph m hm) v) (grid4OddCharge m hm v)).length ≤
          256 * vs.length := by
      intro vs
      induction vs with
      | nil => exact Nat.zero_le _
      | cons v vs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
          have h1 := hp_len (incEdges (grid4Graph m hm) v) (grid4OddCharge m hm v)
          have h2 : 2 ^ (incEdges (grid4Graph m hm) v).length ≤ 2 ^ 8 :=
            Nat.pow_le_pow_right Nat.two_pos (grid4_maxDeg_le_8 m hm v)
          clear * - ih h1 h2; omega
    have hfin := hsum (List.finRange (grid4Graph m hm).numV)
    rw [List.length_finRange] at hfin
    exact hfin
  have hnumE := grid4Graph_numE_le m hm
  have hclauses : ∀ c ∈ gridTseitinCNF m hm, c.length ≤ 8 ∧ ∀ lt ∈ c, lt.var.val ≤ 4 * m ^ 4 := by
    intro c hc
    dsimp only [gridTseitinCNF, tseitinCNF] at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨v, _, hcv⟩ := hc
    have h1 := Nat.le_trans (parityClausesAux_len_le _ _ c hcv) (grid4_maxDeg_le_8 m hm v)
    refine ⟨h1, fun lt _ => ?_⟩
    have hlt := lt.var.isLt
    clear * - hlt hnumE; omega
  have hb := hcnf_len (gridTseitinCNF m hm) hclauses
  have hhead : (encodeFormula (gridTseitinCNF m hm).toFormula).length =
      (grid4Graph m hm).numE + 1 + (encodeBody (gridTseitinCNF m hm).toFormula).length := by
    simp only [encodeFormula, List.length_append, unary_length]
  have hprod : (80 * m ^ 4 + 140) * (gridTseitinCNF m hm).length ≤ (80 * m ^ 4 + 140) * (256 * m ^ 4) :=
    Nat.mul_le_mul_left _ hflat
  have hexp_m8 : (80 * m ^ 4 + 140) * (256 * m ^ 4) ≤ 60000 * m ^ 8 := by
    have hm8 : m ^ 8 = m ^ 4 * m ^ 4 := by rw [← Nat.pow_add]
    have h140 : 140 ≤ 140 * m ^ 4 := Nat.le_mul_of_pos_right 140 hm4
    have hle1 : 80 * m ^ 4 + 140 ≤ 220 * m ^ 4 := by clear * - h140; omega
    have hle2 := Nat.mul_le_mul_right (256 * m ^ 4) hle1
    have h512 : (220 * m ^ 4) * (256 * m ^ 4) = 56320 * m ^ 8 := by
      have hs : (220 * m ^ 4) * (256 * m ^ 4) = (220 * 256) * (m ^ 4 * m ^ 4) :=
        Nat.mul_mul_mul_comm 220 (m ^ 4) 256 (m ^ 4)
      rw [hs, ← hm8]
    clear * - hle2 h512; omega
  have hm8_pos : 1 ≤ m ^ 8 := Nat.one_le_pow 8 m h1m
  have hm8 : m ^ 4 ≤ m ^ 8 := Nat.pow_le_pow_right h1m (Nat.le_add_left 4 4)
  clear * - hb hhead hprod hexp_m8 hnumE hm8 hm8_pos; omega

private theorem lt_pow2_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 Nat.two_pos
      omega

private theorem sq_le_pow2_four (v : Nat) (hv : 4 ≤ v) : v * v ≤ 2 ^ v := by
  induction v with
  | zero => cases hv
  | succ v ih =>
      by_cases hv4 : 4 ≤ v
      · have ih' := ih hv4
        have h2v : 2 * v + 1 ≤ v * v := by
          have : 4 * v ≤ v * v := Nat.mul_le_mul_right v hv4
          clear * - hv4 this; omega
        rw [Nat.pow_succ]
        have : (v + 1) * (v + 1) = v * v + (2 * v + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; clear * -; omega
        clear * - ih' h2v this; omega
      · have hv4' : v + 1 = 4 := by clear * - hv hv4; omega
        rw [hv4']; exact Nat.le_refl 16

/-- Asymptotic dominance: for every polynomial `(c, k)`, there exists `m ≥ 2` where `2 ^ (m^2 / 4096)` exceeds `c * (|gridTseitinCNF m| + 1)^k`. -/
theorem gridTseitin_poly_beats_pow2 (c k : Nat) :
    ∃ (m : Nat) (hm : 2 ≤ m),
      c * ((encodeFormula (gridTseitinCNF m hm).toFormula).length + 1) ^ k < 2 ^ (m ^ 2 / 4096) := by
  let C₀ := c + 1
  let t := max 4 (C₀ + 65 * k + 2)
  let m := 2 ^ (t + 6)
  have hm_ge64 : 64 ≤ m := Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_left 6 t)
  have hm : 2 ≤ m := Nat.le_trans (Nat.le_add_right 2 62) hm_ge64
  have h1m : 1 ≤ m := Nat.le_trans Nat.one_lt_two.le hm
  have hm8_pos : 1 ≤ m ^ 8 := Nat.one_le_pow 8 m h1m
  have hx_le := gridTseitin_encode_length_le m hm
  have hx1_le : (encodeFormula (gridTseitinCNF m hm).toFormula).length + 1 ≤ 2 ^ 17 * m ^ 8 := by
    have h100k : 100001 ≤ 2 ^ 17 := show 100001 ≤ 131072 from Nat.le_add_right 100001 31071
    have hpow : 100000 * m ^ 8 + 1 ≤ 2 ^ 17 * m ^ 8 := by
      have : 100000 * m ^ 8 + 1 ≤ (100000 + 1) * m ^ 8 := by clear * - hm8_pos; omega
      exact Nat.le_trans this (Nat.mul_le_mul_right _ h100k)
    exact Nat.le_trans (Nat.add_le_add_right hx_le 1) hpow
  have hc_lt : c < 2 ^ C₀ := Nat.lt_of_lt_of_le (Nat.lt_succ_self c)
    (Nat.le_of_lt (lt_pow2_self C₀))
  have hm_eq : m ^ 8 = 2 ^ (8 * (t + 6)) := by
    dsimp only [m]; rw [← Nat.pow_mul, Nat.mul_comm (t + 6) 8]
  have hpow_k : c * ((encodeFormula (gridTseitinCNF m hm).toFormula).length + 1) ^ k <
      2 ^ (C₀ + 17 * k + 8 * k * (t + 6)) := by
    have hk1 : ((encodeFormula (gridTseitinCNF m hm).toFormula).length + 1) ^ k ≤ (2 ^ 17 * m ^ 8) ^ k :=
      Nat.pow_le_pow_left hx1_le k
    have hmul : (2 ^ 17 * m ^ 8) ^ k = 2 ^ (17 * k + 8 * k * (t + 6)) := by
      rw [Nat.mul_pow, hm_eq, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add,
        Nat.mul_assoc 8 (t + 6) k, Nat.mul_comm (t + 6) k, ← Nat.mul_assoc 8 k (t + 6)]
    have hc_mul : c * (2 ^ 17 * m ^ 8) ^ k < 2 ^ C₀ * (2 ^ 17 * m ^ 8) ^ k :=
      Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos Nat.two_pos) hm8_pos))
    have hfin := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c hk1) hc_mul
    rw [hmul, ← Nat.pow_add, ← Nat.add_assoc] at hfin
    exact hfin
  have hdiv : m ^ 2 / 4096 = 2 ^ (2 * t) := by
    have hm2 : m ^ 2 = 2 ^ (2 * t) * 4096 := by
      dsimp only [m]
      rw [← Nat.pow_mul, show (t + 6) * 2 = 2 * t + 12 by clear * -; omega, Nat.pow_add]
    rw [hm2, Nat.mul_div_cancel _ (Nat.zero_lt_succ 4095)]
  have hexp_le : C₀ + 17 * k + 8 * k * (t + 6) ≤ 2 ^ (2 * t) := by
    have h1 : C₀ + 17 * k + 8 * k * (t + 6) = (C₀ + 65 * k) + 8 * k * t := by
      rw [Nat.mul_add]; clear * -; omega
    have h2 : C₀ + 65 * k ≤ t := Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_max_right _ _)
    have h3 : 8 * k ≤ t := by clear * - h2; omega
    have h4 : (C₀ + 65 * k) + 8 * k * t ≤ t + t * t :=
      Nat.add_le_add h2 (Nat.mul_le_mul_right t h3)
    have h5 : t + t * t ≤ (2 * t) * (2 * t) := by
      have ht1 : 1 ≤ t := Nat.le_trans (Nat.le_add_right 1 3) (Nat.le_max_left _ _)
      have hsq : t ≤ t * t := Nat.le_mul_self t
      have h4t : 2 * t * (2 * t) = 4 * (t * t) := Nat.mul_mul_mul_comm 2 t 2 t
      clear * - ht1 hsq h4t; omega
    have hsq2 : (2 * t) * (2 * t) ≤ 2 ^ (2 * t) :=
      sq_le_pow2_four (2 * t) (Nat.le_trans (Nat.le_add_right 4 4) (Nat.mul_le_mul_left 2 (Nat.le_max_left 4 _)))
    clear * - h1 h4 h5 hsq2; omega
  refine ⟨m, hm, Nat.lt_of_lt_of_le hpow_k ?_⟩
  rw [hdiv]
  exact Nat.pow_le_pow_right Nat.two_pos hexp_le

/-- **General DAG Resolution Is Not Polynomially Bounded (`100%` `[propext, Quot.sound]`):**
For every polynomial degree bound `(c, k)`, there exists an unsatisfiable grid Tseitin formula `x`
with `unSatWord x = true` such that every proof `pf` accepted by `checkDAGResProof x pf = true`
has super-polynomial length `c * (x.length + 1) ^ k < pf.length`. -/
theorem dagRes_not_polyBounded :
    ∀ c k : Nat, ∃ (m : Nat) (hm : 2 ≤ m) (x : List Bool),
      x = encodeFormula (gridTseitinCNF m hm).toFormula ∧
      OptimalProofSystems.unSatWord x = true ∧
      ∀ pf : List Bool, checkDAGResProof x pf = true → c * (x.length + 1) ^ k < pf.length := by
  intro c k
  obtain ⟨m, hm, hbeat⟩ := gridTseitin_poly_beats_pow2 c k
  refine ⟨m, hm, encodeFormula (gridTseitinCNF m hm).toFormula, rfl,
    (gridTseitin_unsat m hm).2, fun pf hpf => ?_⟩
  obtain ⟨π, hsz⟩ := checkDAGResProof_extract hpf
  have hlb := gridTseitin_dag_resolution_lower_bound m hm π
  omega

/-- **Cook–Reckhow Lower Bound for `DAGRes` Systems (wired to `OptimalProofSystems`):**
Any `CookReckhowSystem S` whose accepted proofs of `gridTseitinCNF m hm` decode into `DAGResProof`s
with polynomial size blowup cannot be `PolyBoundedFor S` (`100%` `[propext, Quot.sound]`). -/
theorem cookReckhow_dagRes_lower_bound (S : OptimalProofSystems.CookReckhowSystem)
    (hsim : ∃ c₀ k₀ : Nat, ∀ (m : Nat) (hm : 2 ≤ m) (pf : List Bool),
      S.accepts (encodeFormula (gridTseitinCNF m hm).toFormula) pf = true →
      ∃ π : DAGResProof (gridTseitinCNF m hm), π.size ≤ c₀ * (pf.length + 1) ^ k₀) :
    ¬ OptimalProofSystems.PolyBoundedFor S := by
  rintro ⟨cp, kp, hpb⟩
  obtain ⟨c₀, k₀, hdec⟩ := hsim
  let C := c₀ * (cp + 1) ^ k₀
  let K := kp * k₀
  obtain ⟨m, hm, hbeat⟩ := gridTseitin_poly_beats_pow2 C K
  let x := encodeFormula (gridTseitinCNF m hm).toFormula
  obtain ⟨pf, hpf_len, hacc⟩ := hpb x (gridTseitin_unsat m hm).2
  obtain ⟨π, hπ_sz⟩ := hdec m hm pf hacc
  have hlb := gridTseitin_dag_resolution_lower_bound m hm π
  have hx1 : 1 ≤ (x.length + 1) ^ kp := Nat.one_le_pow kp _ (by omega)
  have hpf1 : pf.length + 1 ≤ (cp + 1) * (x.length + 1) ^ kp := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpow : (pf.length + 1) ^ k₀ ≤ ((cp + 1) * (x.length + 1) ^ kp) ^ k₀ :=
    Nat.pow_le_pow_left hpf1 k₀
  have hmul : c₀ * (pf.length + 1) ^ k₀ ≤ C * (x.length + 1) ^ K := by
    have heq : ((cp + 1) * (x.length + 1) ^ kp) ^ k₀ = (cp + 1) ^ k₀ * (x.length + 1) ^ (kp * k₀) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have hm1 := Nat.mul_le_mul_left c₀ hpow
    rw [heq, ← Nat.mul_assoc] at hm1
    exact hm1
  have htot := Nat.le_trans hlb (Nat.le_trans hπ_sz hmul)
  exact absurd (Nat.lt_of_le_of_lt htot hbeat) (Nat.lt_irrefl _)

/-! ## Section 4: Tseitin Parity / `Frege` Linear Refutation & `KPT` Unbounded-Alternation Synthesis -/

/-- Linear `𝔽₂` parity constraint `∑_{v ∈ vars} x_v = rhs (mod 2)`. -/
structure XorConstraint (n : Nat) where
  vars : List (Fin n)
  rhs : Bool
  deriving DecidableEq, Repr

/-- Evaluate an `𝔽₂` linear parity constraint `XorConstraint` under Boolean assignment `a`. -/
def XorConstraint.eval {n : Nat} (eq : XorConstraint n) (a : Assignment n) : Bool :=
  xorList a eq.vars == eq.rhs

/-- Cancel duplicate variables mod 2 so every intermediate constraint has length `≤ n`. -/
def parityCancel (n : Nat) (xs : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v => (countEq xs v) % 2 == 1

private theorem count_parityCancel_mod2 {n : Nat} (xs : List (Fin n)) (v : Fin n) :
    countEq (parityCancel n xs) v % 2 = countEq xs v % 2 := by
  dsimp only [parityCancel]
  rw [countEq_filter_nodup (List.finRange n) (List.nodup_finRange n)]
  have hmem : memBool v (List.finRange n) = true := memBool_eq_true.mpr (List.mem_finRange v)
  rw [hmem]
  rcases h : countEq xs v % 2 with _ | _ | k
  · have hf : ¬(true = true ∧ (0 == 1) = true) := fun hn => by cases hn.2
    rw [ite_false_val hf]
  · have hc : true = true ∧ (0 + 1 == 1) = true := ⟨rfl, rfl⟩
    rw [ite_true_val hc]
  · have hlt := Nat.mod_lt (countEq xs v) (by decide : 0 < 2)
    omega

private theorem parityCancel_nil_of_even {n : Nat} (xs : List (Fin n))
    (heven : ∀ v : Fin n, countEq xs v % 2 = 0) :
    parityCancel n xs = [] := by
  apply list_eq_nil_iff_forall_not_mem.mpr
  intro v hv
  dsimp only [parityCancel] at hv
  rw [List.mem_filter] at hv
  have h0 := heven v
  have hv2 := hv.2
  rw [h0] at hv2
  cases hv2

private theorem xorList_singleton_filter {α : Type} [DecidableEq α] (a : α → Bool) (x : α)
    (l : List α) (hnd : l.Nodup) :
    xorList (fun v => if decide (v = x) then a v else false) l = if memBool x l = true then a x else false := by
  induction l with
  | nil => dsimp only [xorList, memBool, List.any_nil]; rfl
  | cons y ys ih =>
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [xorList]
      rw [ih hys_nd]
      by_cases hyx : y = x
      · subst hyx
        have hnin : memBool y ys = false := memBool_eq_false.mpr hy_nin
        have hm : memBool y (y :: ys) = true := memBool_eq_true.mpr List.mem_cons_self
        rw [decide_eq_true rfl, ite_true_val rfl, hnin, hm,
          ite_false_val Bool.false_ne_true, ite_true_val rfl, Bool.xor_false]
      · have hne : x ≠ y := Ne.symm hyx
        have hm : memBool x (y :: ys) = memBool x ys := by
          dsimp only [memBool, List.any_cons]; rw [decide_eq_false hne, Bool.false_or]
        rw [decide_eq_false hyx, ite_false_val Bool.false_ne_true, hm, Bool.false_xor]

/-- Canceling duplicate variables mod 2 via `parityCancel` preserves `xorList a`. -/
theorem xorList_parityCancel {n : Nat} (a : Assignment n) (xs : List (Fin n)) :
    xorList a (parityCancel n xs) = xorList a xs := by
  let paritySum (ys : List (Fin n)) : Bool :=
    xorList (fun v => if (countEq ys v) % 2 == 1 then a v else false) (List.finRange n)
  have hfilt : xorList a (parityCancel n xs) = paritySum xs :=
    xorList_filter a (fun v => (countEq xs v) % 2 == 1) (List.finRange n)
  have hcons : ∀ (x : Fin n) (ys : List (Fin n)),
      paritySum (x :: ys) = xor (a x) (paritySum ys) := fun x ys => by
    have hx : a x = xorList (fun v => if decide (v = x) then a v else false) (List.finRange n) := by
      rw [xorList_singleton_filter a x (List.finRange n) (List.nodup_finRange n),
        ite_true_val (memBool_eq_true.mpr (List.mem_finRange x))]
    dsimp only [paritySum]
    rw [hx, xorList_xor]
    congr 1
    funext v
    by_cases hv : x = v
    · subst hv
      have hcnt : countEq (x :: ys) x = 1 + countEq ys x := by
        dsimp only [countEq]; rw [ite_true_val rfl]
      rw [hcnt, decide_eq_true rfl, ite_true_val rfl]
      rcases Nat.mod_two_eq_zero_or_one (countEq ys x) with h0 | h1
      · have h1' : (1 + countEq ys x) % 2 = 1 := by omega
        have hb0 : ((countEq ys x % 2 == 1) : Bool) = false := by rw [h0]; rfl
        have hb1 : (((1 + countEq ys x) % 2 == 1) : Bool) = true := by rw [h1']; rfl
        cases a x <;> rw [hb0, hb1] <;> rfl
      · have h0' : (1 + countEq ys x) % 2 = 0 := by omega
        have hb1 : ((countEq ys x % 2 == 1) : Bool) = true := by rw [h1]; rfl
        have hb0 : (((1 + countEq ys x) % 2 == 1) : Bool) = false := by rw [h0']; rfl
        cases a x <;> rw [hb1, hb0] <;> rfl
    · have hcnt : countEq (x :: ys) v = countEq ys v := by
        dsimp only [countEq]; rw [ite_false_val hv, Nat.zero_add]
      have hne2 : decide (v = x) = false := decide_eq_false (Ne.symm hv)
      rw [hcnt, hne2, ite_false_val Bool.false_ne_true, Bool.false_xor]
  have hmain : ∀ ys : List (Fin n), paritySum ys = xorList a ys := fun ys => by
    induction ys with
    | nil =>
        dsimp only [paritySum, xorList]
        have hf : (fun v : Fin n => if (countEq ([] : List (Fin n)) v) % 2 == 1 then a v else false) =
            fun _ => false := funext fun _ => rfl
        rw [hf, xorList_false]
    | cons y ys ih => rw [hcons y ys, ih, xorList]
  rw [hfilt, hmain xs]

private theorem count_flatMap_incEdges_aux (G : TseitinGraph) (e : Fin G.numE)
    (vs : List (Fin G.numV)) (hnd : vs.Nodup) :
    countEq (vs.flatMap (incEdges G)) e =
      (if memBool (G.endpoints e).1 vs = true then 1 else 0) +
      (if memBool (G.endpoints e).2 vs = true then 1 else 0) := by
  induction vs with
  | nil => dsimp only [List.flatMap_nil, countEq, memBool, List.any_nil]; rfl
  | cons v vs ih =>
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, countEq_append, ih hvs_nd]
      have hinc : countEq (incEdges G v) e =
          if decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) = true then 1 else 0 := by
        dsimp only [incEdges]
        rw [countEq_filter_nodup (List.finRange G.numE) (List.nodup_finRange G.numE)]
        have hmem : memBool e (List.finRange G.numE) = true := memBool_eq_true.mpr (List.mem_finRange e)
        rw [hmem]
        cases decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) <;> rfl
      rw [hinc]
      by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
      · exact False.elim (G.no_self_loop e (h1.trans h2.symm))
      · have hcond : decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) = true := by
          rw [decide_eq_true h1, Bool.true_or]; rfl
        have hm1c : memBool (G.endpoints e).1 (v :: vs) = true := by
          dsimp only [memBool, List.any_cons]; rw [decide_eq_true h1, Bool.true_or]
        have hm2c : memBool (G.endpoints e).2 (v :: vs) = memBool (G.endpoints e).2 vs := by
          dsimp only [memBool, List.any_cons]; rw [decide_eq_false h2, Bool.false_or]
        have hm1v : memBool (G.endpoints e).1 vs = false := memBool_eq_false.mpr (h1 ▸ hv_nin)
        rw [hcond, ite_true_val rfl, hm1c, hm2c, hm1v,
          ite_false_val Bool.false_ne_true, ite_true_val rfl, Nat.zero_add]
      · have hcond : decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) = true := by
          rw [decide_eq_true h2, Bool.or_true]; rfl
        have hm1c : memBool (G.endpoints e).1 (v :: vs) = memBool (G.endpoints e).1 vs := by
          dsimp only [memBool, List.any_cons]; rw [decide_eq_false h1, Bool.false_or]
        have hm2c : memBool (G.endpoints e).2 (v :: vs) = true := by
          dsimp only [memBool, List.any_cons]; rw [decide_eq_true h2, Bool.true_or]
        have hm2v : memBool (G.endpoints e).2 vs = false := memBool_eq_false.mpr (h2 ▸ hv_nin)
        rw [hcond, ite_true_val rfl, hm1c, hm2c, hm2v,
          ite_false_val Bool.false_ne_true, ite_true_val rfl, Nat.add_zero]
        omega
      · have hcond : decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) = false := by
          rw [decide_eq_false h1, decide_eq_false h2]; rfl
        have hm1c : memBool (G.endpoints e).1 (v :: vs) = memBool (G.endpoints e).1 vs := by
          dsimp only [memBool, List.any_cons]; rw [decide_eq_false h1, Bool.false_or]
        have hm2c : memBool (G.endpoints e).2 (v :: vs) = memBool (G.endpoints e).2 vs := by
          dsimp only [memBool, List.any_cons]; rw [decide_eq_false h2, Bool.false_or]
        rw [hcond, ite_false_val Bool.false_ne_true, hm1c, hm2c, Nat.zero_add]

private theorem count_flatMap_incEdges_even (G : TseitinGraph) (e : Fin G.numE) :
    countEq ((List.finRange G.numV).flatMap (incEdges G)) e % 2 = 0 := by
  rw [count_flatMap_incEdges_aux G e (List.finRange G.numV) (List.nodup_finRange G.numV)]
  rw [memBool_eq_true.mpr (List.mem_finRange _), memBool_eq_true.mpr (List.mem_finRange _)]
  rfl

/-- Proof line in `ParityExtendedRes`: either a disjunctive clause or an `𝔽₂` parity constraint. -/
abbrev ProofLine (n : Nat) := Sum (Clause n) (XorConstraint n)

/-- Evaluate a mixed `ProofLine` (either a disjunctive clause or an `𝔽₂` parity constraint) under `a`. -/
def ProofLine.eval {n : Nat} : ProofLine n → Assignment n → Bool
  | .inl c, a => c.eval a
  | .inr eq, a => eq.eval a

/-- Step in a **Parity-Extended / `Frege` Resolution** refutation (`Res(⊕)`):
extends general `DAGResStep` with linear `𝔽₂` XOR extraction from CNF parity clauses,
mod-2 Gaussian addition (`parityAdd`), and `0 = 1 (mod 2)` contradiction elimination. -/
inductive ParityExtendedStep (n : Nat) where
  | clauseStep (s : DAGResStep n)
  | parityFromCNF (vs : List (Fin n)) (rhs : Bool)
  | parityAdd (i j : Nat) (outVars : List (Fin n)) (outRhs : Bool)
  | contraFromXor (i : Nat)
  deriving DecidableEq, Repr

/-- Extract the `ProofLine` derived by a `ParityExtendedStep`. -/
def ParityExtendedStep.line {n : Nat} : ParityExtendedStep n → ProofLine n
  | .clauseStep s => .inl s.clause
  | .parityFromCNF vs rhs => .inr ⟨vs, rhs⟩
  | .parityAdd _ _ vs rhs => .inr ⟨vs, rhs⟩
  | .contraFromXor _ => .inl []

/-- Validity checker for a single `ParityExtendedStep` relative to `cnf` and previously derived lines `prev`. -/
def ParityExtendedStep.isValid {n : Nat} (cnf : CNF n) (prev : List (ProofLine n)) :
    ParityExtendedStep n → Bool
  | .clauseStep (.axiomClause c) => decide (c ∈ cnf)
  | .clauseStep (.weaken idx c) =>
      match prev[idx]? with
      | some (.inl c0) => c0.all fun l => decide (l ∈ c)
      | _ => false
  | .clauseStep (.resolve v iL iR c) =>
      match prev[iL]?, prev[iR]? with
      | some (.inl cL), some (.inl cR) =>
          decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR) &&
          cL.all (fun l => decide (l = ⟨v, true⟩) || decide (l ∈ c)) &&
          cR.all (fun l => decide (l = ⟨v, false⟩) || decide (l ∈ c))
      | _, _ => false
  | .parityFromCNF vs rhs => (parityClausesAux vs rhs).all fun c => decide (c ∈ cnf)
  | .parityAdd i j vs rhs =>
      match prev[i]?, prev[j]? with
      | some (.inr e1), some (.inr e2) =>
          decide (vs = parityCancel n (e1.vars ++ e2.vars)) && decide (rhs = xor e1.rhs e2.rhs)
      | _, _ => false
  | .contraFromXor i =>
      match prev[i]? with
      | some (.inr e) => decide (e = ⟨[], true⟩)
      | _ => false

/-- Sequential validity checker for a list of `ParityExtendedStep`s. -/
def parityExtStepsValid {n : Nat} (cnf : CNF n) (prev : List (ProofLine n)) :
    List (ParityExtendedStep n) → Bool
  | [] => true
  | s :: rest => s.isValid cnf prev && parityExtStepsValid cnf (prev ++ [s.line]) rest

/-- Valid `ParityExtendedResProof` (`Res(⊕)`) refutation of `cnf` deriving contradiction (`[]` or `0 = 1 mod 2`). -/
structure ParityExtendedResProof {n : Nat} (cnf : CNF n) where
  steps : List (ParityExtendedStep n)
  valid : parityExtStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).line = Sum.inl []

/-- Proof size (`π.steps.length`) of a `ParityExtendedResProof`. -/
def ParityExtendedResProof.size {n : Nat} {cnf : CNF n} (π : ParityExtendedResProof cnf) : Nat :=
  π.steps.length

private theorem parityExtStep_sound {n : Nat} {cnf : CNF n} {prev : List (ProofLine n)}
    {s : ParityExtendedStep n} {a : Assignment n}
    (ha : cnf.eval a = true)
    (hprev : ∀ l ∈ prev, l.eval a = true)
    (hs : s.isValid cnf prev = true) :
    s.line.eval a = true := by
  cases s with
  | clauseStep ds =>
      cases ds with
      | axiomClause c =>
          dsimp only [ParityExtendedStep.isValid] at hs
          exact (CNF.eval_eq_true_iff cnf a).mp ha c (of_decide_eq_true hs)
      | weaken idx c =>
          dsimp only [ParityExtendedStep.isValid] at hs
          rcases hget : prev[idx]? with _ | l
          · simp only [hget] at hs; cases hs
          · cases l with
            | inr _ => simp only [hget] at hs; cases hs
            | inl c0 =>
                simp only [hget] at hs
                simp only [List.all_eq_true, decide_eq_true_eq] at hs
                have hc0 := hprev (.inl c0) (List.mem_of_getElem? hget)
                obtain ⟨lt, hlt, hlev⟩ := Clause.eval_eq_true_iff c0 a |>.mp hc0
                exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hs lt hlt, hlev⟩
      | resolve v iL iR c =>
          dsimp only [ParityExtendedStep.isValid] at hs
          rcases hL : prev[iL]? with _ | lL
          · simp only [hL] at hs; cases hs
          · rcases hR : prev[iR]? with _ | lR
            · simp only [hL, hR] at hs; cases hs
            · cases lL with
              | inr _ => simp only [hL, hR] at hs; cases hs
              | inl cL =>
                  cases lR with
                  | inr _ => simp only [hL, hR] at hs; cases hs
                  | inl cR =>
                      simp only [hL, hR] at hs
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hs
                      have hcL := hprev (.inl cL) (List.mem_of_getElem? hL)
                      have hcR := hprev (.inl cR) (List.mem_of_getElem? hR)
                      cases hav : a v with
                      | false =>
                          obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff cL a).mp hcL
                          rcases hs.1.2 lt hlt with rfl | hinc
                          · dsimp only [Lit.eval] at hlev; rw [hav] at hlev; cases hlev
                          · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hlev⟩
                      | true =>
                          obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff cR a).mp hcR
                          rcases hs.2 lt hlt with rfl | hinc
                          · dsimp only [Lit.eval] at hlev; rw [hav] at hlev; cases hlev
                          · exact (Clause.eval_eq_true_iff c a).mpr ⟨lt, hinc, hlev⟩
  | parityFromCNF vs rhs =>
      dsimp only [ParityExtendedStep.isValid] at hs
      have hcnf : (parityClausesAux vs rhs).eval a = true := by
        simp only [CNF.eval, List.all_eq_true]
        intro c hc
        have hc_cnf : c ∈ cnf := of_decide_eq_true ((List.all_eq_true.mp hs) c hc)
        exact (CNF.eval_eq_true_iff cnf a).mp ha c hc_cnf
      rw [parityClausesAux_eval] at hcnf
      exact hcnf
  | parityAdd i j vs rhs =>
      dsimp only [ParityExtendedStep.isValid] at hs
      rcases hi : prev[i]? with _ | li
      · simp only [hi] at hs; cases hs
      · rcases hj : prev[j]? with _ | lj
        · simp only [hi, hj] at hs; cases hs
        · cases li with
          | inl _ => simp only [hi, hj] at hs; cases hs
          | inr e1 =>
              cases lj with
              | inl _ => simp only [hi, hj] at hs; cases hs
              | inr e2 =>
                  simp only [hi, hj] at hs
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
                  have he1 : xorList a e1.vars = e1.rhs :=
                    bool_beq_eq.mp (hprev (.inr e1) (List.mem_of_getElem? hi))
                  have he2 : xorList a e2.vars = e2.rhs :=
                    bool_beq_eq.mp (hprev (.inr e2) (List.mem_of_getElem? hj))
                  dsimp only [ParityExtendedStep.line, ProofLine.eval, XorConstraint.eval]
                  rw [hs.1, hs.2, xorList_parityCancel, xorList_append, he1, he2]
                  exact bool_beq_eq.mpr rfl
  | contraFromXor i =>
      dsimp only [ParityExtendedStep.isValid] at hs
      rcases hi : prev[i]? with _ | l
      · simp only [hi] at hs; cases hs
      · cases l with
        | inl _ => simp only [hi] at hs; cases hs
        | inr e =>
            simp only [hi] at hs
            have he : e = ⟨[], true⟩ := of_decide_eq_true hs
            have hev := hprev (.inr e) (List.mem_of_getElem? hi)
            rw [he] at hev
            simp only [ProofLine.eval, XorConstraint.eval, xorList, Bool.xor_true, Bool.not_false] at hev
            cases hev

private theorem parityExtStepsValid_sound {n : Nat} {cnf : CNF n} {a : Assignment n}
    (ha : cnf.eval a = true) :
    ∀ (steps : List (ParityExtendedStep n)) (prev : List (ProofLine n)),
      (∀ l ∈ prev, l.eval a = true) →
      parityExtStepsValid cnf prev steps = true →
      ∀ s ∈ steps, s.line.eval a = true := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ hs; cases hs
  | cons s ss ih =>
      intro prev hprev hval s' hs'
      dsimp only [parityExtStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have hsl := parityExtStep_sound ha hprev hval.1
      rcases List.mem_cons.mp hs' with rfl | hrest
      · exact hsl
      · refine ih (prev ++ [s.line]) (fun l hl => ?_) hval.2 s' hrest
        rcases List.mem_append.mp hl with hp | hp
        · exact hprev l hp
        · rw [List.mem_singleton.mp hp]; exact hsl

/-- **Soundness of `ParityExtendedResProof` (`100%` `[propext, Quot.sound]`):**
Every `ParityExtendedResProof cnf` certifies `cnf.Unsatisfiable` and `unSatWord`. -/
theorem parityExtended_sound {n : Nat} {cnf : CNF n} (π : ParityExtendedResProof cnf) :
    cnf.Unsatisfiable ∧
    OptimalProofSystems.unSatWord (encodeFormula cnf.toFormula) = true := by
  have hunsat : cnf.Unsatisfiable := fun a => by
    cases ha : CNF.eval cnf a with
    | false => rfl
    | true =>
        exfalso
        have hlast := parityExtStepsValid_sound ha π.steps [] (fun _ h => by cases h) π.valid
          (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
        rw [π.last_nil] at hlast
        cases hlast
  exact ⟨hunsat, (CNF.unsat_iff_unSatWord cnf).mp hunsat⟩

/-- Every general `DAGResProof` embeds 1-to-1 into `ParityExtendedResProof` with identical size. -/
def dagRes_embeds_in_parityExtended {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    { p : ParityExtendedResProof cnf // p.size = π.size } :=
  ⟨{
    steps := π.steps.map .clauseStep
    valid := by
      have haux : ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
          dagStepsValid cnf prev steps = true →
          parityExtStepsValid cnf (prev.map .inl) (steps.map .clauseStep) = true := by
        intro steps
        induction steps with
        | nil => intro _ _; rfl
        | cons s ss ih =>
            intro prev hval
            dsimp only [dagStepsValid] at hval
            rw [Bool.and_eq_true] at hval
            have hs_ok : (ParityExtendedStep.clauseStep s).isValid cnf (prev.map .inl) = true := by
              cases s with
              | axiomClause c => exact hval.1
              | weaken idx c =>
                  dsimp only [DAGResStep.isValid] at hval
                  dsimp only [ParityExtendedStep.isValid]
                  rcases hget : prev[idx]? with _ | c0
                  · rw [hget] at hval; cases hval.1
                  · rw [List.getElem?_map, hget]
                    rw [hget] at hval
                    exact hval.1
              | resolve v iL iR c =>
                  dsimp only [DAGResStep.isValid] at hval
                  dsimp only [ParityExtendedStep.isValid]
                  rcases hL : prev[iL]? with _ | cL
                  · rw [hL] at hval; cases hval.1
                  · rcases hR : prev[iR]? with _ | cR
                    · rw [hL, hR] at hval; cases hval.1
                    · rw [List.getElem?_map, hL, List.getElem?_map, hR]
                      rw [hL, hR] at hval
                      exact hval.1
            simp only [List.map_cons, parityExtStepsValid]
            rw [Bool.and_eq_true]
            refine ⟨hs_ok, ?_⟩
            have hrec := ih (prev ++ [s.clause]) hval.2
            rwa [List.map_append, List.map_singleton] at hrec
      exact haux π.steps [] π.valid
    nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    last_nil := by
      have hne' : π.steps.map ParityExtendedStep.clauseStep ≠ [] :=
        fun h => π.nonempty (List.map_eq_nil_iff.mp h)
      rw [List.getLast_map, ParityExtendedStep.line, π.last_nil]
  }, List.length_map _⟩

private def buildTseitinXorChain (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (accIdx curLen : Nat) (accVars : List (Fin G.numE)) (accRhs : Bool) :
    List (Fin G.numV) → List (ParityExtendedStep G.numE) × List (Fin G.numE) × Bool × Nat
  | [] => ([], accVars, accRhs, accIdx)
  | v :: vs =>
      let sIntro : ParityExtendedStep G.numE := .parityFromCNF (incEdges G v) (charge v)
      let nextVars := parityCancel G.numE (accVars ++ incEdges G v)
      let nextRhs := xor accRhs (charge v)
      let sAdd : ParityExtendedStep G.numE := .parityAdd accIdx curLen nextVars nextRhs
      let res := buildTseitinXorChain G charge (curLen + 1) (curLen + 2) nextVars nextRhs vs
      (sIntro :: sAdd :: res.1, res.2)

private theorem buildTseitinXorChain_spec (G : TseitinGraph) (charge : Fin G.numV → Bool) :
    ∀ (vs pref : List (Fin G.numV)) (prev : List (ProofLine G.numE))
      (accIdx : Nat) (accVars : List (Fin G.numE)) (accRhs : Bool),
      accIdx < prev.length →
      prev[accIdx]? = some (.inr ⟨accVars, accRhs⟩) →
      (∀ e : Fin G.numE, countEq accVars e % 2 = countEq (pref.flatMap (incEdges G)) e % 2) →
      accRhs = xorList charge pref →
      let res := buildTseitinXorChain G charge accIdx prev.length accVars accRhs vs
      parityExtStepsValid (tseitinCNF G charge) prev res.1 = true ∧
      res.1.length = 2 * vs.length ∧
      res.2.2.2 < prev.length + res.1.length ∧
      listGet? (prev ++ res.1.map ParityExtendedStep.line) res.2.2.2 =
        some (Sum.inr ⟨res.2.1, res.2.2.1⟩) ∧
      (∀ e : Fin G.numE,
        countEq res.2.1 e % 2 = countEq ((pref ++ vs).flatMap (incEdges G)) e % 2) ∧
      res.2.2.1 = xorList charge (pref ++ vs) := by
  intro vs
  induction vs with
  | nil =>
      intro pref prev accIdx accVars accRhs hlt hget heven hrhs
      dsimp only [buildTseitinXorChain]
      refine ⟨rfl, rfl, by rw [List.length_nil, Nat.add_zero]; exact hlt, ?_,
        by rw [List.append_nil]; exact heven, by rw [List.append_nil]; exact hrhs⟩
      rw [List.map_nil, List.append_nil, listGet?_eq_getElem?]
      exact hget
  | cons v vs ih =>
      intro pref prev accIdx accVars accRhs hlt hget heven hrhs
      dsimp only [buildTseitinXorChain]
      let sIntro : ParityExtendedStep G.numE := .parityFromCNF (incEdges G v) (charge v)
      let nextVars := parityCancel G.numE (accVars ++ incEdges G v)
      let nextRhs := xor accRhs (charge v)
      let sAdd : ParityExtendedStep G.numE := .parityAdd accIdx prev.length nextVars nextRhs
      let prev1 := prev ++ [sIntro.line]
      let prev2 := prev1 ++ [sAdd.line]
      have hsIntro_ok : sIntro.isValid (tseitinCNF G charge) prev = true := by
        dsimp only [sIntro, ParityExtendedStep.isValid]
        rw [List.all_eq_true]
        intro c hc
        rw [decide_eq_true_eq, tseitinCNF, List.mem_flatMap]
        exact ⟨v, List.mem_finRange v, hc⟩
      have hget1_acc : prev1[accIdx]? = some (.inr ⟨accVars, accRhs⟩) := by
        dsimp only [prev1]
        rw [List.getElem?_append_left hlt, hget]
      have hget1_v : prev1[prev.length]? = some (.inr ⟨incEdges G v, charge v⟩) := by
        dsimp only [prev1]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have hsAdd_ok : sAdd.isValid (tseitinCNF G charge) prev1 = true := by
        dsimp only [sAdd, ParityExtendedStep.isValid]
        rw [hget1_acc, hget1_v]
        dsimp only
        rw [decide_eq_true rfl, decide_eq_true rfl]
        rfl
      have hlen2 : prev2.length = prev.length + 2 := by
        dsimp only [prev2, prev1]
        rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton]
      have hacc2_lt : prev.length + 1 < prev2.length := by omega
      have hget2_acc : prev2[prev.length + 1]? = some (.inr ⟨nextVars, nextRhs⟩) := by
        dsimp only [prev2, prev1]
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        have hsub : prev.length + 1 - prev.length = 1 := by omega
        rw [hsub]
        rfl
      have heven2 : ∀ e : Fin G.numE,
          countEq nextVars e % 2 = countEq ((pref ++ [v]).flatMap (incEdges G)) e % 2 := fun e => by
        dsimp only [nextVars]
        rw [count_parityCancel_mod2, countEq_append, List.flatMap_append,
          List.flatMap_singleton, countEq_append]
        have hev := heven e
        omega
      have hrhs2 : nextRhs = xorList charge (pref ++ [v]) := by
        dsimp only [nextRhs]
        rw [hrhs, xorList_append, xorList]
        dsimp only [xorList]
        rw [Bool.xor_false]
      let rc := buildTseitinXorChain G charge (prev.length + 1) (prev.length + 2) nextVars nextRhs vs
      have hrec := ih (pref ++ [v]) prev2 (prev.length + 1) nextVars nextRhs
        hacc2_lt hget2_acc heven2 hrhs2
      rw [hlen2] at hrec
      dsimp only [nextVars, nextRhs] at hrec
      obtain ⟨hval_r, hlen_r, hlt_r, hget_r, heven_r, hrhs_r⟩ := hrec
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [parityExtStepsValid]
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨hsIntro_ok, hsAdd_ok, hval_r⟩
      · rw [List.length_cons, List.length_cons, List.length_cons, hlen_r]; omega
      · rw [List.length_cons, List.length_cons, hlen_r]; omega
      · have hget_r' : listGet? (prev ++ [sIntro.line] ++ [sAdd.line] ++ rc.1.map ParityExtendedStep.line)
            rc.2.2.2 = some (Sum.inr ⟨rc.2.1, rc.2.2.1⟩) := hget_r
        rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at hget_r'
        rw [List.map_cons, List.map_cons]
        exact hget_r'
      · rw [List.append_assoc, List.singleton_append] at heven_r; exact heven_r
      · rw [List.append_assoc, List.singleton_append] at hrhs_r; exact hrhs_r

/-- **Tseitin Parity Shortcut (`100%` `[propext, Quot.sound]`):**
Adding linear `𝔽₂` parity-sum rules (`ParityExtendedResProof`) collapses the exponential
`2 ^ Ω(√N)` DAG Resolution lower bound on `tseitinCNF G charge` to linear size `≤ 2 * G.numV + 1`. -/
theorem tseitin_parity_refutation_linear (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) :
    ∃ π : ParityExtendedResProof (tseitinCNF G charge), π.size ≤ 2 * G.numV + 1 := by
  have hfr_ne : List.finRange G.numV ≠ [] := by
    intro hnil
    dsimp only [totalCharge] at hodd
    rw [hnil, xorList] at hodd
    cases hodd
  cases hfr : List.finRange G.numV with
  | nil => exact False.elim (hfr_ne hfr)
  | cons v₀ vs =>
      let s0 : ParityExtendedStep G.numE := .parityFromCNF (incEdges G v₀) (charge v₀)
      let prev0 : List (ProofLine G.numE) := [s0.line]
      have hs0_ok : s0.isValid (tseitinCNF G charge) [] = true := by
        dsimp only [s0, ParityExtendedStep.isValid]
        rw [List.all_eq_true]
        intro c hc
        rw [decide_eq_true_eq, tseitinCNF, List.mem_flatMap]
        exact ⟨v₀, List.mem_finRange v₀, hc⟩
      have hspec := buildTseitinXorChain_spec G charge vs [v₀] prev0 0 (incEdges G v₀) (charge v₀)
        (by dsimp only [prev0]; exact Nat.zero_lt_succ 0) rfl
        (fun e => by rw [List.flatMap_singleton])
        (by dsimp only [xorList]; rw [Bool.xor_false])
      let res := buildTseitinXorChain G charge 0 prev0.length (incEdges G v₀) (charge v₀) vs
      have hspec' := hspec
      obtain ⟨hval_res, hlen_res, hlt_res, hget_res, heven_res, hrhs_res⟩ := hspec'
      have hfin_eq : [v₀] ++ vs = List.finRange G.numV := hfr.symm
      have hrhs_true : res.2.2.1 = true := by
        rw [hrhs_res, hfin_eq]
        exact hodd
      have hvars_nil : res.2.1 = [] := by
        cases vs with
        | nil =>
            dsimp only [res, buildTseitinXorChain]
            apply list_eq_nil_iff_forall_not_mem.mpr
            intro e he
            rw [mem_incEdges] at he
            have h1 := List.mem_finRange (G.endpoints e).1
            have h2 := List.mem_finRange (G.endpoints e).2
            rw [hfr, List.mem_singleton] at h1 h2
            exact G.no_self_loop e (h1.trans h2.symm)
        | cons v₁ vs' =>
            suffices hcancel : ∃ xs, res.2.1 = parityCancel G.numE xs by
              obtain ⟨xs, hxs⟩ := hcancel
              have heven_all : ∀ e : Fin G.numE, countEq xs e % 2 = 0 := fun e => by
                have := heven_res e
                have hxs' : (buildTseitinXorChain G charge 0 prev0.length (incEdges G v₀) (charge v₀) (v₁ :: vs')).2.1 =
                    parityCancel G.numE xs := hxs
                rw [hxs', count_parityCancel_mod2] at this
                rw [this, hfin_eq]
                exact count_flatMap_incEdges_even G e
              rw [hxs]
              exact parityCancel_nil_of_even xs heven_all
            clear hval_res hlen_res hlt_res hget_res heven_res hrhs_res hfin_eq hrhs_true
            dsimp only [res]
            have hchain_cancel : ∀ (l : List (Fin G.numV)) (ai cl : Nat)
                (av : List (Fin G.numE)) (ar : Bool),
                l ≠ [] → ∃ xs, (buildTseitinXorChain G charge ai cl av ar l).2.1 = parityCancel G.numE xs := by
              intro l
              induction l with
              | nil => intro _ _ _ _ hl; exact False.elim (hl rfl)
              | cons u us ih =>
                  intro ai cl av ar _
                  cases us with
                  | nil => exact ⟨av ++ incEdges G u, rfl⟩
                  | cons u' us' => exact ih (cl + 1) (cl + 2) _ _ (List.cons_ne_nil _ _)
            exact hchain_cancel (v₁ :: vs') 0 prev0.length (incEdges G v₀) (charge v₀) (List.cons_ne_nil _ _)
      let sContra : ParityExtendedStep G.numE := .contraFromXor res.2.2.2
      let allSteps := s0 :: res.1 ++ [sContra]
      have hcontra_ok : sContra.isValid (tseitinCNF G charge) (prev0 ++ res.1.map ParityExtendedStep.line) = true := by
        dsimp only [sContra, res, ParityExtendedStep.isValid]
        rw [listGet?_eq_getElem?] at hget_res
        rw [hget_res]
        have hrhs_true' : (buildTseitinXorChain G charge 0 prev0.length (incEdges G v₀) (charge v₀) vs).2.2.1 = true := hrhs_true
        have hvars_nil' : (buildTseitinXorChain G charge 0 prev0.length (incEdges G v₀) (charge v₀) vs).2.1 = [] := hvars_nil
        rw [hrhs_true', hvars_nil']
        exact decide_eq_true rfl
      have hchain_append : ∀ (ss1 ss2 : List (ParityExtendedStep G.numE)) (p : List (ProofLine G.numE)),
          parityExtStepsValid (tseitinCNF G charge) p ss1 = true →
          parityExtStepsValid (tseitinCNF G charge) (p ++ ss1.map ParityExtendedStep.line) ss2 = true →
          parityExtStepsValid (tseitinCNF G charge) p (ss1 ++ ss2) = true := by
        intro ss1 ss2
        induction ss1 with
        | nil =>
            intro p _ h2
            rw [List.map_nil, List.append_nil] at h2
            exact h2
        | cons a as iha =>
            intro p h1 h2
            rw [List.cons_append]
            dsimp only [parityExtStepsValid] at h1 ⊢
            rw [Bool.and_eq_true] at h1 ⊢
            refine ⟨h1.1, iha (p ++ [a.line]) h1.2 ?_⟩
            rw [List.map_cons, ← List.singleton_append, ← List.append_assoc] at h2
            exact h2
      have hvalid_all : parityExtStepsValid (tseitinCNF G charge) [] allSteps = true := by
        dsimp only [allSteps, res]
        rw [List.cons_append]
        dsimp only [parityExtStepsValid]
        rw [Bool.and_eq_true]
        refine ⟨hs0_ok, ?_⟩
        exact hchain_append _ [sContra] prev0 hval_res (by
          dsimp only [parityExtStepsValid]
          have hco : sContra.isValid (tseitinCNF G charge)
              (prev0 ++ (buildTseitinXorChain G charge 0 prev0.length (incEdges G v₀) (charge v₀) vs).1.map ParityExtendedStep.line) = true :=
            hcontra_ok
          rw [hco]
          rfl)
      have hne_all : allSteps ≠ [] := List.cons_ne_nil _ _
      have hlast_all : (allSteps.getLast hne_all).line = Sum.inl [] := by
        have hgetL : allSteps.getLast hne_all = sContra := by
          change ((s0 :: res.1) ++ [sContra]).getLast
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = sContra
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
        rw [hgetL]
        rfl
      have hsz_le : allSteps.length ≤ 2 * G.numV + 1 := by
        have hv_len : 1 + vs.length = G.numV := by
          have := congrArg List.length hfr
          rw [List.length_finRange, List.length_cons] at this
          omega
        have hres_len : res.1.length = 2 * vs.length := hlen_res
        have hall : allSteps.length = res.1.length + 2 := by
          dsimp only [allSteps]
          rw [List.length_append, List.length_cons, List.length_singleton]
        omega
      exact ⟨⟨allSteps, hvalid_all, hne_all, hlast_all⟩, hsz_le⟩

/-- **Linear `O(N)` Parity Refutation of `gridTseitinCNF`:**
While every general DAG Resolution proof requires size `≥ 2 ^ (m^2 / 4096) = 2 ^ Ω(√N)`,
`ParityExtendedResProof` refutes `gridTseitinCNF m hm` in `≤ 2 * m^4 + 1 = O(N)` steps. -/
theorem gridTseitin_parity_refutation_linear (m : Nat) (hm : 2 ≤ m) :
    ∃ π : ParityExtendedResProof (gridTseitinCNF m hm), π.size ≤ 2 * m ^ 4 + 1 :=
  tseitin_parity_refutation_linear (grid4Graph m hm) (grid4OddCharge m hm) (grid4OddCharge_total m hm)

private theorem exists_fresh_lt_succ_constructive {B : Nat} {L : List Nat} (hL : L.length ≤ B) :
    ∃ w₀ : Nat, w₀ < B + 1 ∧ w₀ ∉ L := by
  cases hf : (List.range (B + 1)).find? (fun w => !decide (w ∈ L)) with
  | some w₀ =>
      exact ⟨w₀, List.mem_range.mp (List.mem_of_find?_eq_some hf),
        fun hw => by
          have hs := List.find?_some (p := fun w => !decide (w ∈ L)) hf
          rw [decide_eq_true hw, Bool.not_true] at hs
          cases hs⟩
  | none =>
      exfalso
      have hsub : List.range (B + 1) ⊆ L := fun w hw => by
        have h := List.find?_eq_none.mp hf w hw
        cases hd : decide (w ∈ L)
        · rw [hd, Bool.not_false] at h; cases h rfl
        · exact of_decide_eq_true hd
      have hle := nodup_length_le_of_subset (List.range (B + 1)) L (list_nodup_range (B + 1)) hsub
      rw [List.length_range] at hle
      omega

private theorem runInteractiveStudent_none_constructive (S : InteractiveStudent)
    (T : KreiselNCI.Transcript → Nat → Nat) (w₀ : Nat) :
    ∀ rem tr, w₀ ∉ collectBlindProbes S T rem tr →
      runInteractiveStudent S (fun w _ => decide (w = w₀)) T rem tr = none
  | 0, _, _ => rfl
  | rem + 1, tr, hnotin => by
      rw [collectBlindProbes, List.mem_cons, not_or] at hnotin
      have hf : decide (S.propose tr = w₀) = false := decide_eq_false (Ne.symm hnotin.1)
      simp only [runInteractiveStudent, hf, Bool.false_eq_true, ↓reduceIte]
      exact runInteractiveStudent_none_constructive S T w₀ rem _ hnotin.2

/-- **Constructive `KPT` Unbounded-Quantifier Lower Bound (`100%` `[propext, Quot.sound]`):**
Without an *a-priori* bound `K`, every fixed round budget `B` and adaptive Student `S` is defeated. -/
theorem kpt_unbounded_defeats_any_fixed_round_bound_constructive (S : InteractiveStudent) (B : Nat) :
    ∃ (R : Nat → Nat → Bool) (T : KreiselNCI.Transcript → Nat → Nat),
      (∃ w < B + 1, ∀ y : Nat, R w y = true) ∧
      (∃ w : Nat, ∀ y : Nat, R w y = true) ∧
      runInteractiveStudent S R T B [] = none := by
  let T0 : KreiselNCI.Transcript → Nat → Nat := fun _ _ => 0
  obtain ⟨w₀, hw₀_lt, hw₀_notin⟩ :=
    exists_fresh_lt_succ_constructive (collectBlindProbes_length_le S T0 B [])
  refine ⟨fun w _ => decide (w = w₀), T0, ⟨w₀, hw₀_lt, fun _ => decide_eq_true rfl⟩,
    ⟨w₀, fun _ => decide_eq_true rfl⟩,
    runInteractiveStudent_none_constructive S T0 w₀ B [] hw₀_notin⟩

/-- **Combined DAG-Resolution, Tseitin Parity, and `KPT` Synthesis (`100%` `[propext, Quot.sound]`):**
Bundles (1) general DAG BSW width-to-size, (2) the unconditional `2 ^ Ω(√N)` DAG Resolution lower
bound and `CookReckhowSystem` negation on `gridTseitinCNF`, (3) the linear `O(N)` `ParityExtendedRes`
shortcut separating `DAGRes` from parity-extended / `Frege` systems, and (4) `CoNPQuestionsAndKPT`'s
constructive bounded vs. unbounded `KPT` witnessing barrier. -/
theorem h9_chokepoint3_resolution_vs_frege_barrier :
    -- (1) H9a: General DAG BSW width-to-size & TreeRes embedding
    ((∀ {n : Nat} {cnf : CNF n} {w : Nat} (π : DAGResProof cnf),
        (∀ π' : DAGResProof cnf, w ≤ π'.width) →
        2 ^ ((w - cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size) ∧
      (∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
        ∃ π : DAGResProof cnf, π.size ≤ t.tree.size ∧ π.width = treeResWidth t.tree)) ∧
    -- (2) H9b: 2^Ω(√N) DAG Resolution lower bound & Cook-Reckhow failure on gridTseitinCNF
    ((∀ (m : Nat) (hm : 2 ≤ m) (π : DAGResProof (gridTseitinCNF m hm)),
        OptimalProofSystems.unSatWord (encodeFormula (gridTseitinCNF m hm).toFormula) = true ∧
        2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
      (∀ c k : Nat, ∃ (m : Nat) (hm : 2 ≤ m) (x : List Bool),
        x = encodeFormula (gridTseitinCNF m hm).toFormula ∧
        OptimalProofSystems.unSatWord x = true ∧
        ∀ pf : List Bool, checkDAGResProof x pf = true → c * (x.length + 1) ^ k < pf.length)) ∧
    -- (3) H9c: Exponential separation — Parity-Extended / Frege refutes gridTseitin in O(N) steps
    ((∀ (m : Nat) (hm : 2 ≤ m),
        ∃ π : ParityExtendedResProof (gridTseitinCNF m hm), π.size ≤ 2 * m ^ 4 + 1) ∧
      (∀ {n : Nat} {cnf : CNF n}, ParityExtendedResProof cnf →
        cnf.Unsatisfiable ∧ OptimalProofSystems.unSatWord (encodeFormula cnf.toFormula) = true)) ∧
    -- (4) KPT D3 frontier: bounded K extraction vs. fixed-budget defeat without a-priori bound K
    ((∀ (K : Nat) (rChkAST : PNP.ReifiedPartrec.PrimrecAST), 0 < K → ∀ g : Nat → Nat,
        ∃ w : Nat, w < K ∧
          (w, 0) ∈ (boundedKPTController K rChkAST).runFuel g (K + 1) ∧
          (w, 0) ∈ (boundedKPTController K rChkAST).run g ∧
          ((∃ w₀ < K, ∀ y : Nat, PNP.ReifiedPartrec.evalAST rChkAST (Nat.pair w₀ y) ≠ 0) →
            PNP.ReifiedPartrec.evalAST rChkAST (Nat.pair w (g w)) ≠ 0)) ∧
      (∀ (S : InteractiveStudent) (B : Nat),
        ∃ (R : Nat → Nat → Bool) (T : KreiselNCI.Transcript → Nat → Nat),
          (∃ w < B + 1, ∀ y : Nat, R w y = true) ∧
          runInteractiveStudent S R T B [] = none)) := by
  refine ⟨⟨fun π hmin => bsw_dag_width_to_size hmin π,
      fun t => treeRes_embeds_in_dagRes t⟩,
    ⟨fun m hm π => ⟨(gridTseitin_unsat m hm).2, gridTseitin_dag_resolution_lower_bound m hm π⟩,
      dagRes_not_polyBounded⟩,
    ⟨fun m hm => gridTseitin_parity_refutation_linear m hm, fun π => parityExtended_sound π⟩,
    ⟨fun K rChkAST hK g => boundedKPTController_run K rChkAST hK g,
      fun S B => by
        obtain ⟨R, T, hbd, _, hnone⟩ := kpt_unbounded_defeats_any_fixed_round_bound_constructive S B
        exact ⟨R, T, hbd, hnone⟩⟩⟩

end PNP.DAGResolutionWidthSize
