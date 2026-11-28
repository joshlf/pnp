import PNP.OptimalProofSystems
import PNP.UniformSATRefuter
import PNP.BinaryCrossingLowerBound
import PNP.GrandBarrierSynthesis

/-!
# Exponential `PHP` Tree-Resolution / DPLL Lower Bound & Bellman `hasLocalDefect` Lower Bounds

Establishes two complementary unconditional lower-bound developments in propositional proof
complexity and uniform `SAT` refutation:

1. **Exponential `PHP(n + 1, n)` Tree-Resolution / DPLL Lower Bound (`[propext, Quot.sound]`):**
   - CNF clauses (`Lit`, `Clause`, `CNF`), compilation `CNF.toFormula : CNF n → Formula n`, and
     constructive decoder/word lemmas (`decodeBody_encodeBody_cf`, `decodeFormula_encodeFormula_cf`,
     `unSatWord_encodeFormula_cf`).
   - `phpCNF n : CNF ((n + 1) * n)` and `phpFormula n : Formula ((n + 1) * n)` with constructive
     unsatisfiability (`phpCNF_unsat`, `phpFormula_unsat : unSatWord (encodeFormula (phpFormula n)) = true`).
   - Tree-Like Resolution (`TreeResProof cnf`) and DPLL refutation trees (`DPLLRefutation cnf`),
     bidirectional leaf-preserving equivalence (`treeRes_dpll_equivalence`), soundness (`treeRes_sound`,
     `dpll_sound`), and a concrete RPN Tree-Resolution checker (`checkTreeResProof`,
     `checkTreeResProof_sound`, `checkTreeResProof_complete`, plus `checkTreeResProof_primrec`).
   - General Pudlák–Impagliazzo Prover–Delayer Lower Bound (`prover_delayer_dpll_lower_bound`) and
     its instantiation to `PHP(n + 1, n)` (`php_dpll_exp_lower_bound`, `php_tree_resolution_exp_lower_bound`,
     giving `≥ 2 ^ n` and `≥ 2 ^ (n / 2)` leaves unconditionally).

2. **Unconditional Infinite Bellman `hasLocalDefect` Lower Bounds:**
   - Combines `BinaryCrossingLowerBound` (`crossing_diagonal_refutation`, `not_constant_time_satWord`,
     `not_linear_time_satWord`, `not_nlogn_time_satWord`, `satWord_three_halves_lower_bound`) with
     `GrandBarrierSynthesis.tautFormulaAt` and `UniformSATRefuter.{hasLocalDefect, defectCandidates,
     gstRefuterCandidates}` to prove unconditionally that every `k = 0` or `k = 1` candidate `w`
     (`defectExp w ≤ 1`) suffers infinitely many `≤ 3`-query Bellman OR-consistency defects caught by
     `defectCandidates` and `gstRefuterCandidates` (`linear_and_const_clocked_infinite_local_defects`,
     `const_clocked_infinite_local_defects`, `linear_clocked_infinite_local_defects`), and generalizes
     to arbitrary sub-`N^{3/2}` and `O(N log N)` `BinaryMachine` SAT evaluators
     (`sub_three_halves_infinite_local_defects`, `nlogn_clocked_infinite_local_defects`,
     `chokepoint3_unconditional_synthesis`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PigeonholeTreeResolution

open PNP.FiniteSearch PNP.LocalCorrectness PNP.SATCertificate
open PNP.OptimalProofSystems PNP.UniformSATRefuter PNP.BinaryCrossingLowerBound

/-- Binary input word type `List Bool`. -/
abbrev Word := List Bool

/-! ## Section 1: CNF Formulas, Semantics, and Compilation to `FiniteSearch.Formula` -/

/-- A propositional literal over `n` variables (`sign = true` is `x_var`, `false` is `¬x_var`). -/
structure Lit (n : Nat) where
  var : Fin n
  sign : Bool
  deriving DecidableEq, Repr

/-- Evaluate a literal under an assignment. -/
def Lit.eval {n : Nat} (l : Lit n) (a : Assignment n) : Bool :=
  a l.var == l.sign

/-- Propositional clause represented as a list (disjunction) of literals over `n` variables. -/
abbrev Clause (n : Nat) := List (Lit n)

/-- Evaluate a clause under assignment `a` (true iff at least one literal evaluates to `true`). -/
def Clause.eval {n : Nat} (c : Clause n) (a : Assignment n) : Bool :=
  c.any (fun l => l.eval a)

/-- Conjunctive normal form formula represented as a list (conjunction) of clauses over `n` variables. -/
abbrev CNF (n : Nat) := List (Clause n)

/-- Evaluate a CNF formula under assignment `a` (true iff every clause evaluates to `true`). -/
def CNF.eval {n : Nat} (cnf : CNF n) (a : Assignment n) : Bool :=
  cnf.all (fun c => c.eval a)

/-- Unsatisfiability of a CNF formula: `cnf.eval a = false` for every assignment `a`. -/
def CNF.Unsatisfiable {n : Nat} (cnf : CNF n) : Prop :=
  ∀ a : Assignment n, cnf.eval a = false

/-- The empty clause evaluates to `false` under every assignment. -/
@[simp] theorem Clause.eval_nil {n : Nat} (a : Assignment n) :
    Clause.eval ([] : Clause n) a = false := rfl

/-- Evaluating a cons clause `l :: c` is the Boolean OR of `l.eval a` and `c.eval a`. -/
@[simp] theorem Clause.eval_cons {n : Nat} (l : Lit n) (c : Clause n) (a : Assignment n) :
    Clause.eval (l :: c) a = (l.eval a || Clause.eval c a) := rfl

/-- A clause evaluates to `true` iff some member literal evaluates to `true`. -/
theorem Clause.eval_eq_true_iff {n : Nat} (c : Clause n) (a : Assignment n) :
    Clause.eval c a = true ↔ ∃ l ∈ c, l.eval a = true := by
  simp only [Clause.eval, List.any_eq_true]

/-- A CNF evaluates to `true` iff every member clause evaluates to `true`. -/
theorem CNF.eval_eq_true_iff {n : Nat} (cnf : CNF n) (a : Assignment n) :
    CNF.eval cnf a = true ↔ ∀ c ∈ cnf, Clause.eval c a = true := by
  simp only [CNF.eval, List.all_eq_true]

/-- Disjunction encoded in `FiniteSearch.Formula`. -/
def orFormula {n : Nat} (f g : Formula n) : Formula n :=
  .neg (.conj (.neg f) (.neg g))

/-- `orFormula f g` evaluates to `f.eval a || g.eval a`. -/
@[simp] theorem eval_orFormula {n : Nat} (f g : Formula n) (a : Assignment n) :
    (orFormula f g).eval a = (f.eval a || g.eval a) := by
  simp only [orFormula, Formula.eval]
  cases f.eval a <;> cases g.eval a <;> rfl

/-- Compile a literal to a `FiniteSearch.Formula n`. -/
def Lit.toFormula {n : Nat} (l : Lit n) : Formula n :=
  match l.sign with
  | true => .var l.var
  | false => .neg (.var l.var)

/-- Compiling a literal preserves evaluation under every assignment. -/
@[simp] theorem Lit.eval_toFormula {n : Nat} (l : Lit n) (a : Assignment n) :
    l.toFormula.eval a = l.eval a := by
  rcases l with ⟨v, (_ | _)⟩ <;> cases h : a v <;>
    dsimp only [Lit.toFormula, Lit.eval, Formula.eval] <;>
    simp only [h] <;> rfl

/-- Compile a clause to a `FiniteSearch.Formula n` (empty clause compiles to `.falsum`). -/
def Clause.toFormula {n : Nat} : Clause n → Formula n
  | [] => .falsum
  | l :: ls => orFormula l.toFormula (Clause.toFormula ls)

/-- Compiling a clause preserves evaluation under every assignment. -/
@[simp] theorem Clause.eval_toFormula {n : Nat} (c : Clause n) (a : Assignment n) :
    (Clause.toFormula c).eval a = Clause.eval c a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [Clause.toFormula, Clause.eval]
      rw [eval_orFormula, Lit.eval_toFormula, List.any_cons, ih]
      rfl

/-- Compile a CNF formula to a `FiniteSearch.Formula n` (empty CNF compiles to `¬⊥`). -/
def CNF.toFormula {n : Nat} : CNF n → Formula n
  | [] => .neg .falsum
  | c :: cs => .conj (Clause.toFormula c) (CNF.toFormula cs)

/-- Compiling a CNF preserves evaluation under every assignment. -/
@[simp] theorem CNF.eval_toFormula {n : Nat} (cnf : CNF n) (a : Assignment n) :
    (CNF.toFormula cnf).eval a = CNF.eval cnf a := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [CNF.toFormula, CNF.eval, Formula.eval]
      rw [Clause.eval_toFormula, List.all_cons, ih]
      rfl

/-- Constructive (`[propext]`) round-trip decoder correctness for `SATCertificate.decodeBody`. -/
theorem decodeBody_encodeBody_cf {n : Nat} (f : Formula n) :
    ∀ fuel rest, (encodeBody f).length ≤ fuel →
      decodeBody n fuel (encodeBody f ++ rest) = some (f, rest) := by
  induction f with
  | var i =>
      intro fuel rest hle
      cases fuel with
      | zero =>
          have hpos : 0 < (encodeBody (.var i)).length := by
            rw [encodeBody, List.length_append]
            exact Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_right _ _)
          exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hpos hle))
      | succ fuel =>
          change decodeBody n (fuel + 1) (true :: true :: true :: (unary i.val ++ rest)) = some (.var i, rest)
          dsimp only [decodeBody]
          rw [parseUnary_append]
          dsimp only [Bind.bind, Option.bind]
          split
          · rfl
          · exfalso; exact absurd i.isLt ‹_›
  | falsum =>
      intro fuel rest hle
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hle))
      | succ fuel => rfl
  | neg g ih =>
      intro fuel rest hle
      have hlen : (encodeBody (.neg g)).length = 2 + (encodeBody g).length := by
        rw [encodeBody, List.length_append]; rfl
      cases fuel with
      | zero =>
          rw [hlen] at hle
          omega
      | succ fuel =>
          have hgle : (encodeBody g).length ≤ fuel := by rw [hlen] at hle; omega
          dsimp only [encodeBody, decodeBody, List.cons_append, List.nil_append]
          rw [ih fuel rest hgle]
          rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      intro fuel rest hle
      have hlen : (encodeBody (.conj g₁ g₂)).length =
          2 + ((encodeBody g₁).length + (encodeBody g₂).length) := by
        rw [encodeBody, List.length_append, List.length_append, List.length_cons, List.length_cons, List.length_nil]
        omega
      cases fuel with
      | zero =>
          rw [hlen] at hle
          omega
      | succ fuel =>
          have h1 : (encodeBody g₁).length ≤ fuel := by rw [hlen] at hle; omega
          have h2 : (encodeBody g₂).length ≤ fuel := by rw [hlen] at hle; omega
          dsimp only [encodeBody, decodeBody, List.cons_append, List.nil_append]
          rw [List.append_assoc (encodeBody g₁) (encodeBody g₂) rest, ih₁ fuel (encodeBody g₂ ++ rest) h1]
          dsimp only [Bind.bind, Option.bind]
          rw [ih₂ fuel rest h2]
          rfl

/-- Choice-free round-trip decoder correctness for `SATCertificate.decodeFormula ∘ encodeFormula`. -/
theorem decodeFormula_encodeFormula_cf {n : Nat} (f : Formula n) :
    decodeFormula (encodeFormula f) = some ⟨n, f⟩ := by
  dsimp only [decodeFormula, encodeFormula]
  rw [parseUnary_append]
  dsimp only [Bind.bind, Option.bind]
  have hb := decodeBody_encodeBody_cf f (encodeBody f).length [] (Nat.le_refl _)
  rw [List.append_nil] at hb
  rw [hb]
  dsimp only [Bind.bind, Option.bind, List.isEmpty]
  rfl

/-- Choice-free identity `satWord (encodeFormula f) = sat f`. -/
theorem satWord_encodeFormula_cf {n : Nat} (f : Formula n) :
    satWord (encodeFormula f) = sat f := by
  dsimp only [satWord]
  rw [decodeFormula_encodeFormula_cf f]

/-- Choice-free identity `unSatWord (encodeFormula f) = !sat f`. -/
theorem unSatWord_encodeFormula_cf {n : Nat} (f : Formula n) :
    OptimalProofSystems.unSatWord (encodeFormula f) = !sat f := by
  dsimp only [OptimalProofSystems.unSatWord]
  rw [decodeFormula_encodeFormula_cf f, satWord_encodeFormula_cf f]
  rfl

/-- A CNF is unsatisfiable iff `FiniteSearch.sat (CNF.toFormula cnf) = false`. -/
theorem CNF.unsat_iff_sat_false {n : Nat} (cnf : CNF n) :
    CNF.Unsatisfiable cnf ↔ FiniteSearch.sat (CNF.toFormula cnf) = false := by
  constructor
  · intro hunsat
    cases hs : FiniteSearch.sat (CNF.toFormula cnf) with
    | false => rfl
    | true =>
        obtain ⟨a, ha⟩ := (FiniteSearch.sat_iff_satisfiable (CNF.toFormula cnf)).mp hs
        rw [CNF.eval_toFormula] at ha
        exact absurd (ha.symm.trans (hunsat a)) (by decide)
  · intro hsat a
    cases hev : CNF.eval cnf a with
    | false => rfl
    | true =>
        have hsatT : FiniteSearch.sat (CNF.toFormula cnf) = true :=
          (FiniteSearch.sat_iff_satisfiable (CNF.toFormula cnf)).mpr
            ⟨a, by rw [CNF.eval_toFormula]; exact hev⟩
        exact absurd (hsatT.symm.trans hsat) (by decide)

/-- A CNF is unsatisfiable iff `unSatWord` accepts the encoded `CNF.toFormula cnf`. -/
theorem CNF.unsat_iff_unSatWord {n : Nat} (cnf : CNF n) :
    CNF.Unsatisfiable cnf ↔
      OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true := by
  rw [unSatWord_encodeFormula_cf, CNF.unsat_iff_sat_false cnf]
  cases FiniteSearch.sat (CNF.toFormula cnf) <;> decide

/-! ## Section 2: Propositional Pigeonhole Principle `phpCNF` & `phpFormula` -/

/-- Variable index `x_{i, j}` for pigeon `i : Fin (n + 1)` and hole `j : Fin n`. -/
def phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) : Fin ((n + 1) * n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val < n := j.isLt
    have hmul : i.val * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul]
    omega⟩

/-- Injectivity of the `(pigeon, hole) ↦ i * n + j` variable indexing `phpVar`. -/
theorem phpVar_inj {n : Nat} {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n}
    (h : phpVar n i₁ j₁ = phpVar n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.val * n + j₁.val = i₂.val * n + j₂.val := congrArg Fin.val h
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  have hi : i₁.val = i₂.val := by
    cases Nat.lt_trichotomy i₁.val i₂.val with
    | inl hlt =>
        have hle : (i₁.val + 1) * n ≤ i₂.val * n := Nat.mul_le_mul_right n hlt
        rw [Nat.succ_mul] at hle
        omega
    | inr hge =>
        cases hge with
        | inl heq => exact heq
        | inr hgt =>
            have hle : (i₂.val + 1) * n ≤ i₁.val * n := Nat.mul_le_mul_right n hgt
            rw [Nat.succ_mul] at hle
            omega
  have hj : j₁.val = j₂.val := by rw [hi] at hv; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

private theorem div_lt_of_lt_mul_cf {k a b : Nat} (hk : k < b * a) (_hb : 0 < b) : k / b < a := by
  cases Nat.lt_trichotomy (k / b) a with
  | inl hlt => exact hlt
  | inr hge =>
      exfalso
      have ha_le : a ≤ k / b := by
        cases hge with
        | inl heq => exact Nat.le_of_eq heq.symm
        | inr hgt => exact Nat.le_of_lt hgt
      have hmul : b * a ≤ b * (k / b) := Nat.mul_le_mul_left b ha_le
      have hdm := Nat.div_add_mod k b
      omega

/-- Decode a variable index `v : Fin ((n + 1) * n)` back to `(pigeon, hole)`. -/
def decodePhpVar (n : Nat) (v : Fin ((n + 1) * n)) : Fin (n + 1) × Fin n :=
  match n, v with
  | 0, ⟨_, hv⟩ => False.elim (Nat.not_lt_zero _ hv)
  | m + 1, ⟨k, hk⟩ =>
      (⟨k / (m + 1), div_lt_of_lt_mul_cf (by rw [Nat.mul_comm]; exact hk) (Nat.succ_pos m)⟩,
       ⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩)

/-- `phpVar n` composed with `decodePhpVar n` is the identity on `Fin ((n + 1) * n)`. -/
@[simp] theorem phpVar_decodePhpVar (n : Nat) (v : Fin ((n + 1) * n)) :
    phpVar n (decodePhpVar n v).1 (decodePhpVar n v).2 = v := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ v.isLt)
  | succ m =>
      ext
      simp only [decodePhpVar, phpVar]
      have hdm := Nat.div_add_mod v.val (m + 1)
      rw [Nat.mul_comm]
      exact hdm

/-- Totality clause for pigeon `i`: `⋁_{j < n} x_{i, j}`. -/
def phpTotalityClause (n : Nat) (i : Fin (n + 1)) : Clause ((n + 1) * n) :=
  (List.finRange n).map (fun j => ⟨phpVar n i j, true⟩)

/-- Injectivity clause for pigeons `i₁ ≠ i₂` and hole `j`: `¬x_{i₁, j} ∨ ¬x_{i₂, j}`. -/
def phpInjectivityClause (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n) : Clause ((n + 1) * n) :=
  [⟨phpVar n i₁ j, false⟩, ⟨phpVar n i₂ j, false⟩]

/-- Full `PHP(n + 1, n)` CNF: pigeon totality + hole injectivity for all `i₁ < i₂`. -/
def phpCNF (n : Nat) : CNF ((n + 1) * n) :=
  (List.finRange (n + 1)).map (phpTotalityClause n) ++
    (List.finRange (n + 1)).flatMap (fun i₁ =>
      ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap (fun i₂ =>
        (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j)))

/-- `FiniteSearch.Formula` compilation of `phpCNF n`. -/
def phpFormula (n : Nat) : Formula ((n + 1) * n) :=
  CNF.toFormula (phpCNF n)

/-- Every pigeon totality clause `phpTotalityClause n i` belongs to `phpCNF n`. -/
theorem phpTotalityClause_mem_phpCNF (n : Nat) (i : Fin (n + 1)) :
    phpTotalityClause n i ∈ phpCNF n :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- Every hole injectivity clause `phpInjectivityClause n i₁ i₂ j` (`i₁ < i₂`) belongs to `phpCNF n`. -/
theorem phpInjectivityClause_mem_phpCNF {n : Nat} {i₁ i₂ : Fin (n + 1)}
    (hlt : i₁.val < i₂.val) (j : Fin n) :
    phpInjectivityClause n i₁ i₂ j ∈ phpCNF n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, ?_⟩)
  refine List.mem_flatMap.mpr ⟨i₂, ?_, ?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hlt⟩
  · exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

private def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs =>
      match decEq x a with
      | isTrue _ => xs
      | isFalse _ => x :: eraseFirst a xs

private theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : a ≠ b) :
    ∀ l : List α, a ∈ l → a ∈ eraseFirst b l
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [eraseFirst]
      cases hdec : decEq x b with
      | isTrue hx =>
          rcases List.mem_cons.mp h with rfl | hmem
          · exact absurd hx hne
          · exact hmem
      | isFalse _ =>
          rcases List.mem_cons.mp h with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (mem_eraseFirst_of_ne hne xs hmem)

private theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ l : List α, a ∈ l → (eraseFirst a l).length + 1 = l.length
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [eraseFirst]
      cases hdec : decEq x a with
      | isTrue _ => rfl
      | isFalse hx =>
          rcases List.mem_cons.mp h with rfl | hmem
          · exact absurd rfl hx
          · simp only [List.length_cons, length_eraseFirst_of_mem xs hmem]

/-- Constructive (`Classical.choice`-free) list pigeonhole length inequality. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons x xs ih =>
      intro l₂ hnd hsub
      obtain ⟨hx_nmem, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_in : x ∈ l₂ := hsub x List.mem_cons_self
      have hxs_in : ∀ y ∈ xs, y ∈ eraseFirst x l₂ := fun y hy =>
        mem_eraseFirst_of_ne (fun heq : y = x => hx_nmem (heq ▸ hy)) l₂
          (hsub y (List.mem_cons_of_mem x hy))
      have hih := ih (eraseFirst x l₂) hxs_nd hxs_in
      have hlen_erase := length_eraseFirst_of_mem l₂ hx_in
      simp only [List.length_cons]
      omega

/-- Constructive (`[propext, Quot.sound]`) unsatisfiability of `phpCNF n`. -/
theorem phpCNF_unsat (n : Nat) : CNF.Unsatisfiable (phpCNF n) := by
  intro a
  cases hev : CNF.eval (phpCNF n) a with
  | false => rfl
  | true =>
      exfalso
      have htot : ∀ i : Fin (n + 1), ∃ j : Fin n, a (phpVar n i j) = true := by
        intro i
        have hc := (CNF.eval_eq_true_iff (phpCNF n) a).mp hev
          (phpTotalityClause n i) (phpTotalityClause_mem_phpCNF n i)
        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ a).mp hc
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
        exact ⟨j, beq_iff_eq.mp hlev⟩
      have hpick : ∀ i : Fin (n + 1),
          ∃ j : Fin n, (List.finRange n).find? (fun j => a (phpVar n i j)) = some j := by
        intro i
        obtain ⟨j₀, hj₀⟩ := htot i
        cases hf : (List.finRange n).find? (fun j => a (phpVar n i j)) with
        | some j => exact ⟨j, rfl⟩
        | none =>
            have hfalse := List.find?_eq_none.mp hf j₀ (List.mem_finRange j₀)
            exact absurd hj₀ hfalse
      let f : Fin (n + 1) → Fin n := fun i =>
        match (List.finRange n).find? (fun j => a (phpVar n i j)) with
        | some j => j
        | none => ⟨0, by
            obtain ⟨j₀, _⟩ := htot i
            exact Nat.zero_lt_of_lt j₀.isLt⟩
      have hf_sat : ∀ i : Fin (n + 1), a (phpVar n i (f i)) = true := by
        intro i
        obtain ⟨j, hj⟩ := hpick i
        have htrue : a (phpVar n i j) = true := List.find?_some (p := fun j => a (phpVar n i j)) hj
        dsimp only [f]; rw [hj]; exact htrue
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ hfeq
        cases Nat.lt_trichotomy i₁.val i₂.val with
        | inl hlt =>
            have hc := (CNF.eval_eq_true_iff (phpCNF n) a).mp hev
              (phpInjectivityClause n i₁ i₂ (f i₁)) (phpInjectivityClause_mem_phpCNF hlt (f i₁))
            have h1 := hf_sat i₁
            have h2 := hf_sat i₂
            rw [← hfeq] at h2
            simp only [phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil, Lit.eval,
              Bool.bne_true, h1, h2, Bool.not_true, Bool.or_self] at hc
            cases hc
        | inr hge =>
            cases hge with
            | inl heq => exact Fin.ext heq
            | inr hgt =>
                have hc := (CNF.eval_eq_true_iff (phpCNF n) a).mp hev
                  (phpInjectivityClause n i₂ i₁ (f i₂)) (phpInjectivityClause_mem_phpCNF hgt (f i₂))
                have h1 := hf_sat i₁
                have h2 := hf_sat i₂
                rw [hfeq] at h1
                simp only [phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil, Lit.eval,
                  Bool.bne_true, h1, h2, Bool.not_true, Bool.or_self] at hc
                cases hc
      have hnd : ((List.finRange (n + 1)).map f).Nodup := List.nodup_finRange (n + 1) |>.map hf_inj
      have hsub : ∀ j ∈ (List.finRange (n + 1)).map f, j ∈ List.finRange n := fun j _ =>
        List.mem_finRange j
      have hle := nodup_length_le_of_subset _ (List.finRange n) hnd hsub
      simp only [List.length_map, List.length_finRange] at hle
      omega

/-- `unSatWord` accepts `encodeFormula (phpFormula n)` for every `n`. -/
theorem phpFormula_unsat (n : Nat) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (phpFormula n)) = true :=
  (CNF.unsat_iff_unSatWord (phpCNF n)).mp (phpCNF_unsat n)

/-! ## Section 3: Tree-Like Resolution, DPLL Refutation Trees, Equivalence, & `Primrec` Checker -/

/-- Partial Boolean assignment over `n` variables (`none` = unassigned). -/
abbrev PartialAssign (n : Nat) := Fin n → Option Bool

/-- Everywhere-unassigned partial assignment over `n` variables. -/
def emptyAssign (n : Nat) : PartialAssign n := fun _ => none

/-- Point update setting variable `v` to `some b` in partial assignment `ρ`. -/
def assignSet {n : Nat} (ρ : PartialAssign n) (v : Fin n) (b : Bool) : PartialAssign n :=
  fun u => if u = v then some b else ρ u

/-- Reading variable `v` after `assignSet ρ v b` returns `some b`. -/
@[simp] theorem assignSet_self {n : Nat} (ρ : PartialAssign n) (v : Fin n) (b : Bool) :
    assignSet ρ v b v = some b := by
  simp only [assignSet, ↓reduceIte]

/-- Reading `u ≠ v` after `assignSet ρ v b` returns `ρ u`. -/
@[simp] theorem assignSet_ne {n : Nat} (ρ : PartialAssign n) {u v : Fin n} (hne : u ≠ v) (b : Bool) :
    assignSet ρ v b u = ρ u := by
  simp only [assignSet, hne, ↓reduceIte]

/-- Test whether partial assignment `ρ` falsifies literal `l`. -/
def Lit.falsifiedBy {n : Nat} (ρ : PartialAssign n) (l : Lit n) : Bool :=
  ρ l.var == some (!l.sign)

/-- Test whether partial assignment `ρ` falsifies every literal in clause `c`. -/
def Clause.falsifiedBy {n : Nat} (ρ : PartialAssign n) (c : Clause n) : Bool :=
  c.all (fun l => l.falsifiedBy ρ)

/-- Test whether `cnf` contains at least one clause falsified by partial assignment `ρ`. -/
def CNF.hasFalsifiedClause {n : Nat} (ρ : PartialAssign n) (cnf : CNF n) : Bool :=
  cnf.any (fun c => c.falsifiedBy ρ)

/-- A clause is falsified by `ρ` iff every literal `l ∈ c` has `ρ l.var = some (!l.sign)`. -/
theorem Clause.falsifiedBy_iff {n : Nat} (ρ : PartialAssign n) (c : Clause n) :
    c.falsifiedBy ρ = true ↔ ∀ l ∈ c, ρ l.var = some (!l.sign) := by
  simp only [Clause.falsifiedBy, Lit.falsifiedBy, List.all_eq_true, beq_iff_eq]

/-- Only the empty clause `[]` is falsified by `emptyAssign n`. -/
theorem Clause.falsifiedBy_emptyAssign_iff {n : Nat} (c : Clause n) :
    c.falsifiedBy (emptyAssign n) = true ↔ c = [] := by
  cases c with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons l ls =>
      simp only [Clause.falsifiedBy, Lit.falsifiedBy, List.all_cons, Bool.and_eq_true, emptyAssign]
      exact ⟨(fun h => by cases h.1), (fun h => by cases h)⟩

/-- Monotonicity of clause falsification under extension of partial assignments. -/
theorem Clause.falsifiedBy_of_sub {n : Nat} {ρ₁ ρ₂ : PartialAssign n} {c : Clause n}
    (hsub : ∀ v b, ρ₁ v = some b → ρ₂ v = some b)
    (h : c.falsifiedBy ρ₁ = true) : c.falsifiedBy ρ₂ = true :=
  (Clause.falsifiedBy_iff ρ₂ c).mpr fun l hl =>
    hsub l.var (!l.sign) ((Clause.falsifiedBy_iff ρ₁ c).mp h l hl)

/-- Tree-Like Resolution derivation tree with explicit resolved clause at each node. -/
inductive TreeResTree (n : Nat) where
  | leaf (c : Clause n)
  | resolve (v : Fin n) (c : Clause n) (left right : TreeResTree n)
  deriving DecidableEq, Repr

/-- Clause derived at the root of a `TreeResTree`. -/
def TreeResTree.rootClause {n : Nat} : TreeResTree n → Clause n
  | .leaf c => c
  | .resolve _ c _ _ => c

/-- Number of axiom leaves in a `TreeResTree`. -/
def TreeResTree.leaves {n : Nat} : TreeResTree n → Nat
  | .leaf _ => 1
  | .resolve _ _ l r => l.leaves + r.leaves

/-- Total number of nodes (leaves and resolution steps) in a `TreeResTree`. -/
def TreeResTree.size {n : Nat} : TreeResTree n → Nat
  | .leaf _ => 1
  | .resolve _ _ l r => 1 + l.size + r.size

/-- Every `TreeResTree` has at least `1` leaf. -/
theorem TreeResTree.one_le_leaves {n : Nat} (t : TreeResTree n) : 1 ≤ t.leaves := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | resolve _ _ l _ ihL _ => simp only [TreeResTree.leaves]; omega

/-- Leaf count of a `TreeResTree` is at most its total node count `size`. -/
theorem TreeResTree.leaves_le_size {n : Nat} (t : TreeResTree n) : t.leaves ≤ t.size := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | resolve _ _ _ _ ihL ihR => simp only [TreeResTree.leaves, TreeResTree.size]; omega

/-- Valid Tree-Resolution derivation over `cnf` (incorporating sound weakening into `resolve`). -/
def TreeResTree.isValid {n : Nat} (cnf : CNF n) : TreeResTree n → Bool
  | .leaf c => decide (c ∈ cnf)
  | .resolve v c l r =>
      l.isValid cnf && r.isValid cnf &&
      decide (⟨v, true⟩ ∈ l.rootClause) && decide (⟨v, false⟩ ∈ r.rootClause) &&
      l.rootClause.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
      r.rootClause.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))

/-- Evaluation soundness of `TreeResTree`: any assignment satisfying `cnf` satisfies `t.rootClause`. -/
theorem treeRes_sound_eval {n : Nat} {cnf : CNF n} {t : TreeResTree n}
    (hv : t.isValid cnf = true) (a : Assignment n) (ha : CNF.eval cnf a = true) :
    Clause.eval t.rootClause a = true := by
  induction t with
  | leaf c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      exact (CNF.eval_eq_true_iff cnf a).mp ha c hc
  | resolve v c l r ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
      cases hav : a v with
      | false =>
          obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff _ a).mp (ihL hlv)
          rcases hsubL lt hmem with heq | hinc
          · simp only [heq, Lit.eval, hav] at hev; cases hev
          · exact (Clause.eval_eq_true_iff _ a).mpr ⟨lt, hinc, hev⟩
      | true =>
          obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff _ a).mp (ihR hrv)
          rcases hsubR lt hmem with heq | hinc
          · simp only [heq, Lit.eval, hav] at hev; cases hev
          · exact (Clause.eval_eq_true_iff _ a).mpr ⟨lt, hinc, hev⟩

/-- Refutation soundness of `TreeResTree`: deriving `[]` from `cnf` certifies `CNF.Unsatisfiable cnf`. -/
theorem treeRes_sound {n : Nat} {cnf : CNF n} {t : TreeResTree n}
    (hv : t.isValid cnf = true) (hnil : t.rootClause = []) : CNF.Unsatisfiable cnf := by
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      have hev := treeRes_sound_eval hv a ha
      rw [hnil] at hev
      cases hev

/-- Word-level soundness of `TreeResTree`: deriving `[]` certifies `unSatWord (encodeFormula (CNF.toFormula cnf)) = true`. -/
theorem treeRes_sound_unSatWord {n : Nat} {cnf : CNF n} {t : TreeResTree n}
    (hv : t.isValid cnf = true) (hnil : t.rootClause = []) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (treeRes_sound hv hnil)

/-- DPLL backtracking decision-tree refutation over `n` Boolean variables. -/
inductive DPLLTree (n : Nat) where
  | falsified (c : Clause n)
  | branch (v : Fin n) (onFalse onTrue : DPLLTree n)
  deriving DecidableEq, Repr

/-- Number of falsified-clause leaves in a `DPLLTree`. -/
def DPLLTree.leaves {n : Nat} : DPLLTree n → Nat
  | .falsified _ => 1
  | .branch _ l r => l.leaves + r.leaves

/-- Total number of nodes (leaves and decision branches) in a `DPLLTree`. -/
def DPLLTree.size {n : Nat} : DPLLTree n → Nat
  | .falsified _ => 1
  | .branch _ l r => 1 + l.size + r.size

/-- Every `DPLLTree` has at least `1` leaf. -/
theorem DPLLTree.one_le_leaves {n : Nat} (t : DPLLTree n) : 1 ≤ t.leaves := by
  induction t with
  | falsified _ => exact Nat.le_refl 1
  | branch _ l _ _ _ => simp only [DPLLTree.leaves]; omega

/-- Leaf count of a `DPLLTree` is at most its total node count `size`. -/
theorem DPLLTree.leaves_le_size {n : Nat} (t : DPLLTree n) : t.leaves ≤ t.size := by
  induction t with
  | falsified _ => exact Nat.le_refl 1
  | branch _ _ _ ihL ihR => simp only [DPLLTree.leaves, DPLLTree.size]; omega

/-- Validity checker for a `DPLLTree` refuting `cnf` under partial assignment `ρ`. -/
def DPLLTree.isValid {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) : DPLLTree n → Bool
  | .falsified c => decide (c ∈ cnf) && Clause.falsifiedBy ρ c
  | .branch v l r =>
      (ρ v).isNone && l.isValid cnf (assignSet ρ v false) && r.isValid cnf (assignSet ρ v true)

/-- Soundness of a valid `DPLLTree` under `ρ`: every total extension `a` of `ρ` falsifies `cnf`. -/
theorem dpll_sound_partial {n : Nat} {cnf : CNF n} {ρ : PartialAssign n} {t : DPLLTree n}
    (hv : t.isValid cnf ρ = true) (a : Assignment n)
    (hagree : ∀ v b, ρ v = some b → a v = b) : CNF.eval cnf a = false := by
  induction t generalizing ρ with
  | falsified c =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hc : Clause.eval c a = false := by
        cases hce : Clause.eval c a with
        | false => rfl
        | true =>
            obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c a).mp hce
            have hf := (Clause.falsifiedBy_iff ρ c).mp hv.2 l hl
            have ha_l := hagree l.var (!l.sign) hf
            dsimp only [Lit.eval] at hlev
            rw [ha_l] at hlev
            cases hs : l.sign <;> simp only [hs, Bool.not_true, Bool.not_false, bne_self_eq_false] at hlev <;> cases hlev
      cases hcnf : CNF.eval cnf a with
      | false => rfl
      | true =>
          have ht := (CNF.eval_eq_true_iff cnf a).mp hcnf c hv.1
          rw [ht] at hc; cases hc
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      have hset : ∀ {b : Bool}, a v = b → ∀ u b', assignSet ρ v b u = some b' → a u = b' := by
        intro b hvb u b' hub
        by_cases hu : u = v
        · subst hu; simp only [assignSet_self, Option.some.injEq] at hub; rw [hvb, hub]
        · rw [assignSet_ne ρ hu] at hub; exact hagree u b' hub
      cases hav : a v
      · exact ihL hlv (hset hav)
      · exact ihR hrv (hset hav)

/-- Refutation soundness of `DPLLTree` from `emptyAssign n`: certifies `CNF.Unsatisfiable cnf`. -/
theorem dpll_sound {n : Nat} {cnf : CNF n} {t : DPLLTree n}
    (hv : t.isValid cnf (emptyAssign n) = true) : CNF.Unsatisfiable cnf :=
  fun a => dpll_sound_partial hv a (fun _ _ h => by cases h)

/-- Translate a Tree-Like Resolution derivation into a DPLL refutation tree with `≤` leaves. -/
def treeResToDPLL {n : Nat} : TreeResTree n → PartialAssign n → DPLLTree n
  | .leaf c, _ => .falsified c
  | .resolve v _ l r, ρ =>
      match ρ v with
      | some false => treeResToDPLL l ρ
      | some true => treeResToDPLL r ρ
      | none => .branch v (treeResToDPLL l (assignSet ρ v false))
                          (treeResToDPLL r (assignSet ρ v true))

/-- `treeResToDPLL` never increases the leaf count. -/
theorem treeResToDPLL_leaves_le {n : Nat} (t : TreeResTree n) (ρ : PartialAssign n) :
    (treeResToDPLL t ρ).leaves ≤ t.leaves := by
  induction t generalizing ρ with
  | leaf _ => exact Nat.le_refl 1
  | resolve v _ l r ihL ihR =>
      dsimp only [treeResToDPLL, TreeResTree.leaves]
      cases ρ v with
      | none =>
          simp only [DPLLTree.leaves]
          exact Nat.add_le_add (ihL _) (ihR _)
      | some b =>
          cases b
          · exact Nat.le_trans (ihL ρ) (Nat.le_add_right _ _)
          · exact Nat.le_trans (ihR ρ) (Nat.le_add_left _ _)

/-- `treeResToDPLL` maps any valid `TreeResTree` whose root is falsified by `ρ` to a valid `DPLLTree` under `ρ`. -/
theorem treeResToDPLL_valid {n : Nat} {cnf : CNF n} (t : TreeResTree n) (ρ : PartialAssign n)
    (hv : t.isValid cnf = true) (hf : Clause.falsifiedBy ρ t.rootClause = true) :
    (treeResToDPLL t ρ).isValid cnf ρ = true := by
  induction t generalizing ρ with
  | leaf c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      dsimp only [TreeResTree.rootClause] at hf
      simp only [treeResToDPLL, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc, hf⟩
  | resolve v c l r ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
      have hcf := (Clause.falsifiedBy_iff ρ c).mp hf
      have hf_side_some : ∀ {b : Bool} {c_s : Clause n},
          (∀ lt ∈ c_s, lt = ⟨v, !b⟩ ∨ lt ∈ c) →
          ρ v = some b → Clause.falsifiedBy ρ c_s = true := by
        intro b c_s hsub hrv_eq
        refine (Clause.falsifiedBy_iff ρ c_s).mpr fun lt hmem => ?_
        rcases hsub lt hmem with rfl | hinc
        · dsimp only [Lit.falsifiedBy]; rw [hrv_eq, Bool.not_not]
        · exact hcf lt hinc
      have hf_side_none : ∀ {b : Bool} {c_s : Clause n},
          (∀ lt ∈ c_s, lt = ⟨v, !b⟩ ∨ lt ∈ c) →
          ρ v = none → Clause.falsifiedBy (assignSet ρ v b) c_s = true := by
        intro b c_s hsub hnone
        refine (Clause.falsifiedBy_iff (assignSet ρ v b) c_s).mpr fun lt hmem => ?_
        rcases hsub lt hmem with rfl | hinc
        · dsimp only; rw [assignSet_self, Bool.not_not]
        · have h_old := hcf lt hinc
          have hvar : lt.var ≠ v := by
            intro heq
            rw [heq, hnone] at h_old
            cases h_old
          rw [assignSet_ne ρ hvar]
          exact h_old
      dsimp only [treeResToDPLL]
      cases hv_eq : ρ v with
      | none =>
          simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
          refine ⟨⟨hv_eq, ihL _ hlv (hf_side_none (b := false) hsubL hv_eq)⟩,
            ihR _ hrv (hf_side_none (b := true) hsubR hv_eq)⟩
      | some b =>
          cases b
          · exact ihL ρ hlv (hf_side_some (b := false) hsubL hv_eq)
          · exact ihR ρ hrv (hf_side_some (b := true) hsubR hv_eq)

/-- Translate a DPLL refutation tree into a Tree-Like Resolution proof with `≤` leaves. -/
def dpllToTreeRes {n : Nat} : DPLLTree n → PartialAssign n → TreeResTree n
  | .falsified c, _ => .leaf c
  | .branch v l r, ρ =>
      let t₀ := dpllToTreeRes l (assignSet ρ v false)
      let t₁ := dpllToTreeRes r (assignSet ρ v true)
      if !decide (⟨v, true⟩ ∈ t₀.rootClause) then t₀
      else if !decide (⟨v, false⟩ ∈ t₁.rootClause) then t₁
      else
        let c := t₀.rootClause.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
                 t₁.rootClause.filter (fun lt => decide (lt ≠ ⟨v, false⟩))
        .resolve v c t₀ t₁

/-- `dpllToTreeRes` never increases the leaf count. -/
theorem dpllToTreeRes_leaves_le {n : Nat} (d : DPLLTree n) (ρ : PartialAssign n) :
    (dpllToTreeRes d ρ).leaves ≤ d.leaves := by
  induction d generalizing ρ with
  | falsified _ => exact Nat.le_refl 1
  | branch v l r ihL ihR =>
      dsimp only [dpllToTreeRes, DPLLTree.leaves]
      split_ifs
      · exact Nat.le_trans (ihL _) (Nat.le_add_right _ _)
      · exact Nat.le_trans (ihR _) (Nat.le_add_left _ _)
      · simp only [TreeResTree.leaves]
        exact Nat.add_le_add (ihL _) (ihR _)

/-- `dpllToTreeRes` maps any valid `DPLLTree` under `ρ` to a valid `TreeResTree` whose root clause is falsified by `ρ`. -/
theorem dpllToTreeRes_valid {n : Nat} {cnf : CNF n} (d : DPLLTree n) (ρ : PartialAssign n)
    (hv : d.isValid cnf ρ = true) :
    (dpllToTreeRes d ρ).isValid cnf = true ∧
      Clause.falsifiedBy ρ (dpllToTreeRes d ρ).rootClause = true := by
  induction d generalizing ρ with
  | falsified c =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨decide_eq_true hv.1, hv.2⟩
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      obtain ⟨hv₀, hf₀⟩ := ihL (assignSet ρ v false) hlv
      obtain ⟨hv₁, hf₁⟩ := ihR (assignSet ρ v true) hrv
      have hdrop : ∀ {b : Bool} {c_s : Clause n},
          Clause.falsifiedBy (assignSet ρ v b) c_s = true →
          ⟨v, !b⟩ ∉ c_s →
          Clause.falsifiedBy ρ c_s = true := by
        intro b c_s hfs hnmem
        refine (Clause.falsifiedBy_iff ρ c_s).mpr fun lt hmem => ?_
        have hl := (Clause.falsifiedBy_iff (assignSet ρ v b) c_s).mp hfs lt hmem
        by_cases hvar : lt.var = v
        · exfalso
          rw [hvar, assignSet_self] at hl
          have hinv := Option.some.inj hl
          have hsign : lt.sign = !b := by
            cases hs : lt.sign <;> cases b <;> simp only [hs, Bool.not_true, Bool.not_false] at hinv <;> first | rfl | cases hinv
          exact hnmem ((by cases lt; simp only [Lit.mk.injEq]; exact ⟨hvar, hsign⟩ : lt = ⟨v, !b⟩) ▸ hmem)
        · rwa [assignSet_ne ρ hvar] at hl
      dsimp only [dpllToTreeRes]
      by_cases h0 : ⟨v, true⟩ ∈ (dpllToTreeRes l (assignSet ρ v false)).rootClause
      · simp only [decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : ⟨v, false⟩ ∈ (dpllToTreeRes r (assignSet ρ v true)).rootClause
        · simp only [decide_eq_true h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          constructor
          · simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
              Bool.or_eq_true, List.mem_append, List.mem_filter, hv₀, hv₁, h0, h1, true_and]
            constructor
            · intro lt hmem
              by_cases heq : lt = ⟨v, true⟩
              · exact Or.inl heq
              · exact Or.inr (Or.inl ⟨hmem, heq⟩)
            · intro lt hmem
              by_cases heq : lt = ⟨v, false⟩
              · exact Or.inl heq
              · exact Or.inr (Or.inr ⟨hmem, heq⟩)
          · have hdropFilter : ∀ {b : Bool} {c_s : Clause n},
                Clause.falsifiedBy (assignSet ρ v b) c_s = true →
                Clause.falsifiedBy ρ (c_s.filter (fun lt => decide (lt ≠ ⟨v, !b⟩))) = true := fun hfs =>
              hdrop ((Clause.falsifiedBy_iff (assignSet ρ v _) _).mpr fun lt hm =>
                (Clause.falsifiedBy_iff (assignSet ρ v _) _).mp hfs lt (List.mem_filter.mp hm).1)
                fun hm => by have hne := (List.mem_filter.mp hm).2; exact absurd rfl (of_decide_eq_true hne)
            have hfF := hdropFilter (b := false) hf₀
            have hfT := hdropFilter (b := true) hf₁
            simp only [TreeResTree.rootClause, Clause.falsifiedBy, List.all_append, Bool.and_eq_true]
            exact ⟨hfF, hfT⟩
        · simp only [decide_eq_false h1, Bool.not_false, ↓reduceIte]
          exact ⟨hv₁, hdrop (b := true) hf₁ h1⟩
      · simp only [decide_eq_false h0, Bool.not_false, ↓reduceIte]
        exact ⟨hv₀, hdrop (b := false) hf₀ h0⟩

/-- Translating a valid `DPLLTree` from `emptyAssign n` via `dpllToTreeRes` derives the empty clause `[]`. -/
theorem dpllToTreeRes_root_nil {n : Nat} {cnf : CNF n} {d : DPLLTree n}
    (hv : d.isValid cnf (emptyAssign n) = true) :
    (dpllToTreeRes d (emptyAssign n)).rootClause = [] :=
  (Clause.falsifiedBy_emptyAssign_iff _).mp (dpllToTreeRes_valid d (emptyAssign n) hv).2

/-- Bundled valid Tree-Like Resolution refutation of `cnf` deriving `[]`. -/
structure TreeResProof {n : Nat} (cnf : CNF n) where
  tree : TreeResTree n
  valid : tree.isValid cnf = true
  root_nil : tree.rootClause = []

/-- Bundled valid DPLL backtracking refutation tree of `cnf` from `emptyAssign n`. -/
structure DPLLRefutation {n : Nat} (cnf : CNF n) where
  tree : DPLLTree n
  valid : tree.isValid cnf (emptyAssign n) = true

/-- Convert a bundled `TreeResProof cnf` into a `DPLLRefutation cnf`. -/
def TreeResProof.toDPLL {n : Nat} {cnf : CNF n} (p : TreeResProof cnf) : DPLLRefutation cnf where
  tree := treeResToDPLL p.tree (emptyAssign n)
  valid := treeResToDPLL_valid p.tree (emptyAssign n) p.valid (by rw [p.root_nil]; rfl)

/-- Convert a bundled `DPLLRefutation cnf` into a `TreeResProof cnf`. -/
def DPLLRefutation.toTreeRes {n : Nat} {cnf : CNF n} (d : DPLLRefutation cnf) : TreeResProof cnf where
  tree := dpllToTreeRes d.tree (emptyAssign n)
  valid := (dpllToTreeRes_valid d.tree (emptyAssign n) d.valid).1
  root_nil := dpllToTreeRes_root_nil d.valid

/-- **Tree-Resolution / DPLL Leaf-Preserving Equivalence:**
Every `TreeResProof cnf` of size `S` induces a `DPLLRefutation cnf` with `≤ S` leaves (in fact
`≤ p.tree.leaves`), and conversely every `DPLLRefutation cnf` of `L` leaves induces a
`TreeResProof cnf` with `≤ L` leaves. -/
theorem treeRes_dpll_equivalence {n : Nat} (cnf : CNF n) :
    (∀ p : TreeResProof cnf, ∃ d : DPLLRefutation cnf,
      d.tree.leaves ≤ p.tree.leaves ∧ d.tree.leaves ≤ p.tree.size) ∧
    (∀ d : DPLLRefutation cnf, ∃ p : TreeResProof cnf,
      p.tree.leaves ≤ d.tree.leaves) :=
  ⟨fun p => ⟨p.toDPLL, treeResToDPLL_leaves_le p.tree (emptyAssign n),
      Nat.le_trans (treeResToDPLL_leaves_le _ _) p.tree.leaves_le_size⟩,
   fun d => ⟨d.toTreeRes, dpllToTreeRes_leaves_le d.tree (emptyAssign n)⟩⟩

/-! ### `Primrec` RPN Tree-Resolution Refutation Checker -/

/-- Unbounded-index raw literal `(var, sign)` for RPN proof serialization. -/
abbrev RawLit := Nat × Bool
/-- Raw clause represented as a list of `RawLit`. -/
abbrev RawClause := List RawLit
/-- Raw CNF formula represented as a list of `RawClause`. -/
abbrev RawCNF := List RawClause
/-- RPN step: `(false, _, c)` pushes axiom clause `c`; `(true, v, c)` resolves top two clauses on `v`. -/
abbrev RawResStep := Bool × Nat × RawClause

/-- Check that every literal of `c₁` either equals `ex` or appears in `c₂`. -/
def rawClauseSubExcept (c₁ c₂ : RawClause) (ex : RawLit) : Bool :=
  c₁.all (fun l => decide (l = ex) || decide (l ∈ c₂))

/-- Execute one RPN Tree-Resolution verification step on the stack state `(stack, ok)`. -/
def evalResRPNStep (n : Nat) (cnf : RawCNF) (st : List RawClause × Bool) (step : RawResStep) :
    List RawClause × Bool :=
  if !st.2 then ([], false)
  else if !step.1 then
    let c := step.2.2
    if decide (c ∈ cnf) && c.all (fun l => decide (l.1 < n)) then
      (c :: st.1, true)
    else ([], false)
  else
    let v := step.2.1
    let c := step.2.2
    if decide (v < n) && c.all (fun l => decide (l.1 < n)) then
      match st.1 with
      | c₂ :: c₁ :: rest =>
          if decide ((v, true) ∈ c₁) && decide ((v, false) ∈ c₂) &&
             rawClauseSubExcept c₁ c (v, true) && rawClauseSubExcept c₂ c (v, false) then
            (c :: rest, true)
          else ([], false)
      | _ => ([], false)
    else ([], false)

/-- Check whether an RPN step sequence derives the empty clause `[]` from `cnf`. -/
def checkResRPN (n : Nat) (cnf : RawCNF) (steps : List RawResStep) : Bool :=
  let res := steps.foldl (evalResRPNStep n cnf) ([], true)
  res.2 && decide (res.1 = [[]])

/-- Encode a `RawLit` to the exact `SATCertificate.encodeBody` bit sequence of its literal formula. -/
def encodeRawLit (l : RawLit) : Word :=
  if l.2 then [true, true, true] ++ unary l.1
  else [false, true, true, true, true] ++ unary l.1

/-- Encode a `RawClause` to the exact `SATCertificate.encodeBody` bit sequence of its clause formula. -/
def encodeRawClause : RawClause → Word
  | [] => [false, false]
  | l :: ls => [false, true, true, false, false, true] ++ encodeRawLit l ++ [false, true] ++ encodeRawClause ls

/-- Encode a `RawCNF` body to the exact `SATCertificate.encodeBody` bit sequence of its CNF formula. -/
def encodeRawCNFBody : RawCNF → Word
  | [] => [false, true, false, false]
  | c :: cs => [true, false] ++ encodeRawClause c ++ encodeRawCNFBody cs

/-- Encode `(n, cnf)` to the exact `SATCertificate.encodeFormula` bit sequence of `CNF.toFormula`. -/
def encodeRawCNF (n : Nat) (cnf : RawCNF) : Word :=
  unary n ++ encodeRawCNFBody cnf

/-- Convert a `RawLit` with `l.1 < n` into `Option (Lit n)`. -/
def rawLitToLit (n : Nat) (l : RawLit) : Option (Lit n) :=
  if h : l.1 < n then some ⟨⟨l.1, h⟩, l.2⟩ else none

/-- Convert a `RawClause` to a typed `Clause n` by filtering in-bounds literals. -/
def rawClauseToClause (n : Nat) (c : RawClause) : Clause n :=
  c.filterMap (rawLitToLit n)

/-- Convert a `RawCNF` to a typed `CNF n`. -/
def rawCNFToCNF (n : Nat) (cnf : RawCNF) : CNF n :=
  cnf.map (rawClauseToClause n)

/-- `encodeRawLit l` agrees with `encodeBody` of the compiled typed literal when `l.1 < n`. -/
theorem encodeRawLit_eq {n : Nat} (l : RawLit) (h : l.1 < n) :
    encodeRawLit l = encodeBody (⟨⟨l.1, h⟩, l.2⟩ : Lit n).toFormula := by
  cases hb : l.2 <;> simp only [encodeRawLit, Lit.toFormula, encodeBody, hb] <;> rfl

/-- `encodeRawClause c` agrees with `encodeBody` of `(rawClauseToClause n c).toFormula`. -/
theorem encodeRawClause_eq {n : Nat} (c : RawClause)
    (hc : c.all (fun l => decide (l.1 < n)) = true) :
    encodeRawClause c = encodeBody (rawClauseToClause n c).toFormula := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hl : l.1 < n := hc.1
      have hls := ih hc.2
      simp only [rawClauseToClause, List.filterMap_cons, rawLitToLit, hl, ↓reduceDIte,
        Option.toList_some, List.cons_append, Clause.toFormula, orFormula, encodeBody,
        encodeRawClause, encodeRawLit_eq l hl, hls, List.append_assoc]
      rfl

/-- `encodeRawCNF n cnf` agrees with `encodeFormula` of `(rawCNFToCNF n cnf).toFormula`. -/
theorem encodeRawCNF_eq {n : Nat} (cnf : RawCNF)
    (hcnf : cnf.all (fun c => c.all (fun l => decide (l.1 < n))) = true) :
    encodeRawCNF n cnf = encodeFormula (rawCNFToCNF n cnf).toFormula := by
  suffices h : ∀ cs : RawCNF,
      cs.all (fun c => c.all (fun l => decide (l.1 < n))) = true →
      encodeRawCNFBody cs = encodeBody (rawCNFToCNF n cs).toFormula by
    simp only [encodeRawCNF, encodeFormula, h cnf hcnf]
  intro cs hcs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hcs
      simp only [encodeRawCNFBody, rawCNFToCNF, List.map_cons, CNF.toFormula, encodeBody,
        encodeRawClause_eq c hcs.1, ih hcs.2, List.append_assoc]

/-- Evaluate a `RawLit` under an unbounded Boolean assignment `a : Nat → Bool`. -/
def rawLitEval (l : RawLit) (a : Nat → Bool) : Bool :=
  a l.1 == l.2

/-- Evaluate a `RawClause` under `a : Nat → Bool`. -/
def rawClauseEval (c : RawClause) (a : Nat → Bool) : Bool :=
  c.any (fun l => rawLitEval l a)

/-- Evaluate a `RawCNF` under `a : Nat → Bool`. -/
def rawCNFEval (cnf : RawCNF) (a : Nat → Bool) : Bool :=
  cnf.all (fun c => rawClauseEval c a)

/-- Raw clause evaluation matches typed `Clause.eval` when all variable indices are `< n`. -/
theorem rawClauseEval_eq {n : Nat} (c : RawClause) (a : Assignment n)
    (hc : c.all (fun l => decide (l.1 < n)) = true) :
    rawClauseEval c (fun k => if hk : k < n then a ⟨k, hk⟩ else false) =
      Clause.eval (rawClauseToClause n c) a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt : l.1 < n := hc.1
      unfold rawClauseToClause
      simp only [rawClauseEval, List.any_cons, rawLitEval, hlt, ↓reduceDIte,
        List.filterMap_cons, rawLitToLit, Clause.eval_cons, Lit.eval]
      exact congrArg (a ⟨l.1, hlt⟩ == l.2 || ·) (ih hc.2)

/-- Raw CNF evaluation matches typed `CNF.eval` when all variable indices are `< n`. -/
theorem rawCNFEval_eq {n : Nat} (cnf : RawCNF) (a : Assignment n)
    (hcnf : cnf.all (fun c => c.all (fun l => decide (l.1 < n))) = true) :
    rawCNFEval cnf (fun k => if hk : k < n then a ⟨k, hk⟩ else false) =
      CNF.eval (rawCNFToCNF n cnf) a := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hcnf
      simp only [rawCNFEval, List.all_cons, rawCNFToCNF, List.map_cons, CNF.eval]
      rw [rawClauseEval_eq c a hcnf.1]
      exact congrArg (Clause.eval (rawClauseToClause n c) a && ·) (ih hcnf.2)

/-- Soundness invariant for one RPN step: every clause pushed to the stack remains satisfied by any model `a` of `cnf`. -/
theorem evalResRPNStep_sound (n : Nat) (cnf : RawCNF) (a : Nat → Bool)
    (ha : rawCNFEval cnf a = true)
    (st : List RawClause × Bool) (step : RawResStep)
    (hinv : st.2 = true → ∀ c ∈ st.1, rawClauseEval c a = true) :
    (evalResRPNStep n cnf st step).2 = true →
      ∀ c ∈ (evalResRPNStep n cnf st step).1, rawClauseEval c a = true := by
  intro hok c hc
  dsimp only [evalResRPNStep] at hok hc
  cases hst2 : st.2 with
  | false => simp only [hst2, Bool.not_false, ↓reduceIte] at hok; cases hok
  | true =>
      simp only [hst2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok hc
      cases hkind : step.1 with
      | false =>
          simp only [hkind, Bool.not_false, ↓reduceIte] at hok hc
          split_ifs at hok hc with hmem
          · simp only [List.mem_cons] at hc
            rcases hc with rfl | hrest
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
              exact (List.all_eq_true.mp ha) _ hmem.1
            · exact hinv hst2 c hrest
      | true =>
          simp only [hkind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok hc
          split_ifs at hok hc with hwf
          cases hst1 : st.1 with
          | nil => simp only [hst1] at hok; cases hok
          | cons c₂ rest₂ =>
              cases rest₂ with
              | nil => simp only [hst1] at hok; cases hok
              | cons c₁ rest =>
                  simp only [hst1] at hok hc
                  split_ifs at hok hc with hcond
                  simp only [List.mem_cons] at hc
                  rcases hc with rfl | hrest
                  · have hc₁ := hinv hst2 c₁ (by rw [hst1]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                    have hc₂ := hinv hst2 c₂ (by rw [hst1]; exact List.mem_cons_self)
                    simp only [Bool.and_eq_true, decide_eq_true_eq, rawClauseSubExcept,
                      List.all_eq_true, Bool.or_eq_true] at hcond
                    obtain ⟨⟨⟨_, _⟩, hsub₁⟩, hsub₂⟩ := hcond
                    cases hav : a step.2.1 with
                    | false =>
                        obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp hc₁
                        rcases hsub₁ l hl with heq | hinc
                        · simp only [heq, rawLitEval, hav] at hlev; cases hlev
                        · exact List.any_eq_true.mpr ⟨l, hinc, hlev⟩
                    | true =>
                        obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp hc₂
                        rcases hsub₂ l hl with heq | hinc
                        · simp only [heq, rawLitEval, hav] at hlev; cases hlev
                        · exact List.any_eq_true.mpr ⟨l, hinc, hlev⟩
                  · exact hinv hst2 c (by rw [hst1]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))

/-- Unserialized RPN Tree-Resolution checker verifying variable bounds, formula match `encodeRawCNF n cnf = x`, and `checkResRPN`. -/
def checkTreeResRaw (x : Word) (n : Nat) (cnf : RawCNF) (steps : List RawResStep) : Bool :=
  cnf.all (fun c => c.all (fun l => decide (l.1 < n))) &&
    decide (encodeRawCNF n cnf = x) &&
    checkResRPN n cnf steps

/-- Soundness of `checkTreeResRaw`: acceptance guarantees `unSatWord x = true`. -/
theorem checkTreeResRaw_sound {x : Word} {n : Nat} {cnf : RawCNF} {steps : List RawResStep}
    (h : checkTreeResRaw x n cnf steps = true) :
    OptimalProofSystems.unSatWord x = true := by
  simp only [checkTreeResRaw, Bool.and_eq_true, decide_eq_true_eq, checkResRPN] at h
  obtain ⟨⟨hwf, hxeq⟩, hok, hstack⟩ := h
  rw [← hxeq, encodeRawCNF_eq cnf hwf]
  refine (CNF.unsat_iff_unSatWord (rawCNFToCNF n cnf)).mp fun a => ?_
  cases ha : CNF.eval (rawCNFToCNF n cnf) a with
  | false => rfl
  | true =>
      exfalso
      let a' : Nat → Bool := fun k => if hk : k < n then a ⟨k, hk⟩ else false
      have ha' : rawCNFEval cnf a' = true := by
        rw [rawCNFEval_eq (n := n) cnf a hwf]; exact ha
      have hfold : ∀ (ss : List RawResStep) (st : List RawClause × Bool),
          (st.2 = true → ∀ c ∈ st.1, rawClauseEval c a' = true) →
          (ss.foldl (evalResRPNStep n cnf) st).2 = true →
          ∀ c ∈ (ss.foldl (evalResRPNStep n cnf) st).1, rawClauseEval c a' = true := by
        intro ss
        induction ss with
        | nil => intro st hst; exact hst
        | cons s ss ih =>
            intro st hst
            exact ih (evalResRPNStep n cnf st s) (evalResRPNStep_sound n cnf a' ha' st s hst)
      have hnil := hfold steps ([], true) (fun _ _ hc => by cases hc) hok [] (by rw [hstack]; exact List.mem_cons_self)
      cases hnil

/-- Fold step splitting a unary-delimited bitstream into a list of `Nat` tokens. -/
def unaryTokStep (st : Nat × List Nat) (b : Bool) : Nat × List Nat :=
  if b then (st.1 + 1, st.2) else (0, st.1 :: st.2)

/-- Decode a bitstream of concatenated unary-encoded naturals back into `List Nat`. -/
def decodeUnaryTokens (xs : Word) : List Nat :=
  (xs.foldl unaryTokStep (0, [])).2.reverse

/-- Encode a `RawLit` as a token `≥ 2` (reserving `0` and `1` as delimiters). -/
def encLitTok (l : RawLit) : Nat :=
  (2 * l.1 + if l.2 then 1 else 0) + 2

/-- Encode a `RawClause` as a list of literal tokens. -/
def encClauseToks (c : RawClause) : List Nat := c.map encLitTok

/-- Encode a `RawCNF` as `1`-delimited clauses terminated by `0`. -/
def encCNFToks (cnf : RawCNF) : List Nat :=
  cnf.flatMap (fun c => encClauseToks c ++ [1]) ++ [0]

/-- Encode one `RawResStep` into delimited tokens (`0` for axiom push, `1, v` for resolution on `v`). -/
def encStepToks : RawResStep → List Nat
  | (false, _, c) => encClauseToks c ++ [0]
  | (true, v, c) => encClauseToks c ++ [1, v]

/-- Serialize `(n, cnf, steps)` into a single binary proof word via unary token encoding. -/
def encodeProofWord (n : Nat) (cnf : RawCNF) (steps : List RawResStep) : Word :=
  (n :: encCNFToks cnf ++ steps.flatMap encStepToks).flatMap unary

/-- State tuple for the single-pass token decoder `proofDecStep`. -/
abbrev ProofDecSt := Nat × (Nat × (RawClause × (RawCNF × List RawResStep)))

/-- Single-token transition of the RPN proof-word state-machine decoder. -/
def proofDecStep (st : ProofDecSt) (t : Nat) : ProofDecSt :=
  let n := st.2.1
  let cur := st.2.2.1
  let cnfR := st.2.2.2.1
  let stR := st.2.2.2.2
  match st.1 with
  | 0 => (1, t, cur, cnfR, stR)
  | 1 =>
      match t with
      | 0 => (2, n, [], cnfR, stR)
      | 1 => (1, n, [], cur.reverse :: cnfR, stR)
      | k + 2 => (1, n, (k / 2, decide (k % 2 = 1)) :: cur, cnfR, stR)
  | 2 =>
      match t with
      | 0 => (2, n, [], cnfR, (false, 0, cur.reverse) :: stR)
      | 1 => (3, n, cur, cnfR, stR)
      | k + 2 => (2, n, (k / 2, decide (k % 2 = 1)) :: cur, cnfR, stR)
  | _ => (2, n, [], cnfR, (true, t, cur.reverse) :: stR)

/-- Decode a binary proof word into `((n, cnf), steps)`. -/
def decodeProofWord (xs : Word) : (Nat × RawCNF) × List RawResStep :=
  let st := (decodeUnaryTokens xs).foldl proofDecStep (0, 0, [], [], [])
  ((st.2.1, st.2.2.2.1.reverse), st.2.2.2.2.reverse)

/-- Concrete binary-word Tree-Resolution proof checker `checkTreeResProof x pf`. -/
def checkTreeResProof (x pf : Word) : Bool :=
  let ((n, cnf), steps) := decodeProofWord pf
  checkTreeResRaw x n cnf steps

/-- Soundness of `checkTreeResProof`: acceptance certifies `OptimalProofSystems.unSatWord x = true`. -/
theorem checkTreeResProof_sound {x pf : Word} (h : checkTreeResProof x pf = true) :
    OptimalProofSystems.unSatWord x = true :=
  checkTreeResRaw_sound h

private theorem unaryTokStep_unary (t : Nat) (k : Nat) (acc : List Nat) (rest : Word) :
    (List.replicate t true ++ false :: rest).foldl unaryTokStep (k, acc) =
      rest.foldl unaryTokStep (0, (k + t) :: acc) := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
      simp only [List.replicate_succ, List.cons_append, List.foldl_cons, unaryTokStep, ↓reduceIte]
      have h := ih (k + 1)
      have hadd : k + 1 + t = k + (t + 1) := by omega
      rw [hadd] at h
      exact h

private theorem foldl_unaryTokStep_flatMap (ts acc : List Nat) (rest : Word) :
    (ts.flatMap unary ++ rest).foldl unaryTokStep (0, acc) =
      rest.foldl unaryTokStep (0, ts.reverse ++ acc) := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.flatMap_cons, List.reverse_cons]
      rw [unary, List.append_assoc (List.replicate t true ++ [false]),
        List.append_assoc (List.replicate t true) [false], List.singleton_append]
      have h1 := unaryTokStep_unary t 0 acc (ts.flatMap unary ++ rest)
      rw [Nat.zero_add] at h1
      rw [h1, ih (t :: acc), List.append_assoc]
      rfl

/-- `decodeUnaryTokens` is a left inverse to `List.flatMap unary`. -/
theorem decodeUnaryTokens_flatMap_unary (ts : List Nat) :
    decodeUnaryTokens (ts.flatMap unary) = ts := by
  dsimp only [decodeUnaryTokens]
  have h := foldl_unaryTokStep_flatMap ts [] []
  rw [List.append_nil] at h
  rw [h, List.append_nil]
  exact List.reverse_reverse ts

private theorem foldl_proofDecStep_clause (c : RawClause) (ph n : Nat)
    (cur : RawClause) (cnfR : RawCNF) (stR : List RawResStep)
    (hph : ph = 1 ∨ ph = 2) :
    (encClauseToks c).foldl proofDecStep (ph, n, cur, cnfR, stR) =
      (ph, n, c.reverse ++ cur, cnfR, stR) := by
  induction c generalizing cur with
  | nil => rfl
  | cons l ls ih =>
      simp only [encClauseToks, List.map_cons, List.foldl_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      have hdiv : (2 * l.1 + if l.2 then 1 else 0) / 2 = l.1 := by
        cases l.2
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        · simp only [↓reduceIte]; omega
      have hmod : decide ((2 * l.1 + if l.2 then 1 else 0) % 2 = 1) = l.2 := by
        cases l.2
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_mod_right]; rfl
        · simp only [↓reduceIte, Nat.mul_add_mod_self_left]; rfl
      rcases hph with rfl | rfl <;>
        (change (List.map encLitTok ls).foldl proofDecStep
            (_, n, ((2 * l.1 + if l.2 then 1 else 0) / 2,
              decide ((2 * l.1 + if l.2 then 1 else 0) % 2 = 1)) :: cur, cnfR, stR) = _
         rw [hdiv, hmod]
         exact ih (l :: cur))

/-- `decodeProofWord` is a left inverse to `encodeProofWord` on normalized axiom steps (`s.2.1 = 0`). -/
theorem decodeProofWord_encodeProofWord (n : Nat) (cnf : RawCNF) (steps : List RawResStep)
    (hsteps : ∀ s ∈ steps, s.1 = false → s.2.1 = 0) :
    decodeProofWord (encodeProofWord n cnf steps) = ((n, cnf), steps) := by
  dsimp only [decodeProofWord, encodeProofWord]
  rw [decodeUnaryTokens_flatMap_unary]
  simp only [List.cons_append, List.foldl_cons, List.foldl_append]
  change ((((encCNFToks cnf).foldl proofDecStep (1, n, [], [], []) |>
      fun st => (steps.flatMap encStepToks).foldl proofDecStep st).2.1,
      ((encCNFToks cnf).foldl proofDecStep (1, n, [], [], []) |>
        fun st => (steps.flatMap encStepToks).foldl proofDecStep st).2.2.2.1.reverse),
      ((encCNFToks cnf).foldl proofDecStep (1, n, [], [], []) |>
        fun st => (steps.flatMap encStepToks).foldl proofDecStep st).2.2.2.2.reverse) = ((n, cnf), steps)
  have hcnf : ∀ (cs : RawCNF) (cnfR : RawCNF),
      (cs.flatMap (fun c => encClauseToks c ++ [1])).foldl proofDecStep (1, n, [], cnfR, []) =
        (1, n, [], cs.reverse ++ cnfR, []) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c cs ih =>
        intro cnfR
        simp only [List.flatMap_cons, List.append_assoc, List.foldl_append, List.foldl_cons,
          List.foldl_nil, List.reverse_cons]
        rw [foldl_proofDecStep_clause c 1 n [] cnfR [] (Or.inl rfl), List.append_nil]
        change (cs.flatMap (fun c => encClauseToks c ++ [1])).foldl proofDecStep
            (1, n, [], c.reverse.reverse :: cnfR, []) = _
        rw [List.reverse_reverse, ih (c :: cnfR)]
        rfl
  have hencCnf : (encCNFToks cnf).foldl proofDecStep (1, n, [], [], []) = (2, n, [], cnf.reverse, []) := by
    dsimp only [encCNFToks]
    rw [List.foldl_append, hcnf cnf [], List.append_nil]
    rfl
  rw [hencCnf]
  dsimp only
  have hst : ∀ (ss : List RawResStep) (stR : List RawResStep),
      (∀ s ∈ ss, s.1 = false → s.2.1 = 0) →
      (ss.flatMap encStepToks).foldl proofDecStep (2, n, [], cnf.reverse, stR) =
        (2, n, [], cnf.reverse, ss.reverse ++ stR) := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s ss ih =>
        intro stR hs
        rcases s with ⟨b, v, c⟩
        have hs' : ∀ s' ∈ ss, s'.1 = false → s'.2.1 = 0 := fun s' hm => hs s' (List.mem_cons_of_mem _ hm)
        cases b with
        | false =>
            have hv0 : v = 0 := hs (false, v, c) List.mem_cons_self rfl
            subst hv0
            simp only [List.flatMap_cons, encStepToks, List.foldl_append, List.foldl_cons,
              List.foldl_nil, List.reverse_cons]
            rw [foldl_proofDecStep_clause c 2 n [] cnf.reverse stR (Or.inr rfl), List.append_nil]
            change (ss.flatMap encStepToks).foldl proofDecStep
                (2, n, [], cnf.reverse, (false, 0, c.reverse.reverse) :: stR) = _
            rw [List.reverse_reverse, ih _ hs', List.append_assoc]
            rfl
        | true =>
            simp only [List.flatMap_cons, encStepToks, List.foldl_append, List.foldl_cons,
              List.foldl_nil, List.reverse_cons]
            rw [foldl_proofDecStep_clause c 2 n [] cnf.reverse stR (Or.inr rfl), List.append_nil]
            change (ss.flatMap encStepToks).foldl proofDecStep
                (2, n, [], cnf.reverse, (true, v, c.reverse.reverse) :: stR) = _
            rw [List.reverse_reverse, ih _ hs', List.append_assoc]
            rfl
  rw [hst steps [] hsteps, List.append_nil, List.reverse_reverse, List.reverse_reverse]

/-- Forget the `Fin n` proof on a typed literal, yielding a `RawLit`. -/
def litToRaw {n : Nat} (l : Lit n) : RawLit := (l.var.val, l.sign)
/-- Convert a typed `Clause n` to a `RawClause`. -/
def clauseToRaw {n : Nat} (c : Clause n) : RawClause := c.map litToRaw
/-- Convert a typed `CNF n` to a `RawCNF`. -/
def cnfToRaw {n : Nat} (cnf : CNF n) : RawCNF := cnf.map clauseToRaw

/-- Post-order traversal compiling a `TreeResTree` into a list of `RawResStep` instructions. -/
def treeResToRPN {n : Nat} : TreeResTree n → List RawResStep
  | .leaf c => [(false, 0, clauseToRaw c)]
  | .resolve v c l r => treeResToRPN l ++ treeResToRPN r ++ [(true, v.val, clauseToRaw c)]

/-- The RPN step list produced by `treeResToRPN t` has length equal to `t.size`. -/
theorem treeResToRPN_length {n : Nat} (t : TreeResTree n) :
    (treeResToRPN t).length = t.size := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ l r ihL ihR =>
      simp only [treeResToRPN, List.length_append, List.length_cons, List.length_nil,
        TreeResTree.size, ihL, ihR]
      omega

private theorem rawClauseToClause_clauseToRaw {n : Nat} (c : Clause n) :
    rawClauseToClause n (clauseToRaw c) = c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [clauseToRaw, rawClauseToClause, List.map_cons, List.filterMap_cons,
        rawLitToLit, litToRaw, l.var.isLt, ↓reduceDIte, Option.toList_some, List.cons_append,
        List.nil_append]
      exact congrArg (l :: ·) ih

private theorem cnfToRaw_wf {n : Nat} (cnf : CNF n) :
    (cnfToRaw cnf).all (fun c => c.all (fun l => decide (l.1 < n))) = true := by
  refine List.all_eq_true.mpr fun rc hrc => List.all_eq_true.mpr fun rl hrl => ?_
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hrc
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hrl
  exact decide_eq_true l.var.isLt

private theorem encodeRawCNF_cnfToRaw {n : Nat} (cnf : CNF n) :
    encodeRawCNF n (cnfToRaw cnf) = encodeFormula (CNF.toFormula cnf) := by
  have hraw : rawCNFToCNF n (cnfToRaw cnf) = cnf := by
    induction cnf with
    | nil => rfl
    | cons c cs ih =>
        simp only [cnfToRaw, rawCNFToCNF, List.map_cons, rawClauseToClause_clauseToRaw]
        exact congrArg (c :: ·) ih
  rw [encodeRawCNF_eq (cnfToRaw cnf) (cnfToRaw_wf cnf), hraw]

private theorem treeResToRPN_foldl {n : Nat} (cnf : CNF n) (t : TreeResTree n)
    (ht : t.isValid cnf = true) (stk : List RawClause) :
    (treeResToRPN t).foldl (evalResRPNStep n (cnfToRaw cnf)) (stk, true) =
      (clauseToRaw t.rootClause :: stk, true) := by
  induction t generalizing stk with
  | leaf c =>
      have hc : c ∈ cnf := of_decide_eq_true ht
      have hrc : clauseToRaw c ∈ cnfToRaw cnf := List.mem_map.mpr ⟨c, hc, rfl⟩
      have hwf : (clauseToRaw c).all (fun l => decide (l.1 < n)) = true :=
        List.all_eq_true.mpr fun rl hrl => by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hrl; exact decide_eq_true l.var.isLt
      simp only [treeResToRPN, List.foldl_cons, List.foldl_nil, evalResRPNStep,
        Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, decide_eq_true hrc,
        hwf, Bool.and_self, TreeResTree.rootClause]
  | resolve v c l r ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, hltL⟩, hltR⟩, hsubL⟩, hsubR⟩ := ht
      simp only [treeResToRPN, List.foldl_append, ihL hlv stk, ihR hrv (clauseToRaw l.rootClause :: stk),
        List.foldl_cons, List.foldl_nil]
      have hwfC : (clauseToRaw c).all (fun rl => decide (rl.1 < n)) = true :=
        List.all_eq_true.mpr fun rl hrl => by
          obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hrl; exact decide_eq_true lt.var.isLt
      have hmL : (v.val, true) ∈ clauseToRaw l.rootClause :=
        List.mem_map.mpr ⟨⟨v, true⟩, hltL, rfl⟩
      have hmR : (v.val, false) ∈ clauseToRaw r.rootClause :=
        List.mem_map.mpr ⟨⟨v, false⟩, hltR, rfl⟩
      have hsL : rawClauseSubExcept (clauseToRaw l.rootClause) (clauseToRaw c) (v.val, true) = true := by
        refine List.all_eq_true.mpr fun rl hrl => ?_
        obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hrl
        rcases hsubL lt hlt with rfl | hinc
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (List.mem_map.mpr ⟨lt, hinc, rfl⟩)))
      have hsR : rawClauseSubExcept (clauseToRaw r.rootClause) (clauseToRaw c) (v.val, false) = true := by
        refine List.all_eq_true.mpr fun rl hrl => ?_
        obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hrl
        rcases hsubR lt hlt with rfl | hinc
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (List.mem_map.mpr ⟨lt, hinc, rfl⟩)))
      simp only [evalResRPNStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true v.isLt, hwfC, Bool.and_self, decide_eq_true hmL, decide_eq_true hmR,
        hsL, hsR]
      rfl

/-- **Completeness of the RPN Tree-Resolution Verifier:**
Every valid `TreeResProof cnf` compiles to a concrete proof word accepted by `checkTreeResProof`
with step count equal to `p.tree.size`. -/
theorem checkTreeResProof_complete {n : Nat} {cnf : CNF n} (p : TreeResProof cnf) :
    checkTreeResProof (encodeFormula (CNF.toFormula cnf))
      (encodeProofWord n (cnfToRaw cnf) (treeResToRPN p.tree)) = true ∧
    (treeResToRPN p.tree).length = p.tree.size := by
  have hsteps : ∀ s ∈ treeResToRPN p.tree, s.1 = false → s.2.1 = 0 := by
    suffices h : ∀ t : TreeResTree n, ∀ s ∈ treeResToRPN t, s.1 = false → s.2.1 = 0 from
      h p.tree
    intro t s hs hfalse
    induction t with
    | leaf c =>
        simp only [treeResToRPN, List.mem_singleton] at hs
        subst hs; rfl
    | resolve v c l r ihL ihR =>
        simp only [treeResToRPN, List.mem_append, List.mem_singleton] at hs
        rcases hs with (hm | hm) | rfl
        · exact ihL hm
        · exact ihR hm
        · cases hfalse
  refine ⟨?_, treeResToRPN_length p.tree⟩
  dsimp only [checkTreeResProof]
  rw [decodeProofWord_encodeProofWord n (cnfToRaw cnf) (treeResToRPN p.tree) hsteps]
  dsimp only [checkTreeResRaw, checkResRPN]
  rw [cnfToRaw_wf cnf, encodeRawCNF_cnfToRaw cnf, treeResToRPN_foldl cnf p.tree p.valid [],
    p.root_nil]
  simp only [clauseToRaw, List.map_nil, Bool.true_and, decide_true]

/-- Express `encodeRawClause` via `List.foldl` for trivial `Primrec`. -/
private theorem foldl_reverse_prepend {α β : Type} (g : α → List β) (init : List β) :
    ∀ l : List α, l.reverse.foldl (fun acc x => g x ++ acc) init =
      l.foldr (fun x acc => g x ++ acc) init
  | [] => rfl
  | x :: xs => by
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldr_cons, foldl_reverse_prepend g init xs]

private theorem encodeRawClause_eq_foldl (c : RawClause) :
    encodeRawClause c =
      c.reverse.foldl
        (fun acc l => [false, true, true, false, false, true] ++ encodeRawLit l ++ [false, true] ++ acc)
        [false, false] := by
  rw [foldl_reverse_prepend (fun l => [false, true, true, false, false, true] ++ encodeRawLit l ++ [false, true]) [false, false] c]
  induction c with
  | nil => rfl
  | cons l ls ih => simp only [encodeRawClause, List.foldr_cons, ih, List.append_assoc]

private theorem encodeRawCNFBody_eq_foldl (cnf : RawCNF) :
    encodeRawCNFBody cnf =
      cnf.reverse.foldl
        (fun acc c => [true, false] ++ encodeRawClause c ++ acc)
        [false, true, false, false] := by
  rw [foldl_reverse_prepend (fun c => [true, false] ++ encodeRawClause c) [false, true, false, false] cnf]
  induction cnf with
  | nil => rfl
  | cons c cs ih => simp only [encodeRawCNFBody, List.foldr_cons, ih, List.append_assoc]

private theorem encodeRawLit_primrec : Primrec encodeRawLit := by
  have h1 : Primrec (fun l : RawLit => [true, true, true] ++ unary l.1) :=
    Primrec.list_append.comp (Primrec.const [true, true, true])
      (SATCertificate.unary_primrec.comp Primrec.fst)
  have h0 : Primrec (fun l : RawLit => [false, true, true, true, true] ++ unary l.1) :=
    Primrec.list_append.comp (Primrec.const [false, true, true, true, true])
      (SATCertificate.unary_primrec.comp Primrec.fst)
  exact (Primrec.cond Primrec.snd h1 h0).of_eq fun l => by
    cases hb : l.2 <;> simp only [encodeRawLit, hb, Bool.cond_true, Bool.cond_false] <;> rfl

private theorem encodeRawClause_primrec : Primrec encodeRawClause := by
  have hstep : Primrec (fun p : Word × RawLit =>
      [false, true, true, false, false, true] ++ encodeRawLit p.2 ++ [false, true] ++ p.1) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.const [false, true, true, false, false, true])
          (encodeRawLit_primrec.comp Primrec.snd))
        (Primrec.const [false, true]))
      Primrec.fst
  exact (Primrec.list_foldl Primrec.list_reverse (Primrec.const [false, false])
    (hstep.comp Primrec.snd).to₂).of_eq fun c =>
    (encodeRawClause_eq_foldl c).symm

private theorem encodeRawCNF_primrec : Primrec₂ encodeRawCNF := by
  have hstep : Primrec (fun p : Word × RawClause =>
      [true, false] ++ encodeRawClause p.2 ++ p.1) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const [true, false])
        (encodeRawClause_primrec.comp Primrec.snd))
      Primrec.fst
  have hbody : Primrec encodeRawCNFBody :=
    (Primrec.list_foldl Primrec.list_reverse (Primrec.const [false, true, false, false])
      (hstep.comp Primrec.snd).to₂).of_eq fun cnf =>
      (encodeRawCNFBody_eq_foldl cnf).symm
  exact (Primrec.list_append.comp
    (SATCertificate.unary_primrec.comp Primrec.fst)
    (hbody.comp Primrec.snd)).to₂

private theorem primrec_list_all {α β : Type} [Primcodable α] [Primcodable β]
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
  | cons y ys ih =>
      intro b; simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

private theorem primrec_list_mem {α β : Type} [Primcodable α] [Primcodable β]
    [DecidableEq β] [BEq β] [LawfulBEq β]
    {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => decide (f x ∈ g x)) := by
  have hstep : Primrec (fun st : α × (Bool × β) => st.2.1 || decide (st.2.2 = f st.1)) :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.const true)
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
  | nil => intro b; simp only [List.foldl_nil, List.not_mem_nil, decide_false, Bool.or_false]
  | cons y ys ih =>
      intro b
      simp only [List.foldl_cons, ih, List.mem_cons]
      cases hdec : decide (y = f x) with
      | true =>
          have heq : y = f x := of_decide_eq_true hdec
          cases b <;> simp only [Bool.false_or, Bool.true_or, heq, true_or, decide_true]
      | false =>
          have hne : f x ≠ y := fun h => by subst h; simp only [decide_true] at hdec; cases hdec
          cases b <;> simp only [Bool.false_or, Bool.true_or, hne, false_or]

/-- Binary primitive-recursiveness of the concrete Tree-Resolution verifier `checkTreeResProof`. -/
theorem checkTreeResProof_primrec : Primrec₂ checkTreeResProof := by
  have h_and : ∀ {α : Type} [Primcodable α] {p q : α → Bool},
      Primrec p → Primrec q → Primrec (fun x => p x && q x) := fun {α _ p q} hp hq =>
    (Primrec.cond hp hq (Primrec.const false)).of_eq fun x => by cases p x <;> rfl
  have h_or : ∀ {α : Type} [Primcodable α] {p q : α → Bool},
      Primrec p → Primrec q → Primrec (fun x => p x || q x) := fun {α _ p q} hp hq =>
    (Primrec.cond hp (Primrec.const true) hq).of_eq fun x => by cases p x <;> rfl
  have h_not : ∀ {α : Type} [Primcodable α] {p : α → Bool},
      Primrec p → Primrec (fun x => !p x) := fun {α _ p} hp =>
    (Primrec.cond hp (Primrec.const false) (Primrec.const true)).of_eq fun x => by cases p x <;> rfl
  have hSubEx : Primrec (fun q : (RawClause × RawClause) × RawLit =>
      rawClauseSubExcept q.1.1 q.1.2 q.2) := by
    let Q := ((RawClause × RawClause) × RawLit) × RawLit
    exact (primrec_list_all (Primrec.fst.comp Primrec.fst)
      (h_or
        ((Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide :
          Primrec (fun x : Q => decide (x.2 = x.1.2)))
        (primrec_list_mem Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) :
          Primrec (fun x : Q => decide (x.2 ∈ x.1.1.2))))).of_eq fun _ => rfl
  have hStep : Primrec (fun p : (Nat × RawCNF) × ((List RawClause × Bool) × RawResStep) =>
      evalResRPNStep p.1.1 p.1.2 p.2.1 p.2.2) := by
    let P := (Nat × RawCNF) × ((List RawClause × Bool) × RawResStep)
    have pn : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
    have pcnf : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
    have pst1 : Primrec (fun p : P => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have pst2 : Primrec (fun p : P => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have pkind : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have pv : Primrec (fun p : P => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have pc : Primrec (fun p : P => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hfail : Primrec (fun _ : P => (([] : List RawClause), false)) := Primrec.const ([], false)
    have hwfC : Primrec (fun p : P => p.2.2.2.2.all (fun l => decide (l.1 < p.1.1))) :=
      primrec_list_all pc ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (pn.comp Primrec.fst)).decide)
    have hpush := Primrec.cond (h_and (primrec_list_mem pc pcnf) hwfC)
      ((Primrec.list_cons.comp pc pst1).pair (Primrec.const true)) hfail
    have hc2 := Primrec.option_getD.comp (Primrec.list_head?.comp pst1) (Primrec.const ([] : RawClause))
    have htl1 := Primrec.list_tail.comp pst1
    have hc1 := Primrec.option_getD.comp (Primrec.list_head?.comp htl1) (Primrec.const ([] : RawClause))
    have hrest := Primrec.list_tail.comp htl1
    have hlen2 := (Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp pst1)).decide
    have hvt := pv.pair (Primrec.const true)
    have hvf := pv.pair (Primrec.const false)
    have hok_res := h_and
      (h_and (h_and (primrec_list_mem hvt hc1) (primrec_list_mem hvf hc2))
        (hSubEx.comp ((hc1.pair pc).pair hvt)))
      (hSubEx.comp ((hc2.pair pc).pair hvf))
    have hinner := Primrec.cond (h_and hlen2 hok_res)
      ((Primrec.list_cons.comp pc hrest).pair (Primrec.const true)) hfail
    have hres_branch := Primrec.cond (h_and ((Primrec.nat_lt.comp pv pn).decide) hwfC) hinner hfail
    refine (Primrec.cond (h_not pst2) hfail
      (Primrec.cond (h_not pkind) hpush hres_branch)).of_eq fun p => ?_
    rcases p with ⟨⟨n, cnf⟩, ⟨⟨stk, ok⟩, ⟨kind, v, c⟩⟩⟩
    cases ok <;> cases kind
    · rfl
    · rfl
    · simp only [evalResRPNStep, Bool.not_true, Bool.false_eq_true, Bool.cond_false, Bool.not_false,
        Bool.cond_true, ↓reduceIte]
      cases _ : decide (c ∈ cnf) && c.all (fun l => decide (l.1 < n)) <;> rfl
    · simp only [evalResRPNStep, Bool.not_true, Bool.false_eq_true, Bool.cond_false, ↓reduceIte]
      cases decide (v < n) && c.all (fun l => decide (l.1 < n)) with
      | false => rfl
      | true =>
          cases stk with
          | nil => rfl
          | cons c2 r2 =>
              cases r2 with
              | nil => rfl
              | cons c1 rest =>
                  dsimp only [evalResRPNStep]
                  simp only [Bool.not_true, Bool.false_eq_true, Bool.cond_false, Bool.cond_eq_ite,
                    ↓reduceIte, List.length_cons, Nat.le_add_left 2 rest.length, decide_true,
                    Bool.true_and]
                  rfl
  have hCheckRes : Primrec (fun a : Nat × (RawCNF × List RawResStep) => checkResRPN a.1 a.2.1 a.2.2) := by
    have hfold := Primrec.list_foldl (Primrec.snd.comp Primrec.snd) (Primrec.const ([], true))
      (hStep.comp (((Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).comp Primrec.fst).pair Primrec.snd)).to₂
    exact (h_and (Primrec.snd.comp hfold)
      ((Primrec.eq.comp (Primrec.fst.comp hfold) (Primrec.const [[]])).decide)).of_eq fun _ => rfl
  have hCheckRaw : Primrec (fun a : Word × ((Nat × RawCNF) × List RawResStep) =>
      checkTreeResRaw a.1 a.2.1.1 a.2.1.2 a.2.2) := by
    let A := Word × ((Nat × RawCNF) × List RawResStep)
    have pn : Primrec (fun a : A => a.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have pcnf : Primrec (fun a : A => a.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hwfAll := primrec_list_all pcnf
      (primrec_list_all Primrec.snd ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (pn.comp (Primrec.fst.comp Primrec.fst))).decide))
    have heqX := (Primrec.eq.comp (encodeRawCNF_primrec.comp pn pcnf) (Primrec.fst : Primrec (fun a : A => a.1))).decide
    exact (h_and (h_and hwfAll heqX)
      (hCheckRes.comp (pn.pair (pcnf.pair (Primrec.snd.comp Primrec.snd))))).of_eq fun _ => rfl
  have hdecUnary : Primrec decodeUnaryTokens := by
    have hstep : Primrec (fun p : (Nat × List Nat) × Bool => unaryTokStep p.1 p.2) :=
      (Primrec.cond Primrec.snd
        ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)).pair (Primrec.snd.comp Primrec.fst))
        ((Primrec.const 0).pair (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))).of_eq
        fun ⟨⟨_, _⟩, b⟩ => by cases b <;> rfl
    exact Primrec.list_reverse.comp (Primrec.snd.comp
      (Primrec.list_foldl Primrec.id (Primrec.const (0, [])) (hstep.comp Primrec.snd).to₂))
  have hdecStep : Primrec₂ proofDecStep := by
    let P := ProofDecSt × Nat
    have pph : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
    have pn : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have pcur : Primrec (fun p : P => p.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have pcnfR : Primrec (fun p : P => p.1.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have pstR : Primrec (fun p : P => p.1.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have pt : Primrec (fun p : P => p.2) := Primrec.snd
    let mkSt {cph cn : P → Nat} {ccur : P → RawClause} {ccnfR : P → RawCNF} {cstR : P → List RawResStep}
        (hph : Primrec cph) (hn : Primrec cn) (hcur : Primrec ccur) (hcnfR : Primrec ccnfR) (hstR : Primrec cstR) :=
      hph.pair (hn.pair (hcur.pair (hcnfR.pair hstR)))
    let peq {f : P → Nat} (k : Nat) (hf : Primrec f) := (Primrec.eq.comp hf (Primrec.const k)).decide
    have ptm2 := Primrec.nat_sub.comp pt (Primrec.const 2)
    have plit := (Primrec.nat_div.comp ptm2 (Primrec.const 2)).pair (peq 1 (Primrec.nat_mod.comp ptm2 (Primrec.const 2)))
    have pcurRev := Primrec.list_reverse.comp pcur
    have nilC : Primrec (fun _ : P => ([] : RawClause)) := Primrec.const []
    have br1 := Primrec.cond (peq 0 pt) (mkSt (Primrec.const 2) pn nilC pcnfR pstR)
      (Primrec.cond (peq 1 pt) (mkSt (Primrec.const 1) pn nilC (Primrec.list_cons.comp pcurRev pcnfR) pstR)
        (mkSt (Primrec.const 1) pn (Primrec.list_cons.comp plit pcur) pcnfR pstR))
    have br2 := Primrec.cond (peq 0 pt)
      (mkSt (Primrec.const 2) pn nilC pcnfR (Primrec.list_cons.comp ((Primrec.const false).pair ((Primrec.const 0).pair pcurRev)) pstR))
      (Primrec.cond (peq 1 pt) (mkSt (Primrec.const 3) pn pcur pcnfR pstR)
        (mkSt (Primrec.const 2) pn (Primrec.list_cons.comp plit pcur) pcnfR pstR))
    have hstep : Primrec (fun p : ProofDecSt × Nat => proofDecStep p.1 p.2) := by
      refine (Primrec.cond (peq 0 pph) (mkSt (Primrec.const 1) pt pcur pcnfR pstR)
        (Primrec.cond (peq 1 pph) br1
          (Primrec.cond (peq 2 pph) br2 (mkSt (Primrec.const 2) pn nilC pcnfR
            (Primrec.list_cons.comp ((Primrec.const true).pair (pt.pair pcurRev)) pstR))))).of_eq
        fun ⟨⟨ph, n, cur, cnfR, stR⟩, t⟩ => ?_
      dsimp only [proofDecStep]
      rcases ph with _ | _ | _ | _ <;> [rfl; skip; skip; rfl] <;> (rcases t with _ | _ | k <;> rfl)
    exact hstep.to₂
  have hdec : Primrec decodeProofWord := by
    have hfold := Primrec.list_foldl hdecUnary (Primrec.const (0, 0, [], [], []))
      (hdecStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    exact ((Primrec.fst.comp (Primrec.snd.comp hfold)).pair
        (Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hfold)))))).pair
      (Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hfold)))))
  exact (hCheckRaw.comp (Primrec.fst.pair (hdec.comp Primrec.snd))).to₂

/-! ## Section 4: General Prover–Delayer Lower Bound & `PHP(n + 1, n)` Exponential Lower Bound -/

/-- General Pudlák–Impagliazzo (`2000`) Prover–Delayer game strategy for a CNF `cnf`. -/
structure DelayerStrategy {n : Nat} (cnf : CNF n) where
  State : Type
  assignOf : State → PartialAssign n
  pot : State → Nat
  Inv : State → Prop
  no_falsified : ∀ s, Inv s → 0 < pot s → CNF.hasFalsifiedClause (assignOf s) cnf = false
  move : ∀ s, Inv s → 0 < pot s → ∀ v : Fin n, (assignOf s) v = none →
    (∃ s₀, Inv s₀ ∧ assignOf s₀ = assignSet (assignOf s) v false ∧ pot s ≤ pot s₀) ∨
    (∃ s₁, Inv s₁ ∧ assignOf s₁ = assignSet (assignOf s) v true ∧ pot s ≤ pot s₁) ∨
    (∃ s₀ s₁, Inv s₀ ∧ Inv s₁ ∧
      assignOf s₀ = assignSet (assignOf s) v false ∧
      assignOf s₁ = assignSet (assignOf s) v true ∧
      pot s ≤ pot s₀ + 1 ∧ pot s ≤ pot s₁ + 1)

/-- **General Prover–Delayer DPLL Lower-Bound Theorem (Pudlák–Impagliazzo 2000):**
If a Delayer strategy starts at valid state `s` with potential `pot s`, every valid DPLL
refutation tree of `cnf` under `assignOf s` has at least `2 ^ (pot s)` leaves. -/
theorem prover_delayer_dpll_lower_bound {n : Nat} {cnf : CNF n}
    (D : DelayerStrategy cnf) (t : DPLLTree n) (s : D.State)
    (hs : D.Inv s) (ht : t.isValid cnf (D.assignOf s) = true) :
    2 ^ (D.pot s) ≤ t.leaves := by
  induction t generalizing s with
  | falsified c =>
      cases hpot : D.pot s with
      | zero => exact DPLLTree.one_le_leaves (DPLLTree.falsified c)
      | succ k =>
          exfalso
          simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at ht
          have hfalse : CNF.hasFalsifiedClause (D.assignOf s) cnf = true :=
            List.any_eq_true.mpr ⟨c, ht.1, ht.2⟩
          have hno := D.no_falsified s hs (by omega)
          rw [hfalse] at hno; cases hno
  | branch v l r ihL ihR =>
      cases hpot : D.pot s with
      | zero => exact (DPLLTree.branch v l r).one_le_leaves
      | succ k =>
          simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
          obtain ⟨⟨hnone, hlv⟩, hrv⟩ := ht
          rcases D.move s hs (by omega) v hnone with
            ⟨s₀, hs₀, ha₀, hp₀⟩ | ⟨s₁, hs₁, ha₁, hp₁⟩ | ⟨s₀, s₁, hs₀, hs₁, ha₀, ha₁, hp₀, hp₁⟩
          · have ih := ihL s₀ hs₀ (ha₀ ▸ hlv)
            have hpow := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : D.pot s ≤ D.pot s₀)
            rw [hpot] at hpow
            have hsum : 2 ^ (k + 1) ≤ l.leaves := Nat.le_trans hpow ih
            simp only [DPLLTree.leaves]; omega
          · have ih := ihR s₁ hs₁ (ha₁ ▸ hrv)
            have hpow := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : D.pot s ≤ D.pot s₁)
            rw [hpot] at hpow
            have hsum : 2 ^ (k + 1) ≤ r.leaves := Nat.le_trans hpow ih
            simp only [DPLLTree.leaves]; omega
          · have ih₀ := ihL s₀ hs₀ (ha₀ ▸ hlv)
            have ih₁ := ihR s₁ hs₁ (ha₁ ▸ hrv)
            have hk₀ : k ≤ D.pot s₀ := by omega
            have hk₁ : k ≤ D.pot s₁ := by omega
            have hp0 := Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hk₀) ih₀
            have hp1 := Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hk₁) ih₁
            have hsucc : 2 ^ D.pot s = 2 ^ k + 2 ^ k := by
              rw [hpot, Nat.pow_succ]; omega
            simp only [DPLLTree.leaves]; omega

/-- State of the `PHP(n + 1, n)` Delayer: partial assignment + list of split `(pigeon, hole)` pairs. -/
structure PHPState (n : Nat) where
  assign : PartialAssign ((n + 1) * n)
  splits : List (Fin (n + 1) × Fin n)

/-- Predicate asserting that pigeon `i` is matched to some hole `j` in partial assignment `ρ`. -/
def pigeonMatched {n : Nat} (ρ : PartialAssign ((n + 1) * n)) (i : Fin (n + 1)) : Prop :=
  ∃ j : Fin n, ρ (phpVar n i j) = some true

/-- Predicate asserting that hole `j` is occupied by some pigeon `i` in partial assignment `ρ`. -/
def holeUsed {n : Nat} (ρ : PartialAssign ((n + 1) * n)) (j : Fin n) : Prop :=
  ∃ i : Fin (n + 1), ρ (phpVar n i j) = some true

/-- Invariant for the `PHP(n + 1, n)` Delayer state: partial bijection consistency plus split-list coverage of all assigned variables. -/
def phpInv {n : Nat} (s : PHPState n) : Prop :=
  (∀ i j₁ j₂, s.assign (phpVar n i j₁) = some true →
    s.assign (phpVar n i j₂) = some true → j₁ = j₂) ∧
  (∀ i₁ i₂ j, s.assign (phpVar n i₁ j) = some true →
    s.assign (phpVar n i₂ j) = some true → i₁ = i₂) ∧
  (∀ i j, s.assign (phpVar n i j) = some true → (i, j) ∈ s.splits) ∧
  (∀ i j, s.assign (phpVar n i j) = some false →
    (i, j) ∈ s.splits ∨ pigeonMatched s.assign i ∨ holeUsed s.assign j)

/-- As long as `s.splits.length < n`, a valid `PHPState` falsifies no clause of `phpCNF n`. -/
theorem phpInv_no_falsified (n : Nat) (s : PHPState n) (hs : phpInv s)
    (hlt : s.splits.length < n) :
    (phpCNF n).hasFalsifiedClause s.assign = false := by
  obtain ⟨hrow, hcol, htrue_in, hfalse_cov⟩ := hs
  cases hhas : (phpCNF n).hasFalsifiedClause s.assign with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hhas
      simp only [phpCNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
        decide_eq_true_eq] at hc_mem
      rcases hc_mem with ⟨i, _, rfl⟩ | ⟨i₁, _, i₂, ⟨_, _⟩, j, _, rfl⟩
      · have htot_false : ∀ j : Fin n, s.assign (phpVar n i j) = some false := fun j =>
          (Clause.falsifiedBy_iff s.assign _).mp hc_fal ⟨phpVar n i j, true⟩
            (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        have hunmatched : ¬ pigeonMatched s.assign i := by
          rintro ⟨j, hj⟩
          rw [htot_false j] at hj
          cases hj
        have hholes : ∀ j ∈ List.finRange n, j ∈ s.splits.map Prod.snd := fun j _ => by
          rcases hfalse_cov i j (htot_false j) with hsp | hpm | ⟨i', hi'⟩
          · exact List.mem_map.mpr ⟨(i, j), hsp, rfl⟩
          · exact False.elim (hunmatched hpm)
          · exact List.mem_map.mpr ⟨(i', j), htrue_in i' j hi', rfl⟩
        have hle := nodup_length_le_of_subset (List.finRange n) (s.splits.map Prod.snd)
          (List.nodup_finRange n) hholes
        simp only [List.length_finRange, List.length_map] at hle
        omega
      · have hc := (Clause.falsifiedBy_iff s.assign _).mp hc_fal
        have h1 := hc ⟨phpVar n i₁ j, false⟩ List.mem_cons_self
        have h2 := hc ⟨phpVar n i₂ j, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [Bool.not_false] at h1 h2
        have heq := hcol i₁ i₂ j h1 h2
        subst heq
        omega

/-- Concrete Pudlák–Impagliazzo `DelayerStrategy` for `phpCNF n` with potential `n - s.splits.length`. -/
def phpDelayer (n : Nat) : DelayerStrategy (phpCNF n) where
  State := PHPState n
  assignOf := PHPState.assign
  pot s := n - s.splits.length
  Inv := phpInv
  no_falsified s hs hpos := phpInv_no_falsified n s hs (by omega)
  move s hs _ v hv := by
    let ij := decodePhpVar n v
    let i := ij.1
    let j := ij.2
    have hv_eq : phpVar n i j = v := phpVar_decodePhpVar n v
    obtain ⟨hrow, hcol, htrue_in, hfalse_cov⟩ := hs
    have hpres : ∀ (val : Bool) a b, s.assign (phpVar n a b) = some true →
        assignSet s.assign v val (phpVar n a b) = some true := fun val a b hab => by
      have hne : phpVar n a b ≠ v := by intro heq; rw [heq, hv] at hab; cases hab
      rw [assignSet_ne _ hne]; exact hab
    have h_false_inv : ∀ (sp' : List (Fin (n + 1) × Fin n)),
        (∀ x ∈ s.splits, x ∈ sp') →
        ((i, j) ∈ sp' ∨ pigeonMatched (assignSet s.assign v false) i ∨
          holeUsed (assignSet s.assign v false) j) →
        phpInv ⟨assignSet s.assign v false, sp'⟩ := by
      intro sp' hsub hcov_new
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b₁ b₂ hb₁ hb₂
        dsimp only at hb₁ hb₂
        have hne₁ : phpVar n a b₁ ≠ v := fun heq => by rw [heq, assignSet_self] at hb₁; cases hb₁
        have hne₂ : phpVar n a b₂ ≠ v := fun heq => by rw [heq, assignSet_self] at hb₂; cases hb₂
        rw [assignSet_ne _ hne₁] at hb₁; rw [assignSet_ne _ hne₂] at hb₂; exact hrow a b₁ b₂ hb₁ hb₂
      · intro a₁ a₂ b ha₁ ha₂
        dsimp only at ha₁ ha₂
        have hne₁ : phpVar n a₁ b ≠ v := fun heq => by rw [heq, assignSet_self] at ha₁; cases ha₁
        have hne₂ : phpVar n a₂ b ≠ v := fun heq => by rw [heq, assignSet_self] at ha₂; cases ha₂
        rw [assignSet_ne _ hne₁] at ha₁; rw [assignSet_ne _ hne₂] at ha₂; exact hcol a₁ a₂ b ha₁ ha₂
      · intro a b hab
        dsimp only at hab
        have hne : phpVar n a b ≠ v := by
          intro heq; rw [heq, assignSet_self] at hab; cases hab
        rw [assignSet_ne _ hne] at hab
        exact hsub _ (htrue_in a b hab)
      · intro a b hab
        dsimp only at hab ⊢
        by_cases e : phpVar n a b = v
        · rw [← hv_eq] at e
          obtain ⟨rfl, rfl⟩ := phpVar_inj e
          exact hcov_new
        · rw [assignSet_ne _ e] at hab
          rcases hfalse_cov a b hab with hsp | ⟨b', hb'⟩ | ⟨a', ha'⟩
          · exact Or.inl (hsub _ hsp)
          · exact Or.inr (Or.inl ⟨b', hpres false a b' hb'⟩)
          · exact Or.inr (Or.inr ⟨a', hpres false a' b ha'⟩)
    cases hpm : (List.finRange n).find? (fun j' => s.assign (phpVar n i j') == some true) with
    | some b' =>
        have hb' : s.assign (phpVar n i b') = some true :=
          beq_iff_eq.mp (List.find?_some (p := fun j' => s.assign (phpVar n i j') == some true) hpm)
        left
        refine ⟨⟨assignSet s.assign v false, s.splits⟩, h_false_inv s.splits (fun _ h => h) ?_, rfl, Nat.le_refl _⟩
        have hne : phpVar n i b' ≠ v := by intro heq; rw [heq, hv] at hb'; cases hb'
        exact Or.inr (Or.inl ⟨b', by rw [assignSet_ne _ hne]; exact hb'⟩)
    | none =>
        have hnpm : ¬ pigeonMatched s.assign i := fun ⟨b', hb'⟩ => by
          have hf := List.find?_eq_none.mp hpm b' (List.mem_finRange b')
          exact absurd (beq_iff_eq.mpr hb') hf
        cases hhu : (List.finRange (n + 1)).find? (fun i' => s.assign (phpVar n i' j) == some true) with
        | some a' =>
            have ha' : s.assign (phpVar n a' j) = some true :=
              beq_iff_eq.mp (List.find?_some (p := fun i' => s.assign (phpVar n i' j) == some true) hhu)
            left
            refine ⟨⟨assignSet s.assign v false, s.splits⟩, h_false_inv s.splits (fun _ h => h) ?_, rfl, Nat.le_refl _⟩
            have hne : phpVar n a' j ≠ v := by intro heq; rw [heq, hv] at ha'; cases ha'
            exact Or.inr (Or.inr ⟨a', by rw [assignSet_ne _ hne]; exact ha'⟩)
        | none =>
            have hnhu : ¬ holeUsed s.assign j := fun ⟨a', ha'⟩ => by
              have hf := List.find?_eq_none.mp hhu a' (List.mem_finRange a')
              exact absurd (beq_iff_eq.mpr ha') hf
            right; right
            let s₀ : PHPState n := ⟨assignSet s.assign v false, (i, j) :: s.splits⟩
            let s₁ : PHPState n := ⟨assignSet s.assign v true, (i, j) :: s.splits⟩
            have hs₀ : phpInv s₀ :=
              h_false_inv ((i, j) :: s.splits) (fun _ h => List.mem_cons_of_mem _ h) (Or.inl List.mem_cons_self)
            have hs₁ : phpInv s₁ := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro a b₁ b₂ hb₁ hb₂
                dsimp only [s₁] at hb₁ hb₂
                by_cases e₁ : phpVar n a b₁ = v
                · by_cases e₂ : phpVar n a b₂ = v
                  · rw [← e₁] at e₂; exact (phpVar_inj e₂).2.symm
                  · rw [← hv_eq] at e₁; obtain ⟨rfl, rfl⟩ := phpVar_inj e₁
                    rw [assignSet_ne _ e₂] at hb₂; exact False.elim (hnpm ⟨b₂, hb₂⟩)
                · by_cases e₂ : phpVar n a b₂ = v
                  · rw [← hv_eq] at e₂; obtain ⟨rfl, rfl⟩ := phpVar_inj e₂
                    rw [assignSet_ne _ e₁] at hb₁; exact False.elim (hnpm ⟨b₁, hb₁⟩)
                  · rw [assignSet_ne _ e₁] at hb₁; rw [assignSet_ne _ e₂] at hb₂; exact hrow a b₁ b₂ hb₁ hb₂
              · intro a₁ a₂ b ha₁ ha₂
                dsimp only [s₁] at ha₁ ha₂
                by_cases e₁ : phpVar n a₁ b = v
                · by_cases e₂ : phpVar n a₂ b = v
                  · rw [← e₁] at e₂; exact (phpVar_inj e₂).1.symm
                  · rw [← hv_eq] at e₁; obtain ⟨rfl, rfl⟩ := phpVar_inj e₁
                    rw [assignSet_ne _ e₂] at ha₂; exact False.elim (hnhu ⟨a₂, ha₂⟩)
                · by_cases e₂ : phpVar n a₂ b = v
                  · rw [← hv_eq] at e₂; obtain ⟨rfl, rfl⟩ := phpVar_inj e₂
                    rw [assignSet_ne _ e₁] at ha₁; exact False.elim (hnhu ⟨a₁, ha₁⟩)
                  · rw [assignSet_ne _ e₁] at ha₁; rw [assignSet_ne _ e₂] at ha₂; exact hcol a₁ a₂ b ha₁ ha₂
              · intro a b hab
                dsimp only [s₁] at hab ⊢
                by_cases e : phpVar n a b = v
                · rw [← hv_eq] at e; obtain ⟨rfl, rfl⟩ := phpVar_inj e; exact List.mem_cons_self
                · rw [assignSet_ne _ e] at hab; exact List.mem_cons_of_mem _ (htrue_in a b hab)
              · intro a b hab
                dsimp only [s₁] at hab ⊢
                have hne : phpVar n a b ≠ v := by intro heq; rw [heq, assignSet_self] at hab; cases hab
                rw [assignSet_ne _ hne] at hab
                rcases hfalse_cov a b hab with hsp | ⟨b', hb'⟩ | ⟨a', ha'⟩
                · exact Or.inl (List.mem_cons_of_mem _ hsp)
                · exact Or.inr (Or.inl ⟨b', hpres true a b' hb'⟩)
                · exact Or.inr (Or.inr ⟨a', hpres true a' b ha'⟩)
            refine ⟨s₀, s₁, hs₀, hs₁, rfl, rfl, ?_, ?_⟩ <;>
              · simp only [s₀, s₁, List.length_cons]; omega

/-- **Exponential DPLL Lower Bound for `PHP(n + 1, n)`:**
Every valid DPLL refutation tree of `phpCNF n` has at least `2 ^ n` (hence `2 ^ (n / 2)`) leaves. -/
theorem php_dpll_exp_lower_bound (n : Nat) (d : DPLLTree ((n + 1) * n))
    (hd : d.isValid (phpCNF n) (emptyAssign ((n + 1) * n)) = true) :
    2 ^ n ≤ d.leaves ∧ 2 ^ (n / 2) ≤ d.leaves := by
  let s₀ : PHPState n := ⟨emptyAssign ((n + 1) * n), []⟩
  have hs₀ : (phpDelayer n).Inv s₀ :=
    ⟨(fun _ _ _ h => by cases h),
     (fun _ _ _ h => by cases h),
     (fun _ _ h => by cases h),
     (fun _ _ h => by cases h)⟩
  have hge := prover_delayer_dpll_lower_bound (phpDelayer n) d s₀ hs₀ hd
  simp only [phpDelayer, s₀, List.length_nil, Nat.sub_zero] at hge
  exact ⟨hge, Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.div_le_self n 2)) hge⟩

/-- **Exponential Tree-Resolution Lower Bound for `PHP(n + 1, n)`:**
Every valid Tree-Like Resolution refutation of `phpCNF n` has `≥ 2 ^ n` (and `≥ 2 ^ (n / 2)`)
leaves and size `≥ 2 ^ n`. -/
theorem php_tree_resolution_exp_lower_bound (n : Nat) (t : TreeResTree ((n + 1) * n))
    (ht : t.isValid (phpCNF n) = true) (hnil : t.rootClause = []) :
    2 ^ n ≤ t.leaves ∧ 2 ^ (n / 2) ≤ t.leaves ∧ 2 ^ n ≤ t.size := by
  have hf : t.rootClause.falsifiedBy (emptyAssign ((n + 1) * n)) = true := by
    rw [hnil]; rfl
  have hd := treeResToDPLL_valid t (emptyAssign ((n + 1) * n)) ht hf
  obtain ⟨h2n, h2half⟩ := php_dpll_exp_lower_bound n (treeResToDPLL t (emptyAssign _)) hd
  have hle := treeResToDPLL_leaves_le t (emptyAssign ((n + 1) * n))
  have h1 := Nat.le_trans h2n hle
  have h2 := Nat.le_trans h2half hle
  exact ⟨h1, h2, Nat.le_trans h1 t.leaves_le_size⟩

/-! ## Section 5: Unconditional Infinite Bellman `hasLocalDefect` Lower Bounds -/

/-- Tautology-padded echo formula uniting `GrandBarrierSynthesis.tautFormulaAt` with
`BinaryCrossingLowerBound.echoFormula`. -/
def paddedEchoFormula (N₀ m : Nat) (a b : Word) : Formula m :=
  .conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ m) (echoFormula m (m ^ 2) a b)

/-- Left segment of the encoded `paddedEchoFormula N₀ m a b` (including `tautBody N₀` length padding). -/
def paddedEchoLeftWord (N₀ m : Nat) (a : Word) : Word :=
  unary m ++ [true, false] ++ PNP.GrandBarrierSynthesis.tautBody N₀ ++
    [true, false, true, false] ++ encodeBody (assignBlock m a)

private theorem tautBody_length_eq (N₀ : Nat) :
    (PNP.GrandBarrierSynthesis.tautBody N₀).length = 4 * N₀ + 4 := by
  have hlen : ∀ (k : Nat) (f : Formula 0),
      (encodeBody (PNP.GrandBarrierSynthesis.iterNeg k f)).length = 2 * k + (encodeBody f).length := by
    intro k f
    induction k with
    | zero => simp only [PNP.GrandBarrierSynthesis.iterNeg]; omega
    | succ k ih =>
        simp only [PNP.GrandBarrierSynthesis.iterNeg, encodeBody, List.length_append,
          List.length_cons, List.length_nil, ih]
        omega
  dsimp only [PNP.GrandBarrierSynthesis.tautBody, PNP.GrandBarrierSynthesis.tautFormula]
  rw [hlen (2 * N₀ + 1) .falsum]
  simp only [encodeBody, List.length_cons, List.length_nil]
  omega

private theorem encodeBody_tautFormulaAt_eq (N₀ m : Nat) :
    encodeBody (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ m) =
      PNP.GrandBarrierSynthesis.tautBody N₀ := by
  dsimp only [PNP.GrandBarrierSynthesis.tautBody, PNP.GrandBarrierSynthesis.tautFormula,
    PNP.GrandBarrierSynthesis.tautFormulaAt]
  induction (2 * N₀ + 1) with
  | zero => rfl
  | succ k ih => simp only [PNP.GrandBarrierSynthesis.iterNeg, encodeBody, ih]

private theorem tautFormulaAt_restrict_eq (N₀ m : Nat) (b : Bool) :
    (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ (m + 1)).restrict b =
      PNP.GrandBarrierSynthesis.tautFormulaAt N₀ m := by
  dsimp only [PNP.GrandBarrierSynthesis.tautFormulaAt]
  induction (2 * N₀ + 1) with
  | zero => rfl
  | succ k ih => simp only [PNP.GrandBarrierSynthesis.iterNeg, Formula.restrict, ih]

private theorem sat_tautFormulaAt_eq (N₀ m : Nat) :
    sat (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ m) = true := by
  induction m with
  | zero => exact PNP.GrandBarrierSynthesis.sat_tautFormula N₀
  | succ m ih =>
      simp only [sat, tautFormulaAt_restrict_eq]
      rw [ih]; rfl

/-- Exact concatenation decomposition of `encodeFormula (paddedEchoFormula N₀ m a b)` into left, spacer, and right words. -/
theorem encodeFormula_paddedEcho (N₀ m : Nat) (a b : Word) :
    encodeFormula (paddedEchoFormula N₀ m a b) =
      paddedEchoLeftWord N₀ m a ++ echoSpacerWord (m ^ 2) ++ echoRightWord m b := by
  have hsp : encodeBody (spacerFormula (m := m) (m ^ 2)) = echoSpacerWord (m ^ 2) := by
    dsimp only [echoSpacerWord]
    induction (m ^ 2) with
    | zero => rfl
    | succ k ih => simp only [spacerFormula, encodeBody, ih]
  simp only [encodeFormula, paddedEchoFormula, paddedEchoLeftWord, echoFormula, encodeBody,
    encodeBody_tautFormulaAt_eq, hsp, echoRightWord, List.append_assoc]
  rfl

/-- Exact bit-length of `paddedEchoLeftWord N₀ m a`, independent of `a`. -/
theorem paddedEchoLeftWord_length (N₀ m : Nat) (a : Word) :
    (paddedEchoLeftWord N₀ m a).length = m + 1 + 2 + (4 * N₀ + 4) + 4 + assignBlockLen m := by
  simp only [paddedEchoLeftWord, List.length_append, unary_length, List.length_cons,
    List.length_nil, tautBody_length_eq, encodeBody_assignBlock_length]

/-- Explicit upper bound `4 * N₀ + 10 + 10 * m ^ 2` on the encoded length of `paddedEchoFormula N₀ m a b` for `m ≥ 30`. -/
theorem paddedEcho_length_le (N₀ m : Nat) (hm : 30 ≤ m) (a b : Word) :
    (encodeFormula (paddedEchoFormula N₀ m a b)).length ≤ 4 * N₀ + 10 + 10 * m ^ 2 := by
  rw [encodeFormula_paddedEcho, List.length_append, List.length_append,
    paddedEchoLeftWord_length, echoSpacerWord_length, echoRightWord_length]
  have hA := assignBlockLen_le m
  have hMul : m * (m + 12) = m ^ 2 + 12 * m := by
    rw [Nat.mul_add, Nat.pow_two, Nat.mul_comm m 12]
  have h26 : 26 * m ≤ m ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right m (by omega)
  omega

/-- On length-`m` blocks `a, b`, `paddedEchoFormula N₀ m a b` is satisfiable iff `a = b`. -/
theorem sat_paddedEcho {N₀ m : Nat} {a b : Word} (ha : a.length = m) (hb : b.length = m) :
    sat (paddedEchoFormula N₀ m a b) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  rw [sat_iff_satisfiable]
  have hsatE : Satisfiable (echoFormula m (m ^ 2) a b) ↔ decide (a = b) = true := by
    rw [← sat_iff_satisfiable, ← satWord_encodeFormula_cf, satWord_echoFormula_eq ha hb]
  have ht : ∀ env : Assignment m, (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ m).eval env = true := by
    intro env
    have heval : ∀ (k : Nat) (f : Formula m) (e : Assignment m),
        (PNP.GrandBarrierSynthesis.iterNeg k f).eval e = ((k % 2 == 1) != f.eval e) := by
      intro k
      induction k with
      | zero => intro f e; dsimp [PNP.GrandBarrierSynthesis.iterNeg]; cases f.eval e <;> rfl
      | succ k ih =>
          intro f e
          simp only [PNP.GrandBarrierSynthesis.iterNeg, Formula.eval, ih]
          have hmod : (k + 1) % 2 = 1 - k % 2 := by omega
          rw [hmod]
          cases Nat.mod_two_eq_zero_or_one k with
          | inl h0 => rw [h0]; cases f.eval e <;> rfl
          | inr h1 => rw [h1]; cases f.eval e <;> rfl
    dsimp only [PNP.GrandBarrierSynthesis.tautFormulaAt]
    rw [heval (2 * N₀ + 1) .falsum env]
    have hodd : (2 * N₀ + 1) % 2 = 1 := by omega
    simp only [hodd, beq_self_eq_true, Formula.eval, Bool.true_bne, Bool.not_false]
  constructor
  · rintro ⟨env, henv⟩
    simp only [paddedEchoFormula, Formula.eval, Bool.and_eq_true] at henv
    exact hsatE.mp ⟨env, henv.2⟩
  · intro hdec
    obtain ⟨env, henv⟩ := hsatE.mpr hdec
    exact ⟨env, by simp only [paddedEchoFormula, Formula.eval, ht env, henv, Bool.and_self]⟩

private theorem encodeFormula_conj_tautAt_ge (N₀ n : Nat) (f : Formula n) :
    N₀ ≤ (encodeFormula (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) f)).length := by
  have hlen := tautBody_length_eq N₀
  simp only [encodeFormula, encodeBody, encodeBody_tautFormulaAt_eq, List.length_append]
  omega

private theorem evalAt_taut_correct_bounded (evalFn : BoundedCandidate) (N₀ M : Nat)
    (hloc_all : ∀ (n : Nat) (f : Formula n),
      (encodeFormula (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) f)).length ≤ M →
      localTest evalFn (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) f) = true) :
    ∀ (n : Nat) (f : Formula n),
      (encodeFormula (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) f)).length ≤ M →
      evalFn n (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) f) = some (sat f) := by
  intro n
  induction n with
  | zero =>
      intro f hleM
      have h0 := (localTest_zero_iff evalFn (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ 0) f)).mp
        (hloc_all 0 f hleM)
      have ht0 : (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ 0).eval Fin.elim0 = true :=
        sat_tautFormulaAt_eq N₀ 0
      simpa only [sat, Formula.eval, ht0, Bool.true_and] using h0
  | succ n ih =>
      intro f hleM
      obtain ⟨r₀, r₁, hr₀, hr₁, hres⟩ :=
        (localTest_succ_iff evalFn n (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ (n + 1)) f)).mp
          (hloc_all (n + 1) f hleM)
      have hlt0 := encodeFormula_restrict_length_lt (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ (n + 1)) f) false
      have hlt1 := encodeFormula_restrict_length_lt (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ (n + 1)) f) true
      have hrst0 : (Formula.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ (n + 1)) f).restrict false =
          .conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) (f.restrict false) := by
        simp only [Formula.restrict, tautFormulaAt_restrict_eq]
      have hrst1 : (Formula.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ (n + 1)) f).restrict true =
          .conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) (f.restrict true) := by
        simp only [Formula.restrict, tautFormulaAt_restrict_eq]
      rw [hrst0] at hr₀ hlt0
      rw [hrst1] at hr₁ hlt1
      have e₀ := hr₀.symm.trans (ih (f.restrict false) (Nat.le_trans (Nat.le_of_lt hlt0) hleM))
      have e₁ := hr₁.symm.trans (ih (f.restrict true) (Nat.le_trans (Nat.le_of_lt hlt1) hleM))
      cases Option.some.inj e₀; cases Option.some.inj e₁
      exact hres

/-- Finite-length local-defect-freeness up to `M` guarantees exact `tautFormulaAt N₀`-padded
`sat` evaluation for all formulas whose padded encoding has length `≤ M`. -/
theorem localDefectFree_taut_correct_bounded {w N₀ M : Nat}
    (hw : ∀ xs : Word, N₀ ≤ xs.length → xs.length ≤ M → hasLocalDefect w xs = false) :
    ∀ (n : Nat) (f : Formula n),
      (encodeFormula (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) f)).length ≤ M →
      CodedClockedFamily.run w (encodeFormula (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) f)) =
        some (sat f) :=
  evalAt_taut_correct_bounded (candidateRun w) N₀ M fun n f hleM => by
    have hnd := hw _ (encodeFormula_conj_tautAt_ge N₀ n f) hleM
    cases hlt : localTest (candidateRun w) (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) f) with
    | true => rfl
    | false =>
        have htrue := (hasLocalDefect_iff w _).mpr
          (Or.inr ⟨n, _, decodeFormula_encodeFormula _, hlt⟩)
        rw [hnd] at htrue; cases htrue

/-- Computable finite enumeration of all binary words of length in `[N₀, M]`. -/
def wordsInRange (N₀ M : Nat) : List Word :=
  (List.range (M + 1 - N₀)).flatMap (fun d => wordsOfLen (N₀ + d))

/-- Every word with length in `[N₀, M]` belongs to `wordsInRange N₀ M`. -/
theorem mem_wordsInRange {N₀ M : Nat} {xs : Word}
    (hge : N₀ ≤ xs.length) (hle : xs.length ≤ M) : xs ∈ wordsInRange N₀ M := by
  refine List.mem_flatMap.mpr ⟨xs.length - N₀, List.mem_range.mpr (by omega), ?_⟩
  rw [mem_wordsOfLen_iff]
  omega

/-- Every word in `wordsInRange N₀ M` has length between `N₀` and `M`. -/
theorem wordsInRange_bounds {N₀ M : Nat} {xs : Word} (h : xs ∈ wordsInRange N₀ M) :
    N₀ ≤ xs.length ∧ xs.length ≤ M := by
  obtain ⟨d, hd, hmem⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at hd
  rw [mem_wordsOfLen_iff] at hmem
  omega

private theorem find_wordsInRange_or_all_false (P : Word → Bool) (N₀ M : Nat) :
    (∃ xs, N₀ ≤ xs.length ∧ xs.length ≤ M ∧ P xs = true) ∨
      (∀ xs, N₀ ≤ xs.length → xs.length ≤ M → P xs = false) := by
  cases hf : (wordsInRange N₀ M).find? P with
  | some xs =>
      have hb := wordsInRange_bounds (List.mem_of_find?_eq_some hf)
      exact Or.inl ⟨xs, hb.1, hb.2, List.find?_some hf⟩
  | none =>
      refine Or.inr fun xs hge hle => ?_
      have hf' := List.find?_eq_none.mp hf xs (mem_wordsInRange hge hle)
      cases hres : P xs with
      | false => rfl
      | true => exact absurd hres hf'

/-- Crossing-sequence contradiction: no 1-tape `BinaryMachine.Program` `p` running within the
crossing fuel budget can decide `paddedEchoFormula N₀ m a b` on all length-`m` word pairs `(a, b)`. -/
private theorem paddedEcho_diagonal_absurd (p : BinaryMachine.Program)
    (clock : Nat → Nat) (N₀ m : Nat) (hm30 : 30 ≤ m)
    (hclock : ∀ L : Nat, L ≤ 4 * N₀ + 10 + 10 * m ^ 2 →
      clock L ≤ (6 * m ^ 2 + 4) * (m / (2 * (Nat.log2 (p.length + 1) + 1))))
    (hcorrect : ∀ a ∈ wordsOfLen m, ∀ b ∈ wordsOfLen m,
      BinaryMachine.evaluate p (encodeFormula (paddedEchoFormula N₀ m a b))
        (clock (encodeFormula (paddedEchoFormula N₀ m a b)).length) = some (decide (a = b))) :
    False := by
  let B := Nat.log2 (p.length + 1) + 1
  let W := 6 * m ^ 2 + 4
  let F := W * (m / (2 * B))
  have hmW : 1 ≤ W := by dsimp only [W]; omega
  have hmSq1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
  have hcard : 2 * W * (p.length + 1) ^ (F / W) < 2 ^ m := by
    apply crossing_card_lt_pow2 hm30 (by dsimp only [W]; omega)
    dsimp only [F]; rw [Nat.mul_div_cancel_left _ hmW]
  have hnot := crossing_diagonal_refutation p m
    (m + 1 + 2 + (4 * N₀ + 4) + 4 + assignBlockLen m) W F
    (by omega) hmW (paddedEchoLeftWord N₀ m) (echoRightWord m) (echoSpacerWord (m ^ 2))
    (fun a _ => paddedEchoLeftWord_length N₀ m a) (echoSpacerWord_length (m ^ 2)) hcard
  apply hnot
  intro a ha b hb
  have hlen_le := paddedEcho_length_le N₀ m hm30 a b
  have hfuel : clock (encodeFormula (paddedEchoFormula N₀ m a b)).length ≤ F := hclock _ hlen_le
  have hmono := OptimalProofSystems.evaluate_mono_fuel hfuel (hcorrect a ha b hb)
  rwa [encodeFormula_paddedEcho] at hmono

/-- **Unconditional Infinite Local-Defect Theorem (`linear_and_const_clocked_infinite_local_defects`):**
For every candidate `w : Nat` with clock exponent `k ≤ 1` (`k = 0` constant-time or `k = 1`
linear-time `BinaryMachine`) and every length threshold `N₀ : Nat`, there exists an explicit
word `xs` with `N₀ ≤ xs.length` where `w` suffers a local `≤ 3`-query Bellman defect
(`hasLocalDefect w xs = true`), and both `defectCandidates xs` (`≤ 3` queries) and
`gstRefuterCandidates w xs.length` catch `w`. -/
theorem linear_and_const_clocked_infinite_local_defects (w : Nat) (hk : defectExp w ≤ 1)
    (N₀ : Nat) :
    ∃ xs : Word, N₀ ≤ xs.length ∧ hasLocalDefect w xs = true ∧
      (defectCandidates xs).length ≤ 3 ∧
      (∃ y ∈ defectCandidates xs, y.length ≤ xs.length ∧
        CodedClockedFamily.run w y ≠ some (satWord y)) ∧
      (∃ y ∈ gstRefuterCandidates w xs.length,
        y.length ≤ (defectFormulaWord w xs.length).length ∧
        CodedClockedFamily.run w y ≠ some (satWord y)) := by
  let p := defectProg w
  let c := defectCoeff w
  let B := Nat.log2 (p.length + 1) + 1
  let m := 4 * c * B + 4 * N₀ + 36
  let M := 4 * N₀ + 10 + 10 * m ^ 2
  cases find_wordsInRange_or_all_false (hasLocalDefect w) N₀ M with
  | inl h =>
      rcases h with ⟨xs, hge, _, hdef⟩
      exact ⟨xs, hge, hdef, defectCandidates_length_le_three xs,
        defect_yields_explicit_counterexample hdef,
        gst_self_reduction_refuter ⟨xs, rfl, hdef⟩⟩
  | inr hno =>
      exfalso
      have hm30 : 30 ≤ m := by dsimp only [m]; omega
      let clock : Nat → Nat := fun L => c * (L + 1) ^ defectExp w
      refine paddedEcho_diagonal_absurd p clock N₀ m hm30 (fun L hL => ?_) (fun a ha b hb => ?_)
      · have hc2 : 2 * c ≤ m / (2 * B) := by
          refine (Nat.le_div_iff_mul_le (by dsimp only [B]; omega)).mpr ?_
          have heq : 2 * c * (2 * B) = 4 * c * B := by
            rw [Nat.mul_assoc 2 c, Nat.mul_left_comm c 2 B, ← Nat.mul_assoc 2 2, ← Nat.mul_assoc]
          dsimp only [m]; rw [heq]; clear * -; omega
        have hmSq : 4 * N₀ + 11 ≤ m ^ 2 := by
          have h1 : 4 * N₀ + 11 ≤ m := by dsimp only [m]; clear * -; omega
          have h2 : m ≤ m * m := Nat.le_mul_self m
          rw [Nat.pow_two]; clear * - h1 h2; omega
        have hx1 : L + 1 ≤ 12 * m ^ 2 := by clear * - hL hmSq; omega
        have hpow_le : (L + 1) ^ defectExp w ≤ L + 1 := by
          cases hde : defectExp w with
          | zero => rw [Nat.pow_zero]; omega
          | succ d =>
              have hd0 : d = 0 := by clear * - hk hde; omega
              subst hd0; rw [Nat.pow_one]
        calc clock L = c * (L + 1) ^ defectExp w := rfl
          _ ≤ c * (L + 1) := Nat.mul_le_mul_left c hpow_le
          _ ≤ c * (12 * m ^ 2) := Nat.mul_le_mul_left c hx1
          _ = (6 * m ^ 2) * (2 * c) := by
              rw [Nat.mul_comm c (12 * m ^ 2), show (12 : Nat) = 6 * 2 from rfl,
                Nat.mul_right_comm 6 2 (m ^ 2), Nat.mul_assoc]
          _ ≤ (6 * m ^ 2 + 4) * (m / (2 * B)) := Nat.mul_le_mul (by omega) hc2
      · have haLen := (mem_wordsOfLen_iff m a).mp ha
        have hbLen := (mem_wordsOfLen_iff m b).mp hb
        have hlen_le := paddedEcho_length_le N₀ m hm30 a b
        have hrun := localDefectFree_taut_correct_bounded hno m (echoFormula m (m ^ 2) a b) hlen_le
        have hsat_p : sat (echoFormula m (m ^ 2) a b) = decide (a = b) := by
          simpa only [satWord_encodeFormula] using satWord_echoFormula_eq (L := m ^ 2) haLen hbLen
        rw [hsat_p] at hrun
        dsimp only [paddedEchoFormula, clock]
        simpa only [CodedClockedFamily.run, ClockedDiagonal.withClocks, ClockedDiagonal.suppliedClock,
          p, c, defectProg, defectCoeff, defectExp, BinaryMachine.evalCode] using hrun

/-- Specialization of `linear_and_const_clocked_infinite_local_defects` to constant-time (`defectExp w = 0`) candidates. -/
theorem const_clocked_infinite_local_defects (w : Nat) (hk : defectExp w = 0) (N₀ : Nat) :
    ∃ xs : Word, N₀ ≤ xs.length ∧ hasLocalDefect w xs = true ∧
      (defectCandidates xs).length ≤ 3 ∧
      (∃ y ∈ defectCandidates xs, y.length ≤ xs.length ∧
        CodedClockedFamily.run w y ≠ some (satWord y)) ∧
      (∃ y ∈ gstRefuterCandidates w xs.length,
        y.length ≤ (defectFormulaWord w xs.length).length ∧
        CodedClockedFamily.run w y ≠ some (satWord y)) :=
  linear_and_const_clocked_infinite_local_defects w (by omega) N₀

/-- Specialization of `linear_and_const_clocked_infinite_local_defects` to linear-time (`defectExp w = 1`) candidates. -/
theorem linear_clocked_infinite_local_defects (w : Nat) (hk : defectExp w = 1) (N₀ : Nat) :
    ∃ xs : Word, N₀ ≤ xs.length ∧ hasLocalDefect w xs = true ∧
      (defectCandidates xs).length ≤ 3 ∧
      (∃ y ∈ defectCandidates xs, y.length ≤ xs.length ∧
        CodedClockedFamily.run w y ≠ some (satWord y)) ∧
      (∃ y ∈ gstRefuterCandidates w xs.length,
        y.length ≤ (defectFormulaWord w xs.length).length ∧
        CodedClockedFamily.run w y ≠ some (satWord y)) :=
  linear_and_const_clocked_infinite_local_defects w (by omega) N₀

/-- Local Bellman / malformedness defect predicate for an arbitrary `BinaryMachine.Program` `p`
equipped with an arbitrary clock function `clock : Nat → Nat`. -/
def hasLocalDefectAt (p : BinaryMachine.Program) (clock : Nat → Nat) (xs : Word) : Bool :=
  let evalFn : BoundedCandidate := fun _ f =>
    let w := encodeFormula f
    BinaryMachine.evaluate p w (clock w.length)
  match decodeFormula xs with
  | none => BinaryMachine.evaluate p xs (clock xs.length) != some false
  | some ⟨_, f⟩ => !localTest evalFn f

/-- **Sub-`N^{3/2}` Generalization (`sub_three_halves_infinite_local_defects`):**
For ANY `BinaryMachine.Program` `p` and ANY sub-`N^{3/2}` clock `clock : Nat → Nat` bounded by
`(6 * m ^ 2 + 4) * (m / (2 * (Nat.log2 (p.length + 1) + 1)))` on inputs of length `≤ 4 * N₀ + 10 + 10 * m ^ 2`
at some `m ≥ 30`, `p` suffers a local Bellman defect at length `≥ N₀`. -/
theorem sub_three_halves_infinite_local_defects (p : BinaryMachine.Program) (clock : Nat → Nat)
    (N₀ m : Nat) (hm30 : 30 ≤ m)
    (hclock : ∀ L : Nat, L ≤ 4 * N₀ + 10 + 10 * m ^ 2 →
      clock L ≤ (6 * m ^ 2 + 4) * (m / (2 * (Nat.log2 (p.length + 1) + 1)))) :
    ∃ xs : Word, N₀ ≤ xs.length ∧ hasLocalDefectAt p clock xs = true := by
  let M := 4 * N₀ + 10 + 10 * m ^ 2
  cases find_wordsInRange_or_all_false (hasLocalDefectAt p clock) N₀ M with
  | inl h =>
      rcases h with ⟨xs, hge, _, hdef⟩
      exact ⟨xs, hge, hdef⟩
  | inr hno =>
      exfalso
      let evalFn : BoundedCandidate := fun _ f =>
        let w := encodeFormula f
        BinaryMachine.evaluate p w (clock w.length)
      have hev_sat := evalAt_taut_correct_bounded evalFn N₀ M fun n f hleM => by
        have hnd := hno _ (encodeFormula_conj_tautAt_ge N₀ n f) hleM
        cases hlt : localTest evalFn (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) f) with
        | true => rfl
        | false =>
            exfalso
            have hfalse : hasLocalDefectAt p clock
                (encodeFormula (.conj (PNP.GrandBarrierSynthesis.tautFormulaAt N₀ n) f)) = false := hnd
            unfold hasLocalDefectAt at hfalse
            rw [decodeFormula_encodeFormula] at hfalse
            simp only [evalFn, hlt, Bool.not_true] at hfalse
            cases hfalse
      refine paddedEcho_diagonal_absurd p clock N₀ m hm30 hclock (fun a ha b hb => ?_)
      have haLen := (mem_wordsOfLen_iff m a).mp ha
      have hbLen := (mem_wordsOfLen_iff m b).mp hb
      have hev := hev_sat m (echoFormula m (m ^ 2) a b) (paddedEcho_length_le N₀ m hm30 a b)
      have hsat_p : sat (echoFormula m (m ^ 2) a b) = decide (a = b) := by
        simpa only [satWord_encodeFormula] using satWord_echoFormula_eq (L := m ^ 2) haLen hbLen
      rwa [hsat_p] at hev

private theorem sq_le_pow2_cf (k : Nat) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases Nat.lt_trichotomy k 4 with hk4 | rfl | hk4
      · have hk3 : k = 3 := by omega
        subst hk3; decide
      · decide
      · have hih := ih (Nat.le_of_lt hk4)
        have h2k : 2 * k + 1 ≤ k * k := by
          have : 3 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
          omega
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.pow_succ]
        omega

/-- **Unconditional `O(N log N)` Bellman `hasLocalDefect` Lower Bound:**
Every `O(N log N)`-clocked 1-tape `BinaryMachine` SAT candidate `p` has infinitely many local
3-query Bellman OR-consistency defects (`hasLocalDefectAt p clock xs = true`). -/
theorem nlogn_clocked_infinite_local_defects (p : BinaryMachine.Program) (c N₀ : Nat) :
    ∃ xs : Word, N₀ ≤ xs.length ∧
      hasLocalDefectAt p (fun L => c * (L + 1) * Nat.log2 (L + 2)) xs = true := by
  let B := Nat.log2 (p.length + 1) + 1
  let t := max 10 (max (4 * N₀ + 11) (12 * c * B + 4 * B + 10))
  let m := 2 ^ t
  have ht10 : 10 ≤ t := le_max_left _ _
  have htN : 4 * N₀ + 11 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have htB : 12 * c * B + 4 * B + 10 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsq : t * t ≤ m := sq_le_pow2_cf t (by clear * - ht10; omega)
  have ht_le_m : t ≤ m := Nat.le_trans (Nat.le_mul_self t) hsq
  have hm100 : 100 ≤ m := Nat.le_trans (Nat.mul_le_mul ht10 ht10) hsq
  have hm30 : 30 ≤ m := by clear * - hm100; omega
  refine sub_three_halves_infinite_local_defects p (fun L => c * (L + 1) * Nat.log2 (L + 2)) N₀ m hm30 ?_
  intro L hL
  have hm2_ge : 2 * m ≤ m * m := Nat.mul_le_mul_right m (by clear * - hm100; omega)
  have hm_sq : 4 * N₀ + 12 ≤ m ^ 2 := by rw [Nat.pow_two]; clear * - htN ht_le_m hm2_ge; omega
  have hL2 : L + 2 ≤ 12 * m ^ 2 := by clear * - hL hm_sq; omega
  have h12lt : 12 * m ^ 2 < 2 ^ (2 * t + 4) := by
    have hm2 : m ^ 2 = 2 ^ (2 * t) := by
      dsimp only [m]; rw [Nat.pow_two, ← Nat.pow_add, Nat.two_mul]
    rw [hm2, Nat.pow_add, show (2 : Nat) ^ 4 = 16 by rfl, Nat.mul_comm (2 ^ (2 * t)) 16]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos Nat.zero_lt_two)
  have hlog : Nat.log2 (L + 2) ≤ 3 * t := by
    have hlt := (Nat.log2_lt (by clear * -; omega : L + 2 ≠ 0)).mpr (Nat.lt_of_le_of_lt hL2 h12lt)
    clear * - hlt ht10; omega
  have h2c : 2 * c * Nat.log2 (L + 2) ≤ m / (2 * B) := by
    refine (Nat.le_div_iff_mul_le (by dsimp only [B]; omega)).mpr ?_
    have hmul1 : 2 * c * Nat.log2 (L + 2) * (2 * B) ≤ 2 * c * (3 * t) * (2 * B) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog)
    have hmul2 : 2 * c * (3 * t) * (2 * B) = (12 * c * B) * t := by
      rw [show (12 : Nat) = 2 * 3 * 2 from rfl]; ac_rfl
    have hmul3 : (12 * c * B) * t ≤ t * t := Nat.mul_le_mul_right t (by clear * - htB; omega)
    clear * - hmul1 hmul2 hmul3 hsq; omega
  calc c * (L + 1) * Nat.log2 (L + 2)
      ≤ c * (12 * m ^ 2) * Nat.log2 (L + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (by clear * - hL2; omega))
    _ = (6 * m ^ 2) * (2 * c * Nat.log2 (L + 2)) := by
        rw [show (12 : Nat) = 2 * 6 from rfl]; ac_rfl
    _ ≤ (6 * m ^ 2 + 4) * (m / (2 * B)) := Nat.mul_le_mul (by omega) h2c

/-- **Combined Unconditional Local-Defect and Crossing-Sequence Synthesis:**
Unites infinite `≤ 3`-query Bellman `hasLocalDefect` counterexamples (`k = 0`, `k = 1`, `O(N log N)`),
direct crossing-sequence refutations of `O(1)` / `O(N)` / `O(N log N)` / `o(N^{3/2})` 1-tape SAT
deciders, and `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`. -/
theorem chokepoint3_unconditional_synthesis :
    (∀ w, defectExp w = 0 → ∀ N₀, ∃ xs, N₀ ≤ xs.length ∧ hasLocalDefect w xs = true ∧
      (defectCandidates xs).length ≤ 3) ∧
    (∀ w, defectExp w = 1 → ∀ N₀, ∃ xs, N₀ ≤ xs.length ∧ hasLocalDefect w xs = true ∧
      (defectCandidates xs).length ≤ 3) ∧
    (∀ p c N₀, ∃ xs, N₀ ≤ xs.length ∧
      hasLocalDefectAt p (fun L => c * (L + 1) * Nat.log2 (L + 2)) xs = true) ∧
    (¬∃ p c, ∀ x : Word, BinaryMachine.evaluate p x (c * (x.length + 1) ^ 0) = some (satWord x)) ∧
    (¬∃ p c, ∀ x : Word, BinaryMachine.evaluate p x (c * (x.length + 1) ^ 1) = some (satWord x)) ∧
    (¬∃ p c, ∀ x : Word,
      BinaryMachine.evaluate p x (c * (x.length + 1) * Nat.log2 (x.length + 2)) = some (satWord x)) ∧
    ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        ¬FFL.FirstOrder.Semiformula.Evalb (M := Nat) ![] PNP.SATCertificate.satExists) ∧
      ((∀ w N₀, ∃ xs, N₀ ≤ xs.length ∧ CodedClockedFamily.run w xs ≠ some (satWord xs)) ↔
        ∀ w N₀, ∃ xs, N₀ ≤ xs.length ∧ hasLocalDefect w xs = true)) :=
  ⟨fun w hw N₀ => by obtain ⟨xs, h1, h2, h3, _⟩ := const_clocked_infinite_local_defects w hw N₀; exact ⟨xs, h1, h2, h3⟩,
   fun w hw N₀ => by obtain ⟨xs, h1, h2, h3, _⟩ := linear_clocked_infinite_local_defects w hw N₀; exact ⟨xs, h1, h2, h3⟩,
   nlogn_clocked_infinite_local_defects,
   not_constant_time_satWord,
   not_linear_time_satWord,
   not_nlogn_time_satWord,
   ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.2.2.2.2.2⟩⟩

end PNP.PigeonholeTreeResolution


