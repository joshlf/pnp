import Std

/-!
# Concrete finite SAT search

This file proves the algorithmic core of I.7 and the timeout corollary of I.9.
The syntax and assignments are concrete and the search functions are executable.
It does not identify Lean proofs with PA proofs, nor claim a machine cost bound.
-/

namespace PNP.FiniteSearch

variable {n : Nat}

/-- Formulas with exactly `n` available variable names. -/
inductive Formula (n : Nat) where
  | var : Fin n → Formula n
  | falsum : Formula n
  | conj : Formula n → Formula n → Formula n
  | neg : Formula n → Formula n
  deriving DecidableEq, Repr

/-- Truth assignment mapping each of `n` propositional variables to a Boolean value. -/
abbrev Assignment (n : Nat) := Fin n → Bool

/-- Prepends bit `b` for variable `0` onto an `n`-variable assignment `a`. -/
def extend (b : Bool) (a : Assignment n) : Assignment (n + 1) :=
  Fin.cases b a

/-- Evaluates a propositional `Formula n` under truth assignment `a`. -/
def Formula.eval : Formula n → Assignment n → Bool
  | .var i, a => a i
  | .falsum, _ => false
  | .conj f g, a => f.eval a && g.eval a
  | .neg f, a => !f.eval a

/-- Substitute for variable zero and shift the other variable names down. -/
def Formula.restrict (f : Formula (n + 1)) (b : Bool) : Formula n :=
  match f with
  | .var i => Fin.cases (if b then .neg .falsum else .falsum) .var i
  | .falsum => .falsum
  | .conj f g => .conj (f.restrict b) (g.restrict b)
  | .neg f => .neg (f.restrict b)

/-- Evaluating `f.restrict b` under `a` equals evaluating `f` under `extend b a`. -/
@[simp] theorem Formula.eval_restrict (f : Formula (n + 1))
    (b : Bool) (a : Assignment n) :
    (f.restrict b).eval a = f.eval (extend b a) := by
  induction f with
  | var i =>
      refine Fin.cases ?_ (fun i => ?_) i
      · cases b <;> rfl
      · rfl
  | falsum => rfl
  | conj f g ihf ihg => simp [restrict, eval, ihf, ihg]
  | neg f ih => simp [restrict, eval, ih]

/-- Propositional satisfiability predicate: `f` evaluates to `true` under some assignment. -/
def Satisfiable (f : Formula n) : Prop := ∃ a, f.eval a = true

/-- Bellman recursion for satisfiability: `f` is satisfiable iff `f.restrict false` or `f.restrict true` is satisfiable. -/
theorem satisfiable_restrict_iff (f : Formula (n + 1)) :
    Satisfiable f ↔ Satisfiable (f.restrict false) ∨
      Satisfiable (f.restrict true) := by
  constructor
  · rintro ⟨a, ha⟩
    have hext : extend (a 0) (fun i => a i.succ) = a := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have heval : (f.restrict (a 0)).eval (fun i => a i.succ) = true := by
      rw [Formula.eval_restrict, hext]
      exact ha
    cases h : a 0 with
    | false =>
        left
        refine ⟨fun i => a i.succ, ?_⟩
        simpa only [h] using heval
    | true =>
        right
        refine ⟨fun i => a i.succ, ?_⟩
        simpa only [h] using heval
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact ⟨extend false a, by simpa using ha⟩
    · exact ⟨extend true a, by simpa using ha⟩

/-- An executable exhaustive decision procedure, used for the specification. -/
def sat : {n : Nat} → Formula n → Bool
  | 0, f => f.eval Fin.elim0
  | _n + 1, f => sat (f.restrict false) || sat (f.restrict true)

/-- The exhaustive decision function `sat f` returns `true` iff `Satisfiable f`. -/
theorem sat_iff_satisfiable (f : Formula n) :
    sat f = true ↔ Satisfiable f := by
  induction n with
  | zero =>
      constructor
      · exact fun h => ⟨Fin.elim0, h⟩
      · rintro ⟨a, ha⟩
        have h : a = Fin.elim0 := by
          funext i
          exact Fin.elim0 i
        simpa [sat, h] using ha
  | succ n ih =>
      simp only [sat, Bool.or_eq_true, ih, satisfiable_restrict_iff]

/-- A candidate decision oracle. No correctness is built into this type. -/
abbrev Candidate := (n : Nat) → Formula n → Bool

/-- A candidate decider `d` is `Correct` when it agrees with `sat` on every formula of every variable count. -/
def Correct (d : Candidate) : Prop := ∀ n (f : Formula n), d n f = sat f

/-- Search-to-decision reduction. The zero variable is tested with `false`;
if that branch is rejected, the algorithm follows the `true` branch. -/
def extract (d : Candidate) : {n : Nat} → Formula n → Assignment n
  | 0, _ => Fin.elim0
  | n + 1, f =>
      if d n (f.restrict false) then
        extend false (extract d (f.restrict false))
      else
        extend true (extract d (f.restrict true))

/-- For any `Correct` decider `d`, downward self-reduction `extract d f` returns a satisfying assignment whenever `sat f = true`. -/
theorem extract_complete (d : Candidate) (hd : Correct d)
    (f : Formula n) (hf : sat f = true) :
    f.eval (extract d f) = true := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      by_cases h : d n (f.restrict false) = true
      · simp only [extract, h, ↓reduceIte]
        rw [← Formula.eval_restrict]
        exact ih _ (by rwa [← hd n _])
      · have hfalse : sat (f.restrict false) = false := by
          cases hb : sat (f.restrict false) with
          | false => rfl
          | true => exact False.elim (h (by rw [hd, hb]))
        have htrue : sat (f.restrict true) = true := by
          simpa [sat, hfalse] using hf
        simp only [extract, h, Bool.false_eq_true, ite_false]
        rw [← Formula.eval_restrict]
        exact ih _ htrue

/-- Every proposal is checked against the original formula. -/
def combine (ds : List Candidate) (f : Formula n) : Bool :=
  ds.any (fun d => f.eval (extract d f))

/-- Soundness of finite candidate combination: `combine ds f = true` always certifies `Satisfiable f` (even if every candidate is untrusted). -/
theorem combine_sound (ds : List Candidate) (f : Formula n)
    (h : combine ds f = true) : Satisfiable f := by
  simp only [combine, List.any_eq_true] at h
  obtain ⟨d, _, hd⟩ := h
  exact ⟨extract d f, hd⟩

/-- Completeness of finite candidate combination: if at least one candidate in `ds` is `Correct`, then `combine ds f = true` on every satisfiable `f`. -/
theorem combine_complete (ds : List Candidate)
    (hgood : ∃ d ∈ ds, Correct d) (f : Formula n)
    (hf : sat f = true) : combine ds f = true := by
  obtain ⟨d, hmem, hd⟩ := hgood
  exact List.any_eq_true.mpr ⟨d, hmem, extract_complete d hd f hf⟩

/-- The finite list need only contain a correct member. Verification prevents
arbitrarily bad members from causing false positives. -/
theorem combine_correct (ds : List Candidate)
    (hgood : ∃ d ∈ ds, Correct d) (f : Formula n) :
    combine ds f = sat f := by
  cases h : sat f with
  | false =>
      cases hc : combine ds f with
      | false => rfl
      | true =>
          have ht := (sat_iff_satisfiable f).mpr (combine_sound ds f hc)
          simp [h] at ht
  | true => exact combine_complete ds hgood f h

/-- A fixed finite list may be combined into one named candidate. -/
def combinedCandidate (ds : List Candidate) : Candidate := fun _ f => combine ds f

/-- Combining a finite list of candidates containing at least one `Correct` decider yields a `Correct` decider. -/
theorem combinedCandidate_correct (ds : List Candidate)
    (hgood : ∃ d ∈ ds, Correct d) : Correct (combinedCandidate ds) :=
  fun _ f => combine_correct ds hgood f

/-! ## Structural query costs for finite candidate combination

Variables have weight two, so replacing a variable by `neg falsum` never
increases the measure. These costs count abstract operations/query charges;
they are not a theorem about a particular Turing-machine implementation.
-/

/-- Structural size measure of a `Formula n` (`var ↦ 2`, `falsum ↦ 1`, `conj/neg` summing subformulas + 1). -/
def Formula.mass : Formula n → Nat
  | .var _ => 2
  | .falsum => 1
  | .conj f g => 1 + f.mass + g.mass
  | .neg f => 1 + f.mass

/-- Restricting variable `0` never increases a formula's structural `mass`. -/
theorem Formula.restrict_mass_le (f : Formula (n + 1)) (b : Bool) :
    (f.restrict b).mass ≤ f.mass := by
  induction f with
  | var i =>
      refine Fin.cases ?_ (fun i => ?_) i
      · cases b <;> simp [restrict, mass]
      · exact Nat.le_refl 2
  | falsum => exact Nat.le_refl 1
  | conj f g ihf ihg => simp only [restrict, mass]; omega
  | neg f ih => simp only [restrict, mass]; omega

/-- Dependent pair `⟨n, f⟩` representing a single formula query issued during self-reduction. -/
abbrev Query := Sigma Formula

/-- Exactly the oracle queries made by `extract`, in execution order. -/
def queryTrace (d : Candidate) : {n : Nat} → Formula n → List Query
  | 0, _ => []
  | n + 1, f =>
      ⟨n, f.restrict false⟩ ::
        (if d n (f.restrict false) then queryTrace d (f.restrict false)
         else queryTrace d (f.restrict true))

/-- Self-reduction on an `n`-variable formula issues exactly `n` queries. -/
theorem queryTrace_length (d : Candidate) (f : Formula n) :
    (queryTrace d f).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [queryTrace, List.length_cons]
      split <;> simp only [ih]

/-- Every formula queried during `extract d f` has `mass ≤ f.mass`. -/
theorem queryTrace_mass_le (d : Candidate) (f : Formula n) :
    ∀ q ∈ queryTrace d f, q.2.mass ≤ f.mass := by
  induction n with
  | zero => simp [queryTrace]
  | succ n ih =>
      intro q hq
      simp only [queryTrace, List.mem_cons] at hq
      rcases hq with heq | htail
      · subst q
        exact Formula.restrict_mass_le f false
      · split at htail
        · exact Nat.le_trans (ih _ q htail) (Formula.restrict_mass_le f false)
        · exact Nat.le_trans (ih _ q htail) (Formula.restrict_mass_le f true)

/-- Generic list-sum bound: if `cost x ≤ bound` for every `x ∈ xs`, then `(xs.map cost).sum ≤ xs.length * bound`. -/
theorem sum_cost_le_length_mul {α : Type} (xs : List α) (cost : α → Nat)
    (bound : Nat) (h : ∀ x ∈ xs, cost x ≤ bound) :
    (xs.map cost).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      omega

/-- A polynomial bound on individual query charges gives an explicit bound
on the sum of the actual query charges made by the self-reduction. -/
theorem queryTrace_cost_bound (d : Candidate) (cost : Query → Nat)
    (c k : Nat) (hcost : ∀ q, cost q ≤ c * (q.2.mass + 1) ^ k)
    (f : Formula n) :
    ((queryTrace d f).map cost).sum ≤ n * (c * (f.mass + 1) ^ k) := by
  calc
    _ ≤ (queryTrace d f).length * (c * (f.mass + 1) ^ k) := by
      apply sum_cost_le_length_mul
      intro q hq
      exact Nat.le_trans (hcost q) (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left (by have := queryTrace_mass_le d f q hq; omega) k))
    _ = _ := by rw [queryTrace_length]

/-- Coefficient and exponent of an explicit polynomial bound. -/
abbrev Budget := Nat × Nat

/-- Sums a list of polynomial budgets `(c, k)` evaluated at size parameter `s` as `∑ c * (s + 1) ^ k`. -/
def budgetSum : List Budget → Nat → Nat
  | [], _ => 0
  | (c, k) :: bs, s => c * (s + 1) ^ k + budgetSum bs s

/-- Sums the leading coefficients across a list of polynomial budgets. -/
def budgetCoefficient : List Budget → Nat
  | [] => 0
  | (c, _) :: bs => c + budgetCoefficient bs

/-- Takes the maximum exponent across a list of polynomial budgets. -/
def budgetExponent : List Budget → Nat
  | [] => 0
  | (_, k) :: bs => max k (budgetExponent bs)

/-- Finite sums of explicit polynomial clocks have an explicit polynomial
clock: sum the coefficients and take the maximum of the exponents. -/
theorem budgetSum_bound (bs : List Budget) (s : Nat) :
    budgetSum bs s ≤ budgetCoefficient bs * (s + 1) ^ budgetExponent bs := by
  induction bs with
  | nil => simp [budgetSum, budgetCoefficient]
  | cons b bs ih =>
      obtain ⟨c, k⟩ := b
      simp only [budgetSum, budgetCoefficient, budgetExponent]
      have hhead : c * (s + 1) ^ k ≤ c * (s + 1) ^ max k (budgetExponent bs) :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))
      have htail : budgetSum bs s ≤
          budgetCoefficient bs * (s + 1) ^ max k (budgetExponent bs) :=
        Nat.le_trans ih (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..)))
      rw [Nat.add_mul]
      exact Nat.add_le_add hhead htail

/-- Incorporating the at-most-`n` calls per candidate costs one further
polynomial degree when the input size parameter `s` includes those variables. -/
theorem finite_query_budget_bound (bs : List Budget) (n s : Nat) (hn : n ≤ s + 1) :
    n * budgetSum bs s ≤
      budgetCoefficient bs * (s + 1) ^ (budgetExponent bs + 1) := by
  calc
    n * budgetSum bs s ≤ (s + 1) *
        (budgetCoefficient bs * (s + 1) ^ budgetExponent bs) :=
      Nat.mul_le_mul hn (budgetSum_bound bs s)
    _ = _ := by simp only [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]

/-- An explicit interface for polynomial query charges. `charge` is not
identified with machine execution time by this structure. -/
structure ChargedCandidate where
  decide : Candidate
  charge : Query → Nat
  coefficient : Nat
  exponent : Nat
  charge_bound : ∀ q, charge q ≤ coefficient * (q.2.mass + 1) ^ exponent

/-- Extracts the `(coefficient, exponent)` polynomial query budget of a `ChargedCandidate`. -/
def ChargedCandidate.budget (c : ChargedCandidate) : Budget :=
  (c.coefficient, c.exponent)

/-- Total query cost charged across all candidates in `cs` while running self-reduction on `f`. -/
def totalQueryCharge (cs : List ChargedCandidate) (f : Formula n) : Nat :=
  (cs.map (fun c => ((queryTrace c.decide f).map c.charge).sum)).sum

/-- Bounds `totalQueryCharge cs f` by `n * budgetSum (cs.map ChargedCandidate.budget) f.mass`. -/
theorem totalQueryCharge_bound (cs : List ChargedCandidate) (f : Formula n) :
    totalQueryCharge cs f ≤ n * budgetSum (cs.map ChargedCandidate.budget) f.mass := by
  induction cs with
  | nil => simp [totalQueryCharge, budgetSum]
  | cons c cs ih =>
      have hc := queryTrace_cost_bound c.decide c.charge c.coefficient c.exponent
        c.charge_bound f
      simp only [totalQueryCharge, List.map_cons, List.sum_cons] at ih ⊢
      simp only [ChargedCandidate.budget, budgetSum, Nat.mul_add]
      exact Nat.add_le_add hc ih

/-- All query charges for a fixed finite list are polynomial in the concrete
structural input measure `n + f.mass`; the coefficient and exponent are given.
Formula manipulation and machine interpreter costs remain separate. -/
theorem totalQueryCharge_polynomial (cs : List ChargedCandidate) (f : Formula n) :
    totalQueryCharge cs f ≤
      budgetCoefficient (cs.map ChargedCandidate.budget) *
        (n + f.mass + 1) ^ (budgetExponent (cs.map ChargedCandidate.budget) + 1) := by
  let bs := cs.map ChargedCandidate.budget
  have hpow : (f.mass + 1) ^ budgetExponent bs ≤
      (n + f.mass + 1) ^ budgetExponent bs := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ n * budgetSum bs f.mass := totalQueryCharge_bound cs f
    _ ≤ n * (budgetCoefficient bs * (f.mass + 1) ^ budgetExponent bs) :=
      Nat.mul_le_mul_left n (budgetSum_bound bs f.mass)
    _ ≤ (n + f.mass + 1) *
        (budgetCoefficient bs * (n + f.mass + 1) ^ budgetExponent bs) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hpow)
    _ = _ := by simp only [bs, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]

/-! ## Bounded search and timeout correctness -/

/-- Search the explicit list of codes 0, ..., `fuel - 1` and retain the first
successful one. The result is executable for every Boolean checker. -/
def firstCode (check : Nat → Bool) (fuel : Nat) : Option Nat :=
  (List.range fuel).find? check

/-- If `firstCode check fuel = some p`, then `p < fuel` and `check p = true`. -/
theorem firstCode_sound {check : Nat → Bool} {fuel p : Nat}
    (h : firstCode check fuel = some p) : p < fuel ∧ check p = true := by
  have hm := List.mem_of_find?_eq_some h
  have hc := List.find?_some h
  exact ⟨List.mem_range.mp hm, hc⟩

/-- If some `p < fuel` satisfies `check p = true`, then `firstCode check fuel` returns `some q`. -/
theorem firstCode_complete {check : Nat → Bool} {fuel p : Nat}
    (hp : p < fuel) (hc : check p = true) :
    ∃ q, firstCode check fuel = some q := by
  cases h : firstCode check fuel with
  | some q => exact ⟨q, rfl⟩
  | none =>
      have hnone := List.find?_eq_none.mp h
      have := hnone p (List.mem_range.mpr hp)
      simp [hc] at this

/-- If the checker recognizes a certificate code, bounded search will find a
certificate with sufficient fuel; the checker need not be SAT-specific. -/
theorem certificate_search_terminates (check : Nat → Bool)
    (h : ∃ p, check p = true) :
    ∃ fuel q, firstCode check fuel = some q ∧ check q = true := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := firstCode_complete (fuel := p + 1) (by omega) hp
  exact ⟨p + 1, q, hq, (firstCode_sound hq).2⟩

/-- `firstCode check fuel = some p` iff `p < fuel` is the least index where `check` returns `true`. -/
theorem firstCode_eq_some_iff (check : Nat → Bool) (fuel p : Nat) :
    firstCode check fuel = some p ↔
      p < fuel ∧ check p = true ∧ ∀ q < p, check q = false := by
  rw [firstCode, List.find?_eq_some_iff_getElem]
  simp only [List.length_range, List.getElem_range, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨hp, i, hi, heq, hmin⟩
    subst i
    exact ⟨hi, hp, hmin⟩
  · rintro ⟨hlt, hp, hmin⟩
    exact ⟨hp, p, hlt, rfl, hmin⟩

/-- A candidate stream can contain arbitrary wrong proposals, `none`, or a
genuine satisfying assignment at each observed time. -/
abbrev SearchStream := (n : Nat) → Formula n → Nat → Option (Assignment n)

/-- Checks whether search stream `s` produces a valid satisfying assignment for `f` at step `t`. -/
def verifiedAt (s : SearchStream) (f : Formula n) (t : Nat) : Bool :=
  match s n f t with
  | none => false
  | some a => f.eval a

/-- Any witness accepted by `verifiedAt s f t` certifies `Satisfiable f`. -/
theorem verifiedAt_sound (s : SearchStream) (f : Formula n) (t : Nat)
    (h : verifiedAt s f t = true) : Satisfiable f := by
  unfold verifiedAt at h
  cases hs : s n f t with
  | none => simp [hs] at h
  | some a => exact ⟨a, by simpa [hs] using h⟩

/-- Look at times `0,...,limit-1`; rejecting at the limit is now explicit. -/
def timeout (s : SearchStream) (limit : Nat) (f : Formula n) : Bool :=
  (List.range limit).any (verifiedAt s f)

/-- Bounded-time search `timeout s limit f = true` certifies `Satisfiable f`. -/
theorem timeout_sound (s : SearchStream) (limit : Nat) (f : Formula n)
    (h : timeout s limit f = true) : Satisfiable f := by
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  exact verifiedAt_sound s f t ht

/-- If every satisfiable `f` is witnessed by `s` before `limit`, then `timeout s limit f = sat f`. -/
theorem timeout_correct (s : SearchStream) (limit : Nat) (f : Formula n)
    (hlimit : Satisfiable f → ∃ t < limit, verifiedAt s f t = true) :
    timeout s limit f = sat f := by
  cases h : sat f with
  | false =>
      cases ht : timeout s limit f with
      | false => rfl
      | true =>
          have := (sat_iff_satisfiable f).mpr (timeout_sound s limit f ht)
          simp [h] at this
  | true =>
      obtain ⟨t, hlt, ht⟩ := hlimit ((sat_iff_satisfiable f).mp h)
      exact List.any_eq_true.mpr ⟨t, List.mem_range.mpr hlt, ht⟩

/-- On an unsatisfiable input, verification cannot succeed at any time. -/
theorem no_verified_time_of_unsatisfiable (s : SearchStream) (f : Formula n)
    (h : ¬ Satisfiable f) : ∀ t, verifiedAt s f t = false := by
  intro t
  cases ht : verifiedAt s f t with
  | false => rfl
  | true => exact False.elim (h (verifiedAt_sound s f t ht))

/-! ## An explicit finite dovetail schedule

The family parameter is a bounded simulator interface, not an assertion that
an arbitrary Lean function is a computable universal machine. Instantiating it
with an encoded machine interpreter remains a separate obligation.
-/

/-- Diagonalized dovetailing search running the first `stage` search streams each up to timeout `stage`. -/
def dovetail (family : Nat → SearchStream) (stage : Nat) (f : Formula n) : Bool :=
  (List.range stage).any (fun p => timeout (family p) stage f)

/-- Soundness of `dovetail`: acceptance at any stage certifies `Satisfiable f`. -/
theorem dovetail_sound (family : Nat → SearchStream) (stage : Nat)
    (f : Formula n) (h : dovetail family stage f = true) : Satisfiable f := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  exact timeout_sound (family p) stage f hp

/-- If stream `p < stage` verifies `f` at time `t < stage`, then `dovetail family stage f = true`. -/
theorem dovetail_complete (family : Nat → SearchStream)
    (p t stage : Nat) (f : Formula n) (hp : p < stage) (ht : t < stage)
    (h : verifiedAt (family p) f t = true) : dovetail family stage f = true := by
  apply List.any_eq_true.mpr
  refine ⟨p, List.mem_range.mpr hp, ?_⟩
  exact List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, h⟩

/-- If some stream in `family` eventually witnesses `f`, then `dovetail` accepts `f` at some finite stage. -/
theorem dovetail_eventually_finds (family : Nat → SearchStream)
    (f : Formula n) (h : ∃ p t, verifiedAt (family p) f t = true) :
    ∃ stage, dovetail family stage f = true := by
  obtain ⟨p, t, h⟩ := h
  exact ⟨p + t + 1, dovetail_complete family p t (p + t + 1) f
    (by omega) (by omega) h⟩

/-! ## The numerical slowdown underlying I.10

`slowTime` is a numerical running-time *model*: it includes the deliberate delay
but does not yet include the cost of checking proofs or a concrete machine.
The proofs below isolate exactly the growth argument required by I.10, without
assuming PA syntax, soundness, or incompleteness as axioms.
-/

/-- Delayed polynomial time function returning `1` until `firstCode check (n + 1)` finds `p`, then `(n + 2) ^ (p + 1)`. -/
def slowTime (check : Nat → Bool) (n : Nat) : Nat :=
  match firstCode check (n + 1) with
  | none => 1
  | some p => (n + 2) ^ (p + 1)

/-- `p` is the least natural number satisfying `check p = true`. -/
def LeastHit (check : Nat → Bool) (p : Nat) : Prop :=
  check p = true ∧ ∀ q < p, check q = false

/-- Constructive well-ordering for Boolean predicates: `∃ p, check p = true` yields `∃ p, LeastHit check p`. -/
theorem exists_least_hit (check : Nat → Bool) (h : ∃ p, check p = true) :
    ∃ p, LeastHit check p := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨p, hp⟩ := firstCode_complete (fuel := q + 1) (by omega) hq
  exact ⟨p, ((firstCode_eq_some_iff check (q + 1) p).mp hp).2⟩

/-- For all `n ≥ p` beyond the least hit `p`, `slowTime check n = (n + 2) ^ (p + 1)`. -/
theorem slowTime_after_hit (check : Nat → Bool) (p n : Nat)
    (h : LeastHit check p) (hp : p ≤ n) :
    slowTime check n = (n + 2) ^ (p + 1) := by
  have hfind := (firstCode_eq_some_iff check (n + 1) p).mpr ⟨by omega, h⟩
  simp [slowTime, hfind]

/-- For all `n < p` before the least hit `p`, `slowTime check n = 1`. -/
theorem slowTime_before_hit (check : Nat → Bool) (p n : Nat)
    (h : LeastHit check p) (hp : n < p) : slowTime check n = 1 := by
  have hfind : firstCode check (n + 1) = none := by
    apply List.find?_eq_none.mpr
    intro q hq
    have hlt : q < p := by have := List.mem_range.mp hq; omega
    simp [h.2 q hlt]
  simp [slowTime, hfind]

/-- If `check` is everywhere `false`, then `slowTime check n = 1` for all `n`. -/
theorem slowTime_without_hit (check : Nat → Bool)
    (h : ∀ p, check p = false) (n : Nat) : slowTime check n = 1 := by
  have hfind : firstCode check (n + 1) = none := by
    apply List.find?_eq_none.mpr
    intro q _
    simp [h q]
  simp [slowTime, hfind]

/-- Classical cases give some polynomial for each checker, even though the
proof need not select which case holds or expose a least hit. -/
theorem slowTime_has_polynomial (check : Nat → Bool) :
    ∃ c k : Nat, ∀ n, slowTime check n ≤ c * (n + 1) ^ k := by
  classical
  by_cases h : ∃ p, check p = true
  · obtain ⟨p, hp⟩ := exists_least_hit check h
    refine ⟨2 ^ (p + 1), p + 1, ?_⟩
    intro n
    have hpos : 0 < 2 ^ (p + 1) * (n + 1) ^ (p + 1) :=
      Nat.mul_pos (Nat.pow_pos_iff.mpr (Or.inl (by omega)))
        (Nat.pow_pos_iff.mpr (Or.inl (by omega)))
    by_cases hn : p ≤ n
    · rw [slowTime_after_hit check p n hp hn]
      calc
        (n + 2) ^ (p + 1) ≤ (2 * (n + 1)) ^ (p + 1) :=
          Nat.pow_le_pow_left (by omega) _
        _ = _ := Nat.mul_pow _ _ _
    · rw [slowTime_before_hit check p n hp (by omega)]
      omega
  · refine ⟨1, 0, ?_⟩
    intro n
    have hfalse : ∀ p, check p = false := by
      intro p
      cases hp : check p with
      | false => rfl
      | true => exact False.elim (h ⟨p, hp⟩)
    simp [slowTime_without_hit check hfalse n]

/-- A fixed exponent rules out every least hit at or above that exponent.
The coefficient cannot absorb a strictly greater exponent. -/
theorem polynomial_bound_forces_small_hit (check : Nat → Bool) (c k p : Nat)
    (hbound : ∀ n, slowTime check n ≤ c * (n + 1) ^ k)
    (hp : LeastHit check p) : p < k := by
  by_cases hnot : p < k
  · exact hnot
  have hkp : k ≤ p := by omega
  let n := c + p + 1
  have hpn : p ≤ n := by dsimp [n]; omega
  have hcn : c < n + 1 := by dsimp [n]; omega
  have hpos : 0 < (n + 1) ^ k := Nat.pow_pos_iff.mpr (Or.inl (by omega))
  have hstrict : c * (n + 1) ^ k < (n + 2) ^ (p + 1) := by
    calc
      c * (n + 1) ^ k < (n + 1) * (n + 1) ^ k :=
        Nat.mul_lt_mul_of_pos_right hcn hpos
      _ = (n + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + 2) ^ (p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb := hbound n
  rw [slowTime_after_hit check p n hp hpn] at hb
  omega

/-- The exact finite-check consequence used to derive consistency from a
particular polynomial certificate in the informal argument. -/
theorem polynomial_bound_and_finite_checks_exclude_all_hits
    (check : Nat → Bool) (c k : Nat)
    (hbound : ∀ n, slowTime check n ≤ c * (n + 1) ^ k)
    (hsmall : ∀ p < k, check p = false) : ∀ p, check p = false := by
  intro p
  cases hp : check p with
  | false => rfl
  | true =>
      obtain ⟨q, hq⟩ := exists_least_hit check ⟨p, hp⟩
      have hlt := polynomial_bound_forces_small_hit check c k q hbound hq
      have := hsmall q hlt
      rw [hq.1] at this
      contradiction

/-! Executable smoke examples: combine a wrong oracle with exhaustive SAT. -/

/-- Reference smoke-test candidate returning the exact `sat` answer. -/
def goodCandidate : Candidate := fun _ f => sat f
/-- Reference smoke-test candidate that always rejects. -/
def badCandidate : Candidate := fun _ _ => false

/-- `goodCandidate` satisfies `Correct`. -/
theorem goodCandidate_correct : Correct goodCandidate := fun _ _ => rfl

/-- Two-variable satisfiable example formula `x₀ ∧ ¬x₁`. -/
def exampleSAT : Formula 2 := .conj (.var 0) (.neg (.var 1))
/-- One-variable unsatisfiable example formula `x₀ ∧ ¬x₀`. -/
def exampleUNSAT : Formula 1 := .conj (.var 0) (.neg (.var 0))

example : combine [badCandidate, goodCandidate] exampleSAT = true := by decide
example : combine [badCandidate, goodCandidate] exampleUNSAT = false := by decide
example : firstCode (fun p => p == 7) 8 = some 7 := by decide

end PNP.FiniteSearch
