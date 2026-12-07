import PNP.NaturalProofsBarrier

/-!
# Unconditional `PARITY ∉ AC⁰` / `AC⁰[3]` Lower Bounds and Razborov–Rudich Naturalization (`PNP.AC0ParityLowerBound`)

This module proves unconditional circuit lower bounds against `parityWord` and audits the
Razborov–Smolensky polynomial method against the Razborov–Rudich natural-proofs barrier,
entirely without `Classical.choice` (depending only on `[propext, Quot.sound]`):

1. **Upper bounds (`parityWord ∈ P ∩ NP`)**: Exhibits an explicit 3-state
   `BinaryMachine.Program` (`parityProg`) deciding `parityWord x` in `x.length + 1` steps,
   yielding `parityWord_inP` and `parityWord_inNP`.
2. **Exact depth-2 lower bounds**: Proves `parity_dnf_requires_exp_terms` and
   `parity_cnf_requires_exp_clauses` (`≥ 2 ^ (n - 1)` terms/clauses for every `n ≥ 1`).
3. **Unconditional `PARITY ∉ AC⁰[3]` / `AC⁰` via Razborov–Smolensky over `F₃`**:
   - Defines the concrete 3-element prime field `F3`, multilinear `{+1, -1}` polynomials
     (`F3Poly`), and exact binomial counting (`sumChoose`, `monomialsUpTo`).
   - Proves Smolensky's dimension lemma (`smolensky_dimension_bound`): any multilinear
     degree-`D` `F3`-polynomial agreeing with `parityWord` on a duplicate-free list
     `S ⊆ {0,1}^n` satisfies `S.length ≤ (monomialsUpTo n (D + n / 2)).length`.
   - Models unbounded fan-in circuits `AC0Circuit` with `const`, `input`, `neg`, `andGate`,
     `orGate`, and `mod3` gates, and proves deterministic coin-counting polynomial
     approximation (`ac0_coin_counting_approx`): degree `≤ (2 * ℓ) ^ C.depth` with
     `3 ^ ℓ * disagreements ≤ 2 ^ n * C.gates.length`.
   - Combines both with elementary central-binomial and second-moment bounds to prove
     `parity_ac0_lower_bound`, `parity_ac0_exponential_lower_bound`, and `parity_not_in_AC0`.
4. **Razborov–Rudich naturalization audit**:
   - Formalizes exact (`failsLowDegreeSpan`) and approximate (`failsLowDegreeApprox`,
     `rsApproxProp`) low-degree `F3`-polynomial discriminators as
     `NaturalProofsBarrier.TruthTableProperty` instances.
   - Proves `LargeDensity` (`invDenom = 2`) for both and `UsefulAgainstAC0` for
     `rsApproxProp`, yielding direct `AC⁰` PRF distinguishing (`ac0_prf_distinguished`),
     the general polynomial-method natural-proofs barrier
     (`razborov_rudich_polynomial_method_barrier`), and a side-by-side comparison with
     anti-large diagonal properties (`isFirstHardProp`) and non-extensional tableau
     compilation (`compileTableauWord`).

## Modeling Boundaries

- `AC0Circuit` counts gate-list length (`C.gates.length`) as circuit size and treats
  `const`, `input`, and `neg` as adding depth `0`, while `andGate`, `orGate`, and `mod3`
  each add depth `1`.
- The Razborov–Rudich barrier statements are conditional on a `PRFSecure` circuit ensemble
  for the target size bound `S` (and apply unconditionally to `AC0PRFEnsemble`, which is
  distinguished outright with advantage `≥ 1 / 2`).
-/

namespace PNP.AC0ParityLowerBound

open PNP.BinaryMachine PNP.OracleCircuit PNP.SATCertificate
open PNP.ConstructiveKarpLipton PNP.NaturalProofsBarrier

/-- Binary input word represented as a list of Booleans. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: `parityWord`, `InP parityWord`, and `InNP parityWord` -/

/-- Exact Boolean parity function on bitstrings: `true` iff an odd number of bits are `true`. -/
def parityWord (xs : Word) : Bool :=
  xs.foldl xor false

private theorem foldl_xor_eq (init : Bool) (xs : Word) :
    xs.foldl xor init = xor init (parityWord xs) := by
  induction xs generalizing init with
  | nil => simp only [List.foldl_nil, parityWord, Bool.xor_false]
  | cons b xs ih =>
      simp only [parityWord, List.foldl_cons, Bool.false_xor] at ih ⊢
      rw [ih (xor init b), ih b, Bool.xor_assoc]

/-- The empty word has even (`false`) parity. -/
@[simp] theorem parityWord_nil : parityWord [] = false := rfl

/-- Prepending a bit `b` XORs `b` with the parity of the tail `xs`. -/
theorem parityWord_cons (b : Bool) (xs : Word) :
    parityWord (b :: xs) = xor b (parityWord xs) := by
  simp only [parityWord, List.foldl_cons, Bool.false_xor]
  exact foldl_xor_eq b xs

/-- `parityWord` is a homomorphism from list concatenation to Boolean `xor`. -/
theorem parityWord_append (xs ys : Word) :
    parityWord (xs ++ ys) = xor (parityWord xs) (parityWord ys) := by
  induction xs with
  | nil => simp only [List.nil_append, parityWord_nil, Bool.false_xor]
  | cons b xs ih =>
      rw [List.cons_append, parityWord_cons, parityWord_cons, ih, Bool.xor_assoc]

/-- Flipping any single bit at index `i < xs.length` negates `parityWord xs`. -/
theorem parityWord_set_not {xs : Word} {i : Nat} (hi : i < xs.length) :
    parityWord (xs.set i (!xs[i])) = !parityWord xs := by
  induction xs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons b xs ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, List.getElem_cons_zero, parityWord_cons]
          cases b <;> cases parityWord xs <;> rfl
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.set_cons_succ, List.getElem_cons_succ, parityWord_cons,
            ih (Nat.lt_of_succ_lt_succ hi)]
          cases b <;> cases parityWord xs <;> rfl

/-- 3-state `BinaryMachine.Program` deciding `parityWord x` in `x.length + 1` steps.
State `0` tracks even parity (`false`), state `1` tracks odd parity (`true`),
and state `2` halts immediately (`opcode = 0`). -/
def parityProg : BinaryMachine.Program :=
  [ [(2, 4), (0, 2), (1, 2)],
    [(2, 5), (1, 2), (0, 2)],
    [(2, 0), (2, 0), (2, 0)] ]

private theorem parityProg_step_halt (l r : List Symbol) (b : Bool) :
    BinaryMachine.step parityProg (2, l, some b, r) = none := by
  simp only [BinaryMachine.step, BinaryMachine.lookup, parityProg, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.bind_some, Encodable.encode]
  cases b <;> rfl

private theorem parityProg_haltOutput (l r : List Symbol) (b : Bool) :
    BinaryMachine.haltOutput parityProg (2, l, some b, r) = some b := by
  simp only [BinaryMachine.haltOutput, BinaryMachine.lookup, parityProg, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.bind_some, Encodable.encode]
  cases b <;> rfl

private theorem parityProg_run (st : Bool) (l : List Symbol) (xs : Word) :
    ∀ fuel : Nat, xs.length + 1 ≤ fuel →
      ∃ l' r',
        (BinaryMachine.boundedRun parityProg fuel
          (if st then 1 else 0, l, (xs.map some).head?.getD none, (xs.map some).tail)).1 =
          (2, l', some (xor st (parityWord xs)), r') := by
  induction xs generalizing st l with
  | nil =>
      intro fuel hfuel
      cases fuel with
      | zero => exact absurd hfuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
      | succ fuel =>
          have hstep : BinaryMachine.step parityProg (if st then 1 else 0, l, none, []) =
              some (2, l, some st, []) := by
            cases st <;> rfl
          have hrun : ∀ k l0 r0 b0,
              (BinaryMachine.boundedRun parityProg k (2, l0, some b0, r0)).1 = (2, l0, some b0, r0) := by
            intro k; induction k with
            | zero => intro _ _ _; rfl
            | succ k ihk =>
                intro l0 r0 b0
                rw [BinaryMachine.boundedRun_succ]
                simp only [BinaryMachine.tick, parityProg_step_halt, ihk]
          refine ⟨l, [], ?_⟩
          have h1 : (BinaryMachine.boundedRun parityProg (fuel + 1)
              (if st then 1 else 0, l, none, [])).1 =
              (BinaryMachine.boundedRun parityProg fuel (2, l, some st, [])).1 := by
            rw [BinaryMachine.boundedRun_eq, PNP.ClockedSearch.run]
            simp only [hstep]
            rw [← BinaryMachine.boundedRun_eq]
          rw [show (List.map some ([] : Word)).head?.getD none = none by rfl,
            show (List.map some ([] : Word)).tail = [] by rfl, h1, hrun]
          simp only [parityWord_nil, Bool.xor_false]
  | cons b xs ih =>
      intro fuel hfuel
      cases fuel with
      | zero => exact absurd hfuel (Nat.not_le_of_gt (Nat.zero_lt_succ _))
      | succ fuel =>
          simp only [List.length_cons] at hfuel
          have hstep : BinaryMachine.step parityProg
              (if st then 1 else 0, l, some b, xs.map some) =
              some (if xor st b then 1 else 0, some b :: l,
                (xs.map some).head?.getD none, (xs.map some).tail) := by
            cases st <;> cases b <;> rfl
          have hrun : (BinaryMachine.boundedRun parityProg (fuel + 1)
              (if st then 1 else 0, l, some b, xs.map some)).1 =
              (BinaryMachine.boundedRun parityProg fuel
                (if xor st b then 1 else 0, some b :: l,
                  (xs.map some).head?.getD none, (xs.map some).tail)).1 := by
            rw [BinaryMachine.boundedRun_eq, PNP.ClockedSearch.run]
            simp only [hstep]
            rw [← BinaryMachine.boundedRun_eq]
          obtain ⟨l', r', hl'⟩ := ih (xor st b) (some b :: l) fuel (by omega)
          refine ⟨l', r', ?_⟩
          simp only [List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons]
          rw [hrun, hl', parityWord_cons, Bool.xor_assoc]

-- Evaluates `parityProg` from the initial configuration in `1 * (x.length + 1) ^ 1` steps.
private theorem parityProg_eval_nil (x : Word) :
    BinaryMachine.evaluate parityProg x (1 * (x.length + 1) ^ 1) =
      some (parityWord x) := by
  have hfuel : x.length + 1 ≤ 1 * (x.length + 1) ^ 1 := by rw [Nat.pow_one, Nat.one_mul]
  obtain ⟨l', r', hl'⟩ := parityProg_run false [] x (1 * (x.length + 1) ^ 1) hfuel
  unfold BinaryMachine.evaluate BinaryMachine.initial
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at hl'
  rw [hl', parityProg_haltOutput]

/-- `parityWord` belongs to `SATCertificate.InP`, decided by `parityProg` in `1 * (x.length + 1) ^ 1` steps. -/
theorem parityWord_inP : SATCertificate.InP parityWord :=
  ⟨parityProg, 1, 1, parityProg_eval_nil⟩

/-- `parityWord` belongs to `SATCertificate.InNP`, witnessed by `parityProg` with empty witness (`cw = 0`). -/
theorem parityWord_inNP : SATCertificate.InNP parityWord := by
  refine ⟨parityProg, 0, 0, 1, 1, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨[], (Nat.zero_mul _).symm, ?_⟩
    change BinaryMachine.evaluate parityProg (x ++ []) _ = some true
    rw [List.append_nil, parityProg_eval_nil, hx]
  · rintro ⟨w, hw, hev⟩
    rw [Nat.zero_mul] at hw
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hw
    rw [List.append_nil, parityProg_eval_nil] at hev
    exact Option.some.inj hev

/-! ## Section 2: Exact Depth-2 (`DNF` & `CNF`) Exponential Lower Bounds -/

/-- A propositional literal over `n` Boolean variables. -/
structure Literal (n : Nat) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

/-- Evaluates literal `l` under assignment `x : Fin n → Bool` (`x l.var` if positive, `!x l.var` if negated). -/
def Literal.eval {n : Nat} (x : Fin n → Bool) (l : Literal n) : Bool :=
  if l.pos then x l.var else !x l.var

/-- Conjunctive term represented as a list of literals over `n` variables. -/
abbrev Term (n : Nat) := List (Literal n)
/-- Evaluates a conjunctive `Term` as the conjunction (`List.all`) of its literals. -/
def Term.eval {n : Nat} (x : Fin n → Bool) (t : Term n) : Bool := t.all (Literal.eval x)

/-- Disjunctive normal form formula represented as a list of conjunctive `Term`s. -/
abbrev DNF (n : Nat) := List (Term n)
/-- Evaluates a `DNF` as the disjunction (`List.any`) of its terms. -/
def DNF.eval {n : Nat} (x : Fin n → Bool) (f : DNF n) : Bool := f.any (Term.eval x)

/-- Disjunctive clause represented as a list of literals over `n` variables. -/
abbrev Clause (n : Nat) := List (Literal n)
/-- Evaluates a disjunctive `Clause` as the disjunction (`List.any`) of its literals. -/
def Clause.eval {n : Nat} (x : Fin n → Bool) (c : Clause n) : Bool := c.any (Literal.eval x)

/-- Conjunctive normal form formula represented as a list of disjunctive `Clause`s. -/
abbrev CNF (n : Nat) := List (Clause n)
/-- Evaluates a `CNF` as the conjunction (`List.all`) of its clauses. -/
def CNF.eval {n : Nat} (x : Fin n → Bool) (f : CNF n) : Bool := f.all (Clause.eval x)

/-- Parity on `Fin n → Bool`. -/
def parityVec {n : Nat} (x : Fin n → Bool) : Bool :=
  parityWord (List.ofFn x)

/-- For any `n`-bit word `w`, `parityVec (wordAssignment w)` agrees with `parityWord w`. -/
theorem parityVec_wordAssignment {n : Nat} {w : Word} (hw : w.length = n) :
    parityVec (wordAssignment (m := n) w) = parityWord w := by
  unfold parityVec
  congr 1
  apply List.ext_getElem (by simp only [List.length_ofFn, hw])
  intro i hi1 hi2
  simp only [List.getElem_ofFn, wordAssignment, OracleCircuit.lookup,
    List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem parityVec_flip {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    parityVec (fun j => if j = i then !x i else x j) = !parityVec x := by
  unfold parityVec
  let xs := List.ofFn x
  have hi : i.val < xs.length := by simp only [xs, List.length_ofFn]; exact i.isLt
  have hset : List.ofFn (fun j : Fin n => if j = i then !x i else x j) = xs.set i.val (!xs[i.val]) := by
    apply List.ext_getElem (by simp only [xs, List.length_ofFn, List.length_set])
    intro k hk1 hk2
    simp only [xs, List.getElem_ofFn, List.getElem_set]
    by_cases hk : i.val = k
    · have hk_lt : k < n := by simp only [List.length_ofFn] at hk1; exact hk1
      have hk_eq : (⟨k, hk_lt⟩ : Fin n) = i := Fin.ext hk.symm
      simp only [hk, hk_eq, ↓reduceIte]
    · have hk_lt : k < n := by simp only [List.length_ofFn] at hk1; exact hk1
      have hk_ne : (⟨k, hk_lt⟩ : Fin n) ≠ i := fun h => hk (congrArg Fin.val h).symm
      simp only [hk, hk_ne, ↓reduceIte]
  rw [hset]
  exact parityWord_set_not hi

private theorem literal_eval_flip {n : Nat} (x : Fin n → Bool) (i : Fin n) (l : Literal n)
    (hne : l.var ≠ i) :
    l.eval (fun j => if j = i then !x i else x j) = l.eval x := by
  simp only [Literal.eval, hne, ↓reduceIte]

private theorem term_eval_flip_of_missing {n : Nat} (x : Fin n → Bool) (i : Fin n) (t : Term n)
    (hmiss : ∀ l ∈ t, l.var ≠ i) :
    t.eval (fun j => if j = i then !x i else x j) = t.eval x := by
  unfold Term.eval
  induction t with
  | nil => rfl
  | cons l t ih =>
      simp only [List.all_cons]
      rw [literal_eval_flip x i l (hmiss l List.mem_cons_self),
        ih (fun l' hl' => hmiss l' (List.mem_cons_of_mem l hl'))]

private theorem clause_eval_flip_of_missing {n : Nat} (x : Fin n → Bool) (i : Fin n) (c : Clause n)
    (hmiss : ∀ l ∈ c, l.var ≠ i) :
    c.eval (fun j => if j = i then !x i else x j) = c.eval x := by
  unfold Clause.eval
  induction c with
  | nil => rfl
  | cons l c ih =>
      simp only [List.any_cons]
      rw [literal_eval_flip x i l (hmiss l List.mem_cons_self),
        ih (fun l' hl' => hmiss l' (List.mem_cons_of_mem l hl'))]

private theorem list_filter_nil_of_all_false {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, hx => by
      simp only [List.filter_cons, hx x List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
      exact list_filter_nil_of_all_false p xs (fun y hy => hx y (List.mem_cons_of_mem x hy))

private theorem list_all_false_exists_mem {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.all p = false → ∃ x ∈ xs, p x = false
  | [], h => by cases h
  | x :: xs, h => by
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with hx | hxs
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · obtain ⟨y, hy, hpy⟩ := list_all_false_exists_mem p xs hxs
        exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩

private theorem list_any_eq_false_forall {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.any p = false → ∀ x ∈ xs, p x = false
  | [], _ => fun _ hx => by cases hx
  | x :: xs, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · exact h.1
      · exact list_any_eq_false_forall p xs h.2 y hys

private theorem decide_ne_eq_false {α : Type} [DecidableEq α] {a b : α}
    (h : decide (a ≠ b) = false) : a = b :=
  Decidable.byContradiction fun hne => by
    rw [decide_eq_true hne] at h; cases h

private theorem nat_even_or_odd (n : Nat) : ∃ m : Nat, n = 2 * m ∨ n = 2 * m + 1 := by
  induction n with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ n ih =>
      rcases ih with ⟨m, rfl | rfl⟩
      · exact ⟨m, Or.inr rfl⟩
      · exact ⟨m + 1, Or.inl (by omega)⟩

private theorem mem_var_of_flip_ne {n : Nat} (xs : List (Literal n)) (i : Fin n)
    (hno : (∀ l ∈ xs, l.var ≠ i) → False) : ∃ l ∈ xs, l.var = i := by
  cases hany : xs.any (fun l => decide (l.var = i)) with
  | true => obtain ⟨l, hl, hv⟩ := List.any_eq_true.mp hany; exact ⟨l, hl, decide_eq_true_eq.mp hv⟩
  | false =>
      exact absurd (fun l hl heq => by
        have := list_any_eq_false_forall (fun l : Literal n => decide (l.var = i)) xs hany l hl
        rw [heq, decide_eq_true rfl] at this; cases this) hno

private theorem term_unique_of_implies_parity {n : Nat} (t : Term n)
    (ht : ∀ x, t.eval x = true → parityVec x = true)
    {x y : Fin n → Bool} (hx : t.eval x = true) (hy : t.eval y = true) : x = y := by
  funext i
  have hmem : ∃ l ∈ t, l.var = i := mem_var_of_flip_ne t i fun hmiss => by
    let x' : Fin n → Bool := fun j => if j = i then !x i else x j
    have hx' : t.eval x' = true := by rw [term_eval_flip_of_missing x i t hmiss]; exact hx
    have hp1 : parityVec x = true := ht x hx
    have hp2 : parityVec x' = true := ht x' hx'
    rw [parityVec_flip, hp1] at hp2; cases hp2
  obtain ⟨l, hl_mem, rfl⟩ := hmem
  have hlx : l.eval x = true := (List.all_eq_true.mp hx) l hl_mem
  have hly : l.eval y = true := (List.all_eq_true.mp hy) l hl_mem
  cases hp : l.pos
  · simp only [Literal.eval, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hlx hly
    exact hlx.trans hly.symm
  · simp only [Literal.eval, hp, ↓reduceIte] at hlx hly
    exact hlx.trans hly.symm

private theorem clause_unique_false_of_parity_implies {n : Nat} (c : Clause n)
    (hc : ∀ x, parityVec x = true → c.eval x = true)
    {x y : Fin n → Bool} (hx : c.eval x = false) (hy : c.eval y = false) : x = y := by
  funext i
  have hmem : ∃ l ∈ c, l.var = i := mem_var_of_flip_ne c i fun hmiss => by
    let x' : Fin n → Bool := fun j => if j = i then !x i else x j
    have hx' : c.eval x' = false := by rw [clause_eval_flip_of_missing x i c hmiss]; exact hx
    have hpx : parityVec x = false := by
      cases hp : parityVec x with
      | false => rfl
      | true => have := hc x hp; rw [hx] at this; cases this
    have hpx' : parityVec x' = true := by rw [parityVec_flip, hpx]; rfl
    have := hc x' hpx'; rw [hx'] at this; cases this
  obtain ⟨l, hl_mem, rfl⟩ := hmem
  have hlx : l.eval x = false := by
    cases hb : l.eval x with
    | false => rfl
    | true =>
        have : c.eval x = true := List.any_eq_true.mpr ⟨l, hl_mem, hb⟩
        rw [hx] at this; cases this
  have hly : l.eval y = false := by
    cases hb : l.eval y with
    | false => rfl
    | true =>
        have : c.eval y = true := List.any_eq_true.mpr ⟨l, hl_mem, hb⟩
        rw [hy] at this; cases this
  cases hp : l.pos
  · simp only [Literal.eval, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at hlx hly
    exact hlx.trans hly.symm
  · simp only [Literal.eval, hp, ↓reduceIte] at hlx hly
    exact hlx.trans hly.symm

/-- Constructive `removeFirst` for `List.Nodup` injection counting (`Classical.choice`-free). -/
private def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if y = a then ys else y :: eraseFirst a ys

private theorem eraseFirst_length_succ {α : Type} [DecidableEq α] {a : α} :
    ∀ {ys : List α}, a ∈ ys → (eraseFirst a ys).length + 1 = ys.length
  | [], h => by cases h
  | y :: ys, h => by
      refine if hy : y = a then ?_ else ?_
      · simp only [eraseFirst, hy, ↓reduceIte, List.length_cons]
      · rcases List.mem_cons.mp h with rfl | hm
        · exact absurd rfl hy
        · simp only [eraseFirst, hy, ↓reduceIte, List.length_cons, eraseFirst_length_succ hm]

private theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {ys : List α}, b ∈ ys → b ∈ eraseFirst a ys
  | [], hb => hb
  | y :: ys, hb => by
      refine if hy : y = a then ?_ else ?_
      · rcases List.mem_cons.mp hb with rfl | hm
        · exact absurd hy hne
        · simpa only [eraseFirst, hy, ↓reduceIte] using hm
      · simp only [eraseFirst, hy, ↓reduceIte]
        rcases List.mem_cons.mp hb with rfl | hm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem y (mem_eraseFirst_of_ne hne hm)

private theorem nodup_subset_length_le {β : Type} [DecidableEq β] :
    ∀ (A B : List β), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, B, hnd, hsub => by
      obtain ⟨ha_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have haB : a ∈ B := hsub a List.mem_cons_self
      have hlen := eraseFirst_length_succ haB
      have hsub' : ∀ x ∈ xs, x ∈ eraseFirst a B := fun x hx =>
        mem_eraseFirst_of_ne (fun heq => by rw [heq] at hx; exact ha_not hx)
          (hsub x (List.mem_cons_of_mem a hx))
      have ih := nodup_subset_length_le xs (eraseFirst a B) hxs_nd hsub'
      simp only [List.length_cons]
      omega

private theorem map_nodup_of_inj {α β : Type} {A : List α} (g : α → β)
    (hnd : A.Nodup) (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, g a₁ = g a₂ → a₁ = a₂) :
    (A.map g).Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      obtain ⟨ha_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih hxs_nd fun u hu v hv heq =>
        hinj u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv) heq⟩
      rintro ⟨u, hu_xs, heq⟩
      have hu_eq : u = a := hinj u (List.mem_cons_of_mem a hu_xs) a List.mem_cons_self heq
      rw [hu_eq] at hu_xs
      exact ha_not hu_xs

/-- Constructive injective-map cardinality bound (`Classical.choice`-free). -/
theorem list_length_le_of_inj_mem {α β : Type} [DecidableEq β]
    {A : List α} {B : List β} (g : α → β) (hnd : A.Nodup)
    (hmem : ∀ a ∈ A, g a ∈ B) (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, g a₁ = g a₂ → a₁ = a₂) :
    A.length ≤ B.length := by
  have h1 : (A.map g).length ≤ B.length :=
    nodup_subset_length_le (A.map g) B (map_nodup_of_inj g hnd hinj)
      (fun b hb => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb; exact hmem a ha)
  rwa [List.length_map] at h1

/-- List of all `n`-bit words whose `parityWord` value equals `b`. -/
def parityWords (b : Bool) (n : Nat) : List Word :=
  (wordsOfLen n).filter (fun w => parityWord w == b)

private theorem filter_map_cons_parity (b c : Bool) (ws : List Word) :
    ((ws.map (c :: ·)).filter (fun w => parityWord w == b)).length =
      (ws.filter (fun w => parityWord w == xor c b)).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.map_cons, List.filter_cons, parityWord_cons]
      by_cases hc : xor c (parityWord w) = b
      · have hc1 : (xor c (parityWord w) == b) = true := beq_iff_eq.mpr hc
        have hc2 : (parityWord w == xor c b) = true := by
          cases c <;> cases hpw : parityWord w <;> cases b <;> first | rfl | (rw [hpw] at hc; cases hc)
        simp only [hc1, hc2, ↓reduceIte, List.length_cons, ih]
      · have hc1 : (xor c (parityWord w) == b) = false := beq_false_of_ne hc
        have hc2 : (parityWord w == xor c b) = false := by
          cases c <;> cases hpw : parityWord w <;> cases b <;> first | rfl | (exact absurd (by rw [hpw]; rfl) hc)
        simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, ih]

private theorem filter_true_add_false_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := filter_true_add_false_length p xs
      cases hx : p x <;> simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- For every `n ≥ 1` and `b : Bool`, exactly `2 ^ (n - 1)` words of length `n` have parity `b`. -/
theorem parityWords_length {n : Nat} (hn : 1 ≤ n) (b : Bool) :
    (parityWords b n).length = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [Nat.add_sub_cancel, parityWords, wordsOfLen, List.filter_append, List.length_append,
    filter_map_cons_parity, Bool.false_xor, Bool.true_xor]
  have hsum := filter_true_add_false_length (fun w => parityWord w == b) (wordsOfLen m)
  have hnot : (wordsOfLen m).filter (fun w => parityWord w == !b) =
      (wordsOfLen m).filter (fun w => !(parityWord w == b)) := by
    apply List.filter_congr; intro w _; cases parityWord w <;> cases b <;> rfl
  rw [hnot, hsum, wordsOfLen_length]

private theorem wordAssignment_ofFn {n : Nat} (x : Fin n → Bool) :
    wordAssignment (m := n) (List.ofFn x) = x := by
  funext i
  have hi : i.val < (List.ofFn x).length := by rw [List.length_ofFn]; exact i.isLt
  simp only [wordAssignment, OracleCircuit.lookup, List.getElem?_eq_getElem hi,
    Option.getD_some, List.getElem_ofFn, Fin.eta]

private theorem list_eq_of_wordAssignment_eq {n : Nat} {w₁ w₂ : Word}
    (h1 : w₁.length = n) (h2 : w₂.length = n)
    (h : wordAssignment (m := n) w₁ = wordAssignment (m := n) w₂) : w₁ = w₂ := by
  apply List.ext_getElem (h1.trans h2.symm)
  intro i hi1 hi2
  have h' := congrFun h ⟨i, by omega⟩
  simp only [wordAssignment, OracleCircuit.lookup, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2, Option.getD_some] at h'
  exact h'

/-- Depth-2 DNF lower bound: every `DNF` on `n ≥ 1` variables computing `parityWord` requires at least `2 ^ (n - 1)` terms. -/
theorem parity_dnf_requires_exp_terms {n : Nat} (hn : 1 ≤ n) (f : DNF n)
    (hf : ∀ w : Word, w.length = n → f.eval (wordAssignment (m := n) w) = parityWord w) :
    2 ^ (n - 1) ≤ f.length := by
  have hnd : (parityWords true n).Nodup := (wordsOfLen_nodup n).filter _
  let pickTerm : Word → Term n := fun w => (f.find? (fun t => t.eval (wordAssignment w))).getD []
  have hmem : ∀ w ∈ parityWords true n, pickTerm w ∈ f := by
    intro w hw
    obtain ⟨hw_len, hw_par⟩ := List.mem_filter.mp hw
    have hwl := (mem_wordsOfLen_iff n w).mp hw_len
    have hpar : parityWord w = true := beq_iff_eq.mp hw_par
    have hev : f.eval (wordAssignment (m := n) w) = true := by rw [hf w hwl, hpar]
    obtain ⟨t, ht_mem, ht_ev⟩ := List.any_eq_true.mp hev
    have hne : f.find? (fun t => t.eval (wordAssignment w)) ≠ none := by
      intro hnone
      have := List.find?_eq_none.mp hnone t ht_mem
      rw [ht_ev] at this; exact absurd rfl this
    cases hfind : f.find? (fun t => t.eval (wordAssignment w)) with
    | none => exact absurd hfind hne
    | some _ =>
        simp only [pickTerm, hfind, Option.getD_some]
        exact List.mem_of_find?_eq_some hfind
  have hinj : ∀ w₁ ∈ parityWords true n, ∀ w₂ ∈ parityWords true n,
      pickTerm w₁ = pickTerm w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨hw1_len, hw1_par⟩ := List.mem_filter.mp hw₁
    obtain ⟨hw2_len, hw2_par⟩ := List.mem_filter.mp hw₂
    have hwl1 := (mem_wordsOfLen_iff n w₁).mp hw1_len
    have hwl2 := (mem_wordsOfLen_iff n w₂).mp hw2_len
    have find_ok : ∀ (w : Word) (hwl : w.length = n) (hpar : parityWord w = true),
        (pickTerm w) ∈ f ∧ (pickTerm w).eval (wordAssignment w) = true := by
      intro w hwl hpar
      have hev : f.eval (wordAssignment (m := n) w) = true := by rw [hf w hwl, hpar]
      obtain ⟨t, ht_mem, ht_ev⟩ := List.any_eq_true.mp hev
      cases hfind : f.find? (fun t => t.eval (wordAssignment w)) with
      | none =>
          have := List.find?_eq_none.mp hfind t ht_mem; rw [ht_ev] at this; exact absurd rfl this
      | some _ =>
          simp only [pickTerm, hfind, Option.getD_some]
          exact ⟨List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩
    obtain ⟨ht1_mem, ht1_ev⟩ := find_ok w₁ hwl1 (beq_iff_eq.mp hw1_par)
    obtain ⟨_, ht2_ev⟩ := find_ok w₂ hwl2 (beq_iff_eq.mp hw2_par)
    rw [← heq] at ht2_ev
    have himp : ∀ x : Fin n → Bool, (pickTerm w₁).eval x = true → parityVec x = true := by
      intro x hx
      have hfev : f.eval x = true := List.any_eq_true.mpr ⟨pickTerm w₁, ht1_mem, hx⟩
      have hpar_eq := hf (List.ofFn x) List.length_ofFn
      rw [wordAssignment_ofFn, hfev] at hpar_eq
      exact hpar_eq.symm
    exact list_eq_of_wordAssignment_eq hwl1 hwl2
      (term_unique_of_implies_parity (pickTerm w₁) himp ht1_ev ht2_ev)
  have hle := list_length_le_of_inj_mem pickTerm hnd hmem hinj
  rwa [parityWords_length hn true] at hle

/-- Depth-2 CNF lower bound: every `CNF` on `n ≥ 1` variables computing `parityWord` requires at least `2 ^ (n - 1)` clauses. -/
theorem parity_cnf_requires_exp_clauses {n : Nat} (hn : 1 ≤ n) (f : CNF n)
    (hf : ∀ w : Word, w.length = n → f.eval (wordAssignment (m := n) w) = parityWord w) :
    2 ^ (n - 1) ≤ f.length := by
  have hnd : (parityWords false n).Nodup := (wordsOfLen_nodup n).filter _
  let pickClause : Word → Clause n := fun w => (f.find? (fun c => !c.eval (wordAssignment w))).getD []
  have hmem : ∀ w ∈ parityWords false n, pickClause w ∈ f := by
    intro w hw
    obtain ⟨hw_len, hw_par⟩ := List.mem_filter.mp hw
    have hwl := (mem_wordsOfLen_iff n w).mp hw_len
    have hpar : parityWord w = false := beq_iff_eq.mp hw_par
    have hev : f.eval (wordAssignment (m := n) w) = false := by rw [hf w hwl, hpar]
    have hnot : ∃ c ∈ f, c.eval (wordAssignment (m := n) w) = false :=
      list_all_false_exists_mem (Clause.eval (wordAssignment (m := n) w)) f hev
    obtain ⟨c, hc_mem, hc_ev⟩ := hnot
    cases hfind : f.find? (fun c => !c.eval (wordAssignment w)) with
    | none =>
        have hfalse := List.find?_eq_none.mp hfind c hc_mem
        exact False.elim (hfalse (by rw [hc_ev]; rfl))
    | some _ =>
        simp only [pickClause, hfind, Option.getD_some]
        exact List.mem_of_find?_eq_some hfind
  have hinj : ∀ w₁ ∈ parityWords false n, ∀ w₂ ∈ parityWords false n,
      pickClause w₁ = pickClause w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨hw1_len, hw1_par⟩ := List.mem_filter.mp hw₁
    obtain ⟨hw2_len, hw2_par⟩ := List.mem_filter.mp hw₂
    have hwl1 := (mem_wordsOfLen_iff n w₁).mp hw1_len
    have hwl2 := (mem_wordsOfLen_iff n w₂).mp hw2_len
    have find_ok : ∀ (w : Word) (hwl : w.length = n) (hpar : parityWord w = false),
        (pickClause w) ∈ f ∧ (pickClause w).eval (wordAssignment w) = false := by
      intro w hwl hpar
      have hev : f.eval (wordAssignment (m := n) w) = false := by rw [hf w hwl, hpar]
      have hnot : ∃ c ∈ f, c.eval (wordAssignment (m := n) w) = false :=
        list_all_false_exists_mem (Clause.eval (wordAssignment (m := n) w)) f hev
      obtain ⟨c, hc_mem, hc_ev⟩ := hnot
      cases hfind : f.find? (fun c => !c.eval (wordAssignment w)) with
      | none =>
          have hfalse := List.find?_eq_none.mp hfind c hc_mem
          exact False.elim (hfalse (by rw [hc_ev]; rfl))
      | some _ =>
          simp only [pickClause, hfind, Option.getD_some]
          have hs := List.find?_some hfind
          simp only [Bool.not_eq_true'] at hs
          exact ⟨List.mem_of_find?_eq_some hfind, hs⟩
    obtain ⟨hc1_mem, hc1_ev⟩ := find_ok w₁ hwl1 (beq_iff_eq.mp hw1_par)
    obtain ⟨_, hc2_ev⟩ := find_ok w₂ hwl2 (beq_iff_eq.mp hw2_par)
    rw [← heq] at hc2_ev
    have himp : ∀ x : Fin n → Bool, parityVec x = true → (pickClause w₁).eval x = true := by
      intro x hx
      have hpar_eq := hf (List.ofFn x) List.length_ofFn
      rw [wordAssignment_ofFn] at hpar_eq
      change parityWord (List.ofFn x) = true at hx
      rw [hx] at hpar_eq
      exact List.all_eq_true.mp hpar_eq (pickClause w₁) hc1_mem
    exact list_eq_of_wordAssignment_eq hwl1 hwl2
      (clause_unique_false_of_parity_implies (pickClause w₁) himp hc1_ev hc2_ev)
  have hle := list_length_le_of_inj_mem pickClause hnd hmem hinj
  rwa [parityWords_length hn false] at hle

/-! ## Section 3: Concrete `F3`, Multilinear Monomials, & Binomial Counting -/

/-- Concrete 3-element prime field `F₃ = {0, +1, -1}` (`Classical.choice`-free). -/
inductive F3 where
  | zero
  | one
  | negOne
  deriving DecidableEq, Repr

namespace F3

/-- Addition in the prime field `F3`. -/
def add : F3 → F3 → F3
  | .zero, b => b
  | a, .zero => a
  | .one, .one => .negOne
  | .one, .negOne => .zero
  | .negOne, .one => .zero
  | .negOne, .negOne => .one

/-- Additive negation in `F3`. -/
def neg : F3 → F3
  | .zero => .zero
  | .one => .negOne
  | .negOne => .one

/-- Subtraction in `F3` (`add a (neg b)`). -/
def sub (a b : F3) : F3 := add a (neg b)

/-- Multiplication in the prime field `F3`. -/
def mul : F3 → F3 → F3
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, b => b
  | a, .one => a
  | .negOne, .negOne => .one

instance : Add F3 := ⟨add⟩
instance : Neg F3 := ⟨neg⟩
instance : Sub F3 := ⟨sub⟩
instance : Mul F3 := ⟨mul⟩

/-- Commutativity of addition in `F3`. -/
theorem add_comm (a b : F3) : a + b = b + a := by cases a <;> cases b <;> rfl
/-- Associativity of addition in `F3`. -/
theorem add_assoc (a b c : F3) : (a + b) + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> rfl
/-- Left additive identity in `F3`. -/
@[simp] theorem zero_add (a : F3) : F3.zero + a = a := by cases a <;> rfl
/-- Right additive identity in `F3`. -/
@[simp] theorem add_zero (a : F3) : a + F3.zero = a := by cases a <;> rfl
/-- Right additive inverse law in `F3`. -/
@[simp] theorem add_neg_self (a : F3) : a + (-a) = F3.zero := by cases a <;> rfl
/-- Definitional characterization `a - b = a + (-b)` in `F3`. -/
theorem sub_eq_add_neg (a b : F3) : a - b = a + (-b) := rfl
/-- Commutativity of multiplication in `F3`. -/
theorem mul_comm (a b : F3) : a * b = b * a := by cases a <;> cases b <;> rfl
/-- Associativity of multiplication in `F3`. -/
theorem mul_assoc (a b c : F3) : (a * b) * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl
/-- Left-commutativity `a * (b * c) = b * (a * c)` in `F3`. -/
theorem mul_left_comm (a b c : F3) : a * (b * c) = b * (a * c) := by
  cases a <;> cases b <;> cases c <;> rfl
/-- Left multiplicative identity in `F3`. -/
@[simp] theorem one_mul (a : F3) : F3.one * a = a := by cases a <;> rfl
/-- Right multiplicative identity in `F3`. -/
@[simp] theorem mul_one (a : F3) : a * F3.one = a := by cases a <;> rfl
/-- Left multiplicative absorption of `F3.zero`. -/
@[simp] theorem zero_mul (a : F3) : F3.zero * a = F3.zero := by cases a <;> rfl
/-- Right multiplicative absorption of `F3.zero`. -/
@[simp] theorem mul_zero (a : F3) : a * F3.zero = F3.zero := by cases a <;> rfl
/-- Left distributivity of multiplication over addition in `F3`. -/
theorem left_distrib (a b c : F3) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> rfl
/-- Right distributivity of multiplication over addition in `F3`. -/
theorem right_distrib (a b c : F3) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> rfl
/-- Left multiplication by `F3.negOne` equals negation. -/
@[simp] theorem neg_one_mul (a : F3) : F3.negOne * a = -a := by cases a <;> rfl
/-- Right multiplication by `F3.negOne` equals negation. -/
@[simp] theorem mul_neg_one (a : F3) : a * F3.negOne = -a := by cases a <;> rfl
/-- Left sign pull-out `(-a) * b = -(a * b)` in `F3`. -/
theorem neg_mul (a b : F3) : (-a) * b = -(a * b) := by cases a <;> cases b <;> rfl
/-- Right sign pull-out `a * (-b) = -(a * b)` in `F3`. -/
theorem mul_neg (a b : F3) : a * (-b) = -(a * b) := by cases a <;> cases b <;> rfl
/-- Subtracting an `F3` element from itself yields `F3.zero`. -/
@[simp] theorem sub_self (a : F3) : a - a = F3.zero := by cases a <;> rfl

/-- Equivalence `a = c - b ↔ b + a = c` in `F3`. -/
theorem eq_sub_iff_add_eq (a b c : F3) : a = c - b ↔ b + a = c := by
  cases a <;> cases b <;> cases c <;> constructor <;> intro h <;> first | rfl | cases h

/-- Fermat's little theorem in `F3`: every nonzero element squares to `F3.one`. -/
theorem mul_self_eq_one_of_ne_zero {a : F3} (ha : a ≠ .zero) : a * a = .one := by
  cases a with
  | zero => exact absurd rfl ha
  | one | negOne => rfl

/-- In `F3`, `1 - a^2 = 0` iff `a ≠ 0` (the basis of the `MOD3` / Razborov–Smolensky squaring trick). -/
theorem one_sub_sq_eq_zero_iff (a : F3) : F3.one - a * a = .zero ↔ a ≠ .zero := by
  cases a
  · constructor
    · intro h; cases h
    · intro h; exact absurd rfl h
  · constructor
    · intro _ h; cases h
    · intro _; rfl
  · constructor
    · intro _ h; cases h
    · intro _; rfl

/-- For nonzero `z : F3`, the affine map `a ↦ a * z + b` is a bijection on `F3`. -/
theorem add_left_eq_iff (z : F3) (hne : z ≠ .zero) (b target : F3) :
    ∃! a : F3, a * z + b = target := by
  have h1 : (target - b) * z * z + b = target := by
    rw [mul_assoc, mul_self_eq_one_of_ne_zero hne, mul_one]
    cases b <;> cases target <;> rfl
  refine ⟨(target - b) * z, h1, fun a h => ?_⟩
  have h2 : (a * z + b - b) * z = a := by
    have hsub : ∀ x : F3, x + b - b = x := by cases b <;> intro x <;> cases x <;> rfl
    rw [hsub, mul_assoc, mul_self_eq_one_of_ne_zero hne, mul_one]
  rw [← h2, h]

end F3

/-- `{0, 1}` embedding of `Bool` into `F3`: `false ↦ 0, true ↦ 1`. -/
def boolToBitF3 : Bool → F3
  | false => .zero
  | true => .one

/-- `{+1, -1}` embedding of `Bool` into `F3`: `false ↦ 1, true ↦ -1`. -/
def boolToSignF3 : Bool → F3
  | false => .one
  | true => .negOne

/-- `boolToBitF3` is injective. -/
theorem boolToBitF3_inj {a b : Bool} (h : boolToBitF3 a = boolToBitF3 b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- `boolToSignF3` is injective. -/
theorem boolToSignF3_inj {a b : Bool} (h : boolToSignF3 a = boolToSignF3 b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- In `F3`, the `{+1, -1}` encoding satisfies `boolToSignF3 b = 1 + boolToBitF3 b` (since `1 + 1 = -1` mod `3`). -/
theorem boolToSignF3_eq_one_add_bit (b : Bool) : boolToSignF3 b = .one + boolToBitF3 b := by
  cases b <;> rfl

/-- Inverse affine conversion `boolToBitF3 b = boolToSignF3 b - 1` in `F3`. -/
theorem boolToBitF3_eq_sign_sub_one (b : Bool) : boolToBitF3 b = boolToSignF3 b - .one := by
  cases b <;> rfl

/-- Every `{+1, -1}` sign bit squares to `F3.one`. -/
@[simp] theorem boolToSignF3_sq (b : Bool) : boolToSignF3 b * boolToSignF3 b = .one := by
  cases b <;> rfl

/-- `boolToSignF3` maps Boolean `xor` to multiplication in `F3`. -/
theorem boolToSignF3_xor (a b : Bool) :
    boolToSignF3 (xor a b) = boolToSignF3 a * boolToSignF3 b := by
  cases a <;> cases b <;> rfl

/-- Exhaustive duplicate-free list of all `3 ^ k` vectors in `F3^k`. -/
def wordsF3OfLen : Nat → List (List F3)
  | 0 => [[]]
  | k + 1 =>
      (wordsF3OfLen k).map (.zero :: ·) ++
      (wordsF3OfLen k).map (.one :: ·) ++
      (wordsF3OfLen k).map (.negOne :: ·)

/-- `wordsF3OfLen k` contains exactly `3 ^ k` vectors. -/
@[simp] theorem wordsF3OfLen_length (k : Nat) : (wordsF3OfLen k).length = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [wordsF3OfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Membership characterization: `v ∈ wordsF3OfLen k` iff `v.length = k`. -/
theorem mem_wordsF3OfLen_iff (k : Nat) (v : List F3) : v ∈ wordsF3OfLen k ↔ v.length = k := by
  induction k generalizing v with
  | zero =>
      cases v with
      | nil => exact ⟨fun _ => rfl, fun _ => List.mem_singleton.mpr rfl⟩
      | cons _ _ =>
          simp only [wordsF3OfLen, List.mem_singleton, reduceCtorEq, List.length_cons,
            Nat.add_one_ne_zero]
  | succ k ih =>
      cases v with
      | nil =>
          simp only [wordsF3OfLen, List.mem_append, List.mem_map, reduceCtorEq, and_false,
            exists_false, or_self, List.length_nil, Nat.zero_ne_add_one]
      | cons a tl =>
          simp only [wordsF3OfLen, List.mem_append, List.mem_map, List.cons.injEq,
            List.length_cons, Nat.add_right_cancel_iff]
          cases a with
          | zero => simp only [ih, reduceCtorEq, false_and, and_false, exists_false, or_false, true_and, exists_eq_right]
          | one => simp only [ih, reduceCtorEq, false_and, and_false, exists_false, false_or, or_false, true_and, exists_eq_right]
          | negOne => simp only [ih, reduceCtorEq, false_and, and_false, exists_false, false_or, true_and, exists_eq_right]

/-- `wordsF3OfLen k` has no duplicate entries. -/
theorem wordsF3OfLen_nodup (k : Nat) : (wordsF3OfLen k).Nodup := by
  induction k with
  | zero => exact List.nodup_singleton []
  | succ k ih =>
      simp only [wordsF3OfLen, List.nodup_append]
      refine ⟨⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩,
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      · intro u hu v hv heq
        simp only [List.mem_map] at hu hv
        obtain ⟨_, _, rfl⟩ := hu; obtain ⟨_, _, rfl⟩ := hv; cases heq
      · intro u hu v hv heq
        simp only [List.mem_append, List.mem_map] at hu hv
        obtain ⟨_, _, rfl⟩ := hv
        rcases hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases heq

/-- Strict monotonicity of `3 ^ ·`: `3 ^ a ≤ 3 ^ b ↔ a ≤ b`. -/
theorem three_pow_le_three_pow_iff {a b : Nat} : 3 ^ a ≤ 3 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    have hba : b < a := Nat.lt_of_not_ge hlt
    have hpow : 3 ^ (b + 1) ≤ 3 ^ a := Nat.pow_le_pow_right (Nat.zero_lt_succ 2) hba
    have hpos : 0 < 3 ^ b := Nat.pow_pos (Nat.zero_lt_succ 2)
    rw [Nat.pow_succ] at hpow
    omega
  · exact Nat.pow_le_pow_right (Nat.zero_lt_succ 2)

/-- Sum of binomial coefficients `∑_{k = 0}^D Nat.choose n k`. -/
def sumChoose (n D : Nat) : Nat :=
  (List.range (D + 1)).foldl (fun acc k => acc + Nat.choose n k) 0

private theorem sumChoose_succ (n D : Nat) :
    sumChoose n (D + 1) = sumChoose n D + Nat.choose n (D + 1) := by
  unfold sumChoose
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- All multilinear monomial masks on `n` variables of degree `≤ D`. -/
def monomialsUpTo (n D : Nat) : List Word :=
  (wordsOfLen n).filter (fun m => decide (m.count true ≤ D))

/-- `monomialsUpTo n D` has no duplicate masks. -/
theorem monomialsUpTo_nodup (n D : Nat) : (monomialsUpTo n D).Nodup :=
  (wordsOfLen_nodup n).filter _

/-- Membership in `monomialsUpTo n D`: length `n` and Hamming weight (`count true`) at most `D`. -/
theorem mem_monomialsUpTo_iff (n D : Nat) (m : Word) :
    m ∈ monomialsUpTo n D ↔ m.length = n ∧ m.count true ≤ D := by
  simp only [monomialsUpTo, List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq]

private theorem count_true_cons (b : Bool) (w : Word) :
    (b :: w).count true = w.count true + (if b then 1 else 0) := by
  cases b
  · exact List.count_cons_of_ne Bool.false_ne_true
  · exact List.count_cons_self

private theorem exactWeightCount_eq_choose (n k : Nat) :
    ((wordsOfLen n).filter (fun m => decide (m.count true = k))).length = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
      simp only [wordsOfLen, List.filter_append, List.length_append]
      have h0 : ((wordsOfLen n).map (false :: ·)).filter (fun m => decide (m.count true = k)) =
          ((wordsOfLen n).filter (fun m => decide (m.count true = k))).map (false :: ·) := by
        induction wordsOfLen n with
        | nil => rfl
        | cons w ws ihw =>
            simp only [List.map_cons, List.filter_cons, count_true_cons, Bool.false_eq_true,
              ↓reduceIte, Nat.add_zero]
            split_ifs <;> simp only [ihw, List.map_cons]
      have h1 : ((wordsOfLen n).map (true :: ·)).filter (fun m => decide (m.count true = k)) =
          ((wordsOfLen n).filter (fun m => decide (m.count true + 1 = k))).map (true :: ·) := by
        induction wordsOfLen n with
        | nil => rfl
        | cons w ws ihw =>
            simp only [List.map_cons, List.filter_cons, count_true_cons, ↓reduceIte]
            split_ifs <;> simp only [ihw, List.map_cons]
      rw [h0, h1, List.length_map, List.length_map, ih k]
      cases k with
      | zero =>
          have he : (wordsOfLen n).filter (fun m => decide (m.count true + 1 = 0)) = [] :=
            list_filter_nil_of_all_false _ _ fun _ _ => decide_eq_false (Nat.add_one_ne_zero _)
          rw [he, List.length_nil, Nat.add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
      | succ k =>
          have he : (wordsOfLen n).filter (fun m => decide (m.count true + 1 = k + 1)) =
              (wordsOfLen n).filter (fun m => decide (m.count true = k)) :=
            List.filter_congr fun w _ => by simp only [Nat.add_right_cancel_iff]
          rw [he, ih k, Nat.choose_succ_succ, Nat.add_comm (Nat.choose n (k + 1))]

/-- The number of multilinear monomials on `n` variables of degree `≤ D` equals `sumChoose n D`. -/
theorem monomialsUpTo_length (n D : Nat) :
    (monomialsUpTo n D).length = sumChoose n D := by
  induction D with
  | zero =>
      have h0 : monomialsUpTo n 0 =
          (wordsOfLen n).filter (fun m => decide (m.count true = 0)) :=
        List.filter_congr fun m _ => decide_eq_decide.mpr Nat.le_zero
      rw [h0, exactWeightCount_eq_choose n 0]
      simp only [sumChoose, Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil]
  | succ D ih =>
      rw [sumChoose_succ, ← ih]
      have hpart : ∀ xs : List Word,
          (xs.filter (fun m => decide (m.count true ≤ D + 1))).length =
            (xs.filter (fun m => decide (m.count true ≤ D))).length +
            (xs.filter (fun m => decide (m.count true = D + 1))).length := by
        intro xs; induction xs with
        | nil => rfl
        | cons w ws ihw =>
            simp only [List.filter_cons]
            by_cases hle : w.count true ≤ D
            · have hle1 : w.count true ≤ D + 1 := Nat.le_succ_of_le hle
              have hne : w.count true ≠ D + 1 := by omega
              simp only [decide_eq_true hle1, decide_eq_true hle, decide_eq_false hne,
                ↓reduceIte, Bool.false_eq_true, List.length_cons, ihw]
              omega
            · by_cases heq : w.count true = D + 1
              · simp only [decide_eq_true (Nat.le_of_eq heq), decide_eq_false hle,
                  decide_eq_true heq, ↓reduceIte, Bool.false_eq_true, List.length_cons, ihw]
                omega
              · have hnot : ¬(w.count true ≤ D + 1) := by omega
                simp only [decide_eq_false hnot, decide_eq_false hle, decide_eq_false heq,
                  Bool.false_eq_true, ↓reduceIte, ihw]
      unfold monomialsUpTo
      rw [hpart (wordsOfLen n), exactWeightCount_eq_choose n (D + 1)]

/-! ### Multilinear `{+1, -1}` Polynomials over `F3` -/

/-- Evaluate a multilinear monomial mask `m` on `x` in `{+1, -1}` variables (`boolToSignF3`). -/
def evalMask : Word → Word → F3
  | [], _ => .one
  | _, [] => .one
  | b :: ms, a :: xs => (if b then boolToSignF3 a else .one) * evalMask ms xs

/-- The all-`false` monomial mask evaluates identically to `F3.one`. -/
theorem evalMask_replicate_false (n : Nat) (x : Word) :
    evalMask (List.replicate n false) x = .one := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      cases x with
      | nil => rfl
      | cons a xs => simp only [List.replicate_succ, evalMask, Bool.false_eq_true, ↓reduceIte,
          F3.one_mul, ih xs]

/-- The full degree-`n` monomial mask evaluates to `boolToSignF3 (parityWord x)` on `n`-bit words `x`. -/
theorem evalMask_replicate_true {n : Nat} {x : Word} (hx : x.length = n) :
    evalMask (List.replicate n true) x = boolToSignF3 (parityWord x) := by
  induction n generalizing x with
  | zero =>
      obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx
      rfl
  | succ n ih =>
      cases x with
      | nil => simp only [List.length_nil, Nat.zero_ne_add_one] at hx
      | cons a xs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
          simp only [List.replicate_succ, evalMask, ↓reduceIte, ih hx, parityWord_cons,
            boolToSignF3_xor]

/-- Bitwise XOR of two monomial masks, corresponding to multilinear monomial multiplication under `y_i^2 = 1`. -/
def maskXor : Word → Word → Word := List.zipWith xor

/-- `maskXor` preserves length `n` when both masks have length `n`. -/
theorem maskXor_length {n : Nat} {m₁ m₂ : Word} (h1 : m₁.length = n) (h2 : m₂.length = n) :
    (maskXor m₁ m₂).length = n := by
  simp only [maskXor, List.length_zipWith, h1, h2, Nat.min_self]

/-- Subadditivity of degree under `maskXor`: `(maskXor m₁ m₂).count true ≤ m₁.count true + m₂.count true`. -/
theorem maskXor_count_le (m₁ m₂ : Word) :
    (maskXor m₁ m₂).count true ≤ m₁.count true + m₂.count true := by
  induction m₁ generalizing m₂ with
  | nil => exact Nat.zero_le _
  | cons b1 t1 ih =>
      cases m₂ with
      | nil => exact Nat.zero_le _
      | cons b2 t2 =>
          simp only [maskXor, List.zipWith_cons_cons, count_true_cons] at ih ⊢
          have := ih t2
          cases b1 <;> cases b2 <;> simp only [xor, Bool.false_bne,
            Bool.true_bne, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero] at this ⊢ <;> omega

/-- Multiplicativity of `evalMask` on `{+1, -1}` inputs: `evalMask (maskXor m₁ m₂) x = evalMask m₁ x * evalMask m₂ x`. -/
theorem evalMask_maskXor {n : Nat} {m₁ m₂ x : Word}
    (h1 : m₁.length = n) (h2 : m₂.length = n) (hx : x.length = n) :
    evalMask (maskXor m₁ m₂) x = evalMask m₁ x * evalMask m₂ x := by
  induction n generalizing m₁ m₂ x with
  | zero =>
      obtain rfl : m₁ = [] := List.eq_nil_of_length_eq_zero h1
      obtain rfl : m₂ = [] := List.eq_nil_of_length_eq_zero h2
      obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx
      rfl
  | succ n ih =>
      rcases m₁ with _ | ⟨b1, t1⟩; · cases h1
      rcases m₂ with _ | ⟨b2, t2⟩; · cases h2
      rcases x with _ | ⟨a, xs⟩; · cases hx
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 hx
      have hih : evalMask (List.zipWith xor t1 t2) xs = evalMask t1 xs * evalMask t2 xs :=
        ih h1 h2 hx
      simp only [maskXor, List.zipWith_cons_cons, evalMask, hih]
      have hbit : (if xor b1 b2 then boolToSignF3 a else F3.one) =
          (if b1 then boolToSignF3 a else F3.one) * (if b2 then boolToSignF3 a else F3.one) := by
        cases b1 <;> cases b2 <;> cases a <;> rfl
      rw [hbit, F3.mul_assoc, F3.mul_assoc, F3.mul_left_comm (evalMask t1 xs)]

/-- Complementary mask identity: XORing the all-`true` mask with `m.map not` recovers `m`. -/
theorem maskXor_replicate_true_not {n : Nat} {m : Word} (hm : m.length = n) :
    maskXor (List.replicate n true) (m.map not) = m := by
  induction n generalizing m with
  | zero => obtain rfl : m = [] := List.eq_nil_of_length_eq_zero hm; rfl
  | succ n ih =>
      cases m with
      | nil => cases hm
      | cons b t =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hm
          simp only [maskXor, List.replicate_succ, List.map_cons, List.zipWith_cons_cons,
            Bool.true_xor, Bool.not_not]
          exact congrArg (b :: ·) (ih hm)

/-- Bitwise negation complements Hamming weight: `(m.map not).count true = m.length - m.count true`. -/
theorem count_true_map_not (m : Word) :
    (m.map not).count true = m.length - m.count true := by
  induction m with
  | nil => rfl
  | cons b t ih =>
      simp only [List.map_cons, count_true_cons, List.length_cons]
      have hle : t.count true ≤ t.length := List.count_le_length
      cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] <;> omega

/-- Sparse multilinear `F3`-polynomial as a list of `(coeff, monomialMask)` terms. -/
abbrev F3Poly := List (F3 × Word)

/-- Evaluates a sparse `F3Poly` on binary word `x` by summing `coeff * evalMask mask x` in `F3`. -/
def evalPoly (p : F3Poly) (x : Word) : F3 :=
  p.foldl (fun acc t => acc + t.1 * evalMask t.2 x) .zero

/-- Syntactic degree of a sparse `F3Poly`: maximum Hamming weight (`count true`) among its term masks (`0` if empty). -/
def polyDeg (p : F3Poly) : Nat :=
  p.foldl (fun acc t => max acc (t.2.count true)) 0

/-- Well-formedness of an `n`-variable `F3Poly`: every term mask has length `n`. -/
def polyWf (n : Nat) (p : F3Poly) : Prop :=
  ∀ t ∈ p, t.2.length = n

private theorem evalPoly_foldl_shift (p : F3Poly) (x : Word) (init : F3) :
    p.foldl (fun acc t => acc + t.1 * evalMask t.2 x) init = init + evalPoly p x := by
  induction p generalizing init with
  | nil => exact (F3.add_zero init).symm
  | cons t ps ih =>
      simp only [evalPoly, List.foldl_cons, F3.zero_add] at ih ⊢
      rw [ih (init + t.1 * evalMask t.2 x), ih (t.1 * evalMask t.2 x), F3.add_assoc]

/-- The empty polynomial evaluates to `F3.zero`. -/
@[simp] theorem evalPoly_nil (x : Word) : evalPoly [] x = .zero := rfl

/-- Evaluation of `t :: p` adds `t.1 * evalMask t.2 x` to `evalPoly p x`. -/
@[simp] theorem evalPoly_cons (t : F3 × Word) (p : F3Poly) (x : Word) :
    evalPoly (t :: p) x = t.1 * evalMask t.2 x + evalPoly p x := by
  simp only [evalPoly, List.foldl_cons, F3.zero_add]
  exact evalPoly_foldl_shift p x (t.1 * evalMask t.2 x)

/-- Evaluation distributes additively over list concatenation `p ++ q`. -/
@[simp] theorem evalPoly_append (p q : F3Poly) (x : Word) :
    evalPoly (p ++ q) x = evalPoly p x + evalPoly q x := by
  induction p with
  | nil => simp only [List.nil_append, evalPoly_nil, F3.zero_add]
  | cons t ps ih => simp only [List.cons_append, evalPoly_cons, ih, F3.add_assoc]

private theorem polyDeg_foldl_le (p : F3Poly) (init D : Nat)
    (hinit : init ≤ D) (hp : ∀ t ∈ p, t.2.count true ≤ D) :
    p.foldl (fun acc t => max acc (t.2.count true)) init ≤ D := by
  induction p generalizing init with
  | nil => exact hinit
  | cons t ps ih =>
      simp only [List.foldl_cons]
      exact ih (max init (t.2.count true))
        (Nat.max_le.mpr ⟨hinit, hp t List.mem_cons_self⟩)
        (fun u hu => hp u (List.mem_cons_of_mem t hu))

/-- `polyDeg p ≤ D` iff every term `(c, m) ∈ p` has mask weight `m.count true ≤ D`. -/
theorem polyDeg_le_iff {p : F3Poly} {D : Nat} :
    polyDeg p ≤ D ↔ ∀ t ∈ p, t.2.count true ≤ D := by
  constructor
  · intro h t ht
    have hge : ∀ (ps : F3Poly) (init : Nat),
        init ≤ ps.foldl (fun acc u => max acc (u.2.count true)) init ∧
        ∀ u ∈ ps, u.2.count true ≤ ps.foldl (fun acc v => max acc (v.2.count true)) init := by
      intro ps; induction ps with
      | nil => intro init; exact ⟨Nat.le_refl _, fun _ hu => by cases hu⟩
      | cons v vs ihv =>
          intro init
          obtain ⟨ih1, ih2⟩ := ihv (max init (v.2.count true))
          refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih1, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu_vs
          · exact Nat.le_trans (Nat.le_max_right _ _) ih1
          · exact ih2 u hu_vs
    exact Nat.le_trans ((hge p 0).2 t ht) h
  · exact polyDeg_foldl_le p 0 D (Nat.zero_le D)

/-- Constant `n`-variable `F3Poly` with value `c`. -/
def polyConst (n : Nat) (c : F3) : F3Poly := [(c, List.replicate n false)]

/-- Degree-1 `n`-variable `F3Poly` representing sign coordinate `y_i = boolToSignF3 x[i]` (empty if `i ≥ n`). -/
def polySignVar (n i : Nat) : F3Poly :=
  if i < n then [(F3.one, (List.replicate n false).set i true)] else []

/-- Sum of two sparse `F3Poly`s by list concatenation. -/
def polyAdd (p q : F3Poly) : F3Poly := p ++ q

/-- Scalar multiplication of a sparse `F3Poly` by `c : F3`. -/
def polyScale (c : F3) (p : F3Poly) : F3Poly := p.map (fun t => (c * t.1, t.2))

/-- Difference `p - q` of two sparse `F3Poly`s (`polyAdd p (polyScale .negOne q)`). -/
def polySub (p q : F3Poly) : F3Poly := polyAdd p (polyScale .negOne q)

/-- Multilinear product of two `F3Poly`s using `maskXor` to reduce `y_i^2 = 1`. -/
def polyMul (p q : F3Poly) : F3Poly :=
  p.flatMap (fun t1 => q.map (fun t2 => (t1.1 * t2.1, maskXor t1.2 t2.2)))

/-- `polyConst n c` evaluates identically to `c`. -/
theorem evalPoly_polyConst (n : Nat) (c : F3) (x : Word) :
    evalPoly (polyConst n c) x = c := by
  simp only [polyConst, evalPoly_cons, evalPoly_nil, evalMask_replicate_false, F3.mul_one, F3.add_zero]

/-- `polyConst n c` is well-formed on `n` variables. -/
theorem polyWf_polyConst (n : Nat) (c : F3) : polyWf n (polyConst n c) := by
  intro t ht
  simp only [polyConst, List.mem_singleton] at ht
  rw [ht]; exact List.length_replicate

/-- `polyConst n c` has degree `0`. -/
theorem polyDeg_polyConst (n : Nat) (c : F3) : polyDeg (polyConst n c) = 0 := by
  apply Nat.le_zero.mp
  apply polyDeg_le_iff.mpr
  intro t ht
  simp only [polyConst, List.mem_singleton] at ht
  rw [ht]; dsimp only
  rw [List.count_eq_zero.mpr fun h => Bool.false_ne_true (List.eq_of_mem_replicate h).symm]

private theorem polyDeg_polyConst_le (n : Nat) (c : F3) (D : Nat) : polyDeg (polyConst n c) ≤ D :=
  polyDeg_polyConst n c ▸ Nat.zero_le D

/-- For `i < n` and `x.length = n`, `polySignVar n i` evaluates to `boolToSignF3 x[i]`. -/
theorem evalPoly_polySignVar {n i : Nat} (hi : i < n) {x : Word} (hx : x.length = n) :
    evalPoly (polySignVar n i) x = boolToSignF3 (x[i]'(by omega)) := by
  have hmask : ∀ (k idx : Nat) (w : Word) (hidx : idx < k) (hw : w.length = k),
      evalMask ((List.replicate k false).set idx true) w = boolToSignF3 (w[idx]'(hw ▸ hidx)) := by
    intro k; induction k with
    | zero => intro idx _ h; cases h
    | succ k ihk =>
        intro idx w hidx hw
        cases w with
        | nil => cases hw
        | cons b tl =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
            cases idx with
            | zero =>
                simp only [List.replicate_succ, List.set_cons_zero, evalMask, ↓reduceIte,
                  evalMask_replicate_false, F3.mul_one, List.getElem_cons_zero]
            | succ idx =>
                simp only [List.replicate_succ, List.set_cons_succ, evalMask, Bool.false_eq_true,
                  ↓reduceIte, F3.one_mul, List.getElem_cons_succ]
                exact ihk idx tl (Nat.lt_of_succ_lt_succ hidx) hw
  simp only [polySignVar, hi, ↓reduceIte, evalPoly_cons, evalPoly_nil, F3.add_zero, F3.one_mul]
  exact hmask n i x hi hx

/-- `polySignVar n i` is well-formed on `n` variables. -/
theorem polyWf_polySignVar (n i : Nat) : polyWf n (polySignVar n i) := by
  intro t ht
  by_cases hi : i < n
  · simp only [polySignVar, hi, ↓reduceIte, List.mem_singleton] at ht
    rw [ht]; simp only [List.length_set, List.length_replicate]
  · simp only [polySignVar, hi, ↓reduceIte, List.not_mem_nil] at ht

/-- `polySignVar n i` has degree at most `1`. -/
theorem polyDeg_polySignVar (n i : Nat) : polyDeg (polySignVar n i) ≤ 1 := by
  apply polyDeg_le_iff.mpr
  intro t ht
  by_cases hi : i < n
  · simp only [polySignVar, hi, ↓reduceIte, List.mem_singleton] at ht
    rw [ht]
    have hset : ∀ (k idx : Nat), ((List.replicate k false).set idx true).count true ≤ 1 := by
      intro k; induction k with
      | zero => intro _; exact Nat.zero_le 1
      | succ k ih =>
          intro idx; cases idx with
          | zero =>
              rw [List.replicate_succ, List.set_cons_zero, count_true_cons,
                List.count_eq_zero.mpr fun h => Bool.false_ne_true (List.eq_of_mem_replicate h).symm]
              exact Nat.le_refl 1
          | succ idx =>
              simp only [List.replicate_succ, List.set_cons_succ, count_true_cons,
                Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact ih idx
    exact hset n i
  · simp only [polySignVar, hi, ↓reduceIte, List.not_mem_nil] at ht

/-- `evalPoly` is additive under `polyAdd`. -/
@[simp] theorem evalPoly_polyAdd (p q : F3Poly) (x : Word) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x :=
  evalPoly_append p q x

/-- `polyAdd` preserves `polyWf n`. -/
theorem polyWf_polyAdd {n : Nat} {p q : F3Poly} (hp : polyWf n p) (hq : polyWf n q) :
    polyWf n (polyAdd p q) := fun t ht =>
  (List.mem_append.mp ht).elim (hp t) (hq t)

/-- `polyAdd` preserves any common degree upper bound `D`. -/
theorem polyDeg_polyAdd_le {p q : F3Poly} {D : Nat} (hp : polyDeg p ≤ D) (hq : polyDeg q ≤ D) :
    polyDeg (polyAdd p q) ≤ D :=
  polyDeg_le_iff.mpr fun t ht =>
    (List.mem_append.mp ht).elim (polyDeg_le_iff.mp hp t) (polyDeg_le_iff.mp hq t)

/-- `evalPoly` commutes with scalar multiplication `polyScale c`. -/
@[simp] theorem evalPoly_polyScale (c : F3) (p : F3Poly) (x : Word) :
    evalPoly (polyScale c p) x = c * evalPoly p x := by
  induction p with
  | nil => simp only [polyScale, List.map_nil, evalPoly_nil, F3.mul_zero]
  | cons t ps ih =>
      change evalPoly ((c * t.1, t.2) :: polyScale c ps) x = c * evalPoly (t :: ps) x
      rw [evalPoly_cons, evalPoly_cons, ih, F3.mul_assoc, F3.left_distrib]

/-- `polyScale` preserves `polyWf n`. -/
theorem polyWf_polyScale {n : Nat} (c : F3) {p : F3Poly} (hp : polyWf n p) :
    polyWf n (polyScale c p) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hp u hu

/-- `polyScale` preserves any degree upper bound `D`. -/
theorem polyDeg_polyScale_le (c : F3) {p : F3Poly} {D : Nat} (hp : polyDeg p ≤ D) :
    polyDeg (polyScale c p) ≤ D := by
  apply polyDeg_le_iff.mpr
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact polyDeg_le_iff.mp hp u hu

/-- `evalPoly` distributes over `polySub`. -/
@[simp] theorem evalPoly_polySub (p q : F3Poly) (x : Word) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  simp only [polySub, evalPoly_polyAdd, evalPoly_polyScale, F3.sub_eq_add_neg]
  cases evalPoly q x <;> rfl

/-- `polySub` preserves `polyWf n`. -/
theorem polyWf_polySub {n : Nat} {p q : F3Poly} (hp : polyWf n p) (hq : polyWf n q) :
    polyWf n (polySub p q) :=
  polyWf_polyAdd hp (polyWf_polyScale .negOne hq)

/-- `polySub` preserves any common degree upper bound `D`. -/
theorem polyDeg_polySub_le {p q : F3Poly} {D : Nat} (hp : polyDeg p ≤ D) (hq : polyDeg q ≤ D) :
    polyDeg (polySub p q) ≤ D :=
  polyDeg_polyAdd_le hp (polyDeg_polyScale_le .negOne hq)

/-- On `n`-bit inputs `x`, `evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x` for well-formed `p, q`. -/
theorem evalPoly_polyMul {n : Nat} {p q : F3Poly} (hp : polyWf n p) (hq : polyWf n q)
    {x : Word} (hx : x.length = n) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp only [polyMul, List.flatMap_nil, evalPoly_nil, F3.zero_mul]
  | cons t ps ih =>
      have ht_len : t.2.length = n := hp t List.mem_cons_self
      have hps : polyWf n ps := fun u hu => hp u (List.mem_cons_of_mem t hu)
      have hsingle : ∀ qs : F3Poly, polyWf n qs →
          evalPoly (qs.map (fun u => (t.1 * u.1, maskXor t.2 u.2))) x =
            (t.1 * evalMask t.2 x) * evalPoly qs x := by
        intro qs hqs; induction qs with
        | nil => simp only [List.map_nil, evalPoly_nil, F3.mul_zero]
        | cons u us ihu =>
            have hu_len : u.2.length = n := hqs u List.mem_cons_self
            simp only [List.map_cons, evalPoly_cons,
              ihu (fun v hv => hqs v (List.mem_cons_of_mem u hv)),
              evalMask_maskXor ht_len hu_len hx, F3.left_distrib]
            congr 1
            rw [F3.mul_assoc, F3.mul_assoc, F3.mul_left_comm u.1 (evalMask t.2 x)]
      simp only [polyMul, List.flatMap_cons, evalPoly_append, evalPoly_cons]
      change evalPoly (q.map (fun t2 => (t.1 * t2.1, maskXor t.2 t2.2))) x +
        evalPoly (polyMul ps q) x = _
      rw [hsingle q hq, ih hps, F3.right_distrib]

/-- `polyMul` preserves `polyWf n`. -/
theorem polyWf_polyMul {n : Nat} {p q : F3Poly} (hp : polyWf n p) (hq : polyWf n q) :
    polyWf n (polyMul p q) := by
  intro t ht
  obtain ⟨u, hu, hrest⟩ := List.mem_flatMap.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hrest
  exact maskXor_length (hp u hu) (hq v hv)

/-- Degree of `polyMul p q` is at most the sum of the degree bounds of `p` and `q`. -/
theorem polyDeg_polyMul_le {p q : F3Poly} {D₁ D₂ : Nat}
    (hp : polyDeg p ≤ D₁) (hq : polyDeg q ≤ D₂) :
    polyDeg (polyMul p q) ≤ D₁ + D₂ := by
  apply polyDeg_le_iff.mpr
  intro t ht
  obtain ⟨u, hu, hrest⟩ := List.mem_flatMap.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hrest
  exact Nat.le_trans (maskXor_count_le u.2 v.2)
    (Nat.add_le_add (polyDeg_le_iff.mp hp u hu) (polyDeg_le_iff.mp hq v hv))

/-- Extract coefficient list indexed by `monomialsUpTo n D`. -/
def polyToCoeffs (n D : Nat) (p : F3Poly) : List F3 :=
  (monomialsUpTo n D).map fun m =>
    (p.filter (fun t => t.2 == m)).foldl (fun acc t => acc + t.1) .zero

/-- `polyToCoeffs n D p` has length `(monomialsUpTo n D).length`. -/
theorem polyToCoeffs_length (n D : Nat) (p : F3Poly) :
    (polyToCoeffs n D p).length = (monomialsUpTo n D).length :=
  List.length_map _

/-- Evaluates a dense coefficient vector `cs` indexed by `monomialsUpTo n D` at binary word `x`. -/
def evalCoeffs (n D : Nat) (cs : List F3) (x : Word) : F3 :=
  ((monomialsUpTo n D).zip cs).foldl (fun acc pr => acc + pr.2 * evalMask pr.1 x) .zero

private theorem foldl_add_shift {α : Type} (f : α → F3) :
    ∀ (l : List α) (init : F3),
      l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) .zero
  | [], init => (F3.add_zero init).symm
  | x :: xs, init => by
      simp only [List.foldl_cons, F3.zero_add]
      rw [foldl_add_shift f xs (init + f x), foldl_add_shift f xs (f x), F3.add_assoc]

private theorem sum_filter_eq_foldl_single (p : F3Poly) (m x : Word) :
    ((p.filter (fun t => t.2 == m)).foldl (fun acc t => acc + t.1) .zero) * evalMask m x =
      p.foldl (fun acc t => acc + if t.2 == m then t.1 * evalMask m x else .zero) .zero := by
  suffices h : ∀ (init : F3),
      ((p.filter (fun t => t.2 == m)).foldl (fun acc t => acc + t.1) init) * evalMask m x =
        p.foldl (fun acc t => acc + if t.2 == m then t.1 * evalMask m x else .zero)
          (init * evalMask m x) by
    have h0 := h .zero; rwa [F3.zero_mul] at h0
  induction p with
  | nil => intro init; rfl
  | cons t ps ih =>
      intro init
      simp only [List.filter_cons, List.foldl_cons]
      by_cases htm : t.2 == m
      · simp only [htm, ↓reduceIte, List.foldl_cons]
        rw [← F3.right_distrib]
        exact ih (init + t.1)
      · simp only [htm, Bool.false_eq_true, ↓reduceIte, F3.add_zero]
        exact ih init

private theorem foldl_sum_monomials_comm (ms : List Word) (p : F3Poly) (x : Word) :
    ms.foldl (fun acc m => acc + p.foldl (fun a t => a + if t.2 == m then t.1 * evalMask m x else .zero) .zero) .zero =
      p.foldl (fun acc t => acc + ms.foldl (fun a m => a + if t.2 == m then t.1 * evalMask m x else .zero) .zero) .zero := by
  induction ms generalizing p with
  | nil =>
      simp only [List.foldl_nil]
      have h0 : ∀ (qs : F3Poly) (init : F3),
          qs.foldl (fun acc _ => acc + F3.zero) init = init := by
        intro qs; induction qs with
        | nil => intro _; rfl
        | cons _ qs ihq =>
            intro init
            change qs.foldl (fun acc _ => acc + F3.zero) (init + F3.zero) = init
            rw [F3.add_zero]
            exact ihq init
      exact (h0 p .zero).symm
  | cons m ms ih =>
      have hfold_add : ∀ (qs : F3Poly) (f₁ f₂ : F3 × Word → F3) (i₁ i₂ : F3),
          qs.foldl (fun a t => a + (f₁ t + f₂ t)) (i₁ + i₂) =
            qs.foldl (fun a t => a + f₁ t) i₁ + qs.foldl (fun a t => a + f₂ t) i₂ := by
        intro qs f₁ f₂; induction qs with
        | nil => intro _ _; rfl
        | cons t ts iht =>
            intro i₁ i₂
            simp only [List.foldl_cons]
            rw [show (i₁ + i₂) + (f₁ t + f₂ t) = (i₁ + f₁ t) + (i₂ + f₂ t) by
              rw [F3.add_assoc, ← F3.add_assoc i₂, F3.add_comm i₂ (f₁ t), F3.add_assoc, F3.add_assoc]]
            exact iht _ _
      simp only [List.foldl_cons, F3.zero_add]
      rw [foldl_add_shift _ ms, ih]
      have hp_l : ∀ qs : F3Poly,
          qs.foldl (fun acc t => acc + (if t.2 == m then t.1 * evalMask m x else .zero)) .zero +
            qs.foldl (fun acc t => acc + ms.foldl (fun a m' => a + if t.2 == m' then t.1 * evalMask m' x else .zero) .zero) .zero =
          qs.foldl (fun acc t => acc +
            ((if t.2 == m then t.1 * evalMask m x else .zero) +
              ms.foldl (fun a m' => a + if t.2 == m' then t.1 * evalMask m' x else .zero) .zero)) .zero := by
        intro qs
        have hres := (hfold_add qs
          (fun t => if t.2 == m then t.1 * evalMask m x else .zero)
          (fun t => ms.foldl (fun a m' => a + if t.2 == m' then t.1 * evalMask m' x else .zero) .zero)
          .zero .zero).symm
        rwa [F3.zero_add] at hres
      rw [hp_l p]
      congr 1; funext a t
      congr 1
      exact (foldl_add_shift (fun m' => if t.2 == m' then t.1 * evalMask m' x else .zero) ms
        (if t.2 == m then t.1 * evalMask m x else .zero)).symm

/-- Dense evaluation of `polyToCoeffs n D p` agrees with `evalPoly p x` whenever `polyWf n p` and `polyDeg p ≤ D`. -/
theorem evalCoeffs_polyToCoeffs {n D : Nat} {p : F3Poly}
    (hwf : polyWf n p) (hdeg : polyDeg p ≤ D) (x : Word) :
    evalCoeffs n D (polyToCoeffs n D p) x = evalPoly p x := by
  let ms := monomialsUpTo n D
  have hzip : ∀ (l : List Word) (init : F3),
      (l.zip (l.map fun m => (p.filter (fun t => t.2 == m)).foldl (fun acc t => acc + t.1) .zero)).foldl
        (fun acc pr => acc + pr.2 * evalMask pr.1 x) init =
      l.foldl (fun acc m => acc + p.foldl (fun a t => a + if t.2 == m then t.1 * evalMask m x else .zero) .zero) init := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons m l' ihl =>
        intro init
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, sum_filter_eq_foldl_single]
        exact ihl _
  unfold evalCoeffs polyToCoeffs
  rw [hzip ms .zero, foldl_sum_monomials_comm ms p x]
  have hnodup : ms.Nodup := monomialsUpTo_nodup n D
  have hmem_all : ∀ t ∈ p, t.2 ∈ ms := fun t ht =>
    (mem_monomialsUpTo_iff n D t.2).mpr ⟨hwf t ht, polyDeg_le_iff.mp hdeg t ht⟩
  have hsingle_term : ∀ (l : List Word) (t : F3 × Word), l.Nodup → t.2 ∈ l →
      l.foldl (fun a m => a + if t.2 == m then t.1 * evalMask m x else .zero) .zero =
        t.1 * evalMask t.2 x := by
    intro l t hnd hmem
    have hshift : ∀ (l' : List Word) (f : Word → F3) (init : F3),
        l'.foldl (fun a u => a + f u) init = init + l'.foldl (fun a u => a + f u) .zero := by
      intro l' f; induction l' with
      | nil => intro init; simp only [List.foldl_nil, F3.add_zero]
      | cons u us ih =>
          intro init; simp only [List.foldl_cons, F3.zero_add]
          rw [ih (init + f u), ih (f u), F3.add_assoc]
    induction l with
    | nil => cases hmem
    | cons m l' ihl =>
        obtain ⟨hm_not, hl'_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.foldl_cons, F3.zero_add]
        rw [hshift l']
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have hzero : ∀ (l'' : List Word), t.2 ∉ l'' →
              l''.foldl (fun a u => a + if t.2 == u then t.1 * evalMask u x else .zero) .zero = .zero := by
            intro l'' hnot; induction l'' with
            | nil => rfl
            | cons u us ihu =>
                have hne : (t.2 == u) = false := beq_false_of_ne (fun h => hnot (h ▸ List.mem_cons_self))
                simp only [List.foldl_cons, hne, Bool.false_eq_true, ↓reduceIte, F3.add_zero]
                exact ihu (fun h => hnot (List.mem_cons_of_mem u h))
          simp only [beq_iff_eq.mpr rfl, ↓reduceIte, hzero l' hm_not, F3.add_zero]
        · have hne : (t.2 == m) = false := beq_false_of_ne (fun h => hm_not (h ▸ hmem'))
          simp only [hne, Bool.false_eq_true, ↓reduceIte, F3.zero_add]
          exact ihl hl'_nd hmem'
  have hcongr_p : ∀ (qs : F3Poly) (init : F3), (∀ t ∈ qs, t.2 ∈ ms) →
      qs.foldl (fun acc t => acc + ms.foldl (fun a m => a + if t.2 == m then t.1 * evalMask m x else .zero) .zero) init =
        qs.foldl (fun acc t => acc + t.1 * evalMask t.2 x) init := by
    intro qs; induction qs with
    | nil => intro _ _; rfl
    | cons t ts iht =>
        intro init hts
        simp only [List.foldl_cons]
        rw [hsingle_term ms t hnodup (hts t List.mem_cons_self)]
        exact iht _ (fun u hu => hts u (List.mem_cons_of_mem t hu))
  exact hcongr_p p .zero hmem_all

/-! ## Section 4: Smolensky's Dimension Lemma (`smolensky_dimension_bound`) -/

private def indicatorFactors (n : Nat) (a : Word) : Nat → F3Poly
  | 0 => polyConst n .one
  | i + 1 =>
      let bit := a.getD i false
      let factor := polyScale .negOne
        (polyAdd (polyConst n .one) (polyScale (boolToSignF3 bit) (polySignVar n i)))
      polyMul (indicatorFactors n a i) factor

private theorem indicatorFactors_wf (n : Nat) (a : Word) :
    ∀ k, polyWf n (indicatorFactors n a k)
  | 0 => polyWf_polyConst n .one
  | k + 1 =>
      polyWf_polyMul (indicatorFactors_wf n a k)
        (polyWf_polyScale .negOne
          (polyWf_polyAdd (polyWf_polyConst n .one)
            (polyWf_polyScale _ (polyWf_polySignVar n k))))

private theorem indicatorFactors_eval {n : Nat} (a x : Word) (hx : x.length = n) :
    ∀ k ≤ n, evalPoly (indicatorFactors n a k) x =
      if (List.range k).all (fun i => x.getD i false == a.getD i false) then .one else .zero := by
  intro k hk
  induction k with
  | zero => rw [indicatorFactors, evalPoly_polyConst]; rfl
  | succ k ih =>
      have hk_n : k ≤ n := Nat.le_of_succ_le hk
      have hk_lt : k < n := hk
      simp only [indicatorFactors]
      rw [evalPoly_polyMul (indicatorFactors_wf n a k)
        (polyWf_polyScale .negOne (polyWf_polyAdd (polyWf_polyConst n .one)
          (polyWf_polyScale _ (polyWf_polySignVar n k)))) hx]
      rw [ih hk_n]
      simp only [evalPoly_polyScale, evalPoly_polyAdd, evalPoly_polyConst,
        evalPoly_polySignVar hk_lt hx]
      have hget : x.getD k false = x[k] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hx ▸ hk_lt), Option.getD_some]
      rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      by_cases hall : (List.range k).all (fun i => x.getD i false == a.getD i false)
      · simp only [hall, Bool.true_and, ↓reduceIte, F3.one_mul]
        rw [← hget]
        cases x.getD k false <;> cases a.getD k false <;> rfl
      · simp only [hall, Bool.false_and, Bool.false_eq_true, ↓reduceIte, F3.zero_mul]

/-- Exact indicator polynomial on `{0,1}^n` for `a` (`1` at `x = a`, `0` elsewhere). -/
def indicatorPoly (n : Nat) (a : Word) : F3Poly :=
  indicatorFactors n a n

/-- `indicatorPoly n a` is well-formed on `n` variables. -/
theorem indicatorPoly_wf (n : Nat) (a : Word) : polyWf n (indicatorPoly n a) :=
  indicatorFactors_wf n a n

/-- For `n`-bit words `a` and `x`, `indicatorPoly n a` evaluates to `F3.one` iff `x = a`, and `F3.zero` otherwise. -/
theorem indicatorPoly_eval {n : Nat} {a x : Word} (ha : a.length = n) (hx : x.length = n) :
    evalPoly (indicatorPoly n a) x = if x = a then .one else .zero := by
  rw [indicatorPoly, indicatorFactors_eval a x hx n (Nat.le_refl n)]
  cases hall : (List.range n).all (fun i => x.getD i false == a.getD i false) with
  | true =>
      have hxa : x = a := by
        apply List.ext_getElem (hx.trans ha.symm)
        intro i hi1 hi2
        have hbi := List.all_eq_true.mp hall i (List.mem_range.mpr (hx ▸ hi1))
        have heq := beq_iff_eq.mp hbi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
          List.getElem?_eq_getElem hi2, Option.getD_some] at heq
        exact heq
      rw [← hxa]
      simp only [↓reduceIte]
  | false =>
      have hne : x ≠ a := by
        intro hxa; subst hxa
        have htrue : (List.range n).all (fun i => x.getD i false == x.getD i false) = true :=
          List.all_eq_true.mpr fun _ _ => beq_iff_eq.mpr rfl
        rw [htrue] at hall; cases hall
      simp only [Bool.false_eq_true, ↓reduceIte, hne]

/-- Interpolating polynomial on `S` taking values `vals : List F3` (`vals.length = S.length`). -/
def interpPoly (n : Nat) (S : List Word) (vals : List F3) : F3Poly :=
  (S.zip vals).foldl (fun acc pr => polyAdd acc (polyScale pr.2 (indicatorPoly n pr.1))) []

/-- `interpPoly n S vals` is well-formed on `n` variables. -/
theorem interpPoly_wf (n : Nat) (S : List Word) (vals : List F3) :
    polyWf n (interpPoly n S vals) := by
  unfold interpPoly
  suffices h : ∀ (l : List (Word × F3)) (init : F3Poly), polyWf n init →
      polyWf n (l.foldl (fun acc pr => polyAdd acc (polyScale pr.2 (indicatorPoly n pr.1))) init) from
    h (S.zip vals) [] (fun _ ht => by cases ht)
  intro l; induction l with
  | nil => intro _ hi; exact hi
  | cons pr l' ih =>
      intro init hi
      exact ih _ (polyWf_polyAdd hi (polyWf_polyScale _ (indicatorPoly_wf n pr.1)))

private theorem indicator_sum_rest_zero {n : Nat} (a : Word) (ha : a.length = n) :
    ∀ (l1 : List Word) (l2 : List F3), a ∉ l1 → (∀ u ∈ l1, u.length = n) →
      (l1.zip l2).foldl (fun acc q => acc + q.2 * evalPoly (indicatorPoly n q.1) a) .zero = .zero
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | u :: us, w :: ws, ha_not, hlen => by
      have hu_len : u.length = n := hlen u List.mem_cons_self
      have hau : a ≠ u := fun h => ha_not (h ▸ List.mem_cons_self)
      simp only [List.zip_cons_cons, List.foldl_cons, F3.zero_add]
      rw [foldl_add_shift (fun q : Word × F3 => q.2 * evalPoly (indicatorPoly n q.1) a) (us.zip ws)]
      rw [indicatorPoly_eval hu_len ha, ite_eq_right_iff.mpr (fun h => absurd h hau),
        F3.mul_zero, F3.zero_add]
      exact indicator_sum_rest_zero a ha us ws
        (fun h => ha_not (List.mem_cons_of_mem u h))
        (fun v hv => hlen v (List.mem_cons_of_mem u hv))

/-- For a duplicate-free list `S` of `n`-bit words and matching `vals`, `interpPoly n S vals` evaluates to `vals[j]` at `S[j]`. -/
theorem interpPoly_eval {n : Nat} (S : List Word) (hS_nd : S.Nodup) (hS_len : ∀ a ∈ S, a.length = n)
    (vals : List F3) (hvals : vals.length = S.length) (j : Nat) (hj : j < S.length) :
    evalPoly (interpPoly n S vals) (S[j]'hj) = vals[j]'(by omega) := by
  let x := S[j]'hj
  have hshift : ∀ (l : List (Word × F3)) (init : F3Poly),
      evalPoly (l.foldl (fun acc pr => polyAdd acc (polyScale pr.2 (indicatorPoly n pr.1))) init) x =
        evalPoly init x +
          l.foldl (fun acc pr => acc + pr.2 * evalPoly (indicatorPoly n pr.1) x) .zero := by
    intro l; induction l with
    | nil => intro init; simp only [List.foldl_nil, F3.add_zero]
    | cons pr l' ih =>
        intro init
        simp only [List.foldl_cons]
        rw [ih, evalPoly_polyAdd, evalPoly_polyScale, F3.add_assoc]
        congr 1
        rw [F3.zero_add]
        exact (foldl_add_shift (fun q : Word × F3 => q.2 * evalPoly (indicatorPoly n q.1) x)
          l' (pr.2 * evalPoly (indicatorPoly n pr.1) x)).symm
  unfold interpPoly
  rw [hshift, evalPoly_nil, F3.zero_add]
  have hgen : ∀ (S' : List Word) (vs' : List F3) (k : Nat) (hk : k < S'.length)
      (hS'nd : S'.Nodup) (hS'len : ∀ a ∈ S', a.length = n) (hvs' : vs'.length = S'.length),
      (S'.zip vs').foldl (fun acc pr => acc + pr.2 * evalPoly (indicatorPoly n pr.1) (S'[k]'hk)) .zero =
        vs'[k]'(by omega) := by
    intro S'; induction S' with
    | nil => intro _ _ hk; cases hk
    | cons a S'' ihS =>
        intro vs' k hk hnd' hlen' hvs'
        cases vs' with
        | nil => cases hvs'
        | cons v vs'' =>
            obtain ⟨ha_not, hS''_nd⟩ := List.nodup_cons.mp hnd'
            have ha_len : a.length = n := hlen' a List.mem_cons_self
            have hS''_len : ∀ u ∈ S'', u.length = n := fun u hu => hlen' u (List.mem_cons_of_mem a hu)
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hvs'
            simp only [List.zip_cons_cons, List.foldl_cons, F3.zero_add]
            cases k with
            | zero =>
                simp only [List.getElem_cons_zero]
                rw [foldl_add_shift (fun q : Word × F3 => q.2 * evalPoly (indicatorPoly n q.1) a)
                  (S''.zip vs'')]
                rw [indicatorPoly_eval ha_len ha_len]
                simp only [↓reduceIte, F3.mul_one,
                  indicator_sum_rest_zero a ha_len S'' vs'' ha_not hS''_len, F3.add_zero]
            | succ k =>
                have hk' : k < S''.length := Nat.lt_of_succ_lt_succ hk
                have hxk_len : (S''[k]'hk').length = n := hS''_len _ (List.getElem_mem hk')
                have hne : S''[k]'hk' ≠ a := fun h => ha_not (h ▸ List.getElem_mem hk')
                simp only [List.getElem_cons_succ]
                rw [foldl_add_shift (fun q : Word × F3 => q.2 * evalPoly (indicatorPoly n q.1) (S''[k]'hk'))
                  (S''.zip vs'')]
                rw [indicatorPoly_eval ha_len hxk_len, ite_eq_right_iff.mpr (fun h => absurd h hne),
                  F3.mul_zero, F3.zero_add]
                exact ihS vs'' k hk' hS''_nd hS''_len hvs'
  exact hgen S vals j hj hS_nd hS_len hvals

/-- Smolensky's monomial-degree reduction: replaces every monomial `m` of weight `> n / 2`
by `P * (m.map not)` using `∏_{i < n} y_i = P(y)` on `S`. -/
def smolenskyReduce (n : Nat) (P : F3Poly) : F3Poly → F3Poly
  | [] => []
  | (c, m) :: rest =>
      let head :=
        if m.count true ≤ n / 2 then [(c, m)]
        else polyScale c (polyMul P [(F3.one, m.map not)])
      polyAdd head (smolenskyReduce n P rest)

/-- `smolenskyReduce n P` preserves `polyWf n` when `polyWf n P`. -/
theorem smolenskyReduce_wf {n : Nat} {P : F3Poly} (hP : polyWf n P) :
    ∀ p, polyWf n p → polyWf n (smolenskyReduce n P p)
  | [], _ => fun _ ht => by cases ht
  | (c, m) :: rest, hp => by
      have hm : m.length = n := hp (c, m) List.mem_cons_self
      have hrest : polyWf n rest := fun t ht => hp t (List.mem_cons_of_mem _ ht)
      unfold smolenskyReduce
      apply polyWf_polyAdd _ (smolenskyReduce_wf hP rest hrest)
      split_ifs
      · intro t ht; simp only [List.mem_singleton] at ht; rw [ht]; exact hm
      · apply polyWf_polyScale
        apply polyWf_polyMul hP
        intro t ht; rcases List.mem_singleton.mp ht with rfl; exact (List.length_map ..).trans hm

/-- If `polyWf n P` and `polyDeg P ≤ D`, then `smolenskyReduce n P p` has degree at most `D + n / 2` for every well-formed `p`. -/
theorem smolenskyReduce_deg {n D : Nat} {P : F3Poly} (hP_wf : polyWf n P) (hP_deg : polyDeg P ≤ D) :
    ∀ p, polyWf n p → polyDeg (smolenskyReduce n P p) ≤ D + n / 2
  | [], _ => Nat.zero_le _
  | (c, m) :: rest, hp => by
      have hm : m.length = n := hp (c, m) List.mem_cons_self
      have hrest : polyWf n rest := fun t ht => hp t (List.mem_cons_of_mem _ ht)
      unfold smolenskyReduce
      apply polyDeg_polyAdd_le _ (smolenskyReduce_deg hP_wf hP_deg rest hrest)
      split_ifs with hle
      · apply polyDeg_le_iff.mpr
        intro t ht; simp only [List.mem_singleton] at ht; rw [ht]; dsimp only; omega
      · apply polyDeg_polyScale_le
        apply polyDeg_polyMul_le hP_deg
        apply polyDeg_le_iff.mpr
        intro t ht; simp only [List.mem_singleton] at ht; rw [ht]; dsimp only
        rw [count_true_map_not, hm]
        omega

/-- At any `n`-bit point `x` where `P` agrees with `boolToSignF3 (parityWord x)`, `smolenskyReduce n P p` evaluates identically to `p`. -/
theorem smolenskyReduce_eval {n : Nat} {P : F3Poly} (hP_wf : polyWf n P)
    {x : Word} (hx : x.length = n) (hAgree : evalPoly P x = boolToSignF3 (parityWord x)) :
    ∀ p, polyWf n p → evalPoly (smolenskyReduce n P p) x = evalPoly p x
  | [], _ => rfl
  | (c, m) :: rest, hp => by
      have hm : m.length = n := hp (c, m) List.mem_cons_self
      have hrest : polyWf n rest := fun t ht => hp t (List.mem_cons_of_mem _ ht)
      unfold smolenskyReduce
      rw [evalPoly_polyAdd, evalPoly_cons, smolenskyReduce_eval hP_wf hx hAgree rest hrest]
      congr 1
      split_ifs
      · rw [evalPoly_cons, evalPoly_nil, F3.add_zero]
      · have hm_not : (m.map not).length = n := (List.length_map ..).trans hm
        have hnot_wf : polyWf n [(F3.one, m.map not)] := fun _ ht => List.mem_singleton.mp ht ▸ hm_not
        rw [evalPoly_polyScale, evalPoly_polyMul hP_wf hnot_wf hx, hAgree]
        simp only [evalPoly_cons, evalPoly_nil, F3.add_zero, F3.one_mul]
        rw [← evalMask_replicate_true hx, ← evalMask_maskXor (List.length_replicate ..) hm_not hx,
          maskXor_replicate_true_not hm]

/-- Smolensky's dimension lemma: any degree-`D` multilinear `F3`-polynomial `P` agreeing with
`parityWord` on a duplicate-free list `S ⊆ {0,1}^n` satisfies
`S.length ≤ (monomialsUpTo n (D + n / 2)).length` (`= sumChoose n (D + n / 2)`). -/
theorem smolensky_dimension_bound {n D : Nat} (P : F3Poly)
    (hP_wf : polyWf n P) (hP_deg : polyDeg P ≤ D)
    (S : List Word) (hS_nd : S.Nodup) (hS_len : ∀ x ∈ S, x.length = n)
    (hAgree : ∀ x ∈ S, evalPoly P x = boolToSignF3 (parityWord x)) :
    S.length ≤ (monomialsUpTo n (D + n / 2)).length := by
  let B := (monomialsUpTo n (D + n / 2)).length
  let encodeVals : List F3 → List F3 := fun vals =>
    polyToCoeffs n (D + n / 2) (smolenskyReduce n P (interpPoly n S vals))
  have hmem : ∀ vals ∈ wordsF3OfLen S.length, encodeVals vals ∈ wordsF3OfLen B := by
    intro vals _
    exact (mem_wordsF3OfLen_iff B _).mpr (polyToCoeffs_length n (D + n / 2) _)
  have hinj : ∀ v₁ ∈ wordsF3OfLen S.length, ∀ v₂ ∈ wordsF3OfLen S.length,
      encodeVals v₁ = encodeVals v₂ → v₁ = v₂ := by
    intro v₁ hv1 v₂ hv2 heq
    have hl1 : v₁.length = S.length := (mem_wordsF3OfLen_iff S.length v₁).mp hv1
    have hl2 : v₂.length = S.length := (mem_wordsF3OfLen_iff S.length v₂).mp hv2
    apply List.ext_getElem (hl1.trans hl2.symm)
    intro j hj1 hj2
    have hjS : j < S.length := by omega
    let x := S[j]'hjS
    have hx_mem : x ∈ S := List.getElem_mem hjS
    have hx_len : x.length = n := hS_len x hx_mem
    have hred_eval : ∀ (vals : List F3) (hvl : vals.length = S.length),
        evalCoeffs n (D + n / 2) (encodeVals vals) x = vals[j]'(by rw [hvl]; exact hjS) := by
      intro vals hvl
      dsimp only [encodeVals]
      rw [evalCoeffs_polyToCoeffs
        (smolenskyReduce_wf hP_wf _ (interpPoly_wf n S vals))
        (smolenskyReduce_deg hP_wf hP_deg _ (interpPoly_wf n S vals)) x,
        smolenskyReduce_eval hP_wf hx_len (hAgree x hx_mem) _ (interpPoly_wf n S vals)]
      exact interpPoly_eval S hS_nd hS_len vals hvl j hjS
    have e1 := hred_eval v₁ hl1
    have e2 := hred_eval v₂ hl2
    rw [heq] at e1
    exact e1.symm.trans e2
  have hle := list_length_le_of_inj_mem encodeVals (wordsF3OfLen_nodup S.length) hmem hinj
  rw [wordsF3OfLen_length, wordsF3OfLen_length] at hle
  exact three_pow_le_three_pow_iff.mp hle

/-! ## Section 5: `AC0Circuit` (`AND`/`OR`/`NOT`/`MOD3`) & Deterministic Coin-Counting Approximation -/

/-- Unbounded fan-in `AC^0[3]` gate operations. -/
inductive AC0GateOp where
  | const (b : Bool)
  | input (idx : Nat)
  | neg (src : Nat)
  | andGate (srcs : List Nat)
  | orGate (srcs : List Nat)
  | mod3 (srcs : List Nat)
  deriving DecidableEq, Repr

/-- Constant-depth unbounded fan-in Boolean circuit with `AND`, `OR`, `NOT`, and `MOD_3` gates. -/
structure AC0Circuit where
  varCount : Nat
  gates : List AC0GateOp
  output : Nat
  deriving DecidableEq, Repr

/-- Evaluates a single `AC0GateOp` on input word `x` and previously computed gate values `prev` (`mod3` outputs `true` iff the count of `true` inputs is not divisible by `3`). -/
def AC0GateOp.eval (x : Word) (prev : List Bool) : AC0GateOp → Bool
  | .const b => b
  | .input idx => OracleCircuit.lookup x idx
  | .neg s => !(OracleCircuit.lookup prev s)
  | .andGate srcs => srcs.all (OracleCircuit.lookup prev)
  | .orGate srcs => srcs.any (OracleCircuit.lookup prev)
  | .mod3 srcs => decide ((srcs.filter (OracleCircuit.lookup prev)).length % 3 ≠ 0)

/-- Sequentially evaluates a list of `AC0GateOp`s, appending each gate output to accumulator `prev`. -/
def ac0EvalGates (x : Word) (gs : List AC0GateOp) (prev : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev

/-- Evaluates an `AC0Circuit` on word `x` by looking up wire `C.output` in `ac0EvalGates x C.gates []`. -/
def AC0Circuit.eval (C : AC0Circuit) (x : Word) : Bool :=
  OracleCircuit.lookup (ac0EvalGates x C.gates []) C.output

/-- Acyclicity and bounds check for a gate at position `prev` in a circuit with `vc` input variables. -/
def AC0GateOp.valid (vc prev : Nat) : AC0GateOp → Bool
  | .const _ => true
  | .input idx => decide (idx < vc)
  | .neg s => decide (s < prev)
  | .andGate srcs | .orGate srcs | .mod3 srcs => srcs.all (fun s => decide (s < prev))

/-- Well-formedness of an `AC0Circuit`: `output < gates.length` and every gate `i` only references inputs `< varCount` and prior gates `< i`. -/
def AC0Circuit.WellFormed (C : AC0Circuit) : Prop :=
  C.output < C.gates.length ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- Depth of a gate given prior gate depths `ds`: `const`/`input` have depth `0`, `neg` preserves its input's depth, and `andGate`/`orGate`/`mod3` add `1` to the max input depth. -/
def ac0GateDepth (ds : List Nat) : AC0GateOp → Nat
  | .const _ | .input _ => 0
  | .neg s => ds.getD s 0
  | .andGate srcs | .orGate srcs | .mod3 srcs =>
      1 + srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0

/-- Computes the list of depths of all gates in `gs` in topological order. -/
def ac0Depths (gs : List AC0GateOp) : List Nat :=
  gs.foldl (fun ds g => ds ++ [ac0GateDepth ds g]) []

/-- Overall depth of an `AC0Circuit`, defined as the maximum gate depth in `ac0Depths C.gates`. -/
def AC0Circuit.depth (C : AC0Circuit) : Nat :=
  (ac0Depths C.gates).foldl max 0

private theorem list_take_succ {α : Type} :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), l.take (k + 1) = l.take k ++ [l[k]'hk]
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | a :: l, 0, _ => rfl
  | a :: l, k + 1, hk => by
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (a :: ·) (list_take_succ l k (Nat.lt_of_succ_lt_succ hk))

private theorem list_getD_append_left {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_of_eq {α : Type} (l₁ : List α) (a d : α) (i : Nat)
    (h : l₁.length = i) : (l₁ ++ [a]).getD i d = a := by
  subst h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem ac0EvalGates_length (x : Word) (gs : List AC0GateOp) (prev : List Bool) :
    (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold ac0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem ac0Depths_length (gs : List AC0GateOp) : (ac0Depths gs).length = gs.length := by
  unfold ac0Depths
  suffices h : ∀ (l : List AC0GateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + l.length by
    have h1 := h gs []; rwa [List.length_nil, Nat.zero_add] at h1
  intro l; induction l with
  | nil => intro ds; rfl
  | cons g gs ih =>
      intro ds
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem ac0EvalGates_append (x : Word) (gs₁ gs₂ : List AC0GateOp) (prev : List Bool) :
    ac0EvalGates x (gs₁ ++ gs₂) prev = ac0EvalGates x gs₂ (ac0EvalGates x gs₁ prev) := by
  unfold ac0EvalGates
  exact List.foldl_append

private theorem ac0EvalGates_lookup_prefix (x : Word) (gs₁ gs₂ : List AC0GateOp) (prev : List Bool)
    (i : Nat) (hi : i < prev.length + gs₁.length) :
    OracleCircuit.lookup (ac0EvalGates x (gs₁ ++ gs₂) prev) i =
      OracleCircuit.lookup (ac0EvalGates x gs₁ prev) i := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, ac0EvalGates_append, ac0EvalGates]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [OracleCircuit.lookup, List.getElem?_append_left
        (by rw [ac0EvalGates_length, List.length_append]; omega)]
      exact ih

private theorem ac0Depths_append (gs₁ gs₂ : List AC0GateOp) :
    ac0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun ds g => ds ++ [ac0GateDepth ds g]) (ac0Depths gs₁) := by
  unfold ac0Depths
  exact List.foldl_append

private theorem ac0Depths_getD_prefix (gs₁ gs₂ : List AC0GateOp) (i : Nat) (hi : i < gs₁.length) :
    (ac0Depths (gs₁ ++ gs₂)).getD i 0 = (ac0Depths gs₁).getD i 0 := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, ac0Depths_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [list_getD_append_left _ _ i 0 (by rw [ac0Depths_length, List.length_append]; omega)]
      exact ih

private theorem foldl_max_ge (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons y ys ih =>
      obtain ⟨h1, h2⟩ := ih (max init y)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 x hx'

/-- Number of `F3` random coins consumed by a gate at accuracy parameter `ℓ`: `ℓ * srcs.length` for `andGate`/`orGate`, and `0` for exact gates (`const`, `input`, `neg`, `mod3`). -/
def gateCoinCount (ℓ : Nat) : AC0GateOp → Nat
  | .andGate srcs | .orGate srcs => ℓ * srcs.length
  | _ => 0

/-- Total number of `F3` coins consumed across all gates in `gs` at accuracy parameter `ℓ`. -/
def totalCoinCount (ℓ : Nat) (gs : List AC0GateOp) : Nat :=
  gs.foldl (fun acc g => acc + gateCoinCount ℓ g) 0

private theorem totalCoinCount_shift (ℓ : Nat) (gs : List AC0GateOp) (init : Nat) :
    gs.foldl (fun acc g => acc + gateCoinCount ℓ g) init = init + totalCoinCount ℓ gs := by
  induction gs generalizing init with
  | nil => exact (Nat.add_zero init).symm
  | cons g gs ih =>
      simp only [totalCoinCount, List.foldl_cons, Nat.zero_add] at ih ⊢
      rw [ih (init + gateCoinCount ℓ g), ih (gateCoinCount ℓ g), Nat.add_assoc]

private theorem totalCoinCount_append (ℓ : Nat) (gs₁ gs₂ : List AC0GateOp) :
    totalCoinCount ℓ (gs₁ ++ gs₂) = totalCoinCount ℓ gs₁ + totalCoinCount ℓ gs₂ := by
  unfold totalCoinCount
  rw [List.foldl_append]
  exact totalCoinCount_shift ℓ gs₂ _

/-- Inner product of two `List F3` vectors in `F3`. -/
def dotF3 : List F3 → List F3 → F3
  | [], _ => .zero
  | _, [] => .zero
  | r :: rs, z :: zs => r * z + dotF3 rs zs

/-- Linear combination `∑ r_i · p_i` of `F3Poly`s with `F3` weights `rs`. -/
def dotPoly (n : Nat) (rs : List F3) (ps : List F3Poly) : F3Poly :=
  (rs.zip ps).foldl (fun acc pr => polyAdd acc (polyScale pr.1 pr.2)) (polyConst n .zero)

private theorem dotPoly_wf {n : Nat} (rs : List F3) (ps : List F3Poly)
    (hps : ∀ p ∈ ps, polyWf n p) : polyWf n (dotPoly n rs ps) := by
  unfold dotPoly
  suffices h : ∀ (l : List (F3 × F3Poly)) (init : F3Poly), polyWf n init →
      (∀ pr ∈ l, polyWf n pr.2) →
      polyWf n (l.foldl (fun acc pr => polyAdd acc (polyScale pr.1 pr.2)) init) from
    h (rs.zip ps) (polyConst n .zero) (polyWf_polyConst n .zero)
      (fun pr hpr => hps pr.2 (List.of_mem_zip hpr).2)
  intro l; induction l with
  | nil => intro _ hi _; exact hi
  | cons pr l' ih =>
      intro init hi hl'
      exact ih _ (polyWf_polyAdd hi (polyWf_polyScale _ (hl' pr List.mem_cons_self)))
        (fun q hq => hl' q (List.mem_cons_of_mem pr hq))

private theorem dotPoly_deg {n D : Nat} (rs : List F3) (ps : List F3Poly)
    (hps : ∀ p ∈ ps, polyDeg p ≤ D) : polyDeg (dotPoly n rs ps) ≤ D := by
  unfold dotPoly
  suffices h : ∀ (l : List (F3 × F3Poly)) (init : F3Poly), polyDeg init ≤ D →
      (∀ pr ∈ l, polyDeg pr.2 ≤ D) →
      polyDeg (l.foldl (fun acc pr => polyAdd acc (polyScale pr.1 pr.2)) init) ≤ D from
    h (rs.zip ps) (polyConst n .zero) (polyDeg_polyConst_le _ _ _)
      (fun pr hpr => hps pr.2 (List.of_mem_zip hpr).2)
  intro l; induction l with
  | nil => intro _ hi _; exact hi
  | cons pr l' ih =>
      intro init hi hl'
      exact ih _ (polyDeg_polyAdd_le hi (polyDeg_polyScale_le _ (hl' pr List.mem_cons_self)))
        (fun q hq => hl' q (List.mem_cons_of_mem pr hq))

private theorem dotPoly_eval (n : Nat) (rs : List F3) (ps : List F3Poly) (x : Word) :
    evalPoly (dotPoly n rs ps) x = dotF3 rs (ps.map (evalPoly · x)) := by
  unfold dotPoly
  suffices h : ∀ (l1 : List F3) (l2 : List F3Poly) (init : F3Poly),
      evalPoly ((l1.zip l2).foldl (fun acc pr => polyAdd acc (polyScale pr.1 pr.2)) init) x =
        evalPoly init x + dotF3 l1 (l2.map (evalPoly · x)) by
    have h0 := h rs ps (polyConst n .zero); rwa [evalPoly_polyConst, F3.zero_add] at h0
  intro l1; induction l1 with
  | nil => intro l2 init; exact (F3.add_zero (evalPoly init x)).symm
  | cons r rs' ih =>
      intro l2 init
      cases l2 with
      | nil => exact (F3.add_zero (evalPoly init x)).symm
      | cons p ps' =>
          simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, dotF3]
          rw [ih ps' (polyAdd init (polyScale r p)), evalPoly_polyAdd, evalPoly_polyScale,
            F3.add_assoc]

/-- Value of the `t`-trial Razborov–Smolensky randomized `OR` estimator in `F3`: `1 - ∏_{j < t} (1 - ⟨r_j, z⟩^2)`, equal to `0` if all `z_i = 0` and `0` with probability `3^(-t)` otherwise. -/
def orTrialVal : Nat → List F3 → List F3 → F3
  | 0, _, _ => .zero
  | t + 1, rs, zs =>
      let L := dotF3 (rs.take zs.length) zs
      let rest := orTrialVal t (rs.drop zs.length) zs
      .one - (.one - L * L) * (.one - rest)

private theorem orTrialVal_bit (t : Nat) (rs zs : List F3) :
    orTrialVal t rs zs = .zero ∨ orTrialVal t rs zs = .one := by
  induction t generalizing rs with
  | zero => exact Or.inl rfl
  | succ t ih =>
      simp only [orTrialVal]
      rcases ih (rs.drop zs.length) with h0 | h1
      · rw [h0]
        cases dotF3 (rs.take zs.length) zs <;> first | exact Or.inl rfl | exact Or.inr rfl
      · rw [h1]
        cases dotF3 (rs.take zs.length) zs <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem orTrialVal_all_zero (t : Nat) (rs zs : List F3)
    (hz : ∀ z ∈ zs, z = .zero) : orTrialVal t rs zs = .zero := by
  have hdot : ∀ u : List F3, dotF3 u zs = .zero := by
    have hgen : ∀ (l1 l2 : List F3), (∀ z ∈ l2, z = .zero) → dotF3 l1 l2 = .zero := by
      intro l1; induction l1 with
      | nil => intro _ _; rfl
      | cons a l1 ih =>
          intro l2 hl2
          cases l2 with
          | nil => rfl
          | cons b l2' =>
              simp only [dotF3, hl2 b List.mem_cons_self, F3.mul_zero, F3.zero_add]
              exact ih l2' (fun z hzm => hl2 z (List.mem_cons_of_mem b hzm))
    intro u; exact hgen u zs hz
  induction t generalizing rs with
  | zero => rfl
  | succ t ih =>
      simp only [orTrialVal, hdot, ih (rs.drop zs.length)]
      rfl

/-- Product polynomial `∏_{j < t} (1 - ⟨r_j, ps⟩^2)` used to build `orTrialPoly`. -/
def orTrialProdPoly (n : Nat) (ps : List F3Poly) : Nat → List F3 → F3Poly
  | 0, _ => polyConst n .one
  | t + 1, rs =>
      let L := dotPoly n (rs.take ps.length) ps
      let fac := polySub (polyConst n .one) (polyMul L L)
      polyMul fac (orTrialProdPoly n ps t (rs.drop ps.length))

/-- Degree-`≤ 2 * ℓ * D` multilinear `F3Poly` implementing the `ℓ`-trial Razborov–Smolensky `OR` approximator on polynomials `ps` with coin vector `rs`. -/
def orTrialPoly (n ℓ : Nat) (rs : List F3) (ps : List F3Poly) : F3Poly :=
  polySub (polyConst n .one) (orTrialProdPoly n ps ℓ rs)

private theorem orTrialProdPoly_wf {n : Nat} (ps : List F3Poly)
    (hps : ∀ p ∈ ps, polyWf n p) (ℓ : Nat) (rs : List F3) :
    polyWf n (orTrialProdPoly n ps ℓ rs) := by
  induction ℓ generalizing rs with
  | zero => exact polyWf_polyConst n .one
  | succ t ih =>
      simp only [orTrialProdPoly]
      have hL := dotPoly_wf (rs.take ps.length) ps hps
      exact polyWf_polyMul (polyWf_polySub (polyWf_polyConst n .one) (polyWf_polyMul hL hL))
        (ih (rs.drop ps.length))

private theorem orTrialProdPoly_deg {n D : Nat} (ps : List F3Poly)
    (hps : ∀ p ∈ ps, polyDeg p ≤ D) (ℓ : Nat) (rs : List F3) :
    polyDeg (orTrialProdPoly n ps ℓ rs) ≤ ℓ * (2 * D) := by
  induction ℓ generalizing rs with
  | zero => rw [orTrialProdPoly, polyDeg_polyConst]; exact Nat.zero_le _
  | succ t ih =>
      simp only [orTrialProdPoly]
      let L := dotPoly n (rs.take ps.length) ps
      have hL : polyDeg L ≤ D := dotPoly_deg (rs.take ps.length) ps hps
      have hfac : polyDeg (polySub (polyConst n .one) (polyMul L L)) ≤ 2 * D := by
        apply polyDeg_polySub_le (polyDeg_polyConst_le _ _ _)
        rw [Nat.two_mul]; exact polyDeg_polyMul_le hL hL
      have hmul := polyDeg_polyMul_le hfac (ih (rs.drop ps.length))
      rw [Nat.succ_mul, Nat.add_comm (t * (2 * D))]
      exact hmul

private theorem one_sub_one_sub (a : F3) : F3.one - (F3.one - a) = a := by
  cases a <;> rfl

private theorem orTrialPoly_eval {n : Nat} (ℓ : Nat) (rs : List F3) (ps : List F3Poly)
    (hps : ∀ p ∈ ps, polyWf n p) {x : Word} (hx : x.length = n) :
    evalPoly (orTrialPoly n ℓ rs ps) x = orTrialVal ℓ rs (ps.map (evalPoly · x)) := by
  unfold orTrialPoly
  simp only [evalPoly_polySub, evalPoly_polyConst]
  suffices h : ∀ (t : Nat) (r : List F3),
      evalPoly (orTrialProdPoly n ps t r) x = .one - orTrialVal t r (ps.map (evalPoly · x)) by
    rw [h ℓ rs, one_sub_one_sub]
  intro t; induction t with
  | zero => intro r; simp only [orTrialProdPoly, evalPoly_polyConst, orTrialVal]; rfl
  | succ t ih =>
      intro r
      simp only [orTrialProdPoly, orTrialVal, List.length_map]
      have hL_wf := dotPoly_wf (r.take ps.length) ps hps
      rw [evalPoly_polyMul (polyWf_polySub (polyWf_polyConst n .one) (polyWf_polyMul hL_wf hL_wf))
        (orTrialProdPoly_wf ps hps t (r.drop ps.length)) hx]
      rw [evalPoly_polySub, evalPoly_polyConst, evalPoly_polyMul hL_wf hL_wf hx,
        dotPoly_eval, ih (r.drop ps.length), one_sub_one_sub]

/-- Constructs the `{0, 1}`-valued approximating `F3Poly` for a single `AC0GateOp` from prior gate polynomials `ps` and coin slice `r` (`const`, `input`, `neg`, and `mod3` are exact; `orGate`/`andGate` use `orTrialPoly`). -/
def approxGatePoly (n ℓ : Nat) (g : AC0GateOp) (r : List F3) (ps : List F3Poly) : F3Poly :=
  match g with
  | .const b => polyConst n (boolToBitF3 b)
  | .input idx => polySub (polySignVar n idx) (polyConst n .one)
  | .neg s => polySub (polyConst n .one) (ps.getD s (polyConst n .zero))
  | .mod3 srcs =>
      let s := srcs.foldl (fun acc idx => polyAdd acc (ps.getD idx (polyConst n .zero)))
        (polyConst n .zero)
      polyMul s s
  | .orGate srcs => orTrialPoly n ℓ r (srcs.map fun idx => ps.getD idx (polyConst n .zero))
  | .andGate srcs =>
      polySub (polyConst n .one)
        (orTrialPoly n ℓ r (srcs.map fun idx =>
          polySub (polyConst n .one) (ps.getD idx (polyConst n .zero))))

private theorem approxGatePoly_wf {n ℓ : Nat} (g : AC0GateOp) (r : List F3) (ps : List F3Poly)
    (hps : ∀ p ∈ ps, polyWf n p) : polyWf n (approxGatePoly n ℓ g r ps) := by
  have hget : ∀ idx, polyWf n (ps.getD idx (polyConst n .zero)) := fun idx => by
    rw [List.getD_eq_getElem?_getD]
    cases hg : ps[idx]? with
    | none => exact polyWf_polyConst n .zero
    | some p => exact hps p (List.mem_of_getElem? hg)
  cases g with
  | const b => exact polyWf_polyConst n _
  | input idx => exact polyWf_polySub (polyWf_polySignVar n idx) (polyWf_polyConst n .one)
  | neg s => exact polyWf_polySub (polyWf_polyConst n .one) (hget s)
  | mod3 srcs =>
      dsimp only [approxGatePoly]
      have hs : ∀ (l : List Nat) (init : F3Poly), polyWf n init →
          polyWf n (l.foldl (fun acc idx => polyAdd acc (ps.getD idx (polyConst n .zero))) init) := by
        intro l; induction l with
        | nil => intro _ hi; exact hi
        | cons u us ih => intro init hi; exact ih _ (polyWf_polyAdd hi (hget u))
      have hS := hs srcs (polyConst n .zero) (polyWf_polyConst n .zero)
      exact polyWf_polyMul hS hS
  | orGate srcs =>
      exact polyWf_polySub (polyWf_polyConst n .one)
        (orTrialProdPoly_wf _ (fun p hp => by
          obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hp; exact hget idx) ℓ r)
  | andGate srcs =>
      exact polyWf_polySub (polyWf_polyConst n .one)
        (polyWf_polySub (polyWf_polyConst n .one)
          (orTrialProdPoly_wf _ (fun p hp => by
            obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hp
            exact polyWf_polySub (polyWf_polyConst n .one) (hget idx)) ℓ r))

/-- Idealized value of `approxGatePoly` when all prior gate polynomials agree with the true Boolean gate values `prev`; used to isolate local per-gate error. -/
def exactGateVal (ℓ : Nat) (g : AC0GateOp) (r : List F3) (x : Word) (prev : List Bool) : F3 :=
  match g with
  | .const b => boolToBitF3 b
  | .input idx => boolToBitF3 (OracleCircuit.lookup x idx)
  | .neg s => .one - boolToBitF3 (OracleCircuit.lookup prev s)
  | .mod3 srcs =>
      let s := (srcs.map fun idx => boolToBitF3 (OracleCircuit.lookup prev idx)).foldl (· + ·) .zero
      s * s
  | .orGate srcs =>
      orTrialVal ℓ r (srcs.map fun idx => boolToBitF3 (OracleCircuit.lookup prev idx))
  | .andGate srcs =>
      .one - orTrialVal ℓ r (srcs.map fun idx => .one - boolToBitF3 (OracleCircuit.lookup prev idx))

private def mod3F3 (k : Nat) : F3 :=
  match k % 3 with
  | 0 => .zero
  | 1 => .one
  | _ => .negOne

private theorem mod3_sum_exact (bs : List Bool) :
    let s := (bs.map boolToBitF3).foldl (· + ·) .zero
    s * s = boolToBitF3 (decide (bs.count true % 3 ≠ 0)) := by
  suffices h : ∀ b : List Bool,
      (b.map boolToBitF3).foldl (· + ·) .zero = mod3F3 (b.count true) by
    intro s; dsimp only [s]; rw [h bs]
    have hlt : bs.count true % 3 < 3 := Nat.mod_lt _ (Nat.zero_lt_succ 2)
    dsimp only [mod3F3]
    match hr : bs.count true % 3 with
    | 0 | 1 | 2 => rfl
    | k + 3 => omega
  intro b; induction b with
  | nil => rfl
  | cons c bs ih =>
      rw [List.map_cons, List.foldl_cons, F3.zero_add]
      change (bs.map boolToBitF3).foldl (fun acc a => acc + id a) (boolToBitF3 c) = _
      rw [foldl_add_shift id (bs.map boolToBitF3)]
      change boolToBitF3 c + (bs.map boolToBitF3).foldl (· + ·) .zero = _
      rw [ih, count_true_cons]
      cases c with
      | false =>
          simp only [boolToBitF3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, F3.zero_add]
      | true =>
          simp only [boolToBitF3, ↓reduceIte]
          have hlt : bs.count true % 3 < 3 := Nat.mod_lt _ (Nat.zero_lt_succ 2)
          dsimp only [mod3F3]
          rw [Nat.add_mod]
          cases hr : bs.count true % 3 with
          | zero => rfl
          | succ k =>
              cases k with
              | zero => rfl
              | succ k2 =>
                  cases k2 with
                  | zero => rfl
                  | succ k3 => omega

private theorem exactGateVal_zero_err_non_or_and (ℓ : Nat) (g : AC0GateOp) (r : List F3)
    (x : Word) (prev : List Bool)
    (hnot : ∀ srcs, g ≠ .orGate srcs ∧ g ≠ .andGate srcs) :
    exactGateVal ℓ g r x prev = boolToBitF3 (g.eval x prev) := by
  cases g with
  | const b => rfl
  | input idx => rfl
  | neg s =>
      simp only [exactGateVal, AC0GateOp.eval]
      cases OracleCircuit.lookup prev s <;> rfl
  | mod3 srcs =>
      simp only [exactGateVal, AC0GateOp.eval]
      have hcnt : (srcs.filter (OracleCircuit.lookup prev)).length =
          (srcs.map (OracleCircuit.lookup prev)).count true := by
        induction srcs with
        | nil => rfl
        | cons s ss ih =>
            simp only [List.filter_cons, List.map_cons, count_true_cons]
            have hih := ih (fun _ => ⟨by nofun, by nofun⟩)
            cases OracleCircuit.lookup prev s
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hih]
            · simp only [↓reduceIte, List.length_cons, hih]
      rw [hcnt]
      simpa only [List.map_map, Function.comp_def] using
        mod3_sum_exact (srcs.map (OracleCircuit.lookup prev))
  | orGate srcs => exact absurd rfl (hnot srcs).1
  | andGate srcs => exact absurd rfl (hnot srcs).2

/-! ### Coin-Space Splitting & Single-Gate Counting Lemmas -/

/-- Product counting lemma on `F3^(a + b)`: a conjunction of predicates on the length-`a` prefix and length-`b` suffix filters to the product of the individual counts. -/
theorem filter_wordsF3_split (a b : Nat) (p q : List F3 → Bool) :
    ((wordsF3OfLen (a + b)).filter (fun w => p (w.take a) && q (w.drop a))).length =
      ((wordsF3OfLen a).filter p).length * ((wordsF3OfLen b).filter q).length := by
  induction a generalizing p with
  | zero =>
      simp only [Nat.zero_add, wordsF3OfLen, List.filter_cons, List.filter_nil, List.take_zero,
        List.drop_zero]
      cases hp : p []
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.filter_false, List.length_nil, Nat.zero_mul]
      · simp only [↓reduceIte, Bool.true_and, List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul]
  | succ a ih =>
      rw [Nat.succ_add]
      have hbranch : ∀ c : F3,
          (((wordsF3OfLen (a + b)).map (c :: ·)).filter
            (fun w => p (w.take (a + 1)) && q (w.drop (a + 1)))).length =
          ((wordsF3OfLen a).filter (fun u => p (c :: u))).length *
            ((wordsF3OfLen b).filter q).length := by
        intro c
        rw [List.filter_map, List.length_map]
        have hfn : ((fun w => p (w.take (a + 1)) && q (w.drop (a + 1))) ∘ (c :: ·)) =
            fun w => p (c :: w.take a) && q (w.drop a) := rfl
        rw [hfn, ih (fun u => p (c :: u))]
      have hsplit : ∀ (c : F3) (f : List F3 → Bool),
          (((wordsF3OfLen a).map (c :: ·)).filter f).length =
            ((wordsF3OfLen a).filter (fun u => f (c :: u))).length := by
        intro c f; rw [List.filter_map, List.length_map]; rfl
      simp only [wordsF3OfLen, List.filter_append, List.length_append]
      rw [hbranch .zero, hbranch .one, hbranch .negOne, hsplit .zero p, hsplit .one p, hsplit .negOne p]
      rw [← Nat.add_mul, ← Nat.add_mul]

private theorem filter_dotF3_eq_zero_count :
    ∀ (zs : List F3) (target : F3), (∃ z ∈ zs, z ≠ .zero) →
      3 * ((wordsF3OfLen zs.length).filter (fun u => dotF3 u zs == target)).length =
        3 ^ zs.length
  | [], _, ⟨_, h, _⟩ => by cases h
  | z :: zs', target, hne => by
      simp only [List.length_cons, wordsF3OfLen, List.filter_append, List.length_append]
      have hbranch : ∀ c : F3,
          (((wordsF3OfLen zs'.length).map (c :: ·)).filter
            (fun u => dotF3 u (z :: zs') == target)).length =
          ((wordsF3OfLen zs'.length).filter
            (fun u' => dotF3 u' zs' == target - c * z)).length := by
        intro c
        rw [List.filter_map, List.length_map]
        congr 1; apply List.filter_congr; intro u' _
        change (c * z + dotF3 u' zs' == target) = (dotF3 u' zs' == target - c * z)
        apply beq_eq_beq.mpr
        constructor <;> intro h
        · rw [← h, F3.add_comm (c * z), F3.sub_eq_add_neg, F3.add_assoc, F3.add_neg_self, F3.add_zero]
        · rw [h, F3.sub_eq_add_neg, F3.add_comm (c * z), F3.add_assoc,
            F3.add_comm (- (c * z)) (c * z), F3.add_neg_self, F3.add_zero]
      rw [hbranch .zero, hbranch .one, hbranch .negOne]
      by_cases hz : z = .zero
      · subst hz
        have htail : ∃ w ∈ zs', w ≠ .zero := by
          obtain ⟨w, hw, hwn⟩ := hne
          rcases List.mem_cons.mp hw with rfl | hwt
          · exact absurd rfl hwn
          · exact ⟨w, hwt, hwn⟩
        simp only [F3.zero_mul, F3.one_mul, F3.neg_one_mul]
        have hz0 : target - F3.zero = target := by cases target <;> rfl
        have hz1 : target - (-F3.zero) = target := by cases target <;> rfl
        rw [hz0, hz1]
        have hrec := filter_dotF3_eq_zero_count zs' target htail
        rw [Nat.pow_succ]; omega
      · have hpart : ∀ xs : List (List F3),
            (xs.filter (fun u' => dotF3 u' zs' == target - .zero * z)).length +
            (xs.filter (fun u' => dotF3 u' zs' == target - .one * z)).length +
            (xs.filter (fun u' => dotF3 u' zs' == target - .negOne * z)).length = xs.length := by
          intro xs; induction xs with
          | nil => rfl
          | cons u' us ih =>
              simp only [List.filter_cons, List.length_cons]
              obtain ⟨c, hc, hcu⟩ := F3.add_left_eq_iff z hz (dotF3 u' zs') target
              have hc' : dotF3 u' zs' = target - c * z :=
                (F3.eq_sub_iff_add_eq (dotF3 u' zs') (c * z) target).mpr hc
              have hcu' : ∀ c' : F3, dotF3 u' zs' = target - c' * z → c' = c :=
                fun c' h => hcu c' ((F3.eq_sub_iff_add_eq (dotF3 u' zs') (c' * z) target).mp h)
              have hstep : ∀ d : F3, (dotF3 u' zs' == target - d * z) = decide (d = c) := fun d => by
                apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
                exact ⟨fun h => hcu' d h, fun h => h ▸ hc'⟩
              rw [hstep .zero, hstep .one, hstep .negOne]
              cases c <;> (simp only [decide_eq_true_eq, eq_self, reduceCtorEq, ↓reduceIte,
                List.length_cons]; omega)
        rw [hpart (wordsF3OfLen zs'.length), wordsF3OfLen_length, Nat.pow_succ, Nat.mul_comm]

private theorem orTrial_step_zero_iff (a b : F3) (hb : b = .zero ∨ b = .one) :
    decide (.one - (.one - a * a) * (.one - b) = .zero) = (((a == .zero) && decide (b = .zero))) := by
  rcases hb with rfl | rfl <;> cases a <;> rfl

private theorem filter_orTrialVal_zero_count (zs : List F3) (hne : ∃ z ∈ zs, z ≠ .zero) :
    ∀ ℓ : Nat,
      3 ^ ℓ * ((wordsF3OfLen (ℓ * zs.length)).filter
        (fun r => decide (orTrialVal ℓ r zs = .zero))).length =
        3 ^ (ℓ * zs.length)
  | 0 => by rw [Nat.zero_mul]; rfl
  | ℓ + 1 => by
      have ih := filter_orTrialVal_zero_count zs hne ℓ
      have hsplit_eq : (ℓ + 1) * zs.length = zs.length + ℓ * zs.length := by
        rw [Nat.succ_mul, Nat.add_comm]
      rw [hsplit_eq]
      have hcond : ∀ w : List F3,
          decide (orTrialVal (ℓ + 1) w zs = .zero) =
            ((dotF3 (w.take zs.length) zs == .zero) &&
              decide (orTrialVal ℓ (w.drop zs.length) zs = .zero)) := fun w => by
        dsimp only [orTrialVal]
        exact orTrial_step_zero_iff (dotF3 (w.take zs.length) zs)
          (orTrialVal ℓ (w.drop zs.length) zs)
          (orTrialVal_bit ℓ (w.drop zs.length) zs)
      rw [List.filter_congr fun w _ => hcond w,
        filter_wordsF3_split zs.length (ℓ * zs.length)
          (fun u => dotF3 u zs == .zero)
          (fun u => decide (orTrialVal ℓ u zs = .zero))]
      have hsingle := filter_dotF3_eq_zero_count zs .zero hne
      have hmul : 3 ^ (ℓ + 1) *
          (((wordsF3OfLen zs.length).filter (fun u => dotF3 u zs == .zero)).length *
            ((wordsF3OfLen (ℓ * zs.length)).filter (fun u => decide (orTrialVal ℓ u zs = .zero))).length) =
          (3 * ((wordsF3OfLen zs.length).filter (fun u => dotF3 u zs == .zero)).length) *
            (3 ^ ℓ * ((wordsF3OfLen (ℓ * zs.length)).filter
              (fun r => decide (orTrialVal ℓ r zs = .zero))).length) := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ ℓ) 3, Nat.mul_assoc 3 (3 ^ ℓ),
          Nat.mul_left_comm (3 ^ ℓ), ← Nat.mul_assoc 3 _ (3 ^ ℓ * _)]
      rw [hmul, hsingle, ih, ← Nat.pow_add]

/-! ### Full Circuit Polynomial Builder, Local Error, & Sum Interchange -/

private def buildPolys (n ℓ : Nat) : List AC0GateOp → Nat → List F3 → List F3Poly → List F3Poly
  | [], _, _, ps => ps
  | g :: gs, off, coins, ps =>
      let c := gateCoinCount ℓ g
      let p := approxGatePoly n ℓ g ((coins.drop off).take c) ps
      buildPolys n ℓ gs (off + c) coins (ps ++ [p])

private theorem buildPolys_length (n ℓ : Nat) (gs : List AC0GateOp) (off : Nat) (coins : List F3)
    (ps : List F3Poly) : (buildPolys n ℓ gs off coins ps).length = ps.length + gs.length := by
  induction gs generalizing off ps with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      simp only [buildPolys, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem buildPolys_append (n ℓ : Nat) (gs₁ gs₂ : List AC0GateOp) (off : Nat)
    (coins : List F3) (ps : List F3Poly) :
    buildPolys n ℓ (gs₁ ++ gs₂) off coins ps =
      buildPolys n ℓ gs₂ (off + totalCoinCount ℓ gs₁) coins (buildPolys n ℓ gs₁ off coins ps) := by
  induction gs₁ generalizing off ps with
  | nil => simp only [List.nil_append, buildPolys, totalCoinCount, List.foldl_nil, Nat.add_zero]
  | cons g gs ih =>
      simp only [List.cons_append, buildPolys, ih]
      congr 1
      have htot : totalCoinCount ℓ (g :: gs) = gateCoinCount ℓ g + totalCoinCount ℓ gs := by
        unfold totalCoinCount; simp only [List.foldl_cons, Nat.zero_add]
        exact totalCoinCount_shift ℓ gs (gateCoinCount ℓ g)
      rw [htot, Nat.add_assoc]

private theorem buildPolys_getD_prefix (n ℓ : Nat) (gs₁ gs₂ : List AC0GateOp) (off : Nat)
    (coins : List F3) (ps : List F3Poly) (i : Nat) (hi : i < ps.length + gs₁.length) :
    (buildPolys n ℓ (gs₁ ++ gs₂) off coins ps).getD i (polyConst n .zero) =
      (buildPolys n ℓ gs₁ off coins ps).getD i (polyConst n .zero) := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, buildPolys_append]
      simp only [buildPolys]
      rw [list_getD_append_left _ _ i (polyConst n .zero)
        (by rw [buildPolys_length, List.length_append]; omega)]
      exact ih

private theorem buildPolys_mem_wf (n ℓ : Nat) (coins : List F3) :
    ∀ (gs : List AC0GateOp) (off : Nat) (ps : List F3Poly),
      (∀ p ∈ ps, polyWf n p) → ∀ p ∈ buildPolys n ℓ gs off coins ps, polyWf n p
  | [], _, _, hps, _, hp => hps _ hp
  | g :: gs, off, ps, hps, p, hp => by
      have hps' : ∀ q ∈ ps ++ [approxGatePoly n ℓ g ((coins.drop off).take (gateCoinCount ℓ g)) ps],
          polyWf n q := by
        intro q hq
        rcases List.mem_append.mp hq with hq' | hq'
        · exact hps q hq'
        · simp only [List.mem_singleton] at hq'; rw [hq']
          exact approxGatePoly_wf g _ ps hps
      exact buildPolys_mem_wf n ℓ coins gs (off + gateCoinCount ℓ g)
        (ps ++ [approxGatePoly n ℓ g ((coins.drop off).take (gateCoinCount ℓ g)) ps]) hps' p hp

private theorem buildPolys_wf (n ℓ : Nat) (C : AC0Circuit) (coins : List F3) (i : Nat) :
    polyWf n ((buildPolys n ℓ C.gates 0 coins []).getD i (polyConst n .zero)) := by
  let ps := buildPolys n ℓ C.gates 0 coins []
  have hall : ∀ p ∈ ps, polyWf n p :=
    buildPolys_mem_wf n ℓ coins C.gates 0 [] (fun _ h => by cases h)
  change polyWf n (ps.getD i (polyConst n .zero))
  rw [List.getD_eq_getElem?_getD]
  let res := ps[i]?
  change polyWf n (res.getD (polyConst n .zero))
  cases hg : res with
  | none => exact polyWf_polyConst n .zero
  | some p =>
      have hmem : ps[i]? = some p := hg
      exact hall p (List.mem_of_getElem? hmem)

private theorem mul_two_mul_pow (ℓ M0 : Nat) : ℓ * (2 * (2 * ℓ) ^ M0) = (2 * ℓ) ^ (1 + M0) := by
  rw [Nat.add_comm 1 M0, Nat.pow_succ, Nat.mul_comm _ (2 * ℓ), ← Nat.mul_assoc ℓ 2, Nat.mul_comm ℓ 2]

private theorem buildPolys_deg (n ℓ : Nat) (hℓ : 1 ≤ ℓ) (C : AC0Circuit) (hwf : C.WellFormed)
    (coins : List F3) :
    ∀ (k : Nat), k ≤ C.gates.length → ∀ (i : Nat), i < k →
      polyDeg ((buildPolys n ℓ (C.gates.take k) 0 coins []).getD i (polyConst n .zero)) ≤
        (2 * ℓ) ^ ((ac0Depths (C.gates.take k)).getD i 0) := by
  intro k; induction k with
  | zero => intro _ _ hi; cases hi
  | succ k ih =>
      intro hk i hi
      have hk_lt : k < C.gates.length := hk
      have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hk_lt] :=
        list_take_succ C.gates k hk_lt
      by_cases hik : i < k
      · have hik' : i < (C.gates.take k).length := by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]; exact hik
        rw [htake, buildPolys_getD_prefix n ℓ (C.gates.take k) _ 0 coins [] i
            (by rw [List.length_nil, Nat.zero_add]; exact hik'),
          ac0Depths_getD_prefix (C.gates.take k) _ i hik']
        exact ih (Nat.le_of_lt hk) i hik
      · obtain rfl : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hik)
        let g := C.gates[i]'hk_lt
        let prevPs := buildPolys n ℓ (C.gates.take i) 0 coins []
        let prevDs := ac0Depths (C.gates.take i)
        have hprevPs_len : prevPs.length = i := by
          dsimp only [prevPs]
          rw [buildPolys_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
            List.length_nil, Nat.zero_add]
        have hprevDs_len : prevDs.length = i := by
          dsimp only [prevDs]
          rw [ac0Depths_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
        have hgetP : (buildPolys n ℓ (C.gates.take (i + 1)) 0 coins []).getD i (polyConst n .zero) =
            approxGatePoly n ℓ g ((coins.drop (totalCoinCount ℓ (C.gates.take i))).take (gateCoinCount ℓ g)) prevPs := by
          rw [htake, buildPolys_append]
          simp only [buildPolys, Nat.zero_add]
          exact list_getD_append_of_eq prevPs _ (polyConst n .zero) i hprevPs_len
        have hgetD : (ac0Depths (C.gates.take (i + 1))).getD i 0 = ac0GateDepth prevDs g := by
          rw [htake, ac0Depths_append]
          simp only [List.foldl_cons, List.foldl_nil]
          exact list_getD_append_of_eq prevDs _ 0 i hprevDs_len
        rw [hgetP, hgetD]
        have hvalid := hwf.2 ⟨i, hk_lt⟩
        change g.valid C.varCount i = true at hvalid
        have hih_s : ∀ s < i, polyDeg (prevPs.getD s (polyConst n .zero)) ≤ (2 * ℓ) ^ (prevDs.getD s 0) :=
          fun s hs => ih (Nat.le_of_lt hk) s hs
        have hih_d : ∀ (srcs : List Nat), srcs.all (fun s => decide (s < i)) = true →
            ∀ s ∈ srcs, polyDeg (prevPs.getD s (polyConst n .zero)) ≤
              (2 * ℓ) ^ (srcs.foldl (fun acc u => max acc (prevDs.getD u 0)) 0) := by
          intro srcs hval s hs
          have hs_lt : s < i := decide_eq_true_eq.mp (List.all_eq_true.mp hval s hs)
          have hd_le : prevDs.getD s 0 ≤ srcs.foldl (fun acc u => max acc (prevDs.getD u 0)) 0 := by
            have := (foldl_max_ge (srcs.map (fun u => prevDs.getD u 0)) 0).2 _
              (List.mem_map.mpr ⟨s, hs, rfl⟩)
            rwa [List.foldl_map] at this
          exact Nat.le_trans (hih_s s hs_lt) (Nat.pow_le_pow_right (Nat.mul_pos Nat.zero_lt_two hℓ) hd_le)
        cases hg_eq : g with
        | const b =>
            simp only [approxGatePoly, ac0GateDepth, polyDeg_polyConst, Nat.zero_le]
        | input idx =>
            simp only [approxGatePoly, ac0GateDepth, Nat.pow_zero]
            exact polyDeg_polySub_le (polyDeg_polySignVar n idx)
              (polyDeg_polyConst_le _ _ _)
        | neg s =>
            rw [hg_eq] at hvalid
            have hs_lt : s < i := decide_eq_true_eq.mp hvalid
            simp only [approxGatePoly, ac0GateDepth]
            exact polyDeg_polySub_le (polyDeg_polyConst_le _ _ _) (hih_s s hs_lt)
        | mod3 srcs =>
            rw [hg_eq] at hvalid
            have hval : srcs.all (fun s => decide (s < i)) = true := hvalid
            let M0 := srcs.foldl (fun acc u => max acc (prevDs.getD u 0)) 0
            have hsum : ∀ (l : List Nat) (init : F3Poly),
                (∀ s ∈ l, s ∈ srcs) → polyDeg init ≤ (2 * ℓ) ^ M0 →
                polyDeg (l.foldl (fun acc idx => polyAdd acc (prevPs.getD idx (polyConst n .zero))) init) ≤
                  (2 * ℓ) ^ M0 := by
              intro l; induction l with
              | nil => intro _ _ hi; exact hi
              | cons u us ihu =>
                  intro init hl hi
                  exact ihu _ (fun v hv => hl v (List.mem_cons_of_mem u hv))
                    (polyDeg_polyAdd_le hi (hih_d srcs hval u (hl u List.mem_cons_self)))
            have hS := hsum srcs (polyConst n .zero) (fun _ h => h)
              (polyDeg_polyConst_le _ _ _)
            simp only [approxGatePoly, ac0GateDepth]
            have hmul := polyDeg_polyMul_le hS hS
            have h2 : (2 * ℓ) ^ M0 + (2 * ℓ) ^ M0 ≤ (2 * ℓ) ^ (1 + M0) := by
              rw [← Nat.two_mul, Nat.add_comm 1 M0, Nat.pow_succ, Nat.mul_comm _ (2 * ℓ)]
              exact Nat.mul_le_mul_right ((2 * ℓ) ^ M0) (Nat.le_mul_of_pos_right 2 hℓ)
            exact Nat.le_trans hmul h2
        | orGate srcs =>
            rw [hg_eq] at hvalid
            have hval : srcs.all (fun s => decide (s < i)) = true := hvalid
            let M0 := srcs.foldl (fun acc u => max acc (prevDs.getD u 0)) 0
            simp only [approxGatePoly, ac0GateDepth]
            apply polyDeg_polySub_le (polyDeg_polyConst_le _ _ _)
            refine Nat.le_trans (@orTrialProdPoly_deg n ((2 * ℓ) ^ M0)
              (srcs.map fun idx => prevPs.getD idx (polyConst n .zero)) ?_ ℓ _)
              (Nat.le_of_eq (mul_two_mul_pow ℓ M0))
            intro p hp
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
            exact hih_d srcs hval s hs
        | andGate srcs =>
            rw [hg_eq] at hvalid
            have hval : srcs.all (fun s => decide (s < i)) = true := hvalid
            let M0 := srcs.foldl (fun acc u => max acc (prevDs.getD u 0)) 0
            simp only [approxGatePoly, ac0GateDepth]
            apply polyDeg_polySub_le (polyDeg_polyConst_le _ _ _)
            apply polyDeg_polySub_le (polyDeg_polyConst_le _ _ _)
            refine Nat.le_trans (@orTrialProdPoly_deg n ((2 * ℓ) ^ M0)
              (srcs.map fun idx => polySub (polyConst n .one) (prevPs.getD idx (polyConst n .zero)))
              ?_ ℓ _) (Nat.le_of_eq (mul_two_mul_pow ℓ M0))
            intro p hp
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
            exact polyDeg_polySub_le (polyDeg_polyConst_le _ _ _)
              (hih_d srcs hval s hs)

private def gateLocalErr (ℓ : Nat) (gs : List AC0GateOp) (i : Nat) (coins : List F3) (x : Word) : Bool :=
  let g := gs.getD i (.const false)
  let prev := ac0EvalGates x (gs.take i) []
  let r := (coins.drop (totalCoinCount ℓ (gs.take i))).take (gateCoinCount ℓ g)
  decide (exactGateVal ℓ g r x prev ≠ boolToBitF3 (g.eval x prev))

private theorem buildPolys_eval_of_no_err (n ℓ : Nat) (C : AC0Circuit) (hwf : C.WellFormed)
    (hvc : C.varCount = n) (coins : List F3) (x : Word) (hx : x.length = n) :
    ∀ (k : Nat), k ≤ C.gates.length →
      (∀ j < k, gateLocalErr ℓ C.gates j coins x = false) →
      ∀ i < k,
        evalPoly ((buildPolys n ℓ (C.gates.take k) 0 coins []).getD i (polyConst n .zero)) x =
          boolToBitF3 (OracleCircuit.lookup (ac0EvalGates x (C.gates.take k) []) i) := by
  intro k; induction k with
  | zero => intro _ _ _ hi; cases hi
  | succ k ih =>
      intro hk herr i hi
      have hk_lt : k < C.gates.length := hk
      have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hk_lt] :=
        list_take_succ C.gates k hk_lt
      have herr_k : ∀ j < k, gateLocalErr ℓ C.gates j coins x = false :=
        fun j hj => herr j (Nat.lt_succ_of_lt hj)
      by_cases hik : i < k
      · have hik' : i < (C.gates.take k).length := by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]; exact hik
        rw [htake, buildPolys_getD_prefix n ℓ (C.gates.take k) _ 0 coins [] i
            (by rw [List.length_nil, Nat.zero_add]; exact hik'),
          ac0EvalGates_lookup_prefix x (C.gates.take k) _ [] i
            (by rw [List.length_nil, Nat.zero_add]; exact hik')]
        exact ih (Nat.le_of_lt hk) herr_k i hik
      · obtain rfl : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hik)
        let g := C.gates[i]'hk_lt
        let prevPs := buildPolys n ℓ (C.gates.take i) 0 coins []
        let prev := ac0EvalGates x (C.gates.take i) []
        let r := (coins.drop (totalCoinCount ℓ (C.gates.take i))).take (gateCoinCount ℓ g)
        have hprevPs_len : prevPs.length = i := by
          dsimp only [prevPs]
          rw [buildPolys_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
            List.length_nil, Nat.zero_add]
        have hprev_len : prev.length = i := by
          dsimp only [prev]
          rw [ac0EvalGates_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
            List.length_nil, Nat.zero_add]
        have hgetP : (buildPolys n ℓ (C.gates.take (i + 1)) 0 coins []).getD i (polyConst n .zero) =
            approxGatePoly n ℓ g r prevPs := by
          rw [htake, buildPolys_append]
          simp only [buildPolys, Nat.zero_add]
          exact list_getD_append_of_eq prevPs _ (polyConst n .zero) i hprevPs_len
        have hgetV : OracleCircuit.lookup (ac0EvalGates x (C.gates.take (i + 1)) []) i = g.eval x prev := by
          rw [htake, ac0EvalGates_append, ac0EvalGates]
          simp only [List.foldl_cons, List.foldl_nil]
          change (prev ++ [g.eval x prev]).getD i false = g.eval x prev
          exact list_getD_append_of_eq prev _ false i hprev_len
        have hih_s : ∀ s < i, evalPoly (prevPs.getD s (polyConst n .zero)) x =
            boolToBitF3 (OracleCircuit.lookup prev s) :=
          fun s hs => ih (Nat.le_of_lt hk) herr_k s hs
        have hvalid := hwf.2 ⟨i, hk_lt⟩
        change g.valid C.varCount i = true at hvalid
        have hwf_prev : ∀ p ∈ prevPs, polyWf n p :=
          buildPolys_mem_wf n ℓ coins (C.gates.take i) 0 [] (fun _ h => by cases h)
        have hwf_getD : ∀ idx, polyWf n (prevPs.getD idx (polyConst n .zero)) := fun idx => by
          rw [List.getD_eq_getElem?_getD]
          let opt := prevPs[idx]?
          change polyWf n (opt.getD (polyConst n .zero))
          cases hg : opt with
          | none => exact polyWf_polyConst n .zero
          | some p => exact hwf_prev p (List.mem_of_getElem? hg)
        have happrox_exact : evalPoly (approxGatePoly n ℓ g r prevPs) x = exactGateVal ℓ g r x prev := by
          cases hg_eq : g with
          | const b =>
              simp only [approxGatePoly, exactGateVal, evalPoly_polyConst]
          | input idx =>
              rw [hg_eq] at hvalid
              have hidx : idx < n := by rw [← hvc]; exact decide_eq_true_eq.mp hvalid
              simp only [approxGatePoly, exactGateVal, evalPoly_polySub, evalPoly_polySignVar hidx hx,
                evalPoly_polyConst]
              rw [OracleCircuit.lookup, List.getElem?_eq_getElem (hx ▸ hidx), Option.getD_some,
                boolToBitF3_eq_sign_sub_one]
          | neg s =>
              rw [hg_eq] at hvalid
              have hs_lt : s < i := decide_eq_true_eq.mp hvalid
              simp only [approxGatePoly, exactGateVal, evalPoly_polySub, evalPoly_polyConst, hih_s s hs_lt]
          | mod3 srcs =>
              rw [hg_eq] at hvalid
              have hval : srcs.all (fun s => decide (s < i)) = true := hvalid
              have hsum_wf : polyWf n (srcs.foldl (fun acc idx => polyAdd acc (prevPs.getD idx (polyConst n .zero)))
                  (polyConst n .zero)) := by
                suffices hs : ∀ (l : List Nat) (init : F3Poly), polyWf n init →
                    polyWf n (l.foldl (fun acc idx => polyAdd acc (prevPs.getD idx (polyConst n .zero))) init) from
                  hs srcs (polyConst n .zero) (polyWf_polyConst n .zero)
                intro l; induction l with
                | nil => intro _ hi; exact hi
                | cons u us ihu => intro init hi; exact ihu _ (polyWf_polyAdd hi (hwf_getD u))
              have hsum_eq : evalPoly (srcs.foldl (fun acc idx => polyAdd acc (prevPs.getD idx (polyConst n .zero)))
                    (polyConst n .zero)) x =
                  (srcs.map fun idx => boolToBitF3 (OracleCircuit.lookup prev idx)).foldl (· + ·) .zero := by
                suffices hs : ∀ (l : List Nat) (initP : F3Poly) (initV : F3),
                    (∀ s ∈ l, s < i) → evalPoly initP x = initV →
                    evalPoly (l.foldl (fun acc idx => polyAdd acc (prevPs.getD idx (polyConst n .zero))) initP) x =
                      (l.map fun idx => boolToBitF3 (OracleCircuit.lookup prev idx)).foldl (· + ·) initV from
                  hs srcs (polyConst n .zero) .zero
                    (fun s hs => decide_eq_true_eq.mp (List.all_eq_true.mp hval s hs))
                    (evalPoly_polyConst n .zero x)
                intro l; induction l with
                | nil => intro _ _ _ h; exact h
                | cons u us ihu =>
                    intro initP initV hl hinit
                    simp only [List.foldl_cons, List.map_cons]
                    exact ihu _ _ (fun v hv => hl v (List.mem_cons_of_mem u hv))
                      (by rw [evalPoly_polyAdd, hinit, hih_s u (hl u List.mem_cons_self)])
              simp only [approxGatePoly, exactGateVal]
              rw [evalPoly_polyMul hsum_wf hsum_wf hx, hsum_eq]
          | orGate srcs =>
              rw [hg_eq] at hvalid
              have hval : srcs.all (fun s => decide (s < i)) = true := hvalid
              simp only [approxGatePoly, exactGateVal]
              rw [orTrialPoly_eval ℓ r _ (fun p hp => by
                obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hp; exact hwf_getD idx) hx]
              congr 1
              rw [List.map_map]
              apply List.map_congr_left
              intro s hs
              have hs_lt : s < i := decide_eq_true_eq.mp (List.all_eq_true.mp hval s hs)
              exact hih_s s hs_lt
          | andGate srcs =>
              rw [hg_eq] at hvalid
              have hval : srcs.all (fun s => decide (s < i)) = true := hvalid
              simp only [approxGatePoly, exactGateVal, evalPoly_polySub, evalPoly_polyConst]
              rw [orTrialPoly_eval ℓ r _ (fun p hp => by
                obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hp
                exact polyWf_polySub (polyWf_polyConst n .one) (hwf_getD idx)) hx]
              congr 2
              rw [List.map_map]
              apply List.map_congr_left
              intro s hs
              have hs_lt : s < i := decide_eq_true_eq.mp (List.all_eq_true.mp hval s hs)
              simp only [Function.comp_def, evalPoly_polySub, evalPoly_polyConst, hih_s s hs_lt]
        have herr_i := herr i (Nat.lt_succ_self i)
        have hloc : exactGateVal ℓ g r x prev = boolToBitF3 (g.eval x prev) := by
          have hg_eq' : C.gates.getD i (.const false) = g := by
            simp only [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
          dsimp only [gateLocalErr] at herr_i
          rw [hg_eq'] at herr_i
          exact decide_ne_eq_false herr_i
        rw [hgetP, hgetV, happrox_exact, hloc]

private theorem any_ne_zero_of_true (zs : List F3) (h : zs.any (fun z => !(z == .zero)) = true) :
    ∃ z ∈ zs, z ≠ .zero := by
  obtain ⟨z, hz_mem, hz_ne⟩ := List.any_eq_true.mp h
  exact ⟨z, hz_mem, fun h => by rw [h] at hz_ne; cases hz_ne⟩

private theorem all_zero_of_any_false (zs : List F3) (h : zs.any (fun z => !(z == .zero)) = false) :
    ∀ z ∈ zs, z = .zero := fun z hz => by
  have hb := list_any_eq_false_forall _ zs h z hz
  cases z with | zero => rfl | one => cases hb | negOne => cases hb

private theorem gateLocalErr_coin_bound (ℓ : Nat) (C : AC0Circuit) (i : Nat) (hi : i < C.gates.length)
    (x : Word) :
    3 ^ ℓ * ((wordsF3OfLen (totalCoinCount ℓ C.gates)).filter
      (fun coins => gateLocalErr ℓ C.gates i coins x)).length ≤
      3 ^ totalCoinCount ℓ C.gates := by
  let gs := C.gates
  let gs₁ := gs.take i
  let g := gs[i]'hi
  let gs₂ := gs.drop (i + 1)
  have hdecomp : gs = gs₁ ++ [g] ++ gs₂ := by
    have h1 := List.take_append_drop i gs
    have h2 : gs.drop i = g :: gs₂ := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    change gs = (gs₁ ++ [g]) ++ gs₂
    rw [List.append_assoc]
    exact h1.symm
  let a := totalCoinCount ℓ gs₁
  let c := gateCoinCount ℓ g
  let b := totalCoinCount ℓ gs₂
  have hK : totalCoinCount ℓ C.gates = a + (c + b) := by
    change totalCoinCount ℓ gs = _
    rw [hdecomp, totalCoinCount_append, totalCoinCount_append]
    have hg1 : totalCoinCount ℓ [g] = c := by
      simp only [totalCoinCount, List.foldl_cons, List.foldl_nil, Nat.zero_add, c]
    rw [hg1, Nat.add_assoc]
  let prev := ac0EvalGates x gs₁ []
  let errSlice : List F3 → Bool := fun r => decide (exactGateVal ℓ g r x prev ≠ boolToBitF3 (g.eval x prev))
  have hcongr : ∀ coins : List F3,
      gateLocalErr ℓ C.gates i coins x = errSlice ((coins.drop a).take c) := by
    intro coins
    have hg_eq : C.gates.getD i (.const false) = g := by
      simp only [g, gs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    dsimp only [gateLocalErr]
    rw [hg_eq]
  rw [List.filter_congr fun coins _ => hcongr coins, hK]
  have hsplit1 : ((wordsF3OfLen (a + (c + b))).filter
      (fun coins => errSlice ((coins.drop a).take c))).length =
      (wordsF3OfLen a).length * ((wordsF3OfLen (c + b)).filter
        (fun w => errSlice (w.take c))).length := by
    have h1 := filter_wordsF3_split a (c + b) (fun _ => true) (fun w => errSlice (w.take c))
    rw [List.filter_true] at h1
    simpa only [Bool.true_and] using h1
  have hsplit2 : ((wordsF3OfLen (c + b)).filter (fun w => errSlice (w.take c))).length =
      ((wordsF3OfLen c).filter errSlice).length * (wordsF3OfLen b).length := by
    have h2 := filter_wordsF3_split c b errSlice (fun _ => true)
    rw [List.filter_true] at h2
    simpa only [Bool.and_true] using h2
  rw [hsplit1, hsplit2, wordsF3OfLen_length a, wordsF3OfLen_length b]
  have hslice : 3 ^ ℓ * ((wordsF3OfLen c).filter errSlice).length ≤ 3 ^ c := by
    cases hg_eq : g with
    | const _ | input _ | neg _ | mod3 _ =>
        have hzero : ∀ r : List F3, errSlice r = false := fun r => by
          dsimp only [errSlice]
          rw [exactGateVal_zero_err_non_or_and ℓ g r x prev (by rw [hg_eq]; intro _; exact ⟨by nofun, by nofun⟩)]
          exact decide_eq_false (fun h => h rfl)
        rw [list_filter_nil_of_all_false _ _ fun r _ => hzero r]
        simp only [List.length_nil, Nat.mul_zero, Nat.zero_le]
    | orGate srcs =>
        have hc : c = ℓ * srcs.length := by simp only [c, hg_eq, gateCoinCount]
        let zs := srcs.map fun idx => boolToBitF3 (OracleCircuit.lookup prev idx)
        have hzs_len : zs.length = srcs.length := by simp only [zs, List.length_map]
        cases hne_b : zs.any (fun z => !(z == .zero)) with
        | true =>
            have hne := any_ne_zero_of_true zs hne_b
            have heval_true : (AC0GateOp.orGate srcs).eval x prev = true := by
              obtain ⟨z, hz_mem, hz_ne⟩ := hne
              obtain ⟨idx, hidx_mem, hidx_val⟩ := List.mem_map.mp hz_mem
              have hbit : OracleCircuit.lookup prev idx = true := by
                cases hb : OracleCircuit.lookup prev idx
                · rw [hb] at hidx_val; exact absurd hidx_val.symm hz_ne
                · rfl
              exact List.any_eq_true.mpr ⟨idx, hidx_mem, hbit⟩
            have hcond : ∀ r : List F3, errSlice r = decide (orTrialVal ℓ r zs = .zero) := by
              intro r
              simp only [errSlice, hg_eq, exactGateVal, heval_true]
              change decide (orTrialVal ℓ r zs ≠ .one) = decide (orTrialVal ℓ r zs = .zero)
              rcases orTrialVal_bit ℓ r zs with h0 | h1
              · rw [h0]; rfl
              · rw [h1]; rfl
            rw [List.filter_congr fun r _ => hcond r, hc, ← hzs_len]
            exact Nat.le_of_eq (filter_orTrialVal_zero_count zs hne ℓ)
        | false =>
            have hall0 := all_zero_of_any_false zs hne_b
            have heval_false : (AC0GateOp.orGate srcs).eval x prev = false := by
              simp only [AC0GateOp.eval]
              cases hany : srcs.any (OracleCircuit.lookup prev) with
              | false => rfl
              | true =>
                  obtain ⟨idx, hidx_mem, hidx_val⟩ := List.any_eq_true.mp hany
                  have hz := hall0 (boolToBitF3 (OracleCircuit.lookup prev idx))
                    (List.mem_map.mpr ⟨idx, hidx_mem, rfl⟩)
                  rw [hidx_val] at hz; cases hz
            have hzero : ∀ r : List F3, errSlice r = false := fun r => by
              simp only [errSlice, hg_eq, exactGateVal, heval_false]
              change decide (orTrialVal ℓ r zs ≠ .zero) = false
              rw [orTrialVal_all_zero ℓ r zs hall0]
              rfl
            rw [list_filter_nil_of_all_false _ _ fun r _ => hzero r]
            simp only [List.length_nil, Nat.mul_zero, Nat.zero_le]
    | andGate srcs =>
        have hc : c = ℓ * srcs.length := by simp only [c, hg_eq, gateCoinCount]
        let zs := srcs.map fun idx => .one - boolToBitF3 (OracleCircuit.lookup prev idx)
        have hzs_len : zs.length = srcs.length := by simp only [zs, List.length_map]
        cases hne_b : zs.any (fun z => !(z == .zero)) with
        | true =>
            have hne := any_ne_zero_of_true zs hne_b
            have heval_false : (AC0GateOp.andGate srcs).eval x prev = false := by
              obtain ⟨z, hz_mem, hz_ne⟩ := hne
              obtain ⟨idx, hidx_mem, hidx_val⟩ := List.mem_map.mp hz_mem
              have hbit : OracleCircuit.lookup prev idx = false := by
                cases hb : OracleCircuit.lookup prev idx
                · rfl
                · rw [hb] at hidx_val; exact absurd hidx_val.symm hz_ne
              simp only [AC0GateOp.eval]
              cases hall : srcs.all (OracleCircuit.lookup prev) with
              | false => rfl
              | true =>
                  have := List.all_eq_true.mp hall idx hidx_mem
                  rw [hbit] at this; cases this
            have hcond : ∀ r : List F3, errSlice r = decide (orTrialVal ℓ r zs = .zero) := by
              intro r
              simp only [errSlice, hg_eq, exactGateVal, heval_false]
              have hbit : .one - orTrialVal ℓ r zs ≠ .zero ↔ orTrialVal ℓ r zs = .zero := by
                rcases orTrialVal_bit ℓ r zs with h0 | h1
                · rw [h0]; exact ⟨fun _ => rfl, fun _ h => by cases h⟩
                · rw [h1]; exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
              exact decide_eq_decide.mpr hbit
            rw [List.filter_congr fun r _ => hcond r, hc, ← hzs_len]
            exact Nat.le_of_eq (filter_orTrialVal_zero_count zs hne ℓ)
        | false =>
            have hall0 := all_zero_of_any_false zs hne_b
            have heval_true : (AC0GateOp.andGate srcs).eval x prev = true := by
              simp only [AC0GateOp.eval, List.all_eq_true]
              intro idx hidx_mem
              have hz := hall0 (.one - boolToBitF3 (OracleCircuit.lookup prev idx))
                (List.mem_map.mpr ⟨idx, hidx_mem, rfl⟩)
              cases hb : OracleCircuit.lookup prev idx with
              | true => rfl
              | false => rw [hb] at hz; cases hz
            have hzero : ∀ r : List F3, errSlice r = false := fun r => by
              simp only [errSlice, hg_eq, exactGateVal, heval_true]
              have h0 : orTrialVal ℓ r (srcs.map fun idx => .one - boolToBitF3 (OracleCircuit.lookup prev idx)) = .zero :=
                orTrialVal_all_zero ℓ r zs hall0
              rw [h0]
              rfl
            rw [list_filter_nil_of_all_false _ _ fun r _ => hzero r]
            simp only [List.length_nil, Nat.mul_zero, Nat.zero_le]
  calc
    3 ^ ℓ * (3 ^ a * (((wordsF3OfLen c).filter errSlice).length * 3 ^ b))
        = 3 ^ a * ((3 ^ ℓ * ((wordsF3OfLen c).filter errSlice).length) * 3 ^ b) := by
            rw [Nat.mul_left_comm (3 ^ ℓ) (3 ^ a), ← Nat.mul_assoc (3 ^ ℓ)]
    _ ≤ 3 ^ a * (3 ^ c * 3 ^ b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hslice)
    _ = 3 ^ (a + (c + b)) := by rw [← Nat.pow_add, ← Nat.pow_add]

private def natSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc a => acc + f a) 0

private theorem natSum_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc a => acc + f a) init = init + natSum l f := by
  induction l generalizing init with
  | nil => exact (Nat.add_zero init).symm
  | cons a l ih =>
      simp only [natSum, List.foldl_cons, Nat.zero_add] at ih ⊢
      rw [ih (init + f a), ih (f a), Nat.add_assoc]

@[simp] private theorem natSum_nil {α : Type} (f : α → Nat) : natSum [] f = 0 := rfl

@[simp] private theorem natSum_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    natSum (a :: l) f = f a + natSum l f := by
  simp only [natSum, List.foldl_cons, Nat.zero_add]
  exact natSum_shift l f (f a)

private theorem natSum_le_natSum {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a ≤ g a) : natSum l f ≤ natSum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
      simp only [natSum_cons]
      exact Nat.add_le_add (h a List.mem_cons_self)
        (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem natSum_const {α : Type} (l : List α) (c : Nat) :
    natSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp only [natSum, List.foldl_nil, List.length_nil, Nat.zero_mul]
  | cons a l ih =>
      simp only [natSum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem natSum_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    c * natSum l f = natSum l (fun a => c * f a) := by
  induction l with
  | nil => exact Nat.mul_zero c
  | cons a l ih => simp only [natSum_cons, Nat.mul_add, ih]

private theorem natSum_add {α : Type} (l : List α) (f g : α → Nat) :
    natSum l (fun a => f a + g a) = natSum l f + natSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [natSum_cons, ih]; omega

private theorem natSum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    natSum l₁ (fun a => natSum l₂ (f a)) = natSum l₂ (fun b => natSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp only [natSum_nil, natSum_const, Nat.mul_zero]
  | cons a l₁ ih => simp only [natSum_cons, ih, natSum_add]

private theorem filter_length_eq_natSum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = natSum l (fun a => if p a then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases ha : p a <;>
        simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          natSum_cons, ih, Nat.zero_add, Nat.add_comm]

private theorem exists_le_of_natSum_le {α : Type} (f : α → Nat) (B : Nat) :
    ∀ xs : List α, xs ≠ [] → natSum xs f ≤ xs.length * B → ∃ x ∈ xs, f x ≤ B
  | [], hne, _ => absurd rfl hne
  | x :: xs, _, hsum => by
      by_cases hfx : f x ≤ B
      · exact ⟨x, List.mem_cons_self .., hfx⟩
      · cases xs with
        | nil =>
            simp only [natSum_cons, natSum_nil, List.length_singleton, Nat.one_mul, Nat.add_zero] at hsum
            omega
        | cons y ys =>
            have hxs_ne : y :: ys ≠ [] := by intro h; cases h
            have hrest : natSum (y :: ys) f ≤ (y :: ys).length * B := by
              simp only [natSum_cons, List.length_cons, Nat.succ_mul] at hsum ⊢
              omega
            obtain ⟨z, hz_mem, hz_le⟩ := exists_le_of_natSum_le f B (y :: ys) hxs_ne hrest
            exact ⟨z, List.mem_cons_of_mem x hz_mem, hz_le⟩

/-- Deterministic coin-counting gate approximation: for any well-formed `AC0Circuit` on `n`
variables and accuracy parameter `ℓ ≥ 1`, there exists a multilinear `F3Poly` `P` of degree
`≤ (2 * ℓ) ^ C.depth` whose disagreements with `boolToSignF3 (C.eval x)` on `{0,1}^n` satisfy
`3 ^ ℓ * disagreements ≤ 2 ^ n * C.gates.length`. -/
theorem ac0_coin_counting_approx (n ℓ : Nat) (hℓ : 1 ≤ ℓ) (C : AC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n) :
    ∃ P : F3Poly, polyWf n P ∧ polyDeg P ≤ (2 * ℓ) ^ C.depth ∧
      3 ^ ℓ * ((wordsOfLen n).filter
        (fun x => decide (evalPoly P x ≠ boolToSignF3 (C.eval x)))).length ≤
        2 ^ n * C.gates.length := by
  let K := totalCoinCount ℓ C.gates
  let M := C.gates.length
  let XS := wordsOfLen n
  let CS := wordsF3OfLen K
  let polyOf : List F3 → F3Poly := fun coins =>
    polyAdd (polyConst n .one) ((buildPolys n ℓ C.gates 0 coins []).getD C.output (polyConst n .zero))
  let disagree : List F3 → Word → Bool := fun coins x =>
    decide (evalPoly (polyOf coins) x ≠ boolToSignF3 (C.eval x))
  have hcover : ∀ (coins : List F3) (x : Word), x.length = n →
      disagree coins x = true → ∃ i ∈ List.range M, gateLocalErr ℓ C.gates i coins x = true := by
    intro coins x hx hdis
    cases hany : (List.range M).any (fun j => gateLocalErr ℓ C.gates j coins x) with
    | true => exact List.any_eq_true.mp hany
    | false =>
        have herr : ∀ j < M, gateLocalErr ℓ C.gates j coins x = false := fun j hj =>
          list_any_eq_false_forall (fun k => gateLocalErr ℓ C.gates k coins x)
            (List.range M) hany j (List.mem_range.mpr hj)
        have hev := buildPolys_eval_of_no_err n ℓ C hwf hvc coins x hx M (Nat.le_refl M) herr C.output hwf.1
        rw [List.take_length] at hev
        have hpoly : evalPoly (polyOf coins) x = boolToSignF3 (C.eval x) := by
          simp only [polyOf, evalPoly_polyAdd, evalPoly_polyConst, hev, AC0Circuit.eval,
            boolToSignF3_eq_one_add_bit]
        simp only [disagree, decide_eq_true_eq] at hdis
        exact absurd hpoly hdis
  have hper_coins : ∀ coins ∈ CS,
      (XS.filter (disagree coins)).length ≤
        natSum (List.range M) (fun i => (XS.filter (fun x => gateLocalErr ℓ C.gates i coins x)).length) := by
    intro coins _
    rw [filter_length_eq_natSum]
    have hpt : ∀ x ∈ XS, (if disagree coins x then 1 else 0) ≤
        natSum (List.range M) (fun i => if gateLocalErr ℓ C.gates i coins x then 1 else 0) := by
      intro x hx
      by_cases hd : disagree coins x = true
      · obtain ⟨i, hi_mem, hi_err⟩ := hcover coins x ((mem_wordsOfLen_iff n x).mp hx) hd
        simp only [hd, ↓reduceIte]
        have hmem_le : ∀ (l : List Nat) (f : Nat → Nat), i ∈ l → f i ≤ natSum l f := by
          intro l f hl; induction l with
          | nil => cases hl
          | cons u us ih =>
              simp only [natSum_cons]
              rcases List.mem_cons.mp hl with rfl | hu
              · exact Nat.le_add_right _ _
              · exact Nat.le_trans (ih hu) (Nat.le_add_left _ _)
        have h1 : 1 ≤ (fun j => if gateLocalErr ℓ C.gates j coins x then 1 else 0) i := by
          simp only [hi_err, ↓reduceIte, Nat.le_refl]
        exact Nat.le_trans h1 (hmem_le (List.range M)
          (fun j => if gateLocalErr ℓ C.gates j coins x then 1 else 0) hi_mem)
      · have hdf : disagree coins x = false := Bool.eq_false_iff.mpr hd
        simp only [hdf, Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
    calc
      natSum XS (fun x => if disagree coins x then 1 else 0)
          ≤ natSum XS (fun x => natSum (List.range M) (fun i => if gateLocalErr ℓ C.gates i coins x then 1 else 0)) :=
            natSum_le_natSum hpt
      _ = natSum (List.range M) (fun i => natSum XS (fun x => if gateLocalErr ℓ C.gates i coins x then 1 else 0)) :=
            natSum_comm XS (List.range M) _
      _ = natSum (List.range M) (fun i => (XS.filter (fun x => gateLocalErr ℓ C.gates i coins x)).length) := by
            congr 1; funext i; exact (filter_length_eq_natSum XS _).symm
  have hsum_bound : 3 ^ ℓ * natSum CS (fun coins => (XS.filter (disagree coins)).length) ≤
      3 ^ K * (2 ^ n * M) := by
    have h1 := natSum_le_natSum hper_coins
    have h2 : natSum CS (fun coins => natSum (List.range M) (fun i =>
        natSum XS (fun x => if gateLocalErr ℓ C.gates i coins x then 1 else 0))) =
        natSum (List.range M) (fun i => natSum XS (fun x =>
          (CS.filter (fun coins => gateLocalErr ℓ C.gates i coins x)).length)) := by
      rw [natSum_comm]
      congr 1; funext i
      rw [natSum_comm]
      congr 1; funext x
      exact (filter_length_eq_natSum CS _).symm
    have h1_eq : natSum CS (fun coins => natSum (List.range M)
        (fun i => (XS.filter (fun x => gateLocalErr ℓ C.gates i coins x)).length)) =
        natSum CS (fun coins => natSum (List.range M) (fun i =>
          natSum XS (fun x => if gateLocalErr ℓ C.gates i coins x then 1 else 0))) := by
      congr 1; funext coins; congr 1; funext i
      exact filter_length_eq_natSum XS _
    have h1' : natSum CS (fun coins => (XS.filter (disagree coins)).length) ≤
        natSum (List.range M) (fun i => natSum XS (fun x =>
          (CS.filter (fun coins => gateLocalErr ℓ C.gates i coins x)).length)) :=
      Nat.le_trans h1 (by rw [h1_eq, h2])
    have hmul : 3 ^ ℓ * natSum CS (fun coins => (XS.filter (disagree coins)).length) ≤
        natSum (List.range M) (fun i =>
          3 ^ ℓ * natSum XS (fun x => (CS.filter (fun coins => gateLocalErr ℓ C.gates i coins x)).length)) := by
      calc
        3 ^ ℓ * natSum CS (fun coins => (XS.filter (disagree coins)).length)
            ≤ 3 ^ ℓ * natSum (List.range M) (fun i => natSum XS (fun x =>
                (CS.filter (fun coins => gateLocalErr ℓ C.gates i coins x)).length)) :=
              Nat.mul_le_mul_left (3 ^ ℓ) h1'
        _ = natSum (List.range M) (fun i =>
              3 ^ ℓ * natSum XS (fun x => (CS.filter (fun coins => gateLocalErr ℓ C.gates i coins x)).length)) :=
              natSum_mul_left _ _ _
    refine Nat.le_trans hmul ?_
    have hle_gate : natSum (List.range M) (fun i =>
        3 ^ ℓ * natSum XS (fun x => (CS.filter (fun coins => gateLocalErr ℓ C.gates i coins x)).length)) ≤
        natSum (List.range M) (fun _ => 2 ^ n * 3 ^ K) := by
      apply natSum_le_natSum
      intro i hi_mem
      have hi_lt : i < M := List.mem_range.mp hi_mem
      rw [natSum_mul_left]
      have hxs_le : natSum XS (fun x => 3 ^ ℓ * (CS.filter (fun coins => gateLocalErr ℓ C.gates i coins x)).length) ≤
          natSum XS (fun _ => 3 ^ K) :=
        natSum_le_natSum fun x _ => gateLocalErr_coin_bound ℓ C i hi_lt x
      rwa [natSum_const, wordsOfLen_length] at hxs_le
    rw [natSum_const, List.length_range] at hle_gate
    rwa [Nat.mul_comm M, Nat.mul_assoc (2 ^ n) (3 ^ K) M,
      Nat.mul_left_comm (2 ^ n) (3 ^ K) M] at hle_gate
  have hex_coins : ∃ coins ∈ CS, 3 ^ ℓ * (XS.filter (disagree coins)).length ≤ 2 ^ n * M := by
    have hcs_ne : CS ≠ [] := by
      intro hempty
      have hlen := wordsF3OfLen_length K
      change CS.length = 3 ^ K at hlen
      rw [hempty, List.length_nil] at hlen
      have hpos : 0 < 3 ^ K := Nat.pow_pos (Nat.zero_lt_succ 2)
      omega
    have hsum_scaled : natSum CS (fun coins => 3 ^ ℓ * (XS.filter (disagree coins)).length) ≤
        CS.length * (2 ^ n * M) := by
      rw [← natSum_mul_left, show CS.length = 3 ^ K from wordsF3OfLen_length K]
      exact hsum_bound
    exact exists_le_of_natSum_le (fun coins => 3 ^ ℓ * (XS.filter (disagree coins)).length)
      (2 ^ n * M) CS hcs_ne hsum_scaled
  obtain ⟨coins, _, hcoins⟩ := hex_coins
  refine ⟨polyOf coins, ?_, ?_, hcoins⟩
  · exact polyWf_polyAdd (polyWf_polyConst n .one) (buildPolys_wf n ℓ C coins C.output)
  · apply polyDeg_polyAdd_le (polyDeg_polyConst_le _ _ _)
    have hd_main := buildPolys_deg n ℓ hℓ C hwf coins M (Nat.le_refl M) C.output hwf.1
    rw [List.take_length] at hd_main
    have hd_le : (ac0Depths C.gates).getD C.output 0 ≤ C.depth := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ac0Depths_length]; exact hwf.1),
        Option.getD_some]
      exact (foldl_max_ge (ac0Depths C.gates) 0).2 _ (List.getElem_mem _)
    exact Nat.le_trans hd_main (Nat.pow_le_pow_right (by omega) hd_le)

/-! ## Section 6: Elementary Binomial Bounds & Unconditional `PARITY ∉ AC⁰` / `AC⁰[3]` Lower Bound -/

/-- Full binomial sum identity: `sumChoose n n = 2 ^ n`. -/
theorem sumChoose_self (n : Nat) : sumChoose n n = 2 ^ n := by
  rw [← monomialsUpTo_length]
  have hfilt : monomialsUpTo n n = wordsOfLen n := by
    apply List.filter_eq_self.mpr
    intro m hm
    have hlen : m.length = n := (mem_wordsOfLen_iff n m).mp hm
    exact decide_eq_true (hlen ▸ List.count_le_length)
  rw [hfilt, wordsOfLen_length]

private theorem count_true_map_not_eq (w : Word) :
    (w.map not).count true + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [List.map_cons, count_true_cons, List.length_cons]
      cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem map_not_map_not_eq (w : Word) : (w.map not).map not = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [List.map_cons, ih]
      cases b <;> rfl

private theorem map_not_inj {u v : Word} (h : u.map not = v.map not) : u = v := by
  have h1 := congrArg (List.map not) h
  rwa [map_not_map_not_eq, map_not_map_not_eq] at h1

/-- Symmetry of binomial coefficients `Nat.choose n k = Nat.choose n (n - k)` for `k ≤ n`. -/
theorem choose_symm {n k : Nat} (hk : k ≤ n) : Nat.choose n k = Nat.choose n (n - k) := by
  rw [← exactWeightCount_eq_choose n k, ← exactWeightCount_eq_choose n (n - k)]
  have hle : ∀ (a b : Nat), a + b = n →
      ((wordsOfLen n).filter (fun m => decide (m.count true = a))).length ≤
        ((wordsOfLen n).filter (fun m => decide (m.count true = b))).length := by
    intro a b hab
    apply list_length_le_of_inj_mem (List.map not) ((wordsOfLen_nodup n).filter _)
    · intro u hu
      simp only [List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq] at hu ⊢
      have hc := count_true_map_not_eq u
      exact ⟨by rw [List.length_map, hu.1], by omega⟩
    · intro u _ v _ h; exact map_not_inj h
  exact Nat.le_antisymm (hle k (n - k) (by omega)) (hle (n - k) k (by omega))

private theorem filter_two_cover (xs : List Word) (p q r : Word → Bool)
    (hpqr : ∀ w, p w = true → q w = true → r w = true) :
    (xs.filter p).length + (xs.filter q).length ≤ xs.length + (xs.filter r).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons w ws ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hp : p w <;> cases hq : q w <;> cases hr : r w <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      all_goals try omega
      exact absurd (hpqr w hp hq) (hr ▸ Bool.false_ne_true)

private theorem filter_compl_le_sumChoose (n : Nat) :
    ((wordsOfLen n).filter (fun w => decide (n - n / 2 ≤ w.count true))).length ≤
      sumChoose n (n / 2) := by
  rw [← monomialsUpTo_length]
  apply list_length_le_of_inj_mem (List.map not) ((wordsOfLen_nodup n).filter _)
  · intro u hu
    simp only [List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq] at hu
    rw [mem_monomialsUpTo_iff]
    have hc := count_true_map_not_eq u
    exact ⟨by rw [List.length_map, hu.1], by omega⟩
  · intro u _ v _ h; exact map_not_inj h

/-- Half-cube binomial bound: `2 * sumChoose n (n / 2) ≤ 2 ^ n + Nat.choose n (n / 2)`. -/
theorem sumChoose_two_mul_middle_le (n : Nat) :
    2 * sumChoose n (n / 2) ≤ 2 ^ n + Nat.choose n (n / 2) := by
  have hcov := filter_two_cover (wordsOfLen n)
    (fun w => decide (w.count true ≤ n / 2))
    (fun w => decide (n - n / 2 ≤ w.count true))
    (fun w => decide (w.count true = n / 2))
    (fun w hw1 hw2 => by simp only [decide_eq_true_eq] at hw1 hw2 ⊢; omega)
  have hp : ((wordsOfLen n).filter (fun w => decide (w.count true ≤ n / 2))).length =
      sumChoose n (n / 2) := by
    rw [← monomialsUpTo_length]; rfl
  have hq : ((wordsOfLen n).filter (fun w => decide (n - n / 2 ≤ w.count true))).length ≤
      sumChoose n (n / 2) := filter_compl_le_sumChoose n
  have hq2 : sumChoose n (n / 2) ≤
      ((wordsOfLen n).filter (fun w => decide (n - n / 2 ≤ w.count true))).length := by
    rw [← monomialsUpTo_length]
    apply list_length_le_of_inj_mem (List.map not) (monomialsUpTo_nodup n (n / 2))
    · intro u hu
      rw [mem_monomialsUpTo_iff] at hu
      simp only [List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq, List.length_map]
      have hc := count_true_map_not_eq u
      exact ⟨hu.1, by omega⟩
    · intro u _ v _ h; exact map_not_inj h
  rw [hp, wordsOfLen_length, exactWeightCount_eq_choose] at hcov
  rw [Nat.two_mul]
  exact Nat.le_trans (Nat.add_le_add_left hq2 _) hcov

private theorem choose_one_right (n : Nat) : Nat.choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_zero_right, ih, Nat.add_comm]

/-- Absorption identity `(k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k`. -/
theorem choose_mul_succ (n k : Nat) :
    (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
  induction n generalizing k with
  | zero => rw [Nat.zero_sub, Nat.zero_mul]; exact Nat.mul_zero _
  | succ n ih =>
      cases k with
      | zero =>
          simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.mul_one]
          exact choose_one_right (n + 1)
      | succ k =>
          rw [Nat.choose_succ_succ n (k + 1)]
          by_cases hkn : k + 1 ≤ n
          · have h1 := ih k
            have h2 := ih (k + 1)
            calc
              (k + 2) * (Nat.choose n (k + 1) + Nat.choose n (k + 2))
                  = Nat.choose n (k + 1) + (k + 1) * Nat.choose n (k + 1) + (k + 2) * Nat.choose n (k + 2) := by
                      rw [Nat.mul_add, Nat.succ_mul (k + 1) (Nat.choose n (k + 1))]; omega
              _ = Nat.choose n (k + 1) + (n - k) * Nat.choose n k + (n - (k + 1)) * Nat.choose n (k + 1) := by
                      rw [h1, h2]
              _ = (1 + (n - (k + 1))) * Nat.choose n (k + 1) + (n - k) * Nat.choose n k := by
                      rw [Nat.add_mul, Nat.one_mul]; omega
              _ = (n - k) * (Nat.choose n (k + 1) + Nat.choose n k) := by
                      rw [show 1 + (n - (k + 1)) = n - k from by omega, Nat.mul_add]
              _ = (n + 1 - (k + 1)) * Nat.choose (n + 1) (k + 1) := by
                      rw [Nat.choose_succ_succ, Nat.add_comm (Nat.choose n k)]
                      congr 1; omega
          · have hlt1 : n < k + 1 := by omega
            have hlt2 : n < k + 2 := by omega
            have hsub : n + 1 - (k + 1) = 0 := by omega
            rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2, hsub, Nat.zero_mul, Nat.mul_zero]

/-- Every binomial coefficient `Nat.choose n k` is bounded above by the central coefficient `Nat.choose n (n / 2)`. -/
theorem choose_le_middle (n k : Nat) : Nat.choose n k ≤ Nat.choose n (n / 2) := by
  have hup : ∀ d j : Nat, j + d = n / 2 → Nat.choose n j ≤ Nat.choose n (n / 2) := by
    intro d
    induction d with
    | zero => intro j hj; subst hj; exact Nat.le_refl _
    | succ d ih =>
        intro j hj
        have hstep : (j + 1) * Nat.choose n j ≤ (j + 1) * Nat.choose n (j + 1) := by
          rw [choose_mul_succ]
          apply Nat.mul_le_mul_right
          omega
        exact Nat.le_trans (Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos j))
          (ih (j + 1) (by omega))
  have hdown : ∀ d : Nat, Nat.choose n (n / 2 + d) ≤ Nat.choose n (n / 2) := by
    intro d
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
        have hstep : (n / 2 + d + 1) * Nat.choose n (n / 2 + d + 1) ≤
            (n / 2 + d + 1) * Nat.choose n (n / 2 + d) := by
          rw [choose_mul_succ]
          apply Nat.mul_le_mul_right
          omega
        exact Nat.le_trans (Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos _)) ih
  by_cases hk : k ≤ n / 2
  · exact hup (n / 2 - k) k (by omega)
  · have := hdown (k - n / 2)
    rwa [show n / 2 + (k - n / 2) = k from by omega] at this

/-- Bounds `sumChoose n (n / 2 + D)` by `sumChoose n (n / 2) + D * Nat.choose n (n / 2)`. -/
theorem sumChoose_middle_add_le (n D : Nat) :
    sumChoose n (n / 2 + D) ≤ sumChoose n (n / 2) + D * Nat.choose n (n / 2) := by
  induction D with
  | zero => simp only [Nat.add_zero, Nat.zero_mul, Nat.le_refl]
  | succ D ih =>
      rw [← Nat.add_assoc, sumChoose_succ, Nat.succ_mul]
      have hch := choose_le_middle n (n / 2 + D + 1)
      omega

private theorem central_choose_even_mul (m : Nat) :
    (m + 1) * Nat.choose (2 * m + 2) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have h := choose_symm (n := 2 * m + 1) (k := m) (by omega)
    rwa [show 2 * m + 1 - m = m + 1 from by omega] at h
  have hpas2 : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) (m + 1) := by
    calc
      Nat.choose (2 * m + 2) (m + 1)
          = Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := Nat.choose_succ_succ _ _
      _ = 2 * Nat.choose (2 * m + 1) (m + 1) := by rw [hsym, ← Nat.two_mul]
  have hpas1 : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m) m + Nat.choose (2 * m) (m + 1) := by
    rw [Nat.choose_succ_succ]
  have hrat : (m + 1) * Nat.choose (2 * m) (m + 1) = m * Nat.choose (2 * m) m := by
    have h := choose_mul_succ (2 * m) m
    rwa [show 2 * m - m = m from by omega] at h
  calc
    (m + 1) * Nat.choose (2 * m + 2) (m + 1)
        = 2 * ((m + 1) * (Nat.choose (2 * m) m + Nat.choose (2 * m) (m + 1))) := by
            rw [hpas2, hpas1]; ac_rfl
    _ = 2 * ((m + 1) * Nat.choose (2 * m) m + m * Nat.choose (2 * m) m) := by
            rw [Nat.mul_add, hrat]
    _ = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
            rw [← Nat.add_mul, show m + 1 + m = 2 * m + 1 from by omega, Nat.mul_assoc]

private theorem central_choose_even_sq (m : Nat) :
    (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
      have hsq : ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) ^ 2 =
          4 * (2 * m + 1) ^ 2 * (Nat.choose (2 * m) m) ^ 2 := by
        rw [central_choose_even_mul m, Nat.mul_pow, Nat.mul_pow, show (2 : Nat) ^ 2 = 4 from rfl]
      have hlin : (2 * m + 3) * (2 * m + 1) ≤ 4 * ((m + 1) * (m + 1)) := by
        have h1 : (2 * m + 3) * (2 * m) = 4 * (m * m) + 6 * m := by
          rw [Nat.add_mul, Nat.mul_assoc 2 m (2 * m), Nat.mul_left_comm m 2 m, ← Nat.mul_assoc 2 2]
          omega
        have hm1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        have h2 : 4 * ((m + 1) * (m + 1)) = 4 * (m * m) + 8 * m + 4 := by
          rw [hm1, Nat.mul_add, Nat.mul_add]; omega
        rw [Nat.mul_add (2 * m + 3), Nat.mul_one, h1]; omega
      have hpos : 0 < (m + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos m)
      have hLHS : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) =
          4 * ((2 * m + 3) * (2 * m + 1)) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by
        rw [show 2 * (m + 1) = 2 * m + 2 from by clear * -; omega, show 2 * m + 2 + 1 = 2 * m + 3 from rfl,
          Nat.mul_left_comm ((m + 1) ^ 2) (2 * m + 3), ← Nat.mul_pow, hsq,
          Nat.pow_two (2 * m + 1), Nat.mul_assoc 4 ((2 * m + 1) * (2 * m + 1)),
          Nat.mul_left_comm (2 * m + 3) 4, Nat.mul_assoc (2 * m + 1) (2 * m + 1),
          ← Nat.mul_assoc (2 * m + 3) (2 * m + 1), ← Nat.mul_assoc 4]
      have hRHS : 4 * (4 * ((m + 1) * (m + 1))) * 4 ^ (2 * m) = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 1) = 2 * m + 2 from by clear * -; omega, Nat.pow_add, show 4 ^ 2 = 4 * 4 from rfl,
          ← Nat.pow_two (m + 1), ← Nat.mul_assoc 4 4 ((m + 1) ^ 2), Nat.mul_comm (4 * 4) ((m + 1) ^ 2),
          Nat.mul_assoc ((m + 1) ^ 2) (4 * 4) (4 ^ (2 * m)), Nat.mul_comm (4 * 4) (4 ^ (2 * m))]
      have hle1 : 4 * ((2 * m + 3) * (2 * m + 1)) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) ≤
          4 * (4 * ((m + 1) * (m + 1))) * 4 ^ (2 * m) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hlin) ih
      rw [← hLHS, hRHS] at hle1
      exact Nat.le_of_mul_le_mul_left hle1 hpos

/-- Elementary central binomial bound `(n + 1) * (Nat.choose n (n / 2)) ^ 2 ≤ 4 ^ n`. -/
theorem central_choose_sq_bound (n : Nat) :
    (n + 1) * (Nat.choose n (n / 2)) ^ 2 ≤ 4 ^ n := by
  rcases nat_even_or_odd n with ⟨m, rfl | rfl⟩
  · rw [show 2 * m / 2 = m from by omega]
    exact central_choose_even_sq m
  · rw [show (2 * m + 1) / 2 = m from by omega]
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      have h := choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)
      rwa [show 2 * m + 1 - (m + 1) = m from by omega] at h
    have hpas : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
      rw [Nat.choose_succ_succ, hsym, ← Nat.two_mul]
    have hev := central_choose_even_sq (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 2 from by omega, hpas] at hev
    have hrewrite : (2 * m + 2 + 1) * (2 * Nat.choose (2 * m + 1) m) ^ 2 =
        4 * ((2 * m + 3) * (Nat.choose (2 * m + 1) m) ^ 2) := by
      rw [Nat.mul_pow, Nat.mul_left_comm (2 * m + 2 + 1) (2 ^ 2)]
    have hpow : 4 ^ (2 * m + 2) = 4 * 4 ^ (2 * m + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hrewrite, hpow] at hev
    have h3 := Nat.le_of_mul_le_mul_left hev (Nat.zero_lt_succ 3)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by clear * -; omega : 2 * m + 1 + 1 ≤ 2 * m + 3)) h3

private theorem nat_sq_le_iff {a b : Nat} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  have hba : b < a := Nat.lt_of_not_ge hlt
  have hsq : b ^ 2 < a ^ 2 := by
    simp only [Nat.pow_two]
    calc
      b * b ≤ b * a := Nat.mul_le_mul_left b (Nat.le_of_lt hba)
      _ < a * a := Nat.mul_lt_mul_of_pos_right hba (Nat.zero_lt_of_lt hba)
  clear * - h hsq; omega

/-- Whenever `16 * (D + 1) ^ 2 ≤ n + 1`, the monomial count satisfies `4 * sumChoose n (D + n / 2) ≤ 3 * 2 ^ n`. -/
theorem four_mul_sumChoose_le (n D : Nat) (hD : 16 * (D + 1) ^ 2 ≤ n + 1) :
    4 * sumChoose n (D + n / 2) ≤ 3 * 2 ^ n := by
  have h1 := sumChoose_middle_add_le n D
  have h2 := sumChoose_two_mul_middle_le n
  have h3 : 2 * sumChoose n (D + n / 2) ≤ 2 ^ n + (2 * D + 1) * Nat.choose n (n / 2) := by
    rw [Nat.add_comm D (n / 2), Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 D]
    clear * - h1 h2; omega
  have h4 : 4 * (2 * D + 1) ^ 2 ≤ 16 * (D + 1) ^ 2 := by
    have hsq := Nat.pow_le_pow_left (by clear * -; omega : 2 * D + 1 ≤ 2 * (D + 1)) 2
    calc
      4 * (2 * D + 1) ^ 2 ≤ 4 * (2 * (D + 1)) ^ 2 := Nat.mul_le_mul_left 4 hsq
      _ = 16 * (D + 1) ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have hsq_bd : (2 * (2 * D + 1) * Nat.choose n (n / 2)) ^ 2 ≤ (2 ^ n) ^ 2 := by
    calc
      (2 * (2 * D + 1) * Nat.choose n (n / 2)) ^ 2
          = (4 * (2 * D + 1) ^ 2) * (Nat.choose n (n / 2)) ^ 2 := by
              rw [Nat.mul_pow, Nat.mul_pow, show (2 : Nat) ^ 2 = 4 from rfl]
      _ ≤ (16 * (D + 1) ^ 2) * (Nat.choose n (n / 2)) ^ 2 := Nat.mul_le_mul_right _ h4
      _ ≤ (n + 1) * (Nat.choose n (n / 2)) ^ 2 := Nat.mul_le_mul_right _ hD
      _ ≤ 4 ^ n := central_choose_sq_bound n
      _ = (2 ^ n) ^ 2 := by
            rw [← Nat.pow_mul, Nat.mul_comm n 2, Nat.pow_mul, show 2 ^ 2 = 4 from rfl]
  have hlin_bd : 2 * ((2 * D + 1) * Nat.choose n (n / 2)) ≤ 2 ^ n := by
    rw [← Nat.mul_assoc]
    exact nat_sq_le_iff hsq_bd
  clear * - h3 hlin_bd; omega

private def intSum {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc a => acc + f a) 0

private theorem intSum_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc a => acc + f a) init = init + intSum l f := by
  induction l generalizing init with
  | nil => exact (Int.add_zero init).symm
  | cons a l ih =>
      simp only [intSum, List.foldl_cons, Int.zero_add] at ih ⊢
      rw [ih (init + f a), ih (f a), Int.add_assoc]

@[simp] private theorem intSum_nil {α : Type} (f : α → Int) : intSum [] f = 0 := rfl

@[simp] private theorem intSum_cons {α : Type} (a : α) (l : List α) (f : α → Int) :
    intSum (a :: l) f = f a + intSum l f := by
  simp only [intSum, List.foldl_cons, Int.zero_add]
  exact intSum_shift l f (f a)

private theorem intSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    intSum (l.map g) f = intSum l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, intSum_cons, ih]

private theorem intSum_add {α : Type} (l : List α) (f g : α → Int) :
    intSum l (fun a => f a + g a) = intSum l f + intSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [intSum_cons, ih]; omega

private theorem intSum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    c * intSum l f = intSum l (fun a => c * f a) := by
  induction l with
  | nil => simp only [intSum_nil, Int.mul_zero]
  | cons a l ih => simp only [intSum_cons, Int.mul_add, ih]

private theorem intSum_range_succ (n : Nat) (f : Nat → Int) :
    intSum (List.range (n + 1)) f = intSum (List.range n) f + f n := by
  unfold intSum
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem intSum_range_zero_add (n : Nat) (f : Nat → Int) :
    intSum (List.range (n + 1)) f = f 0 + intSum (List.range n) (fun k => f (k + 1)) := by
  rw [List.range_succ_eq_map, intSum_cons, intSum_map]

private theorem int_sq_step (a : Int) :
    (a - 1) * (a - 1) + (a + 1) * (a + 1) = 2 * (a * a) + 2 := by
  have h1 : (a - 1) * (a - 1) = a * a - a - a + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have h2 : (a + 1) * (a + 1) = a * a + a + a + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  omega

private theorem natSum_range_choose (n : Nat) :
    natSum (List.range (n + 1)) (Nat.choose n) = 2 ^ n := by
  change sumChoose n n = 2 ^ n
  exact sumChoose_self n

private theorem intSum_range_choose (n : Nat) :
    intSum (List.range (n + 1)) (fun k => (Nat.choose n k : Int)) = ((2 ^ n : Nat) : Int) := by
  suffices h : ∀ l : List Nat,
      intSum l (fun k => (Nat.choose n k : Int)) = (natSum l (Nat.choose n) : Int) by
    rw [h, natSum_range_choose]
  intro l; induction l with
  | nil => rfl
  | cons k ks ih => simp only [intSum_cons, natSum_cons, Int.natCast_add, ih]

/-- Exact binomial second-moment identity (`∑_{k=0}^n (2k - n)^2 C(n, k) = n · 2^n`). -/
theorem binomial_second_moment_identity (n : Nat) :
    intSum (List.range (n + 1))
      (fun k => ((2 * (k : Int) - n) * (2 * (k : Int) - n)) * (Nat.choose n k : Int)) =
      (n : Int) * ((2 ^ n : Nat) : Int) := by
  let w : Nat → Nat → Int := fun m k => (2 * (k : Int) - m) * (2 * (k : Int) - m)
  change intSum (List.range (n + 1)) (fun k => w n k * (Nat.choose n k : Int)) = _
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [intSum_range_zero_add]
      have hpas : intSum (List.range (n + 1)) (fun j => w (n + 1) (j + 1) * (Nat.choose (n + 1) (j + 1) : Int)) =
          intSum (List.range (n + 1)) (fun j => w (n + 1) (j + 1) * (Nat.choose n j : Int)) +
          intSum (List.range (n + 1)) (fun j => w (n + 1) (j + 1) * (Nat.choose n (j + 1) : Int)) := by
        rw [← intSum_add]
        congr 1; funext j
        rw [Nat.choose_succ_succ, Int.natCast_add, Int.mul_add, Int.add_comm]
      have htail : intSum (List.range (n + 1)) (fun j => w (n + 1) (j + 1) * (Nat.choose n (j + 1) : Int)) =
          intSum (List.range n) (fun j => w (n + 1) (j + 1) * (Nat.choose n (j + 1) : Int)) := by
        rw [intSum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
          Int.natCast_zero, Int.mul_zero, Int.add_zero]
      have hcombine : w (n + 1) 0 * (Nat.choose n 0 : Int) +
          intSum (List.range n) (fun j => w (n + 1) (j + 1) * (Nat.choose n (j + 1) : Int)) =
          intSum (List.range (n + 1)) (fun j => w (n + 1) j * (Nat.choose n j : Int)) := by
        rw [← intSum_range_zero_add n (fun j => w (n + 1) j * (Nat.choose n j : Int))]
      have hstep_pt : ∀ j : Nat,
          w (n + 1) j * (Nat.choose n j : Int) + w (n + 1) (j + 1) * (Nat.choose n j : Int) =
            2 * (w n j * (Nat.choose n j : Int)) + 2 * (Nat.choose n j : Int) := by
        intro j
        have ha : w (n + 1) j = ((2 * (j : Int) - n) - 1) * ((2 * (j : Int) - n) - 1) := by
          dsimp only [w]; congr 1 <;> omega
        have hb : w (n + 1) (j + 1) = ((2 * (j : Int) - n) + 1) * ((2 * (j : Int) - n) + 1) := by
          dsimp only [w]; congr 1 <;> omega
        rw [← Int.add_mul, ha, hb, int_sq_step (2 * (j : Int) - n), Int.add_mul]
        dsimp only [w]
        rw [Int.mul_assoc 2]
      calc
        w (n + 1) 0 * (Nat.choose (n + 1) 0 : Int) +
            intSum (List.range (n + 1)) (fun j => w (n + 1) (j + 1) * (Nat.choose (n + 1) (j + 1) : Int))
            = intSum (List.range (n + 1)) (fun j => w (n + 1) j * (Nat.choose n j : Int)) +
                intSum (List.range (n + 1)) (fun j => w (n + 1) (j + 1) * (Nat.choose n j : Int)) := by
                  rw [Nat.choose_zero_right] at hcombine
                  rw [Nat.choose_zero_right, hpas, htail,
                    Int.add_comm (intSum (List.range (n + 1)) _), ← Int.add_assoc,
                    hcombine, Int.add_comm]
        _ = intSum (List.range (n + 1))
              (fun j => 2 * (w n j * (Nat.choose n j : Int)) + 2 * (Nat.choose n j : Int)) := by
              rw [← intSum_add]
              congr 1; funext j; exact hstep_pt j
        _ = 2 * intSum (List.range (n + 1)) (fun j => w n j * (Nat.choose n j : Int)) +
              2 * intSum (List.range (n + 1)) (fun j => (Nat.choose n j : Int)) := by
              rw [intSum_add, intSum_mul_left, intSum_mul_left]
        _ = 2 * ((n : Int) * ((2 ^ n : Nat) : Int)) + 2 * ((2 ^ n : Nat) : Int) := by
              rw [ih, intSum_range_choose]
        _ = ((n + 1 : Nat) : Int) * ((2 ^ (n + 1) : Nat) : Int) := by
              rw [Nat.pow_succ, Int.natCast_mul, Int.natCast_add]
              change 2 * ((n : Int) * ((2 ^ n : Nat) : Int)) + 2 * ((2 ^ n : Nat) : Int) =
                ((n : Int) + 1) * (((2 ^ n : Nat) : Int) * 2)
              rw [Int.add_mul, Int.one_mul, Int.mul_comm ((2 ^ n : Nat) : Int) 2,
                Int.mul_left_comm (n : Int) 2 _]

private theorem nat_abs_diff_sq_as_int (a b : Nat) :
    (((if a ≤ b then b - a else a - b) ^ 2 : Nat) : Int) =
      ((a : Int) - b) * ((a : Int) - b) := by
  have hsq : ∀ x y : Int, (x - y) * (x - y) = (y - x) * (y - x) := by
    intro x y
    rw [← Int.neg_sub y x, Int.neg_mul_neg]
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte, Nat.pow_two, Int.natCast_mul, Int.ofNat_sub h]
    exact hsq (b : Int) (a : Int)
  · have hlt : b ≤ a := by omega
    simp only [h, ↓reduceIte, Nat.pow_two, Int.natCast_mul, Int.ofNat_sub hlt]

/-- Chebyshev / second-moment tail bound: for `2 * D ≤ n`, `(n - 2 * D) ^ 2 * sumChoose n D ≤ n * 2 ^ n`. -/
theorem sumChoose_second_moment_tail (n D : Nat) (hD : 2 * D ≤ n) :
    (n - 2 * D) ^ 2 * sumChoose n D ≤ n * 2 ^ n := by
  let diffSq : Nat → Nat := fun k => (if 2 * k ≤ n then n - 2 * k else 2 * k - n) ^ 2
  have hbound : natSum (List.range (D + 1)) (fun k => (n - 2 * D) ^ 2 * Nat.choose n k) ≤
      natSum (List.range (n + 1)) (fun k => diffSq k * Nat.choose n k) := by
    have h1 : natSum (List.range (D + 1)) (fun k => (n - 2 * D) ^ 2 * Nat.choose n k) ≤
        natSum (List.range (D + 1)) (fun k => diffSq k * Nat.choose n k) := by
      apply natSum_le_natSum
      intro k hk
      have hk_le : k ≤ D := by have := List.mem_range.mp hk; omega
      apply Nat.mul_le_mul_right
      dsimp only [diffSq]
      have hle2 : 2 * k ≤ n := by omega
      simp only [hle2, ↓reduceIte]
      have hlin : n - 2 * D ≤ n - 2 * k := by omega
      simp only [Nat.pow_two]; exact Nat.mul_le_mul hlin hlin
    have h2 : natSum (List.range (D + 1)) (fun k => diffSq k * Nat.choose n k) ≤
        natSum (List.range (n + 1)) (fun k => diffSq k * Nat.choose n k) := by
      have hsplit : List.range (n + 1) = List.range (D + 1) ++
          (List.range (n - D)).map (fun j => D + 1 + j) := by
        rw [show n + 1 = (D + 1) + (n - D) from by omega, List.range_add]
      have happ : ∀ l1 l2 : List Nat, ∀ f : Nat → Nat, natSum (l1 ++ l2) f = natSum l1 f + natSum l2 f := by
        intro l1 l2 f
        induction l1 with
        | nil => simp only [List.nil_append, natSum_nil, Nat.zero_add]
        | cons a l ih => simp only [List.cons_append, natSum_cons, ih, Nat.add_assoc]
      rw [hsplit, happ]
      omega
    exact Nat.le_trans h1 h2
  have heq_int : (natSum (List.range (n + 1)) (fun k => diffSq k * Nat.choose n k) : Int) =
      intSum (List.range (n + 1))
        (fun k => ((2 * (k : Int) - n) * (2 * (k : Int) - n)) * (Nat.choose n k : Int)) := by
    suffices h : ∀ l : List Nat, (natSum l (fun k => diffSq k * Nat.choose n k) : Int) =
        intSum l (fun k => ((2 * (k : Int) - n) * (2 * (k : Int) - n)) * (Nat.choose n k : Int)) by
      exact h _
    intro l; induction l with
    | nil => rfl
    | cons k ks ih =>
        simp only [natSum_cons, intSum_cons, Int.natCast_add, ih, Int.natCast_mul]
        congr 1
        dsimp only [diffSq]
        rw [nat_abs_diff_sq_as_int (2 * k) n]
        simp only [Int.natCast_mul]
        rfl
  have hid := binomial_second_moment_identity n
  rw [← heq_int] at hid
  have hnat : natSum (List.range (n + 1)) (fun k => diffSq k * Nat.choose n k) = n * 2 ^ n := by
    have : ((natSum (List.range (n + 1)) (fun k => diffSq k * Nat.choose n k) : Nat) : Int) =
        ((n * 2 ^ n : Nat) : Int) := by
      rw [hid, Int.natCast_mul]
    exact Int.ofNat.inj this
  rw [← natSum_mul_left] at hbound
  change (n - 2 * D) ^ 2 * sumChoose n D ≤ _ at hbound
  exact Nat.le_trans hbound (Nat.le_of_eq hnat)

/-- For all `n ≥ 32`, `sumChoose n (n / 4) ≤ 2 ^ (n - 3)`. -/
theorem sumChoose_quarter_le (n : Nat) (hn : 32 ≤ n) :
    sumChoose n (n / 4) ≤ 2 ^ (n - 3) := by
  have htail := sumChoose_second_moment_tail n (n / 4) (by clear * -; omega)
  have hmin : (n + 1) / 2 ≤ n - 2 * (n / 4) := by clear * -; omega
  have hm16 : 16 ≤ (n + 1) / 2 := by clear * - hn; omega
  have hn2m : n ≤ 2 * ((n + 1) / 2) := by clear * -; omega
  have h8 : 8 * n ≤ ((n + 1) / 2) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul_left 8 hn2m)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hm16)
  have hsq : 8 * n ≤ (n - 2 * (n / 4)) ^ 2 := by
    have hpow : ((n + 1) / 2) ^ 2 ≤ (n - 2 * (n / 4)) ^ 2 := by
      simp only [Nat.pow_two]; exact Nat.mul_le_mul hmin hmin
    exact Nat.le_trans h8 hpow
  have h8direct : n * (8 * sumChoose n (n / 4)) ≤ n * 2 ^ n := by
    calc
      n * (8 * sumChoose n (n / 4)) = (8 * n) * sumChoose n (n / 4) := by
            rw [← Nat.mul_assoc, Nat.mul_comm n 8]
      _ ≤ (n - 2 * (n / 4)) ^ 2 * sumChoose n (n / 4) := Nat.mul_le_mul_right _ hsq
      _ ≤ n * 2 ^ n := htail
  have hle8 : 8 * sumChoose n (n / 4) ≤ 2 ^ n :=
    Nat.le_of_mul_le_mul_left h8direct (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 31) hn)
  have hpow : 2 ^ n = 8 * 2 ^ (n - 3) := by
    rw [congrArg (2 ^ ·) (Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_left 3 29) hn)).symm, Nat.pow_add]
  rw [hpow] at hle8
  exact Nat.le_of_mul_le_mul_left hle8 (Nat.zero_lt_succ 7)

/-- Elementary polynomial upper bound `sumChoose N e ≤ (N + 1) ^ e`. -/
theorem sumChoose_le_pow (N e : Nat) :
    sumChoose N e ≤ (N + 1) ^ e := by
  have hchoose_pow : ∀ k : Nat, Nat.choose N k ≤ N ^ k := by
    intro k
    induction k with
    | zero => simp only [Nat.choose_zero_right, Nat.pow_zero, Nat.le_refl]
    | succ k ih =>
        have hmul : (k + 1) * Nat.choose N (k + 1) ≤ (k + 1) * (N * Nat.choose N k) := by
          rw [choose_mul_succ]
          calc
            (N - k) * Nat.choose N k ≤ N * Nat.choose N k := Nat.mul_le_mul_right _ (Nat.sub_le N k)
            _ ≤ (k + 1) * (N * Nat.choose N k) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
        have hstep := Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
        calc
          Nat.choose N (k + 1) ≤ N * Nat.choose N k := hstep
          _ ≤ N * N ^ k := Nat.mul_le_mul_left N ih
          _ = N ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  induction e with
  | zero =>
      rw [sumChoose, List.range_one, List.foldl_cons, List.foldl_nil, Nat.zero_add,
        Nat.choose_zero_right]
      exact Nat.le_refl 1
  | succ e ih =>
      rw [sumChoose_succ, Nat.pow_succ]
      have hnp : N ^ e ≤ (N + 1) ^ e := Nat.pow_le_pow_left (Nat.le_succ N) e
      have hc : Nat.choose N (e + 1) ≤ N * (N + 1) ^ e := by
        calc
          Nat.choose N (e + 1) ≤ N ^ (e + 1) := hchoose_pow (e + 1)
          _ = N * N ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ N * (N + 1) ^ e := Nat.mul_le_mul_left N hnp
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ((N + 1) ^ e) N]
      omega

/-- Finite-size Razborov–Smolensky lower bound: for any well-formed `n`-variable `AC0Circuit`
computing `parityWord` and any `ℓ ≥ 1` with `16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1`, we have
`3 ^ ℓ ≤ 4 * C.gates.length`. -/
theorem parity_ac0_lower_bound (n ℓ : Nat) (hℓ : 1 ≤ ℓ) (C : AC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hcomp : ∀ x ∈ wordsOfLen n, C.eval x = parityWord x)
    (hdeg : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1) :
    3 ^ ℓ ≤ 4 * C.gates.length := by
  obtain ⟨P, hP_wf, hP_deg, hP_err⟩ := ac0_coin_counting_approx n ℓ hℓ C hwf hvc
  let disagree := (wordsOfLen n).filter (fun x => decide (evalPoly P x ≠ boolToSignF3 (C.eval x)))
  let agree := (wordsOfLen n).filter (fun x => decide (evalPoly P x = boolToSignF3 (C.eval x)))
  have hpart : agree.length + disagree.length = 2 ^ n := by
    have hne : (fun x => decide (evalPoly P x ≠ boolToSignF3 (C.eval x))) =
        fun x => !decide (evalPoly P x = boolToSignF3 (C.eval x)) := by
      funext x; simp only [ne_eq, decide_not]
    dsimp only [agree, disagree]; rw [hne, filter_true_add_false_length, wordsOfLen_length]
  have hdim : agree.length ≤ sumChoose n ((2 * ℓ) ^ C.depth + n / 2) := by
    rw [← monomialsUpTo_length]
    apply smolensky_dimension_bound P hP_wf hP_deg agree ((wordsOfLen_nodup n).filter _)
    · intro x hx
      exact (mem_wordsOfLen_iff n x).mp (List.mem_filter.mp hx).1
    · intro x hx
      rcases List.mem_filter.mp hx with ⟨hx_mem, hx_ag⟩
      rw [decide_eq_true_eq.mp hx_ag, hcomp x hx_mem]
  have hsum : 4 * sumChoose n ((2 * ℓ) ^ C.depth + n / 2) ≤ 3 * 2 ^ n :=
    four_mul_sumChoose_le n ((2 * ℓ) ^ C.depth) hdeg
  have hdis : 2 ^ n ≤ 4 * disagree.length := by omega
  have hmul : 3 ^ ℓ * 2 ^ n ≤ 2 ^ n * (4 * C.gates.length) := by
    calc
      3 ^ ℓ * 2 ^ n ≤ 3 ^ ℓ * (4 * disagree.length) := Nat.mul_le_mul_left _ hdis
      _ = 4 * (3 ^ ℓ * disagree.length) := by rw [Nat.mul_left_comm (3 ^ ℓ) 4]
      _ ≤ 4 * (2 ^ n * C.gates.length) := Nat.mul_le_mul_left 4 hP_err
      _ = 2 ^ n * (4 * C.gates.length) := by rw [Nat.mul_left_comm 4 (2 ^ n)]
  exact Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm (3 ^ ℓ)] at hmul; exact hmul) (Nat.pow_pos Nat.zero_lt_two)

/-- Explicit size-vs-depth trade-off for `PARITY`: for every depth `d` and `ℓ ≥ 1`, there exists
`n` (`= 16 * ((2 * ℓ) ^ d + 1) ^ 2`) at which no well-formed `AC0Circuit` of depth `≤ d` and
size `< 3 ^ ℓ / 4` computes `parityWord` on all `n`-bit words. -/
theorem parity_ac0_exponential_lower_bound (d ℓ : Nat) (hℓ : 1 ≤ ℓ) :
    ∃ n : Nat, ∀ C : AC0Circuit, C.WellFormed → C.varCount = n → C.depth ≤ d →
      4 * C.gates.length < 3 ^ ℓ → ¬ (∀ x ∈ wordsOfLen n, C.eval x = parityWord x) := by
  refine ⟨16 * ((2 * ℓ) ^ d + 1) ^ 2, ?_⟩
  intro C hwf hvc hd hsz hcomp
  have hpow : (2 * ℓ) ^ C.depth ≤ (2 * ℓ) ^ d := Nat.pow_le_pow_right (by omega) hd
  have hdeg : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ 16 * ((2 * ℓ) ^ d + 1) ^ 2 + 1 := by
    have h1 : (2 * ℓ) ^ C.depth + 1 ≤ (2 * ℓ) ^ d + 1 := by omega
    have h2 : ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ ((2 * ℓ) ^ d + 1) ^ 2 := by
      simp only [Nat.pow_two]; exact Nat.mul_le_mul h1 h1
    omega
  have hlb := parity_ac0_lower_bound (16 * ((2 * ℓ) ^ d + 1) ^ 2) ℓ hℓ C hwf hvc hcomp hdeg
  omega

private theorem lin_le_two_pow (t : Nat) (ht : 4 ≤ t) : 3 * t ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
      rcases (by omega : t = 3 ∨ 4 ≤ t) with rfl | hge
      · decide
      · have := ih hge
        rw [Nat.pow_succ]
        omega

private theorem poly_le_two_pow (k : Nat) :
    ∃ T : Nat, ∀ ℓ : Nat, T ≤ ℓ → (ℓ + 1) ^ k ≤ 2 ^ ℓ := by
  induction k with
  | zero => exact ⟨0, fun _ _ => Nat.pow_pos Nat.zero_lt_two⟩
  | succ k ih =>
      obtain ⟨T0, hT0⟩ := ih
      refine ⟨2 * max T0 (3 * k + 4), ?_⟩
      intro ℓ hℓ
      let q := ℓ / 2
      have hq_ge_T0 : T0 ≤ q := by clear * - hℓ; omega
      have hq_ge_k : 3 * k + 4 ≤ q := by clear * - hℓ; omega
      have hih := hT0 q hq_ge_T0
      have hlin : (2 * q + 2) * 2 ^ k ≤ 2 ^ q := by
        let u := q - k
        have hu1 : 4 ≤ u := by clear * - hq_ge_k; omega
        have h3u := lin_le_two_pow u hu1
        have h2q : 2 * q + 2 ≤ 3 * u := by clear * - hq_ge_k; omega
        calc
          (2 * q + 2) * 2 ^ k ≤ (3 * u) * 2 ^ k := Nat.mul_le_mul_right _ h2q
          _ ≤ 2 ^ u * 2 ^ k := Nat.mul_le_mul_right _ h3u
          _ = 2 ^ q := by rw [← Nat.pow_add, show u + k = q from by clear * - hq_ge_k; omega]
      have hℓ1 : ℓ + 1 ≤ 2 * q + 2 := by clear * -; omega
      have h2ℓ : 2 ^ q * 2 ^ q ≤ 2 ^ ℓ := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right Nat.zero_lt_two (by clear * -; omega)
      calc
        (ℓ + 1) ^ (k + 1) = (ℓ + 1) * (ℓ + 1) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (2 * q + 2) * (2 * (q + 1)) ^ k :=
              Nat.mul_le_mul hℓ1 (Nat.pow_le_pow_left (by clear * -; omega : ℓ + 1 ≤ 2 * (q + 1)) k)
        _ = ((2 * q + 2) * 2 ^ k) * (q + 1) ^ k := by
              rw [Nat.mul_pow, ← Nat.mul_assoc]
        _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul hlin hih
        _ ≤ 2 ^ ℓ := h2ℓ

private theorem three_pow_gt_poly (A k : Nat) :
    ∃ ℓ : Nat, 1 ≤ ℓ ∧ A * (ℓ + 1) ^ k < 3 ^ ℓ := by
  obtain ⟨T, hT⟩ := poly_le_two_pow (k + 1)
  let ℓ := max T (A + 1)
  refine ⟨ℓ, Nat.le_trans (Nat.le_add_left 1 A) (Nat.le_max_right _ _), ?_⟩
  have h1 : A < ℓ + 1 := by clear * -; omega
  have h2 : A * (ℓ + 1) ^ k < (ℓ + 1) ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm A]
    exact Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (Nat.succ_pos ℓ))
  have h3 := hT ℓ (Nat.le_max_left _ _)
  have h4 : 2 ^ ℓ ≤ 3 ^ ℓ := Nat.pow_le_pow_left (Nat.le_succ 2) ℓ
  clear * - h2 h3 h4; omega

/-- Unconditional `PARITY ∉ AC⁰[3]` (and hence `PARITY ∉ AC⁰`): no family of well-formed
`AC0Circuit`s of constant depth `≤ d` and polynomial gate count `≤ A * (n + 2) ^ k` computes
`parityWord` on all input lengths `n`. -/
theorem parity_not_in_AC0 (d A k : Nat) (C : Nat → AC0Circuit)
    (hwf : ∀ n, (C n).WellFormed)
    (hvc : ∀ n, (C n).varCount = n)
    (hdepth : ∀ n, (C n).depth ≤ d)
    (hsize : ∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) :
    ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x) := by
  intro hcomp
  let coeff := 4 * A * (64 * 4 ^ d + 2) ^ k
  obtain ⟨ℓ, hℓ, hlt⟩ := three_pow_gt_poly coeff (2 * d * k)
  let n := 16 * ((2 * ℓ) ^ d + 1) ^ 2
  have hn_bound : n + 2 ≤ (64 * 4 ^ d + 2) * (ℓ + 1) ^ (2 * d) := by
    have hbase : (2 * ℓ) ^ d + 1 ≤ (2 ^ d + 1) * (ℓ + 1) ^ d := by
      have h1 : (2 * ℓ) ^ d ≤ 2 ^ d * (ℓ + 1) ^ d :=
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.le_succ ℓ)) d).trans_eq (Nat.mul_pow 2 (ℓ + 1) d)
      have h2 : 1 ≤ (ℓ + 1) ^ d := Nat.pow_pos (Nat.succ_pos ℓ)
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add h1 h2
    have hsq : ((2 * ℓ) ^ d + 1) ^ 2 ≤ (2 ^ d + 1) ^ 2 * (ℓ + 1) ^ (2 * d) :=
      (Nat.pow_le_pow_left hbase 2).trans (by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d 2])
    have hlin : 2 ^ d + 1 ≤ 2 ^ (d + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add_left Nat.one_le_two_pow _
    have hc : (2 ^ d + 1) ^ 2 ≤ 4 * 4 ^ d := by
      have h2 := Nat.pow_le_pow_left hlin 2
      have h4 : (2 ^ (d + 1)) ^ 2 = 4 * 4 ^ d := by
        rw [← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.add_comm (d * 2) 2, Nat.mul_comm d 2,
          Nat.pow_add, Nat.pow_mul, show 2 ^ 2 = 4 from rfl]
      exact h4 ▸ h2
    have hone : 1 ≤ (ℓ + 1) ^ (2 * d) := Nat.pow_pos (Nat.succ_pos ℓ)
    calc
      n + 2 = 16 * ((2 * ℓ) ^ d + 1) ^ 2 + 2 := rfl
      _ ≤ 16 * ((2 ^ d + 1) ^ 2 * (ℓ + 1) ^ (2 * d)) + 2 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 16 hsq) 2
      _ ≤ 16 * ((4 * 4 ^ d) * (ℓ + 1) ^ (2 * d)) + 2 * (ℓ + 1) ^ (2 * d) :=
            Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right ((ℓ + 1) ^ (2 * d)) hc))
              (Nat.mul_le_mul_left 2 hone)
      _ = (64 * 4 ^ d + 2) * (ℓ + 1) ^ (2 * d) := by
            rw [← Nat.mul_assoc 16 (4 * 4 ^ d), ← Nat.mul_assoc 16 4,
              show 16 * 4 = 64 from rfl, ← Nat.add_mul]
  have hpowk : (n + 2) ^ k ≤ (64 * 4 ^ d + 2) ^ k * (ℓ + 1) ^ (2 * d * k) :=
    (Nat.pow_le_pow_left hn_bound k).trans (by rw [Nat.mul_pow, ← Nat.pow_mul])
  have hsz_lt : 4 * (C n).gates.length < 3 ^ ℓ := by
    have h4 : 4 * (C n).gates.length ≤ 4 * (A * (n + 2) ^ k) := Nat.mul_le_mul_left 4 (hsize n)
    have hcoeff : 4 * (A * (n + 2) ^ k) ≤ coeff * (ℓ + 1) ^ (2 * d * k) := by
      dsimp only [coeff]
      exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left A hpowk)).trans_eq
        (by rw [← Nat.mul_assoc 4 A, ← Nat.mul_assoc])
    exact Nat.lt_of_le_of_lt (Nat.le_trans h4 hcoeff) hlt
  have hdeg : 16 * ((2 * ℓ) ^ (C n).depth + 1) ^ 2 ≤ n + 1 := by
    have hp : (2 * ℓ) ^ (C n).depth ≤ (2 * ℓ) ^ d :=
      Nat.pow_le_pow_right (Nat.mul_pos Nat.zero_lt_two hℓ) (hdepth n)
    have h1 : (2 * ℓ) ^ (C n).depth + 1 ≤ (2 * ℓ) ^ d + 1 := Nat.add_le_add_right hp 1
    have h2 : ((2 * ℓ) ^ (C n).depth + 1) ^ 2 ≤ ((2 * ℓ) ^ d + 1) ^ 2 := by
      simp only [Nat.pow_two]; exact Nat.mul_le_mul h1 h1
    exact (Nat.mul_le_mul_left 16 h2).trans (Nat.le_succ n)
  exact Nat.not_le_of_gt hsz_lt (parity_ac0_lower_bound n ℓ hℓ (C n) (hwf n) (hvc n) (hcomp n) hdeg)

/-! ## Section 7: Formal Razborov–Rudich Natural-Proofs Audit -/

private theorem list_map_eq_forall_mem {α β : Type} {f g : α → β} :
    ∀ {xs : List α}, xs.map f = xs.map g → ∀ x ∈ xs, f x = g x
  | [], _, _, hx => by cases hx
  | a :: xs, h, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h.1
      · exact list_map_eq_forall_mem h.2 x hmem

/-- Full `2 ^ n`-bit truth table of an `AC0Circuit`. -/
def ac0Table (n : Nat) (C : AC0Circuit) : Word :=
  (wordsOfLen n).map C.eval

/-- `ac0Table n C` has length `2 ^ n`. -/
theorem ac0Table_length (n : Nat) (C : AC0Circuit) :
    (ac0Table n C).length = 2 ^ n := by
  rw [ac0Table, List.length_map, wordsOfLen_length]

/-- Looking up `x ∈ wordsOfLen n` in `ac0Table n C` returns `C.eval x`. -/
theorem evalTable_ac0Table {n : Nat} {C : AC0Circuit} {x : Word} (hx : x ∈ wordsOfLen n) :
    evalTable n (ac0Table n C) x = C.eval x := by
  have hmap := map_evalTable_eq_of_length (n := n) (T := ac0Table n C) (ac0Table_length n C)
  exact list_map_eq_forall_mem hmap x hx

/-- Full `2 ^ n`-bit truth table of `parityWord`. -/
def parityTable (n : Nat) : Word :=
  (wordsOfLen n).map parityWord

/-- `parityTable n` has length `2 ^ n`. -/
theorem parityTable_length (n : Nat) : (parityTable n).length = 2 ^ n := by
  rw [parityTable, List.length_map, wordsOfLen_length]

/-- Looking up `x ∈ wordsOfLen n` in `parityTable n` returns `parityWord x`. -/
theorem evalTable_parityTable {n : Nat} {x : Word} (hx : x ∈ wordsOfLen n) :
    evalTable n (parityTable n) x = parityWord x := by
  have hmap := map_evalTable_eq_of_length (n := n) (T := parityTable n) (parityTable_length n)
  exact list_map_eq_forall_mem hmap x hx

/-- Extensionality for `2 ^ n`-bit truth tables: agreement of `evalTable n` on all `x ∈ wordsOfLen n` implies equality. -/
theorem allTruthTables_eq_of_evalTable {n : Nat} {T₁ T₂ : Word}
    (h1 : T₁.length = 2 ^ n) (h2 : T₂.length = 2 ^ n)
    (heq : ∀ x ∈ wordsOfLen n, evalTable n T₁ x = evalTable n T₂ x) : T₁ = T₂ := by
  rw [← map_evalTable_eq_of_length h1, ← map_evalTable_eq_of_length h2]
  exact List.map_congr_left heq

/-- Canonical Boolean decoding of `{+1, -1, 0}`: `.negOne ↦ true`, others `↦ false`. -/
def f3SignToBool : F3 → Bool
  | .negOne => true
  | _ => false

/-- `f3SignToBool` is a left inverse to `boolToSignF3`. -/
@[simp] theorem f3SignToBool_boolToSignF3 (b : Bool) :
    f3SignToBool (boolToSignF3 b) = b := by
  cases b <;> rfl

private theorem decide_ne_bool_inj {a b₁ b₂ : Bool}
    (h : decide (a ≠ b₁) = decide (a ≠ b₂)) : b₁ = b₂ := by
  cases a <;> cases b₁ <;> cases b₂ <;> first | rfl | cases h

private theorem count_true_map_eq_filter_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.map p).count true = (xs.filter p).length
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.filter_cons]
      cases hx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte, count_true_cons]
        rw [count_true_map_eq_filter_length p xs]; omega
      · simp only [↓reduceIte, List.length_cons, count_true_cons]
        rw [count_true_map_eq_filter_length p xs]

private def listProd {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun a => ys.map (a, ·))

private theorem listProd_length {α β : Type} (xs : List α) (ys : List β) :
    (listProd xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons a xs ih =>
      simp only [listProd, List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
      rw [← listProd, ih, Nat.add_comm]

private def coeffsToPoly (n D : Nat) (cs : List F3) : F3Poly :=
  ((monomialsUpTo n D).zip cs).map (fun pr => (pr.2, pr.1))

private theorem coeffsToPoly_wf (n D : Nat) (cs : List F3) : polyWf n (coeffsToPoly n D cs) := by
  intro t ht
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ht
  exact ((mem_monomialsUpTo_iff n D pr.1).mp (List.of_mem_zip hpr).1).1

private theorem coeffsToPoly_deg (n D : Nat) (cs : List F3) : polyDeg (coeffsToPoly n D cs) ≤ D := by
  apply polyDeg_le_iff.mpr
  intro t ht
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ht
  exact ((mem_monomialsUpTo_iff n D pr.1).mp (List.of_mem_zip hpr).1).2

private theorem evalPoly_coeffsToPoly (n D : Nat) (cs : List F3) (x : Word) :
    evalPoly (coeffsToPoly n D cs) x = evalCoeffs n D cs x := by
  unfold evalCoeffs coeffsToPoly
  suffices h : ∀ (l : List (Word × F3)) (init : F3),
      (l.map (fun pr => (pr.2, pr.1))).foldl (fun acc t => acc + t.1 * evalMask t.2 x) init =
        l.foldl (fun acc pr => acc + pr.2 * evalMask pr.1 x) init by
    exact h _ .zero
  intro l
  induction l with
  | nil => intro _; rfl
  | cons pr l ih => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih _

private theorem mem_listProd_iff {α β : Type} (xs : List α) (ys : List β) (p : α × β) :
    p ∈ listProd xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  simp only [listProd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, Prod.eta p⟩

private theorem any_eq_true_find? {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.any p = true → ∃ a ∈ xs, xs.find? p = some a ∧ p a = true
  | [], h => by cases h
  | x :: xs, h => by
      simp only [List.any_cons, List.find?] at h ⊢
      cases hx : p x
      · simp only [hx, Bool.false_or] at h
        obtain ⟨a, ha_mem, ha_find, ha_p⟩ := any_eq_true_find? p xs h
        exact ⟨a, List.mem_cons_of_mem x ha_mem, ha_find, ha_p⟩
      · exact ⟨x, List.mem_cons_self .., rfl, hx⟩

private theorem three_pow_le_four_pow (b : Nat) : 3 ^ b ≤ 2 ^ (2 * b) := by
  have h1 : 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (Nat.le_succ 3) b
  have h2 : 4 ^ b = 2 ^ (2 * b) := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul]
  exact h2 ▸ h1

/-! ### Discriminator 1: Exact `F3`-Span Discriminator (`failsLowDegreeSpanF3` & `failsLowDegreeSpan`) -/

/-- Truth-table discriminator in `F3^(2^n)`: returns `true` iff `v` (of length `2 ^ n`) is NOT in
the `F3`-subspace spanned by multilinear monomials of degree `≤ D`. -/
def failsLowDegreeSpanF3 (n D : Nat) (v : List F3) : Bool :=
  (v.length == 2 ^ n) &&
    !(wordsF3OfLen (sumChoose n D)).any (fun cs =>
      (wordsOfLen n).map (evalCoeffs n D cs) == v)

-- Elementary power-of-two arithmetic helpers used for density bounds.
private theorem two_mul_pow_sub_two {n : Nat} (hn : 2 ≤ n) : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
  rw [show n - 1 = (n - 2) + 1 from by omega, Nat.pow_succ, Nat.mul_comm]

private theorem two_pow_sub_one_ge_two {n : Nat} (hn : 2 ≤ n) : 2 ≤ 2 ^ (n - 1) :=
  show 2 ^ 1 ≤ 2 ^ (n - 1) from Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

private theorem two_pow_eq_two_mul_sub_one {n : Nat} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [congrArg (2 ^ ·) (Nat.sub_add_cancel hn).symm, Nat.pow_succ, Nat.mul_comm]

private theorem two_pow_eq_four_mul_sub_two {n : Nat} (hn : 2 ≤ n) : 2 ^ n = 4 * 2 ^ (n - 2) := by
  rw [congrArg (2 ^ ·) (Nat.add_sub_of_le hn).symm, Nat.pow_add]

/-- Density bound in `F3^(2^n)`: whenever `2 ≤ n` and `sumChoose n D ≤ 3 * 2 ^ (n - 2)`, at least a `2 / 3` fraction of all `3 ^ (2^n)` `F3`-valued truth tables satisfy `failsLowDegreeSpanF3 n D`. -/
theorem failsLowDegreeSpanF3_density (n D : Nat) (hn : 2 ≤ n)
    (hB : sumChoose n D ≤ 3 * 2 ^ (n - 2)) :
    2 * 3 ^ (2 ^ n) ≤ 3 * ((wordsF3OfLen (2 ^ n)).filter (failsLowDegreeSpanF3 n D)).length := by
  let V := wordsF3OfLen (2 ^ n)
  let p := failsLowDegreeSpanF3 n D
  have hpart := filter_true_add_false_length p V
  have hsub : (V.filter (fun v => !p v)).length ≤ 3 ^ sumChoose n D := by
    rw [← wordsF3OfLen_length (sumChoose n D)]
    apply list_length_le_of_inj_mem
      (fun v => ((wordsF3OfLen (sumChoose n D)).find? (fun cs =>
        (wordsOfLen n).map (evalCoeffs n D cs) == v)).getD [])
      ((wordsF3OfLen_nodup (2 ^ n)).filter _)
    · intro v hv
      rcases List.mem_filter.mp hv with ⟨hv_mem, hv_not⟩
      have hv_len : v.length = 2 ^ n := (mem_wordsF3OfLen_iff (2 ^ n) v).mp hv_mem
      simp only [p, failsLowDegreeSpanF3, beq_iff_eq.mpr hv_len, Bool.true_and, Bool.not_not] at hv_not
      obtain ⟨cs, hcs_mem, hcs_find, _⟩ := any_eq_true_find? _ _ hv_not
      rwa [hcs_find, Option.getD_some]
    · intro v₁ hv₁ v₂ hv₂ heq
      rcases List.mem_filter.mp hv₁ with ⟨hv1_mem, hv1_not⟩
      rcases List.mem_filter.mp hv₂ with ⟨hv2_mem, hv2_not⟩
      have hlen1 : v₁.length = 2 ^ n := (mem_wordsF3OfLen_iff (2 ^ n) v₁).mp hv1_mem
      have hlen2 : v₂.length = 2 ^ n := (mem_wordsF3OfLen_iff (2 ^ n) v₂).mp hv2_mem
      simp only [p, failsLowDegreeSpanF3, beq_iff_eq.mpr hlen1, Bool.true_and, Bool.not_not] at hv1_not
      simp only [p, failsLowDegreeSpanF3, beq_iff_eq.mpr hlen2, Bool.true_and, Bool.not_not] at hv2_not
      obtain ⟨cs₁, _, hfind1, hp1⟩ := any_eq_true_find? _ _ hv1_not
      obtain ⟨cs₂, _, hfind2, hp2⟩ := any_eq_true_find? _ _ hv2_not
      rw [hfind1, hfind2, Option.getD_some, Option.getD_some] at heq
      subst heq
      have he1 : (wordsOfLen n).map (evalCoeffs n D cs₁) = v₁ := beq_iff_eq.mp hp1
      have he2 : (wordsOfLen n).map (evalCoeffs n D cs₁) = v₂ := beq_iff_eq.mp hp2
      exact he1.symm.trans he2
  have hBle : sumChoose n D ≤ 2 ^ n - 1 := by
    have hpow := two_pow_eq_four_mul_sub_two hn
    have hpos : 1 ≤ 2 ^ (n - 2) := Nat.pow_pos Nat.zero_lt_two
    clear * - hB hpow hpos; omega
  have hpow_le : 3 ^ sumChoose n D ≤ 3 ^ (2 ^ n - 1) :=
    Nat.pow_le_pow_right (Nat.zero_lt_succ 2) hBle
  have hmul3 : 3 * 3 ^ (2 ^ n - 1) = 3 ^ (2 ^ n) := by
    have hpos : 1 ≤ 2 ^ n := Nat.pow_pos Nat.zero_lt_two
    rw [Nat.mul_comm 3, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  rw [wordsF3OfLen_length] at hpart
  have hfalse : 3 * (V.filter (fun v => !p v)).length ≤ 3 ^ (2 ^ n) := by
    calc
      3 * (V.filter (fun v => !p v)).length ≤ 3 * 3 ^ sumChoose n D := Nat.mul_le_mul_left 3 hsub
      _ ≤ 3 * 3 ^ (2 ^ n - 1) := Nat.mul_le_mul_left 3 hpow_le
      _ = 3 ^ (2 ^ n) := hmul3
  change (V.filter p).length + (V.filter (fun v => !p v)).length = 3 ^ (2 ^ n) at hpart
  change 2 * 3 ^ (2 ^ n) ≤ 3 * (V.filter p).length
  clear * - hpart hfalse; omega

/-- Exact Boolean-truth-table `F3`-span discriminator (`NaturalProofsBarrier.TruthTableProperty`):
accepts `n < n₀` (finite slice guard) or `2 ^ n`-bit truth tables `T` whose `{+1, -1}` vector
does not lie in the degree-`≤ D n` `F3`-monomial span. -/
def failsLowDegreeSpan (D : Nat → Nat) (n₀ : Nat) : TruthTableProperty :=
  fun n T =>
    if n < n₀ then true
    else (T.length == 2 ^ n) &&
      !(wordsF3OfLen (sumChoose n (D n))).any (fun cs =>
        (wordsOfLen n).all (fun x => evalCoeffs n (D n) cs x == boolToSignF3 (evalTable n T x)))

private theorem largeDensity_of_fail_bound (P : TruthTableProperty) (n : Nat) (_hn : 1 ≤ n)
    (hfail : ((allTruthTables n).filter (fun T => !P n T)).length ≤ 2 ^ (2 ^ n - 1)) :
    2 ^ (2 ^ n) ≤ 2 * uniformHits P n := by
  have hpart := filter_true_add_false_length (P n) (allTruthTables n)
  have hpos : 1 ≤ 2 ^ n := Nat.pow_pos Nat.zero_lt_two
  have hpow2 : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := two_pow_eq_two_mul_sub_one hpos
  rw [allTruthTables_length, hpow2] at hpart
  change uniformHits P n + ((allTruthTables n).filter (fun T => !P n T)).length = 2 * 2 ^ (2 ^ n - 1) at hpart
  omega

/-- Whenever `2 ≤ n₀` and `sumChoose n (D n) ≤ 2 ^ (n - 2)` for all `n ≥ n₀`, `failsLowDegreeSpan D n₀` has `LargeDensity` with inverse density `2`. -/
theorem failsLowDegreeSpan_largeDensity (D : Nat → Nat) (n₀ : Nat) (hn₀ : 2 ≤ n₀)
    (hB : ∀ n, n₀ ≤ n → sumChoose n (D n) ≤ 2 ^ (n - 2)) :
    LargeDensity (failsLowDegreeSpan D n₀) (fun _ => 2) := by
  intro n
  by_cases hlt : n < n₀
  · have hfilt : (allTruthTables n).filter (failsLowDegreeSpan D n₀ n) = allTruthTables n := by
      apply List.filter_eq_self.mpr; intro T _
      simp only [failsLowDegreeSpan, hlt, ↓reduceIte]
    unfold uniformHits; rw [hfilt, allTruthTables_length]; dsimp only; omega
  · have hn : n₀ ≤ n := by omega
    have h2 : 2 ≤ n := Nat.le_trans hn₀ hn
    let p := failsLowDegreeSpan D n₀ n
    have hsub : ((allTruthTables n).filter (fun T => !p T)).length ≤ 3 ^ sumChoose n (D n) := by
      rw [← wordsF3OfLen_length (sumChoose n (D n))]
      apply list_length_le_of_inj_mem
        (fun T => ((wordsF3OfLen (sumChoose n (D n))).find? (fun cs =>
          (wordsOfLen n).all (fun x => evalCoeffs n (D n) cs x == boolToSignF3 (evalTable n T x)))).getD [])
        ((allTruthTables_nodup n).filter _)
      · intro T hT
        rcases List.mem_filter.mp hT with ⟨hT_mem, hT_not⟩
        have hT_len : T.length = 2 ^ n := (mem_allTruthTables_iff n T).mp hT_mem
        simp only [p, failsLowDegreeSpan, hlt, ↓reduceIte, beq_iff_eq.mpr hT_len,
          Bool.true_and, Bool.not_not] at hT_not
        obtain ⟨cs, hcs_mem, hcs_find, _⟩ := any_eq_true_find? _ _ hT_not
        rwa [hcs_find, Option.getD_some]
      · intro T₁ hT₁ T₂ hT₂ heq
        rcases List.mem_filter.mp hT₁ with ⟨hT1_mem, hT1_not⟩
        rcases List.mem_filter.mp hT₂ with ⟨hT2_mem, hT2_not⟩
        have h1_len : T₁.length = 2 ^ n := (mem_allTruthTables_iff n T₁).mp hT1_mem
        have h2_len : T₂.length = 2 ^ n := (mem_allTruthTables_iff n T₂).mp hT2_mem
        simp only [p, failsLowDegreeSpan, hlt, ↓reduceIte, beq_iff_eq.mpr h1_len,
          Bool.true_and, Bool.not_not] at hT1_not
        simp only [p, failsLowDegreeSpan, hlt, ↓reduceIte, beq_iff_eq.mpr h2_len,
          Bool.true_and, Bool.not_not] at hT2_not
        obtain ⟨cs₁, _, hfind1, hp1⟩ := any_eq_true_find? _ _ hT1_not
        obtain ⟨cs₂, _, hfind2, hp2⟩ := any_eq_true_find? _ _ hT2_not
        rw [hfind1, hfind2, Option.getD_some, Option.getD_some] at heq
        subst heq
        apply allTruthTables_eq_of_evalTable h1_len h2_len
        intro x hx
        have ha1 := beq_iff_eq.mp (List.all_eq_true.mp hp1 x hx)
        have ha2 := beq_iff_eq.mp (List.all_eq_true.mp hp2 x hx)
        exact boolToSignF3_inj (ha1.symm.trans ha2)
    have hexp : 2 * sumChoose n (D n) ≤ 2 ^ n - 1 := by
      have hpow := two_pow_eq_two_mul_sub_one (by clear * - h2; omega : 1 ≤ n)
      have hhalf := two_mul_pow_sub_two h2
      have hpos := two_pow_sub_one_ge_two h2
      have := hB n hn
      clear * - hpow hhalf hpos this; omega
    have hfail_bd : ((allTruthTables n).filter (fun T => !p T)).length ≤ 2 ^ (2 ^ n - 1) :=
      Nat.le_trans hsub (Nat.le_trans (three_pow_le_four_pow _) (Nat.pow_le_pow_right Nat.zero_lt_two hexp))
    exact largeDensity_of_fail_bound (failsLowDegreeSpan D n₀) n (by clear * - h2; omega) hfail_bd

/-- Concrete largeness instance: `failsLowDegreeSpan (fun n => n / 4) 32` satisfies `LargeDensity ... (fun _ => 2)`. -/
theorem failsLowDegreeSpan_quarter_largeDensity :
    LargeDensity (failsLowDegreeSpan (fun n => n / 4) 32) (fun _ => 2) := by
  apply failsLowDegreeSpan_largeDensity (fun n => n / 4) 32 (Nat.le_add_left 2 30)
  intro n hn
  have h1 := sumChoose_quarter_le n hn
  have h2 : 2 ^ (n - 3) ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by clear * - hn; omega)
  exact Nat.le_trans h1 h2

/-- Exact `PARITY` always satisfies `failsLowDegreeSpan (fun n => n / 4) 32` for every `n`. -/
theorem parity_satisfies_failsLowDegreeSpan (n : Nat) :
    failsLowDegreeSpan (fun n => n / 4) 32 n (parityTable n) = true := by
  by_cases hlt : n < 32
  · simp only [failsLowDegreeSpan, hlt, ↓reduceIte]
  · simp only [failsLowDegreeSpan, hlt, ↓reduceIte, beq_iff_eq.mpr (parityTable_length n),
      Bool.true_and, Bool.not_eq_true']
    cases hany : (wordsF3OfLen (sumChoose n (n / 4))).any (fun cs =>
        (wordsOfLen n).all (fun x => evalCoeffs n (n / 4) cs x == boolToSignF3 (evalTable n (parityTable n) x))) with
    | false => rfl
    | true =>
        obtain ⟨cs, _, _, hcs_all⟩ := any_eq_true_find? _ _ hany
        let P := coeffsToPoly n (n / 4) cs
        have hP_wf : polyWf n P := coeffsToPoly_wf n (n / 4) cs
        have hP_deg : polyDeg P ≤ n / 4 := coeffsToPoly_deg n (n / 4) cs
        have hAgree : ∀ x ∈ wordsOfLen n, evalPoly P x = boolToSignF3 (parityWord x) := by
          intro x hx
          have ha := beq_iff_eq.mp (List.all_eq_true.mp hcs_all x hx)
          rw [evalTable_parityTable hx] at ha
          rw [evalPoly_coeffsToPoly n (n / 4) cs x, ha]
        have hdim := smolensky_dimension_bound P hP_wf hP_deg (wordsOfLen n) (wordsOfLen_nodup n)
          (fun x hx => (mem_wordsOfLen_iff n x).mp hx) hAgree
        rw [wordsOfLen_length, monomialsUpTo_length] at hdim
        have hlt_all : sumChoose n (n / 4 + n / 2) < 2 ^ n := by
          rw [← monomialsUpTo_length, ← wordsOfLen_length n]
          let allOnes := List.replicate n true
          have hall_mem : allOnes ∈ wordsOfLen n :=
            (mem_wordsOfLen_iff n allOnes).mpr (List.length_replicate)
          have hall_not : allOnes ∉ monomialsUpTo n (n / 4 + n / 2) := by
            intro hm
            have hc := (mem_monomialsUpTo_iff n (n / 4 + n / 2) allOnes).mp hm
            have hcnt : allOnes.count true = n := by dsimp only [allOnes]; clear * -; induction n with | zero => rfl | succ k ih => simp only [List.replicate_succ, count_true_cons, ↓reduceIte, ih]
            omega
          have hle : (monomialsUpTo n (n / 4 + n / 2)).length < (wordsOfLen n).length := by
            have hsub : ∀ x ∈ monomialsUpTo n (n / 4 + n / 2), x ∈ eraseFirst allOnes (wordsOfLen n) := by
              intro x hx
              have hmem : x ∈ wordsOfLen n :=
                (mem_wordsOfLen_iff n x).mpr ((mem_monomialsUpTo_iff n _ x).mp hx).1
              exact mem_eraseFirst_of_ne (fun h => hall_not (by rw [← h]; exact hx)) hmem
            have hlen := nodup_subset_length_le _ _ (monomialsUpTo_nodup n (n / 4 + n / 2)) hsub
            have he := eraseFirst_length_succ hall_mem
            omega
          exact hle
        omega

/-! ### Discriminator 2: Approximate `F3`-Polynomial Discriminator (`failsLowDegreeApprox` & `rsApproxProp`) -/

/-- Approximate low-degree `F3`-polynomial discriminator (`NaturalProofsBarrier.TruthTableProperty`):
for `n < n₀` accepts all tables; for `n ≥ n₀` rejects `2 ^ n`-bit truth tables `T` agreed on all but
`≤ E n` inputs of `{0,1}^n` by some degree-`≤ D n` `F3`-polynomial via `f3SignToBool`. -/
def failsLowDegreeApprox (D E : Nat → Nat) (n₀ : Nat) : TruthTableProperty :=
  fun n T =>
    if n < n₀ then true
    else (T.length == 2 ^ n) &&
      !(wordsF3OfLen (sumChoose n (D n))).any (fun cs =>
        decide (((wordsOfLen n).filter (fun x =>
          decide (f3SignToBool (evalCoeffs n (D n) cs x) ≠ evalTable n T x))).length ≤ E n))

private def approxWitnessPair (n D : Nat) (cs : List F3) (T : Word) : List F3 × Word :=
  (cs, (wordsOfLen n).map (fun x => decide (f3SignToBool (evalCoeffs n D cs x) ≠ evalTable n T x)))

/-- Whenever `3 ≤ n₀`, `sumChoose n (D n) ≤ 2 ^ (n - 3)`, and `(n + 1) * E n ≤ 2 ^ (n - 2)` for all `n ≥ n₀`, `failsLowDegreeApprox D E n₀` satisfies `LargeDensity ... (fun _ => 2)`. -/
theorem failsLowDegreeApprox_largeDensity (D E : Nat → Nat) (n₀ : Nat) (hn₀ : 3 ≤ n₀)
    (hB : ∀ n, n₀ ≤ n → sumChoose n (D n) ≤ 2 ^ (n - 3))
    (hE : ∀ n, n₀ ≤ n → (n + 1) * E n ≤ 2 ^ (n - 2)) :
    LargeDensity (failsLowDegreeApprox D E n₀) (fun _ => 2) := by
  intro n
  by_cases hlt : n < n₀
  · have hfilt : (allTruthTables n).filter (failsLowDegreeApprox D E n₀ n) = allTruthTables n := by
      apply List.filter_eq_self.mpr; intro T _; simp only [failsLowDegreeApprox, hlt, ↓reduceIte]
    unfold uniformHits; rw [hfilt, allTruthTables_length]; dsimp only; omega
  · have hn : n₀ ≤ n := by omega
    have h2 : 3 ≤ n := Nat.le_trans hn₀ hn
    let p := failsLowDegreeApprox D E n₀ n
    let Bn := sumChoose n (D n)
    let En := E n
    let pool := listProd (wordsF3OfLen Bn) (monomialsUpTo (2 ^ n) En)
    let pickCs : Word → List F3 := fun T =>
      ((wordsF3OfLen Bn).find? (fun cs =>
        decide (((wordsOfLen n).filter (fun x =>
          decide (f3SignToBool (evalCoeffs n (D n) cs x) ≠ evalTable n T x))).length ≤ En))).getD []
    have hsub : ((allTruthTables n).filter (fun T => !p T)).length ≤ pool.length := by
      apply list_length_le_of_inj_mem (fun T => approxWitnessPair n (D n) (pickCs T) T)
        ((allTruthTables_nodup n).filter _)
      · intro T hT
        rcases List.mem_filter.mp hT with ⟨hT_mem, hT_not⟩
        have hT_len : T.length = 2 ^ n := (mem_allTruthTables_iff n T).mp hT_mem
        simp only [p, failsLowDegreeApprox, hlt, ↓reduceIte, beq_iff_eq.mpr hT_len,
          Bool.true_and, Bool.not_not] at hT_not
        obtain ⟨cs, hcs_mem, hcs_find, hcs_p⟩ := any_eq_true_find? _ _ hT_not
        have hcs_eq : pickCs T = cs := by dsimp only [pickCs]; rw [hcs_find, Option.getD_some]
        rw [hcs_eq]
        apply (mem_listProd_iff _ _ _).mpr
        refine ⟨hcs_mem, (mem_monomialsUpTo_iff (2 ^ n) En _).mpr ⟨?_, ?_⟩⟩
        · simp only [approxWitnessPair, List.length_map, wordsOfLen_length]
        · dsimp only [approxWitnessPair]
          rw [count_true_map_eq_filter_length]
          exact decide_eq_true_eq.mp hcs_p
      · intro T₁ hT₁ T₂ hT₂ heq
        rcases List.mem_filter.mp hT₁ with ⟨hT1_mem, _⟩
        rcases List.mem_filter.mp hT₂ with ⟨hT2_mem, _⟩
        have h1_len : T₁.length = 2 ^ n := (mem_allTruthTables_iff n T₁).mp hT1_mem
        have h2_len : T₂.length = 2 ^ n := (mem_allTruthTables_iff n T₂).mp hT2_mem
        have hcs_eq : pickCs T₁ = pickCs T₂ := congrArg Prod.fst heq
        have hmask_eq : ((wordsOfLen n).map (fun x =>
              decide (f3SignToBool (evalCoeffs n (D n) (pickCs T₁) x) ≠ evalTable n T₁ x))) =
            ((wordsOfLen n).map (fun x =>
              decide (f3SignToBool (evalCoeffs n (D n) (pickCs T₂) x) ≠ evalTable n T₂ x))) :=
          congrArg Prod.snd heq
        rw [← hcs_eq] at hmask_eq
        apply allTruthTables_eq_of_evalTable h1_len h2_len
        intro x hx
        exact decide_ne_bool_inj (list_map_eq_forall_mem hmask_eq x hx)
    have hpool_len : pool.length = 3 ^ Bn * sumChoose (2 ^ n) En := by
      simp only [pool, listProd_length, wordsF3OfLen_length, monomialsUpTo_length]
    have hB_pow : 3 ^ Bn ≤ 2 ^ (2 ^ (n - 2)) := by
      have h2B : 2 * Bn ≤ 2 ^ (n - 2) := by
        have hmul := Nat.mul_le_mul_left 2 (hB n hn)
        have hpow : 2 * 2 ^ (n - 3) = 2 ^ (n - 2) :=
          (two_pow_eq_two_mul_sub_one (by clear * - h2; omega : 1 ≤ n - 2)).symm
        dsimp only [Bn]; clear * - hmul hpow; omega
      exact Nat.le_trans (three_pow_le_four_pow Bn) (Nat.pow_le_pow_right Nat.zero_lt_two h2B)
    have hE_pow : sumChoose (2 ^ n) En ≤ 2 ^ (2 ^ (n - 2)) := by
      have h1 : sumChoose (2 ^ n) En ≤ (2 ^ n + 1) ^ En := sumChoose_le_pow (2 ^ n) En
      have h2n1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_le_add_left Nat.one_le_two_pow _
      have h2 : (2 ^ n + 1) ^ En ≤ 2 ^ ((n + 1) * En) :=
        Nat.le_trans (Nat.pow_le_pow_left h2n1 En) (by rw [← Nat.pow_mul])
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.pow_le_pow_right Nat.zero_lt_two (hE n hn)))
    have hhalf_pow : 2 ^ (2 ^ (n - 2)) * 2 ^ (2 ^ (n - 2)) ≤ 2 ^ (2 ^ n - 1) := by
      rw [← Nat.pow_add, ← Nat.two_mul]
      have hexp1 := two_mul_pow_sub_two (by clear * - h2; omega : 2 ≤ n)
      have hexp2 : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
        have hpow := two_pow_eq_two_mul_sub_one (Nat.le_trans (Nat.le_add_left 1 2) h2)
        have hge2 := two_pow_sub_one_ge_two (Nat.le_trans (Nat.le_succ 2) h2)
        clear * - hpow hge2; omega
      rw [hexp1]; exact Nat.pow_le_pow_right Nat.zero_lt_two hexp2
    have hfail_bd : ((allTruthTables n).filter (fun T => !p T)).length ≤ 2 ^ (2 ^ n - 1) :=
      Nat.le_trans hsub (Nat.le_trans (Nat.le_of_eq hpool_len)
        (Nat.le_trans (Nat.mul_le_mul hB_pow hE_pow) hhalf_pow))
    exact largeDensity_of_fail_bound (failsLowDegreeApprox D E n₀) n (Nat.le_trans (Nat.le_add_left 1 2) h2) hfail_bd

/-- Universal Razborov–Smolensky approximate polynomial-method property (`D n = n / 4`,
`E n = 2 ^ (n - 2) / (n + 1)`, threshold `n₀ = 32`). -/
def rsApproxProp : TruthTableProperty :=
  failsLowDegreeApprox (fun n => n / 4) (fun n => 2 ^ (n - 2) / (n + 1)) 32

/-- Largeness of `rsApproxProp`: at least `1 / 2` of all `2 ^ (2 ^ n)` Boolean truth tables satisfy `rsApproxProp` at every `n`. -/
theorem rsApproxProp_largeDensity :
    LargeDensity rsApproxProp (fun _ => 2) := by
  apply failsLowDegreeApprox_largeDensity _ _ 32 (Nat.le_add_left 3 29)
  · intro n hn; exact sumChoose_quarter_le n hn
  · intro n _; exact Nat.mul_div_le (2 ^ (n - 2)) (n + 1)

/-! ### `UsefulAgainstAC0` for `rsApproxProp` & Impossibility of `AC^0` PRFs -/

/-- `AC^0`-usefulness predicate mirroring `NaturalProofsBarrier.UsefulAgainstBitSize`: from some
threshold `n₀`, `P` rejects every `2 ^ n`-bit truth table computed by a well-formed depth-`≤ d`
`AC0Circuit` of gate count `≤ M n`. -/
def UsefulAgainstAC0 (P : TruthTableProperty) (d : Nat) (M : Nat → Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : AC0Circuit,
    C.WellFormed → C.varCount = n → C.depth ≤ d → C.gates.length ≤ M n →
      P n (ac0Table n C) = false

private def floorLog2 (n : Nat) : Nat :=
  if _h : n ≤ 1 then 0 else floorLog2 (n / 2) + 1

private theorem two_pow_floorLog2_le (n : Nat) (hn : 1 ≤ n) : 2 ^ floorLog2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [floorLog2]
      split_ifs with h1
      · exact hn
      · rw [Nat.pow_succ]
        have hhalf_lt : n / 2 < n := by omega
        have hhalf : 1 ≤ n / 2 := by omega
        have := ih (n / 2) hhalf_lt hhalf
        omega

private theorem lt_two_pow_floorLog2_succ (n : Nat) : n < 2 ^ (floorLog2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [floorLog2]
      split_ifs with h1
      · omega
      · rw [Nat.add_assoc, Nat.pow_succ]
        have hhalf_lt : n / 2 < n := by omega
        have := ih (n / 2) hhalf_lt
        omega

private theorem four_mul_le_two_pow_add_two (A : Nat) : 4 * A ≤ 2 ^ (A + 2) := by
  induction A with
  | zero => exact Nat.zero_le _
  | succ A ih =>
      rw [Nat.succ_add, Nat.pow_succ]
      have h4 : 4 ≤ 2 ^ (A + 2) := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left 2 A)
      omega

private theorem rs_param_choice (d A k : Nat) :
    ∃ n₀ : Nat, 32 ≤ n₀ ∧ ∀ n : Nat, n₀ ≤ n →
      ∃ ℓ : Nat, 1 ≤ ℓ ∧ (2 * ℓ) ^ d ≤ n / 4 ∧
        4 * (n + 1) * (A * (n + 2) ^ k) ≤ 3 ^ ℓ := by
  obtain ⟨T, hT⟩ := poly_le_two_pow (d + 1)
  let K0 := 2 * (k + 1) + 2 * A + 8
  let M0 := max T (max (4 * K0 ^ d + 12) 6)
  refine ⟨2 ^ M0, ?_, ?_⟩
  · exact Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.le_trans (Nat.le_add_left 5 1) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  · intro n hn
    let m := floorLog2 (n + 2)
    have hm_ge : M0 ≤ m := by
      by_contra hlt
      have hm_lt : m + 1 ≤ M0 := Nat.lt_of_not_ge hlt
      have hpow1 : n + 2 < 2 ^ (m + 1) := lt_two_pow_floorLog2_succ (n + 2)
      have hpow2 : 2 ^ (m + 1) ≤ 2 ^ M0 := Nat.pow_le_pow_right Nat.zero_lt_two hm_lt
      clear * - hn hpow1 hpow2; omega
    have hm_T : T ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm_ge
    have hm_K : 4 * K0 ^ d + 12 ≤ m + 1 :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_trans hm_ge (Nat.le_succ m))
    let ℓ := (k + 1) * (m + 1) + A + 4
    refine ⟨ℓ, Nat.le_trans (Nat.le_add_left 1 3) (Nat.le_add_left _ _), ?_, ?_⟩
    · have h2ℓ : 2 * ℓ ≤ K0 * (m + 1) := by
        have hA : 2 * A + 8 ≤ (2 * A + 8) * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
        calc
          2 * ℓ = 2 * ((k + 1) * (m + 1)) + (2 * A + 8) := by dsimp only [ℓ]; clear * -; omega
          _ ≤ (2 * (k + 1)) * (m + 1) + (2 * A + 8) * (m + 1) := by
                rw [← Nat.mul_assoc]; exact Nat.add_le_add_left hA _
          _ = K0 * (m + 1) := by dsimp only [K0]; rw [← Nat.add_mul, ← Nat.add_assoc]
      have hpow_d : (2 * ℓ) ^ d ≤ K0 ^ d * (m + 1) ^ d := by
        calc
          (2 * ℓ) ^ d ≤ (K0 * (m + 1)) ^ d := Nat.pow_le_pow_left h2ℓ d
          _ = K0 ^ d * (m + 1) ^ d := Nat.mul_pow _ _ _
      have hmul_d : 4 * (2 * ℓ) ^ d + 12 ≤ (m + 1) ^ (d + 1) := by
        have h12 : 12 ≤ 12 * (m + 1) ^ d := Nat.le_mul_of_pos_right 12 (Nat.pow_pos (Nat.succ_pos m))
        calc
          4 * (2 * ℓ) ^ d + 12 ≤ 4 * (K0 ^ d * (m + 1) ^ d) + 12 * (m + 1) ^ d :=
                Nat.add_le_add (Nat.mul_le_mul_left 4 hpow_d) h12
          _ = (4 * K0 ^ d + 12) * (m + 1) ^ d := by rw [Nat.add_mul, Nat.mul_assoc 4]
          _ ≤ (m + 1) * (m + 1) ^ d := Nat.mul_le_mul_right _ hm_K
          _ = (m + 1) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2m : 2 ^ m ≤ n + 2 := two_pow_floorLog2_le (n + 2) (by clear * -; omega)
      have hm_pow : (m + 1) ^ (d + 1) ≤ 2 ^ m := hT m hm_T
      clear * - hmul_d h2m hm_pow; omega
    · have hlt2 : n + 2 < 2 ^ (m + 1) := lt_two_pow_floorLog2_succ (n + 2)
      have hnk1 : (n + 2) ^ (k + 1) ≤ 2 ^ ((k + 1) * (m + 1)) := by
        calc
          (n + 2) ^ (k + 1) ≤ (2 ^ (m + 1)) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_of_lt hlt2) (k + 1)
          _ = 2 ^ ((m + 1) * (k + 1)) := (Nat.pow_mul _ _ _).symm
          _ = 2 ^ ((k + 1) * (m + 1)) := by rw [Nat.mul_comm]
      have h4A := four_mul_le_two_pow_add_two A
      calc
        4 * (n + 1) * (A * (n + 2) ^ k) ≤ (4 * A) * ((n + 2) * (n + 2) ^ k) := by
              have h2 : 4 * (n + 1) * (A * (n + 2) ^ k) = (4 * A) * ((n + 1) * (n + 2) ^ k) := by
                rw [Nat.mul_assoc 4 (n + 1), Nat.mul_left_comm (n + 1) A, ← Nat.mul_assoc 4 A]
              rw [h2]
              exact Nat.mul_le_mul_left (4 * A) (Nat.mul_le_mul_right _ (Nat.le_succ (n + 1)))
        _ = (4 * A) * (n + 2) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm ((n + 2) ^ k)]
        _ ≤ 2 ^ (A + 2) * 2 ^ ((k + 1) * (m + 1)) := Nat.mul_le_mul h4A hnk1
        _ = 2 ^ (A + 2 + (k + 1) * (m + 1)) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp only [ℓ]; clear * -; omega)
        _ ≤ 3 ^ ℓ := Nat.pow_le_pow_left (Nat.le_succ 2) ℓ

/-- For every constant depth `d` and polynomial size bound `A * (n + 2) ^ k`, `rsApproxProp` is `UsefulAgainstAC0`. -/
theorem rsApproxProp_usefulAgainstAC0 (d A k : Nat) :
    UsefulAgainstAC0 rsApproxProp d (fun n => A * (n + 2) ^ k) := by
  obtain ⟨n₀, hn0_32, hparam⟩ := rs_param_choice d A k
  refine ⟨n₀, ?_⟩
  intro n hn C hwf hvc hd hsz
  have hn32 : ¬ (n < 32) := by omega
  obtain ⟨ℓ, hℓ, hdeg_le, h3ℓ⟩ := hparam n hn
  obtain ⟨P, hP_wf, hP_deg, hP_err⟩ := ac0_coin_counting_approx n ℓ hℓ C hwf hvc
  have hP_deg' : polyDeg P ≤ n / 4 := by
    have hp : (2 * ℓ) ^ C.depth ≤ (2 * ℓ) ^ d := Nat.pow_le_pow_right (by omega) hd
    exact Nat.le_trans hP_deg (Nat.le_trans hp hdeg_le)
  let cs := polyToCoeffs n (n / 4) P
  have hcs_mem : cs ∈ wordsF3OfLen (sumChoose n (n / 4)) := by
    rw [mem_wordsF3OfLen_iff, ← monomialsUpTo_length]
    exact polyToCoeffs_length n (n / 4) P
  let ferr := (wordsOfLen n).filter (fun x =>
    decide (f3SignToBool (evalCoeffs n (n / 4) cs x) ≠ evalTable n (ac0Table n C) x))
  let perr := (wordsOfLen n).filter (fun x =>
    decide (evalPoly P x ≠ boolToSignF3 (C.eval x)))
  have hferr_le : ferr.length ≤ perr.length := by
    apply list_length_le_of_inj_mem (fun x => x) ((wordsOfLen_nodup n).filter _)
    · intro x hx
      rcases List.mem_filter.mp hx with ⟨hx_mem, hx_bad⟩
      refine List.mem_filter.mpr ⟨hx_mem, decide_eq_true ?_⟩
      intro heq
      have hbad := decide_eq_true_eq.mp hx_bad
      rw [evalCoeffs_polyToCoeffs hP_wf hP_deg' x, heq,
        f3SignToBool_boolToSignF3, evalTable_ac0Table hx_mem] at hbad
      exact hbad rfl
    · intro x₁ _ x₂ _ h; exact h
  have hferr_bound : ferr.length ≤ 2 ^ (n - 2) / (n + 1) := by
    by_contra hgt
    have hge : 2 ^ (n - 2) / (n + 1) + 1 ≤ ferr.length := by omega
    have hrem : 2 ^ (n - 2) < (n + 1) * (2 ^ (n - 2) / (n + 1) + 1) := by
      have := Nat.div_add_mod (2 ^ (n - 2)) (n + 1)
      have hmod : 2 ^ (n - 2) % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hpow2 : 2 ^ n = 4 * 2 ^ (n - 2) := two_pow_eq_four_mul_sub_two (by clear * - hn32; omega)
    have hcontra : 3 ^ ℓ * 2 ^ (n - 2) < 3 ^ ℓ * 2 ^ (n - 2) := by
      calc
        3 ^ ℓ * 2 ^ (n - 2)
            < 3 ^ ℓ * ((n + 1) * (2 ^ (n - 2) / (n + 1) + 1)) :=
              Nat.mul_lt_mul_of_pos_left hrem (Nat.pow_pos (Nat.zero_lt_succ 2))
        _ = (n + 1) * (3 ^ ℓ * (2 ^ (n - 2) / (n + 1) + 1)) :=
              Nat.mul_left_comm (3 ^ ℓ) (n + 1) _
        _ ≤ (n + 1) * (3 ^ ℓ * perr.length) :=
              Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_left (3 ^ ℓ) (Nat.le_trans hge hferr_le))
        _ ≤ (n + 1) * (2 ^ n * C.gates.length) := Nat.mul_le_mul_left (n + 1) hP_err
        _ ≤ (n + 1) * (2 ^ n * (A * (n + 2) ^ k)) :=
              Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_left (2 ^ n) hsz)
        _ = (4 * (n + 1) * (A * (n + 2) ^ k)) * 2 ^ (n - 2) := by
              rw [hpow2, Nat.mul_right_comm 4 _ (A * (n + 2) ^ k),
                ← Nat.mul_assoc (n + 1) (4 * (A * (n + 2) ^ k)),
                ← Nat.mul_assoc (n + 1) 4, Nat.mul_comm (n + 1) 4]
        _ ≤ 3 ^ ℓ * 2 ^ (n - 2) := Nat.mul_le_mul_right _ h3ℓ
    exact Nat.lt_irrefl _ hcontra
  have hany : (wordsF3OfLen (sumChoose n (n / 4))).any (fun cs' =>
      decide (((wordsOfLen n).filter (fun x =>
        decide (f3SignToBool (evalCoeffs n (n / 4) cs' x) ≠
          evalTable n (ac0Table n C) x))).length ≤ 2 ^ (n - 2) / (n + 1))) = true :=
    List.any_eq_true.mpr ⟨cs, hcs_mem, decide_eq_true hferr_bound⟩
  simp only [rsApproxProp, failsLowDegreeApprox, hn32, ↓reduceIte,
    beq_iff_eq.mpr (ac0Table_length n C), Bool.true_and, hany]
  rfl

/-- Concrete `AC^0` pseudorandom circuit ensemble indexed by seed `s : Fin (seedCount n)`. -/
structure AC0PRFEnsemble (d : Nat) (M : Nat → Nat) where
  seedCount : Nat → Nat
  seedPos : ∀ n, 0 < seedCount n
  slice : (n : Nat) → Fin (seedCount n) → AC0Circuit
  slice_wf : ∀ n s, (slice n s).WellFormed
  slice_varCount : ∀ n s, (slice n s).varCount = n
  slice_depth : ∀ n s, (slice n s).depth ≤ d
  slice_size : ∀ n s, (slice n s).gates.length ≤ M n

/-- Number of seeds in `F` whose truth table passes `P`. -/
def ac0PrfHits {d : Nat} {M : Nat → Nat} (F : AC0PRFEnsemble d M)
    (P : TruthTableProperty) (n : Nat) : Nat :=
  ((List.finRange (F.seedCount n)).filter (fun s => P n (ac0Table n (F.slice n s)))).length

/-- Direct `AC⁰` PRF distinguisher: for every depth `d` and polynomial size bound `A * (n + 2) ^ k`,
`rsApproxProp` distinguishes any `AC0PRFEnsemble d (fun n => A * (n + 2) ^ k)` from a uniform
random function with `0` hits on the ensemble (`n ≥ n₀`) and distinguishing advantage `≥ 1 / 2`. -/
theorem ac0_prf_distinguished (d A k : Nat) (F : AC0PRFEnsemble d (fun n => A * (n + 2) ^ k)) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      ac0PrfHits F rsApproxProp n = 0 ∧
      2 ^ (2 ^ n) ≤ 2 * uniformHits rsApproxProp n ∧
      2 ^ (2 ^ n) * F.seedCount n ≤
        2 * (uniformHits rsApproxProp n * F.seedCount n -
          ac0PrfHits F rsApproxProp n * 2 ^ (2 ^ n)) := by
  obtain ⟨n₀, hn₀⟩ := rsApproxProp_usefulAgainstAC0 d A k
  refine ⟨n₀, fun n hn => ?_⟩
  have hzero : ac0PrfHits F rsApproxProp n = 0 := by
    unfold ac0PrfHits
    have hnil : (List.finRange (F.seedCount n)).filter
        (fun s => rsApproxProp n (ac0Table n (F.slice n s))) = [] :=
      list_filter_nil_of_all_false _ _ fun s _ =>
        hn₀ n hn (F.slice n s) (F.slice_wf n s) (F.slice_varCount n s)
          (F.slice_depth n s) (F.slice_size n s)
    rw [hnil, List.length_nil]
  have hlarge := rsApproxProp_largeDensity n
  refine ⟨hzero, hlarge, ?_⟩
  rw [hzero, Nat.zero_mul, Nat.sub_zero]
  have hmul := Nat.mul_le_mul_right (F.seedCount n) hlarge
  dsimp only at hmul
  rwa [Nat.mul_assoc] at hmul

/-! ### Compiling `OracleCircuit` into `AC0Circuit` & Direct `NaturalProofsBarrier` Instantiations -/

/-- Exact embedding of a pure `OracleCircuit.Gate` (with `emptyOracle`) into `AC0GateOp`. -/
def oracleGateToAC0 : OracleCircuit.Gate → AC0GateOp
  | .falsum => .const false
  | .verum => .const true
  | .input idx => .input idx
  | .neg s => .neg s
  | .conj l r => .andGate [l, r]
  | .oracle _ => .const false

/-- Exact embedding of an `OracleCircuit.Circuit` (under `emptyOracle`) into `AC0Circuit`. -/
def oracleToAC0 (C : OracleCircuit.Circuit) : AC0Circuit :=
  { varCount := C.varCount
    gates := C.gates.map oracleGateToAC0
    output := C.output }

private theorem ac0GateOp_valid_oracleGateToAC0 (vc prev : Nat) (g : OracleCircuit.Gate)
    (hg : g.valid vc prev = true) : (oracleGateToAC0 g).valid vc prev = true := by
  cases g with
  | falsum => rfl
  | verum => rfl
  | input idx => exact hg
  | neg s => exact hg
  | conj l r =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp only [oracleGateToAC0, AC0GateOp.valid, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]
      exact hg
  | oracle _ => rfl

private theorem oracleToAC0_wf {C : OracleCircuit.Circuit} (hwf : C.WellFormed) :
    (oracleToAC0 C).WellFormed := by
  refine ⟨by simp only [oracleToAC0, List.length_map]; exact hwf.1, fun i => ?_⟩
  have hi_lt : i.val < C.gates.length := List.length_map oracleGateToAC0 ▸ (i.isLt : i.val < (C.gates.map oracleGateToAC0).length)
  have hi := hwf.2 ⟨i.val, hi_lt⟩
  simp only [oracleToAC0, List.getElem_map]
  exact ac0GateOp_valid_oracleGateToAC0 C.varCount i.val (C.gates[i.val]'hi_lt) hi

private theorem ac0EvalGates_oracleToAC0 (x : Word) :
    ∀ (gs : List OracleCircuit.Gate) (acc : List Bool),
      ac0EvalGates x (gs.map oracleGateToAC0) acc =
        OracleCircuit.evalGates emptyOracle x gs acc
  | [], acc => rfl
  | g :: gs, acc => by
      simp only [List.map_cons, ac0EvalGates, List.foldl_cons, OracleCircuit.evalGates]
      have hgate : (oracleGateToAC0 g).eval x acc = g.eval emptyOracle x acc := by
        cases g with
        | falsum => rfl
        | verum => rfl
        | input idx => rfl
        | neg s => rfl
        | conj l r =>
            simp only [oracleGateToAC0, AC0GateOp.eval, OracleCircuit.Gate.eval,
              List.all_cons, List.all_nil, Bool.and_true]
        | oracle _ => rfl
      rw [hgate]
      exact ac0EvalGates_oracleToAC0 x gs _

/-- Semantic preservation of `oracleToAC0`: `(oracleToAC0 C).eval x = evalPure C x` on every word `x`. -/
theorem oracleToAC0_eval (C : OracleCircuit.Circuit) (x : Word) :
    (oracleToAC0 C).eval x = evalPure C x := by
  simp only [AC0Circuit.eval, oracleToAC0, evalPure, OracleCircuit.evaluate,
    ac0EvalGates_oracleToAC0]

/-- Truth-table preservation of `oracleToAC0`: `ac0Table n (oracleToAC0 C) = circuitTable n C`. -/
theorem ac0Table_oracleToAC0 (n : Nat) (C : OracleCircuit.Circuit) :
    ac0Table n (oracleToAC0 C) = circuitTable n C := by
  unfold ac0Table circuitTable
  exact List.map_congr_left fun x _ => oracleToAC0_eval C x

private theorem ac0Depths_le_length :
    ∀ (gs : List AC0GateOp) (d : Nat), d ∈ ac0Depths gs → d ≤ gs.length
  | gs, d, hd => by
      induction gs using List.reverseRecOn generalizing d with
      | nil => cases hd
      | append_singleton gs g ih =>
          rw [ac0Depths_append] at hd
          rcases List.mem_append.mp hd with hm | hm
          · exact Nat.le_trans (ih d hm) (by rw [List.length_append, List.length_singleton]; exact Nat.le_succ _)
          · simp only [List.mem_singleton] at hm
            rw [hm]
            let acc := ac0Depths gs
            have hbound : ∀ u, acc.getD u 0 ≤ gs.length := fun u => by
              rw [List.getD_eq_getElem?_getD]
              let opt := acc[u]?
              change opt.getD 0 ≤ gs.length
              cases hopt : opt with
              | none => exact Nat.zero_le _
              | some v => exact ih v (List.mem_of_getElem? hopt)
            have hfold : ∀ (srcs : List Nat) (init : Nat),
                init ≤ gs.length → srcs.foldl (fun m s => max m (acc.getD s 0)) init ≤ gs.length := by
              intro srcs init hi
              induction srcs generalizing init with
              | nil => exact hi
              | cons s ss ihs =>
                  simp only [List.foldl_cons]
                  exact ihs _ (Nat.max_le.mpr ⟨hi, hbound s⟩)
            rw [List.length_append, List.length_singleton]
            change ac0GateDepth acc g ≤ gs.length + 1
            cases g with
            | const _ => simp only [ac0GateDepth]; exact Nat.zero_le _
            | input _ => simp only [ac0GateDepth]; exact Nat.zero_le _
            | neg s =>
                simp only [ac0GateDepth]
                have := hbound s; omega
            | andGate srcs =>
                simp only [ac0GateDepth]
                have := hfold srcs 0 (Nat.zero_le _); omega
            | orGate srcs =>
                simp only [ac0GateDepth]
                have := hfold srcs 0 (Nat.zero_le _); omega
            | mod3 srcs =>
                simp only [ac0GateDepth]
                have := hfold srcs 0 (Nat.zero_le _); omega

private theorem oracleToAC0_depth_le (C : OracleCircuit.Circuit) :
    (oracleToAC0 C).depth ≤ C.gates.length := by
  unfold AC0Circuit.depth
  have hle : ∀ (ds : List Nat) (init : Nat),
      init ≤ C.gates.length → (∀ x ∈ ds, x ≤ C.gates.length) →
      ds.foldl max init ≤ C.gates.length := by
    intro ds init hi hds
    induction ds generalizing init with
    | nil => exact hi
    | cons d ds ih =>
        simp only [List.foldl_cons]
        exact ih _ (Nat.max_le.mpr ⟨hi, hds d List.mem_cons_self⟩)
          fun x hx => hds x (List.mem_cons_of_mem d hx)
  apply hle _ 0 (Nat.zero_le _)
  intro d hd
  have h1 := ac0Depths_le_length (oracleToAC0 C).gates d hd
  dsimp only [oracleToAC0] at h1
  rwa [List.length_map] at h1

private theorem oracle_gates_length_le_encode (C : OracleCircuit.Circuit) :
    C.gates.length ≤ (OracleCircuit.encode C).length := by
  have hgate : ∀ g : OracleCircuit.Gate, 1 ≤ (OracleCircuit.encodeGate g).length := fun g => by
    cases g <;> simp only [OracleCircuit.encodeGate, List.length_cons, List.length_append] <;> omega
  have hgates : ∀ gs : List OracleCircuit.Gate, gs.length ≤ (OracleCircuit.encodeGates gs).length := by
    intro gs
    induction gs with
    | nil => exact Nat.le_refl 0
    | cons g gs ih =>
        unfold OracleCircuit.encodeGates at ih ⊢
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hgate g
        omega
  have hlen := hgates C.gates
  simp only [OracleCircuit.encode, List.length_append]
  omega

/-- Every constant bit-size bound `S := fun _ => c` on pure `OracleCircuit.Circuit`s unconditionally
satisfies `UsefulAgainstBitSize rsApproxProp (fun _ => c)`. -/
theorem rsApproxProp_usefulAgainstBitSize_const (c : Nat) :
    UsefulAgainstBitSize rsApproxProp (fun _ => c) := by
  obtain ⟨n₀, hn₀⟩ := rsApproxProp_usefulAgainstAC0 c c 0
  refine ⟨n₀, fun n hn C hwf hvc hsz => ?_⟩
  have hg_le : C.gates.length ≤ c := Nat.le_trans (oracle_gates_length_le_encode C) hsz
  have hres := hn₀ n hn (oracleToAC0 C) (oracleToAC0_wf hwf) hvc
    (Nat.le_trans (oracleToAC0_depth_le C) hg_le)
    (by dsimp only [oracleToAC0]; rw [List.length_map, Nat.pow_zero, Nat.mul_one]; exact hg_le)
  rwa [ac0Table_oracleToAC0] at hres

/-- For every constant bit-size bound `c`, `rsApproxProp` distinguishes any `PRFEnsemble (fun _ => c)`
with zero false positives (`prfHits = 0`) and inverse advantage `2` for all sufficiently large `n`. -/
theorem rsApproxProp_distinguishes_shallow_prf (c : Nat) (F : PRFEnsemble (fun _ => c)) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      prfHits F rsApproxProp n = 0 ∧
      2 ^ (2 ^ n) ≤ 2 * uniformHits rsApproxProp n ∧
      DistinguishesPRFWithInvAdvantage F rsApproxProp (fun _ => 2) n :=
  useful_and_large_distinguishes_prf_with_zero_false_positives F
    (rsApproxProp_usefulAgainstBitSize_const c) rsApproxProp_largeDensity

/-- Combines `rsApproxProp_distinguishes_shallow_prf` with `razborov_rudich_natural_proofs_barrier`
for constant-size ensembles `F`: `rsApproxProp` distinguishes `F` with advantage `≥ 1 / 2`, so
`PRFSecure F (fun _ => 2)` rules out `ConstructiveProperty rsApproxProp`. -/
theorem rsApproxProp_shallow_prf_barrier (c : Nat) (F : PRFEnsemble (fun _ => c)) :
    (∃ n₀ : Nat, ∀ n ≥ n₀,
      prfHits F rsApproxProp n = 0 ∧
      2 ^ (2 ^ n) ≤ 2 * uniformHits rsApproxProp n ∧
      DistinguishesPRFWithInvAdvantage F rsApproxProp (fun _ => 2) n) ∧
    (PRFSecure F (fun _ => 2) → ¬ ConstructiveProperty rsApproxProp) := by
  have hUse := rsApproxProp_usefulAgainstBitSize_const c
  refine ⟨rsApproxProp_distinguishes_shallow_prf c F, ?_⟩
  intro hSec hCons
  exact razborov_rudich_natural_proofs_barrier F hSec rsApproxProp
    ⟨hCons, rsApproxProp_largeDensity, hUse⟩

/-- Razborov–Rudich natural-proofs barrier for the polynomial method: packages largeness of
`rsApproxProp` and `failsLowDegreeSpan`, `AC⁰`-usefulness of `rsApproxProp`, and the consequence
that against any `PRFSecure` ensemble `F` of bit-size `S`, no `LargeDensity` (inverse density `2`)
property `P` useful against bit-size `S` can be constructive (`ConstructiveProperty P`) or lie in
any `PRF`-non-distinguishing class `IsEasy`. -/
theorem razborov_rudich_polynomial_method_barrier {S : Nat → Nat}
    (F : PRFEnsemble S) (hSec : PRFSecure F (fun _ => 2)) :
    LargeDensity rsApproxProp (fun _ => 2) ∧
    LargeDensity (failsLowDegreeSpan (fun n => n / 4) 32) (fun _ => 2) ∧
    (∀ d A k, UsefulAgainstAC0 rsApproxProp d (fun n => A * (n + 2) ^ k)) ∧
    (∀ P : TruthTableProperty, LargeDensity P (fun _ => 2) → UsefulAgainstBitSize P S →
      (∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F P (fun _ => 2) n) ∧
      ¬ ConstructiveProperty P) ∧
    (∀ (IsEasy : TruthTableProperty → Prop)
      (_hEasy : ∀ D, IsEasy D → ¬ ∃ n₀, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D (fun _ => 2) n)
      (P : TruthTableProperty), LargeDensity P (fun _ => 2) → UsefulAgainstBitSize P S → ¬ IsEasy P) := by
  refine ⟨rsApproxProp_largeDensity, failsLowDegreeSpan_quarter_largeDensity,
    rsApproxProp_usefulAgainstAC0, ?_, ?_⟩
  · intro P hLarge hUse
    refine ⟨?_, fun hCons => razborov_rudich_natural_proofs_barrier F hSec P ⟨hCons, hLarge, hUse⟩⟩
    obtain ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_prf_with_zero_false_positives F hUse hLarge
    exact ⟨n₀, fun n hn => (hn₀ n hn).2.2⟩
  · intro IsEasy hEasy P hLarge hUse hIs
    exact razborov_rudich_barrier F IsEasy hEasy P ⟨hIs, hLarge, hUse⟩

/-- Side-by-side comparison of three lower-bound paradigms against the Razborov–Rudich barrier:
1. The Razborov–Smolensky approximate polynomial property `rsApproxProp` is large (`invDenom = 2`),
   so extending its usefulness to any `PRFSecure` bit-size bound `S` precludes constructivity.
2. The diagonal hard truth-table property `isFirstHardProp S` is useful against bit-size `S` yet
   anti-large (`uniformHits = 1`), evading `LargeDensity`.
3. Cook-Levin tableau compilation `compileTableauWord` is strictly non-extensional (two
   extensionally identical accepting programs compile to distinct SAT words). -/
theorem naturalization_vs_trunkB_evasion (S : Nat → Nat)
    (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) :
    LargeDensity rsApproxProp (fun _ => 2) ∧
    (∀ F : PRFEnsemble S, PRFSecure F (fun _ => 2) →
      UsefulAgainstBitSize rsApproxProp S → ¬ ConstructiveProperty rsApproxProp) ∧
    (UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
      ∀ invDenom : Nat → Nat, (∃ n, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬ LargeDensity (isFirstHardProp S) invDenom) ∧
    (∃ p₁ p₂ : Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
        evaluate p₁ (x ++ w) T = evaluate p₂ (x ++ w) T) ∧
      (∀ m : Nat, 1 ≤ m → ∀ T : Nat, ∃ w : Word, w.length = m ∧ evaluate p₁ w T = some true) ∧
      ∀ (x : Word) (m T : Nat), compileTableauWord p₁ x m T ≠ compileTableauWord p₂ x m T) := by
  refine ⟨rsApproxProp_largeDensity, ?_, firstHardTable_useful_yet_anti_large S hS,
    compileTableauWord_non_extensional⟩
  intro F hSec hUse hCons
  exact razborov_rudich_natural_proofs_barrier F hSec rsApproxProp
    ⟨hCons, rsApproxProp_largeDensity, hUse⟩

end PNP.AC0ParityLowerBound

