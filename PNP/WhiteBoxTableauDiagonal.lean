import PNP.BinaryCrossingLowerBound
import PNP.SATCertificate
import PNP.CodedClockedFamily
import PNP.ClockedDiagonal

/-!
# Unary-Variable Entropy Cap and White-Box Tableau Self-Diagonalization (`PNP.WhiteBoxTableauDiagonal`)

This module establishes two complementary structural results about unary-encoded
`SATCertificate` formulas and Cook–Levin tableaux on `BinaryMachine`:

1. **Unary-Variable Entropy Cap & Subexponential Active-Variable SAT (choice-free)**:
   - Collects syntactically occurring variables (`hasVar`, `activeVarsList`,
     `usedVars`) without `Classical.choice` and proves the quadratic bit-cost
     bound `(usedVars f).card ^ 2 ≤ 2 * |encodeFormula f|`.
   - Derives the fooling-environment cardinality bound
     `fooling_environments_card_le` and single-cut crossing entropy cap
     `one_cut_crossing_entropy_cap`, explaining why single-cut crossing-sequence
     lower bounds on unary-encoded formulas saturate at `O(N^{3/2} / log₂ |p|)`.
   - Builds an executable SAT solver `satActiveVars` enumerating only active
     variables (`satActiveVars_eq_sat`, `subexponential_active_var_sat`) in at
     most `2 ^ floorSqrt (2 * |encodeFormula f|)` evaluations.
2. **White-Box `compileTableauWord` Pullback, Clocked Diagonalization & `D · k ≥ 1` Barrier**:
   - Proves the `6k` nondeterministic pullback theorem
     (`whitebox_tableau_nondeterministic_separation`,
     `whitebox_tableau_nondeterministic_poly_pullback`) and a concrete quadratic
     lower bound on `SATCertificate.compileTableauWord`
     (`compileTableauWord_length_ge`).
   - Proves the self-referential diagonal law (`self_tableau_diagonal_law`) and
     unconditional clocked diagonalization (`diagClocked`,
     `diagClocked_defeats_clock`, `fixed_k_cannot_pullback_higher_degree`,
     `codedClockedFamily_pullback_obstruction`,
     `binaryMachine_time_hierarchy_of_simulator`).
   - Proves the `D · k ≥ 1` fixed-point barrier (`tableau_fixed_point_barrier`,
     `compileTableauWord_fixed_point_barrier`), showing why naive 1-round
     `compileTableauWord` self-application cannot close directly and motivates
     tableau compression and midpoint alternation.
-/

namespace PNP.WhiteBoxTableauDiagonal

open PNP.BinaryMachine PNP.FiniteSearch PNP.BinaryCrossingLowerBound
open PNP.SATCertificate (unary unary_length parseUnary parseUnary_append
  encodeBody encodeFormula decodeBody decodeFormula satWord satWord_encodeFormula
  satWord_encodeFormula_iff InP InNP compileTableauFormula compileTableauWord
  compileTableauWord_eq compileTableauWord_length_le satWord_compileTableauWord_iff
  compileTableauWord_primrec tableauVarCount tableauDAG tableauDAG_spec
  encodeDAGWord encodeDAGWord_eq compileDAG compileDAGConstraints
  emitGate emitNot emitAnd emitOr emitMux emitOrList emitMapRange emitDot
  stepReadHead stepControlOps stepUpdateTape stepCircuit runStepCircuit initWireState
  dotAndStep stateRowStep posUpdateStep cellUpdateStep nextQRowStep emitStateSymPred
  BGate WireState)

/-- Binary word type `List Bool`. -/
abbrev Word := List Bool

/-! ## Section 1: Unary-Variable Entropy Cap & $2^{\sqrt{2N}}$ Compression -/

/-- Computable syntactic occurrence test for variable `i` in `f`. -/
def hasVar {n : Nat} (i : Fin n) : Formula n → Bool
  | .falsum => false
  | .var j => decide (i = j)
  | .neg g => hasVar i g
  | .conj g₁ g₂ => hasVar i g₁ || hasVar i g₂

/-- `.falsum` contains no variables. -/
@[simp] theorem hasVar_falsum {n : Nat} (i : Fin n) : hasVar i (.falsum : Formula n) = false := rfl
/-- Variable `i` occurs in `.var j` iff `i = j`. -/
@[simp] theorem hasVar_var {n : Nat} (i j : Fin n) : hasVar i (.var j : Formula n) = decide (i = j) := rfl
/-- Variable occurrence is invariant under negation. -/
@[simp] theorem hasVar_neg {n : Nat} (i : Fin n) (g : Formula n) : hasVar i (.neg g) = hasVar i g := rfl
/-- Variable `i` occurs in `.conj g₁ g₂` iff it occurs in `g₁` or `g₂`. -/
@[simp] theorem hasVar_conj {n : Nat} (i : Fin n) (g₁ g₂ : Formula n) :
    hasVar i (.conj g₁ g₂) = (hasVar i g₁ || hasVar i g₂) := rfl

/-- Duplicate-free canonical list of active variables occurring in `f` (`Classical.choice`-free). -/
def activeVarsList {n : Nat} (f : Formula n) : List (Fin n) :=
  (List.finRange n).filter (fun i => hasVar i f)

/-- `activeVarsList f` contains no duplicate variable indices. -/
theorem activeVarsList_nodup {n : Nat} (f : Formula n) : (activeVarsList f).Nodup :=
  (List.nodup_finRange n).filter _

/-- Membership in `activeVarsList f` is equivalent to `hasVar i f = true`. -/
theorem mem_activeVarsList_iff {n : Nat} (f : Formula n) (i : Fin n) :
    i ∈ activeVarsList f ↔ hasVar i f = true := by
  simp only [activeVarsList, List.mem_filter, List.mem_finRange, true_and]

/-- Exact set of variable indices `.var i` syntactically occurring in formula `f` (`Classical.choice`-free). -/
def usedVars {n : Nat} (f : Formula n) : Finset (Fin n) :=
  ⟨↑(activeVarsList f), activeVarsList_nodup f⟩

/-- Membership in `usedVars f` is equivalent to `hasVar i f = true`. -/
theorem mem_usedVars_iff {n : Nat} (f : Formula n) (i : Fin n) :
    i ∈ usedVars f ↔ hasVar i f = true := by
  change i ∈ (↑(activeVarsList f) : Multiset (Fin n)) ↔ _
  rw [Multiset.mem_coe, mem_activeVarsList_iff]

/-- `(usedVars f).card` equals `(activeVarsList f).length`. -/
@[simp] theorem usedVars_card_eq {n : Nat} (f : Formula n) :
    (usedVars f).card = (activeVarsList f).length := rfl

/-- Summation over `usedVars f` equals list summation over `activeVarsList f`. -/
@[simp] theorem usedVars_sum_eq {n : Nat} (f : Formula n) (w : Fin n → Nat) :
    (usedVars f).sum w = ((activeVarsList f).map w).sum := rfl

private theorem list_sum_map_filter_or_le {α : Type} (p₁ p₂ : α → Bool) (w : α → Nat) :
    ∀ xs : List α,
      ((xs.filter (fun x => p₁ x || p₂ x)).map w).sum ≤
        ((xs.filter p₁).map w).sum + ((xs.filter p₂).map w).sum
  | [] => Nat.zero_le _
  | x :: xs => by
      have ih := list_sum_map_filter_or_le p₁ p₂ w xs
      cases h₁ : p₁ x <;> cases h₂ : p₂ x <;>
        simp only [List.filter_cons, h₁, h₂, Bool.true_or, Bool.false_or, Bool.or_false,
          List.map_cons, List.sum_cons, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem list_filter_eq_nil_of_forall {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.filter_cons, h x List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
        list_filter_eq_nil_of_forall p xs fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem list_sum_map_filter_eq_var_le {n : Nat} (j : Fin n) (w : Fin n → Nat) :
    ∀ xs : List (Fin n), xs.Nodup →
      ((xs.filter (fun i => decide (i = j))).map w).sum ≤ w j
  | [], _ => Nat.zero_le _
  | x :: xs, hnd => by
      obtain ⟨hx_notin, hxs_nd⟩ := List.nodup_cons.mp hnd
      if hxj : x = j then
        subst hxj
        have hzero : xs.filter (fun i => decide (i = x)) = [] :=
          list_filter_eq_nil_of_forall _ xs fun y hy =>
            decide_eq_false fun heq => hx_notin (heq ▸ hy)
        simp only [List.filter_cons, decide_true, ↓reduceIte, hzero, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.le_refl]
      else
        simpa only [List.filter_cons, decide_eq_false hxj, Bool.false_eq_true, ↓reduceIte] using
          list_sum_map_filter_eq_var_le j w xs hxs_nd

private theorem varCost_list_le_encodeBody_length {n : Nat} (f : Formula n) :
    ∀ xs : List (Fin n), xs.Nodup →
      ((xs.filter (fun i => hasVar i f)).map (fun i => 4 + i.val)).sum ≤ (encodeBody f).length := by
  induction f with
  | falsum =>
      intro xs _
      simp only [hasVar_falsum, list_filter_eq_nil_of_forall _ xs fun _ _ => rfl,
        List.map_nil, List.sum_nil, Nat.zero_le]
  | var j =>
      intro xs hnd
      have h := list_sum_map_filter_eq_var_le j (fun i => 4 + i.val) xs hnd
      simp only [hasVar_var, encodeBody, List.length_append, List.length_cons, List.length_nil,
        unary_length]
      clear * - h; omega
  | neg g ih =>
      intro xs hnd
      have h := ih xs hnd
      simp only [hasVar_neg, encodeBody, List.length_append, List.length_cons, List.length_nil]
      clear * - h; omega
  | conj g₁ g₂ ih₁ ih₂ =>
      intro xs hnd
      have h₁ := ih₁ xs hnd
      have h₂ := ih₂ xs hnd
      have hu := list_sum_map_filter_or_le (fun i => hasVar i g₁) (fun i => hasVar i g₂)
        (fun i => 4 + i.val) xs
      simp only [hasVar_conj, encodeBody, List.length_append, List.length_cons, List.length_nil]
      clear * - h₁ h₂ hu; omega

/-- Each distinct variable `i ∈ usedVars f` contributes at least one unary-encoded occurrence of
bit-length `4 + i.val` to `encodeBody f` (`Classical.choice`-free). -/
theorem varCost_sum_le_encodeBody_length {n : Nat} (f : Formula n) :
    (usedVars f).sum (fun i => 4 + i.val) ≤ (encodeBody f).length :=
  varCost_list_le_encodeBody_length f (List.finRange n) (List.nodup_finRange n)

private theorem list_mem_erase_of_ne' {α : Type} [DecidableEq α] :
    ∀ (xs : List α) {a x : α}, x ≠ a → x ∈ xs → x ∈ xs.erase a
  | [], _, _, _, h => False.elim (List.not_mem_nil h)
  | y :: ys, a, x, hne, hmem => by
      if hya : y = a then
        subst hya
        simpa only [List.erase_cons_head] using
          (List.mem_cons.mp hmem).resolve_left hne
      else
        simp only [List.erase_cons, beq_false_of_ne hya, Bool.false_eq_true, ↓reduceIte]
        exact (List.mem_cons.mp hmem).elim (fun h => h ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem y (list_mem_erase_of_ne' ys hne h))

private theorem list_length_erase_of_mem' {α : Type} [DecidableEq α] :
    ∀ (xs : List α) {a : α}, a ∈ xs → (xs.erase a).length + 1 = xs.length
  | [], _, h => False.elim (List.not_mem_nil h)
  | y :: ys, a, hmem => by
      if hya : y = a then
        subst hya; simp only [List.erase_cons_head, List.length_cons]
      else
        have hmem' := (List.mem_cons.mp hmem).resolve_left (Ne.symm hya)
        simp only [List.erase_cons, beq_false_of_ne hya, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, list_length_erase_of_mem' ys hmem']

private theorem list_not_mem_erase_of_nodup' {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {a : α}, xs.Nodup → a ∉ xs.erase a
  | [], _, _ => List.not_mem_nil
  | y :: ys, a, hnd => by
      obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
      if hya : y = a then
        subst hya; simpa only [List.erase_cons_head] using hy
      else
        simp only [List.erase_cons, beq_false_of_ne hya, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        exact fun h => h.elim (fun heq => hya heq.symm) (list_not_mem_erase_of_nodup' hys)

private theorem list_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l u : List α}, l.Nodup → (∀ x ∈ l, x ∈ u) → l.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, u, hnd, hsub => by
      obtain ⟨ha_notin, htl_nd⟩ := List.nodup_cons.mp hnd
      have ih := list_nodup_length_le_of_subset htl_nd (u := u.erase a) fun x hx =>
        list_mem_erase_of_ne' u (fun heq => ha_notin (heq ▸ hx)) (hsub x (List.mem_cons_of_mem a hx))
      have herase := list_length_erase_of_mem' u (hsub a List.mem_cons_self)
      rw [List.length_cons, ← herase]; exact Nat.succ_le_succ ih

private theorem list_sum_erase_add :
    ∀ (l : List Nat) (a : Nat), a ∈ l → (l.erase a).sum + a = l.sum
  | [], _, h => False.elim (List.not_mem_nil h)
  | x :: xs, a, h => by
      if hxa : x = a then
        subst hxa; simp only [List.erase_cons_head, List.sum_cons, Nat.add_comm]
      else
        have ih := list_sum_erase_add xs a ((List.mem_cons.mp h).resolve_left (Ne.symm hxa))
        simp only [List.erase_cons, beq_false_of_ne hxa, ↓reduceIte, List.sum_cons, Bool.false_eq_true]
        rw [Nat.add_assoc, ih]

private theorem list_nodup_length_mul_pred_le_two_mul_sum :
    ∀ N : Nat, ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < N) →
      l.length * (l.length - 1) ≤ 2 * l.sum
  | 0, [], _, _ => Nat.zero_le _
  | 0, a :: _, _, hlt => False.elim (Nat.not_lt_zero a (hlt a List.mem_cons_self))
  | N + 1, l, hnd, hlt => by
      if hN : N ∈ l then
        let l' := l.erase N
        have hnd' : l'.Nodup := hnd.erase N
        have hlt' : ∀ x ∈ l', x < N := fun x hx =>
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hlt x (List.mem_of_mem_erase hx)))
            (fun heq => list_not_mem_erase_of_nodup' hnd (heq ▸ hx))
        have ih := list_nodup_length_mul_pred_le_two_mul_sum N l' hnd' hlt'
        have hlen : l.length = l'.length + 1 := (list_length_erase_of_mem' l hN).symm
        have hleN : l'.length ≤ N := by
          simpa only [List.length_range] using list_nodup_length_le_of_subset hnd'
            (u := List.range N) (fun x hx => List.mem_range.mpr (hlt' x hx))
        have hsum : l'.sum + N = l.sum := list_sum_erase_add l N hN
        have hmul : (l'.length + 1) * l'.length = l'.length * (l'.length - 1) + 2 * l'.length := by
          cases l'.length with
          | zero => rfl
          | succ c => rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ, Nat.add_assoc, ← Nat.two_mul]
        rw [hlen, Nat.add_sub_cancel, hmul, ← hsum]; clear * - ih hleN; omega
      else
        exact list_nodup_length_mul_pred_le_two_mul_sum N l hnd fun x hx =>
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hlt x hx)) (fun heq => hN (heq ▸ hx))

private theorem list_nodup_map_fin_val {n : Nat} :
    ∀ xs : List (Fin n), xs.Nodup → (xs.map Fin.val).Nodup
  | [], _ => List.nodup_nil
  | _ :: xs, hnd => by
      obtain ⟨hx_notin, hxs_nd⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, list_nodup_map_fin_val xs hxs_nd⟩
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
      exact hx_notin ((Fin.ext hyx).symm ▸ hy)

private theorem list_sum_map_four_add_fin_val {n : Nat} :
    ∀ xs : List (Fin n),
      (xs.map (fun i => 4 + i.val)).sum = 4 * xs.length + (xs.map Fin.val).sum
  | [] => rfl
  | _ :: xs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, list_sum_map_four_add_fin_val xs]
      omega

/-- Constructive quadratic bit-cost bound for `encodeBody` (`Classical.choice`-free):
`m * (m + 7) ≤ 2 * (encodeBody f).length` where `m = (usedVars f).card`. -/
theorem usedVars_card_mul_add_seven_le_two_mul_encodeBody_length {n : Nat} (f : Formula n) :
    (usedVars f).card * ((usedVars f).card + 7) ≤ 2 * (encodeBody f).length := by
  let xs := activeVarsList f
  have hlt : ∀ x ∈ xs.map Fin.val, x < n := fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact i.isLt
  have hpred := list_nodup_length_mul_pred_le_two_mul_sum n (xs.map Fin.val)
    (list_nodup_map_fin_val xs (activeVarsList_nodup f)) hlt
  rw [List.length_map] at hpred
  have hcost := list_sum_map_four_add_fin_val xs
  have hbody : (xs.map (fun i => 4 + i.val)).sum ≤ (encodeBody f).length :=
    varCost_sum_le_encodeBody_length f
  have hmul : xs.length * (xs.length + 7) = 8 * xs.length + xs.length * (xs.length - 1) := by
    cases xs.length with
    | zero => rfl
    | succ c => rw [Nat.add_sub_cancel, Nat.add_assoc, Nat.add_comm 1 7, Nat.mul_add, Nat.mul_comm _ 8, Nat.add_comm]
  change xs.length * (xs.length + 7) ≤ 2 * (encodeBody f).length
  rw [hmul]; clear * - hpred hcost hbody; omega

/-- Constructive square bit-cost bound for `encodeBody` (`Classical.choice`-free):
`(usedVars f).card ^ 2 ≤ 2 * |encodeBody f|`. -/
theorem usedVars_card_sq_le_two_mul_encodeBody_length {n : Nat} (f : Formula n) :
    (usedVars f).card ^ 2 ≤ 2 * (encodeBody f).length :=
  Nat.le_trans (Nat.pow_two _ ▸ Nat.mul_le_mul_left _ (Nat.le_add_right _ 7))
    (usedVars_card_mul_add_seven_le_two_mul_encodeBody_length f)

/-- Constructive square bit-cost bound for `encodeFormula` (`Classical.choice`-free):
`(usedVars f).card ^ 2 ≤ 2 * (encodeFormula f).length`. -/
theorem usedVars_card_sq_le_two_mul_encodeFormula_length {n : Nat} (f : Formula n) :
    (usedVars f).card ^ 2 ≤ 2 * (encodeFormula f).length := by
  have h := usedVars_card_sq_le_two_mul_encodeBody_length f
  rw [encodeFormula, List.length_append, unary_length]; omega

/-- Constructive integer floor square root (`Classical.choice`-free). -/
def floorSqrtDown (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ n then k + 1 else floorSqrtDown n k

/-- Constructive integer floor square root `floorSqrt n := floorSqrtDown n n`. -/
def floorSqrt (n : Nat) : Nat := floorSqrtDown n n

/-- Every downward candidate `floorSqrtDown n k` satisfies `floorSqrtDown n k ^ 2 ≤ n`. -/
theorem floorSqrtDown_sq_le (n : Nat) : ∀ k : Nat, floorSqrtDown n k ^ 2 ≤ n
  | 0 => Nat.zero_le _
  | k + 1 => by
      unfold floorSqrtDown
      split_ifs with h
      · simpa only [Nat.pow_two] using h
      · exact floorSqrtDown_sq_le n k

/-- `floorSqrt n ^ 2 ≤ n`. -/
theorem floorSqrt_sq_le (n : Nat) : floorSqrt n ^ 2 ≤ n :=
  floorSqrtDown_sq_le n n

/-- Maximality of `floorSqrtDown n k`: any `a ≤ k` with `a ^ 2 ≤ n` satisfies `a ≤ floorSqrtDown n k`. -/
theorem le_floorSqrtDown_of_sq_le (n a : Nat) :
    ∀ k : Nat, a ≤ k → a ^ 2 ≤ n → a ≤ floorSqrtDown n k
  | 0, hak, _ => by omega
  | k + 1, hak, hsq => by
      unfold floorSqrtDown
      split_ifs with h
      · exact hak
      · have hne : a ≠ k + 1 := fun heq => h (by subst heq; simpa only [Nat.pow_two] using hsq)
        exact le_floorSqrtDown_of_sq_le n a k (by omega) hsq

/-- Maximality of `floorSqrt n`: `a ^ 2 ≤ n → a ≤ floorSqrt n`. -/
theorem le_floorSqrt_of_sq_le {n a : Nat} (hsq : a ^ 2 ≤ n) : a ≤ floorSqrt n := by
  have han : a ≤ n := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ k =>
        have h1 := Nat.le_mul_self (k + 1)
        rw [Nat.pow_two] at hsq; omega
  exact le_floorSqrtDown_of_sq_le n a n han hsq

/-- `floorSqrt n` equals standard `Nat.sqrt n`. -/
theorem floorSqrt_eq_nat_sqrt (n : Nat) : floorSqrt n = Nat.sqrt n := by
  have hle : floorSqrt n ≤ Nat.sqrt n :=
    Nat.le_sqrt.mpr (by rw [← Nat.pow_two]; exact floorSqrt_sq_le n)
  have hge : Nat.sqrt n ≤ floorSqrt n :=
    le_floorSqrt_of_sq_le (by rw [Nat.pow_two]; exact Nat.sqrt_le n)
  omega

/-- Active variable count is bounded by `floorSqrt (2 * (encodeFormula f).length)`. -/
theorem usedVars_card_le_floorSqrt_encodeFormula_length {n : Nat} (f : Formula n) :
    (usedVars f).card ≤ floorSqrt (2 * (encodeFormula f).length) :=
  le_floorSqrt_of_sq_le (usedVars_card_sq_le_two_mul_encodeFormula_length f)

/-- Active variable count is bounded by `Nat.sqrt (2 * (encodeFormula f).length)`. -/
theorem usedVars_card_le_sqrt_encodeFormula_length {n : Nat} (f : Formula n) :
    (usedVars f).card ≤ Nat.sqrt (2 * (encodeFormula f).length) := by
  rw [← floorSqrt_eq_nat_sqrt]
  exact usedVars_card_le_floorSqrt_encodeFormula_length f

/-- Semantic locality on `activeVarsList` (`Classical.choice`-free). -/
theorem eval_eq_of_eq_on_activeVars {n : Nat} :
    ∀ (f : Formula n) {u v : Assignment n},
      (∀ i ∈ activeVarsList f, u i = v i) → f.eval u = f.eval v
  | .falsum, _, _, _ => rfl
  | .var i, _, _, h =>
      h i ((mem_activeVarsList_iff (.var i) i).mpr (decide_eq_true rfl))
  | .neg g, _, _, h =>
      congrArg Bool.not (eval_eq_of_eq_on_activeVars g fun i hi =>
        h i ((mem_activeVarsList_iff (.neg g) i).mpr ((mem_activeVarsList_iff g i).mp hi)))
  | .conj g₁ g₂, _, _, h =>
      congrArg₂ Bool.and
        (eval_eq_of_eq_on_activeVars g₁ fun i hi =>
          h i ((mem_activeVarsList_iff (.conj g₁ g₂) i).mpr
            (Bool.or_eq_true_iff.mpr (Or.inl ((mem_activeVarsList_iff g₁ i).mp hi)))))
        (eval_eq_of_eq_on_activeVars g₂ fun i hi =>
          h i ((mem_activeVarsList_iff (.conj g₁ g₂) i).mpr
            (Bool.or_eq_true_iff.mpr (Or.inr ((mem_activeVarsList_iff g₂ i).mp hi)))))

/-- Semantic locality on `usedVars f`: two assignments agreeing on `usedVars f`
evaluate `f` identically. -/
theorem eval_eq_of_eq_on_usedVars {n : Nat} (f : Formula n) {u v : Assignment n}
    (h : ∀ i ∈ usedVars f, u i = v i) : f.eval u = f.eval v :=
  eval_eq_of_eq_on_activeVars f fun i hi =>
    h i ((mem_usedVars_iff f i).mpr ((mem_activeVarsList_iff f i).mp hi))

/-- Syntactic subformula containment `Subformula g f`. -/
inductive Subformula {n : Nat} : Formula n → Formula n → Prop
  | refl (f : Formula n) : Subformula f f
  | neg {g f : Formula n} : Subformula g f → Subformula g (.neg f)
  | conjLeft {g f₁ : Formula n} (f₂ : Formula n) : Subformula g f₁ → Subformula g (.conj f₁ f₂)
  | conjRight (f₁ : Formula n) {g f₂ : Formula n} : Subformula g f₂ → Subformula g (.conj f₁ f₂)

/-- Every active variable of a subformula `g` of `f` is active in `f`. -/
theorem activeVars_subset_of_subformula {n : Nat} {g f : Formula n} (h : Subformula g f) :
    ∀ i ∈ activeVarsList g, i ∈ activeVarsList f := by
  induction h with
  | refl => exact fun _ hi => hi
  | neg _ ih =>
      exact fun i hi => (mem_activeVarsList_iff _ i).mpr ((mem_activeVarsList_iff _ i).mp (ih i hi))
  | conjLeft _ _ ih =>
      exact fun i hi => (mem_activeVarsList_iff _ i).mpr
        (Bool.or_eq_true_iff.mpr (Or.inl ((mem_activeVarsList_iff _ i).mp (ih i hi))))
  | conjRight _ _ ih =>
      exact fun i hi => (mem_activeVarsList_iff _ i).mpr
        (Bool.or_eq_true_iff.mpr (Or.inr ((mem_activeVarsList_iff _ i).mp (ih i hi))))

/-- `Finset` form of `activeVars_subset_of_subformula`. -/
theorem usedVars_subset_of_subformula {n : Nat} {g f : Formula n} (h : Subformula g f) :
    ∀ i ∈ usedVars g, i ∈ usedVars f := fun i hi => by
  rw [mem_usedVars_iff] at hi ⊢
  exact (mem_activeVarsList_iff f i).mp
    (activeVars_subset_of_subformula h i ((mem_activeVarsList_iff g i).mpr hi))

/-- Restriction of an assignment `env` to the active variables of `f`. -/
def restrictToActive {n : Nat} (f : Formula n) (env : Assignment n) : Word :=
  (activeVarsList f).map env

/-- `restrictToActive f env` has length `(usedVars f).card`. -/
theorem restrictToActive_length {n : Nat} (f : Formula n) (env : Assignment n) :
    (restrictToActive f env).length = (usedVars f).card := by
  simp only [restrictToActive, List.length_map, usedVars_card_eq]

private theorem map_eq_map_forall {α β : Type} {f₁ f₂ : α → β} :
    ∀ {xs : List α}, xs.map f₁ = xs.map f₂ → ∀ x ∈ xs, f₁ x = f₂ x
  | [], _, _, h => False.elim (List.not_mem_nil h)
  | _ :: _, hmap, _, hx => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      exact (List.mem_cons.mp hx).elim (fun h => h ▸ hmap.1) (map_eq_map_forall hmap.2 _)

/-- Assignments with identical `restrictToActive f` agree on every subformula `g` of `f`. -/
theorem eval_eq_of_restrictToActive_eq {n : Nat} (f : Formula n) {u v : Assignment n}
    (h : restrictToActive f u = restrictToActive f v) :
    ∀ {g : Formula n}, Subformula g f → g.eval u = g.eval v := fun hg =>
  eval_eq_of_eq_on_activeVars _ fun i hi =>
    map_eq_map_forall h i (activeVars_subset_of_subformula hg i hi)

private theorem nodup_restrict_of_pairwise {n : Nat} (f : Formula n) :
    ∀ envs : List (Assignment n),
      envs.Pairwise (fun u v => ∃ g, Subformula g f ∧ g.eval u ≠ g.eval v) →
      (envs.map (restrictToActive f)).Nodup
  | [], _ => List.nodup_nil
  | _ :: rest, hp => by
      obtain ⟨hu, hrest⟩ := List.pairwise_cons.mp hp
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_restrict_of_pairwise f rest hrest⟩
      obtain ⟨v, hv, huv⟩ := List.mem_map.mp hmem
      obtain ⟨g, hg, hne⟩ := hu v hv
      exact hne (eval_eq_of_restrictToActive_eq f huv.symm hg)

private theorem mem_wordsOfLen_of_length :
    ∀ (m : Nat) (w : Word), w.length = m → w ∈ wordsOfLen m
  | 0, [], _ => List.mem_cons_self
  | 0, _ :: _, h => by cases h
  | _ + 1, [], h => by cases h
  | m + 1, false :: tl, h =>
      List.mem_append_left _ (List.mem_map_of_mem (mem_wordsOfLen_of_length m tl (Nat.succ.inj h)))
  | m + 1, true :: tl, h =>
      List.mem_append_right _ (List.mem_map_of_mem (mem_wordsOfLen_of_length m tl (Nat.succ.inj h)))

/-- Any family of assignments that induce pairwise distinct semantic behaviors on `f` (or its
subformulas) has cardinality bounded constructively by `2 ^ (usedVars f).card ≤ 2 ^ floorSqrt (2 |encodeFormula f|)`
(`Classical.choice`-free). -/
theorem fooling_environments_card_le {n : Nat} (f : Formula n) (envs : List (Assignment n))
    (hdist : envs.Pairwise (fun u v => ∃ g, Subformula g f ∧ g.eval u ≠ g.eval v)) :
    envs.length ≤ 2 ^ (usedVars f).card ∧
      envs.length ≤ 2 ^ floorSqrt (2 * (encodeFormula f).length) := by
  have hsub : ∀ w ∈ envs.map (restrictToActive f), w ∈ wordsOfLen (usedVars f).card := fun w hw => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    exact mem_wordsOfLen_of_length _ _ (restrictToActive_length f u)
  have hle1 : envs.length ≤ 2 ^ (usedVars f).card := by
    have hlen := list_nodup_length_le_of_subset (nodup_restrict_of_pairwise f envs hdist) hsub
    rwa [List.length_map, wordsOfLen_length] at hlen
  exact ⟨hle1, Nat.le_trans hle1
    (Nat.pow_le_pow_right Nat.zero_lt_two (usedVars_card_le_floorSqrt_encodeFormula_length f))⟩

/-- `Nat.sqrt` form of `fooling_environments_card_le`. -/
theorem fooling_environments_card_le_sqrt {n : Nat} (f : Formula n) (envs : List (Assignment n))
    (hdist : envs.Pairwise (fun u v => ∃ g, Subformula g f ∧ g.eval u ≠ g.eval v)) :
    envs.length ≤ 2 ^ Nat.sqrt (2 * (encodeFormula f).length) := by
  rw [← floorSqrt_eq_nat_sqrt]
  exact (fooling_environments_card_le f envs hdist).2

private theorem pow2_log2_le_self (n : Nat) (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [Nat.log2_def]; split_ifs with h
      · rw [Nat.pow_succ, Nat.mul_comm _ 2]
        exact Nat.le_trans (Nat.mul_le_mul_left 2 (ih (n / 2)
          (Nat.div_lt_self hn Nat.one_lt_two) (Nat.div_pos h Nat.zero_lt_two))) (Nat.mul_div_le n 2)
      · exact hn

/-- Exact 1-cut crossing-sequence entropy cap (`Classical.choice`-free): across **any**
syntactic decomposition `encodeFormula f = left ++ mid ++ right` with spacer width
`W = mid.length ≤ N` (`N = |encodeFormula f|`) and program size `Q ≥ 1`, any crossing bound of
length `K` reaching `K * log₂(Q + 1) ≥ √(2N)` already yields `2 * W * (Q + 1)^K ≥ 2^(usedVars f).card`,
capping single-cut crossing lower bounds at `O(N^{3/2} / log₂ |p|)`. -/
theorem one_cut_crossing_entropy_cap_constructive {n : Nat} (f : Formula n) {left mid right : Word}
    (hcut : encodeFormula f = left ++ mid ++ right) {Q K : Nat}
    (hW_pos : 0 < mid.length) (_hQ_pos : 0 < Q)
    (hK : floorSqrt (2 * (encodeFormula f).length) ≤ K * Nat.log2 (Q + 1)) :
    mid.length ≤ (encodeFormula f).length ∧
      2 ^ (usedVars f).card ≤ 2 * mid.length * (Q + 1) ^ K ∧
      mid.length * floorSqrt (2 * (encodeFormula f).length) ≤
        (encodeFormula f).length * floorSqrt (2 * (encodeFormula f).length) := by
  have hW_le : mid.length ≤ (encodeFormula f).length := by
    rw [hcut, List.length_append, List.length_append]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hPowQ : 2 ^ (usedVars f).card ≤ (Q + 1) ^ K := by
    calc
      2 ^ (usedVars f).card ≤ 2 ^ (K * Nat.log2 (Q + 1)) :=
        Nat.pow_le_pow_right Nat.zero_lt_two
          (Nat.le_trans (usedVars_card_le_floorSqrt_encodeFormula_length f) hK)
      _ = (2 ^ Nat.log2 (Q + 1)) ^ K := by rw [Nat.mul_comm K _, Nat.pow_mul]
      _ ≤ (Q + 1) ^ K := Nat.pow_le_pow_left (pow2_log2_le_self (Q + 1) (Nat.succ_pos Q)) K
  have hKeyGe : (Q + 1) ^ K ≤ 2 * mid.length * (Q + 1) ^ K := by
    nth_rw 1 [← Nat.one_mul ((Q + 1) ^ K)]
    exact Nat.mul_le_mul_right ((Q + 1) ^ K)
      (Nat.le_trans hW_pos (Nat.le_mul_of_pos_left mid.length Nat.zero_lt_two))
  exact ⟨hW_le, Nat.le_trans hPowQ hKeyGe, Nat.mul_le_mul_right _ hW_le⟩

/-- `Nat.sqrt` form of `one_cut_crossing_entropy_cap_constructive`. -/
theorem one_cut_crossing_entropy_cap {n : Nat} (f : Formula n) {left mid right : Word}
    (hcut : encodeFormula f = left ++ mid ++ right) {Q K : Nat}
    (hW_pos : 0 < mid.length) (hQ_pos : 0 < Q)
    (hK : Nat.sqrt (2 * (encodeFormula f).length) ≤ K * Nat.log2 (Q + 1)) :
    mid.length ≤ (encodeFormula f).length ∧
      2 ^ (usedVars f).card ≤ 2 * mid.length * (Q + 1) ^ K ∧
      mid.length * Nat.sqrt (2 * (encodeFormula f).length) ≤
        (encodeFormula f).length * Nat.sqrt (2 * (encodeFormula f).length) := by
  rw [← floorSqrt_eq_nat_sqrt] at hK ⊢
  exact one_cut_crossing_entropy_cap_constructive f hcut hW_pos hQ_pos hK

/-- Executable recursive enumerator over a list of active variables, keeping all other variables
fixed to `env`. -/
def evalOverVars {n : Nat} (f : Formula n) (env : Assignment n) : List (Fin n) → Bool
  | [] => f.eval env
  | i :: rest =>
      evalOverVars f (fun j => if j = i then false else env j) rest ||
      evalOverVars f (fun j => if j = i then true else env j) rest

/-- Exact number of leaf `Formula.eval` calls made by `evalOverVars`. -/
def evalOverVarsCount {n : Nat} : List (Fin n) → Nat
  | [] => 1
  | _ :: rest => evalOverVarsCount rest + evalOverVarsCount rest

/-- `evalOverVarsCount xs` equals `2 ^ xs.length`. -/
theorem evalOverVarsCount_eq {n : Nat} (xs : List (Fin n)) :
    evalOverVarsCount xs = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => rw [evalOverVarsCount, List.length_cons, ih, Nat.pow_succ, Nat.mul_two]

private theorem eval_congr {n : Nat} (f : Formula n) {u v : Assignment n}
    (h : ∀ i, u i = v i) : f.eval u = f.eval v :=
  eval_eq_of_eq_on_activeVars f fun i _ => h i

/-- `evalOverVars f env xs = true` iff `f` is satisfied by some assignment agreeing with `env` outside `xs`. -/
theorem evalOverVars_eq_true_iff {n : Nat} (f : Formula n) :
    ∀ (xs : List (Fin n)) (env : Assignment n),
      evalOverVars f env xs = true ↔
        ∃ a : Assignment n, (∀ i, i ∉ xs → a i = env i) ∧ f.eval a = true
  | [], env =>
      ⟨fun h => ⟨env, fun _ _ => rfl, h⟩,
       fun ⟨a, ha, hfa⟩ => by
         dsimp only [evalOverVars]
         rwa [← eval_congr f fun i => ha i List.not_mem_nil]⟩
  | i :: rest, env => by
      simp only [evalOverVars, Bool.or_eq_true_iff, evalOverVars_eq_true_iff f rest]
      have hfwd : ∀ (b : Bool) (a : Assignment n),
          (∀ j, j ∉ rest → a j = if j = i then b else env j) →
          ∀ j, j ∉ i :: rest → a j = env j := fun b a ha j hj => by
        have hjne : j ≠ i := fun heq => hj (heq ▸ List.mem_cons_self)
        simpa only [hjne, ↓reduceIte] using ha j fun hm => hj (List.mem_cons_of_mem i hm)
      have hbwd : ∀ (a : Assignment n), (∀ j, j ∉ i :: rest → a j = env j) →
          ∀ j, j ∉ rest → a j = if j = i then a i else env j := fun a ha j hj => by
        if hji : j = i then
          subst hji; simp only [↓reduceIte]
        else
          simpa only [hji, ↓reduceIte] using
            ha j fun hm => (List.mem_cons.mp hm).elim hji hj
      constructor
      · rintro (⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩)
        · exact ⟨a, hfwd false a ha, hfa⟩
        · exact ⟨a, hfwd true a ha, hfa⟩
      · rintro ⟨a, ha, hfa⟩
        have hstep := hbwd a ha
        cases hai : a i
        · exact Or.inl ⟨a, by simpa only [hai] using hstep, hfa⟩
        · exact Or.inr ⟨a, by simpa only [hai] using hstep, hfa⟩

/-- Executable compressed SAT solver enumerating ONLY the `2 ^ (usedVars f).card ≤ 2 ^ √(2N)`
active-variable assignments (fixing unused variables to `false`). -/
def satActiveVars {n : Nat} (f : Formula n) : Bool :=
  evalOverVars f (fun _ => false) (activeVarsList f)

/-- `satActiveVars f = true` iff `FiniteSearch.Satisfiable f`. -/
theorem satActiveVars_eq_true_iff_satisfiable {n : Nat} (f : Formula n) :
    satActiveVars f = true ↔ FiniteSearch.Satisfiable f := by
  unfold satActiveVars
  rw [evalOverVars_eq_true_iff]
  refine ⟨fun ⟨a, _, hfa⟩ => ⟨a, hfa⟩, fun ⟨a, hfa⟩ =>
    ⟨fun i => cond (hasVar i f) (a i) false, fun i hi => ?_, ?_⟩⟩
  · change cond (hasVar i f) (a i) false = false
    cases hv : hasVar i f with
    | false => rfl
    | true => exact False.elim (hi ((mem_activeVarsList_iff f i).mpr hv))
  · exact (eval_eq_of_eq_on_activeVars f fun i hi => by
      rw [(mem_activeVarsList_iff f i).mp hi]; rfl).trans hfa

/-- Exact constructive equivalence `satActiveVars f = FiniteSearch.sat f` (`Classical.choice`-free). -/
theorem satActiveVars_eq_sat {n : Nat} (f : Formula n) :
    satActiveVars f = FiniteSearch.sat f :=
  Bool.eq_iff_iff.mpr
    ((satActiveVars_eq_true_iff_satisfiable f).trans (FiniteSearch.sat_iff_satisfiable f).symm)

/-- Constructive subexponential `2 ^ √(2N)` SAT witness compression (`Classical.choice`-free). -/
theorem subexponential_active_var_sat {n : Nat} (f : Formula n) :
    satActiveVars f = FiniteSearch.sat f ∧
      evalOverVarsCount (activeVarsList f) = 2 ^ (usedVars f).card ∧
      evalOverVarsCount (activeVarsList f) ≤ 2 ^ floorSqrt (2 * (encodeFormula f).length) := by
  rw [evalOverVarsCount_eq, ← usedVars_card_eq]
  exact ⟨satActiveVars_eq_sat f, rfl,
    Nat.pow_le_pow_right Nat.zero_lt_two (usedVars_card_le_floorSqrt_encodeFormula_length f)⟩

/-- `Nat.sqrt` form of `subexponential_active_var_sat`. -/
theorem subexponential_active_var_sat_nat_sqrt {n : Nat} (f : Formula n) :
    satActiveVars f = FiniteSearch.sat f ∧
      satWord (encodeFormula f) = satActiveVars f ∧
      evalOverVarsCount (activeVarsList f) = 2 ^ (usedVars f).card ∧
      evalOverVarsCount (activeVarsList f) ≤ 2 ^ Nat.sqrt (2 * (encodeFormula f).length) := by
  have h := subexponential_active_var_sat f
  rw [← floorSqrt_eq_nat_sqrt]
  exact ⟨h.1, by rw [satWord_encodeFormula, satActiveVars_eq_sat], h.2.1, h.2.2⟩

/-! ## Section 2: White-Box `compileTableauWord` Diagonalization & Degree-6 Blowup -/

/-- Fuel monotonicity for `BinaryMachine.evaluate`: once a program halts within `t₁` steps,
any budget `t₂ ≥ t₁` returns the same halting output. -/
theorem evaluate_mono {p : Program} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (h : evaluate p x t₁ = some b) : evaluate p x t₂ = some b := by
  rw [evaluate_spec] at h ⊢
  obtain ⟨t, ht, final, hex, ho⟩ := h
  exact ⟨t, Nat.le_trans ht hle, final, hex, ho⟩

/-- Fuel monotonicity for `BinaryMachine.evalCode`. -/
theorem evalCode_mono {e : Nat} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (h : evalCode e x t₁ = some b) : evalCode e x t₂ = some b :=
  evaluate_mono hle h

/-- Exact time-bounded decidability on `BinaryMachine`. -/
def DecidesInTime (p : Program) (L : Word → Bool) (T : Nat → Nat) : Prop :=
  ∀ x : Word, evaluate p x (T x.length) = some (L x)

/-- Polynomial-time decidability on `BinaryMachine` of fixed degree `k`. -/
def InTimePoly (k : Nat) (L : Word → Bool) : Prop :=
  ∃ (p : Program) (c : Nat), DecidesInTime p L (fun n => c * (n + 1) ^ k)

/-- Nondeterministic `BinaryMachine` verification with explicit witness-length function `m`
and verifier step-budget function `T`. -/
def VerifiesInNTime (p_V : Program) (L : Word → Bool) (m T : Nat → Nat) : Prop :=
  ∀ x : Word, L x = true ↔
    ∃ w : Word, w.length = m x.length ∧ evaluate p_V (x ++ w) (T x.length) = some true

/-- White-box Cook–Levin reduction compiling a nondeterministic verifier `(p_V, m, T)` into a
`SATCertificate` instance via `compileTableauWord`. -/
def tableauReduce (p_V : Program) (m T : Nat → Nat) (x : Word) : Word :=
  compileTableauWord p_V x (m x.length) (T x.length)

/-- Exact Cook–Levin correctness: `satWord (tableauReduce p_V m T x) = L x` for any verifier `VerifiesInNTime p_V L m T`. -/
theorem tableauReduce_correct {p_V : Program} {L : Word → Bool} {m T : Nat → Nat}
    (hV : VerifiesInNTime p_V L m T) (x : Word) :
    satWord (tableauReduce p_V m T x) = L x :=
  Bool.eq_iff_iff.mpr ((satWord_compileTableauWord_iff p_V x _ _).trans (hV x).symm)

/-- `tableauReduce p_V m T` is primitive recursive whenever `m` and `T` are primitive recursive. -/
theorem tableauReduce_primrec (p_V : Program) {m T : Nat → Nat}
    (hm : Primrec m) (hT : Primrec T) : Primrec (tableauReduce p_V m T) :=
  (compileTableauWord_primrec.comp
    ((Primrec.const p_V).pair (Primrec.id.pair
      ((hm.comp Primrec.list_length).pair (hT.comp Primrec.list_length))))).of_eq fun _ => rfl

/-- Degree-6 bit-length upper bound on `tableauReduce p_V m T x`. -/
theorem tableauReduce_length_le (p_V : Program) (m T : Nat → Nat) (x : Word) :
    (tableauReduce p_V m T x).length ≤
      91000000 * (p_V.length + x.length + m x.length + T x.length + 1) ^ 6 :=
  compileTableauWord_length_le p_V x (m x.length) (T x.length)

/-! ### Exact Quadratic-in-`T` Lower Bound on `SATCertificate.compileTableauWord` -/

private theorem emitMapRange_len_ge {α : Type} (step : α → List BGate × Nat → List BGate × Nat)
    (ctx : α) (hstep : ∀ gs i, gs.length ≤ (step ctx (gs, i)).1.length) :
    ∀ (gs₀ : List BGate) (k : Nat),
      gs₀.length ≤ (emitMapRange step ctx gs₀ k).1.length ∧
        (emitMapRange step ctx gs₀ k).2.length = k
  | gs₀, 0 => ⟨Nat.le_refl _, rfl⟩
  | gs₀, k + 1 => by
      have ih := emitMapRange_len_ge step ctx hstep gs₀ k
      refine ⟨Nat.le_trans ih.1 (hstep (emitMapRange step ctx gs₀ k).1 k), ?_⟩
      simp only [emitMapRange, List.length_append, List.length_singleton, ih.2]

private theorem emitMapRange_dotAndStep_len (ctx : (Nat × Nat) × (List Nat × List Nat)) :
    ∀ (gs₀ : List BGate) (K : Nat),
      (emitMapRange dotAndStep ctx gs₀ K).1.length = gs₀.length + K ∧
        (emitMapRange dotAndStep ctx gs₀ K).2.length = K
  | _, 0 => ⟨rfl, rfl⟩
  | gs₀, K + 1 => by
      have ih := emitMapRange_dotAndStep_len ctx gs₀ K
      have hdot : (dotAndStep ctx ((emitMapRange dotAndStep ctx gs₀ K).1, K)).1.length =
          (emitMapRange dotAndStep ctx gs₀ K).1.length + 1 := rfl
      refine ⟨by change (dotAndStep _ _).1.length = _; rw [hdot, ih.1, Nat.add_assoc], ?_⟩
      simp only [emitMapRange, List.length_append, List.length_singleton, ih.2]

private theorem emitOrList_fold_len (m : Nat) :
    ∀ (ws : List Nat) (gs : List BGate) (f : Nat),
      (ws.foldl (fun acc u => emitOr m acc.1 acc.2 u) (gs, f)).1.length = gs.length + 4 * ws.length
  | [], gs, _ => by simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
  | u :: tl, gs, f => by
      have ih := emitOrList_fold_len m tl (emitOr m gs f u).1 (emitOr m gs f u).2
      have hor : (emitOr m gs f u).1.length = gs.length + 4 := rfl
      simp only [List.foldl_cons, List.length_cons, ih, hor]; omega

private theorem emitOrList_len (m fWire : Nat) (gs₀ : List BGate) (ws : List Nat) :
    (emitOrList m fWire gs₀ ws).1.length = gs₀.length + 4 * ws.length :=
  emitOrList_fold_len m ws gs₀ fWire

private theorem emitDot_len (m fWire : Nat) (gs₀ : List BGate) (xs ys : List Nat) (K : Nat) :
    (emitDot m fWire gs₀ xs ys K).1.length = gs₀.length + 5 * K := by
  have h1 := emitMapRange_dotAndStep_len ((m, fWire), (xs, ys)) gs₀ K
  have h2 := emitOrList_len m fWire (emitMapRange dotAndStep ((m, fWire), (xs, ys)) gs₀ K).1
    (emitMapRange dotAndStep ((m, fWire), (xs, ys)) gs₀ K).2
  change (emitOrList m fWire _ _).1.length = _
  rw [h2, h1.1, h1.2]; omega

private theorem stepReadHead_len (m fWire W : Nat) (gs₀ : List BGate)
    (pos isSome bit : List Nat) :
    (stepReadHead m fWire W gs₀ pos isSome bit).1.length = gs₀.length + 10 * W + 4 := by
  dsimp only [stepReadHead]
  have d1 := emitDot_len m fWire gs₀ pos isSome W
  have d2 := emitDot_len m fWire (emitDot m fWire gs₀ pos isSome W).1 pos bit W
  have hnot1 : ∀ gs u, (emitNot m gs u).1.length = gs.length + 1 := fun _ _ => rfl
  have hand1 : ∀ gs u v, (emitAnd m gs u v).1.length = gs.length + 1 := fun _ _ _ => rfl
  rw [hand1, hand1, hnot1, hnot1, d2, d1]; omega

private theorem emitStateSymPred_len_ge (p : BinaryMachine.Program)
    (mode target m fWire sym0 sym1 sym2 : Nat)
    (qWires : List Nat) (Q : Nat) (gs₀ : List BGate) :
    gs₀.length ≤ (emitStateSymPred p mode target m fWire sym0 sym1 sym2 qWires Q gs₀).1.length := by
  dsimp only [emitStateSymPred]
  have hmr := (emitMapRange_len_ge stateRowStep
    ((p, (mode, target)), (m, (fWire, (sym0, (sym1, sym2)))))
    (fun gs _ => Nat.le_add_right gs.length 8) gs₀ Q).1
  have hd := emitDot_len m fWire
    (emitMapRange stateRowStep ((p, (mode, target)), (m, (fWire, (sym0, (sym1, sym2))))) gs₀ Q).1
    qWires
    (emitMapRange stateRowStep ((p, (mode, target)), (m, (fWire, (sym0, (sym1, sym2))))) gs₀ Q).2 Q
  exact Nat.le_trans hmr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hd.symm))

private theorem stepControlOps_len_ge (p : BinaryMachine.Program)
    (m fWire Q wSym0 wSym1 wSym2 : Nat) (qWires : List Nat) (gs : List BGate) :
    gs.length ≤ (stepControlOps p m fWire Q wSym0 wSym1 wSym2 qWires gs).1.length := by
  let sp := fun (t : Nat) (g : List BGate) =>
    emitStateSymPred p 1 t m fWire wSym0 wSym1 wSym2 qWires Q g
  have hsp : ∀ t g, g.length ≤ (sp t g).1.length := fun t g =>
    emitStateSymPred_len_ge p 1 t m fWire wSym0 wSym1 wSym2 qWires Q g
  let rQW := emitMapRange nextQRowStep
    ((p, m), ((fWire, (wSym0, (wSym1, wSym2))), (qWires, Q))) gs Q
  have h1 : gs.length ≤ rQW.1.length :=
    (emitMapRange_len_ge nextQRowStep _ (fun gs' q => by
      dsimp only [nextQRowStep]; exact emitStateSymPred_len_ge p 0 q m fWire wSym0 wSym1 wSym2 qWires Q gs') gs Q).1
  have h6 := Nat.le_trans h1 (Nat.le_trans (hsp 1 _) (Nat.le_trans (hsp 2 _)
    (Nat.le_trans (hsp 3 _) (Nat.le_trans (hsp 4 _) (hsp 5 _)))))
  exact Nat.le_trans h6 (Nat.le_add_right _ 13)

private theorem stepUpdateTape_len_ge (m fWire W wStay wOp1 wOp2 wWr wWFT wOp5 : Nat)
    (posWires isSomeWires bitWires : List Nat) (gs : List BGate) :
    gs.length ≤ (stepUpdateTape m fWire W wStay wOp1 wOp2 wWr wWFT wOp5
      posWires isSomeWires bitWires gs).1.length := by
  let rPos := emitMapRange posUpdateStep
    ((m, fWire), ((wStay, (wOp1, wOp2)), (W, posWires))) gs W
  let rIsSome := emitMapRange cellUpdateStep
    ((m, fWire), ((wWr, wWFT), (posWires, isSomeWires))) rPos.1 W
  have hpos : gs.length ≤ rPos.1.length :=
    (emitMapRange_len_ge posUpdateStep _ (fun gs' _ => Nat.le_add_right gs'.length 11) gs W).1
  have his : rPos.1.length ≤ rIsSome.1.length :=
    (emitMapRange_len_ge cellUpdateStep _ (fun gs' _ => Nat.le_add_right gs'.length 8) rPos.1 W).1
  have hbit : rIsSome.1.length ≤ (emitMapRange cellUpdateStep
      ((m, fWire), ((wWr, wOp5), (posWires, bitWires))) rIsSome.1 W).1.length :=
    (emitMapRange_len_ge cellUpdateStep _ (fun gs' _ => Nat.le_add_right gs'.length 8) rIsSome.1 W).1
  exact Nat.le_trans hpos (Nat.le_trans his hbit)

private theorem stepCircuit_len_ge (p : BinaryMachine.Program) (m fWire Q W : Nat) (ws : WireState) :
    ws.1.length + (10 * W + 4) ≤ (stepCircuit p m fWire Q W ws).1.length := by
  let rh := stepReadHead m fWire W ws.1 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2
  let rc := stepControlOps p m fWire Q rh.2.1 rh.2.2.1 rh.2.2.2 ws.2.1 rh.1
  have hr := stepReadHead_len m fWire W ws.1 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2
  have hc := stepControlOps_len_ge p m fWire Q rh.2.1 rh.2.2.1 rh.2.2.2 ws.2.1 rh.1
  have hu := stepUpdateTape_len_ge m fWire W rc.2.2.1 rc.2.2.2.1 rc.2.2.2.2.1
    rc.2.2.2.2.2.1 rc.2.2.2.2.2.2.1 rc.2.2.2.2.2.2.2 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2 rc.1
  exact hr ▸ Nat.le_trans hc hu

private theorem runStepCircuit_len_ge (p : BinaryMachine.Program) (x : Word) (m T Q W : Nat) :
    ∀ t : Nat,
      2 + t * (10 * W + 4) ≤ (runStepCircuit p m m Q W (initWireState x m T Q W) t).1.length
  | 0 => by rw [Nat.zero_mul]; exact Nat.le_refl 2
  | t + 1 => by
      have ih := runStepCircuit_len_ge p x m T Q W t
      have hs := stepCircuit_len_ge p m m Q W (runStepCircuit p m m Q W (initWireState x m T Q W) t)
      change 2 + (t + 1) * (10 * W + 4) ≤
        (stepCircuit p m m Q W (runStepCircuit p m m Q W (initWireState x m T Q W) t)).1.length
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_right ih _) hs

private theorem tableauDAG_len_ge (p : BinaryMachine.Program) (x : Word) (m T : Nat) :
    2 + (T + 1) * (10 * (2 * T + x.length + m + 2) + 4) + 1 ≤ (tableauDAG p x m T).1.length := by
  dsimp only [tableauDAG]
  set Q := p.length + 1
  set W := 2 * T + x.length + m + 2
  let rs := runStepCircuit p m m Q W (initWireState x m T Q W) T
  have hrun : 2 + T * (10 * W + 4) ≤ rs.1.length := runStepCircuit_len_ge p x m T Q W T
  have hrh := stepReadHead_len m m W rs.1 rs.2.2.1 rs.2.2.2.1 rs.2.2.2.2
  have hor := emitOrList_len m m (stepReadHead m m W rs.1 rs.2.2.1 rs.2.2.2.1 rs.2.2.2.2).1
    ((List.range Q).map fun q =>
      if SATCertificate.acceptsState p q then SATCertificate.wireAt rs.2.1 m q else m)
  have hand : ∀ gs u v, (emitAnd m gs u v).1.length = gs.length + 1 := fun _ _ _ => rfl
  rw [hand, hor, hrh, Nat.add_mul, Nat.one_mul]; clear * - hrun; omega

/-- Concrete quadratic-in-`T` (and linear-in-`(|x|, m)`) bit-length lower bound on
`SATCertificate.compileTableauWord`. -/
theorem compileTableauWord_length_ge (p : Program) (x : Word) (m T : Nat) :
    20 * T ^ 2 + 10 * x.length + 11 * m + 31 ≤ (compileTableauWord p x m T).length := by
  rw [compileTableauWord_eq]
  have hlen_enc : (tableauVarCount p x m T + 1) + 2 ≤
      (encodeFormula (compileTableauFormula p x m T)).length := by
    have hbody := SATCertificate.encodeBody_length_ge_two (compileTableauFormula p x m T)
    rw [encodeFormula, List.length_append, unary_length]; omega
  have hdag := tableauDAG_len_ge p x m T
  have hvar : tableauVarCount p x m T = m + (tableauDAG p x m T).1.length + 1 := rfl
  have hprod : 20 * T ^ 2 + 10 * x.length + 10 * m + 24 ≤
      (T + 1) * (10 * (2 * T + x.length + m + 2) + 4) := by
    have h1 : 20 * T ^ 2 = T * (20 * T) := by rw [Nat.pow_two, Nat.mul_left_comm]
    have h2 : T * (20 * T) ≤ T * (10 * (2 * T + x.length + m + 2) + 4) :=
      Nat.mul_le_mul_left T (by clear * -; omega)
    rw [h1, Nat.add_mul, Nat.one_mul]; clear * - h2; omega
  omega

/-! ### `whitebox_tableau_nondeterministic_separation` (`6k` Pullback Law) -/

/-- Unconditional `6k` pullback theorem: if `p_sat` decides `satWord` in `c * (|y| + 1)^k`
`BinaryMachine` steps, then for EVERY nondeterministic verifier `(p_V, L_V, m, T_V)`,
`tableauReduce p_V m T_V` maps `x` to a `SATCertificate` word on which `p_sat` computes `L_V x`
within `c * 91000001 ^ k * (|p_V| + |x| + m |x| + T_V |x| + 1) ^ (6 * k)` steps. -/
theorem whitebox_tableau_nondeterministic_separation
    {p_V : Program} {L_V : Word → Bool} {m T_V : Nat → Nat}
    (hV : VerifiesInNTime p_V L_V m T_V)
    {p_sat : Program} {c k : Nat}
    (hsat : DecidesInTime p_sat satWord (fun n => c * (n + 1) ^ k)) :
    (∀ x : Word, satWord (tableauReduce p_V m T_V x) = L_V x) ∧
      (∀ x : Word, (tableauReduce p_V m T_V x).length ≤
        91000000 * (p_V.length + x.length + m x.length + T_V x.length + 1) ^ 6) ∧
      (∀ x : Word, evaluate p_sat (tableauReduce p_V m T_V x)
        (c * 91000001 ^ k * (p_V.length + x.length + m x.length + T_V x.length + 1) ^ (6 * k)) =
          some (L_V x)) := by
  refine ⟨tableauReduce_correct hV, tableauReduce_length_le p_V m T_V, fun x => ?_⟩
  set S := p_V.length + x.length + m x.length + T_V x.length + 1
  have hpow1 : 1 ≤ S ^ 6 := Nat.one_le_pow 6 S (Nat.succ_pos _)
  have hlen : (tableauReduce p_V m T_V x).length ≤ 91000000 * S ^ 6 :=
    tableauReduce_length_le p_V m T_V x
  have hplus : (tableauReduce p_V m T_V x).length + 1 ≤ 91000001 * S ^ 6 := by
    rw [show (91000001 : Nat) = 91000000 + 1 from rfl, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hlen hpow1
  have hpowk : ((tableauReduce p_V m T_V x).length + 1) ^ k ≤ 91000001 ^ k * S ^ (6 * k) := by
    rw [Nat.pow_mul S 6 k, ← Nat.mul_pow]; exact Nat.pow_le_pow_left hplus k
  have hbudget : c * ((tableauReduce p_V m T_V x).length + 1) ^ k ≤
      c * 91000001 ^ k * S ^ (6 * k) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c hpowk
  have hev := evaluate_mono hbudget (hsat (tableauReduce p_V m T_V x))
  rwa [tableauReduce_correct hV x] at hev

/-- Polynomial specialization: any degree-`d` `NTIME` language `(m, T_V ≤ O(n^d))` pulls back
through a `k`-degree `satWord` solver into `O((n + 1) ^ (6 * max d 1 * k))` `BinaryMachine` steps. -/
theorem whitebox_tableau_nondeterministic_poly_pullback
    {p_V : Program} {L_V : Word → Bool} {m T_V : Nat → Nat} {cw ct d : Nat}
    (hV : VerifiesInNTime p_V L_V m T_V)
    (hm_le : ∀ n, m n ≤ cw * (n + 1) ^ d)
    (hT_le : ∀ n, T_V n ≤ ct * (n + 1) ^ d)
    {p_sat : Program} {c k : Nat}
    (hsat : DecidesInTime p_sat satWord (fun n => c * (n + 1) ^ k)) :
    let D := max d 1
    let C_out := c * (91000001 * (p_V.length + cw + ct + 2) ^ 6) ^ k
    ∀ x : Word, evaluate p_sat (tableauReduce p_V m T_V x)
      (C_out * (x.length + 1) ^ (6 * D * k)) = some (L_V x) := by
  dsimp only; intro x
  set D := max d 1; set N := x.length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have h1ND : 1 ≤ N ^ D := Nat.one_le_pow D N hN1
  have hN_ND : N ≤ N ^ D := by
    nth_rw 1 [← Nat.pow_one N]; exact Nat.pow_le_pow_right hN1 (Nat.le_max_right d 1)
  have hNd_ND : N ^ d ≤ N ^ D := Nat.pow_le_pow_right hN1 (Nat.le_max_left d 1)
  have hp_le : p_V.length ≤ p_V.length * N ^ D := Nat.le_mul_of_pos_right _ h1ND
  have hm_bound := Nat.le_trans (hm_le x.length) (Nat.mul_le_mul_left cw hNd_ND)
  have hT_bound := Nat.le_trans (hT_le x.length) (Nat.mul_le_mul_left ct hNd_ND)
  set B := p_V.length + cw + ct + 2
  have hS_le : p_V.length + x.length + m x.length + T_V x.length + 1 ≤ B * N ^ D := by
    have hB_exp : B * N ^ D = p_V.length * N ^ D + cw * N ^ D + ct * N ^ D + 2 * N ^ D := by
      simp only [B, Nat.add_mul]
    clear * - hB_exp h1ND hN_ND hp_le hm_bound hT_bound; omega
  have hS6k : (p_V.length + x.length + m x.length + T_V x.length + 1) ^ (6 * k) ≤
      B ^ (6 * k) * N ^ (6 * D * k) := by
    refine Nat.le_trans (Nat.pow_le_pow_left hS_le (6 * k)) ?_
    rw [Nat.mul_pow, ← Nat.pow_mul,
      show D * (6 * k) = 6 * D * k by rw [Nat.mul_comm D, Nat.mul_assoc, Nat.mul_comm k D, ← Nat.mul_assoc]]
  have hbudget : c * 91000001 ^ k * (p_V.length + x.length + m x.length + T_V x.length + 1) ^ (6 * k) ≤
      c * (91000001 * B ^ 6) ^ k * N ^ (6 * D * k) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc c, Nat.mul_assoc (c * 91000001 ^ k)]
    exact Nat.mul_le_mul_left _ hS6k
  exact evaluate_mono hbudget ((whitebox_tableau_nondeterministic_separation hV hsat).2.2 x)

/-! ### Self-Referential Diagonal Law & Unconditional Clocked Diagonalization -/

/-- Self-referential diagonal law: whenever a verifier `(p_V, m, T_V)` on input `x`
produces a tableau formula `Φ := compileTableauWord p_V x m T_V` that complements `(e, Φ, B_eval)`
for `B_eval ≥ c * (|Φ| + 1)^k`, candidate `(e, c, k)` unconditionally fails on `Φ`. -/
theorem self_tableau_diagonal_law
    (e c k : Nat) (p_V : Program) (x : Word) (m T_V B_eval : Nat)
    (hB : c * ((compileTableauWord p_V x m T_V).length + 1) ^ k ≤ B_eval)
    (hComp : (∃ w : Word, w.length = m ∧ evaluate p_V (x ++ w) T_V = some true) ↔
      evalCode e (compileTableauWord p_V x m T_V) B_eval ≠ some true) :
    evalCode e (compileTableauWord p_V x m T_V)
      (c * ((compileTableauWord p_V x m T_V).length + 1) ^ k) ≠
        some (satWord (compileTableauWord p_V x m T_V)) := by
  intro hEq
  let Φ := compileTableauWord p_V x m T_V
  have hEqB : evalCode e Φ B_eval = some (satWord Φ) := evalCode_mono hB hEq
  have hIff := (satWord_compileTableauWord_iff p_V x m T_V).trans hComp
  cases hs : satWord Φ with
  | true => exact (hIff.mp hs) (hs ▸ hEqB)
  | false =>
      have htrue := hIff.mpr fun ht => by rw [ht, hs] at hEqB; cases hEqB
      exact Bool.false_ne_true (hs.symm.trans htrue)

/-- Step-budget sufficient condition: if `p_V` implements clocked complementation of `(e, Φ, B_eval)`
whenever its step budget `T_V` exceeds `simThreshold`, then `T_V ≥ simThreshold` and `B_eval ≥ c*(|Φ|+1)^k`
suffice to defeat `(e, c, k)` on `Φ`. -/
theorem self_tableau_diagonal_of_verifier_sim
    (e c k : Nat) (p_V : Program) (x : Word) (m T_V B_eval simThreshold : Nat)
    (hSim : simThreshold ≤ T_V →
      ((∃ w : Word, w.length = m ∧ evaluate p_V (x ++ w) T_V = some true) ↔
        evalCode e (compileTableauWord p_V x m T_V) B_eval ≠ some true))
    (hT : simThreshold ≤ T_V)
    (hB : c * ((compileTableauWord p_V x m T_V).length + 1) ^ k ≤ B_eval) :
    evalCode e (compileTableauWord p_V x m T_V)
      (c * ((compileTableauWord p_V x m T_V).length + 1) ^ k) ≠
        some (satWord (compileTableauWord p_V x m T_V)) :=
  self_tableau_diagonal_law e c k p_V x m T_V B_eval hB (hSim hT)

/-- Explicit uniform `Primrec` clocked diagonal language over `BinaryMachine.evalCode` and
`PNP.FiniteDiagonal.decode`. -/
def diagClocked (B : Nat → Nat) (x : Word) : Bool :=
  match PNP.FiniteDiagonal.decode x with
  | none => false
  | some q => !decide (evalCode q.1 x (B x.length) = some true)

/-- `diagClocked B` is primitive recursive whenever the step bound `B` is primitive recursive. -/
theorem diagClocked_primrec {B : Nat → Nat} (hB : Primrec B) : Primrec (diagClocked B) := by
  have hdec : Primrec PNP.FiniteDiagonal.decode := PNP.PrimitiveDiagonal.decode_primrec
  have hev : Primrec (fun a : Word × (Nat × Nat) => evalCode a.2.1 a.1 (B a.1.length)) :=
    (evalCode_primrec.comp
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.pair (hB.comp (Primrec.list_length.comp Primrec.fst))))).of_eq fun _ => rfl
  have heval : Primrec (fun a : Word × (Nat × Nat) =>
      !decide (evalCode a.2.1 a.1 (B a.1.length) = some true)) :=
    Primrec.not.comp ((Primrec.eq.comp hev (Primrec.const (some true))).decide)
  exact (Primrec.option_casesOn hdec (Primrec.const false) heval.to₂).of_eq fun x => by
    unfold diagClocked; cases PNP.FiniteDiagonal.decode x <;> rfl

/-- On any input `x = PNP.FiniteDiagonal.encode (e, pad)` where `B |x|` dominates the clock
`c' * (|x| + 1) ^ k'`, candidate `(e, c', k')` disagrees with `diagClocked B`. -/
theorem diagClocked_defeats_clock (B : Nat → Nat) (e c' k' pad : Nat)
    (hdom : c' * ((PNP.FiniteDiagonal.encode (e, pad)).length + 1) ^ k' ≤
      B (PNP.FiniteDiagonal.encode (e, pad)).length) :
    evalCode e (PNP.FiniteDiagonal.encode (e, pad))
      (c' * ((PNP.FiniteDiagonal.encode (e, pad)).length + 1) ^ k') ≠
        some (diagClocked B (PNP.FiniteDiagonal.encode (e, pad))) := by
  let x := PNP.FiniteDiagonal.encode (e, pad)
  intro hEq
  have hEqB : evalCode e x (B x.length) = some (diagClocked B x) := evalCode_mono hdom hEq
  have hdiag : diagClocked B x = !decide (evalCode e x (B x.length) = some true) := by
    simp [diagClocked, x, PNP.FiniteDiagonal.decode_encode e pad]
  cases hc : evalCode e x (B x.length) with
  | none => rw [hc] at hEqB; cases hEqB
  | some b => cases b <;> (simp [hc] at hdiag hEqB; cases hdiag.symm.trans hEqB)

/-- No fixed polynomial exponent `K` on `BinaryMachine` can decide the `Primrec` clocked diagonal
language `diagClocked (fun n => (n + 1) ^ (K + 1))`. In particular, for any fixed `k` and verifier
degree `d`, no `BinaryMachine` program running in `O((n + 1) ^ (6 * d * k))` pullback time
can decide all `Primrec` clocked diagonal languages of higher polynomial degree. -/
theorem fixed_k_cannot_pullback_higher_degree (K : Nat) :
    Primrec (diagClocked (fun n => (n + 1) ^ (K + 1))) ∧
      ¬ InTimePoly K (diagClocked (fun n => (n + 1) ^ (K + 1))) := by
  refine ⟨diagClocked_primrec (PNP.ClockedDiagonal.pow_primrec.comp
    (Primrec.succ.comp Primrec.id) (Primrec.const (K + 1))), ?_⟩
  rintro ⟨p, c, hp⟩
  let e := Encodable.encode p
  let x := PNP.FiniteDiagonal.encode (e, c)
  have hxLen : c ≤ x.length := by
    simp only [x, PNP.FiniteDiagonal.encode, List.length_append, List.length_replicate]; omega
  have hdom : c * (x.length + 1) ^ K ≤ (x.length + 1) ^ (K + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm _ (x.length + 1)]
    exact Nat.mul_le_mul_right _ (Nat.le_trans hxLen (Nat.le_succ x.length))
  exact diagClocked_defeats_clock (fun n => (n + 1) ^ (K + 1)) e c K c hdom
    (by dsimp only [e, x]; rw [evalCode, decodeProgram_encode]; exact hp x)

/-- Direct link to `PNP.CodedClockedFamily`: for any fixed pullback candidate `(p_pull, C_pull, K)`
(such as `K = 6 * d * k` from a degree-`d` verifier and degree-`k` `satWord` decider), the `Primrec`
family member `ClockedDiagonal.language run (index (encode p_pull) C_pull K + 1)` defeats
`(p_pull, C_pull, K)` unconditionally. -/
theorem codedClockedFamily_pullback_obstruction (p_pull : Program) (C_pull K : Nat) :
    let idx := PNP.CodedClockedFamily.index (Encodable.encode p_pull) C_pull K + 1
    Primrec (PNP.ClockedDiagonal.language PNP.CodedClockedFamily.run idx) ∧
      ¬ DecidesInTime p_pull (PNP.ClockedDiagonal.language PNP.CodedClockedFamily.run idx)
        (fun n => C_pull * (n + 1) ^ K) := by
  dsimp only
  let idx := PNP.CodedClockedFamily.index (Encodable.encode p_pull) C_pull K + 1
  refine ⟨PNP.CodedClockedFamily.membership_primitive_recursive.comp
    (Primrec.const idx) Primrec.id, fun hdec => ?_⟩
  exact PNP.CodedClockedFamily.defeats_program_and_bound
    (Encodable.encode p_pull) C_pull K idx (Nat.lt_succ_self _) fun input => by
      simpa [evalCode] using hdec input

/-- Deterministic `BinaryMachine` hierarchy corollary once any `BinaryMachine` simulator `p_sim`
decides `diagClocked (fun n => (n + 1) ^ (K + 1))` within polynomial degree `max d_sim 1 * (K + 1)`:
it witnesses `InTimePoly (max d_sim 1 * (K + 1)) \ InTimePoly K` (in particular separating any
higher `NTIME` class from `DTIME((n+1)^(6k))` at `K = 6 * k`). -/
theorem binaryMachine_time_hierarchy_of_simulator
    {K d_sim C_sim : Nat} {p_sim : Program}
    (hSim : DecidesInTime p_sim (diagClocked (fun n => (n + 1) ^ (K + 1)))
      (fun n => C_sim * (n + 1) ^ (max d_sim 1 * (K + 1)))) :
    InTimePoly (max d_sim 1 * (K + 1)) (diagClocked (fun n => (n + 1) ^ (K + 1))) ∧
      ¬ InTimePoly K (diagClocked (fun n => (n + 1) ^ (K + 1))) :=
  ⟨⟨p_sim, C_sim, hSim⟩, (fixed_k_cannot_pullback_higher_degree K).2⟩

/-- Given a polynomial-time simulator for `diagClocked ((n+1)^(6k+1))`, separates `InTimePoly (max d_sim 1 * (6k + 1))` from `InTimePoly (6k)`. -/
theorem ntime_exceeding_6k_beats_dtime_of_simulator
    {k d_sim C_sim : Nat} {p_sim : Program}
    (hSim : DecidesInTime p_sim (diagClocked (fun n => (n + 1) ^ (6 * k + 1)))
      (fun n => C_sim * (n + 1) ^ (max d_sim 1 * (6 * k + 1)))) :
    ∃ L : Word → Bool,
      VerifiesInNTime p_sim L (fun _ => 0) (fun n => C_sim * (n + 1) ^ (max d_sim 1 * (6 * k + 1))) ∧
        ¬ InTimePoly (6 * k) L := by
  refine ⟨diagClocked (fun n => (n + 1) ^ (6 * k + 1)), fun x => ?_,
    (fixed_k_cannot_pullback_higher_degree (6 * k)).2⟩
  refine ⟨fun hx => ⟨[], rfl, by simpa only [List.append_nil, hx] using hSim x⟩, ?_⟩
  rintro ⟨w, hw0, hwEval⟩
  obtain rfl := List.length_eq_zero_iff.mp hw0
  rw [List.append_nil, hSim x] at hwEval
  exact Option.some.inj hwEval

/-! ### Exact `D · k ≥ 1` Fixed-Point Barrier -/

/-- Abstract `D · k ≥ 1` fixed-point barrier:
for any tableau compiler of expansion degree `D ≥ 1` (`|Φ| ≥ T_V ^ D`) and any
candidate clock exponent `k ≥ 1` (`c ≥ 1`), `D * k ≥ 1` always forces
`T_V < c * (T_V ^ D + 1) ^ k` (and `n ^ (D * k) ≥ n ^ D ≥ n`), preventing any
naive 1-round verifier `(p_V, m, T_V)` from both constructing `Φ` and directly
simulating the candidate's `c * (|Φ| + 1)^k` clock on `Φ`. -/
theorem tableau_fixed_point_barrier (T_V c D k : Nat)
    (hc : 1 ≤ c) (hD : 1 ≤ D) (hk : 1 ≤ k) :
    1 ≤ D * k ∧ T_V < c * (T_V ^ D + 1) ^ k ∧
      (∀ Φ_len : Nat, T_V ^ D ≤ Φ_len → T_V < c * (Φ_len + 1) ^ k) ∧
      (∀ N : Nat, N ≤ N ^ D ∧ N ^ D ≤ N ^ (D * k)) := by
  have hDk : 1 ≤ D * k := Nat.mul_le_mul hD hk
  have hself : ∀ (a e : Nat), 1 ≤ e → a ≤ a ^ e := fun a e he => by
    cases a with
    | zero => rw [Nat.zero_pow he]
    | succ m => exact Nat.le_self_pow (Nat.ne_of_gt he) (m + 1)
  have hPhi : ∀ Φ_len : Nat, T_V ^ D ≤ Φ_len → T_V < c * (Φ_len + 1) ^ k := fun Φ_len hle => by
    have hlt1 : T_V < Φ_len + 1 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (hself T_V D hD) hle) (Nat.lt_succ_self _)
    have hmul : (Φ_len + 1) ^ k ≤ c * (Φ_len + 1) ^ k := Nat.le_mul_of_pos_left _ hc
    exact Nat.lt_of_lt_of_le hlt1 (Nat.le_trans (hself (Φ_len + 1) k hk) hmul)
  have hN : ∀ N : Nat, N ≤ N ^ D ∧ N ^ D ≤ N ^ (D * k) := fun N => ⟨hself N D hD, by
    cases N with
    | zero => rw [Nat.zero_pow hD, Nat.zero_pow hDk]
    | succ n => exact Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_mul_of_pos_right D hk)⟩
  exact ⟨hDk, hPhi (T_V ^ D) (Nat.le_refl _), hPhi, hN⟩

/-- Explicit `SATCertificate.compileTableauWord` instantiation of the
`D · k ≥ 1` fixed-point barrier: because
`(compileTableauWord p_V x m T_V).length ≥ 20 * T_V^2 + 10 * |x| + 11 * m + 31 ≥ T_V^2`,
for all `c ≥ 1, k ≥ 1`, `T_V` is strictly smaller than
`c * (|compileTableauWord p_V x m T_V| + 1)^k`, ruling out naive 1-round
`compileTableauWord` self-application. -/
theorem compileTableauWord_fixed_point_barrier (p_V : Program) (x : Word) (m T_V c k : Nat)
    (hc : 1 ≤ c) (hk : 1 ≤ k) :
    T_V ^ 2 ≤ (compileTableauWord p_V x m T_V).length ∧
      T_V < c * ((compileTableauWord p_V x m T_V).length + 1) ^ k := by
  have hge := compileTableauWord_length_ge p_V x m T_V
  have hsq : T_V ^ 2 ≤ (compileTableauWord p_V x m T_V).length :=
    Nat.le_trans (Nat.le_mul_of_pos_left (T_V ^ 2) (Nat.succ_pos 19))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) hge)))
  exact ⟨hsq, (tableau_fixed_point_barrier T_V c 2 k hc (Nat.le_succ 1) hk).2.2.1 _ hsq⟩

end PNP.WhiteBoxTableauDiagonal
