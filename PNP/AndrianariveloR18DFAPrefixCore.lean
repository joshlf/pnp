/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Gmeiner17DCTRSAndUnravelingCore

/-!
# Andrianarivelo and Rety (2018): DFA Prefix Languages, pCTRS Rewriting, and Prefix-Preservation

Zero-Mathlib foundation for Nirina Andrianarivelo and Pierre Rety, *"Confluence of
Prefix-Constrained Rewrite Systems"*, *3rd FSCD 2018*, LIPIcs Vol. 108, Article 6, pp. 6:1-6:15
(`doi:10.4230/LIPIcs.FSCD.2018.6`), anchoring directly onto `PNP.Huet80AbstractRewritingCore` and
`PNP.Gmeiner17DCTRSAndUnravelingCore`.

## Main Components

1. **Term Equality, Substitutions, Positions, and Root-to-Redex Paths (`Section 1`):**
   - Constructive `DecidableEq (Term F)`, substitution algebra (`idSubst`, `compSubst`,
     `singleSubst`), variable shifting (`termShiftVars`), position enumerators (`termPositions`,
     `termVarPositions`, `termNonVarPositions`), direction paths (`Dir F`, `termPath`, `termPath?`),
     and `buildContextForPath`.
2. **Complete DFAs, Quotients (`Lemma 27`), and Reachability / Emptiness (`Lemma 29`) (`Section 2`):**
   - Complete DFAs (`DFA`), Boolean complement (`compl`), product intersection (`inter`), left and
     right quotients (`leftQuot`, `rightQuot`, **Lemma 27**), computable saturation reachability,
     decidable emptiness/inclusion (`isEmptyB`, `isSubsetB`, `isEqB`), and **Lemma 29**.
3. **Prefix-Constrained Rewriting, CS-TRS Embedding, `Lemma 6`, `Def 8`, & `Lemma 10` (`Section 3`):**
   - Prefix-constrained rules (`PRule`, `PRule.WellFormed`), one-step relation `PStep` (embedded as
     an `ARS` from `Huet80`), substitution stability, CS-TRS embedding (`CSMap`, `InPosMu`,
     `csStep_iff_pStep`), **Lemma 6** (parallel peaks), repaired two-clause **Definition 8**
     (`PrefixPreserving`, preventing the non-left-linear erasing vacuous-quantifier bug), and
     **Lemma 10** (variable-overlap convergence).
4. **Paper Examples and Non-Left-Linear Erasing Counterexample (`Section 4`):**
   - Kernel-checked **Examples 1-2**, **Example 7**, **Example 9**, **Example 11**, and the
     explicit non-left-linear erasing counterexample `{{eps} : f(x, x) -> c, {<f, 0>} : a -> b}`
     satisfying literal `Def 8` vacuously while refuting local confluence and repaired `Def 8`.
-/

set_option autoImplicit false

namespace PNP.AndrianariveloR18

open PNP.Huet80AbstractRewritingCore
open PNP.Gmeiner17

/-! ## Section 1: Term Equality, Substitutions, Positions, and Paths -/

mutual
  /-- Computable equality decision procedure on first-order terms. -/
  def decEqTerm {F : Type} [DecidableEq F] : (s t : Term F) -> Decidable (s = t)
    | .var x, .var y => if h : x = y then isTrue (by subst h; rfl) else isFalse (fun e => h (Term.var.inj e))
    | .var _, .app _ _ => isFalse (fun e => by cases e) | .app _ _, .var _ => isFalse (fun e => by cases e)
    | .app f ss, .app g ts =>
      if hf : f = g then match decEqTermList ss ts with
        | isTrue hts => isTrue (by subst hf; subst hts; rfl)
        | isFalse hts => isFalse (fun heq => hts (Term.app.inj heq).2)
      else isFalse (fun heq => hf (Term.app.inj heq).1)

  /-- Computable equality decision procedure on lists of first-order terms. -/
  def decEqTermList {F : Type} [DecidableEq F] : (ss ts : List (Term F)) -> Decidable (ss = ts)
    | [], [] => isTrue rfl | [], _ :: _ => isFalse (fun e => by cases e) | _ :: _, [] => isFalse (fun e => by cases e)
    | s :: ss, t :: ts => match decEqTerm s t, decEqTermList ss ts with
      | isTrue hs, isTrue hts => isTrue (by subst hs; subst hts; rfl)
      | isFalse hs, _ => isFalse (fun heq => hs (List.cons.inj heq).1)
      | _, isFalse hts => isFalse (fun heq => hts (List.cons.inj heq).2)
end

/-- `DecidableEq` instance for `Term F` when `F` has decidable equality. -/
instance {F : Type} [DecidableEq F] : DecidableEq (Term F) := decEqTerm

/-- Identity substitution mapping each variable `x` to `.var x`. -/
def idSubst {F : Type} : Nat -> Term F := Term.var

/-- Substitution composition `(compSubst sigma tau) x = (tau x).subst sigma`. -/
def compSubst {F : Type} (sigma tau : Nat -> Term F) : Nat -> Term F :=
  fun x => (tau x).subst sigma

/-- Single-variable replacement substitution `[x |-> t]`. -/
def singleSubst {F : Type} (x : Nat) (t : Term F) : Nat -> Term F :=
  fun y => if y = x then t else .var y

/-- Applying `idSubst` leaves any term unchanged. -/
theorem termSubst_idSubst {F : Type} (t : Term F) : t.subst idSubst = t :=
  Term.ind (P := fun t => t.subst idSubst = t) (fun _ => rfl) (fun f _ ih => by
    rw [Term.subst_app]; exact congrArg (Term.app f) (list_map_eq_self ih)) t

/-- Applying `compSubst sigma tau` equals applying `tau` followed by `sigma`. -/
theorem termSubst_compSubst {F : Type} (sigma tau : Nat -> Term F) (t : Term F) :
    t.subst (compSubst sigma tau) = (t.subst tau).subst sigma :=
  Term.ind (P := fun t => t.subst (compSubst sigma tau) = (t.subst tau).subst sigma)
    (fun _ => rfl) (fun f _ ih => by
      rw [Term.subst_app, Term.subst_app, Term.subst_app, List.map_map]
      exact congrArg (Term.app f) (List.map_congr_left ih)) t

/-- If `t.subst sigma1 = t.subst sigma2`, then `sigma1` and `sigma2` agree on `t.vars`. -/
theorem termEqOnVars_of_subst_eq {F : Type} {sigma1 sigma2 : Nat -> Term F} (t : Term F) :
    t.subst sigma1 = t.subst sigma2 -> forall x, x ∈ t.vars -> sigma1 x = sigma2 x :=
  Term.ind (P := fun t => t.subst sigma1 = t.subst sigma2 -> forall x, x ∈ t.vars -> sigma1 x = sigma2 x)
    (fun x h y hy => by simp only [Term.vars, List.mem_singleton] at hy; subst hy; exact h)
    (fun _ args ih h x hx => by
      rw [Term.subst_app, Term.subst_app] at h
      rcases Term.mem_vars_app.mp hx with ⟨a, ha, hxa⟩; rcases List.getElem_of_mem ha with ⟨i, hlt, rfl⟩
      have harg := congrArg (fun xs => xs[i]?) (Term.app.inj h).2
      simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at harg
      exact ih args[i] ha harg x hxa) t

/-- Characterization of variable membership after substitution. -/
theorem mem_vars_subst_iff {F : Type} (sigma : Nat -> Term F) {y : Nat} (t : Term F) :
    y ∈ (t.subst sigma).vars <-> Exists fun x => x ∈ t.vars /\ y ∈ (sigma x).vars :=
  Term.ind (P := fun t => y ∈ (t.subst sigma).vars <-> Exists fun x => x ∈ t.vars /\ y ∈ (sigma x).vars)
    (fun x => Iff.intro (fun hy => ⟨x, List.mem_cons_self .., hy⟩)
      (fun ⟨_, hx', hy⟩ => by simp only [Term.vars, List.mem_singleton] at hx'; subst hx'; exact hy))
    (fun _ _ ih => by
      rw [Term.subst_app, Term.mem_vars_app]
      exact Iff.intro
        (fun ⟨_, hb, hyb⟩ => by
          rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; rcases (ih a ha).mp hyb with ⟨x, hxa, hyx⟩
          exact ⟨x, Term.mem_vars_app.mpr ⟨a, ha, hxa⟩, hyx⟩)
        (fun ⟨x, hx, hyx⟩ => by
          rcases Term.mem_vars_app.mp hx with ⟨a, ha, hxa⟩
          exact ⟨a.subst sigma, List.mem_map_of_mem ha, (ih a ha).mpr ⟨x, hxa, hyx⟩⟩)) t

/-- Replacing at a valid position `p` commutes with applying any substitution `sigma`. -/
theorem termReplace_subst_of_subterm? {F : Type} (sigma : Nat -> Term F) :
    forall {t s : Term F} {p : Pos} (u : Term F),
      t.subterm? p = some s -> (t.replace p u).subst sigma = (t.subst sigma).replace p (u.subst sigma)
  | _, _, [], _, _ => rfl | .var _, _, _ :: _, _, h => by simp [Term.subterm?] at h
  | .app f args, _, i :: p, u, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => simp [hi] at h
    | some a =>
      simp [hi] at h; simp only [Term.replace, hi, Term.subst_app, List.map_set, List.getElem?_map, Option.map_some]
      exact congrArg (Term.app f ·) (congrArg (List.set (args.map (Term.subst sigma)) i ·)
        (termReplace_subst_of_subterm? sigma u h))

/-- Shifts every variable identifier in `t` upward by `offset`. -/
def termShiftVars {F : Type} (offset : Nat) (t : Term F) : Term F := t.subst (fun x => .var (x + offset))

/-- Subterm lookup commutes with variable shifting. -/
theorem subterm?_termShiftVars {F : Type} (offset : Nat) :
    forall (t : Term F) (p : Pos), (termShiftVars offset t).subterm? p = (t.subterm? p).map (termShiftVars offset)
  | .var _, [] => rfl | .var _, _ :: _ => rfl | .app _ _, [] => rfl
  | .app _ args, i :: p => by
    simp only [termShiftVars, Term.subst_app, Term.subterm?, List.getElem?_map]
    cases args[i]? with | none => rfl | some a => exact subterm?_termShiftVars offset a p

/-- Canceling a variable shift by applying an inverse substitution above `offset`. -/
theorem subst_termShiftVars_cancel {F : Type} (offset : Nat) {gamma : Nat -> Term F}
    (hinv : forall y, offset <= y -> gamma y = .var (y - offset)) (t : Term F) :
    (termShiftVars offset t).subst gamma = t := by
  rw [termShiftVars, <- termSubst_compSubst]
  refine (Term.subst_eq_of_agree (σ₁ := compSubst gamma (fun x => .var (x + offset)))
    (σ₂ := idSubst) fun x _ => ?_).trans (termSubst_idSubst t)
  simp only [compSubst, Term.subst, idSubst]
  rw [hinv (x + offset) (Nat.le_add_left offset x)]; simp [Nat.add_sub_cancel]

/-- Strict upper bound on variable identifiers appearing in a term. -/
def termVarBound {F : Type} : Term F -> Nat
  | .var x => x + 1 | .app _ args => args.foldl (fun m a => Nat.max m (termVarBound a)) 0

private theorem foldl_max_le_init {F : Type} :
    forall (args : List (Term F)) (init : Nat), init <= args.foldl (fun m a => Nat.max m (termVarBound a)) init
  | [], _ => Nat.le_refl _
  | a :: as, init => Nat.le_trans (Nat.le_max_left init _) (foldl_max_le_init as (Nat.max init (termVarBound a)))

private theorem mem_foldl_max_le {F : Type} :
    forall (args : List (Term F)) (init : Nat) {a : Term F},
      a ∈ args -> termVarBound a <= args.foldl (fun m b => Nat.max m (termVarBound b)) init
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: bs, init, a, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init _) (foldl_max_le_init bs (Nat.max init (termVarBound a)))
    · exact mem_foldl_max_le bs (Nat.max init (termVarBound b)) hmem

/-- Every variable occurring in `t` is strictly below `termVarBound t`. -/
theorem lt_termVarBound_of_mem_vars {F : Type} (t : Term F) : ∀ {x : Nat}, x ∈ t.vars → x < termVarBound t :=
  @Term.ind F (fun t => ∀ x, x ∈ t.vars → x < termVarBound t)
    (fun y x hx => by simp only [Term.vars, List.mem_singleton] at hx; subst hx; simp [termVarBound])
    (fun _ args ih x hx => by
      rcases Term.mem_vars_app.mp hx with ⟨a, ha, hxa⟩; simp only [termVarBound]
      exact Nat.lt_of_lt_of_le (ih a ha x hxa) (mem_foldl_max_le args 0 ha)) t

mutual
  /-- Enumerates all valid positions of `t`. -/
  def termPositions {F : Type} : Term F -> List Pos
    | .var _ => [[]]
    | .app _ args => [] :: termPositionsArgs 0 args

  /-- Enumerates positions across an argument list starting at index `i`. -/
  def termPositionsArgs {F : Type} (i : Nat) : List (Term F) -> List Pos
    | [] => []
    | a :: as => ((termPositions a).map (fun p => i :: p)) ++ termPositionsArgs (i + 1) as
end

private theorem mem_termPositionsArgs_iff {F : Type} :
    forall (i : Nat) (args : List (Term F)) (p : Pos),
      p ∈ (termPositionsArgs i args) <->
        Exists fun k => Exists fun q => Exists fun a =>
          p = k :: q /\ i <= k /\ args[k - i]? = some a /\ q ∈ (termPositions a)
  | _, [], _ => Iff.intro (fun h => absurd h List.not_mem_nil) (fun ⟨_, _, _, _, _, ha, _⟩ => by simp at ha)
  | i, a :: as, p => by
    simp only [termPositionsArgs, List.mem_append, List.mem_map]; constructor
    · rintro (⟨q, hq, rfl⟩ | htail)
      · exact ⟨i, q, a, rfl, Nat.le_refl i, by simp, hq⟩
      · rcases (mem_termPositionsArgs_iff (i + 1) as p).mp htail with ⟨k, q, b, rfl, hle, hget, hqb⟩
        exact ⟨k, q, b, rfl, by omega, by rw [show k - i = (k - (i + 1)) + 1 by omega]; simp [hget], hqb⟩
    · rintro ⟨k, q, b, rfl, hle, hget, hqb⟩; by_cases heq : k = i
      · subst heq; simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; exact Or.inl ⟨q, hqb, rfl⟩
      · rw [show k - i = (k - (i + 1)) + 1 by omega, List.getElem?_cons_succ] at hget
        exact Or.inr ((mem_termPositionsArgs_iff (i + 1) as (k :: q)).mpr ⟨k, q, b, rfl, by omega, hget, hqb⟩)

/-- A position belongs to `termPositions t` iff `t.subterm? p` is `some _`. -/
theorem mem_termPositions_iff {F : Type} :
    forall (t : Term F) (p : Pos), p ∈ (termPositions t) <-> Exists fun s => t.subterm? p = some s
  | .var x, [] => Iff.intro (fun _ => ⟨.var x, rfl⟩) (fun _ => List.mem_cons_self ..)
  | .var _, _ :: _ => Iff.intro (fun h => by simp [termPositions] at h) (fun ⟨_, h⟩ => by simp [Term.subterm?] at h)
  | .app f args, [] => Iff.intro (fun _ => ⟨.app f args, rfl⟩) (fun _ => List.mem_cons_self ..)
  | .app _ args, k :: q => by
    simp only [termPositions, List.mem_cons, mem_termPositionsArgs_iff, Term.subterm?]; constructor
    · rintro (hnil | ⟨k', q', a, hkq, _, hget, hq⟩)
      · cases hnil
      · cases hkq; simp only [Nat.sub_zero] at hget; rw [hget]; exact (mem_termPositions_iff a q).mp hq
    · cases hget : args[k]? with
      | none => rintro ⟨_, h⟩; cases h
      | some a =>
        rintro ⟨s, hs⟩
        exact Or.inr ⟨k, q, a, rfl, Nat.zero_le k, by simpa using hget, (mem_termPositions_iff a q).mpr ⟨s, hs⟩⟩

/-- Lists all positions in `t` where variable `x` occurs. -/
def termVarPositions {F : Type} (t : Term F) (x : Nat) : List Pos :=
  (termPositions t).filter fun p => match t.subterm? p with | some (.var y) => decide (y = x) | _ => false

/-- Lists all non-variable positions of `t`. -/
def termNonVarPositions {F : Type} (t : Term F) : List Pos :=
  (termPositions t).filter fun p => match t.subterm? p with | some s => !s.isVar | none => false

/-- Membership in `termVarPositions t x` characterizes `t.subterm? p = some (.var x)`. -/
theorem mem_termVarPositions_iff {F : Type} (t : Term F) (x : Nat) (p : Pos) :
    p ∈ (termVarPositions t x) <-> t.subterm? p = some (.var x) := by
  simp only [termVarPositions, List.mem_filter, mem_termPositions_iff]; constructor
  · rintro ⟨_, h⟩; cases hs : t.subterm? p with
    | none => simp [hs] at h
    | some s => cases s with | var y => simp [hs] at h; subst h; rfl | app _ _ => simp [hs] at h
  · intro h; exact ⟨⟨.var x, h⟩, by simp [h]⟩

/-- Membership in `termNonVarPositions t` characterizes non-variable positions of `t`. -/
theorem mem_termNonVarPositions_iff {F : Type} (t : Term F) (p : Pos) :
    p ∈ (termNonVarPositions t) <-> Exists fun s => t.subterm? p = some s /\ s.isVar = false := by
  simp only [termNonVarPositions, List.mem_filter, mem_termPositions_iff]; constructor
  · rintro ⟨_, h⟩; cases hs : t.subterm? p with | none => simp [hs] at h | some s => simp [hs] at h; exact ⟨s, rfl, h⟩
  · rintro ⟨s, hs, hnv⟩; exact ⟨⟨s, hs⟩, by simp [hs, hnv]⟩

/-- Duplicate-free list of variable identifiers occurring in `t`. -/
def termUniqueVars {F : Type} (t : Term F) : List Nat := dedup t.vars

/-- Membership in `termUniqueVars t` coincides with membership in `t.vars`. -/
theorem mem_termUniqueVars_iff {F : Type} (t : Term F) (x : Nat) :
    x ∈ (termUniqueVars t) <-> x ∈ t.vars := mem_dedup

/-- A direction `<sym, idx>` encoding symbol `sym` and 0-based child argument index `idx`. -/
structure Dir (F : Type) : Type where
  -- Function symbol along the step.
  sym : F
  -- Zero-indexed argument branch (`0` corresponds to paper index `1`).
  idx : Nat
  deriving DecidableEq, Repr

/-- Computes the root-to-position direction string `path(t, p)` (returning `[]` off-tree). -/
def termPath {F : Type} : Term F -> Pos -> List (Dir F)
  | _, [] => [] | .var _, _ :: _ => []
  | .app f args, i :: p => match args[i]? with | some a => Dir.mk f i :: termPath a p | none => []

/-- Partial root-to-position direction string returning `none` when `p` is off-tree. -/
def termPath? {F : Type} : Term F -> Pos -> Option (List (Dir F))
  | _, [] => some [] | .var _, _ :: _ => none
  | .app f args, i :: p => match args[i]? with
    | some a => (termPath? a p).map (fun ds => Dir.mk f i :: ds) | none => none

/-- Whenever `t.subterm? p = some s`, `termPath? t p` equals `some (termPath t p)`. -/
theorem termPath?_eq_some_termPath {F : Type} :
    forall {t s : Term F} {p : Pos}, t.subterm? p = some s -> termPath? t p = some (termPath t p)
  | _, _, [], _ => rfl | .var _, _, _ :: _, h => by simp [Term.subterm?] at h
  | .app _ args, _, i :: p, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => simp [hi] at h | some a => simp [hi] at h; simp [termPath?, termPath, hi, termPath?_eq_some_termPath h]

/-- Length of `termPath t p` equals `p.length` at every valid position `p`. -/
theorem termPath_length_eq {F : Type} :
    forall {t s : Term F} {p : Pos}, t.subterm? p = some s -> (termPath t p).length = p.length
  | _, _, [], _ => rfl | .var _, _, _ :: _, h => by simp [Term.subterm?] at h
  | .app _ args, _, i :: p, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => simp [hi] at h | some a => simp [hi] at h; simp [termPath, hi, termPath_length_eq h]

/-- Concatenation law for `termPath` at a valid position `p`. -/
theorem termPath_append {F : Type} :
    forall {t s : Term F} {p : Pos} (q : Pos),
      t.subterm? p = some s -> termPath t (p ++ q) = termPath t p ++ termPath s q
  | _, _, [], _, h => by cases h; rfl | .var _, _, _ :: _, _, h => by simp [Term.subterm?] at h
  | .app f args, _, i :: p, q, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => simp [hi] at h | some a => simp [hi] at h; simp [List.cons_append, termPath, hi, termPath_append q h]

/-- Substitution preserves the path from the root down to any position of `t`. -/
theorem termPath_subst {F : Type} (sigma : Nat -> Term F) :
    forall {t s : Term F} {p : Pos}, t.subterm? p = some s -> termPath (t.subst sigma) p = termPath t p
  | _, _, [], _ => rfl | .var _, _, _ :: _, h => by simp [Term.subterm?] at h
  | .app f args, _, i :: p, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => simp [hi] at h
    | some a => simp [hi] at h; rw [Term.subst_app]; simp only [termPath, List.getElem?_map, hi, Option.map_some]
                exact congrArg (Dir.mk f i :: ·) (termPath_subst sigma h)

/-- Replacing at `p` yields `termPath t p ++ termPath u q` at `p ++ q`. -/
theorem termPath_replace_below {F : Type} :
    forall {t s : Term F} {p : Pos} (u : Term F) (q : Pos),
      t.subterm? p = some s -> termPath (t.replace p u) (p ++ q) = termPath t p ++ termPath u q
  | _, _, [], _, _, _ => rfl | .var _, _, _ :: _, _, _, h => by simp [Term.subterm?] at h
  | .app f args, _, i :: p, u, q, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => simp [hi] at h
    | some a => simp [hi] at h; simp only [List.cons_append, Term.replace, hi, termPath, getElem?_set_self_of_some hi]
                exact congrArg (Dir.mk f i :: ·) (termPath_replace_below u q h)

/-- Replacing at `p` preserves `termPath t p`. -/
theorem termPath_replace_self {F : Type} {t s : Term F} {p : Pos} (u : Term F)
    (h : t.subterm? p = some s) : termPath (t.replace p u) p = termPath t p := by
  have hp := termPath_replace_below u [] h; simp only [List.append_nil, termPath] at hp; exact hp

/-- Replacing strictly below `p` preserves `termPath t p`. -/
theorem termPath_replace_above {F : Type} :
    forall (t u : Term F) (p r : Pos), termPath (t.replace (p ++ r) u) p = termPath t p
  | _, _, [], _ => rfl | .var _, _, _ :: _, _ => rfl
  | .app f args, u, i :: p, r => by
    simp only [List.cons_append, Term.replace, termPath]; cases hi : args[i]? with
    | none => simp [hi, termPath]
    | some a => simp only [termPath]; rw [getElem?_set_self_of_some hi]
                exact congrArg (Dir.mk f i :: ·) (termPath_replace_above a u p r)

/-- Replacing at a position parallel to `q` preserves `termPath t q`. -/
theorem termPath_replace_parallel {F : Type} :
    forall (t u : Term F) {p q : Pos}, Pos.Parallel p q -> termPath (t.replace p u) q = termPath t q
  | _, _, [], q, hpar => False.elim (hpar.1 ⟨q, rfl⟩)
  | _, _, _, [], _ => rfl | .var _, _, _ :: _, _ :: _, _ => rfl
  | .app f args, u, i :: p, j :: q, hpar => by
    simp only [Term.replace]; cases hi : args[i]? with
    | none => rfl
    | some a =>
      simp only [termPath]; by_cases hij : i = j
      · subst hij; rw [getElem?_set_self_of_some hi, hi]
        exact congrArg (fun ds => Dir.mk f i :: ds) (termPath_replace_parallel a u
          (And.intro (fun ⟨r, hr⟩ => hpar.1 (Exists.intro r (by simp [hr])))
            (fun ⟨r, hr⟩ => hpar.2 (Exists.intro r (by simp [hr])))))
      · rw [List.getElem?_set_ne hij]

/-- Variable shifting preserves paths at valid positions. -/
theorem termPath_termShiftVars {F : Type} (offset : Nat) {t s : Term F} {p : Pos}
    (hp : t.subterm? p = some s) : termPath (termShiftVars offset t) p = termPath t p :=
  termPath_subst _ hp

/-- Builds a context `(ctx, p)` hosting `body` at position `p` with exact path `u`. -/
def buildContextForPath {F : Type} : List (Dir F) -> Term F -> Term F × Pos
  | [], body => (body, [])
  | d :: ds, body =>
    let res := buildContextForPath ds body
    (.app d.sym (List.replicate d.idx (.var 0) ++ [res.1]), d.idx :: res.2)

/-- `buildContextForPath u body` places `body` at `p` with exact path `u`. -/
theorem buildContextForPath_spec {F : Type} :
    forall (u : List (Dir F)) (body : Term F),
      (buildContextForPath u body).1.subterm? (buildContextForPath u body).2 = some body /\
      termPath (buildContextForPath u body).1 (buildContextForPath u body).2 = u
  | [], _ => And.intro rfl rfl
  | d :: ds, body => by
    have ih := buildContextForPath_spec ds body; simp only [buildContextForPath]
    have hget : (List.replicate d.idx (Term.var 0) ++ [(buildContextForPath ds body).1])[d.idx]? =
        some (buildContextForPath ds body).1 := by
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
    exact And.intro (by simp only [Term.subterm?, hget]; exact ih.1)
      (by simp only [termPath, hget]; exact congrArg (fun ds' => Dir.mk d.sym d.idx :: ds') ih.2)

/-! ## Section 2: Complete DFAs, Quotients (`Lemma 27`), and Emptiness (`Lemma 29`) -/

/-- A deterministic and complete finite automaton (`DFA alpha Q`) over alphabet `alpha`. -/
structure DFA (alpha Q : Type) : Type where
  -- Unique initial state (`|Q_I| = 1`).
  init : Q
  -- Final (accepting) state indicator.
  accept : Q -> Bool
  -- Total deterministic transition function (`|delta(q, a)| = 1`).
  step : Q -> alpha -> Q

/-- Evaluates a `DFA` from state `q` along word `w`. -/
def DFA.run {alpha Q : Type} (A : DFA alpha Q) : Q -> List alpha -> Q
  | q, [] => q | q, a :: w => A.run (A.step q a) w

/-- `DFA.run` distributes across word concatenation `u ++ w`. -/
theorem DFA.run_append {alpha Q : Type} (A : DFA alpha Q) :
    forall (q : Q) (u w : List alpha), A.run q (u ++ w) = A.run (A.run q u) w
  | _, [], _ => rfl | q, a :: u, w => DFA.run_append A (A.step q a) u w

/-- The residual language `L_A(q)` accepted from state `q`. -/
def DFA.langFrom {alpha Q : Type} (A : DFA alpha Q) (q : Q) (w : List alpha) : Prop :=
  A.accept (A.run q w) = true

/-- The language `L_A` accepted from `A.init`. -/
def DFA.lang {alpha Q : Type} (A : DFA alpha Q) (w : List alpha) : Prop := A.langFrom A.init w

/-- Complement automaton `Abar` (`Q_f' = Q \ Q_f`). -/
def DFA.compl {alpha Q : Type} (A : DFA alpha Q) : DFA alpha Q := ⟨A.init, (!A.accept ·), A.step⟩

/-- Product intersection automaton `A1 cap A2`. -/
def DFA.inter {alpha Q1 Q2 : Type} (A1 : DFA alpha Q1) (A2 : DFA alpha Q2) : DFA alpha (Q1 × Q2) :=
  ⟨(A1.init, A2.init), fun pq => A1.accept pq.1 && A2.accept pq.2, fun pq a => (A1.step pq.1 a, A2.step pq.2 a)⟩

/-- Automaton `(Sigma, Q, {q}, Q_f, delta)` recognizing `L_A(q)`. -/
def DFA.withInit {alpha Q : Type} (A : DFA alpha Q) (q : Q) : DFA alpha Q := ⟨q, A.accept, A.step⟩

/-- Left-quotient automaton `A^{w-}` shifting the initial state to `A.run A.init w`. -/
def DFA.leftQuot {alpha Q : Type} (A : DFA alpha Q) (w : List alpha) : DFA alpha Q := A.withInit (A.run A.init w)

/-- Right-quotient automaton `A^{-w}` accepting states reaching `Q_f` via `w`. -/
def DFA.rightQuot {alpha Q : Type} (A : DFA alpha Q) (w : List alpha) : DFA alpha Q :=
  ⟨A.init, fun q => A.accept (A.run q w), A.step⟩

/-- Left language quotient `L^{w-} = { u | w ++ u in L }`. -/
def leftQuotLang {alpha : Type} (L : List alpha -> Prop) (w u : List alpha) : Prop := L (w ++ u)

/-- Right language quotient `L^{-w} = { u | u ++ w in L }`. -/
def rightQuotLang {alpha : Type} (L : List alpha -> Prop) (w u : List alpha) : Prop := L (u ++ w)

/-- Complement automaton accepts `Dir* \ L_A`. -/
theorem DFA.lang_compl {alpha Q : Type} (A : DFA alpha Q) (w : List alpha) :
    A.compl.lang w <-> Not (A.lang w) := by
  have hr : forall q, A.compl.run q w = A.run q w := fun q => by
    induction w generalizing q with | nil => rfl | cons a ws ih => exact ih (A.step q a)
  simp only [DFA.lang, DFA.langFrom]; rw [hr]; simp only [DFA.compl]; cases A.accept (A.run A.init w) <;> simp

/-- Product automaton run tracks both components in parallel. -/
theorem DFA.run_inter {alpha Q1 Q2 : Type} (A1 : DFA alpha Q1) (A2 : DFA alpha Q2) :
    forall (q1 : Q1) (q2 : Q2) (w : List alpha), (A1.inter A2).run (q1, q2) w = (A1.run q1 w, A2.run q2 w)
  | _, _, [] => rfl | q1, q2, a :: w => DFA.run_inter A1 A2 (A1.step q1 a) (A2.step q2 a) w

/-- Product automaton accepts `L_{A1} cap L_{A2}`. -/
theorem DFA.lang_inter {alpha Q1 Q2 : Type} (A1 : DFA alpha Q1) (A2 : DFA alpha Q2)
    (w : List alpha) : (A1.inter A2).lang w <-> A1.lang w /\ A2.lang w := by
  simp only [DFA.lang, DFA.langFrom]
  change (A1.inter A2).accept ((A1.inter A2).run (A1.init, A2.init) w) = true <-> _
  rw [DFA.run_inter]; simp [DFA.inter]

/-- `A.withInit q` recognizes `L_A(q)`. -/
theorem DFA.lang_withInit {alpha Q : Type} (A : DFA alpha Q) (q : Q) (w : List alpha) :
    (A.withInit q).lang w <-> A.langFrom q w := by
  have hr : forall q0, (A.withInit q).run q0 w = A.run q0 w := fun q0 => by
    induction w generalizing q0 with | nil => rfl | cons a ws ih => exact ih (A.step q0 a)
  simp only [DFA.lang, DFA.langFrom]; rw [hr]; rfl

/-- **Lemma 27 (Left Quotient, p. 6:10):** `L_{A^{w-}} = (L_A)^{w-}`. -/
theorem lemma27_leftQuot {alpha Q : Type} (A : DFA alpha Q) (w u : List alpha) :
    (A.leftQuot w).lang u <-> leftQuotLang A.lang w u := by
  rw [DFA.leftQuot, DFA.lang_withInit]; simp only [DFA.langFrom, leftQuotLang, DFA.lang, DFA.run_append]

/-- **Lemma 27 (Right Quotient, p. 6:10):** `L_{A^{-w}} = (L_A)^{-w}`. -/
theorem lemma27_rightQuot {alpha Q : Type} (A : DFA alpha Q) (w u : List alpha) :
    (A.rightQuot w).lang u <-> rightQuotLang A.lang w u := by
  have hr : forall q0, (A.rightQuot w).run q0 u = A.run q0 u := fun q0 => by
    induction u generalizing q0 with | nil => rfl | cons a us ih => exact ih (A.step q0 a)
  simp only [DFA.lang, DFA.langFrom]; rw [hr]; simp only [DFA.rightQuot, rightQuotLang]
  rw [DFA.lang, DFA.langFrom, DFA.run_append]

/-- Inserts `q` into `xs` only if not already present. -/
def insertNew {Q : Type} [DecidableEq Q] (xs : List Q) (q : Q) : List Q :=
  if q ∈ xs then xs else q :: xs

/-- One saturation round closing `visited` under all `alphaList`-transitions. -/
def reachRound {alpha Q : Type} [DecidableEq Q] (A : DFA alpha Q) (alphaList : List alpha)
    (visited : List Q) : List Q :=
  visited.foldl (fun acc q => alphaList.foldl (fun acc' a => insertNew acc' (A.step q a)) acc) visited

/-- Iterates `reachRound` for `steps` rounds starting from `visited`. -/
def iterReach {alpha Q : Type} [DecidableEq Q] (A : DFA alpha Q) (alphaList : List alpha) :
    Nat -> List Q -> List Q
  | 0, visited => visited
  | n + 1, visited => iterReach A alphaList n (reachRound A alphaList visited)

/-- Computes the reachable state list of `A` bounded by `allQ.length` rounds. -/
def DFA.reachableStates {alpha Q : Type} [DecidableEq Q]
    (A : DFA alpha Q) (allQ : List Q) (alphaList : List alpha) : List Q :=
  iterReach A alphaList allQ.length [A.init]

private theorem mem_insertNew_iff {Q : Type} [DecidableEq Q] (xs : List Q) (q x : Q) :
    x ∈ (insertNew xs q) <-> x = q \/ x ∈ xs := by
  unfold insertNew; by_cases h : q ∈ xs
  · rw [ite_of_true h]; exact Iff.intro Or.inr (fun h1 => h1.elim (fun e => e ▸ h) id)
  · rw [ite_of_false h, List.mem_cons]

private theorem noDup_insertNew {Q : Type} [DecidableEq Q] {xs : List Q} (q : Q)
    (hnd : NoDup xs) : NoDup (insertNew xs q) := by
  unfold insertNew; by_cases h : q ∈ xs
  · rw [ite_of_true h]; exact hnd
  · rw [ite_of_false h]; exact NoDup.cons h hnd

private theorem mem_foldl_insertNew_step {alpha Q : Type} [DecidableEq Q]
    (A : DFA alpha Q) (q : Q) :
    forall (as : List alpha) (acc : List Q) (x : Q),
      x ∈ (as.foldl (fun acc' a => insertNew acc' (A.step q a)) acc) <->
        x ∈ acc \/ Exists fun a => a ∈ as /\ x = A.step q a
  | [], _, _ => Iff.intro Or.inl (fun h => h.elim id fun ⟨_, ha, _⟩ => absurd ha List.not_mem_nil)
  | a :: as, acc, x => by
    simp only [List.foldl_cons, mem_foldl_insertNew_step A q as, mem_insertNew_iff]; constructor
    · rintro ((hx | hacc) | ⟨b, hb, hxb⟩)
      · exact Or.inr ⟨a, List.mem_cons_self .., hx⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hxb⟩
    · rintro (hacc | ⟨b, hb, hxb⟩)
      · exact Or.inl (Or.inr hacc)
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inl (Or.inl hxb)
        · exact Or.inr ⟨b, hb', hxb⟩

private theorem noDup_foldl_insertNew_step {alpha Q : Type} [DecidableEq Q] (A : DFA alpha Q) (q : Q) :
    forall (as : List alpha) (acc : List Q),
      NoDup acc -> NoDup (as.foldl (fun acc' a => insertNew acc' (A.step q a)) acc)
  | [], _, hnd => hnd
  | a :: as, acc, hnd => noDup_foldl_insertNew_step A q as (insertNew acc (A.step q a)) (noDup_insertNew _ hnd)

private theorem mem_foldl_reachRound {alpha Q : Type} [DecidableEq Q] (A : DFA alpha Q) (alphaList : List alpha) :
    forall (qs acc : List Q) (x : Q),
      x ∈ (qs.foldl (fun acc q => alphaList.foldl (fun acc' a => insertNew acc' (A.step q a)) acc) acc) <->
        x ∈ acc \/ Exists fun q => q ∈ qs /\ Exists fun a => a ∈ alphaList /\ x = A.step q a
  | [], _, _ => Iff.intro Or.inl (fun h => h.elim id fun ⟨_, hq, _⟩ => absurd hq List.not_mem_nil)
  | q :: qs, acc, x => by
    simp only [List.foldl_cons, mem_foldl_reachRound A alphaList qs, mem_foldl_insertNew_step]; constructor
    · rintro ((hacc | ⟨a, ha, hxa⟩) | ⟨q', hq', a, ha, hxa⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨q, List.mem_cons_self .., a, ha, hxa⟩
      · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', a, ha, hxa⟩
    · rintro (hacc | ⟨q', hq', a, ha, hxa⟩)
      · exact Or.inl (Or.inl hacc)
      · rcases List.mem_cons.mp hq' with rfl | hq''
        · exact Or.inl (Or.inr ⟨a, ha, hxa⟩)
        · exact Or.inr ⟨q', hq'', a, ha, hxa⟩

private theorem noDup_foldl_reachRound {alpha Q : Type} [DecidableEq Q] (A : DFA alpha Q) (alphaList : List alpha) :
    forall (qs acc : List Q), NoDup acc ->
      NoDup (qs.foldl (fun acc q => alphaList.foldl (fun acc' a => insertNew acc' (A.step q a)) acc) acc)
  | [], _, hnd => hnd
  | q :: qs, acc, hnd => noDup_foldl_reachRound A alphaList qs _ (noDup_foldl_insertNew_step A q alphaList acc hnd)

private theorem nodup_length_le_of_subset_g {Q : Type} [DecidableEq Q] :
    forall {xs ys : List Q}, NoDup xs -> (forall x, x ∈ xs -> x ∈ ys) -> xs.length <= ys.length
  | [], ys, _, _ => Nat.zero_le ys.length
  | x :: xs, ys, NoDup.cons hnot hnd, hsub => by
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hsplit : Exists fun pre : List Q => Exists fun post : List Q => ys = pre ++ x :: post := by
      clear hnot hnd hsub; induction ys with
      | nil => exact nomatch hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hy
        · exact ⟨[], ys, rfl⟩
        · rcases ih hy with ⟨pre, post, rfl⟩; exact ⟨y :: pre, post, rfl⟩
    rcases hsplit with ⟨pre, post, rfl⟩
    have hle := nodup_length_le_of_subset_g (ys := pre ++ post) hnd fun z hz => by
      rcases List.mem_append.mp (hsub z (List.mem_cons_of_mem _ hz)) with hp | hxp
      · exact List.mem_append_left post hp
      · exact (List.mem_cons.mp hxp).elim (fun e => False.elim (hnot (e ▸ hz))) (List.mem_append_right pre)
    simp only [List.length_append, List.length_cons] at hle ⊢; omega

private theorem iterReach_mono {alpha Q : Type} [DecidableEq Q] (A : DFA alpha Q) (alphaList : List alpha) :
    forall (n : Nat) {vis : List Q} {x : Q}, x ∈ vis -> x ∈ (iterReach A alphaList n vis)
  | 0, _, _, hx => hx
  | n + 1, vis, x, hx => iterReach_mono A alphaList n ((mem_foldl_reachRound A alphaList vis vis x).mpr (Or.inl hx))

private theorem noDup_iterReach {alpha Q : Type} [DecidableEq Q] (A : DFA alpha Q) (alphaList : List alpha) :
    forall (n : Nat) {vis : List Q}, NoDup vis -> NoDup (iterReach A alphaList n vis)
  | 0, _, hnd => hnd
  | n + 1, vis, hnd => noDup_iterReach A alphaList n (noDup_foldl_reachRound A alphaList vis vis hnd)

private theorem reachRound_length_ge {alpha Q : Type} [DecidableEq Q]
    (A : DFA alpha Q) (alphaList : List alpha) {vis : List Q} (hnd : NoDup vis) :
    vis.length <= (reachRound A alphaList vis).length :=
  nodup_length_le_of_subset_g hnd (fun x hx => (mem_foldl_reachRound A alphaList vis vis x).mpr (Or.inl hx))

private theorem iterReach_exists_stabilize {alpha Q : Type} [DecidableEq Q]
    (A : DFA alpha Q) (alphaList : List alpha) (allQ : List Q) (hAll : forall q : Q, q ∈ allQ) :
    forall (n : Nat) (vis : List Q), NoDup vis -> n + vis.length > allQ.length ->
      Exists fun k => k < n /\
        (reachRound A alphaList (iterReach A alphaList k vis)).length = (iterReach A alphaList k vis).length
  | 0, vis, hnd, _ => by have hle := nodup_length_le_of_subset_g hnd (fun q _ => hAll q); omega
  | n + 1, vis, hnd, hgt => by
    let vis' := reachRound A alphaList vis
    by_cases heq : vis'.length = vis.length
    · exact ⟨0, Nat.zero_lt_succ n, heq⟩
    · have hlt : vis.length < vis'.length := Nat.lt_of_le_of_ne (reachRound_length_ge A alphaList hnd) (Ne.symm heq)
      have hgt' : n + vis'.length > allQ.length := by dsimp only [vis'] at hlt ⊢; omega
      rcases iterReach_exists_stabilize A alphaList allQ hAll n vis'
          (noDup_foldl_reachRound A alphaList vis vis hnd) hgt' with ⟨k, hk, hstab⟩
      exact ⟨k + 1, Nat.succ_lt_succ hk, hstab⟩

private theorem iterReach_split_tail {alpha Q : Type} [DecidableEq Q] (A : DFA alpha Q) (alphaList : List alpha) :
    forall (n k : Nat) (vis : List Q) {x : Q},
      k <= n -> x ∈ (iterReach A alphaList k vis) -> x ∈ (iterReach A alphaList n vis)
  | n, 0, _, _, _, hx => iterReach_mono A alphaList n hx
  | 0, _ + 1, _, _, hle, _ => absurd hle (by omega)
  | n + 1, k + 1, vis, _, hle, hx => iterReach_split_tail A alphaList n k _ (Nat.le_of_succ_le_succ hle) hx

/-- Soundness of `DFA.reachableStates`: every enumerated state is reached by an `alphaList`-word. -/
theorem DFA.mem_reachableStates_sound {alpha Q : Type} [DecidableEq Q]
    (A : DFA alpha Q) (allQ : List Q) (alphaList : List alpha) {q : Q}
    (hq : q ∈ (A.reachableStates allQ alphaList)) :
    Exists fun w : List alpha => (forall a, a ∈ w -> a ∈ alphaList) /\ A.run A.init w = q := by
  have hgen : forall (n : Nat) (vis : List Q),
      (forall x, x ∈ vis -> Exists fun w : List alpha => (forall a, a ∈ w -> a ∈ alphaList) /\ A.run A.init w = x) ->
      forall y, y ∈ (iterReach A alphaList n vis) ->
        Exists fun w : List alpha => (forall a, a ∈ w -> a ∈ alphaList) /\ A.run A.init w = y := by
    intro n; induction n with
    | zero => intro _ h y hy; exact h y hy
    | succ n ih =>
      intro vis h y hy; apply ih (reachRound A alphaList vis) _ y hy
      intro x hx; rcases (mem_foldl_reachRound A alphaList vis vis x).mp hx with hxv | ⟨q', hq', a, ha, hxq⟩
      · exact h x hxv
      · rcases h q' hq' with ⟨w, hw, hwq⟩
        exact ⟨w ++ [a], fun b hb => (List.mem_append.mp hb).elim (hw b)
          (fun hb' => by simp only [List.mem_singleton] at hb'; subst hb'; exact ha),
          by rw [DFA.run_append, hwq, hxq]; rfl⟩
  exact hgen allQ.length [A.init] (fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩) q hq

/-- Completeness of `DFA.reachableStates`: every `alphaList`-word ends in `reachableStates`. -/
theorem DFA.mem_reachableStates_complete {alpha Q : Type} [DecidableEq Q]
    (A : DFA alpha Q) (allQ : List Q) (alphaList : List alpha) (hAll : forall q : Q, q ∈ allQ)
    {w : List alpha} (hw : forall a, a ∈ w -> a ∈ alphaList) :
    (A.run A.init w) ∈ (A.reachableStates allQ alphaList) := by
  have hinitNd : NoDup [A.init] := NoDup.cons List.not_mem_nil NoDup.nil
  rcases iterReach_exists_stabilize A alphaList allQ hAll allQ.length [A.init] hinitNd (by simp) with ⟨k, hkn, hstab⟩
  let S := iterReach A alphaList k [A.init]
  have hclosed : forall q, q ∈ S -> forall a, a ∈ alphaList -> (A.step q a) ∈ S :=
    fun q hq a ha => Classical.byContradiction fun hnot => by
      have hle := nodup_length_le_of_subset_g (NoDup.cons hnot (noDup_iterReach A alphaList k hinitNd)) fun z hz =>
        (List.mem_cons.mp hz).elim
          (fun e => e ▸ (mem_foldl_reachRound A alphaList S S (A.step q a)).mpr (Or.inr ⟨q, hq, a, ha, rfl⟩))
          fun hzS => (mem_foldl_reachRound A alphaList S S z).mpr (Or.inl hzS)
      simp only [List.length_cons] at hle
      change (reachRound A alphaList S).length = S.length at hstab
      change S.length + 1 <= (reachRound A alphaList S).length at hle; omega
  have hrun : forall (u : List alpha) (q : Q), q ∈ S -> (forall a, a ∈ u -> a ∈ alphaList) -> (A.run q u) ∈ S := by
    intro u; induction u with
    | nil => intro _ hq _; exact hq
    | cons a us ih =>
      intro q hq hu
      exact ih _ (hclosed q hq a (hu a (List.mem_cons_self ..))) fun b hb => hu b (List.mem_cons_of_mem _ hb)
  exact iterReach_split_tail A alphaList allQ.length k [A.init] (Nat.le_of_lt hkn)
    (hrun w A.init (iterReach_mono A alphaList k (List.mem_cons_self ..)) hw)

/-- Computable emptiness test `L(A) cap alphaList* = empty`. -/
def DFA.isEmptyB {alpha Q : Type} [DecidableEq Q] (A : DFA alpha Q) (allQ : List Q) (alphaList : List alpha) : Bool :=
  (A.reachableStates allQ alphaList).all (fun q => !A.accept q)

/-- Exact correctness of `DFA.isEmptyB`. -/
theorem dfa_isEmptyB_eq_true_iff {alpha Q : Type} [DecidableEq Q]
    (A : DFA alpha Q) (allQ : List Q) (alphaList : List alpha) (hAll : forall q : Q, q ∈ allQ) :
    A.isEmptyB allQ alphaList = true <->
      forall w : List alpha, (forall a, a ∈ w -> a ∈ alphaList) -> Not (A.lang w) := by
  simp only [DFA.isEmptyB, List.all_eq_true, Bool.not_eq_true']; constructor
  · intro h w hw hlang; have hacc := h (A.run A.init w) (A.mem_reachableStates_complete allQ alphaList hAll hw)
    simp only [DFA.lang, DFA.langFrom] at hlang; rw [hlang] at hacc; cases hacc
  · intro h q hq; rcases A.mem_reachableStates_sound allQ alphaList hq with ⟨w, hw, hwq⟩
    cases hacc : A.accept q
    · rfl
    · exact False.elim (h w hw (by simp only [DFA.lang, DFA.langFrom, hwq]; exact hacc))

/-- Cartesian product list of two finite state lists. -/
def prodStateList {Q1 Q2 : Type} (qs1 : List Q1) (qs2 : List Q2) : List (Q1 × Q2) :=
  qs1.flatMap (fun q1 => qs2.map (fun q2 => (q1, q2)))

/-- Completeness of `prodStateList` given covering lists for both components. -/
theorem mem_prodStateList_of_covers {Q1 Q2 : Type} {qs1 : List Q1} {qs2 : List Q2}
    (h1 : forall q1, q1 ∈ qs1) (h2 : forall q2, q2 ∈ qs2) (pq : Q1 × Q2) :
    pq ∈ (prodStateList qs1 qs2) :=
  List.mem_flatMap.mpr ⟨pq.1, h1 pq.1, List.mem_map.mpr ⟨pq.2, h2 pq.2, rfl⟩⟩

/-- Computable language inclusion test `L(A1) <= L(A2)` over `alphaList*`. -/
def DFA.isSubsetB {alpha Q1 Q2 : Type} [DecidableEq Q1] [DecidableEq Q2]
    (A1 : DFA alpha Q1) (A2 : DFA alpha Q2) (allQ1 : List Q1) (allQ2 : List Q2) (alphaList : List alpha) : Bool :=
  (A1.inter A2.compl).isEmptyB (prodStateList allQ1 allQ2) alphaList

/-- Exact correctness of `DFA.isSubsetB`. -/
theorem dfa_isSubsetB_eq_true_iff {alpha Q1 Q2 : Type} [DecidableEq Q1] [DecidableEq Q2]
    (A1 : DFA alpha Q1) (A2 : DFA alpha Q2) (allQ1 : List Q1) (allQ2 : List Q2)
    (alphaList : List alpha) (h1 : forall q1, q1 ∈ allQ1) (h2 : forall q2, q2 ∈ allQ2) :
    DFA.isSubsetB A1 A2 allQ1 allQ2 alphaList = true <->
      forall w : List alpha, (forall a, a ∈ w -> a ∈ alphaList) -> A1.lang w -> A2.lang w := by
  rw [DFA.isSubsetB, dfa_isEmptyB_eq_true_iff _ _ _ (mem_prodStateList_of_covers h1 h2)]
  exact Iff.intro (fun h w hw h1w => Classical.byContradiction fun h2w =>
      h w hw ((DFA.lang_inter A1 A2.compl w).mpr ⟨h1w, (A2.lang_compl w).mpr h2w⟩))
    (fun h w hw hi => let ⟨h1w, h2w⟩ := (DFA.lang_inter A1 A2.compl w).mp hi; (A2.lang_compl w).mp h2w (h w hw h1w))

/-- Computable language equality test `L(A1) = L(A2)` over `alphaList*`. -/
def DFA.isEqB {alpha Q1 Q2 : Type} [DecidableEq Q1] [DecidableEq Q2]
    (A1 : DFA alpha Q1) (A2 : DFA alpha Q2) (allQ1 : List Q1) (allQ2 : List Q2) (alphaList : List alpha) : Bool :=
  DFA.isSubsetB A1 A2 allQ1 allQ2 alphaList && DFA.isSubsetB A2 A1 allQ2 allQ1 alphaList

/-- Exact correctness of `DFA.isEqB`. -/
theorem dfa_isEqB_eq_true_iff {alpha Q1 Q2 : Type} [DecidableEq Q1] [DecidableEq Q2]
    (A1 : DFA alpha Q1) (A2 : DFA alpha Q2) (allQ1 : List Q1) (allQ2 : List Q2)
    (alphaList : List alpha) (h1 : forall q1, q1 ∈ allQ1) (h2 : forall q2, q2 ∈ allQ2) :
    DFA.isEqB A1 A2 allQ1 allQ2 alphaList = true <->
      forall w : List alpha, (forall a, a ∈ w -> a ∈ alphaList) -> (A1.lang w <-> A2.lang w) := by
  simp only [DFA.isEqB, Bool.and_eq_true]
  rw [dfa_isSubsetB_eq_true_iff A1 A2 allQ1 allQ2 alphaList h1 h2,
    dfa_isSubsetB_eq_true_iff A2 A1 allQ2 allQ1 alphaList h2 h1]
  exact Iff.intro (fun ⟨h12, h21⟩ w hw => Iff.intro (h12 w hw) (h21 w hw))
    (fun h => ⟨fun w hw => (h w hw).mp, fun w hw => (h w hw).mpr⟩)

/-- **Lemma 29 (Automata Check for Context Prefix Rewriting, p. 6:11):**
`L0 . path(t, p) <= L` iff `L(A0 cap (Abar)^{-path(t, p)}) = empty`. -/
theorem lemma29_prefix_cond_iff_empty {F Q0 Q : Type} (A0 : DFA (Dir F) Q0) (A : DFA (Dir F) Q)
    (t : Term F) (p : Pos) :
    (forall u : List (Dir F), A0.lang u -> A.lang (u ++ termPath t p)) <->
      forall u : List (Dir F), Not ((A0.inter (A.compl.rightQuot (termPath t p))).lang u) :=
  Iff.intro (fun h u hu => let ⟨hu0, hq⟩ := (DFA.lang_inter A0 _ u).mp hu
    (A.lang_compl _).mp ((lemma27_rightQuot A.compl (termPath t p) u).mp hq) (h u hu0))
   (fun h u hu0 => Classical.byContradiction fun hna => h u ((DFA.lang_inter A0 _ u).mpr
    ⟨hu0, (lemma27_rightQuot A.compl (termPath t p) u).mpr ((A.lang_compl _).mpr hna)⟩))

/-- Computable decision procedure certifying **Lemma 29** over `alphaList*`. -/
def checkPrefixConditionB {F Q0 Q : Type} [DecidableEq Q0] [DecidableEq Q]
    (A0 : DFA (Dir F) Q0) (A : DFA (Dir F) Q) (allQ0 : List Q0) (allQ : List Q)
    (alphaList : List (Dir F)) (t : Term F) (p : Pos) : Bool :=
  (A0.inter (A.compl.rightQuot (termPath t p))).isEmptyB (prodStateList allQ0 allQ) alphaList

/-- Correctness of `checkPrefixConditionB`. -/
theorem checkPrefixConditionB_eq_true_iff {F Q0 Q : Type} [DecidableEq Q0] [DecidableEq Q]
    (A0 : DFA (Dir F) Q0) (A : DFA (Dir F) Q) (allQ0 : List Q0) (allQ : List Q)
    (alphaList : List (Dir F)) (h0 : forall q0, q0 ∈ allQ0) (h : forall q, q ∈ allQ) (t : Term F) (p : Pos) :
    checkPrefixConditionB A0 A allQ0 allQ alphaList t p = true <->
      forall u : List (Dir F), (forall d, d ∈ u -> d ∈ alphaList) -> A0.lang u -> A.lang (u ++ termPath t p) := by
  rw [checkPrefixConditionB, dfa_isEmptyB_eq_true_iff _ _ _ (mem_prodStateList_of_covers h0 h)]
  exact Iff.intro (fun he u hu h0u => Classical.byContradiction fun hna => he u hu ((DFA.lang_inter A0 _ u).mpr
      ⟨h0u, (lemma27_rightQuot A.compl (termPath t p) u).mpr ((A.lang_compl _).mpr hna)⟩))
    (fun himpl u hu hinter => let ⟨h0u, hq⟩ := (DFA.lang_inter A0 _ u).mp hinter
      (A.lang_compl _).mp ((lemma27_rightQuot A.compl (termPath t p) u).mp hq) (himpl u hu h0u))

/-! ## Section 3: pCTRS Rewriting, CS-TRS Embedding, `Lemma 6`, `Def 8`, & `Lemma 10` -/

/-- A prefix-constrained rewrite rule `L : l -> r` (Section 2, p. 6:4). -/
structure PRule (F : Type) : Type where
  -- Regular prefix constraint language `L subset Dir(F)*`.
  lang : List (Dir F) -> Prop
  -- Left-hand side pattern `l`.
  lhs : Term F
  -- Right-hand side pattern `r`.
  rhs : Term F

/-- Standard TRS well-formedness for a pCTRS rule: `l` is not a variable and `Var(r) <= Var(l)`. -/
def PRule.WellFormed {F : Type} (rl : PRule F) : Prop :=
  rl.lhs.isVar = false /\ forall x, x ∈ rl.rhs.vars -> x ∈ rl.lhs.vars

/-- A prefix-constrained term rewrite system (`pCTRS`) is a finite list of `PRule F`. -/
abbrev PCTRS (F : Type) : Type := List (PRule F)

/-- Every rule in `R` is well-formed. -/
def PCTRS.WellFormed {F : Type} (R : PCTRS F) : Prop := forall rl, rl ∈ R -> rl.WellFormed

/-- Position-, rule-, and substitution-labeled one-step rewrite `s ,->_{[p, rl, sigma]} t`. -/
def PStepAt {F : Type} (R : PCTRS F) (p : Pos) (rl : PRule F) (sigma : Nat -> Term F) (s t : Term F) : Prop :=
  rl ∈ R /\ s.subterm? p = some (rl.lhs.subst sigma) /\ rl.lang (termPath s p) /\
    t = s.replace p (rl.rhs.subst sigma)

/-- Unlabeled pCTRS one-step rewrite relation `,->_R` as an `ARS (Term F)`. -/
def PStep {F : Type} (R : PCTRS F) : ARS (Term F) :=
  fun s t => Exists fun p => Exists fun rl => Exists fun sigma => PStepAt R p rl sigma s t

/-- Substitution stability of `PStepAt` (p. 6:4). -/
theorem pStepAt_subst {F : Type} {R : PCTRS F} {p : Pos} {rl : PRule F}
    {sigma tau : Nat -> Term F} {s t : Term F} (h : PStepAt R p rl sigma s t) :
    PStepAt R p rl (compSubst tau sigma) (s.subst tau) (t.subst tau) := by
  rcases h with ⟨hrl, hsub, hlang, rfl⟩
  exact ⟨hrl, by rw [Term.subterm?_subst tau hsub, <- termSubst_compSubst],
    by rw [termPath_subst tau hsub]; exact hlang,
    by rw [termReplace_subst_of_subterm? tau _ hsub, <- termSubst_compSubst]⟩

/-- Substitution stability of `PStep`. -/
theorem pStep_subst {F : Type} {R : PCTRS F} (tau : Nat -> Term F) {s t : Term F}
    (h : PStep R s t) : PStep R (s.subst tau) (t.subst tau) :=
  let ⟨p, rl, sigma, hs⟩ := h; ⟨p, rl, compSubst tau sigma, pStepAt_subst hs⟩

/-- Multi-step reduction `RedStar (PStep R)` is stable under substitution. -/
theorem redStar_pStep_subst {F : Type} {R : PCTRS F} (tau : Nat -> Term F) {s t : Term F}
    (h : RedStar (PStep R) s t) : RedStar (PStep R) (s.subst tau) (t.subst tau) := by
  induction h with | refl => exact RedStar.refl _ | tail _ hs ih => exact RedStar.tail ih (pStep_subst tau hs)

/-- Joinability under `PStep R` is stable under substitution. -/
theorem joinable_pStep_subst {F : Type} {R : PCTRS F} (tau : Nat -> Term F) {s t : Term F}
    (h : Joinable (PStep R) s t) : Joinable (PStep R) (s.subst tau) (t.subst tau) :=
  let ⟨w, hs, ht⟩ := h; ⟨w.subst tau, redStar_pStep_subst tau hs, redStar_pStep_subst tau ht⟩

/-- Context-sensitive replacement map `mu : F -> P(Nat)` (Section 2, p. 6:3). -/
abbrev CSMap (F : Type) : Type := F -> Nat -> Prop

/-- An ordinary rewrite rule `l -> r` without prefix language. -/
structure TRSRule (F : Type) : Type where
  -- Left-hand side pattern.
  lhs : Term F
  -- Right-hand side pattern.
  rhs : Term F

/-- Set of `mu`-replacing positions `Pos_mu(t)` (p. 6:3). -/
def InPosMu {F : Type} (mu : CSMap F) : Term F -> Pos -> Prop
  | _, [] => True | .var _, _ :: _ => False
  | .app f args, i :: p => mu f i /\ Exists fun a => args[i]? = some a /\ InPosMu mu a p

/-- Context-sensitive rewrite step `,->_{(R, mu)}` (p. 6:3). -/
def CSStep {F : Type} (R : List (TRSRule F)) (mu : CSMap F) : ARS (Term F) :=
  fun s t => Exists fun rl => rl ∈ R /\ Exists fun p => Exists fun sigma =>
    InPosMu mu s p /\ s.subterm? p = some (rl.lhs.subst sigma) /\ t = s.replace p (rl.rhs.subst sigma)

/-- Prefix language `L_mu = {<f, i> | i in mu(f)}*` encoding a replacement map `mu` (p. 6:9). -/
def csLang {F : Type} (mu : CSMap F) : List (Dir F) -> Prop := fun w => forall d, d ∈ w -> mu d.sym d.idx

/-- Translation of a CS-TRS `(R, mu)` into an equivalent pCTRS (p. 6:9). -/
def csToPCTRS {F : Type} (R : List (TRSRule F)) (mu : CSMap F) : PCTRS F :=
  R.map fun rl => PRule.mk (csLang mu) rl.lhs rl.rhs

/-- For every valid position `p` of `t`, `p in Pos_mu(t) <-> path(t, p) in L_mu` (p. 6:9). -/
theorem inPosMu_iff_csLang_path {F : Type} (mu : CSMap F) :
    forall {t s : Term F} {p : Pos}, t.subterm? p = some s -> (InPosMu mu t p <-> csLang mu (termPath t p))
  | _, _, [], _ => Iff.intro (fun _ _ hd => absurd hd List.not_mem_nil) (fun _ => trivial)
  | .var _, _, _ :: _, h => by simp [Term.subterm?] at h
  | .app f args, _, i :: p, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => simp [hi] at h
    | some a =>
      simp [hi] at h; have ih := inPosMu_iff_csLang_path mu h
      simp only [InPosMu, termPath, hi, csLang, List.mem_cons]
      exact Iff.intro
        (fun ⟨hmu, _, hb, hbp⟩ d hm => hm.elim (fun e => e ▸ hmu) fun hd => by cases hb; exact ih.mp hbp d hd)
        (fun hall => And.intro (hall (Dir.mk f i) (Or.inl rfl))
          (Exists.intro a (And.intro rfl (ih.mpr fun d hd => hall d (Or.inr hd)))))

/-- **Remark (p. 6:4 / p. 6:9):** CS-TRS rewriting coincides exactly with its pCTRS encoding. -/
theorem csStep_iff_pStep {F : Type} (R : List (TRSRule F)) (mu : CSMap F) (s t : Term F) :
    CSStep R mu s t <-> PStep (csToPCTRS R mu) s t := by
  constructor
  · rintro ⟨rl, hrl, p, sg, hmu, hsub, rfl⟩
    exact ⟨p, PRule.mk (csLang mu) rl.lhs rl.rhs, sg, List.mem_map_of_mem hrl, hsub,
      (inPosMu_iff_csLang_path mu hsub).mp hmu, rfl⟩
  · rintro ⟨p, rl', sg, hrl', hsub, hlang, rfl⟩
    rcases List.mem_map.mp hrl' with ⟨rl, hrl, rfl⟩
    exact ⟨rl, hrl, p, sg, (inPosMu_iff_csLang_path mu hsub).mpr hlang, hsub, rfl⟩

/-- **Lemma 6 (Parallel Peaks, p. 6:5):**
Rewriting at parallel positions `p1 || p2` commutes to a common reduct in one step on each side. -/
theorem lemma6_parallel_peak {F : Type} {R : PCTRS F}
    {p1 p2 : Pos} {rl1 rl2 : PRule F} {sigma1 sigma2 : Nat -> Term F} {t t1 t2 : Term F}
    (h1 : PStepAt R p1 rl1 sigma1 t t1) (h2 : PStepAt R p2 rl2 sigma2 t t2) (hpar : Pos.Parallel p1 p2) :
    Exists fun t3 => PStepAt R p2 rl2 sigma2 t1 t3 /\ PStepAt R p1 rl1 sigma1 t2 t3 := by
  rcases h1 with ⟨hr1, hsub1, hlang1, rfl⟩; rcases h2 with ⟨hr2, hsub2, hlang2, rfl⟩
  exact ⟨(t.replace p1 (rl1.rhs.subst sigma1)).replace p2 (rl2.rhs.subst sigma2),
    ⟨hr2, by rw [Term.subterm?_replace_parallel _ _ hpar, hsub2],
      by rw [termPath_replace_parallel _ _ hpar]; exact hlang2, rfl⟩,
    ⟨hr1, by rw [Term.subterm?_replace_parallel _ _ (Pos.parallel_symm hpar), hsub1],
      by rw [termPath_replace_parallel _ _ (Pos.parallel_symm hpar)]; exact hlang1,
      by rw [Term.replace_comm_parallel _ _ _ hpar]⟩⟩

/-- **Repaired Definition 8 (Prefix-Preserving pCTRS, p. 6:5):**
Split into two independent clauses:
1. *Left-homogeneity:* every two occurrences `p, p'` of `x` in `l1` preserve `L2` membership.
2. *RHS preservation:* every occurrence `p''` of `x` in `r1` preserves `L2` membership.
Separating (1) from `forall p'' in Pos(r1, x)` fixes the published vacuous-quantifier bug when
`l1` is non-left-linear and `r1` erases `x`. -/
def PrefixPreserving {F : Type} (R : PCTRS F) : Prop :=
  (forall rl1, rl1 ∈ R -> forall rl2, rl2 ∈ R -> forall x, x ∈ rl1.lhs.vars ->
    forall p p' : Pos, rl1.lhs.subterm? p = some (.var x) -> rl1.lhs.subterm? p' = some (.var x) ->
    forall u w : List (Dir F), rl1.lang u -> rl2.lang (u ++ termPath rl1.lhs p ++ w) ->
      rl2.lang (u ++ termPath rl1.lhs p' ++ w)) /\
  (forall rl1, rl1 ∈ R -> forall rl2, rl2 ∈ R -> forall x, x ∈ rl1.lhs.vars ->
    forall p p'' : Pos, rl1.lhs.subterm? p = some (.var x) -> rl1.rhs.subterm? p'' = some (.var x) ->
    forall u w : List (Dir F), rl1.lang u -> rl2.lang (u ++ termPath rl1.lhs p ++ w) ->
      rl2.lang (u ++ termPath rl1.rhs p'' ++ w))

/-- Literal phrasing of Definition 8 (single nested `forall p''` quantifier), retained solely to
certify the non-left-linear erasing vacuity counterexample. -/
def PrefixPreservingLiteral {F : Type} (R : PCTRS F) : Prop :=
  forall rl1, rl1 ∈ R -> forall rl2, rl2 ∈ R -> forall x, x ∈ rl1.lhs.vars ->
    forall p p' p'' : Pos, rl1.lhs.subterm? p = some (.var x) -> rl1.lhs.subterm? p' = some (.var x) ->
    rl1.rhs.subterm? p'' = some (.var x) ->
    forall u w : List (Dir F), rl1.lang u -> rl2.lang (u ++ termPath rl1.lhs p ++ w) ->
      rl2.lang (u ++ termPath rl1.lhs p' ++ w) /\ rl2.lang (u ++ termPath rl1.rhs p'' ++ w)

/-- Repaired `PrefixPreserving` implies the literal conjunction whenever `p''` exists. -/
theorem prefixPreserving_implies_literal {F : Type} {R : PCTRS F}
    (hpp : PrefixPreserving R) : PrefixPreservingLiteral R :=
  fun rl1 h1 rl2 h2 x hx p p' p'' hp hp' hp'' u w hu h2u =>
    And.intro (hpp.1 rl1 h1 rl2 h2 x hx p p' hp hp' u w hu h2u)
      (hpp.2 rl1 h1 rl2 h2 x hx p p'' hp hp'' u w hu h2u)

private theorem replace_arg_eq {F : Type} {c : Term F} {pc : Pos} {f : F}
    {pre post : List (Term F)} {a b : Term F}
    (hc : c.subterm? pc = some (.app f (pre ++ a :: post))) :
    c.replace (pc ++ [pre.length]) b = c.replace pc (.app f (pre ++ b :: post)) := by
  have hrep := Term.replace_replace_below (t := c) (p := pc) (r := [pre.length]) (.app f (pre ++ a :: post)) b hc
  rw [Term.replace_self hc] at hrep; rw [hrep]; congr 1
  simp only [Term.replace, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  congr 1; exact List.ext_getElem (by simp) fun k hk _ => by
    by_cases hkl : k < pre.length
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left hkl, List.getElem_append_left hkl]
    · by_cases hke : k = pre.length
      · subst hke; rw [List.getElem_set_self, List.getElem_append_right (Nat.le_refl _)]; simp
      · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [show k - pre.length = (k - (pre.length + 1)) + 1 by omega]

private theorem redStar_replace_subst_var {F : Type} {R : PCTRS F}
    (rl2 : PRule F) (hrl2 : rl2 ∈ R) (x : Nat) (w : Pos) (sigma2 sigma1 sigma1' : Nat -> Term F)
    (hxsub : (sigma1 x).subterm? w = some (rl2.lhs.subst sigma2))
    (hxeq : sigma1' x = (sigma1 x).replace w (rl2.rhs.subst sigma2))
    (hy : forall y, Not (y = x) -> sigma1' y = sigma1 y) :
    forall (s : Term F) (uPre : List (Dir F)),
      (forall q, s.subterm? q = some (.var x) -> rl2.lang (uPre ++ termPath s q ++ termPath (sigma1 x) w)) ->
      forall (ctx : Term F) (pCtx : Pos), ctx.subterm? pCtx = some (s.subst sigma1) ->
        termPath ctx pCtx = uPre -> RedStar (PStep R) ctx (ctx.replace pCtx (s.subst sigma1')) := by
  intro s
  refine Term.ind (P := fun s => forall (uPre : List (Dir F)),
      (forall q, s.subterm? q = some (.var x) -> rl2.lang (uPre ++ termPath s q ++ termPath (sigma1 x) w)) ->
      forall (ctx : Term F) (pCtx : Pos), ctx.subterm? pCtx = some (s.subst sigma1) ->
        termPath ctx pCtx = uPre -> RedStar (PStep R) ctx (ctx.replace pCtx (s.subst sigma1'))) ?_ ?_ s
  · intro y uPre hlang ctx pCtx hsub hpath; by_cases hyx : y = x
    · subst hyx; have hsuby : ctx.subterm? pCtx = some (sigma1 y) := hsub
      have hrep := Term.replace_replace_below (t := ctx) (p := pCtx) (r := w) (sigma1 y) (rl2.rhs.subst sigma2) hsuby
      rw [Term.replace_self hsuby] at hrep
      refine RedStar.single ⟨pCtx ++ w, rl2, sigma2, hrl2, by rw [Term.subterm?_append, hsuby]; exact hxsub,
        by rw [termPath_append w hsuby, hpath]; simpa [termPath] using hlang [] rfl, ?_⟩
      change ctx.replace pCtx (sigma1' y) = ctx.replace (pCtx ++ w) (rl2.rhs.subst sigma2); rw [hxeq, hrep]
    · have hsuby : ctx.subterm? pCtx = some (sigma1 y) := hsub
      change RedStar (PStep R) ctx (ctx.replace pCtx (sigma1' y))
      rw [hy y hyx, Term.replace_self hsuby]; exact RedStar.refl ctx
  · intro f args ih uPre hlang ctx pCtx hsub hpath
    have hwalk : forall (pre xs : List (Term F)),
        (forall a, a ∈ xs -> forall (uP : List (Dir F)),
          (forall q, a.subterm? q = some (.var x) -> rl2.lang (uP ++ termPath a q ++ termPath (sigma1 x) w)) ->
          forall (c : Term F) (pc : Pos), c.subterm? pc = some (a.subst sigma1) ->
            termPath c pc = uP -> RedStar (PStep R) c (c.replace pc (a.subst sigma1'))) ->
        (forall j (hj : j < xs.length) q, xs[j].subterm? q = some (.var x) ->
          rl2.lang (uPre ++ [Dir.mk f (pre.length + j)] ++ termPath xs[j] q ++ termPath (sigma1 x) w)) ->
        forall (c : Term F) (pc : Pos),
          c.subterm? pc = some (.app f (pre.map (Term.subst sigma1') ++ xs.map (Term.subst sigma1))) ->
          termPath c pc = uPre -> RedStar (PStep R) c
            (c.replace pc (.app f (pre.map (Term.subst sigma1') ++ xs.map (Term.subst sigma1')))) := by
      intro pre xs; induction xs generalizing pre with
      | nil => intro _ _ c pc hc _; simp only [List.map_nil, List.append_nil] at hc ⊢
               rw [Term.replace_self hc]; exact RedStar.refl c
      | cons a as iha =>
        intro hih hlang_xs c pc hc hcp
        have hlenEq : (pre.map (Term.subst sigma1')).length = pre.length := List.length_map ..
        have hget : (pre.map (Term.subst sigma1') ++ (a :: as).map (Term.subst sigma1))[pre.length]? =
            some (a.subst sigma1) := by rw [<- hlenEq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have hcsub : c.subterm? (pc ++ [pre.length]) = some (a.subst sigma1) := by
          rw [Term.subterm?_append, hc]; dsimp only [Option.bind, Term.subterm?]; rw [hget]
        have hcpath : termPath c (pc ++ [pre.length]) = uPre ++ [Dir.mk f pre.length] := by
          rw [termPath_append [pre.length] hc, hcp]; dsimp only [termPath]; rw [hget]
        have hstep1 := hih a (List.mem_cons_self ..) (uPre ++ [Dir.mk f pre.length])
          (fun q hq => hlang_xs 0 (by simp) q hq) c (pc ++ [pre.length]) hcsub hcpath
        have hc1eq : c.replace (pc ++ [pre.length]) (a.subst sigma1') =
            c.replace pc (.app f ((pre ++ [a]).map (Term.subst sigma1') ++ as.map (Term.subst sigma1))) := by
          simpa [hlenEq, List.map_append, List.append_assoc] using replace_arg_eq (pre := pre.map (Term.subst sigma1'))
            (post := as.map (Term.subst sigma1)) (b := a.subst sigma1') (by simpa using hc)
        have hstep2 := iha (pre ++ [a]) (fun b hb => hih b (List.mem_cons_of_mem _ hb)) (fun j hj q hq => by
            have h0 := hlang_xs (j + 1) (by simp at hj ⊢; omega) q hq
            simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at h0 ⊢
            rw [show pre.length + 1 + j = pre.length + (j + 1) by omega]; exact h0)
          (c.replace (pc ++ [pre.length]) (a.subst sigma1')) pc
          (by rw [hc1eq]; exact Term.subterm?_replace_same _ hc) (by rw [termPath_replace_above, hcp])
        rw [hc1eq] at hstep1; rw [hc1eq, Term.replace_replace_same _ _ hc] at hstep2
        have hc2 : c.replace pc (.app f ((pre ++ [a]).map (Term.subst sigma1') ++ as.map (Term.subst sigma1'))) =
            c.replace pc (.app f (pre.map (Term.subst sigma1') ++ (a :: as).map (Term.subst sigma1'))) := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
        rw [hc2] at hstep2; exact RedStar.trans hstep1 hstep2
    have hlang_args : forall j (hj : j < args.length) q, args[j].subterm? q = some (.var x) ->
        rl2.lang (uPre ++ [Dir.mk f (0 + j)] ++ termPath args[j] q ++ termPath (sigma1 x) w) := fun j hj q hq => by
      have h0 := hlang (j :: q) (by simp [Term.subterm?, List.getElem?_eq_getElem hj, hq])
      have hp : termPath (.app f args) (j :: q) = [Dir.mk f j] ++ termPath args[j] q := by
        simp [termPath, List.getElem?_eq_getElem hj]
      rw [hp] at h0; simpa [Nat.zero_add, List.append_assoc] using h0
    rw [Term.subst_app] at hsub ⊢; exact hwalk [] args ih hlang_args ctx pCtx (by simpa using hsub) hpath

private theorem hole_subst_eq {F : Type} (x xFresh : Nat) (hxne : Not (x = xFresh)) :
    forall (s : Term F) (sig : Nat -> Term F) (val : Term F) {q : Pos},
      Not (xFresh ∈ s.vars) -> s.subterm? q = some (.var x) ->
      (s.replace q (.var xFresh)).subst (fun z => if z = xFresh then val else sig z) = (s.subst sig).replace q val := by
  intro s sig val; refine Term.ind (P := fun s => forall {q : Pos}, Not (xFresh ∈ s.vars) ->
      s.subterm? q = some (.var x) ->
      (s.replace q (.var xFresh)).subst (fun z => if z = xFresh then val else sig z) =
        (s.subst sig).replace q val) ?_ ?_ s
  · intro _ q _ hq; cases q with
    | nil => cases hq; simp [Term.replace, Term.subst] | cons _ _ => simp [Term.subterm?] at hq
  · intro f args ih q hnot hq; cases q with
    | nil => simp [Term.subterm?] at hq
    | cons i q' =>
      simp only [Term.subterm?] at hq; cases hi : args[i]? with
      | none => simp [hi] at hq
      | some a =>
        simp [hi] at hq; simp only [Term.replace, hi, Term.subst_app, List.getElem?_map, Option.map_some, List.map_set]
        congr 1; refine List.ext_getElem (by simp) fun j hj _ => ?_
        have hj' : j < args.length := by simp at hj; exact hj
        by_cases hji : j = i
        · subst hji; simp only [List.getElem_set_self]
          exact ih a (List.mem_of_getElem? hi)
            (fun hm => hnot (Term.mem_vars_app.mpr ⟨a, List.mem_of_getElem? hi, hm⟩)) hq
        · simp only [List.getElem_set_ne (Ne.symm hji), List.getElem_map]
          exact Term.subst_eq_of_agree fun y hy => by
            by_cases hyf : y = xFresh
            · subst hyf; exact False.elim (hnot (Term.mem_vars_app.mpr ⟨args[j], List.getElem_mem hj', hy⟩))
            · simp [hyf]

private theorem hole_subterm_var_eq {F : Type} (x xFresh : Nat) (hxne : Not (x = xFresh)) :
    forall (s : Term F) {p q : Pos}, s.subterm? p = some (.var x) ->
      (s.replace p (.var xFresh)).subterm? q = some (.var x) ->
      s.subterm? q = some (.var x) /\ termPath (s.replace p (.var xFresh)) q = termPath s q := by
  intro s; refine Term.ind (P := fun s => forall {p q : Pos}, s.subterm? p = some (.var x) ->
      (s.replace p (.var xFresh)).subterm? q = some (.var x) ->
      s.subterm? q = some (.var x) /\ termPath (s.replace p (.var xFresh)) q = termPath s q) ?_ ?_ s
  · intro _ p q hp hq; cases p with
    | nil => cases hp; cases q with
      | nil => simp [Term.replace, Term.subterm?] at hq; exact False.elim (hxne hq.symm)
      | cons _ _ => simp [Term.replace, Term.subterm?] at hq
    | cons _ _ => simp [Term.subterm?] at hp
  · intro f args ih p q hp hq; cases p with
    | nil => simp [Term.subterm?] at hp
    | cons i p' =>
      simp only [Term.subterm?] at hp; cases hi : args[i]? with
      | none => simp [hi] at hp
      | some a =>
        simp [hi] at hp; cases q with
        | nil => simp [Term.replace, hi, Term.subterm?] at hq
        | cons j q' =>
          simp only [Term.replace, hi, Term.subterm?, termPath] at hq ⊢; by_cases hji : j = i
          · subst hji; rw [getElem?_set_self_of_some hi] at hq; simp only [getElem?_set_self_of_some hi, hi]
            have hr := ih a (List.mem_of_getElem? hi) hp hq; exact ⟨hr.1, congrArg (Dir.mk f j :: ·) hr.2⟩
          · rw [List.getElem?_set_ne (Ne.symm hji)] at hq ⊢; exact ⟨hq, rfl⟩

/-- **Lemma 10 (Variable-Overlap Convergence under Prefix-Preservation, p. 6:5):**
If `R` is prefix-preserving and `t ,->[p1, rl1, sigma1] t1` overlaps `t ,->[p2, rl2, sigma2] t2`
at `p2 = p1 ++ v ++ w` with `l1|_v = x`, then `t1 ,->* t4 <- t3 <-* t2`. -/
theorem lemma10_var_overlap {F : Type} {R : PCTRS F} (hpp : PrefixPreserving R)
    {p1 p2 v w : Pos} {rl1 rl2 : PRule F} {sigma1 sigma2 : Nat -> Term F} {t t1 t2 : Term F} {x : Nat}
    (h1 : PStepAt R p1 rl1 sigma1 t t1) (h2 : PStepAt R p2 rl2 sigma2 t t2)
    (hp2 : p2 = p1 ++ v ++ w) (hv : rl1.lhs.subterm? v = some (.var x)) :
    Exists fun t3 : Term F => Exists fun t4 : Term F => Exists fun sigma1' : Nat -> Term F =>
      RedStar (PStep R) t1 t4 /\ RedStar (PStep R) t2 t3 /\ PStepAt R p1 rl1 sigma1' t3 t4 := by
  subst hp2; rcases h1 with ⟨hrl1, hsub1, hlang1, rfl⟩; rcases h2 with ⟨hrl2, hsub2, hlang2, rfl⟩
  have hsub1x : t.subterm? (p1 ++ v) = some (sigma1 x) :=
    by rw [Term.subterm?_append, hsub1]; exact Term.subterm?_subst sigma1 hv
  have hxsub : (sigma1 x).subterm? w = some (rl2.lhs.subst sigma2) :=
    by rw [Term.subterm?_append, hsub1x] at hsub2; exact hsub2
  have hlang_u : rl2.lang (termPath t p1 ++ termPath rl1.lhs v ++ termPath (sigma1 x) w) := by
    have hp := termPath_append w hsub1x; have hpv := termPath_append v hsub1
    rw [termPath_subst sigma1 hv] at hpv; rw [hpv] at hp; rw [<- hp]; exact hlang2
  have hxmem : x ∈ rl1.lhs.vars := Term.mem_vars_of_subterm?_var hv
  let sigma1' : Nat -> Term F := fun y => if y = x then (sigma1 x).replace w (rl2.rhs.subst sigma2) else sigma1 y
  let t3 := t.replace p1 (rl1.lhs.subst sigma1'); let t4 := t.replace p1 (rl1.rhs.subst sigma1')
  have h1_4 : RedStar (PStep R) (t.replace p1 (rl1.rhs.subst sigma1)) t4 := by
    have hr := redStar_replace_subst_var rl2 hrl2 x w sigma2 sigma1 sigma1' hxsub (ite_of_true rfl)
      (fun y hy => ite_of_false hy) rl1.rhs (termPath t p1) (fun q hq => by
        simpa [List.append_assoc] using (hpp.2 rl1 hrl1 rl2 hrl2 x hxmem v q hv hq
          (termPath t p1) (termPath (sigma1 x) w) hlang1 (by simpa [List.append_assoc] using hlang_u)))
      _ p1 (Term.subterm?_replace_same _ hsub1) (termPath_replace_self _ hsub1)
    rwa [Term.replace_replace_same _ _ hsub1] at hr
  let xFresh := termVarBound rl1.lhs + 1
  have hxf_not : Not (xFresh ∈ rl1.lhs.vars) := fun hm =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (lt_termVarBound_of_mem_vars rl1.lhs hm) (Nat.le_succ _))
  have hx_ne_xf : Not (x = xFresh) := fun heq => hxf_not (heq ▸ hxmem)
  let l1Hole := rl1.lhs.replace v (.var xFresh); let val := (sigma1 x).replace w (rl2.rhs.subst sigma2)
  let sigmaHole : Nat -> Term F := fun y => if y = xFresh then val else sigma1 y
  let sigmaHole' : Nat -> Term F := fun y => if y = xFresh then val else sigma1' y
  have h2_3 : RedStar (PStep R) (t.replace (p1 ++ v ++ w) (rl2.rhs.subst sigma2)) t3 := by
    have hhole2 : l1Hole.subst sigmaHole' = rl1.lhs.subst sigma1' := by
      have hsub := hole_subst_eq x xFresh hx_ne_xf rl1.lhs sigma1' val hxf_not hv
      have hsubv : (rl1.lhs.subst sigma1').subterm? v = some val := by
        rw [Term.subterm?_subst sigma1' hv]; exact congrArg some (ite_of_true rfl)
      rwa [Term.replace_self hsubv] at hsub
    have ht2eq : t.replace (p1 ++ v ++ w) (rl2.rhs.subst sigma2) = t.replace p1 (l1Hole.subst sigmaHole) := by
      have ha := Term.replace_replace_below (t := t) (p := p1) (r := v ++ w)
        (rl1.lhs.subst sigma1) (rl2.rhs.subst sigma2) hsub1; rw [Term.replace_self hsub1] at ha
      have hsubv : (rl1.lhs.subst sigma1).subterm? v = some (sigma1 x) := Term.subterm?_subst sigma1 hv
      have hb := Term.replace_replace_below (t := rl1.lhs.subst sigma1) (p := v) (r := w)
        (sigma1 x) (rl2.rhs.subst sigma2) hsubv
      rw [Term.replace_self hsubv] at hb
      rw [List.append_assoc, ha, hb, <- hole_subst_eq x xFresh hx_ne_xf rl1.lhs sigma1 val hxf_not hv]
    have ht3eq : t3 = t.replace p1 (l1Hole.subst sigmaHole') := by dsimp [t3]; rw [hhole2]
    rw [ht2eq, ht3eq]
    have hr := redStar_replace_subst_var rl2 hrl2 x w sigma2 sigmaHole sigmaHole'
      (by simp only [sigmaHole, ite_of_false hx_ne_xf]; exact hxsub)
      (by simp only [sigmaHole', sigmaHole, ite_of_false hx_ne_xf]; exact ite_of_true rfl)
      (fun y hy => by by_cases hyf : y = xFresh
                      · simp only [sigmaHole', sigmaHole, ite_of_true hyf]
                      · simp only [sigmaHole', sigmaHole, ite_of_false hyf]; exact ite_of_false hy)
      l1Hole (termPath t p1) (fun q hq => by
        rcases hole_subterm_var_eq x xFresh hx_ne_xf rl1.lhs hv hq with ⟨hq1, hqp⟩
        simp only [sigmaHole, ite_of_false hx_ne_xf]; rw [hqp]
        simpa [List.append_assoc] using (hpp.1 rl1 hrl1 rl2 hrl2 x hxmem v q hv hq1
          (termPath t p1) (termPath (sigma1 x) w) hlang1 (by simpa [List.append_assoc] using hlang_u)))
      _ p1 (Term.subterm?_replace_same _ hsub1) (termPath_replace_self _ hsub1)
    rwa [Term.replace_replace_same _ _ hsub1] at hr
  exact ⟨t3, t4, sigma1', h1_4, h2_3, hrl1, Term.subterm?_replace_same _ hsub1,
    by rw [termPath_replace_self _ hsub1]; exact hlang1, by dsimp [t3, t4]; rw [Term.replace_replace_same _ _ hsub1]⟩

/-! ## Section 4: Paper Examples (`1-2`, `7`, `9`, `11`) & Erasing Counterexample (`[AR18-E1/E2]`) -/

/-- Function symbols used in concrete paper Examples 1-2, 7, 11, and erasing counterexample. -/
inductive Ex1Sym : Type where
  | f : Ex1Sym | g : Ex1Sym | h : Ex1Sym | a : Ex1Sym | b : Ex1Sym | c : Ex1Sym
  deriving DecidableEq, Repr

/-- Ranked term predicate enforcing `args.length = ar f` across every application node. -/
def IsRanked {F : Type} (ar : F -> Nat) : Term F -> Prop
  | .var _ => True | .app f args => args.length = ar f /\ forall a, a ∈ args -> IsRanked ar a

private def ex1F (x y : Term Ex1Sym) : Term Ex1Sym := .app .f [x, y]
private def ex1F1 (x : Term Ex1Sym) : Term Ex1Sym := .app .f [x]
private def ex1G1 (x : Term Ex1Sym) : Term Ex1Sym := .app .g [x]
private def ex1G (x y : Term Ex1Sym) : Term Ex1Sym := .app .g [x, y]
private def ex1H1 (x : Term Ex1Sym) : Term Ex1Sym := .app .h [x]
private def ex1A : Term Ex1Sym := .app .a []
private def ex1B : Term Ex1Sym := .app .b []
private def ex1C : Term Ex1Sym := .app .c []

/-- **Examples 1 & 2 (p. 6:3-6:4):**
Under `R = {(<f, 0>.<g, 1>)* : a -> b}`, `f(g(a, a), a) ,->_R f(g(a, b), a)` while `f(a, a)` is
irreducible (whereas under CS-TRS `mu(f)={0}, mu(g)={1}`, `f(a, a)` is reducible). -/
theorem example1_2_cs_vs_pctrs :
    let langEx2 : List (Dir Ex1Sym) -> Prop :=
      fun w => Exists fun k : Nat => w = (List.replicate k [Dir.mk .f 0, Dir.mk .g 1]).flatten
    let R2 : PCTRS Ex1Sym := [PRule.mk langEx2 ex1A ex1B]
    let mu1 : CSMap Ex1Sym := fun sym i => (sym = .f /\ i = 0) \/ (sym = .g /\ i = 1)
    let Rcs1 : List (TRSRule Ex1Sym) := [TRSRule.mk ex1A ex1B]
    PStep R2 (ex1F (ex1G ex1A ex1A) ex1A) (ex1F (ex1G ex1A ex1B) ex1A) /\
    IsNormalForm (PStep R2) (ex1F ex1A ex1A) /\ CSStep Rcs1 mu1 (ex1F ex1A ex1A) (ex1F ex1B ex1A) := by
  intro langEx2 R2 mu1 Rcs1
  refine ⟨⟨[0, 1], PRule.mk langEx2 ex1A ex1B, idSubst, List.mem_cons_self .., rfl, ⟨1, rfl⟩, rfl⟩,
    ⟨?_, TRSRule.mk ex1A ex1B, List.mem_cons_self .., [0], idSubst, ⟨Or.inl ⟨rfl, rfl⟩, ex1A, rfl, trivial⟩, rfl, rfl⟩⟩
  intro t' ⟨p, rl, sigma, hrl, hsub, hlang, _⟩
  simp only [R2, List.mem_singleton] at hrl; subst hrl; rcases hlang with ⟨k, hk⟩
  cases k with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil] at hk; cases p with | nil => cases hsub | cons i _ =>
    cases i with | zero => cases hk | succ j => cases j with
      | zero => simp [ex1F, termPath] at hk | succ _ => simp [Term.subterm?, ex1F] at hsub
  | succ _ =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append] at hk
    cases p with
    | nil => cases hk
    | cons i p' => cases i with
      | zero => cases p' with | nil => cases hk | cons _ _ => simp [Term.subterm?, ex1F, ex1A] at hsub
      | succ j => cases j with | zero => simp [ex1F, termPath] at hk | succ _ => simp [Term.subterm?, ex1F] at hsub

/-- **Example 7 (p. 6:5):**
`R = { {eps} : f(x) -> g(x), {<f, 0>} : a -> b }` is not prefix-preserving and not locally
confluent (`f(a) ,-> g(a)` and `f(a) ,-> f(b)` have distinct normal forms `g(a)` and `g(b)`). -/
theorem example7_not_prefixPreserving_not_wcr :
    let r1 : PRule Ex1Sym := PRule.mk (fun w => w = []) (ex1F1 (.var 0)) (ex1G1 (.var 0))
    let r2 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .f 0]) ex1A ex1B
    let R : PCTRS Ex1Sym := [r1, r2]
    Not (PrefixPreserving R) /\ Not (WCR (PStep R)) := by
  intro r1 r2 R; constructor
  · intro hpp; exact False.elim (by
      have := hpp.2 r1 (List.mem_cons_self ..) r2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        0 (List.mem_cons_self ..) [0] [0] rfl rfl [] [] rfl rfl
      cases this)
  · intro hwcr
    have hs1 : PStep R (ex1F1 ex1A) (ex1G1 ex1A) := ⟨[], r1, fun _ => ex1A, List.mem_cons_self .., rfl, rfl, rfl⟩
    have hs2 : PStep R (ex1F1 ex1A) (ex1F1 ex1B) :=
      ⟨[0], r2, idSubst, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, rfl, rfl⟩
    rcases hwcr _ _ _ hs1 hs2 with ⟨z, hz1, hz2⟩
    have hnf_g : forall c, c = ex1A \/ c = ex1B -> IsNormalForm (PStep R) (ex1G1 c) := by
      intro c hc w ⟨p, rl, _, hrl, hsub, hlang, _⟩
      rcases List.mem_cons.mp hrl with rfl | hrl'
      · cases p with | nil => cases hsub | cons i _ => cases i with
        | zero => cases hlang | succ _ => simp [Term.subterm?, ex1G1] at hsub
      · simp only [List.mem_singleton] at hrl'; subst hrl'; cases p with | nil => cases hsub | cons i p' => cases i with
        | zero => cases p' with
          | nil => cases hlang
          | cons _ _ => rcases hc with rfl | rfl <;> simp [Term.subterm?, ex1G1, ex1A, ex1B] at hsub
        | succ _ => simp [Term.subterm?, ex1G1] at hsub
    have hfb_eq : forall w, PStep R (ex1F1 ex1B) w -> w = ex1G1 ex1B := by
      intro w ⟨p, rl, sigma, hrl, hsub, hlang, hw⟩
      rcases List.mem_cons.mp hrl with rfl | hrl'
      · cases p with
        | nil =>
          have h0 : sigma 0 = ex1B := (List.cons.inj (Term.app.inj (Option.some.inj hsub)).2).1.symm
          dsimp only [r1, ex1F1, ex1G1] at hw
          simp only [Term.replace, Term.subst, Term.substList] at hw; rw [h0] at hw; exact hw
        | cons i _ => cases i with | zero => cases hlang | succ _ => simp [Term.subterm?, ex1F1] at hsub
      · simp only [List.mem_singleton] at hrl'; subst hrl'; cases p with | nil => cases hsub | cons i p' => cases i with
        | zero => cases p' with | nil => cases hsub | cons _ _ => simp [Term.subterm?, ex1F1, ex1B] at hsub
        | succ _ => simp [Term.subterm?, ex1F1] at hsub
    have hz_ga : ex1G1 ex1A = z := (hnf_g ex1A (Or.inl rfl)).redStar_eq hz1
    rcases hz2.cases_head with rfl | ⟨w, hw, hwz⟩
    · cases hz_ga
    · have hweq := hfb_eq w hw; subst hweq
      have hz_gb := (hnf_g ex1B (Or.inr rfl)).redStar_eq hwz; rw [<- hz_ga] at hz_gb; cases hz_gb

/-- Symbols for **Example 9**: `if(true, x, y) -> x` and `if(false, x, y) -> y`. -/
inductive Ex9Sym : Type where | ite : Ex9Sym | tt : Ex9Sym | ff : Ex9Sym deriving DecidableEq, Repr

/-- **Example 9 (p. 6:5):**
Prefix language forbidding `<ite, 1>` and `<ite, 2>` makes `{L : if(true, x, y) -> x,
L : if(false, x, y) -> y}` prefix-preserving because all argument variable positions are masked. -/
theorem example9_if_prefixPreserving :
    let L : List (Dir Ex9Sym) -> Prop := fun w => Not ((Dir.mk .ite 1) ∈ w) /\ Not ((Dir.mk .ite 2) ∈ w)
    let r1 : PRule Ex9Sym := PRule.mk L (.app .ite [.app .tt [], .var 0, .var 1]) (.var 0)
    let r2 : PRule Ex9Sym := PRule.mk L (.app .ite [.app .ff [], .var 0, .var 1]) (.var 1)
    PrefixPreserving [r1, r2] := by
  intro L r1 r2
  have hmask : forall (b : Ex9Sym) {x : Nat} {p : Pos},
      (Term.app .ite [.app b [], .var 0, .var 1]).subterm? p = some (.var x) ->
      forall u w, Not (L (u ++ termPath (.app .ite [.app b [], .var 0, .var 1]) p ++ w)) := by
    intro b x p hp u w hl; cases p with | nil => cases hp | cons i p' => cases i with
    | zero => cases p' with | nil => cases hp | cons _ _ => simp [Term.subterm?] at hp
    | succ i => cases i with
      | zero => cases p' with | nil => exact hl.1 (by simp [termPath]) | cons _ _ => simp [Term.subterm?] at hp
      | succ i => cases i with
        | zero => cases p' with | nil => exact hl.2 (by simp [termPath]) | cons _ _ => simp [Term.subterm?] at hp
        | succ _ => simp [Term.subterm?] at hp
  have hno : forall rl1, rl1 ∈ [r1, r2] -> forall rl2, rl2 ∈ [r1, r2] ->
      forall x, x ∈ rl1.lhs.vars -> forall p : Pos, rl1.lhs.subterm? p = some (.var x) ->
      forall u w : List (Dir Ex9Sym), Not (rl2.lang (u ++ termPath rl1.lhs p ++ w)) := by
    intro rl1 h1 rl2 h2 x _ p hp u w hlang
    have hlangL : L (u ++ termPath rl1.lhs p ++ w) := (List.mem_cons.mp h2).elim (fun e => by subst e; exact hlang)
      fun h2' => by simp only [List.mem_singleton] at h2'; subst h2'; exact hlang
    exact (List.mem_cons.mp h1).elim (fun e => by subst e; exact hmask .tt hp u w hlangL)
      fun h1' => by simp only [List.mem_singleton] at h1'; subst h1'; exact hmask .ff hp u w hlangL
  exact ⟨fun rl1 h1 rl2 h2 x hx p _ hp _ u w _ h2u => False.elim (hno rl1 h1 rl2 h2 x hx p hp u w h2u),
    fun rl1 h1 rl2 h2 x hx p _ hp _ u w _ h2u => False.elim (hno rl1 h1 rl2 h2 x hx p hp u w h2u)⟩

/-- Ranked arity map for **Example 11** (`f, g, h` unary; `a, b, c` constants). -/
def ex11Ar : Ex1Sym -> Nat | .f => 1 | .g => 1 | .h => 1 | _ => 0

private theorem ex11_step_cons {t s : Term Ex1Sym} {i : Nat} {p : Pos}
    (hr : IsRanked ex11Ar t) (hsub : t.subterm? (i :: p) = some s) :
    Exists fun f0 => Exists fun u =>
      t = .app f0 [u] /\ IsRanked ex11Ar u /\ i = 0 /\ u.subterm? p = some s /\
      termPath t (i :: p) = Dir.mk f0 0 :: termPath u p := by
  cases t with
  | var _ => simp [Term.subterm?] at hsub
  | app f0 args =>
    simp only [IsRanked] at hr; cases args with
    | nil => simp [Term.subterm?] at hsub
    | cons u us =>
      have hnil : us = [] := by cases us with | nil => rfl | cons _ _ => cases f0 <;> simp [ex11Ar] at hr
      subst hnil; cases i with
      | succ _ => simp [Term.subterm?] at hsub
      | zero => exact ⟨f0, u, rfl, hr.2 u (List.mem_cons_self ..), rfl, by simpa [Term.subterm?] using hsub, rfl⟩

/-- **Example 11 (p. 6:6):**
`R = { {eps} : f(x) -> g(x), {<f, 0>.<h, 0>} : a -> b, {<g, 0>} : h(a) -> h(b) }` is NOT
prefix-preserving, yet IS locally confluent (`WCR`) over all ranked terms. -/
theorem example11_not_prefixPreserving_yet_wcr :
    let r1 : PRule Ex1Sym := PRule.mk (fun w => w = []) (ex1F1 (.var 0)) (ex1G1 (.var 0))
    let r2 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .f 0, Dir.mk .h 0]) ex1A ex1B
    let r3 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .g 0]) (ex1H1 ex1A) (ex1H1 ex1B)
    let R : PCTRS Ex1Sym := [r1, r2, r3]
    Not (PrefixPreserving R) /\
    (forall s t1 t2 : Term Ex1Sym, IsRanked ex11Ar s -> PStep R s t1 -> PStep R s t2 -> Joinable (PStep R) t1 t2) := by
  intro r1 r2 r3 R; constructor
  · intro hpp; exact False.elim (by
      have := hpp.2 r1 (List.mem_cons_self ..) r2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        0 (List.mem_cons_self ..) [0] [0] rfl rfl [] [Dir.mk .h 0] rfl rfl
      cases this)
  · intro t s1 s2 hrank ⟨p1, rl1, sg1, h1⟩ ⟨p2, rl2, sg2, h2⟩
    have hcases : forall {s' : Term Ex1Sym} {p : Pos} {rl : PRule Ex1Sym} {sg : Nat -> Term Ex1Sym},
        PStepAt R p rl sg t s' ->
        (Exists fun u => t = ex1F1 u /\ s' = ex1G1 u) \/ (t = ex1F1 (ex1H1 ex1A) /\ s' = ex1F1 (ex1H1 ex1B)) \/
        (t = ex1G1 (ex1H1 ex1A) /\ s' = ex1G1 (ex1H1 ex1B)) := by
      intro s' p rl sg ⟨hrl, hsub, hlang, hrep⟩; subst hrep; have hlen := termPath_length_eq hsub
      rcases List.mem_cons.mp hrl with rfl | hrl1
      · have hp : p = [] := by
          cases p with | nil => rfl | cons _ _ => dsimp only [r1] at hlang; rw [hlang] at hlen; simp at hlen
        subst hp; cases hsub; exact Or.inl ⟨sg 0, rfl, rfl⟩
      · rcases List.mem_cons.mp hrl1 with rfl | hrl2
        · cases p with | nil => cases hlang | cons i p' => cases p' with
          | nil => dsimp only [r2] at hlang; rw [hlang] at hlen; cases hlen
          | cons j p'' => cases p'' with
            | cons _ _ => dsimp only [r2] at hlang; rw [hlang] at hlen; simp at hlen
            | nil =>
              rcases ex11_step_cons hrank hsub with ⟨f0, u0, rfl, hr1, rfl, hs1, hp0⟩
              rcases ex11_step_cons hr1 hs1 with ⟨f1, u1, rfl, _, rfl, hs2, hp1⟩
              dsimp only [r2] at hlang; rw [hp0, hp1] at hlang; cases hlang
              simp [Term.subterm?] at hs2; subst hs2; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · simp only [List.mem_singleton] at hrl2; subst hrl2; cases p with
          | nil => cases hlang
          | cons i p' => cases p' with
            | cons _ _ => dsimp only [r3] at hlang; rw [hlang] at hlen; simp at hlen
            | nil =>
              rcases ex11_step_cons hrank hsub with ⟨f0, u0, rfl, _, rfl, hs1, hp0⟩
              dsimp only [r3] at hlang; rw [hp0] at hlang; cases hlang
              simp [Term.subterm?] at hs1; subst hs1; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    rcases hcases h1 with ⟨u1, ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ <;>
      rcases hcases h2 with ⟨u2, ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ <;>
      (try (rw [ht1] at ht2; cases ht2))
    · exact Joinable.refl _
    · exact ⟨ex1G1 (ex1H1 ex1B), RedStar.single ⟨[0], r3, idSubst, by dsimp [R]; simp, rfl, rfl, rfl⟩,
        RedStar.single ⟨[], r1, fun _ => ex1H1 ex1B, List.mem_cons_self .., rfl, rfl, rfl⟩⟩
    · exact ⟨ex1G1 (ex1H1 ex1B), RedStar.single ⟨[], r1, fun _ => ex1H1 ex1B, List.mem_cons_self .., rfl, rfl, rfl⟩,
        RedStar.single ⟨[0], r3, idSubst, by dsimp [R]; simp, rfl, rfl, rfl⟩⟩
    · exact Joinable.refl _
    · exact Joinable.refl _

private def exCeMeas : Term Ex1Sym -> Nat
  | .var _ => 0
  | .app .f args => 1 + (args.map exCeMeas).foldl (fun s x => s + x) 0
  | .app .a args => 1 + (args.map exCeMeas).foldl (fun s x => s + x) 0
  | .app _ args => (args.map exCeMeas).foldl (fun s x => s + x) 0

private theorem foldl_add_init (xs : List Nat) (k : Nat) :
    xs.foldl (fun s x => s + x) k = k + xs.foldl (fun s x => s + x) 0 := by
  induction xs generalizing k with
  | nil => simp | cons x xs ih => simp only [List.foldl_cons, Nat.zero_add]; rw [ih (k + x), ih x]; omega

private theorem foldl_add_set_lt (xs : List Nat) (i a b : Nat) (hi : xs[i]? = some a) (hlt : b < a) :
    (xs.set i b).foldl (fun s x => s + x) 0 < xs.foldl (fun s x => s + x) 0 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih => cases i with
    | zero => have hxa : x = a := Option.some.inj hi; subst hxa
              simp only [List.set_cons_zero, List.foldl_cons, Nat.zero_add]
              rw [foldl_add_init xs b, foldl_add_init xs x]; omega
    | succ j => simp only [List.getElem?_cons_succ, List.set_cons_succ, List.foldl_cons, Nat.zero_add] at hi ⊢
                rw [foldl_add_init (xs.set j b) x, foldl_add_init xs x]; exact Nat.add_lt_add_left (ih j hi) x

private theorem exCeMeas_replace_lt :
    forall {t s : Term Ex1Sym} {p : Pos} {w : Term Ex1Sym},
      t.subterm? p = some s -> exCeMeas w < exCeMeas s -> exCeMeas (t.replace p w) < exCeMeas t
  | _, _, [], _, h, hlt => by cases h; exact hlt
  | .var _, _, _ :: _, _, h, _ => by simp [Term.subterm?] at h
  | .app sym args, _, i :: p, w, h, hlt => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => simp [hi] at h
    | some a =>
      simp [hi] at h; have hsub := exCeMeas_replace_lt h hlt
      have hsum : ((args.set i (a.replace p w)).map exCeMeas).foldl (fun s x => s + x) 0 <
          (args.map exCeMeas).foldl (fun s x => s + x) 0 := by
        rw [List.map_set]; exact foldl_add_set_lt _ i _ _ (by simp [List.getElem?_map, hi]) hsub
      simp only [Term.replace, hi]; cases sym <;> simp only [exCeMeas] <;> omega

/-- **Non-Left-Linear Erasing Counterexample (`[AR18-E1/E2]`):**
`R = { {eps} : f(x, x) -> c, {<f, 0>} : a -> b }` is well-formed and terminating, has zero
critical pairs, and vacuously satisfies literal `Def 8` (`PrefixPreservingLiteral`), yet fails
repaired `PrefixPreserving` and fails local confluence (`f(a, a) ,-> c` and `f(a, a) ,-> f(b, a)`
are distinct normal forms). -/
theorem nonLeftLinearErasing_counterexample :
    let r1 : PRule Ex1Sym := PRule.mk (fun w => w = []) (ex1F (.var 0) (.var 0)) ex1C
    let r2 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .f 0]) ex1A ex1B
    let R : PCTRS Ex1Sym := [r1, r2]
    R.WellFormed /\ Noetherian (PStep R) /\ PrefixPreservingLiteral R /\
    Not (PrefixPreserving R) /\ Not (WCR (PStep R)) := by
  intro r1 r2 R; refine ⟨fun rl hrl => ?_, ?_, ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hrl with rfl | hrl'
    · exact ⟨rfl, fun _ hx => by dsimp only [r1, ex1C] at hx; rcases Term.mem_vars_app.mp hx with ⟨_, ha, _⟩; cases ha⟩
    · simp only [List.mem_singleton] at hrl'; subst hrl'
      exact ⟨rfl, fun _ hx => by dsimp only [r2, ex1B] at hx; rcases Term.mem_vars_app.mp hx with ⟨_, ha, _⟩; cases ha⟩
  · apply noetherian_of_measure exCeMeas
    intro s t ⟨p, rl, sigma, hrl, hsub, _, hrep⟩; subst hrep; apply exCeMeas_replace_lt hsub
    rcases List.mem_cons.mp hrl with rfl | hrl'
    · dsimp only [r1, ex1F, ex1C]; rw [Term.subst_app, Term.subst_app]; simp [exCeMeas]; omega
    · simp only [List.mem_singleton] at hrl'; subst hrl'
      dsimp only [r2, ex1A, ex1B]; rw [Term.subst_app, Term.subst_app]; simp [exCeMeas]
  · intro rl1 h1 _ _ x hx _ _ p'' _ _ hp''
    rcases List.mem_cons.mp h1 with rfl | h1'
    · cases p'' with | nil => cases hp'' | cons _ _ =>
        dsimp only [r1, ex1C] at hp''; simp only [Term.subterm?, List.getElem?_nil] at hp''; cases hp''
    · simp only [List.mem_singleton] at h1'; subst h1'
      dsimp only [r2, ex1A] at hx; rcases Term.mem_vars_app.mp hx with ⟨_, ha, _⟩; cases ha
  · intro hpp; exact False.elim (by
      have := hpp.1 r1 (List.mem_cons_self ..) r2 (by dsimp [R]; simp)
        0 (List.mem_cons_self ..) [0] [1] rfl rfl [] [] rfl rfl; cases this)
  · intro hwcr
    have hs1 : PStep R (ex1F ex1A ex1A) ex1C := ⟨[], r1, fun _ => ex1A, by dsimp [R]; simp, rfl, rfl, rfl⟩
    have hs2 : PStep R (ex1F ex1A ex1A) (ex1F ex1B ex1A) := ⟨[0], r2, idSubst, by dsimp [R]; simp, rfl, rfl, rfl⟩
    rcases hwcr _ _ _ hs1 hs2 with ⟨z, hz1, hz2⟩
    have hnf_c : IsNormalForm (PStep R) ex1C := fun w ⟨p, rl, _, hrl, hsub, _, _⟩ => by
      rcases List.mem_cons.mp hrl with rfl | hrl' <;> (try simp only [List.mem_singleton] at hrl'; try subst hrl') <;>
        cases p with | nil => cases hsub | cons _ _ =>
          dsimp only [ex1C] at hsub; simp only [Term.subterm?, List.getElem?_nil] at hsub; cases hsub
    have hnf_fba : IsNormalForm (PStep R) (ex1F ex1B ex1A) := fun w ⟨p, rl, sigma, hrl, hsub, hlang, _⟩ => by
      rcases List.mem_cons.mp hrl with rfl | hrl'
      · cases p with
        | nil => simp only [Term.subterm?, Option.some.injEq] at hsub; have heq := (Term.app.inj hsub).2
                 cases (List.cons.inj heq).1.trans (List.cons.inj (List.cons.inj heq).2).1.symm
        | cons i _ => cases i with
          | zero => cases hlang
          | succ j => cases j with | zero => cases hlang | succ _ => simp [Term.subterm?, ex1F] at hsub
      · simp only [List.mem_singleton] at hrl'; subst hrl'; cases p with | nil => cases hsub | cons i p' => cases i with
        | zero => cases p' with | nil => cases hsub | cons _ _ => simp [Term.subterm?, ex1F, ex1B] at hsub
        | succ j => cases j with | zero => cases hlang | succ _ => simp [Term.subterm?, ex1F] at hsub
    have hzc := hnf_c.redStar_eq hz1; have hzfba := hnf_fba.redStar_eq hz2; rw [<- hzc] at hzfba; cases hzfba

end PNP.AndrianariveloR18
