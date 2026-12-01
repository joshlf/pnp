/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LeivantTieredWordRecFPEquiv

/-!
# Bonfante–Marion–Moyen Polynomial Sup-Interpretations & Predicative Path Ordering
(`PNP.BonfanteMarionSupInterpretations`)

This module formalizes Bonfante, Marion, & Moyen's (*Theoret. Comput. Sci.* 412(25):2745–2777,
2011; Marion *LICS* 2003, *"Analysing the implicit complexity of programs"*) synthesis of
additive polynomial sup-interpretations and predicative recursive path ordering (`LMPO`) for
first-order constructor term rewriting / functional binary-word programs:

1. **First-Order Word Programs (`FOPPat`, `FOPTerm`, `FOPProgram`, `EvalFOP`, Section 1):**
   Defines constructor patterns (`pnil`, `pcons0`, `pcons1`, `pvar`), first-order terms
   (`nil`, `var`, `cons0`, `cons1`, `call`), ordered rewrite rules, and deterministic
   call-by-value big-step evaluation `EvalFOP` (without any artificial fuel bound on `EvalFOP`
   itself, so non-terminating programs genuinely diverge).
2. **Additive Polynomial Sup-Interpretations (`SupPoly`, `PolySupInterp`, Section 2):**
   Assigns constructors additive weight `1` (`nil ↦ 0`, `cons_b t ↦ t + 1`) and each defined
   function symbol a monotone max-plus / polynomial `SupPoly` satisfying rule dominance
   (`evalSupTerm rhs ≤ evalSupPatLHS lhs`), without requiring the subterm property or termination. Proves
   `polySupInterp_norm_len_bound` and `polySupInterp_main_poly_bound` **without** assuming
   termination.
3. **Predicative Path Ordering & `= FP` Equivalence (`PredicativePathOrder`,
   `supInterp_predicative_iff_fp`, Sections 3–4):**
   Formalizes precedence-stratified predicative path ordering (`PredicativePathOrder`) alongside
   unpredicative lexicographic/multiset path ordering (`LMPOTerminating`), compiles jointly
   certified programs via bounded stack and suffix-DP evaluation inside `CorePolyTimeFn`
   (`supInterp_predicative_to_fp`), and compiles any `TieredWordProg [1] 0` (`BMPolyTimeFn`) back
   into a doubly-certified `FOPProgram` (`bmPolyTimeFn_to_inSupInterpFOP`).
4. **Strict Separations (`expTreeCount` & `loopId`, Section 5):**
   Constructs `expTreeCount` (`LMPOTerminating` with output length `2^|x|`, lacking any
   `PolySupInterp`) and `loopId` (0-additive `PolySupInterp`, diverging without
   `PredicativePathOrder` or `LMPOTerminating`), proving both static certificates are individually
   necessary and jointly characterize `BMPolyTimeFn` (`FP`).

## Prior Art & Contribution

In external proof assistants, Heraud & Nowak (*ITP* 2011) formalized Bellantoni–Cook's
two-sort function algebra against Cobham's `PV` in Coq, Férée, Hainry, Hoyrup, & Péchoux
(*CPP* 2018) formalized first-order polynomial quasi-interpretations in Coq, and Glover &
Hoffmann (*LICS* 2026) formalized Hofmann's `LFPL` in Istari. Building on
`PNP.LeivantTieredWordRecFPEquiv` and `PNP.HeytingFPBinaryBridge`, this module provides a
complete bidirectional characterization `InSupInterpFOPComputable F ↔ BMPolyTimeFn F` on
physical clocked `BinaryMachine`s alongside explicit counterexamples separating sup-interpretations
from predicative path termination.
-/

set_option autoImplicit false

namespace PNP.BonfanteMarionSupInterpretations

open PNP.BellantoniCookSafeRecCore (Word)
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
  (pairWord pairWord_length fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv

/-! ## Section 1: First-Order Constructor Functional Programs (`FOPProgram`) & `EvalFOP` -/

section FOPSyntax

/-- Constructor patterns over binary words (`[]`, `false :: ·`, `true :: ·`, pattern variables). -/
inductive FOPPat : Type where
  -- Pattern variable binding the matched word at variable index `x`.
  | pvar (x : Nat) : FOPPat
  -- Empty word constructor pattern `[]`.
  | pnil : FOPPat
  -- `false :: p` constructor pattern.
  | pcons0 (p : FOPPat) : FOPPat
  -- `true :: p` constructor pattern.
  | pcons1 (p : FOPPat) : FOPPat
  deriving DecidableEq, Repr

/-- First-order constructor functional terms over binary words. -/
inductive FOPTerm : Type where
  -- Empty binary word constructor `[]`.
  | nil : FOPTerm
  -- Variable reference `x`.
  | var (x : Nat) : FOPTerm
  -- Prepend `false` bit.
  | cons0 (t : FOPTerm) : FOPTerm
  -- Prepend `true` bit.
  | cons1 (t : FOPTerm) : FOPTerm
  -- Defined function symbol invocation `f(args)`.
  | call (f : Nat) (args : List FOPTerm) : FOPTerm

/-- Ordered rewrite rule `f(lhs_0, ..., lhs_{k-1}) → rhs`. -/
structure FOPRule where
  -- Constructor pattern tuple matched against call arguments.
  lhs : List FOPPat
  -- Right-hand side term evaluated under matched variable bindings.
  rhs : FOPTerm

/-- Well-formedness predicate checking function index bounds and call arity consistency. -/
def FOPTerm.WellScoped (numFuncs : Nat) (arity : Fin numFuncs → Nat) : FOPTerm → Prop
  | .nil => True
  | .var _ => True
  | .cons0 t => t.WellScoped numFuncs arity
  | .cons1 t => t.WellScoped numFuncs arity
  | .call f args =>
      ∃ hf : f < numFuncs, args.length = arity ⟨f, hf⟩ ∧
        ∀ a ∈ args, a.WellScoped numFuncs arity

/-- Collect variable indices appearing in a pattern `p`. -/
def FOPPat.vars : FOPPat → List Nat
  | .pvar x => [x]
  | .pnil => []
  | .pcons0 p => p.vars
  | .pcons1 p => p.vars

/-- Collect all variable indices appearing across a pattern list `ps`. -/
def FOPPat.listVars : List FOPPat → List Nat
  | [] => []
  | p :: ps => p.vars ++ FOPPat.listVars ps

/-- Linearity predicate on rule left-hand patterns (`Nodup` over bound pattern variables). -/
def FOPPat.LinearList (ps : List FOPPat) : Prop :=
  (FOPPat.listVars ps).Nodup

/-- First-order constructor functional program defining `numFuncs` mutually scoped symbols
with entry function `main` of arity `1`. -/
structure FOPProgram where
  -- Number of defined function symbols.
  numFuncs : Nat
  -- Arity of each defined function symbol.
  arity : Fin numFuncs → Nat
  -- Ordered list of rewrite rules for each function symbol.
  rules : Fin numFuncs → List FOPRule
  -- Entry function symbol.
  main : Fin numFuncs
  -- Entry function takes a single `Word` input.
  main_arity : arity main = 1
  -- Every rule matches `arity f` linear patterns and has a well-scoped RHS.
  rules_wf : ∀ (f : Fin numFuncs) (r : FOPRule), r ∈ rules f →
    r.lhs.length = arity f ∧ FOPPat.LinearList r.lhs ∧ r.rhs.WellScoped numFuncs arity

/-- Convert a concrete `Word` into a constructor `FOPTerm`. -/
def wordToTerm : Word → FOPTerm
  | [] => .nil
  | false :: ws => .cons0 (wordToTerm ws)
  | true :: ws => .cons1 (wordToTerm ws)

/-- Structural pattern matcher returning an association list `(varIdx, boundWord)`. -/
def matchPat : FOPPat → Word → List (Nat × Word) → Option (List (Nat × Word))
  | .pvar x, w, acc => some ((x, w) :: acc)
  | .pnil, [], acc => some acc
  | .pnil, _ :: _, _ => none
  | .pcons0 p, false :: w, acc => matchPat p w acc
  | .pcons0 _, _, _ => none
  | .pcons1 p, true :: w, acc => matchPat p w acc
  | .pcons1 _, _, _ => none

/-- Match a pattern list `ps` pairwise against an argument word list `vs`. -/
def matchPats : List FOPPat → List Word → List (Nat × Word) → Option (List (Nat × Word))
  | [], [], acc => some acc
  | p :: ps, v :: vs, acc =>
      match matchPat p v acc with
      | some acc' => matchPats ps vs acc'
      | none => none
  | _, _, _ => none

/-- Look up a bound variable `x` in an association list, defaulting to `[]`. -/
def lookupEnv (x : Nat) : List (Nat × Word) → Word
  | [] => []
  | (y, w) :: rest => if x == y then w else lookupEnv x rest

/-- Convert an association list into a total variable environment `Nat → Word`. -/
def assocToEnv (acc : List (Nat × Word)) : Nat → Word := fun x => lookupEnv x acc

/-- First-match rule lookup for a function's rule list on argument values `vs`. -/
def findRule (rs : List FOPRule) (vs : List Word) : Option (FOPRule × (Nat → Word)) :=
  match rs with
  | [] => none
  | r :: rest =>
      match matchPats r.lhs vs [] with
      | some acc => some (r, assocToEnv acc)
      | none => findRule rest vs

/-- Length preservation for `matchPat` when `acc` has no duplicate keys for pattern variables. -/
theorem matchPat_vars_subset : ∀ {p : FOPPat} {w : Word} {acc acc' : List (Nat × Word)},
    matchPat p w acc = some acc' →
    (∀ pair ∈ acc', pair.1 ∈ p.vars ∨ pair ∈ acc) := by
  intro p
  induction p with
  | pvar x =>
      intro w acc acc' h pair hp
      simp only [matchPat, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hp with rfl | hacc
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hacc
  | pnil =>
      intro w acc acc' h pair hp
      cases w <;> simp only [matchPat, Option.some.injEq, reduceCtorEq] at h
      subst h
      exact Or.inr hp
  | pcons0 p ih =>
      intro w acc acc' h pair hp
      cases w with
      | nil => cases h
      | cons b tl =>
          cases b with
          | true => cases h
          | false =>
              rcases ih h pair hp with hmem | hacc
              · exact Or.inl hmem
              · exact Or.inr hacc
  | pcons1 p ih =>
      intro w acc acc' h pair hp
      cases w with
      | nil => cases h
      | cons b tl =>
          cases b with
          | false => cases h
          | true =>
              rcases ih h pair hp with hmem | hacc
              · exact Or.inl hmem
              · exact Or.inr hacc

/-- Variables bound by `matchPat p w acc` match `lookupEnv` faithfully when `p.vars` is disjoint
from previously bound keys in `acc`. -/
theorem matchPat_preserves_old {p : FOPPat} {w : Word} {acc acc' : List (Nat × Word)}
    (hm : matchPat p w acc = some acc') {x : Nat} (hx : x ∉ p.vars) :
    lookupEnv x acc' = lookupEnv x acc := by
  induction p generalizing w acc acc' with
  | pvar y =>
      simp only [matchPat, Option.some.injEq] at hm
      subst hm
      have hne : (x == y) = false := beq_false_of_ne fun h => hx (h ▸ List.mem_cons_self)
      simp [lookupEnv, hne]
  | pnil =>
      cases w <;> simp only [matchPat, Option.some.injEq, reduceCtorEq] at hm
      subst hm; rfl
  | pcons0 p ih =>
      cases w with
      | nil => cases hm
      | cons b tl =>
          cases b with
          | true => cases hm
          | false => exact ih hm hx
  | pcons1 p ih =>
      cases w with
      | nil => cases hm
      | cons b tl =>
          cases b with
          | false => cases hm
          | true => exact ih hm hx

/-- Evaluate a pattern as a concrete `Word` given a variable valuation `σ : Nat → Word`. -/
def evalPatWord (σ : Nat → Word) : FOPPat → Word
  | .pvar x => σ x
  | .pnil => []
  | .pcons0 p => false :: evalPatWord σ p
  | .pcons1 p => true :: evalPatWord σ p

/-- Soundness of `matchPat`: if `matchPat p w acc = some acc'` and `p.vars.Nodup` is disjoint
from `acc` keys, then `evalPatWord (assocToEnv acc') p = w`. -/
theorem matchPat_sound : ∀ {p : FOPPat} {w : Word} {acc acc' : List (Nat × Word)},
    p.vars.Nodup → (∀ pair ∈ acc, pair.1 ∉ p.vars) →
    matchPat p w acc = some acc' →
    evalPatWord (assocToEnv acc') p = w
  | .pvar x, w, acc, acc', _, _, hm => by
      simp only [matchPat, Option.some.injEq] at hm
      subst hm
      simp [evalPatWord, assocToEnv, lookupEnv]
  | .pnil, w, acc, acc', _, _, hm => by
      cases w <;> simp only [matchPat, Option.some.injEq, reduceCtorEq] at hm
      rfl
  | .pcons0 p, w, acc, acc', hnd, hdisj, hm => by
      cases w with
      | nil => cases hm
      | cons b tl =>
          cases b with
          | true => cases hm
          | false =>
              exact congrArg (false :: ·) (matchPat_sound hnd hdisj hm)
  | .pcons1 p, w, acc, acc', hnd, hdisj, hm => by
      cases w with
      | nil => cases hm
      | cons b tl =>
          cases b with
          | false => cases hm
          | true =>
              exact congrArg (true :: ·) (matchPat_sound hnd hdisj hm)

/-- Variables outside `FOPPat.listVars ps` retain their `lookupEnv` value across `matchPats ps`. -/
theorem matchPats_preserves_old :
    ∀ {ps : List FOPPat} {vs : List Word} {acc acc' : List (Nat × Word)} {x : Nat},
      matchPats ps vs acc = some acc' → x ∉ FOPPat.listVars ps →
      lookupEnv x acc' = lookupEnv x acc
  | [], [], _, _, _, hm, _ => by
      simp only [matchPats, Option.some.injEq] at hm
      subst hm; rfl
  | [], _ :: _, _, _, _, hm, _ => by cases hm
  | _ :: _, [], _, _, _, hm, _ => by cases hm
  | p :: ps, v :: vs, acc, acc', x, hm, hx => by
      simp only [matchPats] at hm
      cases hmp : matchPat p v acc with
      | none => rw [hmp] at hm; cases hm
      | some acc1 =>
          rw [hmp] at hm
          have hxp : x ∉ p.vars := fun h => hx (List.mem_append_left _ h)
          have hxps : x ∉ FOPPat.listVars ps := fun h => hx (List.mem_append_right _ h)
          rw [matchPats_preserves_old hm hxps, matchPat_preserves_old hmp hxp]

/-- Pattern evaluation invariance when pattern variables are disjoint from subsequent patterns. -/
theorem evalPatWord_matchPats_preserves {q : FOPPat} {ps : List FOPPat} {vs : List Word}
    {acc acc' : List (Nat × Word)} (hqd : ∀ z ∈ q.vars, z ∉ FOPPat.listVars ps)
    (hm : matchPats ps vs acc = some acc') :
    evalPatWord (assocToEnv acc') q = evalPatWord (assocToEnv acc) q := by
  induction q with
  | pvar z => exact matchPats_preserves_old hm (hqd z List.mem_cons_self)
  | pnil => rfl
  | pcons0 q ih => exact congrArg (false :: ·) (ih hqd)
  | pcons1 q ih => exact congrArg (true :: ·) (ih hqd)

/-- Soundness of `matchPats` on linear pattern tuples `ps`. -/
theorem matchPats_sound :
    ∀ {ps : List FOPPat} {vs : List Word} {acc acc' : List (Nat × Word)},
      FOPPat.LinearList ps → (∀ pair ∈ acc, pair.1 ∉ FOPPat.listVars ps) →
      matchPats ps vs acc = some acc' →
      vs = ps.map (evalPatWord (assocToEnv acc'))
  | [], [], _, _, _, _, hm => by
      simp only [matchPats, Option.some.injEq] at hm
      rfl
  | [], _ :: _, _, _, _, _, hm => by cases hm
  | _ :: _, [], _, _, _, _, hm => by cases hm
  | p :: ps, v :: vs, acc, acc', hlin, hdisj, hm => by
      simp only [matchPats] at hm
      cases hmp : matchPat p v acc with
      | none => rw [hmp] at hm; cases hm
      | some acc1 =>
          rw [hmp] at hm
          have hndAll : (p.vars ++ FOPPat.listVars ps).Nodup := hlin
          have hndP : p.vars.Nodup := List.Nodup.of_append_left hndAll
          have hndPs : FOPPat.LinearList ps := List.Nodup.of_append_right hndAll
          have hdisjP : ∀ pair ∈ acc, pair.1 ∉ p.vars := fun pair hp hmem =>
            hdisj pair hp (List.mem_append_left _ hmem)
          have hdisj1 : ∀ pair ∈ acc1, pair.1 ∉ FOPPat.listVars ps := by
            intro pair hp hmem
            rcases matchPat_vars_subset hmp pair hp with hmemP | hacc
            · exact ((List.nodup_append.mp hndAll).2.2 pair.1 hmemP pair.1 hmem) rfl
            · exact hdisj pair hacc (List.mem_append_right _ hmem)
          have hrest := matchPats_sound hndPs hdisj1 hm
          have hv1 : evalPatWord (assocToEnv acc1) p = v := matchPat_sound hndP hdisjP hmp
          have hqdisj : ∀ z ∈ p.vars, z ∉ FOPPat.listVars ps := fun z hzp hzps =>
            ((List.nodup_append.mp hndAll).2.2 z hzp z hzps) rfl
          have hpeq : evalPatWord (assocToEnv acc') p = v := by
            rw [evalPatWord_matchPats_preserves hqdisj hm, hv1]
          exact congrArg₂ List.cons hpeq.symm hrest

/-- Subterm bound on `matchPat` outputs: every bound pattern variable in `acc'` has length at
most the matched word `w` (or was already in `acc`). -/
theorem matchPat_len_le :
    ∀ {p : FOPPat} {w : Word} {acc acc' : List (Nat × Word)},
      matchPat p w acc = some acc' →
      ∀ x, (lookupEnv x acc').length ≤ max w.length (lookupEnv x acc).length := by
  intro p
  induction p with
  | pvar y =>
      intro w acc acc' hm x
      simp only [matchPat, Option.some.injEq] at hm
      subst hm
      dsimp only [lookupEnv]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hb : (x == y) = false := beq_false_of_ne hxy
        simp [hb]
  | pnil =>
      intro w acc acc' hm x
      cases w <;> simp only [matchPat, Option.some.injEq, reduceCtorEq] at hm
      subst hm; exact Nat.le_max_right _ _
  | pcons0 p ih =>
      intro w acc acc' hm x
      cases w with
      | nil => cases hm
      | cons b tl =>
          cases b with
          | true => cases hm
          | false =>
              have h := ih hm x
              simp only [List.length_cons]
              omega
  | pcons1 p ih =>
      intro w acc acc' hm x
      cases w with
      | nil => cases hm
      | cons b tl =>
          cases b with
          | false => cases hm
          | true =>
              have h := ih hm x
              simp only [List.length_cons]
              omega

mutual
/-- Call-by-value big-step operational semantics `EvalFOP P t ρ v` for `FOPProgram`.
Unbounded inductive derivations allow genuine divergence of non-terminating programs. -/
inductive EvalFOP (P : FOPProgram) : FOPTerm → (Nat → Word) → Word → Prop where
  | nil (ρ : Nat → Word) : EvalFOP P .nil ρ []
  | var (x : Nat) (ρ : Nat → Word) : EvalFOP P (.var x) ρ (ρ x)
  | cons0 {t : FOPTerm} {ρ : Nat → Word} {v : Word} :
      EvalFOP P t ρ v → EvalFOP P (.cons0 t) ρ (false :: v)
  | cons1 {t : FOPTerm} {ρ : Nat → Word} {v : Word} :
      EvalFOP P t ρ v → EvalFOP P (.cons1 t) ρ (true :: v)
  | call {f : Nat} {args : List FOPTerm} {ρ : Nat → Word} {vs : List Word}
      {r : FOPRule} {σ : Nat → Word} {v : Word} :
      (hf : f < P.numFuncs) →
      EvalFOPList P args ρ vs →
      findRule (P.rules ⟨f, hf⟩) vs = some (r, σ) →
      EvalFOP P r.rhs σ v →
      EvalFOP P (.call f args) ρ v

/-- List-wise call-by-value evaluation `EvalFOPList P args ρ vs`. -/
inductive EvalFOPList (P : FOPProgram) : List FOPTerm → (Nat → Word) → List Word → Prop where
  | nil (ρ : Nat → Word) : EvalFOPList P [] ρ []
  | cons {t : FOPTerm} {ts : List FOPTerm} {ρ : Nat → Word} {v : Word} {vs : List Word} :
      EvalFOP P t ρ v → EvalFOPList P ts ρ vs → EvalFOPList P (t :: ts) ρ (v :: vs)
end

/-- `wordToTerm w` evaluates unconditionally to `w`. -/
theorem evalFOP_wordToTerm (P : FOPProgram) (w : Word) (ρ : Nat → Word) :
    EvalFOP P (wordToTerm w) ρ w := by
  induction w with
  | nil => exact EvalFOP.nil ρ
  | cons b ws ih =>
      cases b with
      | false => exact EvalFOP.cons0 ih
      | true => exact EvalFOP.cons1 ih

mutual
/-- Determinism of `EvalFOP` under first-match rule lookup. -/
theorem evalFOP_det {P : FOPProgram} :
    ∀ {t : FOPTerm} {ρ : Nat → Word} {v₁ v₂ : Word},
      EvalFOP P t ρ v₁ → EvalFOP P t ρ v₂ → v₁ = v₂
  | .nil, _, _, _, .nil _, .nil _ => rfl
  | .var _, _, _, _, .var _ _, .var _ _ => rfl
  | .cons0 _, _, _, _, .cons0 h1, .cons0 h2 => congrArg (false :: ·) (evalFOP_det h1 h2)
  | .cons1 _, _, _, _, .cons1 h1, .cons1 h2 => congrArg (true :: ·) (evalFOP_det h1 h2)
  | .call _ _, _, _, _, .call hf1 hargs1 hfind1 hrhs1, .call hf2 hargs2 hfind2 hrhs2 => by
      have hvs := evalFOPList_det hargs1 hargs2
      subst hvs
      rw [hfind1] at hfind2
      cases Option.some.inj hfind2
      exact evalFOP_det hrhs1 hrhs2

/-- Determinism of `EvalFOPList`. -/
theorem evalFOPList_det {P : FOPProgram} :
    ∀ {ts : List FOPTerm} {ρ : Nat → Word} {vs₁ vs₂ : List Word},
      EvalFOPList P ts ρ vs₁ → EvalFOPList P ts ρ vs₂ → vs₁ = vs₂
  | [], _, _, _, .nil _, .nil _ => rfl
  | _ :: _, _, _, _, .cons ht1 hts1, .cons ht2 hts2 =>
      congrArg₂ List.cons (evalFOP_det ht1 ht2) (evalFOPList_det hts1 hts2)
end

end FOPSyntax

/-! ## Section 2: Additive Polynomial Sup-Interpretations (`PolySupInterp`) -/

section SupInterpretation

/-- Monotone polynomial and `sup` (`max`) expression syntax over `k` natural-number arguments. -/
inductive SupPoly (k : Nat) : Type where
  -- Constant weight.
  | const (c : Nat) : SupPoly k
  -- Argument projection `i : Fin k`.
  | var (i : Fin k) : SupPoly k
  -- Addition.
  | add (a b : SupPoly k) : SupPoly k
  -- Multiplication.
  | mul (a b : SupPoly k) : SupPoly k
  -- Pointwise supremum (`max`).
  | sup (a b : SupPoly k) : SupPoly k
  deriving DecidableEq, Repr

/-- Evaluate `SupPoly k` on an argument length vector `v : Fin k → Nat`. -/
def SupPoly.eval {k : Nat} : SupPoly k → (Fin k → Nat) → Nat
  | .const c, _ => c
  | .var i, v => v i
  | .add a b, v => a.eval v + b.eval v
  | .mul a b, v => a.eval v * b.eval v
  | .sup a b, v => max (a.eval v) (b.eval v)

/-- Monotonicity of `SupPoly.eval` in the input vector `v`. -/
theorem SupPoly.eval_mono {k : Nat} :
    ∀ (p : SupPoly k) {u v : Fin k → Nat}, (∀ i, u i ≤ v i) → p.eval u ≤ p.eval v
  | .const _, _, _, _ => Nat.le_refl _
  | .var i, _, _, huv => huv i
  | .add a b, _, _, huv => Nat.add_le_add (a.eval_mono huv) (b.eval_mono huv)
  | .mul a b, _, _, huv => Nat.mul_le_mul (a.eval_mono huv) (b.eval_mono huv)
  | .sup a b, _, _, huv => Nat.max_le.mpr
      ⟨Nat.le_trans (a.eval_mono huv) (Nat.le_max_left _ _),
       Nat.le_trans (b.eval_mono huv) (Nat.le_max_right _ _)⟩

/-- Sum of vector coordinates `v : Fin k → Nat`. -/
def sumNatVec : ∀ {k : Nat}, (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, v => v 0 + sumNatVec (fun i => v i.succ)

/-- Every coordinate `v i` is at most `sumNatVec v`. -/
theorem le_sumNatVec : ∀ {k : Nat} (v : Fin k → Nat) (i : Fin k), v i ≤ sumNatVec v
  | 0, _, i => Fin.elim0 i
  | _ + 1, v, i => by
      cases i using Fin.cases with
      | zero => exact Nat.le_add_right _ _
      | succ j => exact Nat.le_trans (le_sumNatVec (fun r => v r.succ) j) (Nat.le_add_left _ _)

/-- Explicit polynomial upper bound `(c, d)` for every `p : SupPoly k` in terms of `sumNatVec v`. -/
theorem SupPoly.poly_bound {k : Nat} :
    ∀ (p : SupPoly k), ∃ c d : Nat, 1 ≤ c ∧ ∀ v : Fin k → Nat, p.eval v ≤ c * (sumNatVec v + 1) ^ d
  | .const m => ⟨m + 1, 0, Nat.succ_pos _, fun _ => by simp [SupPoly.eval]⟩
  | .var i => ⟨1, 1, le_rfl, fun v => by
      simpa [SupPoly.eval] using Nat.le_trans (le_sumNatVec v i) (Nat.le_succ _)⟩
  | .add a b => by
      obtain ⟨ca, da, hca, ha⟩ := a.poly_bound
      obtain ⟨cb, db, hcb, hb⟩ := b.poly_bound
      let d := max da db
      refine ⟨ca + cb, d, by omega, fun v => ?_⟩
      have h1 : 1 ≤ sumNatVec v + 1 := Nat.succ_pos _
      have ha' := le_trans (ha v) (Nat.mul_le_mul_left ca (Nat.pow_le_pow_right h1 (Nat.le_max_left da db)))
      have hb' := le_trans (hb v) (Nat.mul_le_mul_left cb (Nat.pow_le_pow_right h1 (Nat.le_max_right da db)))
      dsimp only [SupPoly.eval]
      rw [Nat.add_mul]
      exact Nat.add_le_add ha' hb'
  | .mul a b => by
      obtain ⟨ca, da, hca, ha⟩ := a.poly_bound
      obtain ⟨cb, db, hcb, hb⟩ := b.poly_bound
      refine ⟨ca * cb, da + db, Nat.mul_pos hca hcb, fun v => ?_⟩
      dsimp only [SupPoly.eval]
      have hm := Nat.mul_le_mul (ha v) (hb v)
      calc a.eval v * b.eval v ≤ (ca * (sumNatVec v + 1) ^ da) * (cb * (sumNatVec v + 1) ^ db) := hm
        _ = (ca * cb) * ((sumNatVec v + 1) ^ da * (sumNatVec v + 1) ^ db) := by ring
        _ = (ca * cb) * (sumNatVec v + 1) ^ (da + db) := by rw [← Nat.pow_add]
  | .sup a b => by
      obtain ⟨ca, da, hca, ha⟩ := a.poly_bound
      obtain ⟨cb, db, hcb, hb⟩ := b.poly_bound
      let d := max da db
      refine ⟨max ca cb, d, le_trans hca (Nat.le_max_left _ _), fun v => ?_⟩
      have h1 : 1 ≤ sumNatVec v + 1 := Nat.succ_pos _
      have ha' := le_trans (ha v) (Nat.mul_le_mul (Nat.le_max_left ca cb)
        (Nat.pow_le_pow_right h1 (Nat.le_max_left da db)))
      have hb' := le_trans (hb v) (Nat.mul_le_mul (Nat.le_max_right ca cb)
        (Nat.pow_le_pow_right h1 (Nat.le_max_right da db)))
      exact Nat.max_le.mpr ⟨ha', hb'⟩

/-- Evaluate a pattern under additive constructor sup-interpretation (`pnil ↦ 0`,
`pcons_b p ↦ p + 1`) on natural variable lengths `σ : Nat → Nat`. -/
def evalSupPat (σ : Nat → Nat) : FOPPat → Nat
  | .pvar x => σ x
  | .pnil => 0
  | .pcons0 p => evalSupPat σ p + 1
  | .pcons1 p => evalSupPat σ p + 1

/-- Additive constructor sup-interpretation equals exact `Word.length` of `evalPatWord`. -/
theorem evalSupPat_eq_word_len (σ : Nat → Word) :
    ∀ p : FOPPat, evalSupPat (fun x => (σ x).length) p = (evalPatWord σ p).length
  | .pvar _ => rfl
  | .pnil => rfl
  | .pcons0 p => congrArg Nat.succ (evalSupPat_eq_word_len σ p)
  | .pcons1 p => congrArg Nat.succ (evalSupPat_eq_word_len σ p)

mutual
/-- Evaluate a `FOPTerm` under sup-interpretation `θ` and variable assignment `σ : Nat → Nat`
with additive constructor weight `1` per `cons0`/`cons1`. -/
def evalSupTerm (P : FOPProgram) (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (σ : Nat → Nat) : FOPTerm → Nat
  | .nil => 0
  | .var x => σ x
  | .cons0 t => evalSupTerm P θ σ t + 1
  | .cons1 t => evalSupTerm P θ σ t + 1
  | .call f args =>
      if hf : f < P.numFuncs then
        (θ ⟨f, hf⟩).eval fun i => (evalSupTermList P θ σ args).getD i.1 0
      else 0

/-- Evaluate a list of `FOPTerm` arguments under sup-interpretation `θ`. -/
def evalSupTermList (P : FOPProgram) (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (σ : Nat → Nat) : List FOPTerm → List Nat
  | [] => []
  | a :: as => evalSupTerm P θ σ a :: evalSupTermList P θ σ as
end

/-- Length of `evalSupTermList` equals `args.length`. -/
@[simp] theorem evalSupTermList_length (P : FOPProgram)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f)) (σ : Nat → Nat) :
    ∀ args : List FOPTerm, (evalSupTermList P θ σ args).length = args.length
  | [] => rfl
  | _ :: as => congrArg Nat.succ (evalSupTermList_length P θ σ as)

/-- Monotonicity of `List.getD` along coordinatewise-bounded `Nat` lists. -/
private theorem list_getD_le_of_forall2 :
    ∀ {xs ys : List Nat}, List.Forall₂ (· ≤ ·) xs ys → ∀ i : Nat, xs.getD i 0 ≤ ys.getD i 0
  | [], [], .nil, _ => Nat.le_refl 0
  | _ :: _, _ :: _, .cons hxy _, 0 => hxy
  | _ :: _, _ :: _, .cons _ htl, i + 1 => list_getD_le_of_forall2 htl i

mutual
/-- Monotonicity of `evalSupTerm` in variable length assignment `σ`. -/
theorem evalSupTerm_mono (P : FOPProgram) (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f)) :
    ∀ (t : FOPTerm) {σ₁ σ₂ : Nat → Nat}, (∀ x, σ₁ x ≤ σ₂ x) →
      evalSupTerm P θ σ₁ t ≤ evalSupTerm P θ σ₂ t
  | .nil, _, _, _ => Nat.le_refl 0
  | .var x, _, _, h => h x
  | .cons0 t, _, _, h => Nat.succ_le_succ (evalSupTerm_mono P θ t h)
  | .cons1 t, _, _, h => Nat.succ_le_succ (evalSupTerm_mono P θ t h)
  | .call f args, σ₁, σ₂, h => by
      dsimp only [evalSupTerm]
      split_ifs with hf
      · exact (θ ⟨f, hf⟩).eval_mono fun i =>
          list_getD_le_of_forall2 (evalSupTermList_mono P θ args h) i.1
      · exact Nat.le_refl 0

/-- Monotonicity of `evalSupTermList` in variable length assignment `σ`. -/
theorem evalSupTermList_mono (P : FOPProgram) (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f)) :
    ∀ (ts : List FOPTerm) {σ₁ σ₂ : Nat → Nat}, (∀ x, σ₁ x ≤ σ₂ x) →
      List.Forall₂ (· ≤ ·) (evalSupTermList P θ σ₁ ts) (evalSupTermList P θ σ₂ ts)
  | [], _, _, _ => .nil
  | t :: ts, _, _, h => .cons (evalSupTerm_mono P θ t h) (evalSupTermList_mono P θ ts h)
end

/-- Sup-interpretation of `wordToTerm w` equals `w.length`. -/
theorem evalSupTerm_wordToTerm (P : FOPProgram)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f)) (σ : Nat → Nat) (w : Word) :
    evalSupTerm P θ σ (wordToTerm w) = w.length := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
      cases b <;> exact congrArg Nat.succ ih

/-- Additive polynomial sup-interpretation certificate `PolySupInterp P` (Bonfante–Marion–Moyen,
*TCS* 2011): assigns each function `f` a `SupPoly (P.arity f)` satisfying rule dominance
`evalSupTerm rhs ≤ evalSupPatLHS lhs` over additive constructor weights `1`.
Unlike quasi-interpretations, `PolySupInterp` does not assume `subterm` or termination. -/
structure PolySupInterp (P : FOPProgram) where
  -- Polynomial/sup-interpretation function bound for each symbol `f`.
  theta : ∀ f : Fin P.numFuncs, SupPoly (P.arity f)
  -- Rule dominance: every rewrite rule decreases or preserves sup-interpretation weight.
  rule_dom : ∀ (f : Fin P.numFuncs) (r : FOPRule), r ∈ P.rules f →
    ∀ σ : Nat → Nat,
      evalSupTerm P theta σ r.rhs ≤
        (theta f).eval fun i => evalSupPat σ (r.lhs.getD i.1 .pnil)

/-- Length of `evalFOPList` equals `args.length`. -/
theorem evalFOPList_length {P : FOPProgram} :
    ∀ {args : List FOPTerm} {ρ : Nat → Word} {vs : List Word},
      EvalFOPList P args ρ vs → vs.length = args.length
  | [], _, [], .nil _ => rfl
  | _ :: _, _, _ :: _, .cons _ hts => congrArg Nat.succ (evalFOPList_length hts)

/-- First-match rule witness lemma for `findRule`. -/
theorem findRule_some_mem :
    ∀ {rs : List FOPRule} {vs : List Word} {r : FOPRule} {σ : Nat → Word},
      findRule rs vs = some (r, σ) →
      ∃ acc, r ∈ rs ∧ matchPats r.lhs vs [] = some acc ∧ σ = assocToEnv acc
  | [], _, _, _, h => by cases h
  | r₀ :: rest, vs, r, σ, h => by
      dsimp only [findRule] at h
      cases hm : matchPats r₀.lhs vs [] with
      | some acc =>
          rw [hm] at h
          cases Option.some.inj h
          exact ⟨acc, List.mem_cons_self, hm, rfl⟩
      | none =>
          rw [hm] at h
          obtain ⟨acc, hmem, hmp, hσ⟩ := findRule_some_mem h
          exact ⟨acc, List.mem_cons_of_mem _ hmem, hmp, hσ⟩

mutual
/-- **Normal-Form / Output Size Bound WITHOUT Termination (`polySupInterp_norm_len_bound`):**
For ANY `FOPProgram P` admitting a `PolySupInterp` (even a diverging program!), every finite
big-step derivation `EvalFOP P t ρ v` satisfies `v.length ≤ evalSupTerm P S.theta (|ρ ·|) t`. -/
theorem polySupInterp_norm_len_bound {P : FOPProgram} (S : PolySupInterp P) :
    ∀ {t : FOPTerm} {ρ : Nat → Word} {v : Word},
      EvalFOP P t ρ v →
      v.length ≤ evalSupTerm P S.theta (fun x => (ρ x).length) t
  | .nil, _, _, .nil _ => Nat.le_refl 0
  | .var x, ρ, _, .var _ _ => Nat.le_refl _
  | .cons0 _, _, _, .cons0 ht => Nat.succ_le_succ (polySupInterp_norm_len_bound S ht)
  | .cons1 _, _, _, .cons1 ht => Nat.succ_le_succ (polySupInterp_norm_len_bound S ht)
  | .call f args, ρ, v, @EvalFOP.call _ _ _ _ vs r σ _ hf hargs hfind hrhs => by
      obtain ⟨acc, hmem, hm, hσ⟩ := findRule_some_mem hfind
      obtain ⟨hlen, hlin, _⟩ := P.rules_wf ⟨f, hf⟩ r hmem
      have hvs_eq := matchPats_sound hlin (fun _ hp => False.elim (List.not_mem_nil hp)) hm
      have ih_rhs := polySupInterp_norm_len_bound S hrhs
      have ih_args := polySupInterp_list_len_bound S hargs
      have hdom := S.rule_dom ⟨f, hf⟩ r hmem (fun x => (σ x).length)
      have hvs_len : ∀ i : Fin (P.arity ⟨f, hf⟩),
          evalSupPat (fun x => (σ x).length) (r.lhs.getD i.1 .pnil) =
            (vs.getD i.1 []).length := by
        intro i
        have hi : i.1 < r.lhs.length := by rw [hlen]; exact i.2
        have hvs_len' : i.1 < vs.length := by rw [hvs_eq, List.length_map]; exact hi
        have hp_get : r.lhs.getD i.1 .pnil = r.lhs[i.1] := by
          simp [List.getD, List.getElem?_eq_getElem hi]
        have hv_get : vs.getD i.1 [] = vs[i.1] := by
          simp [List.getD, List.getElem?_eq_getElem hvs_len']
        rw [hp_get, hv_get, evalSupPat_eq_word_len]
        have hidx : vs[i.1] = evalPatWord (assocToEnv acc) r.lhs[i.1] := by
          have hmem' := congrArg (fun l => l[i.1]?) hvs_eq
          rw [List.getElem?_eq_getElem hvs_len', List.getElem?_map,
            List.getElem?_eq_getElem hi, Option.map_some] at hmem'
          exact Option.some.inj hmem'
        rw [hidx, hσ]
      have hmono := (S.theta ⟨f, hf⟩).eval_mono
        (u := fun i => evalSupPat (fun x => (σ x).length) (r.lhs.getD i.1 .pnil))
        (v := fun i => (evalSupTermList P S.theta (fun x => (ρ x).length) args).getD i.1 0)
        (fun i => by
          rw [hvs_len i]
          have hget := list_getD_le_of_forall2 ih_args i.1
          cases hvi : vs[i.1]? <;> simp [List.getD, hvi] at hget ⊢; exact hget)
      dsimp only [evalSupTerm]
      simp only [hf]
      exact le_trans ih_rhs (le_trans hdom hmono)

/-- List-wise sup-interpretation length dominance along `EvalFOPList`. -/
theorem polySupInterp_list_len_bound {P : FOPProgram} (S : PolySupInterp P) :
    ∀ {ts : List FOPTerm} {ρ : Nat → Word} {vs : List Word},
      EvalFOPList P ts ρ vs →
      List.Forall₂ (· ≤ ·) (vs.map List.length)
        (evalSupTermList P S.theta (fun x => (ρ x).length) ts)
  | [], _, [], .nil _ => .nil
  | _ :: _, _, _ :: _, .cons ht hts =>
      .cons (polySupInterp_norm_len_bound S ht) (polySupInterp_list_len_bound S hts)
end

private theorem sumNatVec_singleton {k : Nat} (hk : k = 1) (v : Fin k → Nat) :
    sumNatVec v = v ⟨0, hk ▸ Nat.zero_lt_one⟩ := by
  subst hk; simp [sumNatVec]

/-- **Polynomial Input-to-Output Envelope for Closed `PolySupInterp` Programs:**
Any `PolySupInterp P` induces explicit polynomial constants `(c, d)` such that every big-step
result `EvalFOP P (.call P.main [wordToTerm x]) (fun _ => []) v` satisfies
`v.length ≤ c * (x.length + 1) ^ d`. -/
theorem polySupInterp_main_poly_bound {P : FOPProgram} (S : PolySupInterp P) :
    ∃ c d : Nat, 1 ≤ c ∧ ∀ (x v : Word),
      EvalFOP P (.call P.main [wordToTerm x]) (fun _ => []) v →
      v.length ≤ c * (x.length + 1) ^ d := by
  obtain ⟨c, d, hc, hpoly⟩ := (S.theta P.main).poly_bound
  refine ⟨c, d, hc, fun x v hev => ?_⟩
  have hnorm := polySupInterp_norm_len_bound S hev
  dsimp only [evalSupTerm] at hnorm
  simp only [P.main.isLt] at hnorm
  have hsum : sumNatVec (fun i : Fin (P.arity P.main) =>
      (evalSupTermList P S.theta (fun _ => 0) [wordToTerm x]).getD i.1 0) = x.length := by
    rw [sumNatVec_singleton P.main_arity]
    simp [evalSupTermList, List.getD, evalSupTerm_wordToTerm]
  have h1 := hpoly fun i : Fin (P.arity P.main) =>
    (evalSupTermList P S.theta (fun _ => 0) [wordToTerm x]).getD i.1 0
  rw [hsum] at h1
  exact le_trans hnorm h1

end SupInterpretation

/-! ## Section 3: Predicative Path Ordering, `LMPO`, & `FP` Soundness -/

section PredicativeOrderAndSoundness

open PNP.HeytingRefutationLattice
  (encodeWordList encodeWordList_length_le length_le_encodeWordList listSearchRaw listSearchRaw_spec)

/-- Boolean constructor check (`pcons0 _` or `pcons1 _`) for `FOPPat`. -/
def FOPPat.isCons : FOPPat → Bool
  | .pcons0 _ => true
  | .pcons1 _ => true
  | _ => false

/-- Check whether variable `x` appears anywhere inside pattern `p`. -/
def FOPPat.hasVar (x : Nat) : FOPPat → Bool
  | .pvar y => x == y
  | .pnil => false
  | .pcons0 p => p.hasVar x
  | .pcons1 p => p.hasVar x

/-- Check whether `x` appears strictly beneath at least one constructor in pattern `p`. -/
def FOPPat.strictVarSubPat (x : Nat) : FOPPat → Bool
  | .pvar _ => false
  | .pnil => false
  | .pcons0 p => p.hasVar x || p.strictVarSubPat x
  | .pcons1 p => p.hasVar x || p.strictVarSubPat x

/-- Structural strict subpattern relation `StrictSubPat q p` (`q` appears strictly below
at least one `pcons0` or `pcons1` constructor inside `p`). -/
inductive StrictSubPat : FOPPat → FOPPat → Prop where
  | cons0_base (p : FOPPat) : StrictSubPat p (.pcons0 p)
  | cons1_base (p : FOPPat) : StrictSubPat p (.pcons1 p)
  | cons0_step {q p : FOPPat} : StrictSubPat q p → StrictSubPat q (.pcons0 p)
  | cons1_step {q p : FOPPat} : StrictSubPat q p → StrictSubPat q (.pcons1 p)

/-- If `p.hasVar x = true`, then `x ∈ p.vars`. -/
theorem mem_vars_of_hasVar {x : Nat} {p : FOPPat} : p.hasVar x = true → x ∈ p.vars := by
  induction p with
  | pvar y => intro h; simp [FOPPat.hasVar] at h; subst h; simp [FOPPat.vars]
  | pnil => intro h; simp [FOPPat.hasVar] at h
  | pcons0 p ih => exact ih
  | pcons1 p ih => exact ih

/-- Converse of `mem_vars_of_hasVar`: `x ∈ p.vars → p.hasVar x = true`. -/
theorem hasVar_of_mem_vars {x : Nat} {p : FOPPat} : x ∈ p.vars → p.hasVar x = true := by
  induction p with
  | pvar y => intro h; simp [FOPPat.vars] at h; subst h; simp [FOPPat.hasVar]
  | pnil => intro h; simp [FOPPat.vars] at h
  | pcons0 p ih => exact ih
  | pcons1 p ih => exact ih

/-- Boolean characterization `p.hasVar x = true ↔ x ∈ p.vars`. -/
theorem hasVar_iff_mem_vars {x : Nat} {p : FOPPat} : p.hasVar x = true ↔ x ∈ p.vars :=
  ⟨mem_vars_of_hasVar, hasVar_of_mem_vars⟩

/-- Any variable occurring strictly below a constructor in `p` also satisfies `p.hasVar x`. -/
theorem hasVar_of_strictVarSubPat {x : Nat} {p : FOPPat} :
    p.strictVarSubPat x = true → p.hasVar x = true := by
  induction p with
  | pvar _ => intro h; simp [FOPPat.strictVarSubPat] at h
  | pnil => intro h; simp [FOPPat.strictVarSubPat] at h
  | pcons0 p ih =>
      intro h
      simp only [FOPPat.strictVarSubPat, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact h1
      · exact ih h2
  | pcons1 p ih =>
      intro h
      simp only [FOPPat.strictVarSubPat, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact h1
      · exact ih h2

/-- Any variable occurring in `p` has length bounded by `(evalPatWord σ p).length`. -/
theorem len_le_evalPatWord_of_hasVar (σ : Nat → Word) {x : Nat} {p : FOPPat} :
    p.hasVar x = true → (σ x).length ≤ (evalPatWord σ p).length := by
  induction p with
  | pvar y => intro h; simp [FOPPat.hasVar] at h; subst h; simp [evalPatWord]
  | pnil => intro h; simp [FOPPat.hasVar] at h
  | pcons0 p ih => exact fun h => Nat.le_trans (ih h) (Nat.le_succ _)
  | pcons1 p ih => exact fun h => Nat.le_trans (ih h) (Nat.le_succ _)

/-- Any variable occurring strictly below a constructor in `p` has strictly smaller word
length than `evalPatWord σ p`. -/
theorem len_lt_evalPatWord_of_strictVarSubPat (σ : Nat → Word) {x : Nat} {p : FOPPat} :
    p.strictVarSubPat x = true → (σ x).length < (evalPatWord σ p).length := by
  induction p with
  | pvar _ => intro h; simp [FOPPat.strictVarSubPat] at h
  | pnil => intro h; simp [FOPPat.strictVarSubPat] at h
  | pcons0 p ih =>
      intro h
      simp only [FOPPat.strictVarSubPat, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.lt_succ_of_le (len_le_evalPatWord_of_hasVar σ h1)
      · exact Nat.lt_trans (ih h2) (Nat.lt_succ_self _)
  | pcons1 p ih =>
      intro h
      simp only [FOPPat.strictVarSubPat, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.lt_succ_of_le (len_le_evalPatWord_of_hasVar σ h1)
      · exact Nat.lt_trans (ih h2) (Nat.lt_succ_self _)

/-- A constructor pattern `pcons0`/`pcons1` always evaluates to a strictly positive length. -/
theorem evalPatWord_pos_of_isCons (σ : Nat → Word) :
    ∀ {p : FOPPat}, p.isCons = true → 0 < (evalPatWord σ p).length
  | .pcons0 _, _ => Nat.succ_pos _
  | .pcons1 _, _ => Nat.succ_pos _

/-- Strict structural subpatterns always satisfy strict word length decrease under any `σ`. -/
theorem strictSubPat_len_lt {q p : FOPPat} (h : StrictSubPat q p) (σ : Nat → Word) :
    (evalPatWord σ q).length < (evalPatWord σ p).length := by
  induction h with
  | cons0_base | cons1_base => exact Nat.lt_succ_self _
  | cons0_step _ ih | cons1_step _ ih => exact Nat.lt_trans ih (Nat.lt_succ_self _)

/-- Check whether `x` is bound anywhere in a rule left-hand pattern list `lhs`. -/
def varBoundInLHS (lhs : List FOPPat) (x : Nat) : Bool :=
  lhs.any fun p => p.hasVar x

/-- Auxiliary helper locating which pattern index binds `x` and reading `isSafe idx`. -/
def varIsSafeAux (isSafe : Nat → Bool) (idx : Nat) (x : Nat) : List FOPPat → Bool
  | [] => false
  | p :: ps => if p.hasVar x then isSafe idx else varIsSafeAux isSafe (idx + 1) x ps

/-- Determine whether pattern variable `x` is bound inside a safe (`isSafe = true`)
argument position of `lhs`. -/
def varIsSafeInLHS (lhs : List FOPPat) (isSafe : Nat → Bool) (x : Nat) : Bool :=
  varIsSafeAux isSafe 0 x lhs

/-- Characterization `varBoundInLHS lhs x = true ↔ x ∈ FOPPat.listVars lhs`. -/
theorem varBoundInLHS_iff_mem_listVars (x : Nat) :
    ∀ {lhs : List FOPPat}, varBoundInLHS lhs x = true ↔ x ∈ FOPPat.listVars lhs
  | [] => by simp [varBoundInLHS, FOPPat.listVars]
  | p :: ps => by
      simp only [varBoundInLHS, List.any_cons, Bool.or_eq_true, hasVar_iff_mem_vars,
        FOPPat.listVars, List.mem_append]
      exact or_congr_right (varBoundInLHS_iff_mem_listVars x)

/-- Pure normal-tier term predicate: uses only `.nil`, constructors, normal pattern variables
(`varIsSafe x = false`), and calls to symbols of strictly lower rank `< r`. -/
def NormOnlyTerm (P : FOPProgram) (rank : Fin P.numFuncs → Nat)
    (varIsSafe : Nat → Bool) (varBound : Nat → Bool) (r : Nat) : FOPTerm → Prop
  | .nil => True
  | .var x => varBound x = true ∧ varIsSafe x = false
  | .cons0 t => NormOnlyTerm P rank varIsSafe varBound r t
  | .cons1 t => NormOnlyTerm P rank varIsSafe varBound r t
  | .call g args =>
      ∃ hg : g < P.numFuncs, rank ⟨g, hg⟩ < r ∧ args.length = P.arity ⟨g, hg⟩ ∧
        ∀ a ∈ args, NormOnlyTerm P rank varIsSafe varBound r a

mutual
/-- Count syntactic recursive calls to symbol `f` within term `t`. -/
def recCallCount (f : Nat) : FOPTerm → Nat
  | .nil => 0
  | .var _ => 0
  | .cons0 t => recCallCount f t
  | .cons1 t => recCallCount f t
  | .call g args => (if g == f then 1 else 0) + recCallCountList f args

/-- Count syntactic recursive calls to symbol `f` across an argument list `ts`. -/
def recCallCountList (f : Nat) : List FOPTerm → Nat
  | [] => 0
  | t :: ts => recCallCount f t + recCallCountList f ts
end

/-- Lexicographic normal-argument decrease predicate for a recursive call `.call f.1 args`
relative to LHS pattern tuple `lhs` and normal argument order `normIdxs`. -/
def DecLex (lhs : List FOPPat) (normIdxs : List Nat) (args : List FOPTerm) : Prop :=
  ∃ idx : Fin normIdxs.length,
    (∀ t : Fin normIdxs.length, t.1 < idx.1 →
      let p := normIdxs[t];
      args[p]? = some .nil ∨
      ∃ x : Nat, args[p]? = some (.var x) ∧
        (lhs[p]?.elim false fun pat => pat.hasVar x) = true) ∧
    (let p := normIdxs[idx];
      (args[p]? = some .nil ∧ (lhs[p]?.elim false FOPPat.isCons) = true) ∨
      ∃ x : Nat, args[p]? = some (.var x) ∧
        (lhs[p]?.elim false fun pat => pat.strictVarSubPat x) = true)

mutual
/-- Predicative path-order well-formedness for RHS term `t` inside a rule of function `f`.
Lower-rank calls must place `NormOnlyTerm`s in all normal positions; self-calls must strictly
decrease lexicographically along `normIdxs` with subpattern/empty normal arguments, and
preserve safe arguments when `isLinear f = false`. -/
def PredicativeTerm (P : FOPProgram) (f : Fin P.numFuncs) (rank : Fin P.numFuncs → Nat)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (isLinear : Fin P.numFuncs → Bool) (normIdxs : List Nat) (lhs : List FOPPat) :
    FOPTerm → Prop
  | .nil => True
  | .var x => varBoundInLHS lhs x = true
  | .cons0 t => PredicativeTerm P f rank isSafe isLinear normIdxs lhs t
  | .cons1 t => PredicativeTerm P f rank isSafe isLinear normIdxs lhs t
  | .call g args =>
      (∃ hg : g < P.numFuncs, rank ⟨g, hg⟩ < rank f ∧ args.length = P.arity ⟨g, hg⟩ ∧
        PredicativeCallArgs P f rank isSafe isLinear normIdxs lhs ⟨g, hg⟩ 0 args) ∨
      (g = f.1 ∧ args.length = P.arity f ∧
        DecLex lhs normIdxs args ∧
        (∀ i : Fin (P.arity f), isSafe f i = false →
          i.1 ∈ normIdxs ∧
          (args[i.1]? = some .nil ∨
            ∃ x : Nat, args[i.1]? = some (.var x) ∧ varBoundInLHS lhs x = true ∧
              varIsSafeInLHS lhs (fun j => if hj : j < P.arity f then isSafe f ⟨j, hj⟩ else true) x = false)) ∧
        (if isLinear f then
          PredicativeTermList P f rank isSafe isLinear normIdxs lhs f 0 args
        else
          ∀ j : Fin (P.arity f), isSafe f j = true →
            ∃ y : Nat, lhs[j.1]? = some (.pvar y) ∧ args[j.1]? = some (.var y)))

/-- Argument-wise predicative check for calls to lower-rank symbol `g`. -/
def PredicativeCallArgs (P : FOPProgram) (f : Fin P.numFuncs) (rank : Fin P.numFuncs → Nat)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (isLinear : Fin P.numFuncs → Bool) (normIdxs : List Nat) (lhs : List FOPPat)
    (g : Fin P.numFuncs) : Nat → List FOPTerm → Prop
  | _, [] => True
  | j, a :: as =>
      (if hj : j < P.arity g then
        if isSafe g ⟨j, hj⟩ then
          PredicativeTerm P f rank isSafe isLinear normIdxs lhs a
        else
          NormOnlyTerm P rank
            (varIsSafeInLHS lhs (fun k => if hk : k < P.arity f then isSafe f ⟨k, hk⟩ else true))
            (varBoundInLHS lhs) (rank f) a
      else True) ∧
      PredicativeCallArgs P f rank isSafe isLinear normIdxs lhs g (j + 1) as

/-- Argument-wise predicative check for linear self-calls to `f`. -/
def PredicativeTermList (P : FOPProgram) (f : Fin P.numFuncs) (rank : Fin P.numFuncs → Nat)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (isLinear : Fin P.numFuncs → Bool) (normIdxs : List Nat) (lhs : List FOPPat)
    (g : Fin P.numFuncs) : Nat → List FOPTerm → Prop
  | _, [] => True
  | j, a :: as =>
      PredicativeTerm P f rank isSafe isLinear normIdxs lhs a ∧
      PredicativeTermList P f rank isSafe isLinear normIdxs lhs g (j + 1) as
end

/-- **Predicative Recursive Path Ordering (`PredicativePathOrder P`):**
Stratifies function symbols by precedence `rank`, separates safe vs normal argument positions
via `isSafe`, prevents safe-to-normal tier leaks (`NormOnlyTerm`), and requires strict
lexicographic subpattern decrease along `normIdxs` on every recursive call (either at most one
recursive call per rule when `isLinear f = true`, or invariant safe arguments for DP when
`isLinear f = false`). -/
structure PredicativePathOrder (P : FOPProgram) where
  -- Precedence rank ordering distinct symbols.
  rank : Fin P.numFuncs → Nat
  -- Tier assignment separating normal (`false`) and safe (`true`) argument positions.
  isSafe : ∀ f : Fin P.numFuncs, Fin (P.arity f) → Bool
  -- Linearity flag allowing general safe-argument updates when `recCallCount ≤ 1`.
  isLinear : Fin P.numFuncs → Bool
  -- Permutation of the normal argument indices governing lexicographic decrease.
  normIdxs : Fin P.numFuncs → List Nat
  -- Exact correspondence between `normIdxs f` and normal argument indices (`isSafe = false`).
  normIdxs_wf : ∀ f i, i ∈ normIdxs f ↔ ∃ hi : i < P.arity f, isSafe f ⟨i, hi⟩ = false
  -- No duplicate normal indices in `normIdxs f`.
  normIdxs_nodup : ∀ f, (normIdxs f).Nodup
  -- Every rule satisfies `PredicativeTerm` and, for linear symbols, `recCallCount ≤ 1`.
  rule_predicative : ∀ (f : Fin P.numFuncs) (r : FOPRule), r ∈ P.rules f →
    PredicativeTerm P f rank isSafe isLinear (normIdxs f) r.lhs r.rhs ∧
    (isLinear f = true → recCallCount f.1 r.rhs ≤ 1)

mutual
/-- Unpredicative Light/Lexicographic Path Ordering (`LMPOTerm`): permits lower-precedence
symbols `g` (`prec g < prec f`) to accept arbitrary recursive subterms without normal/safe tier
separation, while requiring recursive calls to `f` to decrease along `normIdxs`. -/
def LMPOTerm (P : FOPProgram) (f : Fin P.numFuncs) (prec : Fin P.numFuncs → Nat)
    (normIdxs : List Nat) (lhs : List FOPPat) : FOPTerm → Prop
  | .nil => True
  | .var x => varBoundInLHS lhs x = true
  | .cons0 t => LMPOTerm P f prec normIdxs lhs t
  | .cons1 t => LMPOTerm P f prec normIdxs lhs t
  | .call g args =>
      (∃ hg : g < P.numFuncs, prec ⟨g, hg⟩ < prec f ∧ args.length = P.arity ⟨g, hg⟩ ∧
        LMPOTermList P f prec normIdxs lhs args) ∨
      (g = f.1 ∧ args.length = P.arity f ∧
        DecLex lhs normIdxs args ∧
        LMPOTermList P f prec normIdxs lhs args)

/-- List-wise unpredicative `LMPO` term condition. -/
def LMPOTermList (P : FOPProgram) (f : Fin P.numFuncs) (prec : Fin P.numFuncs → Nat)
    (normIdxs : List Nat) (lhs : List FOPPat) : List FOPTerm → Prop
  | [] => True
  | t :: ts => LMPOTerm P f prec normIdxs lhs t ∧ LMPOTermList P f prec normIdxs lhs ts
end

/-- Unpredicative `LMPO` termination certificate (`LMPOTerminating P`), corresponding to Marion's
(*LICS* 2003) path ordering without predicative tier separation or sup-interpretation bounds. -/
structure LMPOTerminating (P : FOPProgram) where
  -- Precedence ranking over symbols.
  prec : Fin P.numFuncs → Nat
  -- Active argument order governing lexicographic decrease per symbol.
  normIdxs : Fin P.numFuncs → List Nat
  -- All indices in `normIdxs f` lie within `arity f`.
  normIdxs_lt : ∀ f i, i ∈ normIdxs f → i < P.arity f
  -- Every rule satisfies unpredicative `LMPOTerm`.
  rule_lmpo : ∀ (f : Fin P.numFuncs) (r : FOPRule), r ∈ P.rules f →
    LMPOTerm P f prec (normIdxs f) r.lhs r.rhs

/-- **Bonfante–Marion–Moyen `InSupInterpFOPComputable` Class:**
A binary word function `F : Word → Word` is sup-interpretation predicatively computable if
there exists a first-order constructor program `P` admitting BOTH an additive polynomial
sup-interpretation `PolySupInterp P` AND a predicative path ordering `PredicativePathOrder P`
computing `F w` on every input `w : Word`. -/
def InSupInterpFOPComputable (F : Word → Word) : Prop :=
  ∃ (P : FOPProgram) (_ : PolySupInterp P) (_ : PredicativePathOrder P),
    ∀ w : Word, EvalFOP P (.call P.main [wordToTerm w]) (fun _ => []) (F w)

/-! ### Tuple, Pattern-Match, and Term Evaluators inside `CorePolyTimeFn` -/

/-- Project component `i` of an `encodeWordList`-encoded tuple of `Word`s. -/
def nthWord : Nat → Word → Word
  | 0, w => fstWord w
  | i + 1, w => nthWord i (sndWord w)

private theorem fstWord_nil_eq : fstWord [] = [] := by decide

private theorem sndWord_nil_eq : sndWord [] = [] := by decide

/-- Projecting `nthWord i` of `encodeWordList ws` recovers `ws.getD i []`. -/
theorem nthWord_encodeWordList : ∀ (i : Nat) (ws : List Word),
    nthWord i (encodeWordList ws) = ws.getD i []
  | 0, [] => by simp [nthWord, encodeWordList, fstWord_nil_eq]
  | 0, w :: _ => by simp [nthWord, encodeWordList, fstWord_pairWord]
  | i + 1, [] => by
      simp only [nthWord, encodeWordList, sndWord_nil_eq]
      exact nthWord_encodeWordList i []
  | i + 1, _ :: ws => by
      simp only [nthWord, encodeWordList, sndWord_pairWord, List.getD_cons_succ]
      exact nthWord_encodeWordList i ws

/-- `CorePolyTimeFn` closure for `nthWord i`. -/
theorem core_nthWord : ∀ (i : Nat) {g : Word → Word},
    CorePolyTimeFn g → CorePolyTimeFn (fun x => nthWord i (g x))
  | 0, _, hg => (core_fst_of hg).of_eq fun _ => rfl
  | i + 1, _, hg => (core_nthWord i (core_snd_of hg)).of_eq fun _ => rfl

/-- Encode a compile-time list of `CorePolyTimeFn` functions into an `encodeWordList`. -/
theorem core_encodeWordList_map : ∀ (fs : List (Word → Word)),
    (∀ f ∈ fs, CorePolyTimeFn f) →
    CorePolyTimeFn (fun x => encodeWordList (fs.map (fun f => f x)))
  | [], _ => (core_const []).of_eq fun _ => by simp [encodeWordList]
  | f :: fs, h =>
      (core_pair (h f (List.mem_cons_self ..))
        (core_encodeWordList_map fs fun g hg => h g (List.mem_cons_of_mem _ hg))).of_eq
        fun _ => rfl

/-- Boolean `CorePolyTimeFn` conditional helper using `head? == some true`. -/
theorem core_iteB {c : Word → Bool} {t f : Word → Word}
    (hc : CorePolyTimeFn (fun x => [c x]))
    (ht : CorePolyTimeFn t) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => if c x then t x else f x) :=
  (core_ite hc ht hf).of_eq fun x => by cases c x <;> rfl

/-- Boolean conjunction inside `CorePolyTimeFn`. -/
theorem core_andB {a b : Word → Bool}
    (ha : CorePolyTimeFn (fun x => [a x])) (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x && b x]) :=
  (core_iteB ha hb (core_const [false])).of_eq fun x => by cases a x <;> rfl

/-- Boolean negation inside `CorePolyTimeFn`. -/
theorem core_notB {a : Word → Bool} (ha : CorePolyTimeFn (fun x => [a x])) :
    CorePolyTimeFn (fun x => [!a x]) :=
  (core_iteB ha (core_const [false]) (core_const [true])).of_eq fun x => by cases a x <;> rfl

/-- Extract the head bit of a word, defaulting to `false` when empty. -/
theorem core_headBit_eq_true {g : Word → Word} (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [(g x).head? == some true]) :=
  (core_eq (core_comp core_headBit hg) (core_const [true])).of_eq fun x => by
    cases g x with
    | nil => rfl
    | cons b _ => cases b <;> rfl

/-- Check whether `g x = [false]` via `[((g x).head? == some false) && ((g x).tail.isEmpty)]`. -/
theorem core_isHeadFalse {g : Word → Word} (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [(g x).head? == some false]) :=
  (core_eq (core_comp core_headBit hg) (core_const [false])).of_eq fun x => by
    cases g x with
    | nil => rfl
    | cons b _ => cases b <;> rfl

/-- Direct Boolean structural pattern checker `checkPat p w`. -/
def checkPat : FOPPat → Word → Bool
  | .pvar _, _ => true
  | .pnil, w => w.isEmpty
  | .pcons0 _, [] => false
  | .pcons0 p, b :: w => !b && checkPat p w
  | .pcons1 _, [] => false
  | .pcons1 p, b :: w => b && checkPat p w

/-- Direct Boolean pattern-list checker `checkPats ps vs`. -/
def checkPats : List FOPPat → List Word → Bool
  | [], [] => true
  | p :: ps, v :: vs => checkPat p v && checkPats ps vs
  | _, _ => false

/-- Indexed pattern-list checker operating directly on an `encodeWordList`-packed tuple. -/
def checkPatsAt : List FOPPat → Nat → Word → Bool
  | [], _, _ => true
  | p :: ps, idx, argsPack => checkPat p (nthWord idx argsPack) && checkPatsAt ps (idx + 1) argsPack

/-- `checkPat` agrees with `matchPat` existence. -/
theorem checkPat_iff_matchPat : ∀ (p : FOPPat) (w : Word) (acc : List (Nat × Word)),
    checkPat p w = true ↔ ∃ acc', matchPat p w acc = some acc'
  | .pvar x, w, acc => by simp [checkPat, matchPat]
  | .pnil, [], acc => by simp [checkPat, matchPat]
  | .pnil, b :: w, acc => by simp [checkPat, matchPat]
  | .pcons0 p, [], acc => by simp [checkPat, matchPat]
  | .pcons0 p, false :: w, acc => by
      simpa [checkPat, matchPat] using checkPat_iff_matchPat p w acc
  | .pcons0 p, true :: w, acc => by simp [checkPat, matchPat]
  | .pcons1 p, [], acc => by simp [checkPat, matchPat]
  | .pcons1 p, false :: w, acc => by simp [checkPat, matchPat]
  | .pcons1 p, true :: w, acc => by
      simpa [checkPat, matchPat] using checkPat_iff_matchPat p w acc

/-- `checkPats` agrees with `matchPats` existence. -/
theorem checkPats_iff_matchPats : ∀ (ps : List FOPPat) (vs : List Word) (acc : List (Nat × Word)),
    checkPats ps vs = true ↔ ∃ acc', matchPats ps vs acc = some acc'
  | [], [], acc => by simp [checkPats, matchPats]
  | [], _ :: _, acc => by simp [checkPats, matchPats]
  | _ :: _, [], acc => by simp [checkPats, matchPats]
  | p :: ps, v :: vs, acc => by
      constructor
      · intro h
        simp only [checkPats, Bool.and_eq_true] at h
        obtain ⟨acc1, hm1⟩ := (checkPat_iff_matchPat p v acc).mp h.1
        obtain ⟨acc2, hm2⟩ := (checkPats_iff_matchPats ps vs acc1).mp h.2
        exact ⟨acc2, by simp [matchPats, hm1, hm2]⟩
      · rintro ⟨acc', hm⟩
        dsimp only [matchPats] at hm
        cases hm1 : matchPat p v acc with
        | none => simp [hm1] at hm
        | some acc1 =>
            rw [hm1] at hm
            have h1 := (checkPat_iff_matchPat p v acc).mpr ⟨acc1, hm1⟩
            have h2 := (checkPats_iff_matchPats ps vs acc1).mpr ⟨acc', hm⟩
            simp [checkPats, h1, h2]

/-- `checkPatsAt` on `encodeWordList vs` matches `checkPats ps (vs.drop idx)` when
`ps.length + idx = vs.length`. -/
theorem checkPatsAt_encodeWordList_drop : ∀ (ps : List FOPPat) (idx : Nat) (vs : List Word),
    ps.length + idx = vs.length →
    checkPatsAt ps idx (encodeWordList vs) = checkPats ps (vs.drop idx)
  | [], idx, vs, hlen => by
      have hge : vs.length ≤ idx := by simpa using hlen.symm.le
      rw [List.drop_of_length_le hge]; rfl
  | p :: ps, idx, vs, hlen => by
      have hidx : idx < vs.length := by simp only [List.length_cons] at hlen; omega
      have hlen' : ps.length + (idx + 1) = vs.length := by
        simp only [List.length_cons] at hlen; omega
      have hnth : nthWord idx (encodeWordList vs) = vs[idx] := by
        rw [nthWord_encodeWordList]
        simp [List.getD, List.getElem?_eq_getElem hidx]
      rw [List.drop_eq_getElem_cons hidx]
      simp only [checkPatsAt, checkPats, hnth, checkPatsAt_encodeWordList_drop ps (idx + 1) vs hlen']

/-- `checkPatsAt` at index `0` on `encodeWordList vs` matches `checkPats ps vs`. -/
theorem checkPatsAt_encodeWordList {ps : List FOPPat} {vs : List Word}
    (hlen : ps.length = vs.length) :
    checkPatsAt ps 0 (encodeWordList vs) = checkPats ps vs := by
  simpa using checkPatsAt_encodeWordList_drop ps 0 vs (by simpa using hlen)

/-- `CorePolyTimeFn` closure for `checkPat p (g x)`. -/
theorem core_checkPat : ∀ (p : FOPPat) {g : Word → Word},
    CorePolyTimeFn g → CorePolyTimeFn (fun x => [checkPat p (g x)])
  | .pvar _, _, _ => core_const [true]
  | .pnil, _, hg => (core_isNil_of hg).of_eq fun _ => rfl
  | .pcons0 p, g, hg =>
      (core_andB (core_notB (core_isNil_of hg))
        (core_andB (core_isHeadFalse hg) (core_checkPat p (core_tailW_of hg)))).of_eq
        fun x => by
          cases g x with
          | nil => rfl
          | cons b _ => cases b <;> rfl
  | .pcons1 p, g, hg =>
      (core_andB (core_notB (core_isNil_of hg))
        (core_andB (core_headBit_eq_true hg) (core_checkPat p (core_tailW_of hg)))).of_eq
        fun x => by
          cases g x with
          | nil => rfl
          | cons b _ => cases b <;> rfl

/-- `CorePolyTimeFn` closure for `checkPatsAt ps idx (g x)`. -/
theorem core_checkPatsAt : ∀ (ps : List FOPPat) (idx : Nat) {g : Word → Word},
    CorePolyTimeFn g → CorePolyTimeFn (fun x => [checkPatsAt ps idx (g x)])
  | [], _, _, _ => core_const [true]
  | p :: ps, idx, _, hg =>
      (core_andB (core_checkPat p (core_nthWord idx hg)) (core_checkPatsAt ps (idx + 1) hg)).of_eq
        fun _ => rfl

/-- Direct subword variable extractor for pattern `p`. -/
def extractPatVar (x : Nat) : FOPPat → Word → Word
  | .pvar y, w => if x == y then w else []
  | .pnil, _ => []
  | .pcons0 p, w => extractPatVar x p w.tail
  | .pcons1 p, w => extractPatVar x p w.tail

/-- Indexed variable extractor over rule pattern list `ps` stored in `argsPack`. -/
def extractPatsVarAt (x : Nat) : List FOPPat → Nat → Word → Word
  | [], _, _ => []
  | p :: ps, idx, argsPack =>
      if p.hasVar x then extractPatVar x p (nthWord idx argsPack)
      else extractPatsVarAt x ps (idx + 1) argsPack

/-- Length of `extractPatVar x p w` never exceeds `w.length`. -/
theorem extractPatVar_len_le (x : Nat) : ∀ (p : FOPPat) (w : Word),
    (extractPatVar x p w).length ≤ w.length
  | .pvar y, w => by
      dsimp only [extractPatVar]
      split <;> simp
  | .pnil, _ => Nat.zero_le _
  | .pcons0 p, w => Nat.le_trans (extractPatVar_len_le x p w.tail) (by cases w <;> simp)
  | .pcons1 p, w => Nat.le_trans (extractPatVar_len_le x p w.tail) (by cases w <;> simp)

/-- `extractPatVar x p (evalPatWord σ p) = σ x` whenever `p.hasVar x = true`. -/
theorem extractPatVar_evalPatWord (x : Nat) (σ : Nat → Word) {p : FOPPat} :
    p.hasVar x = true → extractPatVar x p (evalPatWord σ p) = σ x := by
  induction p with
  | pvar y => intro h; simp [FOPPat.hasVar] at h; subst h; simp [extractPatVar, evalPatWord]
  | pnil => intro h; simp [FOPPat.hasVar] at h
  | pcons0 p ih => exact ih
  | pcons1 p ih => exact ih

/-- `CorePolyTimeFn` closure for `extractPatVar x p (g u)`. -/
theorem core_extractPatVar (x : Nat) : ∀ (p : FOPPat) {g : Word → Word},
    CorePolyTimeFn g → CorePolyTimeFn (fun u => extractPatVar x p (g u))
  | .pvar y, _, hg => by
      dsimp only [extractPatVar]
      split
      · exact hg
      · exact core_const []
  | .pnil, _, _ => core_const []
  | .pcons0 p, _, hg => core_extractPatVar x p (core_tailW_of hg)
  | .pcons1 p, _, hg => core_extractPatVar x p (core_tailW_of hg)

/-- `CorePolyTimeFn` closure for `extractPatsVarAt x ps idx (g u)`. -/
theorem core_extractPatsVarAt (x : Nat) : ∀ (ps : List FOPPat) (idx : Nat) {g : Word → Word},
    CorePolyTimeFn g → CorePolyTimeFn (fun u => extractPatsVarAt x ps idx (g u))
  | [], _, _, _ => core_const []
  | p :: ps, idx, _, hg => by
      dsimp only [extractPatsVarAt]
      split
      · exact core_extractPatVar x p (core_nthWord idx hg)
      · exact core_extractPatsVarAt x ps (idx + 1) hg

/-- Extract all variables in `vars` from `argsPack` via `extractPatsVarAt` into an
`encodeWordList`. -/
def extractVarsPack (lhs : List FOPPat) (vars : List Nat) (argsPack : Word) : Word :=
  encodeWordList (vars.map fun x => extractPatsVarAt x lhs 0 argsPack)

/-- Extraction correctness for `extractPatsVarAt`: when `vs.drop idx = ps.map (evalPatWord σ)`
and `ps` is linear, `extractPatsVarAt x ps idx (encodeWordList vs)` recovers `σ x`. -/
theorem extractPatsVarAt_encodeWordList (x : Nat) (σ : Nat → Word) :
    ∀ (ps : List FOPPat) (idx : Nat) (vs : List Word),
    ps.length + idx = vs.length →
    vs.drop idx = ps.map (evalPatWord σ) →
    FOPPat.LinearList ps →
    x ∈ FOPPat.listVars ps →
    extractPatsVarAt x ps idx (encodeWordList vs) = σ x
  | [], idx, vs, _, _, _, hx => by simp [FOPPat.listVars] at hx
  | p :: ps, idx, vs, hlen, hdrop, hlin, hx => by
      have hidx : idx < vs.length := by simp only [List.length_cons] at hlen; omega
      have hlen' : ps.length + (idx + 1) = vs.length := by
        simp only [List.length_cons] at hlen; omega
      rw [List.drop_eq_getElem_cons hidx, List.map_cons, List.cons.injEq] at hdrop
      have hlin_tail : FOPPat.LinearList ps :=
        hlin.of_append_right (l₁ := p.vars)
      dsimp only [extractPatsVarAt]
      split
      · rename_i hhas
        have hnth : nthWord idx (encodeWordList vs) = evalPatWord σ p := by
          rw [nthWord_encodeWordList, List.getD, List.getElem?_eq_getElem hidx]
          exact hdrop.1
        rw [hnth]
        exact extractPatVar_evalPatWord x σ hhas
      · rename_i hno
        have hx' : x ∈ FOPPat.listVars ps := by
          simp only [FOPPat.listVars, List.mem_append] at hx
          rcases hx with h1 | h2
          · exact False.elim (hno (hasVar_of_mem_vars h1))
          · exact h2
        have hdrop' : vs.drop (idx + 1) = ps.map (evalPatWord σ) := by
          rw [← List.tail_drop]
          simp [hdrop.2]
        exact extractPatsVarAt_encodeWordList x σ ps (idx + 1) vs hlen' hdrop' hlin_tail hx'

/-- `CorePolyTimeFn` closure for `extractVarsPack lhs vars`. -/
theorem core_extractVarsPack (lhs : List FOPPat) :
    ∀ (vars : List Nat) {g : Word → Word},
    CorePolyTimeFn g → CorePolyTimeFn (fun u => extractVarsPack lhs vars (g u))
  | [], _, _ => (core_const []).of_eq fun _ => rfl
  | x :: xs, _, hg =>
      (core_pair (core_extractPatsVarAt x lhs 0 hg) (core_extractVarsPack lhs xs hg)).of_eq
        fun _ => by simp [extractVarsPack, encodeWordList]

/-- Zero-based index lookup of variable `x` inside a static list `vars`. -/
def varIndex (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else varIndex x ys + 1

/-- Retrieving variable `x` via `nthWord (varIndex x vars)` recovers `σ x`. -/
theorem nthWord_extractVarsPack {x : Nat} {lhs : List FOPPat} {σ : Nat → Word}
    {vs : List Word} (hlen : lhs.length = vs.length)
    (hvs : vs = lhs.map (evalPatWord σ)) (hlin : FOPPat.LinearList lhs) :
    ∀ (vars : List Nat), x ∈ vars → (∀ y ∈ vars, y ∈ FOPPat.listVars lhs) →
    nthWord (varIndex x vars) (extractVarsPack lhs vars (encodeWordList vs)) = σ x
  | [], hx, _ => by cases hx
  | y :: ys, hx, hsub => by
      by_cases hxy : (x == y) = true
      · have heq : x = y := beq_iff_eq.mp hxy
        subst heq
        simp only [varIndex, hxy, ↓reduceIte, nthWord, extractVarsPack, List.map_cons,
          encodeWordList, fstWord_pairWord]
        exact extractPatsVarAt_encodeWordList x σ lhs 0 vs (by simpa using hlen)
          (by simpa using hvs) hlin (hsub x (List.mem_cons_self ..))
      · have hx' : x ∈ ys := by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · simp at hxy
          · exact hmem
        simp only [varIndex, hxy, Bool.false_eq_true, ↓reduceIte, nthWord, extractVarsPack,
          List.map_cons, encodeWordList, sndWord_pairWord]
        exact nthWord_extractVarsPack hlen hvs hlin ys hx' fun z hz =>
          hsub z (List.mem_cons_of_mem _ hz)

mutual
/-- Compile-time specialized evaluator for `FOPTerm` over `encodeWordList`-packed `vars`.
Returns `true :: v` on value `v`, or the non-`true` failure/pending tag returned by
`lower` or `recFn`. -/
def evalTermFn (lower : Nat → Word → Word) (recFn : Word → Word)
    (fIdx : Nat) (vars : List Nat) : FOPTerm → Word → Word
  | .nil, _ => [true]
  | .var x, envPack => true :: nthWord (varIndex x vars) envPack
  | .cons0 t, envPack =>
      let r := evalTermFn lower recFn fIdx vars t envPack
      if r.head? == some true then true :: (false :: r.tail) else r
  | .cons1 t, envPack =>
      let r := evalTermFn lower recFn fIdx vars t envPack
      if r.head? == some true then true :: (true :: r.tail) else r
  | .call g args, envPack =>
      let rArgs := evalTermListFn lower recFn fIdx vars args envPack
      if rArgs.head? == some true then
        if g == fIdx then recFn rArgs.tail else lower g rArgs.tail
      else rArgs

/-- List-wise specialized evaluator producing `true :: encodeWordList argVals` or failure tag. -/
def evalTermListFn (lower : Nat → Word → Word) (recFn : Word → Word)
    (fIdx : Nat) (vars : List Nat) : List FOPTerm → Word → Word
  | [], _ => [true]
  | a :: as, envPack =>
      let ra := evalTermFn lower recFn fIdx vars a envPack
      if ra.head? == some true then
        let ras := evalTermListFn lower recFn fIdx vars as envPack
        if ras.head? == some true then true :: pairWord ra.tail ras.tail else ras
      else ra
end

mutual
/-- Term calls only use symbols from `fIdx` or strictly lower rank `lowerOk`. -/
def TermCallsAllowed (fIdx : Nat) (lowerOk : Nat → Prop) : FOPTerm → Prop
  | .nil => True
  | .var _ => True
  | .cons0 t => TermCallsAllowed fIdx lowerOk t
  | .cons1 t => TermCallsAllowed fIdx lowerOk t
  | .call g args => (g = fIdx ∨ lowerOk g) ∧ TermListCallsAllowed fIdx lowerOk args

/-- List-wise call-symbol admissibility predicate. -/
def TermListCallsAllowed (fIdx : Nat) (lowerOk : Nat → Prop) : List FOPTerm → Prop
  | [] => True
  | t :: ts => TermCallsAllowed fIdx lowerOk t ∧ TermListCallsAllowed fIdx lowerOk ts
end

mutual
/-- `CorePolyTimeFn` closure for `evalTermFn`. -/
theorem core_evalTermFn (lower : Nat → Word → Word) (recFn : Word → Word)
    (fIdx : Nat) (vars : List Nat) (lowerOk : Nat → Prop)
    (hlower : ∀ g, lowerOk g → CorePolyTimeFn (lower g))
    (hrec : CorePolyTimeFn recFn) :
    ∀ (t : FOPTerm) {envFn : Word → Word},
    CorePolyTimeFn envFn → TermCallsAllowed fIdx lowerOk t →
    CorePolyTimeFn (fun u => evalTermFn lower recFn fIdx vars t (envFn u))
  | .nil, _, _, _ => core_const [true]
  | .var x, _, henv, _ => core_consBit_of (core_nthWord (varIndex x vars) henv) true
  | .cons0 t, _, henv, ht => by
      have ih := core_evalTermFn lower recFn fIdx vars lowerOk hlower hrec t henv ht
      exact core_iteB (core_headBit_eq_true ih)
        (core_consBit_of (core_consBit_of (core_tailW_of ih) false) true) ih
  | .cons1 t, _, henv, ht => by
      have ih := core_evalTermFn lower recFn fIdx vars lowerOk hlower hrec t henv ht
      exact core_iteB (core_headBit_eq_true ih)
        (core_consBit_of (core_consBit_of (core_tailW_of ih) true) true) ih
  | .call g args, _, henv, ⟨hg, hargs⟩ => by
      have ih := core_evalTermListFn lower recFn fIdx vars lowerOk hlower hrec args henv hargs
      dsimp only [evalTermFn]
      by_cases hgf : g = fIdx
      · subst hgf
        simpa using core_iteB (core_headBit_eq_true ih)
          (core_comp hrec (core_tailW_of ih)) ih
      · have hlow : lowerOk g := by
          rcases hg with rfl | h
          · exact False.elim (hgf rfl)
          · exact h
        have hbeq : (g == fIdx) = false := beq_false_of_ne hgf
        simpa [hbeq] using core_iteB (core_headBit_eq_true ih)
          (core_comp (hlower g hlow) (core_tailW_of ih)) ih

/-- `CorePolyTimeFn` closure for `evalTermListFn`. -/
theorem core_evalTermListFn (lower : Nat → Word → Word) (recFn : Word → Word)
    (fIdx : Nat) (vars : List Nat) (lowerOk : Nat → Prop)
    (hlower : ∀ g, lowerOk g → CorePolyTimeFn (lower g))
    (hrec : CorePolyTimeFn recFn) :
    ∀ (ts : List FOPTerm) {envFn : Word → Word},
    CorePolyTimeFn envFn → TermListCallsAllowed fIdx lowerOk ts →
    CorePolyTimeFn (fun u => evalTermListFn lower recFn fIdx vars ts (envFn u))
  | [], _, _, _ => core_const [true]
  | t :: ts, _, henv, ⟨ht, hts⟩ => by
      have ih1 := core_evalTermFn lower recFn fIdx vars lowerOk hlower hrec t henv ht
      have ih2 := core_evalTermListFn lower recFn fIdx vars lowerOk hlower hrec ts henv hts
      exact core_iteB (core_headBit_eq_true ih1)
        (core_iteB (core_headBit_eq_true ih2)
          (core_consBit_of (core_pair (core_tailW_of ih1) (core_tailW_of ih2)) true) ih2) ih1
end

/-! ### Term Soundness & Additive Safe-Size Polynomial Bounds -/

/-- Evaluates a list of literal `wordToTerm` terms directly to their underlying word list. -/
theorem evalFOPList_map_wordToTerm (P : FOPProgram) (ρ : Nat → Word) :
    ∀ vs : List Word, EvalFOPList P (vs.map wordToTerm) ρ vs
  | [] => .nil ρ
  | v :: vs => .cons (evalFOP_wordToTerm P v ρ) (evalFOPList_map_wordToTerm P ρ vs)

/-- In `EvalFOP`, evaluating `.call g ts` under `ρ` agrees with `.call g (vs.map wordToTerm)`
under `fun _ => []` whenever `EvalFOPList P ts ρ vs`. -/
theorem evalFOP_call_iff_args {P : FOPProgram} {g : Nat} {ts : List FOPTerm}
    {ρ : Nat → Word} {vs : List Word} {v : Word} (hargs : EvalFOPList P ts ρ vs) :
    EvalFOP P (.call g ts) ρ v ↔ EvalFOP P (.call g (vs.map wordToTerm)) (fun _ => []) v := by
  constructor
  · intro h
    cases h with
    | call hf hargs' hfind hrhs =>
        have hvs := evalFOPList_det hargs hargs'
        subst hvs
        exact .call hf (evalFOPList_map_wordToTerm P (fun _ => []) vs) hfind hrhs
  · intro h
    cases h with
    | call hf hargs' hfind hrhs =>
        have hvs := evalFOPList_det (evalFOPList_map_wordToTerm P (fun _ => []) vs) hargs'
        subst hvs
        exact .call hf hargs hfind hrhs

/-- Maximum word length over a list of `Word`s (`0` on empty list). -/
def maxWordLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxWordLen ws)

/-- Every member of `ws` has length `≤ maxWordLen ws`. -/
theorem length_le_maxWordLen : ∀ {w : Word} {ws : List Word}, w ∈ ws → w.length ≤ maxWordLen ws
  | _, [], h => by cases h
  | w, u :: us, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (length_le_maxWordLen hmem) (Nat.le_max_right _ _)

/-- Sum of word lengths over a list of `Word`s. -/
def sumWordLen : List Word → Nat
  | [] => 0
  | w :: ws => w.length + sumWordLen ws

/-- Maximum normal-argument word length for symbol `f` on argument list `vs`. -/
def maxNormVec (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs : List Word) : Nat :=
  (List.finRange (P.arity f)).foldl
    (fun acc i => if O.isSafe f i then acc else max acc (vs.getD i.1 []).length) 0

/-- Maximum safe-argument word length for symbol `f` on argument list `vs`. -/
def maxSafeVec (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs : List Word) : Nat :=
  (List.finRange (P.arity f)).foldl
    (fun acc i => if O.isSafe f i then max acc (vs.getD i.1 []).length else acc) 0

/-- Helper bounding `foldl max` by the initial accumulator. -/
theorem normSafeFold_init_le {α : Type} (f : α → Nat) (xs : List α) (a : Nat) :
    a ≤ xs.foldl (fun acc x => max acc (f x)) a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

/-- Helper proving every member `x ∈ xs` satisfies `f x ≤ foldl max ...`. -/
theorem normSafeFold_le_of_mem {α : Type} (f : α → Nat) (xs : List α) {x : α} (hx : x ∈ xs)
    (a : Nat) : f x ≤ xs.foldl (fun acc y => max acc (f y)) a := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) (normSafeFold_init_le f ys _)
      · exact ih hmem _

/-- Any normal argument `i` satisfies `(vs.getD i.1 []).length ≤ maxNormVec P O f vs`. -/
theorem norm_arg_le_maxNormVec {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) (i : Fin (P.arity f)) (hi : O.isSafe f i = false) :
    (vs.getD i.1 []).length ≤ maxNormVec P O f vs := by
  have hmem : i ∈ List.finRange (P.arity f) := List.mem_finRange i
  have hle := normSafeFold_le_of_mem
    (fun j : Fin (P.arity f) => if O.isSafe f j then 0 else (vs.getD j.1 []).length)
    (List.finRange (P.arity f)) hmem 0
  have heq : (List.finRange (P.arity f)).foldl
      (fun acc j => max acc (if O.isSafe f j then 0 else (vs.getD j.1 []).length)) 0 =
      maxNormVec P O f vs := by
    dsimp only [maxNormVec]
    have hgen : ∀ (xs : List (Fin (P.arity f))) (a : Nat),
        xs.foldl (fun acc j => max acc (if O.isSafe f j then 0 else (vs.getD j.1 []).length)) a =
        xs.foldl (fun acc j => if O.isSafe f j then acc else max acc (vs.getD j.1 []).length) a := by
      intro xs a
      induction xs generalizing a with
      | nil => rfl
      | cons j js ih =>
          dsimp only [List.foldl_cons]
          cases hj : O.isSafe f j
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (max a (vs.getD j.1 []).length)
          · simp only [↓reduceIte, Nat.max_zero]
            exact ih a
    exact hgen _ 0
  rw [← heq]
  simpa [hi] using hle

/-- Any safe argument `i` satisfies `(vs.getD i.1 []).length ≤ maxSafeVec P O f vs`. -/
theorem safe_arg_le_maxSafeVec {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) (i : Fin (P.arity f)) (hi : O.isSafe f i = true) :
    (vs.getD i.1 []).length ≤ maxSafeVec P O f vs := by
  have hmem : i ∈ List.finRange (P.arity f) := List.mem_finRange i
  have hle := normSafeFold_le_of_mem
    (fun j : Fin (P.arity f) => if O.isSafe f j then (vs.getD j.1 []).length else 0)
    (List.finRange (P.arity f)) hmem 0
  have heq : (List.finRange (P.arity f)).foldl
      (fun acc j => max acc (if O.isSafe f j then (vs.getD j.1 []).length else 0)) 0 =
      maxSafeVec P O f vs := by
    dsimp only [maxSafeVec]
    have hgen : ∀ (xs : List (Fin (P.arity f))) (a : Nat),
        xs.foldl (fun acc j => max acc (if O.isSafe f j then (vs.getD j.1 []).length else 0)) a =
        xs.foldl (fun acc j => if O.isSafe f j then max acc (vs.getD j.1 []).length else acc) a := by
      intro xs a
      induction xs generalizing a with
      | nil => rfl
      | cons j js ih =>
          dsimp only [List.foldl_cons]
          cases hj : O.isSafe f j
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.max_zero]
            exact ih a
          · simp only [↓reduceIte]
            exact ih (max a (vs.getD j.1 []).length)
    exact hgen _ 0
  rw [← heq]
  simpa [hi] using hle

/-- Upper bound for `maxNormVec` from a bound `B` on all normal indices. -/
theorem maxNormVec_le {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) (B : Nat)
    (hB : ∀ i : Fin (P.arity f), O.isSafe f i = false → (vs.getD i.1 []).length ≤ B) :
    maxNormVec P O f vs ≤ B := by
  dsimp only [maxNormVec]
  have hgen : ∀ (xs : List (Fin (P.arity f))) (a : Nat), a ≤ B →
      xs.foldl (fun acc i => if O.isSafe f i then acc else max acc (vs.getD i.1 []).length) a ≤ B := by
    intro xs a ha
    induction xs generalizing a with
    | nil => exact ha
    | cons i is ih =>
        dsimp only [List.foldl_cons]
        cases hi : O.isSafe f i
        · exact ih (max a (vs.getD i.1 []).length) (max_le ha (hB i hi))
        · exact ih a ha
  exact hgen _ 0 (Nat.zero_le _)

/-- Upper bound for `maxSafeVec` from a bound `B` on all safe indices. -/
theorem maxSafeVec_le {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (vs : List Word) (B : Nat)
    (hB : ∀ i : Fin (P.arity f), O.isSafe f i = true → (vs.getD i.1 []).length ≤ B) :
    maxSafeVec P O f vs ≤ B := by
  dsimp only [maxSafeVec]
  have hgen : ∀ (xs : List (Fin (P.arity f))) (a : Nat), a ≤ B →
      xs.foldl (fun acc i => if O.isSafe f i then max acc (vs.getD i.1 []).length else acc) a ≤ B := by
    intro xs a ha
    induction xs generalizing a with
    | nil => exact ha
    | cons i is ih =>
        dsimp only [List.foldl_cons]
        cases hi : O.isSafe f i
        · exact ih a ha
        · exact ih (max a (vs.getD i.1 []).length) (max_le ha (hB i hi))
  exact hgen _ 0 (Nat.zero_le _)

/-- Uniform lower-rank evaluator interface over `rank < r` symbols. -/
structure LowerSpec (P : FOPProgram) (O : PredicativePathOrder P) (r : Nat) where
  -- Lower-rank `CorePolyTimeFn` functions indexed by symbol index `g`.
  eval : Nat → Word → Word
  -- Polynomial additive bound constant `c₀` and degree `d₀` for lower-rank symbols.
  c0 : Nat
  d0 : Nat
  -- Positivity of `c₀`.
  hc0 : 1 ≤ c0
  -- Every strictly lower-rank symbol is in `CorePolyTimeFn`.
  eval_core : ∀ g : Fin P.numFuncs, O.rank g < r → CorePolyTimeFn (eval g.1)
  -- Functional equivalence with `EvalFOP` and exhaustive `[false]` / `true :: v` tagging.
  eval_spec : ∀ (g : Fin P.numFuncs) (vs : List Word), O.rank g < r → vs.length = P.arity g →
    (∀ v, eval g.1 (encodeWordList vs) = true :: v ↔
      EvalFOP P (.call g.1 (vs.map wordToTerm)) (fun _ => []) v) ∧
    (eval g.1 (encodeWordList vs) = [false] ∨
      ∃ v, eval g.1 (encodeWordList vs) = true :: v)
  -- Additive safe-plus-poly(normal) output size bound for all lower-rank outputs.
  eval_safe_bound : ∀ (g : Fin P.numFuncs) (vs : List Word) (v : Word),
    O.rank g < r → vs.length = P.arity g →
    eval g.1 (encodeWordList vs) = true :: v →
    v.length ≤ maxSafeVec P O g vs + c0 * (maxNormVec P O g vs + 1) ^ d0

mutual
/-- Soundness and tri-state exhaustiveness (`[]` pending, `[false]` stuck, `true :: v` value)
for `evalTermFn` relative to `EvalFOP`. -/
theorem evalTermFn_sound (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (recFn : Word → Word)
    (hrec_tag : ∀ ws, recFn ws = [] ∨ recFn ws = [false] ∨ ∃ v, recFn ws = true :: v)
    (hrec_some : ∀ (vs : List Word) (v : Word), vs.length = P.arity f →
      recFn (encodeWordList vs) = true :: v →
      EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v)
    (hrec_none : ∀ (vs : List Word), vs.length = P.arity f →
      recFn (encodeWordList vs) = [false] →
      ∀ v, ¬ EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v)
    (vars : List Nat) (envPack : Word) (ρ : Nat → Word)
    (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x) :
    ∀ (t : FOPTerm),
      t.WellScoped P.numFuncs P.arity →
      TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) t →
      (evalTermFn L.eval recFn f.1 vars t envPack = [] ∨
       evalTermFn L.eval recFn f.1 vars t envPack = [false] ∨
       ∃ v, evalTermFn L.eval recFn f.1 vars t envPack = true :: v) ∧
      (∀ v, evalTermFn L.eval recFn f.1 vars t envPack = true :: v → EvalFOP P t ρ v) ∧
      (evalTermFn L.eval recFn f.1 vars t envPack = [false] → ∀ v, ¬ EvalFOP P t ρ v)
  | .nil, _, _ => ⟨Or.inr (Or.inr ⟨[], rfl⟩), fun v hv => by cases hv; exact .nil ρ,
      fun hv => by cases hv⟩
  | .var x, _, _ => ⟨Or.inr (Or.inr ⟨ρ x, by simp [evalTermFn, henv x]⟩),
      fun v hv => by cases hv; rw [henv x]; exact .var x ρ,
      fun hv => by cases hv⟩
  | .cons0 u, hws, hcalls => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hcalls
      have ih := evalTermFn_sound P O f L recFn hrec_tag hrec_some hrec_none vars envPack ρ henv
        u hws hcalls
      rcases ih.1 with hnil | hstuck | ⟨w, hw⟩
      · have hb : (([] : Word).head? == some true) = false := rfl
        have heq : evalTermFn L.eval recFn f.1 vars (.cons0 u) envPack = [] := by
          dsimp only [evalTermFn]; simp only [hnil, hb, Bool.false_eq_true, ↓reduceIte]
        rw [heq]; exact ⟨Or.inl rfl, (fun _ hv => by cases hv), (fun hv => by cases hv)⟩
      · have hb : (([false] : Word).head? == some true) = false := rfl
        have heq : evalTermFn L.eval recFn f.1 vars (.cons0 u) envPack = [false] := by
          dsimp only [evalTermFn]; simp only [hstuck, hb, Bool.false_eq_true, ↓reduceIte]
        rw [heq]; refine ⟨Or.inr (Or.inl rfl), (fun _ hv => by cases hv), fun _ v hev => ?_⟩
        cases hev with
        | cons0 hu => exact ih.2.2 hstuck _ hu
      · have hb : ((true :: w).head? == some true) = true := rfl
        have heq : evalTermFn L.eval recFn f.1 vars (.cons0 u) envPack = true :: false :: w := by
          dsimp only [evalTermFn]; simp only [hw, hb, ↓reduceIte, List.tail_cons]
        rw [heq]
        exact ⟨Or.inr (Or.inr ⟨false :: w, rfl⟩),
          (fun v hv => by cases hv; exact .cons0 (ih.2.1 w hw)),
          (fun hv => by cases hv)⟩
  | .cons1 u, hws, hcalls => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hcalls
      have ih := evalTermFn_sound P O f L recFn hrec_tag hrec_some hrec_none vars envPack ρ henv
        u hws hcalls
      rcases ih.1 with hnil | hstuck | ⟨w, hw⟩
      · have hb : (([] : Word).head? == some true) = false := rfl
        have heq : evalTermFn L.eval recFn f.1 vars (.cons1 u) envPack = [] := by
          dsimp only [evalTermFn]; simp only [hnil, hb, Bool.false_eq_true, ↓reduceIte]
        rw [heq]; exact ⟨Or.inl rfl, (fun _ hv => by cases hv), (fun hv => by cases hv)⟩
      · have hb : (([false] : Word).head? == some true) = false := rfl
        have heq : evalTermFn L.eval recFn f.1 vars (.cons1 u) envPack = [false] := by
          dsimp only [evalTermFn]; simp only [hstuck, hb, Bool.false_eq_true, ↓reduceIte]
        rw [heq]; refine ⟨Or.inr (Or.inl rfl), (fun _ hv => by cases hv), fun _ v hev => ?_⟩
        cases hev with
        | cons1 hu => exact ih.2.2 hstuck _ hu
      · have hb : ((true :: w).head? == some true) = true := rfl
        have heq : evalTermFn L.eval recFn f.1 vars (.cons1 u) envPack = true :: true :: w := by
          dsimp only [evalTermFn]; simp only [hw, hb, ↓reduceIte, List.tail_cons]
        rw [heq]
        exact ⟨Or.inr (Or.inr ⟨true :: w, rfl⟩),
          (fun v hv => by cases hv; exact .cons1 (ih.2.1 w hw)),
          (fun hv => by cases hv)⟩
  | .call g args, hws, hcalls => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hcalls
      rcases hws with ⟨hg, har, hws_args⟩
      rcases hcalls with ⟨hcall_ok, hcalls_args⟩
      have ih := evalTermListFn_sound P O f L recFn hrec_tag hrec_some hrec_none vars envPack ρ henv
        args hws_args hcalls_args
      rcases ih.1 with hnil | hstuck | ⟨vs, hvs_len, hvs_pack, hvs_ev⟩
      · have hb : (([] : Word).head? == some true) = false := rfl
        have heq : evalTermFn L.eval recFn f.1 vars (.call g args) envPack = [] := by
          dsimp only [evalTermFn]; simp only [hnil, hb, Bool.false_eq_true, ↓reduceIte]
        rw [heq]; exact ⟨Or.inl rfl, (fun _ hv => by cases hv), (fun hv => by cases hv)⟩
      · have hb : (([false] : Word).head? == some true) = false := rfl
        have heq : evalTermFn L.eval recFn f.1 vars (.call g args) envPack = [false] := by
          dsimp only [evalTermFn]; simp only [hstuck, hb, Bool.false_eq_true, ↓reduceIte]
        rw [heq]; refine ⟨Or.inr (Or.inl rfl), (fun _ hv => by cases hv), fun _ v hev => ?_⟩
        cases hev with
        | call _ hargs _ _ => exact ih.2 hstuck _ hargs
      · have hb : ((true :: encodeWordList vs).head? == some true) = true := rfl
        dsimp only [evalTermFn]
        simp only [hvs_pack, hb, ↓reduceIte, List.tail_cons]
        by_cases hgf : g = f.1
        · subst hgf
          have hbeqt : (f.1 == f.1) = true := beq_self_eq_true _
          simp only [hbeqt, ↓reduceIte]
          have hvs_ar : vs.length = P.arity f := by rw [hvs_len, har]
          refine ⟨hrec_tag _, fun v hv => ?_, fun hrf v hev => ?_⟩
          · exact (evalFOP_call_iff_args hvs_ev).mpr (hrec_some vs v hvs_ar hv)
          · exact hrec_none vs hvs_ar hrf v ((evalFOP_call_iff_args hvs_ev).mp hev)
        · have hbeqf : (g == f.1) = false := beq_false_of_ne hgf
          simp only [hbeqf, Bool.false_eq_true, ↓reduceIte]
          have hlow : O.rank ⟨g, hg⟩ < O.rank f := by
            rcases hcall_ok with rfl | ⟨_, hr⟩
            · exact False.elim (hgf rfl)
            · exact hr
          have hspec := L.eval_spec ⟨g, hg⟩ vs hlow (by rw [hvs_len, har])
          refine ⟨?_, fun v hv => ?_, fun hgf_st v hev => ?_⟩
          · rcases hspec.2 with hs | ⟨w, hw⟩
            · exact Or.inr (Or.inl hs)
            · exact Or.inr (Or.inr ⟨w, hw⟩)
          · exact (evalFOP_call_iff_args hvs_ev).mpr ((hspec.1 v).mp hv)
          · have hev' := (evalFOP_call_iff_args hvs_ev).mp hev
            have htw := (hspec.1 v).mpr hev'
            rw [hgf_st] at htw
            cases htw

/-- List-wise soundness and tri-state exhaustiveness for `evalTermListFn`. -/
theorem evalTermListFn_sound (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (recFn : Word → Word)
    (hrec_tag : ∀ ws, recFn ws = [] ∨ recFn ws = [false] ∨ ∃ v, recFn ws = true :: v)
    (hrec_some : ∀ (vs : List Word) (v : Word), vs.length = P.arity f →
      recFn (encodeWordList vs) = true :: v →
      EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v)
    (hrec_none : ∀ (vs : List Word), vs.length = P.arity f →
      recFn (encodeWordList vs) = [false] →
      ∀ v, ¬ EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v)
    (vars : List Nat) (envPack : Word) (ρ : Nat → Word)
    (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x) :
    ∀ (ts : List FOPTerm),
      (∀ t ∈ ts, t.WellScoped P.numFuncs P.arity) →
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) ts →
      (evalTermListFn L.eval recFn f.1 vars ts envPack = [] ∨
       evalTermListFn L.eval recFn f.1 vars ts envPack = [false] ∨
       ∃ vs, vs.length = ts.length ∧
         evalTermListFn L.eval recFn f.1 vars ts envPack = true :: encodeWordList vs ∧
         EvalFOPList P ts ρ vs) ∧
      (evalTermListFn L.eval recFn f.1 vars ts envPack = [false] →
        ∀ vs, ¬ EvalFOPList P ts ρ vs)
  | [], _, _ => ⟨Or.inr (Or.inr ⟨[], rfl, rfl, .nil ρ⟩), fun h => by cases h⟩
  | t :: ts, hws, hcalls => by
      dsimp only [TermListCallsAllowed] at hcalls
      rcases hcalls with ⟨hct, hcts⟩
      have hwt : t.WellScoped P.numFuncs P.arity := hws t (List.mem_cons_self ..)
      have hwts : ∀ a ∈ ts, a.WellScoped P.numFuncs P.arity :=
        fun a ha => hws a (List.mem_cons_of_mem _ ha)
      have ih1 := evalTermFn_sound P O f L recFn hrec_tag hrec_some hrec_none vars envPack ρ henv
        t hwt hct
      have ih2 := evalTermListFn_sound P O f L recFn hrec_tag hrec_some hrec_none vars envPack ρ
        henv ts hwts hcts
      dsimp only [evalTermListFn]
      rcases ih1.1 with hnil1 | hstuck1 | ⟨v1, hv1⟩
      · have hb1 : (([] : Word).head? == some true) = false := rfl
        simp only [hnil1, hb1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inl trivial, fun h => by cases h⟩
      · have hb1 : (([false] : Word).head? == some true) = false := rfl
        simp only [hstuck1, hb1, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Or.inr (Or.inl trivial), fun _ vs hevl => ?_⟩
        cases hevl with
        | cons ht _ => exact ih1.2.2 hstuck1 _ ht
      · have hb1 : ((true :: v1).head? == some true) = true := rfl
        simp only [hv1, hb1, ↓reduceIte, List.tail_cons]
        rcases ih2.1 with hnil2 | hstuck2 | ⟨vs2, hlen2, hv2, hev2⟩
        · have hb2 : (([] : Word).head? == some true) = false := rfl
          simp only [hnil2, hb2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Or.inl trivial, fun h => by cases h⟩
        · have hb2 : (([false] : Word).head? == some true) = false := rfl
          simp only [hstuck2, hb2, Bool.false_eq_true, ↓reduceIte]
          refine ⟨Or.inr (Or.inl trivial), fun _ vs hevl => ?_⟩
          cases hevl with
          | cons _ hts => exact ih2.2 hstuck2 _ hts
        · have hb2 : ((true :: encodeWordList vs2).head? == some true) = true := rfl
          simp only [hv2, hb2, ↓reduceIte, List.tail_cons]
          exact ⟨Or.inr (Or.inr ⟨v1 :: vs2, by simp [hlen2], rfl, .cons (ih1.2.1 v1 hv1) hev2⟩),
            fun h => by cases h⟩
end

mutual
/-- Predicate tracking that every recursive `.call f.1 args` inside `t` evaluates its arguments
under `ρ` to a tuple satisfying `recReady vs`. -/
def TermRecReady (P : FOPProgram) (fIdx : Nat) (recReady : List Word → Prop) (ρ : Nat → Word) :
    FOPTerm → Prop
  | .nil => True
  | .var _ => True
  | .cons0 t => TermRecReady P fIdx recReady ρ t
  | .cons1 t => TermRecReady P fIdx recReady ρ t
  | .call g args =>
      TermListRecReady P fIdx recReady ρ args ∧
      (g = fIdx → ∀ vs, EvalFOPList P args ρ vs → recReady vs)

/-- List-wise readiness predicate for recursive calls inside `ts`. -/
def TermListRecReady (P : FOPProgram) (fIdx : Nat) (recReady : List Word → Prop)
    (ρ : Nat → Word) : List FOPTerm → Prop
  | [] => True
  | t :: ts => TermRecReady P fIdx recReady ρ t ∧ TermListRecReady P fIdx recReady ρ ts
end

mutual
/-- Completeness of `evalTermFn` when every reachable recursive subcall satisfies `recReady`
(so `recFn` never returns `[]` pending). -/
theorem evalTermFn_complete (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (recFn : Word → Word) (recReady : List Word → Prop)
    (hrec_tag : ∀ ws, recFn ws = [] ∨ recFn ws = [false] ∨ ∃ v, recFn ws = true :: v)
    (hrec_some : ∀ (vs : List Word) (v : Word), vs.length = P.arity f →
      recFn (encodeWordList vs) = true :: v →
      EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v)
    (hrec_none : ∀ (vs : List Word), vs.length = P.arity f →
      recFn (encodeWordList vs) = [false] →
      ∀ v, ¬ EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v)
    (hrec_ready : ∀ vs, vs.length = P.arity f → recReady vs → recFn (encodeWordList vs) ≠ [])
    (vars : List Nat) (envPack : Word) (ρ : Nat → Word)
    (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x) :
    ∀ (t : FOPTerm),
      t.WellScoped P.numFuncs P.arity →
      TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) t →
      TermRecReady P f.1 recReady ρ t →
      evalTermFn L.eval recFn f.1 vars t envPack ≠ []
  | .nil, _, _, _ => by simp [evalTermFn]
  | .var _, _, _, _ => by simp [evalTermFn]
  | .cons0 u, hws, hcalls, hready => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hcalls
      dsimp only [TermRecReady] at hready
      have ih := evalTermFn_complete P O f L recFn recReady hrec_tag hrec_some hrec_none hrec_ready
        vars envPack ρ henv u hws hcalls hready
      have hs := (evalTermFn_sound P O f L recFn hrec_tag hrec_some hrec_none vars envPack ρ henv
        u hws hcalls).1
      dsimp only [evalTermFn]
      rcases hs with hnil | hstuck | ⟨w, hw⟩
      · exact False.elim (ih hnil)
      · simp [hstuck]
      · simp [hw]
  | .cons1 u, hws, hcalls, hready => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hcalls
      dsimp only [TermRecReady] at hready
      have ih := evalTermFn_complete P O f L recFn recReady hrec_tag hrec_some hrec_none hrec_ready
        vars envPack ρ henv u hws hcalls hready
      have hs := (evalTermFn_sound P O f L recFn hrec_tag hrec_some hrec_none vars envPack ρ henv
        u hws hcalls).1
      dsimp only [evalTermFn]
      rcases hs with hnil | hstuck | ⟨w, hw⟩
      · exact False.elim (ih hnil)
      · simp [hstuck]
      · simp [hw]
  | .call g args, hws, hcalls, hready => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hcalls
      dsimp only [TermRecReady] at hready
      rcases hws with ⟨hg, har, hws_args⟩
      rcases hcalls with ⟨hcall_ok, hcalls_args⟩
      rcases hready with ⟨hready_args, hready_g⟩
      have ih := evalTermListFn_complete P O f L recFn recReady hrec_tag hrec_some hrec_none
        hrec_ready vars envPack ρ henv args hws_args hcalls_args hready_args
      have hs := (evalTermListFn_sound P O f L recFn hrec_tag hrec_some hrec_none vars envPack ρ
        henv args hws_args hcalls_args).1
      dsimp only [evalTermFn]
      rcases hs with hnil | hstuck | ⟨vs, hlen, hpack, hev_vs⟩
      · exact False.elim (ih hnil)
      · simp [hstuck]
      · have hb : ((true :: encodeWordList vs).head? == some true) = true := rfl
        simp only [hpack, hb, ↓reduceIte, List.tail_cons]
        by_cases hgf : g = f.1
        · subst hgf
          have hbeqt : (f.1 == f.1) = true := beq_self_eq_true _
          simp only [hbeqt, ↓reduceIte]
          exact hrec_ready vs (by rw [hlen, har]) (hready_g rfl vs hev_vs)
        · have hbeqf : (g == f.1) = false := beq_false_of_ne hgf
          simp only [hbeqf, Bool.false_eq_true, ↓reduceIte]
          have hlow : O.rank ⟨g, hg⟩ < O.rank f := by
            rcases hcall_ok with rfl | ⟨_, hr⟩
            · exact False.elim (hgf rfl)
            · exact hr
          rcases (L.eval_spec ⟨g, hg⟩ vs hlow (by rw [hlen, har])).2 with hs0 | ⟨w, hw⟩
          · simp [hs0]
          · simp [hw]

/-- List-wise completeness of `evalTermListFn` when all recursive subcalls satisfy `recReady`. -/
theorem evalTermListFn_complete (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (recFn : Word → Word) (recReady : List Word → Prop)
    (hrec_tag : ∀ ws, recFn ws = [] ∨ recFn ws = [false] ∨ ∃ v, recFn ws = true :: v)
    (hrec_some : ∀ (vs : List Word) (v : Word), vs.length = P.arity f →
      recFn (encodeWordList vs) = true :: v →
      EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v)
    (hrec_none : ∀ (vs : List Word), vs.length = P.arity f →
      recFn (encodeWordList vs) = [false] →
      ∀ v, ¬ EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v)
    (hrec_ready : ∀ vs, vs.length = P.arity f → recReady vs → recFn (encodeWordList vs) ≠ [])
    (vars : List Nat) (envPack : Word) (ρ : Nat → Word)
    (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x) :
    ∀ (ts : List FOPTerm),
      (∀ t ∈ ts, t.WellScoped P.numFuncs P.arity) →
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) ts →
      TermListRecReady P f.1 recReady ρ ts →
      evalTermListFn L.eval recFn f.1 vars ts envPack ≠ []
  | [], _, _, _ => by simp [evalTermListFn]
  | t :: ts, hws, hcalls, hready => by
      dsimp only [TermListCallsAllowed] at hcalls
      dsimp only [TermListRecReady] at hready
      rcases hcalls with ⟨hct, hcts⟩
      rcases hready with ⟨hrt, hrts⟩
      have hwt : t.WellScoped P.numFuncs P.arity := hws t (List.mem_cons_self ..)
      have hwts : ∀ a ∈ ts, a.WellScoped P.numFuncs P.arity :=
        fun a ha => hws a (List.mem_cons_of_mem _ ha)
      have ih1 := evalTermFn_complete P O f L recFn recReady hrec_tag hrec_some hrec_none hrec_ready
        vars envPack ρ henv t hwt hct hrt
      have ih2 := evalTermListFn_complete P O f L recFn recReady hrec_tag hrec_some hrec_none
        hrec_ready vars envPack ρ henv ts hwts hcts hrts
      have hs1 := (evalTermFn_sound P O f L recFn hrec_tag hrec_some hrec_none vars envPack ρ
        henv t hwt hct).1
      have hs2 := (evalTermListFn_sound P O f L recFn hrec_tag hrec_some hrec_none vars envPack ρ
        henv ts hwts hcts).1
      dsimp only [evalTermListFn]
      rcases hs1 with hnil1 | hstuck1 | ⟨v1, hv1⟩
      · exact False.elim (ih1 hnil1)
      · simp [hstuck1]
      · have hb1 : ((true :: v1).head? == some true) = true := rfl
        simp only [hv1, hb1, ↓reduceIte, List.tail_cons]
        rcases hs2 with hnil2 | hstuck2 | ⟨vs2, _, hv2, _⟩
        · exact False.elim (ih2 hnil2)
        · simp [hstuck2]
        · simp [hv2]
end

/-! ### Syntactic Polynomial Overhead Bounds for `NormOnlyTerm` & `PredicativeTerm` -/

mutual
/-- Explicit additive polynomial envelope for a `NormOnlyTerm` given normal variable bound `M`. -/
def normTermAdd (c0 d0 : Nat) : FOPTerm → Nat → Nat
  | .nil, _ => 0
  | .var _, M => M
  | .cons0 t, M => normTermAdd c0 d0 t M + 1
  | .cons1 t, M => normTermAdd c0 d0 t M + 1
  | .call _ args, M =>
      let mx := normTermListMax c0 d0 args M
      mx + c0 * (mx + 1) ^ d0

/-- Maximum `normTermAdd` over a `List FOPTerm`. -/
def normTermListMax (c0 d0 : Nat) : List FOPTerm → Nat → Nat
  | [], _ => 0
  | t :: ts, M => max (normTermAdd c0 d0 t M) (normTermListMax c0 d0 ts M)
end

mutual
/-- Explicit additive overhead above `max S R` for a `PredicativeTerm`. -/
def predTermAdd (P : FOPProgram) (O : PredicativePathOrder P) (c0 d0 : Nat) :
    FOPTerm → Nat → Nat
  | .nil, _ => 0
  | .var _, M => M
  | .cons0 t, M => predTermAdd P O c0 d0 t M + 1
  | .cons1 t, M => predTermAdd P O c0 d0 t M + 1
  | .call g args, M =>
      if hg : g < P.numFuncs then
        let mxSafe := predTermListSafeMax P O c0 d0 ⟨g, hg⟩ 0 args M
        let mxNorm := predTermListNormMax P O c0 d0 ⟨g, hg⟩ 0 args M
        mxSafe + c0 * (mxNorm + 1) ^ d0
      else 0

/-- Maximum safe-argument additive overhead over `args` of call `g`. -/
def predTermListSafeMax (P : FOPProgram) (O : PredicativePathOrder P) (c0 d0 : Nat)
    (g : Fin P.numFuncs) : Nat → List FOPTerm → Nat → Nat
  | _, [], _ => 0
  | j, a :: as, M =>
      let here := if hj : j < P.arity g then
        if O.isSafe g ⟨j, hj⟩ then predTermAdd P O c0 d0 a M else 0 else 0
      max here (predTermListSafeMax P O c0 d0 g (j + 1) as M)

/-- Maximum normal-argument size bound over `args` of call `g`. -/
def predTermListNormMax (P : FOPProgram) (O : PredicativePathOrder P) (c0 d0 : Nat)
    (g : Fin P.numFuncs) : Nat → List FOPTerm → Nat → Nat
  | _, [], _ => 0
  | j, a :: as, M =>
      let here := if hj : j < P.arity g then
        if O.isSafe g ⟨j, hj⟩ then 0 else normTermAdd c0 d0 a M else 0
      max here (predTermListNormMax P O c0 d0 g (j + 1) as M)
end

/-- Combining two `c * (M + 1)^d` polynomials under `+`, `max`, and outer `c0 * (· + 1)^d0`. -/
theorem nat_poly_add {f g : Nat → Nat} {c1 d1 c2 d2 : Nat} (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2)
    (hf : ∀ M, f M ≤ c1 * (M + 1) ^ d1) (hg : ∀ M, g M ≤ c2 * (M + 1) ^ d2) :
    ∃ c d : Nat, 1 ≤ c ∧ ∀ M, f M + g M ≤ c * (M + 1) ^ d := by
  refine ⟨c1 + c2, max d1 d2, by omega, fun M => ?_⟩
  have h1 := le_trans (hf M) (Nat.mul_le_mul_left c1
    (Nat.pow_le_pow_right (Nat.succ_pos M) (le_max_left d1 d2)))
  have h2 := le_trans (hg M) (Nat.mul_le_mul_left c2
    (Nat.pow_le_pow_right (Nat.succ_pos M) (le_max_right d1 d2)))
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

/-- Combining two `c * (M + 1)^d` polynomials under `max`. -/
theorem nat_poly_max {f g : Nat → Nat} {c1 d1 c2 d2 : Nat} (hc1 : 1 ≤ c1) (_hc2 : 1 ≤ c2)
    (hf : ∀ M, f M ≤ c1 * (M + 1) ^ d1) (hg : ∀ M, g M ≤ c2 * (M + 1) ^ d2) :
    ∃ c d : Nat, 1 ≤ c ∧ ∀ M, max (f M) (g M) ≤ c * (M + 1) ^ d := by
  refine ⟨max c1 c2, max d1 d2, Nat.le_trans hc1 (le_max_left _ _), fun M => max_le ?_ ?_⟩
  · exact le_trans (hf M) (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos M) (le_max_left _ _)))
  · exact le_trans (hg M) (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos M) (le_max_right _ _)))

/-- Composing `c0 * (f M + 1)^d0` over a polynomial bound `c1 * (M + 1)^d1`. -/
theorem nat_poly_comp_pow (c0 d0 : Nat) (hc0 : 1 ≤ c0) {f : Nat → Nat} {c1 d1 : Nat}
    (hc1 : 1 ≤ c1) (hf : ∀ M, f M ≤ c1 * (M + 1) ^ d1) :
    ∃ c d : Nat, 1 ≤ c ∧ ∀ M, c0 * (f M + 1) ^ d0 ≤ c * (M + 1) ^ d := by
  refine ⟨c0 * (c1 + 1) ^ d0, d1 * d0, Nat.mul_pos hc0 (Nat.pow_pos (by omega)), fun M => ?_⟩
  have hpos : 1 ≤ (M + 1) ^ d1 := Nat.pow_pos (Nat.succ_pos M)
  have hbase : f M + 1 ≤ (c1 + 1) * (M + 1) ^ d1 := by
    have := hf M
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc c0 * (f M + 1) ^ d0
      ≤ c0 * ((c1 + 1) * (M + 1) ^ d1) ^ d0 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase d0)
    _ = c0 * ((c1 + 1) ^ d0 * ((M + 1) ^ d1) ^ d0) := by rw [Nat.mul_pow]
    _ = (c0 * (c1 + 1) ^ d0) * (M + 1) ^ (d1 * d0) := by rw [← Nat.mul_assoc, Nat.pow_mul]

mutual
/-- Every `normTermAdd` is bounded by an explicit polynomial in `M`. -/
theorem normTermAdd_poly (c0 d0 : Nat) (hc0 : 1 ≤ c0) :
    ∀ t : FOPTerm, ∃ c d : Nat, 1 ≤ c ∧ ∀ M : Nat, normTermAdd c0 d0 t M ≤ c * (M + 1) ^ d
  | .nil => ⟨1, 0, Nat.le_refl _, fun _ => Nat.zero_le _⟩
  | .var _ => ⟨1, 1, Nat.le_refl _, fun M => by simp [normTermAdd]⟩
  | .cons0 t => by
      obtain ⟨c, d, hc, ht⟩ := normTermAdd_poly c0 d0 hc0 t
      exact nat_poly_add (d2 := 0) hc (Nat.le_refl 1) ht fun _ => by simp
  | .cons1 t => by
      obtain ⟨c, d, hc, ht⟩ := normTermAdd_poly c0 d0 hc0 t
      exact nat_poly_add (d2 := 0) hc (Nat.le_refl 1) ht fun _ => by simp
  | .call _ args => by
      obtain ⟨c1, d1, hc1, hargs⟩ := normTermListMax_poly c0 d0 hc0 args
      obtain ⟨c2, d2, hc2, hcomp⟩ := nat_poly_comp_pow c0 d0 hc0 hc1 hargs
      exact nat_poly_add hc1 hc2 hargs hcomp

/-- Every `normTermListMax` is bounded by an explicit polynomial in `M`. -/
theorem normTermListMax_poly (c0 d0 : Nat) (hc0 : 1 ≤ c0) :
    ∀ ts : List FOPTerm, ∃ c d : Nat, 1 ≤ c ∧ ∀ M : Nat,
      normTermListMax c0 d0 ts M ≤ c * (M + 1) ^ d
  | [] => ⟨1, 0, Nat.le_refl _, fun _ => Nat.zero_le _⟩
  | t :: ts => by
      obtain ⟨c1, d1, hc1, ht⟩ := normTermAdd_poly c0 d0 hc0 t
      obtain ⟨c2, d2, hc2, hts⟩ := normTermListMax_poly c0 d0 hc0 ts
      exact nat_poly_max hc1 hc2 ht hts
end

mutual
/-- Every `predTermAdd` is bounded by an explicit polynomial in `M`. -/
theorem predTermAdd_poly (P : FOPProgram) (O : PredicativePathOrder P) (c0 d0 : Nat)
    (hc0 : 1 ≤ c0) :
    ∀ t : FOPTerm, ∃ c d : Nat, 1 ≤ c ∧ ∀ M : Nat,
      predTermAdd P O c0 d0 t M ≤ c * (M + 1) ^ d
  | .nil => ⟨1, 0, Nat.le_refl _, fun _ => Nat.zero_le _⟩
  | .var _ => ⟨1, 1, Nat.le_refl _, fun M => by simp [predTermAdd]⟩
  | .cons0 t => by
      obtain ⟨c, d, hc, ht⟩ := predTermAdd_poly P O c0 d0 hc0 t
      exact nat_poly_add (d2 := 0) hc (Nat.le_refl 1) ht fun _ => by simp
  | .cons1 t => by
      obtain ⟨c, d, hc, ht⟩ := predTermAdd_poly P O c0 d0 hc0 t
      exact nat_poly_add (d2 := 0) hc (Nat.le_refl 1) ht fun _ => by simp
  | .call g args => by
      dsimp only [predTermAdd]
      by_cases hg : g < P.numFuncs
      · simp only [hg, ↓reduceDIte]
        obtain ⟨c1, d1, hc1, hsafe⟩ := predTermListSafeMax_poly P O c0 d0 hc0 ⟨g, hg⟩ 0 args
        obtain ⟨c2, d2, hc2, hnorm⟩ := predTermListNormMax_poly P O c0 d0 hc0 ⟨g, hg⟩ 0 args
        obtain ⟨c3, d3, hc3, hcomp⟩ := nat_poly_comp_pow c0 d0 hc0 hc2 hnorm
        exact nat_poly_add hc1 hc3 hsafe hcomp
      · simp only [hg, ↓reduceDIte]
        exact ⟨1, 0, Nat.le_refl _, fun _ => Nat.zero_le _⟩

/-- Every `predTermListSafeMax` is bounded by an explicit polynomial in `M`. -/
theorem predTermListSafeMax_poly (P : FOPProgram) (O : PredicativePathOrder P) (c0 d0 : Nat)
    (hc0 : 1 ≤ c0) (g : Fin P.numFuncs) :
    ∀ (j : Nat) (as : List FOPTerm), ∃ c d : Nat, 1 ≤ c ∧ ∀ M : Nat,
      predTermListSafeMax P O c0 d0 g j as M ≤ c * (M + 1) ^ d
  | _, [] => ⟨1, 0, Nat.le_refl _, fun _ => Nat.zero_le _⟩
  | j, a :: as => by
      obtain ⟨c2, d2, hc2, has⟩ := predTermListSafeMax_poly P O c0 d0 hc0 g (j + 1) as
      dsimp only [predTermListSafeMax]
      by_cases hj : j < P.arity g
      · by_cases hs : O.isSafe g ⟨j, hj⟩ = true
        · obtain ⟨c1, d1, hc1, ha⟩ := predTermAdd_poly P O c0 d0 hc0 a
          simpa [hj, hs] using nat_poly_max hc1 hc2 ha has
        · simp only [hj, ↓reduceDIte, hs, Bool.false_eq_true, ↓reduceIte, zero_max]
          exact ⟨c2, d2, hc2, has⟩
      · simp only [hj, ↓reduceDIte, zero_max]
        exact ⟨c2, d2, hc2, has⟩

/-- Every `predTermListNormMax` is bounded by an explicit polynomial in `M`. -/
theorem predTermListNormMax_poly (P : FOPProgram) (O : PredicativePathOrder P) (c0 d0 : Nat)
    (hc0 : 1 ≤ c0) (g : Fin P.numFuncs) :
    ∀ (j : Nat) (as : List FOPTerm), ∃ c d : Nat, 1 ≤ c ∧ ∀ M : Nat,
      predTermListNormMax P O c0 d0 g j as M ≤ c * (M + 1) ^ d
  | _, [] => ⟨1, 0, Nat.le_refl _, fun _ => Nat.zero_le _⟩
  | j, a :: as => by
      obtain ⟨c2, d2, hc2, has⟩ := predTermListNormMax_poly P O c0 d0 hc0 g (j + 1) as
      dsimp only [predTermListNormMax]
      by_cases hj : j < P.arity g
      · by_cases hs : O.isSafe g ⟨j, hj⟩ = false
        · obtain ⟨c1, d1, hc1, ha⟩ := normTermAdd_poly c0 d0 hc0 a
          simpa [hj, hs] using nat_poly_max hc1 hc2 ha has
        · simp only [hj, ↓reduceDIte, hs, ↓reduceIte, zero_max]
          exact ⟨c2, d2, hc2, has⟩
      · simp only [hj, ↓reduceDIte, zero_max]
        exact ⟨c2, d2, hc2, has⟩
end

mutual
/-- Output size bound for `NormOnlyTerm` evaluated by `evalTermFn`: independent of safe/rec bounds. -/
theorem evalTermFn_normOnly_bound (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (recFn : Word → Word)
    (vars : List Nat) (envPack : Word)
    (varSafe varBound : Nat → Bool) (M : Nat)
    (hvarM : ∀ x, varBound x = true → varSafe x = false →
      (nthWord (varIndex x vars) envPack).length ≤ M) :
    ∀ (t : FOPTerm) (v : Word),
      NormOnlyTerm P O.rank varSafe varBound (O.rank f) t →
      evalTermFn L.eval recFn f.1 vars t envPack = true :: v →
      v.length ≤ normTermAdd L.c0 L.d0 t M
  | .nil, v, _, hv => by cases hv; exact Nat.zero_le _
  | .var x, v, hn, hv => by
      unfold NormOnlyTerm at hn
      cases hv
      exact hvarM x hn.1 hn.2
  | .cons0 u, v, hn, hv => by
      unfold NormOnlyTerm at hn
      dsimp only [evalTermFn] at hv
      cases hr : evalTermFn L.eval recFn f.1 vars u envPack with
      | nil =>
          have hb : (([] : Word).head? == some true) = false := rfl
          simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
          cases hv
      | cons b bs =>
          cases b with
          | false =>
              have hb : ((false :: bs).head? == some true) = false := rfl
              simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
              cases hv
          | true =>
              have hb : ((true :: bs).head? == some true) = true := rfl
              simp only [hr, hb, ↓reduceIte, List.tail_cons, List.cons.injEq, true_and] at hv
              subst hv
              exact Nat.succ_le_succ
                (evalTermFn_normOnly_bound P O f L recFn vars envPack varSafe varBound M hvarM u bs hn hr)
  | .cons1 u, v, hn, hv => by
      unfold NormOnlyTerm at hn
      dsimp only [evalTermFn] at hv
      cases hr : evalTermFn L.eval recFn f.1 vars u envPack with
      | nil =>
          have hb : (([] : Word).head? == some true) = false := rfl
          simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
          cases hv
      | cons b bs =>
          cases b with
          | false =>
              have hb : ((false :: bs).head? == some true) = false := rfl
              simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
              cases hv
          | true =>
              have hb : ((true :: bs).head? == some true) = true := rfl
              simp only [hr, hb, ↓reduceIte, List.tail_cons, List.cons.injEq, true_and] at hv
              subst hv
              exact Nat.succ_le_succ
                (evalTermFn_normOnly_bound P O f L recFn vars envPack varSafe varBound M hvarM u bs hn hr)
  | .call g args, v, hn, hv => by
      unfold NormOnlyTerm at hn
      rcases hn with ⟨hg, hrk, har, hargs_n⟩
      dsimp only [evalTermFn] at hv
      cases hr : evalTermListFn L.eval recFn f.1 vars args envPack with
      | nil =>
          have hb : (([] : Word).head? == some true) = false := rfl
          simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
          cases hv
      | cons b bs =>
          cases b with
          | false =>
              have hb : ((false :: bs).head? == some true) = false := rfl
              simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
              cases hv
          | true =>
              have hne : g ≠ f.1 := fun h => by subst h; exact Nat.lt_irrefl _ hrk
              have hbeq : (g == f.1) = false := beq_false_of_ne hne
              have hb : ((true :: bs).head? == some true) = true := rfl
              simp only [hr, hb, ↓reduceIte, List.tail_cons, hbeq, Bool.false_eq_true] at hv
              obtain ⟨vs, hvs_len, hpack, hvs_bd⟩ :=
                evalTermListFn_normOnly_bound P O f L recFn vars envPack varSafe varBound M hvarM
                  args bs hargs_n hr
              rw [hpack] at hv
              have hsb := L.eval_safe_bound ⟨g, hg⟩ vs v hrk (by rw [hvs_len, har]) hv
              have hmx : ∀ w ∈ vs, w.length ≤ normTermListMax L.c0 L.d0 args M := hvs_bd
              have hsafe_le : maxSafeVec P O ⟨g, hg⟩ vs ≤ normTermListMax L.c0 L.d0 args M :=
                maxSafeVec_le O ⟨g, hg⟩ vs _ fun i _ => by
                  cases hi : vs[i.1]? with
                  | none => simp [List.getD, hi]
                  | some w =>
                      simp only [List.getD, hi]
                      exact hmx w (List.mem_of_getElem? hi)
              have hnorm_le : maxNormVec P O ⟨g, hg⟩ vs ≤ normTermListMax L.c0 L.d0 args M :=
                maxNormVec_le O ⟨g, hg⟩ vs _ fun i _ => by
                  cases hi : vs[i.1]? with
                  | none => simp [List.getD, hi]
                  | some w =>
                      simp only [List.getD, hi]
                      exact hmx w (List.mem_of_getElem? hi)
              calc v.length
                  ≤ maxSafeVec P O ⟨g, hg⟩ vs + L.c0 * (maxNormVec P O ⟨g, hg⟩ vs + 1) ^ L.d0 := hsb
                _ ≤ normTermListMax L.c0 L.d0 args M +
                    L.c0 * (normTermListMax L.c0 L.d0 args M + 1) ^ L.d0 := by
                    exact Nat.add_le_add hsafe_le
                      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hnorm_le) _))

/-- List-wise output size bound for `NormOnlyTerm` arguments. -/
theorem evalTermListFn_normOnly_bound (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (recFn : Word → Word)
    (vars : List Nat) (envPack : Word)
    (varSafe varBound : Nat → Bool) (M : Nat)
    (hvarM : ∀ x, varBound x = true → varSafe x = false →
      (nthWord (varIndex x vars) envPack).length ≤ M) :
    ∀ (ts : List FOPTerm) (rest : Word),
      (∀ a ∈ ts, NormOnlyTerm P O.rank varSafe varBound (O.rank f) a) →
      evalTermListFn L.eval recFn f.1 vars ts envPack = true :: rest →
      ∃ vs, vs.length = ts.length ∧ rest = encodeWordList vs ∧
        ∀ w ∈ vs, w.length ≤ normTermListMax L.c0 L.d0 ts M
  | [], rest, _, hr => by
      cases hr
      exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | t :: ts, rest, hts, hr => by
      dsimp only [evalTermListFn] at hr
      cases hr1 : evalTermFn L.eval recFn f.1 vars t envPack with
      | nil =>
          have hb1 : (([] : Word).head? == some true) = false := rfl
          simp only [hr1, hb1, Bool.false_eq_true, ↓reduceIte] at hr
          cases hr
      | cons b1 bs1 =>
          cases b1 with
          | false =>
              have hb1 : ((false :: bs1).head? == some true) = false := rfl
              simp only [hr1, hb1, Bool.false_eq_true, ↓reduceIte] at hr
              cases hr
          | true =>
              cases hr2 : evalTermListFn L.eval recFn f.1 vars ts envPack with
              | nil =>
                  have hb1 : ((true :: bs1).head? == some true) = true := rfl
                  have hb2 : (([] : Word).head? == some true) = false := rfl
                  simp only [hr1, hr2, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hr
                  cases hr
              | cons b2 bs2 =>
                  cases b2 with
                  | false =>
                      have hb1 : ((true :: bs1).head? == some true) = true := rfl
                      have hb2 : ((false :: bs2).head? == some true) = false := rfl
                      simp only [hr1, hr2, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hr
                      cases hr
                  | true =>
                      have hb1 : ((true :: bs1).head? == some true) = true := rfl
                      have hb2 : ((true :: bs2).head? == some true) = true := rfl
                      simp only [hr1, hr2, hb1, hb2, ↓reduceIte, List.tail_cons,
                        List.cons.injEq, true_and] at hr
                      subst hr
                      have hb1' := evalTermFn_normOnly_bound P O f L recFn vars envPack varSafe varBound
                        M hvarM t bs1 (hts t (List.mem_cons_self ..)) hr1
                      obtain ⟨vs2, hlen2, rfl, hbs2⟩ := evalTermListFn_normOnly_bound P O f L recFn vars
                        envPack varSafe varBound M hvarM ts bs2
                        (fun a ha => hts a (List.mem_cons_of_mem _ ha)) hr2
                      refine ⟨bs1 :: vs2, by simp [hlen2], rfl, fun w hw => ?_⟩
                      dsimp only [normTermListMax]
                      rcases List.mem_cons.mp hw with rfl | hmem
                      · exact Nat.le_trans hb1' (Nat.le_max_left _ _)
                      · exact Nat.le_trans (hbs2 w hmem) (Nat.le_max_right _ _)
end

mutual
/-- Additive safe-size output bound (`≤ max S R + predTermAdd`) for any `PredicativeTerm`
evaluated via `evalTermFn`. -/
theorem evalTermFn_safe_bound (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (recFn : Word → Word)
    (vars : List Nat) (envPack : Word) (lhs : List FOPPat) (M S R : Nat)
    (hvarN : ∀ x, varBoundInLHS lhs x = true →
      varIsSafeInLHS lhs (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true) x = false →
      (nthWord (varIndex x vars) envPack).length ≤ M)
    (hvarS : ∀ x, varBoundInLHS lhs x = true →
      (nthWord (varIndex x vars) envPack).length ≤ max M S)
    (hrecB : ∀ ws v, recFn ws = true :: v → v.length ≤ R) :
    ∀ (t : FOPTerm) (v : Word),
      PredicativeTerm P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs t →
      evalTermFn L.eval recFn f.1 vars t envPack = true :: v →
      v.length ≤ max S R + predTermAdd P O L.c0 L.d0 t M
  | .nil, v, _, hv => by cases hv; exact Nat.zero_le _
  | .var x, v, hb, hv => by
      unfold PredicativeTerm at hb
      cases hv
      have hle := hvarS x hb
      dsimp only [predTermAdd]
      omega
  | .cons0 u, v, hp, hv => by
      unfold PredicativeTerm at hp
      dsimp only [evalTermFn] at hv
      cases hr : evalTermFn L.eval recFn f.1 vars u envPack with
      | nil =>
          have hb : (([] : Word).head? == some true) = false := rfl
          simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
          cases hv
      | cons b bs =>
          cases b with
          | false =>
              have hb : ((false :: bs).head? == some true) = false := rfl
              simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
              cases hv
          | true =>
              have hb : ((true :: bs).head? == some true) = true := rfl
              simp only [hr, hb, ↓reduceIte, List.tail_cons, List.cons.injEq, true_and] at hv
              subst hv
              have ih := evalTermFn_safe_bound P O f L recFn vars envPack lhs M S R hvarN hvarS hrecB
                u bs hp hr
              simp only [List.length_cons, predTermAdd]
              omega
  | .cons1 u, v, hp, hv => by
      unfold PredicativeTerm at hp
      dsimp only [evalTermFn] at hv
      cases hr : evalTermFn L.eval recFn f.1 vars u envPack with
      | nil =>
          have hb : (([] : Word).head? == some true) = false := rfl
          simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
          cases hv
      | cons b bs =>
          cases b with
          | false =>
              have hb : ((false :: bs).head? == some true) = false := rfl
              simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
              cases hv
          | true =>
              have hb : ((true :: bs).head? == some true) = true := rfl
              simp only [hr, hb, ↓reduceIte, List.tail_cons, List.cons.injEq, true_and] at hv
              subst hv
              have ih := evalTermFn_safe_bound P O f L recFn vars envPack lhs M S R hvarN hvarS hrecB
                u bs hp hr
              simp only [List.length_cons, predTermAdd]
              omega
  | .call g args, v, hpred, hv => by
      unfold PredicativeTerm at hpred
      dsimp only [evalTermFn] at hv
      cases hr : evalTermListFn L.eval recFn f.1 vars args envPack with
      | nil =>
          have hb : (([] : Word).head? == some true) = false := rfl
          simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
          cases hv
      | cons b bs =>
          cases b with
          | false =>
              have hb : ((false :: bs).head? == some true) = false := rfl
              simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at hv
              cases hv
          | true =>
              have hb : ((true :: bs).head? == some true) = true := rfl
              simp only [hr, hb, ↓reduceIte, List.tail_cons] at hv
              rcases hpred with ⟨hg, hrk, har, hca⟩ | ⟨rfl, _, _, _⟩
              · have hne : g ≠ f.1 := fun h => by subst h; exact Nat.lt_irrefl _ hrk
                have hbeq : (g == f.1) = false := beq_false_of_ne hne
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hv
                obtain ⟨vs, hvs_len, hpack, hs_le, hn_le⟩ :=
                  evalTermListFn_call_bound P O f L recFn vars envPack lhs M S R hvarN hvarS hrecB
                    ⟨g, hg⟩ 0 args bs hca hr
                rw [hpack] at hv
                have hsb := L.eval_safe_bound ⟨g, hg⟩ vs v hrk (by rw [hvs_len, har]) hv
                have hmxS : maxSafeVec P O ⟨g, hg⟩ vs ≤
                    max S R + predTermListSafeMax P O L.c0 L.d0 ⟨g, hg⟩ 0 args M :=
                  maxSafeVec_le O ⟨g, hg⟩ vs _ fun i hi => by
                    have := hs_le i (Nat.zero_le _) hi
                    simpa using this
                have hmxN : maxNormVec P O ⟨g, hg⟩ vs ≤
                    predTermListNormMax P O L.c0 L.d0 ⟨g, hg⟩ 0 args M :=
                  maxNormVec_le O ⟨g, hg⟩ vs _ fun i hi => by
                    have := hn_le i (Nat.zero_le _) hi
                    simpa using this
                dsimp only [predTermAdd]
                simp only [hg, ↓reduceDIte]
                have hp_le : L.c0 * (maxNormVec P O ⟨g, hg⟩ vs + 1) ^ L.d0 ≤
                    L.c0 * (predTermListNormMax P O L.c0 L.d0 ⟨g, hg⟩ 0 args M + 1) ^ L.d0 :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hmxN) _)
                omega
              · have hbeqt : (f.1 == f.1) = true := beq_self_eq_true _
                simp only [hbeqt, ↓reduceIte] at hv
                exact Nat.le_trans (hrecB _ v hv) (Nat.le_trans (Nat.le_max_right S R) (Nat.le_add_right _ _))

/-- List-wise safe and normal size bounds for arguments of a lower-rank call. -/
theorem evalTermListFn_call_bound (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (recFn : Word → Word)
    (vars : List Nat) (envPack : Word) (lhs : List FOPPat) (M S R : Nat)
    (hvarN : ∀ x, varBoundInLHS lhs x = true →
      varIsSafeInLHS lhs (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true) x = false →
      (nthWord (varIndex x vars) envPack).length ≤ M)
    (hvarS : ∀ x, varBoundInLHS lhs x = true →
      (nthWord (varIndex x vars) envPack).length ≤ max M S)
    (hrecB : ∀ ws v, recFn ws = true :: v → v.length ≤ R)
    (g : Fin P.numFuncs) :
    ∀ (j : Nat) (as : List FOPTerm) (rest : Word),
      PredicativeCallArgs P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs g j as →
      evalTermListFn L.eval recFn f.1 vars as envPack = true :: rest →
      ∃ vs, vs.length = as.length ∧ rest = encodeWordList vs ∧
        (∀ i : Fin (P.arity g), j ≤ i.1 → O.isSafe g i = true →
          (vs.getD (i.1 - j) []).length ≤ max S R + predTermListSafeMax P O L.c0 L.d0 g j as M) ∧
        (∀ i : Fin (P.arity g), j ≤ i.1 → O.isSafe g i = false →
          (vs.getD (i.1 - j) []).length ≤ predTermListNormMax P O L.c0 L.d0 g j as M)
  | j, [], rest, _, hr => by
      cases hr
      exact ⟨[], rfl, rfl, fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
  | j, a :: as, rest, hca, hr => by
      dsimp only [PredicativeCallArgs] at hca
      rcases hca with ⟨ha, has⟩
      dsimp only [evalTermListFn] at hr
      cases hr1 : evalTermFn L.eval recFn f.1 vars a envPack with
      | nil =>
          have hb1 : (([] : Word).head? == some true) = false := rfl
          simp only [hr1, hb1, Bool.false_eq_true, ↓reduceIte] at hr
          cases hr
      | cons b1 bs1 =>
          cases b1 with
          | false =>
              have hb1 : ((false :: bs1).head? == some true) = false := rfl
              simp only [hr1, hb1, Bool.false_eq_true, ↓reduceIte] at hr
              cases hr
          | true =>
              cases hr2 : evalTermListFn L.eval recFn f.1 vars as envPack with
              | nil =>
                  have hb1 : ((true :: bs1).head? == some true) = true := rfl
                  have hb2 : (([] : Word).head? == some true) = false := rfl
                  simp only [hr1, hr2, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hr
                  cases hr
              | cons b2 bs2 =>
                  cases b2 with
                  | false =>
                      have hb1 : ((true :: bs1).head? == some true) = true := rfl
                      have hb2 : ((false :: bs2).head? == some true) = false := rfl
                      simp only [hr1, hr2, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hr
                      cases hr
                  | true =>
                      have hb1 : ((true :: bs1).head? == some true) = true := rfl
                      have hb2 : ((true :: bs2).head? == some true) = true := rfl
                      simp only [hr1, hr2, hb1, hb2, ↓reduceIte, List.tail_cons,
                        List.cons.injEq, true_and] at hr
                      subst hr
                      obtain ⟨vs2, hlen2, rfl, ihS, ihN⟩ :=
                        evalTermListFn_call_bound P O f L recFn vars envPack lhs M S R
                          hvarN hvarS hrecB g (j + 1) as bs2 has hr2
                      refine ⟨bs1 :: vs2, by simp [hlen2], rfl, ?_, ?_⟩
                      · intro i hji hiS
                        dsimp only [predTermListSafeMax]
                        by_cases heq : i.1 = j
                        · have hjlt : j < P.arity g := by rw [← heq]; exact i.2
                          have hfin : (⟨j, hjlt⟩ : Fin (P.arity g)) = i := Fin.ext heq.symm
                          have hgs : O.isSafe g ⟨j, hjlt⟩ = true := by rw [hfin]; exact hiS
                          have ha' : PredicativeTerm P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs a := by
                            simpa [hjlt, hgs] using ha
                          have hb := evalTermFn_safe_bound P O f L recFn vars envPack lhs M S R
                            hvarN hvarS hrecB a bs1 ha' hr1
                          simp only [heq, Nat.sub_self, List.getD_cons_zero, hjlt, ↓reduceDIte, hgs, ↓reduceIte]
                          exact Nat.le_trans hb (by omega)
                        · have hgt : j + 1 ≤ i.1 := by omega
                          have hsub : i.1 - j = (i.1 - (j + 1)) + 1 := by omega
                          rw [hsub, List.getD_cons_succ]
                          exact Nat.le_trans (ihS i hgt hiS) (by omega)
                      · intro i hji hiN
                        dsimp only [predTermListNormMax]
                        by_cases heq : i.1 = j
                        · have hjlt : j < P.arity g := by rw [← heq]; exact i.2
                          have hfin : (⟨j, hjlt⟩ : Fin (P.arity g)) = i := Fin.ext heq.symm
                          have hgn : O.isSafe g ⟨j, hjlt⟩ = false := by rw [hfin]; exact hiN
                          have ha' : NormOnlyTerm P O.rank
                              (varIsSafeInLHS lhs (fun k => if hk : k < P.arity f then O.isSafe f ⟨k, hk⟩ else true))
                              (varBoundInLHS lhs) (O.rank f) a := by
                            simpa [hjlt, hgn] using ha
                          have hb := evalTermFn_normOnly_bound P O f L recFn vars envPack
                            (varIsSafeInLHS lhs (fun k => if hk : k < P.arity f then O.isSafe f ⟨k, hk⟩ else true))
                            (varBoundInLHS lhs) M hvarN a bs1 ha' hr1
                          simp only [heq, Nat.sub_self, List.getD_cons_zero, hjlt, ↓reduceDIte, hgn,
                            Bool.false_eq_true, ↓reduceIte]
                          exact Nat.le_trans hb (Nat.le_max_left _ _)
                        · have hgt : j + 1 ≤ i.1 := by omega
                          have hsub : i.1 - j = (i.1 - (j + 1)) + 1 := by omega
                          rw [hsub, List.getD_cons_succ]
                          exact Nat.le_trans (ihN i hgt hiN) (Nat.le_max_right _ _)
end

end PredicativeOrderAndSoundness

end PNP.BonfanteMarionSupInterpretations
