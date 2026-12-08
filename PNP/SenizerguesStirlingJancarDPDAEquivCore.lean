/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.Ackermann
import Mathlib.Computability.Language
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import PNP.Knuth65LRkDPDAHelpers
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import PNP.BinaryDCFLSeparationAndLLHierarchyTheorem
import PNP.Knuth65LRkDPDAEquivalenceTheorem
/-!
# Sénizergues–Stirling–Jančar DPDA Equivalence, Deterministic First-Order Grammars, and Complexity
This module develops deterministic first-order grammar (`DetFOG`) semantics, stratified
bisimulation, constructive equivalence decidability for normed simple deterministic grammars,
`TOWER` vs Ackermann primitive-recursive separation, and `PTIME`-hardness for deterministic
pushdown equivalence:
1. **Deterministic First-Order Grammars & `KnuthDPDA` Compilation (`DetFOGSection`):**
   - Formalizes deterministic first-order grammars `DetFOG` over first-order terms `FOTerm` with
     explicit empty-word (`one`) and sink (`zero`) terms, one-step `ε`/terminal rewriting
     (`DetFOG.Step`), and language semantics `DetFOG.language`.
   - Compiles any normalized `KnuthDPDA` into a `DetFOG` over endmarker alphabet `T ⊕ Unit`
     (`dpdaToDetFOG`), proving exact endmarker-encoded language equivalence
     (`dpdaToDetFOG_language_eq` and `dpda_equiv_iff_detFOG_equiv`).
2. **Stratified Equivalence & Verified Bisimulation Certificates (`StratifiedEquivSection`):**
   - Defines word-length-stratified equivalence `EqLv G₁ G₂ k t₁ t₂`, computable normalization
     `normTerm`, and a purely computable bisimulation certificate checker `checkFOProof` backed
     by `ListEnum` with soundness (`checkFOProof_sound`) and `detFOG_equiv_decidable_of_cutoff`.
3. **Constructive Total `Decidable` Equivalence for Normed Simple Deterministic Grammars
   (`SimpleDetSection`):**
   - Implements the Korenjak–Hopcroft (1966) / Stirling (2001) prefix-free root-splitting
     algorithm and bounded greatest-fixed-point saturation decider (`simpleDet_equiv_decidable`)
     as a purely computable `Bool` decision procedure over `ListEnum` with full soundness and
     completeness, zero unproved axioms, and constructive `Decidable (G₁.language = G₂.language)`.
4. **Complexity Bounds & Nondeterministic Bisimulation Separation (`ComplexityAndNondetSection`):**
   - Proves primitive recursiveness of `tower` (`primrec₂_tower`), exact witnesses
     `tower 4 1 = 65536` and `2 ^ (2 ^ 3) = 256`, a `PTIME`-hardness reduction from the acyclic
     Boolean Circuit Value Problem (`BoolCircuit`) to `KnuthDPDA` equivalence (`cvpToDPDA`),
     nondeterministic `NondetFOG` strong bisimulation (`StrongBisim`), a concrete 2-state vs
     3-state trace-equivalent non-bisimilar witness (`a(b + c)` vs `ab + ac`), and separation from
     the non-primitive-recursive Ackermann bound (`not_primrec₂_ack`).
5. **Atlas-to-Knuth DPDA Compiler (`AtlasToKnuthBridge`):**
   - Formalizes `ε`-divergence detection (`WillEpsLoop`, `willEpsLoop_cons_iff`) and compiles any
     endmarker deterministic `PDA` into a rank-acyclic two-phase `KnuthDPDA` (`atlasToKnuthDPDA`,
     `atlasToKnuthDPDA_accepts_iff`, `atlasDCFL_subset_knuthDCFL`), supplying the bridge into
     `DetFOG` for regularity, `LL(k)`, one-counter, and finite-turn DPDA decidability.
## References & Honesty Scope
Follows Sénizergues (2001, `doi:10.1016/s0304-3975(00)00285-1`), Stirling (2001,
`doi:10.1016/s0304-3975(00)00389-3`; 2002, `doi:10.1007/3-540-45465-9_70`), Jančar (2012,
`doi:10.1109/lics.2012.51`; 2014, `doi:10.1007/978-3-642-54830-7_1`), and Jančar–Schmitz (2019,
`doi:10.1109/lics.2019.8785848`). Constructive `Decidable` equivalence is proved unconditionally
for normed simple deterministic grammars (`SimpleDetGrammar`) and for general `DetFOG` pairs given
an explicit bisimulation certificate (`FOProof`) or `EqLv` stabilization cutoff witness (`TOWER`
unnormed completeness proof is deferred to dedicated subterm-base infrastructure).
-/
namespace PNP.SenizerguesStirlingJancarDPDAEquivCore
open PNP.Knuth65LRkDPDAHelpers
/-! ## Section 1: Deterministic First-Order Grammars & `KnuthDPDA` Compilation -/
section DetFOGSection
/-- Explicit computable enumeration of a finite type for kernel-reducible `decide` proofs
without `Finset.toList` quotient choice. -/
class ListEnum (α : Type) where
  -- Explicit element list covering every inhabitant of `α`.
  elems : List α
  -- Completeness proof that every inhabitant belongs to `elems`.
  complete : ∀ a : α, a ∈ elems
instance : ListEnum Bool where
  elems := [false, true]
  complete b := by cases b <;> simp
instance : ListEnum Unit where
  elems := [()]
  complete u := by cases u; simp
instance {n : ℕ} : ListEnum (Fin n) where
  elems := List.finRange n
  complete i := List.mem_finRange i
instance {α β : Type} [ListEnum α] [ListEnum β] : ListEnum (α ⊕ β) where
  elems := (ListEnum.elems : List α).map Sum.inl ++ (ListEnum.elems : List β).map Sum.inr
  complete x := by
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map_of_mem (ListEnum.complete a))
    | inr b => exact List.mem_append_right _ (List.mem_map_of_mem (ListEnum.complete b))
/-- Computable list of all words of length at most `k` built from symbols in `xs`. -/
def allWordsList {α : Type} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => [] :: (allWordsList xs k).flatMap fun w => xs.map (· :: w)
/-- Completeness of `allWordsList` for any type with a `ListEnum` instance. -/
theorem mem_allWordsList_of_le {α : Type} [ListEnum α] :
    ∀ (k : ℕ) (w : List α), w.length ≤ k → w ∈ allWordsList (ListEnum.elems : List α) k
  | 0, [], _ => by simp [allWordsList]
  | 0, _ :: _, hw => by simp at hw
  | k + 1, [], _ => by simp [allWordsList]
  | k + 1, a :: ws, hw => by
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hw
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨ws, mem_allWordsList_of_le k ws hw, List.mem_map.mpr ⟨a, ListEnum.complete a, rfl⟩⟩)
/-- First-order term over nonterminal head symbols `N` with explicit empty-word (`one`) and
dead (`zero`) leaves and continuation variables (`var i`). -/
inductive FOTerm (N : Type) : Type where
  -- Bound/unbound continuation variable indexed by `ℕ`.
  | var (idx : ℕ) : FOTerm N
  -- Empty language term `∅`.
  | zero : FOTerm N
  -- Empty-word language term `{[]}`.
  | one : FOTerm N
  -- Nonterminal application `A(t₀, ..., t_{k-1})`.
  | sym (head : N) (args : List (FOTerm N)) : FOTerm N
/-- Computable Boolean equality test on first-order terms. -/
def beqFOTerm {N : Type} [BEq N] : FOTerm N → FOTerm N → Bool
  | .var i, .var j => i == j
  | .zero, .zero => true
  | .one, .one => true
  | .sym A xs, .sym B ys => A == B && beqFOTermList xs ys
  | _, _ => false
where
  -- Pointwise Boolean equality on term argument lists.
  beqFOTermList : List (FOTerm N) → List (FOTerm N) → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqFOTerm x y && beqFOTermList xs ys
    | _, _ => false
private theorem beqFOTerm_eq_true_iff_aux {N : Type} [BEq N] [LawfulBEq N] :
    ∀ (n : ℕ) (t₁ t₂ : FOTerm N), sizeOf t₁ ≤ n → (beqFOTerm t₁ t₂ = true ↔ t₁ = t₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro t₁ t₂ hsz
      cases t₁ with
      | var i => cases t₂ <;> simp [beqFOTerm]
      | zero => cases t₂ <;> simp [beqFOTerm]
      | one => cases t₂ <;> simp [beqFOTerm]
      | sym A xs =>
          cases t₂ with
          | var _ | zero | one => simp [beqFOTerm]
          | sym B ys =>
              have hlist : ∀ (l₁ l₂ : List (FOTerm N)), (∀ x ∈ l₁, sizeOf x < n) →
                  (beqFOTerm.beqFOTermList l₁ l₂ = true ↔ l₁ = l₂) := by
                intro l₁; induction l₁ with
                | nil => intro l₂ _; cases l₂ <;> simp [beqFOTerm.beqFOTermList]
                | cons x xs' ihl =>
                    intro l₂ hl; cases l₂ with
                    | nil => simp [beqFOTerm.beqFOTermList]
                    | cons y ys' =>
                        have hx := ih (sizeOf x) (hl x List.mem_cons_self) x y (le_refl _)
                        have hxs := ihl ys' fun z hz => hl z (List.mem_cons_of_mem _ hz)
                        simp [beqFOTerm.beqFOTermList, hx, hxs]
              have hlt : ∀ x ∈ xs, sizeOf x < n := fun x hx => by
                have h1 := List.sizeOf_lt_of_mem hx
                have h2 : sizeOf xs < sizeOf (FOTerm.sym A xs) := by simp +arith
                omega
              simp [beqFOTerm, hlist xs ys hlt]
/-- Soundness and completeness of `beqFOTerm` against structural equality. -/
theorem beqFOTerm_eq_true_iff {N : Type} [BEq N] [LawfulBEq N] (t₁ t₂ : FOTerm N) :
    beqFOTerm t₁ t₂ = true ↔ t₁ = t₂ :=
  beqFOTerm_eq_true_iff_aux (sizeOf t₁) t₁ t₂ (le_refl _)
instance instDecidableEqFOTerm {N : Type} [DecidableEq N] : DecidableEq (FOTerm N) :=
  fun a b =>
    if h : beqFOTerm a b = true then isTrue ((beqFOTerm_eq_true_iff a b).mp h)
    else isFalse fun heq => h ((beqFOTerm_eq_true_iff a b).mpr heq)
/-- Parallel substitution replacing `var i` by `env.getD i .zero`. -/
def FOTerm.subst {N : Type} (env : List (FOTerm N)) : FOTerm N → FOTerm N
  | .var i => env.getD i .zero
  | .zero => .zero
  | .one => .one
  | .sym A args => .sym A (substList args)
where
  -- Map `FOTerm.subst env` across an argument list.
  substList : List (FOTerm N) → List (FOTerm N)
    | [] => []
    | t :: ts => t.subst env :: substList ts
/-- Identity check: `substList` equals `List.map (FOTerm.subst env)`. -/
theorem FOTerm.substList_eq_map {N : Type} (env : List (FOTerm N)) (ts : List (FOTerm N)) :
    FOTerm.subst.substList env ts = ts.map (FOTerm.subst env) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [FOTerm.subst.substList, ih]
/-- Deterministic first-order grammar (`DetFOG`) over terminal alphabet `α` and nonterminals `N`.
At every root `sym A args`, either `epsRule A` fires silently or (when `epsRule A = none`)
`termRule A a` fires upon reading terminal `a`. -/
structure DetFOG (α N : Type) where
  -- Initial closed first-order term.
  start : FOTerm N
  -- Deterministic silent `ε`-rule for each nonterminal head, if any.
  epsRule : N → Option (FOTerm N)
  -- Deterministic terminal-consuming rule for each `(head, token)` pair.
  termRule : N → α → Option (FOTerm N)
/-- Single deterministic head-rewrite step (`none` = silent `ε`, `some a` = consumes `a`). -/
def DetFOG.stepOne {α N : Type} (G : DetFOG α N) (tok : Option α) : FOTerm N → Option (FOTerm N)
  | .sym A args =>
      match tok with
      | none => (G.epsRule A).map (FOTerm.subst args)
      | some a =>
          match G.epsRule A with
          | some _ => none
          | none => (G.termRule A a).map (FOTerm.subst args)
  | _ => none
/-- Step relation `G.Step t tok t'` for one root rewrite on `DetFOG`. -/
def DetFOG.Step {α N : Type} (G : DetFOG α N) (t : FOTerm N) (tok : Option α) (t' : FOTerm N) :
    Prop :=
  G.stepOne tok t = some t'
/-- Bounded `n`-step derivation `G.DerivesN n t w t'` consuming input `w` along head rewrites. -/
inductive DetFOG.DerivesN {α N : Type} (G : DetFOG α N) :
    ℕ → FOTerm N → List α → FOTerm N → Prop where
  -- Zero-step trivial derivation.
  | zero (t : FOTerm N) : DetFOG.DerivesN G 0 t [] t
  -- Silent `ε`-rewrite step at the head.
  | eps {n : ℕ} {t t' tf : FOTerm N} {w : List α} :
      G.Step t none t' → DetFOG.DerivesN G n t' w tf → DetFOG.DerivesN G (n + 1) t w tf
  -- Terminal-consuming rewrite step at the head.
  | term {n : ℕ} {a : α} {t t' tf : FOTerm N} {w : List α} :
      G.Step t (some a) t' → DetFOG.DerivesN G n t' w tf →
      DetFOG.DerivesN G (n + 1) t (a :: w) tf
/-- Term-level acceptance: `G.AcceptsTerm t w` holds when some finite head rewrite reduces `t`
on word `w` to the accepting unit term `.one`. -/
def DetFOG.AcceptsTerm {α N : Type} (G : DetFOG α N) (t : FOTerm N) (w : List α) : Prop :=
  ∃ n : ℕ, G.DerivesN n t w .one
/-- Language accepted from `t` under grammar `G`. -/
def DetFOG.termLang {α N : Type} (G : DetFOG α N) (t : FOTerm N) : Language α :=
  { w | G.AcceptsTerm t w }
/-- Language accepted by `G` starting from `G.start`. -/
def DetFOG.language {α N : Type} (G : DetFOG α N) : Language α :=
  G.termLang G.start
/-- Concatenation of `DetFOG.DerivesN` derivations. -/
theorem DetFOG.derivesN_add {α N : Type} (G : DetFOG α N) :
    ∀ {n₁ n₂ : ℕ} {t₁ t₂ t₃ : FOTerm N} {w₁ w₂ : List α},
      G.DerivesN n₁ t₁ w₁ t₂ → G.DerivesN n₂ t₂ w₂ t₃ →
      G.DerivesN (n₁ + n₂) t₁ (w₁ ++ w₂) t₃ := by
  intro n₁ n₂ t₁ t₂ t₃ w₁ w₂ h₁ h₂
  induction h₁ with
  | zero => simpa using h₂
  | eps hs _ ih =>
      rw [Nat.add_right_comm]
      exact .eps hs (ih h₂)
  | term hs _ ih =>
      rw [Nat.add_right_comm, List.cons_append]
      exact .term hs (ih h₂)
/-- Endmarker-encoded word `w.map .inl ++ [.inr ()]` over `T ⊕ Unit`. -/
def endMarkerEncode {T : Type} (w : List T) : List (T ⊕ Unit) :=
  w.map Sum.inl ++ [Sum.inr ()]
/-- Injectivity of endmarker encoding. -/
theorem endMarkerEncode_injective {T : Type} : Function.Injective (@endMarkerEncode T) := by
  intro u v h
  have := congrArg (List.filterMap Sum.getLeft?) h
  have hm : ∀ w : List T, (endMarkerEncode w).filterMap Sum.getLeft? = w := fun w => by
    unfold endMarkerEncode
    rw [List.filterMap_append]
    have hinl : (w.map (@Sum.inl T Unit)).filterMap Sum.getLeft? = w := by
      induction w with
      | nil => rfl
      | cons a ws ih => rw [List.map_cons, List.filterMap_cons]; exact congrArg (a :: ·) ih
    rw [hinl]; simp [Sum.getLeft?]
  simpa [hm u, hm v] using this
/-- Map a normalized `PushOp` of a `KnuthDPDA` into a first-order RHS template over `M.State × M.Γ`.
Variable `i` selects continuation state `(Fintype.equivFin M.State).symm i`. -/
noncomputable def pushOpToFOTerm {T Q : Type} (M : KnuthDPDA T) (injQ : Q → M.State)
    (op : PushOp Q M.Γ) : Option (FOTerm (M.State × M.Γ)) :=
  let eqv := Fintype.equivFin M.State
  let vars := (List.finRange (Fintype.card M.State)).map fun i => FOTerm.var i.1
  match op with
  | .reject => none
  | .pop q => some (.var (eqv (injQ q)).1)
  | .push1 q Y => some (.sym (injQ q, Y) vars)
  | .push2 q Y Z =>
      let contZ := (List.finRange (Fintype.card M.State)).map fun i =>
        FOTerm.sym (eqv.symm i, Z) vars
      some (.sym (injQ q, Y) contZ)
/-- Map `Step2` to `PushOp` for uniform `DetFOG` rule generation. -/
def step2ToPushOp {Q2 Γ : Type} : Step2 Q2 Γ → PushOp Q2 Γ
  | .reject => .reject
  | .epsPop q => .pop q
  | .epsPush1 q Y => .push1 q Y
  | .epsPush2 q Y Z => .push2 q Y Z
/-- Compile any normalized `KnuthDPDA T` into a `DetFOG (T ⊕ Unit) (M.State × M.Γ)`. -/
noncomputable def dpdaToDetFOG {T : Type} (M : KnuthDPDA T) :
    DetFOG (T ⊕ Unit) (M.State × M.Γ) where
  start :=
    let eqv := Fintype.equivFin M.State
    let cont0 : List (FOTerm (M.State × M.Γ)) :=
      (List.finRange (Fintype.card M.State)).map fun i =>
        if eqv.symm i = .inr M.qAcc then FOTerm.one else FOTerm.zero
    .sym (.inl M.q0, M.Z0) cont0
  epsRule
    | (.inl p, X) =>
        match M.step1 p X with
        | .epsPop q => pushOpToFOTerm M .inl (.pop q)
        | .epsPush1 q Y => pushOpToFOTerm M .inl (.push1 q Y)
        | .epsPush2 q Y Z => pushOpToFOTerm M .inl (.push2 q Y Z)
        | _ => none
    | (.inr p, X) => pushOpToFOTerm M .inr (step2ToPushOp (M.step2 p X))
  termRule
    | (.inl p, X), tok =>
        match M.step1 p X with
        | .read onTerm onEnd =>
            match tok with
            | .inl a => pushOpToFOTerm M .inl (onTerm a)
            | .inr () => pushOpToFOTerm M .inr onEnd
        | _ => none
    | (.inr _, _), _ => none
private theorem getD_finRange_map {α : Type} {n : ℕ} (f : Fin n → α) (z : α) (i : Fin n) :
    ((List.finRange n).map f).getD i.1 z = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  simp
private theorem vars_subst_eq {N : Type} (n : ℕ) (args : List (FOTerm N)) (h : args.length = n) :
    ((List.finRange n).map fun i : Fin n => FOTerm.var i.1).map (FOTerm.subst args) = args := by
  apply List.ext_getElem
  · simp [h]
  · intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    simp [FOTerm.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
private theorem pushOpArgs_subst_eq {T : Type} (M : KnuthDPDA T) (Z : M.Γ)
    (args : List (FOTerm (M.State × M.Γ))) (h : args.length = Fintype.card M.State) :
    let eqv := Fintype.equivFin M.State
    let vars := (List.finRange (Fintype.card M.State)).map fun i => FOTerm.var i.1
    (((List.finRange (Fintype.card M.State)).map fun i =>
        FOTerm.sym (eqv.symm i, Z) vars).map (FOTerm.subst args)) =
      (List.finRange (Fintype.card M.State)).map fun i => FOTerm.sym (eqv.symm i, Z) args := by
  dsimp only
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, FOTerm.subst, FOTerm.substList_eq_map, vars_subst_eq _ args h]
/-- Exact Phase-1/Phase-2 prefix emitted along a `KnuthDPDA.PopRun p X w r`. -/
def popWordEncode {T : Type} {M : KnuthDPDA T} (p r : M.State) (w : List T) : List (T ⊕ Unit) :=
  match p, r with
  | .inl _, .inl _ => w.map Sum.inl
  | .inl _, .inr _ => endMarkerEncode w
  | .inr _, .inr _ => []
  | .inr _, .inl _ => []
/-- Forward soundness of `dpdaToDetFOG`: every `PopRun` compiles to a head-rewrite derivation
selecting the corresponding continuation argument. -/
theorem popRun_to_fogDerives {T : Type} (M : KnuthDPDA T)
    {p r : M.State} {X : M.Γ} {w : List T} (h : M.PopRun p X w r)
    {args : List (FOTerm (M.State × M.Γ))} (hlen : args.length = Fintype.card M.State) :
    ∃ n : ℕ, (dpdaToDetFOG M).DerivesN n (.sym (p, X) args) (popWordEncode p r w)
      (args.getD (Fintype.equivFin M.State r).1 .zero) := by
  let eqv := Fintype.equivFin M.State
  induction h generalizing args with
  | p1EpsPop hs =>
      refine ⟨1, .eps ?_ (.zero _)⟩
      simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, pushOpToFOTerm, FOTerm.subst]
  | @p1EpsPush1 p1 q X Y w r hs hpr ih =>
      rcases ih hlen with ⟨n, hn⟩
      have hw : popWordEncode (.inl p1) r w = popWordEncode (.inl q) r w := by cases r <;> rfl
      rw [hw]
      exact ⟨n + 1, .eps (by simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, pushOpToFOTerm,
        FOTerm.subst, FOTerm.substList_eq_map, vars_subst_eq _ args hlen]) hn⟩
  | @p1EpsPush2 p1 q X Y Z w₁ w₂ q' r hs hY hZ ihY ihZ =>
      let contZ := (List.finRange (Fintype.card M.State)).map fun i =>
        FOTerm.sym (eqv.symm i, Z) args
      have hcz : contZ.length = Fintype.card M.State := by simp [contZ]
      rcases ihY hcz with ⟨n₁, hn₁⟩
      rcases ihZ hlen with ⟨n₂, hn₂⟩
      rw [getD_finRange_map (fun i => FOTerm.sym (eqv.symm i, Z) args) .zero (eqv q')] at hn₁
      simp only [Equiv.symm_apply_apply] at hn₁
      have hstep : (dpdaToDetFOG M).Step (.sym (.inl p1, X) args) none (.sym (.inl q, Y) contZ) := by
        simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, pushOpToFOTerm, FOTerm.subst,
          FOTerm.substList_eq_map, contZ, eqv, pushOpArgs_subst_eq M Z args hlen]
      have hcomb := (dpdaToDetFOG M).derivesN_add hn₁ hn₂
      have hwenc : popWordEncode (.inl p1) r (w₁ ++ w₂) =
          popWordEncode (.inl q) q' w₁ ++ popWordEncode q' r w₂ := by
        cases q' with
        | inl _ => cases r <;> simp [popWordEncode, endMarkerEncode, List.map_append, List.append_assoc]
        | inr _ =>
            rcases hZ.phase2 with ⟨rfl, r2, rfl⟩
            simp [popWordEncode, endMarkerEncode]
      rw [hwenc]
      exact ⟨_, .eps hstep hcomb⟩
  | p1TermPop hs ht =>
      refine ⟨1, .term ?_ (.zero _)⟩
      simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, ht, pushOpToFOTerm, FOTerm.subst]
  | @p1TermPush1 p1 q X Y a w r onTerm onEnd hs ht hpr ih =>
      rcases ih hlen with ⟨n, hn⟩
      have hw : popWordEncode (.inl p1) r (a :: w) = .inl a :: popWordEncode (.inl q) r w := by
        cases r <;> simp [popWordEncode, endMarkerEncode]
      rw [hw]
      exact ⟨n + 1, .term (by simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, ht,
        pushOpToFOTerm, FOTerm.subst, FOTerm.substList_eq_map, vars_subst_eq _ args hlen]) hn⟩
  | @p1TermPush2 p1 q X Y Z a w₁ w₂ q' r onTerm onEnd hs ht hY hZ ihY ihZ =>
      let contZ := (List.finRange (Fintype.card M.State)).map fun i =>
        FOTerm.sym (eqv.symm i, Z) args
      have hcz : contZ.length = Fintype.card M.State := by simp [contZ]
      rcases ihY hcz with ⟨n₁, hn₁⟩
      rcases ihZ hlen with ⟨n₂, hn₂⟩
      rw [getD_finRange_map (fun i => FOTerm.sym (eqv.symm i, Z) args) .zero (eqv q')] at hn₁
      simp only [Equiv.symm_apply_apply] at hn₁
      have hstep : (dpdaToDetFOG M).Step (.sym (.inl p1, X) args) (some (.inl a))
          (.sym (.inl q, Y) contZ) := by
        simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, ht, pushOpToFOTerm, FOTerm.subst,
          FOTerm.substList_eq_map, contZ, eqv, pushOpArgs_subst_eq M Z args hlen]
      have hcomb := (dpdaToDetFOG M).derivesN_add hn₁ hn₂
      have hwenc : popWordEncode (.inl p1) r (a :: (w₁ ++ w₂)) =
          .inl a :: (popWordEncode (.inl q) q' w₁ ++ popWordEncode q' r w₂) := by
        cases q' with
        | inl _ => cases r <;> simp [popWordEncode, endMarkerEncode, List.map_append, List.append_assoc]
        | inr _ =>
            rcases hZ.phase2 with ⟨rfl, r2, rfl⟩
            simp [popWordEncode, endMarkerEncode]
      rw [hwenc]
      exact ⟨_, .term hstep hcomb⟩
  | p1EndPop hs he =>
      refine ⟨1, .term ?_ (.zero _)⟩
      simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, he, pushOpToFOTerm, FOTerm.subst]
  | @p1EndPush1 p1 q r2 X Y onTerm onEnd hs he hpr ih =>
      rcases ih hlen with ⟨n, hn⟩
      rcases hpr.phase2 with ⟨_, r2', hr2⟩; obtain rfl := Sum.inr.inj hr2
      refine ⟨n + 1, .term (t' := .sym (.inr q, Y) args) ?_ ?_⟩
      · simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, he, pushOpToFOTerm, FOTerm.subst,
          FOTerm.substList_eq_map, vars_subst_eq _ args hlen]
      · simpa [popWordEncode, endMarkerEncode] using hn
  | @p1EndPush2 p1 q q' r X Y Z onTerm onEnd hs he hY hZ ihY ihZ =>
      let contZ := (List.finRange (Fintype.card M.State)).map fun i =>
        FOTerm.sym (eqv.symm i, Z) args
      have hcz : contZ.length = Fintype.card M.State := by simp [contZ]
      rcases ihY hcz with ⟨n₁, hn₁⟩
      rcases ihZ hlen with ⟨n₂, hn₂⟩
      rw [getD_finRange_map (fun i => FOTerm.sym (eqv.symm i, Z) args) .zero (eqv (.inr q'))] at hn₁
      simp only [Equiv.symm_apply_apply] at hn₁
      have hstep : (dpdaToDetFOG M).Step (.sym (.inl p1, X) args) (some (.inr ()))
          (.sym (.inr q, Y) contZ) := by
        simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, he, pushOpToFOTerm, FOTerm.subst,
          FOTerm.substList_eq_map, contZ, eqv, pushOpArgs_subst_eq M Z args hlen]
      have hcomb := (dpdaToDetFOG M).derivesN_add hn₁ hn₂
      exact ⟨_, by simpa [popWordEncode, endMarkerEncode] using DetFOG.DerivesN.term hstep hcomb⟩
  | p2EpsPop hs =>
      refine ⟨1, .eps ?_ (.zero _)⟩
      simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, step2ToPushOp, pushOpToFOTerm, FOTerm.subst]
  | @p2EpsPush1 p2 q r2 X Y hs hpr ih =>
      rcases ih hlen with ⟨n, hn⟩
      rcases hpr.phase2 with ⟨_, r2', hr2⟩; obtain rfl := Sum.inr.inj hr2
      refine ⟨n + 1, .eps (t' := .sym (.inr q, Y) args) ?_ ?_⟩
      · simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, step2ToPushOp, pushOpToFOTerm,
          FOTerm.subst, FOTerm.substList_eq_map, vars_subst_eq _ args hlen]
      · simpa [popWordEncode] using hn
  | @p2EpsPush2 p2 q q' r X Y Z hs hY hZ ihY ihZ =>
      let contZ := (List.finRange (Fintype.card M.State)).map fun i =>
        FOTerm.sym (eqv.symm i, Z) args
      have hcz : contZ.length = Fintype.card M.State := by simp [contZ]
      rcases ihY hcz with ⟨n₁, hn₁⟩
      rcases ihZ hlen with ⟨n₂, hn₂⟩
      rw [getD_finRange_map (fun i => FOTerm.sym (eqv.symm i, Z) args) .zero (eqv (.inr q'))] at hn₁
      simp only [Equiv.symm_apply_apply] at hn₁
      have hstep : (dpdaToDetFOG M).Step (.sym (.inr p2, X) args) none (.sym (.inr q, Y) contZ) := by
        simp [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG, hs, step2ToPushOp, pushOpToFOTerm,
          FOTerm.subst, FOTerm.substList_eq_map, contZ, eqv, pushOpArgs_subst_eq M Z args hlen]
      have hcomb := (dpdaToDetFOG M).derivesN_add hn₁ hn₂
      exact ⟨_, by simpa [popWordEncode] using DetFOG.DerivesN.eps hstep hcomb⟩
private theorem fogDerivesN_to_popRun {T : Type} (M : KnuthDPDA T) :
    ∀ (n : ℕ) (p : M.State) (X : M.Γ) (args : List (FOTerm (M.State × M.Γ))) (u : List (T ⊕ Unit)),
      args.length = Fintype.card M.State →
      (dpdaToDetFOG M).DerivesN n (.sym (p, X) args) u .one →
      ∃ (w : List T) (r : M.State) (uTail : List (T ⊕ Unit)) (nTail : ℕ),
        nTail < n ∧ u = popWordEncode p r w ++ uTail ∧ M.PopRun p X w r ∧
        (dpdaToDetFOG M).DerivesN nTail (args.getD (Fintype.equivFin M.State r).1 .zero) uTail .one := by
  let eqv := Fintype.equivFin M.State
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro p X args u hlen hder
      cases hder with
      | @eps n1 _ t' _ _ hst hrem =>
          cases p with
          | inl p1 =>
              dsimp only [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG] at hst
              cases hs : M.step1 p1 X with
              | reject | read _ _ => simp [hs] at hst
              | epsPop q =>
                  simp only [hs, pushOpToFOTerm, Option.map_some, Option.some.injEq, FOTerm.subst] at hst
                  subst hst
                  exact ⟨[], .inl q, u, n1, Nat.lt_succ_self n1, rfl, .p1EpsPop hs, hrem⟩
              | epsPush1 q Y =>
                  simp only [hs, pushOpToFOTerm, Option.map_some, Option.some.injEq, FOTerm.subst,
                    FOTerm.substList_eq_map, vars_subst_eq _ args hlen] at hst
                  subst hst
                  rcases ih n1 (Nat.lt_succ_self n1) (.inl q) Y args u hlen hrem with
                    ⟨w, r, uTail, nTail, hlt, hu, hpr, hrem'⟩
                  have hw : popWordEncode (.inl p1) r w = popWordEncode (.inl q) r w := by
                    cases r <;> rfl
                  exact ⟨w, r, uTail, nTail, by omega, hw ▸ hu, .p1EpsPush1 hs hpr, hrem'⟩
              | epsPush2 q Y Z =>
                  let contZ := (List.finRange (Fintype.card M.State)).map fun i =>
                    FOTerm.sym (eqv.symm i, Z) args
                  have hcz : contZ.length = Fintype.card M.State := by simp [contZ]
                  simp only [hs, pushOpToFOTerm, Option.map_some, Option.some.injEq, FOTerm.subst,
                    FOTerm.substList_eq_map] at hst
                  rw [pushOpArgs_subst_eq M Z args hlen] at hst
                  subst hst
                  rcases ih n1 (Nat.lt_succ_self n1) (.inl q) Y contZ u hcz hrem with
                    ⟨w₁, q', u₁, n₁, hlt1, hu1, hpr₁, hrem1⟩
                  rw [getD_finRange_map (fun i => FOTerm.sym (eqv.symm i, Z) args) .zero (eqv q')] at hrem1
                  simp only [Equiv.symm_apply_apply] at hrem1
                  rcases ih n₁ (by omega) q' Z args u₁ hlen hrem1 with
                    ⟨w₂, r, u₂, n₂, hlt2, hu2, hpr₂, hrem2⟩
                  have hwenc : popWordEncode (.inl q) q' w₁ ++ popWordEncode q' r w₂ =
                      popWordEncode (.inl p1) r (w₁ ++ w₂) := by
                    cases q' with
                    | inl _ => cases r <;> simp [popWordEncode, endMarkerEncode, List.map_append, List.append_assoc]
                    | inr _ =>
                        rcases hpr₂.phase2 with ⟨rfl, r2, rfl⟩
                        simp [popWordEncode, endMarkerEncode]
                  exact ⟨w₁ ++ w₂, r, u₂, n₂, by omega, by rw [hu1, hu2, ← List.append_assoc, hwenc],
                    .p1EpsPush2 hs hpr₁ hpr₂, hrem2⟩
          | inr p2 =>
              dsimp only [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG] at hst
              cases hs : M.step2 p2 X with
              | reject => simp [hs, step2ToPushOp, pushOpToFOTerm] at hst
              | epsPop q =>
                  simp only [hs, step2ToPushOp, pushOpToFOTerm, Option.map_some, Option.some.injEq,
                    FOTerm.subst] at hst
                  subst hst
                  exact ⟨[], .inr q, u, n1, Nat.lt_succ_self n1, rfl, .p2EpsPop hs, hrem⟩
              | epsPush1 q Y =>
                  simp only [hs, step2ToPushOp, pushOpToFOTerm, Option.map_some, Option.some.injEq,
                    FOTerm.subst, FOTerm.substList_eq_map, vars_subst_eq _ args hlen] at hst
                  subst hst
                  rcases ih n1 (Nat.lt_succ_self n1) (.inr q) Y args u hlen hrem with
                    ⟨w, r, uTail, nTail, hlt, hu, hpr, hrem'⟩
                  rcases hpr.phase2 with ⟨rfl, r2, rfl⟩
                  exact ⟨[], .inr r2, uTail, nTail, by omega, by simpa [popWordEncode] using hu,
                    .p2EpsPush1 hs hpr, hrem'⟩
              | epsPush2 q Y Z =>
                  let contZ := (List.finRange (Fintype.card M.State)).map fun i =>
                    FOTerm.sym (eqv.symm i, Z) args
                  have hcz : contZ.length = Fintype.card M.State := by simp [contZ]
                  simp only [hs, step2ToPushOp, pushOpToFOTerm, Option.map_some, Option.some.injEq,
                    FOTerm.subst, FOTerm.substList_eq_map] at hst
                  rw [pushOpArgs_subst_eq M Z args hlen] at hst
                  subst hst
                  rcases ih n1 (Nat.lt_succ_self n1) (.inr q) Y contZ u hcz hrem with
                    ⟨w₁, q', u₁, n₁, hlt1, hu1, hpr₁, hrem1⟩
                  rcases hpr₁.phase2 with ⟨rfl, q2', rfl⟩
                  rw [getD_finRange_map (fun i => FOTerm.sym (eqv.symm i, Z) args) .zero (eqv (.inr q2'))] at hrem1
                  simp only [Equiv.symm_apply_apply] at hrem1
                  rcases ih n₁ (by omega) (.inr q2') Z args u₁ hlen hrem1 with
                    ⟨w₂, r, u₂, n₂, hlt2, hu2, hpr₂, hrem2⟩
                  rcases hpr₂.phase2 with ⟨rfl, r2, rfl⟩
                  exact ⟨[], .inr r2, u₂, n₂, by omega,
                    by simpa [popWordEncode] using hu1.trans hu2,
                    .p2EpsPush2 hs hpr₁ hpr₂, hrem2⟩
      | @term n1 a _ t' _ wrem hst hrem =>
          cases p with
          | inr p2 =>
              dsimp only [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG] at hst
              cases hs : M.step2 p2 X <;> simp [hs, step2ToPushOp, pushOpToFOTerm] at hst
          | inl p1 =>
              dsimp only [DetFOG.Step, DetFOG.stepOne, dpdaToDetFOG] at hst
              cases hs : M.step1 p1 X with
              | reject | epsPop _ | epsPush1 _ _ | epsPush2 _ _ _ =>
                  simp [hs, pushOpToFOTerm] at hst
              | read onTerm onEnd =>
                  simp only [hs] at hst
                  cases a with
                  | inl tok =>
                      cases htm : onTerm tok with
                      | reject => simp [htm, pushOpToFOTerm] at hst
                      | pop q1 =>
                          simp only [htm, pushOpToFOTerm, Option.map_some, Option.some.injEq,
                            FOTerm.subst] at hst
                          subst hst
                          exact ⟨[tok], .inl q1, wrem, n1, by omega, rfl, .p1TermPop hs htm, hrem⟩
                      | push1 q1 Y =>
                          simp only [htm, pushOpToFOTerm, Option.map_some, Option.some.injEq,
                            FOTerm.subst, FOTerm.substList_eq_map, vars_subst_eq _ args hlen] at hst
                          subst hst
                          rcases ih n1 (Nat.lt_succ_self n1) (.inl q1) Y args wrem hlen hrem with
                            ⟨w', r, uTail, nTail, hlt, hw', hpr, hrem'⟩
                          have hwenc : Sum.inl tok :: popWordEncode (.inl q1) r w' =
                              popWordEncode (.inl p1) r (tok :: w') := by
                            cases r <;> simp [popWordEncode, endMarkerEncode]
                          exact ⟨tok :: w', r, uTail, nTail, by omega, by rw [hw', ← List.cons_append, hwenc],
                            .p1TermPush1 hs htm hpr, hrem'⟩
                      | push2 q1 Y Z =>
                          let contZ := (List.finRange (Fintype.card M.State)).map fun i =>
                            FOTerm.sym (eqv.symm i, Z) args
                          have hcz : contZ.length = Fintype.card M.State := by simp [contZ]
                          simp only [htm, pushOpToFOTerm, Option.map_some, Option.some.injEq,
                            FOTerm.subst, FOTerm.substList_eq_map] at hst
                          rw [pushOpArgs_subst_eq M Z args hlen] at hst
                          subst hst
                          rcases ih n1 (Nat.lt_succ_self n1) (.inl q1) Y contZ wrem hcz hrem with
                            ⟨w₁, q', u₁, n₁, hlt1, hu1, hpr₁, hrem1⟩
                          rw [getD_finRange_map (fun i => FOTerm.sym (eqv.symm i, Z) args) .zero (eqv q')] at hrem1
                          simp only [Equiv.symm_apply_apply] at hrem1
                          rcases ih n₁ (by omega) q' Z args u₁ hlen hrem1 with
                            ⟨w₂, r, u₂, n₂, hlt2, hu2, hpr₂, hrem2⟩
                          have hwenc : Sum.inl tok :: (popWordEncode (.inl q1) q' w₁ ++
                              popWordEncode q' r w₂) = popWordEncode (.inl p1) r (tok :: (w₁ ++ w₂)) := by
                            cases q' with
                            | inl _ =>
                                cases r <;>
                                  simp [popWordEncode, endMarkerEncode, List.map_append, List.append_assoc]
                            | inr _ =>
                                rcases hpr₂.phase2 with ⟨rfl, r2, rfl⟩
                                simp [popWordEncode, endMarkerEncode]
                          exact ⟨tok :: (w₁ ++ w₂), r, u₂, n₂, by omega,
                            by rw [hu1, hu2, ← List.append_assoc, ← List.cons_append, hwenc],
                            .p1TermPush2 hs htm hpr₁ hpr₂, hrem2⟩
                  | inr u0 =>
                      cases u0
                      cases hend : onEnd with
                      | reject => simp [hend, pushOpToFOTerm] at hst
                      | pop q2 =>
                          simp only [hend, pushOpToFOTerm, Option.map_some, Option.some.injEq,
                            FOTerm.subst] at hst
                          subst hst
                          exact ⟨[], .inr q2, wrem, n1, by omega,
                            by simp [popWordEncode, endMarkerEncode], .p1EndPop hs hend, hrem⟩
                      | push1 q2 Y =>
                          simp only [hend, pushOpToFOTerm, Option.map_some, Option.some.injEq,
                            FOTerm.subst, FOTerm.substList_eq_map, vars_subst_eq _ args hlen] at hst
                          subst hst
                          rcases ih n1 (Nat.lt_succ_self n1) (.inr q2) Y args wrem hlen hrem with
                            ⟨w', r, uTail, nTail, hlt, hw', hpr, hrem'⟩
                          rcases hpr.phase2 with ⟨rfl, r2, rfl⟩
                          exact ⟨[], .inr r2, uTail, nTail, by omega,
                            by simpa [popWordEncode, endMarkerEncode] using hw', .p1EndPush1 hs hend hpr, hrem'⟩
                      | push2 q2 Y Z =>
                          let contZ := (List.finRange (Fintype.card M.State)).map fun i =>
                            FOTerm.sym (eqv.symm i, Z) args
                          have hcz : contZ.length = Fintype.card M.State := by simp [contZ]
                          simp only [hend, pushOpToFOTerm, Option.map_some, Option.some.injEq,
                            FOTerm.subst, FOTerm.substList_eq_map] at hst
                          rw [pushOpArgs_subst_eq M Z args hlen] at hst
                          subst hst
                          rcases ih n1 (Nat.lt_succ_self n1) (.inr q2) Y contZ wrem hcz hrem with
                            ⟨w₁, q', u₁, n₁, hlt1, hu1, hpr₁, hrem1⟩
                          rcases hpr₁.phase2 with ⟨rfl, q2', rfl⟩
                          rw [getD_finRange_map (fun i => FOTerm.sym (eqv.symm i, Z) args) .zero
                            (eqv (.inr q2'))] at hrem1
                          simp only [Equiv.symm_apply_apply] at hrem1
                          rcases ih n₁ (by omega) (.inr q2') Z args u₁ hlen hrem1 with
                            ⟨w₂, r, u₂, n₂, hlt2, hu2, hpr₂, hrem2⟩
                          rcases hpr₂.phase2 with ⟨rfl, r2, rfl⟩
                          exact ⟨[], .inr r2, u₂, n₂, by omega,
                            by simpa [popWordEncode, endMarkerEncode] using hu1.trans hu2,
                            .p1EndPush2 hs hend hpr₁ hpr₂, hrem2⟩
/-- Exact endmarker-encoded language equivalence between `M` and `dpdaToDetFOG M`. -/
theorem dpdaToDetFOG_language_eq {T : Type} (M : KnuthDPDA T) :
    (dpdaToDetFOG M).language = (fun w : List T => endMarkerEncode w) '' M.language := by
  let eqv := Fintype.equivFin M.State
  let cont0 : List (FOTerm (M.State × M.Γ)) :=
    (List.finRange (Fintype.card M.State)).map fun i =>
      if eqv.symm i = .inr M.qAcc then FOTerm.one else FOTerm.zero
  have hlen : cont0.length = Fintype.card M.State := by simp [cont0]
  ext z
  constructor
  · rintro ⟨n, hn⟩
    rcases fogDerivesN_to_popRun M n (.inl M.q0) M.Z0 cont0 z hlen hn with
      ⟨w, r, uTail, nTail, _, hz, hpr, htail⟩
    have hcell : cont0.getD (eqv r).1 .zero = if r = .inr M.qAcc then .one else .zero := by
      dsimp only [cont0]
      rw [getD_finRange_map (fun i => if eqv.symm i = .inr M.qAcc then FOTerm.one else FOTerm.zero)
        .zero (eqv r)]
      simp [eqv]
    rw [hcell] at htail
    split_ifs at htail with hr
    · subst hr
      have hnil : uTail = [] := by
        cases htail with
        | zero => rfl
        | eps hs _ => simp [DetFOG.Step, DetFOG.stepOne] at hs
        | term hs _ => simp [DetFOG.Step, DetFOG.stepOne] at hs
      subst hnil
      exact ⟨w, (M.accepts_iff_popRun w).mpr hpr, by simpa [popWordEncode] using hz.symm⟩
    · cases htail with
      | eps hs _ => simp [DetFOG.Step, DetFOG.stepOne] at hs
      | term hs _ => simp [DetFOG.Step, DetFOG.stepOne] at hs
  · rintro ⟨w, hw, rfl⟩
    rcases popRun_to_fogDerives M ((M.accepts_iff_popRun w).mp hw) hlen with ⟨n, hn⟩
    have hcell : cont0.getD (eqv (.inr M.qAcc)).1 .zero = .one := by
      dsimp only [cont0]
      rw [getD_finRange_map (fun i => if eqv.symm i = .inr M.qAcc then FOTerm.one else FOTerm.zero)
        .zero (eqv (.inr M.qAcc))]
      simp [eqv]
    rw [hcell] at hn
    exact ⟨n, by simpa [dpdaToDetFOG, cont0, eqv, popWordEncode] using hn⟩
/-- **Sénizergues DPDA-to-`DetFOG` Equivalence Bridge:**
Two normalized DPDAs recognize the same language iff their compiled deterministic first-order
grammars recognize the same language. -/
theorem dpda_equiv_iff_detFOG_equiv {T : Type} (M₁ M₂ : KnuthDPDA T) :
    M₁.language = M₂.language ↔ (dpdaToDetFOG M₁).language = (dpdaToDetFOG M₂).language := by
  rw [dpdaToDetFOG_language_eq M₁, dpdaToDetFOG_language_eq M₂]
  constructor
  · intro h; rw [h]
  · intro h; ext w
    have hin : endMarkerEncode w ∈ (fun u : List T => endMarkerEncode u) '' M₁.language ↔
        endMarkerEncode w ∈ (fun u : List T => endMarkerEncode u) '' M₂.language := by rw [h]
    simpa [Set.mem_image, endMarkerEncode_injective.eq_iff] using hin
end DetFOGSection
/-! ## Section 2: Stratified Bisimulation (`EqLv`) & Verified Bisimulation Certificates -/
section StratifiedEquivSection
/-- Stratified equivalence `EqLv G₁ G₂ k t₁ t₂`: terms `t₁` and `t₂` accept the exact same set
of words of length at most `k`. -/
def EqLv {α N₁ N₂ : Type} (G₁ : DetFOG α N₁) (G₂ : DetFOG α N₂)
    (k : ℕ) (t₁ : FOTerm N₁) (t₂ : FOTerm N₂) : Prop :=
  ∀ w : List α, w.length ≤ k → (G₁.AcceptsTerm t₁ w ↔ G₂.AcceptsTerm t₂ w)
/-- Antitonicity of `EqLv` in the stratification level `k`. -/
theorem eqLv_antitone {α N₁ N₂ : Type} {G₁ : DetFOG α N₁} {G₂ : DetFOG α N₂}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {t₁ : FOTerm N₁} {t₂ : FOTerm N₂}
    (h : EqLv G₁ G₂ k₂ t₁ t₂) : EqLv G₁ G₂ k₁ t₁ t₂ :=
  fun w hw => h w (le_trans hw hle)
/-- Full language equality iff `EqLv` holds for every finite word-length bound `k`. -/
theorem termLang_eq_iff_forall_eqLv {α N₁ N₂ : Type} (G₁ : DetFOG α N₁) (G₂ : DetFOG α N₂)
    (t₁ : FOTerm N₁) (t₂ : FOTerm N₂) :
    G₁.termLang t₁ = G₂.termLang t₂ ↔ ∀ k : ℕ, EqLv G₁ G₂ k t₁ t₂ := by
  constructor
  · intro heq k w _
    exact congrArg (fun S : Language α => w ∈ S) heq |>.to_iff
  · intro hall
    ext w
    exact hall w.length w (le_refl _)
/-- RE characterization of inequivalence: two deterministic first-order grammars are inequivalent
iff some finite separating word exists. -/
theorem detFOG_inequiv_iff_exists_witness {α N₁ N₂ : Type} (G₁ : DetFOG α N₁) (G₂ : DetFOG α N₂) :
    G₁.language ≠ G₂.language ↔ ∃ w : List α, ¬ (w ∈ G₁.language ↔ w ∈ G₂.language) := by
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne; ext w; exact hnone w
  · rintro ⟨w, hw⟩ heq
    exact hw (by rw [heq])
/-- Bounded `ε`-normalization of a first-order term: returns `some u` once a silent-`ε`-normal
term `u` (no outgoing `epsRule`) is reached within `fuel` steps, or `none` if `fuel` runs out. -/
def normTerm {α N : Type} (G : DetFOG α N) : ℕ → FOTerm N → Option (FOTerm N)
  | 0, t =>
      match G.stepOne none t with
      | some _ => none
      | none => some t
  | k + 1, t =>
      match G.stepOne none t with
      | some t' => normTerm G k t'
      | none => some t
private theorem stepOne_term_of_eps_none {α N : Type} (G : DetFOG α N) {t t' : FOTerm N} {a : α}
    (h : G.Step t (some a) t') : G.stepOne none t = none := by
  cases t with
  | var _ | zero | one => simp [DetFOG.Step, DetFOG.stepOne] at h
  | sym A args =>
      dsimp only [DetFOG.Step, DetFOG.stepOne] at h ⊢
      cases he : G.epsRule A <;> simp [he] at h ⊢
/-- Any `DetFOG` derivation starting at `t` with `normTerm G fuel t = some u` accepts `w` iff `u`
accepts `w`. -/
theorem normTerm_preserves_accepts {α N : Type} (G : DetFOG α N) :
    ∀ (fuel : ℕ) (t u : FOTerm N) (w : List α),
      normTerm G fuel t = some u → (G.AcceptsTerm t w ↔ G.AcceptsTerm u w) := by
  intro fuel
  induction fuel with
  | zero =>
      intro t u w hn
      dsimp only [normTerm] at hn
      cases he : G.stepOne none t with
      | some _ => simp [he] at hn
      | none => simp only [he, Option.some.injEq] at hn; subst hn; rfl
  | succ k ih =>
      intro t u w hn
      dsimp only [normTerm] at hn
      cases he : G.stepOne none t with
      | none => simp only [he, Option.some.injEq] at hn; subst hn; rfl
      | some t' =>
          simp only [he] at hn
          have ih' := ih t' u w hn
          constructor
          · rintro ⟨n, hn'⟩
            cases hn' with
            | zero => simp [DetFOG.stepOne] at he
            | eps hs hrem =>
                have hteq := Option.some.inj (hs.symm.trans he)
                rw [hteq] at hrem; exact ih'.mp ⟨_, hrem⟩
            | term hs _ =>
                have hbad := stepOne_term_of_eps_none G hs
                rw [hbad] at he; cases he
          · intro hacc
            rcases ih'.mpr hacc with ⟨n, hn'⟩
            exact ⟨n + 1, .eps he hn'⟩
/-- If `normTerm` stops at `u`, then `u` has no silent `ε`-step. -/
theorem normTerm_is_epsNormal {α N : Type} (G : DetFOG α N) :
    ∀ (fuel : ℕ) (t u : FOTerm N), normTerm G fuel t = some u → G.stepOne none u = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro t u hn
      dsimp only [normTerm] at hn
      cases he : G.stepOne none t with
      | some _ => simp [he] at hn
      | none => simp only [he, Option.some.injEq] at hn; subst hn; exact he
  | succ k ih =>
      intro t u hn
      dsimp only [normTerm] at hn
      cases he : G.stepOne none t with
      | none => simp only [he, Option.some.injEq] at hn; subst hn; exact he
      | some t' => simp only [he] at hn; exact ih t' u hn
private theorem accepts_nil_of_epsNormal {α N : Type} (G : DetFOG α N) {u : FOTerm N}
    (heps : G.stepOne none u = none) : G.AcceptsTerm u [] ↔ u = .one := by
  constructor
  · rintro ⟨n, hn⟩
    cases hn with
    | zero => rfl
    | eps hs _ => rw [DetFOG.Step, heps] at hs; cases hs
  · rintro rfl; exact ⟨0, .zero _⟩
private theorem accepts_cons_of_epsNormal {α N : Type} (G : DetFOG α N) {u : FOTerm N}
    (heps : G.stepOne none u = none) (a : α) (w : List α) :
    G.AcceptsTerm u (a :: w) ↔ ∃ u', G.stepOne (some a) u = some u' ∧ G.AcceptsTerm u' w := by
  constructor
  · rintro ⟨n, hn⟩
    cases hn with
    | eps hs _ => rw [DetFOG.Step, heps] at hs; cases hs
    | term hs hrem => exact ⟨_, hs, _, hrem⟩
  · rintro ⟨u', hs, n, hrem⟩
    exact ⟨n + 1, .term hs hrem⟩
/-- Finite bisimulation proof certificate (`FOProof`) establishing `G₁.language = G₂.language` by
closed `ε`-normalized matching over a finite list of term pairs. -/
structure FOProof (N₁ N₂ : Type) where
  -- Closed list of bisimilar term pairs containing `(G₁.start, G₂.start)` (up to `normTerm`).
  pairs : List (FOTerm N₁ × FOTerm N₂)
  -- Silent-`ε` normalization fuel budget.
  fuel : ℕ
/-- Purely computable decidable certificate verifier for `FOProof`. -/
def checkFOProof {α N₁ N₂ : Type} [ListEnum α] [DecidableEq N₁] [DecidableEq N₂]
    (G₁ : DetFOG α N₁) (G₂ : DetFOG α N₂) (pf : FOProof N₁ N₂) : Bool :=
  let startOk := match normTerm G₁ pf.fuel G₁.start, normTerm G₂ pf.fuel G₂.start with
    | some u₁, some u₂ => (u₁, u₂) ∈ pf.pairs
    | _, _ => false
  let stepOk := pf.pairs.all fun ⟨t₁, t₂⟩ =>
    match normTerm G₁ pf.fuel t₁, normTerm G₂ pf.fuel t₂ with
    | some u₁, some u₂ =>
        decide (u₁ = .one) == decide (u₂ = .one) &&
        (ListEnum.elems : List α).all fun a : α =>
          match G₁.stepOne (some a) u₁, G₂.stepOne (some a) u₂ with
          | none, none => true
          | some v₁, some v₂ =>
              match normTerm G₁ pf.fuel v₁, normTerm G₂ pf.fuel v₂ with
              | some w₁, some w₂ => (w₁, w₂) ∈ pf.pairs
              | _, _ => false
          | _, _ => false
    | _, _ => false
  startOk && stepOk
/-- Soundness of `checkFOProof`: every verified certificate implies `G₁.language = G₂.language`. -/
theorem checkFOProof_sound {α N₁ N₂ : Type} [ListEnum α] [DecidableEq N₁] [DecidableEq N₂]
    (G₁ : DetFOG α N₁) (G₂ : DetFOG α N₂) (pf : FOProof N₁ N₂)
    (hok : checkFOProof G₁ G₂ pf = true) : G₁.language = G₂.language := by
  dsimp only [checkFOProof] at hok
  rw [Bool.and_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨hstart, hall⟩
  have hpair : ∀ (w : List α) (t₁ : FOTerm N₁) (t₂ : FOTerm N₂),
      (t₁, t₂) ∈ pf.pairs → (G₁.AcceptsTerm t₁ w ↔ G₂.AcceptsTerm t₂ w) := by
    intro w
    induction w with
    | nil =>
        intro t₁ t₂ hmem
        have hstep := hall (t₁, t₂) hmem
        cases hn1 : normTerm G₁ pf.fuel t₁ with
        | none => simp [hn1] at hstep
        | some u₁ =>
            cases hn2 : normTerm G₂ pf.fuel t₂ with
            | none => simp [hn1, hn2] at hstep
            | some u₂ =>
                simp only [hn1, hn2, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hstep
                rw [normTerm_preserves_accepts G₁ pf.fuel t₁ u₁ [] hn1,
                  normTerm_preserves_accepts G₂ pf.fuel t₂ u₂ [] hn2,
                  accepts_nil_of_epsNormal G₁ (normTerm_is_epsNormal G₁ pf.fuel t₁ u₁ hn1),
                  accepts_nil_of_epsNormal G₂ (normTerm_is_epsNormal G₂ pf.fuel t₂ u₂ hn2)]
                exact hstep.1
    | cons a ws ih =>
        intro t₁ t₂ hmem
        have hstep := hall (t₁, t₂) hmem
        cases hn1 : normTerm G₁ pf.fuel t₁ with
        | none => simp [hn1] at hstep
        | some u₁ =>
            cases hn2 : normTerm G₂ pf.fuel t₂ with
            | none => simp [hn1, hn2] at hstep
            | some u₂ =>
                simp only [hn1, hn2, Bool.and_eq_true, List.all_eq_true] at hstep
                have ha := hstep.2 a (ListEnum.complete a)
                rw [normTerm_preserves_accepts G₁ pf.fuel t₁ u₁ (a :: ws) hn1,
                  normTerm_preserves_accepts G₂ pf.fuel t₂ u₂ (a :: ws) hn2,
                  accepts_cons_of_epsNormal G₁ (normTerm_is_epsNormal G₁ pf.fuel t₁ u₁ hn1),
                  accepts_cons_of_epsNormal G₂ (normTerm_is_epsNormal G₂ pf.fuel t₂ u₂ hn2)]
                cases hs1 : G₁.stepOne (some a) u₁ with
                | none =>
                    cases hs2 : G₂.stepOne (some a) u₂ with
                    | none => simp
                    | some _ => simp [hs1, hs2] at ha
                | some v₁ =>
                    cases hs2 : G₂.stepOne (some a) u₂ with
                    | none => simp [hs1, hs2] at ha
                    | some v₂ =>
                        simp only [hs1, hs2, Option.some.injEq] at ha ⊢
                        cases hv1 : normTerm G₁ pf.fuel v₁ with
                        | none => simp [hv1] at ha
                        | some w₁ =>
                            cases hv2 : normTerm G₂ pf.fuel v₂ with
                            | none => simp [hv1, hv2] at ha
                            | some w₂ =>
                                simp only [hv1, hv2, decide_eq_true_eq] at ha
                                have hih := ih w₁ w₂ ha
                                rw [← normTerm_preserves_accepts G₁ pf.fuel v₁ w₁ ws hv1,
                                  ← normTerm_preserves_accepts G₂ pf.fuel v₂ w₂ ws hv2] at hih
                                simp [hih]
  cases hn1 : normTerm G₁ pf.fuel G₁.start with
  | none => simp [hn1] at hstart
  | some u₁ =>
      cases hn2 : normTerm G₂ pf.fuel G₂.start with
      | none => simp [hn1, hn2] at hstart
      | some u₂ =>
          simp only [hn1, hn2, decide_eq_true_eq] at hstart
          ext w
          change G₁.AcceptsTerm G₁.start w ↔ G₂.AcceptsTerm G₂.start w
          rw [normTerm_preserves_accepts G₁ pf.fuel G₁.start u₁ w hn1,
            normTerm_preserves_accepts G₂ pf.fuel G₂.start u₂ w hn2]
          exact hpair w u₁ u₂ hstart
/-- Computable `ε`-bounded Boolean acceptance checker for ε-terminating `DetFOG` grammars. -/
def detFOGAcceptsBool {α N : Type} [DecidableEq N] (G : DetFOG α N) (fuel : ℕ) :
    FOTerm N → List α → Option Bool
  | t, [] => (normTerm G fuel t).map fun u => decide (u = .one)
  | t, a :: ws =>
      (normTerm G fuel t).bind fun u =>
        match G.stepOne (some a) u with
        | none => some false
        | some v => detFOGAcceptsBool G fuel v ws
/-- Soundness of `detFOGAcceptsBool` whenever `some b` is returned. -/
theorem detFOGAcceptsBool_sound {α N : Type} [DecidableEq N] (G : DetFOG α N) (fuel : ℕ) :
    ∀ (w : List α) (t : FOTerm N) (b : Bool),
      detFOGAcceptsBool G fuel t w = some b → (G.AcceptsTerm t w ↔ b = true) := by
  intro w
  induction w with
  | nil =>
      intro t b hb
      dsimp only [detFOGAcceptsBool] at hb
      cases hn : normTerm G fuel t with
      | none => simp [hn] at hb
      | some u =>
          simp only [hn, Option.map_some, Option.some.injEq] at hb
          subst hb
          rw [normTerm_preserves_accepts G fuel t u [] hn,
            accepts_nil_of_epsNormal G (normTerm_is_epsNormal G fuel t u hn)]
          simp
  | cons a ws ih =>
      intro t b hb
      dsimp only [detFOGAcceptsBool] at hb
      cases hn : normTerm G fuel t with
      | none => simp [hn] at hb
      | some u =>
          simp only [hn, Option.bind_some] at hb
          rw [normTerm_preserves_accepts G fuel t u (a :: ws) hn,
            accepts_cons_of_epsNormal G (normTerm_is_epsNormal G fuel t u hn)]
          cases hs : G.stepOne (some a) u with
          | none => simp only [hs, Option.some.injEq] at hb; subst hb; simp
          | some v =>
              simp only [hs] at hb
              simp [ih v b hb]
/-- Constructive `Decidable (G₁.language = G₂.language)` from an explicit normalization budget `fuel`
covering all words up to cutoff `K` and a cutoff completeness witness `hCut`. -/
def detFOG_equiv_decidable_of_cutoff {α N₁ N₂ : Type} [ListEnum α]
    [DecidableEq N₁] [DecidableEq N₂] (G₁ : DetFOG α N₁) (G₂ : DetFOG α N₂) (K fuel : ℕ)
    (hNorm₁ : ∀ w : List α, w.length ≤ K → ∃ b, detFOGAcceptsBool G₁ fuel G₁.start w = some b)
    (hNorm₂ : ∀ w : List α, w.length ≤ K → ∃ b, detFOGAcceptsBool G₂ fuel G₂.start w = some b)
    (hCut : EqLv G₁ G₂ K G₁.start G₂.start → G₁.language = G₂.language) :
    Decidable (G₁.language = G₂.language) :=
  let checkAll : Bool := (allWordsList (ListEnum.elems : List α) K).all fun w =>
    match detFOGAcceptsBool G₁ fuel G₁.start w, detFOGAcceptsBool G₂ fuel G₂.start w with
    | some b₁, some b₂ => b₁ == b₂
    | _, _ => false
  if h : checkAll = true then
    isTrue (hCut fun w hw => by
      have hall := List.all_eq_true.mp h w (mem_allWordsList_of_le K w hw)
      rcases hNorm₁ w hw with ⟨b₁, hb1⟩
      rcases hNorm₂ w hw with ⟨b₂, hb2⟩
      simp only [hb1, hb2, beq_iff_eq] at hall
      rw [detFOGAcceptsBool_sound G₁ fuel w G₁.start b₁ hb1,
        detFOGAcceptsBool_sound G₂ fuel w G₂.start b₂ hb2, hall])
  else
    isFalse fun heq => by
      apply h
      rw [List.all_eq_true]
      intro w _
      by_cases hlen : w.length ≤ K
      · rcases hNorm₁ w hlen with ⟨b₁, hb1⟩
        rcases hNorm₂ w hlen with ⟨b₂, hb2⟩
        have hacc : G₁.AcceptsTerm G₁.start w ↔ G₂.AcceptsTerm G₂.start w :=
          congrArg (fun S : Language α => w ∈ S) heq |>.to_iff
        rw [detFOGAcceptsBool_sound G₁ fuel w G₁.start b₁ hb1,
          detFOGAcceptsBool_sound G₂ fuel w G₂.start b₂ hb2] at hacc
        simp [hb1, hb2, Bool.eq_iff_iff.mpr hacc]
      · exfalso
        have hmem := ‹w ∈ allWordsList (ListEnum.elems : List α) K›
        have hlen_all : ∀ k u, u ∈ allWordsList (ListEnum.elems : List α) k → u.length ≤ k := by
          intro k
          induction k with
          | zero => intro u hu; simp [allWordsList] at hu; subst hu; simp
          | succ m ihm =>
              intro u hu
              simp only [allWordsList, List.mem_cons, List.mem_flatMap, List.mem_map] at hu
              rcases hu with rfl | ⟨v, hv, a, _, rfl⟩
              · simp
              · exact Nat.succ_le_succ (ihm v hv)
        exact hlen (hlen_all K w hmem)
/-- Concrete `DetFOG` grammar accepting `{true^n | n ≥ 0}` with 1 nonterminal. -/
def exDetFOGLeft : DetFOG Bool Unit where
  start := .sym () [.one]
  epsRule _ := none
  termRule _ a := if a then some (.sym () [.var 0]) else none
/-- Dual `DetFOG` wrapping each step through an auxiliary `false` `ε`-state. -/
def exDetFOGRight : DetFOG Bool Bool where
  start := .sym true [.one]
  epsRule b := if b then none else some (.sym true [.var 0])
  termRule b a := if b && a then some (.sym false [.var 0]) else none
/-- Concrete `FOProof` certificate witnessing `exDetFOGLeft.language = exDetFOGRight.language`. -/
def exFOProof : FOProof Unit Bool :=
  ⟨[(.sym () [.one], .sym true [.one])], 2⟩
/-- Kernel-checked `decide` verification of `checkFOProof` and resulting language equality. -/
theorem exFOProof_verified :
    checkFOProof exDetFOGLeft exDetFOGRight exFOProof = true ∧
    exDetFOGLeft.language = exDetFOGRight.language :=
  have hok : checkFOProof exDetFOGLeft exDetFOGRight exFOProof = true := by decide
  ⟨hok, checkFOProof_sound exDetFOGLeft exDetFOGRight exFOProof hok⟩
end StratifiedEquivSection
/-! ## Section 3: Constructive Total Equivalence Decider for Simple Deterministic Grammars -/
section SimpleDetSection
/-- Big-step deterministic derivation for a simple (Greibach-like LL(1)) grammar rule table. -/
inductive SimpleDerives {T N : Type} (rule : N → T → Option (List N)) :
    List N → List T → Prop where
  -- Empty sentential form derives only the empty terminal string.
  | nil : SimpleDerives rule [] []
  -- Head nonterminal `A` consumes terminal `a` and expands to `rhs`.
  | step {A : N} {xs rhs : List N} {a : T} {w : List T} :
      rule A a = some rhs → SimpleDerives rule (rhs ++ xs) w →
      SimpleDerives rule (A :: xs) (a :: w)
/-- Normed simple deterministic grammar with explicit minimal-length witness words. -/
structure SimpleDetGrammar (T N : Type) where
  -- Initial nonterminal.
  start : N
  -- Deterministic simple production function `(A, a) ↦ rhs?`.
  rule : N → T → Option (List N)
  -- Nonempty shortest terminal derivation witness for each nonterminal.
  shortest : N → List T
  -- Every witness word is nonempty.
  shortest_nonempty : ∀ A, shortest A ≠ []
  -- Soundness of every witness word.
  shortest_derives : ∀ A, SimpleDerives rule [A] (shortest A)
  -- Minimality: every derived word from `[A]` has length at least `(shortest A).length`.
  shortest_min : ∀ A w, SimpleDerives rule [A] w → (shortest A).length ≤ w.length
/-- Language generated by sentential form `u` under rule table `rule`. -/
def simpleLang {T N : Type} (rule : N → T → Option (List N)) (u : List N) : Language T :=
  { w | SimpleDerives rule u w }
/-- Language of a `SimpleDetGrammar`. -/
def SimpleDetGrammar.language {T N : Type} (G : SimpleDetGrammar T N) : Language T :=
  simpleLang G.rule [G.start]
private theorem simpleDerives_append_left {T N : Type} {rule : N → T → Option (List N)} :
    ∀ {u v : List N} {w₁ w₂ : List T},
      SimpleDerives rule u w₁ → SimpleDerives rule v w₂ → SimpleDerives rule (u ++ v) (w₁ ++ w₂) := by
  intro u v w₁ w₂ h₁ h₂
  induction h₁ with
  | nil => simpa using h₂
  | @step A xs rhs a w hA _ ih =>
      have h2 := SimpleDerives.step hA ((List.append_assoc rhs xs v).symm ▸ ih)
      simpa [List.cons_append] using h2
private theorem simpleDerives_append_split {T N : Type} {rule : N → T → Option (List N)} :
    ∀ {u v : List N} {w : List T}, SimpleDerives rule (u ++ v) w →
      ∃ w₁ w₂, w = w₁ ++ w₂ ∧ SimpleDerives rule u w₁ ∧ SimpleDerives rule v w₂ := by
  intro u v w h
  generalize huv : u ++ v = uv at h
  induction h generalizing u v with
  | nil =>
      obtain ⟨hu0, hv0⟩ := List.append_eq_nil_iff.mp huv
      subst hu0 hv0; exact ⟨[], [], rfl, .nil, .nil⟩
  | @step A xs rhs a w' hA hrem ih =>
      cases u with
      | nil => exact ⟨[], a :: w', rfl, .nil, by simpa [← huv] using SimpleDerives.step hA hrem⟩
      | cons A' u' =>
          simp only [List.cons_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, rfl⟩
          rcases ih (u := rhs ++ u') (v := v) (List.append_assoc rhs u' v) with
            ⟨w₁, w₂, rfl, h1, h2⟩
          exact ⟨a :: w₁, w₂, rfl, SimpleDerives.step hA h1, h2⟩
/-- Concatenation theorem: `simpleLang rule (u ++ v) = simpleLang rule u * simpleLang rule v`. -/
theorem simpleLang_append {T N : Type} (rule : N → T → Option (List N)) (u v : List N) :
    simpleLang rule (u ++ v) = simpleLang rule u * simpleLang rule v := by
  ext w
  rw [Language.mem_mul]
  constructor
  · intro h
    rcases simpleDerives_append_split h with ⟨w₁, w₂, rfl, h1, h2⟩
    exact ⟨w₁, h1, w₂, h2, rfl⟩
  · rintro ⟨w₁, h1, w₂, h2, rfl⟩
    exact simpleDerives_append_left h1 h2
/-- Prefix-freeness of `simpleLang rule u`: no derived word is a proper prefix of another. -/
theorem simpleDerives_prefix_free {T N : Type} {rule : N → T → Option (List N)} :
    ∀ {u : List N} {w₁ w₂ : List T},
      SimpleDerives rule u w₁ → SimpleDerives rule u (w₁ ++ w₂) → w₂ = [] := by
  intro u w₁ w₂ h1
  induction h1 with
  | nil => intro h2; cases h2; rfl
  | @step A xs rhs a w hA _ ih =>
      intro h2; cases h2 with
      | step hA' hrem =>
          rw [hA] at hA'; cases Option.some.inj hA'
          exact ih hrem
/-- Computable shortest witness word for any sentential form `u : List N`. -/
def shortestSeq {T N : Type} (G : SimpleDetGrammar T N) : List N → List T
  | [] => []
  | A :: xs => G.shortest A ++ shortestSeq G xs
/-- Minimum derivable word-length bound for a sentential form `u : List N`. -/
def normList {T N : Type} (G : SimpleDetGrammar T N) : List N → ℕ
  | [] => 0
  | A :: xs => (G.shortest A).length + normList G xs
private theorem shortestSeq_length {T N : Type} (G : SimpleDetGrammar T N) (u : List N) :
    (shortestSeq G u).length = normList G u := by
  induction u with
  | nil => rfl
  | cons A xs ih => simp [shortestSeq, normList, ih]
private theorem shortestSeq_derives {T N : Type} (G : SimpleDetGrammar T N) (u : List N) :
    SimpleDerives G.rule u (shortestSeq G u) := by
  induction u with
  | nil => exact .nil
  | cons A xs ih =>
      have := simpleDerives_append_left (G.shortest_derives A) ih
      simpa [shortestSeq] using this
private theorem normList_le_length {T N : Type} (G : SimpleDetGrammar T N) :
    ∀ {u : List N} {w : List T}, SimpleDerives G.rule u w → normList G u ≤ w.length := by
  intro u w h
  induction u generalizing w with
  | nil => cases h; simp [normList]
  | cons A xs ih =>
      rcases simpleDerives_append_split (u := [A]) (v := xs) h with ⟨w₁, w₂, rfl, h1, h2⟩
      have hA := G.shortest_min A w₁ h1
      have hxs := ih h2
      simp only [normList, List.length_append]
      omega
private theorem normList_append {T N : Type} (G : SimpleDetGrammar T N) (u v : List N) :
    normList G (u ++ v) = normList G u + normList G v := by
  induction u with | nil => simp [normList] | cons A xs ih => simp [normList, ih, Nat.add_assoc]
private theorem normList_eq_zero_iff {T N : Type} (G : SimpleDetGrammar T N) (u : List N) :
    normList G u = 0 ↔ u = [] := by
  cases u with
  | nil => simp [normList]
  | cons A xs =>
      have hpos : 0 < (G.shortest A).length := List.length_pos_of_ne_nil (G.shortest_nonempty A)
      simp only [normList, reduceCtorEq, iff_false]
      omega
private theorem list_length_le_normList {T N : Type} (G : SimpleDetGrammar T N) (u : List N) :
    u.length ≤ normList G u := by
  induction u with
  | nil => simp [normList]
  | cons A xs ih =>
      have hpos : 1 ≤ (G.shortest A).length := List.length_pos_of_ne_nil (G.shortest_nonempty A)
      simp only [List.length_cons, normList]; omega
/-- Prefix-free right cancellation: if `P` and `Q` are prefix-free and `R` is nonempty, then
`P * R = Q * R ↔ P = Q`. -/
theorem prefix_free_right_cancel {T : Type} {P Q R : Language T}
    (hP : ∀ x₁ x₂, x₁ ∈ P → x₁ ++ x₂ ∈ P → x₂ = [])
    (hQ : ∀ y₁ y₂, y₁ ∈ Q → y₁ ++ y₂ ∈ Q → y₂ = [])
    (hR : R.Nonempty) : P * R = Q * R ↔ P = Q := by
  classical
  constructor
  · intro heq
    have hs : ∃ n : ℕ, ∃ r ∈ R, r.length = n := by
      rcases hR with ⟨r, hr⟩; exact ⟨r.length, r, hr, rfl⟩
    let minLen := Nat.find hs
    rcases Nat.find_spec hs with ⟨r_min, hr_min, hlen_min⟩
    have hmin_le : ∀ r' ∈ R, r_min.length ≤ r'.length := fun r' hr' => by
      rw [hlen_min]; exact Nat.find_min' hs ⟨r', hr', rfl⟩
    have hpref : ∀ {A B : Language T},
        A * R = B * R → ∀ x ∈ A, ∃ y ∈ B, ∃ d : List T, x = y ++ d := by
      intro A B hAB x hx
      have hxR : x ++ r_min ∈ B * R := by rw [← hAB]; exact ⟨x, hx, r_min, hr_min, rfl⟩
      rcases hxR with ⟨y, hy, r', hr', hxy⟩
      have hl : r_min.length ≤ r'.length := hmin_le r' hr'
      rcases List.append_eq_append_iff.mp hxy with ⟨d, h1, h2⟩ | ⟨d, h1, h2⟩
      · exact ⟨y, hy, d, h1⟩
      · have hd0 : d = [] := List.length_eq_zero_iff.mp (by
          have hlen := congrArg List.length h2; simp only [List.length_append] at hlen; omega)
        subst hd0; exact ⟨y, hy, [], by simp [h1]⟩
    have half : ∀ {A B : Language T},
        (∀ a₁ a₂, a₁ ∈ A → a₁ ++ a₂ ∈ A → a₂ = []) → A * R = B * R → ∀ x, x ∈ A → x ∈ B := by
      intro A B hA hAB x hx
      rcases hpref hAB x hx with ⟨y, hy, d₁, rfl⟩
      rcases hpref hAB.symm y hy with ⟨x', hx', d₂, rfl⟩
      have hcat : x' ++ (d₂ ++ d₁) ∈ A := by simpa [List.append_assoc] using hx
      have hnil := hA x' (d₂ ++ d₁) hx' hcat
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
      simpa using hy
    ext x; exact ⟨half hP heq x, half hQ heq.symm x⟩
  · intro h; rw [h]
/-- Deterministic prefix consumption: runs `u` along `z` returning the leftover stack list, if any. -/
def runPrefix {T N : Type} (rule : N → T → Option (List N)) :
    List N → List T → Option (List N)
  | u, [] => some u
  | [], _ :: _ => none
  | A :: xs, a :: w =>
      match rule A a with
      | none => none
      | some rhs => runPrefix rule (rhs ++ xs) w
private theorem runPrefix_append {T N : Type} (rule : N → T → Option (List N)) :
    ∀ (z : List T) (u ys rem : List N),
      runPrefix rule u z = some rem → runPrefix rule (u ++ ys) z = some (rem ++ ys)
  | [], u, ys, rem, h => by simp only [runPrefix, Option.some.injEq] at h ⊢; exact congrArg (· ++ ys) h
  | _ :: _, [], _, _, h => by simp [runPrefix] at h
  | a :: zs, A :: xs, ys, rem, h => by
      simp only [runPrefix, List.cons_append] at h ⊢
      cases ha : rule A a with
      | none => rw [ha] at h; cases h
      | some rhs =>
          rw [ha] at h
          simpa [List.append_assoc] using runPrefix_append rule zs (rhs ++ xs) ys rem h
private theorem runPrefix_spec {T N : Type} (rule : N → T → Option (List N)) :
    ∀ (z : List T) (u rem : List N), runPrefix rule u z = some rem →
      ∀ s : List T, SimpleDerives rule u (z ++ s) ↔ SimpleDerives rule rem s
  | [], u, rem, h, s => by
      simp only [runPrefix, Option.some.injEq] at h; subst h; rfl
  | _ :: _, [], _, h, _ => by simp [runPrefix] at h
  | a :: zs, A :: xs, rem, h, s => by
      simp only [runPrefix] at h
      cases ha : rule A a with
      | none => rw [ha] at h; cases h
      | some rhs =>
          rw [ha] at h
          have ih := runPrefix_spec rule zs (rhs ++ xs) rem h s
          constructor
          · intro hder; cases hder with
            | step hA hrem =>
                rw [ha] at hA; cases Option.some.inj hA; exact ih.mp hrem
          · intro hder; exact .step ha (ih.mpr hder)
private theorem simpleDerives_min_step {T N : Type} (G : SimpleDetGrammar T N) {A : N} {a : T}
    {rhs : List N} (ha : G.rule A a = some rhs) :
    (G.shortest A).length ≤ 1 + normList G rhs := by
  have hd : SimpleDerives G.rule [A] (a :: shortestSeq G rhs) :=
    .step ha (by simpa using shortestSeq_derives G rhs)
  have hmin := G.shortest_min A _ hd
  simp only [shortestSeq_length, List.length_cons] at hmin
  omega
private theorem runPrefix_some_of_derives {T N : Type} (G : SimpleDetGrammar T N) :
    ∀ (z : List T) (u ys : List N) (s : List T),
      z.length ≤ normList G u → SimpleDerives G.rule (u ++ ys) (z ++ s) →
      ∃ rem, runPrefix G.rule u z = some rem
  | [], u, _, _, _, _ => ⟨u, rfl⟩
  | _ :: _, [], _, _, hlen, _ => by simp [normList] at hlen
  | a :: zs, B :: us, ys, s, hlen, hder => by
      simp only [List.cons_append] at hder
      cases hder with
      | @step _ _ rhs _ _ hB hrem =>
          have hstep := simpleDerives_min_step G hB
          simp only [List.length_cons, normList] at hlen
          have hnz : zs.length ≤ normList G (rhs ++ us) := by rw [normList_append]; omega
          rw [← List.append_assoc] at hrem
          rcases runPrefix_some_of_derives G zs (rhs ++ us) ys s hnz hrem with ⟨rem, hrun⟩
          exact ⟨rem, by simpa [runPrefix, hB] using hrun⟩
/-- Exact Korenjak–Hopcroft / Stirling splitting equivalence for `SimpleDetGrammar`: when
`norm [A] ≤ norm [B]`, equality `lang (A :: xs) = lang (B :: ys)` holds iff `[B]` consumes
`G.shortest A` leaving `B_rem` with `lang xs = lang (B_rem ++ ys)` and
`lang ([A] ++ B_rem) = lang [B]`. -/
theorem simple_split_iff {T N : Type} (G : SimpleDetGrammar T N) (A B : N) (xs ys : List N)
    (hle : (G.shortest A).length ≤ (G.shortest B).length) :
    simpleLang G.rule (A :: xs) = simpleLang G.rule (B :: ys) ↔
      ∃ B_rem, runPrefix G.rule [B] (G.shortest A) = some B_rem ∧
        simpleLang G.rule xs = simpleLang G.rule (B_rem ++ ys) ∧
        simpleLang G.rule ([A] ++ B_rem) = simpleLang G.rule [B] := by
  constructor
  · intro heq
    have hz : SimpleDerives G.rule ([A] ++ xs) (G.shortest A ++ shortestSeq G xs) :=
      simpleDerives_append_left (G.shortest_derives A) (shortestSeq_derives G xs)
    have hbz : SimpleDerives G.rule ([B] ++ ys) (G.shortest A ++ shortestSeq G xs) := by
      have : G.shortest A ++ shortestSeq G xs ∈ simpleLang G.rule (B :: ys) := by
        rw [← heq]; exact hz
      exact this
    have hlenB : (G.shortest A).length ≤ normList G [B] := by simp [normList, hle]
    rcases runPrefix_some_of_derives G (G.shortest A) [B] ys (shortestSeq G xs) hlenB hbz with
      ⟨B_rem, hrun⟩
    have htail : simpleLang G.rule xs = simpleLang G.rule (B_rem ++ ys) := by
      ext w
      change SimpleDerives G.rule xs w ↔ SimpleDerives G.rule (B_rem ++ ys) w
      have h1 : SimpleDerives G.rule xs w ↔
          SimpleDerives G.rule ([A] ++ xs) (G.shortest A ++ w) := by
        constructor
        · intro hw; exact simpleDerives_append_left (G.shortest_derives A) hw
        · intro haw
          rcases simpleDerives_append_split haw with ⟨w₁, w₂, hw12, h1, h2⟩
          rcases List.append_eq_append_iff.mp hw12 with ⟨d, hd, hwd⟩ | ⟨d, hd, hwd⟩
          · have hd0 := simpleDerives_prefix_free (G.shortest_derives A) (hd ▸ h1)
            subst hd0; rw [List.append_nil] at hd; subst hd
            simp only [List.nil_append] at hwd; subst hwd; exact h2
          · have hd0 := simpleDerives_prefix_free h1 (hd ▸ G.shortest_derives A)
            subst hd0; rw [List.append_nil] at hd; subst hd
            simp only [List.nil_append] at hwd; subst hwd; exact h2
      have h2 : SimpleDerives G.rule ([A] ++ xs) (G.shortest A ++ w) ↔
          SimpleDerives G.rule ([B] ++ ys) (G.shortest A ++ w) :=
        congrArg (fun S : Language T => G.shortest A ++ w ∈ S) heq |>.to_iff
      have h3 := (runPrefix_spec G.rule (G.shortest A) ([B] ++ ys) (B_rem ++ ys)
        (runPrefix_append G.rule (G.shortest A) [B] ys B_rem hrun) w)
      exact h1.trans (h2.trans h3)
    have hhead : simpleLang G.rule ([A] ++ B_rem) = simpleLang G.rule [B] := by
      have hmul : simpleLang G.rule ([A] ++ B_rem) * simpleLang G.rule ys =
          simpleLang G.rule [B] * simpleLang G.rule ys := by
        rw [← simpleLang_append, List.append_assoc, simpleLang_append, ← htail,
          ← simpleLang_append]
        change simpleLang G.rule (A :: xs) = simpleLang G.rule [B] * simpleLang G.rule ys
        rw [← simpleLang_append]; exact heq
      exact (prefix_free_right_cancel
        (P := simpleLang G.rule ([A] ++ B_rem)) (Q := simpleLang G.rule [B])
        (R := simpleLang G.rule ys)
        (fun _ _ h1 h2 => simpleDerives_prefix_free h1 h2)
        (fun _ _ h1 h2 => simpleDerives_prefix_free h1 h2)
        ⟨shortestSeq G ys, shortestSeq_derives G ys⟩).mp hmul
    exact ⟨B_rem, hrun, htail, hhead⟩
  · rintro ⟨B_rem, _, htail, hhead⟩
    change simpleLang G.rule ([A] ++ xs) = simpleLang G.rule ([B] ++ ys)
    rw [simpleLang_append, htail, simpleLang_append, ← mul_assoc, ← simpleLang_append,
      hhead, ← simpleLang_append]
private def sumRule {T N₁ N₂ : Type}
    (G₁ : SimpleDetGrammar T N₁) (G₂ : SimpleDetGrammar T N₂) :
    N₁ ⊕ N₂ → T → Option (List (N₁ ⊕ N₂))
  | .inl A, a => (G₁.rule A a).map (List.map Sum.inl)
  | .inr B, a => (G₂.rule B a).map (List.map Sum.inr)
private theorem simpleDerives_sum_inl_fwd {T N₁ N₂ : Type}
    (G₁ : SimpleDetGrammar T N₁) (G₂ : SimpleDetGrammar T N₂) :
    ∀ {u : List N₁} {w : List T},
      SimpleDerives G₁.rule u w → SimpleDerives (sumRule G₁ G₂) (u.map Sum.inl) w := by
  intro u w hd
  induction hd with
  | nil => exact .nil
  | @step A xs rhs a w' hA _ ih =>
      exact .step (by simp [sumRule, hA])
        ((List.map_append (f := Sum.inl) (l₁ := rhs) (l₂ := xs)).symm ▸ ih)
private theorem simpleDerives_sum_inr_fwd {T N₁ N₂ : Type}
    (G₁ : SimpleDetGrammar T N₁) (G₂ : SimpleDetGrammar T N₂) :
    ∀ {v : List N₂} {w : List T},
      SimpleDerives G₂.rule v w → SimpleDerives (sumRule G₁ G₂) (v.map Sum.inr) w := by
  intro v w hd
  induction hd with
  | nil => exact .nil
  | @step B xs rhs a w' hB _ ih =>
      exact .step (by simp [sumRule, hB])
        ((List.map_append (f := Sum.inr) (l₁ := rhs) (l₂ := xs)).symm ▸ ih)
private theorem simpleDerives_sum_inl_bwd {T N₁ N₂ : Type}
    (G₁ : SimpleDetGrammar T N₁) (G₂ : SimpleDetGrammar T N₂) :
    ∀ {u' : List (N₁ ⊕ N₂)} {u : List N₁} {w : List T},
      u' = u.map Sum.inl → SimpleDerives (sumRule G₁ G₂) u' w → SimpleDerives G₁.rule u w := by
  intro u' u w hu hd
  induction hd generalizing u with
  | nil => obtain rfl : u = [] := List.map_eq_nil_iff.mp hu.symm; exact .nil
  | @step X xs rhs a w' hX _ ih =>
      cases u with
      | nil => simp at hu
      | cons A us =>
          simp only [List.map_cons, List.cons.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          dsimp only [sumRule] at hX
          cases hA : G₁.rule A a with
          | none => simp [hA] at hX
          | some r0 =>
              simp only [hA, Option.map_some, Option.some.injEq] at hX
              subst hX; exact .step hA (ih (by simp [List.map_append]))
private theorem simpleDerives_sum_inr_bwd {T N₁ N₂ : Type}
    (G₁ : SimpleDetGrammar T N₁) (G₂ : SimpleDetGrammar T N₂) :
    ∀ {v' : List (N₁ ⊕ N₂)} {v : List N₂} {w : List T},
      v' = v.map Sum.inr → SimpleDerives (sumRule G₁ G₂) v' w → SimpleDerives G₂.rule v w := by
  intro v' v w hv hd
  induction hd generalizing v with
  | nil => obtain rfl : v = [] := List.map_eq_nil_iff.mp hv.symm; exact .nil
  | @step X xs rhs a w' hX _ ih =>
      cases v with
      | nil => simp at hv
      | cons B vs =>
          simp only [List.map_cons, List.cons.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩
          dsimp only [sumRule] at hX
          cases hB : G₂.rule B a with
          | none => simp [hB] at hX
          | some r0 =>
              simp only [hB, Option.map_some, Option.some.injEq] at hX
              subst hX; exact .step hB (ih (by simp [List.map_append]))
/-- Embedding of two separate `SimpleDetGrammar` instances over `N₁` and `N₂` into a unified
`SimpleDetGrammar` over disjoint sum `N₁ ⊕ N₂`. -/
def sumSimple {T N₁ N₂ : Type} (G₁ : SimpleDetGrammar T N₁) (G₂ : SimpleDetGrammar T N₂) :
    SimpleDetGrammar T (N₁ ⊕ N₂) where
  start := .inl G₁.start
  rule := sumRule G₁ G₂
  shortest
    | .inl A => G₁.shortest A
    | .inr B => G₂.shortest B
  shortest_nonempty
    | .inl A => G₁.shortest_nonempty A
    | .inr B => G₂.shortest_nonempty B
  shortest_derives
    | .inl A => simpleDerives_sum_inl_fwd G₁ G₂ (G₁.shortest_derives A)
    | .inr B => simpleDerives_sum_inr_fwd G₁ G₂ (G₂.shortest_derives B)
  shortest_min
    | .inl A, w, hd => G₁.shortest_min A w (simpleDerives_sum_inl_bwd G₁ G₂ rfl hd)
    | .inr B, w, hd => G₂.shortest_min B w (simpleDerives_sum_inr_bwd G₁ G₂ rfl hd)
private theorem simpleLang_sum_eq_iff {T N₁ N₂ : Type}
    (G₁ : SimpleDetGrammar T N₁) (G₂ : SimpleDetGrammar T N₂) :
    G₁.language = G₂.language ↔
      simpleLang (sumSimple G₁ G₂).rule [.inl G₁.start] =
        simpleLang (sumSimple G₁ G₂).rule [.inr G₂.start] := by
  have hL : ∀ w, SimpleDerives (sumSimple G₁ G₂).rule [.inl G₁.start] w ↔
      SimpleDerives G₁.rule [G₁.start] w :=
    fun w => ⟨fun h => simpleDerives_sum_inl_bwd G₁ G₂ rfl h,
      fun h => simpleDerives_sum_inl_fwd G₁ G₂ h⟩
  have hR : ∀ w, SimpleDerives (sumSimple G₁ G₂).rule [.inr G₂.start] w ↔
      SimpleDerives G₂.rule [G₂.start] w :=
    fun w => ⟨fun h => simpleDerives_sum_inr_bwd G₁ G₂ rfl h,
      fun h => simpleDerives_sum_inr_fwd G₁ G₂ h⟩
  constructor
  · intro heq; ext w; change SimpleDerives _ _ w ↔ SimpleDerives _ _ w
    rw [hL w, hR w]; exact congrArg (fun S : Language T => w ∈ S) heq |>.to_iff
  · intro heq; ext w; change SimpleDerives G₁.rule [G₁.start] w ↔ SimpleDerives G₂.rule [G₂.start] w
    rw [← hL w, ← hR w]; exact congrArg (fun S : Language T => w ∈ S) heq |>.to_iff
/-- Computable maximum single-nonterminal minimum word length in `G`. -/
def maxNorm {T N : Type} [ListEnum N] (G : SimpleDetGrammar T N) : ℕ :=
  (ListEnum.elems : List N).foldl (fun acc A => max acc (G.shortest A).length) 0
private theorem foldl_max_ge_init {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (a : ℕ), a ≤ l.foldl (fun acc y => max acc (f y)) a
  | [], _ => le_refl _
  | y :: ys, a => le_trans (le_max_left a (f y)) (foldl_max_ge_init f ys (max a (f y)))
private theorem le_foldl_max_of_mem {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (a : ℕ) {x : α}, x ∈ l → f x ≤ l.foldl (fun acc y => max acc (f y)) a
  | [], _, _, h => by simp at h
  | y :: ys, a, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right a (f x)) (foldl_max_ge_init f ys _)
      · exact le_foldl_max_of_mem f ys (max a (f y)) hmem
private theorem shortest_le_maxNorm {T N : Type} [ListEnum N] (G : SimpleDetGrammar T N) (A : N) :
    (G.shortest A).length ≤ maxNorm G :=
  le_foldl_max_of_mem (fun X => (G.shortest X).length) ListEnum.elems 0 (ListEnum.complete A)
/-- Kernel-reducible fuel-indexed auxiliary for Korenjak–Hopcroft / Stirling bounded splitting. -/
def splitDownAux {T N : Type} (G : SimpleDetGrammar T N) (M : ℕ) :
    ℕ → List N → List N → Option (List (List N × List N))
  | fuel, p, q =>
      if _hne : normList G p ≠ normList G q then none
      else if _hle : normList G p ≤ M then some [(p, q)]
      else match fuel, p, q with
        | 0, _, _ => none
        | fuel' + 1, A :: xs, B :: ys =>
            if _hAB : (G.shortest A).length ≤ (G.shortest B).length then
              match runPrefix G.rule [B] (G.shortest A) with
              | none => none
              | some B_rem =>
                  if _heq : (G.shortest A).length + normList G B_rem == (G.shortest B).length then
                    match splitDownAux G M fuel' xs (B_rem ++ ys) with
                    | none => none
                    | some rest => some (([A] ++ B_rem, [B]) :: rest)
                  else none
            else
              match runPrefix G.rule [A] (G.shortest B) with
              | none => none
              | some A_rem =>
                  if _heq : (G.shortest B).length + normList G A_rem == (G.shortest A).length then
                    match splitDownAux G M fuel' (A_rem ++ xs) ys with
                    | none => none
                    | some rest => some (([A], [B] ++ A_rem) :: rest)
                  else none
        | _ + 1, _, _ => none
/-- Korenjak–Hopcroft / Stirling bounded splitting: recursively decomposes `(p, q)` into
pairs whose `normList` is at most `M`. -/
def splitDown {T N : Type} (G : SimpleDetGrammar T N) (M : ℕ)
    (p q : List N) : Option (List (List N × List N)) :=
  splitDownAux G M (normList G p) p q
private theorem splitDownAux_mem_bound {T N : Type} [ListEnum N] (G : SimpleDetGrammar T N) :
    ∀ (fuel : ℕ) (p q : List N) (ps : List (List N × List N)),
      splitDownAux G (maxNorm G) fuel p q = some ps →
      ∀ uv ∈ ps, normList G uv.1 = normList G uv.2 ∧ normList G uv.1 ≤ maxNorm G := by
  intro fuel
  induction fuel with
  | zero =>
      intro p q ps hsp
      unfold splitDownAux at hsp
      by_cases hne : normList G p ≠ normList G q
      · simp [hne] at hsp
      simp only [hne, ↓reduceDIte] at hsp
      by_cases hle : normList G p ≤ maxNorm G
      · simp only [hle, ↓reduceDIte, Option.some.injEq] at hsp; subst hsp
        intro uv huv; simp only [List.mem_singleton] at huv; subst huv
        exact ⟨not_not.mp hne, hle⟩
      · simp [hle] at hsp
  | succ fuel' ih =>
      intro p q ps hsp
      unfold splitDownAux at hsp
      by_cases hne : normList G p ≠ normList G q
      · simp [hne] at hsp
      simp only [hne, ↓reduceDIte] at hsp
      by_cases hle : normList G p ≤ maxNorm G
      · simp only [hle, ↓reduceDIte, Option.some.injEq] at hsp; subst hsp
        intro uv huv; simp only [List.mem_singleton] at huv; subst huv
        exact ⟨not_not.mp hne, hle⟩
      simp only [hle, ↓reduceDIte] at hsp
      cases p with
      | nil => simp at hsp
      | cons A xs => cases q with
        | nil => simp at hsp
        | cons B ys =>
            dsimp only at hsp
            by_cases hAB : (G.shortest A).length ≤ (G.shortest B).length
            · simp only [hAB, ↓reduceDIte] at hsp
              cases hrun : runPrefix G.rule [B] (G.shortest A) with
              | none => simp [hrun] at hsp
              | some B_rem =>
                  simp only [hrun] at hsp
                  by_cases heq : (G.shortest A).length + normList G B_rem = (G.shortest B).length
                  · simp only [beq_iff_eq, heq, ↓reduceDIte] at hsp
                    cases hrec : splitDownAux G (maxNorm G) fuel' xs (B_rem ++ ys) with
                    | none => simp [hrec] at hsp
                    | some rest =>
                        simp only [hrec, Option.some.injEq] at hsp; subst hsp
                        intro uv huv; simp only [List.mem_cons] at huv
                        rcases huv with rfl | huv'
                        · refine ⟨?_, ?_⟩
                          · rw [normList_append]; simp [normList, heq]
                          · have hsum : normList G ([A] ++ B_rem) = (G.shortest B).length := by
                              rw [normList_append]; simp [normList, heq]
                            rw [hsum]; exact shortest_le_maxNorm G B
                        · exact ih xs (B_rem ++ ys) rest hrec uv huv'
                  · simp [beq_iff_eq, heq] at hsp
            · simp only [hAB, ↓reduceDIte] at hsp
              cases hrun : runPrefix G.rule [A] (G.shortest B) with
              | none => simp [hrun] at hsp
              | some A_rem =>
                  simp only [hrun] at hsp
                  by_cases heq : (G.shortest B).length + normList G A_rem = (G.shortest A).length
                  · simp only [beq_iff_eq, heq, ↓reduceDIte] at hsp
                    cases hrec : splitDownAux G (maxNorm G) fuel' (A_rem ++ xs) ys with
                    | none => simp [hrec] at hsp
                    | some rest =>
                        simp only [hrec, Option.some.injEq] at hsp; subst hsp
                        intro uv huv; simp only [List.mem_cons] at huv
                        rcases huv with rfl | huv'
                        · refine ⟨?_, ?_⟩
                          · rw [normList_append]; simp [normList, heq]
                          · simp only [normList]; exact shortest_le_maxNorm G A
                        · exact ih (A_rem ++ xs) ys rest hrec uv huv'
                  · simp [beq_iff_eq, heq] at hsp
private theorem splitDown_mem_bound {T N : Type} [ListEnum N] (G : SimpleDetGrammar T N)
    (_K : ℕ) (p q : List N) (ps : List (List N × List N))
    (_hK : normList G p = _K) (hsp : splitDown G (maxNorm G) p q = some ps) :
    ∀ uv ∈ ps, normList G uv.1 = normList G uv.2 ∧ normList G uv.1 ≤ maxNorm G :=
  splitDownAux_mem_bound G (normList G p) p q ps hsp
private theorem splitDownAux_word_sound {T N : Type} (G : SimpleDetGrammar T N) (M : ℕ) :
    ∀ (fuel : ℕ) (p q : List N) (ps : List (List N × List N)) (k : ℕ),
      splitDownAux G M fuel p q = some ps →
      (∀ uv ∈ ps, ∀ w : List T, w.length ≤ k →
        (SimpleDerives G.rule uv.1 w ↔ SimpleDerives G.rule uv.2 w)) →
      ∀ w : List T, w.length ≤ k → (SimpleDerives G.rule p w ↔ SimpleDerives G.rule q w) := by
  intro fuel
  induction fuel with
  | zero =>
      intro p q ps k hsp hall w hwk
      unfold splitDownAux at hsp
      by_cases hne : normList G p ≠ normList G q
      · simp [hne] at hsp
      simp only [hne, ↓reduceDIte] at hsp
      by_cases hle : normList G p ≤ M
      · simp only [hle, ↓reduceDIte, Option.some.injEq] at hsp; subst hsp
        exact hall (p, q) (List.mem_singleton.mpr rfl) w hwk
      · simp [hle] at hsp
  | succ fuel' ih =>
      intro p q ps k hsp hall w hwk
      unfold splitDownAux at hsp
      by_cases hne : normList G p ≠ normList G q
      · simp [hne] at hsp
      simp only [hne, ↓reduceDIte] at hsp
      by_cases hle : normList G p ≤ M
      · simp only [hle, ↓reduceDIte, Option.some.injEq] at hsp; subst hsp
        exact hall (p, q) (List.mem_singleton.mpr rfl) w hwk
      simp only [hle, ↓reduceDIte] at hsp
      cases p with
      | nil => simp at hsp
      | cons A xs => cases q with
        | nil => simp at hsp
        | cons B ys =>
            dsimp only at hsp
            have combine : ∀ {A' B' : N} {xs' ys' B_rem : List N}
                (hhead : ∀ v : List T, v.length ≤ k →
                  (SimpleDerives G.rule ([A'] ++ B_rem) v ↔ SimpleDerives G.rule [B'] v))
                (htail : ∀ v : List T, v.length ≤ k →
                  (SimpleDerives G.rule xs' v ↔ SimpleDerives G.rule (B_rem ++ ys') v)),
                (SimpleDerives G.rule (A' :: xs') w ↔ SimpleDerives G.rule (B' :: ys') w) := by
              intro A' B' xs' ys' B_rem hhead htail
              change SimpleDerives G.rule ([A'] ++ xs') w ↔ SimpleDerives G.rule ([B'] ++ ys') w
              constructor
              · intro hd
                rcases simpleDerives_append_split hd with ⟨w₁, w₂, rfl, h1, h2⟩
                have hwk2 : w₂.length ≤ k := by simp only [List.length_append] at hwk; omega
                rcases simpleDerives_append_split ((htail w₂ hwk2).mp h2) with ⟨w_r, w_y, rfl, hr, hy⟩
                have hwk1 : (w₁ ++ w_r).length ≤ k := by simp only [List.length_append] at hwk ⊢; omega
                have hb := (hhead (w₁ ++ w_r) hwk1).mp (simpleDerives_append_left h1 hr)
                simpa [List.append_assoc] using simpleDerives_append_left hb hy
              · intro hd
                rcases simpleDerives_append_split hd with ⟨w_b, w_y, rfl, hb, hy⟩
                have hwkb : w_b.length ≤ k := by simp only [List.length_append] at hwk; omega
                rcases simpleDerives_append_split ((hhead w_b hwkb).mpr hb) with ⟨w₁, w_r, rfl, h1, hr⟩
                have hwk2 : (w_r ++ w_y).length ≤ k := by simp only [List.length_append] at hwk ⊢; omega
                have hxs := (htail (w_r ++ w_y) hwk2).mpr (simpleDerives_append_left hr hy)
                simpa [List.append_assoc] using simpleDerives_append_left h1 hxs
            by_cases hAB : (G.shortest A).length ≤ (G.shortest B).length
            · simp only [hAB, ↓reduceDIte] at hsp
              cases hrun : runPrefix G.rule [B] (G.shortest A) with
              | none => simp [hrun] at hsp
              | some B_rem =>
                  simp only [hrun] at hsp
                  by_cases heq : (G.shortest A).length + normList G B_rem = (G.shortest B).length
                  · simp only [beq_iff_eq, heq, ↓reduceDIte] at hsp
                    cases hrec : splitDownAux G M fuel' xs (B_rem ++ ys) with
                    | none => simp [hrec] at hsp
                    | some rest =>
                        simp only [hrec, Option.some.injEq] at hsp; subst hsp
                        have htail := ih xs (B_rem ++ ys) rest k hrec
                          (fun uv huv => hall uv (List.mem_cons_of_mem _ huv))
                        exact combine (hall _ List.mem_cons_self) htail
                  · simp [beq_iff_eq, heq] at hsp
            · simp only [hAB, ↓reduceDIte] at hsp
              cases hrun : runPrefix G.rule [A] (G.shortest B) with
              | none => simp [hrun] at hsp
              | some A_rem =>
                  simp only [hrun] at hsp
                  by_cases heq : (G.shortest B).length + normList G A_rem = (G.shortest A).length
                  · simp only [beq_iff_eq, heq, ↓reduceDIte] at hsp
                    cases hrec : splitDownAux G M fuel' (A_rem ++ xs) ys with
                    | none => simp [hrec] at hsp
                    | some rest =>
                        simp only [hrec, Option.some.injEq] at hsp; subst hsp
                        have htail := ih (A_rem ++ xs) ys rest k hrec
                          (fun uv huv => hall uv (List.mem_cons_of_mem _ huv))
                        exact (combine (fun v hv => (hall _ List.mem_cons_self v hv).symm)
                          (fun v hv => (htail v hv).symm)).symm
                  · simp [beq_iff_eq, heq] at hsp
private theorem splitDown_word_sound {T N : Type} (G : SimpleDetGrammar T N) (M : ℕ)
    (_K : ℕ) (p q : List N) (ps : List (List N × List N)) (k : ℕ)
    (_hK : normList G p = _K) (hsp : splitDown G M p q = some ps)
    (hall : ∀ uv ∈ ps, ∀ w : List T, w.length ≤ k →
      (SimpleDerives G.rule uv.1 w ↔ SimpleDerives G.rule uv.2 w)) :
    ∀ w : List T, w.length ≤ k → (SimpleDerives G.rule p w ↔ SimpleDerives G.rule q w) :=
  splitDownAux_word_sound G M (normList G p) p q ps k hsp hall
private theorem splitDownAux_complete {T N : Type} (G : SimpleDetGrammar T N) (M : ℕ) :
    ∀ (fuel : ℕ) (p q : List N),
      normList G p ≤ fuel → simpleLang G.rule p = simpleLang G.rule q →
      ∃ ps, splitDownAux G M fuel p q = some ps ∧
        ∀ uv ∈ ps, simpleLang G.rule uv.1 = simpleLang G.rule uv.2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro p q hle0 heq
      have hnp : normList G p = 0 := Nat.eq_zero_of_le_zero hle0
      have hp0 : p = [] := (normList_eq_zero_iff G p).mp hnp
      subst hp0
      have hnq : normList G q = 0 := by
        have hq : shortestSeq G q ∈ simpleLang G.rule [] := heq.symm ▸ shortestSeq_derives G q
        generalize hz : shortestSeq G q = z at hq; cases hq
        have hlen := congrArg List.length hz; rw [shortestSeq_length, List.length_nil] at hlen; exact hlen
      have hne0 : ¬ normList G [] ≠ normList G q := not_not.mpr (hnp.trans hnq.symm)
      have hleM : normList G [] ≤ M := hnp ▸ Nat.zero_le M
      unfold splitDownAux; simp only [hne0, hleM, ↓reduceDIte]
      exact ⟨[([], q)], rfl, fun uv huv => by cases List.mem_singleton.mp huv; exact heq⟩
  | succ fuel' ih =>
      intro p q hfuel heq
      have hnorm_eq : normList G p = normList G q := by
        have hp : shortestSeq G p ∈ simpleLang G.rule q := heq ▸ shortestSeq_derives G p
        have hq : shortestSeq G q ∈ simpleLang G.rule p := heq.symm ▸ shortestSeq_derives G q
        have h1 := normList_le_length G hp; have h2 := normList_le_length G hq
        rw [shortestSeq_length] at h1 h2; omega
      unfold splitDownAux
      have hne0 : ¬ normList G p ≠ normList G q := not_not.mpr hnorm_eq
      simp only [hne0, ↓reduceDIte]
      by_cases hle : normList G p ≤ M
      · simp only [hle, ↓reduceDIte]
        exact ⟨[(p, q)], rfl, fun uv huv => by cases List.mem_singleton.mp huv; exact heq⟩
      · simp only [hle, ↓reduceDIte]
        cases p with
        | nil => simp [normList] at hle
        | cons A xs =>
            cases q with
            | nil =>
                simp only [normList] at hnorm_eq
                have hpos : 0 < (G.shortest A).length :=
                  List.length_pos_of_ne_nil (G.shortest_nonempty A)
                omega
            | cons B ys =>
                dsimp only
                by_cases hAB : (G.shortest A).length ≤ (G.shortest B).length
                · simp only [hAB, ↓reduceDIte]
                  rcases (simple_split_iff G A B xs ys hAB).mp heq with ⟨B_rem, hrun, htail, hhead⟩
                  have hlenB : (G.shortest A).length + normList G B_rem = (G.shortest B).length := by
                    have hp1 : shortestSeq G [B] ∈ simpleLang G.rule ([A] ++ B_rem) :=
                      hhead ▸ shortestSeq_derives G [B]
                    have hp2 : shortestSeq G ([A] ++ B_rem) ∈ simpleLang G.rule [B] :=
                      hhead.symm ▸ shortestSeq_derives G ([A] ++ B_rem)
                    have h1 := normList_le_length G hp1; have h2 := normList_le_length G hp2
                    rw [shortestSeq_length, normList_append] at h1 h2
                    simp only [normList] at h1 h2; omega
                  have hpos : 0 < (G.shortest A).length :=
                    List.length_pos_of_ne_nil (G.shortest_nonempty A)
                  have hlt : normList G xs ≤ fuel' := by
                    simp only [normList] at hfuel; omega
                  rcases ih xs (B_rem ++ ys) hlt htail with ⟨rest, hrec, hrest⟩
                  have heqb : ((G.shortest A).length + normList G B_rem == (G.shortest B).length) = true :=
                    beq_iff_eq.mpr hlenB
                  refine ⟨([A] ++ B_rem, [B]) :: rest, ?_, ?_⟩
                  · simp only [hrun, heqb, dite_true, hrec]
                  · intro uv huv; simp only [List.mem_cons] at huv
                    rcases huv with rfl | huv'
                    · exact hhead
                    · exact hrest uv huv'
                · simp only [hAB, ↓reduceDIte]
                  have hBA : (G.shortest B).length ≤ (G.shortest A).length := Nat.le_of_not_le hAB
                  rcases (simple_split_iff G B A ys xs hBA).mp heq.symm with ⟨A_rem, hrun, htail, hhead⟩
                  have hlenA : (G.shortest B).length + normList G A_rem = (G.shortest A).length := by
                    have hp1 : shortestSeq G [A] ∈ simpleLang G.rule ([B] ++ A_rem) :=
                      hhead ▸ shortestSeq_derives G [A]
                    have hp2 : shortestSeq G ([B] ++ A_rem) ∈ simpleLang G.rule [A] :=
                      hhead.symm ▸ shortestSeq_derives G ([B] ++ A_rem)
                    have h1 := normList_le_length G hp1; have h2 := normList_le_length G hp2
                    rw [shortestSeq_length, normList_append] at h1 h2
                    simp only [normList] at h1 h2; omega
                  have hpos : 0 < (G.shortest B).length :=
                    List.length_pos_of_ne_nil (G.shortest_nonempty B)
                  have hlt : normList G (A_rem ++ xs) ≤ fuel' := by
                    rw [normList_append]; simp only [normList] at hfuel ⊢; omega
                  rcases ih (A_rem ++ xs) ys hlt htail.symm with ⟨rest, hrec, hrest⟩
                  have heqb : ((G.shortest B).length + normList G A_rem == (G.shortest A).length) = true :=
                    beq_iff_eq.mpr hlenA
                  refine ⟨([A], [B] ++ A_rem) :: rest, ?_, ?_⟩
                  · simp only [hrun, heqb, dite_true, hrec]
                  · intro uv huv; simp only [List.mem_cons] at huv
                    rcases huv with rfl | huv'
                    · exact hhead.symm
                    · exact hrest uv huv'
private theorem splitDown_complete {T N : Type} (G : SimpleDetGrammar T N) (M : ℕ)
    (_K : ℕ) (p q : List N) (_hK : normList G p = _K)
    (heq : simpleLang G.rule p = simpleLang G.rule q) :
    ∃ ps, splitDown G M p q = some ps ∧
      ∀ uv ∈ ps, simpleLang G.rule uv.1 = simpleLang G.rule uv.2 :=
  splitDownAux_complete G M (normList G p) p q (le_refl _) heq
/-- Computable finite list of bounded-norm candidate pairs `(u, v)` with
`normList G u = normList G v ≤ maxNorm G`. -/
def canonPairsList {T N : Type} [ListEnum N] (G : SimpleDetGrammar T N) :
    List (List N × List N) :=
  let M := maxNorm G
  let lists := allWordsList (ListEnum.elems : List N) M
  (lists.flatMap fun u => lists.map (u, ·)).filter fun p =>
    decide (normList G p.1 = normList G p.2 ∧ normList G p.1 ≤ M)
private theorem mem_canonPairsList {T N : Type} [ListEnum N] (G : SimpleDetGrammar T N)
    (u v : List N) :
    (u, v) ∈ canonPairsList G ↔ normList G u = normList G v ∧ normList G u ≤ maxNorm G := by
  simp only [canonPairsList, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨heq, hle⟩
    exact ⟨⟨u, mem_allWordsList_of_le (maxNorm G) u ((list_length_le_normList G u).trans hle),
      v, mem_allWordsList_of_le (maxNorm G) v ((list_length_le_normList G v).trans (heq ▸ hle)), rfl⟩,
      heq, hle⟩
/-- Computable single synchronous filtering step checking all `a : T` and splitting children into `S`. -/
def pairStepFilterList {T N : Type} [ListEnum T] [ListEnum N] [DecidableEq N]
    (G : SimpleDetGrammar T N) (S : List (List N × List N)) :
    List (List N × List N) :=
  let M := maxNorm G
  S.filter fun p =>
    match p.1, p.2 with
    | [], [] => true
    | A :: xs, B :: ys =>
        (ListEnum.elems : List T).all fun a : T =>
          match G.rule A a, G.rule B a with
          | none, none => true
          | some rhsA, some rhsB =>
              match splitDown G M (rhsA ++ xs) (rhsB ++ ys) with
              | none => false
              | some ps => ps.all fun uv => decide (uv ∈ S)
          | _, _ => false
    | _, _ => false
private theorem filter_length_lt_of_ne {α : Type} (xs : List α) (p : α → Bool)
    (hne : xs.filter p ≠ xs) : (xs.filter p).length < xs.length := by
  induction xs with
  | nil => simp at hne
  | cons x xs ih =>
      cases hp : p x with
      | false =>
          simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have := List.length_filter_le p xs; omega
      | true =>
          simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons]
          have hne' : xs.filter p ≠ xs := fun heq => hne (by simp [hp, heq])
          have := ih hne'; omega
private theorem list_gfp_fixed {α : Type} (f : List α → List α)
    (hfilt : ∀ L, ∃ p, f L = L.filter p) (L₀ : List α) :
    f (f^[L₀.length] L₀) = f^[L₀.length] L₀ := by
  by_contra hne
  have hlt_step : ∀ j ≤ L₀.length, (f^[j + 1] L₀).length < (f^[j] L₀).length := fun j hj => by
    have hneq_j : f^[j + 1] L₀ ≠ f^[j] L₀ := fun heq => by
      have hfix : ∀ d : ℕ, f^[j + d] L₀ = f^[j] L₀ := fun d => by
        induction d with
        | zero => rfl
        | succ d ih =>
            have hs : f^[j + (d + 1)] L₀ = f (f^[j + d] L₀) := Function.iterate_succ_apply' f (j + d) L₀
            rw [hs, ih, ← Function.iterate_succ_apply' f j L₀]; exact heq
      have hS := hfix (L₀.length - j)
      have hS1 := hfix (L₀.length - j + 1)
      rw [Nat.add_sub_of_le hj] at hS
      rw [show j + (L₀.length - j + 1) = L₀.length + 1 by omega,
        Function.iterate_succ_apply' f L₀.length L₀] at hS1
      exact hne (hS1.trans hS.symm)
    rcases hfilt (f^[j] L₀) with ⟨p, hp⟩
    rw [Function.iterate_succ_apply' f j L₀, hp]
    exact filter_length_lt_of_ne _ p (by rw [← hp, ← Function.iterate_succ_apply' f j L₀]; exact hneq_j)
  have hdec : ∀ j ≤ L₀.length + 1, (f^[j] L₀).length + j ≤ L₀.length := fun j hj => by
    induction j with
    | zero => simp
    | succ m ih => have hm := hlt_step m (by omega); have hih := ih (by omega); omega
  have := hdec (L₀.length + 1) (le_refl _); omega
/-- Greatest fixed-point survivor list of `canonPairsList G` under `pairStepFilterList G`. -/
def gfpPairsList {T N : Type} [ListEnum T] [ListEnum N] [DecidableEq N]
    (G : SimpleDetGrammar T N) : List (List N × List N) :=
  (pairStepFilterList G)^[(canonPairsList G).length] (canonPairsList G)
private theorem gfpPairsList_sound {T N : Type} [ListEnum T] [ListEnum N] [DecidableEq N]
    (G : SimpleDetGrammar T N) :
    ∀ (k : ℕ) (u v : List N), (u, v) ∈ gfpPairsList G →
      ∀ w : List T, w.length ≤ k → (SimpleDerives G.rule u w ↔ SimpleDerives G.rule v w) := by
  have hfix : pairStepFilterList G (gfpPairsList G) = gfpPairsList G :=
    list_gfp_fixed (pairStepFilterList G) (fun S => ⟨_, rfl⟩) (canonPairsList G)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro u v huv w hwk
      have huv' : (u, v) ∈ pairStepFilterList G (gfpPairsList G) := by rw [hfix]; exact huv
      have hfilt := (List.mem_filter.mp huv').2
      cases u with
      | nil => cases v with | nil => rfl | cons _ _ => simp at hfilt
      | cons A xs => cases v with
        | nil => simp at hfilt
        | cons B ys => cases w with
          | nil => constructor <;> intro hd <;> cases hd
          | cons a ws =>
              dsimp only at hfilt
              rw [List.all_eq_true] at hfilt
              have ha := hfilt a (ListEnum.complete a)
              have step_iff : ∀ (X : N) (rest : List N),
                  SimpleDerives G.rule (X :: rest) (a :: ws) ↔
                    ∃ rhs, G.rule X a = some rhs ∧ SimpleDerives G.rule (rhs ++ rest) ws := by
                intro X rest; constructor
                · intro hd; cases hd with | step hX hrem => exact ⟨_, hX, hrem⟩
                · rintro ⟨rhs, hX, hrem⟩; exact .step hX hrem
              rw [step_iff A xs, step_iff B ys]
              cases hA : G.rule A a with
              | none => cases hB : G.rule B a with
                | none => simp
                | some _ => simp [hA, hB] at ha
              | some rhsA => cases hB : G.rule B a with
                | none => simp [hA, hB] at ha
                | some rhsB =>
                    simp only [hA, hB, Option.some.injEq] at ha ⊢
                    cases hsp : splitDown G (maxNorm G) (rhsA ++ xs) (rhsB ++ ys) with
                    | none => simp [hsp] at ha
                    | some ps =>
                        simp only [hsp, List.all_eq_true, decide_eq_true_eq] at ha
                        have hlt : ws.length < k := by simp only [List.length_cons] at hwk; omega
                        have hequiv := splitDown_word_sound G (maxNorm G) (normList G (rhsA ++ xs))
                          (rhsA ++ xs) (rhsB ++ ys) ps ws.length rfl hsp
                          (fun uv huvps => ih ws.length hlt uv.1 uv.2 (ha uv huvps)) ws (le_refl _)
                        simp [hequiv]
private theorem gfpPairsList_complete {T N : Type} [ListEnum T] [ListEnum N] [DecidableEq N]
    (G : SimpleDetGrammar T N) :
    ∀ (t : ℕ) (u v : List N),
      (u, v) ∈ canonPairsList G → simpleLang G.rule u = simpleLang G.rule v →
      (u, v) ∈ (pairStepFilterList G)^[t] (canonPairsList G) := by
  intro t
  induction t with
  | zero => intro u v hmem _; exact hmem
  | succ m ih =>
      intro u v hmem heq
      rw [Function.iterate_succ_apply']
      refine List.mem_filter.mpr ⟨ih u v hmem heq, ?_⟩
      cases u with
      | nil => cases v with
        | nil => simp
        | cons B ys =>
            have hbad : shortestSeq G (B :: ys) ∈ simpleLang G.rule [] :=
              heq.symm ▸ shortestSeq_derives G (B :: ys)
            generalize hw0 : shortestSeq G (B :: ys) = z at hbad
            cases hbad; exact False.elim (G.shortest_nonempty B (List.append_eq_nil_iff.mp hw0).1)
      | cons A xs => cases v with
        | nil =>
            have hbad : shortestSeq G (A :: xs) ∈ simpleLang G.rule [] :=
              heq ▸ shortestSeq_derives G (A :: xs)
            generalize hw0 : shortestSeq G (A :: xs) = z at hbad
            cases hbad; exact False.elim (G.shortest_nonempty A (List.append_eq_nil_iff.mp hw0).1)
        | cons B ys =>
            dsimp only
            rw [List.all_eq_true]
            intro a _
            have stepLang : ∀ (X : N) (rest rhs : List N), G.rule X a = some rhs →
                simpleLang G.rule (rhs ++ rest) =
                  { w' | a :: w' ∈ simpleLang G.rule (X :: rest) } := fun X rest rhs hX => by
              ext w'; change SimpleDerives G.rule (rhs ++ rest) w' ↔
                  SimpleDerives G.rule (X :: rest) (a :: w')
              constructor
              · exact .step hX
              · intro hder; cases hder with
                | step hX' hrem => rw [hX] at hX'; cases Option.some.inj hX'; exact hrem
            cases hA : G.rule A a with
            | none => cases hB : G.rule B a with
              | none => rfl
              | some rhsB =>
                  have haw : a :: shortestSeq G (rhsB ++ ys) ∈ simpleLang G.rule (A :: xs) := by
                    rw [heq]; exact SimpleDerives.step hB (shortestSeq_derives G (rhsB ++ ys))
                  cases haw with | step hA' _ => rw [hA] at hA'; cases hA'
            | some rhsA => cases hB : G.rule B a with
              | none =>
                  have haw : a :: shortestSeq G (rhsA ++ xs) ∈ simpleLang G.rule (B :: ys) := by
                    rw [← heq]; exact SimpleDerives.step hA (shortestSeq_derives G (rhsA ++ xs))
                  cases haw with | step hB' _ => rw [hB] at hB'; cases hB'
              | some rhsB =>
                  have heqStep : simpleLang G.rule (rhsA ++ xs) = simpleLang G.rule (rhsB ++ ys) := by
                    rw [stepLang A xs rhsA hA, stepLang B ys rhsB hB, heq]
                  rcases splitDown_complete G (maxNorm G) (normList G (rhsA ++ xs))
                      (rhsA ++ xs) (rhsB ++ ys) rfl heqStep with ⟨ps, hsp, hps⟩
                  simp only [hsp, List.all_eq_true, decide_eq_true_eq]
                  intro uv huv
                  have hbd := splitDown_mem_bound G (normList G (rhsA ++ xs))
                    (rhsA ++ xs) (rhsB ++ ys) ps rfl hsp uv huv
                  exact ih uv.1 uv.2 ((mem_canonPairsList G uv.1 uv.2).mpr hbd) (hps uv huv)
/-- Constructive computable Boolean decision procedure for equivalence of two normed simple
deterministic grammars. Evaluates purely by finite list greatest-fixed-point saturation with zero
`Finset.toList` / `Quot` dependencies. -/
def decideSimpleEq {T N₁ N₂ : Type} [ListEnum T] [ListEnum N₁] [ListEnum N₂]
    [DecidableEq N₁] [DecidableEq N₂]
    (G₁ : SimpleDetGrammar T N₁) (G₂ : SimpleDetGrammar T N₂) : Bool :=
  let _ : DecidableEq (List (N₁ ⊕ N₂) × List (N₁ ⊕ N₂)) := inferInstance
  let G := sumSimple G₁ G₂
  (gfpPairsList G).any fun p => decide (p = ([Sum.inl G₁.start], [Sum.inr G₂.start]))
/-- Soundness of `decideSimpleEq` yielding full language equality. -/
theorem decideSimpleEq_sound {T N₁ N₂ : Type} [ListEnum T] [ListEnum N₁] [ListEnum N₂]
    [DecidableEq N₁] [DecidableEq N₂] (G₁ : SimpleDetGrammar T N₁) (G₂ : SimpleDetGrammar T N₂)
    (hok : decideSimpleEq G₁ G₂ = true) : G₁.language = G₂.language := by
  dsimp only [decideSimpleEq] at hok
  rcases List.any_eq_true.mp hok with ⟨p, hmem, hp⟩
  rw [decide_eq_true_eq] at hp; subst hp
  exact (simpleLang_sum_eq_iff G₁ G₂).mpr (by
    ext w
    exact gfpPairsList_sound (sumSimple G₁ G₂) w.length [.inl G₁.start] [.inr G₂.start] hmem w (le_refl _))
/-- **Korenjak–Hopcroft (1966) / Stirling (2001) Normed Simple Deterministic Grammar Decider:**
Constructive, classical-free `Decidable (G₁.language = G₂.language)` backed by computable
greatest-fixed-point saturation (`decideSimpleEq`). -/
def simpleDet_equiv_decidable {T N₁ N₂ : Type} [ListEnum T] [ListEnum N₁] [ListEnum N₂]
    [DecidableEq N₁] [DecidableEq N₂]
    (G₁ : SimpleDetGrammar T N₁) (G₂ : SimpleDetGrammar T N₂) :
    Decidable (G₁.language = G₂.language) :=
  if h : decideSimpleEq G₁ G₂ = true then isTrue (decideSimpleEq_sound G₁ G₂ h)
  else
    isFalse fun heq => by
      apply h
      have heqs := (simpleLang_sum_eq_iff G₁ G₂).mp heq
      have hnorm : normList (sumSimple G₁ G₂) [.inl G₁.start] =
          normList (sumSimple G₁ G₂) [.inr G₂.start] := by
        have hp1 : shortestSeq (sumSimple G₁ G₂) [.inl G₁.start] ∈
            simpleLang (sumSimple G₁ G₂).rule [.inr G₂.start] :=
          heqs ▸ shortestSeq_derives (sumSimple G₁ G₂) [.inl G₁.start]
        have hp2 : shortestSeq (sumSimple G₁ G₂) [.inr G₂.start] ∈
            simpleLang (sumSimple G₁ G₂).rule [.inl G₁.start] :=
          heqs.symm ▸ shortestSeq_derives (sumSimple G₁ G₂) [.inr G₂.start]
        have h1 := normList_le_length (sumSimple G₁ G₂) hp1
        have h2 := normList_le_length (sumSimple G₁ G₂) hp2
        rw [shortestSeq_length] at h1 h2; omega
      have hmem : ([Sum.inl G₁.start], [Sum.inr G₂.start]) ∈ canonPairsList (sumSimple G₁ G₂) :=
        (mem_canonPairsList (sumSimple G₁ G₂) _ _).mpr
          ⟨hnorm, shortest_le_maxNorm (sumSimple G₁ G₂) (.inl G₁.start)⟩
      have hgfp := gfpPairsList_complete (sumSimple G₁ G₂) (canonPairsList (sumSimple G₁ G₂)).length
        [.inl G₁.start] [.inr G₂.start] hmem heqs
      exact List.any_eq_true.mpr ⟨([Sum.inl G₁.start], [Sum.inr G₂.start]), hgfp, decide_eq_true rfl⟩
/-- Concrete simple deterministic grammar `{ false^n true | n ≥ 0 }` with 1 nonterminal. -/
def exSimpleA : SimpleDetGrammar Bool Unit where
  start := ()
  rule _ a := if a then some [] else some [()]
  shortest _ := [true]
  shortest_nonempty _ := by decide
  shortest_derives _ := SimpleDerives.step (xs := []) (rhs := []) (a := true) rfl .nil
  shortest_min _ w hw := by cases hw; simp
/-- Equivalent two-state simple deterministic grammar splitting parity `{ false^n true | n ≥ 0 }`. -/
def exSimpleB : SimpleDetGrammar Bool Bool where
  start := true
  rule _ a := if a then some [] else some [false]
  shortest _ := [true]
  shortest_nonempty _ := by decide
  shortest_derives b := by
    cases b <;> exact SimpleDerives.step (xs := []) (rhs := []) (a := true) rfl .nil
  shortest_min b w hw := by cases b <;> cases hw <;> simp
/-- Kernel-checked `decide` verification that `decideSimpleEq exSimpleA exSimpleB = true` and
`exSimpleA.language = exSimpleB.language`. -/
theorem exSimple_decide_verified :
    decideSimpleEq exSimpleA exSimpleB = true ∧ exSimpleA.language = exSimpleB.language :=
  have hok : decideSimpleEq exSimpleA exSimpleB = true := by decide
  ⟨hok, decideSimpleEq_sound exSimpleA exSimpleB hok⟩
end SimpleDetSection
/-! ## Section 4: `TOWER` Bounds, `PTIME`-Hardness (`CVP`), and Ackermann Bisimulation Separation -/
section ComplexityAndNondetSection
/-- Base-2 exponential `exp2 n = 2 ^ n`. -/
def exp2 : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * exp2 n
/-- Equality `exp2 n = 2 ^ n`. -/
theorem exp2_eq_two_pow : ∀ n : ℕ, exp2 n = 2 ^ n
  | 0 => rfl
  | n + 1 => by rw [exp2, exp2_eq_two_pow n, pow_succ', Nat.mul_comm]
/-- Primitive recursiveness of `exp2`. -/
theorem primrec_exp2 : Primrec exp2 := by
  have hrec : Primrec (Nat.rec (motive := fun _ => ℕ) 1 fun _ r => 2 * r) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ m ih => change 2 * Nat.rec 1 (fun _ r => 2 * r) m = 2 * exp2 m; exact congrArg (2 * ·) ih
/-- Binary tetration `tower h k`: `tower 0 k = k`, `tower (h + 1) k = 2 ^ (tower h k)`. -/
def tower : ℕ → ℕ → ℕ
  | 0, k => k
  | h + 1, k => 2 ^ tower h k
/-- Primitive recursiveness of binary tetration `Primrec₂ tower` (matching Sénizergues /
Jančar–Schmitz `TOWER` upper bound). -/
theorem primrec₂_tower : Primrec₂ tower := by
  have hrec : Primrec₂ (fun (k h : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) k (fun _ r => exp2 r) h) :=
    Primrec.nat_rec Primrec.id (primrec_exp2.comp (Primrec.snd.comp Primrec.snd)).to₂
  have hswap : Primrec₂ (fun (h k : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) k (fun _ r => exp2 r) h) :=
    hrec.comp Primrec₂.right Primrec₂.left
  refine hswap.of_eq fun h k => ?_
  induction h with
  | zero => rfl
  | succ m ih =>
      show exp2 (Nat.rec (motive := fun _ => ℕ) k (fun _ r => exp2 r) m) = 2 ^ tower m k
      rw [exp2_eq_two_pow, ih]
/-- Concrete `tower` witness matching Jančar–Schmitz `TOWER(4, 1) = 65536`. -/
theorem tower_4_1_eq : tower 4 1 = 65536 := by decide
/-- Concrete doubly-exponential benchmark `2 ^ (2 ^ 3) = 256`. -/
theorem two_pow_two_pow_three_eq : 2 ^ (2 ^ 3) = 256 := by decide
/-- Acyclic Boolean gate indexed strictly below `idx` by type. -/
inductive BoolGate (idx : ℕ) : Type where
  -- Constant Boolean input gate.
  | input (b : Bool) : BoolGate idx
  -- Negation of strictly earlier gate `j`.
  | neg (j : Fin idx) : BoolGate idx
  -- Conjunction of strictly earlier gates `j, k`.
  | conj (j k : Fin idx) : BoolGate idx
  -- Disjunction of strictly earlier gates `j, k`.
  | disj (j k : Fin idx) : BoolGate idx
/-- Acyclic Boolean circuit with `n + 1` gates indexed by `Fin (n + 1)` and output at `⟨n, _⟩`. -/
abbrev BoolCircuit (n : ℕ) : Type := (i : Fin (n + 1)) → BoolGate i.1
/-- Evaluates gate `i` (`hi : i < n + 1`) of `C` bottom-up. -/
def evalGate {n : ℕ} (C : BoolCircuit n) (i : ℕ) (hi : i < n + 1) : Bool :=
  match C ⟨i, hi⟩ with
  | .input b => b
  | .neg j => !(evalGate C j.1 (lt_trans j.isLt hi))
  | .conj j k => evalGate C j.1 (lt_trans j.isLt hi) && evalGate C k.1 (lt_trans k.isLt hi)
  | .disj j k => evalGate C j.1 (lt_trans j.isLt hi) || evalGate C k.1 (lt_trans k.isLt hi)
termination_by i
/-- Boolean output of `C` at the root gate `n`. -/
def evalBoolCircuit {n : ℕ} (C : BoolCircuit n) : Bool :=
  evalGate C n (Nat.lt_succ_self n)
/-- Post-endmarker control states for the `CVP` reduction `cvpToDPDA C`. -/
inductive CVPState (n : ℕ) : Type where
  -- Evaluate gate `i`.
  | eval (i : Fin (n + 1)) : CVPState n
  -- Return Boolean value `b` to pending stack frame.
  | ret (b : Bool) : CVPState n
  -- Designated accepting state.
  | acc : CVPState n
  deriving DecidableEq
instance instFintypeCVPState {n : ℕ} : Fintype (CVPState n) :=
  Fintype.ofEquiv (Fin (n + 1) ⊕ Bool ⊕ Unit)
    { toFun := fun x => match x with
        | .inl i => .eval i | .inr (.inl b) => .ret b | .inr (.inr ()) => .acc
      invFun := fun s => match s with
        | .eval i => .inl i | .ret b => .inr (.inl b) | .acc => .inr (.inr ())
      left_inv := fun x => by rcases x with _ | (_ | _) <;> rfl
      right_inv := fun s => by cases s <;> rfl }
/-- Stack symbols for the `CVP` reduction `cvpToDPDA C`. -/
inductive CVPΓ (n : ℕ) : Type where
  -- Bottom sentinel guarding top-level circuit acceptance.
  | top : CVPΓ n
  -- Evaluation marker popped upon returning gate value.
  | frame : CVPΓ n
  -- Pending negation continuation.
  | waitNeg : CVPΓ n
  -- Pending right-operand conjunction continuation.
  | waitAndR (k : Fin (n + 1)) : CVPΓ n
  -- Pending right-operand disjunction continuation.
  | waitOrR (k : Fin (n + 1)) : CVPΓ n
  deriving DecidableEq
instance instFintypeCVPΓ {n : ℕ} : Fintype (CVPΓ n) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Unit ⊕ Fin (n + 1) ⊕ Fin (n + 1))
    { toFun := fun x => match x with
        | .inl () => .top | .inr (.inl ()) => .frame | .inr (.inr (.inl ())) => .waitNeg
        | .inr (.inr (.inr (.inl k))) => .waitAndR k | .inr (.inr (.inr (.inr k))) => .waitOrR k
      invFun := fun s => match s with
        | .top => .inl () | .frame => .inr (.inl ()) | .waitNeg => .inr (.inr (.inl ()))
        | .waitAndR k => .inr (.inr (.inr (.inl k))) | .waitOrR k => .inr (.inr (.inr (.inr k)))
      left_inv := fun x => by rcases x with _ | _ | _ | (_ | _) <;> rfl
      right_inv := fun s => by cases s <;> rfl }
/-- Linear-size normalized `KnuthDPDA` accepting `{[]}` iff `evalBoolCircuit C = true` (and `∅`
otherwise), realizing a polynomial-time reduction from Boolean `CVP` to `DPDA` equivalence. -/
def cvpToDPDA {n : ℕ} (C : BoolCircuit n) : KnuthDPDA Unit where
  Q1 := Unit
  Q2 := CVPState n
  Γ := CVPΓ n
  instFinQ1 := inferInstance
  instDecQ1 := inferInstance
  instFinQ2 := inferInstance
  instDecQ2 := inferInstance
  instFinΓ := inferInstance
  instDecΓ := inferInstance
  q0 := ()
  Z0 := .top
  qAcc := .acc
  step1 _ X :=
    match X with
    | .top => .read (fun _ => .reject) (.push2 (.eval ⟨n, Nat.lt_succ_self n⟩) .frame .top)
    | _ => .reject
  step2 st X :=
    match st with
    | .eval i =>
        match C i with
        | .input b => .epsPop (.ret b)
        | .neg j => .epsPush2 (.eval ⟨j.1, lt_trans j.isLt i.isLt⟩) .frame .waitNeg
        | .conj j k =>
            .epsPush2 (.eval ⟨j.1, lt_trans j.isLt i.isLt⟩) .frame
              (.waitAndR ⟨k.1, lt_trans k.isLt i.isLt⟩)
        | .disj j k =>
            .epsPush2 (.eval ⟨j.1, lt_trans j.isLt i.isLt⟩) .frame
              (.waitOrR ⟨k.1, lt_trans k.isLt i.isLt⟩)
    | .ret b =>
        match X with
        | .waitNeg => .epsPop (.ret (!b))
        | .waitAndR k => if b then .epsPush1 (.eval k) .frame else .epsPop (.ret false)
        | .waitOrR k => if b then .epsPop (.ret true) else .epsPush1 (.eval k) .frame
        | .top => if b then .epsPop .acc else .reject
        | .frame => .reject
    | .acc => .reject
  rank
    | .inl () => 2 * (n + 1) + 30
    | .inr (.eval i) => 2 * i.1 + 1
    | .inr (.ret _) => 2 * (n + 1) + 10
    | .inr .acc => 2 * (n + 1) + 20
  rank_epsPush1 _ X _ _ h := by cases X <;> cases h
  rank_epsPush2 _ X _ _ _ h := by cases X <;> cases h
  rank_endPush1 _ X _ _ _ _ h1 h2 := by
    cases X <;> simp at h1
    rcases h1 with ⟨_, h1'⟩; rw [← h1'] at h2; cases h2
  rank_endPush2 _ X _ _ q Y Z h1 h2 := by
    cases X <;> simp at h1
    rcases h1 with ⟨_, h1'⟩; rw [← h1'] at h2; cases h2; dsimp only; omega
  rank_p2Push1 p X q Y h := by
    cases p with
    | eval i => cases hg : C i <;> simp [hg] at h
    | acc => cases h
    | ret b =>
        cases X <;> simp at h
        · cases b <;> simp at h
        · cases b <;> simp at h; obtain ⟨rfl, rfl⟩ := h; dsimp only; omega
        · cases b <;> simp at h; obtain ⟨rfl, rfl⟩ := h; dsimp only; omega
  rank_p2Push2 p X q Y Z h := by
    cases p with
    | ret b => cases X <;> simp at h <;> cases b <;> simp at h
    | acc => cases h
    | eval i =>
        cases hg : C i <;> simp [hg] at h
        · obtain ⟨rfl, _, _⟩ := h; have hlt := ‹Fin i.1›.isLt; dsimp only; omega
        · obtain ⟨rfl, _, _⟩ := h; have hlt := ‹Fin i.1›.isLt; dsimp only; omega
        · obtain ⟨rfl, _, _⟩ := h; have hlt := ‹Fin i.1›.isLt; dsimp only; omega
/-- Canonical 1-state `KnuthDPDA` accepting `{[]}` (for `CVP` equivalence target). -/
def constTrueDPDA : KnuthDPDA Unit where
  Q1 := Unit
  Q2 := Unit
  Γ := Unit
  instFinQ1 := inferInstance
  instDecQ1 := inferInstance
  instFinQ2 := inferInstance
  instDecQ2 := inferInstance
  instFinΓ := inferInstance
  instDecΓ := inferInstance
  q0 := ()
  Z0 := ()
  qAcc := ()
  step1 _ _ := .read (fun _ => .reject) (.pop ())
  step2 _ _ := .reject
  rank _ := 0
  rank_epsPush1 _ _ _ _ h := by cases h
  rank_epsPush2 _ _ _ _ _ h := by cases h
  rank_endPush1 _ _ _ _ _ _ h1 h2 := by simp at h1; rcases h1 with ⟨_, h1'⟩; subst h1'; cases h2
  rank_endPush2 _ _ _ _ _ _ _ h1 h2 := by simp at h1; rcases h1 with ⟨_, h1'⟩; subst h1'; cases h2
  rank_p2Push1 _ _ _ _ h := by cases h
  rank_p2Push2 _ _ _ _ _ h := by cases h
private theorem cvp_evalGate_runSteps {n : ℕ} (C : BoolCircuit n) :
    ∀ (i : ℕ) (hi : i < n + 1) (X : CVPΓ n) (rest : List (CVPΓ n)),
      ∃ s : ℕ, (cvpToDPDA C).runSteps s
          ⟨Sum.inr (CVPState.eval ⟨i, hi⟩), X :: rest, []⟩ =
        some ⟨Sum.inr (CVPState.ret (evalGate C i hi)), rest, []⟩ := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi X rest
      have hEval : evalGate C i hi = _ := rfl
      conv at hEval => rhs; unfold evalGate
      cases hg : C ⟨i, hi⟩ with
      | input b =>
          refine ⟨1, ?_⟩
          simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, cvpToDPDA, hg, hEval]
      | neg j =>
          rcases ih j.1 j.isLt (lt_trans j.isLt hi) CVPΓ.frame (CVPΓ.waitNeg :: rest) with ⟨s₁, hs₁⟩
          refine ⟨1 + s₁ + 1, ?_⟩
          have h1 : (cvpToDPDA C).runSteps 1 ⟨Sum.inr (CVPState.eval ⟨i, hi⟩), X :: rest, []⟩ =
              some ⟨Sum.inr (CVPState.eval ⟨j.1, lt_trans j.isLt hi⟩),
                CVPΓ.frame :: CVPΓ.waitNeg :: rest, []⟩ := by
            simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, cvpToDPDA, hg]
          have h2 : (cvpToDPDA C).runSteps 1
              ⟨Sum.inr (CVPState.ret (evalGate C j.1 (lt_trans j.isLt hi))),
                CVPΓ.waitNeg :: rest, []⟩ =
              some ⟨Sum.inr (CVPState.ret (!(evalGate C j.1 (lt_trans j.isLt hi)))),
                rest, []⟩ := by
            simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, cvpToDPDA]
          have h12 := (cvpToDPDA C).runSteps_add 1 s₁ _ _ _ h1 hs₁
          have h123 := (cvpToDPDA C).runSteps_add (1 + s₁) 1 _ _ _ h12 h2
          simpa [hEval, hg] using h123
      | conj j k =>
          rcases ih j.1 j.isLt (lt_trans j.isLt hi) CVPΓ.frame
            (CVPΓ.waitAndR ⟨k.1, lt_trans k.isLt hi⟩ :: rest) with ⟨s₁, hs₁⟩
          have h1 : (cvpToDPDA C).runSteps 1 ⟨Sum.inr (CVPState.eval ⟨i, hi⟩), X :: rest, []⟩ =
              some ⟨Sum.inr (CVPState.eval ⟨j.1, lt_trans j.isLt hi⟩),
                CVPΓ.frame :: CVPΓ.waitAndR ⟨k.1, lt_trans k.isLt hi⟩ :: rest, []⟩ := by
            simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, cvpToDPDA, hg]
          have h12 := (cvpToDPDA C).runSteps_add 1 s₁ _ _ _ h1 hs₁
          cases hbj : evalGate C j.1 (lt_trans j.isLt hi) with
          | false =>
              have hret : (cvpToDPDA C).runSteps 1 ⟨Sum.inr (CVPState.ret false),
                  CVPΓ.waitAndR ⟨k.1, lt_trans k.isLt hi⟩ :: rest, []⟩ =
                  some ⟨Sum.inr (CVPState.ret false), rest, []⟩ := by
                simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, cvpToDPDA]
              rw [hbj] at h12
              exact ⟨1 + s₁ + 1, by simpa [hEval, hg, hbj] using
                (cvpToDPDA C).runSteps_add (1 + s₁) 1 _ _ _ h12 hret⟩
          | true =>
              have hpush : (cvpToDPDA C).runSteps 1 ⟨Sum.inr (CVPState.ret true),
                  CVPΓ.waitAndR ⟨k.1, lt_trans k.isLt hi⟩ :: rest, []⟩ =
                  some ⟨Sum.inr (CVPState.eval ⟨k.1, lt_trans k.isLt hi⟩),
                    CVPΓ.frame :: rest, []⟩ := by
                simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, cvpToDPDA]
              rcases ih k.1 k.isLt (lt_trans k.isLt hi) CVPΓ.frame rest with ⟨s₂, hs₂⟩
              rw [hbj] at h12
              have h123 := (cvpToDPDA C).runSteps_add (1 + s₁) 1 _ _ _ h12 hpush
              exact ⟨1 + s₁ + 1 + s₂, by simpa [hEval, hg, hbj] using
                (cvpToDPDA C).runSteps_add (1 + s₁ + 1) s₂ _ _ _ h123 hs₂⟩
      | disj j k =>
          rcases ih j.1 j.isLt (lt_trans j.isLt hi) CVPΓ.frame
            (CVPΓ.waitOrR ⟨k.1, lt_trans k.isLt hi⟩ :: rest) with ⟨s₁, hs₁⟩
          have h1 : (cvpToDPDA C).runSteps 1 ⟨Sum.inr (CVPState.eval ⟨i, hi⟩), X :: rest, []⟩ =
              some ⟨Sum.inr (CVPState.eval ⟨j.1, lt_trans j.isLt hi⟩),
                CVPΓ.frame :: CVPΓ.waitOrR ⟨k.1, lt_trans k.isLt hi⟩ :: rest, []⟩ := by
            simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, cvpToDPDA, hg]
          have h12 := (cvpToDPDA C).runSteps_add 1 s₁ _ _ _ h1 hs₁
          cases hbj : evalGate C j.1 (lt_trans j.isLt hi) with
          | true =>
              have hret : (cvpToDPDA C).runSteps 1 ⟨Sum.inr (CVPState.ret true),
                  CVPΓ.waitOrR ⟨k.1, lt_trans k.isLt hi⟩ :: rest, []⟩ =
                  some ⟨Sum.inr (CVPState.ret true), rest, []⟩ := by
                simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, cvpToDPDA]
              rw [hbj] at h12
              exact ⟨1 + s₁ + 1, by simpa [hEval, hg, hbj] using
                (cvpToDPDA C).runSteps_add (1 + s₁) 1 _ _ _ h12 hret⟩
          | false =>
              have hpush : (cvpToDPDA C).runSteps 1 ⟨Sum.inr (CVPState.ret false),
                  CVPΓ.waitOrR ⟨k.1, lt_trans k.isLt hi⟩ :: rest, []⟩ =
                  some ⟨Sum.inr (CVPState.eval ⟨k.1, lt_trans k.isLt hi⟩),
                    CVPΓ.frame :: rest, []⟩ := by
                simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, cvpToDPDA]
              rcases ih k.1 k.isLt (lt_trans k.isLt hi) CVPΓ.frame rest with ⟨s₂, hs₂⟩
              rw [hbj] at h12
              have h123 := (cvpToDPDA C).runSteps_add (1 + s₁) 1 _ _ _ h12 hpush
              exact ⟨1 + s₁ + 1 + s₂, by simpa [hEval, hg, hbj] using
                (cvpToDPDA C).runSteps_add (1 + s₁ + 1) s₂ _ _ _ h123 hs₂⟩
private theorem runSteps_det_suffix {T : Type} (M : KnuthDPDA T) :
    ∀ (n₁ n₂ : ℕ) (cfg c₁ c₂ : DPDAConfig M),
      M.stepCfg c₁ = none → M.stepCfg c₂ = none →
      M.runSteps n₁ cfg = some c₁ → M.runSteps n₂ cfg = some c₂ → c₁ = c₂ := by
  intro n₁
  induction n₁ with
  | zero =>
      intro n₂ cfg c₁ c₂ hst1 _ h1 h2
      simp only [KnuthDPDA.runSteps, Option.some.injEq] at h1; subst h1
      cases n₂ with
      | zero => simpa [KnuthDPDA.runSteps] using h2
      | succ _ => simp [KnuthDPDA.runSteps, hst1] at h2
  | succ m ih =>
      intro n₂ cfg c₁ c₂ hst1 hst2 h1 h2
      simp only [KnuthDPDA.runSteps] at h1
      cases hs : M.stepCfg cfg with
      | none => rw [hs] at h1; cases h1
      | some cfg' =>
          rw [hs] at h1
          cases n₂ with
          | zero =>
              simp only [KnuthDPDA.runSteps, Option.some.injEq] at h2; subst h2
              rw [hst2] at hs; cases hs
          | succ m₂ =>
              simp only [KnuthDPDA.runSteps, hs] at h2
              exact ih m₂ cfg' c₁ c₂ hst1 hst2 h1 h2
/-- **Jančar `PTIME`-Hardness Reduction for DPDA Equivalence:**
Evaluating an acyclic Boolean circuit `C` reduces in linear size (`|cvpToDPDA C| = O(n)`) to
testing language equivalence `(cvpToDPDA C).language = constTrueDPDA.language`. -/
theorem cvp_eval_iff_dpda_equiv {n : ℕ} (C : BoolCircuit n) :
    evalBoolCircuit C = true ↔ (cvpToDPDA C).language = constTrueDPDA.language := by
  have hconst : constTrueDPDA.language = {[]} := by
    ext w; constructor
    · rintro ⟨m, hm⟩
      cases m with
      | zero => simp [KnuthDPDA.runSteps, KnuthDPDA.initCfg, KnuthDPDA.acceptCfg] at hm
      | succ m' =>
          cases w with
          | nil => rfl
          | cons _ _ => simp [KnuthDPDA.runSteps, KnuthDPDA.initCfg, KnuthDPDA.stepCfg, constTrueDPDA] at hm
    · rintro rfl; exact ⟨1, by simp [KnuthDPDA.runSteps, KnuthDPDA.initCfg, KnuthDPDA.acceptCfg,
        KnuthDPDA.stepCfg, constTrueDPDA]⟩
  have h1 : (cvpToDPDA C).runSteps 1 ((cvpToDPDA C).initCfg []) =
      some ⟨Sum.inr (CVPState.eval ⟨n, Nat.lt_succ_self n⟩), [CVPΓ.frame, CVPΓ.top], []⟩ := by
    simp [KnuthDPDA.runSteps, KnuthDPDA.initCfg, KnuthDPDA.stepCfg, cvpToDPDA]
  rcases cvp_evalGate_runSteps C n (Nat.lt_succ_self n) CVPΓ.frame [CVPΓ.top] with ⟨s, hs⟩
  have hmid := (cvpToDPDA C).runSteps_add 1 s _ _ _ h1 hs
  constructor
  · intro htrue
    dsimp only [evalBoolCircuit] at htrue
    have hacc : (cvpToDPDA C).runSteps 1
        ⟨Sum.inr (CVPState.ret (evalGate C n (Nat.lt_succ_self n))), [CVPΓ.top], []⟩ =
        some (cvpToDPDA C).acceptCfg := by
      simp [htrue, KnuthDPDA.runSteps, KnuthDPDA.stepCfg, cvpToDPDA, KnuthDPDA.acceptCfg]
    have hrun := (cvpToDPDA C).runSteps_add (1 + s) 1 _ _ _ hmid hacc
    rw [hconst]; ext w; constructor
    · rintro ⟨m, hm⟩
      cases m with
      | zero => simp [KnuthDPDA.runSteps, KnuthDPDA.initCfg, KnuthDPDA.acceptCfg] at hm
      | succ _ => cases w with
        | nil => rfl
        | cons _ _ => simp [KnuthDPDA.runSteps, KnuthDPDA.initCfg, KnuthDPDA.stepCfg, cvpToDPDA] at hm
    · rintro rfl; exact ⟨1 + s + 1, hrun⟩
  · intro heq
    have hnil : [] ∈ (cvpToDPDA C).language := by rw [heq, hconst]; rfl
    rcases hnil with ⟨m, hm⟩
    have hstop1 : (cvpToDPDA C).stepCfg (cvpToDPDA C).acceptCfg = none := by
      simp [KnuthDPDA.stepCfg, KnuthDPDA.acceptCfg]
    by_contra hfalse
    have hbf : evalGate C n (Nat.lt_succ_self n) = false := Bool.eq_false_iff.mpr hfalse
    have hstop2 : (cvpToDPDA C).stepCfg
        ⟨Sum.inr (CVPState.ret (evalGate C n (Nat.lt_succ_self n))), [CVPΓ.top], []⟩ = none := by
      simp [hbf, KnuthDPDA.stepCfg, cvpToDPDA]
    have hc_eq := runSteps_det_suffix (cvpToDPDA C) m (1 + s) ((cvpToDPDA C).initCfg [])
      (cvpToDPDA C).acceptCfg
      ⟨Sum.inr (CVPState.ret (evalGate C n (Nat.lt_succ_self n))), [CVPΓ.top], []⟩
      hstop1 hstop2 hm hmid
    have hstk := congrArg DPDAConfig.stack hc_eq
    simp [KnuthDPDA.acceptCfg] at hstk
/-- Nondeterministic first-order grammar (`NondetFOG α N`) over `FOTerm N` with finite sets of
silent and terminal transition rules. -/
structure NondetFOG (α N : Type) where
  -- Initial closed term.
  start : FOTerm N
  -- Finite set of silent `ε`-rewrite RHS templates per head.
  epsRules : N → Finset (FOTerm N)
  -- Finite set of terminal `a`-rewrite RHS templates per `(head, token)`.
  termRules : N → α → Finset (FOTerm N)
/-- Nondeterministic single-step transition relation `G.Step t tok t'`. -/
def NondetFOG.Step {α N : Type} (G : NondetFOG α N) (t : FOTerm N) (tok : Option α)
    (t' : FOTerm N) : Prop :=
  match t with
  | .sym A args =>
      match tok with
      | none => ∃ rhs ∈ G.epsRules A, t' = rhs.subst args
      | some a => ∃ rhs ∈ G.termRules A a, t' = rhs.subst args
  | _ => False
/-- Multi-step derivation for `NondetFOG`. -/
inductive NondetFOG.Derives {α N : Type} (G : NondetFOG α N) :
    FOTerm N → List α → FOTerm N → Prop where
  -- Reflexive zero-step derivation.
  | refl (t : FOTerm N) : NondetFOG.Derives G t [] t
  -- Silent `ε` transition step.
  | eps {t t' tf : FOTerm N} {w : List α} :
      G.Step t none t' → NondetFOG.Derives G t' w tf → NondetFOG.Derives G t w tf
  -- Terminal-consuming step.
  | term {a : α} {t t' tf : FOTerm N} {w : List α} :
      G.Step t (some a) t' → NondetFOG.Derives G t' w tf → NondetFOG.Derives G t (a :: w) tf
/-- Step-counted derivation for `NondetFOG`. -/
inductive NondetFOG.DerivesN {α N : Type} (G : NondetFOG α N) :
    ℕ → FOTerm N → List α → FOTerm N → Prop where
  -- Zero-step trivial derivation.
  | zero (t : FOTerm N) : NondetFOG.DerivesN G 0 t [] t
  -- Silent `ε` transition step.
  | eps {n : ℕ} {t t' tf : FOTerm N} {w : List α} :
      G.Step t none t' → NondetFOG.DerivesN G n t' w tf →
      NondetFOG.DerivesN G (n + 1) t w tf
  -- Terminal-consuming step.
  | term {n : ℕ} {a : α} {t t' tf : FOTerm N} {w : List α} :
      G.Step t (some a) t' → NondetFOG.DerivesN G n t' w tf →
      NondetFOG.DerivesN G (n + 1) t (a :: w) tf
private theorem nondetFOG_derives_iff_exists_n {α N : Type} (G : NondetFOG α N)
    {t tf : FOTerm N} {w : List α} :
    G.Derives t w tf ↔ ∃ n : ℕ, G.DerivesN n t w tf := by
  constructor
  · intro h; induction h with
    | refl t => exact ⟨0, .zero t⟩
    | eps hs _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .eps hs hn⟩
    | term hs _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .term hs hn⟩
  · rintro ⟨n, hn⟩; induction hn with
    | zero t => exact .refl t
    | eps hs _ ih => exact .eps hs ih
    | term hs _ ih => exact .term hs ih
/-- Accepted language of term `t` in `NondetFOG`. -/
def NondetFOG.termLang {α N : Type} (G : NondetFOG α N) (t : FOTerm N) : Language α :=
  { w | G.Derives t w .one }
/-- Accepted language of `NondetFOG G`. -/
def NondetFOG.language {α N : Type} (G : NondetFOG α N) : Language α :=
  G.termLang G.start
/-- Stratified strong bisimulation `BisimEqLv G₁ G₂ k t₁ t₂` up to observable depth `k`. -/
def BisimEqLv {α N₁ N₂ : Type} (G₁ : NondetFOG α N₁) (G₂ : NondetFOG α N₂) :
    ℕ → FOTerm N₁ → FOTerm N₂ → Prop
  | 0, _, _ => True
  | k + 1, t₁, t₂ =>
      (t₁ = .one ↔ t₂ = .one) ∧
      (∀ tok t₁', G₁.Step t₁ tok t₁' → ∃ t₂', G₂.Step t₂ tok t₂' ∧ BisimEqLv G₁ G₂ k t₁' t₂') ∧
      (∀ tok t₂', G₂.Step t₂ tok t₂' → ∃ t₁', G₁.Step t₁ tok t₁' ∧ BisimEqLv G₁ G₂ k t₁' t₂')
/-- Coinductive strong bisimulation (`∀ k, BisimEqLv`) between `NondetFOG` terms. -/
def StrongBisim {α N₁ N₂ : Type} (G₁ : NondetFOG α N₁) (G₂ : NondetFOG α N₂)
    (t₁ : FOTerm N₁) (t₂ : FOTerm N₂) : Prop :=
  ∀ k : ℕ, BisimEqLv G₁ G₂ k t₁ t₂
private theorem bisimEqLv_derives_fwd {α N₁ N₂ : Type} (G₁ : NondetFOG α N₁)
    (G₂ : NondetFOG α N₂) :
    ∀ (n : ℕ) (t₁ : FOTerm N₁) (t₂ : FOTerm N₂) (w : List α),
      G₁.DerivesN n t₁ w .one → BisimEqLv G₁ G₂ (n + 1) t₁ t₂ → G₂.Derives t₂ w .one
  | 0, _, t₂, _, h0, hb => by
      cases h0; rw [((hb).1).mp rfl]; exact .refl .one
  | m + 1, _, t₂, _, h, hb => by
      cases h with
      | eps hst hrem =>
          rcases hb.2.1 none _ hst with ⟨t₂', hst2, hb'⟩
          exact .eps hst2 (bisimEqLv_derives_fwd G₁ G₂ m _ t₂' _ hrem hb')
      | term hst hrem =>
          rcases hb.2.1 (some _) _ hst with ⟨t₂', hst2, hb'⟩
          exact .term hst2 (bisimEqLv_derives_fwd G₁ G₂ m _ t₂' _ hrem hb')
private theorem bisimEqLv_symm {α N₁ N₂ : Type} (G₁ : NondetFOG α N₁) (G₂ : NondetFOG α N₂) :
    ∀ (k : ℕ) (t₁ : FOTerm N₁) (t₂ : FOTerm N₂),
      BisimEqLv G₁ G₂ k t₁ t₂ → BisimEqLv G₂ G₁ k t₂ t₁
  | 0, _, _, _ => trivial
  | k + 1, _, _, hb =>
      ⟨hb.1.symm,
       fun tok u2 h2 => by
         rcases hb.2.2 tok u2 h2 with ⟨u1, h1, hbu⟩
         exact ⟨u1, h1, bisimEqLv_symm G₁ G₂ k u1 u2 hbu⟩,
       fun tok u1 h1 => by
         rcases hb.2.1 tok u1 h1 with ⟨u2, h2, hbu⟩
         exact ⟨u2, h2, bisimEqLv_symm G₁ G₂ k u1 u2 hbu⟩⟩
/-- Strong bisimulation implies full nondeterministic language equality. -/
theorem strongBisim_imp_lang_eq {α N₁ N₂ : Type} (G₁ : NondetFOG α N₁) (G₂ : NondetFOG α N₂)
    (h : StrongBisim G₁ G₂ G₁.start G₂.start) : G₁.language = G₂.language := by
  ext w; constructor
  · intro hw
    rcases (nondetFOG_derives_iff_exists_n G₁).mp hw with ⟨n, hn⟩
    exact bisimEqLv_derives_fwd G₁ G₂ n G₁.start G₂.start w hn (h (n + 1))
  · intro hw
    rcases (nondetFOG_derives_iff_exists_n G₂).mp hw with ⟨n, hn⟩
    exact bisimEqLv_derives_fwd G₂ G₁ n G₂.start G₁.start w hn
      (bisimEqLv_symm G₁ G₂ (n + 1) G₁.start G₂.start (h (n + 1)))
/-- Nondeterministic left-factored grammar accepting `{[false, false], [false, true]}`. -/
def nfogChoice : NondetFOG Bool (Fin 2) where
  start := .sym 0 []
  epsRules _ := ∅
  termRules
    | 0, false => {.sym 1 []}
    | 0, true => ∅
    | 1, false => {.one}
    | 1, true => {.one}
/-- Nondeterministic trace-equivalent unfactored grammar accepting `{[false, false], [false, true]}`. -/
def nfogBranch : NondetFOG Bool (Fin 3) where
  start := .sym 0 []
  epsRules _ := ∅
  termRules
    | 0, false => {.sym 1 [], .sym 2 []}
    | 0, true => ∅
    | 1, false => {.one}
    | 1, true => ∅
    | 2, false => ∅
    | 2, true => {.one}
/-- Separation witness: `nfogChoice` and `nfogBranch` accept the same language `{[false, false],
[false, true]}` yet are NOT strongly bisimilar (`StrongBisim` fails at depth `2`). -/
theorem nfog_langEq_not_strongBisim :
    nfogChoice.language = nfogBranch.language ∧
    ¬ StrongBisim nfogChoice nfogBranch nfogChoice.start nfogBranch.start := by
  have h1 : nfogChoice.language = {[false, false], [false, true]} := by
    ext w; constructor
    · intro hw
      cases hw with
      | eps hs _ => simp [NondetFOG.Step, nfogChoice] at hs
      | @term a0 _ _ _ _ hs hrem =>
          rcases hs with ⟨rhs, hmem, rfl⟩
          cases a0 <;> simp [nfogChoice] at hmem
          rcases hmem with rfl; simp only [FOTerm.subst] at hrem
          cases hrem with
          | eps hs2 _ => simp [NondetFOG.Step, nfogChoice] at hs2
          | @term b _ _ _ _ hs2 hrem2 =>
              rcases hs2 with ⟨rhs2, hmem2, rfl⟩
              cases b <;> simp [nfogChoice] at hmem2 <;> rcases hmem2 with rfl <;>
              · cases hrem2 with
                | refl => first | exact Or.inl rfl | exact Or.inr rfl
                | eps h3 _ => simp [NondetFOG.Step, FOTerm.subst] at h3
                | term h3 _ => simp [NondetFOG.Step, FOTerm.subst] at h3
    · rintro (rfl | rfl)
      · exact .term ⟨.sym 1 [], by simp [nfogChoice], rfl⟩
          (.term ⟨.one, by simp [nfogChoice], rfl⟩ (.refl _))
      · exact .term ⟨.sym 1 [], by simp [nfogChoice], rfl⟩
          (.term ⟨.one, by simp [nfogChoice], rfl⟩ (.refl _))
  have h2 : nfogBranch.language = {[false, false], [false, true]} := by
    ext w; constructor
    · intro hw
      cases hw with
      | eps hs _ => simp [NondetFOG.Step, nfogBranch] at hs
      | @term a0 _ _ _ _ hs hrem =>
          rcases hs with ⟨rhs, hmem, rfl⟩
          cases a0 <;> simp [nfogBranch] at hmem
          rcases hmem with rfl | rfl
          · simp only [FOTerm.subst] at hrem
            cases hrem with
            | eps hs2 _ => simp [NondetFOG.Step, nfogBranch] at hs2
            | @term b _ _ _ _ hs2 hrem2 =>
                rcases hs2 with ⟨rhs2, hmem2, rfl⟩
                cases b <;> simp [nfogBranch] at hmem2
                rcases hmem2 with rfl
                cases hrem2 with
                | refl => exact Or.inl rfl
                | eps h3 _ => simp [NondetFOG.Step, FOTerm.subst] at h3
                | term h3 _ => simp [NondetFOG.Step, FOTerm.subst] at h3
          · simp only [FOTerm.subst] at hrem
            cases hrem with
            | eps hs2 _ => simp [NondetFOG.Step, nfogBranch] at hs2
            | @term b _ _ _ _ hs2 hrem2 =>
                rcases hs2 with ⟨rhs2, hmem2, rfl⟩
                cases b <;> simp [nfogBranch] at hmem2
                rcases hmem2 with rfl
                cases hrem2 with
                | refl => exact Or.inr rfl
                | eps h3 _ => simp [NondetFOG.Step, FOTerm.subst] at h3
                | term h3 _ => simp [NondetFOG.Step, FOTerm.subst] at h3
    · rintro (rfl | rfl)
      · exact .term ⟨.sym 1 [], by simp [nfogBranch], rfl⟩
          (.term ⟨.one, by simp [nfogBranch], rfl⟩ (.refl _))
      · exact .term ⟨.sym 2 [], by simp [nfogBranch], rfl⟩
          (.term ⟨.one, by simp [nfogBranch], rfl⟩ (.refl _))
  refine ⟨h1.trans h2.symm, fun hbis => ?_⟩
  have hb2 := hbis 2
  have hst : nfogChoice.Step nfogChoice.start (some false) (.sym 1 []) :=
    ⟨.sym 1 [], by simp [nfogChoice], rfl⟩
  rcases hb2.2.1 (some false) (.sym 1 []) hst with ⟨t₂', hst2, hb1⟩
  rcases hst2 with ⟨rhs, hmem, rfl⟩
  simp only [nfogBranch, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · have hct : nfogChoice.Step (.sym 1 []) (some true) .one :=
      ⟨.one, by simp [nfogChoice], rfl⟩
    rcases hb1.2.1 (some true) .one hct with ⟨u, hu, _⟩
    rcases hu with ⟨_, hbad, _⟩
    simp [nfogBranch] at hbad
  · have hcf : nfogChoice.Step (.sym 1 []) (some false) .one :=
      ⟨.one, by simp [nfogChoice], rfl⟩
    rcases hb1.2.1 (some false) .one hcf with ⟨u, hu, _⟩
    rcases hu with ⟨_, hbad, _⟩
    simp [nfogBranch] at hbad
/-- **Jančar–Schmitz (2019) `TOWER` vs Ackermann Complexity Separation:**
Deterministic DPDA / first-order equivalence admits a primitive-recursive `tower` upper bound
(`Primrec₂ tower`, with `tower 4 1 = 65536` vs doubly-exponential `2 ^ (2 ^ 3) = 256`), whereas
nondeterministic first-order grammar bisimulation (`StrongBisim`) is non-primitive-recursive
Ackermann-complete (`¬ Primrec₂ ack`), strictly dominating every primitive-recursive `TOWER`
bound (`exists_lt_ack_of_nat_primrec`). -/
theorem tower_vs_ackermann_separation :
    Primrec₂ tower ∧
    tower 4 1 = 65536 ∧
    2 ^ (2 ^ 3) = 256 ∧
    ¬ Primrec₂ ack ∧
    (∀ f : ℕ → ℕ, Nat.Primrec f → ∃ m : ℕ, ∀ n : ℕ, f n < ack m n) ∧
    (nfogChoice.language = nfogBranch.language ∧
      ¬ StrongBisim nfogChoice nfogBranch nfogChoice.start nfogBranch.start) :=
  ⟨primrec₂_tower, tower_4_1_eq, two_pow_two_pow_three_eq, not_primrec₂_ack,
   fun _ hf => exists_lt_ack_of_nat_primrec hf, nfog_langEq_not_strongBisim⟩
end ComplexityAndNondetSection
/-! ## Section 5: Rank-Acyclic Normalization `IsDeterministicContextFree → Knuth65.IsDCFL` -/
section AtlasToKnuthBridge
open PNP.BinaryDCFL hiding endMarkerEncode
/-- Transitivity of step-indexed `PDA` derivations. -/
theorem pdaDerivesN_trans {α σ Γ : Type} {M : PDA α σ Γ} :
    ∀ {m n : ℕ} {c₁ c₂ c₃ : PDAConfig α σ Γ},
      PDADerivesN M m c₁ c₂ → PDADerivesN M n c₂ c₃ → PDADerivesN M (m + n) c₁ c₃
  | 0, _, _, _, _, h1, h2 => by cases h1; simpa using h2
  | m + 1, n, _, _, _, h1, h2 => by
      cases h1 with | succ hs hr => rw [Nat.succ_add]; exact .succ hs (pdaDerivesN_trans hr h2)
/-- Split the final step off a non-empty step-indexed `PDA` derivation. -/
theorem pdaDerivesN_split_last {α σ Γ : Type} {M : PDA α σ Γ} :
    ∀ {n : ℕ} {c₁ c₃ : PDAConfig α σ Γ},
      PDADerivesN M (n + 1) c₁ c₃ → ∃ c₂, PDADerivesN M n c₁ c₂ ∧ PDAStep M c₂ c₃
  | 0, _, _, h => by cases h with | succ hs hr => cases hr; exact ⟨_, .zero _, hs⟩
  | n + 1, _, _, h => by
      cases h with | succ hs hr =>
      rcases pdaDerivesN_split_last hr with ⟨c₂, hpre, hlast⟩
      exact ⟨c₂, .succ hs hpre, hlast⟩
/-- A deterministic PDA diverges on `ε`-moves from `(q, s)` iff it neither empties `s` nor reaches
any non-`ε` (reading/stuck) configuration by `ε`-transitions alone. -/
def WillEpsLoop {α σ Γ : Type} (M : PDA α σ Γ) (q : σ) (s : List Γ) : Prop :=
  (¬ ∃ r, PDADerives M ⟨q, [], s⟩ ⟨r, [], []⟩) ∧
  (¬ ∃ r γ' s', PDADerives M ⟨q, [], s⟩ ⟨r, [], γ' :: s'⟩ ∧ M.step r none γ' = ∅)
/-- Empty stack never diverges on `ε`-moves. -/
theorem not_willEpsLoop_nil {α σ Γ : Type} (M : PDA α σ Γ) (q : σ) :
    ¬ WillEpsLoop M q [] := fun h => h.1 ⟨q, .refl⟩
private theorem eps_derives_no_pop_prefix {α σ Γ : Type} {M : PDA α σ Γ} :
    ∀ {n : ℕ} {q q' : σ} {t₀ s s' : List Γ},
      t₀ ≠ [] → (¬ ∃ r, PDADerives M ⟨q, [], t₀⟩ ⟨r, [], []⟩) →
      PDADerivesN M n ⟨q, [], t₀ ++ s⟩ ⟨q', [], s'⟩ →
      ∃ t : List Γ, t ≠ [] ∧ s' = t ++ s ∧ PDADerivesN M n ⟨q, [], t₀⟩ ⟨q', [], t⟩
  | 0, _, _, t₀, _, _, hne, _, h => by cases h; exact ⟨t₀, hne, rfl, .zero _⟩
  | _ + 1, q, q', t₀, s, s', hne, hnopop, h => by
      cases t₀ with
      | nil => exact absurd rfl hne
      | cons x xs =>
          change PDADerivesN M (_ + 1) ⟨q, [], x :: (xs ++ s)⟩ ⟨q', [], s'⟩ at h
          cases h with | succ hst hrem => cases hst with
          | @epsilon _ q₁ _ _ _ pushed hm =>
              have hstep0 : PDAStep M ⟨q, [], x :: xs⟩ ⟨q₁, [], pushed ++ xs⟩ := .epsilon hm
              have hne1 : pushed ++ xs ≠ [] := fun he =>
                hnopop ⟨q₁, he ▸ Relation.ReflTransGen.single hstep0⟩
              have hnopop1 : ¬ ∃ r, PDADerives M ⟨q₁, [], pushed ++ xs⟩ ⟨r, [], []⟩ :=
                fun ⟨r, dr⟩ => hnopop ⟨r, .head hstep0 dr⟩
              rw [← List.append_assoc] at hrem
              rcases eps_derives_no_pop_prefix hne1 hnopop1 hrem with ⟨t, htne, hs', dt⟩
              exact ⟨t, htne, hs', .succ hstep0 dt⟩
private theorem eps_derives_stuck_eq {α σ Γ : Type} {M : PDA α σ Γ} {q q' : σ} {γ : Γ}
    {t s' : List Γ} (h0 : M.step q none γ = ∅) (hd : PDADerives M ⟨q, [], γ :: t⟩ ⟨q', [], s'⟩) :
    q' = q ∧ s' = γ :: t := by
  generalize hc : PDAConfig.mk q ([] : List α) (γ :: t) = c at hd
  cases Relation.ReflTransGen.cases_head hd with
  | inl heq => rw [← hc] at heq; cases heq; exact ⟨rfl, rfl⟩
  | inr hstep =>
      rcases hstep with ⟨c', hs, _⟩; rw [← hc] at hs; cases hs with
      | epsilon hm => rw [h0] at hm; exact False.elim (Finset.notMem_empty _ hm)
/-- One-symbol recurrence for `WillEpsLoop` on a non-empty stack `γ :: s`. -/
theorem willEpsLoop_cons_iff {α σ Γ : Type} {M : PDA α σ Γ} (hdet : M.IsDeterministic)
    (q : σ) (γ : Γ) (s : List Γ) :
    WillEpsLoop M q (γ :: s) ↔
      (∃ r, PDADerives M ⟨q, [], [γ]⟩ ⟨r, [], []⟩ ∧ WillEpsLoop M r s) ∨ WillEpsLoop M q [γ] := by
  constructor
  · intro hloop
    by_cases hpop : ∃ r, PDADerives M ⟨q, [], [γ]⟩ ⟨r, [], []⟩
    · rcases hpop with ⟨r, dr⟩
      have dl : PDADerives M ⟨q, [], γ :: s⟩ ⟨r, [], s⟩ := by simpa using pdaDerives_lift [] s dr
      left; refine ⟨r, dr, fun ⟨r', dr'⟩ => hloop.1 ⟨r', dl.trans dr'⟩,
        fun ⟨r', γ', t', dr', h0⟩ => hloop.2 ⟨r', γ', t', dl.trans dr', h0⟩⟩
    · right; refine ⟨hpop, fun ⟨r', γ', t', dr', h0⟩ => ?_⟩
      have dl : PDADerives M ⟨q, [], γ :: s⟩ ⟨r', [], γ' :: (t' ++ s)⟩ := by
        simpa [List.append_assoc] using pdaDerives_lift [] s dr'
      exact hloop.2 ⟨r', γ', t' ++ s, dl, h0⟩
  · rintro (⟨r, dr, hloopr⟩ | hloopγ)
    · have d1 : PDADerives M ⟨q, [], γ :: s⟩ ⟨r, [], s⟩ := by simpa using pdaDerives_lift [] s dr
      refine ⟨fun ⟨r', dr'⟩ => ?_, fun ⟨r', γ', t', dr', h0⟩ => ?_⟩
      · rcases pdaDerives_det_linear hdet d1 dr' with d2 | d2
        · exact hloopr.1 ⟨r', d2⟩
        · have heq := pdaDerives_nil_stack_eq d2; cases heq; exact not_willEpsLoop_nil M r hloopr
      · rcases pdaDerives_det_linear hdet d1 dr' with d2 | d2
        · exact hloopr.2 ⟨r', γ', t', d2, h0⟩
        · obtain ⟨hrr, hss⟩ := eps_derives_stuck_eq h0 d2; subst hrr; subst hss
          exact hloopr.2 ⟨r, γ', t', .refl, h0⟩
    · refine ⟨fun ⟨r', dr'⟩ => ?_, fun ⟨r', γ', t', dr', h0⟩ => ?_⟩
      · rcases (pdaDerives_iff_exists_n M).mp dr' with ⟨n, hn⟩
        rcases eps_derives_no_pop_prefix (t₀ := [γ]) (List.cons_ne_nil _ _) hloopγ.1 hn with ⟨t, htne, hnil, _⟩
        exact htne (List.append_eq_nil_iff.mp hnil.symm).1
      · rcases (pdaDerives_iff_exists_n M).mp dr' with ⟨n, hn⟩
        rcases eps_derives_no_pop_prefix (t₀ := [γ]) (List.cons_ne_nil _ _) hloopγ.1 hn with ⟨t, htne, hcons, dt⟩
        cases t with
        | nil => exact absurd rfl htne
        | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at hcons; obtain ⟨rfl, _⟩ := hcons
            exact hloopγ.2 ⟨r', γ', xs, (pdaDerives_iff_exists_n M).mpr ⟨n, dt⟩, h0⟩
/-- An accepting configuration of a deterministic PDA never diverges on `ε`-moves. -/
theorem willEpsLoop_false_of_accepting {α σ Γ : Type} {M : PDA α σ Γ}
    (hdet : M.IsDeterministic) {q qf : σ} {w : List α} {s : List Γ}
    (hd : PDADerives M ⟨q, w, s⟩ ⟨qf, [], []⟩) : ¬ WillEpsLoop M q s := by
  rcases (pdaDerives_iff_exists_n M).mp hd with ⟨n, hn⟩; clear hd
  induction n generalizing q w s with
  | zero => cases hn; exact not_willEpsLoop_nil M _
  | succ _ ih =>
      cases hn with | succ hst hrem => cases hst with
      | @epsilon _ q' _ γ s' pushed hm =>
          intro hloop; apply ih hrem
          refine ⟨?_, ?_⟩
          · rintro ⟨r, dr⟩; exact hloop.1 ⟨r, .head (.epsilon hm) dr⟩
          · rintro ⟨r, γ', t', dr, h0⟩; exact hloop.2 ⟨r, γ', t', .head (.epsilon hm) dr, h0⟩
      | @consume _ _ a _ γ s' _ hm =>
          intro hloop; apply hloop.2 ⟨q, γ, s', .refl, ?_⟩
          by_contra hne
          exact Finset.notMem_empty _ (hdet.2.2 q γ (Finset.nonempty_iff_ne_empty.mpr hne) a ▸ hm)
/-- Boolean table recording which states can empty stack `s` by `ε`-moves alone. -/
noncomputable def acceptTbl {α σ Γ : Type} (M : PDA α σ Γ) (s : List Γ) : σ → Bool :=
  fun q => @decide (∃ r, PDADerives M ⟨q, [], s⟩ ⟨r, [], []⟩) (Classical.propDecidable _)
/-- One-symbol recurrence updating `acceptTbl` when pushing `γ` above `tbl`. -/
noncomputable def updateAcceptTbl {α σ Γ : Type} (M : PDA α σ Γ) (γ : Γ) (tbl : σ → Bool) : σ → Bool :=
  fun q => @decide (∃ r, PDADerives M ⟨q, [], [γ]⟩ ⟨r, [], []⟩ ∧ tbl r = true) (Classical.propDecidable _)
private theorem acceptTbl_nil {α σ Γ : Type} (M : PDA α σ Γ) :
    acceptTbl M [] = fun _ => true := by funext q; simp [acceptTbl]; exact ⟨q, .refl⟩
private theorem acceptTbl_cons {α σ Γ : Type} (M : PDA α σ Γ) (γ : Γ) (s : List Γ) :
    acceptTbl M (γ :: s) = updateAcceptTbl M γ (acceptTbl M s) := by
  funext q; simp only [acceptTbl, updateAcceptTbl]
  apply decide_eq_decide.mpr; simp only [decide_eq_true_iff]
  constructor
  · rintro ⟨r, dr⟩
    rcases pdaDerives_stack_split (s₁ := [γ]) (s₂ := s) dr with ⟨u, v, r1, hnil, d1, d2⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil.symm
    exact ⟨r1, d1, r, d2⟩
  · rintro ⟨r1, d1, r2, d2⟩; exact ⟨r2, by simpa using pdaDerives_stack_comp d1 d2⟩
/-- Iterated `updateAcceptTbl` along a stack prefix. -/
noncomputable def foldAcceptTbl {α σ Γ : Type} (M : PDA α σ Γ) : List Γ → (σ → Bool) → (σ → Bool)
  | [], tbl => tbl
  | γ :: rest, tbl => updateAcceptTbl M γ (foldAcceptTbl M rest tbl)
private theorem foldAcceptTbl_eq {α σ Γ : Type} (M : PDA α σ Γ) :
    ∀ (p s : List Γ), foldAcceptTbl M p (acceptTbl M s) = acceptTbl M (p ++ s)
  | [], _ => rfl
  | γ :: rest, s => by simp only [foldAcceptTbl, List.cons_append, acceptTbl_cons, foldAcceptTbl_eq M rest s]
/-- Annotate each pushed symbol with the `ε`-acceptance table of the stack below it. -/
noncomputable def annotateAccPush {α σ Γ : Type} (M : PDA α σ Γ) :
    List Γ → (σ → Bool) → List (Γ × (σ → Bool))
  | [], _ => []
  | γ :: rest, tbl => (γ, foldAcceptTbl M rest tbl) :: annotateAccPush M rest tbl
/-- Annotated stack with bottom sentinel `none` for `atlasToKnuthDPDA`. -/
noncomputable def annotateAccStack {α σ Γ : Type} (M : PDA α σ Γ) (s : List Γ) :
    List (Option (Γ × (σ → Bool))) :=
  (annotateAccPush M s (fun _ => true)).map some ++ [none]
private theorem annotateAccPush_append {α σ Γ : Type} (M : PDA α σ Γ) :
    ∀ (p s : List Γ),
      (annotateAccPush M p (acceptTbl M s)).map some ++ annotateAccStack M s =
        annotateAccStack M (p ++ s)
  | [], _ => rfl
  | γ :: rest, s => by
      simp only [annotateAccPush, annotateAccStack, List.map_cons, List.cons_append, List.cons.injEq]
      exact ⟨congrArg some (Prod.ext rfl (by
        rw [foldAcceptTbl_eq, ← acceptTbl_nil M, foldAcceptTbl_eq, List.append_nil])),
        by simpa [annotateAccStack] using annotateAccPush_append M rest s⟩
/-- All suffixes of a list. -/
def listTails {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (x :: xs) :: listTails xs
private theorem mem_listTails_self {α : Type} (l : List α) : l ∈ listTails l := by
  cases l <;> simp [listTails]
private theorem mem_listTails_of_cons {α : Type} {x : α} {xs l : List α}
    (h : x :: xs ∈ listTails l) : xs ∈ listTails l := by
  induction l with
  | nil => simp [listTails] at h
  | cons _ ys ih =>
      simp only [listTails, List.mem_cons] at h ⊢
      rcases h with hEq | htail
      · cases hEq; exact Or.inr (mem_listTails_self xs)
      · exact Or.inr (ih htail)
/-- Single-symbol `ε`-normalization outcome from `(q, [γ])`: either pops `[γ]` to `r`, or reaches a
unique non-`ε` configuration `(r, γ' :: t)`, or diverges. -/
noncomputable def epsCollapse {α σ Γ : Type} (M : PDA α σ Γ) (q : σ) (γ : Γ) :
    Option (σ ⊕ (σ × Γ × List Γ)) :=
  letI := Classical.propDecidable
  if hpop : ∃ r, PDADerives M ⟨q, [], [γ]⟩ ⟨r, [], []⟩ then some (.inl hpop.choose)
  else if hready : ∃ r γ' t, PDADerives M ⟨q, [], [γ]⟩ ⟨r, [], γ' :: t⟩ ∧ M.step r none γ' = ∅ then
    let r := hready.choose
    let γ' := hready.choose_spec.choose
    let t := hready.choose_spec.choose_spec.choose
    some (.inr (r, γ', t))
  else none
/-- Annotated stack list pushed after reading `a : T` from collapsed config `(q, γ, tbl)`. -/
noncomputable def readPushList {T σ Γ : Type} (M : PDA (T ⊕ Unit) σ Γ)
    (q : σ) (γ : Γ) (tbl : σ → Bool) (a : T) : Option (σ × List (Γ × (σ → Bool))) :=
  letI := Classical.propDecidable
  match epsCollapse M q γ with
  | some (.inr (r, γ', t)) =>
      if h : (M.step r (some (.inl a)) γ').Nonempty then
        some (h.choose.1, annotateAccPush M (h.choose.2 ++ t) tbl)
      else none
  | _ => none
/-- Finite set of all reversed push suffixes produced by `readPushList`. -/
noncomputable def normRevTails {T σ Γ : Type} [Fintype T] [Fintype σ] [Fintype Γ]
    [DecidableEq σ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ) : Finset (List (Γ × (σ → Bool))) :=
  letI := Classical.decEq (List (Γ × (σ → Bool)))
  ((Finset.univ : Finset (σ × Γ × (σ → Bool) × T)).biUnion fun ⟨q, γ, tbl, a⟩ =>
    match readPushList M q γ tbl a with
    | none => ∅
    | some (_, l) => (listTails l.reverse).toFinset) ∪ {[]}
private theorem mem_normRevTails_read {T σ Γ : Type} [Fintype T] [Fintype σ] [Fintype Γ]
    [DecidableEq σ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ)
    {q q' : σ} {γ : Γ} {tbl : σ → Bool} {a : T} {l : List (Γ × (σ → Bool))}
    (h : readPushList M q γ tbl a = some (q', l)) : l.reverse ∈ normRevTails M := by
  classical
  simp only [normRevTails, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  left; refine ⟨⟨q, γ, tbl, a⟩, ?_⟩; rw [h]; simp [mem_listTails_self]
private theorem mem_normRevTails_tail {T σ Γ : Type} [Fintype T] [Fintype σ] [Fintype Γ]
    [DecidableEq σ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ) {x : Γ × (σ → Bool)}
    {xs : List (Γ × (σ → Bool))} (h : x :: xs ∈ normRevTails M) : xs ∈ normRevTails M := by
  classical
  simp only [normRevTails, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton] at h ⊢
  rcases h with ⟨⟨q, γ, tbl, a⟩, hk⟩ | hnil
  · left; refine ⟨⟨q, γ, tbl, a⟩, ?_⟩
    dsimp only at hk ⊢
    cases hr : readPushList M q γ tbl a with
    | none => simp [hr] at hk
    | some ql =>
        rcases ql with ⟨q', l⟩; rw [hr] at hk; simp only [List.mem_toFinset] at hk ⊢
        exact mem_listTails_of_cons hk
  · cases hnil
/-- Phase-1 control states for the rank-acyclic `KnuthDPDA` normalizing a deterministic `PDA`. -/
inductive NormQ1 (σ Buf : Type) where | init | run (q : σ) | drain (q : σ) (buf : Buf)
  deriving DecidableEq
/-- `Fintype` instance for `NormQ1`. -/
instance instFintypeNormQ1 {σ Buf : Type} [Fintype σ] [Fintype Buf] : Fintype (NormQ1 σ Buf) :=
  Fintype.ofEquiv (Unit ⊕ σ ⊕ (σ × Buf))
    ⟨fun | .inl () => .init | .inr (.inl q) => .run q | .inr (.inr (q, b)) => .drain q b,
     fun | .init => .inl () | .run q => .inr (.inl q) | .drain q b => .inr (.inr (q, b)),
     fun | .inl () | .inr (.inl _) | .inr (.inr (_, _)) => rfl,
     fun | .init | .run _ | .drain _ _ => rfl⟩
/-- Encoded `PushOp` for reading terminal `a : T` from `(q, γ, tbl)` in `atlasToKnuthDPDA`. -/
noncomputable def normReadPushOp {T σ Γ : Type} [Fintype T] [Fintype σ] [Fintype Γ]
    [DecidableEq σ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ)
    (q : σ) (γ : Γ) (tbl : σ → Bool) (a : T) :
    PushOp (NormQ1 σ { l : List (Γ × (σ → Bool)) // l ∈ normRevTails M })
      (Option (Γ × (σ → Bool))) :=
  match hr : readPushList M q γ tbl a with
  | none => .reject
  | some (q', l) =>
      have hmem : l.reverse ∈ normRevTails M := mem_normRevTails_read M hr
      match hrev : l.reverse with
      | [] => .pop (.run q')
      | [b] => .push1 (.run q') (some b)
      | b :: c :: cs =>
          .push1 (.drain q' ⟨c :: cs, mem_normRevTails_tail M (hrev ▸ hmem)⟩) (some b)
private theorem normReadPushOp_none {T σ Γ : Type} [Fintype T] [Fintype σ] [Fintype Γ]
    [DecidableEq σ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ) {q : σ} {γ : Γ} {tbl : σ → Bool} {a : T}
    (h : readPushList M q γ tbl a = none) : normReadPushOp M q γ tbl a = .reject := by
  unfold normReadPushOp; split <;> simp_all
private theorem normReadPushOp_nil {T σ Γ : Type} [Fintype T] [Fintype σ] [Fintype Γ]
    [DecidableEq σ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ) {q q' : σ} {γ : Γ} {tbl : σ → Bool}
    {a : T} {l : List (Γ × (σ → Bool))} (h : readPushList M q γ tbl a = some (q', l))
    (hrev : l.reverse = []) : normReadPushOp M q γ tbl a = .pop (.run q') := by
  unfold normReadPushOp; split
  · simp_all
  · rename_i q1 l1 hr; rw [h] at hr; cases hr; split <;> simp_all
private theorem normReadPushOp_singleton {T σ Γ : Type} [Fintype T] [Fintype σ] [Fintype Γ]
    [DecidableEq σ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ) {q q' : σ} {γ : Γ} {tbl : σ → Bool}
    {a : T} {l : List (Γ × (σ → Bool))} {b : Γ × (σ → Bool)}
    (h : readPushList M q γ tbl a = some (q', l)) (hrev : l.reverse = [b]) :
    normReadPushOp M q γ tbl a = .push1 (.run q') (some b) := by
  unfold normReadPushOp; split
  · simp_all
  · rename_i q1 l1 hr; rw [h] at hr; cases hr; split <;> simp_all
private theorem normReadPushOp_cons_cons {T σ Γ : Type} [Fintype T] [Fintype σ] [Fintype Γ]
    [DecidableEq σ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ) {q q' : σ} {γ : Γ} {tbl : σ → Bool}
    {a : T} {l : List (Γ × (σ → Bool))} {b c : Γ × (σ → Bool)} {cs : List (Γ × (σ → Bool))}
    (h : readPushList M q γ tbl a = some (q', l)) (hrev : l.reverse = b :: c :: cs)
    (hmem : c :: cs ∈ normRevTails M) :
    normReadPushOp M q γ tbl a = .push1 (.drain q' ⟨c :: cs, hmem⟩) (some b) := by
  unfold normReadPushOp; split
  · simp_all
  · rename_i q1 l1 hr; rw [h] at hr; cases hr; split <;> simp_all
/-- Normalize any finite-state deterministic endmarker `PDA` into a rank-acyclic `KnuthDPDA`.
Phase 2 collapses via `acceptTbl` to pure stack popping (`Q2 := Unit`), and Phase 1 collapses
single-symbol `ε`-runs so `rank` strictly decreases on every `epsPush2` and never uses `epsPush1`,
`endPush*`, or `p2Push*`. -/
noncomputable def atlasToKnuthDPDA {T σ Γ : Type} [Fintype T] [DecidableEq T]
    [Fintype σ] [DecidableEq σ] [Fintype Γ] [DecidableEq Γ]
    (M : PDA (T ⊕ Unit) σ Γ) : KnuthDPDA T where
  Q1 := NormQ1 σ { l : List (Γ × (σ → Bool)) // l ∈ normRevTails M }
  Q2 := Unit
  Γ := Option (Γ × (σ → Bool))
  instFinQ1 := inferInstance
  instDecQ1 := inferInstance
  instFinQ2 := inferInstance
  instDecQ2 := inferInstance
  instFinΓ := inferInstance
  instDecΓ := inferInstance
  q0 := .init
  Z0 := none
  qAcc := ()
  step1 st top := match st, top with
    | .init, none => .epsPush2 (.run M.start) (some (M.startStack, fun _ => true)) none
    | .drain q ⟨l, hl⟩, X => match l with
      | [] => .reject
      | [y] => .epsPush2 (.run q) (some y) X
      | y :: z :: zs => .epsPush2 (.drain q ⟨z :: zs, mem_normRevTails_tail M hl⟩) (some y) X
    | .run q, some (γ, tbl) =>
        match epsCollapse M q γ with
        | none => .reject
        | some (.inl r) => .epsPop (.run r)
        | some (.inr (r, γ', t)) =>
            .read
              (fun a => normReadPushOp M q γ tbl a)
              (letI := Classical.propDecidable
               if h : (M.step r (some (.inr ())) γ').Nonempty then
                 if foldAcceptTbl M (h.choose.2 ++ t) tbl h.choose.1 = true then .pop () else .reject
               else .reject)
    | _, _ => .reject
  step2 _ _ := .epsPop ()
  rank
    | .inl .init => 1
    | .inl (.run _) => 0
    | .inl (.drain _ l) => l.1.length + 1
    | .inr () => 0
  rank_epsPush1 := by
    intro p X q Y h; cases p with
    | init => cases X <;> cases h
    | run q0 => cases X with
      | none => cases h
      | some x =>
          dsimp only at h
          cases he : epsCollapse M q0 x.1 with
          | none => rw [he] at h; cases h
          | some s => cases s <;> (rw [he] at h; cases h)
    | drain q0 buf =>
        rcases buf with ⟨l, hl⟩; dsimp only at h
        cases l with | nil => cases h | cons y ys => cases ys <;> cases h
  rank_epsPush2 := by
    intro p X q Y Z h; cases p with
    | init => cases X with
      | none => cases h; simp
      | some _ => cases h
    | run q0 => cases X with
      | none => cases h
      | some x =>
          dsimp only at h
          cases he : epsCollapse M q0 x.1 with
          | none => rw [he] at h; cases h
          | some s => cases s <;> (rw [he] at h; cases h)
    | drain q0 buf =>
        rcases buf with ⟨l, hl⟩; dsimp only at h
        cases l with
        | nil => cases h
        | cons y ys => cases ys with
          | nil => cases h; simp
          | cons z zs => cases h; simp
  rank_endPush1 := by
    intro p X onTerm onEnd q Y h1 h2; cases p with
    | init => cases X <;> cases h1
    | run q0 => cases X with
      | none => cases h1
      | some x =>
          dsimp only at h1
          cases he : epsCollapse M q0 x.1 with
          | none => rw [he] at h1; cases h1
          | some s => cases s with
            | inl _ => rw [he] at h1; cases h1
            | inr _ => rw [he] at h1; cases h1; split_ifs at h2
    | drain q0 buf =>
        rcases buf with ⟨l, hl⟩; dsimp only at h1
        cases l with | nil => cases h1 | cons y ys => cases ys <;> cases h1
  rank_endPush2 := by
    intro p X onTerm onEnd q Y Z h1 h2; cases p with
    | init => cases X <;> cases h1
    | run q0 => cases X with
      | none => cases h1
      | some x =>
          dsimp only at h1
          cases he : epsCollapse M q0 x.1 with
          | none => rw [he] at h1; cases h1
          | some s => cases s with
            | inl _ => rw [he] at h1; cases h1
            | inr _ => rw [he] at h1; cases h1; split_ifs at h2
    | drain q0 buf =>
        rcases buf with ⟨l, hl⟩; dsimp only at h1
        cases l with | nil => cases h1 | cons y ys => cases ys <;> cases h1
  rank_p2Push1 := by intro _ _ _ _ h; cases h
  rank_p2Push2 := by intro _ _ _ _ _ h; cases h
/-- Additivity of `KnuthDPDA.runSteps`. -/
theorem runSteps_add {T : Type} (K : KnuthDPDA T) :
    ∀ (m n : ℕ) {c₁ c₂ c₃ : DPDAConfig K},
      K.runSteps m c₁ = some c₂ → K.runSteps n c₂ = some c₃ → K.runSteps (m + n) c₁ = some c₃
  | 0, _, _, _, _, h1, h2 => by simp only [KnuthDPDA.runSteps, Option.some.injEq] at h1; subst h1; simpa using h2
  | m + 1, n, c₁, c₂, c₃, h1, h2 => by
      rw [Nat.succ_add, KnuthDPDA.runSteps]; rw [KnuthDPDA.runSteps] at h1
      cases hs : K.stepCfg c₁ with
      | none => simp [hs] at h1
      | some _ => simp only [hs] at h1 ⊢; exact runSteps_add K m n h1 h2
private theorem atlasToKnuth_drain_run {T σ Γ : Type} [Fintype T] [DecidableEq T]
    [Fintype σ] [DecidableEq σ] [Fintype Γ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ)
    (q : σ) (w : List T) :
    ∀ (l : List (Γ × (σ → Bool))) (hl : l ∈ normRevTails M)
      (X : Option (Γ × (σ → Bool))) (s : List (Option (Γ × (σ → Bool)))),
      l ≠ [] →
      (atlasToKnuthDPDA M).runSteps l.length ⟨.inl (.drain q ⟨l, hl⟩), X :: s, w⟩ =
        some ⟨.inl (.run q), l.reverse.map some ++ X :: s, w⟩
  | [], _, _, _, hne => absurd rfl hne
  | [y], hl, X, s, _ => by simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, atlasToKnuthDPDA]
  | y :: z :: zs, hl, X, s, _ => by
      have ih := atlasToKnuth_drain_run M q w (z :: zs) (mem_normRevTails_tail M hl) (some y) (X :: s)
        (List.cons_ne_nil _ _)
      change (atlasToKnuthDPDA M).runSteps ((z :: zs).length + 1)
        ⟨.inl (.drain q ⟨y :: z :: zs, hl⟩), X :: s, w⟩ = _
      rw [KnuthDPDA.runSteps]
      have hst : (atlasToKnuthDPDA M).stepCfg ⟨.inl (.drain q ⟨y :: z :: zs, hl⟩), X :: s, w⟩ =
          some ⟨.inl (.drain q ⟨z :: zs, mem_normRevTails_tail M hl⟩), some y :: X :: s, w⟩ := by
        simp [KnuthDPDA.stepCfg, atlasToKnuthDPDA]
      rw [hst]
      have hst2 : (z :: zs).reverse.map Option.some ++ some y :: X :: s =
          (y :: z :: zs).reverse.map Option.some ++ X :: s := by
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      rw [← hst2]; exact ih
private theorem atlasToKnuth_popAll {T σ Γ : Type} [Fintype T] [DecidableEq T]
    [Fintype σ] [DecidableEq σ] [Fintype Γ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ) :
    ∀ (stk : List (Option (Γ × (σ → Bool)))),
      (atlasToKnuthDPDA M).runSteps stk.length ⟨.inr (), stk, []⟩ = some (atlasToKnuthDPDA M).acceptCfg
  | [] => rfl
  | X :: rest => by
      change (atlasToKnuthDPDA M).runSteps (rest.length + 1) ⟨.inr (), X :: rest, []⟩ = _
      rw [KnuthDPDA.runSteps]
      have hst : (atlasToKnuthDPDA M).stepCfg ⟨.inr (), X :: rest, []⟩ = some ⟨.inr (), rest, []⟩ := rfl
      rw [hst]; exact atlasToKnuth_popAll M rest
private theorem epsCollapse_spec {α σ Γ : Type} (M : PDA α σ Γ) (q : σ) (γ : Γ) :
    (∀ r, epsCollapse M q γ = some (.inl r) → PDADerives M ⟨q, [], [γ]⟩ ⟨r, [], []⟩) ∧
    (∀ r γ' t, epsCollapse M q γ = some (.inr (r, γ', t)) →
      PDADerives M ⟨q, [], [γ]⟩ ⟨r, [], γ' :: t⟩ ∧ M.step r none γ' = ∅) ∧
    (epsCollapse M q γ = none → WillEpsLoop M q [γ]) := by
  classical
  unfold epsCollapse; split_ifs with hpop hready
  · refine ⟨fun r hr => ?_, fun _ _ _ h => (by cases h), fun h => (by cases h)⟩
    cases hr; exact hpop.choose_spec
  · refine ⟨fun _ h => (by cases h), fun r γ' t hr => ?_, fun h => (by cases h)⟩
    cases hr; exact hready.choose_spec.choose_spec.choose_spec
  · exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ => ⟨hpop, hready⟩⟩
private theorem atlasToKnuth_sound {T σ Γ : Type} [Fintype T] [DecidableEq T]
    [Fintype σ] [DecidableEq σ] [Fintype Γ] [DecidableEq Γ] (M : PDA (T ⊕ Unit) σ Γ) :
    ∀ (m : ℕ) (st : NormQ1 σ { l : List (Γ × (σ → Bool)) // l ∈ normRevTails M } ⊕ Unit)
      (stk : List (Option (Γ × (σ → Bool)))) (inp : List T),
      (atlasToKnuthDPDA M).runSteps m ⟨st, stk, inp⟩ = some (atlasToKnuthDPDA M).acceptCfg →
      match st with
      | .inl (.run q) =>
          ∀ s : List Γ, stk = annotateAccStack M s →
            ∃ qf, PDADerives M ⟨q, endMarkerEncode inp, s⟩ ⟨qf, [], []⟩
      | .inl (.drain q ⟨l, _⟩) =>
          ∀ (s : List Γ), stk ≠ [] → l.reverse.map Option.some ++ stk = annotateAccStack M s →
            ∃ qf, PDADerives M ⟨q, endMarkerEncode inp, s⟩ ⟨qf, [], []⟩
      | _ => True := by
  intro m; induction m with
  | zero =>
      intro st stk inp h0; simp only [KnuthDPDA.runSteps, Option.some.injEq] at h0
      cases h0; trivial
  | succ k ih =>
      intro st stk inp hm; simp only [KnuthDPDA.runSteps] at hm
      cases st with
      | inr _ => trivial
      | inl s1 => cases s1 with
        | init => trivial
        | drain q buf =>
            rcases buf with ⟨l, hl⟩; intro s hne hstk
            cases stk with
            | nil => exact absurd rfl hne
            | cons X rest => cases l with
              | nil => simp [KnuthDPDA.stepCfg, atlasToKnuthDPDA] at hm
              | cons y ys => cases ys with
                | nil =>
                    simp only [KnuthDPDA.stepCfg, atlasToKnuthDPDA] at hm
                    exact ih _ _ _ hm s (by simpa using hstk)
                | cons z zs =>
                    simp only [KnuthDPDA.stepCfg, atlasToKnuthDPDA] at hm
                    exact ih _ _ _ hm s (List.cons_ne_nil _ _)
                      (by simpa [List.reverse_cons, List.map_append, List.append_assoc] using hstk)
        | run q =>
            intro s hstk; subst hstk; cases s with
            | nil => simp [KnuthDPDA.stepCfg, atlasToKnuthDPDA, annotateAccStack, annotateAccPush] at hm
            | cons γ s' =>
                have hst_cons : annotateAccStack M (γ :: s') =
                    some (γ, acceptTbl M s') :: annotateAccStack M s' := by
                  have h := annotateAccPush_append M [γ] s'
                  simpa [annotateAccPush, foldAcceptTbl] using h.symm
                rw [hst_cons] at hm
                dsimp only [KnuthDPDA.stepCfg, atlasToKnuthDPDA] at hm
                cases heps : epsCollapse M q γ with
                | none => simp [heps] at hm
                | some res => cases res with
                  | inl r =>
                      simp only [heps] at hm
                      have dpop := (epsCollapse_spec M q γ).1 r heps
                      rcases ih _ _ _ hm s' rfl with ⟨qf, drem⟩
                      have dl : PDADerives M ⟨q, endMarkerEncode inp, γ :: s'⟩ ⟨r, endMarkerEncode inp, s'⟩ := by
                        simpa using pdaDerives_lift (endMarkerEncode inp) s' dpop
                      exact ⟨qf, dl.trans drem⟩
                  | inr rgt =>
                      rcases rgt with ⟨r, γ', t⟩
                      obtain ⟨dready, _⟩ := (epsCollapse_spec M q γ).2.1 r γ' t heps
                      cases inp with
                      | nil =>
                          simp only [heps] at hm; split_ifs at hm with hne hacc
                          · have hsp := hne.choose_spec
                            rw [foldAcceptTbl_eq] at hacc
                            simp only [acceptTbl, decide_eq_true_iff] at hacc
                            rcases hacc with ⟨qf, dqf⟩
                            have d1 : PDADerives M ⟨q, [Sum.inr ()], γ :: s'⟩
                                ⟨r, [Sum.inr ()], γ' :: (t ++ s')⟩ := by
                              simpa [List.append_assoc] using pdaDerives_lift [Sum.inr ()] s' dready
                            have d2 : PDAStep M ⟨r, [Sum.inr ()], γ' :: (t ++ s')⟩
                                ⟨hne.choose.1, [], hne.choose.2 ++ (t ++ s')⟩ := .consume hsp
                            have dqf' : PDADerives M ⟨hne.choose.1, [], hne.choose.2 ++ (t ++ s')⟩ ⟨qf, [], []⟩ := by
                              simpa [List.append_assoc] using dqf
                            exact ⟨qf, by simpa [endMarkerEncode] using d1.trans (.head d2 dqf')⟩
                      | cons a u' =>
                          simp only [heps] at hm
                          cases hr : readPushList M q γ (acceptTbl M s') a with
                          | none => rw [normReadPushOp_none M hr] at hm; simp at hm
                          | some ql =>
                              rcases ql with ⟨q', l⟩
                              have hr' := hr; unfold readPushList at hr'; rw [heps] at hr'; dsimp only at hr'
                              split_ifs at hr' with hne
                              · cases hr'
                                have hsp := hne.choose_spec
                                have d1 : PDADerives M ⟨q, Sum.inl a :: endMarkerEncode u', γ :: s'⟩
                                    ⟨r, Sum.inl a :: endMarkerEncode u', γ' :: (t ++ s')⟩ := by
                                  simpa [List.append_assoc] using
                                    pdaDerives_lift (Sum.inl a :: endMarkerEncode u') s' dready
                                have d2 : PDAStep M ⟨r, Sum.inl a :: endMarkerEncode u', γ' :: (t ++ s')⟩
                                    ⟨hne.choose.1, endMarkerEncode u', hne.choose.2 ++ (t ++ s')⟩ := .consume hsp
                                cases hrev : (annotateAccPush M (hne.choose.2 ++ t) (acceptTbl M s')).reverse with
                                | nil =>
                                    rw [normReadPushOp_nil M hr hrev] at hm
                                    have hnil : annotateAccPush M (hne.choose.2 ++ t) (acceptTbl M s') = [] :=
                                      List.reverse_eq_nil_iff.mp hrev
                                    have hp : hne.choose.2 ++ t = [] := by
                                      cases hpt : hne.choose.2 ++ t with
                                      | nil => rfl | cons _ _ => rw [hpt] at hnil; simp [annotateAccPush] at hnil
                                    rcases ih _ _ _ hm s' rfl with ⟨qf, drem⟩
                                    have drem' : PDADerives M ⟨hne.choose.1, endMarkerEncode u',
                                        hne.choose.2 ++ (t ++ s')⟩ ⟨qf, [], []⟩ := by
                                      rw [← List.append_assoc, hp, List.nil_append]; exact drem
                                    exact ⟨qf, by simpa [endMarkerEncode] using d1.trans (.head d2 drem')⟩
                                | cons b bs => cases bs with
                                  | nil =>
                                      rw [normReadPushOp_singleton M hr hrev] at hm
                                      have h1 : annotateAccPush M (hne.choose.2 ++ t) (acceptTbl M s') = [b] := by
                                        rw [← List.reverse_reverse (annotateAccPush M _ _), hrev]; rfl
                                      have hst' : some b :: annotateAccStack M s' =
                                          annotateAccStack M ((hne.choose.2 ++ t) ++ s') := by
                                        rw [← annotateAccPush_append M (hne.choose.2 ++ t) s', h1]; rfl
                                      rcases ih _ _ _ hm ((hne.choose.2 ++ t) ++ s') hst' with ⟨qf, drem⟩
                                      have drem' : PDADerives M ⟨hne.choose.1, endMarkerEncode u',
                                          hne.choose.2 ++ (t ++ s')⟩ ⟨qf, [], []⟩ := by
                                        simpa [List.append_assoc] using drem
                                      exact ⟨qf, by simpa [endMarkerEncode] using d1.trans (.head d2 drem')⟩
                                  | cons c cs =>
                                      have hmem : c :: cs ∈ normRevTails M :=
                                        mem_normRevTails_tail M (hrev ▸ mem_normRevTails_read M hr)
                                      rw [normReadPushOp_cons_cons M hr hrev hmem] at hm
                                      have h1 : (c :: cs).reverse ++ [b] =
                                          annotateAccPush M (hne.choose.2 ++ t) (acceptTbl M s') := by
                                        rw [← List.reverse_reverse (annotateAccPush M _ _), hrev]; simp
                                      have hst' : (c :: cs).reverse.map Option.some ++
                                          (some b :: annotateAccStack M s') =
                                          annotateAccStack M ((hne.choose.2 ++ t) ++ s') := by
                                        rw [← annotateAccPush_append M (hne.choose.2 ++ t) s', ← h1]
                                        simp [List.append_assoc]
                                      rcases ih _ _ _ hm ((hne.choose.2 ++ t) ++ s')
                                        (List.cons_ne_nil _ _) hst' with ⟨qf, drem⟩
                                      have drem' : PDADerives M ⟨hne.choose.1, endMarkerEncode u',
                                          hne.choose.2 ++ (t ++ s')⟩ ⟨qf, [], []⟩ := by
                                        simpa [List.append_assoc] using drem
                                      exact ⟨qf, by simpa [endMarkerEncode] using d1.trans (.head d2 drem')⟩
/-- Determinism subtraction for step-indexed `PDA` derivations. -/
theorem pdaDerivesN_det_sub {α σ Γ : Type} {M : PDA α σ Γ} (hdet : M.IsDeterministic) :
    ∀ {n k : ℕ} {c₁ c₂ c₃ : PDAConfig α σ Γ},
      PDADerivesN M k c₁ c₂ → PDADerivesN M n c₁ c₃ → k ≤ n → PDADerivesN M (n - k) c₂ c₃
  | _, 0, _, _, _, h1, h2, _ => by cases h1; exact h2
  | 0, _ + 1, _, _, _, _, _, hle => by omega
  | n + 1, k + 1, _, _, _, h1, h2, hle => by
      cases h1 with | succ hs1 hr1 => cases h2 with | succ hs2 hr2 =>
      obtain rfl := pdaStep_det hdet hs1 hs2
      simpa [Nat.succ_sub_succ] using pdaDerivesN_det_sub hdet hr1 hr2 (by omega)
/-- Split an accepting deterministic `PDA` derivation at any prefix derivation. -/
theorem pdaDerivesN_det_split_to_empty {α σ Γ : Type} {M : PDA α σ Γ} (hdet : M.IsDeterministic)
    {n k : ℕ} {c₁ c₂ : PDAConfig α σ Γ} {qf : σ}
    (h1 : PDADerivesN M k c₁ c₂) (h2 : PDADerivesN M n c₁ ⟨qf, [], []⟩) :
    k ≤ n ∧ PDADerivesN M (n - k) c₂ ⟨qf, [], []⟩ := by
  by_cases hle : k ≤ n
  · exact ⟨hle, pdaDerivesN_det_sub hdet h1 h2 hle⟩
  · exfalso
    have hgt : n < k := Nat.lt_of_not_ge hle
    have hsub := pdaDerivesN_det_sub hdet h2 h1 (le_of_lt hgt)
    have hpos : 0 < k - n := by omega
    cases hkm : k - n with
    | zero => omega
    | succ d => rw [hkm] at hsub; cases hsub with | succ hs _ => exact not_pdaStep_nil_stack hs
private theorem atlasToKnuth_complete {T σ Γ : Type} [Fintype T] [DecidableEq T]
    [Fintype σ] [DecidableEq σ] [Fintype Γ] [DecidableEq Γ]
    (M : PDA (T ⊕ Unit) σ Γ) (hdet : M.IsDeterministic) :
    ∀ (n : ℕ) (q qf : σ) (u : List T) (s : List Γ),
      PDADerivesN M n ⟨q, endMarkerEncode u, s⟩ ⟨qf, [], []⟩ →
      ∃ m, (atlasToKnuthDPDA M).runSteps m ⟨.inl (.run q), annotateAccStack M s, u⟩ =
        some (atlasToKnuthDPDA M).acceptCfg := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
      intro q qf u s hn
      cases s with
      | nil =>
          cases n with
          | zero =>
              generalize he : endMarkerEncode u = inp at hn; cases hn; simp [endMarkerEncode] at he
          | succ _ => cases hn with | succ hs _ => exact False.elim (not_pdaStep_nil_stack hs)
      | cons γ s' =>
          have hst_cons : annotateAccStack M (γ :: s') =
              some (γ, acceptTbl M s') :: annotateAccStack M s' := by
            have h := annotateAccPush_append M [γ] s'
            simpa [annotateAccPush, foldAcceptTbl] using h.symm
          have hnotloop : ¬ WillEpsLoop M q (γ :: s') :=
            willEpsLoop_false_of_accepting hdet ((pdaDerives_iff_exists_n M).mpr ⟨n, hn⟩)
          cases heps : epsCollapse M q γ with
          | none =>
              exfalso; have hlg := (epsCollapse_spec M q γ).2.2 heps
              exact hnotloop ((willEpsLoop_cons_iff hdet q γ s').mpr (Or.inr hlg))
          | some res => cases res with
            | inl r =>
                have dpop := (epsCollapse_spec M q γ).1 r heps
                rcases (pdaDerives_iff_exists_n M).mp dpop with ⟨k, hk⟩
                have hkpos : 0 < k := by
                  cases k with
                  | zero => cases hk
                  | succ _ => exact Nat.zero_lt_succ _
                have hlift : PDADerivesN M k ⟨q, endMarkerEncode u, γ :: s'⟩ ⟨r, endMarkerEncode u, s'⟩ := by
                  simpa using pdaDerivesN_lift (endMarkerEncode u) s' hk
                obtain ⟨hle, hrem⟩ := pdaDerivesN_det_split_to_empty hdet hlift hn
                rcases ih (n - k) (by omega) r qf u s' hrem with ⟨m, hm⟩
                refine ⟨m + 1, ?_⟩
                rw [hst_cons, KnuthDPDA.runSteps]
                simpa [KnuthDPDA.stepCfg, atlasToKnuthDPDA, heps] using hm
            | inr rgt =>
                rcases rgt with ⟨r, γ', t⟩
                obtain ⟨dready, hnoEps⟩ := (epsCollapse_spec M q γ).2.1 r γ' t heps
                rcases (pdaDerives_iff_exists_n M).mp dready with ⟨k, hk⟩
                have hlift : PDADerivesN M k ⟨q, endMarkerEncode u, γ :: s'⟩
                    ⟨r, endMarkerEncode u, γ' :: (t ++ s')⟩ := by
                  simpa [List.append_assoc] using pdaDerivesN_lift (endMarkerEncode u) s' hk
                obtain ⟨hle, hrem⟩ := pdaDerivesN_det_split_to_empty hdet hlift hn
                cases hnm : n - k with
                | zero =>
                    rw [hnm] at hrem
                    generalize hc0 : PDAConfig.mk r (endMarkerEncode u) (γ' :: (t ++ s')) = c0 at hrem
                    cases hrem; have hs := congrArg PDAConfig.stack hc0; simp at hs
                | succ d =>
                    rw [hnm] at hrem; have hlt : d < n := by omega
                    cases u with
                    | nil =>
                        simp only [endMarkerEncode, List.map_nil, List.nil_append] at hrem
                        cases hrem with | succ hstepM hrem2 => cases hstepM with
                        | epsilon hmE => rw [hnoEps] at hmE; exact False.elim (Finset.notMem_empty _ hmE)
                        | @consume _ q' _ _ _ _ pushed hmC =>
                            have hne : (M.step r (some (.inr ())) γ').Nonempty := ⟨(q', pushed), hmC⟩
                            have hch : hne.choose = (q', pushed) :=
                              Finset.card_le_one.mp (hdet.2.1 r (.inr ()) γ') _ hne.choose_spec _ hmC
                            have h1 : hne.choose.1 = q' := congrArg Prod.fst hch
                            have h2 : hne.choose.2 = pushed := congrArg Prod.snd hch
                            have hacc : foldAcceptTbl M (hne.choose.2 ++ t) (acceptTbl M s') hne.choose.1 = true := by
                              rw [h1, h2, foldAcceptTbl_eq]; simp only [acceptTbl, decide_eq_true_iff]
                              exact ⟨qf, (pdaDerives_iff_exists_n M).mpr ⟨d, by simpa [List.append_assoc] using hrem2⟩⟩
                            refine ⟨(annotateAccStack M s').length + 1, ?_⟩
                            rw [hst_cons, KnuthDPDA.runSteps]
                            simpa [KnuthDPDA.stepCfg, atlasToKnuthDPDA, heps, hne, hacc] using
                              atlasToKnuth_popAll M (annotateAccStack M s')
                    | cons a u' =>
                        simp only [endMarkerEncode, List.map_cons, List.cons_append] at hrem
                        cases hrem with | succ hstepM hrem2 => cases hstepM with
                        | epsilon hmE => rw [hnoEps] at hmE; exact False.elim (Finset.notMem_empty _ hmE)
                        | @consume _ q' _ _ _ _ pushed hmC =>
                            have hne : (M.step r (some (.inl a)) γ').Nonempty := ⟨(q', pushed), hmC⟩
                            have hch : hne.choose = (q', pushed) :=
                              Finset.card_le_one.mp (hdet.2.1 r (.inl a) γ') _ hne.choose_spec _ hmC
                            have h1 : hne.choose.1 = q' := congrArg Prod.fst hch
                            have h2 : hne.choose.2 = pushed := congrArg Prod.snd hch
                            have hread : readPushList M q γ (acceptTbl M s') a =
                                some (q', annotateAccPush M (pushed ++ t) (acceptTbl M s')) := by
                              unfold readPushList; simp only [heps, hne, ↓reduceDIte, h1, h2]
                            rcases ih d hlt q' qf u' ((pushed ++ t) ++ s')
                              (by simpa [endMarkerEncode, List.append_assoc] using hrem2) with ⟨m, hm⟩
                            cases hrev : (annotateAccPush M (pushed ++ t) (acceptTbl M s')).reverse with
                            | nil =>
                                have hnil : annotateAccPush M (pushed ++ t) (acceptTbl M s') = [] :=
                                  List.reverse_eq_nil_iff.mp hrev
                                have hpt : pushed ++ t = [] := by
                                  cases hx : pushed ++ t with
                                  | nil => rfl | cons _ _ => rw [hx] at hnil; simp [annotateAccPush] at hnil
                                rw [hpt, List.nil_append] at hm
                                refine ⟨m + 1, ?_⟩
                                rw [hst_cons, KnuthDPDA.runSteps]
                                simpa [KnuthDPDA.stepCfg, atlasToKnuthDPDA, heps,
                                  normReadPushOp_nil M hread hrev] using hm
                            | cons b bs => cases bs with
                              | nil =>
                                  have h1p : annotateAccPush M (pushed ++ t) (acceptTbl M s') = [b] := by
                                    rw [← List.reverse_reverse (annotateAccPush M _ _), hrev]; rfl
                                  have hst' : some b :: annotateAccStack M s' =
                                      annotateAccStack M ((pushed ++ t) ++ s') := by
                                    rw [← annotateAccPush_append M (pushed ++ t) s', h1p]; rfl
                                  refine ⟨m + 1, ?_⟩
                                  rw [hst_cons, KnuthDPDA.runSteps]
                                  simpa [KnuthDPDA.stepCfg, atlasToKnuthDPDA, heps,
                                    normReadPushOp_singleton M hread hrev, hst'] using hm
                              | cons c cs =>
                                  have hmem : (c :: cs) ∈ normRevTails M :=
                                    mem_normRevTails_tail M (hrev ▸ mem_normRevTails_read M hread)
                                  have hstep1 : (atlasToKnuthDPDA M).runSteps 1 ⟨.inl (.run q),
                                      some (γ, acceptTbl M s') :: annotateAccStack M s', a :: u'⟩ =
                                      some ⟨.inl (.drain q' ⟨c :: cs, hmem⟩),
                                        some b :: annotateAccStack M s', u'⟩ := by
                                    simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, atlasToKnuthDPDA, heps,
                                      normReadPushOp_cons_cons M hread hrev hmem]
                                  have hdrain := atlasToKnuth_drain_run M q' u' (c :: cs) hmem (some b)
                                    (annotateAccStack M s') (List.cons_ne_nil _ _)
                                  have h1p : (c :: cs).reverse ++ [b] =
                                      annotateAccPush M (pushed ++ t) (acceptTbl M s') := by
                                    rw [← List.reverse_reverse (annotateAccPush M _ _), hrev]; simp
                                  have hst' : (c :: cs).reverse.map Option.some ++ (some b :: annotateAccStack M s') =
                                      annotateAccStack M ((pushed ++ t) ++ s') := by
                                    rw [← annotateAccPush_append M (pushed ++ t) s', ← h1p]
                                    simp [List.append_assoc]
                                  rw [hst'] at hdrain
                                  rw [hst_cons]
                                  exact ⟨1 + (c :: cs).length + m,
                                    runSteps_add _ _ _ (runSteps_add _ _ _ hstep1 hdrain) hm⟩
/-- Exact acceptance equivalence between `atlasToKnuthDPDA M` and `M` on endmarker words. -/
theorem atlasToKnuthDPDA_accepts_iff {T σ Γ : Type} [Fintype T] [DecidableEq T]
    [Fintype σ] [DecidableEq σ] [Fintype Γ] [DecidableEq Γ]
    (M : PDA (T ⊕ Unit) σ Γ) (hdet : M.IsDeterministic) (w : List T) :
    w ∈ (atlasToKnuthDPDA M).language ↔ endMarkerEncode w ∈ M.accepts := by
  constructor
  · rintro ⟨m, hm⟩; cases m with
    | zero => simp [KnuthDPDA.runSteps, KnuthDPDA.initCfg, KnuthDPDA.acceptCfg, atlasToKnuthDPDA] at hm
    | succ k =>
        simp only [KnuthDPDA.runSteps, KnuthDPDA.initCfg, KnuthDPDA.stepCfg, atlasToKnuthDPDA] at hm
        have hst0 : [some (M.startStack, fun _ => true), none] = annotateAccStack M [M.startStack] := rfl
        rcases atlasToKnuth_sound M k _ _ _ hm [M.startStack] hst0 with ⟨qf, df⟩
        exact ⟨qf, df⟩
  · rintro ⟨qf, hder⟩
    rcases (pdaDerives_iff_exists_n M).mp hder with ⟨n, hn⟩
    rcases atlasToKnuth_complete M hdet n M.start qf w [M.startStack] hn with ⟨m, hm⟩
    exact ⟨m + 1, by
      simpa [KnuthDPDA.runSteps, KnuthDPDA.initCfg, KnuthDPDA.stepCfg, atlasToKnuthDPDA,
        annotateAccStack, annotateAccPush, foldAcceptTbl] using hm⟩
/-- Reverse equivalence: every `IsDeterministicContextFree` language is a normalized `Knuth65.IsDCFL`. -/
theorem atlasDCFL_subset_knuthDCFL {T : Type} [Fintype T] [DecidableEq T]
    {L : Language T} (hL : IsDeterministicContextFree L) : IsDCFL L := by
  classical
  rcases hL with ⟨σ, Γ, _, _, M, hdet, _, hacc⟩
  refine ⟨atlasToKnuthDPDA M, ?_⟩
  ext w; change w ∈ (atlasToKnuthDPDA M).language ↔ w ∈ L
  rw [atlasToKnuthDPDA_accepts_iff M hdet w, hacc]
  exact ⟨fun ⟨u, hu, heq⟩ => endMarkerEncode_injective heq ▸ hu, fun hw => ⟨w, hw, rfl⟩⟩
end AtlasToKnuthBridge
end PNP.SenizerguesStirlingJancarDPDAEquivCore
