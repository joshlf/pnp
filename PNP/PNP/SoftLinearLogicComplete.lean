/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SoftLinearLogicNorm
import PNP.HeytingFPBinaryBridge

/-!
# Soft Linear Logic (`SLL2`) Church Encodings, Clocks, and Stack Primitives (`PNP.SoftLinearLogicComplete`)

This module provides the Church-encoding, modal logical-relation, polynomial-clock, and
cell-conserving three-stack Turing-configuration infrastructure for Yves Lafont's (2004,
*Soft linear logic and polynomial time*, Theoretical Computer Science 318, 163–180)
characterization of polynomial time (`FP`) in second-order Soft Linear Logic (`SLL2`),
consumed by `PNP.SoftLinearLogicFPEquiv` to complete `InSLLComputable F ↔ BMPolyTimeFn F`.

## Main Components

1. **Modal Church Binary Words (`WordSLLAt`, `encodeWordSLL`, `decodeWordSLL`, `InSLLComputable`):**
   Generalized modal Church binary word types `WordSLLAt d := ∀α, !^d(α ⊸ α) ⊸ !^d(α ⊸ α) ⊸ (α ⊸ α)`
   (`WordSLLAt 1 = WordSLL`), linear typing of `encodeWordSLL` and `promoteWordSLL`, structural
   decoding `decodeWordSLL`, round-trip `decodeWordSLL_encodeWordSLL`, and `InSLLComputable`.
2. **Logical Relation & Polynomial Clocks (`TagWrap`, `EvalBangW`, `FinSLL`, `NatSLL`, `polyClockSLL`):**
   Kripke-monotone modal logical relation preserving normal-form decoding, finite additive types,
   and polynomial-degree `SLL2` iterators `polyClockSLL c d` computing `c * (|w| + 1) ^ d`.
3. **Cell-Conserving Three-Stack Primitives (`ConfigSLL`, `RepresentsStack`, `unpopOne`, `ConfigAction`):**
   Polymorphic symbol stacks, cell-conserving `liftStep`/`unpopOne`, Boolean-masked linear
   typing (`maskCtx`), and the 7-action `applyConfigAction` handler for `BinaryMachine` simulation.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SoftLinearLogic

open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Modal Church Binary Words and `InSLLComputable` -/

/-- Binary words alias matching `BinaryMachine.Word`. -/
abbrev SLLWord := BinaryMachine.Word

/-- Generalized modal Church binary word type
`WordSLLAt d := ∀α, !^d (α ⊸ α) ⊸ !^d (α ⊸ α) ⊸ (α ⊸ α)`.
For `d = 1`, `WordSLLAt 1 = WordSLL`. -/
def WordSLLAt (d : Nat) : SLLTy :=
  .forallTy (.lolli (iterBang d (.lolli (.tvar 0) (.tvar 0)))
    (.lolli (iterBang d (.lolli (.tvar 0) (.tvar 0)))
      (.lolli (.tvar 0) (.tvar 0))))

/-- `WordSLLAt 1` is definitionally equal to `WordSLL`. -/
theorem wordSLLAt_one : WordSLLAt 1 = WordSLL := rfl

/-- Canonical linear Church binary word term `encodeWordSLL w : WordSLL`. -/
abbrev encodeWordSLL (w : SLLWord) : SLLTerm := churchWordRaw w

private theorem allNone_replicate_fpe : ∀ n : Nat, AllNone (List.replicate n none)
  | 0 => trivial
  | n + 1 => allNone_replicate_fpe n

private theorem allNone_append_fpe : ∀ {Γ Δ : LinCtx}, AllNone Γ → AllNone Δ → AllNone (Γ ++ Δ)
  | [], _, _, hΔ => hΔ
  | none :: tl, _, hΓ, hΔ => allNone_append_fpe (Γ := tl) hΓ hΔ
  | some _ :: _, _, hΓ, _ => False.elim hΓ

private theorem ctxSplit_none_left_fpe : ∀ Γ : LinCtx, CtxSplit (List.replicate Γ.length none) Γ Γ
  | [] => .nil
  | none :: Γ => .cons .none (ctxSplit_none_left_fpe Γ)
  | some A :: Γ => .cons (.right A) (ctxSplit_none_left_fpe Γ)

private theorem ctxSplit_none_right_fpe : ∀ Γ : LinCtx, CtxSplit Γ (List.replicate Γ.length none) Γ
  | [] => .nil
  | none :: Γ => .cons .none (ctxSplit_none_right_fpe Γ)
  | some A :: Γ => .cons (.left A) (ctxSplit_none_right_fpe Γ)

private theorem ctxSplit_append_fpe {Γ₁ Γ₂ Γ Δ₁ Δ₂ Δ : LinCtx}
    (h₁ : CtxSplit Γ₁ Γ₂ Γ) (h₂ : CtxSplit Δ₁ Δ₂ Δ) : CtxSplit (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) (Γ ++ Δ) := by
  induction h₁ with | nil => exact h₂ | cons he _ ih => exact .cons he ih

private theorem isSingletonCtx_append_left_fpe {Γ Post : LinCtx} {i : Nat} {A : SLLTy}
    (hs : IsSingletonCtx Γ i A) (hpost : AllNone Post) : IsSingletonCtx (Γ ++ Post) i A := by
  induction hs with
  | head hn => exact .head (allNone_append_fpe hn hpost)
  | tail _ ih => exact .tail ih

private theorem isSingletonCtx_append_right_fpe {Pre Γ : LinCtx} {i : Nat} {A : SLLTy}
    (hpre : AllNone Pre) (hs : IsSingletonCtx Γ i A) : IsSingletonCtx (Pre ++ Γ) (Pre.length + i) A := by
  induction Pre with
  | nil => simpa using hs
  | cons o Pre ih =>
      cases o with
      | none => simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using IsSingletonCtx.tail (ih hpre)
      | some _ => exact False.elim hpre

private theorem buildWordChain_hasType (c₀ c₁ : Nat) :
    ∀ (w : SLLWord) (i₀ i₁ : Nat) (Post : LinCtx),
      AllNone Post → i₀ + w.count false = c₀ → i₁ + w.count true = c₁ →
      HasType
        (List.replicate i₁ none ++ List.replicate (w.count true) (some (.lolli (.tvar 0) (.tvar 0))) ++
          List.replicate i₀ none ++ List.replicate (w.count false) (some (.lolli (.tvar 0) (.tvar 0))) ++
          (some (.tvar 0) :: Post))
        (buildWordChain c₀ c₁ w i₀ i₁) (.tvar 0)
  | [], i₀, i₁, Post, hpost, hc₀, hc₁ => by
      simp only [buildWordChain, List.count_nil, List.replicate_zero, List.append_nil] at hc₀ hc₁ ⊢
      have hidx : c₁ + c₀ = ((List.replicate i₁ none ++ List.replicate i₀ none) : LinCtx).length + 0 := by
        simp [List.length_append, List.length_replicate]; omega
      refine .var ?_; rw [hidx]
      have hpre := allNone_append_fpe (allNone_replicate_fpe i₁) (allNone_replicate_fpe i₀)
      simpa [List.append_assoc] using isSingletonCtx_append_right_fpe hpre
        (.head hpost : IsSingletonCtx (some (.tvar 0) :: Post) 0 (.tvar 0))
  | false :: bs, i₀, i₁, Post, hpost, hc₀, hc₁ => by
      let T := SLLTy.lolli (.tvar 0) (.tvar 0)
      have hct : (false :: bs).count true = bs.count true := by simp
      have hcf : (false :: bs).count false = bs.count false + 1 := by simp
      rw [hcf] at hc₀; rw [hct] at hc₁; rw [hct, hcf]; simp only [buildWordChain]
      have ih := buildWordChain_hasType c₀ c₁ bs (i₀ + 1) i₁ Post hpost (by omega) (by omega)
      let P1 : LinCtx := List.replicate i₁ none ++ List.replicate (bs.count true) (some T)
      let P3 : LinCtx := List.replicate (bs.count false) (some T) ++ (some (.tvar 0) :: Post)
      have hP1 : P1.length = c₁ := by simp [P1, List.length_append, List.length_replicate]; omega
      have hsplit_head : CtxSplit
          (List.replicate c₁ none ++ List.replicate i₀ none ++ (some T :: List.replicate P3.length none))
          (P1 ++ List.replicate i₀ none ++ (none :: P3))
          (P1 ++ List.replicate i₀ none ++ (some T :: P3)) :=
        ctxSplit_append_fpe (ctxSplit_append_fpe (hP1 ▸ ctxSplit_none_left_fpe P1)
          (by simpa [List.length_replicate] using ctxSplit_none_left_fpe (List.replicate i₀ none)))
          (.cons (.left T) (ctxSplit_none_left_fpe P3))
      have hvar : HasType
          (List.replicate c₁ none ++ List.replicate i₀ none ++ (some T :: List.replicate P3.length none))
          (.var (c₁ + i₀)) T := by
        refine .var ?_
        rw [show c₁ + i₀ = ((List.replicate c₁ none ++ List.replicate i₀ none) : LinCtx).length + 0 by simp]
        simpa [List.append_assoc] using isSingletonCtx_append_right_fpe
          (allNone_append_fpe (allNone_replicate_fpe c₁) (allNone_replicate_fpe i₀))
          (.head (allNone_replicate_fpe P3.length) : IsSingletonCtx (some T :: List.replicate P3.length none) 0 T)
      have hih_eq : P1 ++ List.replicate i₀ none ++ (none :: P3) =
          List.replicate i₁ none ++ List.replicate (bs.count true) (some T) ++
            List.replicate (i₀ + 1) none ++ List.replicate (bs.count false) (some T) ++ (some (.tvar 0) :: Post) := by
        simp only [P1, P3, List.replicate_succ', List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append]
      have htot_eq : P1 ++ List.replicate i₀ none ++ (some T :: P3) =
          List.replicate i₁ none ++ List.replicate (bs.count true) (some T) ++
            List.replicate i₀ none ++ List.replicate (bs.count false + 1) (some T) ++ (some (.tvar 0) :: Post) := by
        simp only [P1, P3, List.replicate_succ, List.append_assoc, List.cons_append]
      rw [← htot_eq]; exact .lolliE hsplit_head hvar (hih_eq ▸ ih)
  | true :: bs, i₀, i₁, Post, hpost, hc₀, hc₁ => by
      let T := SLLTy.lolli (.tvar 0) (.tvar 0)
      have hct : (true :: bs).count true = bs.count true + 1 := by simp
      have hcf : (true :: bs).count false = bs.count false := by simp
      rw [hcf] at hc₀; rw [hct] at hc₁; rw [hct, hcf]; simp only [buildWordChain]
      have ih := buildWordChain_hasType c₀ c₁ bs i₀ (i₁ + 1) Post hpost (by omega) (by omega)
      let P3 := List.replicate (bs.count true) (some T) ++
        List.replicate i₀ none ++ List.replicate (bs.count false) (some T) ++ (some (.tvar 0) :: Post)
      have hsplit_head : CtxSplit
          (List.replicate i₁ none ++ (some T :: List.replicate P3.length none))
          (List.replicate i₁ none ++ (none :: P3))
          (List.replicate i₁ none ++ (some T :: P3)) :=
        ctxSplit_append_fpe (by simpa [List.length_replicate] using ctxSplit_none_left_fpe (List.replicate i₁ none))
          (.cons (.left T) (ctxSplit_none_left_fpe P3))
      have hvar : HasType (List.replicate i₁ none ++ (some T :: List.replicate P3.length none))
          (.var i₁) T := .var <| by
        simpa [List.length_replicate] using isSingletonCtx_append_right_fpe (allNone_replicate_fpe i₁)
          (.head (allNone_replicate_fpe P3.length) : IsSingletonCtx (some T :: List.replicate P3.length none) 0 T)
      have hih_eq : List.replicate i₁ none ++ (none :: P3) =
          List.replicate (i₁ + 1) none ++ List.replicate (bs.count true) (some T) ++
            List.replicate i₀ none ++ List.replicate (bs.count false) (some T) ++ (some (.tvar 0) :: Post) := by
        simp only [P3, List.replicate_succ', List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append]
      have htot_eq : List.replicate i₁ none ++ (some T :: P3) =
          List.replicate i₁ none ++ List.replicate (bs.count true + 1) (some T) ++
            List.replicate i₀ none ++ List.replicate (bs.count false) (some T) ++ (some (.tvar 0) :: Post) := by
        simp only [P3, List.replicate_succ, List.append_assoc, List.cons_append]
      rw [← htot_eq]; exact .lolliE hsplit_head hvar (hih_eq ▸ ih)

/-- Every binary word `w` encodes to a closed well-typed `SLL2` term of type `WordSLL`. -/
theorem encodeWordSLL_hasType (w : SLLWord) : HasType [] (encodeWordSLL w) WordSLL := by
  let T := SLLTy.lolli (.tvar 0) (.tvar 0)
  refine .forallI (.lolliI (.lolliI (.lolliI ?_)))
  refine .multiplex (w.count false)
    (.cons (.right (.tvar 0)) (.cons (.right (.bang T)) (.cons (.left (.bang T)) .nil)))
    (.var (.tail (.tail (.head trivial)))) ?_
  have hsp2 : CtxSplit
      (List.replicate (w.count false) none ++ [none, some (.bang T), none])
      (List.replicate (w.count false) (some T) ++ [some (.tvar 0), none, none])
      (List.replicate (w.count false) (some T) ++ [some (.tvar 0), some (.bang T), none]) := by
    refine ctxSplit_append_fpe ?_ (.cons (.right (.tvar 0)) (.cons (.left (.bang T)) (.cons .none .nil)))
    have h := ctxSplit_none_left_fpe (List.replicate (w.count false) (some T))
    rwa [List.length_replicate] at h
  refine .multiplex (A := T) (w.count true) hsp2 ?_ ?_
  · refine .var ?_
    have hs := isSingletonCtx_append_right_fpe (allNone_replicate_fpe (w.count false))
      (.tail (.head (show AllNone [none] from trivial)) :
        IsSingletonCtx [none, some (.bang T), none] 1 (.bang T))
    simpa [List.length_replicate] using hs
  · have h := buildWordChain_hasType (w.count false) (w.count true) w 0 0 [none, none] trivial
      (by omega) (by omega)
    simp only [List.replicate_zero, List.nil_append, List.append_assoc] at h
    exact h

/-- Every `d`-times promoted Church binary word `promoteWordSLL d w` has type `!^d WordSLL`. -/
theorem promoteWordSLL_hasType (d : Nat) (w : SLLWord) :
    HasType [] (promoteWordSLL d w) (iterBang d WordSLL) := by
  induction d with
  | zero => exact encodeWordSLL_hasType w
  | succ k ih => exact .softProm (As := []) (.nil trivial) ih

/-- Structural decoder traversing nested `letBang` unboxers and linear application spines of a
normal `WordSLLAt d` term, tracking which bound variables descend from `f₀` (`some false`) vs
`f₁` (`some true`). -/
def decodeWordBody (tags : List (Option Bool)) : SLLTerm → SLLWord
  | .letBang r (.var i) u =>
      let tag := (tags[i]?).join
      decodeWordBody (List.replicate r tag ++ tags) u
  | .lam u => decodeWordBody (none :: tags) u
  | .app (.var i) rest =>
      match (tags[i]?).join with
      | some b => b :: decodeWordBody tags rest
      | none => []
  | _ => []

/-- Canonical decoder `decodeWordSLL : SLLTerm → SLLWord` reading the binary word encoded by a
normal `SLL2` term of type `WordSLLAt d`. -/
def decodeWordSLL : SLLTerm → SLLWord
  | .tLam (.lam (.lam body)) => decodeWordBody [some true, some false] body
  | _ => []

private theorem decodeWordBody_buildWordChain (c₀ c₁ : Nat) :
    ∀ (w : SLLWord) (i₀ i₁ : Nat) (Post : List (Option Bool)),
      i₀ + w.count false = c₀ →
      i₁ + w.count true = c₁ →
      decodeWordBody
        (List.replicate c₁ (some true) ++ List.replicate c₀ (some false) ++ Post)
        (buildWordChain c₀ c₁ w i₀ i₁) = w
  | [], _, _, _, _, _ => rfl
  | false :: bs, i₀, i₁, Post, hc₀, hc₁ => by
      have hcf : (false :: bs).count false = bs.count false + 1 := by simp
      have hct : (false :: bs).count true = bs.count true := by simp
      let L := List.replicate c₁ (some true) ++ List.replicate c₀ (some false) ++ Post
      have hi₀_lt : i₀ < c₀ := by omega
      have hget : L[c₁ + i₀]? = some (some false) := by
        dsimp only [L]
        rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate,
          Nat.add_sub_cancel_left, List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate]
        simp only [hi₀_lt, ↓reduceIte]
      simp only [buildWordChain, decodeWordBody]
      change (match L[c₁ + i₀]?.join with | some b => b :: _ | none => []) = _
      rw [hget, Option.join_some]
      exact congrArg (false :: ·) (decodeWordBody_buildWordChain c₀ c₁ bs (i₀ + 1) i₁ Post (by omega) (by omega))
  | true :: bs, i₀, i₁, Post, hc₀, hc₁ => by
      have hcf : (true :: bs).count false = bs.count false := by simp
      have hct : (true :: bs).count true = bs.count true + 1 := by simp
      have hi₁_lt : i₁ < c₁ := by omega
      let L := List.replicate c₁ (some true) ++ List.replicate c₀ (some false) ++ Post
      have hget : L[i₁]? = some (some true) := by
        dsimp only [L]
        rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        simp only [hi₁_lt, ↓reduceIte]
      simp only [buildWordChain, decodeWordBody]
      change (match L[i₁]?.join with | some b => b :: _ | none => []) = _
      rw [hget, Option.join_some]
      exact congrArg (true :: ·) (decodeWordBody_buildWordChain c₀ c₁ bs i₀ (i₁ + 1) Post (by omega) (by omega))

/-- Exact round-trip property: `decodeWordSLL (encodeWordSLL w) = w` for every binary word `w`. -/
theorem decodeWordSLL_encodeWordSLL (w : SLLWord) : decodeWordSLL (encodeWordSLL w) = w := by
  simp only [encodeWordSLL, churchWordRaw, decodeWordSLL, decodeWordBody]
  have h1 : ([none, some true, some false][2]? : Option (Option Bool)).join = some false := rfl
  have h2 : (let xs := List.replicate (w.count false) (some false) ++ [none, some true, some false];
      xs[w.count false + 1]?).join = some true := by
    dsimp only
    rw [List.getElem?_append_right (by simp), List.length_replicate,
      Nat.add_sub_cancel_left]; rfl
  change decodeWordBody (List.replicate (w.count true) _ ++ _) _ = w
  rw [h1]
  simp only [] at h2 ⊢
  rw [h2]
  simpa [List.append_assoc] using
    decodeWordBody_buildWordChain (w.count false) (w.count true) w 0 0
      [none, some true, some false] (by omega) (by omega)

/-- Pure substructural polynomial-time computability in Lafont's `SLL2`:
`F : SLLWord → SLLWord` is `InSLLComputable` iff there exist modal depths `d_in, d_out` and a
closed `SLL2` proof term `P : !^{d_in} WordSLL ⊸ WordSLLAt d_out` whose normalization on every
promoted Church word `promoteWordSLL d_in w` decodes to `F w`. -/
def InSLLComputable (F : SLLWord → SLLWord) : Prop :=
  ∃ (d_in d_out : Nat) (P : SLLTerm),
    HasType [] P (.lolli (iterBang d_in WordSLL) (WordSLLAt d_out)) ∧
    ∀ w : SLLWord, decodeWordSLL (sllNormalize (.app P (promoteWordSLL d_in w))) = F w

/-! ## Section 2: Completeness (`BMPolyTimeFn → InSLLComputable`) -/

/-! ### 2.1 Multi-Step Reduction, `TagWrap`, and `EvalBangW` Logical Relation -/

/-- Existential multi-step reduction relation `t →* t'`. -/
def ReducesTo (t t' : SLLTerm) : Prop := ∃ n, SLLSteps t n t'

private theorem ReducesTo.refl (t : SLLTerm) : ReducesTo t t := ⟨0, .refl t⟩
private theorem ReducesTo.single {t t' : SLLTerm} (h : SLLStep t t') : ReducesTo t t' := ⟨1, sllSteps_single h⟩
private theorem ReducesTo.trans {a b c : SLLTerm} (h₁ : ReducesTo a b) (h₂ : ReducesTo b c) : ReducesTo a c :=
  let ⟨n₁, s₁⟩ := h₁; let ⟨n₂, s₂⟩ := h₂; ⟨n₁ + n₂, sllSteps_trans s₁ s₂⟩
private theorem ReducesTo.appL {u u' v : SLLTerm} (h : ReducesTo u u') : ReducesTo (.app u v) (.app u' v) :=
  let ⟨n, s⟩ := h; ⟨n, sllSteps_appL s⟩
private theorem ReducesTo.appR {u v v' : SLLTerm} (h : ReducesTo v v') : ReducesTo (.app u v) (.app u v') :=
  let ⟨n, s⟩ := h; ⟨n, sllSteps_appR s⟩
private theorem ReducesTo.app {u u' v v' : SLLTerm} (hu : ReducesTo u u') (hv : ReducesTo v v') :
    ReducesTo (.app u v) (.app u' v') := (hu.appL).trans hv.appR
private theorem ReducesTo.lam {u u' : SLLTerm} (h : ReducesTo u u') : ReducesTo (.lam u) (.lam u') :=
  let ⟨n, s⟩ := h; ⟨n, sllSteps_lam s⟩
private theorem ReducesTo.tLam {u u' : SLLTerm} (h : ReducesTo u u') : ReducesTo (.tLam u) (.tLam u') :=
  let ⟨n, s⟩ := h; ⟨n, sllSteps_tLam s⟩
private theorem ReducesTo.tApp {u u' : SLLTerm} (h : ReducesTo u u') : ReducesTo (.tApp u) (.tApp u') :=
  let ⟨n, s⟩ := h; ⟨n, sllSteps_tApp s⟩
private theorem ReducesTo.pair {u u' v v' : SLLTerm} (hu : ReducesTo u u') (hv : ReducesTo v v') :
    ReducesTo (.pair u v) (.pair u' v') :=
  let ⟨n₁, s₁⟩ := hu; let ⟨n₂, s₂⟩ := hv; ⟨n₁ + n₂, sllSteps_trans (sllSteps_pairL s₁) (sllSteps_pairR s₂)⟩
private theorem ReducesTo.letPairL {s s' u : SLLTerm} (h : ReducesTo s s') : ReducesTo (.letPair s u) (.letPair s' u) :=
  let ⟨n, hs⟩ := h; ⟨n, sllSteps_letPairL hs⟩
private theorem ReducesTo.letUnitL {s s' u : SLLTerm} (h : ReducesTo s s') : ReducesTo (.letUnit s u) (.letUnit s' u) :=
  let ⟨n, hs⟩ := h; ⟨n, sllSteps_letUnitL hs⟩
private theorem ReducesTo.caseScrut {env : List SLLTerm} {s s' u₁ u₂ : SLLTerm} (h : ReducesTo s s') :
    ReducesTo (.caseSum env s u₁ u₂) (.caseSum env s' u₁ u₂) := let ⟨n, hs⟩ := h; ⟨n, sllSteps_caseScrut hs⟩
private theorem ReducesTo.bangScrut {r : Nat} {z z' u : SLLTerm} (h : ReducesTo z z') :
    ReducesTo (.letBang r z u) (.letBang r z' u) := let ⟨n, hs⟩ := h; ⟨n, sllSteps_bangScrut hs⟩
private theorem ReducesTo.bangBody {r : Nat} {z u u' : SLLTerm} (h : ReducesTo u u') :
    ReducesTo (.letBang r z u) (.letBang r z u') := let ⟨n, hs⟩ := h; ⟨n, sllSteps_bangBody hs⟩

private theorem closedAt_zero_subst {t : SLLTerm} (hc : closedAt 0 t = true) (σ : Nat → SLLTerm) :
    subst σ t = t := by
  have h := subst_congr_below.1 t 0 σ SLLTerm.var hc (fun _ hx => False.elim (Nat.not_lt_zero _ hx))
  exact h.trans (subst_id_all.1 t)

private theorem closedAt_zero_rename {t : SLLTerm} (hc : closedAt 0 t = true) (ρ : Nat → Nat) :
    rename ρ t = t := by
  rw [rename_eq_subst.1]; exact closedAt_zero_subst hc _

private theorem hasType_closed_zero {t : SLLTerm} {A : SLLTy} (ht : HasType [] t A) :
    closedAt 0 t = true := (hasType_occCount_and_closed.1 ht).2

private theorem hasType_closed_rename {t : SLLTerm} {A : SLLTy} (ht : HasType [] t A) (ρ : Nat → Nat) :
    rename ρ t = t := closedAt_zero_rename (hasType_closed_zero ht) ρ

private theorem hasType_closed_subst {t : SLLTerm} {A : SLLTy} (ht : HasType [] t A) (σ : Nat → SLLTerm) :
    subst σ t = t := closedAt_zero_subst (hasType_closed_zero ht) σ

private theorem hasType_closed_weaken {t : SLLTerm} {A : SLLTy} (ht : HasType [] t A)
    {Γ : LinCtx} (hn : AllNone Γ) : HasType Γ t A := by
  have h := HasType.rename_all.1 ht (.nil (ρ := fun x => x) hn)
  rwa [rename_id_all.1] at h

private theorem hasType_closed_app {Γ : LinCtx} {f x : SLLTerm} {A B : SLLTy}
    (hf : HasType [] f (.lolli A B)) (hx : HasType Γ x A) : HasType Γ (.app f x) B :=
  .lolliE (ctxSplit_none_left_fpe Γ) (hasType_closed_weaken hf (allNone_replicate_fpe Γ.length)) hx

private theorem hasType_closed_app2 {Γ₁ Γ₂ Γ : LinCtx} {f x y : SLLTerm} {A B C : SLLTy}
    (hf : HasType [] f (.lolli A (.lolli B C))) (hsp : CtxSplit Γ₁ Γ₂ Γ)
    (hx : HasType Γ₁ x A) (hy : HasType Γ₂ y B) : HasType Γ (.app (.app f x) y) C :=
  .lolliE hsp (hasType_closed_app hf hx) hy

/-- Substitute the list `vs` for the first `vs.length` de Bruijn variables `0 .. vs.length - 1`,
shifting all outer variables down by `vs.length`. -/
def substPrefix (vs : List SLLTerm) (u : SLLTerm) : SLLTerm :=
  subst (fun x => if h : x < vs.length then vs[x]'h else .var (x - vs.length)) u

private theorem substPrefix_nil (u : SLLTerm) : substPrefix [] u = u := by
  simp only [substPrefix, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  exact subst_id_all.1 u

private theorem substPrefix_singleton (v u : SLLTerm) : substPrefix [v] u = subst1 v u := by
  unfold substPrefix subst1
  apply subst_congr.1; intro x
  cases x with
  | zero => simp
  | succ k => simp [show ¬ k + 1 < 1 by omega]

private theorem substPrefix_pair (v₁ v₂ u : SLLTerm) : substPrefix [v₁, v₂] u = subst2 v₁ v₂ u := by
  unfold substPrefix subst2
  apply subst_congr.1; intro x
  cases x with
  | zero => simp
  | succ y => cases y with | zero => simp | succ k => simp [show ¬ k + 2 < 2 by omega]

private theorem substPrefix_rename_shift (vs : List SLLTerm) (t : SLLTerm) :
    substPrefix vs (rename (· + vs.length) t) = t := by
  unfold substPrefix
  rw [subst_rename_all.1]
  have h : subst (fun x => if h : x + vs.length < vs.length then vs[x + vs.length]'h
      else SLLTerm.var (x + vs.length - vs.length)) t = subst SLLTerm.var t := by
    apply subst_congr.1; intro x
    simp [show ¬ x + vs.length < vs.length by omega]
  exact h.trans (subst_id_all.1 t)

private theorem substPrefix_range_liftRen (r : Nat) (u : SLLTerm) :
    substPrefix ((List.range r).map .var) (rename (liftRen r (· + r)) u) = u := by
  let rng := (List.range r).map SLLTerm.var
  change substPrefix rng (rename (liftRen r (· + r)) u) = u
  unfold substPrefix
  rw [subst_rename_all.1]
  have hlen : rng.length = r := by simp [rng]
  have h : subst (fun x => if h : liftRen r (· + r) x < rng.length
      then rng[liftRen r (· + r) x]'h
      else SLLTerm.var (liftRen r (· + r) x - rng.length)) u = subst SLLTerm.var u := by
    apply subst_congr.1; intro x
    simp only [liftRen, hlen]
    by_cases hx : x < r
    · simp only [hx, ↓reduceIte, ↓reduceDIte, rng, List.getElem_map, List.getElem_range]
    · have hnot : ¬ r + (x - r + r) < r := by omega
      simp only [hx, ↓reduceIte, hnot, ↓reduceDIte]
      exact congrArg SLLTerm.var (by omega)
  exact h.trans (subst_id_all.1 u)

/-- Monad of `SLLStep` reductions and outer `.letBang r (.var i)` tag-preserving binders,
tracking the tag stack `tags : List (Option Bool)` of `decodeWordBody`. -/
inductive TagWrap : List (Option Bool) → SLLTerm → (List (Option Bool) → SLLTerm → Prop) → Prop
  | base {tags : List (Option Bool)} {t : SLLTerm} {Q : List (Option Bool) → SLLTerm → Prop} :
      Q tags t → TagWrap tags t Q
  | step {tags : List (Option Bool)} {t₁ t₂ : SLLTerm} {Q : List (Option Bool) → SLLTerm → Prop} :
      ReducesTo t₁ t₂ → TagWrap tags t₂ Q → TagWrap tags t₁ Q
  | letBangVar {tags : List (Option Bool)} {r i : Nat} {u : SLLTerm}
      {Q : List (Option Bool) → SLLTerm → Prop} :
      TagWrap (List.replicate r ((tags[i]?).join) ++ tags) u Q →
      TagWrap tags (.letBang r (.var i) u) Q

private theorem TagWrap.bind {tags : List (Option Bool)} {t : SLLTerm}
    {Q R : List (Option Bool) → SLLTerm → Prop}
    (h : TagWrap tags t Q) (hk : ∀ tags' u, Q tags' u → TagWrap tags' u R) : TagWrap tags t R := by
  induction h with
  | base hq => exact hk _ _ hq
  | step hr _ ih => exact .step hr (ih hk)
  | letBangVar _ ih => exact .letBangVar (ih hk)

private theorem isNormal_letBang_var {r i : Nat} {u : SLLTerm} (hu : IsNormal u) :
    IsNormal (.letBang r (.var i) u) := by
  intro t' hs
  cases hs with
  | stepBangScrut hz => cases hz
  | stepBangBody hb => exact hu _ hb

/-- A `TagWrap` derivation targeting `HasDecode w` yields a genuine `IsNormal` term decoding to `w`. -/
theorem TagWrap.to_normal_decode {tags : List (Option Bool)} {t : SLLTerm} {w : SLLWord}
    (h : TagWrap tags t (fun tags' u => IsNormal u ∧ decodeWordBody tags' u = w)) :
    ∃ nf, ReducesTo t nf ∧ IsNormal nf ∧ decodeWordBody tags nf = w := by
  generalize hQ : (fun tags' u => IsNormal u ∧ decodeWordBody tags' u = w) = Q at h
  induction h with
  | base hq => subst hQ; exact ⟨_, .refl _, hq.1, hq.2⟩
  | step hr _ ih =>
      obtain ⟨nf, hred, hnf, hdec⟩ := ih hQ
      exact ⟨nf, hr.trans hred, hnf, hdec⟩
  | letBangVar _ ih =>
      obtain ⟨nf, hred, hnf, hdec⟩ := ih hQ
      exact ⟨.letBang _ (.var _) nf, hred.bangBody, isNormal_letBang_var hnf, hdec⟩

/-- Shift-invariance of a tag-indexed term predicate under prepending `ext` to `tags`. -/
def ShiftInv (P : List (Option Bool) → SLLTerm → Prop) : Prop :=
  ∀ (tags ext : List (Option Bool)) (t : SLLTerm),
    P tags t → P (ext ++ tags) (rename (· + ext.length) t)

/-- Backward reduction closure of a tag-indexed term predicate. -/
def BackClosed (P : List (Option Bool) → SLLTerm → Prop) : Prop :=
  ∀ (tags : List (Option Bool)) (t₁ t₂ : SLLTerm), ReducesTo t₁ t₂ → P tags t₂ → P tags t₁

/-- Kripke-monotone logical relation for `!^k`-typed terms compatible with both closed `promote []`
terms and open `f₀, f₁` variables under `TagWrap`. -/
def EvalBangW : Nat → (List (Option Bool) → SLLTerm → Prop) → List (Option Bool) → SLLTerm → Prop
  | 0, P, tags, t => P tags t
  | k + 1, P, tags, t =>
      ∀ (ext₀ : List (Option Bool)) (r : Nat) (u : SLLTerm)
        (Q : List (Option Bool) → SLLTerm → Prop),
        (∀ i < r, occCount i u ≤ 1) →
        (∀ (ext : List (Option Bool)) (vs : List SLLTerm),
          vs.length = r → (∀ v ∈ vs, EvalBangW k P (ext ++ ext₀ ++ tags) v) →
          TagWrap (ext ++ ext₀ ++ tags)
            (substPrefix vs (rename (liftRen r (· + ext.length)) u)) Q) →
        TagWrap (ext₀ ++ tags) (.letBang r (rename (· + ext₀.length) t) u) Q

private theorem ReducesTo.rename {t t' : SLLTerm} (ρ : Nat → Nat) (h : ReducesTo t t') :
    ReducesTo (rename ρ t) (rename ρ t') :=
  let ⟨n, hs⟩ := h; ⟨n, sllSteps_rename ρ hs⟩

/-- Eliminate one modal `!`-layer from `EvalBangW (k + 1)` via a multiplexing `letBang r`. -/
theorem evalBangW_unbox {k : Nat} {P : List (Option Bool) → SLLTerm → Prop}
    {tags : List (Option Bool)} {t : SLLTerm} (ht : EvalBangW (k + 1) P tags t)
    (r : Nat) (u : SLLTerm) (Q : List (Option Bool) → SLLTerm → Prop)
    (hocc : ∀ i < r, occCount i u ≤ 1)
    (hcont : ∀ (ext : List (Option Bool)) (vs : List SLLTerm),
      vs.length = r → (∀ v ∈ vs, EvalBangW k P (ext ++ tags) v) →
      TagWrap (ext ++ tags) (substPrefix vs (rename (liftRen r (· + ext.length)) u)) Q) :
    TagWrap tags (.letBang r t u) Q := by
  have h := ht [] r u Q hocc (by simpa [List.append_nil] using hcont)
  simpa [rename_id_all.1] using h

private theorem evalBangW_back {k : Nat} {P : List (Option Bool) → SLLTerm → Prop}
    (hb : BackClosed P) : BackClosed (EvalBangW k P) := by
  cases k with
  | zero => exact hb
  | succ k' =>
      intro tags t₁ t₂ hr h2 ext₀ r u Q hocc hcont
      exact .step (hr.rename _).bangScrut (h2 ext₀ r u Q hocc hcont)

private theorem evalBangW_mono {k : Nat} {P P' : List (Option Bool) → SLLTerm → Prop}
    (hm : ∀ tags t, P tags t → P' tags t) :
    ∀ {tags t}, EvalBangW k P tags t → EvalBangW k P' tags t := by
  induction k with
  | zero => exact fun h => hm _ _ h
  | succ k ih =>
      intro tags t ht ext₀ r u Q hocc hcont
      exact ht ext₀ r u Q hocc fun ext vs hlen hvs =>
        hcont ext vs hlen fun v hv => ih (hvs v hv)

private theorem evalBangW_shiftInv {k : Nat} {P : List (Option Bool) → SLLTerm → Prop}
    (hs : ShiftInv P) : ShiftInv (EvalBangW k P) := by
  cases k with
  | zero => exact hs
  | succ k' =>
      intro tags ext₁ t ht ext₀ r u Q hocc hcont
      have hren : rename (· + ext₀.length) (rename (· + ext₁.length) t) =
          rename (· + (ext₀ ++ ext₁).length) t := by
        rw [rename_comp_all.1]; apply rename_congr.1; intro x
        simp only [List.length_append]; omega
      rw [hren, ← List.append_assoc]
      exact ht (ext₀ ++ ext₁) r u Q hocc fun ext vs hlen hvs => by
        simpa only [List.append_assoc] using hcont ext vs hlen (by
          simpa only [List.append_assoc] using hvs)

private theorem evalBangW_add (d₁ : Nat) :
    ∀ (d₂ : Nat) (P : List (Option Bool) → SLLTerm → Prop) (tags : List (Option Bool)) (t : SLLTerm),
      EvalBangW (d₁ + d₂) P tags t ↔ EvalBangW d₂ (EvalBangW d₁ P) tags t
  | 0, _, _, _ => Iff.rfl
  | d₂ + 1, P, tags, t => by
      constructor
      · intro h ext₀ r u Q hocc hcont
        exact h ext₀ r u Q hocc fun ext vs hlen hvs =>
          hcont ext vs hlen fun v hv => (evalBangW_add d₁ d₂ P _ v).mp (hvs v hv)
      · intro h ext₀ r u Q hocc hcont
        exact h ext₀ r u Q hocc fun ext vs hlen hvs =>
          hcont ext vs hlen fun v hv => (evalBangW_add d₁ d₂ P _ v).mpr (hvs v hv)

/-- Tag-variable predicate: `t = .var j` whose tag in `tags` is `some b`. -/
def BitVarPred (b : Bool) (tags : List (Option Bool)) (t : SLLTerm) : Prop :=
  ∃ j, t = .var j ∧ (tags[j]?).join = some b

private theorem bitVarPred_shiftInv (b : Bool) : ShiftInv (BitVarPred b) := by
  intro tags ext t ⟨j, hj, htag⟩
  subst hj
  refine ⟨j + ext.length, rfl, ?_⟩
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  exact htag

private theorem evalBangW_var_bit (b : Bool) :
    ∀ (k : Nat) (tags : List (Option Bool)) (i : Nat),
      (tags[i]?).join = some b → EvalBangW k (BitVarPred b) tags (.var i)
  | 0, _, i, hi => ⟨i, rfl, hi⟩
  | k + 1, tags, i, hi => by
      intro ext₀ r u Q _ hcont
      simp only [rename]
      apply TagWrap.letBangVar
      let xs := ext₀ ++ tags
      have htag : (xs[i + ext₀.length]?).join = some b := by
        dsimp only [xs]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hi
      change TagWrap (List.replicate r (xs[i + ext₀.length]?).join ++ xs) u Q
      rw [htag]
      have hvs : ∀ v ∈ (List.range r).map SLLTerm.var,
          EvalBangW k (BitVarPred b) (List.replicate r (some b) ++ ext₀ ++ tags) v := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
        have hjlt : j < r := List.mem_range.mp hj
        apply evalBangW_var_bit b k
        rw [List.append_assoc, List.getElem?_append_left (by simp [hjlt]), List.getElem?_replicate]
        simp [hjlt]
      have h := hcont (List.replicate r (some b)) ((List.range r).map .var) (by simp) hvs
      simp only [List.length_replicate, substPrefix_range_liftRen] at h
      simpa only [xs, List.append_assoc] using h

private theorem evalBangW_promote0 {k : Nat} {P : List (Option Bool) → SLLTerm → Prop}
    {v : SLLTerm} (hc : closedAt 0 v = true)
    (hv : ∀ tags, EvalBangW k P tags v) (tags : List (Option Bool)) :
    EvalBangW (k + 1) P tags (.promote [] v) := by
  intro ext₀ r u Q hocc hcont
  have hren : rename (· + ext₀.length) (.promote [] v) = .promote [] v := rfl
  rw [hren]
  apply TagWrap.step (ReducesTo.single (SLLStep.betaBang (args := []) hocc hc))
  have hred : reduceBang r [] v u = substPrefix (List.replicate r v)
      (rename (liftRen r (· + ([] : List (Option Bool)).length)) u) := by
    have hlift : rename (liftRen r (· + 0)) u = u := by
      have : rename (liftRen r (· + 0)) u = rename id u := by
        apply rename_congr.1; intro x; simp only [liftRen, Nat.add_zero]
        by_cases hx : x < r
        · simp [hx]
        · simp [hx]; omega
      exact this.trans (rename_id_all.1 u)
    rw [List.length_nil, hlift]
    simp only [reduceBang, wrapLetBangs, substPrefix, List.length_nil, List.length_replicate]
    apply subst_congr.1; intro x
    by_cases hx : x < r
    · simp only [bangSubstMap, hx, ↓reduceIte, ↓reduceDIte, List.getElem_replicate]
      exact closedAt_zero_rename hc _
    · simp [bangSubstMap, hx]
  rw [hred]
  exact hcont [] (List.replicate r v) (List.length_replicate) fun w hw => by
    have heq := List.eq_of_mem_replicate hw
    subst heq; exact hv _

private theorem liftRen_merge (a b : Nat) (ρ : Nat → Nat) (x : Nat) :
    liftRen a (liftRen b ρ) x = liftRen (a + b) ρ x := by
  simp only [liftRen]
  by_cases h1 : x < a
  · simp [h1, show x < a + b by omega]
  · by_cases h2 : x - a < b
    · simp [h1, h2, show x < a + b by omega]; omega
    · simp [h1, h2, show ¬ x < a + b by omega, show x - a - b = x - (a + b) by omega]; omega

private theorem occCount_rename_add_eq (k : Nat) :
    (∀ (t : SLLTerm) (m i : Nat), occCount (m + k + i) (rename (liftRen m (· + k)) t) = occCount (m + i) t) ∧
    (∀ (ts : List SLLTerm) (m i : Nat), occCountList (m + k + i) (renameList (liftRen m (· + k)) ts) =
      occCountList (m + i) ts) := by
  apply SLLTerm.inductWithList
  · intro x m i; simp only [rename, liftRen, occCount]
    by_cases hx : x < m
    · have h1 : (m + k + i == x) = false := beq_false_of_ne (by omega)
      have h2 : (m + i == x) = false := beq_false_of_ne (by omega)
      simp [hx, h1, h2]
    · by_cases heq : m + i = x
      · subst heq
        have h1 : (m + k + i == m + (m + i - m + k)) = true := beq_iff_eq.mpr (by omega)
        simp only [hx, ↓reduceIte, h1, beq_self_eq_true]
      · have h1 : (m + k + i == m + (x - m + k)) = false := beq_false_of_ne (by omega)
        have h2 : (m + i == x) = false := beq_false_of_ne heq
        simp [hx, h1, h2]
  · intros; rfl
  · intro s u ihs ihu m i; simp [rename, occCount, ihs m i, ihu m i]
  · intro u ihu m i
    simp only [rename, occCount]
    rw [rename_congr.1 u _ _ (fun y => by rw [liftRen_merge, Nat.add_comm 1 m])]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ihu (m + 1) i
  · intro u v ihu ihv m i; simp [rename, occCount, ihu m i, ihv m i]
  · intro u v ihu ihv m i; simp [rename, occCount, ihu m i, ihv m i]
  · intro s u ihs ihu m i
    simp only [rename, occCount, ihs m i]
    rw [rename_congr.1 u _ _ (fun y => by rw [liftRen_merge, Nat.add_comm 2 m])]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ihu (m + 2) i
  · intro s ihs m i; exact ihs m i
  · intro s ihs m i; exact ihs m i
  · intro env s _ _ ihe ihs _ _ m i; simp [rename, occCount, ihe m i, ihs m i]
  · intro u ihu m i; exact ihu m i
  · intro u ihu m i; exact ihu m i
  · intro args _ iha _ m i; exact iha m i
  · intro r' z u ihz ihu m i
    simp only [rename, occCount, ihz m i]
    rw [rename_congr.1 u _ _ (fun y => by rw [liftRen_merge, Nat.add_comm r' m])]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ihu (m + r') i
  · intros; rfl
  · intro t ts iht ihts m i; simp [renameList, occCountList, iht m i, ihts m i]

private theorem occCount_rename_add_zero (k : Nat) (t : SLLTerm) (i : Nat) (hi : i < k) :
    occCount i (rename (· + k) t) = 0 := by
  have hm :
      (∀ (t : SLLTerm) (m : Nat), occCount (m + i) (rename (liftRen m (· + k)) t) = 0) ∧
      (∀ (ts : List SLLTerm) (m : Nat), occCountList (m + i) (renameList (liftRen m (· + k)) ts) = 0) := by
    apply SLLTerm.inductWithList
    · intro x m; simp only [rename, liftRen, occCount]
      by_cases hxm : x < m
      · simp [hxm, beq_false_of_ne (show m + i ≠ x by omega)]
      · simp [hxm, beq_false_of_ne (show m + i ≠ m + (x - m + k) by omega)]
    · intros; rfl
    · intro s u ihs ihu m; simp [rename, occCount, ihs m, ihu m]
    · intro u ihu m
      simp only [rename, occCount]
      rw [rename_congr.1 u _ _ (fun y => by rw [liftRen_merge, Nat.add_comm 1 m])]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ihu (m + 1)
    · intro u v ihu ihv m; simp [rename, occCount, ihu m, ihv m]
    · intro u v ihu ihv m; simp [rename, occCount, ihu m, ihv m]
    · intro s u ihs ihu m
      simp only [rename, occCount, ihs m, Nat.zero_add]
      rw [rename_congr.1 u _ _ (fun y => by rw [liftRen_merge, Nat.add_comm 2 m])]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ihu (m + 2)
    · intro s ihs m; exact ihs m
    · intro s ihs m; exact ihs m
    · intro env s _ _ ihe ihs _ _ m; simp [rename, occCount, ihe m, ihs m]
    · intro u ihu m; exact ihu m
    · intro u ihu m; exact ihu m
    · intro args _ iha _ m; exact iha m
    · intro r' z u ihz ihu m
      simp only [rename, occCount, ihz m, Nat.zero_add]
      rw [rename_congr.1 u _ _ (fun y => by rw [liftRen_merge, Nat.add_comm r' m])]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ihu (m + r')
    · intros; rfl
    · intro t ts iht ihts m; simp [renameList, occCountList, iht m, ihts m]
  have h := hm.1 t 0
  have hren : rename (liftRen 0 (· + k)) t = rename (· + k) t :=
    rename_congr.1 t _ _ (fun _ => by simp [liftRen])
  rwa [hren, Nat.zero_add] at h

private theorem occCount_subst_le_opt :
    (∀ (u : SLLTerm) (σ : Nat → SLLTerm) (k : Nat) (target : Option Nat),
      (∀ x, occCount k (σ x) ≤ match target with | some t => if x == t then 1 else 0 | none => 0) →
      occCount k (subst σ u) ≤ match target with | some t => occCount t u | none => 0) ∧
    (∀ (us : List SLLTerm) (σ : Nat → SLLTerm) (k : Nat) (target : Option Nat),
      (∀ x, occCount k (σ x) ≤ match target with | some t => if x == t then 1 else 0 | none => 0) →
      occCountList k (substList σ us) ≤ match target with | some t => occCountList t us | none => 0) := by
  have hlift : ∀ (m k : Nat) (σ : Nat → SLLTerm) (target : Option Nat),
      (∀ x, occCount k (σ x) ≤ match target with | some t => if x == t then 1 else 0 | none => 0) →
      ∀ x, occCount (k + m) (liftSubst m σ x) ≤
        match target.map (· + m) with | some t => if x == t then 1 else 0 | none => 0 := by
    intro m k σ target hσ x
    simp only [liftSubst]
    by_cases hxm : x < m
    · cases target <;> simp [hxm, occCount, beq_false_of_ne (show k + m ≠ x by omega)]
    · simp only [hxm, ↓reduceIte]
      have hren := occCount_rename_add_eq m |>.1 (σ (x - m)) 0 k
      have hr0 : rename (liftRen 0 (· + m)) (σ (x - m)) = rename (· + m) (σ (x - m)) :=
        rename_congr.1 _ _ _ (fun _ => by simp [liftRen])
      rw [hr0, Nat.zero_add, Nat.zero_add, Nat.add_comm m k] at hren
      rw [hren]
      have hx := hσ (x - m)
      cases target with
      | none => exact hx
      | some t =>
          simp only [Option.map_some]
          by_cases hxt : x - m = t
          · have heq : x = t + m := by omega
            simp only [hxt, beq_self_eq_true, ↓reduceIte] at hx; simp [heq, hx]
          · have hne1 : (x - m == t) = false := beq_false_of_ne hxt
            have hne2 : (x == t + m) = false := beq_false_of_ne (by omega)
            simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hx; simp [hne2, hx]
  apply SLLTerm.inductWithList
  · intro x σ k target hσ
    have h := hσ x
    cases target with
    | none => exact h
    | some t =>
        simp only [occCount]
        by_cases hxt : x = t
        · subst hxt; simp only [beq_self_eq_true, ↓reduceIte] at h ⊢; exact h
        · have h1 : (x == t) = false := beq_false_of_ne hxt
          have h2 : (t == x) = false := beq_false_of_ne (fun he => hxt he.symm)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
  · intros; cases ‹Option Nat› <;> simp [subst, occCount]
  · intro s u ihs ihu σ k target hσ
    have h1 := ihs σ k target hσ; have h2 := ihu σ k target hσ
    cases target <;> simp only [subst, occCount] at h1 h2 ⊢ <;> omega
  · intro u ihu σ k target hσ
    have h := ihu (liftSubst 1 σ) (k + 1) (target.map (· + 1)) (hlift 1 k σ target hσ)
    cases target <;> simpa [subst, occCount] using h
  · intro u v ihu ihv σ k target hσ
    have h1 := ihu σ k target hσ; have h2 := ihv σ k target hσ
    cases target <;> simp only [subst, occCount] at h1 h2 ⊢ <;> omega
  · intro u v ihu ihv σ k target hσ
    have h1 := ihu σ k target hσ; have h2 := ihv σ k target hσ
    cases target <;> simp only [subst, occCount] at h1 h2 ⊢ <;> omega
  · intro s u ihs ihu σ k target hσ
    have h1 := ihs σ k target hσ
    have h2 := ihu (liftSubst 2 σ) (k + 2) (target.map (· + 2)) (hlift 2 k σ target hσ)
    cases target <;> simp only [subst, occCount, Option.map_some, Option.map_none] at h1 h2 ⊢ <;> omega
  · intro s ihs σ k target hσ; exact ihs σ k target hσ
  · intro s ihs σ k target hσ; exact ihs σ k target hσ
  · intro env s _ _ ihe ihs _ _ σ k target hσ
    have h1 := ihe σ k target hσ; have h2 := ihs σ k target hσ
    cases target <;> simp only [subst, occCount] at h1 h2 ⊢ <;> omega
  · intro u ihu σ k target hσ; exact ihu σ k target hσ
  · intro u ihu σ k target hσ; exact ihu σ k target hσ
  · intro args _ iha _ σ k target hσ; exact iha σ k target hσ
  · intro r' z u ihz ihu σ k target hσ
    have h1 := ihz σ k target hσ
    have h2 := ihu (liftSubst r' σ) (k + r') (target.map (· + r')) (hlift r' k σ target hσ)
    cases target <;> simp only [subst, occCount, Option.map_some, Option.map_none] at h1 h2 ⊢ <;> omega
  · intros; cases ‹Option Nat› <;> simp [substList, occCountList]
  · intro t ts iht ihts σ k target hσ
    have h1 := iht σ k target hσ; have h2 := ihts σ k target hσ
    cases target <;> simp only [substList, occCountList] at h1 h2 ⊢ <;> omega

private theorem occCount_rename_le_opt (u : SLLTerm) (ρ : Nat → Nat) (k : Nat) (target : Option Nat)
    (hρ : ∀ x, (if k == ρ x then 1 else 0) ≤ match target with | some t => if x == t then 1 else 0 | none => 0) :
    occCount k (rename ρ u) ≤ match target with | some t => occCount t u | none => 0 := by
  rw [rename_eq_subst.1]
  cases target with
  | none => exact occCount_subst_le_opt.1 u (fun x => .var (ρ x)) k none hρ
  | some t => exact occCount_subst_le_opt.1 u (fun x => .var (ρ x)) k (some t) hρ

private theorem evalBangW_promote1 {k : Nat}
    {P Q : List (Option Bool) → SLLTerm → Prop}
    {tags : List (Option Bool)} {a body : SLLTerm}
    (hc : closedAt 1 body = true) (hbo : occCount 0 body ≤ 1)
    (ha : EvalBangW (k + 1) P tags a)
    (hstep : ∀ (tags' : List (Option Bool)) (v : SLLTerm),
      EvalBangW k P tags' v → EvalBangW k Q tags' (subst1 v body)) :
    EvalBangW (k + 1) Q tags (.promote [a] body) := by
  intro ext₀ r u R hocc hcont
  have hren : rename (· + ext₀.length) (.promote [a] body) =
      .promote [rename (· + ext₀.length) a] body := rfl
  rw [hren]
  apply TagWrap.step (ReducesTo.single (SLLStep.betaBang (args := [rename (· + ext₀.length) a]) hocc hc))
  simp only [reduceBang, wrapLetBangs, List.length_singleton, Nat.zero_mul]
  have hren0 : rename (· + 0) (rename (· + ext₀.length) a) = rename (· + ext₀.length) a :=
    (rename_congr.1 _ _ _ (fun _ => Nat.add_zero _)).trans (rename_id_all.1 _)
  rw [hren0]
  have hocc1 : ∀ i < r, occCount i (subst (bangSubstMap r 1 body) u) ≤ 1 := by
    intro i hi
    refine Nat.le_trans (occCount_subst_le_opt.1 u (bangSubstMap r 1 body) i (some i) ?_) (hocc i hi)
    intro x; simp only [bangSubstMap]
    by_cases hxr : x < r
    · simp only [hxr, ↓reduceIte]
      have hbody_eq : rename (bangCopyRen r 1 x) body =
          rename (fun y => if y = 0 then x else r + y) body := by
        rw [rename_eq_subst.1, rename_eq_subst.1]
        apply subst_congr_below.1 body 1 _ _ hc
        intro y hy
        have hy0 : y = 0 := Nat.lt_one_iff.mp hy
        subst hy0; simp [bangCopyRen]
      rw [hbody_eq]
      by_cases hxi : x = i
      · subst hxi; simp only [beq_self_eq_true, ↓reduceIte]
        refine Nat.le_trans (occCount_rename_le_opt body _ x (some 0) fun y => ?_) hbo
        by_cases hy0 : y = 0
        · subst hy0; simp
        · simp [hy0, beq_false_of_ne (show x ≠ r + y by omega)]
      · have hne : (x == i) = false := beq_false_of_ne hxi
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        refine occCount_rename_le_opt body _ i none fun y => ?_
        by_cases hy0 : y = 0
        · subst hy0; simp [beq_false_of_ne (fun he => hxi he.symm)]
        · simp [hy0, beq_false_of_ne (show i ≠ r + y by omega)]
    · simp only [hxr, ↓reduceIte, occCount, beq_false_of_ne (show i ≠ 1 * r + (x - r) by omega),
        Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
  refine ha ext₀ r (subst (bangSubstMap r 1 body) u) R hocc1 ?_
  intro ext vs hlen hvs
  have heq : substPrefix vs (rename (liftRen r (· + ext.length)) (subst (bangSubstMap r 1 body) u)) =
      substPrefix (vs.map (fun v => subst1 v body)) (rename (liftRen r (· + ext.length)) u) := by
    simp only [substPrefix, rename_subst_all.1, subst_comp_all.1, subst_rename_all.1,
      List.length_map, hlen]
    apply subst_congr.1; intro x
    by_cases hx : x < r
    · simp only [bangSubstMap, liftRen, hx, ↓reduceIte, ↓reduceDIte, List.getElem_map,
        rename_comp_all.1, subst_rename_all.1, subst1]
      apply subst_congr_below.1 body 1 _ _ hc
      intro y hy
      have hy0 : y = 0 := Nat.lt_one_iff.mp hy
      subst hy0
      simp only [Function.comp_apply, bangCopyRen, Nat.zero_lt_one, show 1 - 1 - 0 = 0 by omega,
        Nat.zero_mul, Nat.zero_add, liftRen, hx, ↓reduceIte, ↓reduceDIte]
    · have hnot1 : ¬ r + (x - r + ext.length) < r := by omega
      have hnot2 : ¬ 1 * r + (x - r) < r := by omega
      simp only [bangSubstMap, liftRen, hx, hnot1, hnot2, ↓reduceIte, ↓reduceDIte, rename, subst]
      have hnot3 : ¬ r + (1 * r + (x - r) - r + ext.length) < r := by omega
      simp only [hnot3, ↓reduceDIte]
      exact congrArg SLLTerm.var (by omega)
  rw [heq]
  refine hcont ext (vs.map (fun v => subst1 v body)) (by simp [hlen]) ?_
  intro w hw
  rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
  exact hstep _ v (hvs v hv)

private theorem evalBangW_promote2 {k : Nat}
    {P₁ P₂ Q : List (Option Bool) → SLLTerm → Prop}
    (hs₁ : ShiftInv P₁)
    {tags : List (Option Bool)} {a b body : SLLTerm}
    (hc : closedAt 2 body = true) (hb0 : occCount 0 body ≤ 1) (hb1 : occCount 1 body ≤ 1)
    (ha : EvalBangW (k + 1) P₁ tags a)
    (hb : EvalBangW (k + 1) P₂ tags b)
    (hstep : ∀ (tags' : List (Option Bool)) (v₁ v₂ : SLLTerm),
      EvalBangW k P₁ tags' v₁ → EvalBangW k P₂ tags' v₂ →
      EvalBangW k Q tags' (subst2 v₁ v₂ body)) :
    EvalBangW (k + 1) Q tags (.promote [a, b] body) := by
  intro ext₀ r u R hocc hcont
  have hren : rename (· + ext₀.length) (.promote [a, b] body) =
      .promote [rename (· + ext₀.length) a, rename (· + ext₀.length) b] body := rfl
  rw [hren]
  apply TagWrap.step (ReducesTo.single (SLLStep.betaBang
    (args := [rename (· + ext₀.length) a, rename (· + ext₀.length) b]) hocc hc))
  simp only [reduceBang, wrapLetBangs, List.length_cons, List.length_nil, Nat.zero_mul, Nat.one_mul]
  have hren0 : rename (· + 0) (rename (· + ext₀.length) a) = rename (· + ext₀.length) a :=
    (rename_congr.1 _ _ _ (fun _ => Nat.add_zero _)).trans (rename_id_all.1 _)
  rw [hren0]
  let core := subst (bangSubstMap r 2 body) u
  have hocc_core : ∀ i < 2 * r, occCount i core ≤ 1 := by
    intro i hi
    have hrpos : 0 < r := by omega
    refine Nat.le_trans (occCount_subst_le_opt.1 u (bangSubstMap r 2 body) i (some (i % r)) ?_)
      (hocc (i % r) (Nat.mod_lt i hrpos))
    intro x; simp only [bangSubstMap]
    by_cases hxr : x < r
    · simp only [hxr, ↓reduceIte]
      have hbody_eq : rename (bangCopyRen r 2 x) body =
          rename (fun y => if y = 0 then r + x else if y = 1 then x else 2 * r + y) body := by
        rw [rename_eq_subst.1, rename_eq_subst.1]
        apply subst_congr_below.1 body 2 _ _ hc
        intro y hy
        by_cases hy0 : y = 0
        · subst hy0; simp [bangCopyRen]
        · have hy1 : y = 1 := by omega
          subst hy1
          simp only [bangCopyRen, show 1 < 2 by omega, show 2 - 1 - 1 = 0 by omega,
            Nat.zero_mul, Nat.zero_add, show ¬ (1 : Nat) = 0 by omega, ↓reduceIte]
      rw [hbody_eq]
      by_cases hxi : x = i % r
      · simp only [hxi, beq_self_eq_true, ↓reduceIte]
        by_cases hir : i < r
        · have him : i % r = i := Nat.mod_eq_of_lt hir
          refine Nat.le_trans (occCount_rename_le_opt body _ i (some 1) fun y => ?_) hb1
          by_cases hy0 : y = 0
          · subst hy0; simp [beq_false_of_ne (show i ≠ r + i % r by omega)]
          · by_cases hy1 : y = 1
            · subst hy1; simp [him]
            · simp [hy0, hy1, beq_false_of_ne (show i ≠ 2 * r + y by omega)]
        · have him : i = r + i % r := by
            have h1 : i = (i - r) + r := by omega
            have h2 : i % r = i - r := by
              conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          refine Nat.le_trans (occCount_rename_le_opt body _ i (some 0) fun y => ?_) hb0
          by_cases hy0 : y = 0
          · subst hy0
            have heq : (i == r + i % r) = true := beq_iff_eq.mpr him
            simp [heq]
          · by_cases hy1 : y = 1
            · subst hy1; simp [beq_false_of_ne (show i ≠ i % r by omega)]
            · simp [hy0, hy1, beq_false_of_ne (show i ≠ 2 * r + y by omega)]
      · have hne : (x == i % r) = false := beq_false_of_ne hxi
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        refine occCount_rename_le_opt body _ i none fun y => ?_
        have hne1 : i ≠ r + x := by
          intro he; apply hxi; subst he; rw [Nat.add_mod_left, Nat.mod_eq_of_lt hxr]
        have hne2 : i ≠ x := by
          intro he; apply hxi; subst he; exact (Nat.mod_eq_of_lt hxr).symm
        by_cases hy0 : y = 0
        · subst hy0; simp [beq_false_of_ne hne1]
        · by_cases hy1 : y = 1
          · subst hy1; simp [beq_false_of_ne hne2]
          · simp [hy0, hy1, beq_false_of_ne (show i ≠ 2 * r + y by omega)]
    · simp only [hxr, ↓reduceIte, occCount, beq_false_of_ne (show i ≠ 2 * r + (x - r) by omega),
        Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
  have hocc_outer : ∀ i < r, occCount i (.letBang r (rename (· + r) (rename (· + ext₀.length) b)) core) ≤ 1 := by
    intro i hi
    simp only [occCount, occCount_rename_add_zero r _ i hi, Nat.zero_add]
    exact hocc_core (i + r) (by omega)
  have h01 : (0 + 1) * r = r := Nat.one_mul r
  have h02 : (0 : Nat) + 1 + 1 = 2 := rfl
  rw [h01, h02]
  refine ha ext₀ r (.letBang r (rename (· + r) (rename (· + ext₀.length) b)) core) R hocc_outer ?_
  intro ext₁ vs₁ hlen₁ hvs₁
  simp only [rename, substPrefix, subst]
  have hscrut : subst (fun x => if h : x < vs₁.length then vs₁[x]'h else SLLTerm.var (x - vs₁.length))
      (rename (liftRen r (· + ext₁.length)) (rename (· + r) (rename (· + ext₀.length) b))) =
      rename (· + (ext₁ ++ ext₀).length) b := by
    rw [rename_comp_all.1, rename_comp_all.1, subst_rename_all.1, rename_eq_subst.1]
    apply subst_congr.1; intro x
    simp only [Function.comp_apply, liftRen, hlen₁, List.length_append]
    have h1 : ¬ x + ext₀.length + r < r := by omega
    have h2 : ¬ r + (x + ext₀.length + r - r + ext₁.length) < r := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
    exact congrArg SLLTerm.var (by omega)
  rw [hscrut]
  let core₁ := subst (liftSubst r (fun x => if h : x < vs₁.length then vs₁[x]'h else SLLTerm.var (x - vs₁.length)))
    (rename (liftRen r (liftRen r (· + ext₁.length))) core)
  have hocc_inner : ∀ i < r, occCount i core₁ ≤ 1 := by
    intro i hi
    dsimp only [core₁]
    have h1 : occCount i (subst (liftSubst r (fun x => if h : x < vs₁.length then vs₁[x]'h
        else SLLTerm.var (x - vs₁.length))) (rename (liftRen r (liftRen r (· + ext₁.length))) core)) ≤
        occCount i (rename (liftRen r (liftRen r (· + ext₁.length))) core) := by
      refine occCount_subst_le_opt.1 _ _ i (some i) fun x => ?_
      simp only [liftSubst]
      by_cases hxr : x < r
      · simp only [hxr, ↓reduceIte, occCount]
        by_cases hxi : x = i
        · subst hxi; simp
        · simp [beq_false_of_ne hxi, beq_false_of_ne (fun he => hxi he.symm)]
      · simp only [hxr, ↓reduceIte, occCount_rename_add_zero r _ i hi, Nat.zero_le]
    have h2 : occCount i (rename (liftRen r (liftRen r (· + ext₁.length))) core) ≤ occCount i core := by
      refine occCount_rename_le_opt core _ i (some i) fun x => ?_
      simp only [liftRen]
      by_cases hxr : x < r
      · simp only [hxr, ↓reduceIte]
        by_cases hxi : x = i
        · subst hxi; simp
        · simp [beq_false_of_ne hxi, beq_false_of_ne (fun he => hxi he.symm)]
      · by_cases hxr2 : x - r < r
        · simp [hxr, hxr2, beq_false_of_ne (show i ≠ r + (x - r) by omega)]
        · simp [hxr, hxr2, beq_false_of_ne (show i ≠ r + (r + (x - r - r + ext₁.length)) by omega)]
    exact Nat.le_trans h1 (Nat.le_trans h2 (hocc_core i (by omega)))
  refine hb (ext₁ ++ ext₀) r core₁ R hocc_inner ?_
  intro ext₂ vs₂ hlen₂ hvs₂
  let vs := List.zipWith (fun v₁ v₂ => subst2 v₁ v₂ body) (vs₁.map (rename (· + ext₂.length))) vs₂
  have hlen_vs : vs.length = r := by simp [vs, hlen₁, hlen₂]
  have heq : substPrefix vs₂ (rename (liftRen r (· + ext₂.length)) core₁) =
      substPrefix vs (rename (liftRen r (· + (ext₂ ++ ext₁).length)) u) := by
    dsimp only [core₁, core]
    simp only [substPrefix, rename_subst_all.1, subst_comp_all.1, subst_rename_all.1, hlen₂, hlen_vs]
    apply subst_congr.1; intro x
    by_cases hx : x < r
    · simp only [bangSubstMap, liftRen, hx, ↓reduceIte, ↓reduceDIte,
        rename_comp_all.1, subst_rename_all.1, subst_comp_all.1]
      have hget_vs : vs[x]'(by omega) =
          subst2 (rename (· + ext₂.length) (vs₁[x]'(by omega))) (vs₂[x]'(by omega)) body :=
        by
        simp [vs]
      rw [hget_vs]
      simp only [subst2]
      apply subst_congr_below.1 body 2 _ _ hc
      intro y hy
      by_cases hy0 : y = 0
      · subst hy0
        have hcp : bangCopyRen r 2 x 0 = r + x := by simp [bangCopyRen, show 0 < 2 by omega]
        simp only [Function.comp_apply, hcp, liftRen, show ¬ r + x < r by omega,
          show r + x - r < r by omega, show r + x - r = x by omega, hlen₁, hx,
          ↓reduceIte, ↓reduceDIte, liftSubst, rename_comp_all.1, subst_rename_all.1]
        rw [rename_eq_subst.1]
        apply subst_congr.1; intro z
        simp only [Function.comp_apply, liftRen, show ¬ z + r < r by omega, ↓reduceIte]
        have hnot : ¬ r + (z + r - r + ext₂.length) < r := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg SLLTerm.var (by omega)
      · have hy1 : y = 1 := by omega
        subst hy1
        have hcp : bangCopyRen r 2 x 1 = x := by simp [bangCopyRen, show 1 < 2 by omega]
        simp [Function.comp_apply, hcp, liftRen, hx, liftSubst, subst]
    · have hnot1 : ¬ r + (x - r + (ext₂ ++ ext₁).length) < r := by omega
      have hnot2 : ¬ 2 * r + (x - r) < r := by omega
      have hnot3 : ¬ 2 * r + (x - r) - r < r := by omega
      simp only [bangSubstMap, liftRen, hx, hnot1, hnot2, hnot3, ↓reduceIte, ↓reduceDIte,
        rename, subst, liftSubst]
      have h4 : ¬ r + (r + (2 * r + (x - r) - r - r + ext₁.length)) < r := by omega
      have h5 : ¬ r + (r + (2 * r + (x - r) - r - r + ext₁.length)) - r < vs₁.length := by omega
      simp only [h4, h5, ↓reduceIte, ↓reduceDIte, rename, subst]
      have h6 : ¬ r + (r + (2 * r + (x - r) - r - r + ext₁.length)) - r - vs₁.length + r < r := by omega
      have h7 : ¬ r + (r + (r + (2 * r + (x - r) - r - r + ext₁.length)) - r - vs₁.length + r - r + ext₂.length) < r :=
        by omega
      simp only [h6, h7, ↓reduceIte, ↓reduceDIte, List.length_append]
      exact congrArg SLLTerm.var (by omega)
  rw [heq]
  have hvs_ok : ∀ w ∈ vs, EvalBangW k Q ((ext₂ ++ ext₁) ++ ext₀ ++ tags) w := by
    intro w hw
    rcases List.mem_iff_getElem.mp hw with ⟨idx, hidx, rfl⟩
    simp only [vs, List.getElem_zipWith, List.getElem_map]
    have hidx1 : idx < vs₁.length := by simp [vs] at hidx; omega
    have hidx2 : idx < vs₂.length := by simp [vs] at hidx; omega
    have h1 := evalBangW_shiftInv hs₁ (ext₁ ++ ext₀ ++ tags) ext₂ (vs₁[idx]'hidx1)
      (hvs₁ _ (List.getElem_mem hidx1))
    have h2 := hvs₂ _ (List.getElem_mem hidx2)
    simpa only [List.append_assoc] using hstep _ _ _ (by simpa only [List.append_assoc] using h1)
      (by simpa only [List.append_assoc] using h2)
  simpa only [List.append_assoc] using hcont (ext₂ ++ ext₁) vs hlen_vs hvs_ok

/-! ### 2.2 Core Closed Combinators -/

/-- Closed linear identity `idSLL := λ x. x : A ⊸ A`. -/
def idSLL : SLLTerm := .lam (.var 0)

/-- `idSLL` has type `A ⊸ A` for every `SLLTy` `A`. -/
theorem idSLL_hasType (A : SLLTy) : HasType [] idSLL (.lolli A A) :=
  .lolliI (.var (.head trivial))

private theorem idSLL_red (x : SLLTerm) : ReducesTo (.app idSLL x) x :=
  .single (by
    have hs : subst1 x (.var 0) = x := rfl
    exact hs ▸ SLLStep.betaLam (u := .var 0) (v := x) (by decide))

/-- Closed linear composition `compSLL g f := λ x. g (f x) : A ⊸ C`. -/
def compSLL (g f : SLLTerm) : SLLTerm := .lam (.app g (.app f (.var 0)))

/-- `compSLL g f` has type `A ⊸ C` whenever `g : B ⊸ C` and `f : A ⊸ B` are closed. -/
theorem compSLL_hasType {g f : SLLTerm} {A B C : SLLTy}
    (hg : HasType [] g (.lolli B C)) (hf : HasType [] f (.lolli A B)) :
    HasType [] (compSLL g f) (.lolli A C) :=
  .lolliI (hasType_closed_app hg (hasType_closed_app hf (.var (.head trivial))))

private theorem compSLL_red {g f : SLLTerm} {A B C : SLLTy}
    (hg : HasType [] g (.lolli B C)) (hf : HasType [] f (.lolli A B)) (x : SLLTerm) :
    ReducesTo (.app (compSLL g f) x) (.app g (.app f x)) := by
  have hbody : HasType [some A] (.app g (.app f (.var 0))) C :=
    hasType_closed_app hg (hasType_closed_app hf (.var (.head (show AllNone [] from trivial))))
  have hocc : occCount 0 (.app g (.app f (.var 0))) ≤ 1 := hasType_occCount_le_one hbody 0
  have hsub : subst1 x (.app g (.app f (.var 0))) = .app g (.app f x) := by
    simp only [subst1, subst, hasType_closed_subst hg, hasType_closed_subst hf]
  exact hsub ▸ .single (.betaLam hocc)

/-- `k`-fold closed promotion `promoteClosed k t : !^k A`. -/
def promoteClosed : Nat → SLLTerm → SLLTerm
  | 0, t => t
  | k + 1, t => .promote [] (promoteClosed k t)

/-- `promoteClosed k t` has type `!^k A` whenever `t : A` is closed. -/
theorem promoteClosed_hasType (k : Nat) {t : SLLTerm} {A : SLLTy} (ht : HasType [] t A) :
    HasType [] (promoteClosed k t) (iterBang k A) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact .softProm (As := []) (.nil trivial) ih

/-- Closed `k`-times promoted terms satisfy `EvalBangW k P` whenever `v` satisfies `P`. -/
theorem promoteClosed_eval {P : List (Option Bool) → SLLTerm → Prop}
    {t : SLLTerm} (hc : closedAt 0 t = true)
    (ht : ∀ tags, P tags t) : ∀ (k : Nat) (tags : List (Option Bool)),
      EvalBangW k P tags (promoteClosed k t)
  | 0, tags => ht tags
  | k + 1, tags =>
      have hc' : closedAt 0 (promoteClosed k t) = true := by
        clear * - hc; induction k with | zero => exact hc | succ k ih => exact ih
      evalBangW_promote0 hc' (promoteClosed_eval hc ht k) tags

/-- Closed dereliction combinator `derelictSLL := λ z. letBang 1 z (var 0) : !A ⊸ A`. -/
def derelictSLL : SLLTerm := .lam (.letBang 1 (.var 0) (.var 0))

/-- `derelictSLL` has type `!A ⊸ A` for every `SLLTy` `A`. -/
theorem derelictSLL_hasType (A : SLLTy) : HasType [] derelictSLL (.lolli (.bang A) A) :=
  .lolliI (.multiplex 1 (.cons (.left (.bang A)) .nil) (.var (.head trivial)) (.var (.head trivial)))

/-- Iterated `k`-fold dereliction `derelictIter k : !^k A ⊸ A`. -/
def derelictIter : Nat → SLLTerm
  | 0 => idSLL
  | k + 1 => compSLL (derelictIter k) derelictSLL

/-- `derelictIter k` has type `!^k A ⊸ A` for every `k` and `A`. -/
theorem derelictIter_hasType (k : Nat) (A : SLLTy) :
    HasType [] (derelictIter k) (.lolli (iterBang k A) A) := by
  induction k with
  | zero => exact idSLL_hasType A
  | succ k ih => exact compSLL_hasType ih (derelictSLL_hasType (iterBang k A))

/-- Closed unary functorial lift `mapBang k f : !^k A ⊸ !^k B`. -/
def mapBang : Nat → SLLTerm → SLLTerm
  | 0, f => f
  | k + 1, f => .lam (.promote [.var 0] (.app (mapBang k f) (.var 0)))

/-- `mapBang k f` has type `!^k A ⊸ !^k B` whenever `f : A ⊸ B` is closed. -/
theorem mapBang_hasType {f : SLLTerm} {A B : SLLTy} (hf : HasType [] f (.lolli A B)) :
    ∀ k : Nat, HasType [] (mapBang k f) (.lolli (iterBang k A) (iterBang k B))
  | 0 => hf
  | k + 1 => by
      refine .lolliI (.softProm (As := [iterBang k A]) ?_ ?_)
      · exact .cons (.cons (.left (.bang (iterBang k A))) .nil) (.var (.head trivial)) (.nil trivial)
      · exact hasType_closed_app (mapBang_hasType hf k) (.var (.head trivial))

private theorem mapBang_eval {f : SLLTerm} {A B : SLLTy} (hf : HasType [] f (.lolli A B))
    {P Q : List (Option Bool) → SLLTerm → Prop} (hbQ : BackClosed Q)
    (hstep : ∀ tags v, P tags v → Q tags (.app f v)) :
    ∀ (k : Nat) (tags : List (Option Bool)) (t : SLLTerm),
      EvalBangW k P tags t → EvalBangW k Q tags (.app (mapBang k f) t)
  | 0, tags, t, ht => hstep tags t ht
  | k + 1, tags, t, ht => by
      have hm := mapBang_hasType hf k
      have hocc : occCount 0 (.promote [.var 0] (.app (mapBang k f) (.var 0))) ≤ 1 := by
        simp [occCount, occCountList]
      have hred : ReducesTo (.app (mapBang (k + 1) f) t) (.promote [t] (.app (mapBang k f) (.var 0))) := by
        have hsub : subst1 t (.promote [.var 0] (.app (mapBang k f) (.var 0))) =
            .promote [t] (.app (mapBang k f) (.var 0)) := rfl
        exact hsub ▸ .single (.betaLam hocc)
      refine evalBangW_back hbQ tags _ _ hred ?_
      have hbody_t : HasType [some (iterBang k A)] (.app (mapBang k f) (.var 0)) (iterBang k B) :=
        hasType_closed_app hm (.var (.head trivial))
      refine evalBangW_promote1 (hasType_occCount_and_closed.1 hbody_t).2
        (hasType_occCount_le_one hbody_t 0) ht ?_
      intro tags' v hv
      have hsub1 : subst1 v (.app (mapBang k f) (.var 0)) = .app (mapBang k f) v := by
        simp [subst1, subst, hasType_closed_subst hm]
      rw [hsub1]
      exact mapBang_eval hf hbQ hstep k tags' v hv

/-- Closed binary functorial lift `mapBang2 k f : !^k A ⊸ !^k B ⊸ !^k C`. -/
def mapBang2 : Nat → SLLTerm → SLLTerm
  | 0, f => f
  | k + 1, f =>
      .lam (.lam (.promote [.var 1, .var 0] (.app (.app (mapBang2 k f) (.var 0)) (.var 1))))

/-- `mapBang2 k f` has type `!^k A ⊸ !^k B ⊸ !^k C` whenever `f : A ⊸ B ⊸ C` is closed. -/
theorem mapBang2_hasType {f : SLLTerm} {A B C : SLLTy} (hf : HasType [] f (.lolli A (.lolli B C))) :
    ∀ k : Nat, HasType [] (mapBang2 k f) (.lolli (iterBang k A) (.lolli (iterBang k B) (iterBang k C)))
  | 0 => hf
  | k + 1 => by
      refine .lolliI (.lolliI (.softProm (As := [iterBang k A, iterBang k B]) ?_ ?_))
      · refine .cons (.cons (.right (.bang (iterBang k B))) (.cons (.left (.bang (iterBang k A))) .nil))
          (.var (.tail (.head trivial))) ?_
        exact .cons (.cons (.left (.bang (iterBang k B))) (.cons .none .nil))
          (.var (.head trivial)) (.nil trivial)
      · exact hasType_closed_app2 (mapBang2_hasType hf k)
          (.cons (.left (iterBang k A)) (.cons (.right (iterBang k B)) .nil))
          (.var (.head trivial)) (.var (.tail (.head trivial)))

private theorem mapBang2_eval {f : SLLTerm} {A B C : SLLTy} (hf : HasType [] f (.lolli A (.lolli B C)))
    {P₁ P₂ Q : List (Option Bool) → SLLTerm → Prop} (hs₁ : ShiftInv P₁) (hbQ : BackClosed Q)
    (hstep : ∀ tags v₁ v₂, P₁ tags v₁ → P₂ tags v₂ → Q tags (.app (.app f v₁) v₂)) :
    ∀ (k : Nat) (tags : List (Option Bool)) (a b : SLLTerm),
      EvalBangW k P₁ tags a → EvalBangW k P₂ tags b →
      EvalBangW k Q tags (.app (.app (mapBang2 k f) a) b)
  | 0, tags, a, b, ha, hb => hstep tags a b ha hb
  | k + 1, tags, a, b, ha, hb => by
      have hm := mapBang2_hasType hf k
      have hbody_t : HasType [some (iterBang k A), some (iterBang k B)]
          (.app (.app (mapBang2 k f) (.var 0)) (.var 1)) (iterBang k C) :=
        hasType_closed_app2 hm
          (.cons (.left (iterBang k A)) (.cons (.right (iterBang k B)) .nil))
          (.var (.head trivial)) (.var (.tail (.head trivial)))
      have hred1 : ReducesTo (.app (mapBang2 (k + 1) f) a)
          (.lam (.promote [rename (· + 1) a, .var 0] (.app (.app (mapBang2 k f) (.var 0)) (.var 1)))) := by
        have hocc : occCount 0 (.lam (.promote [.var 1, .var 0]
            (.app (.app (mapBang2 k f) (.var 0)) (.var 1)))) ≤ 1 := by
          simp [occCount, occCountList]
        exact .single (by simpa [mapBang2, subst1, subst, substList, liftSubst] using SLLStep.betaLam hocc)
      have hred2 : ReducesTo (.app (.app (mapBang2 (k + 1) f) a) b)
          (.promote [a, b] (.app (.app (mapBang2 k f) (.var 0)) (.var 1))) := by
        refine (hred1.appL).trans ?_
        have hocc : occCount 0 (.promote [rename (· + 1) a, .var 0]
            (.app (.app (mapBang2 k f) (.var 0)) (.var 1))) ≤ 1 := by
          simp [occCount, occCountList, occCount_rename_add_zero 1 a 0 (by omega)]
        have hsub : subst1 b (.promote [rename (· + 1) a, .var 0]
            (.app (.app (mapBang2 k f) (.var 0)) (.var 1))) =
            .promote [a, b] (.app (.app (mapBang2 k f) (.var 0)) (.var 1)) := by
          have ha_eq : subst (fun x => match x with | 0 => b | n + 1 => .var n) (rename (· + 1) a) = a := by
            rw [subst_rename_all.1]; exact subst_id_all.1 a
          change SLLTerm.promote [subst (fun x => match x with | 0 => b | n + 1 => .var n) (rename (· + 1) a), b] _ = _
          rw [ha_eq]
        exact hsub ▸ .single (.betaLam hocc)
      refine evalBangW_back hbQ tags _ _ hred2 ?_
      refine evalBangW_promote2 hs₁ (hasType_occCount_and_closed.1 hbody_t).2
        (hasType_occCount_le_one hbody_t 0) (hasType_occCount_le_one hbody_t 1) ha hb ?_
      intro tags' v₁ v₂ hv₁ hv₂
      have hsub2 : subst2 v₁ v₂ (.app (.app (mapBang2 k f) (.var 0)) (.var 1)) =
          .app (.app (mapBang2 k f) v₁) v₂ := by
        simp [subst2, subst, hasType_closed_subst hm]
      rw [hsub2]
      exact mapBang2_eval hf hs₁ hbQ hstep k tags' v₁ v₂ hv₁ hv₂

/-! ### 2.3 Finite Additive Types (`FinSLL`, `BoolSLL`, `SymSLL`) -/

/-- Finite additive enumeration type `FinSLL n` (`1 ⊕ ... ⊕ 1`, with `FinSLL 0 = FinSLL 1 = 1`). -/
def FinSLL : Nat → SLLTy
  | 0 => .one
  | 1 => .one
  | n + 2 => .oplus .one (FinSLL (n + 1))

/-- Linear Boolean type `BoolSLL := FinSLL 2 = 1 ⊕ 1`. -/
abbrev BoolSLL : SLLTy := FinSLL 2

/-- Linear 3-symbol tape alphabet `SymSLL := FinSLL 3 = 1 ⊕ (1 ⊕ 1)`. -/
abbrev SymSLL : SLLTy := FinSLL 3

/-- Canonical closed value `finValSLL n i : FinSLL n` for `i < max 1 n`. -/
def finValSLL : Nat → Nat → SLLTerm
  | 0, _ => .unitVal
  | 1, _ => .unitVal
  | _ + 2, 0 => .inl .unitVal
  | n + 2, i + 1 => .inr (finValSLL (n + 1) i)

/-- `finValSLL n i` is closed and well-typed of type `FinSLL n`. -/
theorem finValSLL_hasType : ∀ (n i : Nat), HasType [] (finValSLL n i) (FinSLL n)
  | 0, _ => .unitI trivial
  | 1, _ => .unitI trivial
  | _ + 2, 0 => .oplusIL (.unitI trivial)
  | n + 2, i + 1 => .oplusIR (finValSLL_hasType (n + 1) i)

/-- Closed linear eliminator `finCaseClosed n br : FinSLL n ⊸ C` dispatching on `FinSLL n`
with closed branches `br 0, ..., br (max 1 n - 1) : C`. -/
def finCaseClosed : Nat → (Nat → SLLTerm) → SLLTerm
  | 0, br => .lam (.letUnit (.var 0) (br 0))
  | 1, br => .lam (.letUnit (.var 0) (br 0))
  | n + 2, br =>
      .lam (.caseSum [] (.var 0) (.letUnit (.var 0) (br 0))
        (.app (finCaseClosed (n + 1) (fun j => br (j + 1))) (.var 0)))

/-- `finCaseClosed n br` has type `FinSLL n ⊸ C` whenever every branch `br i` (`i < max 1 n`)
is closed of type `C`. -/
theorem finCaseClosed_hasType :
    ∀ (n : Nat) (C : SLLTy) (br : Nat → SLLTerm),
      (∀ i < max 1 n, HasType [] (br i) C) →
      HasType [] (finCaseClosed n br) (.lolli (FinSLL n) C)
  | 0, C, br, hbr =>
      .lolliI (.unitE (.cons (.left .one) .nil) (.var (.head trivial))
        (hasType_closed_weaken (hbr 0 (by omega)) trivial))
  | 1, C, br, hbr =>
      .lolliI (.unitE (.cons (.left .one) .nil) (.var (.head trivial))
        (hasType_closed_weaken (hbr 0 (by omega)) trivial))
  | n + 2, C, br, hbr => by
      refine .lolliI (.oplusE (As := []) (.cons (.left (FinSLL (n + 2))) .nil)
        (.var (.head trivial)) (.nil trivial) ?_ ?_)
      · exact .unitE (.cons (.left .one) .nil) (.var (.head trivial))
          (hasType_closed_weaken (hbr 0 (by omega)) trivial)
      · exact hasType_closed_app (finCaseClosed_hasType (n + 1) C (fun j => br (j + 1))
          (fun j hj => hbr (j + 1) (by omega))) (.var (.head trivial))

/-- `finCaseClosed n T branches (finValSLL n i)` reduces to `branches i` for every `i < max 1 n`. -/
theorem finCaseClosed_red :
    ∀ (n i : Nat) (C : SLLTy) (br : Nat → SLLTerm),
      i < max 1 n →
      (∀ j < max 1 n, HasType [] (br j) C) →
      ReducesTo (.app (finCaseClosed n br) (finValSLL n i)) (br i)
  | 0, i, C, br, hi, hbr => by
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 := hbr 0 (by omega)
      have hocc : occCount 0 (.letUnit (.var 0) (br 0)) ≤ 1 := by
        simp [occCount, (hasType_occCount_and_closed.1 h0).1 0, ctxSlotWeight]
      have hs : subst1 .unitVal (.letUnit (.var 0) (br 0)) = .letUnit .unitVal (br 0) := by
        simp [subst1, subst, hasType_closed_subst h0]
      exact (ReducesTo.single (hs ▸ SLLStep.betaLam hocc)).trans (.single .betaUnit)
  | 1, i, C, br, hi, hbr => by
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 := hbr 0 (by omega)
      have hocc : occCount 0 (.letUnit (.var 0) (br 0)) ≤ 1 := by
        simp [occCount, (hasType_occCount_and_closed.1 h0).1 0, ctxSlotWeight]
      have hs : subst1 .unitVal (.letUnit (.var 0) (br 0)) = .letUnit .unitVal (br 0) := by
        simp [subst1, subst, hasType_closed_subst h0]
      exact (ReducesTo.single (hs ▸ SLLStep.betaLam hocc)).trans (.single .betaUnit)
  | n + 2, 0, C, br, _, hbr => by
      have h0 := hbr 0 (by omega)
      have hbody := hasType_occCount_and_closed.1
        (show HasType [some .one] (.letUnit (.var 0) (br 0)) C from
          .unitE (.cons (.left .one) .nil) (.var (.head trivial))
            (hasType_closed_weaken h0 trivial))
      have hocc : occCount 0 (.caseSum [] (.var 0) (.letUnit (.var 0) (br 0))
          (.app (finCaseClosed (n + 1) (fun j => br (j + 1))) (.var 0))) ≤ 1 := by
        simp [occCount, occCountList]
      have hs : subst1 (.inl .unitVal) (.caseSum [] (.var 0) (.letUnit (.var 0) (br 0))
          (.app (finCaseClosed (n + 1) (fun j => br (j + 1))) (.var 0))) =
          .caseSum [] (.inl .unitVal) (.letUnit (.var 0) (br 0))
            (.app (finCaseClosed (n + 1) (fun j => br (j + 1))) (.var 0)) := rfl
      refine (ReducesTo.single (hs ▸ SLLStep.betaLam hocc)).trans ?_
      have hocc0_b : occCount 0 (.letUnit (.var 0) (br 0)) ≤ 1 := by
        simp [occCount, (hasType_occCount_and_closed.1 h0).1 0, ctxSlotWeight]
      refine (ReducesTo.single (.betaInl hocc0_b (fun _ h => by cases h) hbody.2)).trans ?_
      have hsub : substCase .unitVal [] (.letUnit (.var 0) (br 0)) = .letUnit .unitVal (br 0) := by
        simp [substCase, subst, caseSubstMap, hasType_closed_subst h0]
      rw [hsub]; exact .single .betaUnit
  | n + 2, i + 1, C, br, hi, hbr => by
      have hfc := finCaseClosed_hasType (n + 1) C (fun j => br (j + 1))
        (fun j hj => hbr (j + 1) (by omega))
      have hbr2_t : HasType [some (FinSLL (n + 1))]
          (.app (finCaseClosed (n + 1) (fun j => br (j + 1))) (.var 0)) C :=
        hasType_closed_app hfc (.var (.head (show AllNone [] from trivial)))
      have hbr2 := hasType_occCount_and_closed.1 hbr2_t
      have hocc : occCount 0 (.caseSum [] (.var 0) (.letUnit (.var 0) (br 0))
          (.app (finCaseClosed (n + 1) (fun j => br (j + 1))) (.var 0))) ≤ 1 := by
        simp [occCount, occCountList]
      have hs : subst1 (.inr (finValSLL (n + 1) i)) (.caseSum [] (.var 0) (.letUnit (.var 0) (br 0))
          (.app (finCaseClosed (n + 1) (fun j => br (j + 1))) (.var 0))) =
          .caseSum [] (.inr (finValSLL (n + 1) i)) (.letUnit (.var 0) (br 0))
            (.app (finCaseClosed (n + 1) (fun j => br (j + 1))) (.var 0)) := rfl
      refine (ReducesTo.single (hs ▸ SLLStep.betaLam hocc)).trans ?_
      refine (ReducesTo.single (.betaInr (hasType_occCount_le_one hbr2_t 0)
        (fun _ h => by cases h) hbr2.2)).trans ?_
      have hsub : substCase (finValSLL (n + 1) i) []
          (.app (finCaseClosed (n + 1) (fun j => br (j + 1))) (.var 0)) =
          .app (finCaseClosed (n + 1) (fun j => br (j + 1))) (finValSLL (n + 1) i) := by
        simp [substCase, subst, caseSubstMap, hasType_closed_subst hfc]
      rw [hsub]
      exact finCaseClosed_red (n + 1) i C (fun j => br (j + 1)) (by omega)
        (fun j hj => hbr (j + 1) (by omega))

/-- Closed linear discard combinator `discardFin n : FinSLL n ⊸ (A ⊸ A)`. -/
def discardFin (n : Nat) : SLLTerm := finCaseClosed n (fun _ => idSLL)

/-- `discardFin n` has type `FinSLL n ⊸ (A ⊸ A)`. -/
theorem discardFin_hasType (n : Nat) (A : SLLTy) :
    HasType [] (discardFin n) (.lolli (FinSLL n) (.lolli A A)) :=
  finCaseClosed_hasType n (.lolli A A) (fun _ => idSLL) (fun _ _ => idSLL_hasType A)

/-- `discardFin n (finValSLL n i) x` reduces to `x` for every `i < max 1 n`. -/
theorem discardFin_red (n i : Nat) (hi : i < max 1 n) (x : SLLTerm) :
    ReducesTo (.app (.app (discardFin n) (finValSLL n i)) x) x :=
  ((finCaseClosed_red n i (.lolli .one .one) (fun _ => idSLL) hi
    (fun _ _ => idSLL_hasType .one)).appL).trans (idSLL_red x)

/-- Encode a Boolean into `BoolSLL = FinSLL 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolValSLL (b : Bool) : SLLTerm := finValSLL 2 (if b then 1 else 0)

/-- Encode a `BinaryMachine.Symbol` into `Nat` (`none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`). -/
def symToNat : BinaryMachine.Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

/-- Encode a `BinaryMachine.Symbol` into `SymSLL = FinSLL 3`. -/
def symValSLL (s : BinaryMachine.Symbol) : SLLTerm := finValSLL 3 (symToNat s)

private theorem symToNat_lt (s : BinaryMachine.Symbol) : symToNat s < 3 := by
  cases s with | none => decide | some b => cases b <;> decide

/-! ### 2.4 Polynomial-Time Church Iterators (`NatSLL`, `polyClockSLL`) -/

/-- Modal Church numeral type `NatSLL d := ∀α, !^d (α ⊸ α) ⊸ (α ⊸ α)`. -/
def NatSLL (d : Nat) : SLLTy :=
  .forallTy (.lolli (iterBang d (.lolli (.tvar 0) (.tvar 0))) (.lolli (.tvar 0) (.tvar 0)))

/-- Tag-preserving de Bruijn renaming `ρ : Nat → Nat` from `tags` to `tags'`. -/
def TagRen (tags tags' : List (Option Bool)) (ρ : Nat → Nat) : Prop :=
  ∀ i : Nat, (tags'[ρ i]?).join = (tags[i]?).join

/-- Invariance of a tag-indexed term predicate under all tag-preserving renamings. -/
def TagRenInv (P : List (Option Bool) → SLLTerm → Prop) : Prop :=
  ∀ (tags tags' : List (Option Bool)) (ρ : Nat → Nat) (t : SLLTerm),
    TagRen tags tags' ρ → P tags t → P tags' (rename ρ t)

private theorem tagRen_shift (tags ext : List (Option Bool)) :
    TagRen tags (ext ++ tags) (· + ext.length) := by
  intro i
  rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]

private theorem tagRen_lift (r : Nat) (b : Option Bool) {tags tags' : List (Option Bool)}
    {ρ : Nat → Nat} (hρ : TagRen tags tags' ρ) :
    TagRen (List.replicate r b ++ tags) (List.replicate r b ++ tags') (liftRen r ρ) := by
  intro i; simp only [liftRen]
  by_cases hi : i < r
  · simp only [hi, ↓reduceIte]
    rw [List.getElem?_append_left (by simp [hi]), List.getElem?_append_left (by simp [hi])]
  · simp only [hi, ↓reduceIte]
    rw [List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_add_right r _),
      List.getElem?_append_right (by rw [List.length_replicate]; omega),
      List.length_replicate, Nat.add_sub_cancel_left]
    exact hρ (i - r)

private theorem TagWrap.rename {Q : List (Option Bool) → SLLTerm → Prop} (hQ : TagRenInv Q)
    {tags tags' : List (Option Bool)} {ρ : Nat → Nat} {t : SLLTerm}
    (hρ : TagRen tags tags' ρ) (h : TagWrap tags t Q) :
    TagWrap tags' (rename ρ t) Q := by
  induction h generalizing tags' ρ with
  | base hq => exact .base (hQ _ _ ρ _ hρ hq)
  | step hr _ ih => exact .step (hr.rename ρ) (ih hQ hρ)
  | @letBangVar tags₀ r i u _ _ ih =>
      simp only [PNP.SoftLinearLogic.rename]
      apply TagWrap.letBangVar
      rw [hρ i]
      exact ih hQ (tagRen_lift r _ hρ)

private theorem tagRenInv_to_shiftInv {P : List (Option Bool) → SLLTerm → Prop}
    (h : TagRenInv P) : ShiftInv P :=
  fun tags ext t ht => h tags (ext ++ tags) (· + ext.length) t (tagRen_shift tags ext) ht

private theorem tagWrap_tagRenInv {Q : List (Option Bool) → SLLTerm → Prop} (hQ : TagRenInv Q) :
    TagRenInv (fun tags t => TagWrap tags t Q) :=
  fun _ _ _ _ hρ h => h.rename hQ hρ

/-- Semantic specification for a Church numeral `t : NatSLL d` representing `n : Nat`
under `TagWrap` and `EvalBangW`: given any shift-invariant step predicate `P` and
renaming-invariant step-indexed invariant `Inv`, if `g` satisfies `EvalBangW d P tags g`,
`x` satisfies `TagWrap tags x (Inv 0)`, and every `f` satisfying `P` advances
`TagWrap _ _ (Inv i)` to `TagWrap _ (.app f _) (Inv (i + 1))`, then
`TagWrap tags (.app (.app (.tApp t) g) x) (Inv n)`. -/
def RepresentsNat (d n : Nat) (t : SLLTerm) : Prop :=
  ∀ (P : List (Option Bool) → SLLTerm → Prop)
    (Inv : Nat → List (Option Bool) → SLLTerm → Prop)
    (tags : List (Option Bool)) (g x : SLLTerm),
    ShiftInv P → (∀ i, TagRenInv (Inv i)) →
    EvalBangW d P tags g →
    (∀ i tags' f y, P tags' f → TagWrap tags' y (Inv i) →
      TagWrap tags' (.app f y) (Inv (i + 1))) →
    TagWrap tags x (Inv 0) →
    TagWrap tags (.app (.app (.tApp t) g) x) (Inv n)

private theorem representsNat_back {d n : Nat} {t₁ t₂ : SLLTerm}
    (hr : ReducesTo t₁ t₂) (h : RepresentsNat d n t₂) : RepresentsNat d n t₁ :=
  fun P Inv tags g x hsP hsI hg hstep hx =>
    .step ((hr.tApp.appL).appL) (h P Inv tags g x hsP hsI hg hstep hx)

private theorem foldr_app_tagWrap {P : List (Option Bool) → SLLTerm → Prop}
    {Inv : Nat → List (Option Bool) → SLLTerm → Prop}
    (hstep : ∀ i tags' f y, P tags' f → TagWrap tags' y (Inv i) →
      TagWrap tags' (.app f y) (Inv (i + 1))) :
    ∀ (fs : List SLLTerm) (tags : List (Option Bool)) (x : SLLTerm) (k : Nat),
      (∀ f ∈ fs, P tags f) → TagWrap tags x (Inv k) →
      TagWrap tags (fs.foldr .app x) (Inv (k + fs.length))
  | [], _, _, _, _, hx => hx
  | f :: rest, tags, x, k, hfs, hx => by
      have ih := foldr_app_tagWrap hstep rest tags x k (fun g hg => hfs g (List.mem_cons_of_mem f hg)) hx
      have h1 := hstep (k + rest.length) tags f (rest.foldr .app x) (hfs f List.mem_cons_self) ih
      simpa [List.length_cons, Nat.add_assoc] using h1

/-- Build `var 0 (var 1 (... (var (n - 1) (var n))))` inside `natConstSLL n`. -/
def buildNatChain (n : Nat) : Nat → SLLTerm
  | 0 => .var n
  | k + 1 => .app (.var (n - (k + 1))) (buildNatChain n k)

/-- Constant Church numeral `natConstSLL n : NatSLL 1` iterating `n` times. -/
def natConstSLL (n : Nat) : SLLTerm :=
  .tLam (.lam (.lam (.letBang n (.var 1) (buildNatChain n n))))

private theorem buildNatChain_hasType (n : Nat) :
    ∀ k ≤ n, HasType
      (List.replicate (n - k) none ++ List.replicate k (some (.lolli (.tvar 0) (.tvar 0))) ++
        [some (.tvar 0), none])
      (buildNatChain n k) (.tvar 0)
  | 0, _ => by
      simp only [buildNatChain, Nat.sub_zero, List.replicate_zero, List.append_nil]
      refine .var ?_
      simpa [List.length_replicate] using isSingletonCtx_append_right_fpe (allNone_replicate_fpe n)
        (.head (show AllNone [none] from trivial) :
          IsSingletonCtx [some (.tvar 0), none] 0 (.tvar 0))
  | k + 1, hk => by
      let T := SLLTy.lolli (.tvar 0) (.tvar 0)
      let P3 := List.replicate k (some T) ++ [some (.tvar 0), none]
      have ih := buildNatChain_hasType n k (by omega)
      have hsplit : CtxSplit
          (List.replicate (n - (k + 1)) none ++ (some T :: List.replicate P3.length none))
          (List.replicate (n - (k + 1)) none ++ (none :: P3))
          (List.replicate (n - (k + 1)) none ++ (some T :: P3)) := by
        refine ctxSplit_append_fpe ?_ (.cons (.left T) (ctxSplit_none_left_fpe P3))
        have h := ctxSplit_none_left_fpe (List.replicate (n - (k + 1)) none)
        rwa [List.length_replicate] at h
      have hvar : HasType
          (List.replicate (n - (k + 1)) none ++ (some T :: List.replicate P3.length none))
          (.var (n - (k + 1))) T := by
        refine .var ?_
        simpa [List.length_replicate] using isSingletonCtx_append_right_fpe (allNone_replicate_fpe (n - (k + 1)))
          (.head (allNone_replicate_fpe P3.length) :
            IsSingletonCtx (some T :: List.replicate P3.length none) 0 T)
      have hih_eq : List.replicate (n - (k + 1)) none ++ (none :: P3) =
          List.replicate (n - k) none ++ List.replicate k (some T) ++ [some (.tvar 0), none] := by
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, List.replicate_succ']
        simp [P3, List.append_assoc]
      have htot_eq : List.replicate (n - (k + 1)) none ++ (some T :: P3) =
          List.replicate (n - (k + 1)) none ++ List.replicate (k + 1) (some T) ++ [some (.tvar 0), none] := by
        simp [P3, List.replicate_succ, List.append_assoc]
      rw [← htot_eq]
      exact .lolliE hsplit hvar (hih_eq ▸ ih)

/-- `natConstSLL n` is closed and well-typed of type `NatSLL 1`. -/
theorem natConstSLL_hasType (n : Nat) : HasType [] (natConstSLL n) (NatSLL 1) := by
  let T := SLLTy.lolli (.tvar 0) (.tvar 0)
  refine .forallI (.lolliI (.lolliI ?_))
  refine .multiplex n (.cons (.right (.tvar 0)) (.cons (.left (.bang T)) .nil))
    (.var (.tail (.head trivial))) ?_
  have h := buildNatChain_hasType n n (Nat.le_refl n)
  simpa [Nat.sub_self, List.append_assoc] using h

private theorem substPrefix_buildNatChain (n : Nat) (fs : List SLLTerm) (x : SLLTerm)
    (hlen : fs.length = n) :
    ∀ k ≤ n,
      substPrefix fs (subst (fun idx => if idx == n then rename (· + n) x else .var idx)
        (buildNatChain n k)) = (fs.drop (n - k)).foldr .app x
  | 0, _ => by
      simp only [buildNatChain, subst, beq_self_eq_true, ↓reduceIte, Nat.sub_zero,
        ← hlen, List.drop_length, List.foldr_nil]
      exact substPrefix_rename_shift fs x
  | k + 1, hk => by
      have hlt : n - (k + 1) < fs.length := by omega
      have hne : (n - (k + 1) == n) = false := beq_false_of_ne (by omega)
      have hfst : substPrefix fs (.var (n - (k + 1))) = fs[n - (k + 1)]'hlt := by
        simp [substPrefix, subst, hlt]
      have ih := substPrefix_buildNatChain n fs x hlen k (by omega)
      simp only [buildNatChain, subst, hne, Bool.false_eq_true, ↓reduceIte]
      change SLLTerm.app (substPrefix fs (.var (n - (k + 1))))
        (substPrefix fs (subst (fun idx => if (idx == n) = true then rename (· + n) x else .var idx)
          (buildNatChain n k))) = _
      rw [hfst, ih]
      have hdrop : fs.drop (n - (k + 1)) = fs[n - (k + 1)]'hlt :: fs.drop (n - k) := by
        rw [List.drop_eq_getElem_cons hlt]
        have heq : n - (k + 1) + 1 = n - k := by omega
        rw [heq]
      rw [hdrop, List.foldr_cons]

private theorem natConstSLL_represents (n : Nat) : RepresentsNat 1 n (natConstSLL n) := by
  intro P Inv tags g x _ hsI hg hstep hx
  have ht_chain := buildNatChain_hasType n n (Nat.le_refl n)
  simp only [Nat.sub_self, List.replicate_zero, List.nil_append] at ht_chain
  have hocc_g : occCount 0 (.lam (.letBang n (.var 1) (buildNatChain n n))) ≤ 1 := by
    have ht_body : HasType [some (.bang (.lolli (.tvar 0) (.tvar 0)))]
        (.lam (.letBang n (.var 1) (buildNatChain n n))) (.lolli (.tvar 0) (.tvar 0)) :=
      .lolliI (.multiplex n (.cons (.right (.tvar 0)) (.cons (.left _) .nil))
        (.var (.tail (.head trivial))) (by simpa [List.append_assoc] using ht_chain))
    exact hasType_occCount_le_one ht_body 0
  have hocc_x : occCount 0 (.letBang n (rename (· + 1) g) (buildNatChain n n)) ≤ 1 := by
    simp only [occCount, occCount_rename_add_zero 1 g 0 (by omega), Nat.zero_add]
    exact hasType_occCount_le_one ht_chain n
  have hc_chain : closedAt (n + 1) (buildNatChain n n) = true := by
    clear * -
    have aux : ∀ k ≤ n, closedAt (n + 1) (buildNatChain n k) = true := by
      intro k hk; induction k with
      | zero => simp [buildNatChain, closedAt]
      | succ j ih => simp [buildNatChain, closedAt, show n - (j + 1) < n + 1 by omega, ih (by omega)]
    exact aux n (Nat.le_refl n)
  have hred1 : ReducesTo (.app (.app (.tApp (natConstSLL n)) g) x)
      (.letBang n g (subst (liftSubst n (fun idx => match idx with | 0 => x | k + 1 => .var k))
        (buildNatChain n n))) := by
    refine ((ReducesTo.single .betaTy).appL.appL).trans ?_
    have hs1 : subst1 g (.lam (.letBang n (.var 1) (buildNatChain n n))) =
        .lam (.letBang n (rename (· + 1) g) (buildNatChain n n)) := by
      have hst : subst (liftSubst n (liftSubst 1 (fun x => match x with | 0 => g | k + 1 => .var k)))
          (buildNatChain n n) = buildNatChain n n :=
        (subst_congr_below.1 _ (n + 1) _ .var hc_chain fun idx hidx => by
          by_cases h1 : idx < n
          · simp [liftSubst, h1]
          · have h2 : idx - n = 0 := by omega
            simp only [liftSubst, h1, ↓reduceIte, h2, Nat.zero_lt_one, rename]
            exact congrArg SLLTerm.var (by omega)).trans (subst_id_all.1 _)
      change SLLTerm.lam (.letBang n (liftSubst 1 (fun x => match x with | 0 => g | k + 1 => .var k) 1)
        (subst (liftSubst n (liftSubst 1 (fun x => match x with | 0 => g | k + 1 => .var k))) (buildNatChain n n))) = _
      rw [hst]; simp [liftSubst]
    refine ((ReducesTo.single (hs1 ▸ SLLStep.betaLam hocc_g)).appL).trans ?_
    have hs2 : subst1 x (.letBang n (rename (· + 1) g) (buildNatChain n n)) =
        .letBang n g (subst (liftSubst n (fun idx => match idx with | 0 => x | k + 1 => .var k))
          (buildNatChain n n)) := by
      have hg_eq : subst (fun idx => match idx with | 0 => x | k + 1 => .var k) (rename (· + 1) g) = g := by
        rw [subst_rename_all.1]; exact subst_id_all.1 g
      change SLLTerm.letBang n (subst (fun idx => match idx with | 0 => x | k + 1 => .var k) (rename (· + 1) g)) _ = _
      rw [hg_eq]; rfl
    exact .single (hs2 ▸ SLLStep.betaLam hocc_x)
  apply TagWrap.step hred1
  have hsub_eq : subst (liftSubst n (fun idx => match idx with | 0 => x | k + 1 => .var k))
      (buildNatChain n n) =
      subst (fun idx => if idx == n then rename (· + n) x else .var idx) (buildNatChain n n) := by
    apply subst_congr_below.1 _ (n + 1) _ _ hc_chain
    intro idx hidx
    by_cases h1 : idx < n
    · simp [liftSubst, h1, beq_false_of_ne (show idx ≠ n by omega)]
    · have heq : idx = n := by omega
      subst heq; simp [liftSubst]
  rw [hsub_eq]
  have hocc_sub : ∀ i < n,
      occCount i (subst (fun idx => if idx == n then rename (· + n) x else .var idx)
        (buildNatChain n n)) ≤ 1 := by
    intro i hi
    refine Nat.le_trans (occCount_subst_le_opt.1 _ _ i (some i) fun idx => ?_) (hasType_occCount_le_one ht_chain i)
    by_cases heq : idx = n
    · subst idx; simp [occCount_rename_add_zero n x i hi]
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, occCount]
      by_cases hidx : idx = i
      · subst hidx; simp
      · simp [beq_false_of_ne hidx, beq_false_of_ne (fun h => hidx h.symm)]
  refine evalBangW_unbox hg n _ (Inv n) hocc_sub ?_
  intro ext fs hlen hfs
  have hren_sub : rename (liftRen n (· + ext.length))
      (subst (fun idx => if idx == n then rename (· + n) x else .var idx) (buildNatChain n n)) =
      subst (fun idx => if idx == n then rename (· + n) (rename (· + ext.length) x) else .var idx)
        (buildNatChain n n) := by
    rw [rename_subst_all.1]
    apply subst_congr_below.1 _ (n + 1) _ _ hc_chain; intro idx hidx
    by_cases heq : idx = n
    · subst idx
      simp only [beq_self_eq_true, ↓reduceIte, rename_comp_all.1]
      apply rename_congr.1; intro y
      simp only [Function.comp_apply, liftRen, show ¬ y + n < n by omega, ↓reduceIte]; omega
    · have hlt : idx < n := by omega
      simp [beq_false_of_ne heq, rename, liftRen, hlt]
  rw [hren_sub]
  have hf_eq := substPrefix_buildNatChain n fs (rename (· + ext.length) x) hlen n (Nat.le_refl n)
  simp only [Nat.sub_self, List.drop_zero] at hf_eq
  rw [hf_eq]
  have h0 := foldr_app_tagWrap hstep fs (ext ++ tags) (rename (· + ext.length) x) 0 hfs
    (hx.rename (hsI 0) (tagRen_shift tags ext))
  simpa [hlen] using h0

private theorem buildWordChain_closedAt (c₀ c₁ : Nat) :
    ∀ (w : SLLWord) (i₀ i₁ : Nat), i₀ + w.count false = c₀ → i₁ + w.count true = c₁ →
      closedAt (c₁ + c₀ + 1) (buildWordChain c₀ c₁ w i₀ i₁) = true
  | [], _, _, _, _ => by simp [buildWordChain, closedAt]
  | false :: bs, i₀, i₁, hc₀, hc₁ => by
      have hcf : (false :: bs).count false = bs.count false + 1 := by simp
      have hct : (false :: bs).count true = bs.count true := by simp
      simp only [buildWordChain, closedAt, show c₁ + i₀ < c₁ + c₀ + 1 by omega, decide_true,
        Bool.true_and]
      exact buildWordChain_closedAt c₀ c₁ bs (i₀ + 1) i₁ (by omega) (by omega)
  | true :: bs, i₀, i₁, hc₀, hc₁ => by
      have hcf : (true :: bs).count false = bs.count false := by simp
      have hct : (true :: bs).count true = bs.count true + 1 := by simp
      simp only [buildWordChain, closedAt, show i₁ < c₁ + c₀ + 1 by omega, decide_true,
        Bool.true_and]
      exact buildWordChain_closedAt c₀ c₁ bs i₀ (i₁ + 1) (by omega) (by omega)

/-- Build the linear application spine `f_{b_0} (... (f_{b_{n-1}} x))` drawing `false` steps from
`fs₀` and `true` steps from `fs₁`. -/
def buildWordApps : SLLWord → List SLLTerm → List SLLTerm → SLLTerm → SLLTerm
  | [], _, _, x => x
  | false :: bs, fs₀, fs₁, x =>
      match fs₀ with
      | f :: rest => .app f (buildWordApps bs rest fs₁ x)
      | [] => x
  | true :: bs, fs₀, fs₁, x =>
      match fs₁ with
      | f :: rest => .app f (buildWordApps bs fs₀ rest x)
      | [] => x

private theorem buildWordChain_subst_apps (c₀ c₁ : Nat) (fs₀ fs₁ : List SLLTerm) (x : SLLTerm)
    (h0 : fs₀.length = c₀) (h1 : fs₁.length = c₁) :
    ∀ (w : SLLWord) (i₀ i₁ : Nat), i₀ + w.count false = c₀ → i₁ + w.count true = c₁ →
      subst (fun idx =>
        if hlt1 : idx < c₁ then fs₁[idx]'(by omega)
        else if hlt0 : idx < c₁ + c₀ then fs₀[idx - c₁]'(by omega)
        else if idx == c₁ + c₀ then x else .var idx) (buildWordChain c₀ c₁ w i₀ i₁) =
      buildWordApps w (fs₀.drop i₀) (fs₁.drop i₁) x
  | [], _, _, _, _ => by
      simp [buildWordChain, subst, show ¬ c₁ + c₀ < c₁ by omega, buildWordApps]
  | false :: bs, i₀, i₁, hc₀, hc₁ => by
      have hcf : (false :: bs).count false = bs.count false + 1 := by simp
      have hct : (false :: bs).count true = bs.count true := by simp
      have hi₀ : i₀ < fs₀.length := by omega
      simp only [buildWordChain, subst, show ¬ c₁ + i₀ < c₁ by omega,
        show c₁ + i₀ < c₁ + c₀ by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [List.drop_eq_getElem_cons hi₀, buildWordApps]
      exact congrArg (SLLTerm.app (fs₀[i₀]'hi₀)) (buildWordChain_subst_apps c₀ c₁ fs₀ fs₁ x h0 h1 bs
        (i₀ + 1) i₁ (by omega) (by omega))
  | true :: bs, i₀, i₁, hc₀, hc₁ => by
      have hcf : (true :: bs).count false = bs.count false := by simp
      have hct : (true :: bs).count true = bs.count true + 1 := by simp
      have hi₁ : i₁ < fs₁.length := by omega
      simp only [buildWordChain, subst, show i₁ < c₁ by omega, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons hi₁, buildWordApps]
      exact congrArg (SLLTerm.app (fs₁[i₁]'hi₁)) (buildWordChain_subst_apps c₀ c₁ fs₀ fs₁ x h0 h1 bs
        i₀ (i₁ + 1) (by omega) (by omega))

/-- Evaluating `encodeWordSLL w` on `EvalBangW 1` branch functions produces `buildWordApps w`. -/
theorem encodeWordSLL_eval (w : SLLWord)
    {P₀ P₁ : List (Option Bool) → SLLTerm → Prop}
    (hs₀ : ShiftInv P₀)
    {tags : List (Option Bool)} {f₀ f₁ x : SLLTerm}
    {Q : List (Option Bool) → SLLTerm → Prop}
    (hf₀ : EvalBangW 1 P₀ tags f₀) (hf₁ : EvalBangW 1 P₁ tags f₁)
    (hcont : ∀ (ext : List (Option Bool)) (fs₀ fs₁ : List SLLTerm),
      fs₀.length = w.count false → fs₁.length = w.count true →
      (∀ f ∈ fs₀, P₀ (ext ++ tags) f) → (∀ f ∈ fs₁, P₁ (ext ++ tags) f) →
      TagWrap (ext ++ tags) (buildWordApps w fs₀ fs₁ (rename (· + ext.length) x)) Q) :
    TagWrap tags (.app (.app (.app (.tApp (encodeWordSLL w)) f₀) f₁) x) Q := by
  let c₀ := w.count false; let c₁ := w.count true
  have hc_bw := buildWordChain_closedAt c₀ c₁ w 0 0 (Nat.zero_add _) (Nat.zero_add _)
  have ht_w := encodeWordSLL_hasType w
  -- Extract typing of inner bodies for linear `occCount ≤ 1` proofs.
  cases ht_w with | forallI h1 => cases h1 with | lolliI h2 => cases h2 with | lolliI h3 => cases h3 with | lolliI h4 =>
  have hocc_f0 : occCount 0 (.lam (.lam (.letBang c₀ (.var 2) (.letBang c₁ (.var (c₀ + 1)) (buildWordChain c₀ c₁ w 0
    0))))) ≤ 1 :=
    hasType_occCount_le_one (.lolliI (.lolliI h4)) 0
  have hocc_f1 : occCount 0 (.lam (.letBang c₀ (rename (· + 2) f₀) (.letBang c₁ (.var (c₀ + 1)) (buildWordChain c₀ c₁ w
    0 0)))) ≤ 1 := by
    have h4o := hasType_occCount_le_one (.lolliI h4) 0
    simp only [occCount] at h4o ⊢
    rw [occCount_rename_add_zero 2 f₀ 1 (by omega)]
    have h12 : (1 == 2) = false := rfl
    simp only [h12, Bool.false_eq_true, ↓reduceIte] at h4o
    omega
  have hocc_x : occCount 0 (.letBang c₀ (rename (· + 1) f₀) (.letBang c₁ (rename (· + (c₀ + 1)) f₁) (buildWordChain c₀
    c₁ w 0 0))) ≤ 1 := by
    have h4o := hasType_occCount_le_one h4 0
    simp only [occCount, Nat.zero_add] at h4o ⊢
    rw [occCount_rename_add_zero 1 f₀ 0 (by omega), occCount_rename_add_zero (c₀ + 1) f₁ c₀ (by omega)]
    have h02 : (0 == 2) = false := rfl
    have hc01 : (w.count false == w.count false + 1) = false := beq_false_of_ne (by omega)
    simp only [h02, hc01, Bool.false_eq_true, ↓reduceIte] at h4o
    dsimp only [c₀, c₁] at h4o ⊢
    omega
  have hbw_st : ∀ (σ : Nat → SLLTerm), (∀ k < c₁ + c₀ + 1, σ k = .var k) →
      subst σ (buildWordChain c₀ c₁ w 0 0) = buildWordChain c₀ c₁ w 0 0 := fun σ hσ =>
    (subst_congr_below.1 _ (c₁ + c₀ + 1) σ .var hc_bw hσ).trans (subst_id_all.1 _)
  have hred : ReducesTo (.app (.app (.app (.tApp (encodeWordSLL w)) f₀) f₁) x)
      (.letBang c₀ f₀ (.letBang c₁ (rename (· + c₀) f₁)
        (subst (fun idx => if idx == c₁ + c₀ then rename (· + (c₁ + c₀)) x else .var idx)
          (buildWordChain c₀ c₁ w 0 0)))) := by
    refine (((ReducesTo.single .betaTy).appL).appL).appL.trans ?_
    have hs1 : subst1 f₀ (.lam (.lam (.letBang c₀ (.var 2) (.letBang c₁ (.var (c₀ + 1)) (buildWordChain c₀ c₁ w 0
      0))))) =
        .lam (.lam (.letBang c₀ (rename (· + 2) f₀) (.letBang c₁ (.var (c₀ + 1)) (buildWordChain c₀ c₁ w 0 0)))) := by
      have hf0_ren : rename (· + 1) (rename (· + 1) f₀) = rename (· + 2) f₀ := by
        rw [rename_comp_all.1]
      have hbw1 : subst (liftSubst c₁ (liftSubst c₀ (liftSubst 1 (liftSubst 1
          (fun x => match x with | 0 => f₀ | n + 1 => .var n))))) (buildWordChain c₀ c₁ w 0 0) =
          buildWordChain c₀ c₁ w 0 0 := hbw_st _ fun k hk => by
        simp only [liftSubst]
        by_cases h1 : k < c₁
        · simp [h1]
        · by_cases h2 : k - c₁ < c₀
          · simp only [h1, h2, ↓reduceIte, rename]; exact congrArg SLLTerm.var (by omega)
          · have h3 : k - c₁ - c₀ = 0 := by omega
            simp only [h1, h2, h3, Nat.zero_lt_one, ↓reduceIte, rename]; exact congrArg SLLTerm.var (by omega)
      have hsub_v1 : liftSubst c₀ (liftSubst 1 (liftSubst 1
          (fun x => match x with | 0 => f₀ | n + 1 => .var n))) (c₀ + 1) = .var (c₀ + 1) := by
        simp only [liftSubst, show ¬ c₀ + 1 < c₀ by omega, show c₀ + 1 - c₀ = 1 by omega,
          show ¬ (1 : Nat) < 1 by omega, Nat.sub_self, show (0 : Nat) < 1 by omega, ↓reduceIte, rename]
        exact congrArg SLLTerm.var (by omega)
      have hsub_v2 : liftSubst 1 (liftSubst 1
          (fun x => match x with | 0 => f₀ | n + 1 => .var n)) 2 = rename (· + 2) f₀ := by
        simp only [liftSubst, show ¬ (2 : Nat) < 1 by omega, show (2 : Nat) - 1 = 1 by omega,
          show ¬ (1 : Nat) < 1 by omega, Nat.sub_self, ↓reduceIte, hf0_ren]
      change SLLTerm.lam (.lam (.letBang c₀
        (liftSubst 1 (liftSubst 1 (fun x => match x with | 0 => f₀ | n + 1 => .var n)) 2)
        (.letBang c₁ (liftSubst c₀ (liftSubst 1 (liftSubst 1
          (fun x => match x with | 0 => f₀ | n + 1 => .var n))) (c₀ + 1))
          (subst (liftSubst c₁ (liftSubst c₀ (liftSubst 1 (liftSubst 1
            (fun x => match x with | 0 => f₀ | n + 1 => .var n))))) (buildWordChain c₀ c₁ w 0 0))))) = _
      rw [hsub_v2, hsub_v1, hbw1]
    refine (((ReducesTo.single (hs1 ▸ SLLStep.betaLam hocc_f0)).appL).appL).trans ?_
    have hs2 : subst1 f₁ (.lam (.letBang c₀ (rename (· + 2) f₀)
          (.letBang c₁ (.var (c₀ + 1)) (buildWordChain c₀ c₁ w 0 0)))) =
        .lam (.letBang c₀ (rename (· + 1) f₀)
          (.letBang c₁ (rename (· + (c₀ + 1)) f₁) (buildWordChain c₀ c₁ w 0 0))) := by
      have hf0_eq : subst (liftSubst 1 (fun x => match x with | 0 => f₁ | n + 1 => .var n))
          (rename (· + 2) f₀) = rename (· + 1) f₀ := by
        rw [subst_rename_all.1, rename_eq_subst.1]
        apply subst_congr.1; intro y
        have h2 : y + 2 - 1 = y + 1 := by omega
        simp only [Function.comp_apply, liftSubst, show ¬ y + 2 < 1 by omega, ↓reduceIte, h2, rename]
      have hf1_eq : liftSubst c₀ (liftSubst 1 (fun x => match x with | 0 => f₁ | n + 1 => .var n)) (c₀ + 1) =
          rename (· + (c₀ + 1)) f₁ := by
        simp only [liftSubst, show ¬ c₀ + 1 < c₀ by omega, show c₀ + 1 - c₀ = 1 by omega,
          show ¬ (1 : Nat) < 1 by omega, Nat.sub_self, ↓reduceIte, rename_comp_all.1]
        apply rename_congr.1; intro y; omega
      have hbw2 : subst (liftSubst c₁ (liftSubst c₀ (liftSubst 1
          (fun x => match x with | 0 => f₁ | n + 1 => .var n)))) (buildWordChain c₀ c₁ w 0 0) =
          buildWordChain c₀ c₁ w 0 0 := hbw_st _ fun k hk => by
        simp only [liftSubst]
        by_cases h1 : k < c₁
        · simp [h1]
        · by_cases h2 : k - c₁ < c₀
          · simp only [h1, h2, ↓reduceIte, rename]; exact congrArg SLLTerm.var (by omega)
          · have h3 : k - c₁ - c₀ = 0 := by omega
            simp only [h1, h2, h3, Nat.zero_lt_one, ↓reduceIte, rename]; exact congrArg SLLTerm.var (by omega)
      change SLLTerm.lam (.letBang c₀
        (subst (liftSubst 1 (fun x => match x with | 0 => f₁ | n + 1 => .var n)) (rename (· + 2) f₀))
        (.letBang c₁ (liftSubst c₀ (liftSubst 1 (fun x => match x with | 0 => f₁ | n + 1 => .var n)) (c₀ + 1))
          (subst (liftSubst c₁ (liftSubst c₀ (liftSubst 1 (fun x => match x with | 0 => f₁ | n + 1 => .var n))))
            (buildWordChain c₀ c₁ w 0 0)))) = _
      rw [hf0_eq, hf1_eq, hbw2]
    refine ((ReducesTo.single (hs2 ▸ SLLStep.betaLam hocc_f1)).appL).trans ?_
    have hs3 : subst1 x (.letBang c₀ (rename (· + 1) f₀)
          (.letBang c₁ (rename (· + (c₀ + 1)) f₁) (buildWordChain c₀ c₁ w 0 0))) =
        .letBang c₀ f₀ (.letBang c₁ (rename (· + c₀) f₁)
          (subst (fun idx => if idx == c₁ + c₀ then rename (· + (c₁ + c₀)) x else .var idx)
            (buildWordChain c₀ c₁ w 0 0))) := by
      have hf0_eq : subst (fun idx => match idx with | 0 => x | n + 1 => .var n) (rename (· + 1) f₀) = f₀ := by
        rw [subst_rename_all.1]; exact subst_id_all.1 f₀
      have hf1_eq : subst (liftSubst c₀ (fun idx => match idx with | 0 => x | n + 1 => .var n))
          (rename (· + (c₀ + 1)) f₁) = rename (· + c₀) f₁ := by
        rw [subst_rename_all.1, rename_eq_subst.1]
        apply subst_congr.1; intro y
        have hsub : y + (c₀ + 1) - c₀ = y + 1 := by omega
        simp only [Function.comp_apply, liftSubst, show ¬ y + (c₀ + 1) < c₀ by omega, ↓reduceIte, hsub, rename]
      have hbw3 : subst (liftSubst c₁ (liftSubst c₀ (fun idx => match idx with | 0 => x | n + 1 => .var n)))
          (buildWordChain c₀ c₁ w 0 0) =
          subst (fun idx => if idx == c₁ + c₀ then rename (· + (c₁ + c₀)) x else .var idx)
            (buildWordChain c₀ c₁ w 0 0) := by
        apply subst_congr_below.1 _ (c₁ + c₀ + 1) _ _ hc_bw; intro k hk
        simp only [liftSubst]
        by_cases h1 : k < c₁
        · simp [h1, beq_false_of_ne (show k ≠ c₁ + c₀ by omega)]
        · by_cases h2 : k - c₁ < c₀
          · simp only [h1, h2, ↓reduceIte, beq_false_of_ne (show k ≠ c₁ + c₀ by omega),
              Bool.false_eq_true, rename]; exact congrArg SLLTerm.var (by omega)
          · have hk_eq : k = c₁ + c₀ := by omega
            subst k
            simp only [h1, h2, ↓reduceIte, beq_self_eq_true, show c₁ + c₀ - c₁ - c₀ = 0 by omega,
              rename_comp_all.1]
            apply rename_congr.1; intro y; omega
      change SLLTerm.letBang c₀
        (subst (fun idx => match idx with | 0 => x | n + 1 => .var n) (rename (· + 1) f₀))
        (.letBang c₁ (subst (liftSubst c₀ (fun idx => match idx with | 0 => x | n + 1 => .var n))
          (rename (· + (c₀ + 1)) f₁))
          (subst (liftSubst c₁ (liftSubst c₀ (fun idx => match idx with | 0 => x | n + 1 => .var n)))
            (buildWordChain c₀ c₁ w 0 0))) = _
      rw [hf0_eq, hf1_eq, hbw3]
    exact .single (hs3 ▸ SLLStep.betaLam hocc_x)
  apply TagWrap.step hred
  cases h4 with | multiplex _ _ _ h5 => cases h5 with | multiplex _ _ _ h6 =>
  let bodyX := subst (fun idx => if idx == c₁ + c₀ then rename (· + (c₁ + c₀)) x else .var idx)
    (buildWordChain c₀ c₁ w 0 0)
  have hocc_bodyX : ∀ j < c₁ + c₀, occCount j bodyX ≤ 1 := by
    intro j hj
    refine Nat.le_trans (occCount_subst_le_opt.1 _ _ j (some j) fun idx => ?_) (hasType_occCount_le_one h6 j)
    by_cases heq : idx = c₁ + c₀
    · subst heq
      simp [beq_self_eq_true, occCount_rename_add_zero (c₁ + c₀) x j hj]
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, occCount]
      by_cases hji : idx = j
      · subst hji; simp
      · simp [beq_false_of_ne hji, beq_false_of_ne (fun he => hji he.symm)]
  have hocc_outer : ∀ i < c₀, occCount i (.letBang c₁ (rename (· + c₀) f₁) bodyX) ≤ 1 := by
    intro i hi
    simp only [occCount, occCount_rename_add_zero c₀ f₁ i hi, Nat.zero_add]
    exact hocc_bodyX (i + c₁) (by omega)
  refine evalBangW_unbox hf₀ c₀ _ Q hocc_outer ?_
  intro ext₀ fs₀ hlen₀ hfs₀
  simp only [rename, substPrefix, subst]
  have hf1_sub : subst (fun idx => if h : idx < fs₀.length then fs₀[idx]'h else .var (idx - fs₀.length))
      (rename (liftRen c₀ (· + ext₀.length)) (rename (· + c₀) f₁)) = rename (· + ext₀.length) f₁ := by
    rw [rename_comp_all.1, subst_rename_all.1, rename_eq_subst.1]
    apply subst_congr.1; intro y
    simp only [Function.comp_apply, liftRen, hlen₀, show ¬ y + c₀ < c₀ by omega, ↓reduceIte]
    have hnot : ¬ c₀ + (y + c₀ - c₀ + ext₀.length) < c₀ := by omega
    simp only [hnot, ↓reduceDIte]; exact congrArg SLLTerm.var (by omega)
  rw [hf1_sub]
  let body1 := subst (liftSubst c₁ (fun idx => if h : idx < fs₀.length then fs₀[idx]'h else .var (idx - fs₀.length)))
    (rename (liftRen c₁ (liftRen c₀ (· + ext₀.length))) bodyX)
  have hocc_inner : ∀ i < c₁, occCount i body1 ≤ 1 := by
    intro i hi
    dsimp only [body1]
    have h1 : occCount i (subst (liftSubst c₁ (fun idx => if h : idx < fs₀.length then fs₀[idx]'h
        else .var (idx - fs₀.length))) (rename (liftRen c₁ (liftRen c₀ (· + ext₀.length))) bodyX)) ≤
        occCount i (rename (liftRen c₁ (liftRen c₀ (· + ext₀.length))) bodyX) := by
      refine occCount_subst_le_opt.1 _ _ i (some i) fun idx => ?_
      simp only [liftSubst]
      by_cases hlt : idx < c₁
      · simp only [hlt, ↓reduceIte, occCount]
        by_cases heq : idx = i
        · subst heq; simp
        · simp [beq_false_of_ne heq, beq_false_of_ne (fun h => heq h.symm)]
      · simp only [hlt, ↓reduceIte, occCount_rename_add_zero c₁ _ i hi, Nat.zero_le]
    have h2 : occCount i (rename (liftRen c₁ (liftRen c₀ (· + ext₀.length))) bodyX) ≤ occCount i bodyX := by
      refine occCount_rename_le_opt bodyX _ i (some i) fun idx => ?_
      simp only [liftRen]
      by_cases hlt : idx < c₁
      · simp only [hlt, ↓reduceIte]
        by_cases heq : idx = i
        · subst heq; simp
        · simp [beq_false_of_ne heq, beq_false_of_ne (fun h => heq h.symm)]
      · by_cases hlt2 : idx - c₁ < c₀
        · simp [hlt, hlt2, beq_false_of_ne (show i ≠ c₁ + (idx - c₁) by omega)]
        · simp [hlt, hlt2, beq_false_of_ne (show i ≠ c₁ + (c₀ + (idx - c₁ - c₀ + ext₀.length)) by omega)]
    exact Nat.le_trans h1 (Nat.le_trans h2 (hocc_bodyX i (by omega)))
  refine hf₁ ext₀ c₁ body1 Q hocc_inner ?_
  intro ext₁ fs₁ hlen₁ hfs₁
  have hfinal : substPrefix fs₁ (rename (liftRen c₁ (· + ext₁.length)) body1) =
      buildWordApps w (fs₀.map (rename (· + ext₁.length))) fs₁
        (rename (· + (ext₁ ++ ext₀).length) x) := by
    have hsub := buildWordChain_subst_apps c₀ c₁ (fs₀.map (rename (· + ext₁.length))) fs₁
      (rename (· + (ext₁ ++ ext₀).length) x) (by simp [hlen₀]) hlen₁ w 0 0 (Nat.zero_add _) (Nat.zero_add _)
    simp only [List.drop_zero] at hsub
    rw [← hsub]
    dsimp only [body1, bodyX]
    simp only [substPrefix, rename_subst_all.1, subst_comp_all.1, subst_rename_all.1, hlen₁]
    apply subst_congr_below.1 _ (c₁ + c₀ + 1) _ _ hc_bw; intro idx hidx
    by_cases h1 : idx < c₁
    · simp only [h1, ↓reduceDIte, beq_false_of_ne (show idx ≠ c₁ + c₀ by omega), Bool.false_eq_true,
        ↓reduceIte, rename, liftRen, liftSubst, subst]
    · by_cases h2 : idx < c₁ + c₀
      · simp only [h1, h2, ↓reduceDIte, beq_false_of_ne (show idx ≠ c₁ + c₀ by omega), Bool.false_eq_true,
          ↓reduceIte, rename, liftRen, show idx - c₁ < c₀ by omega, liftSubst, subst,
          show ¬ c₁ + (idx - c₁) < c₁ by omega, show c₁ + (idx - c₁) - c₁ = idx - c₁ by omega,
          show idx - c₁ < fs₀.length by omega, rename_comp_all.1, subst_rename_all.1, List.getElem_map]
        rw [rename_eq_subst.1]
        apply subst_congr.1; intro y
        simp only [Function.comp_apply, liftRen, show ¬ y + c₁ < c₁ by omega, ↓reduceIte]
        have hnot : ¬ c₁ + (y + c₁ - c₁ + ext₁.length) < c₁ := by omega
        simp only [hnot, ↓reduceDIte, subst]; exact congrArg SLLTerm.var (by omega)
      · have heq : idx = c₁ + c₀ := by omega
        subst idx
        simp only [h1, h2, ↓reduceDIte, beq_self_eq_true, ↓reduceIte,
          rename_comp_all.1, subst_rename_all.1]
        rw [rename_eq_subst.1]
        apply subst_congr.1; intro y
        simp only [Function.comp_apply, liftRen, show ¬ y + (c₁ + c₀) < c₁ by omega,
          show ¬ y + (c₁ + c₀) - c₁ < c₀ by omega, ↓reduceIte, liftSubst, hlen₀]
        have h3 : ¬ c₁ + (c₀ + (y + (c₁ + c₀) - c₁ - c₀ + ext₀.length)) < c₁ := by omega
        have h4 : ¬ c₁ + (c₀ + (y + (c₁ + c₀) - c₁ - c₀ + ext₀.length)) - c₁ < c₀ := by omega
        simp only [h3, h4, ↓reduceIte, ↓reduceDIte, rename, liftRen, subst]
        have h5 : ¬ c₁ + (c₀ + (y + (c₁ + c₀) - c₁ - c₀ + ext₀.length)) - c₁ - c₀ + c₁ < c₁ := by omega
        have h6 : ¬ c₁ + (c₁ + (c₀ + (y + (c₁ + c₀) - c₁ - c₀ + ext₀.length)) - c₁ - c₀ + c₁ - c₁ + ext₁.length) < c₁ :=
          by omega
        simp only [h5, h6, ↓reduceIte, ↓reduceDIte, List.length_append]
        exact congrArg SLLTerm.var (by omega)
  rw [hfinal]
  have hfs₀' : ∀ f ∈ fs₀.map (rename (· + ext₁.length)), P₀ ((ext₁ ++ ext₀) ++ tags) f := by
    intro f hf; rcases List.mem_map.mp hf with ⟨f', hf', rfl⟩
    simpa only [List.append_assoc] using hs₀ (ext₀ ++ tags) ext₁ f' (hfs₀ f' hf')
  have hfs₁' : ∀ f ∈ fs₁, P₁ ((ext₁ ++ ext₀) ++ tags) f := by
    intro f hf; exact (List.append_assoc ext₁ ext₀ tags).symm ▸ (hfs₁ f hf : P₁ (ext₁ ++ ext₀ ++ tags) f)
  simpa only [List.append_assoc] using
    hcont (ext₁ ++ ext₀) (fs₀.map (rename (· + ext₁.length))) fs₁ (by simp [hlen₀, c₀]) (by simpa [c₁] using hlen₁)
      hfs₀' hfs₁'

/-- Rewriting `buildWordApps w` into a right-fold `fs.foldr .app x` over `w.length` branch functions. -/
theorem buildWordApps_to_foldr :
    ∀ (w : SLLWord) (fs₀ fs₁ : List SLLTerm) (x : SLLTerm),
      fs₀.length = w.count false → fs₁.length = w.count true →
      ∃ fs : List SLLTerm, fs.length = w.length ∧
        (∀ f ∈ fs, f ∈ fs₀ ∨ f ∈ fs₁) ∧ buildWordApps w fs₀ fs₁ x = fs.foldr .app x
  | [], _, _, _, _, _ => ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  | false :: bs, fs₀, fs₁, x, h0, h1 => by
      cases fs₀ with
      | nil => simp at h0
      | cons f rest =>
          have hcf : (false :: bs).count false = bs.count false + 1 := by simp
          have hct : (false :: bs).count true = bs.count true := by simp
          obtain ⟨fs, hlen, hmem, heq⟩ := buildWordApps_to_foldr bs rest fs₁ x (by simp at h0; omega) (by omega)
          refine ⟨f :: fs, by simp [hlen], fun g hg => ?_, by simp [buildWordApps, heq]⟩
          rcases List.mem_cons.mp hg with rfl | htl
          · exact Or.inl List.mem_cons_self
          · rcases hmem g htl with hl | hr
            · exact Or.inl (List.mem_cons_of_mem f hl)
            · exact Or.inr hr
  | true :: bs, fs₀, fs₁, x, h0, h1 => by
      cases fs₁ with
      | nil => simp at h1
      | cons f rest =>
          have hcf : (true :: bs).count false = bs.count false := by simp
          have hct : (true :: bs).count true = bs.count true + 1 := by simp
          obtain ⟨fs, hlen, hmem, heq⟩ := buildWordApps_to_foldr bs fs₀ rest x (by omega) (by simp at h1; omega)
          refine ⟨f :: fs, by simp [hlen], fun g hg => ?_, by simp [buildWordApps, heq]⟩
          rcases List.mem_cons.mp hg with rfl | htl
          · exact Or.inr List.mem_cons_self
          · rcases hmem g htl with hl | hr
            · exact Or.inl hl
            · exact Or.inr (List.mem_cons_of_mem f hr)

/-- Convert a Church binary word `w : WordSLL` into a modal Church numeral `|w| + 1 : NatSLL 2`. -/
def wordToNatPlus1 : SLLTerm :=
  .lam (.tLam (.lam (.lam
    (.letBang 3 (.var 1)
      (.letBang 1 (.var 2)
        (.app (.app (.app (.tApp (.var 6)) (.var 1)) (.var 2)) (.app (.var 0) (.var 4))))))))

/-- `wordToNatPlus1` has type `WordSLL ⊸ NatSLL 2`. -/
theorem wordToNatPlus1_hasType : HasType [] wordToNatPlus1 (.lolli WordSLL (NatSLL 2)) := by
  let T := SLLTy.lolli (.tvar 0) (.tvar 0)
  have hshift : tyShift 1 0 WordSLL = WordSLL := by simp [WordSLL, tyShift]
  refine .lolliI (.forallI (.lolliI (.lolliI ?_)))
  rw [show ctxTyShift0 [some WordSLL] = [some WordSLL] by simp [ctxTyShift0, hshift]]
  refine .multiplex (A := .bang T) 3
    (.cons (.right (.tvar 0)) (.cons (.left (iterBang 2 T)) (.cons (.right WordSLL) .nil)))
    (.var (.tail (.head (show AllNone [none] from trivial)))) ?_
  refine .multiplex (A := T) 1
    (.cons (.right (.bang T)) (.cons (.right (.bang T)) (.cons (.left (.bang T))
      (.cons (.right (.tvar 0)) (.cons .none (.cons (.right WordSLL) .nil))))))
    (.var (.tail (.tail (.head (show AllNone [none, none, none] from trivial))))) ?_
  refine .lolliE
    (.cons (.right T) (.cons (.left (.bang T)) (.cons (.left (.bang T)) (.cons .none
      (.cons (.right (.tvar 0)) (.cons .none (.cons (.left WordSLL) .nil)))))))
    (.lolliE
      (.cons .none (.cons (.left (.bang T)) (.cons (.right (.bang T)) (.cons .none
        (.cons .none (.cons .none (.cons (.left WordSLL) .nil)))))))
      (.lolliE
        (.cons .none (.cons (.right (.bang T)) (.cons .none (.cons .none
          (.cons .none (.cons .none (.cons (.left WordSLL) .nil)))))))
        (.forallE (.tvar 0) (.var (.tail (.tail (.tail (.tail (.tail (.tail (.head (show AllNone [] from
          trivial))))))))))
        (.var (.tail (.head (show AllNone [none, none, none, none, none] from trivial)))))
      (.var (.tail (.tail (.head (show AllNone [none, none, none, none] from trivial))))))
    (.lolliE
      (.cons (.left T) (.cons .none (.cons .none (.cons .none
        (.cons (.right (.tvar 0)) (.cons .none (.cons .none .nil)))))))
      (.var (.head (show AllNone [none, none, none, none, none, none] from trivial)))
      (.var (.tail (.tail (.tail (.tail (.head (show AllNone [none, none] from trivial))))))))

private theorem wordToNatPlus1_represents (w : SLLWord) :
    RepresentsNat 2 (w.length + 1) (.app wordToNatPlus1 (encodeWordSLL w)) := by
  intro P Inv tags g x hsP hsI hg hstep hx
  have hcw := encodeWordSLL_hasType w
  have hc_cw := hasType_closed_zero hcw
  have hwt := wordToNatPlus1_hasType
  cases hwt with | lolliI h1 => cases h1 with | forallI h2 => cases h2 with | lolliI h3 => cases h3 with | lolliI h4 =>
  have hocc_w := hasType_occCount_le_one (.forallI (.lolliI (.lolliI h4))) 0
  have hred : ReducesTo (.app (.app (.tApp (.app wordToNatPlus1 (encodeWordSLL w))) g) x)
      (.letBang 3 g (.letBang 1 (.var 2)
        (.app (.app (.app (.tApp (encodeWordSLL w)) (.var 1)) (.var 2)) (.app (.var 0) (rename (· + 4) x))))) := by
    have hs1 : subst1 (encodeWordSLL w) (.tLam (.lam (.lam (.letBang 3 (.var 1) (.letBang 1 (.var 2)
          (.app (.app (.app (.tApp (.var 6)) (.var 1)) (.var 2)) (.app (.var 0) (.var 4)))))))) =
        .tLam (.lam (.lam (.letBang 3 (.var 1) (.letBang 1 (.var 2)
          (.app (.app (.app (.tApp (encodeWordSLL w)) (.var 1)) (.var 2)) (.app (.var 0) (.var 4))))))) := by
      simp [subst1, subst, liftSubst, rename, closedAt_zero_rename hc_cw]
    refine ((((ReducesTo.single (hs1 ▸ SLLStep.betaLam hocc_w)).tApp).appL).appL).trans ?_
    refine ((ReducesTo.single .betaTy).appL.appL).trans ?_
    have hocc_g : occCount 0 (.lam (.letBang 3 (.var 1) (.letBang 1 (.var 2)
        (.app (.app (.app (.tApp (encodeWordSLL w)) (.var 1)) (.var 2)) (.app (.var 0) (.var 4)))))) ≤ 1 := by
      simp [occCount, (hasType_occCount_and_closed.1 hcw).1, ctxSlotWeight]
    have hs2 : subst1 g (.lam (.letBang 3 (.var 1) (.letBang 1 (.var 2)
          (.app (.app (.app (.tApp (encodeWordSLL w)) (.var 1)) (.var 2)) (.app (.var 0) (.var 4)))))) =
        .lam (.letBang 3 (rename (· + 1) g) (.letBang 1 (.var 2)
          (.app (.app (.app (.tApp (encodeWordSLL w)) (.var 1)) (.var 2)) (.app (.var 0) (.var 4))))) := by
      simp [subst1, subst, liftSubst, rename, closedAt_zero_subst hc_cw]
    refine ((ReducesTo.single (hs2 ▸ SLLStep.betaLam hocc_g)).appL).trans ?_
    have hocc_x : occCount 0 (.letBang 3 (rename (· + 1) g) (.letBang 1 (.var 2)
        (.app (.app (.app (.tApp (encodeWordSLL w)) (.var 1)) (.var 2)) (.app (.var 0) (.var 4))))) ≤ 1 := by
      simp [occCount, occCount_rename_add_zero 1 g 0 (by omega), (hasType_occCount_and_closed.1 hcw).1, ctxSlotWeight]
    have hs3 : subst1 x (.letBang 3 (rename (· + 1) g) (.letBang 1 (.var 2)
          (.app (.app (.app (.tApp (encodeWordSLL w)) (.var 1)) (.var 2)) (.app (.var 0) (.var 4))))) =
        .letBang 3 g (.letBang 1 (.var 2)
          (.app (.app (.app (.tApp (encodeWordSLL w)) (.var 1)) (.var 2)) (.app (.var 0) (rename (· + 4) x)))) := by
      have hg_eq : subst (fun idx => match idx with | 0 => x | n + 1 => .var n) (rename (· + 1) g) = g := by
        rw [subst_rename_all.1]; exact subst_id_all.1 g
      have hx_ren : rename (· + 1) (rename (· + 3) x) = rename (· + 4) x := by
        rw [rename_comp_all.1]
      change SLLTerm.letBang 3 (subst (fun idx => match idx with | 0 => x | n + 1 => .var n) (rename (· + 1) g))
        (.letBang 1 _ (.app (.app (.app (.tApp _) _) _) (.app _ _))) = _
      rw [hg_eq]
      simp only [subst, liftSubst, closedAt_zero_subst hc_cw,
        show (2 : Nat) < 3 by omega, show (0 : Nat) < 1 by omega, show ¬ (1 : Nat) < 1 by omega,
        show (1 : Nat) - 1 < 3 by omega, show ¬ (2 : Nat) < 1 by omega, show (2 : Nat) - 1 < 3 by omega,
        show ¬ (4 : Nat) < 1 by omega, show ¬ (4 : Nat) - 1 < 3 by omega,
        show (4 : Nat) - 1 - 3 = 0 by omega, ↓reduceIte, rename, hx_ren]
    exact .single (hs3 ▸ SLLStep.betaLam hocc_x)
  apply TagWrap.step hred
  have hocc3 : ∀ i < 3, occCount i (.letBang 1 (.var 2)
      (.app (.app (.app (.tApp (encodeWordSLL w)) (.var 1)) (.var 2)) (.app (.var 0) (rename (· + 4) x)))) ≤ 1 := by
    intro i hi
    simp only [occCount, (hasType_occCount_and_closed.1 hcw).1, ctxSlotWeight,
      occCount_rename_add_zero 4 x (i + 1) (by omega)]
    cases i with
    | zero => decide
    | succ i' => cases i' with
      | zero => decide
      | succ i'' => cases i'' with
        | zero => decide
        | succ _ => omega
  refine evalBangW_unbox hg 3 _ (Inv (w.length + 1)) hocc3 ?_
  intro ext₁ vs₁ hlen₁ hvs₁
  rcases List.length_eq_three.mp hlen₁ with ⟨g₀, g₁, g₂, rfl⟩
  have hg₀ : EvalBangW 1 P (ext₁ ++ tags) g₀ := hvs₁ g₀ (by simp)
  have hg₁ : EvalBangW 1 P (ext₁ ++ tags) g₁ := hvs₁ g₁ (by simp)
  have hg₂ : EvalBangW 1 P (ext₁ ++ tags) g₂ := hvs₁ g₂ (by simp)
  have hsub_body : substPrefix [g₀, g₁, g₂] (rename (liftRen 3 (· + ext₁.length))
      (.letBang 1 (.var 2) (.app (.app (.app (.tApp (encodeWordSLL w)) (.var 1)) (.var 2))
        (.app (.var 0) (rename (· + 4) x))))) =
      .letBang 1 g₂ (.app (.app (.app (.tApp (encodeWordSLL w))
        (rename (· + 1) g₀)) (rename (· + 1) g₁)) (.app (.var 0) (rename (· + 1) (rename (· + ext₁.length) x)))) := by
    simp only [rename, substPrefix, subst, liftRen, liftSubst, closedAt_zero_rename hc_cw,
      closedAt_zero_subst hc_cw, List.length_cons, List.length_nil]
    have hx_eq : subst (liftSubst 1 (fun idx => if h : idx < 3 then [g₀, g₁, g₂][idx]'h else .var (idx - 3)))
        (rename (liftRen 1 (liftRen 3 (· + ext₁.length))) (rename (· + 4) x)) =
        rename (· + 1) (rename (· + ext₁.length) x) := by
      rw [rename_comp_all.1, subst_rename_all.1, rename_comp_all.1, rename_eq_subst.1]
      apply subst_congr.1; intro y
      simp only [Function.comp_apply, liftRen, show ¬ y + 4 < 1 by omega,
        show ¬ y + 4 - 1 < 3 by omega, ↓reduceIte, liftSubst]
      have h1 : ¬ 1 + (3 + (y + 4 - 1 - 3 + ext₁.length)) < 1 := by omega
      have h2 : ¬ 1 + (3 + (y + 4 - 1 - 3 + ext₁.length)) - 1 < 3 := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte, rename]; exact congrArg SLLTerm.var (by omega)
    simp [hx_eq]
  rw [hsub_body]
  have hocc1 : ∀ i < 1, occCount i (.app (.app (.app (.tApp (encodeWordSLL w))
      (rename (· + 1) g₀)) (rename (· + 1) g₁)) (.app (.var 0) (rename (· + 1) (rename (· + ext₁.length) x)))) ≤ 1 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [occCount, (hasType_occCount_and_closed.1 hcw).1, ctxSlotWeight,
      occCount_rename_add_zero 1 _ 0 (by omega)]
  refine evalBangW_unbox hg₂ 1 _ (Inv (w.length + 1)) hocc1 ?_
  intro ext₂ vs₂ hlen₂ hvs₂
  rcases List.length_eq_one_iff.mp hlen₂ with ⟨f_ex, rfl⟩
  have hf_ex : P (ext₂ ++ (ext₁ ++ tags)) f_ex := hvs₂ f_ex (by simp)
  have hsub2 : substPrefix [f_ex] (rename (liftRen 1 (· + ext₂.length))
      (.app (.app (.app (.tApp (encodeWordSLL w))
        (rename (· + 1) g₀)) (rename (· + 1) g₁)) (.app (.var 0) (rename (· + 1) (rename (· + ext₁.length) x))))) =
      .app (.app (.app (.tApp (encodeWordSLL w))
        (rename (· + ext₂.length) g₀)) (rename (· + ext₂.length) g₁))
        (.app f_ex (rename (· + (ext₂ ++ ext₁).length) x)) := by
    have hkill : ∀ t : SLLTerm, subst (fun idx => if h : idx < 1 then [f_ex][idx]'h else .var (idx - 1))
        (rename (liftRen 1 (· + ext₂.length)) (rename (· + 1) t)) = rename (· + ext₂.length) t := by
      intro t; rw [rename_comp_all.1, subst_rename_all.1, rename_eq_subst.1]
      apply subst_congr.1; intro y
      simp only [Function.comp_apply, liftRen, show ¬ y + 1 < 1 by omega, ↓reduceIte]
      have hnot : ¬ 1 + (y + 1 - 1 + ext₂.length) < 1 := by omega
      simp only [hnot, ↓reduceDIte]; exact congrArg SLLTerm.var (by omega)
    have hx_comp : rename (· + ext₂.length) (rename (· + ext₁.length) x) =
        rename (· + (ext₂ ++ ext₁).length) x := by
      rw [rename_comp_all.1]; apply rename_congr.1; intro y; simp only [List.length_append]; omega
    simp only [substPrefix, List.length_cons, List.length_nil, Nat.zero_add]
    change SLLTerm.app (.app (.app (.tApp (subst _ (rename _ (encodeWordSLL w))))
      (subst _ (rename _ (rename (· + 1) g₀))))
      (subst _ (rename _ (rename (· + 1) g₁))))
      (.app (subst _ (rename _ (.var 0))) (subst _ (rename _ (rename (· + 1) (rename (· + ext₁.length) x))))) = _
    rw [closedAt_zero_rename hc_cw, closedAt_zero_subst hc_cw,
      hkill g₀, hkill g₁, hkill (rename (· + ext₁.length) x), hx_comp]
    simp [rename, liftRen, subst]
  rw [hsub2]
  refine encodeWordSLL_eval w hsP
    (evalBangW_shiftInv hsP (ext₁ ++ tags) ext₂ g₀ hg₀)
    (evalBangW_shiftInv hsP (ext₁ ++ tags) ext₂ g₁ hg₁) ?_
  intro ext₃ fs₀ fs₁ h0 h1 hfs₀ hfs₁
  obtain ⟨fs, hlen_fs, hmem_fs, happ⟩ := buildWordApps_to_foldr w fs₀ fs₁
    (rename (· + ext₃.length) (.app f_ex (rename (· + (ext₂ ++ ext₁).length) x))) h0 h1
  rw [happ]
  have hx1 : TagWrap (ext₃ ++ (ext₂ ++ (ext₁ ++ tags)))
      (rename (· + ext₃.length) (.app f_ex (rename (· + (ext₂ ++ ext₁).length) x))) (Inv 1) := by
    have hx0 : TagWrap (ext₃ ++ (ext₂ ++ (ext₁ ++ tags)))
        (rename (· + (ext₃ ++ (ext₂ ++ ext₁)).length) x) (Inv 0) := by
      simpa only [List.append_assoc] using hx.rename (hsI 0) (tagRen_shift tags (ext₃ ++ (ext₂ ++ ext₁)))
    have hren_x : rename (· + ext₃.length) (rename (· + (ext₂ ++ ext₁).length) x) =
        rename (· + (ext₃ ++ (ext₂ ++ ext₁)).length) x := by
      rw [rename_comp_all.1]; apply rename_congr.1; intro y; simp only [List.length_append]; omega
    simp only [rename, hren_x]
    exact hstep 0 _ _ _ (hsP _ ext₃ f_ex hf_ex) hx0
  have hfs_p : ∀ f ∈ fs, P (ext₃ ++ (ext₂ ++ (ext₁ ++ tags))) f := by
    intro f hf; rcases hmem_fs f hf with hl | hr
    · exact hfs₀ f hl
    · exact hfs₁ f hr
  have hres := foldr_app_tagWrap hstep fs (ext₃ ++ (ext₂ ++ (ext₁ ++ tags))) _ 1 hfs_p hx1
  simpa [hlen_fs, Nat.add_comm] using hres

/-- Closed `NatSLL`-application helper `applyNatSLL := λ m g x. (tApp m) g x`. -/
def applyNatSLL : SLLTerm := .lam (.lam (.lam (.app (.app (.tApp (.var 2)) (.var 1)) (.var 0))))

/-- `applyNatSLL` has type `NatSLL d ⊸ !^d (A ⊸ A) ⊸ (A ⊸ A)`. -/
theorem applyNatSLL_hasType (d : Nat) (A : SLLTy) :
    HasType [] applyNatSLL (.lolli (NatSLL d) (.lolli (iterBang d (.lolli A A)) (.lolli A A))) := by
  let T := SLLTy.lolli A A
  have hsub : tySubst0 A (.lolli (iterBang d (.lolli (.tvar 0) (.tvar 0))) (.lolli (.tvar 0) (.tvar 0))) =
      .lolli (iterBang d T) T := by
    have hiter : ∀ k, tySubst 0 A (iterBang k (.lolli (.tvar 0) (.tvar 0))) = iterBang k T := by
      intro k; induction k with
      | zero => simp [iterBang, tySubst, T]
      | succ k ih => simp [iterBang, tySubst, ih]
    simp [tySubst0, tySubst, hiter d, T]
  refine .lolliI (.lolliI (.lolliI (.lolliE
    (.cons (.right A) (.cons (.left (iterBang d T)) (.cons (.left (NatSLL d)) .nil)))
    (.lolliE (.cons .none (.cons (.right (iterBang d T)) (.cons (.left (NatSLL d)) .nil)))
      (hsub ▸ .forallE A (.var (.tail (.tail (.head (show AllNone [] from trivial))))))
      (.var (.tail (.head (show AllNone [none] from trivial)))))
    (.var (.head (show AllNone [none, none] from trivial))))))

/-- Modal Church numeral multiplication
`mulNatSLL d₁ d₂ : !^{d₂} (NatSLL d₁) ⊸ NatSLL d₂ ⊸ NatSLL (d₁ + d₂)`. -/
def mulNatSLL (_d₁ d₂ : Nat) : SLLTerm :=
  .lam (.lam (.tLam (.lam (.lam
    (.app (.app (.tApp (.var 2))
      (.app (.app (mapBang2 d₂ applyNatSLL) (.var 3)) (.var 1))) (.var 0))))))

/-- `mulNatSLL d₁ d₂` has type `!^{d₂} (NatSLL d₁) ⊸ NatSLL d₂ ⊸ NatSLL (d₁ + d₂)`. -/
theorem mulNatSLL_hasType (d₁ d₂ : Nat) :
    HasType [] (mulNatSLL d₁ d₂)
      (.lolli (iterBang d₂ (NatSLL d₁)) (.lolli (NatSLL d₂) (NatSLL (d₁ + d₂)))) := by
  let T := SLLTy.lolli (.tvar 0) (.tvar 0)
  have hsh_iter : ∀ (k : Nat) (A : SLLTy), tyShift 1 0 (iterBang k A) = iterBang k (tyShift 1 0 A) := by
    intro k A; induction k with | zero => rfl | succ k ih => simp [iterBang, tyShift, ih]
  have hsh_nat : ∀ k, tyShift 1 0 (NatSLL k) = NatSLL k := by
    intro k; simp [NatSLL, tyShift]
    have aux : ∀ j, tyShift 1 1 (iterBang j (.lolli (.tvar 0) (.tvar 0))) = iterBang j (.lolli (.tvar 0) (.tvar 0)) :=
      by
      intro j; induction j with | zero => simp [iterBang, tyShift] | succ j ih => simp [iterBang, tyShift, ih]
    exact aux k
  have hadd : iterBang (d₁ + d₂) T = iterBang d₂ (iterBang d₁ T) := by
    induction d₂ with | zero => rfl | succ k ih => simp [iterBang, Nat.add_succ, ih]
  refine .lolliI (.lolliI (.forallI (.lolliI (.lolliI ?_))))
  rw [show ctxTyShift0 [some (NatSLL d₂), some (iterBang d₂ (NatSLL d₁))] =
    [some (NatSLL d₂), some (iterBang d₂ (NatSLL d₁))] by
    simp [ctxTyShift0, hsh_nat, hsh_iter]]
  have hm := mapBang2_hasType (applyNatSLL_hasType d₁ (.tvar 0)) d₂
  have hvar1 : HasType [none, some (iterBang (d₁ + d₂) T), none, none]
      (.var 1) (iterBang d₂ (iterBang d₁ T)) := by
    rw [← hadd]
    exact .var (.tail (.head (show AllNone [none, none] from trivial)))
  have hsubT : tySubst 0 (.tvar 0) (iterBang d₂ T) = iterBang d₂ T := by
    clear hadd hm hvar1
    induction d₂ with
    | zero => simp [iterBang, T, tySubst]
    | succ k ih => simp [iterBang, tySubst, ih]
  have hfe : HasType [none, none, some (NatSLL d₂), none] (.tApp (.var 2)) (.lolli (iterBang d₂ T) T) := by
    have h := HasType.forallE (.tvar 0)
      (HasType.var (Γ := [none, none, some (NatSLL d₂), none])
        (.tail (.tail (.head (show AllNone [none] from trivial)))))
    simpa [NatSLL, T, tySubst, hsubT] using h
  refine .lolliE
    (.cons (.right (.tvar 0)) (.cons (.left (iterBang (d₁ + d₂) T))
      (.cons (.left (NatSLL d₂)) (.cons (.left (iterBang d₂ (NatSLL d₁))) .nil))))
    (.lolliE
      (.cons .none (.cons (.right (iterBang (d₁ + d₂) T))
        (.cons (.left (NatSLL d₂)) (.cons (.right (iterBang d₂ (NatSLL d₁))) .nil))))
      hfe
      (hasType_closed_app2 hm
        (.cons .none (.cons (.right (iterBang (d₁ + d₂) T))
          (.cons .none (.cons (.left (iterBang d₂ (NatSLL d₁))) .nil))))
        (.var (.tail (.tail (.tail (.head (show AllNone [] from trivial))))))
        hvar1))
    (.var (.head (show AllNone [none, none, none] from trivial)))

private theorem mulNatSLL_represents (d₁ d₂ m n : Nat) {M N : SLLTerm}
    (hM_cl : closedAt 0 M = true) (hN_cl : closedAt 0 N = true)
    (hM : ∀ tags, EvalBangW d₂ (fun _ t => ∀ ρ, RepresentsNat d₁ m (rename ρ t)) tags M)
    (hN : RepresentsNat d₂ n N) :
    RepresentsNat (d₁ + d₂) (m * n) (.app (.app (mulNatSLL d₁ d₂) M) N) := by
  intro P Inv tags g x hsP hsI hg hstep hx
  have hm := mapBang2_hasType (applyNatSLL_hasType d₁ (.tvar 0)) d₂
  have hc_m := hasType_closed_zero hm
  have hred : ReducesTo (.app (.app (.tApp (.app (.app (mulNatSLL d₁ d₂) M) N)) g) x)
      (.app (.app (.tApp N) (.app (.app (mapBang2 d₂ applyNatSLL) M) g)) x) := by
    have h1 : occCount 0 (.lam (.tLam (.lam (.lam (.app (.app (.tApp (.var 2))
        (.app (.app (mapBang2 d₂ applyNatSLL) (.var 3)) (.var 1))) (.var 0)))))) ≤ 1 := by
      simp [occCount, (hasType_occCount_and_closed.1 hm).1, ctxSlotWeight]
    have hs1 : subst1 M (.lam (.tLam (.lam (.lam (.app (.app (.tApp (.var 2))
          (.app (.app (mapBang2 d₂ applyNatSLL) (.var 3)) (.var 1))) (.var 0)))))) =
        .lam (.tLam (.lam (.lam (.app (.app (.tApp (.var 2))
          (.app (.app (mapBang2 d₂ applyNatSLL) M) (.var 1))) (.var 0))))) := by
      simp [subst1, subst, liftSubst, rename, closedAt_zero_subst hc_m, closedAt_zero_rename hM_cl]
    refine (((((ReducesTo.single (hs1 ▸ SLLStep.betaLam h1)).appL).tApp).appL).appL).trans ?_
    have h2 : occCount 0 (.tLam (.lam (.lam (.app (.app (.tApp (.var 2))
        (.app (.app (mapBang2 d₂ applyNatSLL) M) (.var 1))) (.var 0))))) ≤ 1 := by
      simp [occCount, (hasType_occCount_and_closed.1 hm).1, ctxSlotWeight]
      have : occCount 2 M = 0 := by
        have := occCount_rename_add_zero 3 M 2 (by omega)
        rwa [closedAt_zero_rename hM_cl] at this
      omega
    have hs2 : subst1 N (.tLam (.lam (.lam (.app (.app (.tApp (.var 2))
          (.app (.app (mapBang2 d₂ applyNatSLL) M) (.var 1))) (.var 0))))) =
        .tLam (.lam (.lam (.app (.app (.tApp N)
          (.app (.app (mapBang2 d₂ applyNatSLL) M) (.var 1))) (.var 0)))) := by
      simp [subst1, subst, liftSubst, rename, closedAt_zero_subst hc_m, closedAt_zero_subst hM_cl,
        closedAt_zero_rename hN_cl]
    refine ((((ReducesTo.single (hs2 ▸ SLLStep.betaLam h2)).tApp).appL).appL).trans ?_
    refine ((ReducesTo.single .betaTy).appL.appL).trans ?_
    have hM0 : occCount 1 M = 0 := by
      have := occCount_rename_add_zero 2 M 1 (by omega); rwa [closedAt_zero_rename hM_cl] at this
    have hN0 : occCount 1 N = 0 := by
      have := occCount_rename_add_zero 2 N 1 (by omega); rwa [closedAt_zero_rename hN_cl] at this
    have h3 : occCount 0 (.lam (.app (.app (.tApp N)
        (.app (.app (mapBang2 d₂ applyNatSLL) M) (.var 1))) (.var 0))) ≤ 1 := by
      simp [occCount, (hasType_occCount_and_closed.1 hm).1, ctxSlotWeight, hM0, hN0]
    have hs3 : subst1 g (.lam (.app (.app (.tApp N)
          (.app (.app (mapBang2 d₂ applyNatSLL) M) (.var 1))) (.var 0))) =
        .lam (.app (.app (.tApp N)
          (.app (.app (mapBang2 d₂ applyNatSLL) M) (rename (· + 1) g))) (.var 0)) := by
      simp [subst1, subst, liftSubst, rename, closedAt_zero_subst hc_m, closedAt_zero_subst hM_cl,
        closedAt_zero_subst hN_cl]
    refine ((ReducesTo.single (hs3 ▸ SLLStep.betaLam h3)).appL).trans ?_
    have hM00 : occCount 0 M = 0 := by
      have := occCount_rename_add_zero 1 M 0 (by omega); rwa [closedAt_zero_rename hM_cl] at this
    have hN00 : occCount 0 N = 0 := by
      have := occCount_rename_add_zero 1 N 0 (by omega); rwa [closedAt_zero_rename hN_cl] at this
    have h4 : occCount 0 (.app (.app (.tApp N)
        (.app (.app (mapBang2 d₂ applyNatSLL) M) (rename (· + 1) g))) (.var 0)) ≤ 1 := by
      simp [occCount, (hasType_occCount_and_closed.1 hm).1, ctxSlotWeight, hM00, hN00,
        occCount_rename_add_zero 1 g 0 (by omega)]
    have hs4 : subst1 x (.app (.app (.tApp N)
          (.app (.app (mapBang2 d₂ applyNatSLL) M) (rename (· + 1) g))) (.var 0)) =
        .app (.app (.tApp N) (.app (.app (mapBang2 d₂ applyNatSLL) M) g)) x := by
      have hg_eq : subst (fun idx => match idx with | 0 => x | k + 1 => .var k) (rename (· + 1) g) = g := by
        rw [subst_rename_all.1]; exact subst_id_all.1 g
      change SLLTerm.app (.app (.tApp (subst _ N))
        (.app (.app (subst _ (mapBang2 d₂ applyNatSLL)) (subst _ M))
          (subst (fun idx => match idx with | 0 => x | k + 1 => .var k) (rename (· + 1) g)))) x = _
      rw [closedAt_zero_subst hc_m, closedAt_zero_subst hM_cl, closedAt_zero_subst hN_cl, hg_eq]
    exact .single (hs4 ▸ SLLStep.betaLam h4)
  apply TagWrap.step hred
  let Qstep : List (Option Bool) → SLLTerm → Prop := fun tags' h =>
    ∀ (ext : List (Option Bool)) (j : Nat) (y : SLLTerm),
      TagWrap (ext ++ tags') y (Inv (j * m)) →
      TagWrap (ext ++ tags') (.app (rename (· + ext.length) h) y) (Inv ((j + 1) * m))
  have hbQ : BackClosed Qstep := fun tags' h₁ h₂ hr h2 ext j y hy =>
    .step (hr.rename _).appL (h2 ext j y hy)
  have hsQ : ShiftInv Qstep := by
    intro tags' ext₁ h hh ext₂ j y hy
    have hren : rename (· + ext₂.length) (rename (· + ext₁.length) h) =
        rename (· + (ext₂ ++ ext₁).length) h := by
      rw [rename_comp_all.1]; apply rename_congr.1; intro z; simp only [List.length_append]; omega
    rw [hren, ← List.append_assoc]
    exact hh (ext₂ ++ ext₁) j y (by simpa only [List.append_assoc] using hy)
  have hmap : EvalBangW d₂ Qstep tags (.app (.app (mapBang2 d₂ applyNatSLL) M) g) := by
    let PM : List (Option Bool) → SLLTerm → Prop := fun _ t => ∀ ρ, RepresentsNat d₁ m (rename ρ t)
    have hM' : EvalBangW d₂ PM tags M := hM tags
    have hg' : EvalBangW d₂ (EvalBangW d₁ P) tags g := (evalBangW_add d₁ d₂ P tags g).mp hg
    have hsPM : ShiftInv PM := fun _ ext _ h ρ => by rw [rename_comp_all.1]; exact h _
    refine mapBang2_eval (P₁ := PM) (P₂ := EvalBangW d₁ P) (Q := Qstep)
      (applyNatSLL_hasType d₁ (.tvar 0)) hsPM hbQ
      (fun tags' mTerm gTerm hmT hgT => ?_) d₂ tags M g hM' hg'
    intro ext j y hy
    have hred_ap : ReducesTo (.app (rename (· + ext.length) (.app (.app applyNatSLL mTerm) gTerm)) y)
        (.app (.app (.tApp (rename (· + ext.length) mTerm)) (rename (· + ext.length) gTerm)) y) := by
      have hap_cl : closedAt 0 applyNatSLL = true := hasType_closed_zero (applyNatSLL_hasType d₁ (.tvar 0))
      simp only [rename, closedAt_zero_rename hap_cl]
      let m' := rename (· + ext.length) mTerm
      let g' := rename (· + ext.length) gTerm
      have h1 : ReducesTo (.app applyNatSLL m')
          (.lam (.lam (.app (.app (.tApp (rename (· + 2) m')) (.var 1)) (.var 0)))) := by
        have hocc : occCount 0 (.lam (.lam (.app (.app (.tApp (.var 2)) (.var 1)) (.var 0)))) ≤ 1 := by decide
        have hs1 : subst1 m' (.lam (.lam (.app (.app (.tApp (.var 2)) (.var 1)) (.var 0)))) =
            .lam (.lam (.app (.app (.tApp (rename (· + 2) m')) (.var 1)) (.var 0))) := by
          have h2 : liftSubst 1 (liftSubst 1 (fun idx => match idx with | 0 => m' | k + 1 => .var k)) 2 =
              rename (· + 2) m' := by
            simp only [liftSubst, show ¬ (2 : Nat) < 1 by omega, ↓reduceIte,
              show (2 : Nat) - 1 = 1 by omega, show ¬ (1 : Nat) < 1 by omega,
              show (1 : Nat) - 1 = 0 by omega]
            rw [rename_comp_all.1]
          change SLLTerm.lam (.lam (.app (.app (.tApp
            (liftSubst 1 (liftSubst 1 (fun idx => match idx with | 0 => m' | k + 1 => .var k)) 2))
            (.var 1)) (.var 0))) = _
          rw [h2]
        exact .single (hs1 ▸ SLLStep.betaLam hocc)
      refine ((h1.appL).appL).trans ?_
      have h2 : ReducesTo (.app (.lam (.lam (.app (.app (.tApp (rename (· + 2) m')) (.var 1)) (.var 0)))) g')
          (.lam (.app (.app (.tApp (rename (· + 1) m')) (rename (· + 1) g')) (.var 0))) := by
        have hocc : occCount 0 (.lam (.app (.app (.tApp (rename (· + 2) m')) (.var 1)) (.var 0))) ≤ 1 := by
          simp [occCount, occCount_rename_add_zero 2 m' 1 (by omega)]
        have hs2 : subst1 g' (.lam (.app (.app (.tApp (rename (· + 2) m')) (.var 1)) (.var 0))) =
            .lam (.app (.app (.tApp (rename (· + 1) m')) (rename (· + 1) g')) (.var 0)) := by
          have hm_eq : subst (liftSubst 1 (fun z => match z with | 0 => g' | k + 1 => .var k))
              (rename (· + 2) m') = rename (· + 1) m' := by
            rw [subst_rename_all.1, rename_eq_subst.1]; apply subst_congr.1; intro z
            simp only [Function.comp_apply, liftSubst, show ¬ z + 2 < 1 by omega, ↓reduceIte]
            have hsub : z + 2 - 1 = z + 1 := by omega
            rw [hsub]; simp [rename]
          change SLLTerm.lam (.app (.app (.tApp
            (subst (liftSubst 1 (fun z => match z with | 0 => g' | k + 1 => .var k)) (rename (· + 2) m')))
            (rename (· + 1) g')) (.var 0)) = _
          rw [hm_eq]
        exact .single (hs2 ▸ SLLStep.betaLam hocc)
      refine (h2.appL).trans ?_
      have hocc : occCount 0 (.app (.app (.tApp (rename (· + 1) m')) (rename (· + 1) g')) (.var 0)) ≤ 1 := by
        simp [occCount, occCount_rename_add_zero 1 m' 0 (by omega), occCount_rename_add_zero 1 g' 0 (by omega)]
      have hs3 : subst1 y (.app (.app (.tApp (rename (· + 1) m')) (rename (· + 1) g')) (.var 0)) =
          .app (.app (.tApp m') g') y := by
        have hkill : ∀ t : SLLTerm, subst (fun z => match z with | 0 => y | k + 1 => .var k)
            (rename (· + 1) t) = t := fun t => by rw [subst_rename_all.1]; exact subst_id_all.1 t
        change SLLTerm.app (.app (.tApp (subst (fun z => match z with | 0 => y | k + 1 => .var k) (rename (· + 1) m')))
          (subst (fun z => match z with | 0 => y | k + 1 => .var k) (rename (· + 1) g'))) y = _
        rw [hkill m', hkill g']
      exact .single (hs3 ▸ SLLStep.betaLam hocc)
    apply TagWrap.step hred_ap
    have hm_ren : RepresentsNat d₁ m (rename (· + ext.length) mTerm) := hmT _
    have hg_sh := evalBangW_shiftInv hsP tags' ext gTerm hgT
    have hrun := hm_ren P (fun r => Inv (j * m + r)) (ext ++ tags') (rename (· + ext.length) gTerm) y
      hsP (fun r => hsI (j * m + r)) hg_sh (fun r t' f z hf hz => by
        simpa [Nat.add_assoc] using hstep (j * m + r) t' f z hf hz)
      (by simpa [Nat.add_zero] using hy)
    simpa [Nat.add_mul, Nat.one_mul] using hrun
  have hfinal := hN Qstep (fun j => Inv (j * m)) tags (.app (.app (mapBang2 d₂ applyNatSLL) M) g) x
    hsQ (fun j => hsI (j * m)) hmap
    (fun j tags' h y hh hy => by
      have h0 := hh [] j y hy
      simpa [rename_id_all.1] using h0)
    (by simpa [Nat.zero_mul] using hx)
  simpa [Nat.mul_comm] using hfinal

/-- Polynomial degree `d` power `( |w| + 1 ) ^ d` in `SLL2`:
`powWordPlus1SLL d : !^{3 * d + 1} WordSLL ⊸ NatSLL (2 * d + 1)`. -/
def powWordPlus1SLL : Nat → SLLTerm
  | 0 => .lam (.letBang 0 (.var 0) (natConstSLL 1))
  | d + 1 =>
      .lam (.letBang 2 (.var 0)
        (.app (.app (mulNatSLL (2 * d + 1) 2)
          (.app (mapBang 2 (powWordPlus1SLL d)) (.var 0)))
          (.app wordToNatPlus1 (.app (derelictIter (3 * d + 3)) (.var 1)))))

/-- `powWordPlus1SLL d` has type `!^{3 * d + 1} WordSLL ⊸ NatSLL (2 * d + 1)`. -/
theorem powWordPlus1SLL_hasType :
    ∀ d : Nat, HasType [] (powWordPlus1SLL d) (.lolli (iterBang (3 * d + 1) WordSLL) (NatSLL (2 * d + 1)))
  | 0 => .lolliI (.multiplex 0 (.cons (.left (.bang WordSLL)) .nil)
      (.var (.head trivial)) (hasType_closed_weaken (natConstSLL_hasType 1) trivial))
  | d + 1 => by
      have ih := powWordPlus1SLL_hasType d
      have hm := mapBang_hasType ih 2
      have hmul := mulNatSLL_hasType (2 * d + 1) 2
      have hder := derelictIter_hasType (3 * d + 3) WordSLL
      have hadd1 : 3 * (d + 1) + 1 = (3 * d + 3) + 1 := by omega
      have hadd2 : 3 * d + 3 = (3 * d + 1) + 2 := by omega
      have hadd3 : 2 * (d + 1) + 1 = (2 * d + 1) + 2 := by omega
      have hiter_add : iterBang (3 * d + 3) WordSLL = iterBang 2 (iterBang (3 * d + 1) WordSLL) := by
        rw [hadd2]; rfl
      rw [hadd1, hadd3]
      refine .lolliI (.multiplex (A := iterBang (3 * d + 3) WordSLL) 2
        (.cons (.left (iterBang (3 * d + 3 + 1) WordSLL)) .nil) (.var (.head trivial)) ?_)
      refine hasType_closed_app2 hmul
        (.cons (.left (iterBang (3 * d + 3) WordSLL))
          (.cons (.right (iterBang (3 * d + 3) WordSLL)) (.cons .none .nil)))
        (hasType_closed_app hm (hiter_add ▸ .var (.head trivial)))
        (hasType_closed_app wordToNatPlus1_hasType
          (hasType_closed_app hder (.var (.tail (.head trivial)))))

/-- Polynomial clock `c * (|w| + 1) ^ d` in `SLL2`:
`polyClockSLL c d : !^{3 * d + 2} WordSLL ⊸ NatSLL (2 * d + 2)`. -/
def polyClockSLL (c d : Nat) : SLLTerm :=
  .lam (.app (.app (mulNatSLL (2 * d + 1) 1)
    (.app (mapBang 1 (powWordPlus1SLL d)) (.var 0))) (natConstSLL c))

/-- `polyClockSLL c d` has type `!^{3 * d + 2} WordSLL ⊸ NatSLL (2 * d + 2)`. -/
theorem polyClockSLL_hasType (c d : Nat) :
    HasType [] (polyClockSLL c d) (.lolli (iterBang (3 * d + 2) WordSLL) (NatSLL (2 * d + 2))) := by
  have hp := mapBang_hasType (powWordPlus1SLL_hasType d) 1
  have hmul := mulNatSLL_hasType (2 * d + 1) 1
  have h1 : 3 * d + 2 = (3 * d + 1) + 1 := by omega
  have h2 : 2 * d + 2 = (2 * d + 1) + 1 := by omega
  rw [h1, h2]
  refine .lolliI (hasType_closed_app2 hmul
    (.cons (.left (iterBang (3 * d + 1 + 1) WordSLL)) .nil)
    (hasType_closed_app hp (.var (.head trivial)))
    (hasType_closed_weaken (natConstSLL_hasType c) trivial))

private theorem derelictSLL_promote_red {v : SLLTerm} (hc : closedAt 0 v = true) :
    ReducesTo (.app derelictSLL (.promote [] v)) v := by
  have h1 : ReducesTo (.app derelictSLL (.promote [] v)) (.letBang 1 (.promote [] v) (.var 0)) :=
    .single (by simpa [derelictSLL, subst1, subst, liftSubst] using
      SLLStep.betaLam (u := .letBang 1 (.var 0) (.var 0)) (v := .promote [] v) (by decide))
  refine h1.trans (.single ?_)
  have hred : reduceBang 1 [] v (.var 0) = v := by
    simp [reduceBang, wrapLetBangs, bangSubstMap, subst, closedAt_zero_rename hc]
  have hb := SLLStep.betaBang (r := 1) (args := []) (v := v) (u := .var 0)
    (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      decide) hc
  rwa [hred] at hb

/-- `derelictIter k (promoteWordSLL k w)` reduces to `encodeWordSLL w`. -/
theorem derelictIter_promoteWord_red (w : SLLWord) :
    ∀ k : Nat, ReducesTo (.app (derelictIter k) (promoteWordSLL k w)) (encodeWordSLL w)
  | 0 => idSLL_red (encodeWordSLL w)
  | k + 1 => by
      have hc : closedAt 0 (promoteWordSLL k w) = true := hasType_closed_zero (promoteWordSLL_hasType k w)
      refine (compSLL_red (derelictIter_hasType k WordSLL) (derelictSLL_hasType (iterBang k WordSLL)) _).trans ?_
      exact ((derelictSLL_promote_red hc).appR).trans (derelictIter_promoteWord_red w k)

private theorem powWordPlus1SLL_represents (w : SLLWord) :
    ∀ d : Nat, RepresentsNat (2 * d + 1) ((w.length + 1) ^ d)
      (.app (powWordPlus1SLL d) (promoteWordSLL (3 * d + 1) w))
  | 0 => by
      have hcw := hasType_closed_zero (encodeWordSLL_hasType w)
      have hocc : occCount 0 (.letBang 0 (.var 0) (natConstSLL 1)) ≤ 1 := by
        simp [occCount, (hasType_occCount_and_closed.1 (natConstSLL_hasType 1)).1, ctxSlotWeight]
      have h1 : ReducesTo (.app (powWordPlus1SLL 0) (promoteWordSLL 1 w))
          (.letBang 0 (.promote [] (encodeWordSLL w)) (natConstSLL 1)) := by
        have hs : subst1 (.promote [] (encodeWordSLL w)) (.letBang 0 (.var 0) (natConstSLL 1)) =
            .letBang 0 (.promote [] (encodeWordSLL w)) (natConstSLL 1) := by
          simp [subst1, subst, hasType_closed_subst (natConstSLL_hasType 1)]
        exact .single (hs ▸ SLLStep.betaLam hocc)
      have h2 : ReducesTo (.letBang 0 (.promote [] (encodeWordSLL w)) (natConstSLL 1)) (natConstSLL 1) := by
        have hr : reduceBang 0 [] (encodeWordSLL w) (natConstSLL 1) = natConstSLL 1 := by
          simp [reduceBang, wrapLetBangs, hasType_closed_subst (natConstSLL_hasType 1)]
        exact .single (hr ▸ SLLStep.betaBang (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) hcw)
      exact representsNat_back (h1.trans h2) (natConstSLL_represents 1)
  | d + 1 => by
      let pw := promoteWordSLL (3 * d + 3) w
      have hpw_cl : closedAt 0 pw = true := hasType_closed_zero (promoteWordSLL_hasType (3 * d + 3) w)
      have hht := powWordPlus1SLL_hasType (d + 1)
      cases hht with | lolliI hbody =>
      have hocc0 : occCount 0 (.letBang 2 (.var 0)
          (.app (.app (mulNatSLL (2 * d + 1) 2) (.app (mapBang 2 (powWordPlus1SLL d)) (.var 0)))
            (.app wordToNatPlus1 (.app (derelictIter (3 * d + 3)) (.var 1))))) ≤ 1 :=
        hasType_occCount_le_one hbody 0
      cases hbody with | multiplex _ _ _ hinner =>
      have hmul_cl := hasType_closed_zero (mulNatSLL_hasType (2 * d + 1) 2)
      have hmap_cl := hasType_closed_zero (mapBang_hasType (powWordPlus1SLL_hasType d) 2)
      have hw2n_cl := hasType_closed_zero wordToNatPlus1_hasType
      have hder_cl := hasType_closed_zero (derelictIter_hasType (3 * d + 3) WordSLL)
      have hred : ReducesTo (.app (powWordPlus1SLL (d + 1)) (promoteWordSLL (3 * (d + 1) + 1) w))
          (.app (.app (mulNatSLL (2 * d + 1) 2) (.app (mapBang 2 (powWordPlus1SLL d)) pw))
            (.app wordToNatPlus1 (.app (derelictIter (3 * d + 3)) pw))) := by
        have hstep1 : ReducesTo (.app (powWordPlus1SLL (d + 1)) (.promote [] pw))
            (.letBang 2 (.promote [] pw)
              (.app (.app (mulNatSLL (2 * d + 1) 2) (.app (mapBang 2 (powWordPlus1SLL d)) (.var 0)))
                (.app wordToNatPlus1 (.app (derelictIter (3 * d + 3)) (.var 1))))) := by
          have hs : subst1 (.promote [] pw) (.letBang 2 (.var 0)
              (.app (.app (mulNatSLL (2 * d + 1) 2) (.app (mapBang 2 (powWordPlus1SLL d)) (.var 0)))
                (.app wordToNatPlus1 (.app (derelictIter (3 * d + 3)) (.var 1))))) =
              .letBang 2 (.promote [] pw)
                (.app (.app (mulNatSLL (2 * d + 1) 2) (.app (mapBang 2 (powWordPlus1SLL d)) (.var 0)))
                  (.app wordToNatPlus1 (.app (derelictIter (3 * d + 3)) (.var 1)))) := by
            simp [subst1, subst, liftSubst, closedAt_zero_subst hmul_cl, closedAt_zero_subst hmap_cl,
              closedAt_zero_subst hw2n_cl, closedAt_zero_subst hder_cl]
          exact .single (hs ▸ SLLStep.betaLam hocc0)
        refine hstep1.trans (.single ?_)
        have hrb : reduceBang 2 [] pw
            (.app (.app (mulNatSLL (2 * d + 1) 2) (.app (mapBang 2 (powWordPlus1SLL d)) (.var 0)))
              (.app wordToNatPlus1 (.app (derelictIter (3 * d + 3)) (.var 1)))) =
            .app (.app (mulNatSLL (2 * d + 1) 2) (.app (mapBang 2 (powWordPlus1SLL d)) pw))
              (.app wordToNatPlus1 (.app (derelictIter (3 * d + 3)) pw)) := by
          simp [reduceBang, wrapLetBangs, bangSubstMap, subst, closedAt_zero_subst hmul_cl,
            closedAt_zero_subst hmap_cl, closedAt_zero_subst hw2n_cl, closedAt_zero_subst hder_cl,
            closedAt_zero_rename hpw_cl]
        exact hrb ▸ SLLStep.betaBang (r := 2) (args := []) (fun i _ => hasType_occCount_le_one hinner i) hpw_cl
      refine representsNat_back hred ?_
      have harg_cl : closedAt 0 (.app (mapBang 2 (powWordPlus1SLL d)) pw) = true := by
        simp [closedAt, hmap_cl, hpw_cl]
      have harg2_cl : closedAt 0 (.app wordToNatPlus1 (.app (derelictIter (3 * d + 3)) pw)) = true := by
        simp [closedAt, hw2n_cl, hder_cl, hpw_cl]
      let Qpow : List (Option Bool) → SLLTerm → Prop :=
        fun _ t => ∀ ρ, RepresentsNat (2 * d + 1) ((w.length + 1) ^ d) (rename ρ t)
      have hM : ∀ tags, EvalBangW 2 Qpow tags (.app (mapBang 2 (powWordPlus1SLL d)) pw) := by
        intro tags
        have hpw_ev : EvalBangW 2
            (fun _ t => t = promoteWordSLL (3 * d + 1) w) tags pw := by
          change EvalBangW 2 (fun _ t => t = promoteWordSLL (3 * d + 1) w) tags
            (promoteClosed 2 (promoteWordSLL (3 * d + 1) w))
          exact promoteClosed_eval (P := fun _ t => t = promoteWordSLL (3 * d + 1) w)
            (hasType_closed_zero (promoteWordSLL_hasType (3 * d + 1) w)) (fun _ => rfl) 2 tags
        refine mapBang_eval (Q := Qpow) (powWordPlus1SLL_hasType d)
          (fun _ _ _ hr h2 ρ => representsNat_back (hr.rename ρ) (h2 ρ))
          (fun _ v hv ρ => by
            subst hv
            rw [closedAt_zero_rename (by simp [closedAt, hasType_closed_zero (powWordPlus1SLL_hasType d),
              hasType_closed_zero (promoteWordSLL_hasType (3 * d + 1) w)])]
            exact powWordPlus1SLL_represents w d) 2 tags pw hpw_ev
      have hN : RepresentsNat 2 (w.length + 1) (.app wordToNatPlus1 (.app (derelictIter (3 * d + 3)) pw)) :=
        representsNat_back ((derelictIter_promoteWord_red w (3 * d + 3)).appR) (wordToNatPlus1_represents w)
      have hres := mulNatSLL_represents (2 * d + 1) 2 ((w.length + 1) ^ d) (w.length + 1)
        harg_cl harg2_cl hM hN
      have hdeg : 2 * d + 1 + 2 = 2 * (d + 1) + 1 := by omega
      rw [hdeg, ← Nat.pow_succ] at hres
      exact hres

/-- `polyClockSLL c d (promoteWordSLL (3 * d + 2) w)` represents `c * (w.length + 1) ^ d`. -/
theorem polyClockSLL_represents (c d : Nat) (w : SLLWord) :
    RepresentsNat (2 * d + 2) (c * (w.length + 1) ^ d)
      (.app (polyClockSLL c d) (promoteWordSLL (3 * d + 2) w)) := by
  let pw := promoteWordSLL (3 * d + 2) w
  have hpw_cl : closedAt 0 pw = true := hasType_closed_zero (promoteWordSLL_hasType (3 * d + 2) w)
  have hht := polyClockSLL_hasType c d
  cases hht with | lolliI hbody =>
  have hmul_cl := hasType_closed_zero (mulNatSLL_hasType (2 * d + 1) 1)
  have hmap_cl := hasType_closed_zero (mapBang_hasType (powWordPlus1SLL_hasType d) 1)
  have hnc_cl := hasType_closed_zero (natConstSLL_hasType c)
  have hred : ReducesTo (.app (polyClockSLL c d) pw)
      (.app (.app (mulNatSLL (2 * d + 1) 1) (.app (mapBang 1 (powWordPlus1SLL d)) pw)) (natConstSLL c)) := by
    have hs : subst1 pw (.app (.app (mulNatSLL (2 * d + 1) 1) (.app (mapBang 1 (powWordPlus1SLL d)) (.var 0)))
        (natConstSLL c)) =
        .app (.app (mulNatSLL (2 * d + 1) 1) (.app (mapBang 1 (powWordPlus1SLL d)) pw)) (natConstSLL c) := by
      simp [subst1, subst, closedAt_zero_subst hmul_cl, closedAt_zero_subst hmap_cl, closedAt_zero_subst hnc_cl]
    exact .single (hs ▸ SLLStep.betaLam (hasType_occCount_le_one hbody 0))
  refine representsNat_back hred ?_
  let Qpow : List (Option Bool) → SLLTerm → Prop :=
    fun _ t => ∀ ρ, RepresentsNat (2 * d + 1) ((w.length + 1) ^ d) (rename ρ t)
  have hM : ∀ tags, EvalBangW 1 Qpow tags (.app (mapBang 1 (powWordPlus1SLL d)) pw) := by
    intro tags
    have hpw_ev : EvalBangW 1 (fun _ t => t = promoteWordSLL (3 * d + 1) w) tags pw := by
      change EvalBangW 1 (fun _ t => t = promoteWordSLL (3 * d + 1) w) tags
        (promoteClosed 1 (promoteWordSLL (3 * d + 1) w))
      exact promoteClosed_eval (P := fun _ t => t = promoteWordSLL (3 * d + 1) w)
        (hasType_closed_zero (promoteWordSLL_hasType (3 * d + 1) w)) (fun _ => rfl) 1 tags
    refine mapBang_eval (Q := Qpow) (powWordPlus1SLL_hasType d)
      (fun _ _ _ hr h2 ρ => representsNat_back (hr.rename ρ) (h2 ρ))
      (fun _ v hv ρ => by
        subst hv
        rw [closedAt_zero_rename (by simp [closedAt, hasType_closed_zero (powWordPlus1SLL_hasType d),
          hasType_closed_zero (promoteWordSLL_hasType (3 * d + 1) w)])]
        exact powWordPlus1SLL_represents w d) 1 tags pw hpw_ev
  simpa [Nat.mul_comm] using mulNatSLL_represents (2 * d + 1) 1 ((w.length + 1) ^ d) c
    (by simp [closedAt, hmap_cl, hpw_cl]) hnc_cl hM (natConstSLL_represents c)

/-! ### 2.5 Commuting `TagWrap` Binders, Multi-Lambda Beta, and Three-Stack Configurations (`ConfigSLL`) -/

private theorem tagWrap_bind_appL {Q R : List (Option Bool) → SLLTerm → Prop}
    {tags : List (Option Bool)} {u v : SLLTerm} (hu : TagWrap tags u Q)
    (hk : ∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (u' : SLLTerm),
      TagRen tags tags' ρ → Q tags' u' → TagWrap tags' (.app u' (rename ρ v)) R) :
    TagWrap tags (.app u v) R := by
  suffices hgen : ∀ (tags₀ : List (Option Bool)) (u₀ : SLLTerm), TagWrap tags₀ u₀ Q →
      ∀ (v₀ : SLLTerm),
        (∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (u' : SLLTerm),
          TagRen tags₀ tags' ρ → Q tags' u' → TagWrap tags' (.app u' (rename ρ v₀)) R) →
        TagWrap tags₀ (.app u₀ v₀) R from hgen tags u hu v hk
  clear hu hk
  intro tags₀ u₀ hu₀
  induction hu₀ with
  | base hq =>
      intro v₀ hk₀
      simpa [rename_id_all.1] using hk₀ _ (fun x => x) _ (fun _ => rfl) hq
  | step hr _ ih =>
      intro v₀ hk₀; exact .step hr.appL (ih v₀ hk₀)
  | @letBangVar tags₁ r i body _ _ ih =>
      intro v₀ hk₀
      refine .step (.single .commBangApp) (.letBangVar (ih (rename (· + r) v₀) fun tags' ρ u' hρ hq => ?_))
      have hren : rename ρ (rename (· + r) v₀) = rename (fun x => ρ (x + r)) v₀ := by
        rw [rename_comp_all.1]
      rw [hren]
      refine hk₀ tags' (fun x => ρ (x + r)) u' (fun j => ?_) hq
      have h1 := hρ (j + r)
      rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
        List.length_replicate, Nat.add_sub_cancel] at h1
      exact h1

private theorem tagWrap_bind_letPair {Q R : List (Option Bool) → SLLTerm → Prop}
    {tags : List (Option Bool)} {s body : SLLTerm} (hs : TagWrap tags s Q)
    (hk : ∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (s' : SLLTerm),
      TagRen tags tags' ρ → Q tags' s' → TagWrap tags' (.letPair s' (rename (liftRen 2 ρ) body)) R) :
    TagWrap tags (.letPair s body) R := by
  suffices hgen : ∀ (tags₀ : List (Option Bool)) (s₀ : SLLTerm), TagWrap tags₀ s₀ Q →
      ∀ (b₀ : SLLTerm),
        (∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (s' : SLLTerm),
          TagRen tags₀ tags' ρ → Q tags' s' → TagWrap tags' (.letPair s' (rename (liftRen 2 ρ) b₀)) R) →
        TagWrap tags₀ (.letPair s₀ b₀) R from hgen tags s hs body hk
  clear hs hk
  intro tags₀ s₀ hs₀
  induction hs₀ with
  | base hq =>
      intro b₀ hk₀
      have hid : liftRen 2 (fun x => x) = (fun x => x) := by funext x; simp only [liftRen]; split <;> omega
      simpa [hid, rename_id_all.1] using hk₀ _ (fun x => x) _ (fun _ => rfl) hq
  | step hr _ ih =>
      intro b₀ hk₀; exact .step hr.letPairL (ih b₀ hk₀)
  | @letBangVar tags₁ r i u _ _ ih =>
      intro b₀ hk₀
      refine .step (.single .commBangPair)
        (.letBangVar (ih (rename (liftRen 2 (· + r)) b₀) fun tags' ρ s' hρ hq => ?_))
      have hren : rename (liftRen 2 ρ) (rename (liftRen 2 (· + r)) b₀) =
          rename (liftRen 2 (fun x => ρ (x + r))) b₀ := by
        rw [rename_comp_all.1]; apply rename_congr.1; intro x
        simp only [Function.comp_apply, liftRen]
        by_cases hx : x < 2
        · simp [hx]
        · simp [hx, show ¬ 2 + (x - 2 + r) < 2 by omega, show 2 + (x - 2 + r) - 2 = x - 2 + r by omega]
      rw [hren]
      refine hk₀ tags' (fun x => ρ (x + r)) s' (fun j => ?_) hq
      have h1 := hρ (j + r)
      rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
        List.length_replicate, Nat.add_sub_cancel] at h1
      exact h1

/-- Wrap `n` nested `.lam` binders around `body`. -/
def wrapLams : Nat → SLLTerm → SLLTerm
  | 0, body => body
  | k + 1, body => .lam (wrapLams k body)

/-- Left-associated application of `f` to argument list `args`. -/
def appArgs : SLLTerm → List SLLTerm → SLLTerm
  | f, [] => f
  | f, a :: as => appArgs (.app f a) as

private theorem appArgs_reducesTo_fn {f f' : SLLTerm} (hr : ReducesTo f f') :
    ∀ args : List SLLTerm, ReducesTo (appArgs f args) (appArgs f' args)
  | [] => hr
  | _ :: as => appArgs_reducesTo_fn hr.appL as

private theorem occCount_wrapLams (k x : Nat) (body : SLLTerm) :
    occCount x (wrapLams k body) = occCount (x + k) body := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [wrapLams, occCount, ih (x + 1), show x + 1 + k = x + (k + 1) by omega]

private theorem subst_wrapLams (k : Nat) (σ : Nat → SLLTerm) (body : SLLTerm) :
    subst σ (wrapLams k body) = wrapLams k (subst (liftSubst k σ) body) := by
  induction k generalizing σ with
  | zero =>
      have hid : liftSubst 0 σ = σ := by
        funext x; simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
        have h0 : (fun z => z + 0) = (fun z => z) := rfl
        rw [h0, rename_id_all.1]
      rw [hid]; rfl
  | succ k ih =>
      simp only [wrapLams, subst, ih]
      congr 1; congr 1; apply subst_congr.1; intro x; simp only [liftSubst]
      by_cases h1 : x < k
      · simp [h1, show x < k + 1 by omega]
      · by_cases h2 : x - k < 1
        · have hx : x = k := by omega
          subst x; simp [show k < k + 1 by omega, rename]
        · simp only [h1, h2, ↓reduceIte, show ¬ x < k + 1 by omega, rename_comp_all.1,
            show x - k - 1 = x - (k + 1) by omega]
          apply rename_congr.1; intro z; omega

/-- Multi-argument β-reduction for `wrapLams args.length body` applied to `args`. -/
theorem appArgs_wrapLams_red :
    ∀ (args : List SLLTerm) (body : SLLTerm),
      (∀ i < args.length, occCount i body ≤ 1) →
      ReducesTo (appArgs (wrapLams args.length body) args) (substPrefix args.reverse body)
  | [], body, _ => by simp [appArgs, wrapLams, substPrefix_nil]; exact .refl _
  | a :: as, body, hocc => by
      let k := as.length
      let σa : Nat → SLLTerm := fun z => match z with | 0 => a | m + 1 => .var m
      have h0 : occCount 0 (wrapLams k body) ≤ 1 := by
        rw [occCount_wrapLams]; simpa [k] using hocc k (by simp [k])
      have h1 : ReducesTo (.app (.lam (wrapLams k body)) a) (wrapLams k (subst (liftSubst k σa) body)) := by
        have hsub : subst1 a (wrapLams k body) = wrapLams k (subst (liftSubst k σa) body) :=
          subst_wrapLams k σa body
        exact .single (hsub ▸ SLLStep.betaLam h0)
      have hocc' : ∀ i < k, occCount i (subst (liftSubst k σa) body) ≤ 1 := by
        intro i hi
        refine Nat.le_trans (occCount_subst_le_opt.1 body (liftSubst k σa) i (some i) fun idx => ?_)
          (hocc i (by simp [k]; omega))
        simp only [liftSubst]
        by_cases hlt : idx < k
        · simp only [hlt, ↓reduceIte, occCount]
          by_cases heq : idx = i
          · subst heq; simp
          · simp [beq_false_of_ne heq, beq_false_of_ne (fun h => heq h.symm)]
        · simp only [hlt, ↓reduceIte, occCount_rename_add_zero k _ i hi, Nat.zero_le]
      refine (appArgs_reducesTo_fn h1 as).trans ?_
      have h2 := appArgs_wrapLams_red as (subst (liftSubst k σa) body) hocc'
      have heq : substPrefix as.reverse (subst (liftSubst k σa) body) =
          substPrefix (a :: as).reverse body := by
        simp only [substPrefix, subst_comp_all.1, List.reverse_cons, List.length_append,
          List.length_reverse, List.length_singleton]
        apply subst_congr.1; intro x
        dsimp only [k]
        simp only [Function.comp_apply, liftSubst]
        by_cases h1 : x < as.length
        · have hx1 : x < as.reverse.length := by simpa using h1
          have hx2 : x < as.length + 1 := by omega
          simp only [h1, ↓reduceIte, subst, hx2, ↓reduceDIte, List.getElem_append_left hx1]
        · by_cases h2 : x = as.length
          · subst h2
            have hx2 : as.length < as.length + 1 := Nat.lt_succ_self _
            have hle : as.reverse.length ≤ as.length := by simp
            simp only [h1, ↓reduceIte, Nat.sub_self, σa, hx2, ↓reduceDIte, List.getElem_append_right hle]
            have hz : as.length - as.reverse.length = 0 := by simp
            simp only [hz, List.getElem_cons_zero]
            rw [subst_rename_all.1]
            refine (subst_congr.1 a _ _ fun z => ?_).trans (subst_id_all.1 a)
            simp only [Function.comp_apply, show ¬ z + as.length < as.length by omega, ↓reduceDIte]
            exact congrArg SLLTerm.var (by omega)
          · obtain ⟨m, hm⟩ : ∃ m, x - as.length = m + 1 := ⟨x - as.length - 1, by omega⟩
            have hnot1 : ¬ m + as.length < as.length := by omega
            have hnot2 : ¬ x < as.length + 1 := by omega
            simp only [h1, ↓reduceIte, hm, σa, rename, subst, hnot1, hnot2, ↓reduceDIte]
            exact congrArg SLLTerm.var (by omega)
      rwa [heq] at h2

private theorem symValSLL_closed (s : BinaryMachine.Symbol) : closedAt 0 (symValSLL s) = true :=
  hasType_closed_zero (finValSLL_hasType 3 (symToNat s))

private theorem symValSLL_occCount (s : BinaryMachine.Symbol) (x : Nat) : occCount x (symValSLL s) = 0 :=
  (hasType_occCount_and_closed.1 (finValSLL_hasType 3 (symToNat s))).1 x

/-- Step-function type `SymSLL ⊸ A ⊸ A` for symbol stacks over accumulator type `A`. -/
abbrev StepFnTy (A : SLLTy) : SLLTy := .lolli SymSLL (.lolli A A)

/-- Cell-conserving pop accumulator type `(SymSLL ⊸ A ⊸ A) ⊗ (SymSLL ⊗ (A ⊸ A))` pairing
the freed step function, popped top symbol, and remaining tail stack. -/
abbrev TapeAcc (A : SLLTy) : SLLTy := .tensor (StepFnTy A) (.tensor SymSLL (.lolli A A))

/-- Three-stack Turing configuration type in `SLL2`:
`ConfigSLL Q k := ∀α, ∀β, !^k(SymSLL ⊸ α ⊸ α) ⊸ ((α ⊸ α) ⊸ (α ⊸ α) ⊸ (α ⊸ α) ⊸ SymSLL ⊸ FinSLL Q ⊸ β) ⊸ β`. -/
def ConfigSLL (Q k : Nat) : SLLTy :=
  .forallTy (.forallTy
    (.lolli (iterBang k (StepFnTy (.tvar 1)))
      (.lolli
        (.lolli (.lolli (.tvar 1) (.tvar 1))
          (.lolli (.lolli (.tvar 1) (.tvar 1))
            (.lolli (.lolli (.tvar 1) (.tvar 1))
              (.lolli SymSLL (.lolli (FinSLL Q) (.tvar 0))))))
        (.tvar 0))))

/-- Semantic invariant for a symbol stack `stk : α ⊸ α` representing `xs : List BinaryMachine.Symbol`. -/
def RepresentsStack (P : List (Option Bool) → SLLTerm → Prop)
    (xs : List BinaryMachine.Symbol) (tags : List (Option Bool)) (stk : SLLTerm) : Prop :=
  ∀ (Inv : List BinaryMachine.Symbol → List (Option Bool) → SLLTerm → Prop),
    (∀ ys, TagRenInv (Inv ys)) →
    (∀ ys tags' f s y, P tags' f → TagWrap tags' y (Inv ys) →
      TagWrap tags' (.app (.app f (symValSLL s)) y) (Inv (s :: ys))) →
    ∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (x : SLLTerm),
      TagRen tags tags' ρ → TagWrap tags' x (Inv []) →
      TagWrap tags' (.app (rename ρ stk) x) (Inv xs)

/-- `RepresentsStack` is preserved by tag-preserving de Bruijn renamings. -/
theorem representsStack_rename {P : List (Option Bool) → SLLTerm → Prop}
    {xs : List BinaryMachine.Symbol} {tags tags' : List (Option Bool)} {ρ : Nat → Nat} {stk : SLLTerm}
    (hρ : TagRen tags tags' ρ) (h : RepresentsStack P xs tags stk) :
    RepresentsStack P xs tags' (rename ρ stk) := by
  intro Inv hI hstep tags'' ρ' x hρ' hx
  rw [rename_comp_all.1]
  exact h Inv hI hstep tags'' (ρ' ∘ ρ) x (fun i => (hρ' (ρ i)).trans (hρ i)) hx

/-- `idSLL` represents the empty symbol stack `[]`. -/
theorem representsStack_nil (P : List (Option Bool) → SLLTerm → Prop) (tags : List (Option Bool)) :
    RepresentsStack P [] tags idSLL := by
  intro Inv _ _ tags' ρ x _ hx
  rw [hasType_closed_rename (idSLL_hasType .one)]
  exact .step (idSLL_red x) hx

/-- No-op step function `idStep : SymSLL ⊸ A ⊸ A` discarding its symbol argument. -/
def idStep : SLLTerm := .lam (.lam (.app (.app (discardFin 3) (.var 1)) (.var 0)))

private theorem idStep_hasType (A : SLLTy) : HasType [] idStep (StepFnTy A) :=
  .lolliI (.lolliI (hasType_closed_app2 (discardFin_hasType 3 A)
    (.cons (.right A) (.cons (.left SymSLL) .nil))
    (.var (.tail (.head trivial))) (.var (.head (show AllNone [none] from trivial)))))

private theorem idStep_red (s : BinaryMachine.Symbol) (y : SLLTerm) :
    ReducesTo (.app (.app idStep (symValSLL s)) y) y := by
  have hd := hasType_closed_zero (discardFin_hasType 3 .one)
  have h1 := appArgs_wrapLams_red [symValSLL s, y] (.app (.app (discardFin 3) (.var 1)) (.var 0)) fun i hi => by
    have ht := idStep_hasType .one
    cases ht with | lolliI hb1 => cases hb1 with | lolliI hb2 => exact hasType_occCount_le_one hb2 i
  simp only [appArgs, wrapLams, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    substPrefix, subst, closedAt_zero_subst hd, List.length_cons, List.length_nil] at h1
  exact h1.trans (discardFin_red 3 (symToNat s) (symToNat_lt s) y)

/-- Closed stack-push combinator `pushCell : StepFnTy A ⊸ SymSLL ⊸ (A ⊸ A) ⊸ (A ⊸ A)`. -/
def pushCell : SLLTerm :=
  .lam (.lam (.lam (.lam (.app (.app (.var 3) (.var 2)) (.app (.var 1) (.var 0))))))

private theorem pushCell_hasType (A : SLLTy) :
    HasType [] pushCell (.lolli (StepFnTy A) (.lolli SymSLL (.lolli (.lolli A A) (.lolli A A)))) :=
  .lolliI (.lolliI (.lolliI (.lolliI (.lolliE
    (.cons (.right A) (.cons (.right (.lolli A A)) (.cons (.left SymSLL) (.cons (.left (StepFnTy A)) .nil))))
    (.lolliE (.cons .none (.cons .none (.cons (.right SymSLL) (.cons (.left (StepFnTy A)) .nil))))
      (.var (.tail (.tail (.tail (.head trivial)))))
      (.var (.tail (.tail (.head (show AllNone [none] from trivial))))))
    (.lolliE (.cons (.right A) (.cons (.left (.lolli A A)) (.cons .none (.cons .none .nil))))
      (.var (.tail (.head (show AllNone [none, none] from trivial))))
      (.var (.head (show AllNone [none, none, none] from trivial))))))))

private theorem pushCell_red (f sTerm stk x : SLLTerm) :
    ReducesTo (.app (.app (.app (.app pushCell f) sTerm) stk) x) (.app (.app f sTerm) (.app stk x)) := by
  have h1 := appArgs_wrapLams_red [f, sTerm, stk, x]
    (.app (.app (.var 3) (.var 2)) (.app (.var 1) (.var 0))) fun i _ => by
      have ht := pushCell_hasType .one
      cases ht with | lolliI h1 => cases h1 with | lolliI h2 => cases h2 with | lolliI h3 =>
        cases h3 with | lolliI h4 => exact hasType_occCount_le_one h4 i
  simpa [pushCell, appArgs, wrapLams, substPrefix, subst] using h1

/-- `pushCell` pushes one symbol onto a stack using a `P`-satisfying step function. -/
theorem pushCell_representsStack_cons {P : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    {xs : List BinaryMachine.Symbol} {s : BinaryMachine.Symbol} {tags : List (Option Bool)}
    {f sTerm stk : SLLTerm} (hf : P tags f) (hs : ReducesTo sTerm (symValSLL s))
    (hstk : RepresentsStack P xs tags stk) :
    RepresentsStack P (s :: xs) tags (.app (.app (.app pushCell f) sTerm) stk) := by
  intro Inv hI hstep tags' ρ x hρ hx
  simp only [rename, hasType_closed_rename (pushCell_hasType .one)]
  refine .step ((pushCell_red _ _ _ _).trans (((hs.rename ρ).trans (by
    rw [closedAt_zero_rename (symValSLL_closed s)]; exact .refl _)).appR.appL)) ?_
  exact hstep xs tags' (rename ρ f) s (.app (rename ρ stk) x) (hP tags tags' ρ f hρ hf)
    (hstk Inv hI hstep tags' ρ x hρ hx)

/-- `pushCell` with `idStep` leaves a represented stack unchanged. -/
theorem pushCell_representsStack_noop {P : List (Option Bool) → SLLTerm → Prop}
    {xs : List BinaryMachine.Symbol} {s : BinaryMachine.Symbol} {tags : List (Option Bool)}
    {f sTerm stk : SLLTerm} (hf : ReducesTo f idStep) (hs : ReducesTo sTerm (symValSLL s))
    (hstk : RepresentsStack P xs tags stk) :
    RepresentsStack P xs tags (.app (.app (.app pushCell f) sTerm) stk) := by
  intro Inv hI hstep tags' ρ x hρ hx
  simp only [rename, hasType_closed_rename (pushCell_hasType .one)]
  have hf' : ReducesTo (rename ρ f) idStep := by
    simpa [hasType_closed_rename (idStep_hasType .one)] using hf.rename ρ
  have hs' : ReducesTo (rename ρ sTerm) (symValSLL s) := by
    simpa [closedAt_zero_rename (symValSLL_closed s)] using hs.rename ρ
  refine .step ((pushCell_red _ _ _ _).trans (((hf'.appL).trans hs'.appR).appL.trans (idStep_red s _))) ?_
  exact hstk Inv hI hstep tags' ρ x hρ hx

/-- Apply a step function to the blank symbol `none`: `appNone : StepFnTy A ⊸ (A ⊸ A)`. -/
def appNone : SLLTerm := .lam (.app (.var 0) (symValSLL none))

/-- `appNone` has type `StepFnTy A ⊸ (A ⊸ A)`. -/
theorem appNone_hasType (A : SLLTy) : HasType [] appNone (.lolli (StepFnTy A) (.lolli A A)) :=
  .lolliI (.lolliE (.cons (.left (StepFnTy A)) .nil) (.var (.head trivial))
    (hasType_closed_weaken (finValSLL_hasType 3 0) trivial))

/-- Renaming-closed `EvalBangW`: `t` satisfies `EvalBangW k P` under every tag-preserving renaming. -/
def EvalBangTR (k : Nat) (P : List (Option Bool) → SLLTerm → Prop)
    (tags : List (Option Bool)) (t : SLLTerm) : Prop :=
  ∀ (tags' : List (Option Bool)) (ρ : Nat → Nat),
    TagRen tags tags' ρ → EvalBangW k P tags' (rename ρ t)

/-- Forget renaming closure from `EvalBangTR` to `EvalBangW`. -/
theorem evalBangTR_to_evalBangW {k : Nat} {P : List (Option Bool) → SLLTerm → Prop}
    {tags : List (Option Bool)} {t : SLLTerm} (h : EvalBangTR k P tags t) :
    EvalBangW k P tags t := by
  simpa [rename_id_all.1] using h tags (fun x => x) (fun _ => rfl)

/-- `EvalBangTR k P` is invariant under tag-preserving renamings. -/
theorem evalBangTR_tagRenInv (k : Nat) (P : List (Option Bool) → SLLTerm → Prop) :
    TagRenInv (EvalBangTR k P) := by
  intro tags tags' ρ t hρ h tags'' ρ' hρ'
  rw [rename_comp_all.1]
  exact h tags'' (ρ' ∘ ρ) (fun i => (hρ' (ρ i)).trans (hρ i))

/-- A bit-tagged variable satisfies `EvalBangTR k (BitVarPred b)`. -/
theorem evalBangTR_var_bit (k : Nat) (b : Bool) {tags : List (Option Bool)} {i : Nat}
    (h : (tags[i]?).join = some b) : EvalBangTR k (BitVarPred b) tags (.var i) := by
  intro tags' ρ hρ
  exact evalBangW_var_bit b k tags' (ρ i) (by rwa [hρ i])

/-- Functorial `mapBang` transport for `EvalBangTR`. -/
theorem evalBangTR_mapBang {F : SLLTerm} {A B : SLLTy}
    {P Q : List (Option Bool) → SLLTerm → Prop} (hF : HasType [] F (.lolli A B))
    (hbQ : BackClosed Q) (hstep : ∀ tags v, P tags v → Q tags (.app F v)) :
    ∀ (k : Nat) (tags : List (Option Bool)) (g : SLLTerm),
      EvalBangTR k P tags g → EvalBangTR k Q tags (.app (mapBang k F) g) := by
  intro k tags g hg tags' ρ hρ
  simp only [rename, hasType_closed_rename (mapBang_hasType hF k)]
  exact mapBang_eval hF hbQ hstep k tags' (rename ρ g) (hg tags' ρ hρ)

/-- Binary functorial `mapBang2` transport for `EvalBangTR`. -/
theorem evalBangTR_mapBang2 {F : SLLTerm} {A B C : SLLTy}
    {P₁ P₂ Q : List (Option Bool) → SLLTerm → Prop}
    (hF : HasType [] F (.lolli A (.lolli B C)))
    (hs₁ : ShiftInv P₁) (hbQ : BackClosed Q)
    (hstep : ∀ tags v₁ v₂, P₁ tags v₁ → P₂ tags v₂ → Q tags (.app (.app F v₁) v₂)) :
    ∀ (k : Nat) (tags : List (Option Bool)) (g₁ g₂ : SLLTerm),
      EvalBangTR k P₁ tags g₁ → EvalBangTR k P₂ tags g₂ →
      EvalBangTR k Q tags (.app (.app (mapBang2 k F) g₁) g₂) := by
  intro k tags g₁ g₂ hg₁ hg₂ tags' ρ hρ
  simp only [rename, hasType_closed_rename (mapBang2_hasType hF k)]
  exact mapBang2_eval hF hs₁ hbQ hstep k tags' (rename ρ g₁) (rename ρ g₂)
    (hg₁ tags' ρ hρ) (hg₂ tags' ρ hρ)

/-- Applying a `NatSLL d` clock `clk` to `mapBang d appNone g` yields `List.replicate n none`. -/
theorem representsStack_replicate_none {P : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    {d n : Nat} {clk g : SLLTerm} {tags : List (Option Bool)}
    (hclk_cl : closedAt 0 clk = true) (hclk : RepresentsNat d n clk) (hg : EvalBangTR d P tags g) :
    RepresentsStack P (List.replicate n none) tags (.app (.tApp clk) (.app (mapBang d appNone) g)) := by
  intro Inv hI hstep tags' ρ x hρ hx
  simp only [rename, closedAt_zero_rename hclk_cl, hasType_closed_rename (mapBang_hasType (appNone_hasType .one) d)]
  let Qnone : List (Option Bool) → SLLTerm → Prop :=
    fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app f (symValSLL none))
  have hsQ : ShiftInv Qnone := fun tg ext t ⟨f, hf, hr⟩ =>
    ⟨rename (· + ext.length) f, tagRenInv_to_shiftInv hP tg ext f hf,
      by simpa [rename, closedAt_zero_rename (symValSLL_closed none)] using hr.rename _⟩
  have hmap : EvalBangW d Qnone tags' (.app (mapBang d appNone) (rename ρ g)) := by
    refine mapBang_eval (appNone_hasType .one) (fun _ _ _ hr ⟨f, hf, hr2⟩ => ⟨f, hf, hr.trans hr2⟩)
      (fun tg v hv => ⟨v, hv, .single ?_⟩) d tags' (rename ρ g) (hg tags' ρ hρ)
    have hocc : occCount 0 (.app (.var 0) (symValSLL none)) ≤ 1 := by
      simp [occCount, symValSLL_occCount]
    have hsub : subst1 v (.app (.var 0) (symValSLL none)) = .app v (symValSLL none) := by
      simp [subst1, subst, closedAt_zero_subst (symValSLL_closed none)]
    exact hsub ▸ SLLStep.betaLam hocc
  refine hclk Qnone (fun i => Inv (List.replicate i none)) tags'
    (.app (mapBang d appNone) (rename ρ g)) x hsQ (fun i => hI (List.replicate i none)) hmap
    (fun i tg t y ⟨f, hf, hr⟩ hy => ?_) hx
  have h1 := hstep (List.replicate i none) tg f none y hf hy
  exact .step hr.appL (by simpa [List.replicate_succ] using h1)

/-- Cell-conserving pop-lifted step function `liftStep : StepFnTy A ⊸ StepFnTy (TapeAcc A)`:
`liftStep f s (fPrev, (sPrev, tail)) = (f, (s, pushCell fPrev sPrev tail))`. -/
def liftStep : SLLTerm :=
  .lam (.lam (.lam (.letPair (.var 0) (.letPair (.var 1)
    (.pair (.var 6) (.pair (.var 5) (.app (.app (.app pushCell (.var 2)) (.var 0)) (.var 1))))))))

/-- `liftStep` has type `StepFnTy A ⊸ StepFnTy (TapeAcc A)`. -/
theorem liftStep_hasType (A : SLLTy) :
    HasType [] liftStep (.lolli (StepFnTy A) (StepFnTy (TapeAcc A))) := by
  refine .lolliI (.lolliI (.lolliI ?_))
  refine .tensorE (.cons (.left (TapeAcc A)) (.cons (.right SymSLL) (.cons (.right (StepFnTy A)) .nil)))
    (.var (.head (show AllNone [none, none] from trivial))) ?_
  refine .tensorE (.cons (.right (StepFnTy A)) (.cons (.left (.tensor SymSLL (.lolli A A)))
      (.cons .none (.cons (.right SymSLL) (.cons (.right (StepFnTy A)) .nil)))))
    (.var (.tail (.head (show AllNone [none, none, none] from trivial)))) ?_
  refine .tensorI
    (.cons (.right SymSLL) (.cons (.right (.lolli A A)) (.cons (.right (StepFnTy A)) (.cons .none
      (.cons .none (.cons (.right SymSLL) (.cons (.left (StepFnTy A)) .nil)))))))
    (.var (.tail (.tail (.tail (.tail (.tail (.tail (.head trivial)))))))) ?_
  refine .tensorI
    (.cons (.right SymSLL) (.cons (.right (.lolli A A)) (.cons (.right (StepFnTy A)) (.cons .none
      (.cons .none (.cons (.left SymSLL) (.cons .none .nil)))))))
    (.var (.tail (.tail (.tail (.tail (.tail (.head (show AllNone [none] from trivial)))))))) ?_
  refine .lolliE
    (.cons (.left SymSLL) (.cons (.right (.lolli A A)) (.cons (.left (StepFnTy A))
      (.cons .none (.cons .none (.cons .none (.cons .none .nil)))))))
    (hasType_closed_app2 (pushCell_hasType A)
      (.cons (.right SymSLL) (.cons .none (.cons (.left (StepFnTy A))
        (.cons .none (.cons .none (.cons .none (.cons .none .nil)))))))
      (.var (.tail (.tail (.head (show AllNone [none, none, none, none] from trivial)))))
      (.var (.head (show AllNone [none, none, none, none, none, none] from trivial))))
    (.var (.tail (.head (show AllNone [none, none, none, none, none] from trivial))))

/-- Semantic invariant for an unpopped `TapeAcc` pair representing stack `xs`. -/
def PoppedPair (P : List (Option Bool) → SLLTerm → Prop)
    (xs : List BinaryMachine.Symbol) (tags : List (Option Bool)) (t : SLLTerm) : Prop :=
  ∃ fTop sTop tailStk : SLLTerm,
    t = .pair fTop (.pair sTop tailStk) ∧
    (match xs with
     | [] => ReducesTo fTop idStep ∧ ReducesTo sTop (symValSLL none) ∧ RepresentsStack P [] tags tailStk
     | s₀ :: rest => P tags fTop ∧ ReducesTo sTop (symValSLL s₀) ∧ RepresentsStack P rest tags tailStk)

private theorem poppedPair_tagRenInv {P : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    (xs : List BinaryMachine.Symbol) : TagRenInv (PoppedPair P xs) := by
  intro tags tags' ρ t hρ ⟨fTop, sTop, tailStk, ht, hspec⟩
  refine ⟨rename ρ fTop, rename ρ sTop, rename ρ tailStk, by rw [ht]; rfl, ?_⟩
  cases xs with
  | nil =>
      refine ⟨?_, ?_, representsStack_rename hρ hspec.2.2⟩
      · simpa [hasType_closed_rename (idStep_hasType .one)] using hspec.1.rename ρ
      · simpa [closedAt_zero_rename (symValSLL_closed none)] using hspec.2.1.rename ρ
  | cons s₀ rest =>
      refine ⟨hP tags tags' ρ fTop hρ hspec.1, ?_, representsStack_rename hρ hspec.2.2⟩
      simpa [closedAt_zero_rename (symValSLL_closed s₀)] using hspec.2.1.rename ρ

/-- Seed accumulator `popSeed := (idStep, (none, idSLL)) : TapeAcc A` for unpopping a stack. -/
def popSeed : SLLTerm := .pair idStep (.pair (symValSLL none) idSLL)

private theorem popSeed_hasType (A : SLLTy) : HasType [] popSeed (TapeAcc A) :=
  .tensorI .nil (idStep_hasType A) (.tensorI .nil (finValSLL_hasType 3 0) (idSLL_hasType A))

private theorem popSeed_poppedPair (P : List (Option Bool) → SLLTerm → Prop) (tags : List (Option Bool)) :
    PoppedPair P [] tags popSeed :=
  ⟨idStep, symValSLL none, idSLL, rfl, .refl _, .refl _, representsStack_nil P tags⟩

private theorem liftStep_app_red (f sTerm acc : SLLTerm) :
    ReducesTo (.app (.app (.app liftStep f) sTerm) acc)
      (.letPair acc (.letPair (.var 1)
        (.pair (rename (· + 4) f) (.pair (rename (· + 4) sTerm)
          (.app (.app (.app pushCell (.var 2)) (.var 0)) (.var 1)))))) := by
  have hpc_cl := hasType_closed_zero (pushCell_hasType .one)
  have h1 := appArgs_wrapLams_red [f, sTerm, acc]
    (.letPair (.var 0) (.letPair (.var 1)
      (.pair (.var 6) (.pair (.var 5) (.app (.app (.app pushCell (.var 2)) (.var 0)) (.var 1))))))
    fun i _ => by
      have ht := liftStep_hasType .one
      cases ht with | lolliI h1 => cases h1 with | lolliI h2 => cases h2 with | lolliI h3 =>
        exact hasType_occCount_le_one h3 i
  have hr22 : ∀ t : SLLTerm, rename (· + 2) (rename (· + 2) t) = rename (· + 4) t := fun t => by
    rw [rename_comp_all.1]
  simpa [liftStep, appArgs, wrapLams, substPrefix, subst, liftSubst, rename, closedAt_zero_subst hpc_cl, hr22] using h1

private theorem liftStep_preserves_poppedPair {P : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    (ys : List BinaryMachine.Symbol) (tags : List (Option Bool)) (f acc : SLLTerm) (s : BinaryMachine.Symbol)
    (hf : P tags f) (hacc : TagWrap tags acc (PoppedPair P ys)) :
    TagWrap tags (.app (.app (.app liftStep f) (symValSLL s)) acc) (PoppedPair P (s :: ys)) := by
  have hpc_cl := hasType_closed_zero (pushCell_hasType .one)
  have hs_cl := symValSLL_closed s
  refine .step (liftStep_app_red f (symValSLL s) acc) ?_
  refine tagWrap_bind_letPair hacc fun tags' ρ s' hρ ⟨fPrev, sPrev, tailPrev, hs', hspec⟩ => ?_
  rw [hs']
  have hren_f : rename (liftRen 2 (liftRen 2 ρ)) (rename (· + 4) f) = rename (· + 4) (rename ρ f) := by
    rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
    simp only [Function.comp_apply, liftRen, show ¬ z + 4 < 2 by omega,
      show ¬ z + 4 - 2 < 2 by omega, ↓reduceIte, show z + 4 - 2 - 2 = z by omega]; omega
  simp only [rename, closedAt_zero_rename hs_cl, closedAt_zero_rename hpc_cl, liftRen, hren_f]
  simp only [show (1 : Nat) < 2 by decide, show (0 : Nat) < 2 by decide,
    show ¬ (2 : Nat) < 2 by decide, Nat.sub_self, ↓reduceIte, Nat.add_zero]
  have hocc1 : occCount 0 (.letPair (.var 1) (.pair (rename (· + 4) (rename ρ f))
      (.pair (symValSLL s) (.app (.app (.app pushCell (.var 2)) (.var 0)) (.var 1))))) ≤ 1 ∧
      occCount 1 (.letPair (.var 1) (.pair (rename (· + 4) (rename ρ f))
      (.pair (symValSLL s) (.app (.app (.app pushCell (.var 2)) (.var 0)) (.var 1))))) ≤ 1 := by
    simp [occCount, occCount_rename_add_zero 4 _ 2 (by omega), occCount_rename_add_zero 4 _ 3 (by omega),
      symValSLL_occCount, (hasType_occCount_and_closed.1 (pushCell_hasType .one)).1, ctxSlotWeight]
  have hsub1 : subst2 fPrev (.pair sPrev tailPrev) (.letPair (.var 1) (.pair (rename (· + 4) (rename ρ f))
      (.pair (symValSLL s) (.app (.app (.app pushCell (.var 2)) (.var 0)) (.var 1))))) =
      .letPair (.pair sPrev tailPrev) (.pair (rename (· + 2) (rename ρ f))
        (.pair (symValSLL s) (.app (.app (.app pushCell (rename (· + 2) fPrev)) (.var 0)) (.var 1)))) := by
    have hk : ∀ σ : Nat → SLLTerm, (∀ z, σ (z + 2) = .var z) →
        subst (liftSubst 2 σ) (rename (· + 4) (rename ρ f)) = rename (· + 2) (rename ρ f) := by
      intro σ hσ; rw [subst_rename_all.1]; conv_rhs => rw [rename_eq_subst.1]
      apply subst_congr.1; intro z
      simp only [Function.comp_apply, liftSubst, show ¬ z + 4 < 2 by omega, ↓reduceIte,
        show z + 4 - 2 = z + 2 by omega, hσ z, rename]
    dsimp only [subst2, subst]
    rw [hk _ (fun _ => rfl), closedAt_zero_subst hs_cl, closedAt_zero_subst hpc_cl]; simp [liftSubst]
  refine .step (.single (hsub1 ▸ SLLStep.betaPair hocc1.1 hocc1.2)) ?_
  have hocc2 : occCount 0 (.pair (rename (· + 2) (rename ρ f))
      (.pair (symValSLL s) (.app (.app (.app pushCell (rename (· + 2) fPrev)) (.var 0)) (.var 1)))) ≤ 1 ∧
      occCount 1 (.pair (rename (· + 2) (rename ρ f))
      (.pair (symValSLL s) (.app (.app (.app pushCell (rename (· + 2) fPrev)) (.var 0)) (.var 1)))) ≤ 1 := by
    simp [occCount, occCount_rename_add_zero 2 _ 0 (by omega), occCount_rename_add_zero 2 _ 1 (by omega),
      symValSLL_occCount, (hasType_occCount_and_closed.1 (pushCell_hasType .one)).1, ctxSlotWeight]
  have hsub2 : subst2 sPrev tailPrev (.pair (rename (· + 2) (rename ρ f))
      (.pair (symValSLL s) (.app (.app (.app pushCell (rename (· + 2) fPrev)) (.var 0)) (.var 1)))) =
      .pair (rename ρ f) (.pair (symValSLL s) (.app (.app (.app pushCell fPrev) sPrev) tailPrev)) := by
    have hk : ∀ (σ : Nat → SLLTerm), (∀ z, σ (z + 2) = .var z) → ∀ t : SLLTerm, subst σ (rename (· + 2) t) = t := by
      intro σ hσ t; rw [subst_rename_all.1]; exact (subst_congr.1 t _ .var hσ).trans (subst_id_all.1 t)
    dsimp only [subst2, subst]
    rw [hk _ (fun _ => rfl) _, hk _ (fun _ => rfl) _, closedAt_zero_subst hs_cl, closedAt_zero_subst hpc_cl]
  refine .step (.single (hsub2 ▸ SLLStep.betaPair hocc2.1 hocc2.2)) (.base ?_)
  refine ⟨rename ρ f, symValSLL s, .app (.app (.app pushCell fPrev) sPrev) tailPrev, rfl,
    hP tags tags' ρ f hρ hf, .refl _, ?_⟩
  cases ys with
  | nil => exact pushCell_representsStack_noop hspec.1 hspec.2.1 hspec.2.2
  | cons y₀ rest => exact pushCell_representsStack_cons hP hspec.1 hspec.2.1 hspec.2.2

private theorem representsStack_unpop {P : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    {xs : List BinaryMachine.Symbol} {tags : List (Option Bool)} {stk : SLLTerm}
    (hstk : RepresentsStack (fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app liftStep f)) xs tags stk) :
    TagWrap tags (.app stk popSeed) (PoppedPair P xs) := by
  have h := hstk (PoppedPair P) (poppedPair_tagRenInv hP)
    (fun ys tg t s y ⟨f, hf, hr⟩ hy =>
      .step (hr.appL.appL) (liftStep_preserves_poppedPair hP ys tg f y s hf hy))
    tags (fun x => x) popSeed (fun _ => rfl) (.base (popSeed_poppedPair P tags))
  simpa [rename_id_all.1] using h

/-- Continuation type `((A ⊸ A) ⊸ (A ⊸ A) ⊸ (A ⊸ A) ⊸ SymSLL ⊸ FinSLL Q ⊸ B)` inside `ConfigSLL`. -/
abbrev ConfigContTy (Q : Nat) (A B : SLLTy) : SLLTy :=
  .lolli (.lolli A A) (.lolli (.lolli A A) (.lolli (.lolli A A) (.lolli SymSLL (.lolli (FinSLL Q) B))))

/-- Ten-argument action handler type consuming popped `(fL, sL, tL, fR, sR, tR, fO, sO, tO)` and `K`. -/
abbrev ActionFnTy (Q : Nat) (A B : SLLTy) : SLLTy :=
  .lolli (StepFnTy A) (.lolli SymSLL (.lolli (.lolli A A)
    (.lolli (StepFnTy A) (.lolli SymSLL (.lolli (.lolli A A)
      (.lolli (StepFnTy A) (.lolli SymSLL (.lolli (.lolli A A)
        (.lolli (ConfigContTy Q A B) B)))))))))

/-- Abstract 3-stack configuration state `(q, L, head, R, Out)`. -/
abbrev ConfigState :=
  Nat × List BinaryMachine.Symbol × BinaryMachine.Symbol ×
    List BinaryMachine.Symbol × List BinaryMachine.Symbol

/-- Semantic invariant for a closed three-stack configuration `cfg : ConfigSLL Q k`. -/
def RepresentsConfig (Q k : Nat) (st : ConfigState) (cfg : SLLTerm) : Prop :=
  ∀ (P Res : List (Option Bool) → SLLTerm → Prop)
    (tags : List (Option Bool)) (g K : SLLTerm),
    TagRenInv P → TagRenInv Res →
    EvalBangTR k P tags g →
    (∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (tL tR tO tH tQ : SLLTerm),
      TagRen tags tags' ρ →
      RepresentsStack P st.2.1 tags' tL →
      RepresentsStack P st.2.2.2.1 tags' tR →
      RepresentsStack P st.2.2.2.2 tags' tO →
      ReducesTo tH (symValSLL st.2.2.1) →
      ReducesTo tQ (finValSLL Q st.1) →
      TagWrap tags' (.app (.app (.app (.app (.app (rename ρ K) tL) tR) tO) tH) tQ) Res) →
    TagWrap tags (.app (.app (.tApp (.tApp cfg)) g) K) Res

/-- Backward reduction closure of `RepresentsConfig`. -/
theorem representsConfig_back {Q k : Nat} {st : ConfigState} {c₁ c₂ : SLLTerm}
    (hr : ReducesTo c₁ c₂) (h : RepresentsConfig Q k st c₂) : RepresentsConfig Q k st c₁ :=
  fun P Res tags g K hP hR hg hK => .step ((((hr.tApp).tApp).appL).appL) (h P Res tags g K hP hR hg hK)

/-- Single-stack unpop combinator: passes `(fTop, sTop, tailStk)` from `stk popSeed` to `k`. -/
def unpopOne : SLLTerm :=
  .lam (.lam (.letPair (.app (.var 1) popSeed) (.letPair (.var 1)
    (.app (.app (.app (.var 4) (.var 2)) (.var 0)) (.var 1)))))

/-- `unpopOne` unpops a `TapeAcc` stack and passes `(fTop, sTop, tailStk)` to its continuation. -/
theorem unpopOne_hasType (A C : SLLTy) :
    HasType [] unpopOne (.lolli (.lolli (TapeAcc A) (TapeAcc A))
      (.lolli (.lolli (StepFnTy A) (.lolli SymSLL (.lolli (.lolli A A) C))) C)) := by
  let K3 := SLLTy.lolli (StepFnTy A) (.lolli SymSLL (.lolli (.lolli A A) C))
  refine .lolliI (.lolliI (.tensorE (.cons (.right K3) (.cons (.left (.lolli (TapeAcc A) (TapeAcc A))) .nil))
    (.lolliE (.cons .none (.cons (.left (.lolli (TapeAcc A) (TapeAcc A))) .nil))
      (.var (.tail (.head trivial))) (hasType_closed_weaken (popSeed_hasType A) (show AllNone [none,
        none] from trivial))) ?_))
  refine .tensorE (.cons (.right (StepFnTy A)) (.cons (.left (.tensor SymSLL (.lolli A A)))
      (.cons (.right K3) (.cons .none .nil))))
    (.var (.tail (.head (show AllNone [none, none] from trivial)))) ?_
  refine .lolliE (.cons (.left SymSLL) (.cons (.right (.lolli A A)) (.cons (.left (StepFnTy A))
      (.cons .none (.cons (.left K3) (.cons .none .nil))))))
    (.lolliE (.cons (.right SymSLL) (.cons .none (.cons (.left (StepFnTy A))
        (.cons .none (.cons (.left K3) (.cons .none .nil))))))
      (.lolliE (.cons .none (.cons .none (.cons (.right (StepFnTy A))
          (.cons .none (.cons (.left K3) (.cons .none .nil))))))
        (.var (.tail (.tail (.tail (.tail (.head (show AllNone [none] from trivial)))))))
        (.var (.tail (.tail (.head (show AllNone [none, none, none] from trivial))))))
      (.var (.head (show AllNone [none, none, none, none, none] from trivial))))
    (.var (.tail (.head (show AllNone [none, none, none, none] from trivial))))

/-- Semantic specification of `unpopOne` on a pop-lifted represented stack. -/
theorem unpopOne_spec {P Res : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    {xs : List BinaryMachine.Symbol} {tags : List (Option Bool)} {stk k : SLLTerm}
    (hstk : RepresentsStack (fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app liftStep f)) xs tags stk)
    (hk : ∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (fTop sTop tailStk : SLLTerm),
      TagRen tags tags' ρ →
      (match xs with
       | [] => ReducesTo fTop idStep ∧ ReducesTo sTop (symValSLL none) ∧ RepresentsStack P [] tags' tailStk
       | s₀ :: rest => P tags' fTop ∧ ReducesTo sTop (symValSLL s₀) ∧ RepresentsStack P rest tags' tailStk) →
      TagWrap tags' (.app (.app (.app (rename ρ k) fTop) sTop) tailStk) Res) :
    TagWrap tags (.app (.app unpopOne stk) k) Res := by
  have hps_cl := hasType_closed_zero (popSeed_hasType .one)
  have h1 := appArgs_wrapLams_red [stk, k] (.letPair (.app (.var 1) popSeed) (.letPair (.var 1)
    (.app (.app (.app (.var 4) (.var 2)) (.var 0)) (.var 1)))) fun i _ => by
      have ht := unpopOne_hasType .one .one
      cases ht with | lolliI hb1 => cases hb1 with | lolliI hb2 => exact hasType_occCount_le_one hb2 i
  have hr22 : rename (· + 2) (rename (· + 2) k) = rename (· + 4) k := by rw [rename_comp_all.1]
  have hred : ReducesTo (.app (.app unpopOne stk) k)
      (.letPair (.app stk popSeed) (.letPair (.var 1) (.app (.app (.app (rename (· + 4) k) (.var 2)) (.var 0)) (.var
        1)))) := by
    simpa [unpopOne, appArgs, wrapLams, substPrefix, subst, liftSubst, rename, closedAt_zero_subst hps_cl,
      hr22] using h1
  refine .step hred ?_
  refine tagWrap_bind_letPair (representsStack_unpop hP hstk) fun tags' ρ s' hρ ⟨fTop, sTop, tailStk, hs', hspec⟩ => ?_
  rw [hs']
  have hren_k : rename (liftRen 2 (liftRen 2 ρ)) (rename (· + 4) k) = rename (· + 4) (rename ρ k) := by
    rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
    simp only [Function.comp_apply, liftRen, show ¬ z + 4 < 2 by omega,
      show ¬ z + 4 - 2 < 2 by omega, ↓reduceIte, show z + 4 - 2 - 2 = z by omega]; omega
  simp only [rename, liftRen, hren_k, show (1 : Nat) < 2 by decide, show (0 : Nat) < 2 by decide,
    show ¬ (2 : Nat) < 2 by decide, Nat.sub_self, ↓reduceIte, Nat.add_zero]
  have hocc1 : occCount 0 (.letPair (.var 1) (.app (.app (.app (rename (· + 4) (rename ρ k)) (.var 2)) (.var 0)) (.var
    1))) ≤ 1 ∧
      occCount 1 (.letPair (.var 1)
        (.app (.app (.app (rename (· + 4) (rename ρ k)) (.var 2)) (.var 0)) (.var 1))) ≤ 1 :=
        by
    simp [occCount, occCount_rename_add_zero 4 _ 2 (by omega), occCount_rename_add_zero 4 _ 3 (by omega)]
  have hsub1 : subst2 fTop (.pair sTop tailStk)
      (.letPair (.var 1) (.app (.app (.app (rename (· + 4) (rename ρ k)) (.var 2)) (.var 0)) (.var 1))) =
      .letPair (.pair sTop tailStk) (.app (.app (.app (rename (· + 2) (rename ρ k)) (rename (· + 2) fTop)) (.var 0))
        (.var 1)) := by
    have hk4 : ∀ σ : Nat → SLLTerm, (∀ z, σ (z + 2) = .var z) →
        subst (liftSubst 2 σ) (rename (· + 4) (rename ρ k)) = rename (· + 2) (rename ρ k) := by
      intro σ hσ; rw [subst_rename_all.1]; conv_rhs => rw [rename_eq_subst.1]
      apply subst_congr.1; intro z
      simp only [Function.comp_apply, liftSubst, show ¬ z + 4 < 2 by omega, ↓reduceIte,
        show z + 4 - 2 = z + 2 by omega, hσ z, rename]
    dsimp only [subst2, subst]; rw [hk4 _ (fun _ => rfl)]; simp [liftSubst]
  refine .step (.single (hsub1 ▸ SLLStep.betaPair hocc1.1 hocc1.2)) ?_
  have hocc2 : occCount 0 (.app (.app (.app (rename (· + 2) (rename ρ k)) (rename (· + 2) fTop)) (.var 0)) (.var 1)) ≤
    1 ∧
      occCount 1 (.app (.app (.app (rename (· + 2) (rename ρ k)) (rename (· + 2) fTop)) (.var 0)) (.var 1)) ≤ 1 := by
    simp [occCount, occCount_rename_add_zero 2 _ 0 (by omega), occCount_rename_add_zero 2 _ 1 (by omega)]
  have hsub2 : subst2 sTop tailStk
      (.app (.app (.app (rename (· + 2) (rename ρ k)) (rename (· + 2) fTop)) (.var 0)) (.var 1)) =
      .app (.app (.app (rename ρ k) fTop) sTop) tailStk := by
    have hk2 : ∀ σ : Nat → SLLTerm, (∀ z, σ (z + 2) = .var z) → ∀ t : SLLTerm, subst σ (rename (· + 2) t) = t := by
      intro σ hσ t; rw [subst_rename_all.1]; exact (subst_congr.1 t _ .var hσ).trans (subst_id_all.1 t)
    dsimp only [subst2, subst]; rw [hk2 _ (fun _ => rfl) _, hk2 _ (fun _ => rfl) _]
  refine .step (.single (hsub2 ▸ SLLStep.betaPair hocc2.1 hocc2.2)) ?_
  cases xs <;> exact hk tags' ρ fTop sTop tailStk hρ hspec

/-- Seven-action transition algebra for cell-conserving 3-stack `ConfigSLL` updates. -/
inductive ConfigAction (Q : Nat) where
  | write (s' : BinaryMachine.Symbol) (q' : Nat) (hq : q' < max 1 Q)
  | moveLeft (q' : Nat) (hq : q' < max 1 Q)
  | moveRight (q' : Nat) (hq : q' < max 1 Q)
  | pushInput (b : Bool) (q' : Nat) (hq : q' < max 1 Q)
  | sweep (sOut : BinaryMachine.Symbol) (q' : Nat) (hq : q' < max 1 Q)
  | clearLeft (q' : Nat) (hq : q' < max 1 Q)
  | revOut (q' : Nat) (hq : q' < max 1 Q)

/-- Exact state-transition semantics of `ConfigAction Q` on a 3-stack `ConfigState`. -/
def evalConfigAction {Q : Nat} (s : BinaryMachine.Symbol) : ConfigAction Q → ConfigState → ConfigState
  | .write s' q' _, (_, L, _, R, Out) => (q', L, s', R, Out)
  | .moveLeft q' _, (_, L, _, R, Out) =>
      match L with
      | [] => (q', [], none, R, Out)
      | l₀ :: L' => (q', L', l₀, s :: R, Out)
  | .moveRight q' _, (_, L, _, R, Out) =>
      match R with
      | [] => (q', L, none, [], Out)
      | r₀ :: R' => (q', s :: L, r₀, R', Out)
  | .pushInput b q' _, (_, L, _, R, Out) =>
      match L with
      | [] => (q', [], some b, R, Out)
      | _ :: L' => (q', L', some b, s :: R, Out)
  | .sweep sOut q' _, (_, L, _, R, Out) =>
      match R with
      | [] => (q', L, none, [], Out)
      | r₀ :: R' => (q', L, r₀, R', sOut :: Out)
  | .clearLeft q' _, (_, L, _, R, Out) =>
      match L with
      | [] => (q', [], s, R, Out)
      | _ :: L' => (q', L', s, none :: R, Out)
  | .revOut q' _, (_, L, _, R, Out) =>
      match Out with
      | [] => (q', L, s, R, [])
      | o₀ :: Out' => (q', o₀ :: L, s, R, Out')

/-- Closed `SLL2` term `applyConfigAction Q s act : ActionFnTy Q A B` implementing `act`
given the statically known head symbol `s`. -/
def applyConfigAction (Q : Nat) (s : BinaryMachine.Symbol) (act : ConfigAction Q) : SLLTerm :=
  let reL := SLLTerm.app (.app (.app pushCell (.var 9)) (.var 8)) (.var 7)
  let reR := SLLTerm.app (.app (.app pushCell (.var 6)) (.var 5)) (.var 4)
  let reO := SLLTerm.app (.app (.app pushCell (.var 3)) (.var 2)) (.var 1)
  let body := match act with
    | .write s' q' _ => .app (.app (.app (.app (.app (.var 0) reL) reR) reO) (symValSLL s')) (finValSLL Q q')
    | .moveLeft q' _ =>
        .app (.app (.app (.app (.app (.var 0) (.var 7)) (.app (.app (.app pushCell (.var 9)) (symValSLL s)) reR)) reO)
          (.var 8)) (finValSLL Q q')
    | .moveRight q' _ =>
        .app (.app (.app (.app (.app (.var 0) (.app (.app (.app pushCell (.var 6)) (symValSLL s)) reL)) (.var 4)) reO)
          (.var 5)) (finValSLL Q q')
    | .pushInput b q' _ =>
        .app (.app (discardFin 3) (.var 8))
          (.app (.app (.app (.app (.app (.var 0) (.var 7)) (.app (.app (.app pushCell (.var 9)) (symValSLL s)) reR))
            reO)
            (symValSLL (some b))) (finValSLL Q q'))
    | .sweep sOut q' _ =>
        .app (.app (.app (.app (.app (.var 0) reL) (.var 4)) (.app (.app (.app pushCell (.var 6)) (symValSLL sOut))
          reO))
          (.var 5)) (finValSLL Q q')
    | .clearLeft q' _ =>
        .app (.app (discardFin 3) (.var 8))
          (.app (.app (.app (.app (.app (.var 0) (.var 7)) (.app (.app (.app pushCell (.var 9)) (symValSLL none)) reR))
            reO)
            (symValSLL s)) (finValSLL Q q'))
    | .revOut q' _ =>
        .app (.app (.app (.app (.app (.var 0) (.app (.app (.app pushCell (.var 3)) (.var 2)) reL)) reR) (.var 1))
          (symValSLL s)) (finValSLL Q q')
  wrapLams 10 body

/-- Restrict linear context `Γ` to slots selected by Boolean mask `m`. -/
def maskCtx (Γ : LinCtx) (m : Nat → Bool) : LinCtx :=
  match Γ with
  | [] => []
  | o :: rest => (if m 0 then o else none) :: maskCtx rest (fun i => m (i + 1))

/-- Partitioning a Boolean mask over `Γ` induces a valid `CtxSplit`. -/
theorem ctxSplit_mask :
    ∀ (Γ : LinCtx) (m₁ m₂ m : Nat → Bool),
      (∀ i < Γ.length, m₁ i = true → m₂ i = false) →
      (∀ i < Γ.length, (m₁ i || m₂ i) = m i) →
      CtxSplit (maskCtx Γ m₁) (maskCtx Γ m₂) (maskCtx Γ m)
  | [], _, _, _, _, _ => .nil
  | o :: rest, m₁, m₂, m, hdisj, hunion => by
      have h0d := hdisj 0 (Nat.zero_lt_succ _)
      have h0u := hunion 0 (Nat.zero_lt_succ _)
      have htl := ctxSplit_mask rest (fun i => m₁ (i + 1)) (fun i => m₂ (i + 1)) (fun i => m (i + 1))
        (fun i hi => hdisj (i + 1) (Nat.succ_lt_succ hi)) (fun i hi => hunion (i + 1) (Nat.succ_lt_succ hi))
      refine .cons ?_ htl
      cases o with
      | none => simp only [ite_self]; exact .none
      | some A =>
          cases hm1 : m₁ 0 <;> cases hm2 : m₂ 0 <;> simp_all
          · exact .none
          · exact .right A
          · exact .left A

/-- A single-bit mask selecting slot `i` with `Γ[i]? = some (some A)` types `.var i : A`. -/
theorem hasType_mask_var :
    ∀ (Γ : LinCtx) (m : Nat → Bool) (i : Nat) (A : SLLTy),
      Γ[i]? = some (some A) → (∀ j < Γ.length, m j = (j == i)) →
      HasType (maskCtx Γ m) (.var i) A
  | [], _, i, _, hget, _ => by simp at hget
  | o :: rest, m, 0, A, hget, hm => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      have hm0 : m 0 = true := by simpa using hm 0 (Nat.zero_lt_succ _)
      have hall : AllNone (maskCtx rest (fun j => m (j + 1))) := by
        have aux : ∀ (Δ : LinCtx) (f : Nat → Bool), (∀ j < Δ.length, f j = false) → AllNone (maskCtx Δ f) := by
          intro Δ; induction Δ with
          | nil => intros; trivial
          | cons _ _ ih =>
              intro f hf
              simp only [maskCtx, hf 0 (Nat.zero_lt_succ _), Bool.false_eq_true, ↓reduceIte]
              exact ih _ fun j hj => hf (j + 1) (Nat.succ_lt_succ hj)
        exact aux rest _ fun j hj => by simpa using hm (j + 1) (Nat.succ_lt_succ hj)
      simpa [maskCtx, hm0] using HasType.var (.head hall)
  | o :: rest, m, i + 1, A, hget, hm => by
      have hm0 : m 0 = false := by simpa using hm 0 (Nat.zero_lt_succ _)
      have ih := hasType_mask_var rest (fun j => m (j + 1)) i A hget fun j hj => by
        simpa [Nat.succ_eq_add_one] using hm (j + 1) (Nat.succ_lt_succ hj)
      cases ih with
      | var hs => simpa [maskCtx, hm0] using HasType.var (.tail hs)

/-- Mask-based typing rule for `pushCell f s stk`. -/
private theorem hasType_mask_push {Γ : LinCtx} {m₁ m₂ m₃ m : Nat → Bool} {A : SLLTy} {f s stk : SLLTerm}
    (h12 : ∀ i < Γ.length, m₁ i = true → m₂ i = false)
    (h12_3 : ∀ i < Γ.length, (m₁ i || m₂ i) = true → m₃ i = false)
    (hu : ∀ i < Γ.length, ((m₁ i || m₂ i) || m₃ i) = m i)
    (hf : HasType (maskCtx Γ m₁) f (StepFnTy A)) (hs : HasType (maskCtx Γ m₂) s SymSLL)
    (hstk : HasType (maskCtx Γ m₃) stk (.lolli A A)) :
    HasType (maskCtx Γ m) (.app (.app (.app pushCell f) s) stk) (.lolli A A) :=
  .lolliE (ctxSplit_mask Γ (fun i => m₁ i || m₂ i) m₃ m h12_3 hu)
    (hasType_closed_app2 (pushCell_hasType A) (ctxSplit_mask Γ m₁ m₂ (fun i => m₁ i || m₂ i) h12 (fun _ _ => rfl)) hf
      hs)
    hstk

/-- Empty-mask weakening for closed terms. -/
theorem hasType_mask_closed {Γ : LinCtx} {t : SLLTerm} {A : SLLTy}
    (ht : HasType [] t A) : HasType (maskCtx Γ (fun _ => false)) t A := by
  have hall : AllNone (maskCtx Γ (fun _ => false)) := by
    induction Γ with | nil => trivial | cons _ _ ih => exact ih
  exact hasType_closed_weaken ht hall

/-- The all-true mask leaves `Γ` unchanged. -/
theorem maskCtx_allTrue : ∀ Γ : LinCtx, maskCtx Γ (fun _ => true) = Γ
  | [] => rfl
  | _ :: rest => congrArg (_ :: ·) (maskCtx_allTrue rest)

private theorem hasType_mask_K5 {Γ : LinCtx} {mL mR mO mH m : Nat → Bool} {Q : Nat} {A B : SLLTy}
    {tL tR tO tH : SLLTerm} {q' : Nat}
    (hK : Γ[0]? = some (some (ConfigContTy Q A B)))
    (hdL : ∀ i < Γ.length, (i == 0) = true → mL i = false)
    (hdR : ∀ i < Γ.length, ((i == 0) || mL i) = true → mR i = false)
    (hdO : ∀ i < Γ.length, (((i == 0) || mL i) || mR i) = true → mO i = false)
    (hdH : ∀ i < Γ.length, ((((i == 0) || mL i) || mR i) || mO i) = true → mH i = false)
    (hu : ∀ i < Γ.length, (((((i == 0) || mL i) || mR i) || mO i) || mH i) = m i)
    (htL : HasType (maskCtx Γ mL) tL (.lolli A A)) (htR : HasType (maskCtx Γ mR) tR (.lolli A A))
    (htO : HasType (maskCtx Γ mO) tO (.lolli A A)) (htH : HasType (maskCtx Γ mH) tH SymSLL) :
    HasType (maskCtx Γ m) (.app (.app (.app (.app (.app (.var 0) tL) tR) tO) tH) (finValSLL Q q')) B := by
  have h1 := HasType.lolliE (ctxSplit_mask Γ (· == 0) mL (fun i => (i == 0) || mL i) hdL (fun _ _ => rfl))
    (hasType_mask_var Γ (· == 0) 0 (ConfigContTy Q A B) hK (fun _ _ => rfl)) htL
  have h2 := HasType.lolliE (ctxSplit_mask Γ _ mR (fun i => ((i == 0) || mL i) || mR i) hdR (fun _ _ => rfl)) h1 htR
  have h3 := HasType.lolliE (ctxSplit_mask Γ _ mO (fun i => (((i == 0) || mL i) || mR i) || mO i) hdO (fun _ _ => rfl))
    h2 htO
  have h4 := HasType.lolliE (ctxSplit_mask Γ _ mH m hdH hu) h3 htH
  exact .lolliE (ctxSplit_mask Γ m (fun _ => false) m (fun _ _ _ => rfl) (fun _ _ => Bool.or_false _))
    h4 (hasType_mask_closed (finValSLL_hasType Q q'))

/-- Every `applyConfigAction Q s act` is closed of type `ActionFnTy Q A B`. -/
theorem applyConfigAction_hasType (Q : Nat) (s : BinaryMachine.Symbol) (act : ConfigAction Q) (A B : SLLTy) :
    HasType [] (applyConfigAction Q s act) (ActionFnTy Q A B) := by
  let Γ : LinCtx := [some (ConfigContTy Q A B), some (.lolli A A), some SymSLL, some (StepFnTy A),
    some (.lolli A A), some SymSLL, some (StepFnTy A), some (.lolli A A), some SymSLL, some (StepFnTy A)]
  have h10 : Γ.length = 10 := rfl
  let v9 := hasType_mask_var Γ (· == 9) 9 (StepFnTy A) rfl (fun _ _ => rfl)
  let v8 := hasType_mask_var Γ (· == 8) 8 SymSLL rfl (fun _ _ => rfl)
  let v7 := hasType_mask_var Γ (· == 7) 7 (.lolli A A) rfl (fun _ _ => rfl)
  let v6 := hasType_mask_var Γ (· == 6) 6 (StepFnTy A) rfl (fun _ _ => rfl)
  let v5 := hasType_mask_var Γ (· == 5) 5 SymSLL rfl (fun _ _ => rfl)
  let v4 := hasType_mask_var Γ (· == 4) 4 (.lolli A A) rfl (fun _ _ => rfl)
  let v3 := hasType_mask_var Γ (· == 3) 3 (StepFnTy A) rfl (fun _ _ => rfl)
  let v2 := hasType_mask_var Γ (· == 2) 2 SymSLL rfl (fun _ _ => rfl)
  let v1 := hasType_mask_var Γ (· == 1) 1 (.lolli A A) rfl (fun _ _ => rfl)
  let reL := hasType_mask_push (m := fun i => i == 9 || i == 8 || i == 7)
    (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v9 v8 v7
  let reR := hasType_mask_push (m := fun i => i == 6 || i == 5 || i == 4)
    (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v6 v5 v4
  let reO := hasType_mask_push (m := fun i => i == 3 || i == 2 || i == 1)
    (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v3 v2 v1
  refine .lolliI (.lolliI (.lolliI (.lolliI (.lolliI (.lolliI (.lolliI (.lolliI (.lolliI (.lolliI ?_)))))))))
  change HasType Γ _ B; rw [← maskCtx_allTrue Γ]
  cases act with
  | write s' q' _ =>
      exact hasType_mask_K5 (q' := q') rfl (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide)
        (by rw [h10]; decide) (by rw [h10]; decide) reL reR reO (hasType_mask_closed (finValSLL_hasType 3 (symToNat
          s')))
  | moveLeft q' _ =>
      have hpR := hasType_mask_push (m := fun i => i == 9 || i == 6 || i == 5 || i == 4)
        (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v9
        (hasType_mask_closed (finValSLL_hasType 3 (symToNat s))) reR
      exact hasType_mask_K5 (q' := q') rfl (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide)
        (by rw [h10]; decide) (by rw [h10]; decide) v7 hpR reO v8
  | moveRight q' _ =>
      have hpL := hasType_mask_push (m := fun i => i == 6 || i == 9 || i == 8 || i == 7)
        (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v6
        (hasType_mask_closed (finValSLL_hasType 3 (symToNat s))) reL
      exact hasType_mask_K5 (q' := q') rfl (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide)
        (by rw [h10]; decide) (by rw [h10]; decide) hpL v4 reO v5
  | pushInput b q' _ =>
      have hpR := hasType_mask_push (m := fun i => i == 9 || i == 6 || i == 5 || i == 4)
        (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v9
        (hasType_mask_closed (finValSLL_hasType 3 (symToNat s))) reR
      have hk := hasType_mask_K5 (q' := q') (m := fun i => !(i == 8)) rfl (by rw [h10]; decide) (by rw [h10]; decide)
        (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v7 hpR reO
        (hasType_mask_closed (finValSLL_hasType 3 (symToNat (some b))))
      exact hasType_closed_app2 (discardFin_hasType 3 B)
        (ctxSplit_mask Γ (· == 8) (fun i => !(i == 8)) _ (by rw [h10]; decide) (by rw [h10]; decide)) v8 hk
  | sweep sOut q' _ =>
      have hpO := hasType_mask_push (m := fun i => i == 6 || i == 3 || i == 2 || i == 1)
        (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v6
        (hasType_mask_closed (finValSLL_hasType 3 (symToNat sOut))) reO
      exact hasType_mask_K5 (q' := q') rfl (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide)
        (by rw [h10]; decide) (by rw [h10]; decide) reL v4 hpO v5
  | clearLeft q' _ =>
      have hpR := hasType_mask_push (m := fun i => i == 9 || i == 6 || i == 5 || i == 4)
        (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v9
        (hasType_mask_closed (finValSLL_hasType 3 0)) reR
      have hk := hasType_mask_K5 (q' := q') (m := fun i => !(i == 8)) rfl (by rw [h10]; decide) (by rw [h10]; decide)
        (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v7 hpR reO
        (hasType_mask_closed (finValSLL_hasType 3 (symToNat s)))
      exact hasType_closed_app2 (discardFin_hasType 3 B)
        (ctxSplit_mask Γ (· == 8) (fun i => !(i == 8)) _ (by rw [h10]; decide) (by rw [h10]; decide)) v8 hk
  | revOut q' _ =>
      have hpL := hasType_mask_push (m := fun i => i == 3 || i == 2 || i == 9 || i == 8 || i == 7)
        (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide) v3 v2 reL
      exact hasType_mask_K5 (q' := q') rfl (by rw [h10]; decide) (by rw [h10]; decide) (by rw [h10]; decide)
        (by rw [h10]; decide) (by rw [h10]; decide) hpL reR v1 (hasType_mask_closed (finValSLL_hasType 3 (symToNat s)))

end PNP.SoftLinearLogic
