/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.DualLightAffineNormalization
import PNP.HeytingFPBinaryBridge

/-!
# Dual Light Affine Logic (`DLAL`): Soundness Core (Words & Type-Erased Normalizer)

This module defines polynomial-time word representation, decoding, and computability in Dual Light
Affine Logic (`DLAL`, following Baillot & Terui, *LICS 2004* / *Information & Computation*
207(1):41–62, 2009), proves exact correspondence between `DLALTerm` reduction and type-erased
`DLALSkel` reduction via stratified two-phase depth-0 normalization plus recursive box normalization,
and establishes explicit polynomial size and index bounds for the stratified normalizer:

1. **Binary Words & Computability (`WordDLALAt`, `encodeDLALWord`, `decodeDLALWord`,
   `InDLALComputable`):** Intuitionistic Church binary words in `∀ α. (α ⊸ α) ⇒ (α ⊸ α) ⇒ §(α ⊸ α)`
   without contraction trees inside the linear layer, plus closed typing, size/depth bounds, and
   decoder round-trip.
2. **Type-Erased Stratified Normalizer (`DLALSkel`, `normAtDepthTerm`, `normAtDepthSkel`):**
   Two-phase depth-0 reduction (`betaLin`/`betaImp`/`betaForall` followed by `betaParaPara`) plus
   recursive `normalizeBoxes`, certifying termination, `IsDLALNormal`, unique-normal-form agreement
   via `dlal_unique_nf`, and explicit polynomial size/index bounds `(fullSize t + 3) ^ (4 ^ (d + 1))`.
-/

set_option autoImplicit false

namespace PNP.DualLightAffineLogic

open PNP.BinaryMachine
open PNP.HeytingFPBinaryBridge

private theorem congrArg2 {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

/-! ## Section 1: Binary Word Representation, Decoding, & `InDLALComputable` -/

/-- Canonical depth-`1` `DLAL` Church binary word type:
`∀ α. (α ⊸ α) ⇒ (α ⊸ α) ⇒ §(α ⊸ α)`. -/
def WordDLAL : DLALType :=
  .forallTy (.imp (.lolli (.tvar 0) (.tvar 0))
    (.imp (.lolli (.tvar 0) (.tvar 0)) (.para (.lolli (.tvar 0) (.tvar 0)))))

/-- Stratified `DLAL` binary word family at outer paragraph depth `d`: `§^d WordDLAL`. -/
abbrev WordDLALAt (d : Nat) : DLALType := paraIter d WordDLAL

/-- Stratified `DLAL` Church natural-number type at modal depth `d`:
`∀ α. (α ⊸ α) ⇒ §^d (α ⊸ α)`. -/
def NatDLAL (d : Nat) : DLALType :=
  .forallTy (.imp (.lolli (.tvar 0) (.tvar 0)) (paraIter d (.lolli (.tvar 0) (.tvar 0))))

/-- Build the linear Church chain `.appLin (.var (i+1)) (... (.var 0))` for `n` steps inside
`para` body binder `lamLin (.tvar 0) ...`. -/
def buildWordChainDLAL (i : Nat) : Nat → DLALTerm
  | 0 => .var 0
  | n + 1 => .appLin (.var (i + 1)) (buildWordChainDLAL (i + 1) n)

/-- Encode a binary word `w : Word` as a closed `DLAL` term of type `WordDLAL` (`WordDLALAt 0`).
Inside `lamImp F0 (lamImp F0 ...)`, intuitionistic index `1` selects the outer `false` step
function and index `0` selects the inner `true` step function. -/
def encodeDLALWord (w : Word) : DLALTerm :=
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  let args : List (Sum Nat DLALTerm) := w.map fun b => if b then .inl 0 else .inl 1
  .tLam (.lamImp F0 (.lamImp F0
    (.para args (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)))))

/-- Wrap a closed `DLAL` term in `d` nested `para []` modal boxes. -/
def paraIterTerm : Nat → DLALTerm → DLALTerm
  | 0, t => t
  | d + 1, t => .para [] (paraIterTerm d t)

/-- Closed `DLAL` input word at modal box nesting `d`, having type `paraIter d WordDLAL`. -/
def paraWordDLAL (d : Nat) (w : Word) : DLALTerm :=
  paraIterTerm d (encodeDLALWord w)

private theorem buildWordChainDLAL_hasType :
    ∀ (i n : Nat),
      HasDLALType [] (some (.tvar 0) :: (List.replicate i none ++ List.replicate n (some (.lolli (.tvar 0) (.tvar 0)))))
        (buildWordChainDLAL i n) (.tvar 0)
  | i, 0 => .var rfl
  | i, n + 1 => by
      let F0 := DLALType.lolli (.tvar 0) (.tvar 0)
      let Δ₁ : LinCtx := none :: (List.replicate i none ++ some F0 :: List.replicate n none)
      let Δ₂ : LinCtx := some (.tvar 0) :: (List.replicate (i + 1) none ++ List.replicate n (some F0))
      let Δ : LinCtx := some (.tvar 0) :: (List.replicate i none ++ List.replicate (n + 1) (some F0))
      have hsp_tail : CtxSplit (List.replicate i none ++ some F0 :: List.replicate n none)
          (List.replicate (i + 1) none ++ List.replicate n (some F0))
          (List.replicate i none ++ List.replicate (n + 1) (some F0)) := by
        induction i with
        | zero =>
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ]
            simpa only [List.length_replicate, List.singleton_append] using
              CtxSplit.cons (.left F0) (ctxSplit_none_left (List.replicate n (some F0)))
        | succ k ih =>
            simp only [List.replicate_succ, List.cons_append]
            exact .cons .none ih
      have hsp : CtxSplit Δ₁ Δ₂ Δ := .cons (.right (.tvar 0)) hsp_tail
      have hvar_idx : Δ₁[i + 1]? = some (some F0) := by
        simp [Δ₁]
      exact .appLin hsp (.var hvar_idx) (buildWordChainDLAL_hasType (i + 1) n)

/-- Every `encodeDLALWord w` is closed and well-typed at `WordDLAL`. -/
theorem encodeDLALWord_hasType (w : Word) :
    HasDLALType [] [] (encodeDLALWord w) WordDLAL := by
  let F0 : DLALType := .lolli (.tvar 0) (.tvar 0)
  let args : List (Sum Nat DLALTerm) := w.map fun b => if b then .inl 0 else .inl 1
  have hargs : HasDLALArgs [F0, F0] [] args (List.replicate w.length F0) := by
    induction w with
    | nil => exact .nil
    | cons b bs ih =>
        cases b
        · exact .consImp (by rfl) ih
        · exact .consImp (by rfl) ih
  have hbody : HasDLALType [] ((List.replicate w.length F0).map some)
      (.lamLin (.tvar 0) (buildWordChainDLAL 0 w.length)) F0 := by
    refine .lamLin ?_
    simpa [List.map_replicate, F0] using buildWordChainDLAL_hasType 0 w.length
  exact .tLam (.lamImp (.lamImp (.para hargs hbody)))

/-- `paraIterTerm d` preserves closed typing under `paraIter d`. -/
theorem paraIterTerm_hasType {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType [] [] t A) :
    ∀ d : Nat, HasDLALType [] [] (paraIterTerm d t) (paraIter d A)
  | 0 => ht
  | d + 1 => .para .nil (paraIterTerm_hasType ht d)

/-- `paraWordDLAL d w` is closed and well-typed at `paraIter d WordDLAL`. -/
theorem paraWordDLAL_hasType (d : Nat) (w : Word) :
    HasDLALType [] [] (paraWordDLAL d w) (paraIter d WordDLAL) :=
  paraIterTerm_hasType (encodeDLALWord_hasType w) d

/-- Structural body word decoder reading linear bit tags bound by outer `lamImp` / `para` headers. -/
def decodeWordBody (impTags linTags : List (Option Bool)) : DLALTerm → Word
  | .lamLin _ b => decodeWordBody impTags (none :: linTags) b
  | .appLin (.var i) rest =>
      match (linTags[i]?).join with
      | some b => b :: decodeWordBody impTags linTags rest
      | none => []
  | .para args b =>
      let linTags' := args.map fun
        | .inl k => (impTags[k]?).join
        | .inr (.var j) => (linTags[j]?).join
        | .inr _ => none
      decodeWordBody [] linTags' b
  | _ => []

/-- Canonical binary word decoder for closed normal `DLAL` terms of type `paraIter d WordDLAL`,
peeling outer `para` wrappers before decoding the underlying `WordDLAL` Church word. -/
def decodeDLALWord : DLALTerm → Word
  | .para _ b => decodeDLALWord b
  | .tLam (.lamImp _ (.lamImp _ body)) => decodeWordBody [some true, some false] [] body
  | _ => []

/-- Round-trip correctness of `decodeDLALWord (encodeDLALWord w) = w`. -/
@[simp] theorem decodeDLALWord_encodeDLALWord (w : Word) :
    decodeDLALWord (encodeDLALWord w) = w := by
  let impT : List (Option Bool) := [some true, some false]
  let empT : List (Option Bool) := []
  let slotFn : Sum Nat DLALTerm → Option Bool
    | .inl k => (impT[k]?).join
    | .inr (.var j) => (empT[j]?).join
    | .inr _ => none
  have hlin : ∀ xs : Word,
      (xs.map fun b => if b then Sum.inl 0 else Sum.inl 1).map slotFn = xs.map some := by
    intro xs; induction xs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [slotFn, impT, ih]
  have hchain : ∀ (i n : Nat) (pref : List (Option Bool)),
      pref.length = i →
      (∀ k < n, pref.length + k < w.length) →
      decodeWordBody [] (none :: (pref ++ (w.drop i).map some)) (buildWordChainDLAL i n) =
        (w.drop i).take n := by
    intro i n; induction n generalizing i with
    | zero => intro _ _ _; simp [buildWordChainDLAL, decodeWordBody]
    | succ m ih =>
        intro pref hpref hlt
        have hiw : i < w.length := by have := hlt 0 (Nat.zero_lt_succ m); omega
        have hdrop : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons hiw
        let ts : List (Option Bool) := none :: (pref ++ (w.drop i).map some)
        have hget : ts[i + 1]? = some (some w[i]) := by
          simp only [ts, hdrop, List.map_cons, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by omega), hpref, Nat.sub_self, List.getElem?_cons_zero]
        have hnext : pref ++ (w.drop i).map some =
            (pref ++ [some w[i]]) ++ (w.drop (i + 1)).map some := by
          rw [hdrop, List.map_cons, List.append_assoc, List.singleton_append]
        dsimp only [buildWordChainDLAL, decodeWordBody]
        change (match (ts[i + 1]?).join with
          | some b => b :: decodeWordBody [] ts (buildWordChainDLAL (i + 1) m)
          | none => []) = (w.drop i).take (m + 1)
        rw [hget]
        dsimp only [Option.join_some, ts]
        rw [hnext]
        have ih' := ih (i + 1) (pref ++ [some w[i]]) (by simp [hpref]) (fun k hk => by
          have := hlt (k + 1) (by omega); simp only [List.length_append, List.length_singleton, hpref] at this ⊢
          omega)
        rw [ih', hdrop, List.take_succ_cons]
  dsimp only [encodeDLALWord, decodeDLALWord, decodeWordBody]
  change decodeWordBody [] (none :: ((w.map fun b => if b then Sum.inl 0 else Sum.inl 1).map slotFn))
    (buildWordChainDLAL 0 w.length) = w
  rw [hlin w]
  have h0 := hchain 0 w.length [] rfl (fun k hk => by simp only [List.length_nil, Nat.zero_add]; exact hk)
  simp only [List.nil_append, List.drop_zero, List.take_length] at h0
  exact h0

/-- Round-trip correctness of `decodeDLALWord (paraWordDLAL d w) = w`. -/
@[simp] theorem decodeDLALWord_paraWordDLAL (d : Nat) (w : Word) :
    decodeDLALWord (paraWordDLAL d w) = w := by
  induction d with
  | zero => exact decodeDLALWord_encodeDLALWord w
  | succ d ih => exact ih

/-- A word function `F : Word → Word` is `DLAL`-computable (`InDLALComputable F`) if some closed
`DLAL` program `P` of type `WordDLAL ⇒ §^{d_out} WordDLAL` normalizes
`P !(encodeDLALWord w)` to a normal form decoding to `F w` on every input `w`. -/
def InDLALComputable (F : Word → Word) : Prop :=
  ∃ (d_out : Nat) (P : DLALTerm),
    HasDLALType [] [] P (.imp WordDLAL (paraIter d_out WordDLAL)) ∧
    ∀ w : Word, ∃ nf : DLALTerm,
      DLALSteps (.appImp P none (encodeDLALWord w)) nf ∧
      IsDLALNormal nf ∧
      decodeDLALWord nf = F w

/-- Syntactic AST size bound for `encodeDLALWord`. -/
theorem fullSize_encodeDLALWord (w : Word) :
    fullSize (encodeDLALWord w) = 3 * w.length + 6 := by
  have hargs : ∀ xs : Word,
      fullSizeArgs (xs.map fun b => if b then Sum.inl 0 else Sum.inl 1) = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [fullSizeArgs, ih, Nat.add_comm]
  have hchain : ∀ i n : Nat, fullSize (buildWordChainDLAL i n) = 2 * n + 1 := by
    intro i n; induction n generalizing i with
    | zero => rfl
    | succ k ih => simp [buildWordChainDLAL, fullSize, ih]; omega
  simp [encodeDLALWord, fullSize, hargs, hchain]; omega

/-- Modal box depth of `encodeDLALWord w` is `1`. -/
theorem boxDepth_encodeDLALWord (w : Word) :
    boxDepth (encodeDLALWord w) = 1 := by
  have hargs : ∀ xs : Word,
      boxDepthArgs (xs.map fun b => if b then Sum.inl 0 else Sum.inl 1) = 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [boxDepthArgs, ih]
  have hchain : ∀ i n : Nat, boxDepth (buildWordChainDLAL i n) = 0 := by
    intro i n; induction n generalizing i with
    | zero => rfl
    | succ k ih => simp [buildWordChainDLAL, boxDepth, ih]
  simp [encodeDLALWord, boxDepth, hargs, hchain]

/-- Syntactic size of `paraIterTerm d t` adds `d`. -/
theorem fullSize_paraIterTerm (d : Nat) (t : DLALTerm) :
    fullSize (paraIterTerm d t) = d + fullSize t := by
  induction d with
  | zero => simp [paraIterTerm]
  | succ d ih => simp [paraIterTerm, fullSize, fullSizeArgs, ih]; omega

/-- Modal box depth of `paraIterTerm d t` adds `d`. -/
theorem boxDepth_paraIterTerm (d : Nat) (t : DLALTerm) :
    boxDepth (paraIterTerm d t) = d + boxDepth t := by
  induction d with
  | zero => simp [paraIterTerm]
  | succ d ih => simp [paraIterTerm, boxDepth, boxDepthArgs, ih]; omega

/-! ## Section 2: Type-Erased `DLALSkel` Semantics & Two-Phase Stratified Normalization -/

/-- Type-erased syntax of `DLAL` terms retaining de Bruijn linear and intuitionistic indices,
captures, and modal `appImp`/`para` boundaries. -/
inductive DLALSkel : Type
  | var (idx : Nat)
  | lamLin (body : DLALSkel)
  | appLin (fn arg : DLALSkel)
  | lamImp (body : DLALSkel)
  | appImp (fn : DLALSkel) (impSrc : Option Nat) (arg : DLALSkel)
  | para (args : List (Sum Nat DLALSkel)) (body : DLALSkel)
  | tLam (body : DLALSkel)
  | tApp (fn : DLALSkel)
  deriving Repr

section SkelInduct
set_option linter.defProp false in
mutual
  private def dlalSkelIndGo {P : DLALSkel → Prop} {Pargs : List (Sum Nat DLALSkel) → Prop}
      (hvar : ∀ i, P (.var i)) (hlamLin : ∀ b, P b → P (.lamLin b))
      (happLin : ∀ f a, P f → P a → P (.appLin f a)) (hlamImp : ∀ b, P b → P (.lamImp b))
      (happImp : ∀ f s a, P f → P a → P (.appImp f s a))
      (hpara : ∀ as b, Pargs as → P b → P (.para as b))
      (htLam : ∀ b, P b → P (.tLam b)) (htApp : ∀ f, P f → P (.tApp f))
      (hnil : Pargs []) (hconsInl : ∀ k as, Pargs as → Pargs (.inl k :: as))
      (hconsInr : ∀ u as, P u → Pargs as → Pargs (.inr u :: as)) :
      ∀ s : DLALSkel, P s
    | .var i => hvar i
    | .lamLin b => hlamLin b (dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp
        hnil hconsInl hconsInr b)
    | .appLin f a => happLin f a
        (dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr f)
        (dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr a)
    | .lamImp b => hlamImp b (dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp
        hnil hconsInl hconsInr b)
    | .appImp f s a => happImp f s a
        (dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr f)
        (dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr a)
    | .para as b => hpara as b
        (dlalSkelIndGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr as)
        (dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr b)
    | .tLam b => htLam b (dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp
        hnil hconsInl hconsInr b)
    | .tApp f => htApp f (dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp
        hnil hconsInl hconsInr f)

  private def dlalSkelIndGoArgs {P : DLALSkel → Prop} {Pargs : List (Sum Nat DLALSkel) → Prop}
      (hvar : ∀ i, P (.var i)) (hlamLin : ∀ b, P b → P (.lamLin b))
      (happLin : ∀ f a, P f → P a → P (.appLin f a)) (hlamImp : ∀ b, P b → P (.lamImp b))
      (happImp : ∀ f s a, P f → P a → P (.appImp f s a))
      (hpara : ∀ as b, Pargs as → P b → P (.para as b))
      (htLam : ∀ b, P b → P (.tLam b)) (htApp : ∀ f, P f → P (.tApp f))
      (hnil : Pargs []) (hconsInl : ∀ k as, Pargs as → Pargs (.inl k :: as))
      (hconsInr : ∀ u as, P u → Pargs as → Pargs (.inr u :: as)) :
      ∀ as : List (Sum Nat DLALSkel), Pargs as
    | [] => hnil
    | .inl k :: as => hconsInl k as
        (dlalSkelIndGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr as)
    | .inr u :: as => hconsInr u as
        (dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr u)
        (dlalSkelIndGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr as)
end
end SkelInduct

/-- Simultaneous induction principle for `DLALSkel` and its `para` argument lists. -/
theorem dlalSkel_inductWithArgs {P : DLALSkel → Prop} {Pargs : List (Sum Nat DLALSkel) → Prop}
    (hvar : ∀ i, P (.var i)) (hlamLin : ∀ b, P b → P (.lamLin b))
    (happLin : ∀ f a, P f → P a → P (.appLin f a)) (hlamImp : ∀ b, P b → P (.lamImp b))
    (happImp : ∀ f s a, P f → P a → P (.appImp f s a))
    (hpara : ∀ as b, Pargs as → P b → P (.para as b))
    (htLam : ∀ b, P b → P (.tLam b)) (htApp : ∀ f, P f → P (.tApp f))
    (hnil : Pargs []) (hconsInl : ∀ k as, Pargs as → Pargs (.inl k :: as))
    (hconsInr : ∀ u as, P u → Pargs as → Pargs (.inr u :: as)) :
    (∀ s : DLALSkel, P s) ∧ (∀ as : List (Sum Nat DLALSkel), Pargs as) :=
  ⟨dlalSkelIndGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr,
   dlalSkelIndGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hnil hconsInl hconsInr⟩

mutual
  /-- Erase all `DLALType` annotations from a `DLALTerm` to obtain its `DLALSkel`. -/
  def eraseTy : DLALTerm → DLALSkel
    | .var i => .var i
    | .lamLin _ b => .lamLin (eraseTy b)
    | .appLin f a => .appLin (eraseTy f) (eraseTy a)
    | .lamImp _ b => .lamImp (eraseTy b)
    | .appImp f s a => .appImp (eraseTy f) s (eraseTy a)
    | .para as b => .para (eraseTyArgs as) (eraseTy b)
    | .tLam b => .tLam (eraseTy b)
    | .tApp f _ => .tApp (eraseTy f)

  /-- Type erasure across `para` argument lists. -/
  def eraseTyArgs : List (Sum Nat DLALTerm) → List (Sum Nat DLALSkel)
    | [] => []
    | .inl k :: as => .inl k :: eraseTyArgs as
    | .inr u :: as => .inr (eraseTy u) :: eraseTyArgs as
end

/-- `eraseTyArgs` commutes with list append and preserves length. -/
@[simp] theorem eraseTyArgs_append (as₁ as₂ : List (Sum Nat DLALTerm)) :
    eraseTyArgs (as₁ ++ as₂) = eraseTyArgs as₁ ++ eraseTyArgs as₂ := by
  induction as₁ with
  | nil => rfl
  | cons x as₁ ih => cases x <;> simp [eraseTyArgs, ih]

/-- `eraseTyArgs` preserves argument-list length. -/
@[simp] theorem eraseTyArgs_length (as : List (Sum Nat DLALTerm)) :
    (eraseTyArgs as).length = as.length := by
  induction as with
  | nil => rfl
  | cons x as ih => cases x <;> simp [eraseTyArgs, ih]

/-- Type renaming commutes away under `eraseTy`. -/
@[simp] theorem eraseTy_tyRenameTerm_all :
    (∀ t ξ, eraseTy (tyRenameTerm ξ t) = eraseTy t) ∧
    (∀ as ξ, eraseTyArgs (tyRenameTermArgs ξ as) = eraseTyArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [tyRenameTerm, tyRenameTermArgs, eraseTy, eraseTyArgs, *]

/-- Type substitution commutes away under `eraseTy`. -/
@[simp] theorem eraseTy_tySubstTerm_all :
    (∀ t σ, eraseTy (tySubstTerm σ t) = eraseTy t) ∧
    (∀ as σ, eraseTyArgs (tySubstTermArgs σ as) = eraseTyArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [tySubstTerm, tySubstTermArgs, eraseTy, eraseTyArgs, *]

mutual
  /-- Rename depth-`0` linear variables on `DLALSkel`. -/
  def renLinSkel (ρ : Nat → Nat) : DLALSkel → DLALSkel
    | .var i => .var (ρ i)
    | .lamLin b => .lamLin (renLinSkel (liftRen 1 ρ) b)
    | .appLin f a => .appLin (renLinSkel ρ f) (renLinSkel ρ a)
    | .lamImp b => .lamImp (renLinSkel ρ b)
    | .appImp f s a => .appImp (renLinSkel ρ f) s a
    | .para as b => .para (renLinSkelArgs ρ as) b
    | .tLam b => .tLam (renLinSkel ρ b)
    | .tApp f => .tApp (renLinSkel ρ f)

  /-- Rename depth-`0` linear variables across `DLALSkel` `para` spines. -/
  def renLinSkelArgs (ρ : Nat → Nat) : List (Sum Nat DLALSkel) → List (Sum Nat DLALSkel)
    | [] => []
    | .inl k :: as => .inl k :: renLinSkelArgs ρ as
    | .inr u :: as => .inr (renLinSkel ρ u) :: renLinSkelArgs ρ as
end

/-- `eraseTy` commutes with `renLin` and `renLinArgs`. -/
theorem eraseTy_renLin_all :
    (∀ t ρ, eraseTy (renLin ρ t) = renLinSkel ρ (eraseTy t)) ∧
    (∀ as ρ, eraseTyArgs (renLinArgs ρ as) = renLinSkelArgs ρ (eraseTyArgs as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [renLin, renLinArgs, renLinSkel, renLinSkelArgs, eraseTy, eraseTyArgs, *]

mutual
  /-- Parallel depth-`0` intuitionistic variable renaming on `DLALSkel`. -/
  def renImpSkel (ρ : Nat → Nat) : DLALSkel → DLALSkel
    | .var i => .var i
    | .lamLin b => .lamLin (renImpSkel ρ b)
    | .appLin f a => .appLin (renImpSkel ρ f) (renImpSkel ρ a)
    | .lamImp b => .lamImp (renImpSkel (liftRen 1 ρ) b)
    | .appImp f s a => .appImp (renImpSkel ρ f) (s.map ρ) a
    | .para as b => .para (renImpSkelArgs ρ as) b
    | .tLam b => .tLam (renImpSkel ρ b)
    | .tApp f => .tApp (renImpSkel ρ f)

  /-- Parallel depth-`0` intuitionistic variable renaming across `DLALSkel` `para` spines. -/
  def renImpSkelArgs (ρ : Nat → Nat) : List (Sum Nat DLALSkel) → List (Sum Nat DLALSkel)
    | [] => []
    | .inl k :: as => .inl (ρ k) :: renImpSkelArgs ρ as
    | .inr u :: as => .inr (renImpSkel ρ u) :: renImpSkelArgs ρ as
end

/-- `eraseTy` commutes with `renImp` and `renImpArgs`. -/
theorem eraseTy_renImp_all :
    (∀ t ρ, eraseTy (renImp ρ t) = renImpSkel ρ (eraseTy t)) ∧
    (∀ as ρ, eraseTyArgs (renImpArgs ρ as) = renImpSkelArgs ρ (eraseTyArgs as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [renImp, renImpArgs, renImpSkel, renImpSkelArgs, eraseTy, eraseTyArgs, *]

/-- Lift linear `DLALSkel` substitution under `lamLin`. -/
def liftLinSkelSubst (σ : Nat → DLALSkel) : Nat → DLALSkel
  | 0 => .var 0
  | n + 1 => renLinSkel Nat.succ (σ n)

/-- Shift intuitionistic indices in linear substitution `σ` under `lamImp`. -/
def shiftImpInLinSkelSubst (σ : Nat → DLALSkel) : Nat → DLALSkel :=
  fun x => renImpSkel Nat.succ (σ x)

mutual
  /-- Capture-avoiding parallel depth-`0` linear substitution on `DLALSkel`. -/
  def substLinSkel (σ : Nat → DLALSkel) : DLALSkel → DLALSkel
    | .var i => σ i
    | .lamLin b => .lamLin (substLinSkel (liftLinSkelSubst σ) b)
    | .appLin f a => .appLin (substLinSkel σ f) (substLinSkel σ a)
    | .lamImp b => .lamImp (substLinSkel (shiftImpInLinSkelSubst σ) b)
    | .appImp f s a => .appImp (substLinSkel σ f) s a
    | .para as b => .para (substLinSkelArgs σ as) b
    | .tLam b => .tLam (substLinSkel σ b)
    | .tApp f => .tApp (substLinSkel σ f)

  /-- Parallel depth-`0` linear substitution across `DLALSkel` `para` spines. -/
  def substLinSkelArgs (σ : Nat → DLALSkel) : List (Sum Nat DLALSkel) → List (Sum Nat DLALSkel)
    | [] => []
    | .inl k :: as => .inl k :: substLinSkelArgs σ as
    | .inr u :: as => .inr (substLinSkel σ u) :: substLinSkelArgs σ as
end

/-- Top-level single-slot linear substitution on `DLALSkel`. -/
def substLin0Skel (a b : DLALSkel) : DLALSkel :=
  substLinSkel (fun | 0 => a | n + 1 => .var n) b

/-- `eraseTy` commutes with `substLin` and `substLinArgs`. -/
theorem eraseTy_substLin_all :
    (∀ t (σ : Nat → DLALTerm) (σs : Nat → DLALSkel),
      (∀ x, eraseTy (σ x) = σs x) → eraseTy (substLin σ t) = substLinSkel σs (eraseTy t)) ∧
    (∀ as (σ : Nat → DLALTerm) (σs : Nat → DLALSkel),
      (∀ x, eraseTy (σ x) = σs x) → eraseTyArgs (substLinArgs σ as) = substLinSkelArgs σs (eraseTyArgs as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i σ σs hσ; exact hσ i
  · intro _ _ ih σ σs hσ
    refine congrArg DLALSkel.lamLin (ih _ _ fun x => ?_)
    cases x with
    | zero => rfl
    | succ n =>
        simp only [liftLinSubst, liftLinSkelSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte,
          Nat.add_sub_cancel, eraseTy_renLin_all.1, hσ n]
  · intro _ _ ihf iha σ σs hσ
    exact congrArg2 DLALSkel.appLin (ihf σ σs hσ) (iha σ σs hσ)
  · intro _ _ ih σ σs hσ
    refine congrArg DLALSkel.lamImp (ih _ _ fun x => ?_)
    simp [shiftImpInLinSubst, shiftImpInLinSkelSubst, eraseTy_renImp_all.1, hσ x]
  · intro _ _ _ ihf _ σ σs hσ
    exact congrArg (fun x => DLALSkel.appImp x _ _) (ihf σ σs hσ)
  · intro _ _ ihas _ σ σs hσ
    exact congrArg (fun x => DLALSkel.para x _) (ihas σ σs hσ)
  · intro _ ih σ σs hσ
    refine congrArg DLALSkel.tLam (ih _ _ fun x => ?_)
    simp [tyShiftTerm, eraseTy_tyRenameTerm_all.1, hσ x]
  · intro _ _ ih σ σs hσ
    exact congrArg DLALSkel.tApp (ih σ σs hσ)
  · intro _ _ _; rfl
  · intro _ _ ihas σ σs hσ; exact congrArg (_ :: ·) (ihas σ σs hσ)
  · intro _ _ ihu ihas σ σs hσ; exact congrArg2 (fun u' as' => .inr u' :: as') (ihu σ σs hσ) (ihas σ σs hσ)

/-- `eraseTy` commutes with `substLin0`. -/
theorem eraseTy_substLin0 (a b : DLALTerm) :
    eraseTy (substLin0 a b) = substLin0Skel (eraseTy a) (eraseTy b) :=
  eraseTy_substLin_all.1 b _ _ fun x => by cases x <;> rfl

mutual
  /-- Intuitionistic variable substitution `substImpSkel k impSrc arg t` on `DLALSkel`. -/
  def substImpSkel (k : Nat) (impSrc : Option Nat) (arg : DLALSkel) : DLALSkel → DLALSkel
    | .var i => .var i
    | .lamLin b => .lamLin (substImpSkel k impSrc arg b)
    | .appLin f a => .appLin (substImpSkel k impSrc arg f) (substImpSkel k impSrc arg a)
    | .lamImp b => .lamImp (substImpSkel (k + 1) (impSrc.map Nat.succ) arg b)
    | .appImp f src a =>
        let f' := substImpSkel k impSrc arg f
        match src with
        | none => .appImp f' none a
        | some j =>
            if j = k then .appImp f' impSrc (substLin0Skel arg a)
            else .appImp f' (some (if j < k then j else j - 1)) a
    | .para args b =>
        let (args', σ) := substImpParaSkel k impSrc arg args
        .para args' (substLinSkel σ b)
    | .tLam b => .tLam (substImpSkel k impSrc arg b)
    | .tApp f => .tApp (substImpSkel k impSrc arg f)

  /-- Combined `para` spine pass for `substImpSkel`. -/
  def substImpParaSkel (k : Nat) (impSrc : Option Nat) (arg : DLALSkel) :
      List (Sum Nat DLALSkel) → List (Sum Nat DLALSkel) × (Nat → DLALSkel)
    | [] => ([], fun i => .var i)
    | .inl j :: as =>
        let (as', σ) := substImpParaSkel k impSrc arg as
        if j = k then
          match impSrc with
          | none => (as', fun | 0 => arg | i + 1 => σ i)
          | some dst => (.inl dst :: as', fun | 0 => arg | i + 1 => renLinSkel Nat.succ (σ i))
        else
          let j' := if j < k then j else j - 1
          (.inl j' :: as', fun | 0 => .var 0 | i + 1 => renLinSkel Nat.succ (σ i))
    | .inr u :: as =>
        let (as', σ) := substImpParaSkel k impSrc arg as
        (.inr (substImpSkel k impSrc arg u) :: as', fun | 0 => .var 0 | i + 1 => renLinSkel Nat.succ (σ i))
end

/-- Top-level intuitionistic substitution on `DLALSkel`. -/
def substImp0Skel (impSrc : Option Nat) (arg body : DLALSkel) : DLALSkel :=
  substImpSkel 0 impSrc arg body

/-- `eraseTy` commutes with `substImp` and `substImpPara`. -/
theorem eraseTy_substImp_all :
    (∀ (t : DLALTerm) (k : Nat) (impSrc : Option Nat) (arg : DLALTerm),
      eraseTy (substImp k impSrc arg t) = substImpSkel k impSrc (eraseTy arg) (eraseTy t)) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (k : Nat) (impSrc : Option Nat) (arg : DLALTerm),
      let rT := substImpPara k impSrc arg as
      let rS := substImpParaSkel k impSrc (eraseTy arg) (eraseTyArgs as)
      eraseTyArgs rT.1 = rS.1 ∧ ∀ i, eraseTy (rT.2 i) = rS.2 i) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intros; rfl
  · intro _ b ih k impSrc arg
    simp only [substImp, eraseTy, substImpSkel, ih]
  · intro _ _ ihf iha k impSrc arg
    simp [substImp, eraseTy, substImpSkel, ihf, iha]
  · intro _ b ih k impSrc arg
    simp [substImp, eraseTy, substImpSkel, ih]
  · intro _ s a ihf _ k impSrc arg
    cases s with
    | none => simp [substImp, eraseTy, substImpSkel, ihf]
    | some j =>
        by_cases hjk : j = k <;> simp [substImp, eraseTy, substImpSkel, ihf, hjk, eraseTy_substLin0]
  · intro as b ihas _ k impSrc arg
    have hpa := ihas k impSrc arg
    dsimp only at hpa
    simp only [substImp, eraseTy, substImpSkel]
    exact congrArg2 DLALSkel.para hpa.1 (eraseTy_substLin_all.1 b _ _ hpa.2)
  · intro b ih k impSrc arg
    simp [substImp, eraseTy, substImpSkel, tyShiftTerm, eraseTy_tyRenameTerm_all.1, ih]
  · intro f _ ih k impSrc arg
    simp [substImp, eraseTy, substImpSkel, ih]
  · intro _ _ _; exact ⟨rfl, fun _ => rfl⟩
  · intro j as ihas k impSrc arg
    have ih := ihas k impSrc arg
    dsimp only at ih ⊢
    by_cases hjk : j = k
    · cases impSrc with
      | none =>
          simp only [substImpPara, eraseTyArgs, substImpParaSkel, hjk, ↓reduceIte]
          refine ⟨ih.1, fun i => by cases i <;> simp [ih.2]⟩
      | some dst =>
          simp only [substImpPara, eraseTyArgs, substImpParaSkel, hjk, ↓reduceIte]
          refine ⟨congrArg (_ :: ·) ih.1, fun i => by
            cases i with | zero => rfl | succ n => simp [eraseTy_renLin_all.1, ih.2 n]⟩
    · simp only [substImpPara, eraseTyArgs, substImpParaSkel, hjk, ↓reduceIte]
      refine ⟨congrArg (_ :: ·) ih.1, fun i => by
        cases i with | zero => rfl | succ n => simp [eraseTy_renLin_all.1, ih.2 n]⟩
  · intro u as ihu ihas k impSrc arg
    have ih1 := ihu k impSrc arg
    have ih2 := ihas k impSrc arg
    dsimp only at ih2 ⊢
    simp only [substImpPara, eraseTyArgs, substImpParaSkel]
    refine ⟨congrArg2 (fun u' as' => .inr u' :: as') ih1 ih2.1, fun i => by
      cases i with | zero => rfl | succ n => simp [eraseTy_renLin_all.1, ih2.2 n]⟩

/-- `eraseTy` commutes with `substImp0`. -/
theorem eraseTy_substImp0 (impSrc : Option Nat) (arg body : DLALTerm) :
    eraseTy (substImp0 impSrc arg body) = substImp0Skel impSrc (eraseTy arg) (eraseTy body) :=
  eraseTy_substImp_all.1 body 0 impSrc arg

/-- Body merge substitution for `betaParaPara` on `DLALSkel`. -/
def paraMergeSkelSubst (preLen uLen : Nat) (bu : DLALSkel) (i : Nat) : DLALSkel :=
  if i < preLen then .var i
  else if i = preLen then renLinSkel (· + preLen) bu
  else .var (i - 1 + uLen)

/-- Apply `paraMergeSkelSubst` to outer `para` body on `DLALSkel`. -/
def paraMergeLinSkel (preLen uLen : Nat) (bu b : DLALSkel) : DLALSkel :=
  substLinSkel (paraMergeSkelSubst preLen uLen bu) b

/-- `eraseTy` commutes with `paraMergeLin`. -/
theorem eraseTy_paraMergeLin (preLen uLen : Nat) (bu b : DLALTerm) :
    eraseTy (paraMergeLin preLen uLen bu b) =
      paraMergeLinSkel preLen uLen (eraseTy bu) (eraseTy b) := by
  refine eraseTy_substLin_all.1 b _ _ fun i => ?_
  dsimp only [paraMergeSubst, paraMergeSkelSubst]
  split_ifs <;> simp [eraseTy, eraseTy_renLin_all.1]

/-- Root Phase-0a redex contraction (`betaLin`, `betaImp`, `betaForall`) on `DLALTerm`. -/
private def findAppLin0a (f a : DLALTerm) (rf ra : Option DLALTerm) : Option DLALTerm :=
  match f with
  | .lamLin _ b => some (substLin0 a b)
  | _ => match rf with | some f' => some (.appLin f' a) | none => ra.map (.appLin f)

private def findAppImp0a (f : DLALTerm) (s : Option Nat) (a : DLALTerm)
    (rf : Option DLALTerm) : Option DLALTerm :=
  match f with
  | .lamImp _ b => some (substImp0 s a b)
  | _ => rf.map (fun f' => .appImp f' s a)

private def findTApp0a (f : DLALTerm) (B : DLALType) (rf : Option DLALTerm) : Option DLALTerm :=
  match f with
  | .tLam b => some (tySubstTermTop B b)
  | _ => rf.map (.tApp · B)

mutual
  /-- Find the leftmost depth-`0` Phase-0a redex (`betaLin`/`betaImp`/`betaForall`) on `DLALTerm`. -/
  def findStep0a? : DLALTerm → Option DLALTerm
    | .var _ => none
    | .lamLin A b => (findStep0a? b).map (.lamLin A)
    | .appLin f a => findAppLin0a f a (findStep0a? f) (findStep0a? a)
    | .lamImp A b => (findStep0a? b).map (.lamImp A)
    | .appImp f s a => findAppImp0a f s a (findStep0a? f)
    | .para args b => findPara0a b [] args
    | .tLam b => (findStep0a? b).map .tLam
    | .tApp f B => findTApp0a f B (findStep0a? f)

  /-- Scan a `para` argument spine for a depth-`0` Phase-0a step inside `.inr u`. -/
  def findPara0a (b : DLALTerm) (pre : List (Sum Nat DLALTerm)) :
      List (Sum Nat DLALTerm) → Option DLALTerm
    | [] => none
    | .inl k :: rest => findPara0a b (pre ++ [.inl k]) rest
    | .inr u :: rest =>
        match findStep0a? u with
        | some u' => some (.para (pre ++ .inr u' :: rest) b)
        | none => findPara0a b (pre ++ [.inr u]) rest
end

/-- Find a top-level `.inr (.para argsU bu)` in a `para` argument spine (`Phase 0b`). -/
private def findTopParaArg :
    List (Sum Nat DLALTerm) → List (Sum Nat DLALTerm) →
      Option (List (Sum Nat DLALTerm) × List (Sum Nat DLALTerm) × DLALTerm × List (Sum Nat DLALTerm))
  | _, [] => none
  | pre, .inl k :: rest => findTopParaArg (pre ++ [.inl k]) rest
  | pre, .inr u :: rest =>
      match u with
      | .para argsU bu => some (pre, argsU, bu, rest)
      | _ => findTopParaArg (pre ++ [.inr u]) rest

mutual
  /-- Find the leftmost depth-`0` Phase-0b redex (`betaParaPara`, checking top-level `para` args
  first, then descending into depth-`0` subterms). -/
  def findStep0b? : DLALTerm → Option DLALTerm
    | .var _ => none
    | .lamLin A b => (findStep0b? b).map (.lamLin A)
    | .appLin f a =>
        match findStep0b? f with
        | some f' => some (.appLin f' a)
        | none => (findStep0b? a).map (.appLin f)
    | .lamImp A b => (findStep0b? b).map (.lamImp A)
    | .appImp f s a => (findStep0b? f).map (fun f' => .appImp f' s a)
    | .para args b =>
        match findTopParaArg [] args with
        | some (pre, argsU, bu, post) =>
            some (.para (pre ++ argsU ++ post) (paraMergeLin pre.length argsU.length bu b))
        | none => findPara0b b [] args
    | .tLam b => (findStep0b? b).map .tLam
    | .tApp f B => (findStep0b? f).map (.tApp · B)

  /-- Descend into `.inr u` arguments of a `para` spine when no top-level argument is `para`. -/
  def findPara0b (b : DLALTerm) (pre : List (Sum Nat DLALTerm)) :
      List (Sum Nat DLALTerm) → Option DLALTerm
    | [] => none
    | .inl k :: rest => findPara0b b (pre ++ [.inl k]) rest
    | .inr u :: rest =>
        match findStep0b? u with
        | some u' => some (.para (pre ++ .inr u' :: rest) b)
        | none => findPara0b b (pre ++ [.inr u]) rest
end

/-- Single-step Phase-0a and Phase-0b total functions on `DLALTerm`. -/
def step0aTerm (t : DLALTerm) : DLALTerm := (findStep0a? t).getD t

/-- Single-step Phase-0b total function on `DLALTerm`. -/
def step0bTerm (t : DLALTerm) : DLALTerm := (findStep0b? t).getD t

/-- Two-phase fuel-bounded depth-`0` normalizer on `DLALTerm`. -/
def normDepth0Term (gas : Nat) (t : DLALTerm) : DLALTerm :=
  Nat.iterate step0bTerm gas (Nat.iterate step0aTerm gas t)

/-- Fixed-depth two-phase stratified normalizer on `DLALTerm`. -/
def normAtDepthTerm (gas : Nat) : Nat → DLALTerm → DLALTerm
  | 0, t => normDepth0Term gas t
  | d + 1, t => (normalizeBoxes (fun u => (normAtDepthTerm gas d u, 0)) (normDepth0Term gas t)).1

/-- Linear application redex helper on `DLALSkel`. -/
def findAppLin0aSkel (f a : DLALSkel) (rf ra : Option DLALSkel) : Option DLALSkel :=
  match f with
  | .lamLin b => some (substLin0Skel a b)
  | _ => match rf with | some f' => some (.appLin f' a) | none => ra.map (.appLin f)

/-- Intuitionistic application redex helper on `DLALSkel`. -/
def findAppImp0aSkel (f : DLALSkel) (s : Option Nat) (a : DLALSkel)
    (rf : Option DLALSkel) : Option DLALSkel :=
  match f with
  | .lamImp b => some (substImp0Skel s a b)
  | _ => rf.map (fun f' => .appImp f' s a)

/-- Type application redex helper on `DLALSkel`. -/
def findTApp0aSkel (f : DLALSkel) (rf : Option DLALSkel) : Option DLALSkel :=
  match f with
  | .tLam b => some b
  | _ => rf.map .tApp

mutual
  /-- Leftmost Phase-0a redex finder on `DLALSkel`. -/
  def findStep0aSkel? : DLALSkel → Option DLALSkel
    | .var _ => none
    | .lamLin b => (findStep0aSkel? b).map .lamLin
    | .appLin f a => findAppLin0aSkel f a (findStep0aSkel? f) (findStep0aSkel? a)
    | .lamImp b => (findStep0aSkel? b).map .lamImp
    | .appImp f s a => findAppImp0aSkel f s a (findStep0aSkel? f)
    | .para args b => findPara0aSkel b [] args
    | .tLam b => (findStep0aSkel? b).map .tLam
    | .tApp f => findTApp0aSkel f (findStep0aSkel? f)

  /-- Spine helper for `findStep0aSkel?`. -/
  def findPara0aSkel (b : DLALSkel) (pre : List (Sum Nat DLALSkel)) :
      List (Sum Nat DLALSkel) → Option DLALSkel
    | [] => none
    | .inl k :: rest => findPara0aSkel b (pre ++ [.inl k]) rest
    | .inr u :: rest =>
        match findStep0aSkel? u with
        | some u' => some (.para (pre ++ .inr u' :: rest) b)
        | none => findPara0aSkel b (pre ++ [.inr u]) rest
end

/-- Find a top-level `.inr (.para argsU bu)` in a `DLALSkel` `para` argument spine (`Phase 0b`). -/
def findTopParaArgSkel :
    List (Sum Nat DLALSkel) → List (Sum Nat DLALSkel) →
      Option (List (Sum Nat DLALSkel) × List (Sum Nat DLALSkel) × DLALSkel × List (Sum Nat DLALSkel))
  | _, [] => none
  | pre, .inl k :: rest => findTopParaArgSkel (pre ++ [.inl k]) rest
  | pre, .inr u :: rest =>
      match u with
      | .para argsU bu => some (pre, argsU, bu, rest)
      | _ => findTopParaArgSkel (pre ++ [.inr u]) rest

mutual
  /-- Leftmost Phase-0b (`betaParaPara`) redex finder on `DLALSkel`. -/
  def findStep0bSkel? : DLALSkel → Option DLALSkel
    | .var _ => none
    | .lamLin b => (findStep0bSkel? b).map .lamLin
    | .appLin f a =>
        match findStep0bSkel? f with
        | some f' => some (.appLin f' a)
        | none => (findStep0bSkel? a).map (.appLin f)
    | .lamImp b => (findStep0bSkel? b).map .lamImp
    | .appImp f s a => (findStep0bSkel? f).map (fun f' => .appImp f' s a)
    | .para args b =>
        match findTopParaArgSkel [] args with
        | some (pre, argsU, bu, post) =>
            some (.para (pre ++ argsU ++ post) (paraMergeLinSkel pre.length argsU.length bu b))
        | none => findPara0bSkel b [] args
    | .tLam b => (findStep0bSkel? b).map .tLam
    | .tApp f => (findStep0bSkel? f).map .tApp

  /-- Spine helper for `findStep0bSkel?`. -/
  def findPara0bSkel (b : DLALSkel) (pre : List (Sum Nat DLALSkel)) :
      List (Sum Nat DLALSkel) → Option DLALSkel
    | [] => none
    | .inl k :: rest => findPara0bSkel b (pre ++ [.inl k]) rest
    | .inr u :: rest =>
        match findStep0bSkel? u with
        | some u' => some (.para (pre ++ .inr u' :: rest) b)
        | none => findPara0bSkel b (pre ++ [.inr u]) rest
end

/-- Total single-step Phase-0a function on `DLALSkel`. -/
def step0aSkel (s : DLALSkel) : DLALSkel := (findStep0aSkel? s).getD s

/-- Total single-step Phase-0b function on `DLALSkel`. -/
def step0bSkel (s : DLALSkel) : DLALSkel := (findStep0bSkel? s).getD s

/-- Two-phase fuel-bounded depth-`0` normalizer on `DLALSkel`. -/
def normDepth0Skel (gas : Nat) (s : DLALSkel) : DLALSkel :=
  Nat.iterate step0bSkel gas (Nat.iterate step0aSkel gas s)

mutual
  /-- Apply `f` to every depth-`1` sealed box body (`appImp` args and `para` bodies) on `DLALSkel`. -/
  def mapDepth1Skel (f : DLALSkel → DLALSkel) : DLALSkel → DLALSkel
    | .var i => .var i
    | .lamLin b => .lamLin (mapDepth1Skel f b)
    | .appLin u a => .appLin (mapDepth1Skel f u) (mapDepth1Skel f a)
    | .lamImp b => .lamImp (mapDepth1Skel f b)
    | .appImp u s a => .appImp (mapDepth1Skel f u) s (f a)
    | .para args b => .para (mapDepth1SkelArgs f args) (f b)
    | .tLam b => .tLam (mapDepth1Skel f b)
    | .tApp u => .tApp (mapDepth1Skel f u)

  /-- Spine helper for `mapDepth1Skel`. -/
  def mapDepth1SkelArgs (f : DLALSkel → DLALSkel) :
      List (Sum Nat DLALSkel) → List (Sum Nat DLALSkel)
    | [] => []
    | .inl k :: as => .inl k :: mapDepth1SkelArgs f as
    | .inr u :: as => .inr (mapDepth1Skel f u) :: mapDepth1SkelArgs f as
end

/-- Fixed-depth two-phase stratified normalizer on `DLALSkel`. -/
def normAtDepthSkel (gas : Nat) : Nat → DLALSkel → DLALSkel
  | 0, s => normDepth0Skel gas s
  | d + 1, s => mapDepth1Skel (normAtDepthSkel gas d) (normDepth0Skel gas s)

private theorem findAppLin0a_eraseTy (f a : DLALTerm) (rf ra : Option DLALTerm) :
    (findAppLin0a f a rf ra).map eraseTy =
      findAppLin0aSkel (eraseTy f) (eraseTy a) (rf.map eraseTy) (ra.map eraseTy) := by
  cases f with
  | lamLin _ b =>
      simp only [findAppLin0a, eraseTy, findAppLin0aSkel, Option.map_some]
      exact congrArg some (eraseTy_substLin0 a b)
  | var _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ =>
      all_goals
        cases rf <;> cases ra <;> rfl

private theorem findAppImp0a_eraseTy (f : DLALTerm) (s : Option Nat) (a : DLALTerm)
    (rf : Option DLALTerm) :
    (findAppImp0a f s a rf).map eraseTy =
      findAppImp0aSkel (eraseTy f) s (eraseTy a) (rf.map eraseTy) := by
  cases f with
  | lamImp _ b =>
      simp only [findAppImp0a, eraseTy, findAppImp0aSkel, Option.map_some]
      exact congrArg some (eraseTy_substImp0 s a b)
  | var _ | lamLin _ _ | appLin _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ =>
      all_goals
        cases rf <;> rfl

private theorem findTApp0a_eraseTy (f : DLALTerm) (B : DLALType) (rf : Option DLALTerm) :
    (findTApp0a f B rf).map eraseTy = findTApp0aSkel (eraseTy f) (rf.map eraseTy) := by
  cases f with
  | tLam b =>
      simp only [findTApp0a, eraseTy, findTApp0aSkel, Option.map_some]
      exact congrArg some (eraseTy_tySubstTerm_all.1 b _)
  | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tApp _ _ =>
      all_goals
        cases rf <;> rfl

/-- `eraseTy` commutes with `findStep0a?` and `step0aTerm`. -/
theorem eraseTy_step0a (t : DLALTerm) :
    eraseTy (step0aTerm t) = step0aSkel (eraseTy t) := by
  have hall :
      (∀ t : DLALTerm, (findStep0a? t).map eraseTy = findStep0aSkel? (eraseTy t)) ∧
      (∀ (as : List (Sum Nat DLALTerm)) (b : DLALTerm) (pre : List (Sum Nat DLALTerm)),
        (findPara0a b pre as).map eraseTy =
          findPara0aSkel (eraseTy b) (eraseTyArgs pre) (eraseTyArgs as)) := by
    refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _; rfl
    · intro A b ih
      simp only [findStep0a?, eraseTy, findStep0aSkel?, ← ih]
      cases findStep0a? b <;> rfl
    · intro f a ihf iha
      simp only [findStep0a?, eraseTy, findStep0aSkel?, ← ihf, ← iha]
      exact findAppLin0a_eraseTy f a (findStep0a? f) (findStep0a? a)
    · intro _ b ih
      simp only [findStep0a?, eraseTy, findStep0aSkel?, ← ih]
      cases findStep0a? b <;> rfl
    · intro f s a ihf _
      simp only [findStep0a?, eraseTy, findStep0aSkel?, ← ihf]
      exact findAppImp0a_eraseTy f s a (findStep0a? f)
    · intro args b ihas _
      exact ihas b []
    · intro b ih
      simp only [findStep0a?, eraseTy, findStep0aSkel?, ← ih]
      cases findStep0a? b <;> rfl
    · intro f B ih
      simp only [findStep0a?, eraseTy, findStep0aSkel?, ← ih]
      exact findTApp0a_eraseTy f B (findStep0a? f)
    · intro _ _; rfl
    · intro k as ihas b pre
      have h := ihas b (pre ++ [.inl k])
      rw [eraseTyArgs_append] at h
      exact h
    · intro u as ihu ihas b pre
      dsimp only [findPara0a, eraseTyArgs, findPara0aSkel]
      cases hu : findStep0a? u with
      | some u' =>
          have ihu' : findStep0aSkel? (eraseTy u) = some (eraseTy u') := by rw [← ihu, hu]; rfl
          rw [ihu']; simp only [Option.map_some, eraseTy, eraseTyArgs_append, eraseTyArgs]
      | none =>
          have ihu' : findStep0aSkel? (eraseTy u) = none := by rw [← ihu, hu]; rfl
          rw [ihu']
          have h := ihas b (pre ++ [.inr u])
          rw [eraseTyArgs_append] at h
          exact h
  have h1 := hall.1 t
  dsimp only [step0aTerm, step0aSkel]
  cases hf : findStep0a? t with
  | none =>
      have hf' : findStep0aSkel? (eraseTy t) = none := by rw [← h1, hf]; rfl
      rw [hf']; rfl
  | some t' =>
      have hf' : findStep0aSkel? (eraseTy t) = some (eraseTy t') := by rw [← h1, hf]; rfl
      rw [hf']; rfl

private theorem findTopParaArg_eraseTy :
    ∀ (as pre : List (Sum Nat DLALTerm)),
      (findTopParaArg pre as).map
          (fun r => (eraseTyArgs r.1, eraseTyArgs r.2.1, eraseTy r.2.2.1, eraseTyArgs r.2.2.2)) =
        findTopParaArgSkel (eraseTyArgs pre) (eraseTyArgs as)
  | [], _ => rfl
  | .inl k :: rest, pre => by
      have h := findTopParaArg_eraseTy rest (pre ++ [.inl k])
      rw [eraseTyArgs_append] at h
      exact h
  | .inr u :: rest, pre => by
      have hnot : (∀ argsU bu, u ≠ .para argsU bu) →
          (findTopParaArg pre (.inr u :: rest)).map
            (fun r => (eraseTyArgs r.1, eraseTyArgs r.2.1, eraseTy r.2.2.1, eraseTyArgs r.2.2.2)) =
            findTopParaArgSkel (eraseTyArgs pre) (eraseTyArgs (.inr u :: rest)) := fun hnp => by
        have hu : findTopParaArg pre (.inr u :: rest) = findTopParaArg (pre ++ [.inr u]) rest := by
          cases u with
          | para _ _ => exact absurd rfl (hnp _ _)
          | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | tLam _ | tApp _ _ => rfl
        have hus : findTopParaArgSkel (eraseTyArgs pre) (eraseTyArgs (.inr u :: rest)) =
            findTopParaArgSkel (eraseTyArgs pre ++ [.inr (eraseTy u)]) (eraseTyArgs rest) := by
          cases u with
          | para _ _ => exact absurd rfl (hnp _ _)
          | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | tLam _ | tApp _ _ => rfl
        rw [hu, hus]
        have h := findTopParaArg_eraseTy rest (pre ++ [.inr u])
        rw [eraseTyArgs_append] at h
        exact h
      cases u with
      | para _ _ => rfl
      | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | tLam _ | tApp _ _ =>
          exact hnot (fun _ _ h => by cases h)

/-- `eraseTy` commutes with `findStep0b?` and `step0bTerm`. -/
theorem eraseTy_step0b (t : DLALTerm) :
    eraseTy (step0bTerm t) = step0bSkel (eraseTy t) := by
  have hall :
      (∀ t : DLALTerm, (findStep0b? t).map eraseTy = findStep0bSkel? (eraseTy t)) ∧
      (∀ (as : List (Sum Nat DLALTerm)) (b : DLALTerm) (pre : List (Sum Nat DLALTerm)),
        (findPara0b b pre as).map eraseTy =
          findPara0bSkel (eraseTy b) (eraseTyArgs pre) (eraseTyArgs as)) := by
    refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _; rfl
    · intro _ b ih
      simp only [findStep0b?, eraseTy, findStep0bSkel?, ← ih]
      cases findStep0b? b <;> rfl
    · intro f a ihf iha
      simp only [findStep0b?, eraseTy, findStep0bSkel?, ← ihf, ← iha]
      cases findStep0b? f <;> [cases findStep0b? a <;> rfl; rfl]
    · intro _ b ih
      simp only [findStep0b?, eraseTy, findStep0bSkel?, ← ih]
      cases findStep0b? b <;> rfl
    · intro f s a ihf _
      simp only [findStep0b?, eraseTy, findStep0bSkel?, ← ihf]
      cases findStep0b? f <;> rfl
    · intro args b ihas _
      have htop := findTopParaArg_eraseTy args []
      dsimp only [eraseTyArgs] at htop
      dsimp only [findStep0b?, eraseTy, findStep0bSkel?]
      cases ht : findTopParaArg [] args with
      | some r =>
          rcases r with ⟨pre, argsU, bu, post⟩
          rw [ht] at htop
          dsimp only [Option.map_some] at htop
          rw [← htop]
          simp [eraseTy, eraseTyArgs_append, eraseTy_paraMergeLin]
      | none =>
          rw [ht] at htop
          rw [← htop]
          exact ihas b []
    · intro b ih
      simp only [findStep0b?, eraseTy, findStep0bSkel?, ← ih]
      cases findStep0b? b <;> rfl
    · intro f B ih
      simp only [findStep0b?, eraseTy, findStep0bSkel?, ← ih]
      cases findStep0b? f <;> rfl
    · intro _ _; rfl
    · intro k as ihas b pre
      have h := ihas b (pre ++ [.inl k])
      rw [eraseTyArgs_append] at h
      exact h
    · intro u as ihu ihas b pre
      dsimp only [findPara0b, eraseTyArgs, findPara0bSkel]
      cases hu : findStep0b? u with
      | some u' =>
          have ihu' : findStep0bSkel? (eraseTy u) = some (eraseTy u') := by rw [← ihu, hu]; rfl
          rw [ihu']; simp only [Option.map_some, eraseTy, eraseTyArgs_append, eraseTyArgs]
      | none =>
          have ihu' : findStep0bSkel? (eraseTy u) = none := by rw [← ihu, hu]; rfl
          rw [ihu']
          have h := ihas b (pre ++ [.inr u])
          rw [eraseTyArgs_append] at h
          exact h
  have h1 := hall.1 t
  dsimp only [step0bTerm, step0bSkel]
  cases hf : findStep0b? t with
  | none =>
      have hf' : findStep0bSkel? (eraseTy t) = none := by rw [← h1, hf]; rfl
      rw [hf']; rfl
  | some t' =>
      have hf' : findStep0bSkel? (eraseTy t) = some (eraseTy t') := by rw [← h1, hf]; rfl
      rw [hf']; rfl

/-- `eraseTy` commutes with `normDepth0Term`. -/
theorem eraseTy_normDepth0 (gas : Nat) (t : DLALTerm) :
    eraseTy (normDepth0Term gas t) = normDepth0Skel gas (eraseTy t) := by
  have ha : ∀ k t, eraseTy (Nat.iterate step0aTerm k t) = Nat.iterate step0aSkel k (eraseTy t) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eraseTy_step0a, ih]
  have hb : ∀ k t, eraseTy (Nat.iterate step0bTerm k t) = Nat.iterate step0bSkel k (eraseTy t) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eraseTy_step0b, ih]
  unfold normDepth0Term normDepth0Skel
  rw [hb, ha]

/-- `eraseTy` commutes with `normalizeBoxes` / `mapDepth1Skel`. -/
theorem eraseTy_normalizeBoxes (inner : DLALTerm → DLALTerm × Nat) (innerS : DLALSkel → DLALSkel)
    (hinner : ∀ u, eraseTy (inner u).1 = innerS (eraseTy u)) :
    (∀ t, eraseTy (normalizeBoxes inner t).1 = mapDepth1Skel innerS (eraseTy t)) ∧
    (∀ as, eraseTyArgs (normalizeBoxesArgs inner as).1 = mapDepth1SkelArgs innerS (eraseTyArgs as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; rfl
  · intro _ _ ih; simp [normalizeBoxes, eraseTy, mapDepth1Skel, ih]
  · intro _ _ ihf iha; simp [normalizeBoxes, eraseTy, mapDepth1Skel, ihf, iha]
  · intro _ _ ih; simp [normalizeBoxes, eraseTy, mapDepth1Skel, ih]
  · intro _ _ a ihf _; simp [normalizeBoxes, eraseTy, mapDepth1Skel, ihf, hinner a]
  · intro _ b ihas _; simp [normalizeBoxes, eraseTy, mapDepth1Skel, ihas, hinner b]
  · intro _ ih; simp [normalizeBoxes, eraseTy, mapDepth1Skel, ih]
  · intro _ _ ih; simp [normalizeBoxes, eraseTy, mapDepth1Skel, ih]
  · rfl
  · intro _ _ ihas; simp [normalizeBoxesArgs, eraseTyArgs, mapDepth1SkelArgs, ihas]
  · intro _ _ ihu ihas; simp [normalizeBoxesArgs, eraseTyArgs, mapDepth1SkelArgs, ihu, ihas]

/-- `eraseTy` commutes with `normAtDepthTerm` / `normAtDepthSkel`. -/
theorem eraseTy_normAtDepth (gas : Nat) :
    ∀ (d : Nat) (t : DLALTerm),
      eraseTy (normAtDepthTerm gas d t) = normAtDepthSkel gas d (eraseTy t)
  | 0, t => eraseTy_normDepth0 gas t
  | d + 1, t => by
      dsimp only [normAtDepthTerm, normAtDepthSkel]
      rw [(eraseTy_normalizeBoxes _ (normAtDepthSkel gas d) (eraseTy_normAtDepth gas d)).1,
        eraseTy_normDepth0]

/-- Body decoder on `DLALSkel` matching `decodeWordBody`. -/
def decodeWordBodySkel (impTags linTags : List (Option Bool)) : DLALSkel → Word
  | .lamLin b => decodeWordBodySkel impTags (none :: linTags) b
  | .appLin (.var i) rest =>
      match (linTags[i]?).join with
      | some b => b :: decodeWordBodySkel impTags linTags rest
      | none => []
  | .para args b =>
      let linTags' := args.map fun
        | .inl k => (impTags[k]?).join
        | .inr (.var j) => (linTags[j]?).join
        | .inr _ => none
      decodeWordBodySkel [] linTags' b
  | _ => []

/-- Word decoder on `DLALSkel` matching `decodeDLALWord`, peeling outer `para` wrappers. -/
def decodeDLALWordSkel : DLALSkel → Word
  | .para _ b => decodeDLALWordSkel b
  | .tLam (.lamImp (.lamImp body)) => decodeWordBodySkel [some true, some false] [] body
  | _ => []

private theorem decodeWordBody_eraseTy (u : DLALTerm) :
    ∀ impTags linTags, decodeWordBody impTags linTags u =
      decodeWordBodySkel impTags linTags (eraseTy u) :=
  (dlalTerm_inductWithArgs
    (P := fun u => ∀ impTags linTags, decodeWordBody impTags linTags u =
      decodeWordBodySkel impTags linTags (eraseTy u))
    (Pargs := fun _ => True)
    (fun _ _ _ => rfl)
    (fun _ _ ih impTags linTags => ih impTags (none :: linTags))
    (fun f rest _ ihr impTags linTags => by
      cases f with
      | var i =>
          dsimp only [decodeWordBody, eraseTy, decodeWordBodySkel]
          cases (linTags[i]?).join with
          | none => rfl
          | some b => exact congrArg (b :: ·) (ihr impTags linTags)
      | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun args b _ ihb impTags linTags => by
      have hmap : args.map (fun
          | .inl k => (impTags[k]?).join
          | .inr (.var j) => (linTags[j]?).join
          | .inr _ => none) =
          (eraseTyArgs args).map (fun
          | .inl k => (impTags[k]?).join
          | .inr (.var j) => (linTags[j]?).join
          | .inr _ => none) := by
        induction args with
        | nil => rfl
        | cons x xs ihx =>
            cases x with
            | inl _ => simp [eraseTyArgs, ihx]
            | inr v => cases v <;> simp [eraseTyArgs, eraseTy, ihx]
      dsimp only [decodeWordBody, eraseTy, decodeWordBodySkel]
      rw [hmap]
      exact ihb [] _)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) trivial (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)).1 u

/-- `decodeDLALWord t` depends only on `eraseTy t`. -/
theorem decodeDLALWord_eraseTy : ∀ t : DLALTerm,
    decodeDLALWord t = decodeDLALWordSkel (eraseTy t)
  | .para _ b => decodeDLALWord_eraseTy b
  | .tLam (.lamImp _ (.lamImp _ d)) => decodeWordBody_eraseTy d [some true, some false] []
  | .tLam (.lamImp _ (.var _)) | .tLam (.lamImp _ (.lamLin _ _)) | .tLam (.lamImp _ (.appLin _ _))
  | .tLam (.lamImp _ (.appImp _ _ _)) | .tLam (.lamImp _ (.para _ _)) | .tLam (.lamImp _ (.tLam _))
  | .tLam (.lamImp _ (.tApp _ _)) | .tLam (.var _) | .tLam (.lamLin _ _) | .tLam (.appLin _ _)
  | .tLam (.appImp _ _ _) | .tLam (.para _ _) | .tLam (.tLam _) | .tLam (.tApp _ _)
  | .var _ | .lamLin _ _ | .appLin _ _ | .lamImp _ _ | .appImp _ _ _ | .tApp _ _ => rfl

private theorem findAppLin0a_sound {f a t' : DLALTerm}
    (ihf : ∀ {f'}, findStep0a? f = some f' → StepAt0 f f')
    (iha : ∀ {a'}, findStep0a? a = some a' → StepAt0 a a')
    (h : findAppLin0a f a (findStep0a? f) (findStep0a? a) = some t') : StepAt0 (.appLin f a) t' := by
  cases f with
  | lamLin A b =>
      simp only [findAppLin0a, Option.some.injEq] at h; subst h; exact .step0 .betaLin
  | var _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ =>
      dsimp only [findAppLin0a] at h
      cases hf : findStep0a? _ with
      | some f' => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact .appLinL (ihf hf)
      | none =>
          rw [hf] at h; simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨a', ha, rfl⟩; exact .appLinR (iha ha)

private theorem findAppImp0a_sound {f : DLALTerm} {s : Option Nat} {a t' : DLALTerm}
    (ihf : ∀ {f'}, findStep0a? f = some f' → StepAt0 f f')
    (h : findAppImp0a f s a (findStep0a? f) = some t') : StepAt0 (.appImp f s a) t' := by
  cases f with
  | lamImp A b =>
      simp only [findAppImp0a, Option.some.injEq] at h; subst h; exact .step0 .betaImp
  | var _ | lamLin _ _ | appLin _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ =>
      dsimp only [findAppImp0a] at h
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨f', hf, rfl⟩; exact .appImpL (ihf hf)

private theorem findTApp0a_sound {f : DLALTerm} {B : DLALType} {t' : DLALTerm}
    (ihf : ∀ {f'}, findStep0a? f = some f' → StepAt0 f f')
    (h : findTApp0a f B (findStep0a? f) = some t') : StepAt0 (.tApp f B) t' := by
  cases f with
  | tLam b =>
      simp only [findTApp0a, Option.some.injEq] at h; subst h; exact .step0 .betaForall
  | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tApp _ _ =>
      dsimp only [findTApp0a] at h
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨f', hf, rfl⟩; exact .tApp (ihf hf)

private theorem findStep0a?_sound_all :
    (∀ {t t' : DLALTerm}, findStep0a? t = some t' → StepAt0 t t') ∧
    (∀ {as : List (Sum Nat DLALTerm)} {b : DLALTerm} {pre : List (Sum Nat DLALTerm)} {t' : DLALTerm},
      findPara0a b pre as = some t' → StepAt0 (.para (pre ++ as) b) t') := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ h; simp [findStep0a?] at h
  · intro _ b ih t' h
    simp only [findStep0a?, Option.map_eq_some_iff] at h
    rcases h with ⟨b', hb, rfl⟩; exact .lamLin (ih hb)
  · intro f a ihf iha t' h
    exact findAppLin0a_sound ihf iha h
  · intro _ b ih t' h
    simp only [findStep0a?, Option.map_eq_some_iff] at h
    rcases h with ⟨b', hb, rfl⟩; exact .lamImp (ih hb)
  · intro f s a ihf _ t' h
    exact findAppImp0a_sound ihf h
  · intro args b ihas _ t' h; exact ihas h
  · intro b ih t' h
    simp only [findStep0a?, Option.map_eq_some_iff] at h
    rcases h with ⟨b', hb, rfl⟩; exact .tLam (ih hb)
  · intro f B ih t' h
    exact findTApp0a_sound ih h
  · intro _ _ _ h; simp [findPara0a] at h
  · intro k as ihas b pre t' h
    have h' := ihas (b := b) (pre := pre ++ [.inl k]) h
    simpa [List.append_assoc] using h'
  · intro u as ihu ihas b pre t' h
    dsimp only [findPara0a] at h
    cases hu : findStep0a? u with
    | some u' =>
        rw [hu] at h; simp only [Option.some.injEq] at h; subst h
        exact .paraArg pre as b (ihu hu)
    | none =>
        rw [hu] at h
        have h' := ihas (b := b) (pre := pre ++ [.inr u]) h
        simpa [List.append_assoc] using h'

/-- Soundness of `findStep0a?`: any returned contractum is a valid `StepAt0` step. -/
theorem findStep0a?_sound {t t' : DLALTerm} (h : findStep0a? t = some t') : StepAt0 t t' :=
  findStep0a?_sound_all.1 h

private theorem findTopParaArg_sound :
    ∀ (as pre : List (Sum Nat DLALTerm)) {pre' argsU bu post},
      findTopParaArg pre as = some (pre', argsU, bu, post) →
      pre ++ as = pre' ++ .inr (.para argsU bu) :: post
  | [], _, _, _, _, _, h => by simp [findTopParaArg] at h
  | .inl k :: rest, pre, _, _, _, _, h => by
      have ih := findTopParaArg_sound rest (pre ++ [.inl k]) h
      simpa [List.append_assoc] using ih
  | .inr u :: rest, pre, pre', argsU, bu, post, h => by
      cases u with
      | para asU bU =>
          simp only [findTopParaArg, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | tLam _ | tApp _ _ =>
          have ih := findTopParaArg_sound rest (pre ++ [.inr _]) h
          simpa [findTopParaArg, List.append_assoc] using ih

private theorem findTopParaArg_none :
    ∀ (as pre : List (Sum Nat DLALTerm)),
      findTopParaArg pre as = none → ∀ argsU bu, Sum.inr (.para argsU bu) ∉ as
  | [], _, _ => fun _ _ h => by simp at h
  | .inl _ :: rest, pre, h => fun argsU bu hm => by
      simp only [List.mem_cons] at hm
      rcases hm with h1 | h2
      · cases h1
      · exact findTopParaArg_none rest (pre ++ [.inl _]) h argsU bu h2
  | .inr u :: rest, pre, h => fun argsU bu hm => by
      cases u with
      | para _ _ => simp [findTopParaArg] at h
      | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | tLam _ | tApp _ _ =>
          simp only [List.mem_cons] at hm
          rcases hm with h1 | h2
          · cases h1
          · exact findTopParaArg_none rest (pre ++ [.inr _]) h argsU bu h2

private theorem findStep0b?_sound_all :
    (∀ {t t' : DLALTerm}, findStep0b? t = some t' → StepAt0 t t') ∧
    (∀ {as : List (Sum Nat DLALTerm)} {b : DLALTerm} {pre : List (Sum Nat DLALTerm)} {t' : DLALTerm},
      findPara0b b pre as = some t' → StepAt0 (.para (pre ++ as) b) t') := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ h; simp [findStep0b?] at h
  · intro _ b ih t' h
    simp only [findStep0b?, Option.map_eq_some_iff] at h
    rcases h with ⟨b', hb, rfl⟩; exact .lamLin (ih hb)
  · intro f a ihf iha t' h
    dsimp only [findStep0b?] at h
    cases hf : findStep0b? f with
    | some f' => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact .appLinL (ihf hf)
    | none =>
        rw [hf] at h; simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨a', ha, rfl⟩; exact .appLinR (iha ha)
  · intro _ b ih t' h
    simp only [findStep0b?, Option.map_eq_some_iff] at h
    rcases h with ⟨b', hb, rfl⟩; exact .lamImp (ih hb)
  · intro f s a ihf _ t' h
    cases hf : findStep0b? f with
    | none => simp [findStep0b?, hf] at h
    | some f' =>
        simp only [findStep0b?, hf, Option.map_some, Option.some.injEq] at h
        subst h; exact .appImpL (ihf hf)
  · intro args b ihas _ t' h
    dsimp only [findStep0b?] at h
    cases ht : findTopParaArg [] args with
    | some r =>
        rcases r with ⟨pre, argsU, bu, post⟩
        rw [ht] at h; simp only [Option.some.injEq] at h; subst h
        have hsp := findTopParaArg_sound args [] ht
        simp only [List.nil_append] at hsp
        rw [hsp]
        exact .step0 (.betaParaPara pre argsU bu post b)
    | none => rw [ht] at h; exact ihas h
  · intro b ih t' h
    simp only [findStep0b?, Option.map_eq_some_iff] at h
    rcases h with ⟨b', hb, rfl⟩; exact .tLam (ih hb)
  · intro f B ih t' h
    cases hf : findStep0b? f with
    | none => simp [findStep0b?, hf] at h
    | some f' =>
        simp only [findStep0b?, hf, Option.map_some, Option.some.injEq] at h
        subst h; exact .tApp (ih hf)
  · intro _ _ _ h; simp [findPara0b] at h
  · intro k as ihas b pre t' h
    have h' := ihas (b := b) (pre := pre ++ [.inl k]) h
    simpa [List.append_assoc] using h'
  · intro u as ihu ihas b pre t' h
    dsimp only [findPara0b] at h
    cases hu : findStep0b? u with
    | some u' =>
        rw [hu] at h; simp only [Option.some.injEq] at h; subst h
        exact .paraArg pre as b (ihu hu)
    | none =>
        rw [hu] at h
        have h' := ihas (b := b) (pre := pre ++ [.inr u]) h
        simpa [List.append_assoc] using h'

/-- Soundness of `findStep0b?`: any returned contractum is a valid `StepAt0` step. -/
theorem findStep0b?_sound {t t' : DLALTerm} (h : findStep0b? t = some t') : StepAt0 t t' :=
  findStep0b?_sound_all.1 h

mutual
  /-- Absence of depth-`0` non-`para` redexes (`betaLin`, `betaImp`, `betaForall`). -/
  def NoBeta0a : DLALTerm → Prop
    | .var _ => True
    | .lamLin _ b => NoBeta0a b
    | .appLin f a => (∀ A b, f ≠ .lamLin A b) ∧ NoBeta0a f ∧ NoBeta0a a
    | .lamImp _ b => NoBeta0a b
    | .appImp f _ _ => (∀ A b, f ≠ .lamImp A b) ∧ NoBeta0a f
    | .para args _ => NoBeta0aArgs args
    | .tLam b => NoBeta0a b
    | .tApp f _ => (∀ b, f ≠ .tLam b) ∧ NoBeta0a f

  /-- Spine helper for `NoBeta0a`. -/
  def NoBeta0aArgs : List (Sum Nat DLALTerm) → Prop
    | [] => True
    | .inl _ :: as => NoBeta0aArgs as
    | .inr u :: as => NoBeta0a u ∧ NoBeta0aArgs as
end

private theorem noBeta0aArgs_iff : ∀ as : List (Sum Nat DLALTerm),
    NoBeta0aArgs as ↔ ∀ x ∈ as, match x with | .inl _ => True | .inr u => NoBeta0a u
  | [] => Iff.intro (fun _ _ h => nomatch h) (fun _ => trivial)
  | .inl _ :: as => by
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · trivial
        · exact (noBeta0aArgs_iff as).1 h x hrest
      · intro h; exact (noBeta0aArgs_iff as).2 fun x hx => h x (List.mem_cons_of_mem _ hx)
  | .inr u :: as => by
      constructor
      · intro ⟨hu, has⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact hu
        · exact (noBeta0aArgs_iff as).1 has x hrest
      · intro h; exact ⟨h _ List.mem_cons_self, (noBeta0aArgs_iff as).2 fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

@[simp] private theorem noBeta0aArgs_append (as₁ as₂ : List (Sum Nat DLALTerm)) :
    NoBeta0aArgs (as₁ ++ as₂) ↔ NoBeta0aArgs as₁ ∧ NoBeta0aArgs as₂ := by
  induction as₁ with
  | nil => simp [NoBeta0aArgs]
  | cons x xs ih => cases x <;> simp [NoBeta0aArgs, ih, and_assoc]

mutual
  /-- Absence of depth-`0` `betaParaPara` redexes. -/
  def NoBeta0b : DLALTerm → Prop
    | .var _ => True
    | .lamLin _ b => NoBeta0b b
    | .appLin f a => NoBeta0b f ∧ NoBeta0b a
    | .lamImp _ b => NoBeta0b b
    | .appImp f _ _ => NoBeta0b f
    | .para args _ => NoBeta0bArgs args
    | .tLam b => NoBeta0b b
    | .tApp f _ => NoBeta0b f

  /-- Spine helper for `NoBeta0b`. -/
  def NoBeta0bArgs : List (Sum Nat DLALTerm) → Prop
    | [] => True
    | .inl _ :: as => NoBeta0bArgs as
    | .inr u :: as => (∀ argsU bu, u ≠ .para argsU bu) ∧ NoBeta0b u ∧ NoBeta0bArgs as
end

private theorem noBeta0bArgs_iff : ∀ as : List (Sum Nat DLALTerm),
    NoBeta0bArgs as ↔ ∀ x ∈ as, match x with
      | .inl _ => True
      | .inr u => (∀ argsU bu, u ≠ .para argsU bu) ∧ NoBeta0b u
  | [] => Iff.intro (fun _ _ h => nomatch h) (fun _ => trivial)
  | .inl _ :: as => by
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · trivial
        · exact (noBeta0bArgs_iff as).1 h x hrest
      · intro h; exact (noBeta0bArgs_iff as).2 fun x hx => h x (List.mem_cons_of_mem _ hx)
  | .inr u :: as => by
      constructor
      · intro ⟨hnp, hu, has⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact ⟨hnp, hu⟩
        · exact (noBeta0bArgs_iff as).1 has x hrest
      · intro h
        have h0 := h _ List.mem_cons_self
        exact ⟨h0.1, h0.2, (noBeta0bArgs_iff as).2 fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem findAppLin0a_none {f a : DLALTerm}
    (ihf : findStep0a? f = none → NoBeta0a f)
    (iha : findStep0a? a = none → NoBeta0a a)
    (h : findAppLin0a f a (findStep0a? f) (findStep0a? a) = none) :
    (∀ A b, f ≠ .lamLin A b) ∧ NoBeta0a f ∧ NoBeta0a a := by
  cases f with
  | lamLin _ _ => simp [findAppLin0a] at h
  | var _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ =>
      dsimp only [findAppLin0a] at h
      cases hf : findStep0a? _ with
      | some _ => rw [hf] at h; simp at h
      | none =>
          rw [hf] at h; simp only [Option.map_eq_none_iff] at h
          exact ⟨fun _ _ => nofun, ihf hf, iha h⟩

private theorem findAppImp0a_none {f : DLALTerm} {s : Option Nat} {a : DLALTerm}
    (ihf : findStep0a? f = none → NoBeta0a f)
    (h : findAppImp0a f s a (findStep0a? f) = none) :
    (∀ A b, f ≠ .lamImp A b) ∧ NoBeta0a f := by
  cases f with
  | lamImp _ _ => simp [findAppImp0a] at h
  | var _ | lamLin _ _ | appLin _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ =>
      dsimp only [findAppImp0a] at h
      simp only [Option.map_eq_none_iff] at h
      exact ⟨fun _ _ => nofun, ihf h⟩

private theorem findTApp0a_none {f : DLALTerm} {B : DLALType}
    (ihf : findStep0a? f = none → NoBeta0a f)
    (h : findTApp0a f B (findStep0a? f) = none) :
    (∀ b, f ≠ .tLam b) ∧ NoBeta0a f := by
  cases f with
  | tLam _ => simp [findTApp0a] at h
  | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tApp _ _ =>
      dsimp only [findTApp0a] at h
      simp only [Option.map_eq_none_iff] at h
      exact ⟨fun _ => nofun, ihf h⟩

private theorem findStep0a?_none_noBeta :
    (∀ {t : DLALTerm}, findStep0a? t = none → NoBeta0a t) ∧
    (∀ {as : List (Sum Nat DLALTerm)} {b : DLALTerm} {pre : List (Sum Nat DLALTerm)},
      findPara0a b pre as = none → ∀ x ∈ as, match x with | .inl _ => True | .inr u => NoBeta0a u) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _; trivial
  · intro _ b ih h; simp only [findStep0a?, Option.map_eq_none_iff] at h; exact ih h
  · intro f a ihf iha h; exact findAppLin0a_none ihf iha h
  · intro _ b ih h; simp only [findStep0a?, Option.map_eq_none_iff] at h; exact ih h
  · intro f s a ihf _ h; exact findAppImp0a_none ihf h
  · intro args b ihas _ h; exact (noBeta0aArgs_iff args).2 (ihas h)
  · intro b ih h; simp only [findStep0a?, Option.map_eq_none_iff] at h; exact ih h
  · intro f B ih h; exact findTApp0a_none ih h
  · intro _ _ _ _ hx; cases hx
  · intro k as ihas b pre h x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · trivial
    · exact ihas (b := b) (pre := pre ++ [.inl k]) h x hrest
  · intro u as ihu ihas b pre h x hx
    dsimp only [findPara0a] at h
    cases hu : findStep0a? u with
    | some _ => rw [hu] at h; simp at h
    | none =>
        rw [hu] at h
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact ihu hu
        · exact ihas (b := b) (pre := pre ++ [.inr u]) h x hrest

private theorem findStep0b?_none_noBeta :
    (∀ {t : DLALTerm}, findStep0b? t = none → NoBeta0b t) ∧
    (∀ {as : List (Sum Nat DLALTerm)} {b : DLALTerm} {pre : List (Sum Nat DLALTerm)},
      (∀ argsU bu, Sum.inr (.para argsU bu) ∉ as) →
      findPara0b b pre as = none →
      ∀ x ∈ as, match x with
        | .inl _ => True
        | .inr u => (∀ argsU bu, u ≠ .para argsU bu) ∧ NoBeta0b u) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _; trivial
  · intro _ b ih h; simp only [findStep0b?, Option.map_eq_none_iff] at h; exact ih h
  · intro f a ihf iha h
    dsimp only [findStep0b?] at h
    cases hf : findStep0b? f with
    | some _ => rw [hf] at h; simp at h
    | none =>
        rw [hf] at h; simp only [Option.map_eq_none_iff] at h
        exact ⟨ihf hf, iha h⟩
  · intro _ b ih h; simp only [findStep0b?, Option.map_eq_none_iff] at h; exact ih h
  · intro f s a ihf _ h
    simp only [findStep0b?, Option.map_eq_none_iff] at h; exact ihf h
  · intro args b ihas _ h
    dsimp only [findStep0b?] at h
    cases ht : findTopParaArg [] args with
    | some _ => rw [ht] at h; simp at h
    | none =>
        rw [ht] at h
        exact (noBeta0bArgs_iff args).2 (ihas (findTopParaArg_none args [] ht) h)
  · intro b ih h; simp only [findStep0b?, Option.map_eq_none_iff] at h; exact ih h
  · intro f B ih h; simp only [findStep0b?, Option.map_eq_none_iff] at h; exact ih h
  · intro _ _ _ _ _ hx; cases hx
  · intro k as ihas b pre hnp h x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · trivial
    · exact ihas (fun argsU bu hm => hnp argsU bu (List.mem_cons_of_mem _ hm)) h x hrest
  · intro u as ihu ihas b pre hnp h x hx
    dsimp only [findPara0b] at h
    cases hu : findStep0b? u with
    | some _ => rw [hu] at h; simp at h
    | none =>
        rw [hu] at h
        rcases List.mem_cons.mp hx with rfl | hrest
        · refine ⟨fun argsU bu heq => ?_, ihu hu⟩
          subst heq; exact hnp argsU bu List.mem_cons_self
        · exact ihas (fun argsU bu hm => hnp argsU bu (List.mem_cons_of_mem _ hm)) h x hrest

private theorem noBeta0a_and_0b_to_isStep0Normal :
    ∀ {t : DLALTerm}, NoBeta0a t → NoBeta0b t → IsStep0Normal t := by
  intro t ha hb t' hs
  induction hs with
  | step0 h0 =>
      cases h0 with
      | betaLin => exact ha.1 _ _ rfl
      | betaImp => exact ha.1 _ _ rfl
      | betaForall => exact ha.1 _ rfl
      | betaParaPara pre argsU bu post _ =>
          exact ((noBeta0bArgs_iff _).1 hb (.inr (.para argsU bu)) (by simp)).1 argsU bu rfl
  | lamLin _ ih => exact ih ha hb
  | appLinL _ ih => exact ih ha.2.1 hb.1
  | appLinR _ ih => exact ih ha.2.2 hb.2
  | lamImp _ ih => exact ih ha hb
  | appImpL _ ih => exact ih ha.2 hb
  | paraArg pre post _ _ ih =>
      refine ih ((noBeta0aArgs_iff _).1 ha (.inr _) ?_) ((noBeta0bArgs_iff _).1 hb (.inr _) ?_).2 <;> simp
  | tLam _ ih => exact ih ha hb
  | tApp _ ih => exact ih ha.2 hb

private theorem step0b_preserves_noBeta0a :
    ∀ {t t' : DLALTerm}, findStep0b? t = some t' → NoBeta0a t → NoBeta0a t' := by
  have hn_pres : ∀ {t t' : DLALTerm}, findStep0b? t = some t' →
      ((∀ A b, t ≠ .lamLin A b) → ∀ A b, t' ≠ .lamLin A b) ∧
      ((∀ A b, t ≠ .lamImp A b) → ∀ A b, t' ≠ .lamImp A b) ∧
      ((∀ b, t ≠ .tLam b) → ∀ b, t' ≠ .tLam b) := by
    intro t t' ht
    cases t with
    | var _ => simp [findStep0b?] at ht
    | lamLin _ _ =>
        dsimp only [findStep0b?] at ht
        simp only [Option.map_eq_some_iff] at ht; rcases ht with ⟨_, _, rfl⟩
        exact ⟨fun h _ _ _ => (h _ _ rfl).elim, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | appLin f a =>
        dsimp only [findStep0b?] at ht
        cases hf : findStep0b? f with
        | some f' =>
            rw [hf] at ht; simp only [Option.some.injEq] at ht; subst ht
            exact ⟨fun _ _ _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
        | none =>
            rw [hf] at ht; simp only [Option.map_eq_some_iff] at ht; rcases ht with ⟨_, _, rfl⟩
            exact ⟨fun _ _ _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | lamImp _ _ =>
        dsimp only [findStep0b?] at ht
        simp only [Option.map_eq_some_iff] at ht; rcases ht with ⟨_, _, rfl⟩
        exact ⟨fun _ _ _ => nofun, fun h _ _ _ => (h _ _ rfl).elim, fun _ _ => nofun⟩
    | appImp _ _ _ =>
        dsimp only [findStep0b?] at ht
        simp only [Option.map_eq_some_iff] at ht; rcases ht with ⟨_, _, rfl⟩
        exact ⟨fun _ _ _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | para as _ =>
        dsimp only [findStep0b?] at ht
        cases ht2 : findTopParaArg [] as with
        | some r =>
            rcases r with ⟨_, _, _, _⟩; rw [ht2] at ht; simp only [Option.some.injEq] at ht; subst ht
            exact ⟨fun _ _ _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
        | none =>
            rw [ht2] at ht
            have hp : ∃ args' b', t' = .para args' b' := by
              suffices hgen : ∀ pre as, findPara0b _ pre as = some t' → ∃ args' b', t' = .para args' b' from
                hgen [] as ht
              intro pre as
              induction as generalizing pre with
              | nil => intro h0; simp [findPara0b] at h0
              | cons x xs ihx =>
                  intro h0
                  cases x with
                  | inl k => exact ihx (pre ++ [.inl k]) h0
                  | inr u =>
                      dsimp only [findPara0b] at h0
                      cases hu : findStep0b? u with
                      | some _ => rw [hu] at h0; simp only [Option.some.injEq] at h0; exact ⟨_, _, h0.symm⟩
                      | none => rw [hu] at h0; exact ihx (pre ++ [.inr u]) h0
            rcases hp with ⟨_, _, rfl⟩
            exact ⟨fun _ _ _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | tLam _ =>
        dsimp only [findStep0b?] at ht
        simp only [Option.map_eq_some_iff] at ht; rcases ht with ⟨_, _, rfl⟩
        exact ⟨fun _ _ _ => nofun, fun _ _ _ => nofun, fun h _ _ => (h _ rfl).elim⟩
    | tApp _ _ =>
        dsimp only [findStep0b?] at ht
        simp only [Option.map_eq_some_iff] at ht; rcases ht with ⟨_, _, rfl⟩
        exact ⟨fun _ _ _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have hrec :
      (∀ t t', findStep0b? t = some t' → NoBeta0a t → NoBeta0a t') ∧
      (∀ as b pre t', findPara0b b pre as = some t' →
        NoBeta0aArgs (pre ++ as) → NoBeta0a t') := by
    refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _ _ h; simp [findStep0b?] at h
    · intro _ _ ih t' h hn
      simp only [findStep0b?, Option.map_eq_some_iff] at h; rcases h with ⟨b', hb, rfl⟩
      exact ih b' hb hn
    · intro f a ihf iha t' h hn
      dsimp only [findStep0b?] at h
      cases hf : findStep0b? f with
      | some f' =>
          rw [hf] at h; simp only [Option.some.injEq] at h; subst h
          exact ⟨(hn_pres hf).1 hn.1, ihf f' hf hn.2.1, hn.2.2⟩
      | none =>
          rw [hf] at h; simp only [Option.map_eq_some_iff] at h; rcases h with ⟨a', ha, rfl⟩
          exact ⟨hn.1, hn.2.1, iha a' ha hn.2.2⟩
    · intro _ _ ih t' h hn
      simp only [findStep0b?, Option.map_eq_some_iff] at h; rcases h with ⟨b', hb, rfl⟩
      exact ih b' hb hn
    · intro f s a ihf _ t' h hn
      simp only [findStep0b?, Option.map_eq_some_iff] at h; rcases h with ⟨f', hf, rfl⟩
      exact ⟨(hn_pres hf).2.1 hn.1, ihf f' hf hn.2⟩
    · intro args b ihas _ t' h hn
      dsimp only [findStep0b?] at h
      cases ht : findTopParaArg [] args with
      | some r =>
          rcases r with ⟨pre, argsU, bu, post⟩
          rw [ht] at h; simp only [Option.some.injEq] at h; subst h
          have hsp := findTopParaArg_sound args [] ht
          simp only [List.nil_append] at hsp
          change NoBeta0aArgs args at hn
          rw [hsp] at hn
          simp only [NoBeta0a, noBeta0aArgs_append, NoBeta0aArgs] at hn ⊢
          exact ⟨⟨hn.1, hn.2.1⟩, hn.2.2⟩
      | none =>
          rw [ht] at h
          exact ihas b [] t' h hn
    · intro _ ih t' h hn
      simp only [findStep0b?, Option.map_eq_some_iff] at h; rcases h with ⟨b', hb, rfl⟩
      exact ih b' hb hn
    · intro _ _ ih t' h hn
      simp only [findStep0b?, Option.map_eq_some_iff] at h; rcases h with ⟨f', hf, rfl⟩
      exact ⟨(hn_pres hf).2.2 hn.1, ih f' hf hn.2⟩
    · intro _ _ _ h; simp [findPara0b] at h
    · intro k as ihas b pre t' h hn
      exact ihas b (pre ++ [.inl k]) t' h (by simpa [List.append_assoc] using hn)
    · intro u as ihu ihas b pre t' h hn
      dsimp only [findPara0b] at h
      cases hu : findStep0b? u with
      | some u' =>
          rw [hu] at h; simp only [Option.some.injEq] at h; subst h
          simp only [NoBeta0a, noBeta0aArgs_append, NoBeta0aArgs] at hn ⊢
          exact ⟨hn.1, ihu u' hu hn.2.1, hn.2.2⟩
      | none =>
          rw [hu] at h
          exact ihas b (pre ++ [.inr u]) t' h (by simpa [List.append_assoc] using hn)
  exact hrec.1

/-- Decomposition of `fullSize` into depth-`0` size, depth-`0` `.inl` slots, and depth-`1` bodies. -/
theorem fullSize_eq_size0_add_inl_add_box1 :
    (∀ t : DLALTerm, fullSize t = size0 t + inlCount0 t + box1BodySum t) ∧
    (∀ as : List (Sum Nat DLALTerm), fullSizeArgs as = size0Args as + inlCount0Args as + box1BodySumArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [fullSize, fullSizeArgs, size0, size0Args, inlCount0, inlCount0Args,
      box1BodySum, box1BodySumArgs, *] <;> omega

private theorem inlCount0_renLin :
    (∀ t ρ, inlCount0 (renLin ρ t) = inlCount0 t) ∧
    (∀ as ρ, inlCount0Args (renLinArgs ρ as) = inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [renLin, renLinArgs, inlCount0, inlCount0Args, *]

private theorem inlCount0_renImp :
    (∀ t ρ, inlCount0 (renImp ρ t) = inlCount0 t) ∧
    (∀ as ρ, inlCount0Args (renImpArgs ρ as) = inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [renImp, renImpArgs, inlCount0, inlCount0Args, *]

private theorem inlCount0_tySubstTerm :
    (∀ t σ, inlCount0 (tySubstTerm σ t) = inlCount0 t) ∧
    (∀ as σ, inlCount0Args (tySubstTermArgs σ as) = inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [tySubstTerm, tySubstTermArgs, inlCount0, inlCount0Args, *]

private theorem inlCount0_tyRenameTerm :
    (∀ t ξ, inlCount0 (tyRenameTerm ξ t) = inlCount0 t) ∧
    (∀ as ξ, inlCount0Args (tyRenameTermArgs ξ as) = inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [tyRenameTerm, tyRenameTermArgs, inlCount0, inlCount0Args, *]

private theorem inlCount0_substLin_of_occ_zero :
    (∀ (t : DLALTerm) (σ : Nat → DLALTerm),
      (∀ y, 0 < occLin y t → inlCount0 (σ y) = 0) → inlCount0 (substLin σ t) = inlCount0 t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (σ : Nat → DLALTerm),
      (∀ y, 0 < occLinArgs y as → inlCount0 (σ y) = 0) → inlCount0Args (substLinArgs σ as) = inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i σ hσ; simp only [substLin, inlCount0]; exact hσ i (by simp [occLin])
  · intro _ b ih σ hσ
    simp only [substLin, inlCount0]
    refine ih _ fun y hy => ?_
    cases y with
    | zero => rfl
    | succ n =>
        simp only [liftLinSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel, inlCount0_renLin.1]
        exact hσ n hy
  · intro f a ihf iha σ hσ
    simp only [substLin, inlCount0]
    rw [ihf σ (fun y hy => hσ y (by simp only [occLin]; omega)),
        iha σ (fun y hy => hσ y (by simp only [occLin]; omega))]
  · intro _ b ih σ hσ
    simp only [substLin, inlCount0]
    exact ih _ fun y hy => by simp only [shiftImpInLinSubst, inlCount0_renImp.1]; exact hσ y hy
  · intro f _ _ ihf _ σ hσ; exact ihf σ hσ
  · intro as _ ihas _ σ hσ; exact ihas σ hσ
  · intro b ih σ hσ
    simp only [substLin, inlCount0]
    refine ih _ fun y hy => ?_
    simpa [tyShiftTerm, inlCount0_tyRenameTerm.1] using hσ y hy
  · intro _ _ ih σ hσ; exact ih σ hσ
  · intro _ _; rfl
  · intro _ _ ihas σ hσ; simp only [substLinArgs, inlCount0Args]; rw [ihas σ hσ]
  · intro u as ihu ihas σ hσ
    simp only [substLinArgs, inlCount0Args]
    rw [ihu σ (fun y hy => hσ y (by simp only [occLinArgs]; omega)),
        ihas σ (fun y hy => hσ y (by simp only [occLinArgs]; omega))]

private theorem occLin_zero_substLin_inlCount0 (t : DLALTerm) (x : Nat) (a : DLALTerm)
    (hx : occLin x t = 0) :
    inlCount0 (substLin (fun y => if y = x then a else .var (if y < x then y else y - 1)) t) =
      inlCount0 t :=
  inlCount0_substLin_of_occ_zero.1 t _ fun y hy => by
    have hyx : y ≠ x := fun he => by subst he; omega
    simp [hyx, inlCount0]

private theorem occLinArgs_zero_substLin_inlCount0 (as : List (Sum Nat DLALTerm)) (x : Nat) (a : DLALTerm)
    (hx : occLinArgs x as = 0) :
    inlCount0Args (substLinArgs (fun y => if y = x then a else .var (if y < x then y else y - 1)) as) =
      inlCount0Args as :=
  inlCount0_substLin_of_occ_zero.2 as _ fun y hy => by
    have hyx : y ≠ x := fun he => by subst he; omega
    simp [hyx, inlCount0]

private theorem inlCount0_substLin0_le {a b : DLALTerm} (ho : occLin 0 b ≤ 1) :
    inlCount0 (substLin0 a b) ≤ inlCount0 a + inlCount0 b := by
  have h :
      (∀ t (x : Nat) (u : DLALTerm), occLin x t ≤ 1 →
        inlCount0 (substLin (fun y => if y = x then u else .var (if y < x then y else y - 1)) t) ≤
          inlCount0 u + inlCount0 t) ∧
      (∀ as (x : Nat) (u : DLALTerm), occLinArgs x as ≤ 1 →
        inlCount0Args (substLinArgs (fun y => if y = x then u else .var (if y < x then y else y - 1)) as) ≤
          inlCount0 u + inlCount0Args as) := by
    refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i x u _; dsimp [substLin]
      split_ifs <;> simp [inlCount0]
    · intro _ b ih x u hb
      have hcongr : liftLinSubst 1 (fun y => if y = x then u else .var (if y < x then y else y - 1)) =
          fun y => if y = x + 1 then renLin Nat.succ u else .var (if y < x + 1 then y else y - 1) := by
        funext y; cases y with
        | zero => rfl
        | succ n =>
            simp only [liftLinSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
            by_cases hn : n = x
            · subst hn; simp
            · simp only [hn, ↓reduceIte, show ¬ n + 1 = x + 1 by omega]
              by_cases hl : n < x
              · simp [hl, renLin, show n + 1 < x + 1 by omega]
              · simp only [hl, ↓reduceIte, renLin, show ¬ n + 1 < x + 1 by omega]
                congr 2; omega
      simp only [substLin, hcongr, inlCount0]
      have := ih (x + 1) (renLin Nat.succ u) hb
      rwa [inlCount0_renLin.1] at this
    · intro f a ihf iha x u hocc
      simp only [occLin] at hocc
      simp only [substLin, inlCount0]
      rcases Nat.eq_zero_or_pos (occLin x f) with hf0 | hfpos
      · have hz := occLin_zero_substLin_inlCount0 f x u hf0
        have ha := iha x u (by omega)
        omega
      · have ha0 : occLin x a = 0 := by omega
        have hz := occLin_zero_substLin_inlCount0 a x u ha0
        have hf := ihf x u (by omega)
        omega
    · intro _ b ih x u hb
      have hcongr : shiftImpInLinSubst (fun y => if y = x then u else .var (if y < x then y else y - 1)) =
          fun y => if y = x then renImp Nat.succ u else .var (if y < x then y else y - 1) := by
        funext y; dsimp [shiftImpInLinSubst]
        split_ifs <;> rfl
      simp only [substLin, hcongr, inlCount0]
      have := ih x (renImp Nat.succ u) hb
      rwa [inlCount0_renImp.1] at this
    · intro f _ _ ihf _ x u hocc; exact ihf x u hocc
    · intro as _ ihas _ x u hocc; exact ihas x u hocc
    · intro b ih x u hb
      have hcongr : (fun x_1 => tyShiftTerm (if x_1 = x then u else .var (if x_1 < x then x_1 else x_1 - 1))) =
          fun y => if y = x then tyShiftTerm u else .var (if y < x then y else y - 1) := by
        funext y; split_ifs <;> rfl
      simp only [substLin, hcongr, inlCount0]
      have := ih x (tyShiftTerm u) hb
      have hty : inlCount0 (tyShiftTerm u) = inlCount0 u := inlCount0_tyRenameTerm.1 u _
      rwa [hty] at this
    · intro _ _ ih x u hocc; exact ih x u hocc
    · intro _ _ _; exact Nat.zero_le _
    · intro _ _ ihas x u hocc; have := ihas x u hocc; simp only [substLinArgs, inlCount0Args]; omega
    · intro u' as ihu ihas x u hocc
      simp only [occLinArgs] at hocc
      simp only [substLinArgs, inlCount0Args]
      rcases Nat.eq_zero_or_pos (occLin x u') with hu0 | hupos
      · have hz := occLin_zero_substLin_inlCount0 u' x u hu0
        have ha := ihas x u (by omega); omega
      · have ha0 : occLinArgs x as = 0 := by omega
        have hz := occLinArgs_zero_substLin_inlCount0 as x u ha0
        have hu := ihu x u (by omega); omega
  have hsub : substLin0 a b = substLin (fun y => if y = 0 then a else .var (if y < 0 then y else y - 1)) b :=
    substLin_congr_all.1 b _ _ fun y => by cases y <;> simp
  rw [hsub]
  exact h.1 b 0 a ho

private theorem inlCount0_substImp_le :
    (∀ (t : DLALTerm) (k : Nat) (s : Option Nat) (arg : DLALTerm),
      inlCount0 (substImp k s arg t) ≤ inlCount0 t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (k : Nat) (s : Option Nat) (arg : DLALTerm),
      inlCount0Args (substImpPara k s arg as).1 ≤ inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; exact Nat.zero_le _
  · intro _ _ ih k s arg; simp only [substImp, inlCount0]; exact ih k s arg
  · intro _ _ ihf iha k s arg
    simp only [substImp, inlCount0]
    exact Nat.add_le_add (ihf k s arg) (iha k s arg)
  · intro _ _ ih k s arg; simp only [substImp, inlCount0]; exact ih (k + 1) (Option.map Nat.succ s) arg
  · intro _ s0 _ ihf _ k s arg
    cases s0 with
    | none => simp only [substImp, inlCount0]; exact ihf k s arg
    | some _ => simp only [substImp, inlCount0]; split_ifs <;> exact ihf k s arg
  · intro _ _ ihas _ k s arg; simp only [substImp, inlCount0]; exact ihas k s arg
  · intro _ ih k s arg; simp only [substImp, inlCount0]; exact ih k s (tyShiftTerm arg)
  · intro _ _ ih k s arg; simp only [substImp, inlCount0]; exact ih k s arg
  · intro _ _ _; exact Nat.zero_le _
  · intro j as ihas k s arg
    simp only [substImpPara]
    by_cases hjk : j = k
    · cases s with
      | none =>
          simp only [hjk, ↓reduceIte, inlCount0Args]
          have ih := ihas k none arg
          omega
      | some m =>
          simp only [hjk, ↓reduceIte, inlCount0Args]
          have ih := ihas k (some m) arg
          omega
    · simp only [hjk, ↓reduceIte, inlCount0Args]
      have ih := ihas k s arg
      omega
  · intro u as ihu ihas k s arg
    simp only [substImpPara, inlCount0Args]
    exact Nat.add_le_add (ihu k s arg) (ihas k s arg)

private theorem inlCount0Args_append (as₁ as₂ : List (Sum Nat DLALTerm)) :
    inlCount0Args (as₁ ++ as₂) = inlCount0Args as₁ + inlCount0Args as₂ := by
  induction as₁ with
  | nil => simp [inlCount0Args]
  | cons x xs ih => cases x <;> simp [inlCount0Args, ih] <;> omega

private theorem step0_inlCount0_le {Γ : ImpCtx} {Δ : LinCtx} {t t' : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hs : Step0 t t') : inlCount0 t' ≤ inlCount0 t := by
  cases hs with
  | @betaLin A' b a =>
      cases ht with
      | appLin _ hf _ =>
          cases hf with
          | lamLin hb =>
              have ho := (hasDLALType_occLin.1 hb 0).1
              have hle := inlCount0_substLin0_le (a := a) ho
              simp only [inlCount0] at ⊢
              omega
  | betaImp =>
      exact inlCount0_substImp_le.1 _ 0 _ _
  | betaForall =>
      simp only [tySubstTermTop, inlCount0_tySubstTerm.1, inlCount0, Nat.le_refl]
  | betaParaPara pre argsU bu post b =>
      simp only [inlCount0, inlCount0Args_append, inlCount0Args]
      omega

private theorem hasDLALArgs_inr_mem {Γ : ImpCtx} :
    ∀ (pre : List (Sum Nat DLALTerm)) {Δ : LinCtx} {Bs : List DLALType}
      {u : DLALTerm} {post : List (Sum Nat DLALTerm)},
      HasDLALArgs Γ Δ (pre ++ .inr u :: post) Bs → ∃ Δu B, HasDLALType Γ Δu u B
  | [], _, _, _, _, .consLin _ hu _ => ⟨_, _, hu⟩
  | .inl _ :: pre, _, _, _, _, .consImp _ hrest => hasDLALArgs_inr_mem pre hrest
  | .inr _ :: pre, _, _, _, _, .consLin _ _ hrest => hasDLALArgs_inr_mem pre hrest

private theorem stepAt0_inlCount0_le {Γ : ImpCtx} {Δ : LinCtx} {t t' : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hs : StepAt0 t t') : inlCount0 t' ≤ inlCount0 t := by
  induction hs generalizing Γ Δ A with
  | step0 h0 => exact step0_inlCount0_le ht h0
  | lamLin _ ih =>
      cases ht with | lamLin hb => exact ih hb
  | appLinL _ ih =>
      cases ht with | appLin _ hf _ =>
        simp only [inlCount0]; exact Nat.add_le_add_right (ih hf) _
  | appLinR _ ih =>
      cases ht with | appLin _ _ ha =>
        simp only [inlCount0]; exact Nat.add_le_add_left (ih ha) _
  | lamImp _ ih =>
      cases ht with | lamImp hb => exact ih hb
  | appImpL _ ih =>
      cases ht with | appImp hf _ => exact ih hf
  | @paraArg pre u u' post b _ ih =>
      cases ht with
      | para hargs _ =>
          obtain ⟨Δu, B, hu⟩ := hasDLALArgs_inr_mem pre hargs
          simp only [inlCount0, inlCount0Args_append, inlCount0Args]
          have hle := ih hu
          omega
  | tLam _ ih =>
      cases ht with | tLam hb => exact ih hb
  | tApp _ ih =>
      cases ht with | tApp hf => exact ih hf

private theorem stepAt0N_inlCount0_le {Γ : ImpCtx} {Δ : LinCtx} {t u : DLALTerm} {A : DLALType} {n : Nat}
    (ht : HasDLALType Γ Δ t A) (hs : StepAt0N t n u) : inlCount0 u ≤ inlCount0 t := by
  induction hs with
  | refl _ => exact Nat.le_refl _
  | head h1 _ ih =>
      have ht' := stepAt0_to_dlalStep h1 |> dlalStep_preserves_typing ht
      exact Nat.le_trans (ih ht') (stepAt0_inlCount0_le ht h1)

private theorem stepAt0N_fullSize_le {Γ : ImpCtx} {Δ : LinCtx} {t u : DLALTerm} {A : DLALType} {n : Nat}
    (ht : HasDLALType Γ Δ t A) (hs : StepAt0N t n u) :
    fullSize u ≤ (fullSize t + 2) ^ 2 + inlCount0 t := by
  have hb := dlalStepsN_stepAt0_bound ht hs
  have hinl := stepAt0N_inlCount0_le ht hs
  rw [fullSize_eq_split.1 u]
  omega

/-- Specification of `normDepth0Term`: when `size0 t ≤ gas`, yields a `StepAt0N` chain to an
`IsStep0Normal` term preserving typing and `boxDepth`, with quadratic size bound. -/
theorem normDepth0Term_spec (gas : Nat) {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hgas : size0 t ≤ gas) :
    ∃ n, StepAt0N t n (normDepth0Term gas t) ∧
      IsStep0Normal (normDepth0Term gas t) ∧
      HasDLALType Γ Δ (normDepth0Term gas t) A ∧
      boxDepth (normDepth0Term gas t) ≤ boxDepth t ∧
      fullSize (normDepth0Term gas t) ≤ (fullSize t + 3) ^ 2 := by
  have hphaseA : ∀ k {Γ Δ t A}, HasDLALType Γ Δ t A → size0 t ≤ k →
      ∃ n, StepAt0N t n (Nat.iterate step0aTerm k t) ∧
        NoBeta0a (Nat.iterate step0aTerm k t) ∧
        HasDLALType Γ Δ (Nat.iterate step0aTerm k t) A := by
    intro k; induction k with
    | zero =>
        intro _ _ t _ _ hk; exact absurd (size0_pos t) (by omega)
    | succ k ih =>
        intro Γ Δ t A ht hk
        rw [Function.iterate_succ_apply]
        dsimp only [step0aTerm]
        cases hf : findStep0a? t with
        | none =>
            have hnb := findStep0a?_none_noBeta.1 hf
            have hconst : ∀ m u, findStep0a? u = none → Nat.iterate step0aTerm m u = u := by
              intro m; induction m with
              | zero => intro _ _; rfl
              | succ m ihm =>
                  intro u hu
                  rw [Function.iterate_succ_apply]
                  simp only [step0aTerm, hu, Option.getD_none]
                  exact ihm u hu
            rw [Option.getD_none, hconst k t hf]
            exact ⟨0, .refl _, hnb, ht⟩
        | some t' =>
            rw [Option.getD_some]
            have hst := findStep0a?_sound hf
            have ht' := dlalStep_preserves_typing ht (stepAt0_to_dlalStep hst)
            have hdec := stepAt0_decreases_size0 ht hst
            obtain ⟨n', hs', hnb', ht''⟩ := ih ht' (by omega)
            exact ⟨n' + 1, .head hst hs', hnb', ht''⟩
  have hphaseB : ∀ k {Γ Δ t A}, HasDLALType Γ Δ t A → size0 t ≤ k → NoBeta0a t →
      ∃ n, StepAt0N t n (Nat.iterate step0bTerm k t) ∧
        IsStep0Normal (Nat.iterate step0bTerm k t) ∧
        HasDLALType Γ Δ (Nat.iterate step0bTerm k t) A := by
    intro k; induction k with
    | zero =>
        intro _ _ t _ _ hk _; exact absurd (size0_pos t) (by omega)
    | succ k ih =>
        intro Γ Δ t A ht hk hnb0a
        rw [Function.iterate_succ_apply]
        dsimp only [step0bTerm]
        cases hf : findStep0b? t with
        | none =>
            have hnb0b := findStep0b?_none_noBeta.1 hf
            have hconst : ∀ m u, findStep0b? u = none → Nat.iterate step0bTerm m u = u := by
              intro m; induction m with
              | zero => intro _ _; rfl
              | succ m ihm =>
                  intro u hu
                  rw [Function.iterate_succ_apply]
                  simp only [step0bTerm, hu, Option.getD_none]
                  exact ihm u hu
            rw [Option.getD_none, hconst k t hf]
            exact ⟨0, .refl _, noBeta0a_and_0b_to_isStep0Normal hnb0a hnb0b, ht⟩
        | some t' =>
            rw [Option.getD_some]
            have hst := findStep0b?_sound hf
            have ht' := dlalStep_preserves_typing ht (stepAt0_to_dlalStep hst)
            have hdec := stepAt0_decreases_size0 ht hst
            have hnb0a' := step0b_preserves_noBeta0a hf hnb0a
            obtain ⟨n', hs', hnorm', ht''⟩ := ih ht' (by omega) hnb0a'
            exact ⟨n' + 1, .head hst hs', hnorm', ht''⟩
  obtain ⟨na, hsa, hnba, hta⟩ := hphaseA gas ht hgas
  have hsa_bound := dlalStepsN_stepAt0_bound ht hsa
  obtain ⟨nb, hsb, hnorm, htb⟩ := hphaseB gas hta (by omega) hnba
  have hall : StepAt0N t (na + nb) (normDepth0Term gas t) := by
    have htr : ∀ {a b c : DLALTerm} {m k : Nat},
        StepAt0N a m b → StepAt0N b k c → StepAt0N a (m + k) c := by
      intro a b c m k h1 h2
      induction h1 with
      | refl _ => simpa using h2
      | head s _ ih =>
          rw [Nat.add_right_comm]
          exact .head s (ih h2)
    exact htr hsa hsb
  have hfs := stepAt0N_fullSize_le ht hall
  have hinl_le : inlCount0 t ≤ fullSize t := by
    rw [fullSize_eq_split.1 t]; omega
  have hsq : (fullSize t + 2) ^ 2 + inlCount0 t ≤ (fullSize t + 3) ^ 2 := by
    have hp1 : (fullSize t + 2) ^ 2 = fullSize t * fullSize t + 4 * fullSize t + 4 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hp2 : (fullSize t + 3) ^ 2 = fullSize t * fullSize t + 6 * fullSize t + 9 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  have hbd : boxDepth (normDepth0Term gas t) ≤ boxDepth t :=
    dlalSteps_boxDepth_le (stepAt0N_to_dlalStepsN hall).toDLALSteps
  exact ⟨na + nb, hall, hnorm, htb, hbd, Nat.le_trans hfs hsq⟩

private theorem stepAt0N_normDepth0_box_bounds {gas : Nat} {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hgas : size0 t ≤ gas) :
    let t0 := normDepth0Term gas t
    size0 t0 ≤ size0 t ∧ inlCount0 t0 ≤ inlCount0 t ∧
    box1BodySum t0 + 2 * size0 t0 ≤ (fullSize t + 2) ^ 2 := by
  obtain ⟨n, hn, _⟩ := normDepth0Term_spec gas ht hgas
  have hb := dlalStepsN_stepAt0_bound ht hn
  have hi := stepAt0N_inlCount0_le ht hn
  exact ⟨by omega, hi, by omega⟩

/-- Specification of `normAtDepthTerm gas d t`: when `boxDepth t ≤ d` and `gas` exceeds
`(fullSize t + 3) ^ (4 ^ (d + 1))`, reduces `t` in `DLALSteps` to the unique normal form
with polynomial intermediate and final sizes. -/
theorem normAtDepthTerm_spec (gas : Nat) :
    ∀ (d : Nat) {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType},
      HasDLALType Γ Δ t A → boxDepth t ≤ d →
      (fullSize t + 3) ^ (4 ^ (d + 1)) ≤ gas →
      DLALSteps t (normAtDepthTerm gas d t) ∧
      IsDLALNormal (normAtDepthTerm gas d t) ∧
      HasDLALType Γ Δ (normAtDepthTerm gas d t) A ∧
      fullSize (normAtDepthTerm gas d t) ≤ (fullSize t + 3) ^ (4 ^ (d + 1)) := by
  intro d; induction d with
  | zero =>
      intro Γ Δ t A ht _ hgas
      have h1 : size0 t ≤ gas := by
        have hpos : 1 ≤ (fullSize t + 3) ^ 3 := Nat.one_le_pow _ _ (by omega)
        have hpow : fullSize t + 3 ≤ (fullSize t + 3) ^ (4 ^ (0 + 1)) := by
          rw [show 4 ^ (0 + 1) = 4 from rfl]
          exact Nat.le_self_pow (by decide) _
        have hs := size0_le_fullSize t
        omega
      obtain ⟨n, hn, hnorm0, hty0, hbd0, hfs0⟩ := normDepth0Term_spec gas ht h1
      have hboxes : BoxesNormal (normDepth0Term gas t) := by
        have hbdz : boxDepth (normDepth0Term gas t) = 0 := by omega
        clear hnorm0 hty0 hfs0 hgas h1 hn ht
        suffices h : (∀ u, boxDepth u = 0 → BoxesNormal u) ∧
            (∀ as, boxDepthArgs as = 0 → BoxesNormalArgs as) from h.1 _ hbdz
        refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro _ _; trivial
        · intro _ _ ih h; exact ih h
        · intro _ _ ihf iha h
          simp only [boxDepth, Nat.max_eq_zero_iff] at h
          exact ⟨ihf h.1, iha h.2⟩
        · intro _ _ ih h; exact ih h
        · intro _ _ _ _ _ h; simp [boxDepth] at h
        · intro _ _ _ _ h; simp [boxDepth] at h
        · intro _ ih h; exact ih h
        · intro _ _ ih h; exact ih h
        · intro _; trivial
        · intro _ _ ihas h; exact ihas h
        · intro _ _ ihu ihas h
          simp only [boxDepthArgs, Nat.max_eq_zero_iff] at h
          exact ⟨ihu h.1, ihas h.2⟩
      have hpow24 : (fullSize t + 3) ^ 2 ≤ (fullSize t + 3) ^ (4 ^ (0 + 1)) :=
        Nat.pow_le_pow_right (by omega) (by decide)
      exact ⟨(stepAt0N_to_dlalStepsN hn).toDLALSteps,
        isDLALNormal_of_step0_and_boxes hnorm0 hboxes,
        hty0, Nat.le_trans hfs0 hpow24⟩
  | succ d ih =>
      intro Γ Δ t A ht hbd hgas
      have h1 : size0 t ≤ gas := by
        have hs := size0_le_fullSize t
        have hpow : fullSize t + 3 ≤ (fullSize t + 3) ^ (4 ^ (d + 1 + 1)) :=
          Nat.le_self_pow (Nat.ne_zero_of_lt (Nat.one_le_pow _ _ (by decide))) _
        omega
      obtain ⟨n0, hn0, hnorm0, hty0, hbd0, _⟩ := normDepth0Term_spec gas ht h1
      obtain ⟨ht0_sz, ht0_inl, ht0_bx⟩ := stepAt0N_normDepth0_box_bounds ht h1
      let t0 := normDepth0Term gas t
      change size0 t0 ≤ size0 t at ht0_sz
      change inlCount0 t0 ≤ inlCount0 t at ht0_inl
      change box1BodySum t0 + 2 * size0 t0 ≤ (fullSize t + 2) ^ 2 at ht0_bx
      have hbd0' : boxDepth t0 ≤ d + 1 := Nat.le_trans hbd0 hbd
      have hstep0 : DLALSteps t t0 := (stepAt0N_to_dlalStepsN hn0).toDLALSteps
      have hboxes_main :
          (∀ (u : DLALTerm) {Γ' : ImpCtx} {Δ' : LinCtx} {A' : DLALType},
            HasDLALType Γ' Δ' u A' → boxDepth u ≤ d + 1 →
            (box1BodySum u + 3 * size0 u) ^ (4 ^ (d + 1)) ≤ gas →
            let r := (normalizeBoxes (fun v => (normAtDepthTerm gas d v, 0)) u).1
            DLALSteps u r ∧ BoxesNormal r ∧ HasDLALType Γ' Δ' r A' ∧
              size0 r = size0 u ∧ inlCount0 r = inlCount0 u ∧
              box1BodySum r ≤ (box1BodySum u + 3 * size0 u) ^ (4 ^ (d + 1))) ∧
          (∀ (as : List (Sum Nat DLALTerm)) {Γ' : ImpCtx} {Δ' : LinCtx} {Bs' : List DLALType},
            HasDLALArgs Γ' Δ' as Bs' → boxDepthArgs as ≤ d + 1 →
            (box1BodySumArgs as + 3 * size0Args as) ^ (4 ^ (d + 1)) ≤ gas →
            let ras := (normalizeBoxesArgs (fun v => (normAtDepthTerm gas d v, 0)) as).1
            (∀ pre b, DLALSteps (.para (pre ++ as) b) (.para (pre ++ ras) b)) ∧
              BoxesNormalArgs ras ∧ HasDLALArgs Γ' Δ' ras Bs' ∧
              size0Args ras = size0Args as ∧ inlCount0Args ras = inlCount0Args as ∧
              box1BodySumArgs ras ≤ (box1BodySumArgs as + 3 * size0Args as) ^ (4 ^ (d + 1))) := by
        let inner : DLALTerm → DLALTerm × Nat := fun v => (normAtDepthTerm gas d v, 0)
        have hM : 1 ≤ 4 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
        have hpow_sum : ∀ {a b M : Nat}, 1 ≤ M → a ^ M + b ^ M ≤ (a + b) ^ M := by
          intro a b M hM1; induction M with
          | zero => cases hM1
          | succ m ihm =>
              cases m with
              | zero => simp
              | succ m' =>
                  have ih1 := ihm (Nat.succ_pos _)
                  rw [Nat.pow_succ a (m' + 1), Nat.pow_succ b (m' + 1), Nat.pow_succ (a + b) (m' + 1)]
                  have h1 : a ^ (m' + 1) * a ≤ a ^ (m' + 1) * (a + b) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
                  have h2 : b ^ (m' + 1) * b ≤ b ^ (m' + 1) * (a + b) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
                  calc a ^ (m' + 1) * a + b ^ (m' + 1) * b
                      ≤ a ^ (m' + 1) * (a + b) + b ^ (m' + 1) * (a + b) := Nat.add_le_add h1 h2
                    _ = (a ^ (m' + 1) + b ^ (m' + 1)) * (a + b) := (Nat.add_mul _ _ _).symm
                    _ ≤ (a + b) ^ (m' + 1) * (a + b) := Nat.mul_le_mul_right _ ih1
        have hdlal_lift : ∀ (g : DLALTerm → DLALTerm),
            (∀ {x y}, DLALStep x y → DLALStep (g x) (g y)) →
            ∀ {x y}, DLALSteps x y → DLALSteps (g x) (g y) := by
          intro g hg x y h
          induction h with
          | refl => exact .refl _
          | head hs _ ihs => exact .head (hg hs) ihs
        have hdlal_appLin : ∀ {f f' a a'}, DLALSteps f f' → DLALSteps a a' →
            DLALSteps (.appLin f a) (.appLin f' a') := fun hf ha =>
          (hdlal_lift (·.appLin _) (fun hs => .appLinL hs) hf).trans
            (hdlal_lift (.appLin _) (fun hs => .appLinR hs) ha)
        have hdlal_lamLin : ∀ {A b b'}, DLALSteps b b' → DLALSteps (.lamLin A b) (.lamLin A b') :=
          fun {A} => hdlal_lift (.lamLin A) (fun hs => .lamLin hs)
        have hdlal_lamImp : ∀ {A b b'}, DLALSteps b b' → DLALSteps (.lamImp A b) (.lamImp A b') :=
          fun {A} => hdlal_lift (.lamImp A) (fun hs => .lamImp hs)
        have hdlal_appImp : ∀ {f f' s a a'}, DLALSteps f f' → DLALSteps a a' →
            DLALSteps (.appImp f s a) (.appImp f' s a') := fun {f f' s a a'} hf ha =>
          (hdlal_lift (fun x => .appImp x s a) (fun hs => .appImpL hs) hf).trans
            (hdlal_lift (fun x => .appImp f' s x) (fun hs => .appImpR hs) ha)
        have hdlal_para : ∀ {args args' b b'},
            (∀ pre body, DLALSteps (.para (pre ++ args) body) (.para (pre ++ args') body)) →
            DLALSteps b b' → DLALSteps (.para args b) (.para args' b') := fun {args args' b b'} hargs hb => by
          have h1 := hargs [] b
          simp only [List.nil_append] at h1
          exact h1.trans (hdlal_lift (.para args') (fun hs => .paraBody hs) hb)
        have hdlal_tLam : ∀ {b b'}, DLALSteps b b' → DLALSteps (.tLam b) (.tLam b') :=
          hdlal_lift .tLam (fun hs => .tLam hs)
        have hdlal_tApp : ∀ {f f' B}, DLALSteps f f' → DLALSteps (.tApp f B) (.tApp f' B) :=
          fun {f f' B} => hdlal_lift (.tApp · B) (fun hs => .tApp hs)
        have hdlal_paraArg : ∀ {pre u u' post b}, DLALSteps u u' →
            DLALSteps (.para (pre ++ .inr u :: post) b) (.para (pre ++ .inr u' :: post) b) :=
          fun {pre u u' post b} => hdlal_lift (fun x => .para (pre ++ .inr x :: post) b)
            (fun hs => .paraArg pre post b hs)
        refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro i Γ' Δ' A' ht' _ _
          exact ⟨.refl _, trivial, ht', rfl, rfl, Nat.zero_le _⟩
        · intro A' b ih_b Γ' Δ' B0 ht' hbd' hbg
          cases ht' with
          | lamLin hb =>
              have hbg' : (box1BodySum b + 3 * size0 b) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _) hbg
              obtain ⟨hs, hbn, htb', hsz, hinl, hbx⟩ := ih_b hb hbd' hbg'
              exact ⟨hdlal_lamLin hs, hbn, .lamLin htb', by simp [normalizeBoxes, size0, hsz], hinl,
                Nat.le_trans hbx (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _)⟩
        · intro f a ihf iha Γ' Δ' B0 ht' hbd' hbg
          cases ht' with
          | appLin hsp hf ha =>
              simp only [boxDepth, Nat.max_le] at hbd'
              have hfbg : (box1BodySum f + 3 * size0 f) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _) hbg
              have habg : (box1BodySum a + 3 * size0 a) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _) hbg
              obtain ⟨hsf, hbnf, htf', hszf, hinlf, hbxf⟩ := ihf hf hbd'.1 hfbg
              obtain ⟨hsa, hbna, hta', hsza, hinla, hbxa⟩ := iha ha hbd'.2 habg
              refine ⟨hdlal_appLin hsf hsa, ⟨hbnf, hbna⟩, .appLin hsp htf' hta', ?_, ?_, ?_⟩
              · simp [normalizeBoxes, size0, hszf, hsza]
              · simp [normalizeBoxes, inlCount0, hinlf, hinla]
              · simp only [normalizeBoxes, box1BodySum, size0]
                have hadd := hpow_sum (a := box1BodySum f + 3 * size0 f)
                  (b := box1BodySum a + 3 * size0 a) hM
                have hle : ((box1BodySum f + 3 * size0 f) + (box1BodySum a + 3 * size0 a)) ^ (4 ^ (d + 1)) ≤
                    (box1BodySum f + box1BodySum a + 3 * (1 + size0 f + size0 a)) ^ (4 ^ (d + 1)) :=
                  Nat.pow_le_pow_left (by omega) _
                omega
        · intro A' b ih_b Γ' Δ' B0 ht' hbd' hbg
          cases ht' with
          | lamImp hb =>
              have hbg' : (box1BodySum b + 3 * size0 b) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _) hbg
              obtain ⟨hs, hbn, htb', hsz, hinl, hbx⟩ := ih_b hb hbd' hbg'
              exact ⟨hdlal_lamImp hs, hbn, .lamImp htb', by simp [normalizeBoxes, size0, hsz], hinl,
                Nat.le_trans hbx (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _)⟩
        · intro f s a ihf _ Γ' Δ' B0 ht' hbd' hbg
          cases ht' with
          | appImp hf ha =>
              simp only [boxDepth, Nat.max_le] at hbd'
              have hfbg : (box1BodySum f + 3 * size0 f) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _) hbg
              have habg : (fullSize a + 3) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _) hbg
              obtain ⟨hsf, hbnf, htf', hszf, hinlf, hbxf⟩ := ihf hf hbd'.1 hfbg
              cases ha with
              | closed ha0 =>
                  obtain ⟨hsa, hnma, hta', hfsa⟩ := ih ha0 (by omega) habg
                  refine ⟨hdlal_appImp hsf hsa, ⟨hbnf, hnma⟩, .appImp htf' (.closed hta'), ?_, ?_, ?_⟩
                  · simp [normalizeBoxes, size0, hszf]
                  · simp [normalizeBoxes, inlCount0, hinlf]
                  · simp only [normalizeBoxes, box1BodySum, size0]
                    have hadd := hpow_sum (a := box1BodySum f + 3 * size0 f) (b := fullSize a + 3) hM
                    have hle : ((box1BodySum f + 3 * size0 f) + (fullSize a + 3)) ^ (4 ^ (d + 1)) ≤
                        (box1BodySum f + fullSize a + 3 * (1 + size0 f)) ^ (4 ^ (d + 1)) :=
                      Nat.pow_le_pow_left (by omega) _
                    omega
              | cap hk ha0 =>
                  obtain ⟨hsa, hnma, hta', hfsa⟩ := ih ha0 (by omega) habg
                  refine ⟨hdlal_appImp hsf hsa, ⟨hbnf, hnma⟩, .appImp htf' (.cap hk hta'), ?_, ?_, ?_⟩
                  · simp [normalizeBoxes, size0, hszf]
                  · simp [normalizeBoxes, inlCount0, hinlf]
                  · simp only [normalizeBoxes, box1BodySum, size0]
                    have hadd := hpow_sum (a := box1BodySum f + 3 * size0 f) (b := fullSize a + 3) hM
                    have hle : ((box1BodySum f + 3 * size0 f) + (fullSize a + 3)) ^ (4 ^ (d + 1)) ≤
                        (box1BodySum f + fullSize a + 3 * (1 + size0 f)) ^ (4 ^ (d + 1)) :=
                      Nat.pow_le_pow_left (by omega) _
                    omega
        · intro args b ihas _ Γ' Δ' B0 ht' hbd' hbg
          cases ht' with
          | para hargs hb =>
              simp only [boxDepth, Nat.max_le] at hbd'
              have hasbg : (box1BodySumArgs args + 3 * size0Args args) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _) hbg
              have hbbg : (fullSize b + 3) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _) hbg
              obtain ⟨hsas, hbnas, htas', hszas, hinlas, hbxas⟩ := ihas hargs hbd'.1 hasbg
              obtain ⟨hsb, hnmb, htb', hfsb⟩ := ih hb (by omega) hbbg
              refine ⟨hdlal_para hsas hsb, ⟨hbnas, hnmb⟩, .para htas' htb', ?_, ?_, ?_⟩
              · simp [normalizeBoxes, size0, hszas]
              · simp [normalizeBoxes, inlCount0, hinlas]
              · simp only [normalizeBoxes, box1BodySum, size0]
                have hadd := hpow_sum (a := box1BodySumArgs args + 3 * size0Args args)
                  (b := fullSize b + 3) hM
                have hle : ((box1BodySumArgs args + 3 * size0Args args) + (fullSize b + 3)) ^ (4 ^ (d + 1)) ≤
                    (box1BodySumArgs args + fullSize b + 3 * (1 + size0Args args)) ^ (4 ^ (d + 1)) :=
                  Nat.pow_le_pow_left (by omega) _
                omega
        · intro b ih_b Γ' Δ' B0 ht' hbd' hbg
          cases ht' with
          | tLam hb =>
              have hbg' : (box1BodySum b + 3 * size0 b) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _) hbg
              obtain ⟨hs, hbn, htb', hsz, hinl, hbx⟩ := ih_b hb hbd' hbg'
              exact ⟨hdlal_tLam hs, hbn, .tLam htb', by simp [normalizeBoxes, size0, hsz], hinl,
                Nat.le_trans hbx (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _)⟩
        · intro f B ihf Γ' Δ' B0 ht' hbd' hbg
          cases ht' with
          | tApp hf =>
              have hbg' : (box1BodySum f + 3 * size0 f) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _) hbg
              obtain ⟨hs, hbn, htf', hsz, hinl, hbx⟩ := ihf hf hbd' hbg'
              exact ⟨hdlal_tApp hs, hbn, .tApp htf', by simp [normalizeBoxes, size0, hsz], hinl,
                Nat.le_trans hbx (Nat.pow_le_pow_left (by simp only [box1BodySum, size0]; omega) _)⟩
        · intro Γ' Δ' Bs' ht' _ _
          cases ht' with
          | nil =>
              exact ⟨fun _ _ => .refl _, trivial, .nil, rfl, rfl, Nat.zero_le _⟩
        · intro k as ihas Γ' Δ' Bs' ht' hbd' hbg
          cases ht' with
          | consImp hk has =>
              have hbg' : (box1BodySumArgs as + 3 * size0Args as) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySumArgs, size0Args]; omega) _) hbg
              obtain ⟨hsas, hbnas, htas', hszas, hinlas, hbxas⟩ := ihas has hbd' hbg'
              refine ⟨fun pre b => ?_, hbnas, .consImp hk htas', hszas,
                by simp [normalizeBoxesArgs, inlCount0Args, hinlas],
                Nat.le_trans hbxas (Nat.pow_le_pow_left (by simp only [box1BodySumArgs, size0Args]; omega) _)⟩
              have h1 := hsas (pre ++ [.inl k]) b
              rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at h1
              exact h1
        · intro u as ihu ihas Γ' Δ' Bs' ht' hbd' hbg
          cases ht' with
          | consLin hsp hu has =>
              simp only [boxDepthArgs, Nat.max_le] at hbd'
              have hubg : (box1BodySum u + 3 * size0 u) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySumArgs, size0Args]; omega) _) hbg
              have hasbg : (box1BodySumArgs as + 3 * size0Args as) ^ (4 ^ (d + 1)) ≤ gas :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [box1BodySumArgs, size0Args]; omega) _) hbg
              obtain ⟨hsu, hbnu, htu', hszu, hinlu, hbxu⟩ := ihu hu hbd'.1 hubg
              obtain ⟨hsas, hbnas, htas', hszas, hinlas, hbxas⟩ := ihas has hbd'.2 hasbg
              refine ⟨fun pre b => ?_, ⟨hbnu, hbnas⟩, .consLin hsp htu' htas', ?_, ?_, ?_⟩
              · have h1 := hdlal_paraArg (pre := pre) (post := as) (b := b) hsu
                have h2 := hsas (pre ++ [.inr (normalizeBoxes inner u).1]) b
                simp only [List.append_assoc, List.singleton_append] at h2
                exact h1.trans h2
              · simp [normalizeBoxesArgs, size0Args, hszu, hszas]
              · simp [normalizeBoxesArgs, inlCount0Args, hinlu, hinlas]
              · simp only [normalizeBoxesArgs, box1BodySumArgs, size0Args]
                have hadd := hpow_sum (a := box1BodySum u + 3 * size0 u)
                  (b := box1BodySumArgs as + 3 * size0Args as) hM
                have hle : ((box1BodySum u + 3 * size0 u) + (box1BodySumArgs as + 3 * size0Args as)) ^ (4 ^ (d + 1)) ≤
                    (box1BodySum u + box1BodySumArgs as + 3 * (size0 u + size0Args as)) ^ (4 ^ (d + 1)) :=
                  Nat.pow_le_pow_left (by omega) _
                omega
      have ht0_bound : box1BodySum t0 + 3 * size0 t0 ≤ (fullSize t + 3) ^ 2 := by
        have hp1 : (fullSize t + 2) ^ 2 = fullSize t * fullSize t + 4 * fullSize t + 4 := by
          rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have hp2 : (fullSize t + 3) ^ 2 = fullSize t * fullSize t + 6 * fullSize t + 9 := by
          rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have hst := size0_le_fullSize t
        omega
      have hbg0 : (box1BodySum t0 + 3 * size0 t0) ^ (4 ^ (d + 1)) ≤ gas := by
        have hpow_le : ((fullSize t + 3) ^ 2) ^ (4 ^ (d + 1)) ≤ (fullSize t + 3) ^ (4 ^ (d + 1 + 1)) := by
          rw [← Nat.pow_mul, Nat.pow_succ 4 (d + 1)]
          exact Nat.pow_le_pow_right (by omega) (by have := Nat.one_le_pow (d + 1) 4 (by decide); omega)
        exact Nat.le_trans (Nat.pow_le_pow_left ht0_bound _) (Nat.le_trans hpow_le hgas)
      obtain ⟨hs_box, hboxes, hty_box, hsz_box, hinl_box, hbx_box⟩ := hboxes_main.1 t0 hty0 hbd0' hbg0
      have hnorm_step0 := (normalizeBoxes_preserves_step0Normal (fun v => (normAtDepthTerm gas d v, 0))).1 t0 hnorm0
      have hnorm_res := isDLALNormal_of_step0_and_boxes hnorm_step0 hboxes
      have hfs_res : fullSize (normAtDepthTerm gas (d + 1) t) ≤ (fullSize t + 3) ^ (4 ^ (d + 1 + 1)) := by
        change fullSize (normalizeBoxes (fun v => (normAtDepthTerm gas d v, 0)) t0).1 ≤ _
        rw [fullSize_eq_split.1, hsz_box, hinl_box]
        have hsz_inl : size0 t0 + inlCount0 t0 ≤ fullSize t := by
          rw [fullSize_eq_split.1 t]; omega
        have hpow1 : box1BodySum (normalizeBoxes (fun v => (normAtDepthTerm gas d v, 0)) t0).1 ≤
            (fullSize t + 3) ^ (2 * 4 ^ (d + 1)) := by
          calc box1BodySum (normalizeBoxes (fun v => (normAtDepthTerm gas d v, 0)) t0).1
              ≤ (box1BodySum t0 + 3 * size0 t0) ^ (4 ^ (d + 1)) := hbx_box
            _ ≤ ((fullSize t + 3) ^ 2) ^ (4 ^ (d + 1)) := Nat.pow_le_pow_left ht0_bound _
            _ = (fullSize t + 3) ^ (2 * 4 ^ (d + 1)) := by rw [← Nat.pow_mul]
        have hpow2 : fullSize t ≤ (fullSize t + 3) ^ (2 * 4 ^ (d + 1)) := by
          have hne : 2 * 4 ^ (d + 1) ≠ 0 :=
            Nat.mul_ne_zero (by decide) (Nat.ne_zero_of_lt (Nat.one_le_pow (d + 1) 4 (by decide)))
          have hp := Nat.le_self_pow hne (fullSize t + 3)
          omega
        have h2mul : 2 * (fullSize t + 3) ^ (2 * 4 ^ (d + 1)) ≤
            (fullSize t + 3) ^ (4 ^ (d + 1 + 1)) := by
          have h3le : 2 ≤ (fullSize t + 3) ^ 2 := by
            have : 1 ≤ fullSize t + 3 := by omega
            nlinarith
          calc 2 * (fullSize t + 3) ^ (2 * 4 ^ (d + 1))
              ≤ (fullSize t + 3) ^ 2 * (fullSize t + 3) ^ (2 * 4 ^ (d + 1)) := Nat.mul_le_mul_right _ h3le
            _ = (fullSize t + 3) ^ (2 + 2 * 4 ^ (d + 1)) := by rw [← Nat.pow_add]
            _ ≤ (fullSize t + 3) ^ (4 ^ (d + 1 + 1)) := by
              apply Nat.pow_le_pow_right (by omega)
              rw [Nat.pow_succ 4 (d + 1)]
              have := Nat.one_le_pow (d + 1) 4 (by decide)
              omega
        omega
      exact ⟨hstep0.trans hs_box, hnorm_res, hty_box, hfs_res⟩

mutual
  /-- Maximum binder/free variable index appearing anywhere in a `DLALSkel`. -/
  def maxIdxSkel : DLALSkel → Nat
    | .var i => i
    | .lamLin b => maxIdxSkel b
    | .appLin f a => max (maxIdxSkel f) (maxIdxSkel a)
    | .lamImp b => maxIdxSkel b
    | .appImp f s a => max (maxIdxSkel f) (max (s.getD 0) (maxIdxSkel a))
    | .para args b => max (maxIdxSkelArgs args) (maxIdxSkel b)
    | .tLam b => maxIdxSkel b
    | .tApp f => maxIdxSkel f

  /-- Maximum index appearing in a `para` argument spine of `DLALSkel`. -/
  def maxIdxSkelArgs : List (Sum Nat DLALSkel) → Nat
    | [] => 0
    | .inl k :: as => max k (maxIdxSkelArgs as)
    | .inr u :: as => max (maxIdxSkel u) (maxIdxSkelArgs as)
end

private theorem maxIdxSkel_le_of_scoped :
    (∀ (t : DLALTerm) (m k : Nat),
      impScoped m t = true → linScoped k t = true → maxIdxSkel (eraseTy t) ≤ m + k + fullSize t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (m k : Nat),
      impScopedArgs m as = true → linScopedArgs k as = true →
      maxIdxSkelArgs (eraseTyArgs as) ≤ m + k + fullSizeArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i m k _ hl
    simp only [linScoped, decide_eq_true_eq] at hl
    simp only [eraseTy, maxIdxSkel, fullSize]; omega
  · intro _ b ih m k hi hl
    have := ih m (k + 1) hi hl
    simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro f a ihf iha m k hi hl
    simp only [impScoped, linScoped, Bool.and_eq_true] at hi hl
    have h1 := ihf m k hi.1 hl.1
    have h2 := iha m k hi.2 hl.2
    simp only [eraseTy, maxIdxSkel, fullSize, Nat.max_le] at h1 h2 ⊢; omega
  · intro _ b ih m k hi hl
    have := ih (m + 1) k hi hl
    simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro f s a ihf iha m k hi hl
    simp only [impScoped, linScoped, Bool.and_eq_true] at hi hl
    have h1 := ihf m k hi.1.1 hl.1
    have h2 := iha 0 (if s.isSome then 1 else 0) hi.2 hl.2
    have hs : s.getD 0 ≤ m := by
      cases s with
      | none => exact Nat.zero_le _
      | some j =>
          simp only [Option.getD_some, decide_eq_true_eq] at hi ⊢
          exact Nat.le_of_lt hi.1.2
    have hs_len : (if s.isSome then 1 else 0) ≤ 1 := by split_ifs <;> omega
    simp only [eraseTy, maxIdxSkel, fullSize, Nat.max_le]
    exact ⟨by omega, ⟨by omega, by omega⟩⟩
  · intro args b ihas ihb m k hi hl
    simp only [impScoped, linScoped, Bool.and_eq_true] at hi hl
    have h1 := ihas m k hi.1 hl.1
    have h2 := ihb 0 args.length hi.2 hl.2
    have hlen : args.length ≤ fullSizeArgs args := by
      clear h1 h2 hi hl ihas ihb
      induction args with
      | nil => exact Nat.zero_le _
      | cons x xs ih =>
          cases x with
          | inl _ => simp only [fullSizeArgs, List.length_cons]; omega
          | inr u =>
              have hpos := Nat.le_trans (size0_pos u) (size0_le_fullSize u)
              simp only [fullSizeArgs, List.length_cons]; omega
    simp only [eraseTy, maxIdxSkel, fullSize, Nat.max_le]
    exact ⟨by omega, by omega⟩
  · intro b ih m k hi hl
    have := ih m k hi hl
    simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro f B ih m k hi hl
    have := ih m k hi hl
    simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro _ _ _ _; exact Nat.zero_le _
  · intro j as ihas m k hi hl
    simp only [impScopedArgs, linScopedArgs, decide_eq_true_eq, Bool.and_eq_true] at hi hl
    have h1 := ihas m k hi.2 hl
    simp only [eraseTyArgs, maxIdxSkelArgs, fullSizeArgs, Nat.max_le]
    exact ⟨by omega, by omega⟩
  · intro u as ihu ihas m k hi hl
    simp only [impScopedArgs, linScopedArgs, Bool.and_eq_true] at hi hl
    have h1 := ihu m k hi.1 hl.1
    have h2 := ihas m k hi.2 hl.2
    simp only [eraseTyArgs, maxIdxSkelArgs, fullSizeArgs, Nat.max_le]
    omega

/-- Every well-typed term has all variable/capture indices bounded by `Γ.length + Δ.length + fullSize t`. -/
theorem hasDLALType_maxIdxSkel_le {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) : maxIdxSkel (eraseTy t) ≤ Γ.length + Δ.length + fullSize t := by
  obtain ⟨hl, hi⟩ := hasDLALType_scoped.1 ht
  exact maxIdxSkel_le_of_scoped.1 t Γ.length Δ.length hi hl

/-- `normAtDepthTerm gas d t` equals any `IsDLALNormal` term reachable from `t` via `DLALSteps`. -/
theorem normAtDepthTerm_eq_unique_nf {gas d : Nat} {Γ : ImpCtx} {Δ : LinCtx}
    {t nf : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hbd : boxDepth t ≤ d)
    (hgas : (fullSize t + 3) ^ (4 ^ (d + 1)) ≤ gas)
    (hs : DLALSteps t nf) (hnf : IsDLALNormal nf) :
    normAtDepthTerm gas d t = nf := by
  obtain ⟨hs', hnf', _⟩ := normAtDepthTerm_spec gas d ht hbd hgas
  exact dlal_unique_nf ht hs' hnf' hs hnf

end PNP.DualLightAffineLogic



