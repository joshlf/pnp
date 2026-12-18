/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17ATRSAndConsFreeCore

/-!
# Labeled Termination and Semi-Outermost Normalization (Kop & Simonsen 2017, Sec. 5.1)

Self-contained Lean 4 formalization of the labeled rewriting system `(F_lab, R_lab)`,
labeled reduction equivalence (Lemma 5.8), Tait computability strong normalization (Lemma 5.9),
and semi-outermost reduction equivalence (Lemma 5.10) from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Labeled Signature, Labeling/Unlabeling, and `LabRules` (Section 5.1):**
   - `LabSym`, `LabSig`, `labelTerm`, `unlabelTerm`, `LabRules`, and `labRules_validConsFree`.
2. **Labeled Equivalence (Lemma 5.8):**
   - `step_unlabel_redRefl`, `redStar_label_lower`, `step_label_lift`, `lem58_labeled_equiv`.
3. **Strong Normalization via Tait Computability (Lemma 5.9):**
   - `SN`, `InertHead`, `Computable`, `computable_properties`, `computable_of_pattern_subst`,
     and `lem59_labeled_sn`.
4. **Combined Reduction/Subterm Order and Semi-Outermost Normalization (Lemma 5.10):**
   - `RedSub`, `acc_redSub_of_sn`, `SemiOutermost`, `FirstHeadStep`,
     `lem510_semiOutermost_labeled`, `SemiOutermost.unlabel`, and
     `redStar_data_iff_semiOutermost`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 5: Labeled System, Equivalence (Lem 5.8), Termination (Lem 5.9), Semi-Outermost (Lem 5.10) -/

/-- Labeled symbols `F_lab = C + { f_i | f defined, i : Nat }` (Section 5.1). -/
inductive LabSym (sig : Sig) : Type where
  | ctor (c : sig.Sym) (hc : sig.isCtor c = true) : LabSym sig
  | defn (f : sig.Sym) (hf : sig.isCtor f = false) (lvl : Nat) : LabSym sig

/-- Decidable equality on `LabSym sig`. -/
instance instDecidableEqLabSym (sig : Sig) : DecidableEq (LabSym sig) := fun a b =>
  match a, b with
  | .ctor c1 _, .ctor c2 _ =>
    if h : c1 = c2 then isTrue (by subst h; rfl) else isFalse (fun e => h (by cases e; rfl))
  | .defn f1 _ i1, .defn f2 _ i2 =>
    if hf : f1 = f2 then
      if hi : i1 = i2 then isTrue (by subst hf; subst hi; rfl)
      else isFalse (fun e => hi (by cases e; rfl))
    else isFalse (fun e => hf (by cases e; rfl))
  | .ctor _ _, .defn _ _ _ => isFalse (fun h => nomatch h)
  | .defn _ _ _, .ctor _ _ => isFalse (fun h => nomatch h)

/-- Labeled signature `F_lab`. -/
def LabSig (sig : Sig) : Sig where
  SortId := sig.SortId
  decSort := sig.decSort
  Sym := LabSym sig
  decSym := instDecidableEqLabSym sig
  symType := fun | .ctor c _ => sig.symType c | .defn f _ _ => sig.symType f
  isCtor := fun | .ctor _ _ => true | .defn _ _ _ => false

/-- Labels every defined symbol in `t` with level `i`. -/
def labelTerm {sig : Sig} (i : Nat) : Term sig -> Term (LabSig sig)
  | .var v => .var v
  | .sym s =>
    if h : sig.isCtor s = true then .sym (.ctor s h)
    else .sym (.defn s (Bool.eq_false_iff.mpr h) i)
  | .app s t => .app (labelTerm i s) (labelTerm i t)

/-- Erases labels from a labeled term. -/
def unlabelTerm {sig : Sig} : Term (LabSig sig) -> Term sig
  | .var v => .var v
  | .sym (.ctor c _) => .sym c
  | .sym (.defn f _ _) => .sym f
  | .app s t => .app (unlabelTerm s) (unlabelTerm t)

/-- `labelTerm i (.sym c)` for a constructor `c`. -/
theorem labelTerm_sym_ctor {sig : Sig} (i : Nat) {c : sig.Sym} (hc : sig.isCtor c = true) :
    labelTerm i (.sym c) = .sym (.ctor c hc) := dite_of_true hc

/-- `labelTerm i (.sym f)` for a defined symbol `f`. -/
theorem labelTerm_sym_defn {sig : Sig} (i : Nat) {f : sig.Sym} (hf : sig.isCtor f = false) :
    labelTerm i (.sym f) = .sym (.defn f hf i) :=
  dite_of_false (fun h => by rw [hf] at h; cases h)

/-- `unlabelTerm (labelTerm i t) = t`. -/
theorem unlabel_labelTerm {sig : Sig} (i : Nat) :
    forall t : Term sig, unlabelTerm (labelTerm i t) = t
  | .var _ => rfl
  | .sym s => by
    by_cases h : sig.isCtor s = true
    . rw [labelTerm_sym_ctor i h]; rfl
    . rw [labelTerm_sym_defn i (Bool.eq_false_iff.mpr h)]; rfl
  | .app s t => by simp [labelTerm, unlabelTerm, unlabel_labelTerm i s, unlabel_labelTerm i t]

/-- `labelTerm` distributes over `mkApps`. -/
theorem labelTerm_mkApps {sig : Sig} (i : Nat) (h : Term sig) (args : List (Term sig)) :
    labelTerm i (Term.mkApps h args) = Term.mkApps (labelTerm i h) (args.map (labelTerm i)) := by
  induction args generalizing h with | nil => rfl | cons a as ih => exact ih (.app h a)

/-- `unlabelTerm` distributes over `mkApps`. -/
theorem unlabelTerm_mkApps {sig : Sig} (h : Term (LabSig sig)) (args : List (Term (LabSig sig))) :
    unlabelTerm (Term.mkApps h args) = Term.mkApps (unlabelTerm h) (args.map unlabelTerm) := by
  induction args generalizing h with | nil => rfl | cons a as ih => exact ih (.app h a)

/-- `labelTerm` preserves `typeOf?`. -/
theorem typeOf?_labelTerm {sig : Sig} (i : Nat) : forall t : Term sig, (labelTerm i t).typeOf? = t.typeOf?
  | .var _ => rfl
  | .sym s => by
    by_cases h : sig.isCtor s = true
    . rw [labelTerm_sym_ctor i h]; rfl
    . rw [labelTerm_sym_defn i (Bool.eq_false_iff.mpr h)]; rfl
  | .app s t => by
    simp only [labelTerm, Term.typeOf?, typeOf?_labelTerm i s, typeOf?_labelTerm i t]
    cases s.typeOf? with | none => rfl | some ty => cases ty <;> cases t.typeOf? <;> rfl

/-- `unlabelTerm` preserves `typeOf?`. -/
theorem typeOf?_unlabelTerm {sig : Sig} : forall t : Term (LabSig sig), (unlabelTerm t).typeOf? = t.typeOf?
  | .var _ => rfl
  | .sym (.ctor _ _) => rfl
  | .sym (.defn _ _ _) => rfl
  | .app s t => by
    simp only [unlabelTerm, Term.typeOf?, typeOf?_unlabelTerm s, typeOf?_unlabelTerm t]
    cases s.typeOf? with | none => rfl | some ty => cases ty <;> cases t.typeOf? <;> rfl

/-- `labelTerm` preserves `vars`. -/
theorem vars_labelTerm {sig : Sig} (i : Nat) : forall t : Term sig, (labelTerm i t).vars = t.vars
  | .var _ => rfl
  | .sym s => by
    by_cases h : sig.isCtor s = true
    . rw [labelTerm_sym_ctor i h]; rfl
    . rw [labelTerm_sym_defn i (Bool.eq_false_iff.mpr h)]; rfl
  | .app s t => by simp only [labelTerm, Term.vars, vars_labelTerm i s, vars_labelTerm i t]; rfl

/-- `unlabelTerm` preserves `vars`. -/
theorem vars_unlabelTerm {sig : Sig} : forall t : Term (LabSig sig), (unlabelTerm t).vars = t.vars
  | .var _ => rfl
  | .sym (.ctor _ _) => rfl
  | .sym (.defn _ _ _) => rfl
  | .app s t => by simp only [unlabelTerm, Term.vars, vars_unlabelTerm s, vars_unlabelTerm t]; rfl

/-- `labelTerm` commutes with substitutions. -/
theorem labelTerm_subst {sig : Sig} (i : Nat) (g : Subst sig) :
    forall t : Term sig, labelTerm i (t.subst g) = (labelTerm i t).subst (fun v => labelTerm i (g v))
  | .var _ => rfl
  | .sym s => by
    by_cases h : sig.isCtor s = true
    . simp only [Term.subst, labelTerm_sym_ctor i h]
    . simp only [Term.subst, labelTerm_sym_defn i (Bool.eq_false_iff.mpr h)]
  | .app s t => by simp [Term.subst, labelTerm, labelTerm_subst i g s, labelTerm_subst i g t]

/-- `unlabelTerm` commutes with substitutions. -/
theorem unlabelTerm_subst {sig : Sig} (g : Subst (LabSig sig)) :
    forall t : Term (LabSig sig),
      unlabelTerm (t.subst g) = (unlabelTerm t).subst (fun v => unlabelTerm (g v))
  | .var _ => rfl
  | .sym (.ctor _ _) => rfl
  | .sym (.defn _ _ _) => rfl
  | .app s t => by simp [Term.subst, unlabelTerm, unlabelTerm_subst g s, unlabelTerm_subst g t]

/-- `StrictSubterm` is preserved by `unlabelTerm`. -/
theorem StrictSubterm.unlabel {sig : Sig} :
    forall {a b : Term (LabSig sig)}, StrictSubterm a b -> StrictSubterm (unlabelTerm a) (unlabelTerm b)
  | .var _, _, h => False.elim h
  | .sym _, _, h => False.elim h
  | .app _ _, _, Or.inl h1 => Or.inl (StrictSubterm.unlabel h1)
  | .app _ _, _, Or.inr (Or.inl rfl) => Or.inr (Or.inl rfl)
  | .app _ _, _, Or.inr (Or.inr h2) => Or.inr (Or.inr (StrictSubterm.unlabel h2))

/-- `Subterm` is preserved by `unlabelTerm`. -/
theorem Subterm.unlabel {sig : Sig} {a b : Term (LabSig sig)} (h : Subterm a b) :
    Subterm (unlabelTerm a) (unlabelTerm b) :=
  match h with | Or.inl rfl => Or.inl rfl | Or.inr hs => Or.inr (StrictSubterm.unlabel hs)

/-- `StrictSubterm` is preserved by `labelTerm`. -/
theorem StrictSubterm.label {sig : Sig} (i : Nat) :
    forall {a b : Term sig}, StrictSubterm a b -> StrictSubterm (labelTerm i a) (labelTerm i b)
  | .var _, _, h => False.elim h
  | .sym _, _, h => False.elim h
  | .app _ _, _, Or.inl h1 => Or.inl (StrictSubterm.label i h1)
  | .app _ _, _, Or.inr (Or.inl rfl) => Or.inr (Or.inl rfl)
  | .app _ _, _, Or.inr (Or.inr h2) => Or.inr (Or.inr (StrictSubterm.label i h2))

/-- Every subterm of `labelTerm i a` is uniformly labeled at level `i`. -/
theorem subterm_labelTerm_eq {sig : Sig} (i : Nat) :
    forall {a : Term sig} {b : Term (LabSig sig)},
      Subterm (labelTerm i a) b -> b = labelTerm i (unlabelTerm b)
  | .var _, _, Or.inl rfl => rfl
  | .var _, _, Or.inr h => False.elim h
  | .sym s, _, Or.inl rfl => (congrArg (labelTerm i) (unlabel_labelTerm i (.sym s))).symm
  | .sym s, _, Or.inr h => by
    by_cases hs : sig.isCtor s = true
    . rw [labelTerm_sym_ctor i hs] at h; exact False.elim h
    . rw [labelTerm_sym_defn i (Bool.eq_false_iff.mpr hs)] at h; exact False.elim h
  | .app _ _, _, Or.inl rfl => (congrArg (labelTerm i) (unlabel_labelTerm i _)).symm
  | .app _ _, _, Or.inr (Or.inl h1) => subterm_labelTerm_eq i (Or.inr h1)
  | .app _ _, _, Or.inr (Or.inr h2) => subterm_labelTerm_eq i h2

/-- Patterns do not depend on the label level `i`. -/
theorem labelTerm_pattern_indep {sig : Sig} (i j : Nat) {p : Term sig} (hp : IsPattern p) :
    labelTerm i p = labelTerm j p := by
  induction hp with
  | var _ => rfl
  | ctor c _ _ hc _ _ ih =>
    rw [labelTerm_mkApps, labelTerm_mkApps, labelTerm_sym_ctor i hc, labelTerm_sym_ctor j hc]
    exact congrArg _ (List.map_congr_left (fun a ha => ih a ha))

/-- `labelTerm` preserves `IsPattern`. -/
theorem IsPattern.map_labelTerm {sig : Sig} (i : Nat) {p : Term sig} (hp : IsPattern p) :
    IsPattern (labelTerm i p) := by
  induction hp with
  | var v => exact IsPattern.var (sig := LabSig sig) v
  | ctor c args iota hc hty _ ih =>
    rw [labelTerm_mkApps, labelTerm_sym_ctor i hc]
    refine IsPattern.ctor (LabSym.ctor c hc) (args.map (labelTerm i)) iota rfl ?_ ?_
    . rw [<- labelTerm_sym_ctor i hc, <- labelTerm_mkApps]; unfold HasType; rw [typeOf?_labelTerm]; exact hty
    . intro a ha; match List.mem_map.mp ha with | Exists.intro b (And.intro hb e) => rw [<- e]; exact ih b hb

/-- `unlabelTerm` preserves `IsPattern`. -/
theorem IsPattern.map_unlabelTerm {sig : Sig} {p : Term (LabSig sig)} (hp : IsPattern p) :
    IsPattern (unlabelTerm p) := by
  induction hp with
  | var v => exact IsPattern.var (sig := sig) v
  | ctor c args iota hc hty _ ih =>
    cases c with
    | defn _ _ _ => cases hc
    | ctor c0 hc0 =>
      rw [unlabelTerm_mkApps]
      refine IsPattern.ctor c0 (args.map unlabelTerm) iota hc0 ?_ ?_
      . have h1 : HasType (unlabelTerm (Term.mkApps (.sym (LabSym.ctor c0 hc0)) args)) (.base iota) := by
          unfold HasType; rw [typeOf?_unlabelTerm]; exact hty
        rw [unlabelTerm_mkApps] at h1; exact h1
      . intro a ha; match List.mem_map.mp ha with | Exists.intro b (And.intro hb e) => rw [<- e]; exact ih b hb

/-- `labelTerm` preserves `IsData`. -/
theorem IsData.map_labelTerm {sig : Sig} (i : Nat) {d : Term sig} (hd : IsData d) :
    IsData (labelTerm i d) := And.intro (hd.1.map_labelTerm i) (by rw [vars_labelTerm]; exact hd.2)

/-- `unlabelTerm` preserves `IsData`. -/
theorem IsData.map_unlabelTerm {sig : Sig} {d : Term (LabSig sig)} (hd : IsData d) :
    IsData (unlabelTerm d) := And.intro hd.1.map_unlabelTerm (by rw [vars_unlabelTerm]; exact hd.2)

/-- Labeled rule set `R_lab` (Section 5.1). -/
inductive LabRules {sig : Sig} (R : RuleSet sig) : RuleSet (LabSig sig) where
  | dec (f : sig.Sym) (hf : sig.isCtor f = false) (i : Nat) :
      LabRules R (Rule.mk (.sym (.defn f hf (i + 1))) (.sym (.defn f hf i)))
  | rule (f : sig.Sym) (hf : sig.isCtor f = false)
      (pats : List (Term sig)) (rhs : Term sig) (i : Nat)
      (hmem : R (Rule.mk (Term.mkApps (.sym f) pats) rhs))
      (hpat : forall p, Membership.mem pats p -> IsPattern p) :
      LabRules R (Rule.mk (Term.mkApps (.sym (.defn f hf (i + 1))) (pats.map (labelTerm 0)))
        (labelTerm i rhs))

/-- `LabRules R` inherits `ValidConsFreeATRS` from `R`. -/
theorem labRules_validConsFree {sig : Sig} {R : RuleSet sig} (hR : ValidConsFreeATRS R) :
    ValidConsFreeATRS (LabRules R) := by
  intro rl hrl
  cases hrl with
  | dec f hf i =>
    refine And.intro (And.intro (Exists.intro (sig.symType f) (And.intro rfl rfl))
      (fun _ h => False.elim (List.not_mem_nil h)))
      (And.intro (Exists.intro (.defn f hf (i + 1)) (Exists.intro []
        (And.intro rfl (And.intro rfl (fun _ h => False.elim (List.not_mem_nil h))))))
        (And.intro NoDup.nil (fun s hs hch => ?_)))
    cases hs with
    | inl heq_s =>
      match hch with
      | Exists.intro c (Exists.intro cargs (And.intro hc heq)) =>
        have heq_m : Term.mkApps (.sym (LabSym.defn f hf i)) [] = Term.mkApps (.sym c) cargs :=
          heq_s.trans heq
        have hcc := (Term.mkApps_sym_inj heq_m).1
        rw [<- hcc] at hc; cases hc
    | inr h => exact False.elim h
  | rule f hf pats rhs i hmem hpat =>
    have horig := hR _ hmem
    have hlhs_lab : Term.mkApps (.sym (LabSym.defn f hf (i + 1))) (pats.map (labelTerm 0)) =
        labelTerm (i + 1) (Term.mkApps (.sym f) pats) := by
      rw [labelTerm_mkApps, labelTerm_sym_defn (i + 1) hf]
      exact congrArg _ (List.map_congr_left (fun p hp => labelTerm_pattern_indep 0 (i + 1) (hpat p hp)))
    refine And.intro (And.intro ?_ ?_) (And.intro ?_ (And.intro ?_ ?_))
    . match horig.1.1 with
      | Exists.intro ty (And.intro h1 h2) =>
        exact Exists.intro ty (And.intro (by rw [hlhs_lab]; unfold HasType; rw [typeOf?_labelTerm]; exact h1)
          (by unfold HasType; rw [typeOf?_labelTerm]; exact h2))
    . intro v hv; rw [hlhs_lab, vars_labelTerm]; rw [vars_labelTerm] at hv; exact horig.1.2 v hv
    . refine Exists.intro (LabSym.defn f hf (i + 1))
        (Exists.intro (pats.map (labelTerm 0)) (And.intro rfl (And.intro rfl ?_)))
      intro p hp
      match List.mem_map.mp hp with
      | Exists.intro q (And.intro hq e) => rw [<- e]; exact (hpat q hq).map_labelTerm 0
    . unfold Rule.IsLeftLinear; simp only; rw [hlhs_lab, vars_labelTerm]; exact horig.2.2.1
    . intro s hs hch
      have hsub_u : Subterm rhs (unlabelTerm s) := by have h := Subterm.unlabel hs; rw [unlabel_labelTerm] at h; exact h
      have hch_u : HasCtorHead (unlabelTerm s) :=
        match hch with
        | Exists.intro (.defn _ _ _) (Exists.intro _ (And.intro hc _)) => nomatch hc
        | Exists.intro (.ctor c0 hc0) (Exists.intro cargs (And.intro _ heq)) =>
          Exists.intro c0 (Exists.intro (cargs.map unlabelTerm) (And.intro hc0 (by rw [heq, unlabelTerm_mkApps]; rfl)))
      cases horig.2.2.2 (unlabelTerm s) hsub_u hch_u with
      | inl hdata => left; rw [subterm_labelTerm_eq i hs]; exact hdata.map_labelTerm i
      | inr hstr =>
        right
        have hpat_s : IsPattern (unlabelTerm s) :=
          match strictSubterm_mkApps_iff.mp hstr with
          | Or.inl hsym => False.elim hsym
          | Or.inr (Exists.intro p (And.intro hp hsub_p)) => (hpat p hp).of_subterm hsub_p
        have hs_eq : s = labelTerm (i + 1) (unlabelTerm s) :=
          (subterm_labelTerm_eq i hs).trans (labelTerm_pattern_indep i (i + 1) hpat_s)
        rw [hlhs_lab, hs_eq]; exact StrictSubterm.label (i + 1) hstr

/-- Erasing labels maps `Step (LabRules R)` to `RedRefl (Step R)`. -/
theorem step_unlabel_redRefl {sig : Sig} {R : RuleSet sig} :
    forall {u v : Term (LabSig sig)},
      Step (LabRules R) u v -> RedRefl (Step R) (unlabelTerm u) (unlabelTerm v)
  | _, _, .rule hrl g hg => by
    cases hrl with
    | dec _ _ _ => exact Or.inl rfl
    | rule f hf pats rhs i hmem _ =>
      right
      rw [unlabelTerm_subst, unlabelTerm_subst, unlabelTerm_mkApps, unlabel_labelTerm]
      have hmap : (pats.map (labelTerm 0)).map unlabelTerm = pats := by
        rw [List.map_map]; exact List.map_id'' (fun p => unlabel_labelTerm 0 p) pats
      rw [hmap]
      exact Step.rule hmem (fun v => unlabelTerm (g v))
        (fun v => by unfold HasType; rw [typeOf?_unlabelTerm]; exact hg v)
  | _, _, .appL hst =>
    match step_unlabel_redRefl hst with
    | Or.inl e => Or.inl (by simp [unlabelTerm, e])
    | Or.inr hs => Or.inr (Step.appL hs)
  | _, _, .appR hst =>
    match step_unlabel_redRefl hst with
    | Or.inl e => Or.inl (by simp [unlabelTerm, e])
    | Or.inr hs => Or.inr (Step.appR hs)

/-- Erasing labels maps `RedStar (Step (LabRules R))` to `RedStar (Step R)`. -/
theorem redStar_unlabel {sig : Sig} {R : RuleSet sig} {u v : Term (LabSig sig)}
    (h : RedStar (Step (LabRules R)) u v) : RedStar (Step R) (unlabelTerm u) (unlabelTerm v) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.trans ih (RedStar.of_redRefl (step_unlabel_redRefl hs))

/-- Lowering all labels by 1: `labelTerm (i + 1) t ->*_{R_lab} labelTerm i t`. -/
theorem redStar_label_lower {sig : Sig} {R : RuleSet sig} (i : Nat) :
    forall t : Term sig, RedStar (Step (LabRules R)) (labelTerm (i + 1) t) (labelTerm i t)
  | .var _ => RedStar.refl _
  | .sym s => by
    by_cases h : sig.isCtor s = true
    . rw [labelTerm_sym_ctor (i + 1) h, labelTerm_sym_ctor i h]; exact RedStar.refl _
    . have hf := Bool.eq_false_iff.mpr h
      rw [labelTerm_sym_defn (i + 1) hf, labelTerm_sym_defn i hf]
      exact RedStar.single (Step.rule (LabRules.dec s hf i) (Subst.id _) (typedSubst_id _))
  | .app s t =>
    RedStar.trans (RedStar.appL _ (redStar_label_lower i s)) (RedStar.appR _ (redStar_label_lower i t))

/-- Lifting a single `Step R` step into `RedStar (Step (LabRules R))`. -/
theorem step_label_lift {sig : Sig} {R : RuleSet sig} (hctor : forall rl, R rl -> rl.IsCtorRule)
    (i : Nat) :
    forall {u v : Term sig},
      Step R u v -> RedStar (Step (LabRules R)) (labelTerm (i + 1) u) (labelTerm i v)
  | _, _, @Step.rule _ _ rl hrl g hg =>
    match hctor rl hrl with
    | Exists.intro f (Exists.intro pats (And.intro hf (And.intro hlhs hpat))) => by
      have hmem : R (Rule.mk (Term.mkApps (.sym f) pats) rl.rhs) := by
        cases rl; cases hlhs; exact hrl
      have hlhs_eq : labelTerm (i + 1) (rl.lhs.subst g) =
          (Term.mkApps (.sym (LabSym.defn f hf (i + 1))) (pats.map (labelTerm 0))).subst
            (fun v => labelTerm (i + 1) (g v)) := by
        rw [labelTerm_subst, hlhs, labelTerm_mkApps, labelTerm_sym_defn (i + 1) hf]
        exact congrArg (fun ps => (Term.mkApps _ ps).subst _)
          (List.map_congr_left (fun p hp => labelTerm_pattern_indep (i + 1) 0 (hpat p hp)))
      have hst1 : Step (LabRules R) (labelTerm (i + 1) (rl.lhs.subst g))
          ((labelTerm i rl.rhs).subst (fun v => labelTerm (i + 1) (g v))) := by
        rw [hlhs_eq]
        exact Step.rule (LabRules.rule f hf pats rl.rhs i hmem hpat) (fun v => labelTerm (i + 1) (g v))
          (fun v => by unfold HasType; rw [typeOf?_labelTerm]; exact hg v)
      have hst2 := RedStar.subst_pointwise (R := LabRules R) (s := labelTerm i rl.rhs)
        (fun v _ => redStar_label_lower i (g v))
      rw [<- labelTerm_subst] at hst2
      exact RedStar.head hst1 hst2
  | _, _, .appL hst =>
    RedStar.trans (RedStar.appL _ (step_label_lift hctor i hst)) (RedStar.appR _ (redStar_label_lower i _))
  | _, _, .appR hst =>
    RedStar.trans (RedStar.appL _ (redStar_label_lower i _)) (RedStar.appR _ (step_label_lift hctor i hst))

/-- **Lemma 5.8 (Labeled Equivalence, Kop & Simonsen 2017):**
`s ->*_R t` iff `label_i(s) ->*_{R_lab} label_0(t)` for some `i`. -/
theorem lem58_labeled_equiv {sig : Sig} {R : RuleSet sig}
    (hctor : forall rl, R rl -> rl.IsCtorRule) {s t : Term sig} :
    RedStar (Step R) s t <->
      Exists fun i : Nat => RedStar (Step (LabRules R)) (labelTerm i s) (labelTerm 0 t) := by
  constructor
  . intro hred
    refine RedStar.induction_head
      (P := fun a b => Exists fun i : Nat => RedStar (Step (LabRules R)) (labelTerm i a) (labelTerm 0 b))
      (fun x => Exists.intro 0 (RedStar.refl (labelTerm 0 x)))
      (fun hst _ ih => match ih with
        | Exists.intro i hi => Exists.intro (i + 1) (RedStar.trans (step_label_lift hctor i hst) hi))
      hred
  . intro hex
    match hex with
    | Exists.intro _ hi =>
      have hu := redStar_unlabel hi; rw [unlabel_labelTerm, unlabel_labelTerm] at hu; exact hu

/-- Strong normalization predicate `SN R t`. -/
def SN {sig : Sig} (R : RuleSet sig) (t : Term sig) : Prop := Acc (fun b a => Step R a b) t

/-- `SN` is inherited by the left side of an application. -/
theorem SN.of_app_left {sig : Sig} {R : RuleSet sig} {s t : Term sig} (h : SN R (.app s t)) :
    SN R s := by
  have hgen : forall u, SN R u -> forall a b, u = .app a b -> SN R a := by
    intro u hu; induction hu with
    | intro _ _ ih => intro a b rfl; exact Acc.intro a (fun a' ha' => ih (.app a' b) (Step.appL ha') a' b rfl)
  exact hgen (.app s t) h s t rfl

/-- `SN` is inherited by the right side of an application. -/
theorem SN.of_app_right {sig : Sig} {R : RuleSet sig} {s t : Term sig} (h : SN R (.app s t)) :
    SN R t := by
  have hgen : forall u, SN R u -> forall a b, u = .app a b -> SN R b := by
    intro u hu; induction hu with
    | intro _ _ ih => intro a b rfl; exact Acc.intro b (fun b' hb' => ih (.app a b') (Step.appR hb') a b' rfl)
  exact hgen (.app s t) h s t rfl

/-- `SN` propagates to applicative subterms. -/
theorem SN.of_subterm {sig : Sig} {R : RuleSet sig} :
    forall {s t : Term sig}, SN R s -> Subterm s t -> SN R t
  | _, _, hs, Or.inl rfl => hs
  | .var _, _, _, Or.inr h => False.elim h
  | .sym _, _, _, Or.inr h => False.elim h
  | .app _ _, _, hs, Or.inr (Or.inl h1) => SN.of_subterm (SN.of_app_left hs) (Or.inr h1)
  | .app _ _, _, hs, Or.inr (Or.inr h2) => SN.of_subterm (SN.of_app_right hs) h2

/-- Inert heads in `LabSig sig`: variables, constructors, or level-0 defined symbols `f_0`. -/
def InertHead {sig : Sig} (t : Term (LabSig sig)) : Prop :=
  match t.head with | .var _ => True | .sym (.ctor _ _) => True | .sym (.defn _ _ 0) => True | _ => False

/-- Tait's computability predicate on labeled terms (Lemma 5.9). -/
def Computable {sig : Sig} (R : RuleSet sig) : SType sig.SortId -> Term (LabSig sig) -> Prop
  | .base s, t => HasType t (.base s) /\ SN (LabRules R) t
  | .arr a b, t => HasType t (.arr a b) /\ forall u, Computable R a u -> Computable R b (.app t u)

/-- Every computable term has its indexed type. -/
theorem Computable.hasType {sig : Sig} {R : RuleSet sig} :
    forall {ty : SType sig.SortId} {t : Term (LabSig sig)}, Computable R ty t -> HasType t ty
  | .base _, _, h => h.1
  | .arr _ _, _, h => h.1

/-- Unwinding `Computable` on `mkArr argTys s`. -/
theorem computable_mkArr_iff {sig : Sig} {R : RuleSet sig} :
    forall {argTys : List (SType sig.SortId)} {s : sig.SortId} {t : Term (LabSig sig)},
      Computable R (SType.mkArr argTys s) t <->
        HasType t (SType.mkArr argTys s) /\
        forall (args : List (Term (LabSig sig))) (hlen : args.length = argTys.length),
          (forall i (hi : i < args.length),
            Computable R (argTys[i]'(by rw [<- hlen]; exact hi)) (args[i]'hi)) ->
          SN (LabRules R) (Term.mkApps t args)
  | [], _, t => by
    simp only [SType.mkArr, Computable]
    exact Iff.intro
      (fun h => And.intro h.1 (fun args hl _ => match args with | [] => h.2 | _ :: _ => nomatch hl))
      (fun h => And.intro h.1 (h.2 [] rfl (fun i hi => False.elim (Nat.not_lt_zero i hi))))
  | a :: as, s, t => by
    simp only [SType.mkArr, Computable]
    constructor
    . intro h
      refine And.intro h.1 (fun args hlen hall => ?_)
      cases args with
      | nil => cases hlen
      | cons u us =>
        exact ((computable_mkArr_iff (argTys := as) (s := s)).mp
          (h.2 u (hall 0 (Nat.zero_lt_succ _)))).2 us (Nat.succ.inj hlen)
          (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))
    . intro h
      refine And.intro h.1 (fun u hu => (computable_mkArr_iff (argTys := as) (s := s)).mpr
        (And.intro (HasType.app h.1 hu.hasType) (fun us hlen hus =>
          h.2 (u :: us) (congrArg Nat.succ hlen) (fun i hi => by
            cases i with | zero => exact hu | succ k => exact hus k (Nat.lt_of_succ_lt_succ hi)))))

/-- Simultaneous Tait properties: `Computable -> SN`, step preservation, and inert-head saturation. -/
theorem computable_properties {sig : Sig} {R : RuleSet sig} (hv : forall rl, R rl -> rl.Valid) :
    forall ty : SType sig.SortId,
      (forall t, Computable R ty t -> SN (LabRules R) t) /\
      (forall t t', Computable R ty t -> Step (LabRules R) t t' -> Computable R ty t') /\
      (forall t : Term (LabSig sig), HasType t ty -> InertHead t ->
        (forall a, Membership.mem t.args a -> SN (LabRules R) a) -> Computable R ty t) := by
  have hlabV : forall rl, LabRules R rl -> rl.Valid := by
    intro rl hrl
    cases hrl with
    | dec f _ _ =>
      exact And.intro (Exists.intro (sig.symType f) (And.intro rfl rfl))
        (fun _ h => False.elim (List.not_mem_nil h))
    | rule f hf pats rhs i hmem hpat =>
      have hvo := hv _ hmem
      have hlhs : Term.mkApps (.sym (LabSym.defn f hf (i + 1))) (pats.map (labelTerm 0)) =
          labelTerm (i + 1) (Term.mkApps (.sym f) pats) := by
        rw [labelTerm_mkApps, labelTerm_sym_defn (i + 1) hf]
        exact congrArg _ (List.map_congr_left (fun p hp => labelTerm_pattern_indep 0 (i + 1) (hpat p hp)))
      refine And.intro ?_ (fun v hvv => by rw [hlhs, vars_labelTerm]; rw [vars_labelTerm] at hvv; exact hvo.2 v hvv)
      match hvo.1 with
      | Exists.intro ty0 (And.intro h1 h2) =>
        exact Exists.intro ty0 (And.intro (by rw [hlhs]; unfold HasType; rw [typeOf?_labelTerm]; exact h1)
          (by unfold HasType; rw [typeOf?_labelTerm]; exact h2))
  intro ty
  induction ty with
  | base s =>
    refine And.intro (fun _ h => h.2) (And.intro
      (fun _ _ h hs => And.intro (Step.preserves_type hlabV hs h.1) (Acc.inv h.2 hs))
      (fun t hty hInert hargs => And.intro hty ?_))
    have heq := Term.mkApps_head_args t
    have hAtom := Term.args_head_eq_nil t
    have hInertH : InertHead t.head := by
      unfold InertHead at hInert; unfold InertHead; rw [Term.head_head]; exact hInert
    have hsn_mk : forall as0 : List (Term (LabSig sig)),
        Acc (fun ys xs => ListStep (Step (LabRules R)) xs ys) as0 ->
        SN (LabRules R) (Term.mkApps t.head as0) := by
      intro as0 hacc
      induction hacc with
      | intro as _ ihas =>
        apply Acc.intro; intro v hv
        cases Step.mkApps_inv hAtom hv with
        | inl hex =>
          match hex with
          | Exists.intro as' (And.intro hls heq') => rw [heq']; exact ihas as' hls
        | inr hex =>
          match hex with
          | Exists.intro rl (Exists.intro g (Exists.intro k (And.intro hrl (And.intro _
              (And.intro _ (And.intro hlhs _)))))) =>
            have hhd := congrArg Term.head hlhs
            rw [Term.head_mkApps] at hhd
            cases hrl with
            | dec _ _ _ =>
              simp only [Term.subst, Term.head] at hhd
              unfold InertHead at hInertH; rw [hhd] at hInertH; exact False.elim hInertH
            | rule _ _ _ _ _ _ _ =>
              rw [Term.subst_mkApps, Term.head_mkApps] at hhd
              simp only [Term.subst, Term.head] at hhd
              unfold InertHead at hInertH; rw [hhd] at hInertH; exact False.elim hInertH
    rw [<- heq]
    exact hsn_mk t.args (acc_listStep_of_forall hargs)
  | arr a b iha ihb =>
    refine And.intro
      (fun t ht => SN.of_app_left (ihb.1 _ (ht.2 (.var (0, a))
        (iha.2.2 (.var (0, a)) rfl True.intro (fun _ h => False.elim (List.not_mem_nil h))))))
      (And.intro
        (fun t t' ht hst => And.intro (Step.preserves_type hlabV hst ht.1)
          (fun u hu => ihb.2.1 _ _ (ht.2 u hu) (Step.appL hst)))
        (fun t hty hInert hargs => And.intro hty (fun u hu =>
          ihb.2.2 (.app t u) (HasType.app hty hu.hasType) hInert (fun x hx => by
            simp only [Term.args, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            cases hx with
            | inl hm => exact hargs x hm
            | inr heq => rw [heq]; exact iha.1 u hu))))

/-- Pattern variable computability extraction (Property III of Lemma 5.9). -/
theorem computable_of_pattern_subst {sig : Sig} {R : RuleSet sig}
    (hv : forall rl, R rl -> rl.Valid) (hFO : FirstOrderCtors sig)
    {g : Subst (LabSig sig)} (hg : TypedSubst g) {p : Term sig} {ty : SType sig.SortId}
    (hp : IsPattern p) (hcomp : Computable R ty ((labelTerm 0 p).subst g))
    {v : Var sig} (hvm : Membership.mem p.vars v) : Computable R v.2 (g v) := by
  cases hp with
  | var w =>
    cases List.mem_cons.mp hvm with
    | inr h => exact False.elim (List.not_mem_nil h)
    | inl e => subst e; rw [HasType.unique (hg v) hcomp.hasType]; exact hcomp
  | ctor c args iota hc hty hargs =>
    have hsn_v : SN (LabRules R) (g v) :=
      SN.of_subterm ((computable_properties hv ty).1 _ hcomp)
        (((IsPattern.ctor c args iota hc hty hargs).map_labelTerm 0).subterm_subst_var g
          (by rw [vars_labelTerm]; exact hvm))
    have hbase : forall {q : Term sig}, IsPattern q -> (Exists fun s => HasType q (.base s)) ->
        forall w, Membership.mem q.vars w -> Exists fun s => w.2 = .base s := by
      intro q hq
      induction hq with
      | var z =>
        intro hex w hw
        match hex, List.mem_cons.mp hw with
        | Exists.intro s htz, Or.inl e => subst e; exact Exists.intro s (Option.some.inj htz)
        | _, Or.inr hn => exact False.elim (List.not_mem_nil hn)
      | ctor c' args' iota' hc' hty' _ ih' =>
        intro _ w hw
        have hord := hFO c' hc'
        match HasType.mkApps_iff.mp hty' with
        | Exists.intro argTys (Exists.intro hlen (And.intro hsym hargTy)) =>
          have hcTy : sig.symType c' = SType.mkArr argTys iota' := by
            unfold HasType Term.typeOf? at hsym; rw [SType.foldr_arr_base] at hsym; exact Option.some.inj hsym
          rw [hcTy] at hord
          rw [Term.vars_mkApps] at hw; simp only [Term.vars, List.nil_append] at hw
          match List.mem_flatten.mp hw with
          | Exists.intro vs (And.intro hvs hmem) =>
            match List.mem_map.mp hvs with
            | Exists.intro a (And.intro ha heq) =>
              match List.mem_iff_getElem.mp ha with
              | Exists.intro idx (Exists.intro hlt heqa) =>
                have hlt_t : idx < argTys.length := by rw [hlen]; exact hlt
                have hz : (argTys[idx]'hlt_t).order = 0 :=
                  Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ
                    ((SType.order_mkArr_le_iff.mp hord) _ (List.getElem_mem hlt_t)))
                match SType.order_eq_zero_iff.mp hz with
                | Exists.intro sa hsa =>
                  exact ih' a ha (Exists.intro sa (by rw [<- heqa, <- hsa]; exact hargTy idx hlt)) w
                    (by rw [heq]; exact hmem)
    match hbase (IsPattern.ctor c args iota hc hty hargs) (Exists.intro iota hty) v hvm with
    | Exists.intro sv hsv =>
      have hvty : HasType (g v) (.base sv) := Eq.mp (congrArg (HasType (g v)) hsv) (hg v)
      exact Eq.mpr (congrArg (fun t => Computable R t (g v)) hsv) (And.intro hvty hsn_v)

/-- **Lemma 5.9 (Termination of `LabRules R`, Kop & Simonsen 2017):**
Every well-typed labeled term is strongly normalizing under `LabRules R`. -/
theorem lem59_labeled_sn {sig : Sig} {R : RuleSet sig}
    (hv : forall rl, R rl -> rl.Valid) (hFO : FirstOrderCtors sig) :
    forall {t : Term (LabSig sig)} {ty : SType sig.SortId}, HasType t ty -> SN (LabRules R) t := by
  have hsym_comp : forall (i : Nat) (f : sig.Sym) (hf : sig.isCtor f = false),
      Computable R (sig.symType f) (.sym (.defn f hf i)) := by
    intro i
    induction i with
    | zero =>
      intro f hf
      exact (computable_properties hv (sig.symType f)).2.2
        (.sym (.defn f hf 0)) rfl True.intro (fun _ h => False.elim (List.not_mem_nil h))
    | succ k ihk =>
      have hterm_comp : forall {u : Term sig} {ty : SType sig.SortId} {g : Subst (LabSig sig)},
          HasType u ty -> (forall v, Membership.mem u.vars v -> Computable R v.2 (g v)) ->
          Computable R ty ((labelTerm k u).subst g) := by
        intro u
        induction u with
        | var v => intro _ _ hty hg; rw [<- Option.some.inj hty]; exact hg v (List.mem_cons_self ..)
        | sym s =>
          intro _ _ hty _
          rw [<- Option.some.inj hty]
          by_cases hs : sig.isCtor s = true
          . rw [labelTerm_sym_ctor k hs]
            exact (computable_properties hv (sig.symType s)).2.2
              (.sym (.ctor s hs)) rfl True.intro (fun _ h => False.elim (List.not_mem_nil h))
          . rw [labelTerm_sym_defn k (Bool.eq_false_iff.mpr hs)]; exact ihk s (Bool.eq_false_iff.mpr hs)
        | app u1 u2 ih1 ih2 =>
          intro _ _ hty hg
          match HasType.app_inv hty with
          | Exists.intro _ (And.intro h1 h2) =>
            exact (ih1 h1 (fun v hv' => hg v (List.mem_append_left u2.vars hv'))).2 _
              (ih2 h2 (fun v hv' => hg v (List.mem_append_right u1.vars hv')))
      intro f hf
      rw [<- SType.mkArr_argTypes_targetSort (sig.symType f)]
      apply computable_mkArr_iff.mpr
      refine And.intro (by unfold HasType Term.typeOf? LabSig; simp [SType.mkArr_argTypes_targetSort]) ?_
      intro args hlen hall
      have hsn_args : forall a, Membership.mem args a -> SN (LabRules R) a := fun a ha =>
        match List.mem_iff_getElem.mp ha with
        | Exists.intro idx (Exists.intro hlt e) => by
          rw [<- e]; exact (computable_properties hv _).1 _ (hall idx hlt)
      have hacc := acc_listStep_of_forall hsn_args
      clear hsn_args
      revert hlen hall
      induction hacc with
      | intro as _ ihas =>
        intro hlen hall
        apply Acc.intro; intro t ht
        cases Step.mkApps_inv (sig := LabSig sig) (h := .sym (LabSym.defn f hf (k + 1))) rfl ht with
        | inl hex =>
          match hex with
          | Exists.intro as' (And.intro hls heq) =>
            rw [heq]
            refine ihas as' hls (by rw [<- hls.length_eq]; exact hlen) (fun j hj => ?_)
            have hja : j < as.length := by rw [hls.length_eq]; exact hj
            cases hls.getElem_eq_or_step j hja with
            | inl e => rw [e]; exact hall j hja
            | inr hst => exact (computable_properties hv _).2.1 _ _ (hall j hja) hst
        | inr hex =>
          match hex with
          | Exists.intro rl (Exists.intro g (Exists.intro n (And.intro hrl (And.intro hg
              (And.intro hn (And.intro hlhs ht_eq)))))) =>
            rw [ht_eq]
            cases hrl with
            | dec f' hf' i' =>
              have hpair := Term.mkApps_sym_inj (as := as.take n) (bs := []) hlhs
              cases hpair.1
              have hn0 : n = 0 := by
                have hl := congrArg List.length hpair.2; simp [Nat.min_eq_left hn] at hl; exact hl
              subst hn0
              have hfk := ihk f hf; rw [<- SType.mkArr_argTypes_targetSort (sig.symType f)] at hfk
              exact (computable_mkArr_iff.mp hfk).2 as hlen hall
            | rule f' hf' pats rhs i' hmem hpat =>
              rw [Term.subst_mkApps] at hlhs
              have hpair := Term.mkApps_sym_inj hlhs
              cases hpair.1
              have hlen_p : n = pats.length := by
                have hl := congrArg List.length hpair.2
                simp [Nat.min_eq_left hn] at hl; exact hl
              subst hlen_p
              have hvr := hv _ hmem
              have hg_comp : forall v, Membership.mem rhs.vars v -> Computable R v.2 (g v) := by
                intro v hvm
                have hvl := hvr.2 v hvm
                rw [Term.vars_mkApps] at hvl; simp only [Term.vars, List.nil_append] at hvl
                match List.mem_flatten.mp hvl with
                | Exists.intro vs (And.intro hvs hmemv) =>
                  match List.mem_map.mp hvs with
                  | Exists.intro p (And.intro hp heq) =>
                    match List.mem_iff_getElem.mp hp with
                    | Exists.intro idx (Exists.intro hltp heqp) =>
                      have hlt_as : idx < as.length := Nat.lt_of_lt_of_le hltp hn
                      have hcomp_i := hall idx hlt_as
                      have htake_eq : as[idx]'hlt_as = (labelTerm 0 p).subst g := by
                        have hq := congrArg (fun l => l[idx]?) hpair.2
                        have hlt_t : idx < (as.take pats.length).length := by
                          rw [List.length_take]; exact Nat.lt_min.mpr (And.intro hltp hlt_as)
                        rw [List.getElem?_eq_getElem hlt_t, List.getElem_take,
                          List.getElem?_eq_getElem (by rw [List.length_map, List.length_map]; exact hltp),
                          List.getElem_map, List.getElem_map, heqp] at hq
                        exact Option.some.inj hq
                      rw [htake_eq] at hcomp_i
                      exact computable_of_pattern_subst hv hFO hg (hpat p hp) hcomp_i (by rw [heq]; exact hmemv)
              match hvr.1 with
              | Exists.intro tyr (And.intro htyl htyr) =>
                have hty_eq : tyr =
                    SType.mkArr ((sig.symType f).argTypes.drop pats.length) (sig.symType f).targetSort :=
                  match HasType.mkApps_iff.mp htyl with
                  | Exists.intro patTys (Exists.intro hplen (And.intro hsym _)) => by
                    have hsf : sig.symType f = patTys.foldr SType.arr tyr := Option.some.inj hsym
                    rw [hsf, SType.argTypes_foldr_arr, SType.targetSort_foldr_arr, <- hplen, List.drop_left]
                    exact (SType.mkArr_argTypes_targetSort tyr).symm
                have hrhs_c : Computable R
                    (SType.mkArr ((sig.symType f).argTypes.drop pats.length) (sig.symType f).targetSort)
                    ((labelTerm k rhs).subst g) := by rw [<- hty_eq]; exact hterm_comp htyr hg_comp
                refine (computable_mkArr_iff.mp hrhs_c).2 (as.drop pats.length) (by simp [hlen]) (fun j hj => ?_)
                have hj' : pats.length + j < as.length := by
                  simp only [List.length_drop] at hj; exact Nat.add_lt_of_lt_sub' hj
                simp only [List.getElem_drop]; exact hall (pats.length + j) hj'
  have hcomp_all : forall {u : Term (LabSig sig)} {ty : SType sig.SortId}, HasType u ty -> Computable R ty u := by
    intro u
    induction u with
    | var v =>
      intro _ hty; rw [<- Option.some.inj hty]
      exact (computable_properties hv v.2).2.2 (.var v) rfl True.intro (fun _ h => False.elim (List.not_mem_nil h))
    | sym s =>
      intro _ hty
      cases s with
      | ctor c hc =>
        rw [<- Option.some.inj hty]
        exact (computable_properties hv (sig.symType c)).2.2 (.sym (.ctor c hc)) rfl True.intro
          (fun _ h => False.elim (List.not_mem_nil h))
      | defn f hf i => rw [<- Option.some.inj hty]; exact hsym_comp i f hf
    | app _ _ ih1 ih2 =>
      intro _ hty
      match HasType.app_inv hty with | Exists.intro _ (And.intro h1 h2) => exact (ih1 h1).2 _ (ih2 h2)
  intro t ty hty; exact (computable_properties hv ty).1 t (hcomp_all hty)

/-- Combined reduction + strict-subterm relation `RedSub R b a := (a ->+ b) \/ (a |> b)`. -/
def RedSub {sig : Sig} (R : RuleSet sig) (b a : Term sig) : Prop :=
  RedPlus (Step R) a b \/ StrictSubterm a b

/-- Congruence of `Step R` inside a strict subterm. -/
theorem step_inside_strictSubterm {sig : Sig} {R : RuleSet sig} :
    forall {t u v : Term sig}, StrictSubterm t u -> Step R u v ->
      Exists fun t' => Step R t t' /\ StrictSubterm t' v
  | .var _, _, _, h, _ => False.elim h
  | .sym _, _, _, h, _ => False.elim h
  | .app _ t2, _, _, Or.inl h1, hst =>
    match step_inside_strictSubterm h1 hst with
    | Exists.intro t1' (And.intro hs hsub) => Exists.intro (.app t1' t2) (And.intro (Step.appL hs) (Or.inl hsub))
  | .app t1 _, _, v, Or.inr (Or.inl rfl), hst =>
    Exists.intro (.app t1 v) (And.intro (Step.appR hst) (Or.inr (Or.inl rfl)))
  | .app t1 _, _, _, Or.inr (Or.inr h3), hst =>
    match step_inside_strictSubterm h3 hst with
    | Exists.intro t2' (And.intro hs hsub) =>
      Exists.intro (.app t1 t2') (And.intro (Step.appR hs) (Or.inr (Or.inr hsub)))

/-- Congruence of `RedPlus (Step R)` inside a strict subterm. -/
theorem redPlus_inside_strictSubterm {sig : Sig} {R : RuleSet sig} {t u v : Term sig}
    (hsub : StrictSubterm t u) (hp : RedPlus (Step R) u v) :
    Exists fun t' => RedPlus (Step R) t t' /\ StrictSubterm t' v := by
  induction hp generalizing t with
  | single hst =>
    match step_inside_strictSubterm hsub hst with
    | Exists.intro t' (And.intro hs hb) => exact Exists.intro t' (And.intro (RedPlus.single hs) hb)
  | tail _ hst ih =>
    match ih hsub with
    | Exists.intro t1 (And.intro hp1 hb1) =>
      match step_inside_strictSubterm hb1 hst with
      | Exists.intro t2 (And.intro hs2 hb2) => exact Exists.intro t2 (And.intro (RedPlus.tail hp1 hs2) hb2)

/-- Well-foundedness of `RedSub R` from `SN R` (foundation for Lemmas 5.10 and 5.5). -/
theorem acc_redSub_of_sn {sig : Sig} {R : RuleSet sig} {t : Term sig} (hsn : SN R t) :
    Acc (RedSub R) t := by
  have hgen : forall t0, Acc (fun b a => RedPlus (Step R) a b) t0 ->
      forall n u, u.size <= n -> Subterm t0 u -> Acc (RedSub R) u := by
    intro t0 hacc0
    induction hacc0 with
    | intro a _ iha =>
      intro n
      induction n with
      | zero => intro u hu _; exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (Term.size_pos u) hu))
      | succ k ihk =>
        intro u hu hsub
        apply Acc.intro; intro v hv
        cases hv with
        | inr hstr =>
          exact ihk v (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hstr) hu))
            (Subterm.trans hsub (Or.inr hstr))
        | inl hred =>
          cases hsub with
          | inl heq => subst heq; exact iha v hred v.size v (Nat.le_refl _) (Or.inl rfl)
          | inr hstra =>
            match redPlus_inside_strictSubterm hstra hred with
            | Exists.intro a' (And.intro hp' hs') => exact iha a' hp' v.size v (Nat.le_refl _) (Or.inr hs')
  exact hgen t (acc_redPlus_of_acc hsn) t.size t (Nat.le_refl _) (Or.inl rfl)

/-- Semi-outermost reduction to a data term (Section 5.1). -/
inductive SemiOutermost {sig : Sig} (R : RuleSet sig) : Term sig -> Term sig -> Prop where
  | refl {d : Term sig} (hd : IsData d) : SemiOutermost R d d
  | rule {f : sig.Sym} {pats : List (Term sig)} {rhs : Term sig}
      {sArgs : List (Term sig)} {d : Term sig}
      (hmem : R (Rule.mk (Term.mkApps (.sym f) pats) rhs))
      (hpat : forall p, Membership.mem pats p -> IsPattern p)
      (hlen : pats.length <= sArgs.length)
      (g : Subst sig) (hg : TypedSubst g)
      (hvar : forall i (hi : i < pats.length) (v : Var sig),
        pats[i]'hi = .var v -> sArgs[i]'(Nat.lt_of_lt_of_le hi hlen) = g v)
      (hnonvar : forall i (hi : i < pats.length),
        Not (Exists fun v => pats[i]'hi = .var v) -> IsData ((pats[i]'hi).subst g))
      (hargs : forall i (hi : i < pats.length),
        Not (Exists fun v => pats[i]'hi = .var v) ->
        SemiOutermost R (sArgs[i]'(Nat.lt_of_lt_of_le hi hlen)) ((pats[i]'hi).subst g))
      (hcont : SemiOutermost R (Term.mkApps (rhs.subst g) (sArgs.drop pats.length)) d) :
      SemiOutermost R (Term.mkApps (.sym f) sArgs) d

/-- Every `SemiOutermost R s d` derivation induces `RedStar (Step R) s d`. -/
theorem SemiOutermost.toRedStar {sig : Sig} {R : RuleSet sig} {s d : Term sig}
    (h : SemiOutermost R s d) : RedStar (Step R) s d := by
  induction h with
  | refl _ => exact RedStar.refl _
  | @rule f pats rhs sArgs d hmem _ hlen g hg hvar _ _ _ ih_args ih_cont =>
    have hpre : RedStar (Step R) (Term.mkApps (.sym f) (sArgs.take pats.length))
        (Term.mkApps (.sym f) (pats.map (Term.subst g))) := by
      refine RedStar.mkApps_args (by simp [hlen]) (fun i hi => ?_)
      have hip : i < pats.length := by simp [hlen] at hi; exact hi
      simp only [List.getElem_take, List.getElem_map]
      by_cases hv : Exists fun v => pats[i]'hip = .var v
      . match hv with
        | Exists.intro v hve =>
          rw [hve, hvar i hip v hve]; exact RedStar.refl _
      . exact ih_args i hip hv
    have h1 : RedStar (Step R) (Term.mkApps (.sym f) sArgs)
        (Term.mkApps (Term.mkApps (.sym f) (pats.map (Term.subst g))) (sArgs.drop pats.length)) := by
      have hsplit : Term.mkApps (.sym f) sArgs =
          Term.mkApps (Term.mkApps (.sym f) (sArgs.take pats.length)) (sArgs.drop pats.length) := by
        rw [<- Term.mkApps_append, List.take_append_drop]
      exact Eq.mpr (congrArg (fun x => RedStar (Step R) x _) hsplit)
        (RedStar.mkApps_left hpre (sArgs.drop pats.length))
    have h2 : Step R
        (Term.mkApps (Term.mkApps (.sym f) (pats.map (Term.subst g))) (sArgs.drop pats.length))
        (Term.mkApps (rhs.subst g) (sArgs.drop pats.length)) := by
      have hsl : (Term.mkApps (.sym f) pats).subst g = Term.mkApps (.sym f) (pats.map (Term.subst g)) :=
        Term.subst_mkApps ..
      rw [<- hsl]; exact Step.mkApps_left (Step.rule hmem g hg) (sArgs.drop pats.length)
    exact RedStar.trans h1 (RedStar.head h2 ih_cont)

/-- First head-prefix rule step data from `mkApps (.sym f) sArgs ->* d`. -/
structure FirstHeadStep {sig : Sig} (R : RuleSet sig) (f : sig.Sym)
    (sArgs : List (Term sig)) (d : Term sig) : Prop where
  -- Existence of rule, substitution, and intermediate argument spine.
  exists_decomp :
    Exists fun pats : List (Term sig) => Exists fun rhs : Term sig =>
      Exists fun g : Subst sig => Exists fun uArgs : List (Term sig) =>
        Exists fun hlenEq : sArgs.length = uArgs.length =>
          R (Rule.mk (Term.mkApps (.sym f) pats) rhs) /\
          (forall p, Membership.mem pats p -> IsPattern p) /\ TypedSubst g /\
          pats.length <= uArgs.length /\
          (forall i (hi : i < sArgs.length),
            RedStar (Step R) (sArgs[i]'hi) (uArgs[i]'(by rw [<- hlenEq]; exact hi))) /\
          uArgs.take pats.length = pats.map (Term.subst g) /\
          RedStar (Step R) (Term.mkApps (rhs.subst g) (uArgs.drop pats.length)) d

/-- Isolates the first head-prefix rule step in `mkApps (.sym f) sArgs ->* d` for defined `f` and data `d`. -/
theorem first_head_step_of_redStar_data {sig : Sig} {R : RuleSet sig}
    (hctor : forall rl, R rl -> rl.IsCtorRule) {f : sig.Sym} (hf : sig.isCtor f = false)
    {sArgs : List (Term sig)} {d : Term sig} (hd : IsData d)
    (hred : RedStar (Step R) (Term.mkApps (.sym f) sArgs) d) : FirstHeadStep R f sArgs d := by
  have hgen : forall {s d0 : Term sig}, RedStar (Step R) s d0 ->
      IsData d0 -> forall args, s = Term.mkApps (.sym f) args -> FirstHeadStep R f args d0 := by
    intro s d0 hr
    refine RedStar.induction_head (P := fun s d0 =>
        IsData d0 -> forall args, s = Term.mkApps (.sym f) args -> FirstHeadStep R f args d0)
      (fun x hd0 args heq => by
        match hd0.1.inv with
        | Or.inl (Exists.intro v heq_v) =>
          exact False.elim (Term.mkApps_var_ne_sym v f [] args (heq_v.symm.trans heq))
        | Or.inr (Exists.intro c (Exists.intro _ (Exists.intro _ (And.intro heq_c (And.intro hc _))))) =>
          have hfc := (Term.mkApps_sym_inj (heq.symm.trans heq_c)).1
          subst hfc; rw [hf] at hc; cases hc)
      (fun hst hrest ih hd0 args heq => by
        subst heq
        cases Step.mkApps_inv (h := .sym f) rfl hst with
        | inr hex =>
          match hex with
          | Exists.intro rl (Exists.intro g (Exists.intro k (And.intro hrl (And.intro hg
              (And.intro hk (And.intro hlhs ht)))))) =>
            match hctor rl hrl with
            | Exists.intro f' (Exists.intro pats (And.intro _ (And.intro hrl_l hpat))) =>
              rw [hrl_l, Term.subst_mkApps] at hlhs
              have hpair := Term.mkApps_sym_inj hlhs
              cases hpair.1
              have hkp : k = pats.length := by
                have hl := congrArg List.length hpair.2; simp [Nat.min_eq_left hk] at hl; exact hl
              subst hkp
              have hmem : R (Rule.mk (Term.mkApps (.sym f) pats) rl.rhs) := by
                cases rl; cases hrl_l; exact hrl
              exact FirstHeadStep.mk (Exists.intro pats (Exists.intro rl.rhs (Exists.intro g
                (Exists.intro args (Exists.intro rfl (And.intro hmem (And.intro hpat (And.intro hg
                  (And.intro hk (And.intro (fun _ _ => RedStar.refl _)
                    (And.intro hpair.2 (by rw [<- ht]; exact hrest))))))))))))
        | inl hex =>
          match hex with
          | Exists.intro args' (And.intro hls heq') =>
            match (ih hd0 args' heq').exists_decomp with
            | Exists.intro pats (Exists.intro rhs (Exists.intro g (Exists.intro uArgs
                (Exists.intro hlen2 (And.intro hmem (And.intro hpat (And.intro hg
                  (And.intro hle (And.intro hargR (And.intro htk hcont)))))))))) =>
              refine FirstHeadStep.mk (Exists.intro pats (Exists.intro rhs (Exists.intro g
                (Exists.intro uArgs (Exists.intro (hls.length_eq.trans hlen2)
                  (And.intro hmem (And.intro hpat (And.intro hg
                    (And.intro hle (And.intro (fun i hi => ?_) (And.intro htk hcont)))))))))))
              have hi' : i < args'.length := by rw [<- hls.length_eq]; exact hi
              cases hls.getElem_eq_or_step i hi with
              | inl e => rw [<- e]; exact hargR i hi'
              | inr hs1 => exact RedStar.head hs1 (hargR i hi'))
      hr
  exact hgen hred hd sArgs rfl

/-- Helper finding the argument paired with a top-level variable pattern in `pats.zip args`. -/
def findVarPat {sig : Sig} (pats args : List (Term sig)) (v : Var sig) : Option (Term sig) :=
  (pats.zip args).findSome? fun p =>
    match p.1 with | .var w => if w = v then some p.2 else none | _ => none

/-- Under `NoDup (pats.map vars).flatten`, `findVarPat` returns `args[j]` when `pats[j] = .var v`. -/
theorem findVarPat_var {sig : Sig} :
    forall {pats args : List (Term sig)},
      NoDup (pats.map Term.vars).flatten -> (hle : pats.length <= args.length) ->
      forall j (hj : j < pats.length) (v : Var sig),
        pats[j]'hj = .var v ->
        findVarPat pats args v = some (args[j]'(Nat.lt_of_lt_of_le hj hle))
  | [], _, _, _, j, hj, _, _ => False.elim (Nat.not_lt_zero j hj)
  | _ :: _, [], _, hle, _, _, _, _ => False.elim (Nat.not_succ_le_zero _ hle)
  | p :: ps, q :: qs, hnd, hle, 0, _, v, hp0 => by
    simp only [List.getElem_cons_zero] at hp0
    unfold findVarPat; simp only [List.zip_cons_cons, List.findSome?_cons]; rw [hp0]; simp
  | p :: ps, q :: qs, hnd, hle, m + 1, hk, v, hpk => by
    simp only [List.getElem_cons_succ] at hpk
    unfold findVarPat; simp only [List.zip_cons_cons, List.findSome?_cons]
    have hsp := (noDup_append_iff (xs := p.vars) (ys := (ps.map Term.vars).flatten)).mp hnd
    have hnone : (match p with | .var w => if w = v then some q else none | _ => none) = none := by
      cases p with
      | sym _ => rfl | app _ _ => rfl
      | var w =>
        by_cases hwv : w = v
        . subst hwv
          exact False.elim (hsp.2.2 w (List.mem_cons_self ..) (List.mem_flatten.mpr
            (Exists.intro (ps[m]'(Nat.lt_of_succ_lt_succ hk)).vars
              (And.intro (List.mem_map.mpr (Exists.intro _ (And.intro (List.getElem_mem _) rfl)))
                (by rw [hpk]; exact List.mem_cons_self ..)))))
        . simp [hwv]
    rw [hnone]
    exact findVarPat_var hsp.2.1 (Nat.le_of_succ_le_succ hle) m (Nat.lt_of_succ_lt_succ hk) v hpk

/-- If no `p` in `pats` equals `.var v`, then `findVarPat pats args v = none`. -/
theorem findVarPat_none {sig : Sig} {v : Var sig} :
    forall {pats args : List (Term sig)},
      (forall p, Membership.mem pats p -> Not (p = .var v)) -> findVarPat pats args v = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, q :: qs, hall => by
    unfold findVarPat; simp only [List.zip_cons_cons, List.findSome?_cons]
    have hnone : (match p with | .var w => if w = v then some q else none | _ => none) = none := by
      cases p with
      | sym _ => rfl | app _ _ => rfl
      | var w =>
        have hne : Not (w = v) := fun e => hall (.var w) (List.mem_cons_self ..) (by rw [e])
        simp [hne]
    rw [hnone]; exact findVarPat_none (fun x hx => hall x (List.mem_cons_of_mem p hx))

/-- Inversion of `findVarPat pats args v = some arg`. -/
theorem findVarPat_some_inv {sig : Sig} {v : Var sig} {arg : Term sig} :
    forall {pats args : List (Term sig)},
      findVarPat pats args v = some arg ->
      Exists fun j => Exists fun (h1 : j < pats.length) => Exists fun (h2 : j < args.length) =>
        pats[j]'h1 = .var v /\ args[j]'h2 = arg
  | [], _, h => False.elim (nomatch h)
  | _ :: _, [], h => False.elim (nomatch h)
  | p :: ps, q :: qs, h => by
    unfold findVarPat at h; simp only [List.zip_cons_cons, List.findSome?_cons] at h
    cases hpm : (match p with | .var w => if w = v then some q else none | _ => none) with
    | some a0 =>
      rw [hpm] at h; cases Option.some.inj h
      cases p with
      | sym _ => cases hpm | app _ _ => cases hpm
      | var w =>
        dsimp only at hpm
        by_cases hwv : w = v
        . subst hwv; rw [ite_of_true rfl] at hpm; cases Option.some.inj hpm
          exact Exists.intro 0 (Exists.intro (Nat.zero_lt_succ _)
            (Exists.intro (Nat.zero_lt_succ _) (And.intro rfl rfl)))
        . rw [ite_of_false hwv] at hpm; cases hpm
    | none =>
      rw [hpm] at h
      match findVarPat_some_inv h with
      | Exists.intro j (Exists.intro h1 (Exists.intro h2 hr)) =>
        exact Exists.intro (j + 1) (Exists.intro (Nat.succ_lt_succ h1) (Exists.intro (Nat.succ_lt_succ h2) hr))

/-- **Lemma 5.10 (Semi-Outermost Normalization on Labeled System, Kop & Simonsen 2017).** -/
theorem lem510_semiOutermost_labeled {sig : Sig} {R : RuleSet sig}
    {B : Term (LabSig sig) -> Prop}
    (hR : ValidConsFreeATRS R) (hFO : FirstOrderCtors sig) (hB : ValidBSet (LabRules R) B) :
    forall {s d : Term (LabSig sig)},
      WellTyped s -> IsBSafe B s -> IsData d ->
      RedStar (Step (LabRules R)) s d -> SemiOutermost (LabRules R) s d := by
  have hLabCF := labRules_validConsFree hR
  intro s d hwt hsafe hd hred
  have hsn : SN (LabRules R) s :=
    match hwt with | Exists.intro _ hty => lem59_labeled_sn (fun r hr => (hR r hr).1) hFO hty
  have hacc := acc_redSub_of_sn hsn
  clear hsn
  revert d hwt hsafe hd hred
  induction hacc with
  | intro u _ ih =>
    intro d hwt hsafe hd hred
    have heq := Term.mkApps_head_args u
    cases hhd : u.head with
    | app a b => exact False.elim (Term.head_not_app u a b hhd)
    | var v =>
      have hstay : forall {x y : Term (LabSig sig)},
          RedStar (Step (LabRules R)) x y -> x.head = .var v -> y.head = .var v := by
        intro x y hxy; induction hxy with
        | refl => exact id
        | @tail y1 _ _ hstep ih' =>
          intro hx; have hm := ih' hx; have heqm := Term.mkApps_head_args y1; rw [hm] at heqm
          rw [<- heqm] at hstep
          match Step.ctor_or_var_mkApps_inv (fun r hr => (hLabCF r hr).2.1) rfl (fun _ e => by cases e) hstep with
          | Exists.intro _ (And.intro _ heq') => rw [heq', Term.head_mkApps]; rfl
      have hdv := hstay hred hhd
      match hd.1.inv with
      | Or.inl (Exists.intro _ e) => rw [e] at hd; exact False.elim (nomatch hd.2)
      | Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro heq_d _)))) =>
        rw [heq_d, Term.head_mkApps] at hdv; cases hdv
    | sym symHead =>
      cases symHead with
      | ctor c hc =>
        have hu_data := hB.is_data u (hsafe u (Or.inl rfl)
          (Exists.intro (LabSym.ctor c hc) (Exists.intro u.args (And.intro rfl (by rw [<- hhd, heq])))))
        have hu_eq_d := (hu_data.isNormalForm (fun r hr => (hLabCF r hr).2.1)).redStar_eq hred
        subst hu_eq_d; exact SemiOutermost.refl hd
      | defn f hf lvl =>
        have hu_eq : u = Term.mkApps (.sym (LabSym.defn f hf lvl)) u.args := by rw [<- hhd, heq]
        rw [hu_eq] at hred hwt hsafe
        match (first_head_step_of_redStar_data (fun r hr => (hLabCF r hr).2.1) rfl hd hred).exists_decomp with
        | Exists.intro pats (Exists.intro rhs (Exists.intro g (Exists.intro uArgs
            (Exists.intro hlenEq (And.intro hmem (And.intro hpat (And.intro hg
              (And.intro hle (And.intro hargR (And.intro htk hcont)))))))))) =>
          have hLL : NoDup (pats.map Term.vars).flatten := by
            have h := (hLabCF _ hmem).2.2.1
            unfold Rule.IsLeftLinear at h; simp only [Term.vars_mkApps, Term.vars, List.nil_append] at h; exact h
          have hle_u : pats.length <= u.args.length := by rw [hlenEq]; exact hle
          let sd : Subst (LabSig sig) := fun v =>
            match findVarPat pats u.args v with | some arg => arg | none => g v
          have hsd_nonvar : forall j (hj : j < pats.length),
              Not (Exists fun w => pats[j]'hj = .var w) -> (pats[j]'hj).subst sd = (pats[j]'hj).subst g := by
            intro j hj hnv
            refine Term.subst_congr (fun v hv => ?_)
            have hnone : findVarPat pats u.args v = none := by
              refine findVarPat_none (fun p hp heq_p => ?_)
              match List.mem_iff_getElem.mp hp with
              | Exists.intro k (Exists.intro hk heqk) =>
                have hne : Not (j = k) := fun e => by subst e; exact hnv (Exists.intro v (heqk.trans heq_p))
                exact noDup_flatten_disjoint hLL (by simp [hj]) (by simp [hk]) hne v (by simp [hv])
                  (by simp [heqk, heq_p, Term.vars])
            change (match findVarPat pats u.args v with | some arg => arg | none => g v) = g v
            rw [hnone]
          have hsd_rel : forall v, HasType (sd v) v.2 /\ RedStar (Step (LabRules R)) (sd v) (g v) := by
            intro v
            change HasType (match findVarPat pats u.args v with | some arg => arg | none => g v) v.2 /\
              RedStar (Step (LabRules R)) (match findVarPat pats u.args v with | some arg => arg | none => g v) (g v)
            cases hf_v : findVarPat pats u.args v with
            | none => exact And.intro (hg v) (RedStar.refl _)
            | some arg =>
              match findVarPat_some_inv hf_v with
              | Exists.intro j (Exists.intro h1 (Exists.intro h2 (And.intro hpj haq))) =>
                have hrj : RedStar (Step (LabRules R)) arg (g v) := by
                  have h0 := hargR j h2
                  have huj : uArgs[j]'(by rw [<- hlenEq]; exact h2) = g v := by
                    have hq := congrArg (fun l => l[j]?) htk
                    have hlt_t : j < (uArgs.take pats.length).length := by
                      rw [List.length_take]; exact Nat.lt_min.mpr (And.intro h1 (Nat.lt_of_lt_of_le h1 hle))
                    rw [List.getElem?_eq_getElem hlt_t, List.getElem_take,
                      List.getElem?_eq_getElem (by rw [List.length_map]; exact h1),
                      List.getElem_map, hpj] at hq
                    exact Option.some.inj hq
                  rw [haq, huj] at h0; exact h0
                have hwt_a : WellTyped arg := WellTyped.of_subterm hwt (Or.inr (strictSubterm_mkApps_iff.mpr
                  (Or.inr (Exists.intro arg (And.intro (by rw [<- haq]; exact List.getElem_mem h2) (Or.inl rfl))))))
                match hwt_a with
                | Exists.intro tya htya =>
                  have heq_t := HasType.unique (RedStar.preserves_type (fun r hr => (hLabCF r hr).1) hrj htya) (hg v)
                  subst heq_t; exact And.intro htya hrj
          have hsd_typed : TypedSubst sd := fun v => (hsd_rel v).1
          have hnonvar_step : forall j (hj : j < pats.length),
              Not (Exists fun w => pats[j]'hj = .var w) ->
              IsData ((pats[j]'hj).subst sd) /\
              SemiOutermost (LabRules R) (u.args[j]'(Nat.lt_of_lt_of_le hj hle_u)) ((pats[j]'hj).subst sd) := by
            intro j hj hnv
            have hju := Nat.lt_of_lt_of_le hj hle_u
            have huj : uArgs[j]'(by rw [<- hlenEq]; exact hju) = (pats[j]'hj).subst g := by
              have hq := congrArg (fun l => l[j]?) htk
              have hlt_t : j < (uArgs.take pats.length).length := by
                rw [List.length_take]; exact Nat.lt_min.mpr (And.intro hj (Nat.lt_of_lt_of_le hj hle))
              rw [List.getElem?_eq_getElem hlt_t, List.getElem_take,
                List.getElem?_eq_getElem (by rw [List.length_map]; exact hj), List.getElem_map] at hq
              exact Option.some.inj hq
            have hred_j : RedStar (Step (LabRules R)) (u.args[j]'hju) ((pats[j]'hj).subst sd) := by
              rw [hsd_nonvar j hj hnv, <- huj]; exact hargR j hju
            have hstr_j : StrictSubterm u (u.args[j]'hju) :=
              Eq.mpr (congrArg (fun x => StrictSubterm x (u.args[j]'hju)) hu_eq)
                (strictSubterm_mkApps_iff.mpr
                  (Or.inr (Exists.intro _ (And.intro (List.getElem_mem hju) (Or.inl rfl)))))
            have hwt_j : WellTyped (u.args[j]'hju) :=
              WellTyped.of_subterm (by rw [hu_eq]; exact hwt) (Or.inr hstr_j)
            have hsafe_j : IsBSafe B (u.args[j]'hju) :=
              (by rw [hu_eq]; exact hsafe : IsBSafe B u).of_subterm (Or.inr hstr_j)
            have hch_p : HasCtorHead ((pats[j]'hj).subst sd) :=
              match (hpat _ (List.getElem_mem hj)).inv with
              | Or.inl (Exists.intro w hw) => False.elim (hnv (Exists.intro w hw))
              | Or.inr (Exists.intro c0 (Exists.intro cargs0 (Exists.intro _ (And.intro hp_eq (And.intro hc0 _))))) =>
                Exists.intro c0 (Exists.intro (cargs0.map (Term.subst sd))
                  (And.intro hc0 (by rw [hp_eq, Term.subst_mkApps]; rfl)))
            have hdata_p : IsData ((pats[j]'hj).subst sd) :=
              hB.is_data _ ((bSafe_preserved_redStar hLabCF hB hwt_j hsafe_j hred_j).2 _ (Or.inl rfl) hch_p)
            exact And.intro hdata_p (ih _ (Or.inr hstr_j) hwt_j hsafe_j hdata_p hred_j)
          rw [hu_eq]
          refine SemiOutermost.rule hmem hpat hle_u sd hsd_typed
            (fun j hj v hpj => by
              change u.args[j]'_ = match findVarPat pats u.args v with | some arg => arg | none => g v
              rw [findVarPat_var hLL hle_u j hj v hpj])
            (fun j hj hnv => (hnonvar_step j hj hnv).1)
            (fun j hj hnv => (hnonvar_step j hj hnv).2) ?_
          have hpre_w : RedStar (Step (LabRules R))
              (Term.mkApps (.sym (LabSym.defn f hf lvl)) (u.args.take pats.length))
              (Term.mkApps (.sym (LabSym.defn f hf lvl)) (pats.map (Term.subst sd))) := by
            refine RedStar.mkApps_args (by simp [hle_u]) (fun j hj => ?_)
            have hjp : j < pats.length := by simp [hle_u] at hj; exact hj
            have hju := Nat.lt_of_lt_of_le hjp hle_u
            simp only [List.getElem_take, List.getElem_map]
            by_cases hvar : Exists fun w => pats[j]'hjp = .var w
            . match hvar with
              | Exists.intro w hw =>
                rw [hw]; simp only [Term.subst]
                change RedStar _ (u.args[j]'hju) (match findVarPat pats u.args w with | some arg => arg | none => g w)
                rw [findVarPat_var hLL hle_u j hjp w hw]; exact RedStar.refl _
            . exact (hnonvar_step j hjp hvar).2.toRedStar
          have hu_plus_w : RedPlus (Step (LabRules R)) u
              (Term.mkApps (rhs.subst sd) (u.args.drop pats.length)) := by
            have h1 : RedStar (Step (LabRules R)) u
                (Term.mkApps (Term.mkApps (.sym (LabSym.defn f hf lvl)) (pats.map (Term.subst sd)))
                  (u.args.drop pats.length)) := by
              have hsplit : u = Term.mkApps
                  (Term.mkApps (.sym (LabSym.defn f hf lvl)) (u.args.take pats.length))
                  (u.args.drop pats.length) := by
                rw [<- Term.mkApps_append, List.take_append_drop, <- hu_eq]
              exact Eq.mpr (congrArg (fun x => RedStar (Step (LabRules R)) x _) hsplit)
                (RedStar.mkApps_left hpre_w (u.args.drop pats.length))
            have h2 : Step (LabRules R)
                (Term.mkApps (Term.mkApps (.sym (LabSym.defn f hf lvl)) (pats.map (Term.subst sd)))
                  (u.args.drop pats.length))
                (Term.mkApps (rhs.subst sd) (u.args.drop pats.length)) := by
              have hsl : (Term.mkApps (.sym (LabSym.defn f hf lvl)) pats).subst sd =
                  Term.mkApps (.sym (LabSym.defn f hf lvl)) (pats.map (Term.subst sd)) :=
                Term.subst_mkApps ..
              rw [<- hsl]; exact Step.mkApps_left (Step.rule hmem sd hsd_typed) _
            exact RedPlus.of_redStar_trans_redPlus h1 (RedPlus.single h2)
          have hw_to_g : RedStar (Step (LabRules R))
              (Term.mkApps (rhs.subst sd) (u.args.drop pats.length))
              (Term.mkApps (rhs.subst g) (uArgs.drop pats.length)) :=
            RedStar.trans
              (RedStar.mkApps_left (RedStar.subst_pointwise (fun v _ => (hsd_rel v).2)) _)
              (RedStar.mkApps_args (by simp [hlenEq]) (fun j hj => by
                have hj' : pats.length + j < u.args.length := by
                  simp only [List.length_drop] at hj; exact Nat.add_lt_of_lt_sub' hj
                simp only [List.getElem_drop]; exact hargR (pats.length + j) hj'))
          have hws := bSafe_preserved_redStar hLabCF hB
            (by rw [hu_eq]; exact hwt) (by rw [hu_eq]; exact hsafe) hu_plus_w.toRedStar
          exact ih _ (Or.inl hu_plus_w) hws.1 hws.2 hd (RedStar.trans hw_to_g hcont)

/-- Erasing labels maps `SemiOutermost (LabRules R)` to unlabeled `SemiOutermost R`. -/
theorem SemiOutermost.unlabel {sig : Sig} {R : RuleSet sig} {s d : Term (LabSig sig)}
    (h : SemiOutermost (LabRules R) s d) : SemiOutermost R (unlabelTerm s) (unlabelTerm d) := by
  induction h with
  | refl hd => exact SemiOutermost.refl hd.map_unlabelTerm
  | @rule fLab patsLab rhsLab sArgs _ hmem _ hlen g hg hvar hnonvar _ _ ih_args ih_cont =>
    generalize hrl0 : Rule.mk (Term.mkApps (.sym fLab) patsLab) rhsLab = rl0 at hmem
    cases hmem with
    | dec f hf i =>
      injection hrl0 with heqL heqR
      have hpair := Term.mkApps_sym_inj (as := patsLab) (bs := []) heqL
      have hfl := hpair.1; have hpl := hpair.2; subst hfl; subst hpl; subst heqR
      rw [unlabelTerm_mkApps] at ih_cont
      rw [unlabelTerm_mkApps]
      simpa [unlabelTerm, Term.subst] using ih_cont
    | rule f hf pats rhs i hmem0 hpat0 =>
      injection hrl0 with heqL heqR
      have hpair := Term.mkApps_sym_inj heqL
      have hfl := hpair.1; have hpl := hpair.2; subst hfl; subst hpl; subst heqR
      rw [unlabelTerm_mkApps]; simp only [unlabelTerm]
      have hlen0 : pats.length <= (sArgs.map unlabelTerm).length := by
        simp only [List.length_map] at hlen; simp only [List.length_map]; exact hlen
      have hnv_lab : forall j (hj : j < pats.length),
          Not (Exists fun v => pats[j]'hj = .var v) ->
          Not (Exists fun v => (pats.map (labelTerm 0))[j]'(by simp [hj]) = .var v) := by
        intro j hj hnv hex
        match hex with
        | Exists.intro v hv =>
          simp only [List.getElem_map] at hv
          have hu := congrArg unlabelTerm hv
          rw [unlabel_labelTerm] at hu
          exact hnv (Exists.intro v hu)
      have hsub_u : forall j (hj : j < pats.length),
          unlabelTerm (((pats.map (labelTerm 0))[j]'(by simp [hj])).subst g) =
          (pats[j]'hj).subst (fun v => unlabelTerm (g v)) := by
        intro j hj
        simp only [List.getElem_map]
        rw [unlabelTerm_subst, unlabel_labelTerm]
      refine SemiOutermost.rule hmem0 hpat0 hlen0 (fun v => unlabelTerm (g v))
        (fun v => by unfold HasType; rw [typeOf?_unlabelTerm]; exact hg v)
        (fun j hj v hpj => by
          have hj' : j < (pats.map (labelTerm 0)).length := by simp [hj]
          have h1 := hvar j hj' v (by simp [hpj, labelTerm])
          simp only [List.getElem_map]; exact congrArg unlabelTerm h1)
        (fun j hj hnv => by
          have hj' : j < (pats.map (labelTerm 0)).length := by simp [hj]
          rw [<- hsub_u j hj]
          exact (hnonvar j hj' (hnv_lab j hj hnv)).map_unlabelTerm)
        (fun j hj hnv => by
          have hj' : j < (pats.map (labelTerm 0)).length := by simp [hj]
          simp only [List.getElem_map]
          rw [<- hsub_u j hj]
          exact ih_args j hj' (hnv_lab j hj hnv)) ?_
      rw [unlabelTerm_mkApps, unlabelTerm_subst, unlabel_labelTerm] at ih_cont
      simp only [List.length_map, List.map_drop] at ih_cont
      exact ih_cont

/-- Lifting a `ValidBSet R B` to `LabRules R`. -/
theorem validBSet_lab_of_unlab {sig : Sig} {R : RuleSet sig} {B : Term sig -> Prop}
    (hB : ValidBSet R B) : ValidBSet (LabRules R) (fun t => IsData t /\ B (unlabelTerm t)) where
  is_data := fun _ ht => ht.1
  subterm_closed := fun _ _ ht htu => And.intro (ht.1.of_subterm htu) (hB.subterm_closed _ _ ht.2 htu.unlabel)
  rhs_data := fun rl hrl t hsub hd => by
    refine And.intro hd ?_
    cases hrl with
    | dec f hf i =>
      cases hsub with
      | inr h => exact False.elim h
      | inl heq_t =>
        have hhd_not_def : forall u : Term (LabSig sig),
            IsData u -> u = .sym (LabSym.defn f hf i) -> False := by
          intro u hdu heq
          match hdu.1.inv with
          | Or.inl (Exists.intro _ e) => rw [e] at heq; cases heq
          | Or.inr (Exists.intro c (Exists.intro cargs (Exists.intro _ (And.intro hmk (And.intro hc _))))) =>
            have hcc := (Term.mkApps_sym_inj (as := cargs) (bs := []) (hmk.symm.trans heq)).1
            rw [hcc] at hc; cases hc
        exact False.elim (hhd_not_def t hd heq_t.symm)
    | rule _ _ _ rhs _ hmem _ =>
      have hsu := hsub.unlabel; rw [unlabel_labelTerm] at hsu
      exact hB.rhs_data _ hmem _ hsu hd.map_unlabelTerm

/-- **Unlabeled Semi-Outermost Equivalence (Lemmas 5.8 + 5.9 + 5.10):**
For any well-typed `B`-safe term `s` and data term `d` in a left-linear cons-free ATRS with
first-order constructors, `s ->*_R d` iff `SemiOutermost R s d`. -/
theorem redStar_data_iff_semiOutermost {sig : Sig} {R : RuleSet sig} {B : Term sig -> Prop}
    (hR : ValidConsFreeATRS R) (hFO : FirstOrderCtors sig) (hB : ValidBSet R B)
    {s d : Term sig} (hwt : WellTyped s) (hsafe : IsBSafe B s) (hd : IsData d) :
    RedStar (Step R) s d <-> SemiOutermost R s d := by
  constructor
  . intro hred
    match (lem58_labeled_equiv (fun r hr => (hR r hr).2.1)).mp hred with
    | Exists.intro i hi =>
      have hwt_l : WellTyped (labelTerm i s) :=
        match hwt with | Exists.intro ty hty => Exists.intro ty (by unfold HasType; rw [typeOf?_labelTerm]; exact hty)
      have hsafe_l : IsBSafe (fun t => IsData t /\ B (unlabelTerm t)) (labelTerm i s) := by
        intro t hsub hch
        have hsu := hsub.unlabel; rw [unlabel_labelTerm] at hsu
        have hchu : HasCtorHead (unlabelTerm t) :=
          match hch with
          | Exists.intro (.defn _ _ _) (Exists.intro _ (And.intro hc _)) => nomatch hc
          | Exists.intro (.ctor c0 hc0) (Exists.intro cargs (And.intro _ heq)) =>
            Exists.intro c0 (Exists.intro (cargs.map unlabelTerm)
              (And.intro hc0 (by rw [heq, unlabelTerm_mkApps]; rfl)))
        have hBt := hsafe (unlabelTerm t) hsu hchu
        exact And.intro (by rw [subterm_labelTerm_eq i hsub]; exact (hB.is_data _ hBt).map_labelTerm i) hBt
      have hunl := (lem510_semiOutermost_labeled hR hFO (validBSet_lab_of_unlab hB)
        hwt_l hsafe_l (hd.map_labelTerm 0) hi).unlabel
      rw [unlabel_labelTerm, unlabel_labelTerm] at hunl; exact hunl
  . exact SemiOutermost.toRedStar

end PNP.KopS17
