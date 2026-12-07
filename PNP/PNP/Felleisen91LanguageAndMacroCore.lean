/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Felleisen (1991) Language Framework, Macro-Expressibility, and Theorem 3.14

This module formalizes the foundational theory of programming-language expressiveness from
Matthias Felleisen, *"On the expressive power of programming languages"*, *Science of Computer
Programming* **17**(1–3):35–75 (December 1991), `doi:10.1016/0167-6423(91)90036-w` (extended from
ESOP 1990):

1. **Abstract Language & Contextual-Equivalence Framework (`ProgLang`, `ObsEquiv`, `MultiPlug`):**
   - A programming language `L : ProgLang` specifies phrases, single-hole contexts with identity
     and composition (`plug`, `idCtx`, `compCtx`), and a termination predicate `Halts`.
   - Observational (contextual) equivalence `ObsEquiv L e₁ e₂` equates phrases indistinguishable
     by `Halts` across all single-hole contexts `C : L.Ctx`; we prove it is an equivalence
     relation, a single-hole congruence (`obsEquiv_plug`), and a multi-hole congruence
     (`obsEquiv_multiPlug`) covering duplicating and erasing macro templates.
2. **Language Extensions, Macro Translations, and Flagship Theorem 1 (Theorem 3.14):**
   - Language extensions `LangExt L₀ L₁` (reflexive and transitive), conservative extensions
     `ConservativeExt E`, strict homomorphic macro eliminability `MacroEliminable E`, weak
     macro eliminability `WeakMacroEliminable E`, and general multi-hole macro eliminability
     `MultiHoleMacroEliminable E`.
   - Reflexivity and transitivity of macro-expressibility (`macro_refl`, `macro_trans`).
   - **Flagship Theorem 1 (`felleisen91_non_conservative_implies_not_macro` and
     `felleisen91_non_conservative_implies_not_multi_macro`):** Every macro-eliminable extension
     is conservative (`felleisen91_macro_implies_conservative`); contrapositively, if two
     `L₀`-phrases are observationally equivalent in `L₀` yet distinguished by an `L₁`-context,
     then `L₁` is not macro-expressible in `L₀` (even via arbitrary duplicating/erasing local
     macro translations).
3. **Pure Call-by-Value Base Language `L_v` and Positive Macro-Expressibility (`let`/`and`/`or`):**
   - Untyped call-by-value `λ_v` (`LvExpr`) with de Bruijn indices, unit, Booleans, natural
     numbers, successor, natural equality, and conditional branching, plus parallel renaming and
     substitution algebra, single-hole contexts (`LvCtx`), small-step semantics (`LvStep`),
     determinism (`lvStep_det`), executable stepper (`lvStep?`, `lvEvalFuel`), and the canonical
     divergent term `lvOmega` (`lvOmega_not_halts`).
   - Concrete sugared extension `L_sugar` (`SugarExpr`) adding `let`, short-circuiting `and`, and
     short-circuiting `or`, together with a homomorphic desugaring `desugar` proved to be an exact
     one-to-one step bisimulation (`sugarStep_desugar`, `lvStep_of_desugar`), yielding both
     `sugar_macro_eliminable : MacroEliminable sugarExt` and `sugar_conservative_ext`.

## Prior Art Credit

This formalization builds directly on Matthias Felleisen (1990 ESOP / 1991 SCP,
`doi:10.1016/0167-6423(91)90036-w`), Landin's syntactic-sugar tradition (1966), and subsequent
expressiveness frameworks by Riecke (1993), Mitchell (1993), and Patrignani (2021), alongside
existing mechanizations of contextual equivalence and language expressiveness in Coq, Agda, and
Lean.
-/

namespace PNP.Felleisen91LanguageAndMacroCore

/-! ## Section 1: Abstract Felleisen Language Framework & Contextual Equivalence -/

/-- An abstract programming language in the sense of Felleisen (1991), consisting of phrases,
single-hole contexts with identity and composition, and a termination predicate `Halts`. -/
structure ProgLang where
  -- Syntactic phrases (expressions/programs) of the language.
  Phrase : Type
  -- Single-hole syntactic contexts.
  Ctx : Type
  -- Plugging a phrase into the single hole of a context.
  plug : Ctx → Phrase → Phrase
  -- The empty (hole-only) context.
  idCtx : Ctx
  -- Sequential composition of contexts: outer context applied to inner context.
  compCtx : Ctx → Ctx → Ctx
  -- Plugging into the empty context leaves the phrase unchanged.
  plug_id : ∀ e : Phrase, plug idCtx e = e
  -- Plugging into a composed context plugs inner then outer.
  plug_comp : ∀ (C₁ C₂ : Ctx) (e : Phrase), plug (compCtx C₁ C₂) e = plug C₁ (plug C₂ e)
  -- Termination (observability) predicate on phrases.
  Halts : Phrase → Prop

/-- Morris–Plotkin–Felleisen observational (contextual) equivalence: two phrases are
observationally equivalent in `L` iff plugging them into any context `C` preserves halting. -/
def ObsEquiv (L : ProgLang) (e₁ e₂ : L.Phrase) : Prop :=
  ∀ C : L.Ctx, L.Halts (L.plug C e₁) ↔ L.Halts (L.plug C e₂)

/-- Observational equivalence is reflexive. -/
theorem obsEquiv_refl (L : ProgLang) (e : L.Phrase) : ObsEquiv L e e :=
  fun _ => Iff.rfl

/-- Observational equivalence is symmetric. -/
theorem obsEquiv_symm {L : ProgLang} {e₁ e₂ : L.Phrase}
    (h : ObsEquiv L e₁ e₂) : ObsEquiv L e₂ e₁ :=
  fun C => (h C).symm

/-- Observational equivalence is transitive. -/
theorem obsEquiv_trans {L : ProgLang} {e₁ e₂ e₃ : L.Phrase}
    (h₁₂ : ObsEquiv L e₁ e₂) (h₂₃ : ObsEquiv L e₂ e₃) : ObsEquiv L e₁ e₃ :=
  fun C => (h₁₂ C).trans (h₂₃ C)

/-- Observationally equivalent phrases have identical top-level termination behavior. -/
theorem obsEquiv_halts_iff {L : ProgLang} {e₁ e₂ : L.Phrase}
    (h : ObsEquiv L e₁ e₂) : L.Halts e₁ ↔ L.Halts e₂ := by
  have h0 := h L.idCtx
  rw [L.plug_id, L.plug_id] at h0
  exact h0

/-- Observational equivalence is a congruence with respect to single-hole contexts. -/
theorem obsEquiv_plug {L : ProgLang} {e₁ e₂ : L.Phrase}
    (h : ObsEquiv L e₁ e₂) (C : L.Ctx) : ObsEquiv L (L.plug C e₁) (L.plug C e₂) := by
  intro C'
  rw [← L.plug_comp, ← L.plug_comp]
  exact h (L.compCtx C' C)

/-- A phrase-to-phrase map `F` is multi-hole pluggable in `L` if it factors through a `k`-hole
context `G` (for some `k : Nat`, allowing `k = 0` erasing and `k ≥ 2` duplicating macros) whose
slots each decompose into a single-hole `L`-context. -/
structure MultiPlug (L : ProgLang) (F : L.Phrase → L.Phrase) where
  -- Number of hole occurrences (0 for erasing, 1 for linear, ≥ 2 for duplicating).
  arity : Nat
  -- Underlying `arity`-hole context application.
  apply : (Fin arity → L.Phrase) → L.Phrase
  -- Holding all other slots fixed, varying slot `i` acts as a single-hole `L`-context.
  slot_ctx : ∀ (i : Fin arity) (args : Fin arity → L.Phrase),
    ∃ C : L.Ctx, ∀ x : L.Phrase,
      apply (fun j => if j = i then x else args j) = L.plug C x
  -- Diagonal instantiation recovers `F`.
  diag_eq : ∀ x : L.Phrase, F x = apply (fun _ => x)

/-- Every single-hole context induces a 1-hole `MultiPlug`. -/
def multiPlug_of_ctx (L : ProgLang) (C : L.Ctx) : MultiPlug L (L.plug C) where
  arity := 1
  apply args := L.plug C (args ⟨0, Nat.zero_lt_one⟩)
  slot_ctx i _ := by
    refine ⟨C, fun x => ?_⟩
    have hi : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = i := by
      cases i with
      | mk v hv =>
          cases v with
          | zero => rfl
          | succ _ => exact absurd hv (by omega)
    simp [hi]
  diag_eq _ := rfl

/-- A constant phrase map (an erasing macro template) induces a 0-hole `MultiPlug`. -/
def multiPlug_const (L : ProgLang) (c : L.Phrase) : MultiPlug L (fun _ => c) where
  arity := 0
  apply _ := c
  slot_ctx i := Fin.elim0 i
  diag_eq _ := rfl

/-- Helper lemma: updating prefix slots `< m` from `e₁` to `e₂` preserves `L.Halts`. -/
private theorem obsEquiv_multiPlug_prefix {L : ProgLang} {k : Nat}
    {G : (Fin k → L.Phrase) → L.Phrase}
    (hslot : ∀ (i : Fin k) (args : Fin k → L.Phrase),
      ∃ C : L.Ctx, ∀ x : L.Phrase,
        G (fun j => if j = i then x else args j) = L.plug C x)
    {e₁ e₂ : L.Phrase} (heq : ObsEquiv L e₁ e₂) :
    ∀ m : Nat, m ≤ k →
      (L.Halts (G (fun j => if j.val < m then e₂ else e₁)) ↔ L.Halts (G (fun _ => e₁))) := by
  intro m
  induction m with
  | zero =>
      intro _
      simp
  | succ m ih =>
      intro hmk
      have hlt : m < k := Nat.lt_of_succ_le hmk
      let idx : Fin k := ⟨m, hlt⟩
      let base : Fin k → L.Phrase := fun j => if j.val < m then e₂ else e₁
      obtain ⟨C, hC⟩ := hslot idx base
      have h1 : (fun j : Fin k => if j.val < m + 1 then e₂ else e₁) =
          (fun j : Fin k => if j = idx then e₂ else base j) := by
        funext j
        by_cases hj : j = idx
        · subst hj
          simp [idx]
        · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
          have hiff : (j.val < m + 1) ↔ (j.val < m) := by omega
          simp [hj, base, hiff]
      have h2 : base = (fun j : Fin k => if j = idx then e₁ else base j) := by
        funext j
        by_cases hj : j = idx
        · subst hj
          simp [base, idx]
        · simp [hj]
      have hstep :
          L.Halts (G (fun j => if j.val < m + 1 then e₂ else e₁)) ↔ L.Halts (G base) := by
        rw [h1, hC e₂, h2, hC e₁]
        exact (heq C).symm
      exact hstep.trans (ih (Nat.le_of_succ_le hmk))

/-- Observational equivalence is preserved under arbitrary multi-hole plugging (including erasing
and duplicating macro contexts). -/
theorem obsEquiv_multiPlug {L : ProgLang} {F : L.Phrase → L.Phrase} {e₁ e₂ : L.Phrase}
    (heq : ObsEquiv L e₁ e₂) (hmp : MultiPlug L F) :
    L.Halts (F e₁) ↔ L.Halts (F e₂) := by
  rw [hmp.diag_eq e₁, hmp.diag_eq e₂]
  have hfull := obsEquiv_multiPlug_prefix hmp.slot_ctx heq hmp.arity (Nat.le_refl _)
  have hfun : (fun j : Fin hmp.arity => if j.val < hmp.arity then e₂ else e₁) = (fun _ => e₂) := by
    funext j
    simp [j.isLt]
  rw [hfun] at hfull
  exact hfull.symm

/-! ## Section 2: Language Extensions, Macro Translations & Felleisen's Theorem 3.14 -/

/-- A language extension `L₀ ⊆ L₁` embedding `L₀`-phrases and `L₀`-contexts into `L₁` while
preserving hole plugging and termination of base-language programs. -/
structure LangExt (L₀ L₁ : ProgLang) where
  -- Syntactic embedding of base phrases into the extended language.
  embed : L₀.Phrase → L₁.Phrase
  -- Syntactic embedding of base contexts into the extended language.
  embedCtx : L₀.Ctx → L₁.Ctx
  -- The embedding commutes with hole plugging.
  embed_plug : ∀ (C : L₀.Ctx) (e : L₀.Phrase),
    embed (L₀.plug C e) = L₁.plug (embedCtx C) (embed e)
  -- The extended language agrees with the base language on termination of base programs.
  embed_halts_iff : ∀ e : L₀.Phrase, L₀.Halts e ↔ L₁.Halts (embed e)

/-- Every programming language is an extension of itself via the identity embedding. -/
def langExt_refl (L : ProgLang) : LangExt L L where
  embed := id
  embedCtx := id
  embed_plug _ _ := rfl
  embed_halts_iff _ := Iff.rfl

/-- Composition of language extensions `L₀ ⊆ L₁ ⊆ L₂`. -/
def langExt_trans {L₀ L₁ L₂ : ProgLang}
    (E₀₁ : LangExt L₀ L₁) (E₁₂ : LangExt L₁ L₂) : LangExt L₀ L₂ where
  embed e := E₁₂.embed (E₀₁.embed e)
  embedCtx C := E₁₂.embedCtx (E₀₁.embedCtx C)
  embed_plug C e := by
    rw [E₀₁.embed_plug, E₁₂.embed_plug]
  embed_halts_iff e := (E₀₁.embed_halts_iff e).trans (E₁₂.embed_halts_iff (E₀₁.embed e))

/-- An extension `E : LangExt L₀ L₁` is *conservative* (preserves observational equivalences)
if every pair of `L₀`-equivalent phrases remains `L₁`-equivalent after embedding. -/
def ConservativeExt {L₀ L₁ : ProgLang} (E : LangExt L₀ L₁) : Prop :=
  ∀ e₁ e₂ : L₀.Phrase, ObsEquiv L₀ e₁ e₂ → ObsEquiv L₁ (E.embed e₁) (E.embed e₂)

/-- A local homomorphic (single-hole context-preserving) termination-preserving translation from
`L₁` to `L₀`. -/
structure MacroTrans (L₁ L₀ : ProgLang) where
  -- Phrase translation from `L₁` to `L₀`.
  trans : L₁.Phrase → L₀.Phrase
  -- Context translation from `L₁` to `L₀`.
  transCtx : L₁.Ctx → L₀.Ctx
  -- Homomorphic locality: translating `C[e]` plugs `trans e` into `transCtx C`.
  hom_plug : ∀ (C : L₁.Ctx) (e : L₁.Phrase),
    trans (L₁.plug C e) = L₀.plug (transCtx C) (trans e)
  -- Adequacy: the translation preserves and reflects termination.
  halts_iff : ∀ e : L₁.Phrase, L₁.Halts e ↔ L₀.Halts (trans e)

/-- Composition of local homomorphic translations `L₂ → L₁ → L₀`. -/
def macroTrans_comp {L₀ L₁ L₂ : ProgLang}
    (M₀₁ : MacroTrans L₁ L₀) (M₁₂ : MacroTrans L₂ L₁) : MacroTrans L₂ L₀ where
  trans e := M₀₁.trans (M₁₂.trans e)
  transCtx C := M₀₁.transCtx (M₁₂.transCtx C)
  hom_plug C e := by
    rw [M₁₂.hom_plug, M₀₁.hom_plug]
  halts_iff e := (M₁₂.halts_iff e).trans (M₀₁.halts_iff (M₁₂.trans e))

/-- Strict macro-eliminability (`L₁` is macro-expressible in `L₀` via a local homomorphic
translation leaving every embedded `L₀`-phrase syntactically unchanged). -/
structure MacroEliminable {L₀ L₁ : ProgLang} (E : LangExt L₀ L₁) extends MacroTrans L₁ L₀ where
  -- Every base-language phrase is left syntactically untouched.
  id_on_base : ∀ e₀ : L₀.Phrase, trans (E.embed e₀) = e₀

/-- Weak macro-eliminability: relaxes `id_on_base` to preserving base-language phrases up to
`L₀`-observational equivalence. -/
structure WeakMacroEliminable {L₀ L₁ : ProgLang} (E : LangExt L₀ L₁) extends MacroTrans L₁ L₀ where
  -- Every base-language phrase translates to an `L₀`-equivalent phrase.
  equiv_on_base : ∀ e₀ : L₀.Phrase, ObsEquiv L₀ (trans (E.embed e₀)) e₀

/-- General multi-hole macro-eliminability: allows arbitrary erasing (`0`-hole) or duplicating
(`k`-hole) local macro templates while preserving termination and base-language meaning up to
`L₀`-observational equivalence. -/
structure MultiHoleMacroEliminable {L₀ L₁ : ProgLang} (E : LangExt L₀ L₁) where
  -- Phrase translation from `L₁` to `L₀`.
  trans : L₁.Phrase → L₀.Phrase
  -- Adequacy: the translation preserves and reflects termination.
  halts_iff : ∀ e : L₁.Phrase, L₁.Halts e ↔ L₀.Halts (trans e)
  -- Every base-language phrase translates to an `L₀`-equivalent phrase.
  equiv_on_base : ∀ e₀ : L₀.Phrase, ObsEquiv L₀ (trans (E.embed e₀)) e₀
  -- Every `L₁`-context translates to a multi-hole `L₀`-context applied to `trans e`.
  hom_multi : ∀ C : L₁.Ctx, ∃ F : L₀.Phrase → L₀.Phrase,
    Nonempty (MultiPlug L₀ F) ∧ ∀ e : L₁.Phrase, trans (L₁.plug C e) = F (trans e)

/-- Every strict macro elimination is a weak macro elimination. -/
def MacroEliminable.toWeak {L₀ L₁ : ProgLang} {E : LangExt L₀ L₁}
    (M : MacroEliminable E) : WeakMacroEliminable E where
  toMacroTrans := M.toMacroTrans
  equiv_on_base e₀ := by
    rw [M.id_on_base e₀]
    exact obsEquiv_refl L₀ e₀

/-- Every weak single-hole macro elimination is a multi-hole macro elimination. -/
def WeakMacroEliminable.toMultiHole {L₀ L₁ : ProgLang} {E : LangExt L₀ L₁}
    (M : WeakMacroEliminable E) : MultiHoleMacroEliminable E where
  trans := M.trans
  halts_iff := M.halts_iff
  equiv_on_base := M.equiv_on_base
  hom_multi C := ⟨L₀.plug (M.transCtx C), ⟨multiPlug_of_ctx L₀ (M.transCtx C)⟩, M.hom_plug C⟩

/-- Every strict macro elimination is a multi-hole macro elimination. -/
def MacroEliminable.toMultiHole {L₀ L₁ : ProgLang} {E : LangExt L₀ L₁}
    (M : MacroEliminable E) : MultiHoleMacroEliminable E :=
  M.toWeak.toMultiHole

/-- **Reflexivity of macro-expressibility (`macro_refl`):** every language is macro-expressible
in itself via the identity translation. -/
def macro_refl (L : ProgLang) : MacroEliminable (langExt_refl L) where
  trans := id
  transCtx := id
  hom_plug _ _ := rfl
  halts_iff _ := Iff.rfl
  id_on_base _ := rfl

/-- **Transitivity of macro-expressibility (`macro_trans`):** if `L₂` is macro-expressible in
`L₁` and `L₁` is macro-expressible in `L₀`, then `L₂` is macro-expressible in `L₀`. -/
def macro_trans {L₀ L₁ L₂ : ProgLang}
    {E₀₁ : LangExt L₀ L₁} {E₁₂ : LangExt L₁ L₂}
    (M₀₁ : MacroEliminable E₀₁) (M₁₂ : MacroEliminable E₁₂) :
    MacroEliminable (langExt_trans E₀₁ E₁₂) where
  toMacroTrans := macroTrans_comp M₀₁.toMacroTrans M₁₂.toMacroTrans
  id_on_base e₀ := by
    change M₀₁.trans (M₁₂.trans (E₁₂.embed (E₀₁.embed e₀))) = e₀
    rw [M₁₂.id_on_base, M₀₁.id_on_base]

/-! ### Flagship Theorem 1: Felleisen's Non-Conservativity Barrier (Theorem 3.14) -/

/-- **Felleisen (1991), Theorem 3.14 (Positive Form — Conservativity of Macro Extensions):**
Every multi-hole macro-eliminable extension `E : LangExt L₀ L₁` preserves all `L₀`-observational
equivalences (`ConservativeExt E`). -/
theorem felleisen91_macro_implies_conservative {L₀ L₁ : ProgLang} {E : LangExt L₀ L₁}
    (M : MultiHoleMacroEliminable E) : ConservativeExt E := by
  intro e₁ e₂ heq C₁
  obtain ⟨F, ⟨hmp⟩, hF⟩ := M.hom_multi C₁
  have h1 : L₁.Halts (L₁.plug C₁ (E.embed e₁)) ↔ L₀.Halts (F (M.trans (E.embed e₁))) := by
    rw [← hF]
    exact M.halts_iff _
  have h2 : L₀.Halts (F (M.trans (E.embed e₁))) ↔ L₀.Halts (F e₁) :=
    obsEquiv_multiPlug (M.equiv_on_base e₁) hmp
  have h3 : L₀.Halts (F e₁) ↔ L₀.Halts (F e₂) :=
    obsEquiv_multiPlug heq hmp
  have h4 : L₀.Halts (F e₂) ↔ L₀.Halts (F (M.trans (E.embed e₂))) :=
    obsEquiv_multiPlug (obsEquiv_symm (M.equiv_on_base e₂)) hmp
  have h5 : L₀.Halts (F (M.trans (E.embed e₂))) ↔ L₁.Halts (L₁.plug C₁ (E.embed e₂)) := by
    rw [← hF]
    exact (M.halts_iff _).symm
  exact (((h1.trans h2).trans h3).trans h4).trans h5

/-- **Flagship Theorem 1 (General Multi-Hole Form — Felleisen 1991, Theorem 3.14):**
If `L₀`-phrases `e₁, e₂` are observationally equivalent in `L₀` yet distinguished by some
`L₁`-context `C₁`, then `L₁` is NOT macro-eliminable in `L₀` — even allowing arbitrary erasing
or duplicating multi-hole local macro translations that preserve `L₀` up to observational
equivalence. -/
theorem felleisen91_non_conservative_implies_not_multi_macro {L₀ L₁ : ProgLang}
    {E : LangExt L₀ L₁} {e₁ e₂ : L₀.Phrase}
    (heq : ObsEquiv L₀ e₁ e₂)
    (C₁ : L₁.Ctx)
    (hsep : L₁.Halts (L₁.plug C₁ (E.embed e₁)) ∧ ¬ L₁.Halts (L₁.plug C₁ (E.embed e₂))) :
    ¬ Nonempty (MultiHoleMacroEliminable E) := by
  rintro ⟨M⟩
  have hcons := felleisen91_macro_implies_conservative M e₁ e₂ heq C₁
  exact hsep.2 (hcons.mp hsep.1)

/-- Symmetric multi-hole non-conservativity criterion (`¬ Halts` on `e₁`, `Halts` on `e₂`). -/
theorem felleisen91_non_conservative_implies_not_multi_macro_symm {L₀ L₁ : ProgLang}
    {E : LangExt L₀ L₁} {e₁ e₂ : L₀.Phrase}
    (heq : ObsEquiv L₀ e₁ e₂)
    (C₁ : L₁.Ctx)
    (hsep : ¬ L₁.Halts (L₁.plug C₁ (E.embed e₁)) ∧ L₁.Halts (L₁.plug C₁ (E.embed e₂))) :
    ¬ Nonempty (MultiHoleMacroEliminable E) :=
  felleisen91_non_conservative_implies_not_multi_macro (obsEquiv_symm heq) C₁ ⟨hsep.2, hsep.1⟩

/-- **Flagship Theorem 1 (Felleisen 1991, Theorem 3.14 — Non-Conservativity Barrier):**
If `e₁, e₂` are observationally equivalent in `L₀` yet separated by an `L₁`-context `C₁`
(`Halts (plug C₁ (embed e₁)) ∧ ¬ Halts (plug C₁ (embed e₂))`), then `L₁` is NOT
macro-expressible in `L₀` (`¬ Nonempty (MacroEliminable E)` and
`¬ Nonempty (WeakMacroEliminable E)`). -/
theorem felleisen91_non_conservative_implies_not_macro {L₀ L₁ : ProgLang}
    {E : LangExt L₀ L₁} {e₁ e₂ : L₀.Phrase}
    (heq : ObsEquiv L₀ e₁ e₂)
    (C₁ : L₁.Ctx)
    (hsep : L₁.Halts (L₁.plug C₁ (E.embed e₁)) ∧ ¬ L₁.Halts (L₁.plug C₁ (E.embed e₂))) :
    ¬ Nonempty (MacroEliminable E) ∧ ¬ Nonempty (WeakMacroEliminable E) := by
  have hmulti := felleisen91_non_conservative_implies_not_multi_macro heq C₁ hsep
  exact ⟨fun ⟨M⟩ => hmulti ⟨M.toMultiHole⟩, fun ⟨M⟩ => hmulti ⟨M.toMultiHole⟩⟩

/-! ## Section 3: Pure Call-by-Value Base Language `L_v` -/

/-- Expressions of the pure call-by-value base language `L_v` (untyped `λ_v` with de Bruijn
indices, unit, Booleans, natural numbers, successor, natural equality, and conditional). -/
inductive LvExpr : Type where
  -- De Bruijn variable index `0, 1, 2, ...`.
  | var : Nat → LvExpr
  -- Unit value `()`.
  | unit : LvExpr
  -- Boolean literal (`true` / `false`).
  | bool : Bool → LvExpr
  -- Natural-number literal.
  | nat : Nat → LvExpr
  -- Call-by-value `λ`-abstraction binding de Bruijn index `0`.
  | lam : LvExpr → LvExpr
  -- Function application `e₁ e₂` (evaluated left-to-right).
  | app : LvExpr → LvExpr → LvExpr
  -- Natural-number successor `succ e`.
  | succ : LvExpr → LvExpr
  -- Natural-number equality test `eqNat e₁ e₂` (evaluated left-to-right).
  | eqNat : LvExpr → LvExpr → LvExpr
  -- Conditional expression `if e₁ then e₂ else e₃`.
  | ite : LvExpr → LvExpr → LvExpr → LvExpr
  deriving DecidableEq, Repr

/-- Value predicate for `L_v`: units, Booleans, naturals, and `λ`-abstractions are values. -/
def IsLvVal : LvExpr → Prop
  | .unit => True
  | .bool _ => True
  | .nat _ => True
  | .lam _ => True
  | _ => False

/-- Decidable Boolean value check for `L_v`. -/
def isLvVal : LvExpr → Bool
  | .unit => true
  | .bool _ => true
  | .nat _ => true
  | .lam _ => true
  | _ => false

/-- Equivalence between `isLvVal e = true` and `IsLvVal e`. -/
theorem isLvVal_iff (e : LvExpr) : isLvVal e = true ↔ IsLvVal e := by
  cases e <;> simp [isLvVal, IsLvVal]

/-- Lift a variable renaming under one `λ`-binder. -/
def upRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => r n + 1

/-- Parallel variable renaming on `L_v` expressions. -/
def LvExpr.ren (r : Nat → Nat) : LvExpr → LvExpr
  | .var i => .var (r i)
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (body.ren (upRen r))
  | .app e₁ e₂ => .app (e₁.ren r) (e₂.ren r)
  | .succ e => .succ (e.ren r)
  | .eqNat e₁ e₂ => .eqNat (e₁.ren r) (e₂.ren r)
  | .ite c t f => .ite (c.ren r) (t.ren r) (f.ren r)

/-- Shift all free de Bruijn indices by `k` (lifting across `k` binders). -/
def LvExpr.shift (k : Nat) (e : LvExpr) : LvExpr :=
  e.ren (fun i => i + k)

/-- Lift a parallel `L_v` substitution under one `λ`-binder. -/
def upLvSubst (σ : Nat → LvExpr) : Nat → LvExpr
  | 0 => .var 0
  | n + 1 => (σ n).shift 1

/-- Parallel capture-avoiding substitution on `L_v` expressions. -/
def LvExpr.subst (σ : Nat → LvExpr) : LvExpr → LvExpr
  | .var i => σ i
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (body.subst (upLvSubst σ))
  | .app e₁ e₂ => .app (e₁.subst σ) (e₂.subst σ)
  | .succ e => .succ (e.subst σ)
  | .eqNat e₁ e₂ => .eqNat (e₁.subst σ) (e₂.subst σ)
  | .ite c t f => .ite (c.subst σ) (t.subst σ) (f.subst σ)

/-- Single-variable substitution replacing de Bruijn index `0` with `v` and decrementing all
higher indices by `1`. -/
def subst0Env (v : LvExpr) : Nat → LvExpr
  | 0 => v
  | n + 1 => .var n

/-- Substitute `v` for de Bruijn index `0` in `e`. -/
def LvExpr.subst0 (e : LvExpr) (v : LvExpr) : LvExpr :=
  e.subst (subst0Env v)

/-- `upRen id = id`. -/
theorem upRen_id : upRen id = id := by
  funext n
  cases n <;> rfl

/-- Renaming by the identity function is the identity on `LvExpr`. -/
theorem LvExpr.ren_id (e : LvExpr) : e.ren id = e := by
  induction e with
  | var _ | unit | bool _ | nat _ => rfl
  | lam b ih => simp [LvExpr.ren, upRen_id, ih]
  | app a b iha ihb => simp [LvExpr.ren, iha, ihb]
  | succ a ih => simp [LvExpr.ren, ih]
  | eqNat a b iha ihb => simp [LvExpr.ren, iha, ihb]
  | ite c t f ihc iht ihf => simp [LvExpr.ren, ihc, iht, ihf]

/-- `upRen` preserves function composition. -/
theorem upRen_comp (r₁ r₂ : Nat → Nat) :
    upRen (fun i => r₂ (r₁ i)) = fun i => upRen r₂ (upRen r₁ i) := by
  funext n
  cases n <;> rfl

/-- Composition of parallel renamings on `LvExpr`. -/
theorem LvExpr.ren_comp (r₁ r₂ : Nat → Nat) (e : LvExpr) :
    (e.ren r₁).ren r₂ = e.ren (fun i => r₂ (r₁ i)) := by
  induction e generalizing r₁ r₂ with
  | var _ | unit | bool _ | nat _ => rfl
  | lam b ih => simp [LvExpr.ren, ih, upRen_comp]
  | app a b iha ihb => simp [LvExpr.ren, iha, ihb]
  | succ a ih => simp [LvExpr.ren, ih]
  | eqNat a b iha ihb => simp [LvExpr.ren, iha, ihb]
  | ite c t f ihc iht ihf => simp [LvExpr.ren, ihc, iht, ihf]

/-- Shifting by `0` is the identity. -/
theorem LvExpr.shift_zero (e : LvExpr) : e.shift 0 = e := by
  have h : (fun i : Nat => i + 0) = id := by
    funext i
    exact Nat.add_zero i
  simp only [LvExpr.shift, h]
  exact e.ren_id

/-- Composing two shifts adds their offsets. -/
theorem LvExpr.shift_add (k₁ k₂ : Nat) (e : LvExpr) :
    (e.shift k₁).shift k₂ = e.shift (k₁ + k₂) := by
  simp only [LvExpr.shift, LvExpr.ren_comp]
  congr 1
  funext i
  omega

/-- Lifting the variable substitution `LvExpr.var` yields `LvExpr.var`. -/
theorem upLvSubst_var : upLvSubst LvExpr.var = LvExpr.var := by
  funext n
  cases n <;> rfl

/-- Substituting `LvExpr.var` is the identity on `LvExpr`. -/
theorem LvExpr.subst_var (e : LvExpr) : e.subst LvExpr.var = e := by
  induction e with
  | var _ | unit | bool _ | nat _ => rfl
  | lam b ih => simp [LvExpr.subst, upLvSubst_var, ih]
  | app a b iha ihb => simp [LvExpr.subst, iha, ihb]
  | succ a ih => simp [LvExpr.subst, ih]
  | eqNat a b iha ihb => simp [LvExpr.subst, iha, ihb]
  | ite c t f ihc iht ihf => simp [LvExpr.subst, ihc, iht, ihf]

/-- Pointwise agreement of renamings implies identical renamed expressions. -/
theorem LvExpr.ren_ext {r₁ r₂ : Nat → Nat} (h : ∀ i, r₁ i = r₂ i) (e : LvExpr) :
    e.ren r₁ = e.ren r₂ := by
  have hr : r₁ = r₂ := funext h
  rw [hr]

/-- Pointwise agreement of substitutions implies identical substituted expressions. -/
theorem LvExpr.subst_ext {σ₁ σ₂ : Nat → LvExpr} (h : ∀ i, σ₁ i = σ₂ i) (e : LvExpr) :
    e.subst σ₁ = e.subst σ₂ := by
  have hσ : σ₁ = σ₂ := funext h
  rw [hσ]

/-- Commutation of `upLvSubst` with `upRen` on the right. -/
private theorem upLvSubst_comp_upRen (σ : Nat → LvExpr) (r : Nat → Nat) :
    upLvSubst (fun i => σ (r i)) = fun i => upLvSubst σ (upRen r i) := by
  funext n
  cases n <;> rfl

/-- Substitution after renaming fuses into a single substitution. -/
theorem LvExpr.subst_ren (σ : Nat → LvExpr) (r : Nat → Nat) (e : LvExpr) :
    (e.ren r).subst σ = e.subst (fun i => σ (r i)) := by
  induction e generalizing σ r with
  | var _ | unit | bool _ | nat _ => rfl
  | lam b ih => simp [LvExpr.ren, LvExpr.subst, ih, upLvSubst_comp_upRen]
  | app a b iha ihb => simp [LvExpr.ren, LvExpr.subst, iha, ihb]
  | succ a ih => simp [LvExpr.ren, LvExpr.subst, ih]
  | eqNat a b iha ihb => simp [LvExpr.ren, LvExpr.subst, iha, ihb]
  | ite c t f ihc iht ihf => simp [LvExpr.ren, LvExpr.subst, ihc, iht, ihf]

/-- Commutation of `upRen` with `upLvSubst` on the left. -/
private theorem upRen_comp_upLvSubst (r : Nat → Nat) (σ : Nat → LvExpr) :
    upLvSubst (fun i => (σ i).ren r) = fun i => (upLvSubst σ i).ren (upRen r) := by
  funext n
  cases n with
  | zero => rfl
  | succ k =>
      simp only [upLvSubst, LvExpr.shift, LvExpr.ren_comp]
      rfl

/-- Renaming after substitution distributes into the substitution environment. -/
theorem LvExpr.ren_subst (r : Nat → Nat) (σ : Nat → LvExpr) (e : LvExpr) :
    (e.subst σ).ren r = e.subst (fun i => (σ i).ren r) := by
  induction e generalizing r σ with
  | var _ | unit | bool _ | nat _ => rfl
  | lam b ih => simp [LvExpr.ren, LvExpr.subst, ih, upRen_comp_upLvSubst]
  | app a b iha ihb => simp [LvExpr.ren, LvExpr.subst, iha, ihb]
  | succ a ih => simp [LvExpr.ren, LvExpr.subst, ih]
  | eqNat a b iha ihb => simp [LvExpr.ren, LvExpr.subst, iha, ihb]
  | ite c t f ihc iht ihf => simp [LvExpr.ren, LvExpr.subst, ihc, iht, ihf]

/-- Commutation of `upLvSubst` with substitution composition. -/
private theorem upLvSubst_comp (σ₁ σ₂ : Nat → LvExpr) :
    upLvSubst (fun i => (σ₁ i).subst σ₂) = fun i => (upLvSubst σ₁ i).subst (upLvSubst σ₂) := by
  funext n
  cases n with
  | zero => rfl
  | succ k =>
      simp only [upLvSubst, LvExpr.shift, LvExpr.subst_ren, LvExpr.ren_subst]

/-- Composition of parallel substitutions on `LvExpr`. -/
theorem LvExpr.subst_comp (σ₁ σ₂ : Nat → LvExpr) (e : LvExpr) :
    (e.subst σ₁).subst σ₂ = e.subst (fun i => (σ₁ i).subst σ₂) := by
  induction e generalizing σ₁ σ₂ with
  | var _ | unit | bool _ | nat _ => rfl
  | lam b ih => simp [LvExpr.subst, ih, upLvSubst_comp]
  | app a b iha ihb => simp [LvExpr.subst, iha, ihb]
  | succ a ih => simp [LvExpr.subst, ih]
  | eqNat a b iha ihb => simp [LvExpr.subst, iha, ihb]
  | ite c t f ihc iht ihf => simp [LvExpr.subst, ihc, iht, ihf]

/-- Substituting index `0` into a 1-shifted expression cancels the shift. -/
theorem LvExpr.subst0_shift1 (v e : LvExpr) : (e.shift 1).subst0 v = e := by
  simp only [LvExpr.subst0, LvExpr.shift, LvExpr.subst_ren]
  have h : (fun i => subst0Env v (i + 1)) = LvExpr.var := by
    funext i
    rfl
  rw [h, LvExpr.subst_var]

/-- Shifting commutes with `subst` when the environment is lifted across `k` binders. -/
theorem LvExpr.shift_subst (k : Nat) (σ : Nat → LvExpr) (e : LvExpr) :
    (e.subst σ).shift k = e.subst (fun i => (σ i).shift k) :=
  e.ren_subst (fun i => i + k) σ

/-- Iterated lifting of a substitution environment across `k` binders. -/
def upLvSubstN : Nat → (Nat → LvExpr) → (Nat → LvExpr)
  | 0, σ => σ
  | k + 1, σ => upLvSubst (upLvSubstN k σ)

/-- Substituting under `k` binders into a `k`-shifted expression commutes with `shift k`. -/
theorem LvExpr.subst_shiftN (k : Nat) (σ : Nat → LvExpr) (e : LvExpr) :
    (e.shift k).subst (upLvSubstN k σ) = (e.subst σ).shift k := by
  induction k generalizing σ with
  | zero => simp [upLvSubstN, LvExpr.shift_zero]
  | succ k ih =>
      have hsplit : e.shift (k + 1) = (e.shift k).shift 1 := (e.shift_add k 1).symm
      rw [hsplit, upLvSubstN, LvExpr.shift, LvExpr.subst_ren]
      have hstep : (fun i => upLvSubst (upLvSubstN k σ) (i + 1)) =
          fun i => (upLvSubstN k σ i).shift 1 := by
        funext i
        rfl
      rw [hstep, ← LvExpr.shift_subst 1 (upLvSubstN k σ) (e.shift k), ih σ, LvExpr.shift_add]

/-- Renaming preserves the `L_v` value predicate. -/
theorem isLvVal_ren (r : Nat → Nat) (e : LvExpr) : IsLvVal (e.ren r) ↔ IsLvVal e := by
  cases e <;> simp [LvExpr.ren, IsLvVal]

/-- Substitution preserves the `L_v` value predicate on non-variables (`IsLvVal e → IsLvVal (e.subst σ)`). -/
theorem isLvVal_subst {e : LvExpr} (hv : IsLvVal e) (σ : Nat → LvExpr) :
    IsLvVal (e.subst σ) := by
  cases e <;> simp [IsLvVal, LvExpr.subst] at hv ⊢

/-- Canonical divergent term `Ω := (λx. x x) (λx. x x)` in pure `L_v`. -/
def lvOmega : LvExpr :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

/-- Sequencing combinator `e₁ ; e₂ := (λ_. shift 1 e₂) e₁` in pure `L_v`. -/
def lvSeq (e₁ e₂ : LvExpr) : LvExpr :=
  .app (.lam (e₂.shift 1)) e₁

/-- Let-binding combinator `let x = e₁ in e₂ := (λx. e₂) e₁` in pure `L_v`. -/
def lvLet (e₁ e₂ : LvExpr) : LvExpr :=
  .app (.lam e₂) e₁

/-- `lvOmega` is closed: any substitution leaves `lvOmega` unchanged. -/
theorem lvOmega_subst (σ : Nat → LvExpr) : lvOmega.subst σ = lvOmega := rfl

/-- `lvOmega` is invariant under renaming. -/
theorem lvOmega_ren (r : Nat → Nat) : lvOmega.ren r = lvOmega := rfl

/-- Single-hole syntactic contexts for `L_v`. -/
inductive LvCtx : Type where
  -- Empty hole context `[·]`.
  | hole : LvCtx
  -- Context under a `λ`-abstraction `λ. C`.
  | lam : LvCtx → LvCtx
  -- Left function position of application `C e₂`.
  | appL : LvCtx → LvExpr → LvCtx
  -- Right argument position of application `e₁ C`.
  | appR : LvExpr → LvCtx → LvCtx
  -- Context inside successor `succ C`.
  | succ : LvCtx → LvCtx
  -- Left operand of natural equality `eqNat C e₂`.
  | eqNatL : LvCtx → LvExpr → LvCtx
  -- Right operand of natural equality `eqNat e₁ C`.
  | eqNatR : LvExpr → LvCtx → LvCtx
  -- Guard position of conditional `if C then t else f`.
  | iteC : LvCtx → LvExpr → LvExpr → LvCtx
  -- Then-branch of conditional `if c then C else f`.
  | iteT : LvExpr → LvCtx → LvExpr → LvCtx
  -- Else-branch of conditional `if c then t else C`.
  | iteF : LvExpr → LvExpr → LvCtx → LvCtx

/-- Plug an `L_v` expression into a single-hole `L_v` context. -/
def LvCtx.plug : LvCtx → LvExpr → LvExpr
  | .hole, e => e
  | .lam C, e => .lam (C.plug e)
  | .appL C e₂, e => .app (C.plug e) e₂
  | .appR e₁ C, e => .app e₁ (C.plug e)
  | .succ C, e => .succ (C.plug e)
  | .eqNatL C e₂, e => .eqNat (C.plug e) e₂
  | .eqNatR e₁ C, e => .eqNat e₁ (C.plug e)
  | .iteC C t f, e => .ite (C.plug e) t f
  | .iteT c C f, e => .ite c (C.plug e) f
  | .iteF c t C, e => .ite c t (C.plug e)

/-- Compose two single-hole `L_v` contexts (`C₁[C₂[·]]`). -/
def LvCtx.comp : LvCtx → LvCtx → LvCtx
  | .hole, C₂ => C₂
  | .lam C₁, C₂ => .lam (C₁.comp C₂)
  | .appL C₁ e₂, C₂ => .appL (C₁.comp C₂) e₂
  | .appR e₁ C₁, C₂ => .appR e₁ (C₁.comp C₂)
  | .succ C₁, C₂ => .succ (C₁.comp C₂)
  | .eqNatL C₁ e₂, C₂ => .eqNatL (C₁.comp C₂) e₂
  | .eqNatR e₁ C₁, C₂ => .eqNatR e₁ (C₁.comp C₂)
  | .iteC C₁ t f, C₂ => .iteC (C₁.comp C₂) t f
  | .iteT c C₁ f, C₂ => .iteT c (C₁.comp C₂) f
  | .iteF c t C₁, C₂ => .iteF c t (C₁.comp C₂)

/-- Plugging into a composed `L_v` context equals nested plugging. -/
theorem LvCtx.plug_comp (C₁ C₂ : LvCtx) (e : LvExpr) :
    (C₁.comp C₂).plug e = C₁.plug (C₂.plug e) := by
  induction C₁ with
  | hole => rfl
  | lam _ ih => simp [LvCtx.comp, LvCtx.plug, ih]
  | appL _ _ ih => simp [LvCtx.comp, LvCtx.plug, ih]
  | appR _ _ ih => simp [LvCtx.comp, LvCtx.plug, ih]
  | succ _ ih => simp [LvCtx.comp, LvCtx.plug, ih]
  | eqNatL _ _ ih => simp [LvCtx.comp, LvCtx.plug, ih]
  | eqNatR _ _ ih => simp [LvCtx.comp, LvCtx.plug, ih]
  | iteC _ _ _ ih => simp [LvCtx.comp, LvCtx.plug, ih]
  | iteT _ _ _ ih => simp [LvCtx.comp, LvCtx.plug, ih]
  | iteF _ _ _ ih => simp [LvCtx.comp, LvCtx.plug, ih]

/-- Left-to-right call-by-value small-step operational semantics for pure `L_v`. -/
inductive LvStep : LvExpr → LvExpr → Prop where
  -- Reduce the function position of an application.
  | appL {e₁ e₁' e₂ : LvExpr} : LvStep e₁ e₁' → LvStep (.app e₁ e₂) (.app e₁' e₂)
  -- Reduce the argument position once the function is a value.
  | appR {v₁ e₂ e₂' : LvExpr} : IsLvVal v₁ → LvStep e₂ e₂' → LvStep (.app v₁ e₂) (.app v₁ e₂')
  -- Call-by-value `β_v`-reduction `(λ. body) v ↦ body[0 := v]`.
  | beta {body v : LvExpr} : IsLvVal v → LvStep (.app (.lam body) v) (body.subst0 v)
  -- Reduce inside `succ`.
  | succArg {e e' : LvExpr} : LvStep e e' → LvStep (.succ e) (.succ e')
  -- Evaluate `succ (nat n) ↦ nat (n + 1)`.
  | succNat {n : Nat} : LvStep (.succ (.nat n)) (.nat (n + 1))
  -- Reduce the left operand of `eqNat`.
  | eqNatL {e₁ e₁' e₂ : LvExpr} : LvStep e₁ e₁' → LvStep (.eqNat e₁ e₂) (.eqNat e₁' e₂)
  -- Reduce the right operand of `eqNat` once the left operand is a value.
  | eqNatR {v₁ e₂ e₂' : LvExpr} : IsLvVal v₁ → LvStep e₂ e₂' → LvStep (.eqNat v₁ e₂) (.eqNat v₁ e₂')
  -- Evaluate `eqNat (nat n) (nat m) ↦ bool (n == m)`.
  | eqNatVal {n m : Nat} : LvStep (.eqNat (.nat n) (.nat m)) (.bool (n == m))
  -- Reduce the guard of a conditional.
  | iteCond {c c' t f : LvExpr} : LvStep c c' → LvStep (.ite c t f) (.ite c' t f)
  -- Branch on `true`.
  | iteTrue {t f : LvExpr} : LvStep (.ite (.bool true) t f) t
  -- Branch on `false`.
  | iteFalse {t f : LvExpr} : LvStep (.ite (.bool false) t f) f

/-- Reflexive-transitive closure of `LvStep`. -/
inductive LvStepStar : LvExpr → LvExpr → Prop where
  -- Zero steps.
  | refl (e : LvExpr) : LvStepStar e e
  -- One step followed by zero or more steps.
  | step {e₁ e₂ e₃ : LvExpr} : LvStep e₁ e₂ → LvStepStar e₂ e₃ → LvStepStar e₁ e₃

/-- Exact `k`-step reduction relation for `L_v`. -/
inductive LvStepsN : Nat → LvExpr → LvExpr → Prop where
  -- Zero steps.
  | zero (e : LvExpr) : LvStepsN 0 e e
  -- One step followed by `k` steps.
  | succ {k : Nat} {e₁ e₂ e₃ : LvExpr} : LvStep e₁ e₂ → LvStepsN k e₂ e₃ → LvStepsN (k + 1) e₁ e₃

/-- Transitivity of `LvStepStar`. -/
theorem LvStepStar.trans {e₁ e₂ e₃ : LvExpr}
    (h₁ : LvStepStar e₁ e₂) (h₂ : LvStepStar e₂ e₃) : LvStepStar e₁ e₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Single step embedded into `LvStepStar`. -/
theorem LvStepStar.single {e₁ e₂ : LvExpr} (h : LvStep e₁ e₂) : LvStepStar e₁ e₂ :=
  .step h (.refl _)

/-- Equivalence between `LvStepStar` and existential `LvStepsN`. -/
theorem lvStepStar_iff_exists_stepsN {e₁ e₂ : LvExpr} :
    LvStepStar e₁ e₂ ↔ ∃ k : Nat, LvStepsN k e₁ e₂ := by
  constructor
  · intro h
    induction h with
    | refl e => exact ⟨0, .zero e⟩
    | step hs _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, .succ hs hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | zero e => exact .refl e
    | succ hs _ ih => exact .step hs ih

/-- Addition of step counts for `LvStepsN`. -/
theorem LvStepsN.trans {k₁ k₂ : Nat} {e₁ e₂ e₃ : LvExpr}
    (h₁ : LvStepsN k₁ e₁ e₂) (h₂ : LvStepsN k₂ e₂ e₃) : LvStepsN (k₁ + k₂) e₁ e₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | succ hs _ ih =>
      rw [Nat.succ_add]
      exact .succ hs (ih h₂)

/-- Values in `L_v` cannot take any reduction step. -/
theorem lvVal_no_step {v e' : LvExpr} (hv : IsLvVal v) (hs : LvStep v e') : False := by
  cases hs <;> simp [IsLvVal] at hv

/-- Small-step evaluation of `L_v` is strictly deterministic. -/
theorem lvStep_det {e e₁ e₂ : LvExpr} (h₁ : LvStep e e₁) (h₂ : LvStep e e₂) : e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | appL hs ih =>
      cases h₂ with
      | appL hs' => rw [ih hs']
      | appR hv _ => exact False.elim (lvVal_no_step hv hs)
      | beta _ => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs)
  | appR hv hs ih =>
      cases h₂ with
      | appL hs' => exact False.elim (lvVal_no_step hv hs')
      | appR _ hs' => rw [ih hs']
      | beta hv₂ => exact False.elim (lvVal_no_step hv₂ hs)
  | beta hv =>
      cases h₂ with
      | appL hs' => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs')
      | appR _ hs' => exact False.elim (lvVal_no_step hv hs')
      | beta _ => rfl
  | succArg hs ih =>
      cases h₂ with
      | succArg hs' => rw [ih hs']
      | succNat => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs)
  | succNat =>
      cases h₂ with
      | succArg hs' => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs')
      | succNat => rfl
  | eqNatL hs ih =>
      cases h₂ with
      | eqNatL hs' => rw [ih hs']
      | eqNatR hv _ => exact False.elim (lvVal_no_step hv hs)
      | eqNatVal => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs)
  | eqNatR hv hs ih =>
      cases h₂ with
      | eqNatL hs' => exact False.elim (lvVal_no_step hv hs')
      | eqNatR _ hs' => rw [ih hs']
      | eqNatVal => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs)
  | eqNatVal =>
      cases h₂ with
      | eqNatL hs' => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs')
      | eqNatR _ hs' => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs')
      | eqNatVal => rfl
  | iteCond hs ih =>
      cases h₂ with
      | iteCond hs' => rw [ih hs']
      | iteTrue => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs)
      | iteFalse => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs)
  | iteTrue =>
      cases h₂ with
      | iteCond hs' => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs')
      | iteTrue => rfl
  | iteFalse =>
      cases h₂ with
      | iteCond hs' => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs')
      | iteFalse => rfl

/-- Multi-step evaluation to values in `L_v` is unique (both value and step count). -/
theorem lvStepsN_val_unique {k₁ k₂ : Nat} {e v₁ v₂ : LvExpr}
    (h₁ : LvStepsN k₁ e v₁) (hv₁ : IsLvVal v₁)
    (h₂ : LvStepsN k₂ e v₂) (hv₂ : IsLvVal v₂) : k₁ = k₂ ∧ v₁ = v₂ := by
  induction h₁ generalizing k₂ with
  | zero e =>
      cases h₂ with
      | zero _ => exact ⟨rfl, rfl⟩
      | succ hs _ => exact False.elim (lvVal_no_step hv₁ hs)
  | succ hs _ ih =>
      cases h₂ with
      | zero _ => exact False.elim (lvVal_no_step hv₂ hs)
      | succ hs' h₂' =>
          have heq := lvStep_det hs hs'
          subst heq
          obtain ⟨hk, hv⟩ := ih hv₁ h₂'
          exact ⟨congrArg Nat.succ hk, hv⟩

/-- Multi-step evaluation to a value in `L_v` is deterministic. -/
theorem lvStepStar_val_det {e v₁ v₂ : LvExpr}
    (h₁ : LvStepStar e v₁) (hv₁ : IsLvVal v₁)
    (h₂ : LvStepStar e v₂) (hv₂ : IsLvVal v₂) : v₁ = v₂ := by
  obtain ⟨k₁, hk₁⟩ := lvStepStar_iff_exists_stepsN.mp h₁
  obtain ⟨k₂, hk₂⟩ := lvStepStar_iff_exists_stepsN.mp h₂
  exact (lvStepsN_val_unique hk₁ hv₁ hk₂ hv₂).2

/-- Termination predicate for `L_v`: `e` reduces in finitely many steps to an `L_v` value. -/
def LvHalts (e : LvExpr) : Prop :=
  ∃ v : LvExpr, LvStepStar e v ∧ IsLvVal v

/-- If `e₁` steps to `e₂`, then `LvHalts e₁ ↔ LvHalts e₂`. -/
theorem lvHalts_of_step {e₁ e₂ : LvExpr} (hs : LvStep e₁ e₂) :
    LvHalts e₁ ↔ LvHalts e₂ := by
  constructor
  · rintro ⟨v, hstar, hv⟩
    cases hstar with
    | refl _ => exact False.elim (lvVal_no_step hv hs)
    | step hs' hrest =>
        have heq := lvStep_det hs hs'
        subst heq
        exact ⟨v, hrest, hv⟩
  · rintro ⟨v, hstar, hv⟩
    exact ⟨v, .step hs hstar, hv⟩

/-- If `e₁ ↦* e₂`, then `LvHalts e₁ ↔ LvHalts e₂`. -/
theorem lvHalts_of_stepStar {e₁ e₂ : LvExpr} (h : LvStepStar e₁ e₂) :
    LvHalts e₁ ↔ LvHalts e₂ := by
  induction h with
  | refl _ => exact Iff.rfl
  | step hs _ ih => exact (lvHalts_of_step hs).trans ih

/-- `lvOmega` steps to itself in a single `β_v`-step. -/
theorem lvOmega_step_self : LvStep lvOmega lvOmega := by
  have h : LvStep lvOmega ((LvExpr.app (.var 0) (.var 0)).subst0 (.lam (.app (.var 0) (.var 0)))) :=
    LvStep.beta (by simp [IsLvVal])
  simpa [lvOmega, LvExpr.subst0, LvExpr.subst, subst0Env] using h

/-- `lvOmega` diverges: it never reaches a value in `L_v`. -/
theorem lvOmega_not_halts : ¬ LvHalts lvOmega := by
  rintro ⟨v, hstar, hv⟩
  obtain ⟨k, hk⟩ := lvStepStar_iff_exists_stepsN.mp hstar
  have hloop : ∀ n : Nat, LvStepsN n lvOmega v → False := by
    intro n
    induction n with
    | zero =>
        intro h0
        cases h0
        simp [lvOmega, IsLvVal] at hv
    | succ m ih =>
        intro hm
        cases hm with
        | succ hs hrest =>
            have heq := lvStep_det lvOmega_step_self hs
            rw [← heq] at hrest
            exact ih hrest
  exact hloop k hk

/-- Pure call-by-value `L_v` packaged as a Felleisen `ProgLang`. -/
def LvLang : ProgLang where
  Phrase := LvExpr
  Ctx := LvCtx
  plug := LvCtx.plug
  idCtx := .hole
  compCtx := LvCtx.comp
  plug_id _ := rfl
  plug_comp := LvCtx.plug_comp
  Halts := LvHalts

/-- Executable one-step CBV evaluator for `L_v` (for kernel-verified `rfl`/`decide` witnesses). -/
def lvStep? : LvExpr → Option LvExpr
  | .app (.lam body) v =>
      if isLvVal v then some (body.subst0 v)
      else (lvStep? v).map (.app (.lam body))
  | .app e₁ e₂ =>
      if isLvVal e₁ then (lvStep? e₂).map (.app e₁)
      else (lvStep? e₁).map (fun e₁' => .app e₁' e₂)
  | .succ (.nat n) => some (.nat (n + 1))
  | .succ e => (lvStep? e).map .succ
  | .eqNat (.nat n) (.nat m) => some (.bool (n == m))
  | .eqNat e₁ e₂ =>
      if isLvVal e₁ then (lvStep? e₂).map (.eqNat e₁)
      else (lvStep? e₁).map (fun e₁' => .eqNat e₁' e₂)
  | .ite (.bool true) t _ => some t
  | .ite (.bool false) _ f => some f
  | .ite c t f => (lvStep? c).map (fun c' => .ite c' t f)
  | _ => none

/-- Soundness of the executable stepper `lvStep?`. -/
theorem lvStep?_sound {e e' : LvExpr} (h : lvStep? e = some e') : LvStep e e' := by
  induction e generalizing e' with
  | var _ | unit | bool _ | nat _ | lam _ => simp [lvStep?] at h
  | app a b iha ihb =>
      cases a with
      | lam body =>
          simp only [lvStep?] at h
          split at h
          · rename_i hvb
            injection h with heq
            rw [← heq]
            exact .beta ((isLvVal_iff b).mp hvb)
          · cases hb : lvStep? b with
            | none => simp [hb] at h
            | some b' =>
                simp [hb] at h
                rw [← h]
                exact .appR (by simp [IsLvVal]) (ihb hb)
      | var _ | unit | bool _ | nat _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ =>
          simp only [lvStep?] at h
          split at h
          · rename_i hva
            cases hb : lvStep? b with
            | none => simp [hb] at h
            | some b' =>
                simp [hb] at h
                rw [← h]
                exact .appR ((isLvVal_iff _).mp hva) (ihb hb)
          · rw [Option.map_eq_some_iff] at h
            obtain ⟨a', ha', rfl⟩ := h
            exact .appL (iha ha')
  | succ a iha =>
      cases a with
      | nat n =>
          simp only [lvStep?] at h
          injection h with heq
          rw [← heq]
          exact .succNat
      | var _ | unit | bool _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ =>
          simp only [lvStep?] at h
          rw [Option.map_eq_some_iff] at h
          obtain ⟨a', ha', rfl⟩ := h
          exact .succArg (iha ha')
  | eqNat a b iha ihb =>
      cases a with
      | nat n =>
          cases b with
          | nat m =>
              simp only [lvStep?] at h
              injection h with heq
              rw [← heq]
              exact .eqNatVal
          | var _ | unit | bool _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ =>
              simp only [lvStep?, isLvVal, ↓reduceIte] at h
              rw [Option.map_eq_some_iff] at h
              obtain ⟨b', hb', rfl⟩ := h
              exact .eqNatR (by simp [IsLvVal]) (ihb hb')
      | var _ | unit | bool _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ =>
          simp only [lvStep?] at h
          split at h
          · rename_i hva
            rw [Option.map_eq_some_iff] at h
            obtain ⟨b', hb', rfl⟩ := h
            exact .eqNatR ((isLvVal_iff _).mp hva) (ihb hb')
          · rw [Option.map_eq_some_iff] at h
            obtain ⟨a', ha', rfl⟩ := h
            exact .eqNatL (iha ha')
  | ite c t f ihc _ _ =>
      cases c with
      | bool b =>
          cases b
          · simp only [lvStep?] at h
            injection h with heq
            rw [← heq]
            exact .iteFalse
          · simp only [lvStep?] at h
            injection h with heq
            rw [← heq]
            exact .iteTrue
      | var _ | unit | nat _ | lam _ | app _ _ | succ _ | eqNat _ _ | ite _ _ _ =>
          simp only [lvStep?] at h
          rw [Option.map_eq_some_iff] at h
          obtain ⟨c', hc', rfl⟩ := h
          exact .iteCond (ihc hc')

/-- Fuel-bounded executable evaluator for `L_v`: returns `some v` if `e` reduces to value `v`
within `fuel` steps, else `none`. -/
def lvEvalFuel : Nat → LvExpr → Option LvExpr
  | 0, e => if isLvVal e then some e else none
  | fuel + 1, e =>
      if isLvVal e then some e
      else match lvStep? e with
        | some e' => lvEvalFuel fuel e'
        | none => none

/-- Soundness of `lvEvalFuel`: returning `some v` implies `LvStepStar e v ∧ IsLvVal v`. -/
theorem lvEvalFuel_sound {fuel : Nat} {e v : LvExpr}
    (h : lvEvalFuel fuel e = some v) : LvStepStar e v ∧ IsLvVal v := by
  induction fuel generalizing e with
  | zero =>
      simp only [lvEvalFuel] at h
      split at h
      · rename_i hv
        injection h with heq
        rw [← heq]
        exact ⟨.refl e, (isLvVal_iff e).mp hv⟩
      · simp at h
  | succ k ih =>
      simp only [lvEvalFuel] at h
      split at h
      · rename_i hv
        injection h with heq
        rw [← heq]
        exact ⟨.refl e, (isLvVal_iff e).mp hv⟩
      · cases hs : lvStep? e with
        | none => simp [hs] at h
        | some e' =>
            simp [hs] at h
            obtain ⟨hstar, hv⟩ := ih h
            exact ⟨.step (lvStep?_sound hs) hstar, hv⟩

/-- Corollary: `lvEvalFuel fuel e = some v` certifies `LvHalts e`. -/
theorem lvHalts_of_evalFuel {fuel : Nat} {e v : LvExpr}
    (h : lvEvalFuel fuel e = some v) : LvHalts e :=
  ⟨v, lvEvalFuel_sound h⟩

/-! ## Section 4: Positive Macro-Expressibility (`L_sugar = L_v + let / and / or`) -/

/-- Expressions of the sugared extension `L_sugar`, extending `L_v` with `let`, short-circuiting
Boolean `and`, and short-circuiting Boolean `or`. -/
inductive SugarExpr : Type where
  -- De Bruijn variable index.
  | var : Nat → SugarExpr
  -- Unit value `()`.
  | unit : SugarExpr
  -- Boolean literal.
  | bool : Bool → SugarExpr
  -- Natural-number literal.
  | nat : Nat → SugarExpr
  -- `λ`-abstraction.
  | lam : SugarExpr → SugarExpr
  -- Application.
  | app : SugarExpr → SugarExpr → SugarExpr
  -- Natural successor.
  | succ : SugarExpr → SugarExpr
  -- Natural equality test.
  | eqNat : SugarExpr → SugarExpr → SugarExpr
  -- Conditional expression.
  | ite : SugarExpr → SugarExpr → SugarExpr → SugarExpr
  -- Syntactic sugar: `let x = e₁ in e₂` (binds de Bruijn index `0` in `e₂`).
  | slet : SugarExpr → SugarExpr → SugarExpr
  -- Syntactic sugar: short-circuiting conjunction `e₁ && e₂`.
  | sand : SugarExpr → SugarExpr → SugarExpr
  -- Syntactic sugar: short-circuiting disjunction `e₁ || e₂`.
  | sor : SugarExpr → SugarExpr → SugarExpr
  deriving DecidableEq, Repr

/-- Value predicate for `L_sugar`. -/
def IsSugarVal : SugarExpr → Prop
  | .unit => True
  | .bool _ => True
  | .nat _ => True
  | .lam _ => True
  | _ => False

/-- Parallel variable renaming on `L_sugar` expressions. -/
def SugarExpr.ren (r : Nat → Nat) : SugarExpr → SugarExpr
  | .var i => .var (r i)
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (body.ren (upRen r))
  | .app e₁ e₂ => .app (e₁.ren r) (e₂.ren r)
  | .succ e => .succ (e.ren r)
  | .eqNat e₁ e₂ => .eqNat (e₁.ren r) (e₂.ren r)
  | .ite c t f => .ite (c.ren r) (t.ren r) (f.ren r)
  | .slet e₁ e₂ => .slet (e₁.ren r) (e₂.ren (upRen r))
  | .sand e₁ e₂ => .sand (e₁.ren r) (e₂.ren r)
  | .sor e₁ e₂ => .sor (e₁.ren r) (e₂.ren r)

/-- Lift a parallel `L_sugar` substitution under one binder. -/
def upSugarSubst (σ : Nat → SugarExpr) : Nat → SugarExpr
  | 0 => .var 0
  | n + 1 => (σ n).ren (fun i => i + 1)

/-- Parallel substitution on `L_sugar` expressions. -/
def SugarExpr.subst (σ : Nat → SugarExpr) : SugarExpr → SugarExpr
  | .var i => σ i
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (body.subst (upSugarSubst σ))
  | .app e₁ e₂ => .app (e₁.subst σ) (e₂.subst σ)
  | .succ e => .succ (e.subst σ)
  | .eqNat e₁ e₂ => .eqNat (e₁.subst σ) (e₂.subst σ)
  | .ite c t f => .ite (c.subst σ) (t.subst σ) (f.subst σ)
  | .slet e₁ e₂ => .slet (e₁.subst σ) (e₂.subst (upSugarSubst σ))
  | .sand e₁ e₂ => .sand (e₁.subst σ) (e₂.subst σ)
  | .sor e₁ e₂ => .sor (e₁.subst σ) (e₂.subst σ)

/-- Single-variable substitution environment for `L_sugar`. -/
def sugarSubst0Env (v : SugarExpr) : Nat → SugarExpr
  | 0 => v
  | n + 1 => .var n

/-- Substitute `v` for de Bruijn index `0` in an `L_sugar` expression. -/
def SugarExpr.subst0 (e : SugarExpr) (v : SugarExpr) : SugarExpr :=
  e.subst (sugarSubst0Env v)

/-- Single-hole syntactic contexts for `L_sugar`. -/
inductive SugarCtx : Type where
  -- Empty hole context.
  | hole : SugarCtx
  -- Context under `λ`.
  | lam : SugarCtx → SugarCtx
  -- Left of application.
  | appL : SugarCtx → SugarExpr → SugarCtx
  -- Right of application.
  | appR : SugarExpr → SugarCtx → SugarCtx
  -- Inside `succ`.
  | succ : SugarCtx → SugarCtx
  -- Left of `eqNat`.
  | eqNatL : SugarCtx → SugarExpr → SugarCtx
  -- Right of `eqNat`.
  | eqNatR : SugarExpr → SugarCtx → SugarCtx
  -- Guard of `ite`.
  | iteC : SugarCtx → SugarExpr → SugarExpr → SugarCtx
  -- Then-branch of `ite`.
  | iteT : SugarExpr → SugarCtx → SugarExpr → SugarCtx
  -- Else-branch of `ite`.
  | iteF : SugarExpr → SugarExpr → SugarCtx → SugarCtx
  -- Bound expression of `let`.
  | sletL : SugarCtx → SugarExpr → SugarCtx
  -- Body of `let`.
  | sletR : SugarExpr → SugarCtx → SugarCtx
  -- Left operand of `and`.
  | sandL : SugarCtx → SugarExpr → SugarCtx
  -- Right operand of `and`.
  | sandR : SugarExpr → SugarCtx → SugarCtx
  -- Left operand of `or`.
  | sorL : SugarCtx → SugarExpr → SugarCtx
  -- Right operand of `or`.
  | sorR : SugarExpr → SugarCtx → SugarCtx

/-- Plug a `SugarExpr` into a `SugarCtx`. -/
def SugarCtx.plug : SugarCtx → SugarExpr → SugarExpr
  | .hole, e => e
  | .lam C, e => .lam (C.plug e)
  | .appL C e₂, e => .app (C.plug e) e₂
  | .appR e₁ C, e => .app e₁ (C.plug e)
  | .succ C, e => .succ (C.plug e)
  | .eqNatL C e₂, e => .eqNat (C.plug e) e₂
  | .eqNatR e₁ C, e => .eqNat e₁ (C.plug e)
  | .iteC C t f, e => .ite (C.plug e) t f
  | .iteT c C f, e => .ite c (C.plug e) f
  | .iteF c t C, e => .ite c t (C.plug e)
  | .sletL C e₂, e => .slet (C.plug e) e₂
  | .sletR e₁ C, e => .slet e₁ (C.plug e)
  | .sandL C e₂, e => .sand (C.plug e) e₂
  | .sandR e₁ C, e => .sand e₁ (C.plug e)
  | .sorL C e₂, e => .sor (C.plug e) e₂
  | .sorR e₁ C, e => .sor e₁ (C.plug e)

/-- Compose two single-hole `L_sugar` contexts. -/
def SugarCtx.comp : SugarCtx → SugarCtx → SugarCtx
  | .hole, C₂ => C₂
  | .lam C₁, C₂ => .lam (C₁.comp C₂)
  | .appL C₁ e₂, C₂ => .appL (C₁.comp C₂) e₂
  | .appR e₁ C₁, C₂ => .appR e₁ (C₁.comp C₂)
  | .succ C₁, C₂ => .succ (C₁.comp C₂)
  | .eqNatL C₁ e₂, C₂ => .eqNatL (C₁.comp C₂) e₂
  | .eqNatR e₁ C₁, C₂ => .eqNatR e₁ (C₁.comp C₂)
  | .iteC C₁ t f, C₂ => .iteC (C₁.comp C₂) t f
  | .iteT c C₁ f, C₂ => .iteT c (C₁.comp C₂) f
  | .iteF c t C₁, C₂ => .iteF c t (C₁.comp C₂)
  | .sletL C₁ e₂, C₂ => .sletL (C₁.comp C₂) e₂
  | .sletR e₁ C₁, C₂ => .sletR e₁ (C₁.comp C₂)
  | .sandL C₁ e₂, C₂ => .sandL (C₁.comp C₂) e₂
  | .sandR e₁ C₁, C₂ => .sandR e₁ (C₁.comp C₂)
  | .sorL C₁ e₂, C₂ => .sorL (C₁.comp C₂) e₂
  | .sorR e₁ C₁, C₂ => .sorR e₁ (C₁.comp C₂)

/-- Plugging into a composed `L_sugar` context equals nested plugging. -/
theorem SugarCtx.plug_comp (C₁ C₂ : SugarCtx) (e : SugarExpr) :
    (C₁.comp C₂).plug e = C₁.plug (C₂.plug e) := by
  induction C₁ with
  | hole => rfl
  | lam _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | appL _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | appR _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | succ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | eqNatL _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | eqNatR _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | iteC _ _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | iteT _ _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | iteF _ _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | sletL _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | sletR _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | sandL _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | sandR _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | sorL _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]
  | sorR _ _ ih => simp [SugarCtx.comp, SugarCtx.plug, ih]

/-- Call-by-value small-step operational semantics for `L_sugar`. -/
inductive SugarStep : SugarExpr → SugarExpr → Prop where
  -- Reduce left of application.
  | appL {e₁ e₁' e₂ : SugarExpr} : SugarStep e₁ e₁' → SugarStep (.app e₁ e₂) (.app e₁' e₂)
  -- Reduce right of application.
  | appR {v₁ e₂ e₂' : SugarExpr} :
      IsSugarVal v₁ → SugarStep e₂ e₂' → SugarStep (.app v₁ e₂) (.app v₁ e₂')
  -- `β_v`-reduction.
  | beta {body v : SugarExpr} : IsSugarVal v → SugarStep (.app (.lam body) v) (body.subst0 v)
  -- Reduce inside `succ`.
  | succArg {e e' : SugarExpr} : SugarStep e e' → SugarStep (.succ e) (.succ e')
  -- Evaluate `succ (nat n)`.
  | succNat {n : Nat} : SugarStep (.succ (.nat n)) (.nat (n + 1))
  -- Reduce left of `eqNat`.
  | eqNatL {e₁ e₁' e₂ : SugarExpr} : SugarStep e₁ e₁' → SugarStep (.eqNat e₁ e₂) (.eqNat e₁' e₂)
  -- Reduce right of `eqNat`.
  | eqNatR {v₁ e₂ e₂' : SugarExpr} :
      IsSugarVal v₁ → SugarStep e₂ e₂' → SugarStep (.eqNat v₁ e₂) (.eqNat v₁ e₂')
  -- Evaluate `eqNat (nat n) (nat m)`.
  | eqNatVal {n m : Nat} : SugarStep (.eqNat (.nat n) (.nat m)) (.bool (n == m))
  -- Reduce guard of `ite`.
  | iteCond {c c' t f : SugarExpr} : SugarStep c c' → SugarStep (.ite c t f) (.ite c' t f)
  -- Branch on `true`.
  | iteTrue {t f : SugarExpr} : SugarStep (.ite (.bool true) t f) t
  -- Branch on `false`.
  | iteFalse {t f : SugarExpr} : SugarStep (.ite (.bool false) t f) f
  -- Reduce bound expression of `let`.
  | sletArg {e₁ e₁' e₂ : SugarExpr} : SugarStep e₁ e₁' → SugarStep (.slet e₁ e₂) (.slet e₁' e₂)
  -- Evaluate `let x = v in e₂ ↦ e₂[0 := v]`.
  | sletVal {v e₂ : SugarExpr} : IsSugarVal v → SugarStep (.slet v e₂) (e₂.subst0 v)
  -- Reduce left operand of `and`.
  | sandL {e₁ e₁' e₂ : SugarExpr} : SugarStep e₁ e₁' → SugarStep (.sand e₁ e₂) (.sand e₁' e₂)
  -- Evaluate `true && e₂ ↦ e₂`.
  | sandTrue {e₂ : SugarExpr} : SugarStep (.sand (.bool true) e₂) e₂
  -- Short-circuit `false && e₂ ↦ false`.
  | sandFalse {e₂ : SugarExpr} : SugarStep (.sand (.bool false) e₂) (.bool false)
  -- Reduce left operand of `or`.
  | sorL {e₁ e₁' e₂ : SugarExpr} : SugarStep e₁ e₁' → SugarStep (.sor e₁ e₂) (.sor e₁' e₂)
  -- Short-circuit `true || e₂ ↦ true`.
  | sorTrue {e₂ : SugarExpr} : SugarStep (.sor (.bool true) e₂) (.bool true)
  -- Evaluate `false || e₂ ↦ e₂`.
  | sorFalse {e₂ : SugarExpr} : SugarStep (.sor (.bool false) e₂) e₂

/-- Reflexive-transitive closure of `SugarStep`. -/
inductive SugarStepStar : SugarExpr → SugarExpr → Prop where
  -- Zero steps.
  | refl (e : SugarExpr) : SugarStepStar e e
  -- One step followed by zero or more steps.
  | step {e₁ e₂ e₃ : SugarExpr} : SugarStep e₁ e₂ → SugarStepStar e₂ e₃ → SugarStepStar e₁ e₃

/-- Termination predicate for `L_sugar`. -/
def SugarHalts (e : SugarExpr) : Prop :=
  ∃ v : SugarExpr, SugarStepStar e v ∧ IsSugarVal v

/-- `L_sugar` packaged as a Felleisen `ProgLang`. -/
def SugarLang : ProgLang where
  Phrase := SugarExpr
  Ctx := SugarCtx
  plug := SugarCtx.plug
  idCtx := .hole
  compCtx := SugarCtx.comp
  plug_id _ := rfl
  plug_comp := SugarCtx.plug_comp
  Halts := SugarHalts

/-- Embed pure `L_v` expressions into `L_sugar`. -/
def embedSugar : LvExpr → SugarExpr
  | .var i => .var i
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (embedSugar body)
  | .app e₁ e₂ => .app (embedSugar e₁) (embedSugar e₂)
  | .succ e => .succ (embedSugar e)
  | .eqNat e₁ e₂ => .eqNat (embedSugar e₁) (embedSugar e₂)
  | .ite c t f => .ite (embedSugar c) (embedSugar t) (embedSugar f)

/-- Embed pure `L_v` contexts into `L_sugar` contexts. -/
def embedSugarCtx : LvCtx → SugarCtx
  | .hole => .hole
  | .lam C => .lam (embedSugarCtx C)
  | .appL C e₂ => .appL (embedSugarCtx C) (embedSugar e₂)
  | .appR e₁ C => .appR (embedSugar e₁) (embedSugarCtx C)
  | .succ C => .succ (embedSugarCtx C)
  | .eqNatL C e₂ => .eqNatL (embedSugarCtx C) (embedSugar e₂)
  | .eqNatR e₁ C => .eqNatR (embedSugar e₁) (embedSugarCtx C)
  | .iteC C t f => .iteC (embedSugarCtx C) (embedSugar t) (embedSugar f)
  | .iteT c C f => .iteT (embedSugar c) (embedSugarCtx C) (embedSugar f)
  | .iteF c t C => .iteF (embedSugar c) (embedSugar t) (embedSugarCtx C)

/-- Local homomorphic macro desugaring from `L_sugar` to pure `L_v`:
- `let x = e₁ in e₂ ↦ (λx. e₂) e₁`
- `e₁ && e₂ ↦ if e₁ then e₂ else false`
- `e₁ || e₂ ↦ if e₁ then true else e₂`
leaving every `L_v` constructor syntactically untouched. -/
def desugar : SugarExpr → LvExpr
  | .var i => .var i
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .lam body => .lam (desugar body)
  | .app e₁ e₂ => .app (desugar e₁) (desugar e₂)
  | .succ e => .succ (desugar e)
  | .eqNat e₁ e₂ => .eqNat (desugar e₁) (desugar e₂)
  | .ite c t f => .ite (desugar c) (desugar t) (desugar f)
  | .slet e₁ e₂ => .app (.lam (desugar e₂)) (desugar e₁)
  | .sand e₁ e₂ => .ite (desugar e₁) (desugar e₂) (.bool false)
  | .sor e₁ e₂ => .ite (desugar e₁) (.bool true) (desugar e₂)

/-- Local homomorphic context translation accompanying `desugar`. -/
def desugarCtx : SugarCtx → LvCtx
  | .hole => .hole
  | .lam C => .lam (desugarCtx C)
  | .appL C e₂ => .appL (desugarCtx C) (desugar e₂)
  | .appR e₁ C => .appR (desugar e₁) (desugarCtx C)
  | .succ C => .succ (desugarCtx C)
  | .eqNatL C e₂ => .eqNatL (desugarCtx C) (desugar e₂)
  | .eqNatR e₁ C => .eqNatR (desugar e₁) (desugarCtx C)
  | .iteC C t f => .iteC (desugarCtx C) (desugar t) (desugar f)
  | .iteT c C f => .iteT (desugar c) (desugarCtx C) (desugar f)
  | .iteF c t C => .iteF (desugar c) (desugar t) (desugarCtx C)
  | .sletL C e₂ => .appR (.lam (desugar e₂)) (desugarCtx C)
  | .sletR e₁ C => .appL (.lam (desugarCtx C)) (desugar e₁)
  | .sandL C e₂ => .iteC (desugarCtx C) (desugar e₂) (.bool false)
  | .sandR e₁ C => .iteT (desugar e₁) (desugarCtx C) (.bool false)
  | .sorL C e₂ => .iteC (desugarCtx C) (.bool true) (desugar e₂)
  | .sorR e₁ C => .iteF (desugar e₁) (.bool true) (desugarCtx C)

/-- `desugar` is a left inverse to `embedSugar` (leaves every `L_v` phrase syntactically untouched). -/
theorem desugar_embed (e : LvExpr) : desugar (embedSugar e) = e := by
  induction e with
  | var _ | unit | bool _ | nat _ => rfl
  | lam _ ih => simp [embedSugar, desugar, ih]
  | app _ _ ih₁ ih₂ => simp [embedSugar, desugar, ih₁, ih₂]
  | succ _ ih => simp [embedSugar, desugar, ih]
  | eqNat _ _ ih₁ ih₂ => simp [embedSugar, desugar, ih₁, ih₂]
  | ite _ _ _ ihc iht ihf => simp [embedSugar, desugar, ihc, iht, ihf]

/-- `embedSugar` commutes with hole plugging. -/
theorem embedSugar_plug (C : LvCtx) (e : LvExpr) :
    embedSugar (C.plug e) = (embedSugarCtx C).plug (embedSugar e) := by
  induction C with
  | hole => rfl
  | lam _ ih => simp [LvCtx.plug, embedSugar, embedSugarCtx, SugarCtx.plug, ih]
  | appL _ _ ih => simp [LvCtx.plug, embedSugar, embedSugarCtx, SugarCtx.plug, ih]
  | appR _ _ ih => simp [LvCtx.plug, embedSugar, embedSugarCtx, SugarCtx.plug, ih]
  | succ _ ih => simp [LvCtx.plug, embedSugar, embedSugarCtx, SugarCtx.plug, ih]
  | eqNatL _ _ ih => simp [LvCtx.plug, embedSugar, embedSugarCtx, SugarCtx.plug, ih]
  | eqNatR _ _ ih => simp [LvCtx.plug, embedSugar, embedSugarCtx, SugarCtx.plug, ih]
  | iteC _ _ _ ih => simp [LvCtx.plug, embedSugar, embedSugarCtx, SugarCtx.plug, ih]
  | iteT _ _ _ ih => simp [LvCtx.plug, embedSugar, embedSugarCtx, SugarCtx.plug, ih]
  | iteF _ _ _ ih => simp [LvCtx.plug, embedSugar, embedSugarCtx, SugarCtx.plug, ih]

/-- `desugar` is homomorphic over single-hole `L_sugar` contexts. -/
theorem desugar_plug (C : SugarCtx) (e : SugarExpr) :
    desugar (C.plug e) = (desugarCtx C).plug (desugar e) := by
  induction C with
  | hole => rfl
  | lam _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | appL _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | appR _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | succ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | eqNatL _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | eqNatR _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | iteC _ _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | iteT _ _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | iteF _ _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | sletL _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | sletR _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | sandL _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | sandR _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | sorL _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]
  | sorR _ _ ih => simp [SugarCtx.plug, desugar, desugarCtx, LvCtx.plug, ih]

/-- `desugar` preserves and reflects the value predicate. -/
theorem isLvVal_desugar_iff (e : SugarExpr) : IsLvVal (desugar e) ↔ IsSugarVal e := by
  cases e <;> simp [desugar, IsLvVal, IsSugarVal]

/-- `desugar` commutes with variable renaming. -/
theorem desugar_ren (r : Nat → Nat) (e : SugarExpr) :
    desugar (e.ren r) = (desugar e).ren r := by
  induction e generalizing r with
  | var _ | unit | bool _ | nat _ => rfl
  | lam _ ih => simp [SugarExpr.ren, desugar, LvExpr.ren, ih]
  | app _ _ ih₁ ih₂ => simp [SugarExpr.ren, desugar, LvExpr.ren, ih₁, ih₂]
  | succ _ ih => simp [SugarExpr.ren, desugar, LvExpr.ren, ih]
  | eqNat _ _ ih₁ ih₂ => simp [SugarExpr.ren, desugar, LvExpr.ren, ih₁, ih₂]
  | ite _ _ _ ihc iht ihf => simp [SugarExpr.ren, desugar, LvExpr.ren, ihc, iht, ihf]
  | slet _ _ ih₁ ih₂ => simp [SugarExpr.ren, desugar, LvExpr.ren, ih₁, ih₂]
  | sand _ _ ih₁ ih₂ => simp [SugarExpr.ren, desugar, LvExpr.ren, ih₁, ih₂]
  | sor _ _ ih₁ ih₂ => simp [SugarExpr.ren, desugar, LvExpr.ren, ih₁, ih₂]

/-- `desugar` commutes with lifting a substitution under a binder. -/
private theorem desugar_upSugarSubst (σ : Nat → SugarExpr) :
    (fun i => desugar (upSugarSubst σ i)) = upLvSubst (fun i => desugar (σ i)) := by
  funext n
  cases n with
  | zero => rfl
  | succ k =>
      simp only [upSugarSubst, upLvSubst, LvExpr.shift, desugar_ren]

/-- `desugar` commutes with parallel substitution. -/
theorem desugar_subst (σ : Nat → SugarExpr) (e : SugarExpr) :
    desugar (e.subst σ) = (desugar e).subst (fun i => desugar (σ i)) := by
  induction e generalizing σ with
  | var _ | unit | bool _ | nat _ => rfl
  | lam _ ih =>
      simp [SugarExpr.subst, desugar, LvExpr.subst, ih, desugar_upSugarSubst]
  | app _ _ ih₁ ih₂ => simp [SugarExpr.subst, desugar, LvExpr.subst, ih₁, ih₂]
  | succ _ ih => simp [SugarExpr.subst, desugar, LvExpr.subst, ih]
  | eqNat _ _ ih₁ ih₂ => simp [SugarExpr.subst, desugar, LvExpr.subst, ih₁, ih₂]
  | ite _ _ _ ihc iht ihf => simp [SugarExpr.subst, desugar, LvExpr.subst, ihc, iht, ihf]
  | slet _ _ ih₁ ih₂ =>
      simp [SugarExpr.subst, desugar, LvExpr.subst, ih₁, ih₂, desugar_upSugarSubst]
  | sand _ _ ih₁ ih₂ => simp [SugarExpr.subst, desugar, LvExpr.subst, ih₁, ih₂]
  | sor _ _ ih₁ ih₂ => simp [SugarExpr.subst, desugar, LvExpr.subst, ih₁, ih₂]

/-- `desugar` commutes with single-variable substitution `subst0`. -/
theorem desugar_subst0 (v e : SugarExpr) :
    desugar (e.subst0 v) = (desugar e).subst0 (desugar v) := by
  simp only [SugarExpr.subst0, LvExpr.subst0, desugar_subst]
  congr 1
  funext i
  cases i <;> rfl

/-- Forward lockstep simulation: every `L_sugar` step maps to a single `L_v` step under `desugar`. -/
theorem sugarStep_desugar {e e' : SugarExpr} (hs : SugarStep e e') :
    LvStep (desugar e) (desugar e') := by
  induction hs with
  | appL _ ih => exact .appL ih
  | appR hv _ ih => exact .appR ((isLvVal_desugar_iff _).mpr hv) ih
  | beta hv =>
      rw [desugar_subst0]
      exact .beta ((isLvVal_desugar_iff _).mpr hv)
  | succArg _ ih => exact .succArg ih
  | succNat => exact .succNat
  | eqNatL _ ih => exact .eqNatL ih
  | eqNatR hv _ ih => exact .eqNatR ((isLvVal_desugar_iff _).mpr hv) ih
  | eqNatVal => exact .eqNatVal
  | iteCond _ ih => exact .iteCond ih
  | iteTrue => exact .iteTrue
  | iteFalse => exact .iteFalse
  | sletArg _ ih => exact .appR (by simp [IsLvVal]) ih
  | sletVal hv =>
      rw [desugar_subst0]
      exact .beta ((isLvVal_desugar_iff _).mpr hv)
  | sandL _ ih => exact .iteCond ih
  | sandTrue => exact .iteTrue
  | sandFalse => exact .iteFalse
  | sorL _ ih => exact .iteCond ih
  | sorTrue => exact .iteTrue
  | sorFalse => exact .iteFalse

/-- Inversion helper: `desugar e = .lam body` implies `e = .lam body₀`. -/
private theorem desugar_eq_lam {e : SugarExpr} {body : LvExpr} (h : desugar e = .lam body) :
    ∃ body₀ : SugarExpr, e = .lam body₀ ∧ desugar body₀ = body := by
  cases e <;> simp [desugar] at h
  exact ⟨_, rfl, h⟩

/-- Inversion helper: `desugar e = .nat n` implies `e = .nat n`. -/
private theorem desugar_eq_nat {e : SugarExpr} {n : Nat} (h : desugar e = .nat n) :
    e = .nat n := by
  cases e <;> simp [desugar] at h
  exact congrArg SugarExpr.nat h

/-- Inversion helper: `desugar e = .bool b` implies `e = .bool b`. -/
private theorem desugar_eq_bool {e : SugarExpr} {b : Bool} (h : desugar e = .bool b) :
    e = .bool b := by
  cases e <;> simp [desugar] at h
  exact congrArg SugarExpr.bool h

/-- Backward lockstep simulation: every `L_v` step from `desugar e` lifts to a single `L_sugar`
step from `e`. -/
theorem lvStep_of_desugar {e : SugarExpr} {u : LvExpr} (hs : LvStep (desugar e) u) :
    ∃ e' : SugarExpr, SugarStep e e' ∧ u = desugar e' := by
  induction e generalizing u with
  | var _ | unit | bool _ | nat _ | lam _ => cases hs
  | app a b iha ihb =>
      simp only [desugar] at hs
      generalize hda : desugar a = da at hs
      cases hs with
      | appL hs' =>
          subst hda
          obtain ⟨a', hsa', rfl⟩ := iha hs'
          exact ⟨.app a' b, .appL hsa', rfl⟩
      | appR hva hs' =>
          subst hda
          obtain ⟨b', hsb', rfl⟩ := ihb hs'
          exact ⟨.app a b', .appR ((isLvVal_desugar_iff a).mp hva) hsb', rfl⟩
      | beta hvb =>
          obtain ⟨body₀, rfl, rfl⟩ := desugar_eq_lam hda
          exact ⟨body₀.subst0 b, .beta ((isLvVal_desugar_iff b).mp hvb),
            (desugar_subst0 b body₀).symm⟩
  | succ a iha =>
      simp only [desugar] at hs
      generalize hda : desugar a = da at hs
      cases hs with
      | succArg hs' =>
          subst hda
          obtain ⟨a', hsa', rfl⟩ := iha hs'
          exact ⟨.succ a', .succArg hsa', rfl⟩
      | succNat =>
          have ha := desugar_eq_nat hda
          subst ha
          exact ⟨.nat (_ + 1), .succNat, rfl⟩
  | eqNat a b iha ihb =>
      simp only [desugar] at hs
      generalize hda : desugar a = da at hs
      generalize hdb : desugar b = db at hs
      cases hs with
      | eqNatL hs' =>
          subst hda; subst hdb
          obtain ⟨a', hsa', rfl⟩ := iha hs'
          exact ⟨.eqNat a' b, .eqNatL hsa', rfl⟩
      | eqNatR hva hs' =>
          subst hda; subst hdb
          obtain ⟨b', hsb', rfl⟩ := ihb hs'
          exact ⟨.eqNat a b', .eqNatR ((isLvVal_desugar_iff a).mp hva) hsb', rfl⟩
      | eqNatVal =>
          have ha := desugar_eq_nat hda
          have hb := desugar_eq_nat hdb
          subst ha; subst hb
          exact ⟨.bool (_ == _), .eqNatVal, rfl⟩
  | ite c t f ihc _ _ =>
      simp only [desugar] at hs
      generalize hdc : desugar c = dc at hs
      cases hs with
      | iteCond hs' =>
          subst hdc
          obtain ⟨c', hsc', rfl⟩ := ihc hs'
          exact ⟨.ite c' t f, .iteCond hsc', rfl⟩
      | iteTrue =>
          have hc := desugar_eq_bool hdc
          subst hc
          exact ⟨t, .iteTrue, rfl⟩
      | iteFalse =>
          have hc := desugar_eq_bool hdc
          subst hc
          exact ⟨f, .iteFalse, rfl⟩
  | slet e₁ e₂ ih₁ _ =>
      simp only [desugar] at hs
      cases hs with
      | appL hs' => exact False.elim (lvVal_no_step (by simp [IsLvVal]) hs')
      | appR _ hs' =>
          obtain ⟨e₁', hse₁', rfl⟩ := ih₁ hs'
          exact ⟨.slet e₁' e₂, .sletArg hse₁', rfl⟩
      | beta hv₁ =>
          exact ⟨e₂.subst0 e₁, .sletVal ((isLvVal_desugar_iff e₁).mp hv₁),
            (desugar_subst0 e₁ e₂).symm⟩
  | sand e₁ e₂ ih₁ _ =>
      simp only [desugar] at hs
      generalize hd1 : desugar e₁ = d1 at hs
      cases hs with
      | iteCond hs' =>
          subst hd1
          obtain ⟨e₁', hse₁', rfl⟩ := ih₁ hs'
          exact ⟨.sand e₁' e₂, .sandL hse₁', rfl⟩
      | iteTrue =>
          have h1 := desugar_eq_bool hd1
          subst h1
          exact ⟨e₂, .sandTrue, rfl⟩
      | iteFalse =>
          have h1 := desugar_eq_bool hd1
          subst h1
          exact ⟨.bool false, .sandFalse, rfl⟩
  | sor e₁ e₂ ih₁ _ =>
      simp only [desugar] at hs
      generalize hd1 : desugar e₁ = d1 at hs
      cases hs with
      | iteCond hs' =>
          subst hd1
          obtain ⟨e₁', hse₁', rfl⟩ := ih₁ hs'
          exact ⟨.sor e₁' e₂, .sorL hse₁', rfl⟩
      | iteTrue =>
          have h1 := desugar_eq_bool hd1
          subst h1
          exact ⟨.bool true, .sorTrue, rfl⟩
      | iteFalse =>
          have h1 := desugar_eq_bool hd1
          subst h1
          exact ⟨e₂, .sorFalse, rfl⟩

/-- Exact termination equivalence between `L_sugar` and desugared `L_v`. -/
theorem sugarHalts_iff_lvHalts_desugar (e : SugarExpr) :
    SugarHalts e ↔ LvHalts (desugar e) := by
  constructor
  · rintro ⟨v, hstar, hv⟩
    refine ⟨desugar v, ?_, (isLvVal_desugar_iff v).mpr hv⟩
    induction hstar with
    | refl _ => exact .refl _
    | step hs _ ih => exact .step (sugarStep_desugar hs) (ih hv)
  · rintro ⟨w, hstar, hw⟩
    obtain ⟨k, hk⟩ := lvStepStar_iff_exists_stepsN.mp hstar
    have hlift : ∀ n : Nat, ∀ s : SugarExpr, LvStepsN n (desugar s) w → SugarHalts s := by
      intro n
      induction n with
      | zero =>
          intro s h0
          cases h0
          exact ⟨s, .refl s, (isLvVal_desugar_iff s).mp hw⟩
      | succ m ih =>
          intro s hm
          cases hm with
          | succ hs hrest =>
              obtain ⟨s', hss', rfl⟩ := lvStep_of_desugar hs
              obtain ⟨v, hvs, hv⟩ := ih s' hrest
              exact ⟨v, .step hss' hvs, hv⟩
    exact hlift k e hk

/-- Exact halting preservation for pure `L_v` embedded into `L_sugar`. -/
private theorem embedSugar_halts_iff (e : LvExpr) : LvHalts e ↔ SugarHalts (embedSugar e) := by
  have h := sugarHalts_iff_lvHalts_desugar (embedSugar e)
  rw [desugar_embed] at h
  exact h.symm

/-- Language extension witness `L_v ⊆ L_sugar`. -/
def sugarExt : LangExt LvLang SugarLang where
  embed := embedSugar
  embedCtx := embedSugarCtx
  embed_plug := embedSugar_plug
  embed_halts_iff := embedSugar_halts_iff

/-- **Positive Macro-Expressibility (`sugar_macro_eliminable`):**
`let`, short-circuiting `and`, and short-circuiting `or` are strictly macro-expressible in pure
call-by-value `L_v` via the local homomorphic desugaring `desugar`. -/
def sugar_macro_eliminable : MacroEliminable sugarExt where
  trans := desugar
  transCtx := desugarCtx
  hom_plug := desugar_plug
  halts_iff := sugarHalts_iff_lvHalts_desugar
  id_on_base := desugar_embed

/-- Corollary via Felleisen's Theorem 3.14: `L_sugar` is a conservative extension of `L_v`. -/
theorem sugar_conservative_ext : ConservativeExt sugarExt :=
  felleisen91_macro_implies_conservative sugar_macro_eliminable.toMultiHole

end PNP.Felleisen91LanguageAndMacroCore
