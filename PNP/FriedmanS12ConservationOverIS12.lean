/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IntuitionisticS12Core

/-!
# Gödel–Gentzen and Friedman Translations from Classical `S¹₂` into Intuitionistic `IS¹₂`

This module mechanizes the negative-translation side of the relationship between Buss's
classical bounded arithmetic `S¹₂` and its intuitionistic counterpart `IS¹₂` (Buss,
*Ann. Pure Appl. Logic* 30(1):73–101, 1986, `doi:10.1016/0168-0072(86)90049-1`; Cook and
Urquhart, *Ann. Pure Appl. Logic* 63(2):103–200, 1993, `doi:10.1016/0168-0072(93)90044-E`),
together with Harvey Friedman's `A`-translation (*J. Symbolic Logic* 43(3):480–482, 1978).

## Contents

1. **Section 1 — Substitution identities** for weakening followed by instantiation.
2. **Section 2 — Derived intuitionistic rules** for full `IS12Gen false false pm`: cut-chaining,
   contradiction, double-negation introduction and monotonicity, and `¬¬¬X ⊢ ¬X`.
3. **Section 3 — Stability (`gg_stable`).** For every bounded formula `φ`,
   `¬¬φᴺ ⊢ φᴺ` is derivable without induction. Atomic stability uses the `BASIC` decidability
   axioms; the bounded and sharply bounded universal cases use the substitution identities.
4. **Section 4 — Quantifier-free formulas.** Excluded middle (`open_lem`) and intuitionistic
   equivalence with the negative translation (`open_gg`) for every quantifier-free formula, and
   quantifier-freeness of every `BASIC` axiom.
5. **Section 5 — The negative translation of classical proofs
   (`s12_double_negation_to_is12`).** Every classical `S12Full ind` derivation of `Γ ⇒ Δ` is
   translated into an intuitionistic derivation of `Γᴺ, ¬Δᴺ ⇒ ⊥`. Classical `Σ₁ᵇ`-`PIND` is
   mapped to `PIND` for the Gödel–Gentzen image of the induction formula (`PindMode.sigmaGG`);
   induction-free classical derivations are translated into induction-free intuitionistic ones.
6. **Section 6 — Conservativity corollaries.** Classical theorems `φ` yield intuitionistic
   theorems `φᴺ`; quantifier-free classical theorems are intuitionistic theorems
   (`s12_open_conservative`); and every classical theorem built from quantifier-free formulas by
   `∧`, `∨`, `∃y ≤ t`, and `∃y ≤ |t|` is intuitionistically provable under a double negation
   (`s12_to_is12_double_negation_conservative`).
7. **Section 7 — Friedman's `A`-translation.** A substitution algebra for `BussForm`
   (composition of renamings and substitutions), the `A`-translation `atr A φ` (`⊥ ↦ A`,
   `P ↦ P ∨ A`, `¬φ ↦ φᴬ → A`), its soundness for induction-free intuitionistic derivations
   (`atr_sound`), and **Friedman's conservativity theorem for induction-free bounded arithmetic**
   (`friedman_basic_conservativity`): every positive existential theorem of classical `S12Full`
   without induction is a theorem of intuitionistic `IS¹₂` without induction.
8. **Section 8 — The `A`-translation with polynomial induction.** The theory `IS12NA` (full
   intuitionistic `IS¹₂` logic with `PIND` exactly for `A`-translations of `Σ₁ᵇ` formulas and of
   their Gödel–Gentzen images), soundness of the `A`-translation from `IS12NN` into `IS12NA`
   (`atr_sound_pind`), and `friedman_pind_conservativity`: every positive existential theorem of
   classical `S12Full true` (with `Σ₁ᵇ`-`PIND`) is a theorem of `IS12NA`.

## Induction Class of Each Conservativity Theorem

| Theorem | Classical source | Intuitionistic target |
| --- | --- | --- |
| `s12_double_negation_to_is12` | `S12Full ind` | `IS12Gen false false (nnMode ind)` |
| `s12_open_conservative` | `S12Full ind`, open `θ` | same target, `θ` itself |
| `s12_to_is12_double_negation_conservative` | `S12Full ind`, `IsPosEx B` | same target, `¬¬B` |
| `friedman_basic_conservativity` | `S12Full false`, `IsPosEx B` | `IS12Gen false false .none`, `B` |
| `friedman_pind_conservativity` | `S12Full true`, `IsPosEx B` | `IS12NA`, `B` |

Here `nnMode true = .sigmaGG` (`Σ₁ᵇ`-`PIND` plus `PIND` for Gödel–Gentzen images of `Σ₁ᵇ`
formulas) and `nnMode false = .none` (no induction).

## Scope Notes

- With `Σ₁ᵇ`-`PIND`, the negative translation produces induction for negated (`Π`-like)
  formulas, which is why the target theory is `IS12NN` rather than `IS12Full`. The
  `A`-translation does not preserve that induction class (the translated induction formulas
  contain `A` in negative positions). With induction, the composed Gödel–Gentzen/Friedman
  argument therefore lands in `IS12NA`, whose induction scheme covers the translated formulas.
  Deriving those translated induction instances inside `IS¹₂` itself (and with it Buss's full
  `∀Σ₁ᵇ`-conservativity of `S¹₂` over `IS¹₂`) is not done here (see
  `PNP.IntuitionisticBoundedArithAtlas`).
-/

namespace PNP.FriedmanS12ConservationOverIS12

open PNP.PV1BoundedArithmetic PNP.BussS12Witnessing PNP.IntuitionisticS12Core

/-! ## Section 1: Substitution Identities -/

/-- Renaming followed by a substitution that inverts the renaming is the identity on terms. -/
theorem term_subst_rename_id {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (σ : Fin ctx₂ → PV1Term false ctx₁) (hid : ∀ i, σ (r i) = .var i) :
    ∀ t : PV1Term false ctx₁, (t.rename r).subst σ = t
  | .var i => hid i
  | .app f args => by
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1
      funext j
      exact term_subst_rename_id r σ hid (args j)

/-- Renaming followed by a substitution that inverts the renaming is the identity on formulas. -/
theorem form_subst_rename_id : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (σ : Fin ctx₂ → PV1Term false ctx₁), (∀ i, σ (r i) = .var i) →
    ∀ φ : BussForm ctx₁, (φ.rename r).subst σ = φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, r, σ, hid, .eq t₁ t₂ => by
      simp only [BussForm.rename, BussForm.subst, term_subst_rename_id r σ hid]
  | _, _, r, σ, hid, .le t₁ t₂ => by
      simp only [BussForm.rename, BussForm.subst, term_subst_rename_id r σ hid]
  | _, _, r, σ, hid, .neg φ => by
      simp only [BussForm.rename, BussForm.subst, form_subst_rename_id r σ hid φ]
  | _, _, r, σ, hid, .conj φ ψ => by
      simp only [BussForm.rename, BussForm.subst, form_subst_rename_id r σ hid φ,
        form_subst_rename_id r σ hid ψ]
  | _, _, r, σ, hid, .disj φ ψ => by
      simp only [BussForm.rename, BussForm.subst, form_subst_rename_id r σ hid φ,
        form_subst_rename_id r σ hid ψ]
  | _, _, r, σ, hid, .impl φ ψ => by
      simp only [BussForm.rename, BussForm.subst, form_subst_rename_id r σ hid φ,
        form_subst_rename_id r σ hid ψ]
  | _, _, r, σ, hid, .exB t φ => by
      simp only [BussForm.rename, BussForm.subst, term_subst_rename_id r σ hid,
        form_subst_rename_id (liftRen r) (liftSubst σ) (lift_hid r σ hid) φ]
  | _, _, r, σ, hid, .allB t φ => by
      simp only [BussForm.rename, BussForm.subst, term_subst_rename_id r σ hid,
        form_subst_rename_id (liftRen r) (liftSubst σ) (lift_hid r σ hid) φ]
  | _, _, r, σ, hid, .exSharp t φ => by
      simp only [BussForm.rename, BussForm.subst, term_subst_rename_id r σ hid,
        form_subst_rename_id (liftRen r) (liftSubst σ) (lift_hid r σ hid) φ]
  | _, _, r, σ, hid, .allSharp t φ => by
      simp only [BussForm.rename, BussForm.subst, term_subst_rename_id r σ hid,
        form_subst_rename_id (liftRen r) (liftSubst σ) (lift_hid r σ hid) φ]
where
  -- The inverse-renaming property lifts under a binder.
  lift_hid {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (σ : Fin ctx₂ → PV1Term false ctx₁)
      (hid : ∀ i, σ (r i) = .var i) : ∀ i, liftSubst σ (liftRen r i) = .var i := fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
        change (σ (r j)).rename Fin.succ = .var j.succ
        rw [hid j]
        rfl

/-- Weakening under a binder and instantiating the bound variable by itself is the identity. -/
theorem rename_lift_subst_var0 {ctx : Nat} (φ : BussForm (ctx + 1)) :
    (φ.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = φ :=
  form_subst_rename_id _ _ (fun i => by cases i using Fin.cases <;> rfl) φ

/-- Weakening by a fresh variable and then instantiating it is the identity. -/
theorem rename_succ_subst {ctx : Nat} (φ : BussForm ctx) (u : PV1Term false ctx) :
    (φ.rename Fin.succ).subst (substOne u) = φ :=
  form_subst_rename_id Fin.succ (substOne u) (fun _ => rfl) φ

/-! ## Section 2: Derived Intuitionistic Rules -/

/-- Derivability in full intuitionistic `IS¹₂` with induction mode `pm` (unrestricted
`→`-introduction and cut). -/
abbrev Der (pm : PindMode) {ctx : Nat} (Γ : List (BussForm ctx)) (C : BussForm ctx) : Prop :=
  IS12Gen false false pm Γ C

/-- Side condition discharging the free-cut and feasibility switches, which are off in `Der`. -/
theorem off {P : Prop} : false = true → P := fun h => Bool.noConfusion h

/-- Weakening a `Der` derivation along a context inclusion. -/
theorem Der.wk {pm : PindMode} {ctx : Nat} {Γ Γ' : List (BussForm ctx)} {C : BussForm ctx}
    (d : Der pm Γ C) (hs : ∀ γ ∈ Γ, γ ∈ Γ') : Der pm Γ' C :=
  .weaken hs d

/-- Negation elimination against a context member: from `¬φ ∈ Γ` and `Γ ⊢ φ`, derive any `C`. -/
theorem Der.negL' {pm : PindMode} {ctx : Nat} {Γ : List (BussForm ctx)} {φ C : BussForm ctx}
    (h : .neg φ ∈ Γ) (d : Der pm Γ φ) : Der pm Γ C :=
  .weaken (fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h'
    · exact h
    · exact h') (.negL d)

/-- Contradiction: from `φ ∈ Γ` and `¬φ ∈ Γ`, derive any `C`. -/
theorem Der.contra {pm : PindMode} {ctx : Nat} {Γ : List (BussForm ctx)} {φ C : BussForm ctx}
    (h1 : φ ∈ Γ) (h2 : .neg φ ∈ Γ) : Der pm Γ C :=
  Der.negL' h2 (.ax h1)

/-- Chaining: from `A ⊢ B` and `Γ ⊢ A`, derive `Γ ⊢ B`. -/
theorem Der.chain {pm : PindMode} {ctx : Nat} {Γ : List (BussForm ctx)} {A B : BussForm ctx}
    (h : Der pm [A] B) (d : Der pm Γ A) : Der pm Γ B :=
  .cut A off d (h.wk fun γ hγ => by
    rcases List.mem_singleton.mp hγ with rfl
    exact List.mem_cons_self)

/-- Two-premise chaining: from `A, B ⊢ C`, `Γ ⊢ A`, and `Γ ⊢ B`, derive `Γ ⊢ C`. -/
theorem Der.chain2 {pm : PindMode} {ctx : Nat} {Γ : List (BussForm ctx)} {A B C : BussForm ctx}
    (h : Der pm [A, B] C) (dA : Der pm Γ A) (dB : Der pm Γ B) : Der pm Γ C :=
  .cut A off dA (.cut B off (dB.wk fun _ hγ => List.mem_cons_of_mem _ hγ) (h.wk fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h'
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_singleton.mp h' with rfl
      exact List.mem_cons_self))

/-- Double-negation introduction `φ ⊢ ¬¬φ`. -/
theorem Der.nnIntro {pm : PindMode} {ctx : Nat} (φ : BussForm ctx) :
    Der pm [φ] (.neg (.neg φ)) :=
  .negR (.negL (.ax List.mem_cons_self))

/-- Double negation is monotone: from `X ⊢ Y` derive `¬¬X ⊢ ¬¬Y`. -/
theorem Der.nnMono {pm : PindMode} {ctx : Nat} {X Y : BussForm ctx} (h : Der pm [X] Y) :
    Der pm [.neg (.neg X)] (.neg (.neg Y)) :=
  .negR (Der.negL' (List.mem_cons_of_mem _ List.mem_cons_self)
    (.negR (Der.negL' (List.mem_cons_of_mem _ List.mem_cons_self)
      (h.chain (.ax List.mem_cons_self)))))

/-- Triple negation collapses: `¬¬¬X ⊢ ¬X`. -/
theorem Der.tripleNeg {pm : PindMode} {ctx : Nat} (X : BussForm ctx) :
    Der pm [.neg (.neg (.neg X))] (.neg X) :=
  .negR (Der.negL' (List.mem_cons_of_mem _ List.mem_cons_self)
    ((Der.nnIntro X).chain (.ax List.mem_cons_self)))

/-! ## Section 3: Stability of Gödel–Gentzen Images -/

/-- Stability of a decidable atom from its `BASIC` excluded-middle axiom. -/
theorem atom_stable {pm : PindMode} {ctx : Nat} {P : BussForm ctx}
    (hdec : BussBasicAx ctx (.disj P (.neg P))) : Der pm [.neg (.neg P)] P :=
  .cut (.disj P (.neg P)) off (.basicAx hdec)
    (.disjL (.ax List.mem_cons_self)
      (Der.negL' (List.mem_cons_of_mem _ List.mem_cons_self) (.ax List.mem_cons_self)))

/-- **Stability (`gg_stable`):** for every bounded formula `φ`, `¬¬φᴺ ⊢ φᴺ` holds in full
intuitionistic `IS¹₂` without induction. -/
theorem gg_stable {pm : PindMode} : ∀ {ctx : Nat} (φ : BussForm ctx),
    Der pm [.neg (.neg (gg φ))] (gg φ)
  | _, .bot => Der.negL' List.mem_cons_self (.negR (.botL List.mem_cons_self))
  | _, .top => .topR
  | _, .eq t₁ t₂ => atom_stable (.eqDec t₁ t₂)
  | _, .le t₁ t₂ => atom_stable (.leDec t₁ t₂)
  | _, .neg φ => Der.tripleNeg (gg φ)
  | _, .disj φ ψ => Der.tripleNeg _
  | _, .exB t φ => Der.tripleNeg _
  | _, .exSharp t φ => Der.tripleNeg _
  | _, .conj φ ψ => by
      show Der pm [.neg (.neg (.conj (gg φ) (gg ψ)))] (.conj (gg φ) (gg ψ))
      refine .conjR ((gg_stable φ).chain ?_) ((gg_stable ψ).chain ?_)
      · exact Der.nnMono (.conjL (.ax List.mem_cons_self))
      · exact Der.nnMono (.conjL (.ax (List.mem_cons_of_mem _ List.mem_cons_self)))
  | _, .impl φ ψ => by
      show Der pm [.neg (.neg (.impl (gg φ) (gg ψ)))] (.impl (gg φ) (gg ψ))
      refine .implR off ((gg_stable ψ).chain (.negR ?_))
      refine Der.negL' (φ := .neg (.impl (gg φ) (gg ψ))) (by simp) (.negR ?_)
      exact .implL (.ax (by simp)) (Der.contra (φ := gg ψ) List.mem_cons_self (by simp))
  | _, .allB t φ => by
      show Der pm [.neg (.neg (.allB t (gg φ)))] (.allB t (gg φ))
      refine .allBR ((gg_stable φ).chain (.negR ?_))
      simp only [List.map_cons, List.map_nil, BussForm.rename]
      refine Der.negL' (φ := .neg (.allB (t.rename Fin.succ) ((gg φ).rename (liftRen Fin.succ))))
        (by simp) (.negR ?_)
      refine .allBL (.var 0) off (.ax (by simp)) ?_
      rw [rename_lift_subst_var0]
      exact Der.contra (φ := gg φ) List.mem_cons_self (by simp)
  | _, .allSharp t φ => by
      show Der pm [.neg (.neg (.allSharp t (gg φ)))] (.allSharp t (gg φ))
      refine .allSharpR ((gg_stable φ).chain (.negR ?_))
      simp only [List.map_cons, List.map_nil, BussForm.rename]
      refine Der.negL'
        (φ := .neg (.allSharp (t.rename Fin.succ) ((gg φ).rename (liftRen Fin.succ))))
        (by simp) (.negR ?_)
      refine .allSharpL (.var 0) (.ax (by simp)) ?_
      rw [rename_lift_subst_var0]
      exact Der.contra (φ := gg φ) List.mem_cons_self (by simp)

/-! ## Section 4: Quantifier-Free Formulas -/

/-- Close a membership or inclusion goal between explicitly listed contexts. -/
macro "sub_tac" : tactic =>
  `(tactic| (intro γ hγ; simp only [List.mem_cons, List.mem_singleton] at hγ ⊢; tauto))

/-- Every embedded quantifier-free `PV₁` formula is quantifier-free. -/
theorem isOpen_ofPV1QF {ctx : Nat} (φ : PV1QFFormula false ctx) : IsOpen (ofPV1QF φ) = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => simp only [ofPV1QF, IsOpen]
  | neg _ ih => simp only [ofPV1QF, IsOpen, ih]
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | impl _ _ ih1 ih2 =>
      simp only [ofPV1QF, IsOpen, ih1, ih2, Bool.and_self]

/-- Every `BASIC` axiom is quantifier-free. -/
theorem bussBasicAx_isOpen {ctx : Nat} {φ : BussForm ctx} (h : BussBasicAx ctx φ) :
    IsOpen φ = true := by
  cases h with
  | pv1Eq _ => exact isOpen_ofPV1QF _
  | _ => rfl

/-- **Excluded middle for quantifier-free formulas (`open_lem`):** `Γ ⊢ φ ∨ ¬φ` for every
quantifier-free `φ`, from the `BASIC` decidability axioms without induction. -/
theorem open_lem {pm : PindMode} : ∀ {ctx : Nat} (φ : BussForm ctx), IsOpen φ = true →
    ∀ Γ : List (BussForm ctx), Der pm Γ (.disj φ (.neg φ))
  | _, .bot, _, _ => .disjR2 (.negR (.botL List.mem_cons_self))
  | _, .top, _, _ => .disjR1 .topR
  | _, .eq t₁ t₂, _, _ => .basicAx (.eqDec t₁ t₂)
  | _, .le t₁ t₂, _, _ => .basicAx (.leDec t₁ t₂)
  | _, .neg X, h, Γ =>
      .cut (.disj X (.neg X)) off (open_lem X h Γ)
        (.disjL (.disjR2 ((Der.nnIntro X).chain (.ax List.mem_cons_self)))
          (.disjR1 (.ax List.mem_cons_self)))
  | _, .conj X Y, h, Γ =>
      have h' := Bool.and_eq_true_iff.mp h
      .cut (.disj X (.neg X)) off (open_lem X h'.1 Γ)
        (.disjL
          (.cut (.disj Y (.neg Y)) off (open_lem Y h'.2 _)
            (.disjL (.disjR1 (.conjR (.ax (by simp)) (.ax List.mem_cons_self)))
              (.disjR2 (.negR (.conjL (Der.contra (φ := Y) (by simp) (by simp)))))))
          (.disjR2 (.negR (.conjL (Der.contra (φ := X) (by simp) (by simp))))))
  | _, .disj X Y, h, Γ =>
      have h' := Bool.and_eq_true_iff.mp h
      .cut (.disj X (.neg X)) off (open_lem X h'.1 Γ)
        (.disjL (.disjR1 (.disjR1 (.ax List.mem_cons_self)))
          (.cut (.disj Y (.neg Y)) off (open_lem Y h'.2 _)
            (.disjL (.disjR1 (.disjR2 (.ax List.mem_cons_self)))
              (.disjR2 (.negR (.disjL (Der.contra (φ := X) (by simp) (by simp))
                (Der.contra (φ := Y) (by simp) (by simp))))))))
  | _, .impl X Y, h, Γ =>
      have h' := Bool.and_eq_true_iff.mp h
      .cut (.disj X (.neg X)) off (open_lem X h'.1 Γ)
        (.disjL
          (.cut (.disj Y (.neg Y)) off (open_lem Y h'.2 _)
            (.disjL (.disjR1 (.implR off (.ax (by simp))))
              (.disjR2 (.negR (.implL (.ax (by simp)) (Der.contra (φ := Y) (by simp) (by simp)))))))
          (.disjR1 (.implR off (Der.contra (φ := X) List.mem_cons_self (by simp)))))
  | _, .exB _ _, h, _ | _, .allB _ _, h, _ | _, .exSharp _ _, h, _ | _, .allSharp _ _, h, _ =>
      Bool.noConfusion h

/-- **Quantifier-free formulas are equivalent to their negative translations (`open_gg`):**
`φ ⊢ φᴺ` and `φᴺ ⊢ φ` for every quantifier-free `φ`, without induction. -/
theorem open_gg {pm : PindMode} : ∀ {ctx : Nat} (φ : BussForm ctx), IsOpen φ = true →
    Der pm [φ] (gg φ) ∧ Der pm [gg φ] φ
  | _, .bot, _ | _, .top, _ | _, .eq _ _, _ | _, .le _ _, _ =>
      ⟨.ax List.mem_cons_self, .ax List.mem_cons_self⟩
  | _, .neg X, h =>
      have ih := open_gg (pm := pm) X h
      ⟨.negR (Der.negL' (φ := X) (by simp) (ih.2.chain (.ax List.mem_cons_self))),
       .negR (Der.negL' (φ := gg X) (by simp [gg]) (ih.1.chain (.ax List.mem_cons_self)))⟩
  | _, .conj X Y, h =>
      have h' := Bool.and_eq_true_iff.mp h
      have ihX := open_gg (pm := pm) X h'.1
      have ihY := open_gg (pm := pm) Y h'.2
      ⟨.conjR (ihX.1.chain (.conjL (.ax List.mem_cons_self)))
          (ihY.1.chain (.conjL (.ax (by simp)))),
       .conjR (ihX.2.chain (.conjL (.ax List.mem_cons_self)))
          (ihY.2.chain (.conjL (.ax (by simp))))⟩
  | _, .disj X Y, h =>
      have h' := Bool.and_eq_true_iff.mp h
      have ihX := open_gg (pm := pm) X h'.1
      have ihY := open_gg (pm := pm) Y h'.2
      ⟨.negR (.conjL (IS12Gen.weaken (by sub_tac) (.disjL
          (Der.negL' (φ := gg X) (by simp) (ihX.1.chain (.ax List.mem_cons_self)))
          (Der.negL' (φ := gg Y) (by simp) (ihY.1.chain (.ax List.mem_cons_self))) :
            Der pm [.disj X Y, .neg (gg X), .neg (gg Y)] .bot))),
       .cut (.disj X (.neg X)) off (open_lem X h'.1 _)
        (.disjL (.disjR1 (.ax List.mem_cons_self))
          (.cut (.disj Y (.neg Y)) off (open_lem Y h'.2 _)
            (.disjL (.disjR2 (.ax List.mem_cons_self))
              (Der.negL' (φ := .conj (.neg (gg X)) (.neg (gg Y))) (by simp [gg])
                (.conjR
                  (.negR (Der.negL' (φ := X) (by simp) (ihX.2.chain (.ax List.mem_cons_self))))
                  (.negR (Der.negL' (φ := Y) (by simp) (ihY.2.chain (.ax List.mem_cons_self)))))))))⟩
  | _, .impl X Y, h =>
      have h' := Bool.and_eq_true_iff.mp h
      have ihX := open_gg (pm := pm) X h'.1
      have ihY := open_gg (pm := pm) Y h'.2
      ⟨.implR off (ihY.1.chain (IS12Gen.weaken (by sub_tac)
          (.implL ihX.2 (.ax List.mem_cons_self) : Der pm [.impl X Y, gg X] Y))),
       .implR off (ihY.2.chain (IS12Gen.weaken (by sub_tac)
          (.implL ihX.1 (.ax List.mem_cons_self) : Der pm [.impl (gg X) (gg Y), X] (gg Y))))⟩
  | _, .exB _ _, h | _, .allB _ _, h | _, .exSharp _ _, h | _, .allSharp _ _, h =>
      Bool.noConfusion h

/-! ## Section 5: The Negative Translation of Classical Derivations -/

/-- The intuitionistic context `Γᴺ, ¬Δᴺ` translating a classical sequent `Γ ⇒ Δ`. -/
def NN {ctx : Nat} (Γ Δ : List (BussForm ctx)) : List (BussForm ctx) :=
  Γ.map gg ++ Δ.map (fun δ => .neg (gg δ))

/-- Translating an antecedent formula prepends its negative translation. -/
@[simp] theorem NN_cons_left {ctx : Nat} (φ : BussForm ctx) (Γ Δ : List (BussForm ctx)) :
    NN (φ :: Γ) Δ = gg φ :: NN Γ Δ := rfl

/-- Membership in a translated context with a succedent formula `δ` in front. -/
@[simp] theorem mem_NN_cons_right {ctx : Nat} {x δ : BussForm ctx} {Γ Δ : List (BussForm ctx)} :
    x ∈ NN Γ (δ :: Δ) ↔ x = .neg (gg δ) ∨ x ∈ NN Γ Δ := by
  simp only [NN, List.map_cons, List.mem_append, List.mem_cons]
  tauto

/-- Antecedent formulas contribute their negative translations. -/
theorem mem_NN_left {ctx : Nat} {φ : BussForm ctx} {Γ Δ : List (BussForm ctx)} (h : φ ∈ Γ) :
    gg φ ∈ NN Γ Δ :=
  List.mem_append_left _ (List.mem_map_of_mem h)

/-- Succedent formulas contribute negated negative translations. -/
theorem mem_NN_right {ctx : Nat} {δ : BussForm ctx} {Γ Δ : List (BussForm ctx)} (h : δ ∈ Δ) :
    .neg (gg δ) ∈ NN Γ Δ :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun δ => BussForm.neg (gg δ)) h)

/-- Translated contexts are monotone in both components. -/
theorem NN_mono {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} (hΓ : ∀ γ ∈ Γ₁, γ ∈ Γ₂)
    (hΔ : ∀ δ ∈ Δ₁, δ ∈ Δ₂) : ∀ x ∈ NN Γ₁ Δ₁, x ∈ NN Γ₂ Δ₂ := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp h
    exact mem_NN_left (hΓ φ hφ)
  · obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp h
    exact mem_NN_right (hΔ δ hδ)

/-- Translation commutes with weakening by a fresh variable. -/
theorem NN_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (Γ Δ : List (BussForm ctx₁)) :
    NN (Γ.map (·.rename r)) (Δ.map (·.rename r)) = (NN Γ Δ).map (·.rename r) := by
  simp only [NN, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun x _ => gg_rename r x
  · exact List.map_congr_left fun x _ => by
      simp only [Function.comp, gg_rename, BussForm.rename]

/-- Membership in a renamed translated context lifts to the renamed target context. -/
theorem mem_map_rename_NN {ctx : Nat} {Γ Δ Γ' Δ' : List (BussForm ctx)}
    (hΓ : ∀ γ ∈ Γ, γ ∈ Γ') (hΔ : ∀ δ ∈ Δ, δ ∈ Δ') {x : BussForm (ctx + 1)}
    (hx : x ∈ NN (Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ))) :
    x ∈ (NN Γ' Δ').map (·.rename Fin.succ) := by
  rw [NN_map_rename] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map_of_mem (NN_mono hΓ hΔ y hy)

/-- Induction mode of the translation target: classical `Σ₁ᵇ`-`PIND` becomes `PIND` for
Gödel–Gentzen images; induction-free derivations stay induction-free. -/
def nnMode : Bool → PindMode
  | true => .sigmaGG
  | false => .none

/-- Close an inclusion goal between translated contexts sharing a common tail `NN Γ Δ`. -/
macro "nn_sub" : tactic =>
  `(tactic| (intro γ hγ; simp only [NN_cons_left, mem_NN_cons_right, List.mem_cons, gg] at hγ ⊢; tauto))

/-- **Negative translation of classical `S¹₂` into intuitionistic `IS¹₂`
(`s12_double_negation_to_is12`).** Every classical derivation `S12Full ind Γ Δ` yields an
intuitionistic derivation of `Γᴺ, ¬Δᴺ ⇒ ⊥` in full `IS¹₂` with induction mode `nnMode ind`
(classical `Σ₁ᵇ`-`PIND` becomes `PIND` for Gödel–Gentzen images of `Σ₁ᵇ` formulas). -/
theorem s12_double_negation_to_is12 {ind : Bool} {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : S12Full ind Γ Δ) : Der (nnMode ind) (NN Γ Δ) .bot := by
  induction π with
  | ax h1 h2 => exact Der.contra (mem_NN_left h1) (mem_NN_right h2)
  | @basicAx ctx Γ Δ φ h hm =>
      exact Der.negL' (mem_NN_right hm) ((open_gg φ (bussBasicAx_isOpen h)).1.chain (.basicAx h))
  | botL h => exact .botL (mem_NN_left h)
  | topR h => exact Der.negL' (mem_NN_right h) .topR
  | weaken hΓ hΔ _ ih => exact ih.wk (NN_mono hΓ hΔ)
  | eqRefl t h => exact Der.negL' (mem_NN_right h) (.eqRefl t)
  | @eqSubst ctx Γ Δ t₁ t₂ φ =>
      have h0 : gg (.eq t₁ t₂) ∈ NN (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ)
          (φ.subst (substOne t₂) :: Δ) := mem_NN_left List.mem_cons_self
      have h1 : gg (φ.subst (substOne t₁)) ∈ NN (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ)
          (φ.subst (substOne t₂) :: Δ) := mem_NN_left (List.mem_cons_of_mem _ List.mem_cons_self)
      have h2 : .neg (gg (φ.subst (substOne t₂))) ∈ NN (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ)
          (φ.subst (substOne t₂) :: Δ) := mem_NN_right List.mem_cons_self
      rw [gg_subst] at h1 h2
      exact Der.negL' h2 (IS12Gen.weaken (Γ₁ := .eq t₁ t₂ :: (gg φ).subst (substOne t₁) :: _)
        (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact h0
        rcases List.mem_cons.mp h with rfl | h'
        · exact h1
        · exact h') (IS12Gen.eqSubst t₁ t₂ (gg φ)))
  | negL _ ih => exact ih.wk (by nn_sub)
  | @negR ctx Γ Δ φ _ ih =>
      exact Der.negL' (φ := .neg (gg φ)) (mem_NN_right List.mem_cons_self) (.negR (ih.wk (by nn_sub)))
  | conjL _ ih => exact .conjL ih
  | @conjR ctx Γ Δ φ ψ _ _ ih1 ih2 =>
      exact Der.negL' (φ := .conj (gg φ) (gg ψ)) (mem_NN_right List.mem_cons_self)
        (.conjR ((gg_stable φ).chain (.negR (ih1.wk (by nn_sub))))
          ((gg_stable ψ).chain (.negR (ih2.wk (by nn_sub)))))
  | @disjL ctx Γ Δ φ ψ _ _ ih1 ih2 =>
      exact Der.negL' (φ := .conj (.neg (gg φ)) (.neg (gg ψ))) List.mem_cons_self
        (.conjR (.negR (ih1.wk (by nn_sub))) (.negR (ih2.wk (by nn_sub))))
  | @disjR ctx Γ Δ φ ψ _ ih =>
      exact Der.negL' (φ := .neg (.conj (.neg (gg φ)) (.neg (gg ψ))))
        (mem_NN_right List.mem_cons_self) (.negR (.conjL (ih.wk (by nn_sub))))
  | @implL ctx Γ Δ φ ψ _ _ ih1 ih2 =>
      exact .implL ((gg_stable φ).chain (.negR (ih1.wk (by nn_sub)))) ih2
  | @implR ctx Γ Δ φ ψ _ ih =>
      exact Der.negL' (φ := .impl (gg φ) (gg ψ)) (mem_NN_right List.mem_cons_self)
        (.implR off ((gg_stable ψ).chain (.negR (ih.wk (by nn_sub)))))
  | @cut ctx Γ Δ A _ _ ih1 ih2 =>
      exact .cut (.neg (gg A)) off (.negR ih2) (ih1.wk (by nn_sub))
  | @exBL ctx Γ Δ t φ _ ih =>
      refine Der.negL' (φ := .allB t (.neg (gg φ))) List.mem_cons_self (.allBR (.negR ?_))
      refine ih.wk fun γ hγ => ?_
      rw [NN_cons_left, NN_cons_left] at hγ
      rcases List.mem_cons.mp hγ with rfl | h
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          ((mem_map_rename_NN (fun _ h => h) (fun _ h => h) h'))))
  | @exSharpL ctx Γ Δ t φ _ ih =>
      refine Der.negL' (φ := .allSharp t (.neg (gg φ))) List.mem_cons_self (.allSharpR (.negR ?_))
      refine ih.wk fun γ hγ => ?_
      rw [NN_cons_left, NN_cons_left] at hγ
      rcases List.mem_cons.mp hγ with rfl | h
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          ((mem_map_rename_NN (fun _ h => h) (fun _ h => h) h'))))
  | @exBR ctx Γ Δ t φ u _ _ ih1 ih2 =>
      have hle : Der (nnMode ind) (NN Γ (.exB t φ :: Δ)) (.le u t) :=
        (gg_stable (.le u t)).chain (.negR (ih1.wk (by nn_sub)))
      have ih2' : Der (nnMode ind) (.neg (gg (φ.subst (substOne u))) :: NN Γ (.exB t φ :: Δ)) .bot :=
        ih2.wk (by nn_sub)
      rw [gg_subst] at ih2'
      exact Der.negL' (φ := .neg (.allB t (.neg (gg φ)))) (mem_NN_right List.mem_cons_self)
        (.negR (.allBL u off hle ih2'))
  | @exSharpR ctx Γ Δ t φ u _ _ ih1 ih2 =>
      have hle : Der (nnMode ind) (NN Γ (.exSharp t φ :: Δ)) (.le u (bitLenTerm t)) :=
        (gg_stable (.le u (bitLenTerm t))).chain (.negR (ih1.wk (by nn_sub)))
      have ih2' : Der (nnMode ind)
          (.neg (gg (φ.subst (substOne u))) :: NN Γ (.exSharp t φ :: Δ)) .bot :=
        ih2.wk (by nn_sub)
      rw [gg_subst] at ih2'
      exact Der.negL' (φ := .neg (.allSharp t (.neg (gg φ)))) (mem_NN_right List.mem_cons_self)
        (.negR (.allSharpL u hle ih2'))
  | @allBL ctx Γ Δ t φ u _ _ ih1 ih2 =>
      have hle : Der (nnMode ind) (NN Γ Δ) (.le u t) :=
        (gg_stable (.le u t)).chain (.negR (ih1.wk (by nn_sub)))
      have ih2' : Der (nnMode ind) (gg (φ.subst (substOne u)) :: NN Γ Δ) .bot := ih2
      rw [gg_subst] at ih2'
      exact .allBL u off hle ih2'
  | @allSharpL ctx Γ Δ t φ u _ _ ih1 ih2 =>
      have hle : Der (nnMode ind) (NN Γ Δ) (.le u (bitLenTerm t)) :=
        (gg_stable (.le u (bitLenTerm t))).chain (.negR (ih1.wk (by nn_sub)))
      have ih2' : Der (nnMode ind) (gg (φ.subst (substOne u)) :: NN Γ Δ) .bot := ih2
      rw [gg_subst] at ih2'
      exact .allSharpL u hle ih2'
  | @allBR ctx Γ Δ t φ _ ih =>
      refine Der.negL' (φ := .allB t (gg φ)) (mem_NN_right List.mem_cons_self)
        (.allBR ((gg_stable φ).chain (.negR (ih.wk fun γ hγ => ?_))))
      rw [NN_cons_left, List.mem_cons, mem_NN_cons_right] at hγ
      rcases hγ with rfl | rfl | h
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (mem_map_rename_NN (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) h))
  | @allSharpR ctx Γ Δ t φ _ ih =>
      refine Der.negL' (φ := .allSharp t (gg φ)) (mem_NN_right List.mem_cons_self)
        (.allSharpR ((gg_stable φ).chain (.negR (ih.wk fun γ hγ => ?_))))
      rw [NN_cons_left, List.mem_cons, mem_NN_cons_right] at hγ
      rcases hγ with rfl | rfl | h
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (mem_map_rename_NN (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) h))
  | @pind ctx Γ Δ φ t hind hφ _ _ ih0 ih1 =>
      subst hind
      have base : Der (nnMode true) (NN Γ (φ.subst (substOne t) :: Δ))
          ((gg φ).subst (substOne zeroTerm)) := by
        have h : Der (nnMode true) (NN Γ (φ.subst (substOne t) :: Δ))
            (gg (φ.subst (substOne zeroTerm))) :=
          (gg_stable (φ.subst (substOne zeroTerm))).chain (.negR (ih0.wk (by nn_sub)))
        rwa [gg_subst] at h
      have step : Der (nnMode true)
          ((gg φ).subst (substZeroInPlace (halfTerm (.var 0))) ::
            (NN Γ (φ.subst (substOne t) :: Δ)).map (·.rename Fin.succ)) (gg φ) := by
        refine (gg_stable φ).chain (.negR (ih1.wk fun γ hγ => ?_))
        rw [NN_cons_left, List.mem_cons, mem_NN_cons_right] at hγ
        rcases hγ with rfl | rfl | h
        · rw [gg_subst]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (mem_map_rename_NN (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) h))
      have hmem : .neg ((gg φ).subst (substOne t)) ∈ NN Γ (φ.subst (substOne t) :: Δ) := by
        rw [← gg_subst]; exact mem_NN_right List.mem_cons_self
      exact Der.negL' hmem (.pindGG φ t rfl hφ base step)

/-! ## Section 6: Conservativity Corollaries of the Negative Translation -/

/-- Classical theorems are intuitionistic theorems after negative translation: `S12Full ⊢ φ`
implies `φᴺ` in full `IS¹₂` with induction mode `nnMode ind`. -/
theorem s12_proves_implies_is12_proves_gg {ind : Bool} {ctx : Nat} {φ : BussForm ctx}
    (π : S12Full ind [] [φ]) : Der (nnMode ind) [] (gg φ) :=
  (gg_stable φ).chain (.negR (s12_double_negation_to_is12 π))

/-- **Quantifier-free conservativity (`s12_open_conservative`):** every quantifier-free classical
theorem is an intuitionistic theorem. -/
theorem s12_open_conservative {ind : Bool} {ctx : Nat} {θ : BussForm ctx} (hθ : IsOpen θ = true)
    (π : S12Full ind [] [θ]) : Der (nnMode ind) [] θ :=
  (open_gg θ hθ).2.chain (s12_proves_implies_is12_proves_gg π)

/-- Positive existential bounded formulas: quantifier-free formulas closed under `∧`, `∨`,
`∃y ≤ t`, and `∃y ≤ |t|` (a strict subclass of `Σ₁ᵇ`, the bounded analogue of `∃`-`PV`
formulas). -/
def IsPosEx : ∀ {ctx : Nat}, BussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsOpen φ
  | _, .impl φ ψ => IsOpen φ && IsOpen ψ
  | _, .conj φ ψ | _, .disj φ ψ => IsPosEx φ && IsPosEx ψ
  | _, .exB _ φ | _, .exSharp _ φ => IsPosEx φ
  | _, .allB _ _ | _, .allSharp _ _ => false

/-- Every positive existential formula is `Σ₁ᵇ`. -/
theorem isSigma1b_of_isPosEx : ∀ {ctx : Nat} {φ : BussForm ctx},
    IsPosEx φ = true → IsSigma1b φ = true
  | _, .bot, _ | _, .top, _ | _, .eq _ _, _ | _, .le _ _, _ => rfl
  | _, .neg φ, h => isSigma0b_of_isOpen (φ := φ) h
  | _, .impl _ _, h =>
      have h' := Bool.and_eq_true_iff.mp h
      Bool.and_eq_true_iff.mpr ⟨isSigma0b_of_isOpen h'.1,
        isSigma1b_of_isSigma0b (isSigma0b_of_isOpen h'.2)⟩
  | _, .conj φ ψ, h | _, .disj φ ψ, h =>
      have h' := Bool.and_eq_true_iff.mp h
      Bool.and_eq_true_iff.mpr ⟨isSigma1b_of_isPosEx (φ := φ) h'.1, isSigma1b_of_isPosEx (φ := ψ) h'.2⟩
  | _, .exB _ φ, h | _, .exSharp _ φ, h => isSigma1b_of_isPosEx (φ := φ) h
  | _, .allB _ _, h | _, .allSharp _ _, h => Bool.noConfusion h

/-- Double negations distribute over conjunction: `¬¬X, ¬¬Y ⊢ ¬¬(X ∧ Y)`. -/
theorem Der.nnConj {pm : PindMode} {ctx : Nat} (X Y : BussForm ctx) :
    Der pm [.neg (.neg X), .neg (.neg Y)] (.neg (.neg (.conj X Y))) :=
  .negR (Der.negL' (φ := .neg X) (by simp) (.negR (Der.negL' (φ := .neg Y) (by simp)
    (.negR (Der.negL' (φ := .conj X Y) (by simp) (.conjR (.ax (by simp)) (.ax (by simp))))))))

/-- Quantifier-free formulas yield their double negations from their negative translations. -/
theorem open_gg_nn {pm : PindMode} {ctx : Nat} (φ : BussForm ctx) (h : IsOpen φ = true) :
    Der pm [gg φ] (.neg (.neg φ)) :=
  (Der.nnIntro φ).chain (open_gg φ h).2

/-- For positive existential `φ`, the negative translation implies the double negation:
`φᴺ ⊢ ¬¬φ`. -/
theorem posEx_gg_nn {pm : PindMode} : ∀ {ctx : Nat} (φ : BussForm ctx), IsPosEx φ = true →
    Der pm [gg φ] (.neg (.neg φ))
  | _, .bot, _ => open_gg_nn _ rfl
  | _, .top, _ => open_gg_nn _ rfl
  | _, .eq _ _, _ => open_gg_nn _ rfl
  | _, .le _ _, _ => open_gg_nn _ rfl
  | _, .neg X, h => open_gg_nn (.neg X) h
  | _, .impl X Y, h => open_gg_nn (.impl X Y) h
  | _, .conj X Y, h => by
      have h' := Bool.and_eq_true_iff.mp h
      show Der pm [.conj (gg X) (gg Y)] _
      exact Der.chain2 (Der.nnConj X Y) ((posEx_gg_nn X h'.1).chain (.conjL (.ax List.mem_cons_self)))
        ((posEx_gg_nn Y h'.2).chain (.conjL (.ax (by simp))))
  | _, .disj X Y, h => by
      have h' := Bool.and_eq_true_iff.mp h
      show Der pm [.neg (.conj (.neg (gg X)) (.neg (gg Y)))] (.neg (.neg (.disj X Y)))
      refine .negR (Der.negL' (φ := .conj (.neg (gg X)) (.neg (gg Y))) (by simp) (.conjR ?_ ?_))
      · refine .negR (.cut (.neg (.neg X)) off ((posEx_gg_nn X h'.1).chain (.ax List.mem_cons_self)) ?_)
        refine Der.negL' (φ := .neg X) List.mem_cons_self (.negR ?_)
        exact Der.negL' (φ := .disj X Y) (by simp) (.disjR1 (.ax List.mem_cons_self))
      · refine .negR (.cut (.neg (.neg Y)) off ((posEx_gg_nn Y h'.2).chain (.ax List.mem_cons_self)) ?_)
        refine Der.negL' (φ := .neg Y) List.mem_cons_self (.negR ?_)
        exact Der.negL' (φ := .disj X Y) (by simp) (.disjR2 (.ax List.mem_cons_self))
  | _, .exB t X, h => by
      show Der pm [.neg (.allB t (.neg (gg X)))] (.neg (.neg (.exB t X)))
      refine .negR (Der.negL' (φ := .allB t (.neg (gg X))) (by simp) (.allBR (.negR ?_)))
      simp only [List.map_cons, List.map_nil]
      refine .cut (.neg (.neg X)) off ((posEx_gg_nn X h).chain (.ax List.mem_cons_self)) ?_
      refine Der.negL' (φ := .neg X) List.mem_cons_self (.negR ?_)
      refine Der.negL' (φ := (BussForm.exB t X).rename Fin.succ) (by simp [BussForm.rename]) ?_
      refine .exBR (.var 0) (.ax (by simp)) ?_
      rw [rename_lift_subst_var0]
      exact .ax List.mem_cons_self
  | _, .exSharp t X, h => by
      show Der pm [.neg (.allSharp t (.neg (gg X)))] (.neg (.neg (.exSharp t X)))
      refine .negR (Der.negL' (φ := .allSharp t (.neg (gg X))) (by simp) (.allSharpR (.negR ?_)))
      simp only [List.map_cons, List.map_nil]
      refine .cut (.neg (.neg X)) off ((posEx_gg_nn X h).chain (.ax List.mem_cons_self)) ?_
      refine Der.negL' (φ := .neg X) List.mem_cons_self (.negR ?_)
      refine Der.negL' (φ := (BussForm.exSharp t X).rename Fin.succ) (by simp [BussForm.rename]) ?_
      refine .exSharpR (.var 0) (.ax (by simp)) ?_
      rw [rename_lift_subst_var0]
      exact .ax List.mem_cons_self
  | _, .allB _ _, h | _, .allSharp _ _, h => Bool.noConfusion h

/-- **Double-negation conservativity (`s12_to_is12_double_negation_conservative`).** If classical
`S12Full ind` proves a positive existential formula `B` (for instance `∃y ≤ t, θ` with `θ`
quantifier-free), then `¬¬B` is provable in full intuitionistic `IS¹₂` with induction mode
`nnMode ind`. -/
theorem s12_to_is12_double_negation_conservative {ind : Bool} {ctx : Nat} {B : BussForm ctx}
    (hB : IsPosEx B = true) (π : S12Full ind [] [B]) : Der (nnMode ind) [] (.neg (.neg B)) :=
  (posEx_gg_nn B hB).chain (s12_proves_implies_is12_proves_gg π)

/-- Buss normal-form classical proofs of positive existential formulas yield `¬¬`-proofs in
`IS12NN`. -/
theorem s12_normal_form_to_is12nn_double_negation {ctx : Nat} {B : BussForm ctx}
    (hB : IsPosEx B = true) (π : S12Proof [] [B]) : IS12NN [] (.neg (.neg B)) :=
  s12_to_is12_double_negation_conservative hB (s12_normal_form_embeds π)

/-! ## Section 7: Friedman's `A`-Translation and Induction-Free Conservativity -/

/-! ### Substitution Algebra -/

/-- Composition of renamings on terms. -/
theorem term_rename_rename {c₁ c₂ c₃ : Nat} (r : Fin c₁ → Fin c₂) (r' : Fin c₂ → Fin c₃) :
    ∀ t : PV1Term false c₁, (t.rename r).rename r' = t.rename (fun i => r' (r i))
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename]
      congr 1
      funext j
      exact term_rename_rename r r' (args j)

/-- Substitution after renaming on terms. -/
theorem term_subst_rename {c₁ c₂ c₃ : Nat} (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term false c₃) :
    ∀ t : PV1Term false c₁, (t.rename r).subst σ = t.subst (fun i => σ (r i))
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1
      funext j
      exact term_subst_rename r σ (args j)

/-- Renaming after substitution on terms. -/
theorem term_rename_subst {c₁ c₂ c₃ : Nat} (σ : Fin c₁ → PV1Term false c₂) (r : Fin c₂ → Fin c₃) :
    ∀ t : PV1Term false c₁, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1
      funext j
      exact term_rename_subst σ r (args j)

/-- Substitution by variables is the identity on terms. -/
theorem term_subst_var {c : Nat} : ∀ t : PV1Term false c, t.subst PV1Term.var = t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst]
      congr 1
      funext j
      exact term_subst_var (args j)

/-- Lifting commutes with composition of renamings. -/
theorem liftRen_comp {c₁ c₂ c₃ : Nat} (r : Fin c₁ → Fin c₂) (r' : Fin c₂ → Fin c₃) :
    (fun i => liftRen r' (liftRen r i)) = liftRen (fun i => r' (r i)) := by
  funext i; cases i using Fin.cases <;> rfl

/-- Lifting commutes with substitution after renaming. -/
theorem liftSubst_liftRen {c₁ c₂ c₃ : Nat} (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term false c₃) :
    (fun i => liftSubst σ (liftRen r i)) = liftSubst (fun i => σ (r i)) := by
  funext i; cases i using Fin.cases <;> rfl

/-- Lifting commutes with renaming after substitution. -/
theorem liftSubst_rename {c₁ c₂ c₃ : Nat} (σ : Fin c₁ → PV1Term false c₂) (r : Fin c₂ → Fin c₃) :
    (fun i => (liftSubst σ i).rename (liftRen r)) = liftSubst (fun i => (σ i).rename r) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      change ((σ j).rename Fin.succ).rename (liftRen r) = ((σ j).rename r).rename Fin.succ
      rw [term_rename_rename, term_rename_rename]
      rfl

/-- Lifting the variable substitution yields the variable substitution. -/
theorem liftSubst_var {c : Nat} : liftSubst (PV1Term.var (b := false) (ctx := c)) = PV1Term.var := by
  funext i; cases i using Fin.cases <;> rfl

/-- Composition of renamings on formulas. -/
theorem form_rename_rename : ∀ {c₁ c₂ c₃ : Nat} (r : Fin c₁ → Fin c₂) (r' : Fin c₂ → Fin c₃)
    (φ : BussForm c₁), (φ.rename r).rename r' = φ.rename (fun i => r' (r i))
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, _, r, r', .eq t₁ t₂ | _, _, _, r, r', .le t₁ t₂ => by
      simp only [BussForm.rename, term_rename_rename]
  | _, _, _, r, r', .neg φ => by simp only [BussForm.rename, form_rename_rename r r' φ]
  | _, _, _, r, r', .conj φ ψ | _, _, _, r, r', .disj φ ψ | _, _, _, r, r', .impl φ ψ => by
      simp only [BussForm.rename, form_rename_rename r r' φ, form_rename_rename r r' ψ]
  | _, _, _, r, r', .exB t φ | _, _, _, r, r', .allB t φ | _, _, _, r, r', .exSharp t φ
  | _, _, _, r, r', .allSharp t φ => by
      simp only [BussForm.rename, term_rename_rename, form_rename_rename (liftRen r) (liftRen r') φ,
        liftRen_comp]

/-- Substitution after renaming on formulas. -/
theorem form_subst_rename : ∀ {c₁ c₂ c₃ : Nat} (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term false c₃)
    (φ : BussForm c₁), (φ.rename r).subst σ = φ.subst (fun i => σ (r i))
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, _, r, σ, .eq t₁ t₂ | _, _, _, r, σ, .le t₁ t₂ => by
      simp only [BussForm.rename, BussForm.subst, term_subst_rename]
  | _, _, _, r, σ, .neg φ => by simp only [BussForm.rename, BussForm.subst, form_subst_rename r σ φ]
  | _, _, _, r, σ, .conj φ ψ | _, _, _, r, σ, .disj φ ψ | _, _, _, r, σ, .impl φ ψ => by
      simp only [BussForm.rename, BussForm.subst, form_subst_rename r σ φ, form_subst_rename r σ ψ]
  | _, _, _, r, σ, .exB t φ | _, _, _, r, σ, .allB t φ | _, _, _, r, σ, .exSharp t φ
  | _, _, _, r, σ, .allSharp t φ => by
      simp only [BussForm.rename, BussForm.subst, term_subst_rename,
        form_subst_rename (liftRen r) (liftSubst σ) φ, liftSubst_liftRen]

/-- Renaming after substitution on formulas. -/
theorem form_rename_subst : ∀ {c₁ c₂ c₃ : Nat} (σ : Fin c₁ → PV1Term false c₂) (r : Fin c₂ → Fin c₃)
    (φ : BussForm c₁), (φ.subst σ).rename r = φ.subst (fun i => (σ i).rename r)
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, _, σ, r, .eq t₁ t₂ | _, _, _, σ, r, .le t₁ t₂ => by
      simp only [BussForm.rename, BussForm.subst, term_rename_subst]
  | _, _, _, σ, r, .neg φ => by simp only [BussForm.rename, BussForm.subst, form_rename_subst σ r φ]
  | _, _, _, σ, r, .conj φ ψ | _, _, _, σ, r, .disj φ ψ | _, _, _, σ, r, .impl φ ψ => by
      simp only [BussForm.rename, BussForm.subst, form_rename_subst σ r φ, form_rename_subst σ r ψ]
  | _, _, _, σ, r, .exB t φ | _, _, _, σ, r, .allB t φ | _, _, _, σ, r, .exSharp t φ
  | _, _, _, σ, r, .allSharp t φ => by
      simp only [BussForm.rename, BussForm.subst, term_rename_subst,
        form_rename_subst (liftSubst σ) (liftRen r) φ, liftSubst_rename]

/-- Substitution by variables is the identity on formulas. -/
theorem form_subst_var : ∀ {c : Nat} (φ : BussForm c), φ.subst PV1Term.var = φ
  | _, .bot | _, .top => rfl
  | _, .eq t₁ t₂ | _, .le t₁ t₂ => by simp only [BussForm.subst, term_subst_var]
  | _, .neg φ => by simp only [BussForm.subst, form_subst_var φ]
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => by
      simp only [BussForm.subst, form_subst_var φ, form_subst_var ψ]
  | _, .exB t φ | _, .allB t φ | _, .exSharp t φ | _, .allSharp t φ => by
      simp only [BussForm.subst, term_subst_var, liftSubst_var, form_subst_var φ]

/-- Composition of substitutions on terms. -/
theorem term_subst_subst {c₁ c₂ c₃ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (τ : Fin c₂ → PV1Term false c₃) :
    ∀ t : PV1Term false c₁, (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ)
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst]
      congr 1
      funext j
      exact term_subst_subst σ τ (args j)

/-- Lifting commutes with composition of substitutions. -/
theorem liftSubst_subst {c₁ c₂ c₃ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (τ : Fin c₂ → PV1Term false c₃) :
    (fun i => (liftSubst σ i).subst (liftSubst τ)) = liftSubst (fun i => (σ i).subst τ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      change ((σ j).rename Fin.succ).subst (liftSubst τ) = ((σ j).subst τ).rename Fin.succ
      rw [term_subst_rename, term_rename_subst]
      rfl

/-- Composition of substitutions on formulas. -/
theorem form_subst_subst : ∀ {c₁ c₂ c₃ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (τ : Fin c₂ → PV1Term false c₃) (φ : BussForm c₁),
    (φ.subst σ).subst τ = φ.subst (fun i => (σ i).subst τ)
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, _, σ, τ, .eq t₁ t₂ | _, _, _, σ, τ, .le t₁ t₂ => by
      simp only [BussForm.subst, term_subst_subst]
  | _, _, _, σ, τ, .neg φ => by simp only [BussForm.subst, form_subst_subst σ τ φ]
  | _, _, _, σ, τ, .conj φ ψ | _, _, _, σ, τ, .disj φ ψ | _, _, _, σ, τ, .impl φ ψ => by
      simp only [BussForm.subst, form_subst_subst σ τ φ, form_subst_subst σ τ ψ]
  | _, _, _, σ, τ, .exB t φ | _, _, _, σ, τ, .allB t φ | _, _, _, σ, τ, .exSharp t φ
  | _, _, _, σ, τ, .allSharp t φ => by
      simp only [BussForm.subst, term_subst_subst, form_subst_subst (liftSubst σ) (liftSubst τ) φ,
        liftSubst_subst]

/-- Weakening commutes with renaming under a binder. -/
theorem rename_succ_comm {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (A : BussForm c₁) :
    (A.rename Fin.succ).rename (liftRen r) = (A.rename r).rename Fin.succ := by
  rw [form_rename_rename, form_rename_rename]
  rfl

/-- Weakening commutes with substitution under a binder. -/
theorem subst_succ_comm {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) (A : BussForm c₁) :
    (A.rename Fin.succ).subst (liftSubst σ) = (A.subst σ).rename Fin.succ := by
  rw [form_subst_rename, form_rename_subst]
  rfl

/-! ### The `A`-Translation -/

/-- Friedman's `A`-translation `φ ↦ φᴬ`: `⊥` becomes `A`, atoms `P` become `P ∨ A`, negation
`¬φ` becomes `φᴬ → A`, and all other connectives are translated homomorphically (with `A`
weakened under binders). -/
def atr : ∀ {ctx : Nat}, BussForm ctx → BussForm ctx → BussForm ctx
  | _, A, .bot => A
  | _, _, .top => .top
  | _, A, .eq t₁ t₂ => .disj (.eq t₁ t₂) A
  | _, A, .le t₁ t₂ => .disj (.le t₁ t₂) A
  | _, A, .neg φ => .impl (atr A φ) A
  | _, A, .conj φ ψ => .conj (atr A φ) (atr A ψ)
  | _, A, .disj φ ψ => .disj (atr A φ) (atr A ψ)
  | _, A, .impl φ ψ => .impl (atr A φ) (atr A ψ)
  | _, A, .exB t φ => .exB t (atr (A.rename Fin.succ) φ)
  | _, A, .allB t φ => .allB t (atr (A.rename Fin.succ) φ)
  | _, A, .exSharp t φ => .exSharp t (atr (A.rename Fin.succ) φ)
  | _, A, .allSharp t φ => .allSharp t (atr (A.rename Fin.succ) φ)

/-- The `A`-translation commutes with renaming. -/
theorem atr_rename : ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (A φ : BussForm c₁),
    (atr A φ).rename r = atr (A.rename r) (φ.rename r)
  | _, _, _, _, .bot | _, _, _, _, .top | _, _, _, _, .eq _ _ | _, _, _, _, .le _ _ => rfl
  | _, _, r, A, .neg φ => by simp only [atr, BussForm.rename, atr_rename r A φ]
  | _, _, r, A, .conj φ ψ | _, _, r, A, .disj φ ψ | _, _, r, A, .impl φ ψ => by
      simp only [atr, BussForm.rename, atr_rename r A φ, atr_rename r A ψ]
  | _, _, r, A, .exB t φ | _, _, r, A, .allB t φ | _, _, r, A, .exSharp t φ
  | _, _, r, A, .allSharp t φ => by
      simp only [atr, BussForm.rename, atr_rename (liftRen r) _ φ, rename_succ_comm]

/-- The `A`-translation commutes with substitution. -/
theorem atr_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) (A φ : BussForm c₁),
    (atr A φ).subst σ = atr (A.subst σ) (φ.subst σ)
  | _, _, _, _, .bot | _, _, _, _, .top | _, _, _, _, .eq _ _ | _, _, _, _, .le _ _ => rfl
  | _, _, σ, A, .neg φ => by simp only [atr, BussForm.subst, atr_subst σ A φ]
  | _, _, σ, A, .conj φ ψ | _, _, σ, A, .disj φ ψ | _, _, σ, A, .impl φ ψ => by
      simp only [atr, BussForm.subst, atr_subst σ A φ, atr_subst σ A ψ]
  | _, _, σ, A, .exB t φ | _, _, σ, A, .allB t φ | _, _, σ, A, .exSharp t φ
  | _, _, σ, A, .allSharp t φ => by
      simp only [atr, BussForm.subst, atr_subst (liftSubst σ) _ φ, subst_succ_comm]

/-- Instantiating a weakened `A`-translation: `(φ^{A↑})(u) = (φ(u))ᴬ`. -/
theorem atr_substOne {ctx : Nat} (A : BussForm ctx) (φ : BussForm (ctx + 1)) (u : PV1Term false ctx) :
    (atr (A.rename Fin.succ) φ).subst (substOne u) = atr A (φ.subst (substOne u)) := by
  rw [atr_subst, rename_succ_subst]

/-- `A`-translating a weakened context commutes with weakening. -/
theorem map_atr_rename {ctx : Nat} (A : BussForm ctx) (Γ : List (BussForm ctx)) :
    (Γ.map (·.rename Fin.succ)).map (atr (A.rename Fin.succ)) =
      (Γ.map (atr A)).map (·.rename Fin.succ) := by
  simp only [List.map_map]
  exact List.map_congr_left fun x _ => (atr_rename Fin.succ A x).symm

/-- `A` implies every `A`-translated formula (substitution-generalized form). -/
theorem subst_imp_atr {pm : PindMode} : ∀ {n m : Nat} (φ B : BussForm n) (σ : Fin n → PV1Term false m),
    Der pm [B.subst σ] ((atr B φ).subst σ)
  | _, _, .bot, _, _ => .ax List.mem_cons_self
  | _, _, .top, _, _ => .topR
  | _, _, .eq _ _, _, _ | _, _, .le _ _, _, _ => .disjR2 (.ax List.mem_cons_self)
  | _, _, .neg _, _, _ => .implR off (.ax (by simp))
  | _, _, .conj φ ψ, B, σ => .conjR (subst_imp_atr φ B σ) (subst_imp_atr ψ B σ)
  | _, _, .disj φ _, B, σ => .disjR1 (subst_imp_atr φ B σ)
  | _, _, .impl _ ψ, B, σ =>
      .implR off ((subst_imp_atr ψ B σ).wk fun _ h => List.mem_cons_of_mem _ h)
  | _, _, .exB t φ, B, σ => by
      show Der pm [B.subst σ] (.exB (t.subst σ) ((atr (B.rename Fin.succ) φ).subst (liftSubst σ)))
      refine .exBR zeroTerm (.basicAx (.leZero _)) ?_
      rw [form_subst_subst]
      have h := subst_imp_atr (pm := pm) φ (B.rename Fin.succ)
        (fun i => (liftSubst σ i).subst (substOne zeroTerm))
      rwa [form_subst_rename, show (fun i => (liftSubst σ (Fin.succ i)).subst (substOne zeroTerm)) = σ
        from funext fun i => term_subst_rename_id Fin.succ _ (fun _ => rfl) (σ i)] at h
  | _, _, .exSharp t φ, B, σ => by
      show Der pm [B.subst σ]
        (.exSharp (t.subst σ) ((atr (B.rename Fin.succ) φ).subst (liftSubst σ)))
      refine .exSharpR zeroTerm (.basicAx (.leZero _)) ?_
      rw [form_subst_subst]
      have h := subst_imp_atr (pm := pm) φ (B.rename Fin.succ)
        (fun i => (liftSubst σ i).subst (substOne zeroTerm))
      rwa [form_subst_rename, show (fun i => (liftSubst σ (Fin.succ i)).subst (substOne zeroTerm)) = σ
        from funext fun i => term_subst_rename_id Fin.succ _ (fun _ => rfl) (σ i)] at h
  | _, _, .allB t φ, B, σ => by
      show Der pm [B.subst σ] (.allB (t.subst σ) ((atr (B.rename Fin.succ) φ).subst (liftSubst σ)))
      refine .allBR ((subst_imp_atr φ (B.rename Fin.succ) (liftSubst σ)).wk fun γ hγ => ?_)
      rw [subst_succ_comm] at hγ
      rcases List.mem_singleton.mp hγ with rfl
      exact List.mem_cons_of_mem _ List.mem_cons_self
  | _, _, .allSharp t φ, B, σ => by
      show Der pm [B.subst σ]
        (.allSharp (t.subst σ) ((atr (B.rename Fin.succ) φ).subst (liftSubst σ)))
      refine .allSharpR ((subst_imp_atr φ (B.rename Fin.succ) (liftSubst σ)).wk fun γ hγ => ?_)
      rw [subst_succ_comm] at hγ
      rcases List.mem_singleton.mp hγ with rfl
      exact List.mem_cons_of_mem _ List.mem_cons_self

/-- `A` implies every `A`-translated formula: `A ⊢ φᴬ`. -/
theorem imp_atr {pm : PindMode} {n : Nat} (A φ : BussForm n) : Der pm [A] (atr A φ) := by
  have h := subst_imp_atr (pm := pm) φ A PV1Term.var
  rwa [form_subst_var, form_subst_var] at h

/-- Distribution: `X ∨ A, Y ∨ A ⊢ (X ∧ Y) ∨ A`. -/
theorem Der.orConj {pm : PindMode} {ctx : Nat} (X Y A : BussForm ctx) :
    Der pm [.disj X A, .disj Y A] (.disj (.conj X Y) A) :=
  .disjL (IS12Gen.weaken (by sub_tac)
      (.disjL (.disjR1 (.conjR (.ax (by simp)) (.ax List.mem_cons_self)))
        (.disjR2 (.ax List.mem_cons_self)) : Der pm [.disj Y A, X] (.disj (.conj X Y) A)))
    (.disjR2 (.ax List.mem_cons_self))

/-- `X ∨ A ⊢ (X ∨ Y) ∨ A`. -/
theorem Der.orLeft {pm : PindMode} {ctx : Nat} (X Y A : BussForm ctx) :
    Der pm [.disj X A] (.disj (.disj X Y) A) :=
  .disjL (.disjR1 (.disjR1 (.ax List.mem_cons_self))) (.disjR2 (.ax List.mem_cons_self))

/-- `Y ∨ A ⊢ (X ∨ Y) ∨ A`. -/
theorem Der.orRight {pm : PindMode} {ctx : Nat} (X Y A : BussForm ctx) :
    Der pm [.disj Y A] (.disj (.disj X Y) A) :=
  .disjL (.disjR1 (.disjR2 (.ax List.mem_cons_self))) (.disjR2 (.ax List.mem_cons_self))

/-- Quantifier-free formulas and their `A`-translations: `θ ⊢ θᴬ` and `θᴬ ⊢ θ ∨ A`. -/
theorem open_atr {pm : PindMode} : ∀ {ctx : Nat} (θ : BussForm ctx), IsOpen θ = true →
    ∀ A : BussForm ctx, Der pm [θ] (atr A θ) ∧ Der pm [atr A θ] (.disj θ A)
  | _, .bot, _, _ => ⟨.botL List.mem_cons_self, .disjR2 (.ax List.mem_cons_self)⟩
  | _, .top, _, _ => ⟨.topR, .disjR1 .topR⟩
  | _, .eq _ _, _, _ | _, .le _ _, _, _ =>
      ⟨.disjR1 (.ax List.mem_cons_self), .ax List.mem_cons_self⟩
  | _, .neg X, h, A =>
      have ih := open_atr (pm := pm) X h A
      ⟨.implR off (.cut (.disj X A) off (ih.2.chain (.ax List.mem_cons_self))
          (.disjL (Der.contra (φ := X) List.mem_cons_self (by simp)) (.ax List.mem_cons_self))),
       .cut (.disj X (.neg X)) off (open_lem X h _)
          (.disjL (.disjR2 (IS12Gen.weaken (by sub_tac)
              (.implL ih.1 (.ax List.mem_cons_self) : Der pm [.impl (atr A X) A, X] A)))
            (.disjR1 (.ax List.mem_cons_self)))⟩
  | _, .conj X Y, h, A =>
      have h' := Bool.and_eq_true_iff.mp h
      have ihX := open_atr (pm := pm) X h'.1 A
      have ihY := open_atr (pm := pm) Y h'.2 A
      ⟨.conjR (ihX.1.chain (.conjL (.ax List.mem_cons_self))) (ihY.1.chain (.conjL (.ax (by simp)))),
       Der.chain2 (Der.orConj X Y A) (ihX.2.chain (.conjL (.ax List.mem_cons_self)))
        (ihY.2.chain (.conjL (.ax (by simp))))⟩
  | _, .disj X Y, h, A =>
      have h' := Bool.and_eq_true_iff.mp h
      have ihX := open_atr (pm := pm) X h'.1 A
      have ihY := open_atr (pm := pm) Y h'.2 A
      ⟨.disjL (.disjR1 (ihX.1.chain (.ax List.mem_cons_self)))
          (.disjR2 (ihY.1.chain (.ax List.mem_cons_self))),
       .disjL ((Der.orLeft X Y A).chain (ihX.2.chain (.ax List.mem_cons_self)))
        ((Der.orRight X Y A).chain (ihY.2.chain (.ax List.mem_cons_self)))⟩
  | _, .impl X Y, h, A =>
      have h' := Bool.and_eq_true_iff.mp h
      have ihX := open_atr (pm := pm) X h'.1 A
      have ihY := open_atr (pm := pm) Y h'.2 A
      ⟨.implR off (.cut (.disj X A) off (ihX.2.chain (.ax List.mem_cons_self))
          (.disjL (ihY.1.chain (IS12Gen.weaken (by sub_tac)
              (.implL (.ax List.mem_cons_self) (.ax List.mem_cons_self) : Der pm [.impl X Y, X] Y)))
            ((imp_atr A Y).chain (.ax List.mem_cons_self)))),
       .cut (.disj X (.neg X)) off (open_lem X h'.1 _)
        (.disjL
          (.cut (atr A Y) off (IS12Gen.weaken (by sub_tac)
              (.implL ihX.1 (.ax List.mem_cons_self) : Der pm [.impl (atr A X) (atr A Y), X] (atr A Y)))
            (.cut (.disj Y A) off (ihY.2.chain (.ax List.mem_cons_self))
              (.disjL (.disjR1 (.implR off (.ax (by simp)))) (.disjR2 (.ax List.mem_cons_self)))))
          (.disjR1 (.implR off (Der.contra (φ := X) List.mem_cons_self (by simp)))))⟩
  | _, .exB _ _, h, _ | _, .allB _ _, h, _ | _, .exSharp _ _, h, _ | _, .allSharp _ _, h, _ =>
      Bool.noConfusion h

/-- Positive existential formulas and their `A`-translations: `Xᴬ ⊢ X ∨ A`. -/
theorem posEx_atr {pm : PindMode} : ∀ {ctx : Nat} (X : BussForm ctx), IsPosEx X = true →
    ∀ A : BussForm ctx, Der pm [atr A X] (.disj X A)
  | _, .bot, _, A => (open_atr _ rfl A).2
  | _, .top, _, A => (open_atr _ rfl A).2
  | _, .eq _ _, _, A => (open_atr _ rfl A).2
  | _, .le _ _, _, A => (open_atr _ rfl A).2
  | _, .neg X, h, A => (open_atr (.neg X) h A).2
  | _, .impl X Y, h, A => (open_atr (.impl X Y) h A).2
  | _, .conj X Y, h, A =>
      have h' := Bool.and_eq_true_iff.mp h
      Der.chain2 (Der.orConj X Y A) ((posEx_atr X h'.1 A).chain (.conjL (.ax List.mem_cons_self)))
        ((posEx_atr Y h'.2 A).chain (.conjL (.ax (by simp))))
  | _, .disj X Y, h, A =>
      have h' := Bool.and_eq_true_iff.mp h
      .disjL ((Der.orLeft X Y A).chain ((posEx_atr X h'.1 A).chain (.ax List.mem_cons_self)))
        ((Der.orRight X Y A).chain ((posEx_atr Y h'.2 A).chain (.ax List.mem_cons_self)))
  | _, .exB t X, h, A => by
      show Der pm [.exB t (atr (A.rename Fin.succ) X)] (.disj (.exB t X) A)
      refine .exBL ?_
      simp only [List.map_nil, BussForm.rename]
      refine .cut (.disj X (A.rename Fin.succ)) off
        ((posEx_atr X h (A.rename Fin.succ)).chain (.ax (by simp))) (.disjL ?_ (.disjR2 (.ax List.mem_cons_self)))
      refine .disjR1 (.exBR (.var 0) (.ax (by simp)) ?_)
      rw [rename_lift_subst_var0]
      exact .ax List.mem_cons_self
  | _, .exSharp t X, h, A => by
      show Der pm [.exSharp t (atr (A.rename Fin.succ) X)] (.disj (.exSharp t X) A)
      refine .exSharpL ?_
      simp only [List.map_nil, BussForm.rename]
      refine .cut (.disj X (A.rename Fin.succ)) off
        ((posEx_atr X h (A.rename Fin.succ)).chain (.ax (by simp))) (.disjL ?_ (.disjR2 (.ax List.mem_cons_self)))
      refine .disjR1 (.exSharpR (.var 0) (.ax (by simp)) ?_)
      rw [rename_lift_subst_var0]
      exact .ax List.mem_cons_self
  | _, .allB _ _, h, _ | _, .allSharp _ _, h, _ => Bool.noConfusion h

/-- **Friedman's `A`-translation for induction-free `IS¹₂` (`atr_sound`).** Every induction-free
intuitionistic derivation of `Γ ⇒ C` yields, for every formula `A`, an induction-free derivation of
`Γᴬ ⇒ Cᴬ`. -/
theorem atr_sound {c : Bool} {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : IS12Gen false c .none Γ C) : ∀ A : BussForm ctx, Der .none (Γ.map (atr A)) (atr A C) := by
  induction π with
  | ax h => intro A; exact .ax (List.mem_map_of_mem h)
  | @basicAx ctx Γ φ h =>
      intro A; exact (open_atr φ (bussBasicAx_isOpen h) A).1.chain (.basicAx h)
  | @botL ctx Γ C h =>
      intro A; exact (imp_atr A C).chain (.ax (List.mem_map_of_mem (f := atr A) h))
  | topR => intro _; exact .topR
  | weaken hs _ ih =>
      intro A
      exact (ih A).wk fun γ hγ => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hγ
        exact List.mem_map_of_mem (hs x hx)
  | eqRefl t => intro _; exact .disjR1 (.eqRefl t)
  | @eqSubst ctx Γ t₁ t₂ φ =>
      intro A
      show Der .none (.disj (.eq t₁ t₂) A :: atr A (φ.subst (substOne t₁)) :: Γ.map (atr A))
        (atr A (φ.subst (substOne t₂)))
      have hA : Der .none [A] ((atr (A.rename Fin.succ) φ).subst (substOne t₂)) := by
        rw [atr_substOne]; exact imp_atr A _
      rw [← atr_substOne, ← atr_substOne]
      exact .disjL (.eqSubst t₁ t₂ _) (hA.chain (.ax List.mem_cons_self))
  | negL _ ih => intro A; exact .implL (ih A) ((imp_atr A _).chain (.ax List.mem_cons_self))
  | negR _ ih => intro A; exact .implR off (ih A)
  | conjL _ ih => intro A; exact .conjL (ih A)
  | conjR _ _ ih1 ih2 => intro A; exact .conjR (ih1 A) (ih2 A)
  | disjL _ _ ih1 ih2 => intro A; exact .disjL (ih1 A) (ih2 A)
  | disjR1 _ ih => intro A; exact .disjR1 (ih A)
  | disjR2 _ ih => intro A; exact .disjR2 (ih A)
  | implL _ _ ih1 ih2 => intro A; exact .implL (ih1 A) (ih2 A)
  | implR _ _ ih => intro A; exact .implR off (ih A)
  | cut B _ _ _ ih1 ih2 => intro A; exact .cut (atr A B) off (ih1 A) (ih2 A)
  | @exBL ctx Γ t φ C _ ih =>
      intro A
      show Der .none (.exB t (atr (A.rename Fin.succ) φ) :: Γ.map (atr A)) (atr A C)
      have h := ih (A.rename Fin.succ)
      simp only [List.map_cons, atr] at h
      rw [map_atr_rename, ← atr_rename] at h
      exact .exBL (.cut (.disj (.le (.var 0) (t.rename Fin.succ)) (A.rename Fin.succ)) off
        (.disjR1 (.ax List.mem_cons_self)) (h.wk (by sub_tac)))
  | @exSharpL ctx Γ t φ C _ ih =>
      intro A
      show Der .none (.exSharp t (atr (A.rename Fin.succ) φ) :: Γ.map (atr A)) (atr A C)
      have h := ih (A.rename Fin.succ)
      simp only [List.map_cons, atr] at h
      rw [map_atr_rename, ← atr_rename] at h
      exact .exSharpL (.cut (.disj (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) (A.rename Fin.succ))
        off (.disjR1 (.ax List.mem_cons_self)) (h.wk (by sub_tac)))
  | @exBR ctx Γ t φ u _ _ ih1 ih2 =>
      intro A
      show Der .none (Γ.map (atr A)) (.exB t (atr (A.rename Fin.succ) φ))
      have h2 := ih2 A
      rw [← atr_substOne] at h2
      exact .cut (.disj (.le u t) A) off (ih1 A)
        (.disjL (.exBR u (.ax List.mem_cons_self) (h2.wk fun _ h => List.mem_cons_of_mem _ h))
          ((imp_atr A (.exB t φ)).chain (.ax List.mem_cons_self)))
  | @exSharpR ctx Γ t φ u _ _ ih1 ih2 =>
      intro A
      show Der .none (Γ.map (atr A)) (.exSharp t (atr (A.rename Fin.succ) φ))
      have h2 := ih2 A
      rw [← atr_substOne] at h2
      exact .cut (.disj (.le u (bitLenTerm t)) A) off (ih1 A)
        (.disjL (.exSharpR u (.ax List.mem_cons_self) (h2.wk fun _ h => List.mem_cons_of_mem _ h))
          ((imp_atr A (.exSharp t φ)).chain (.ax List.mem_cons_self)))
  | @allBL ctx Γ t φ C u _ _ _ ih1 ih2 =>
      intro A
      show Der .none (.allB t (atr (A.rename Fin.succ) φ) :: Γ.map (atr A)) (atr A C)
      have h2 := ih2 A
      simp only [List.map_cons] at h2
      rw [← atr_substOne] at h2
      refine .cut (.disj (.le u t) A) off ((ih1 A).wk fun _ h => List.mem_cons_of_mem _ h)
        (.disjL ?_ ((imp_atr A C).chain (.ax List.mem_cons_self)))
      exact IS12Gen.weaken (by sub_tac) (.allBL u off (.ax List.mem_cons_self) (h2.wk (by sub_tac)) :
        Der .none (.allB t (atr (A.rename Fin.succ) φ) :: .le u t :: Γ.map (atr A)) (atr A C))
  | @allSharpL ctx Γ t φ C u _ _ ih1 ih2 =>
      intro A
      show Der .none (.allSharp t (atr (A.rename Fin.succ) φ) :: Γ.map (atr A)) (atr A C)
      have h2 := ih2 A
      simp only [List.map_cons] at h2
      rw [← atr_substOne] at h2
      refine .cut (.disj (.le u (bitLenTerm t)) A) off ((ih1 A).wk fun _ h => List.mem_cons_of_mem _ h)
        (.disjL ?_ ((imp_atr A C).chain (.ax List.mem_cons_self)))
      exact IS12Gen.weaken (by sub_tac) (.allSharpL u (.ax List.mem_cons_self) (h2.wk (by sub_tac)) :
        Der .none (.allSharp t (atr (A.rename Fin.succ) φ) :: .le u (bitLenTerm t) :: Γ.map (atr A))
          (atr A C))
  | @allBR ctx Γ t φ _ ih =>
      intro A
      show Der .none (Γ.map (atr A)) (.allB t (atr (A.rename Fin.succ) φ))
      have h := ih (A.rename Fin.succ)
      simp only [List.map_cons, atr] at h
      rw [map_atr_rename] at h
      exact .allBR (.cut (.disj (.le (.var 0) (t.rename Fin.succ)) (A.rename Fin.succ)) off
        (.disjR1 (.ax List.mem_cons_self)) (h.wk (by sub_tac)))
  | @allSharpR ctx Γ t φ _ ih =>
      intro A
      show Der .none (Γ.map (atr A)) (.allSharp t (atr (A.rename Fin.succ) φ))
      have h := ih (A.rename Fin.succ)
      simp only [List.map_cons, atr] at h
      rw [map_atr_rename] at h
      exact .allSharpR (.cut (.disj (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) (A.rename Fin.succ))
        off (.disjR1 (.ax List.mem_cons_self)) (h.wk (by sub_tac)))
  | pind _ _ hs _ _ _ _ _ => exact Bool.noConfusion hs
  | pindGG _ _ hg _ _ _ _ _ => exact Bool.noConfusion hg

/-- **Friedman's conservativity theorem for induction-free bounded arithmetic
(`friedman_basic_conservativity`).** If classical `S12Full false` (pure classical logic over
`BASIC`, no induction) proves a positive existential formula `B` — for instance `∃y ≤ t, θ` with
`θ` quantifier-free — then so does induction-free intuitionistic `IS¹₂`. The proof composes the
Gödel–Gentzen translation (`¬¬B`) with the `A`-translation for `A := B`. -/
theorem friedman_basic_conservativity {ctx : Nat} {B : BussForm ctx} (hB : IsPosEx B = true)
    (π : S12Full false [] [B]) : Der .none [] B := by
  have hnn : Der .none [] (.neg (.neg B)) := s12_to_is12_double_negation_conservative hB π
  have h1 : Der .none [] (.impl (.impl (atr B B) B) B) := atr_sound hnn B
  have h2 : Der .none [] (.impl (atr B B) B) :=
    .implR off (Der.chain (.disjL (.ax List.mem_cons_self) (.ax List.mem_cons_self))
      ((posEx_atr B hB B).chain (.ax List.mem_cons_self)))
  exact .cut _ off h1 (.implL h2 (.ax List.mem_cons_self))

/-! ## Section 8: The `A`-Translation with Polynomial Induction -/

/-- Substitution by variables along a renaming is that renaming. -/
theorem subst_var_comp {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : BussForm c₁) :
    φ.subst (fun i => .var (r i)) = φ.rename r := by
  rw [← form_subst_rename r PV1Term.var φ, form_subst_var]

/-- A weakened formula is unaffected by an in-place substitution for the fresh variable. -/
theorem rename_succ_substZero {ctx : Nat} (A : BussForm ctx) (u : PV1Term false (ctx + 1)) :
    (A.rename Fin.succ).subst (substZeroInPlace u) = A.rename Fin.succ := by
  rw [form_subst_rename]
  exact subst_var_comp Fin.succ A

/-- The weakened `A`-translation commutes with the halving substitution of `PIND`. -/
theorem atr_substHalf {ctx : Nat} (A : BussForm ctx) (X : BussForm (ctx + 1)) :
    atr (A.rename Fin.succ) (X.subst (substZeroInPlace (halfTerm (.var 0)))) =
      (atr (A.rename Fin.succ) X).subst (substZeroInPlace (halfTerm (.var 0))) := by
  rw [atr_subst, rename_succ_substZero]

/-- Full intuitionistic `IS¹₂` logic over `BASIC` (unrestricted `→`-introduction and cut) with
polynomial induction exactly for the `A`-translations of `Σ₁ᵇ` formulas (`pindA`) and of
Gödel–Gentzen images of `Σ₁ᵇ` formulas (`pindNA`), for every formula `A`. This is the target
theory of the `A`-translation of `IS12NN`; every one of its induction instances is classically an
instance of `Σ₁ᵇ`-`PIND` or of excluded middle. -/
inductive IS12NA : ∀ {ctx : Nat}, List (BussForm ctx) → BussForm ctx → Prop
  | ax {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} : φ ∈ Γ → IS12NA Γ φ
  | basicAx {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → IS12NA Γ φ
  | botL {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx} : .bot ∈ Γ → IS12NA Γ C
  | topR {ctx : Nat} {Γ : List (BussForm ctx)} : IS12NA Γ .top
  | weaken {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)} {C : BussForm ctx} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → IS12NA Γ₁ C → IS12NA Γ₂ C
  | eqRefl {ctx : Nat} {Γ : List (BussForm ctx)} (t : PV1Term false ctx) : IS12NA Γ (.eq t t)
  | eqSubst {ctx : Nat} {Γ : List (BussForm ctx)} (t₁ t₂ : PV1Term false ctx)
      (φ : BussForm (ctx + 1)) :
      IS12NA (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂))
  | negL {ctx : Nat} {Γ : List (BussForm ctx)} {φ C : BussForm ctx} :
      IS12NA Γ φ → IS12NA (.neg φ :: Γ) C
  | negR {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      IS12NA (φ :: Γ) .bot → IS12NA Γ (.neg φ)
  | conjL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      IS12NA (φ :: ψ :: Γ) C → IS12NA (.conj φ ψ :: Γ) C
  | conjR {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IS12NA Γ φ → IS12NA Γ ψ → IS12NA Γ (.conj φ ψ)
  | disjL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      IS12NA (φ :: Γ) C → IS12NA (ψ :: Γ) C → IS12NA (.disj φ ψ :: Γ) C
  | disjR1 {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IS12NA Γ φ → IS12NA Γ (.disj φ ψ)
  | disjR2 {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IS12NA Γ ψ → IS12NA Γ (.disj φ ψ)
  | implL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      IS12NA Γ φ → IS12NA (ψ :: Γ) C → IS12NA (.impl φ ψ :: Γ) C
  | implR {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IS12NA (φ :: Γ) ψ → IS12NA Γ (.impl φ ψ)
  | cut {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx} (A : BussForm ctx) :
      IS12NA Γ A → IS12NA (A :: Γ) C → IS12NA Γ C
  | exBL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} :
      IS12NA (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (C.rename Fin.succ) → IS12NA (.exB t φ :: Γ) C
  | exBR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      IS12NA Γ (.le u t) → IS12NA Γ (φ.subst (substOne u)) → IS12NA Γ (.exB t φ)
  | allBL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx) :
      IS12NA Γ (.le u t) → IS12NA (φ.subst (substOne u) :: Γ) C → IS12NA (.allB t φ :: Γ) C
  | allBR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IS12NA (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ)) φ →
      IS12NA Γ (.allB t φ)
  | exSharpL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} :
      IS12NA (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (C.rename Fin.succ) → IS12NA (.exSharp t φ :: Γ) C
  | exSharpR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      IS12NA Γ (.le u (bitLenTerm t)) → IS12NA Γ (φ.subst (substOne u)) →
      IS12NA Γ (.exSharp t φ)
  | allSharpL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx) :
      IS12NA Γ (.le u (bitLenTerm t)) → IS12NA (φ.subst (substOne u) :: Γ) C →
      IS12NA (.allSharp t φ :: Γ) C
  | allSharpR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IS12NA (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)) φ →
      IS12NA Γ (.allSharp t φ)
  | pindA {ctx : Nat} {Γ : List (BussForm ctx)} (A : BussForm ctx) (φ : BussForm (ctx + 1))
      (t : PV1Term false ctx) : IsSigma1b φ = true →
      IS12NA Γ ((atr (A.rename Fin.succ) φ).subst (substOne zeroTerm)) →
      IS12NA ((atr (A.rename Fin.succ) φ).subst (substZeroInPlace (halfTerm (.var 0))) ::
        Γ.map (·.rename Fin.succ)) (atr (A.rename Fin.succ) φ) →
      IS12NA Γ ((atr (A.rename Fin.succ) φ).subst (substOne t))
  | pindNA {ctx : Nat} {Γ : List (BussForm ctx)} (A : BussForm ctx) (φ : BussForm (ctx + 1))
      (t : PV1Term false ctx) : IsSigma1b φ = true →
      IS12NA Γ ((atr (A.rename Fin.succ) (gg φ)).subst (substOne zeroTerm)) →
      IS12NA ((atr (A.rename Fin.succ) (gg φ)).subst (substZeroInPlace (halfTerm (.var 0))) ::
        Γ.map (·.rename Fin.succ)) (atr (A.rename Fin.succ) (gg φ)) →
      IS12NA Γ ((atr (A.rename Fin.succ) (gg φ)).subst (substOne t))

/-- Weakening an `IS12NA` derivation along a context inclusion. -/
theorem IS12NA.wk {ctx : Nat} {Γ Γ' : List (BussForm ctx)} {C : BussForm ctx}
    (d : IS12NA Γ C) (hs : ∀ γ ∈ Γ, γ ∈ Γ') : IS12NA Γ' C :=
  .weaken hs d

/-- Every induction-free `IS¹₂` derivation is an `IS12NA` derivation. -/
theorem toNA {c : Bool} {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : IS12Gen false c .none Γ C) : IS12NA Γ C := by
  induction π with
  | ax h => exact .ax h
  | basicAx h => exact .basicAx h
  | botL h => exact .botL h
  | topR => exact .topR
  | weaken h _ ih => exact .weaken h ih
  | eqRefl t => exact .eqRefl t
  | eqSubst t₁ t₂ φ => exact .eqSubst t₁ t₂ φ
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR1 _ ih => exact .disjR1 ih
  | disjR2 _ ih => exact .disjR2 ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ _ ih => exact .implR ih
  | cut A _ _ _ ih1 ih2 => exact .cut A ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | allBL u _ _ _ ih1 ih2 => exact .allBL u ih1 ih2
  | allBR _ ih => exact .allBR ih
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ ih1 ih2 => exact .allSharpL u ih1 ih2
  | allSharpR _ ih => exact .allSharpR ih
  | pind _ _ hs _ _ _ _ _ => exact Bool.noConfusion hs
  | pindGG _ _ hg _ _ _ _ _ => exact Bool.noConfusion hg

/-- Chaining an induction-free lemma `A ⊢ B` into an `IS12NA` derivation of `A`. -/
theorem Der.chainNA {ctx : Nat} {Γ : List (BussForm ctx)} {A B : BussForm ctx}
    (h : Der .none [A] B) (d : IS12NA Γ A) : IS12NA Γ B :=
  .cut A d ((toNA h).wk fun γ hγ => by
    rcases List.mem_singleton.mp hγ with rfl
    exact List.mem_cons_self)

/-- **Friedman's `A`-translation with polynomial induction (`atr_sound_pind`).** Every derivation
of `Γ ⇒ C` in `IS12Gen false c .sigmaGG` (full `IS¹₂` with `Σ₁ᵇ`-`PIND` and `PIND` for
Gödel–Gentzen images, the target of the negative translation of `S12Full true`) yields, for every
formula `A`, an `IS12NA` derivation of `Γᴬ ⇒ Cᴬ`: `Σ₁ᵇ`-`PIND` becomes `pindA` and Gödel–Gentzen
`PIND` becomes `pindNA`. -/
theorem atr_sound_pind {c : Bool} {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : IS12Gen false c .sigmaGG Γ C) :
    ∀ A : BussForm ctx, IS12NA (Γ.map (atr A)) (atr A C) := by
  induction π with
  | ax h => intro A; exact .ax (List.mem_map_of_mem h)
  | @basicAx ctx Γ φ h =>
      intro A; exact (open_atr φ (bussBasicAx_isOpen h) A).1.chainNA (.basicAx h)
  | @botL ctx Γ C h =>
      intro A; exact (imp_atr A C).chainNA (.ax (List.mem_map_of_mem (f := atr A) h))
  | topR => intro _; exact .topR
  | weaken hs _ ih =>
      intro A
      exact (ih A).wk fun γ hγ => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hγ
        exact List.mem_map_of_mem (hs x hx)
  | eqRefl t => intro _; exact .disjR1 (.eqRefl t)
  | @eqSubst ctx Γ t₁ t₂ φ =>
      intro A
      show IS12NA (.disj (.eq t₁ t₂) A :: atr A (φ.subst (substOne t₁)) :: Γ.map (atr A))
        (atr A (φ.subst (substOne t₂)))
      have hA : Der .none [A] ((atr (A.rename Fin.succ) φ).subst (substOne t₂)) := by
        rw [atr_substOne]; exact imp_atr A _
      rw [← atr_substOne, ← atr_substOne]
      exact .disjL (.eqSubst t₁ t₂ _) (hA.chainNA (.ax List.mem_cons_self))
  | negL _ ih => intro A; exact .implL (ih A) ((imp_atr A _).chainNA (.ax List.mem_cons_self))
  | negR _ ih => intro A; exact .implR (ih A)
  | conjL _ ih => intro A; exact .conjL (ih A)
  | conjR _ _ ih1 ih2 => intro A; exact .conjR (ih1 A) (ih2 A)
  | disjL _ _ ih1 ih2 => intro A; exact .disjL (ih1 A) (ih2 A)
  | disjR1 _ ih => intro A; exact .disjR1 (ih A)
  | disjR2 _ ih => intro A; exact .disjR2 (ih A)
  | implL _ _ ih1 ih2 => intro A; exact .implL (ih1 A) (ih2 A)
  | implR _ _ ih => intro A; exact .implR (ih A)
  | cut B _ _ _ ih1 ih2 => intro A; exact .cut (atr A B) (ih1 A) (ih2 A)
  | @exBL ctx Γ t φ C _ ih =>
      intro A
      show IS12NA (.exB t (atr (A.rename Fin.succ) φ) :: Γ.map (atr A)) (atr A C)
      have h := ih (A.rename Fin.succ)
      simp only [List.map_cons, atr] at h
      rw [map_atr_rename, ← atr_rename] at h
      exact .exBL (.cut (.disj (.le (.var 0) (t.rename Fin.succ)) (A.rename Fin.succ))
        (.disjR1 (.ax List.mem_cons_self)) (h.wk (by sub_tac)))
  | @exSharpL ctx Γ t φ C _ ih =>
      intro A
      show IS12NA (.exSharp t (atr (A.rename Fin.succ) φ) :: Γ.map (atr A)) (atr A C)
      have h := ih (A.rename Fin.succ)
      simp only [List.map_cons, atr] at h
      rw [map_atr_rename, ← atr_rename] at h
      exact .exSharpL (.cut (.disj (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) (A.rename Fin.succ))
        (.disjR1 (.ax List.mem_cons_self)) (h.wk (by sub_tac)))
  | @exBR ctx Γ t φ u _ _ ih1 ih2 =>
      intro A
      show IS12NA (Γ.map (atr A)) (.exB t (atr (A.rename Fin.succ) φ))
      have h2 := ih2 A
      rw [← atr_substOne] at h2
      exact .cut (.disj (.le u t) A) (ih1 A)
        (.disjL (.exBR u (.ax List.mem_cons_self) (h2.wk fun _ h => List.mem_cons_of_mem _ h))
          ((imp_atr A (.exB t φ)).chainNA (.ax List.mem_cons_self)))
  | @exSharpR ctx Γ t φ u _ _ ih1 ih2 =>
      intro A
      show IS12NA (Γ.map (atr A)) (.exSharp t (atr (A.rename Fin.succ) φ))
      have h2 := ih2 A
      rw [← atr_substOne] at h2
      exact .cut (.disj (.le u (bitLenTerm t)) A) (ih1 A)
        (.disjL (.exSharpR u (.ax List.mem_cons_self) (h2.wk fun _ h => List.mem_cons_of_mem _ h))
          ((imp_atr A (.exSharp t φ)).chainNA (.ax List.mem_cons_self)))
  | @allBL ctx Γ t φ C u _ _ _ ih1 ih2 =>
      intro A
      show IS12NA (.allB t (atr (A.rename Fin.succ) φ) :: Γ.map (atr A)) (atr A C)
      have h2 := ih2 A
      simp only [List.map_cons] at h2
      rw [← atr_substOne] at h2
      refine .cut (.disj (.le u t) A) ((ih1 A).wk fun _ h => List.mem_cons_of_mem _ h)
        (.disjL ?_ ((imp_atr A C).chainNA (.ax List.mem_cons_self)))
      exact IS12NA.weaken (by sub_tac) (.allBL u (.ax List.mem_cons_self) (h2.wk (by sub_tac)) :
        IS12NA (.allB t (atr (A.rename Fin.succ) φ) :: .le u t :: Γ.map (atr A)) (atr A C))
  | @allSharpL ctx Γ t φ C u _ _ ih1 ih2 =>
      intro A
      show IS12NA (.allSharp t (atr (A.rename Fin.succ) φ) :: Γ.map (atr A)) (atr A C)
      have h2 := ih2 A
      simp only [List.map_cons] at h2
      rw [← atr_substOne] at h2
      refine .cut (.disj (.le u (bitLenTerm t)) A) ((ih1 A).wk fun _ h => List.mem_cons_of_mem _ h)
        (.disjL ?_ ((imp_atr A C).chainNA (.ax List.mem_cons_self)))
      exact IS12NA.weaken (by sub_tac) (.allSharpL u (.ax List.mem_cons_self) (h2.wk (by sub_tac)) :
        IS12NA (.allSharp t (atr (A.rename Fin.succ) φ) :: .le u (bitLenTerm t) :: Γ.map (atr A))
          (atr A C))
  | @allBR ctx Γ t φ _ ih =>
      intro A
      show IS12NA (Γ.map (atr A)) (.allB t (atr (A.rename Fin.succ) φ))
      have h := ih (A.rename Fin.succ)
      simp only [List.map_cons, atr] at h
      rw [map_atr_rename] at h
      exact .allBR (.cut (.disj (.le (.var 0) (t.rename Fin.succ)) (A.rename Fin.succ))
        (.disjR1 (.ax List.mem_cons_self)) (h.wk (by sub_tac)))
  | @allSharpR ctx Γ t φ _ ih =>
      intro A
      show IS12NA (Γ.map (atr A)) (.allSharp t (atr (A.rename Fin.succ) φ))
      have h := ih (A.rename Fin.succ)
      simp only [List.map_cons, atr] at h
      rw [map_atr_rename] at h
      exact .allSharpR (.cut (.disj (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) (A.rename Fin.succ))
        (.disjR1 (.ax List.mem_cons_self)) (h.wk (by sub_tac)))
  | @pind ctx Γ φ t _ hφ _ _ ih0 ih1 =>
      intro A
      have h0 := ih0 A
      rw [← atr_substOne] at h0
      have h1 := ih1 (A.rename Fin.succ)
      simp only [List.map_cons] at h1
      rw [map_atr_rename, atr_substHalf] at h1
      rw [← atr_substOne]
      exact .pindA A φ t hφ h0 h1
  | @pindGG ctx Γ φ t _ hφ _ _ ih0 ih1 =>
      intro A
      have h0 := ih0 A
      rw [← atr_substOne] at h0
      have h1 := ih1 (A.rename Fin.succ)
      simp only [List.map_cons] at h1
      rw [map_atr_rename, atr_substHalf] at h1
      rw [← atr_substOne]
      exact .pindNA A φ t hφ h0 h1


/-- **Friedman conservativity with polynomial induction (`friedman_pind_conservativity`).** If
classical `S12Full true` (with `Σ₁ᵇ`-`PIND`) proves a positive existential formula `B`, then `B`
is provable in `IS12NA`: intuitionistic `IS¹₂` logic with polynomial induction for the
`A`-translations of `Σ₁ᵇ` formulas and of their Gödel–Gentzen images. Whether these translated
induction instances are derivable in `IS¹₂` itself (which would yield Buss's `∀Σ₁ᵇ`
conservativity by this route) is not settled here. -/
theorem friedman_pind_conservativity {ctx : Nat} {B : BussForm ctx} (hB : IsPosEx B = true)
    (π : S12Full true [] [B]) : IS12NA [] B := by
  have hnn : Der .sigmaGG [] (.neg (.neg B)) := s12_to_is12_double_negation_conservative hB π
  have h1 : IS12NA [] (.impl (.impl (atr B B) B) B) := atr_sound_pind hnn B
  have h2 : Der .none [] (.impl (atr B B) B) :=
    .implR off (Der.chain (.disjL (.ax List.mem_cons_self) (.ax List.mem_cons_self))
      ((posEx_atr B hB B).chain (.ax List.mem_cons_self)))
  exact .cut _ h1 (.implL (toNA h2) (.ax List.mem_cons_self))

end PNP.FriedmanS12ConservationOverIS12
