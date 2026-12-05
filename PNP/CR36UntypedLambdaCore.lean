/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Untyped Lambda Calculus Core: De Bruijn Syntax, Reduction, and Church Encodings

This module establishes the concrete syntactic and operational foundation for the untyped
`λ`-calculus of Alonzo Church and J. Barkley Rosser, *"Some properties of conversion"*,
*Transactions of the American Mathematical Society* **39**(3):472–482 (May 1936),
`doi:10.1090/s0002-9947-1936-1501858-0`.

## Contents

1. **Abstract Rewriting Closures & Properties (`ReflTrans`, `EquivClos`, `Diamond`, `Confluent`):**
   - Self-contained reflexive-transitive closure `ReflTrans`, symmetric-reflexive-transitive
     conversion closure `EquivClos`, joinability `Joinable`, `Diamond`, `Confluent`,
     `ChurchRosser`, `Commutes`, and `IsNormalForm`, together with the equivalence
     `confluent_iff_churchRosser` and `diamond_implies_confluent`.
2. **De Bruijn `λ`-Terms, Shifting, Renaming, and Simultaneous Substitution (`LTerm`):**
   - Concrete inductive syntax `LTerm` (`var`, `lam`, `app`), structural size `termSize`,
     decidable free-variable occurrence `freeIn`, capture-avoiding `shift` / `unshift0`,
     parallel renaming `ren`, simultaneous substitution `subst`, and single substitution `subst0`.
   - Complete algebraic laws: `ren_id`, `ren_comp`, `ren_subst`, `subst_ren`, `subst_comp`,
     `subst_subst0`, `ren_subst0`, `subst0_ren_succ`, and `ren_succ_unshift0_of_not_freeIn`.
3. **One-Step and Multi-Step Reductions (`BetaStep`, `EtaStep`, `BetaEtaStep`):**
   - Full non-deterministic one-step `β`-reduction `BetaStep`, `η`-reduction `EtaStep`, combined
     `β-η`-reduction `BetaEtaStep`, multi-step closures `BetaStar`, `EtaStar`, `BetaEtaStar`,
     conversions `BetaConv`, `EtaConv`, `BetaEtaConv`, and decidable normal-form recognizers
     `isBetaNF` and `isBetaEtaNF`.
4. **Church Encodings, Fixed-Point Combinator `Y`, `Ω`, and Failure of One-Step Diamond:**
   - Church booleans (`churchTrue` = `K`, `churchFalse` = `KI`, `churchBool`), Church numerals
     (`churchNum`), arithmetic (`churchAdd`, `churchMul`), Curry's `Y`-combinator `YComb`, and
     the canonical non-terminating term `Omega = (λ x. x x) (λ x. x x)`.
   - Exact proofs of `yComb_fixed_point_conv` (`Y f =_β f (Y f)`), `churchAdd_betaStar`,
     `churchMul_betaStar`, `omega_no_betaNF`, and `betaStep_not_diamond` via the classic
     duplicating counterexample `(λ x. x x) ((λ y. y) z)`.
-/

namespace PNP.CR36UntypedLambdaCore

/-! ## Section 1: Abstract Reduction Closures and Confluence Preliminaries -/

/-- Reflexive-transitive closure of a binary relation `R : α → α → Prop`. -/
inductive ReflTrans {α : Type} (R : α → α → Prop) : α → α → Prop where
  -- Zero reduction steps.
  | refl (a : α) : ReflTrans R a a
  -- Prepend one `R`-step to a multi-step reduction.
  | head {a b c : α} : R a b → ReflTrans R b c → ReflTrans R a c

/-- A single `R`-step embeds into `ReflTrans R`. -/
theorem ReflTrans.single {α : Type} {R : α → α → Prop} {a b : α} (h : R a b) :
    ReflTrans R a b :=
  .head h (.refl b)

/-- Transitivity of `ReflTrans R`. -/
theorem ReflTrans.trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : ReflTrans R a b) (h2 : ReflTrans R b c) : ReflTrans R a c := by
  induction h1 with
  | refl _ => exact h2
  | head hab _ ih => exact .head hab (ih h2)

/-- Append one `R`-step to the right end of a `ReflTrans R` derivation. -/
theorem ReflTrans.tail {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : ReflTrans R a b) (h2 : R b c) : ReflTrans R a c :=
  h1.trans (.single h2)

/-- Monotonicity of `ReflTrans` under subrelation inclusion. -/
theorem ReflTrans.mono {α : Type} {R S : α → α → Prop}
    (hsub : ∀ x y, R x y → S x y) {a b : α} (h : ReflTrans R a b) :
    ReflTrans S a b := by
  induction h with
  | refl x => exact .refl x
  | head hxy _ ih => exact .head (hsub _ _ hxy) ih

/-- Lift a `ReflTrans` derivation through any function preserving one-step reductions. -/
theorem ReflTrans.map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ x y, R x y → S (f x) (f y)) {a b : α} (h : ReflTrans R a b) :
    ReflTrans S (f a) (f b) := by
  induction h with
  | refl x => exact .refl (f x)
  | head hxy _ ih => exact .head (hf _ _ hxy) ih

/-- Symmetric, reflexive, transitive (conversion) closure of a binary relation `R`. -/
inductive EquivClos {α : Type} (R : α → α → Prop) : α → α → Prop where
  -- Forward one-step reduction.
  | step {a b : α} : R a b → EquivClos R a b
  -- Reflexivity.
  | refl (a : α) : EquivClos R a a
  -- Symmetry (backward conversion).
  | symm {a b : α} : EquivClos R a b → EquivClos R b a
  -- Transitivity of conversion.
  | trans {a b c : α} : EquivClos R a b → EquivClos R b c → EquivClos R a c

/-- Every multi-step reduction `ReflTrans R` embeds into conversion `EquivClos R`. -/
theorem ReflTrans.toEquivClos {α : Type} {R : α → α → Prop} {a b : α}
    (h : ReflTrans R a b) : EquivClos R a b := by
  induction h with
  | refl x => exact .refl x
  | head hxy _ ih => exact .trans (.step hxy) ih

/-- Two elements `a, b` are `R`-joinable (`a ↓_R b`) if they share a common `ReflTrans R` reduct. -/
def Joinable {α : Type} (R : α → α → Prop) (a b : α) : Prop :=
  ∃ c, ReflTrans R a c ∧ ReflTrans R b c

/-- One-step Diamond Property: any peak `a ← b → c` closes in one step `a → d ← c`. -/
def Diamond {α : Type} (R : α → α → Prop) : Prop :=
  ∀ a b c, R a b → R a c → ∃ d, R b d ∧ R c d

/-- Confluence: any multi-step peak `a →* b`, `a →* c` is joinable. -/
def Confluent {α : Type} (R : α → α → Prop) : Prop :=
  ∀ a b c, ReflTrans R a b → ReflTrans R a c → Joinable R b c

/-- Church–Rosser Property: any convertible pair `a ↔* b` is joinable. -/
def ChurchRosser {α : Type} (R : α → α → Prop) : Prop :=
  ∀ a b, EquivClos R a b → Joinable R a b

/-- Commutation of two binary relations `R` and `S` on the same carrier. -/
def Commutes {α : Type} (R S : α → α → Prop) : Prop :=
  ∀ a b c, R a b → S a c → ∃ d, S b d ∧ R c d

/-- An element `a` is an `R`-normal form if no element `b` satisfies `R a b`. -/
def IsNormalForm {α : Type} (R : α → α → Prop) (a : α) : Prop :=
  ∀ b, ¬ R a b

/-- An `R`-normal form reduces under `ReflTrans R` only to itself. -/
theorem reflTrans_eq_of_isNormalForm {α : Type} {R : α → α → Prop} {a b : α}
    (hnf : IsNormalForm R a) (h : ReflTrans R a b) : b = a := by
  cases h with
  | refl _ => rfl
  | head hab _ => exact False.elim (hnf _ hab)

/-- Strip lemma for two commuting relations: a single `R`-step commutes past `ReflTrans S`. -/
theorem commute_strip {α : Type} {R S : α → α → Prop} (hcomm : Commutes R S) :
    ∀ a b c, R a b → ReflTrans S a c → ∃ d, ReflTrans S b d ∧ R c d := by
  intro a b c hab hac
  induction hac generalizing b with
  | refl x => exact ⟨b, .refl b, hab⟩
  | head hax _ ih =>
    obtain ⟨e, hbe, hxe⟩ := hcomm _ _ _ hab hax
    obtain ⟨d, hed, hcd⟩ := ih e hxe
    exact ⟨d, .head hbe hed, hcd⟩

/-- Commutation lifts from one-step relations to their reflexive-transitive closures. -/
theorem commute_reflTrans {α : Type} {R S : α → α → Prop} (hcomm : Commutes R S) :
    Commutes (ReflTrans R) (ReflTrans S) := by
  intro a b c hab hac
  induction hab generalizing c with
  | refl x => exact ⟨c, hac, .refl c⟩
  | head hax _ ih =>
    obtain ⟨e, hxe, hce⟩ := commute_strip hcomm _ _ _ hax hac
    obtain ⟨d, hbd, hed⟩ := ih e hxe
    exact ⟨d, hbd, .head hce hed⟩

/-- A relation satisfying the Diamond Property is confluent. -/
theorem diamond_implies_confluent {α : Type} {R : α → α → Prop} (hd : Diamond R) :
    Confluent R :=
  commute_reflTrans hd

/-- Equivalence between Confluence and the Church–Rosser property for any relation `R`. -/
theorem confluent_iff_churchRosser {α : Type} {R : α → α → Prop} :
    Confluent R ↔ ChurchRosser R := by
  constructor
  · intro hconf a b hconv
    induction hconv with
    | step hab => exact ⟨_, .single hab, .refl _⟩
    | refl x => exact ⟨x, .refl x, .refl x⟩
    | symm _ ih =>
      obtain ⟨d, hd1, hd2⟩ := ih
      exact ⟨d, hd2, hd1⟩
    | trans _ _ ih1 ih2 =>
      obtain ⟨d1, ha1, hb1⟩ := ih1
      obtain ⟨d2, hb2, hc2⟩ := ih2
      obtain ⟨e, hd1e, hd2e⟩ := hconf _ _ _ hb1 hb2
      exact ⟨e, ha1.trans hd1e, hc2.trans hd2e⟩
  · intro hcr a b c hab hac
    exact hcr b c (.trans (.symm hab.toEquivClos) hac.toEquivClos)

/-- Sandwich theorem: if `R ⊆ P ⊆ ReflTrans R` and `P` has the Diamond Property, then `R` is
confluent. -/
theorem confluent_of_sandwich {α : Type} {R P : α → α → Prop}
    (hRP : ∀ x y, R x y → P x y)
    (hPR : ∀ x y, P x y → ReflTrans R x y)
    (hd : Diamond P) : Confluent R := by
  have hPstar : ∀ x y, ReflTrans R x y ↔ ReflTrans P x y := by
    intro x y
    constructor
    · exact ReflTrans.mono hRP
    · intro hp
      induction hp with
      | refl z => exact .refl z
      | head hpz _ ih => exact (hPR _ _ hpz).trans ih
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := diamond_implies_confluent hd a b c ((hPstar a b).mp hab) ((hPstar a c).mp hac)
  exact ⟨d, (hPstar b d).mpr hbd, (hPstar c d).mpr hcd⟩

/-- Uniqueness of normal forms for any confluent relation: convertible normal forms are equal. -/
theorem normalForm_unique_of_confluent {α : Type} {R : α → α → Prop}
    (hconf : Confluent R) {a b : α}
    (hconv : EquivClos R a b) (ha : IsNormalForm R a) (hb : IsNormalForm R b) : a = b := by
  obtain ⟨c, hac, hbc⟩ := (confluent_iff_churchRosser.mp hconf) a b hconv
  have hca := reflTrans_eq_of_isNormalForm ha hac
  have hcb := reflTrans_eq_of_isNormalForm hb hbc
  exact hca.symm.trans hcb

/-! ## Section 2: De Bruijn Untyped `λ`-Terms, Renaming, Shifting, and Substitution -/

/-- Untyped `λ`-calculus terms in de Bruijn index representation (`var 0` is the innermost
bound variable). -/
inductive LTerm : Type where
  -- De Bruijn variable index.
  | var : Nat → LTerm
  -- Lambda abstraction binding index `0` in its body.
  | lam : LTerm → LTerm
  -- Function application.
  | app : LTerm → LTerm → LTerm
  deriving DecidableEq, Repr

/-- Structural size of a `λ`-term (positive for every term). -/
def termSize : LTerm → Nat
  | .var _ => 1
  | .lam t => termSize t + 1
  | .app t u => termSize t + termSize u + 1

/-- Every `λ`-term has strictly positive `termSize`. -/
theorem termSize_pos (t : LTerm) : 0 < termSize t := by
  cases t <;> simp [termSize]

/-- Lift a variable renaming `ξ : Nat → Nat` under one `λ`-binder. -/
def upRen (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

/-- Parallel capture-avoiding variable renaming on `LTerm`. -/
def ren (ξ : Nat → Nat) : LTerm → LTerm
  | .var n => .var (ξ n)
  | .lam t => .lam (ren (upRen ξ) t)
  | .app t u => .app (ren ξ t) (ren ξ u)

/-- Renaming preserves `termSize` identically. -/
theorem termSize_ren (ξ : Nat → Nat) (t : LTerm) : termSize (ren ξ t) = termSize t := by
  induction t generalizing ξ with
  | var _ => rfl
  | lam t ih => simp [ren, termSize, ih]
  | app t u iht ihu => simp [ren, termSize, iht, ihu]

/-- Shifting function at cutoff `c` by amount `d`: leaves indices `< c` fixed and adds `d` to
indices `≥ c`. -/
def shiftFn (d c : Nat) (n : Nat) : Nat :=
  if n < c then n else n + d

/-- Capture-avoiding de Bruijn shift by `d` above cutoff `c`. -/
def shift (d c : Nat) (t : LTerm) : LTerm :=
  ren (shiftFn d c) t

/-- Unshifting function dropping index `0` by subtracting `1` from positive indices. -/
def unshift0Fn (n : Nat) : Nat :=
  n - 1

/-- Unshift a term whose de Bruijn index `0` is not free, decrementing every free index by `1`. -/
def unshift0 (t : LTerm) : LTerm :=
  ren unshift0Fn t

/-- Extensionality for `upRen`. -/
theorem upRen_ext {ξ ζ : Nat → Nat} (h : ∀ n, ξ n = ζ n) : ∀ n, upRen ξ n = upRen ζ n
  | 0 => rfl
  | n + 1 => by simp [upRen, h n]

/-- Extensionality for `ren`. -/
theorem ren_ext {ξ ζ : Nat → Nat} (h : ∀ n, ξ n = ζ n) (t : LTerm) : ren ξ t = ren ζ t := by
  induction t generalizing ξ ζ with
  | var n => simp [ren, h n]
  | lam t ih => simp [ren, ih (upRen_ext h)]
  | app t u iht ihu => simp [ren, iht h, ihu h]

/-- Lifting the identity renaming yields the identity renaming. -/
theorem upRen_id : ∀ n, upRen id n = n
  | 0 => rfl
  | _ + 1 => rfl

/-- Renaming by `id` is the identity on `LTerm`. -/
theorem ren_id (t : LTerm) : ren id t = t := by
  induction t with
  | var _ => rfl
  | lam t ih =>
    simp only [ren]
    rw [ren_ext (ζ := id) upRen_id, ih]
  | app t u iht ihu => simp [ren, iht, ihu]

/-- Composition law for `upRen`. -/
theorem upRen_comp (ξ ζ : Nat → Nat) : ∀ n, upRen ξ (upRen ζ n) = upRen (fun k => ξ (ζ k)) n
  | 0 => rfl
  | _ + 1 => rfl

/-- Functoriality of `ren`: composing renamings equals applying them sequentially. -/
theorem ren_comp (ξ ζ : Nat → Nat) (t : LTerm) :
    ren ξ (ren ζ t) = ren (fun n => ξ (ζ n)) t := by
  induction t generalizing ξ ζ with
  | var _ => rfl
  | lam t ih =>
    simp only [ren]
    rw [ih, ren_ext (upRen_comp ξ ζ)]
  | app t u iht ihu => simp [ren, iht, ihu]

/-- Lifting `shiftFn d c` under a binder increments the cutoff to `c + 1`. -/
theorem upRen_shiftFn (d c : Nat) : ∀ n, upRen (shiftFn d c) n = shiftFn d (c + 1) n
  | 0 => by simp [upRen, shiftFn]
  | n + 1 => by
    simp only [upRen, shiftFn]
    by_cases h : n < c
    · have h1 : n + 1 < c + 1 := Nat.succ_lt_succ h
      simp [h, h1]
    · have h1 : ¬ (n + 1 < c + 1) := by omega
      simp [h, h1]
      omega

/-- Shifting by `0` at any cutoff is the identity. -/
theorem shift_zero (c : Nat) (t : LTerm) : shift 0 c t = t := by
  unfold shift
  rw [ren_ext (ζ := id) (fun n => by simp [shiftFn]), ren_id]

/-- Shifting by `1` at cutoff `0` coincides with `ren Nat.succ`. -/
theorem shift_one_zero (t : LTerm) : shift 1 0 t = ren Nat.succ t := by
  unfold shift
  exact ren_ext (fun n => by simp [shiftFn]) t

/-- Shifting twice at the same cutoff adds the shift amounts. -/
theorem shift_add (d₁ d₂ c : Nat) (t : LTerm) :
    shift d₁ c (shift d₂ c t) = shift (d₁ + d₂) c t := by
  unfold shift
  rw [ren_comp]
  apply ren_ext
  intro n
  simp only [shiftFn]
  by_cases h1 : n < c
  · simp [h1]
  · have h2 : ¬ (n + d₂ < c) := by omega
    simp only [h1, h2, ↓reduceIte]
    omega

/-- Injectivity of `upRen` when the underlying renaming is injective. -/
theorem upRen_injective {ξ : Nat → Nat} (hinj : ∀ a b, ξ a = ξ b → a = b) :
    ∀ a b, upRen ξ a = upRen ξ b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [upRen] at h
  | _ + 1, 0, h => by simp [upRen] at h
  | a + 1, b + 1, h => by
    simp only [upRen, Nat.succ.injEq] at h
    exact congrArg Nat.succ (hinj a b h)

/-- Injectivity of `ren ξ` whenever `ξ` is injective. -/
theorem ren_injective {ξ : Nat → Nat} (hinj : ∀ a b, ξ a = ξ b → a = b) :
    ∀ t u, ren ξ t = ren ξ u → t = u := by
  intro t
  induction t generalizing ξ with
  | var n =>
    intro u h
    cases u with
    | var m =>
      simp only [ren, LTerm.var.injEq] at h
      exact congrArg LTerm.var (hinj n m h)
    | lam _ => simp [ren] at h
    | app _ _ => simp [ren] at h
  | lam t ih =>
    intro u h
    cases u with
    | var _ => simp [ren] at h
    | lam u =>
      simp only [ren, LTerm.lam.injEq] at h
      exact congrArg LTerm.lam (ih (upRen_injective hinj) u h)
    | app _ _ => simp [ren] at h
  | app t1 t2 ih1 ih2 =>
    intro u h
    cases u with
    | var _ => simp [ren] at h
    | lam _ => simp [ren] at h
    | app u1 u2 =>
      simp only [ren, LTerm.app.injEq] at h
      rw [ih1 hinj u1 h.1, ih2 hinj u2 h.2]

/-- `shiftFn 1 c` is injective for every cutoff `c`. -/
theorem shiftFn_one_injective (c : Nat) : ∀ a b, shiftFn 1 c a = shiftFn 1 c b → a = b := by
  intro a b h
  simp only [shiftFn] at h
  split at h <;> split at h <;> omega

/-- Decidable check whether de Bruijn index `k` occurs free in `t`. -/
def freeIn (k : Nat) : LTerm → Bool
  | .var n => decide (n = k)
  | .lam t => freeIn (k + 1) t
  | .app t u => freeIn k t || freeIn k u

/-- Characterization of free occurrences after renaming. -/
theorem freeIn_ren (k : Nat) (ξ : Nat → Nat) (t : LTerm) :
    freeIn k (ren ξ t) = true ↔ ∃ n, freeIn n t = true ∧ ξ n = k := by
  induction t generalizing k ξ with
  | var n =>
    simp only [ren, freeIn, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨n, rfl, h⟩
    · rintro ⟨m, rfl, h⟩; exact h
  | lam t ih =>
    simp only [ren, freeIn]
    rw [ih]
    constructor
    · rintro ⟨m, hm, hξ⟩
      cases m with
      | zero => simp [upRen] at hξ
      | succ m =>
        simp only [upRen, Nat.succ.injEq] at hξ
        exact ⟨m, hm, hξ⟩
    · rintro ⟨m, hm, hξ⟩
      exact ⟨m + 1, hm, by simp [upRen, hξ]⟩
  | app t u iht ihu =>
    simp only [ren, freeIn, Bool.or_eq_true]
    rw [iht, ihu]
    constructor
    · rintro (⟨n, hn, hξ⟩ | ⟨n, hn, hξ⟩)
      · exact ⟨n, Or.inl hn, hξ⟩
      · exact ⟨n, Or.inr hn, hξ⟩
    · rintro ⟨n, (hn | hn), hξ⟩
      · exact Or.inl ⟨n, hn, hξ⟩
      · exact Or.inr ⟨n, hn, hξ⟩

/-- De Bruijn index `0` never occurs free in `ren Nat.succ t`. -/
theorem freeIn_zero_ren_succ (t : LTerm) : freeIn 0 (ren Nat.succ t) = false := by
  cases h : freeIn 0 (ren Nat.succ t) with
  | false => rfl
  | true =>
    obtain ⟨n, _, hn⟩ := (freeIn_ren 0 Nat.succ t).mp h
    exact Nat.noConfusion hn

/-- Unshifting `ren Nat.succ t` recovers `t` identically. -/
theorem unshift0_ren_succ (t : LTerm) : unshift0 (ren Nat.succ t) = t := by
  unfold unshift0
  rw [ren_comp]
  have h : ren (fun n => unshift0Fn (Nat.succ n)) t = ren id t := ren_ext (fun _ => rfl) t
  rw [h, ren_id]

/-- General conditional renaming lemma: if `ξ` and `ζ` agree on all free variables of `t`, then
`ren ξ t = ren ζ t`. -/
theorem ren_eq_of_freeIn {ξ ζ : Nat → Nat} {t : LTerm}
    (h : ∀ n, freeIn n t = true → ξ n = ζ n) : ren ξ t = ren ζ t := by
  induction t generalizing ξ ζ with
  | var n =>
    simp only [ren, LTerm.var.injEq]
    exact h n (by simp [freeIn])
  | lam t ih =>
    simp only [ren, LTerm.lam.injEq]
    apply ih
    intro n hn
    cases n with
    | zero => rfl
    | succ m => exact congrArg Nat.succ (h m hn)
  | app t u iht ihu =>
    simp only [ren, LTerm.app.injEq]
    exact ⟨iht (fun n hn => h n (by simp [freeIn, hn])),
           ihu (fun n hn => h n (by simp [freeIn, hn]))⟩

/-- If `0` is not free in `t`, then `t = ren Nat.succ (unshift0 t)`. -/
theorem ren_succ_unshift0_of_not_freeIn {t : LTerm} (hf : freeIn 0 t = false) :
    ren Nat.succ (unshift0 t) = t := by
  unfold unshift0
  rw [ren_comp]
  have h1 : ren (fun n => Nat.succ (unshift0Fn n)) t = ren id t := by
    apply ren_eq_of_freeIn
    intro n hn
    cases n with
    | zero =>
      rw [hf] at hn
      exact Bool.noConfusion hn
    | succ m => rfl
  rw [h1, ren_id]

/-- Equivalence between `freeIn 0 t = false` and being in the image of `ren Nat.succ`. -/
theorem freeIn_zero_eq_false_iff (t : LTerm) :
    freeIn 0 t = false ↔ ∃ u, t = ren Nat.succ u := by
  constructor
  · intro hf
    exact ⟨unshift0 t, (ren_succ_unshift0_of_not_freeIn hf).symm⟩
  · rintro ⟨u, rfl⟩
    exact freeIn_zero_ren_succ u

/-- Lift a simultaneous substitution `σ : Nat → LTerm` under one `λ`-binder. -/
def up (σ : Nat → LTerm) : Nat → LTerm
  | 0 => .var 0
  | n + 1 => ren Nat.succ (σ n)

/-- Parallel capture-avoiding simultaneous substitution on `LTerm`. -/
def subst (σ : Nat → LTerm) : LTerm → LTerm
  | .var n => σ n
  | .lam t => .lam (subst (up σ) t)
  | .app t u => .app (subst σ t) (subst σ u)

/-- Prepend a term `u` to a substitution `σ` (mapping index `0` to `u` and `n + 1` to `σ n`). -/
def consSubst (u : LTerm) (σ : Nat → LTerm) : Nat → LTerm
  | 0 => u
  | n + 1 => σ n

/-- Single `β`-substitution `t[0 := u]`: substitutes `u` for index `0` and shifts all other free
variables down by `1`. -/
def subst0 (t u : LTerm) : LTerm :=
  subst (consSubst u LTerm.var) t

/-- Extensionality for `up`. -/
theorem up_ext {σ τ : Nat → LTerm} (h : ∀ n, σ n = τ n) : ∀ n, up σ n = up τ n
  | 0 => rfl
  | n + 1 => by simp [up, h n]

/-- Extensionality for `subst`. -/
theorem subst_ext {σ τ : Nat → LTerm} (h : ∀ n, σ n = τ n) (t : LTerm) :
    subst σ t = subst τ t := by
  induction t generalizing σ τ with
  | var n => exact h n
  | lam t ih => simp [subst, ih (up_ext h)]
  | app t u iht ihu => simp [subst, iht h, ihu h]

/-- Lifting the variable substitution `LTerm.var` yields `LTerm.var`. -/
theorem up_var : ∀ n, up LTerm.var n = .var n
  | 0 => rfl
  | _ + 1 => rfl

/-- Simultaneous substitution by `LTerm.var` is the identity on `LTerm`. -/
theorem subst_var (t : LTerm) : subst LTerm.var t = t := by
  induction t with
  | var _ => rfl
  | lam t ih =>
    simp only [subst]
    rw [subst_ext up_var, ih]
  | app t u iht ihu => simp [subst, iht, ihu]

/-- Parallel renaming is a special case of simultaneous substitution. -/
theorem ren_eq_subst (ξ : Nat → Nat) (t : LTerm) :
    ren ξ t = subst (fun n => .var (ξ n)) t := by
  induction t generalizing ξ with
  | var _ => rfl
  | lam t ih =>
    simp only [ren, subst]
    rw [ih]
    congr 1
    apply subst_ext
    intro n
    cases n <;> rfl
  | app t u iht ihu => simp [ren, subst, iht, ihu]

/-- Interaction of `up` with post-renaming. -/
theorem up_ren_comp (σ : Nat → LTerm) (ξ : Nat → Nat) :
    ∀ n, up (fun k => σ (ξ k)) n = up σ (upRen ξ n)
  | 0 => rfl
  | _ + 1 => rfl

/-- Substitution after renaming equals substitution with a renamed environment. -/
theorem subst_ren (σ : Nat → LTerm) (ξ : Nat → Nat) (t : LTerm) :
    subst σ (ren ξ t) = subst (fun n => σ (ξ n)) t := by
  induction t generalizing σ ξ with
  | var _ => rfl
  | lam t ih =>
    simp only [ren, subst]
    rw [ih, subst_ext (fun n => (up_ren_comp σ ξ n).symm)]
  | app t u iht ihu => simp [ren, subst, iht, ihu]

/-- Interaction of `upRen` and `up` under pre-renaming. -/
theorem ren_up_comp (ξ : Nat → Nat) (σ : Nat → LTerm) :
    ∀ n, ren (upRen ξ) (up σ n) = up (fun k => ren ξ (σ k)) n
  | 0 => rfl
  | n + 1 => by
    simp only [up]
    rw [ren_comp, ren_comp]
    exact ren_ext (fun _ => rfl) (σ n)

/-- Renaming after substitution equals substitution with renamed image terms. -/
theorem ren_subst (ξ : Nat → Nat) (σ : Nat → LTerm) (t : LTerm) :
    ren ξ (subst σ t) = subst (fun n => ren ξ (σ n)) t := by
  induction t generalizing ξ σ with
  | var _ => rfl
  | lam t ih =>
    simp only [ren, subst]
    rw [ih, subst_ext (ren_up_comp ξ σ)]
  | app t u iht ihu => simp [ren, subst, iht, ihu]

/-- Lifting commutes with simultaneous substitution composition. -/
theorem up_subst_comp (τ σ : Nat → LTerm) :
    ∀ n, subst (up τ) (up σ n) = up (fun k => subst τ (σ k)) n
  | 0 => rfl
  | n + 1 => by
    simp only [up]
    rw [subst_ren, ren_subst]
    exact subst_ext (fun _ => rfl) (σ n)

/-- Full algebraic substitution composition law (`subst_comp`). -/
theorem subst_comp (τ σ : Nat → LTerm) (t : LTerm) :
    subst τ (subst σ t) = subst (fun n => subst τ (σ n)) t := by
  induction t generalizing τ σ with
  | var _ => rfl
  | lam t ih =>
    simp only [subst]
    rw [ih, subst_ext (up_subst_comp τ σ)]
  | app t u iht ihu => simp [subst, iht, ihu]

/-- Substituting into `subst0 t u` distributes cleanly across `t` (under `up σ`) and `u`
(`subst_subst0`). -/
theorem subst_subst0 (σ : Nat → LTerm) (t u : LTerm) :
    subst σ (subst0 t u) = subst0 (subst (up σ) t) (subst σ u) := by
  unfold subst0
  rw [subst_comp, subst_comp]
  apply subst_ext
  intro n
  cases n with
  | zero => rfl
  | succ m =>
    simp only [consSubst, up]
    rw [subst_ren]
    exact (subst_var (σ m)).symm

/-- Direct collapse of `subst0 (subst (up σ) t) u` into a single `consSubst`. -/
theorem subst0_subst_up (σ : Nat → LTerm) (t u : LTerm) :
    subst0 (subst (up σ) t) u = subst (consSubst u σ) t := by
  unfold subst0
  rw [subst_comp]
  apply subst_ext
  intro n
  cases n with
  | zero => rfl
  | succ m =>
    simp only [consSubst, up]
    rw [subst_ren]
    exact subst_var (σ m)

/-- Renaming distributes across single `β`-substitution `subst0`. -/
theorem ren_subst0 (ξ : Nat → Nat) (t u : LTerm) :
    ren ξ (subst0 t u) = subst0 (ren (upRen ξ) t) (ren ξ u) := by
  unfold subst0
  rw [ren_subst, subst_ren]
  apply subst_ext
  intro n
  cases n <;> rfl

/-- Substituting into a `ren Nat.succ`-shifted term discards the substituted argument. -/
theorem subst0_ren_succ (t u : LTerm) : subst0 (ren Nat.succ t) u = t := by
  unfold subst0
  rw [subst_ren]
  exact subst_var t

/-- Substituting `var 0` into `ren (shiftFn 1 1) t` recovers `t` identically (key `β`/`η`
cancellation identity). -/
theorem subst0_ren_shift1_var0 (t : LTerm) : subst0 (ren (shiftFn 1 1) t) (.var 0) = t := by
  unfold subst0
  rw [subst_ren]
  have h : ∀ n, consSubst (.var 0) LTerm.var (shiftFn 1 1 n) = .var n := by
    intro n
    cases n with
    | zero => rfl
    | succ m => simp [shiftFn, consSubst]
  rw [subst_ext h, subst_var]

/-- Substitution into a shifted term via `consSubst u σ` cancels the shift. -/
theorem subst_consSubst_ren_succ (u : LTerm) (σ : Nat → LTerm) (t : LTerm) :
    subst (consSubst u σ) (ren Nat.succ t) = subst σ t := by
  rw [subst_ren]
  exact subst_ext (fun _ => rfl) t

/-- Commuting `shiftFn 1 (c + 1)` with `Nat.succ`. -/
theorem shiftFn_one_succ_comp (c : Nat) :
    ∀ n, shiftFn 1 (c + 1) (n + 1) = shiftFn 1 c n + 1 := by
  intro n
  simp only [shiftFn]
  by_cases h : n < c
  · have h1 : n + 1 < c + 1 := Nat.succ_lt_succ h
    simp [h, h1]
  · have h1 : ¬ (n + 1 < c + 1) := by omega
    simp [h, h1]

/-- Shifting `ren Nat.succ t` by `shiftFn 1 (c + 1)` equals `ren Nat.succ (ren (shiftFn 1 c) t)`. -/
theorem ren_shift1_succ (c : Nat) (t : LTerm) :
    ren (shiftFn 1 (c + 1)) (ren Nat.succ t) = ren Nat.succ (ren (shiftFn 1 c) t) := by
  rw [ren_comp, ren_comp]
  exact ren_ext (shiftFn_one_succ_comp c) t

/-! ## Section 3: One-Step `β`, `η`, and `β-η` Reductions, Closures, and Normal Forms -/

/-- Full non-deterministic one-step `β`-reduction (`→_β`). -/
inductive BetaStep : LTerm → LTerm → Prop where
  -- Root `β`-contraction `(λ t) u →_β t[0 := u]`.
  | beta (t u : LTerm) : BetaStep (.app (.lam t) u) (subst0 t u)
  -- Reduction inside a `λ`-abstraction body.
  | lam {t t' : LTerm} : BetaStep t t' → BetaStep (.lam t) (.lam t')
  -- Reduction in the function position of an application.
  | appL {t t' : LTerm} (u : LTerm) : BetaStep t t' → BetaStep (.app t u) (.app t' u)
  -- Reduction in the argument position of an application.
  | appR (t : LTerm) {u u' : LTerm} : BetaStep u u' → BetaStep (.app t u) (.app t u')

/-- Full non-deterministic one-step `η`-reduction (`→_η`).
Uses `ren Nat.succ t` to represent an abstraction body `λ (t↑ · 0)` where index `0` is not free
in `t↑`. -/
inductive EtaStep : LTerm → LTerm → Prop where
  -- Root `η`-contraction `λ (t↑ · 0) →_η t`.
  | eta (t : LTerm) : EtaStep (.lam (.app (ren Nat.succ t) (.var 0))) t
  -- Reduction inside a `λ`-abstraction body.
  | lam {t t' : LTerm} : EtaStep t t' → EtaStep (.lam t) (.lam t')
  -- Reduction in the function position of an application.
  | appL {t t' : LTerm} (u : LTerm) : EtaStep t t' → EtaStep (.app t u) (.app t' u)
  -- Reduction in the argument position of an application.
  | appR (t : LTerm) {u u' : LTerm} : EtaStep u u' → EtaStep (.app t u) (.app t u')

/-- Combined one-step `β-η`-reduction (`→_{βη} = →_β ∪ →_η`). -/
inductive BetaEtaStep : LTerm → LTerm → Prop where
  -- A `β`-reduction step.
  | beta {t u : LTerm} : BetaStep t u → BetaEtaStep t u
  -- An `η`-reduction step.
  | eta {t u : LTerm} : EtaStep t u → BetaEtaStep t u

/-- Multi-step `β`-reduction (`→*_β`). -/
abbrev BetaStar : LTerm → LTerm → Prop := ReflTrans BetaStep

/-- Multi-step `η`-reduction (`→*_η`). -/
abbrev EtaStar : LTerm → LTerm → Prop := ReflTrans EtaStep

/-- Multi-step `β-η`-reduction (`→*_{βη}`). -/
abbrev BetaEtaStar : LTerm → LTerm → Prop := ReflTrans BetaEtaStep

/-- Symmetric `β`-conversion (`=_β`). -/
abbrev BetaConv : LTerm → LTerm → Prop := EquivClos BetaStep

/-- Symmetric `η`-conversion (`=_η`). -/
abbrev EtaConv : LTerm → LTerm → Prop := EquivClos EtaStep

/-- Symmetric `β-η`-conversion (`=_{βη}`). -/
abbrev BetaEtaConv : LTerm → LTerm → Prop := EquivClos BetaEtaStep

/-- A term is in `β`-normal form if it admits no `BetaStep`. -/
abbrev IsBetaNF (t : LTerm) : Prop := IsNormalForm BetaStep t

/-- A term is in `β-η`-normal form if it admits no `BetaEtaStep`. -/
abbrev IsBetaEtaNF (t : LTerm) : Prop := IsNormalForm BetaEtaStep t

/-- Alternative `freeIn`-based introduction rule for root `η`-reduction. -/
theorem etaStep_of_not_freeIn {u : LTerm} (hf : freeIn 0 u = false) :
    EtaStep (.lam (.app u (.var 0))) (unshift0 u) := by
  have heq : u = ren Nat.succ (unshift0 u) := (ren_succ_unshift0_of_not_freeIn hf).symm
  conv => lhs; rw [heq]
  exact .eta (unshift0 u)

/-- `BetaStep` is preserved by arbitrary parallel variable renamings. -/
theorem betaStep_ren (ξ : Nat → Nat) {t u : LTerm} (h : BetaStep t u) :
    BetaStep (ren ξ t) (ren ξ u) := by
  induction h generalizing ξ with
  | beta a b =>
    simp only [ren]
    rw [ren_subst0]
    exact .beta _ _
  | lam _ ih => exact .lam (ih (upRen ξ))
  | appL _ _ ih => exact .appL _ (ih ξ)
  | appR _ _ ih => exact .appR _ (ih ξ)

/-- `EtaStep` is preserved by arbitrary parallel variable renamings. -/
theorem etaStep_ren (ξ : Nat → Nat) {t u : LTerm} (h : EtaStep t u) :
    EtaStep (ren ξ t) (ren ξ u) := by
  induction h generalizing ξ with
  | eta a =>
    simp only [ren]
    have heq : ren (upRen ξ) (ren Nat.succ a) = ren Nat.succ (ren ξ a) := by
      rw [ren_comp, ren_comp]
      exact ren_ext (fun _ => rfl) a
    rw [heq]
    exact .eta (ren ξ a)
  | lam _ ih => exact .lam (ih (upRen ξ))
  | appL _ _ ih => exact .appL _ (ih ξ)
  | appR _ _ ih => exact .appR _ (ih ξ)

/-- `BetaEtaStep` is preserved by arbitrary parallel variable renamings. -/
theorem betaEtaStep_ren (ξ : Nat → Nat) {t u : LTerm} (h : BetaEtaStep t u) :
    BetaEtaStep (ren ξ t) (ren ξ u) := by
  cases h with
  | beta hb => exact .beta (betaStep_ren ξ hb)
  | eta he => exact .eta (etaStep_ren ξ he)

/-- `BetaStep` is preserved by arbitrary simultaneous substitutions. -/
theorem betaStep_subst (σ : Nat → LTerm) {t u : LTerm} (h : BetaStep t u) :
    BetaStep (subst σ t) (subst σ u) := by
  induction h generalizing σ with
  | beta a b =>
    simp only [subst]
    rw [subst_subst0]
    exact .beta _ _
  | lam _ ih => exact .lam (ih (up σ))
  | appL _ _ ih => exact .appL _ (ih σ)
  | appR _ _ ih => exact .appR _ (ih σ)

/-- Congruence of `BetaStar` under `lam`. -/
theorem betaStar_lam {t t' : LTerm} (h : BetaStar t t') : BetaStar (.lam t) (.lam t') :=
  h.map LTerm.lam (fun _ _ => BetaStep.lam)

/-- Congruence of `BetaStar` in the left argument of `app`. -/
theorem betaStar_appL {t t' : LTerm} (u : LTerm) (h : BetaStar t t') :
    BetaStar (.app t u) (.app t' u) :=
  h.map (fun x => LTerm.app x u) (fun _ _ => BetaStep.appL u)

/-- Congruence of `BetaStar` in the right argument of `app`. -/
theorem betaStar_appR (t : LTerm) {u u' : LTerm} (h : BetaStar u u') :
    BetaStar (.app t u) (.app t u') :=
  h.map (LTerm.app t) (fun _ _ => BetaStep.appR t)

/-- Full binary congruence of `BetaStar` under `app`. -/
theorem betaStar_app {t t' u u' : LTerm} (ht : BetaStar t t') (hu : BetaStar u u') :
    BetaStar (.app t u) (.app t' u') :=
  (betaStar_appL u ht).trans (betaStar_appR t' hu)

/-- `BetaStar` is preserved by parallel renamings. -/
theorem betaStar_ren (ξ : Nat → Nat) {t u : LTerm} (h : BetaStar t u) :
    BetaStar (ren ξ t) (ren ξ u) :=
  h.map (ren ξ) (fun _ _ => betaStep_ren ξ)

/-- `BetaStar` is preserved by simultaneous substitutions in the term position. -/
theorem betaStar_subst_left (σ : Nat → LTerm) {t u : LTerm} (h : BetaStar t u) :
    BetaStar (subst σ t) (subst σ u) :=
  h.map (subst σ) (fun _ _ => betaStep_subst σ)

/-- Pointwise `BetaStar` on substitution environments lifts to `subst`. -/
theorem betaStar_subst_right {σ τ : Nat → LTerm} (hσ : ∀ n, BetaStar (σ n) (τ n)) (t : LTerm) :
    BetaStar (subst σ t) (subst τ t) := by
  induction t generalizing σ τ with
  | var n => exact hσ n
  | lam t ih =>
    apply betaStar_lam
    apply ih
    intro n
    cases n with
    | zero => exact ReflTrans.refl (LTerm.var 0)
    | succ m => exact betaStar_ren Nat.succ (hσ m)
  | app t u iht ihu => exact betaStar_app (iht hσ) (ihu hσ)

/-- Full simultaneous substitution congruence for `BetaStar`. -/
theorem betaStar_subst {σ τ : Nat → LTerm} {t u : LTerm}
    (ht : BetaStar t u) (hσ : ∀ n, BetaStar (σ n) (τ n)) :
    BetaStar (subst σ t) (subst τ u) :=
  (betaStar_subst_left σ ht).trans (betaStar_subst_right hσ u)

/-- Full congruence of `BetaStar` under single `β`-substitution `subst0`. -/
theorem betaStar_subst0 {t t' u u' : LTerm} (ht : BetaStar t t') (hu : BetaStar u u') :
    BetaStar (subst0 t u) (subst0 t' u') := by
  unfold subst0
  apply betaStar_subst ht
  intro n
  cases n with
  | zero => exact hu
  | succ m => exact ReflTrans.refl (LTerm.var m)

/-- Congruence of `EtaStar` under `lam`. -/
theorem etaStar_lam {t t' : LTerm} (h : EtaStar t t') : EtaStar (.lam t) (.lam t') :=
  h.map LTerm.lam (fun _ _ => EtaStep.lam)

/-- Congruence of `EtaStar` under `app`. -/
theorem etaStar_app {t t' u u' : LTerm} (ht : EtaStar t t') (hu : EtaStar u u') :
    EtaStar (.app t u) (.app t' u') :=
  (ht.map (fun x => LTerm.app x u) (fun _ _ => EtaStep.appL u)).trans
    (hu.map (LTerm.app t') (fun _ _ => EtaStep.appR t'))

/-- `BetaStar` embeds into `BetaEtaStar`. -/
theorem betaStar_to_betaEtaStar {t u : LTerm} (h : BetaStar t u) : BetaEtaStar t u :=
  h.mono (fun _ _ => BetaEtaStep.beta)

/-- `EtaStar` embeds into `BetaEtaStar`. -/
theorem etaStar_to_betaEtaStar {t u : LTerm} (h : EtaStar t u) : BetaEtaStar t u :=
  h.mono (fun _ _ => BetaEtaStep.eta)

/-- Congruence of `BetaEtaStar` under `lam`. -/
theorem betaEtaStar_lam {t t' : LTerm} (h : BetaEtaStar t t') :
    BetaEtaStar (.lam t) (.lam t') :=
  h.map LTerm.lam (fun _ _ hs => by
    cases hs with
    | beta hb => exact BetaEtaStep.beta (.lam hb)
    | eta he => exact BetaEtaStep.eta (.lam he))

/-- Congruence of `BetaEtaStar` under `app`. -/
theorem betaEtaStar_app {t t' u u' : LTerm} (ht : BetaEtaStar t t') (hu : BetaEtaStar u u') :
    BetaEtaStar (.app t u) (.app t' u') :=
  (ht.map (fun x => LTerm.app x u) (fun _ _ hs => by
    cases hs with
    | beta hb => exact BetaEtaStep.beta (.appL u hb)
    | eta he => exact BetaEtaStep.eta (.appL u he))).trans
  (hu.map (LTerm.app t') (fun _ _ hs => by
    cases hs with
    | beta hb => exact BetaEtaStep.beta (.appR t' hb)
    | eta he => exact BetaEtaStep.eta (.appR t' he)))

/-- Computable recognizer for `β`-normal forms. -/
def isBetaNF : LTerm → Bool
  | .var _ => true
  | .lam t => isBetaNF t
  | .app (.lam _) _ => false
  | .app t u => isBetaNF t && isBetaNF u

/-- `isBetaNF` decides `IsBetaNF` exactly. -/
theorem isBetaNF_iff (t : LTerm) : isBetaNF t = true ↔ IsBetaNF t := by
  induction t with
  | var n =>
    simp only [isBetaNF, true_iff]
    intro u h; cases h
  | lam t ih =>
    simp only [isBetaNF, ih]
    constructor
    · intro ht u hu
      cases hu with
      | lam h => exact ht _ h
    · intro hlam u hu
      exact hlam (.lam u) (.lam hu)
  | app t u iht ihu =>
    cases t with
    | lam a =>
      simp only [isBetaNF, Bool.false_eq_true, false_iff]
      intro hnf
      exact hnf (subst0 a u) (.beta a u)
    | var n =>
      simp only [isBetaNF, Bool.true_and, ihu]
      constructor
      · intro hu v hv
        cases hv with
        | appL _ h1 => cases h1
        | appR _ h2 => exact hu _ h2
      · intro hnf v hv
        exact hnf (.app (.var n) v) (.appR (.var n) hv)
    | app t1 t2 =>
      simp only [isBetaNF, Bool.and_eq_true, iht, ihu]
      constructor
      · rintro ⟨ht, hu⟩ v hv
        cases hv with
        | appL _ h1 => exact ht _ h1
        | appR _ h2 => exact hu _ h2
      · intro hnf
        exact ⟨fun v hv => hnf (.app v u) (.appL u hv),
               fun v hv => hnf (.app (.app t1 t2) v) (.appR (.app t1 t2) hv)⟩

/-- Computable recognizer for `β-η`-normal forms. -/
def isBetaEtaNF : LTerm → Bool
  | .var _ => true
  | .lam t =>
    match t with
    | .app u (.var 0) => !(!freeIn 0 u) && isBetaEtaNF t
    | _ => isBetaEtaNF t
  | .app (.lam _) _ => false
  | .app t u => isBetaEtaNF t && isBetaEtaNF u

/-- Helper: a `λ`-body `t` admits an `EtaStep` iff `t` has an `η`-redex; here we prove exact
correctness of `isBetaEtaNF`. -/
theorem isBetaEtaNF_iff (t : LTerm) : isBetaEtaNF t = true ↔ IsBetaEtaNF t := by
  induction t with
  | var n =>
    simp only [isBetaEtaNF, true_iff]
    intro u h
    cases h with
    | beta hb => cases hb
    | eta he => cases he
  | lam t ih =>
    cases t with
    | app u v =>
      cases v with
      | var k =>
        cases k with
        | zero =>
          simp only [isBetaEtaNF, Bool.not_not, Bool.and_eq_true, ih]
          constructor
          · rintro ⟨hfree, ht⟩ w hw
            cases hw with
            | beta hb =>
              cases hb with
              | lam hb' => exact ht _ (.beta hb')
            | eta he =>
              cases he with
              | eta a =>
                rw [freeIn_zero_ren_succ] at hfree
                exact Bool.noConfusion hfree
              | lam he' => exact ht _ (.eta he')
          · intro hnf
            constructor
            · cases hf : freeIn 0 u with
              | true => rfl
              | false =>
                exact False.elim (hnf (unshift0 u) (.eta (etaStep_of_not_freeIn hf)))
            · intro w hw
              cases hw with
              | beta hb => exact hnf (.lam w) (.beta (.lam hb))
              | eta he => exact hnf (.lam w) (.eta (.lam he))
        | succ k' =>
          simp only [isBetaEtaNF, ih]
          constructor
          · intro ht w hw
            cases hw with
            | beta hb =>
              cases hb with
              | lam hb' => exact ht _ (.beta hb')
            | eta he =>
              cases he with
              | lam he' => exact ht _ (.eta he')
          · intro hnf w hw
            cases hw with
            | beta hb => exact hnf (.lam w) (.beta (.lam hb))
            | eta he => exact hnf (.lam w) (.eta (.lam he))
      | lam _ =>
        simp only [isBetaEtaNF, ih]
        constructor
        · intro ht w hw
          cases hw with
          | beta hb => cases hb with | lam hb' => exact ht _ (.beta hb')
          | eta he => cases he with | lam he' => exact ht _ (.eta he')
        · intro hnf w hw
          cases hw with
          | beta hb => exact hnf (.lam w) (.beta (.lam hb))
          | eta he => exact hnf (.lam w) (.eta (.lam he))
      | app _ _ =>
        simp only [isBetaEtaNF, ih]
        constructor
        · intro ht w hw
          cases hw with
          | beta hb => cases hb with | lam hb' => exact ht _ (.beta hb')
          | eta he => cases he with | lam he' => exact ht _ (.eta he')
        · intro hnf w hw
          cases hw with
          | beta hb => exact hnf (.lam w) (.beta (.lam hb))
          | eta he => exact hnf (.lam w) (.eta (.lam he))
    | var n =>
      have heq : isBetaEtaNF (.lam (.var n)) = isBetaEtaNF (.var n) := rfl
      rw [heq, ih]
      constructor
      · intro ht w hw
        cases hw with
        | beta hb => cases hb with | lam hb' => exact ht _ (.beta hb')
        | eta he => cases he with | lam he' => exact ht _ (.eta he')
      · intro hnf w hw
        cases hw with
        | beta hb => exact hnf (.lam w) (.beta (.lam hb))
        | eta he => exact hnf (.lam w) (.eta (.lam he))
    | lam a =>
      have heq : isBetaEtaNF (.lam (.lam a)) = isBetaEtaNF (.lam a) := rfl
      rw [heq, ih]
      constructor
      · intro ht w hw
        cases hw with
        | beta hb => cases hb with | lam hb' => exact ht _ (.beta hb')
        | eta he => cases he with | lam he' => exact ht _ (.eta he')
      · intro hnf w hw
        cases hw with
        | beta hb => exact hnf (.lam w) (.beta (.lam hb))
        | eta he => exact hnf (.lam w) (.eta (.lam he))
  | app t u iht ihu =>
    cases t with
    | lam a =>
      simp only [isBetaEtaNF, Bool.false_eq_true, false_iff]
      intro hnf
      exact hnf (subst0 a u) (.beta (.beta a u))
    | var n =>
      simp only [isBetaEtaNF, Bool.true_and, ihu]
      constructor
      · intro hu v hv
        cases hv with
        | beta hb =>
          cases hb with
          | appL _ h1 => cases h1
          | appR _ h2 => exact hu _ (.beta h2)
        | eta he =>
          cases he with
          | appL _ h1 => cases h1
          | appR _ h2 => exact hu _ (.eta h2)
      · intro hnf v hv
        cases hv with
        | beta hb => exact hnf (.app (.var n) v) (.beta (.appR (.var n) hb))
        | eta he => exact hnf (.app (.var n) v) (.eta (.appR (.var n) he))
    | app t1 t2 =>
      simp only [isBetaEtaNF, Bool.and_eq_true, iht, ihu]
      constructor
      · rintro ⟨ht, hu⟩ v hv
        cases hv with
        | beta hb =>
          cases hb with
          | appL _ h1 => exact ht _ (.beta h1)
          | appR _ h2 => exact hu _ (.beta h2)
        | eta he =>
          cases he with
          | appL _ h1 => exact ht _ (.eta h1)
          | appR _ h2 => exact hu _ (.eta h2)
      · intro hnf
        constructor
        · intro v hv
          cases hv with
          | beta hb => exact hnf (.app v u) (.beta (.appL u hb))
          | eta he => exact hnf (.app v u) (.eta (.appL u he))
        · intro v hv
          cases hv with
          | beta hb => exact hnf (.app (.app t1 t2) v) (.beta (.appR (.app t1 t2) hb))
          | eta he => exact hnf (.app (.app t1 t2) v) (.eta (.appR (.app t1 t2) he))

/-! ## Section 4: Church Encodings, `Y`, `Ω`, and Failure of One-Step Diamond -/

/-- Identity combinator `I = λ x. x`. -/
def combI : LTerm := .lam (.var 0)

/-- Church true combinator `K = λ x. λ y. x`. -/
def churchTrue : LTerm := .lam (.lam (.var 1))

/-- Church false combinator `KI = λ x. λ y. y`. -/
def churchFalse : LTerm := .lam (.lam (.var 0))

/-- Church encoding of a Lean `Bool`. -/
def churchBool : Bool → LTerm
  | true => churchTrue
  | false => churchFalse

/-- Iterated application `f^n x = f (f (... (f x)))`. -/
def iterApp (f x : LTerm) : Nat → LTerm
  | 0 => x
  | n + 1 => .app f (iterApp f x n)

/-- Church numeral `c_n = λ f. λ x. f^n x`. -/
def churchNum (n : Nat) : LTerm :=
  .lam (.lam (iterApp (.var 1) (.var 0) n))

/-- Church addition combinator `ADD = λ m. λ n. λ f. λ x. m f (n f x)`. -/
def churchAdd : LTerm :=
  .lam (.lam (.lam (.lam (.app (.app (.var 3) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0))))))

/-- Church multiplication combinator `MUL = λ m. λ n. λ f. λ x. m (n f) x`. -/
def churchMul : LTerm :=
  .lam (.lam (.lam (.lam (.app (.app (.var 3) (.app (.var 2) (.var 1))) (.var 0)))))

/-- Self-application combinator `ω = λ x. x x`. -/
def omegaHalf : LTerm :=
  .lam (.app (.var 0) (.var 0))

/-- Canonical non-terminating `λ`-term `Ω = (λ x. x x) (λ x. x x)`. -/
def Omega : LTerm :=
  .app omegaHalf omegaHalf

/-- Curry's paradoxical fixed-point combinator `Y = λ f. (λ x. f (x x)) (λ x. f (x x))`. -/
def YComb : LTerm :=
  let half := LTerm.lam (.app (.var 1) (.app (.var 0) (.var 0)))
  .lam (.app half half)

/-- `churchTrue` (`K`) is in `β`-normal form. -/
theorem churchTrue_isBetaNF : IsBetaNF churchTrue :=
  (isBetaNF_iff churchTrue).mp rfl

/-- `churchFalse` (`KI`) is in `β`-normal form. -/
theorem churchFalse_isBetaNF : IsBetaNF churchFalse :=
  (isBetaNF_iff churchFalse).mp rfl

/-- `churchTrue` (`K`) is in `β-η`-normal form. -/
theorem churchTrue_isBetaEtaNF : IsBetaEtaNF churchTrue :=
  (isBetaEtaNF_iff churchTrue).mp rfl

/-- `churchFalse` (`KI`) is in `β-η`-normal form. -/
theorem churchFalse_isBetaEtaNF : IsBetaEtaNF churchFalse :=
  (isBetaEtaNF_iff churchFalse).mp rfl

/-- `churchTrue` and `churchFalse` are syntactically distinct. -/
theorem churchTrue_ne_churchFalse : churchTrue ≠ churchFalse := by
  decide

/-- Helper: `iterApp (var 1) (var 0) n` is in `β`-normal form for every `n`. -/
theorem iterApp_var1_var0_isBetaNF (n : Nat) :
    isBetaNF (iterApp (.var 1) (.var 0) n) = true := by
  induction n with
  | zero => rfl
  | succ k ih => simp [iterApp, isBetaNF, ih]

/-- Every Church numeral `churchNum n` is in `β`-normal form. -/
theorem churchNum_isBetaNF (n : Nat) : IsBetaNF (churchNum n) :=
  (isBetaNF_iff (churchNum n)).mp (iterApp_var1_var0_isBetaNF n)

/-- Helper: `iterApp (var 1) (var 0) n` is injective in `n`. -/
theorem iterApp_var1_var0_inj {m n : Nat}
    (h : iterApp (.var 1) (.var 0) m = iterApp (.var 1) (.var 0) n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => simp [iterApp] at h
  | succ k ih =>
    cases n with
    | zero => simp [iterApp] at h
    | succ j =>
      simp only [iterApp, LTerm.app.injEq] at h
      exact congrArg Nat.succ (ih h.2)

/-- Church numerals are syntactically injective: `churchNum m = churchNum n → m = n`. -/
theorem churchNum_inj {m n : Nat} (h : churchNum m = churchNum n) : m = n := by
  simp only [churchNum, LTerm.lam.injEq] at h
  exact iterApp_var1_var0_inj h

/-- Helper: `iterApp (var 1) (var 0) n` is in `β-η`-normal form for every `n`. -/
theorem iterApp_var1_var0_isBetaEtaNF (n : Nat) :
    isBetaEtaNF (iterApp (.var 1) (.var 0) n) = true := by
  induction n with
  | zero => rfl
  | succ k ih => simp [iterApp, isBetaEtaNF, ih]

/-- `churchNum 0` is in `β-η`-normal form. -/
theorem churchNum_zero_isBetaEtaNF : IsBetaEtaNF (churchNum 0) :=
  (isBetaEtaNF_iff (churchNum 0)).mp rfl

/-- `churchNum 1` reduces in one `η`-step to `combI = λ f. f`, which is in `β-η`-normal form. -/
theorem churchNum_one_etaStep_combI : EtaStep (churchNum 1) combI :=
  .lam (.eta (.var 0))

/-- `combI` is in `β-η`-normal form. -/
theorem combI_isBetaEtaNF : IsBetaEtaNF combI :=
  (isBetaEtaNF_iff combI).mp rfl

/-- Every Church numeral `churchNum (n + 2)` is already in `β-η`-normal form. -/
theorem churchNum_succ_succ_isBetaEtaNF (n : Nat) : IsBetaEtaNF (churchNum (n + 2)) := by
  rw [← isBetaEtaNF_iff]
  simp [churchNum, iterApp, isBetaEtaNF, iterApp_var1_var0_isBetaEtaNF n]

/-- Renaming distributes over `iterApp`. -/
theorem ren_iterApp (ξ : Nat → Nat) (f x : LTerm) (n : Nat) :
    ren ξ (iterApp f x n) = iterApp (ren ξ f) (ren ξ x) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [iterApp, ren, ih]

/-- Simultaneous substitution distributes over `iterApp`. -/
theorem subst_iterApp (σ : Nat → LTerm) (f x : LTerm) (n : Nat) :
    subst σ (iterApp f x n) = iterApp (subst σ f) (subst σ x) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [iterApp, subst, ih]

/-- Church numerals are closed: any renaming leaves `churchNum n` unchanged. -/
theorem ren_churchNum (ξ : Nat → Nat) (n : Nat) : ren ξ (churchNum n) = churchNum n := by
  simp only [churchNum, ren, ren_iterApp]
  rfl

/-- Church numerals are closed: any simultaneous substitution leaves `churchNum n` unchanged. -/
theorem subst_churchNum (σ : Nat → LTerm) (n : Nat) : subst σ (churchNum n) = churchNum n := by
  simp only [churchNum, subst, subst_iterApp]
  rfl

/-- Applying `churchNum n` to arguments `f` and `x` `β`-reduces in two steps to `iterApp f x n`. -/
theorem churchNum_app_betaStar (n : Nat) (f x : LTerm) :
    BetaStar (.app (.app (churchNum n) f) x) (iterApp f x n) := by
  have h1 : BetaStep (.app (churchNum n) f) (.lam (iterApp (ren Nat.succ f) (.var 0) n)) := by
    have heq : subst0 (.lam (iterApp (.var 1) (.var 0) n)) f =
        .lam (iterApp (ren Nat.succ f) (.var 0) n) := by
      simp [subst0, subst, subst_iterApp, up, consSubst]
    rw [← heq]
    exact .beta _ _
  have h2 : BetaStep (.app (.lam (iterApp (ren Nat.succ f) (.var 0) n)) x) (iterApp f x n) := by
    have heq : subst0 (iterApp (ren Nat.succ f) (.var 0) n) x = iterApp f x n := by
      simp only [subst0, subst_iterApp]
      have hrf : subst (consSubst x LTerm.var) (ren Nat.succ f) = f := subst0_ren_succ f x
      rw [hrf]
      rfl
    rw [← heq]
    exact .beta _ _
  exact .head (.appL x h1) (.single h2)

/-- Iterated application satisfies `iterApp f (iterApp f x n) m = iterApp f x (m + n)`. -/
theorem iterApp_add (f x : LTerm) (m n : Nat) :
    iterApp f (iterApp f x n) m = iterApp f x (m + n) := by
  induction m with
  | zero => simp [iterApp]
  | succ k ih =>
    simp only [iterApp, ih]
    have h : k + 1 + n = (k + n) + 1 := by omega
    rw [h]
    rfl

/-- Exact `β`-reduction correctness of Church addition:
`churchAdd (churchNum m) (churchNum n) →*_β churchNum (m + n)`. -/
theorem churchAdd_betaStar (m n : Nat) :
    BetaStar (.app (.app churchAdd (churchNum m)) (churchNum n)) (churchNum (m + n)) := by
  have h1 : BetaStep (.app churchAdd (churchNum m))
      (.lam (.lam (.lam (.app (.app (churchNum m) (.var 1))
        (.app (.app (.var 2) (.var 1)) (.var 0)))))) := by
    have heq : subst0
        (.lam (.lam (.lam (.app (.app (.var 3) (.var 1))
          (.app (.app (.var 2) (.var 1)) (.var 0))))))
        (churchNum m) =
        .lam (.lam (.lam (.app (.app (churchNum m) (.var 1))
          (.app (.app (.var 2) (.var 1)) (.var 0))))) := by
      simp [subst0, subst, up, consSubst, ren, ren_churchNum]
    rw [← heq]
    exact .beta _ _
  have h2 : BetaStep
      (.app (.lam (.lam (.lam (.app (.app (churchNum m) (.var 1))
        (.app (.app (.var 2) (.var 1)) (.var 0)))))) (churchNum n))
      (.lam (.lam (.app (.app (churchNum m) (.var 1))
        (.app (.app (churchNum n) (.var 1)) (.var 0))))) := by
    have heq : subst0
        (.lam (.lam (.app (.app (churchNum m) (.var 1))
          (.app (.app (.var 2) (.var 1)) (.var 0)))))
        (churchNum n) =
        .lam (.lam (.app (.app (churchNum m) (.var 1))
          (.app (.app (churchNum n) (.var 1)) (.var 0)))) := by
      simp [subst0, subst, up, consSubst, ren, ren_churchNum, subst_churchNum]
    rw [← heq]
    exact .beta _ _
  have h3 : BetaStar
      (.app (.app (churchNum m) (.var 1)) (.app (.app (churchNum n) (.var 1)) (.var 0)))
      (iterApp (.var 1) (.var 0) (m + n)) := by
    have hr := betaStar_appR (.app (churchNum m) (.var 1))
      (churchNum_app_betaStar n (.var 1) (.var 0))
    have hm := churchNum_app_betaStar m (.var 1) (iterApp (.var 1) (.var 0) n)
    rw [iterApp_add] at hm
    exact hr.trans hm
  exact (ReflTrans.head (.appL (churchNum n) h1) (.single h2)).trans
    (betaStar_lam (betaStar_lam h3))

/-- Helper for Church multiplication: iterating `λ x. iterApp f x n` `m` times reduces to
`iterApp f x (m * n)`. -/
theorem iterApp_mul_betaStar (f x : LTerm) (m n : Nat) :
    BetaStar (iterApp (.lam (iterApp (ren Nat.succ f) (.var 0) n)) x m)
      (iterApp f x (m * n)) := by
  induction m with
  | zero =>
    simp [iterApp]
    exact .refl x
  | succ k ih =>
    simp only [iterApp]
    have hstep : BetaStep
        (.app (.lam (iterApp (ren Nat.succ f) (.var 0) n)) (iterApp f x (k * n)))
        (iterApp f (iterApp f x (k * n)) n) := by
      have heq : subst0 (iterApp (ren Nat.succ f) (.var 0) n) (iterApp f x (k * n)) =
          iterApp f (iterApp f x (k * n)) n := by
        simp only [subst0, subst_iterApp]
        have hrf : subst (consSubst (iterApp f x (k * n)) LTerm.var) (ren Nat.succ f) = f :=
          subst0_ren_succ f (iterApp f x (k * n))
        rw [hrf]
        rfl
      rw [← heq]
      exact .beta _ _
    have hmul : n + k * n = (k + 1) * n := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [iterApp_add, hmul] at hstep
    exact (betaStar_appR _ ih).trans (.single hstep)

/-- Exact `β`-reduction correctness of Church multiplication:
`churchMul (churchNum m) (churchNum n) →*_β churchNum (m * n)`. -/
theorem churchMul_betaStar (m n : Nat) :
    BetaStar (.app (.app churchMul (churchNum m)) (churchNum n)) (churchNum (m * n)) := by
  have h1 : BetaStep (.app churchMul (churchNum m))
      (.lam (.lam (.lam (.app (.app (churchNum m) (.app (.var 2) (.var 1))) (.var 0))))) := by
    have heq : subst0
        (.lam (.lam (.lam (.app (.app (.var 3) (.app (.var 2) (.var 1))) (.var 0)))))
        (churchNum m) =
        .lam (.lam (.lam (.app (.app (churchNum m) (.app (.var 2) (.var 1))) (.var 0)))) := by
      simp [subst0, subst, up, consSubst, ren, ren_churchNum]
    rw [← heq]
    exact .beta _ _
  have h2 : BetaStep
      (.app (.lam (.lam (.lam (.app (.app (churchNum m) (.app (.var 2) (.var 1))) (.var 0)))))
        (churchNum n))
      (.lam (.lam (.app (.app (churchNum m) (.app (churchNum n) (.var 1))) (.var 0)))) := by
    have heq : subst0
        (.lam (.lam (.app (.app (churchNum m) (.app (.var 2) (.var 1))) (.var 0))))
        (churchNum n) =
        .lam (.lam (.app (.app (churchNum m) (.app (churchNum n) (.var 1))) (.var 0))) := by
      simp [subst0, subst, up, consSubst, ren, ren_churchNum, subst_churchNum]
    rw [← heq]
    exact .beta _ _
  have hnf : BetaStep (.app (churchNum n) (.var 1))
      (.lam (iterApp (ren Nat.succ (.var 1)) (.var 0) n)) := by
    have heq : subst0 (.lam (iterApp (.var 1) (.var 0) n)) (.var 1) =
        .lam (iterApp (ren Nat.succ (.var 1)) (.var 0) n) := by
      simp [subst0, subst, subst_iterApp, up, consSubst]
    rw [← heq]
    exact .beta _ _
  have hbody : BetaStar
      (.app (.app (churchNum m) (.app (churchNum n) (.var 1))) (.var 0))
      (iterApp (.var 1) (.var 0) (m * n)) := by
    have ha := betaStar_appL (.var 0) (betaStar_appR (churchNum m) (.single hnf))
    have hb := churchNum_app_betaStar m (.lam (iterApp (ren Nat.succ (.var 1)) (.var 0) n)) (.var 0)
    have hc := iterApp_mul_betaStar (.var 1) (.var 0) m n
    exact ha.trans (hb.trans hc)
  exact (ReflTrans.head (.appL (churchNum n) h1) (.single h2)).trans
    (betaStar_lam (betaStar_lam hbody))

/-- `Ω` reduces to itself in a single `β`-step. -/
theorem omega_betaStep_self : BetaStep Omega Omega := by
  have heq : subst0 (.app (.var 0) (.var 0)) omegaHalf = Omega := rfl
  rw [← heq]
  exact .beta (.app (.var 0) (.var 0)) omegaHalf

/-- `Ω` is the unique one-step `β`-reduct of `Ω`. -/
theorem omega_betaStep_unique {u : LTerm} (h : BetaStep Omega u) : u = Omega := by
  cases h with
  | beta _ _ => rfl
  | appL _ h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL _ h3 => cases h3
      | appR _ h3 => cases h3
  | appR _ h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL _ h3 => cases h3
      | appR _ h3 => cases h3

/-- Every multi-step `β`-reduct of `Ω` equals `Ω`. -/
theorem omega_betaStar_eq {u : LTerm} (h : BetaStar Omega u) : u = Omega := by
  have aux : ∀ s t, BetaStar s t → s = Omega → t = Omega := by
    intro s t hst hs
    induction hst with
    | refl _ => exact hs
    | head hab _ ih =>
      subst hs
      exact ih (omega_betaStep_unique hab)
  exact aux Omega u h rfl

/-- `Ω` has no `β`-normal form. -/
theorem omega_no_betaNF : ¬ ∃ n, BetaStar Omega n ∧ IsBetaNF n := by
  rintro ⟨n, hstar, hnf⟩
  have heq := omega_betaStar_eq hstar
  subst heq
  exact hnf Omega omega_betaStep_self

/-- Helper half-term `W f = λ x. f↑ (x x)` arising from one `β`-step of `Y f`. -/
def yHalf (f : LTerm) : LTerm :=
  .lam (.app (ren Nat.succ f) (.app (.var 0) (.var 0)))

/-- One `β`-step from `Y f` yields `(W f) (W f)`. -/
theorem yComb_app_step (f : LTerm) :
    BetaStep (.app YComb f) (.app (yHalf f) (yHalf f)) := by
  have heq : subst0
      (.app (.lam (.app (.var 1) (.app (.var 0) (.var 0))))
        (.lam (.app (.var 1) (.app (.var 0) (.var 0))))) f =
      .app (yHalf f) (yHalf f) := by
    simp [yHalf, subst0, subst, up, consSubst]
  rw [← heq]
  exact .beta _ _

/-- One `β`-step from `(W f) (W f)` yields `f ((W f) (W f))`. -/
theorem yHalf_app_step (f : LTerm) :
    BetaStep (.app (yHalf f) (yHalf f)) (.app f (.app (yHalf f) (yHalf f))) := by
  have heq : subst0 (.app (ren Nat.succ f) (.app (.var 0) (.var 0))) (yHalf f) =
      .app f (.app (yHalf f) (yHalf f)) := by
    simp only [subst0, subst]
    have hrf : subst (consSubst (yHalf f) LTerm.var) (ren Nat.succ f) = f :=
      subst0_ren_succ f (yHalf f)
    rw [hrf]
    rfl
  rw [← heq]
  exact .beta _ _

/-- Exact `Y`-combinator fixed-point conversion: `Y f =_β f (Y f)` for every `λ`-term `f`. -/
theorem yComb_fixed_point_conv (f : LTerm) :
    BetaConv (.app YComb f) (.app f (.app YComb f)) := by
  have h1 : BetaStar (.app YComb f) (.app f (.app (yHalf f) (yHalf f))) :=
    .head (yComb_app_step f) (.single (yHalf_app_step f))
  have h2 : BetaStar (.app f (.app YComb f)) (.app f (.app (yHalf f) (yHalf f))) :=
    .single (.appR f (yComb_app_step f))
  exact .trans h1.toEquivClos (.symm h2.toEquivClos)

/-- Counterexample source term `(λ x. x x) ((λ y. y) z)` demonstrating that one-step `β`-reduction
fails the Diamond Property due to redex duplication. -/
def diamondCounterTerm : LTerm :=
  .app (.lam (.app (.var 0) (.var 0))) (.app (.lam (.var 0)) (.var 0))

/-- Outer `β`-reduct `((λ y. y) z) ((λ y. y) z)` of `diamondCounterTerm`. -/
def diamondCounterLeft : LTerm :=
  .app (.app (.lam (.var 0)) (.var 0)) (.app (.lam (.var 0)) (.var 0))

/-- Inner `β`-reduct `(λ x. x x) z` of `diamondCounterTerm`. -/
def diamondCounterRight : LTerm :=
  .app (.lam (.app (.var 0) (.var 0))) (.var 0)

/-- `diamondCounterTerm` steps in one `β`-step to `diamondCounterLeft`. -/
theorem diamondCounter_step_left : BetaStep diamondCounterTerm diamondCounterLeft :=
  .beta (.app (.var 0) (.var 0)) (.app (.lam (.var 0)) (.var 0))

/-- `diamondCounterTerm` steps in one `β`-step to `diamondCounterRight`. -/
theorem diamondCounter_step_right : BetaStep diamondCounterTerm diamondCounterRight :=
  .appR (.lam (.app (.var 0) (.var 0))) (.beta (.var 0) (.var 0))

/-- Every one-step `β`-reduct of `diamondCounterRight` is `z z`. -/
theorem diamondCounterRight_unique_step {v : LTerm} (h : BetaStep diamondCounterRight v) :
    v = .app (.var 0) (.var 0) := by
  cases h with
  | beta _ _ => rfl
  | appL _ h1 =>
    cases h1 with
    | lam h2 =>
      cases h2 with
      | appL _ h3 => cases h3
      | appR _ h3 => cases h3
  | appR _ h1 => cases h1

/-- `diamondCounterLeft` cannot reach `z z` in a single `β`-step because both copies of
`(λ y. y) z` would have to contract simultaneously. -/
theorem diamondCounterLeft_not_step_zz :
    ¬ BetaStep diamondCounterLeft (.app (.var 0) (.var 0)) := by
  intro h
  cases h

/-- **Failure of One-Step Diamond for `β`-Reduction (`betaStep_not_diamond`):**
One-step `BetaStep` does NOT satisfy the Diamond Property, witnessed concretely by
`(λ x. x x) ((λ y. y) z)`. This motivates Tait–Martin-Löf parallel reduction. -/
theorem betaStep_not_diamond : ¬ Diamond BetaStep := by
  intro hd
  obtain ⟨v, hvL, hvR⟩ := hd diamondCounterTerm diamondCounterLeft diamondCounterRight
    diamondCounter_step_left diamondCounter_step_right
  have hv := diamondCounterRight_unique_step hvR
  subst hv
  exact diamondCounterLeft_not_step_zz hvL

end PNP.CR36UntypedLambdaCore
