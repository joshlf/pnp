/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Full `F_<:` and Kernel `F_<:` Subtyping Core (Pierce 1994)

This module formalizes the syntax, declarative subtyping, syntax-directed algorithmic subtyping,
transitivity elimination, narrowing, and Kernel `F_<:` decision procedure underlying Benjamin C.
Pierce's landmark theorem (*Bounded Quantification Is Undecidable*, *Information and Computation*
112(1):131–165, July 1994, `doi:10.1006/inco.1994.1055`; preliminary version POPL 1992).

## Main Components

1. **Concrete Full `F_<:` Type Syntax (`FTy`, `Ctx`, `shift`, `ctxLookup`, `neg`):**
   - De Bruijn–indexed type syntax with `top` (`⊤`), `tvar` (type variable index), `arr` (`S → T`),
     and `all` (`∀ X <: S₁. S₂`), together with Pierce's negation macro `neg S := ∀ X <: S. X`.
   - Exact shift-commutation, shift-merge, closedness, and context-lookup lemmas for ordered
     de Bruijn subtyping contexts `Ctx := List FTy`.
2. **Declarative & Algorithmic Full `F_<:` (`DeclSub`, `AlgSub`, `AlgSubD`):**
   - Full contravariant-bound `∀`-subtyping (Curien & Ghelli 1992; Cardelli–Martini–Mitchell–Scedrov
     1994): `Γ ⊢ T₁ <: S₁` and `Γ, X <: T₁ ⊢ S₂ <: T₂` yield `Γ ⊢ (∀ X <: S₁. S₂) <: (∀ X <: T₁. T₂)`.
   - Guarded syntax-directed `AlgSub` (and positive-size `AlgSubD`) where every query `(Γ, S, T)`
     matches at most one rule (`algStep`, `algSub_iff_algStep`), making proof search deterministic.
   - Simultaneous strong induction on syntactic type size (`tySize`) proving **Transitivity
     Elimination** (`algSub_trans`) and **Narrowing** (`algSub_narrow`), yielding the exact
     equivalence `declSub_iff_algSub : DeclSub Γ S T ↔ AlgSub Γ S T`.
3. **Kernel `F_<:` & Computable Decider (`KernelDeclSub`, `KernelAlgSub`, `decideKernelSub`):**
   - Equal-bounds `∀`-subtyping (`S₁ = T₁`) with transitivity elimination (`kernelAlgSub_trans`),
     exact equivalence (`kernelDeclSub_iff_kernelAlgSub`), and inclusion into Full `F_<:`
     (`kernelAlgSub_to_algSub`).
   - Context-aware termination weight (`tyWeight`, `ctxWeights`) strictly decreasing under every
     Kernel `F_<:` rule, giving a total computable decider `decideKernelSub` proved sound and
     complete (`decideKernelSub_iff`, `decideKernelSub_iff_decl`).
4. **Bounded-Fuel Full `F_<:` Proof Search (`searchAlgSubFuel`):**
   - Executable bounded-depth search for `AlgSub`, proved sound and complete over finite fuel
     (`algSub_iff_exists_searchAlgSubFuel`), witnessing semi-decidability and kernel-checked traces.

## Prior-Art Credit

Full `F_<:` subtyping equivalence (transitivity elimination and narrowing) is due to Curien and
Ghelli (1992, *Coherence of subsumption, minimum typing and type-checking in `F_≤`*, MSCS) and
Cardelli, Martini, Mitchell, and Scedrov (1994, *An extension of System F with subtyping*, Inf.
Comput.); undecidability of Full `F_<:` and decidability of Kernel `F_<:` are established by
Pierce (POPL 1992; Inf. Comput. 1994, `doi:10.1006/inco.1994.1055`). Prior interactive theorem
prover mechanizations of `F_<:` metatheory and undecidability include the POPLmark Challenge 1A
solutions (Aydemir et al., Coq/Isabelle/Twelf), Forster and Kirst's Coq Library of Undecidability
Proofs, and `cslib`.
-/

namespace PNP.Pierce94FullFsubCore

/-! ## Section 1: Full `F_<:` Type Syntax, De Bruijn Shifting, and Context Lookup -/

/-- Types of Full and Kernel `F_<:` using de Bruijn indices for bound type variables. -/
inductive FTy : Type where
  -- Maximal supertype `⊤`.
  | top : FTy
  -- Type variable identified by a de Bruijn index (`0` = innermost binding).
  | tvar : Nat → FTy
  -- Function type `S → T` (contravariant in `S`, covariant in `T`).
  | arr : FTy → FTy → FTy
  -- Bounded universal quantification `∀ X <: bound. body` (binds index `0` in `body`).
  | all : FTy → FTy → FTy
  deriving DecidableEq, Repr

/-- Subtyping context storing upper bounds in reverse order (index `0` is the most recently bound
variable, whose bound lives in the tail context). -/
abbrev Ctx := List FTy

/-- Pierce's negation macro `¬S := ∀ X <: S. X`. -/
def neg (S : FTy) : FTy := .all S (.tvar 0)

/-- Syntactic size of an `F_<:` type, invariant under de Bruijn shifting. -/
def tySize : FTy → Nat
  | .top => 1
  | .tvar _ => 1
  | .arr a b => 1 + tySize a + tySize b
  | .all a b => 1 + tySize a + tySize b

/-- Every type has strictly positive syntactic size. -/
theorem tySize_pos (T : FTy) : 0 < tySize T := by
  cases T <;> simp [tySize] <;> omega

/-- Shifts a de Bruijn variable index `i` by `d` above cutoff `c`. -/
def shiftIdx (d c i : Nat) : Nat :=
  if i < c then i else i + d

/-- Shifts all free de Bruijn type variables at or above cutoff `c` upward by `d`. -/
def shift (d c : Nat) : FTy → FTy
  | .top => .top
  | .tvar i => .tvar (shiftIdx d c i)
  | .arr a b => .arr (shift d c a) (shift d c b)
  | .all a b => .all (shift d c a) (shift d (c + 1) b)

/-- Shifts a prefix context `Ψ` when inserting `d` new bindings immediately below `Ψ`. -/
def shiftCtx (d : Nat) : Ctx → Ctx
  | [] => []
  | b :: Ψ => shift d Ψ.length b :: shiftCtx d Ψ

/-- Shifting by `0` is the identity on indices. -/
@[simp] theorem shiftIdx_zero (c i : Nat) : shiftIdx 0 c i = i := by
  simp [shiftIdx]

/-- Shifting by `0` is the identity on types. -/
@[simp] theorem shift_zero (c : Nat) (T : FTy) : shift 0 c T = T := by
  induction T generalizing c with
  | top => rfl
  | tvar i => simp [shift]
  | arr a b iha ihb => simp [shift, iha, ihb]
  | all a b iha ihb => simp [shift, iha, ihb]

/-- De Bruijn shifting preserves syntactic type size. -/
@[simp] theorem tySize_shift (d c : Nat) (T : FTy) : tySize (shift d c T) = tySize T := by
  induction T generalizing c with
  | top => rfl
  | tvar _ => rfl
  | arr a b iha ihb => simp [shift, tySize, iha, ihb]
  | all a b iha ihb => simp [shift, tySize, iha, ihb]

/-- Shifting commutes with Pierce's negation macro `neg`. -/
@[simp] theorem shift_neg (d c : Nat) (S : FTy) : shift d c (neg S) = neg (shift d c S) := by
  simp [neg, shift, shiftIdx]

/-- Shifting a context prefix preserves its length. -/
@[simp] theorem shiftCtx_length (d : Nat) (Ψ : Ctx) : (shiftCtx d Ψ).length = Ψ.length := by
  induction Ψ with
  | nil => rfl
  | cons _ _ ih => simp [shiftCtx, ih]

/-- `shiftIdx d c` is injective for every `d` and `c`. -/
theorem shiftIdx_injective (d c : Nat) {i j : Nat} (h : shiftIdx d c i = shiftIdx d c j) :
    i = j := by
  unfold shiftIdx at h
  split at h <;> split at h <;> omega

/-- `shift d c T = .top` if and only if `T = .top`. -/
@[simp] theorem shift_eq_top_iff (d c : Nat) (T : FTy) : shift d c T = .top ↔ T = .top := by
  cases T <;> simp [shift]

/-- `shift d c T = .tvar (shiftIdx d c i)` if and only if `T = .tvar i`. -/
@[simp] theorem shift_eq_tvar_shiftIdx_iff (d c i : Nat) (T : FTy) :
    shift d c T = .tvar (shiftIdx d c i) ↔ T = .tvar i := by
  cases T with
  | tvar j =>
    simp only [shift, FTy.tvar.injEq]
    exact ⟨shiftIdx_injective d c, fun h => h ▸ rfl⟩
  | _ => simp [shift]

/-- Commutation of shifts: when `c₁ ≤ c₂`, shifting by `d₂` at `c₂` then by `d₁` at `c₁`
equals shifting by `d₁` at `c₁` then by `d₂` at `c₂ + d₁`. -/
theorem shift_comm {d₁ c₁ d₂ c₂ : Nat} (hle : c₁ ≤ c₂) (T : FTy) :
    shift d₁ c₁ (shift d₂ c₂ T) = shift d₂ (c₂ + d₁) (shift d₁ c₁ T) := by
  induction T generalizing c₁ c₂ with
  | top => rfl
  | tvar i =>
    simp only [shift, FTy.tvar.injEq, shiftIdx]
    by_cases h1 : i < c₁
    · have h2 : i < c₂ := Nat.lt_of_lt_of_le h1 hle
      have h3 : i < c₂ + d₁ := Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)
      simp [h1, h2, h3]
    · by_cases h2 : i < c₂
      · have h3 : i + d₁ < c₂ + d₁ := Nat.add_lt_add_right h2 d₁
        simp [h1, h2, h3]
      · have h3 : ¬(i + d₂ < c₁) := by omega
        have h4 : ¬(i + d₁ < c₂ + d₁) := by omega
        simp [h1, h2, h3, h4]
        omega
  | arr a b iha ihb => simp [shift, iha hle, ihb hle]
  | all a b iha ihb =>
    have hle' : c₁ + 1 ≤ c₂ + 1 := Nat.succ_le_succ hle
    have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
    simp [shift, iha hle, ihb hle', heq]

/-- Merging nested shifts: when `c₁ ≤ c₂ ≤ c₁ + d₁`, shifting by `d₁` at `c₁` and then
by `d₂` at `c₂` merges into a single shift by `d₁ + d₂` at `c₁`. -/
theorem shift_merge {d₁ c₁ d₂ c₂ : Nat} (hle₁ : c₁ ≤ c₂) (hle₂ : c₂ ≤ c₁ + d₁) (T : FTy) :
    shift d₂ c₂ (shift d₁ c₁ T) = shift (d₁ + d₂) c₁ T := by
  induction T generalizing c₁ c₂ with
  | top => rfl
  | tvar i =>
    simp only [shift, FTy.tvar.injEq, shiftIdx]
    by_cases h1 : i < c₁
    · have h2 : i < c₂ := Nat.lt_of_lt_of_le h1 hle₁
      simp [h1, h2]
    · have h2 : ¬(i + d₁ < c₂) := by omega
      simp [h1, h2, Nat.add_assoc]
  | arr a b iha ihb => simp [shift, iha hle₁ hle₂, ihb hle₁ hle₂]
  | all a b iha ihb =>
    have h1' : c₁ + 1 ≤ c₂ + 1 := by omega
    have h2' : c₂ + 1 ≤ c₁ + 1 + d₁ := by omega
    simp [shift, iha hle₁ hle₂, ihb h1' h2']

/-- Specialized shift merge at cutoff `0`. -/
@[simp] theorem shift_shift_zero (d₂ d₁ : Nat) (T : FTy) :
    shift d₂ 0 (shift d₁ 0 T) = shift (d₁ + d₂) 0 T :=
  shift_merge (Nat.zero_le 0) (by omega) T

/-- Predicate asserting that every free de Bruijn variable in `T` is strictly below `k`. -/
def ClosedAt (k : Nat) : FTy → Prop
  | .top => True
  | .tvar i => i < k
  | .arr a b => ClosedAt k a ∧ ClosedAt k b
  | .all a b => ClosedAt k a ∧ ClosedAt (k + 1) b

/-- A closed `F_<:` type has no free type variables (`ClosedAt 0`). -/
abbrev Closed (T : FTy) : Prop := ClosedAt 0 T

/-- Shifting above or at the closedness bound leaves a type unchanged. -/
theorem shift_of_closedAt {k d c : Nat} {T : FTy} (hc : ClosedAt k T) (hle : k ≤ c) :
    shift d c T = T := by
  induction T generalizing k c with
  | top => rfl
  | tvar i =>
    simp only [ClosedAt] at hc
    have hlt : i < c := Nat.lt_of_lt_of_le hc hle
    simp [shift, shiftIdx, hlt]
  | arr a b iha ihb =>
    simp only [ClosedAt] at hc
    simp [shift, iha hc.1 hle, ihb hc.2 hle]
  | all a b iha ihb =>
    simp only [ClosedAt] at hc
    simp [shift, iha hc.1 hle, ihb hc.2 (Nat.succ_le_succ hle)]

/-- Closed types are invariant under all shifts. -/
theorem shift_of_closed {d c : Nat} {T : FTy} (hc : Closed T) : shift d c T = T :=
  shift_of_closedAt hc (Nat.zero_le c)

/-- Monotonicity of `ClosedAt` in the scope bound. -/
theorem closedAt_mono {k₁ k₂ : Nat} {T : FTy} (hc : ClosedAt k₁ T) (hle : k₁ ≤ k₂) :
    ClosedAt k₂ T := by
  induction T generalizing k₁ k₂ with
  | top => trivial
  | tvar i => exact Nat.lt_of_lt_of_le hc hle
  | arr a b iha ihb => exact ⟨iha hc.1 hle, ihb hc.2 hle⟩
  | all a b iha ihb => exact ⟨iha hc.1 hle, ihb hc.2 (Nat.succ_le_succ hle)⟩

/-- Shifting a `ClosedAt k` type by `d` at cutoff `c` yields a `ClosedAt (k + d)` type. -/
theorem closedAt_shift {k d c : Nat} {T : FTy} (hc : ClosedAt k T) :
    ClosedAt (k + d) (shift d c T) := by
  induction T generalizing k c with
  | top => trivial
  | tvar i =>
    simp only [ClosedAt, shift, shiftIdx] at hc ⊢
    split <;> omega
  | arr a b iha ihb => exact ⟨iha hc.1, ihb hc.2⟩
  | all a b iha ihb =>
    have h1 := ihb (k := k + 1) (c := c + 1) hc.2
    have heq : k + 1 + d = k + d + 1 := by omega
    rw [heq] at h1
    exact ⟨iha hc.1, h1⟩

/-- Context upper-bound lookup for variable `i` in context `Γ`, shifted into `Γ`'s scope. -/
def ctxLookup (Γ : Ctx) (i : Nat) : Option FTy :=
  (Γ[i]?).map (shift (i + 1) 0)

/-- Looking up variable `0` in `B :: Γ` yields `shift 1 0 B`. -/
@[simp] theorem ctxLookup_zero (B : FTy) (Γ : Ctx) :
    ctxLookup (B :: Γ) 0 = some (shift 1 0 B) := rfl

/-- Looking up variable `i + 1` in `B :: Γ` shifts the lookup in `Γ` by `1`. -/
theorem ctxLookup_succ (B : FTy) (Γ : Ctx) (i : Nat) :
    ctxLookup (B :: Γ) (i + 1) = (ctxLookup Γ i).map (shift 1 0) := by
  unfold ctxLookup
  simp only [List.getElem?_cons_succ, Option.map_map]
  cases h : Γ[i]? with
  | none => rfl
  | some U =>
    simp only [Option.map_some, Function.comp_apply, shift_shift_zero]

/-- Helper giving the `i`-th element of `shiftCtx d Ψ`. -/
theorem getElem?_shiftCtx (d : Nat) (Ψ : Ctx) (i : Nat) (hi : i < Ψ.length) :
    (shiftCtx d Ψ)[i]? = (Ψ[i]?).map (shift d (Ψ.length - 1 - i)) := by
  induction Ψ generalizing i with
  | nil => cases hi
  | cons b Ψ ih =>
    cases i with
    | zero =>
      simp [shiftCtx]
    | succ i =>
      have hi' : i < Ψ.length := Nat.lt_of_succ_lt_succ hi
      simp only [shiftCtx, List.getElem?_cons_succ, List.length_cons]
      rw [ih i hi']
      have heq : Ψ.length + 1 - 1 - (i + 1) = Ψ.length - 1 - i := by omega
      rw [heq]

/-- Weakening lemma for context lookup under `shiftCtx`. -/
theorem ctxLookup_shiftCtx_append (Ψ Δ Γ : Ctx) (i : Nat) {U : FTy}
    (h : ctxLookup (Ψ ++ Γ) i = some U) :
    ctxLookup (shiftCtx Δ.length Ψ ++ Δ ++ Γ) (shiftIdx Δ.length Ψ.length i) =
      some (shift Δ.length Ψ.length U) := by
  unfold ctxLookup at h ⊢
  cases hget : (Ψ ++ Γ)[i]? with
  | none => rw [hget] at h; cases h
  | some B =>
    rw [hget] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    by_cases hi : i < Ψ.length
    · have hidx : shiftIdx Δ.length Ψ.length i = i := by simp [shiftIdx, hi]
      rw [hidx]
      rw [List.getElem?_append_left hi] at hget
      have hlen : i < (shiftCtx Δ.length Ψ).length := by rw [shiftCtx_length]; exact hi
      rw [List.append_assoc, List.getElem?_append_left hlen, getElem?_shiftCtx Δ.length Ψ i hi, hget]
      simp only [Option.map_some, Option.some.injEq]
      have hcomm := shift_comm (d₁ := i + 1) (c₁ := 0) (d₂ := Δ.length)
        (c₂ := Ψ.length - 1 - i) (Nat.zero_le _) B
      have hsum : Ψ.length - 1 - i + (i + 1) = Ψ.length := by omega
      rw [hsum] at hcomm
      exact hcomm
    · have hge : Ψ.length ≤ i := Nat.le_of_not_lt hi
      have hidx : shiftIdx Δ.length Ψ.length i = i + Δ.length := by simp [shiftIdx, hi]
      rw [hidx]
      rw [List.getElem?_append_right hge] at hget
      have hlen1 : (shiftCtx Δ.length Ψ ++ Δ).length = Ψ.length + Δ.length := by
        simp [shiftCtx_length]
      have hge' : (shiftCtx Δ.length Ψ ++ Δ).length ≤ i + Δ.length := by omega
      rw [List.getElem?_append_right hge']
      have hsub : i + Δ.length - (shiftCtx Δ.length Ψ ++ Δ).length = i - Ψ.length := by omega
      rw [hsub, hget]
      simp only [Option.map_some, Option.some.injEq]
      have hmerge := shift_merge (d₁ := i + 1) (c₁ := 0) (d₂ := Δ.length) (c₂ := Ψ.length)
        (Nat.zero_le _) (by omega) B
      have heq : i + Δ.length + 1 = i + 1 + Δ.length := by omega
      rw [heq, hmerge]

/-- Narrowing lookup comparison when `i ≠ Δ.length`: the bound is unchanged. -/
theorem ctxLookup_narrow_ne (Δ Γ : Ctx) (P Q : FTy) {i : Nat} (hne : i ≠ Δ.length) :
    ctxLookup (Δ ++ P :: Γ) i = ctxLookup (Δ ++ Q :: Γ) i := by
  unfold ctxLookup
  by_cases hlt : i < Δ.length
  · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · have hgt : Δ.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
    have hge : Δ.length ≤ i := Nat.le_of_lt hgt
    rw [List.getElem?_append_right hge, List.getElem?_append_right hge]
    cases hk : i - Δ.length with
    | zero => omega
    | succ k => simp

/-- Narrowing lookup at the exact narrowed position `i = Δ.length`. -/
theorem ctxLookup_narrow_eq (Δ Γ : Ctx) (B : FTy) :
    ctxLookup (Δ ++ B :: Γ) Δ.length = some (shift (Δ.length + 1) 0 B) := by
  unfold ctxLookup
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

/-! ## Section 2: Declarative and Algorithmic Full `F_<:` Subtyping -/

/-- Declarative Full `F_<:` subtyping judgment `Γ ⊢ S <: T`, including explicit reflexivity,
transitivity, and Curien–Ghelli's contravariant full-`∀` rule. -/
inductive DeclSub : Ctx → FTy → FTy → Prop where
  -- Every type is a subtype of `⊤`.
  | top (Γ : Ctx) (S : FTy) : DeclSub Γ S .top
  -- Reflexivity on arbitrary types.
  | refl (Γ : Ctx) (S : FTy) : DeclSub Γ S S
  -- Transitivity through an intermediate type `Q`.
  | trans {Γ : Ctx} {S Q T : FTy} : DeclSub Γ S Q → DeclSub Γ Q T → DeclSub Γ S T
  -- Promotion of a type variable to its context upper bound.
  | tvar {Γ : Ctx} {i : Nat} {U : FTy} : ctxLookup Γ i = some U → DeclSub Γ (.tvar i) U
  -- Contravariant-domain, covariant-codomain function subtyping.
  | arr {Γ : Ctx} {S₁ S₂ T₁ T₂ : FTy} :
      DeclSub Γ T₁ S₁ → DeclSub Γ S₂ T₂ → DeclSub Γ (.arr S₁ S₂) (.arr T₁ T₂)
  -- Full contravariant-bound `∀`-subtyping rule.
  | all {Γ : Ctx} {S₁ S₂ T₁ T₂ : FTy} :
      DeclSub Γ T₁ S₁ → DeclSub (T₁ :: Γ) S₂ T₂ → DeclSub Γ (.all S₁ S₂) (.all T₁ T₂)

/-- Syntax-directed algorithmic Full `F_<:` subtyping `AlgSub Γ S T`.
The guards `T ≠ .top` and `T ≠ .tvar i` on `tvar` ensure that every query `(Γ, S, T)` matches
at most one rule, making the proof-search tree completely deterministic. -/
inductive AlgSub : Ctx → FTy → FTy → Prop where
  -- Maximal supertype `⊤`.
  | top (Γ : Ctx) (S : FTy) : AlgSub Γ S .top
  -- Type-variable reflexivity.
  | refl (Γ : Ctx) (i : Nat) : AlgSub Γ (.tvar i) (.tvar i)
  -- Guarded variable promotion (`T ≠ .top`, `T ≠ .tvar i`).
  | tvar {Γ : Ctx} {i : Nat} {U T : FTy} :
      T ≠ .top → T ≠ .tvar i → ctxLookup Γ i = some U → AlgSub Γ U T → AlgSub Γ (.tvar i) T
  -- Function subtyping.
  | arr {Γ : Ctx} {S₁ S₂ T₁ T₂ : FTy} :
      AlgSub Γ T₁ S₁ → AlgSub Γ S₂ T₂ → AlgSub Γ (.arr S₁ S₂) (.arr T₁ T₂)
  -- Full contravariant-bound `∀`-subtyping.
  | all {Γ : Ctx} {S₁ S₂ T₁ T₂ : FTy} :
      AlgSub Γ T₁ S₁ → AlgSub (T₁ :: Γ) S₂ T₂ → AlgSub Γ (.all S₁ S₂) (.all T₁ T₂)

/-- Positive-size derivation-indexed algorithmic Full `F_<:` subtyping `AlgSubD d Γ S T`,
recording the exact node count `d` of the deterministic derivation tree. -/
inductive AlgSubD : Nat → Ctx → FTy → FTy → Prop where
  -- Leaf derivation for `S <: ⊤` (size `1`).
  | top (Γ : Ctx) (S : FTy) : AlgSubD 1 Γ S .top
  -- Leaf derivation for `X <: X` (size `1`).
  | refl (Γ : Ctx) (i : Nat) : AlgSubD 1 Γ (.tvar i) (.tvar i)
  -- Variable promotion increments derivation size by `1`.
  | tvar {d : Nat} {Γ : Ctx} {i : Nat} {U T : FTy} :
      T ≠ .top → T ≠ .tvar i → ctxLookup Γ i = some U →
      AlgSubD d Γ U T → AlgSubD (d + 1) Γ (.tvar i) T
  -- Function subtyping sums premise sizes plus `1`.
  | arr {d₁ d₂ : Nat} {Γ : Ctx} {S₁ S₂ T₁ T₂ : FTy} :
      AlgSubD d₁ Γ T₁ S₁ → AlgSubD d₂ Γ S₂ T₂ → AlgSubD (d₁ + d₂ + 1) Γ (.arr S₁ S₂) (.arr T₁ T₂)
  -- Full `∀`-subtyping sums premise sizes plus `1`.
  | all {d₁ d₂ : Nat} {Γ : Ctx} {S₁ S₂ T₁ T₂ : FTy} :
      AlgSubD d₁ Γ T₁ S₁ → AlgSubD d₂ (T₁ :: Γ) S₂ T₂ →
      AlgSubD (d₁ + d₂ + 1) Γ (.all S₁ S₂) (.all T₁ T₂)

/-- Every `AlgSubD` derivation has strictly positive size. -/
theorem algSubD_pos {d : Nat} {Γ : Ctx} {S T : FTy} (h : AlgSubD d Γ S T) : 0 < d := by
  cases h <;> omega

/-- `AlgSub` holds if and only if there exists a finite derivation size `d` with `AlgSubD d`. -/
theorem algSub_iff_exists_algSubD {Γ : Ctx} {S T : FTy} :
    AlgSub Γ S T ↔ ∃ d, AlgSubD d Γ S T := by
  constructor
  · intro h
    induction h with
    | top Γ S => exact ⟨1, .top Γ S⟩
    | refl Γ i => exact ⟨1, .refl Γ i⟩
    | tvar h1 h2 hlu _ ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨d + 1, .tvar h1 h2 hlu hd⟩
    | arr _ _ ih₁ ih₂ =>
      obtain ⟨d₁, hd₁⟩ := ih₁
      obtain ⟨d₂, hd₂⟩ := ih₂
      exact ⟨d₁ + d₂ + 1, .arr hd₁ hd₂⟩
    | all _ _ ih₁ ih₂ =>
      obtain ⟨d₁, hd₁⟩ := ih₁
      obtain ⟨d₂, hd₂⟩ := ih₂
      exact ⟨d₁ + d₂ + 1, .all hd₁ hd₂⟩
  · rintro ⟨d, h⟩
    induction h with
    | top Γ S => exact .top Γ S
    | refl Γ i => exact .refl Γ i
    | tvar h1 h2 hlu _ ih => exact .tvar h1 h2 hlu ih
    | arr _ _ ih₁ ih₂ => exact .arr ih₁ ih₂
    | all _ _ ih₁ ih₂ => exact .all ih₁ ih₂

/-! ## Section 3: Deterministic Syntax-Directed Inversion and Negation Macro Lemmas -/

/-- Outcome of the single deterministic syntax-directed algorithmic subtyping step on `(Γ, S, T)`. -/
inductive AlgStepResult : Type where
  -- Axiomatically accepted (`T = ⊤` or `S = T = tvar i`).
  | accept : AlgStepResult
  -- Immediately rejected (head mismatch or unbound type variable).
  | reject : AlgStepResult
  -- Single subgoal (variable promotion `SA-Trans-TVar`).
  | one (Γ' : Ctx) (S' T' : FTy) : AlgStepResult
  -- Two subgoals (`SA-Arrow` or `SA-All`).
  | two (Γ₁ : Ctx) (S₁ T₁ : FTy) (Γ₂ : Ctx) (S₂ T₂ : FTy) : AlgStepResult
  deriving DecidableEq, Repr

/-- Deterministic single-step proof-search dispatcher for algorithmic Full `F_<:`. -/
def algStep (Γ : Ctx) (S T : FTy) : AlgStepResult :=
  match T with
  | .top => .accept
  | .tvar j =>
    match S with
    | .tvar i =>
      if i = j then .accept
      else
        match ctxLookup Γ i with
        | some U => .one Γ U (.tvar j)
        | none => .reject
    | _ => .reject
  | .arr T₁ T₂ =>
    match S with
    | .tvar i =>
      match ctxLookup Γ i with
      | some U => .one Γ U (.arr T₁ T₂)
      | none => .reject
    | .arr S₁ S₂ => .two Γ T₁ S₁ Γ S₂ T₂
    | _ => .reject
  | .all T₁ T₂ =>
    match S with
    | .tvar i =>
      match ctxLookup Γ i with
      | some U => .one Γ U (.all T₁ T₂)
      | none => .reject
    | .all S₁ S₂ => .two Γ T₁ S₁ (T₁ :: Γ) S₂ T₂
    | _ => .reject

/-- Syntax-directed characterization of `AlgSub`: `AlgSub Γ S T` holds if and only if the unique
subgoals produced by `algStep Γ S T` are derivable. -/
theorem algSub_iff_algStep (Γ : Ctx) (S T : FTy) :
    AlgSub Γ S T ↔
      match algStep Γ S T with
      | .accept => True
      | .reject => False
      | .one Γ' S' T' => AlgSub Γ' S' T'
      | .two Γ₁ S₁ T₁ Γ₂ S₂ T₂ => AlgSub Γ₁ S₁ T₁ ∧ AlgSub Γ₂ S₂ T₂ := by
  cases T with
  | top =>
    simp only [algStep, iff_true]
    exact .top Γ S
  | tvar j =>
    cases S with
    | tvar i =>
      by_cases hij : i = j
      · subst hij
        simp only [algStep, ↓reduceIte, iff_true]
        exact .refl Γ i
      · simp only [algStep, hij, ↓reduceIte]
        cases hlu : ctxLookup Γ i with
        | none =>
          simp only [iff_false]
          intro h
          cases h with
          | refl => exact hij rfl
          | tvar _ _ hlu' _ => rw [hlu] at hlu'; cases hlu'
        | some U =>
          constructor
          · intro h
            cases h with
            | refl => exact False.elim (hij rfl)
            | tvar _ _ hlu' hU =>
              rw [hlu] at hlu'
              cases hlu'
              exact hU
          · intro hU
            exact .tvar (by intro h; cases h) (fun h => hij (FTy.tvar.inj h).symm) hlu hU
    | top =>
      simp only [algStep, iff_false]
      intro h; cases h
    | arr _ _ =>
      simp only [algStep, iff_false]
      intro h; cases h
    | all _ _ =>
      simp only [algStep, iff_false]
      intro h; cases h
  | arr T₁ T₂ =>
    cases S with
    | tvar i =>
      simp only [algStep]
      cases hlu : ctxLookup Γ i with
      | none =>
        simp only [iff_false]
        intro h
        cases h with
        | tvar _ _ hlu' _ => rw [hlu] at hlu'; cases hlu'
      | some U =>
        constructor
        · intro h
          cases h with
          | tvar _ _ hlu' hU =>
            rw [hlu] at hlu'; cases hlu'; exact hU
        · intro hU
          exact .tvar (by intro h; cases h) (by intro h; cases h) hlu hU
    | arr S₁ S₂ =>
      simp only [algStep]
      constructor
      · intro h; cases h with | arr h1 h2 => exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact .arr h1 h2
    | top =>
      simp only [algStep, iff_false]
      intro h; cases h
    | all _ _ =>
      simp only [algStep, iff_false]
      intro h; cases h
  | all T₁ T₂ =>
    cases S with
    | tvar i =>
      simp only [algStep]
      cases hlu : ctxLookup Γ i with
      | none =>
        simp only [iff_false]
        intro h
        cases h with
        | tvar _ _ hlu' _ => rw [hlu] at hlu'; cases hlu'
      | some U =>
        constructor
        · intro h
          cases h with
          | tvar _ _ hlu' hU =>
            rw [hlu] at hlu'; cases hlu'; exact hU
        · intro hU
          exact .tvar (by intro h; cases h) (by intro h; cases h) hlu hU
    | all S₁ S₂ =>
      simp only [algStep]
      constructor
      · intro h; cases h with | all h1 h2 => exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact .all h1 h2
    | top =>
      simp only [algStep, iff_false]
      intro h; cases h
    | arr _ _ =>
      simp only [algStep, iff_false]
      intro h; cases h

/-- Inversion of `AlgSub Γ .top T`: only `T = .top` is a supertype of `⊤`. -/
theorem algSub_top_lhs_iff (Γ : Ctx) (T : FTy) : AlgSub Γ .top T ↔ T = .top := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .top Γ .top

/-- Inversion of `AlgSub Γ (.arr S₁ S₂) (.arr T₁ T₂)`. -/
theorem algSub_arr_iff (Γ : Ctx) (S₁ S₂ T₁ T₂ : FTy) :
    AlgSub Γ (.arr S₁ S₂) (.arr T₁ T₂) ↔ AlgSub Γ T₁ S₁ ∧ AlgSub Γ S₂ T₂ := by
  simpa [algStep] using algSub_iff_algStep Γ (.arr S₁ S₂) (.arr T₁ T₂)

/-- Inversion of `AlgSub Γ (.all S₁ S₂) (.all T₁ T₂)`. -/
theorem algSub_all_iff (Γ : Ctx) (S₁ S₂ T₁ T₂ : FTy) :
    AlgSub Γ (.all S₁ S₂) (.all T₁ T₂) ↔ AlgSub Γ T₁ S₁ ∧ AlgSub (T₁ :: Γ) S₂ T₂ := by
  simpa [algStep] using algSub_iff_algStep Γ (.all S₁ S₂) (.all T₁ T₂)

/-- Guarded variable promotion equivalence for `AlgSub`. -/
theorem algSub_tvar_iff {Γ : Ctx} {i : Nat} {U T : FTy}
    (hneTop : T ≠ .top) (hneVar : T ≠ .tvar i) (hlu : ctxLookup Γ i = some U) :
    AlgSub Γ (.tvar i) T ↔ AlgSub Γ U T := by
  constructor
  · intro h
    cases h with
    | top => exact False.elim (hneTop rfl)
    | refl => exact False.elim (hneVar rfl)
    | tvar _ _ hlu' hU =>
      rw [hlu] at hlu'; cases hlu'; exact hU
  · intro hU
    exact .tvar hneTop hneVar hlu hU

/-- Pierce's negation polarity-flip law: `Γ ⊢ ¬S <: ¬T ↔ Γ ⊢ T <: S`. -/
theorem algSub_neg_iff (Γ : Ctx) (S T : FTy) :
    AlgSub Γ (neg S) (neg T) ↔ AlgSub Γ T S := by
  unfold neg
  rw [algSub_all_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, .refl (T :: Γ) 0⟩⟩

/-- Comparing `¬S` against an arbitrary universal type `∀ X <: T. B`. -/
theorem algSub_neg_all_iff (Γ : Ctx) (S T B : FTy) :
    AlgSub Γ (neg S) (.all T B) ↔ AlgSub Γ T S ∧ AlgSub (T :: Γ) (.tvar 0) B := by
  unfold neg
  exact algSub_all_iff Γ S (.tvar 0) T B

/-- Comparing `¬⊤` against `∀ X <: T. B` reduces solely to `Γ, X <: T ⊢ X <: B`. -/
theorem algSub_neg_top_all_iff (Γ : Ctx) (T B : FTy) :
    AlgSub Γ (neg .top) (.all T B) ↔ AlgSub (T :: Γ) (.tvar 0) B := by
  rw [algSub_neg_all_iff]
  exact ⟨fun h => h.2, fun h => ⟨.top Γ T, h⟩⟩

/-- Size-strict inversion of `AlgSubD` on guarded variable promotion. -/
theorem algSubD_tvar_inv {d : Nat} {Γ : Ctx} {i : Nat} {U T : FTy}
    (hneTop : T ≠ .top) (hneVar : T ≠ .tvar i) (hlu : ctxLookup Γ i = some U)
    (h : AlgSubD d Γ (.tvar i) T) : ∃ d', d' < d ∧ AlgSubD d' Γ U T := by
  cases h with
  | top => exact False.elim (hneTop rfl)
  | refl => exact False.elim (hneVar rfl)
  | tvar _ _ hlu' hU =>
    rw [hlu] at hlu'; cases hlu'
    exact ⟨_, Nat.lt_succ_self _, hU⟩

/-- Size-strict inversion of `AlgSubD` on function types. -/
theorem algSubD_arr_inv {d : Nat} {Γ : Ctx} {S₁ S₂ T₁ T₂ : FTy}
    (h : AlgSubD d Γ (.arr S₁ S₂) (.arr T₁ T₂)) :
    ∃ d₁ d₂, d₁ < d ∧ d₂ < d ∧ AlgSubD d₁ Γ T₁ S₁ ∧ AlgSubD d₂ Γ S₂ T₂ := by
  cases h with
  | arr h1 h2 =>
    exact ⟨_, _, by omega, by omega, h1, h2⟩

/-- Size-strict inversion of `AlgSubD` on universal types. -/
theorem algSubD_all_inv {d : Nat} {Γ : Ctx} {S₁ S₂ T₁ T₂ : FTy}
    (h : AlgSubD d Γ (.all S₁ S₂) (.all T₁ T₂)) :
    ∃ d₁ d₂, d₁ < d ∧ d₂ < d ∧ AlgSubD d₁ Γ T₁ S₁ ∧ AlgSubD d₂ (T₁ :: Γ) S₂ T₂ := by
  cases h with
  | all h1 h2 =>
    exact ⟨_, _, by omega, by omega, h1, h2⟩

/-- Size-strict inversion of `AlgSubD` on `¬S <: ¬T`. -/
theorem algSubD_neg_inv {d : Nat} {Γ : Ctx} {S T : FTy}
    (h : AlgSubD d Γ (neg S) (neg T)) : ∃ d', d' < d ∧ AlgSubD d' Γ T S := by
  obtain ⟨d₁, _, hlt, _, h1, _⟩ := algSubD_all_inv h
  exact ⟨d₁, hlt, h1⟩

/-! ## Section 4: Reflexivity, Weakening, Transitivity Elimination, Narrowing, and Equivalence -/

/-- Algorithmic Full `F_<:` subtyping is reflexive on all types. -/
theorem algSub_refl (Γ : Ctx) (S : FTy) : AlgSub Γ S S := by
  induction S generalizing Γ with
  | top => exact .top Γ .top
  | tvar i => exact .refl Γ i
  | arr a b iha ihb => exact .arr (iha Γ) (ihb Γ)
  | all a b iha ihb => exact .all (iha Γ) (ihb (a :: Γ))

/-- Inserting a fresh context slice `Δ` below a prefix `Ψ` preserves `AlgSub` under `shiftCtx`. -/
theorem algSub_weaken_shiftCtx {Ψ Δ Γ : Ctx} {S T : FTy}
    (h : AlgSub (Ψ ++ Γ) S T) :
    AlgSub (shiftCtx Δ.length Ψ ++ Δ ++ Γ)
      (shift Δ.length Ψ.length S) (shift Δ.length Ψ.length T) := by
  generalize hctx : Ψ ++ Γ = G at h
  induction h generalizing Ψ with
  | top _ S =>
    simp only [shift]
    exact .top _ _
  | refl _ i =>
    simp only [shift]
    exact .refl _ _
  | tvar hneTop hneVar hlu _ ih =>
    subst hctx
    have hlu' := ctxLookup_shiftCtx_append Ψ Δ Γ _ hlu
    have hneTop' : shift Δ.length Ψ.length _ ≠ .top := fun heq =>
      hneTop ((shift_eq_top_iff _ _ _).mp heq)
    have hneVar' : shift Δ.length Ψ.length _ ≠ .tvar (shiftIdx Δ.length Ψ.length _) := fun heq =>
      hneVar ((shift_eq_tvar_shiftIdx_iff _ _ _ _).mp heq)
    exact .tvar hneTop' hneVar' hlu' (ih rfl)
  | arr _ _ ih₁ ih₂ =>
    subst hctx
    exact .arr (ih₁ rfl) (ih₂ rfl)
  | @all G S₁ S₂ T₁ T₂ _ _ ih₁ ih₂ =>
    subst hctx
    have h1 := ih₁ rfl
    have h2 := ih₂ (Ψ := T₁ :: Ψ) rfl
    simp only [shiftCtx, List.cons_append, List.length_cons] at h2
    exact .all h1 h2

/-- Prepending a context slice `Δ` preserves `AlgSub` under `shift Δ.length 0`. -/
theorem algSub_weaken_append {Δ Γ : Ctx} {S T : FTy} (h : AlgSub Γ S T) :
    AlgSub (Δ ++ Γ) (shift Δ.length 0 S) (shift Δ.length 0 T) := by
  simpa [shiftCtx] using algSub_weaken_shiftCtx (Ψ := []) (Δ := Δ) (Γ := Γ) h

/-- Simultaneous induction invariant for POPLmark 1A transitivity elimination and narrowing
at syntactic size `n`. -/
private def TransAndNarrow (n : Nat) : Prop :=
  (∀ Q, tySize Q = n → ∀ Γ S T, AlgSub Γ S Q → AlgSub Γ Q T → AlgSub Γ S T) ∧
  (∀ Q, tySize Q = n → ∀ Δ Γ P S T, AlgSub Γ P Q →
    AlgSub (Δ ++ Q :: Γ) S T → AlgSub (Δ ++ P :: Γ) S T)

/-- Transitivity at size `n`, assuming `TransAndNarrow` for all strictly smaller sizes `< n`. -/
private theorem trans_step {n : Nat} (ih : ∀ m < n, TransAndNarrow m)
    {Q : FTy} (hQ : tySize Q = n) {Γ : Ctx} {S T : FTy}
    (h1 : AlgSub Γ S Q) (h2 : AlgSub Γ Q T) : AlgSub Γ S T := by
  induction h1 generalizing T with
  | top Γ S =>
    cases h2 with
    | top => exact .top Γ S
  | refl Γ i => exact h2
  | @tvar Γ i U Q' _ _ hlu _ ihU =>
    cases T with
    | top => exact .top Γ (.tvar i)
    | tvar j =>
      by_cases hij : i = j
      · subst hij; exact .refl Γ i
      · exact .tvar (by intro h; cases h) (fun h => hij (FTy.tvar.inj h).symm) hlu (ihU hQ h2)
    | arr T₁ T₂ =>
      exact .tvar (by intro h; cases h) (by intro h; cases h) hlu (ihU hQ h2)
    | all T₁ T₂ =>
      exact .tvar (by intro h; cases h) (by intro h; cases h) hlu (ihU hQ h2)
  | @arr Γ S₁ S₂ Q₁ Q₂ h1a h1b _ _ =>
    cases h2 with
    | top => exact .top Γ (.arr S₁ S₂)
    | arr h2a h2b =>
      have hlt₁ : tySize Q₁ < n := by simp [tySize] at hQ; omega
      have hlt₂ : tySize Q₂ < n := by simp [tySize] at hQ; omega
      exact .arr ((ih _ hlt₁).1 Q₁ rfl Γ _ _ h2a h1a)
                 ((ih _ hlt₂).1 Q₂ rfl Γ _ _ h1b h2b)
  | @all Γ S₁ S₂ Q₁ Q₂ h1a h1b _ _ =>
    cases h2 with
    | top => exact .top Γ (.all S₁ S₂)
    | @all _ _ _ T₁ T₂ h2a h2b =>
      have hlt₁ : tySize Q₁ < n := by simp [tySize] at hQ; omega
      have hlt₂ : tySize Q₂ < n := by simp [tySize] at hQ; omega
      have hdom : AlgSub Γ T₁ S₁ := (ih _ hlt₁).1 Q₁ rfl Γ T₁ S₁ h2a h1a
      have hnar : AlgSub (T₁ :: Γ) S₂ Q₂ :=
        (ih _ hlt₁).2 Q₁ rfl [] Γ T₁ S₂ Q₂ h2a h1b
      have hcod : AlgSub (T₁ :: Γ) S₂ T₂ :=
        (ih _ hlt₂).1 Q₂ rfl (T₁ :: Γ) S₂ T₂ hnar h2b
      exact .all hdom hcod

/-- Narrowing at size `n`, assuming transitivity at size `n`. -/
private theorem narrow_step {n : Nat}
    (htrans : ∀ Q, tySize Q = n → ∀ Γ S T, AlgSub Γ S Q → AlgSub Γ Q T → AlgSub Γ S T)
    {Q : FTy} (hQ : tySize Q = n) {Δ Γ : Ctx} {P S T : FTy}
    (hPQ : AlgSub Γ P Q) (h : AlgSub (Δ ++ Q :: Γ) S T) : AlgSub (Δ ++ P :: Γ) S T := by
  generalize hctx : Δ ++ Q :: Γ = G at h
  induction h generalizing Δ with
  | top _ S => exact .top _ S
  | refl _ i => exact .refl _ i
  | @tvar G i U T hneTop hneVar hlu hU ih =>
    subst hctx
    have hU' : AlgSub (Δ ++ P :: Γ) U T := ih rfl
    by_cases hi : i = Δ.length
    · subst hi
      rw [ctxLookup_narrow_eq] at hlu
      cases hlu
      have hluP : ctxLookup (Δ ++ P :: Γ) Δ.length = some (shift (Δ.length + 1) 0 P) :=
        ctxLookup_narrow_eq Δ Γ P
      have hPQw : AlgSub (Δ ++ P :: Γ) (shift (Δ.length + 1) 0 P) (shift (Δ.length + 1) 0 Q) := by
        have hw := algSub_weaken_append (Δ := Δ ++ [P]) (Γ := Γ) hPQ
        simpa [List.append_assoc] using hw
      have hsz : tySize (shift (Δ.length + 1) 0 Q) = n := by rw [tySize_shift]; exact hQ
      have hP' : AlgSub (Δ ++ P :: Γ) (shift (Δ.length + 1) 0 P) T :=
        htrans _ hsz _ _ _ hPQw hU'
      exact .tvar hneTop hneVar hluP hP'
    · have hluP : ctxLookup (Δ ++ P :: Γ) i = some U := by
        rw [ctxLookup_narrow_ne Δ Γ P Q hi]; exact hlu
      exact .tvar hneTop hneVar hluP hU'
  | arr _ _ ih₁ ih₂ =>
    subst hctx
    exact .arr (ih₁ rfl) (ih₂ rfl)
  | @all G S₁ S₂ T₁ T₂ _ _ ih₁ ih₂ =>
    subst hctx
    have h1 := ih₁ rfl
    have h2 := ih₂ (Δ := T₁ :: Δ) rfl
    exact .all h1 h2

/-- Master strong induction establishing transitivity and narrowing for all type sizes. -/
private theorem trans_and_narrow_all (n : Nat) : TransAndNarrow n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have ht : ∀ Q, tySize Q = n → ∀ Γ S T, AlgSub Γ S Q → AlgSub Γ Q T → AlgSub Γ S T :=
      fun _ hQ _ _ _ h1 h2 => trans_step ih hQ h1 h2
    exact ⟨ht, fun _ hQ _ _ _ _ _ hPQ h => narrow_step ht hQ hPQ h⟩

/-- **Transitivity Elimination for Full `F_<:`** (Curien & Ghelli 1992; Pierce 1994):
algorithmic Full `F_<:` subtyping is closed under transitivity. -/
theorem algSub_trans {Γ : Ctx} {S Q T : FTy}
    (h1 : AlgSub Γ S Q) (h2 : AlgSub Γ Q T) : AlgSub Γ S T :=
  (trans_and_narrow_all (tySize Q)).1 Q rfl Γ S T h1 h2

/-- **Narrowing for Full `F_<:`**: tightening a context upper bound from `Q` to a subtype `P`
preserves all algorithmic Full `F_<:` subtyping derivations. -/
theorem algSub_narrow {Δ Γ : Ctx} {P Q S T : FTy}
    (hPQ : AlgSub Γ P Q) (h : AlgSub (Δ ++ Q :: Γ) S T) : AlgSub (Δ ++ P :: Γ) S T :=
  (trans_and_narrow_all (tySize Q)).2 Q rfl Δ Γ P S T hPQ h

/-- Every algorithmic Full `F_<:` derivation is a valid declarative derivation. -/
theorem algSub_to_declSub {Γ : Ctx} {S T : FTy} (h : AlgSub Γ S T) : DeclSub Γ S T := by
  induction h with
  | top Γ S => exact .top Γ S
  | refl Γ i => exact .refl Γ (.tvar i)
  | tvar _ _ hlu _ ih => exact .trans (.tvar hlu) ih
  | arr _ _ ih₁ ih₂ => exact .arr ih₁ ih₂
  | all _ _ ih₁ ih₂ => exact .all ih₁ ih₂

/-- Every declarative Full `F_<:` derivation admits a syntax-directed algorithmic derivation. -/
theorem declSub_to_algSub {Γ : Ctx} {S T : FTy} (h : DeclSub Γ S T) : AlgSub Γ S T := by
  induction h with
  | top Γ S => exact .top Γ S
  | refl Γ S => exact algSub_refl Γ S
  | trans _ _ ih₁ ih₂ => exact algSub_trans ih₁ ih₂
  | @tvar Γ i U hlu =>
    cases U with
    | top => exact .top Γ (.tvar i)
    | tvar j =>
      by_cases hij : i = j
      · subst hij; exact .refl Γ i
      · exact .tvar (by intro h; cases h) (fun h => hij (FTy.tvar.inj h).symm) hlu (.refl Γ j)
    | arr a b => exact .tvar (by intro h; cases h) (by intro h; cases h) hlu (algSub_refl Γ (.arr a b))
    | all a b => exact .tvar (by intro h; cases h) (by intro h; cases h) hlu (algSub_refl Γ (.all a b))
  | arr _ _ ih₁ ih₂ => exact .arr ih₁ ih₂
  | all _ _ ih₁ ih₂ => exact .all ih₁ ih₂

/-- **Exact Equivalence Between Declarative and Algorithmic Full `F_<:` Subtyping**:
`DeclSub Γ S T ↔ AlgSub Γ S T`. -/
theorem declSub_iff_algSub (Γ : Ctx) (S T : FTy) : DeclSub Γ S T ↔ AlgSub Γ S T :=
  ⟨declSub_to_algSub, algSub_to_declSub⟩

/-! ## Section 5: Kernel `F_<:` Subtyping and Computable Decider -/

/-- Declarative Kernel `F_<:` subtyping (`KernelDeclSub`), restricting the `∀`-rule to identical
upper bounds `S₁ = T₁` (Cardelli–Wegner 1985; Pierce 1994 §2). -/
inductive KernelDeclSub : Ctx → FTy → FTy → Prop where
  -- Maximal supertype `⊤`.
  | top (Γ : Ctx) (S : FTy) : KernelDeclSub Γ S .top
  -- Reflexivity on arbitrary types.
  | refl (Γ : Ctx) (S : FTy) : KernelDeclSub Γ S S
  -- Transitivity.
  | trans {Γ : Ctx} {S Q T : FTy} :
      KernelDeclSub Γ S Q → KernelDeclSub Γ Q T → KernelDeclSub Γ S T
  -- Promotion of a type variable to its context upper bound.
  | tvar {Γ : Ctx} {i : Nat} {U : FTy} :
      ctxLookup Γ i = some U → KernelDeclSub Γ (.tvar i) U
  -- Function subtyping.
  | arr {Γ : Ctx} {S₁ S₂ T₁ T₂ : FTy} :
      KernelDeclSub Γ T₁ S₁ → KernelDeclSub Γ S₂ T₂ →
      KernelDeclSub Γ (.arr S₁ S₂) (.arr T₁ T₂)
  -- Kernel `∀`-subtyping: upper bounds must be syntactically identical (`U`).
  | all {Γ : Ctx} {U S₂ T₂ : FTy} :
      KernelDeclSub (U :: Γ) S₂ T₂ → KernelDeclSub Γ (.all U S₂) (.all U T₂)

/-- Syntax-directed algorithmic Kernel `F_<:` subtyping (`KernelAlgSub`). -/
inductive KernelAlgSub : Ctx → FTy → FTy → Prop where
  -- Maximal supertype `⊤`.
  | top (Γ : Ctx) (S : FTy) : KernelAlgSub Γ S .top
  -- Type-variable reflexivity.
  | refl (Γ : Ctx) (i : Nat) : KernelAlgSub Γ (.tvar i) (.tvar i)
  -- Guarded variable promotion (`T ≠ .top`, `T ≠ .tvar i`).
  | tvar {Γ : Ctx} {i : Nat} {U T : FTy} :
      T ≠ .top → T ≠ .tvar i → ctxLookup Γ i = some U →
      KernelAlgSub Γ U T → KernelAlgSub Γ (.tvar i) T
  -- Function subtyping.
  | arr {Γ : Ctx} {S₁ S₂ T₁ T₂ : FTy} :
      KernelAlgSub Γ T₁ S₁ → KernelAlgSub Γ S₂ T₂ →
      KernelAlgSub Γ (.arr S₁ S₂) (.arr T₁ T₂)
  -- Equal-bounds Kernel `∀`-subtyping.
  | all {Γ : Ctx} {U S₂ T₂ : FTy} :
      KernelAlgSub (U :: Γ) S₂ T₂ → KernelAlgSub Γ (.all U S₂) (.all U T₂)

/-- Algorithmic Kernel `F_<:` subtyping is reflexive. -/
theorem kernelAlgSub_refl (Γ : Ctx) (S : FTy) : KernelAlgSub Γ S S := by
  induction S generalizing Γ with
  | top => exact .top Γ .top
  | tvar i => exact .refl Γ i
  | arr a b iha ihb => exact .arr (iha Γ) (ihb Γ)
  | all a b _ ihb => exact .all (ihb (a :: Γ))

/-- Transitivity elimination for algorithmic Kernel `F_<:` (no narrowing required because
universal bounds are identical). -/
theorem kernelAlgSub_trans {Γ : Ctx} {S Q T : FTy}
    (h1 : KernelAlgSub Γ S Q) (h2 : KernelAlgSub Γ Q T) : KernelAlgSub Γ S T := by
  suffices ∀ n Q, tySize Q = n → ∀ Γ S T,
      KernelAlgSub Γ S Q → KernelAlgSub Γ Q T → KernelAlgSub Γ S T by
    exact this (tySize Q) Q rfl Γ S T h1 h2
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Q hQ Γ S T h1 h2
    induction h1 generalizing T with
    | top Γ S =>
      cases h2 with
      | top => exact .top Γ S
    | refl Γ i => exact h2
    | @tvar Γ i U Q' _ _ hlu _ ihU =>
      cases T with
      | top => exact .top Γ (.tvar i)
      | tvar j =>
        by_cases hij : i = j
        · subst hij; exact .refl Γ i
        · exact .tvar (by intro h; cases h) (fun h => hij (FTy.tvar.inj h).symm) hlu (ihU hQ (.tvar j) h2)
      | arr T₁ T₂ => exact .tvar (by intro h; cases h) (by intro h; cases h) hlu (ihU hQ (.arr T₁ T₂) h2)
      | all T₁ T₂ => exact .tvar (by intro h; cases h) (by intro h; cases h) hlu (ihU hQ (.all T₁ T₂) h2)
    | @arr Γ S₁ S₂ Q₁ Q₂ h1a h1b _ _ =>
      cases h2 with
      | top => exact .top Γ (.arr S₁ S₂)
      | arr h2a h2b =>
        have hlt₁ : tySize Q₁ < n := by simp [tySize] at hQ; omega
        have hlt₂ : tySize Q₂ < n := by simp [tySize] at hQ; omega
        exact .arr (ih _ hlt₁ Q₁ rfl Γ _ _ h2a h1a) (ih _ hlt₂ Q₂ rfl Γ _ _ h1b h2b)
    | @all Γ U S₂ Q₂ h1b _ =>
      cases h2 with
      | top => exact .top Γ (.all U S₂)
      | all h2b =>
        have hlt₂ : tySize Q₂ < n := by simp [tySize] at hQ; omega
        exact .all (ih _ hlt₂ Q₂ rfl (U :: Γ) _ _ h1b h2b)

/-- Exact equivalence between declarative and algorithmic Kernel `F_<:` subtyping. -/
theorem kernelDeclSub_iff_kernelAlgSub (Γ : Ctx) (S T : FTy) :
    KernelDeclSub Γ S T ↔ KernelAlgSub Γ S T := by
  constructor
  · intro h
    induction h with
    | top Γ S => exact .top Γ S
    | refl Γ S => exact kernelAlgSub_refl Γ S
    | trans _ _ ih₁ ih₂ => exact kernelAlgSub_trans ih₁ ih₂
    | @tvar Γ i U hlu =>
      cases U with
      | top => exact .top Γ (.tvar i)
      | tvar j =>
        by_cases hij : i = j
        · subst hij; exact .refl Γ i
        · exact .tvar (by intro h; cases h) (fun h => hij (FTy.tvar.inj h).symm) hlu (.refl Γ j)
      | arr a b => exact .tvar (by intro h; cases h) (by intro h; cases h) hlu (kernelAlgSub_refl Γ (.arr a b))
      | all a b => exact .tvar (by intro h; cases h) (by intro h; cases h) hlu (kernelAlgSub_refl Γ (.all a b))
    | arr _ _ ih₁ ih₂ => exact .arr ih₁ ih₂
    | all _ ih => exact .all ih
  · intro h
    induction h with
    | top Γ S => exact .top Γ S
    | refl Γ i => exact .refl Γ (.tvar i)
    | tvar _ _ hlu _ ih => exact .trans (.tvar hlu) ih
    | arr _ _ ih₁ ih₂ => exact .arr ih₁ ih₂
    | all _ ih => exact .all ih

/-- Every Kernel `F_<:` derivation is a valid Full `F_<:` derivation (`Kernel ⊆ Full`). -/
theorem kernelAlgSub_to_algSub {Γ : Ctx} {S T : FTy} (h : KernelAlgSub Γ S T) : AlgSub Γ S T := by
  induction h with
  | top Γ S => exact .top Γ S
  | refl Γ i => exact .refl Γ i
  | tvar h1 h2 hlu _ ih => exact .tvar h1 h2 hlu ih
  | arr _ _ ih₁ ih₂ => exact .arr ih₁ ih₂
  | @all Γ U _ _ _ ih => exact .all (algSub_refl Γ U) ih

/-- Declarative inclusion of Kernel `F_<:` inside Full `F_<:`. -/
theorem kernelDeclSub_to_declSub {Γ : Ctx} {S T : FTy} (h : KernelDeclSub Γ S T) :
    DeclSub Γ S T :=
  (declSub_iff_algSub Γ S T).mpr (kernelAlgSub_to_algSub ((kernelDeclSub_iff_kernelAlgSub Γ S T).mp h))

/-- Context-aware termination weight of a type `T` relative to a list `w` of variable weights.
Every Kernel `F_<:` rule strictly decreases `tyWeight (ctxWeights Γ) S + tyWeight (ctxWeights Γ) T`,
whereas Full `F_<:` breaks this invariant by binding `T₁` in place of `S₁` under `∀`. -/
def tyWeight (w : List Nat) : FTy → Nat
  | .top => 1
  | .tvar i => 1 + w.getD i 0
  | .arr a b => 1 + tyWeight w a + tyWeight w b
  | .all a b => 1 + tyWeight w a + tyWeight (tyWeight w a :: w) b

/-- Precomputes the weight of each variable bound in context `Γ`. -/
def ctxWeights : Ctx → List Nat
  | [] => []
  | b :: Γ =>
    let w := ctxWeights Γ
    tyWeight w b :: w

/-- `ctxWeights` preserves context length. -/
@[simp] theorem ctxWeights_length (Γ : Ctx) : (ctxWeights Γ).length = Γ.length := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => simp [ctxWeights, ih]

/-- Helper for `getD` across an inserted middle weight slice `w_mid`. -/
private theorem getD_append_mid (w₁ w_mid w₂ : List Nat) (i : Nat) :
    (w₁ ++ w_mid ++ w₂).getD (shiftIdx w_mid.length w₁.length i) 0 = (w₁ ++ w₂).getD i 0 := by
  unfold shiftIdx
  by_cases hi : i < w₁.length
  · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD]
    have hge : w₁.length ≤ i := Nat.le_of_not_lt hi
    have hge' : (w₁ ++ w_mid).length ≤ i + w_mid.length := by
      simp only [List.length_append]; omega
    rw [List.getElem?_append_right hge', List.getElem?_append_right hge]
    have hsub : i + w_mid.length - (w₁ ++ w_mid).length = i - w₁.length := by
      simp only [List.length_append]; omega
    rw [hsub]

/-- `tyWeight` is invariant under de Bruijn shifting across an inserted weight slice `w_mid`. -/
theorem tyWeight_shift (w₁ w_mid w₂ : List Nat) (T : FTy) :
    tyWeight (w₁ ++ w_mid ++ w₂) (shift w_mid.length w₁.length T) = tyWeight (w₁ ++ w₂) T := by
  induction T generalizing w₁ with
  | top => rfl
  | tvar i =>
    simp only [shift, tyWeight, getD_append_mid]
  | arr a b iha ihb =>
    simp only [shift, tyWeight, iha w₁, ihb w₁]
  | all a b iha ihb =>
    simp only [shift, tyWeight, iha w₁]
    have hb := ihb (tyWeight (w₁ ++ w₂) a :: w₁)
    simpa [List.cons_append, List.length_cons] using hb

/-- Weight of a promoted variable bound `ctxLookup Γ i = some U` is strictly less than the weight
of `tvar i`. -/
theorem tyWeight_ctxLookup_lt {Γ : Ctx} {i : Nat} {U : FTy} (hlu : ctxLookup Γ i = some U) :
    tyWeight (ctxWeights Γ) U < tyWeight (ctxWeights Γ) (.tvar i) := by
  unfold ctxLookup at hlu
  cases hget : Γ[i]? with
  | none => rw [hget] at hlu; cases hlu
  | some B =>
    rw [hget] at hlu
    simp only [Option.map_some, Option.some.injEq] at hlu
    subst hlu
    suffices h : ∀ (Γ : Ctx) (i : Nat) (B : FTy), Γ[i]? = some B →
        tyWeight (ctxWeights Γ) (shift (i + 1) 0 B) = (ctxWeights Γ).getD i 0 by
      have heq := h Γ i B hget
      simp only [tyWeight, heq]
      omega
    intro Γ'
    induction Γ' with
    | nil => intro _ _ h; cases h
    | cons hd tl ih =>
      intro i' B' hget'
      cases i' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget'
        subst hget'
        have hsh := tyWeight_shift [] [tyWeight (ctxWeights tl) hd] (ctxWeights tl) hd
        simpa [ctxWeights] using hsh
      | succ j =>
        simp only [List.getElem?_cons_succ] at hget'
        have hrec := ih j B' hget'
        have hsh := tyWeight_shift [] [tyWeight (ctxWeights tl) hd] (ctxWeights tl) (shift (j + 1) 0 B')
        simp only [List.nil_append, List.length_singleton, List.length_nil, shift_shift_zero] at hsh
        rw [show ctxWeights (hd :: tl) = [tyWeight (ctxWeights tl) hd] ++ ctxWeights tl from rfl]
        rw [hsh, hrec]
        rfl

/-- Fuel-bounded executable Kernel `F_<:` subtyping checker. -/
def decideKernelSubFuel : Nat → Ctx → FTy → FTy → Bool
  | 0, _, _, _ => false
  | fuel + 1, Γ, S, T =>
    match T with
    | .top => true
    | .tvar j =>
      match S with
      | .tvar i =>
        if i == j then true
        else
          match ctxLookup Γ i with
          | some U => decideKernelSubFuel fuel Γ U (.tvar j)
          | none => false
      | _ => false
    | .arr T₁ T₂ =>
      match S with
      | .tvar i =>
        match ctxLookup Γ i with
        | some U => decideKernelSubFuel fuel Γ U (.arr T₁ T₂)
        | none => false
      | .arr S₁ S₂ =>
        decideKernelSubFuel fuel Γ T₁ S₁ && decideKernelSubFuel fuel Γ S₂ T₂
      | _ => false
    | .all T₁ T₂ =>
      match S with
      | .tvar i =>
        match ctxLookup Γ i with
        | some U => decideKernelSubFuel fuel Γ U (.all T₁ T₂)
        | none => false
      | .all S₁ S₂ =>
        if S₁ == T₁ then decideKernelSubFuel fuel (T₁ :: Γ) S₂ T₂ else false
      | _ => false

/-- Total computable Kernel `F_<:` subtyping decider, supplying the exact weight budget
`tyWeight (ctxWeights Γ) S + tyWeight (ctxWeights Γ) T + 1`. -/
def decideKernelSub (Γ : Ctx) (S T : FTy) : Bool :=
  decideKernelSubFuel (tyWeight (ctxWeights Γ) S + tyWeight (ctxWeights Γ) T + 1) Γ S T

/-- Soundness of `decideKernelSubFuel` at any fuel budget. -/
theorem decideKernelSubFuel_sound :
    ∀ (fuel : Nat) (Γ : Ctx) (S T : FTy),
      decideKernelSubFuel fuel Γ S T = true → KernelAlgSub Γ S T
  | 0, _, _, _, h => by cases h
  | fuel + 1, Γ, S, T, h => by
    cases T with
    | top => exact .top Γ S
    | tvar j =>
      cases S with
      | tvar i =>
        simp only [decideKernelSubFuel] at h
        by_cases hij : i = j
        · subst hij; exact .refl Γ i
        · have hbeq : (i == j) = false := beq_false_of_ne hij
          rw [hbeq] at h
          cases hlu : ctxLookup Γ i with
          | none => rw [hlu] at h; cases h
          | some U =>
            rw [hlu] at h
            exact .tvar (by intro h; cases h) (fun heq => hij (FTy.tvar.inj heq).symm) hlu
              (decideKernelSubFuel_sound fuel Γ U (.tvar j) h)
      | top => simp [decideKernelSubFuel] at h
      | arr _ _ => simp [decideKernelSubFuel] at h
      | all _ _ => simp [decideKernelSubFuel] at h
    | arr T₁ T₂ =>
      cases S with
      | tvar i =>
        simp only [decideKernelSubFuel] at h
        cases hlu : ctxLookup Γ i with
        | none => rw [hlu] at h; cases h
        | some U =>
          rw [hlu] at h
          exact .tvar (by intro h; cases h) (by intro h; cases h) hlu
            (decideKernelSubFuel_sound fuel Γ U (.arr T₁ T₂) h)
      | arr S₁ S₂ =>
        simp only [decideKernelSubFuel, Bool.and_eq_true] at h
        exact .arr (decideKernelSubFuel_sound fuel Γ T₁ S₁ h.1)
                   (decideKernelSubFuel_sound fuel Γ S₂ T₂ h.2)
      | top => simp [decideKernelSubFuel] at h
      | all _ _ => simp [decideKernelSubFuel] at h
    | all T₁ T₂ =>
      cases S with
      | tvar i =>
        simp only [decideKernelSubFuel] at h
        cases hlu : ctxLookup Γ i with
        | none => rw [hlu] at h; cases h
        | some U =>
          rw [hlu] at h
          exact .tvar (by intro h; cases h) (by intro h; cases h) hlu
            (decideKernelSubFuel_sound fuel Γ U (.all T₁ T₂) h)
      | all S₁ S₂ =>
        simp only [decideKernelSubFuel] at h
        by_cases heq : S₁ = T₁
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte] at h
          exact .all (decideKernelSubFuel_sound fuel (S₁ :: Γ) S₂ T₂ h)
        · have hbeq : (S₁ == T₁) = false := beq_false_of_ne heq
          simp [hbeq] at h
      | top => simp [decideKernelSubFuel] at h
      | arr _ _ => simp [decideKernelSubFuel] at h

/-- Completeness of `decideKernelSubFuel` whenever the fuel budget strictly exceeds the
pair weight `tyWeight (ctxWeights Γ) S + tyWeight (ctxWeights Γ) T`. -/
theorem decideKernelSubFuel_complete {Γ : Ctx} {S T : FTy} (h : KernelAlgSub Γ S T) :
    ∀ fuel, tyWeight (ctxWeights Γ) S + tyWeight (ctxWeights Γ) T < fuel →
      decideKernelSubFuel fuel Γ S T = true := by
  induction h with
  | top Γ S =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  | refl Γ i =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel => simp [decideKernelSubFuel]
  | @tvar Γ i U T hneTop hneVar hlu _ ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hlt := tyWeight_ctxLookup_lt hlu
      have hfuel' : tyWeight (ctxWeights Γ) U + tyWeight (ctxWeights Γ) T < fuel := by omega
      cases T with
      | top => exact False.elim (hneTop rfl)
      | tvar j =>
        have hne : i ≠ j := fun heq => hneVar (heq ▸ rfl)
        have hbeq : (i == j) = false := beq_false_of_ne hne
        simp only [decideKernelSubFuel, hbeq, hlu]
        exact ih fuel hfuel'
      | arr T₁ T₂ =>
        simp only [decideKernelSubFuel, hlu]
        exact ih fuel hfuel'
      | all T₁ T₂ =>
        simp only [decideKernelSubFuel, hlu]
        exact ih fuel hfuel'
  | @arr Γ S₁ S₂ T₁ T₂ _ _ ih₁ ih₂ =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [tyWeight] at hfuel
      simp only [decideKernelSubFuel, Bool.and_eq_true]
      exact ⟨ih₁ fuel (by omega), ih₂ fuel (by omega)⟩
  | @all Γ U S₂ T₂ _ ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [tyWeight] at hfuel
      simp only [decideKernelSubFuel, beq_self_eq_true, ↓reduceIte]
      have hfuel' : tyWeight (ctxWeights (U :: Γ)) S₂ + tyWeight (ctxWeights (U :: Γ)) T₂ < fuel := by
        simp only [ctxWeights]
        omega
      exact ih fuel hfuel'

/-- **Exact Decidability of Kernel `F_<:` Subtyping (`AlgSub`)**:
`decideKernelSub Γ S T = true ↔ KernelAlgSub Γ S T`. -/
theorem decideKernelSub_iff (Γ : Ctx) (S T : FTy) :
    decideKernelSub Γ S T = true ↔ KernelAlgSub Γ S T :=
  ⟨decideKernelSubFuel_sound _ Γ S T,
   fun h => decideKernelSubFuel_complete h _ (Nat.lt_succ_self _)⟩

/-- **Exact Decidability of Declarative Kernel `F_<:` Subtyping**:
`decideKernelSub Γ S T = true ↔ KernelDeclSub Γ S T`. -/
theorem decideKernelSub_iff_decl (Γ : Ctx) (S T : FTy) :
    decideKernelSub Γ S T = true ↔ KernelDeclSub Γ S T :=
  (decideKernelSub_iff Γ S T).trans (kernelDeclSub_iff_kernelAlgSub Γ S T).symm

/-- Constructive `Decidable` instance for algorithmic Kernel `F_<:` subtyping. -/
instance instDecidableKernelAlgSub (Γ : Ctx) (S T : FTy) : Decidable (KernelAlgSub Γ S T) :=
  decidable_of_iff (decideKernelSub Γ S T = true) (decideKernelSub_iff Γ S T)

/-- Constructive `Decidable` instance for declarative Kernel `F_<:` subtyping. -/
instance instDecidableKernelDeclSub (Γ : Ctx) (S T : FTy) : Decidable (KernelDeclSub Γ S T) :=
  decidable_of_iff (decideKernelSub Γ S T = true) (decideKernelSub_iff_decl Γ S T)

/-! ## Section 6: Bounded-Fuel Full `F_<:` Algorithmic Proof Search -/

/-- Fuel-bounded executable proof searcher for algorithmic Full `F_<:` subtyping.
Returns `true` iff the deterministic `algStep` search tree terminates in `accept` leaves within
depth `fuel`. -/
def searchAlgSubFuel : Nat → Ctx → FTy → FTy → Bool
  | 0, _, _, _ => false
  | fuel + 1, Γ, S, T =>
    match algStep Γ S T with
    | .accept => true
    | .reject => false
    | .one Γ' S' T' => searchAlgSubFuel fuel Γ' S' T'
    | .two Γ₁ S₁ T₁ Γ₂ S₂ T₂ =>
      searchAlgSubFuel fuel Γ₁ S₁ T₁ && searchAlgSubFuel fuel Γ₂ S₂ T₂

/-- Monotonicity of `searchAlgSubFuel` in the fuel budget. -/
theorem searchAlgSubFuel_mono :
    ∀ {f₁ f₂ : Nat} {Γ : Ctx} {S T : FTy},
      f₁ ≤ f₂ → searchAlgSubFuel f₁ Γ S T = true → searchAlgSubFuel f₂ Γ S T = true
  | 0, _, _, _, _, _, h => by cases h
  | f₁ + 1, 0, _, _, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, Γ, S, T, hle, h => by
    simp only [searchAlgSubFuel] at h ⊢
    cases hstep : algStep Γ S T with
    | accept => rfl
    | reject => rw [hstep] at h; cases h
    | one Γ' S' T' =>
      rw [hstep] at h
      exact searchAlgSubFuel_mono (Nat.le_of_succ_le_succ hle) h
    | two Γ₁ S₁ T₁ Γ₂ S₂ T₂ =>
      rw [hstep] at h
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨searchAlgSubFuel_mono (Nat.le_of_succ_le_succ hle) h.1,
             searchAlgSubFuel_mono (Nat.le_of_succ_le_succ hle) h.2⟩

/-- Soundness of bounded-fuel algorithmic Full `F_<:` proof search. -/
theorem searchAlgSubFuel_sound :
    ∀ (fuel : Nat) (Γ : Ctx) (S T : FTy),
      searchAlgSubFuel fuel Γ S T = true → AlgSub Γ S T
  | 0, _, _, _, h => by cases h
  | fuel + 1, Γ, S, T, h => by
    rw [algSub_iff_algStep]
    simp only [searchAlgSubFuel] at h
    cases hstep : algStep Γ S T with
    | accept => trivial
    | reject => rw [hstep] at h; cases h
    | one Γ' S' T' =>
      rw [hstep] at h
      exact searchAlgSubFuel_sound fuel Γ' S' T' h
    | two Γ₁ S₁ T₁ Γ₂ S₂ T₂ =>
      rw [hstep] at h
      simp only [Bool.and_eq_true] at h
      exact ⟨searchAlgSubFuel_sound fuel Γ₁ S₁ T₁ h.1,
             searchAlgSubFuel_sound fuel Γ₂ S₂ T₂ h.2⟩

/-- Completeness of bounded-fuel proof search: every `AlgSubD d` derivation is found with fuel `d`. -/
theorem searchAlgSubFuel_complete_of_algSubD {d : Nat} {Γ : Ctx} {S T : FTy}
    (h : AlgSubD d Γ S T) : searchAlgSubFuel d Γ S T = true := by
  induction h with
  | top Γ S => rfl
  | refl Γ i => simp [searchAlgSubFuel, algStep]
  | @tvar d Γ i U T hneTop hneVar hlu _ ih =>
    simp only [searchAlgSubFuel]
    cases T with
    | top => exact False.elim (hneTop rfl)
    | tvar j =>
      have hij : i ≠ j := fun heq => hneVar (heq ▸ rfl)
      simp only [algStep, hij, ↓reduceIte, hlu]
      exact ih
    | arr T₁ T₂ =>
      simp only [algStep, hlu]
      exact ih
    | all T₁ T₂ =>
      simp only [algStep, hlu]
      exact ih
  | @arr d₁ d₂ Γ S₁ S₂ T₁ T₂ _ _ ih₁ ih₂ =>
    simp only [searchAlgSubFuel, algStep, Bool.and_eq_true]
    exact ⟨searchAlgSubFuel_mono (by omega) ih₁, searchAlgSubFuel_mono (by omega) ih₂⟩
  | @all d₁ d₂ Γ S₁ S₂ T₁ T₂ _ _ ih₁ ih₂ =>
    simp only [searchAlgSubFuel, algStep, Bool.and_eq_true]
    exact ⟨searchAlgSubFuel_mono (by omega) ih₁, searchAlgSubFuel_mono (by omega) ih₂⟩

/-- Exact semi-decidability characterization of Full `F_<:` subtyping:
`AlgSub Γ S T` holds if and only if bounded-fuel proof search succeeds at some finite fuel. -/
theorem algSub_iff_exists_searchAlgSubFuel (Γ : Ctx) (S T : FTy) :
    AlgSub Γ S T ↔ ∃ fuel, searchAlgSubFuel fuel Γ S T = true := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := algSub_iff_exists_algSubD.mp h
    exact ⟨d, searchAlgSubFuel_complete_of_algSubD hd⟩
  · rintro ⟨fuel, hf⟩
    exact searchAlgSubFuel_sound fuel Γ S T hf

end PNP.Pierce94FullFsubCore
