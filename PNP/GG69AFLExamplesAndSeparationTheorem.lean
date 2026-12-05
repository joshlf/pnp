/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GG69AFLClosureAndCharacterizationCore
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Canonical AFL Hierarchy, Principal Generators, and Strict Separations (GGH 1969)

This module establishes **Flagship Theorem 3** of the Ginsburg–Greibach–Hopcroft (1969)
formalization (*Studies in abstract families of languages*, *Memoirs of the American
Mathematical Society* 87, `doi:10.1090/memo/0087`), classifying canonical formal-language
families under the Trio, Semi-AFL, AFL, and Full AFL axioms and proving strict separations
across the hierarchy:

## Main Theorems

1. **Minimal Full AFL (`reg_isFullAFL`, `reg_minimal_fullAFL`, `reg_unique_minimal_fullAFL`):**
   - `RegFamily` (regular languages `Language.IsRegular`) is a nontrivial Full AFL and is
     the unique minimum nontrivial Full AFL over finite alphabets.
2. **Context-Free Languages as a Principal Full Trio & Full AFL
   (`cfl_eq_principalFullTrio_dyck2`, `cfl_isFullTrio`, `cfl_isFullAFL`):**
   - Formalizes the two-bracket Dyck language `dyck2Lang` (`Dyck₂`) over `Dyck2Sym`, proves
     its stack-reduction equivalence, establishes Chomsky–Schützenberger
     (`L.IsContextFree ↔ principalFullTrio dyck2Lang L`) via top-down stack encoding and
     `normalizeIn` transducer-to-CFG compilation, and derives `IsFullAFL CFLFamily` via
     `fullTrio_union_plus_nontrivial_implies_fullAFL`.
3. **Linear Context-Free Languages Separate Full Semi-AFL from AFL
   (`linearCFL_eq_principalFullTrio`, `linearCFL_isFullSemiAFL`, `linearCFL_pumping_lemma`,
   `linearCFL_not_isAFL`):**
   - Proves `LinearCFLFamily` equals `principalFullTrio linearDyck2Lang` and is a Full
     Semi-AFL (`IsFullSemiAFL`).
   - Proves the **Linear Pumping Lemma** (`linearCFL_pumping_lemma`) and separates
     `{ aⁿ bⁿ } · { cᵐ dᵐ } ∈ CFLFamily \ LinearCFLFamily`, establishing the strict
     inclusion `FullSemiAFL ⊊ FullAFL` (and `LinearCFLFamily ⊊ CFLFamily`).
4. **Non-Trio Finite Languages & Intermediate Principal Full Trio
   (`finLang_not_isTrio`, `principalFullTrio_anbn_strict_between_reg_and_cfl`):**
   - Proves `FinLangFamily` (finite languages) fails inverse homomorphism and is therefore
     NOT even a Trio.
   - Proves `principalFullTrio anbnBoolLang` sits strictly between `RegFamily` and
     `CFLFamily`: `RegFamily ⊊ principalFullTrio anbnBoolLang ⊆ LinearCFLFamily ⊊ CFLFamily`.
5. **Strict Separation Between Trio / AFL (`ε`-free) and Full Trio / Full AFL:**
   - `epsFreeReg_isAFL` and `epsFreeReg_not_isFullTrio`: `ε`-free regular languages form
     an `IsAFL` (hence `IsTrio`) that is NOT a `IsFullTrio`.
   - `nonErasingOrReg_isTrio` and `nonErasingOrReg_not_isFullTrio`: `L.IsRegular ∨ [] ∉ L`
     is a `IsTrio` containing ALL regular languages (including `{[]}`) that is NOT a
     `IsFullTrio`.
6. **Kernel-Verified Concrete `a`-Transducer & GSM Execution Witnesses
   (`gg69_concrete_transducer_witnesses`):**
   - Concrete `ATransducer` and `GSM` constructions verified directly by `decide` / `rfl`.
-/

namespace PNP.GG69AFLExamplesAndSeparationTheorem

open scoped Computability
open PNP.GG69TrioAndTransducerCore
open PNP.GG69AFLClosureAndCharacterizationCore

/-! ## Section 1: `REG` as the Unique Minimum Nontrivial Full AFL -/

/-- The family of regular languages (`Language.IsRegular`). -/
def RegFamily : LangFamily := fun {_α} L => L.IsRegular

/-- `RegFamily` is nontrivial (witnessed by `1 = {[]}` over `Unit`). -/
theorem reg_nontrivial : IsNontrivialFamily RegFamily :=
  ⟨Unit, inferInstance, 1, [], isRegular_one Unit, Language.nil_mem_one⟩

/-- **Regular Languages Form a Full AFL (`reg_isFullAFL`):**
`RegFamily` is closed under arbitrary homomorphisms, inverse homomorphisms, regular
intersection, union, concatenation, and Kleene star. -/
theorem reg_isFullAFL : IsFullAFL RegFamily where
  closed_hom := fun h _ hL => isRegular_homImg h hL
  closed_invHom := fun h _ hL => isRegular_invHom h hL
  closed_interReg := fun _ _ hL hR => hL.inf hR
  closed_union := fun _ _ h₁ h₂ => h₁.add h₂
  closed_concat := fun _ _ h₁ h₂ => isRegular_mul h₁ h₂
  closed_kstar := fun _ hL => isRegular_kstar hL

/-- **`REG` is Minimal Among Nontrivial Full AFLs (`reg_minimal_fullAFL`):**
Every nontrivial Full AFL contains every regular language over a finite alphabet. -/
theorem reg_minimal_fullAFL {ℱ : LangFamily}
    (hAFL : IsFullAFL ℱ) (hnt : IsNontrivialFamily ℱ) :
    ∀ {α : Type} [Fintype α] (L : Language α), RegFamily L → ℱ L :=
  reg_subset_fullAFL hAFL hnt

/-- **`REG` is the Unique Minimum Nontrivial Full AFL (`reg_unique_minimal_fullAFL`):**
Any nontrivial Full AFL contained in `RegFamily` coincides with `RegFamily` on all finite
alphabets. -/
theorem reg_unique_minimal_fullAFL {ℱ : LangFamily}
    (hAFL : IsFullAFL ℱ) (hnt : IsNontrivialFamily ℱ)
    (hsub : ∀ {α : Type} [Fintype α] (L : Language α), ℱ L → RegFamily L) :
    ∀ {α : Type} [Fintype α] (L : Language α), ℱ L ↔ RegFamily L :=
  fun L => ⟨hsub L, reg_minimal_fullAFL hAFL hnt L⟩

/-! ## Section 2: Dyck Languages, Input-Normalized Run Splitting, and `CFL` as a Full AFL -/

/-- The family of context-free languages (`Language.IsContextFree`). -/
def CFLFamily : LangFamily := fun {_α} L => L.IsContextFree

/-- Four-symbol alphabet for the two-bracket Dyck language `Dyck₂`:
two open brackets `l0`, `l1` and their matching close brackets `r0`, `r1`. -/
inductive Dyck2Sym : Type
  | l0 | r0 | l1 | r1
  deriving DecidableEq, Repr

instance : Fintype Dyck2Sym where
  elems := {.l0, .r0, .l1, .r1}
  complete := fun x => by cases x <;> simp

/-- Inductive definition of the two-bracket Dyck language `Dyck₂` over `Dyck2Sym`. -/
inductive IsDyck2 : List Dyck2Sym → Prop
  | nil : IsDyck2 []
  | wrap0 {w : List Dyck2Sym} : IsDyck2 w → IsDyck2 (Dyck2Sym.l0 :: w ++ [Dyck2Sym.r0])
  | wrap1 {w : List Dyck2Sym} : IsDyck2 w → IsDyck2 (Dyck2Sym.l1 :: w ++ [Dyck2Sym.r1])
  | append {u v : List Dyck2Sym} : IsDyck2 u → IsDyck2 v → IsDyck2 (u ++ v)

/-- The two-bracket Dyck language `Dyck₂` as a `Language Dyck2Sym`. -/
def dyck2Lang : Language Dyck2Sym := { w | IsDyck2 w }

/-- Generic bracket symbol over a tag type `ι`: `open_ i` pushes `i` and `close i` pops `i`. -/
inductive Bracket (ι : Type) : Type
  | open_ (i : ι)
  | close (i : ι)
  deriving DecidableEq, Repr

instance {ι : Type} [Fintype ι] : Fintype (Bracket ι) :=
  Fintype.ofEquiv (ι ⊕ ι)
    { toFun := fun s => match s with | Sum.inl i => Bracket.open_ i | Sum.inr i => Bracket.close i
      invFun := fun b => match b with | Bracket.open_ i => Sum.inl i | Bracket.close i => Sum.inr i
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun b => by cases b <;> rfl }

/-- Stack-reduction automaton for the Dyck language over any decidable bracket tag type `ι`. -/
def stackReduce {ι : Type} [DecidableEq ι] : List ι → List (Bracket ι) → Option (List ι)
  | st, [] => some st
  | st, Bracket.open_ i :: ws => stackReduce (i :: st) ws
  | [], Bracket.close _ :: _ => none
  | x :: st, Bracket.close i :: ws => if x = i then stackReduce st ws else none

/-- Stack reduction for `Dyck2Sym` viewed as `Bracket Bool` (`false` = pair 0, `true` = pair 1). -/
def dyck2ToBracket : Dyck2Sym → Bracket Bool
  | .l0 => Bracket.open_ false
  | .r0 => Bracket.close false
  | .l1 => Bracket.open_ true
  | .r1 => Bracket.close true

/-- Stack reduction is compositional on word concatenation. -/
theorem stackReduce_append {ι : Type} [DecidableEq ι]
    (st st' : List ι) (u v : List (Bracket ι))
    (hu : stackReduce st u = some st') :
    stackReduce st (u ++ v) = stackReduce st' v := by
  induction u generalizing st with
  | nil =>
    simp only [stackReduce, Option.some.injEq] at hu
    subst hu; rfl
  | cons b us ih =>
    cases b with
    | open_ i => exact ih (i :: st) hu
    | close i =>
      cases st with
      | nil => simp [stackReduce] at hu
      | cons x xs =>
        simp only [List.cons_append, stackReduce] at hu ⊢
        split_ifs at hu ⊢ with hxi
        · exact ih xs hu

-- Lifting a stack reduction by preserving an untouched lower stack `bot`.
private theorem stackReduce_lift {ι : Type} [DecidableEq ι]
    (st st' bot : List ι) (u : List (Bracket ι))
    (hu : stackReduce st u = some st') :
    stackReduce (st ++ bot) u = some (st' ++ bot) := by
  induction u generalizing st with
  | nil =>
    simp only [stackReduce, Option.some.injEq] at hu
    subst hu; rfl
  | cons b us ih =>
    cases b with
    | open_ i => exact ih (i :: st) hu
    | close i =>
      cases st with
      | nil => simp [stackReduce] at hu
      | cons x xs =>
        simp only [stackReduce, List.cons_append] at hu ⊢
        split_ifs at hu ⊢ with hxi
        · exact ih xs hu

-- Open and close bracket symbols in `Dyck2Sym` indexed by `Bool`.
private def dyck2Open : Bool → Dyck2Sym
  | false => .l0
  | true => .l1

private def dyck2Close : Bool → Dyck2Sym
  | false => .r0
  | true => .r1

private theorem isDyck2_wrap (b : Bool) {w : List Dyck2Sym} (hw : IsDyck2 w) :
    IsDyck2 (dyck2Open b :: w ++ [dyck2Close b]) := by
  cases b
  · exact IsDyck2.wrap0 hw
  · exact IsDyck2.wrap1 hw

-- Helper: finding the earliest prefix where a nonempty stack reduces to `[]`.
private theorem stackReduce_first_empty :
    ∀ (k : ℕ) (st : List Bool) (u : List Dyck2Sym),
      u.length ≤ k → st ≠ [] →
      stackReduce st (u.map dyck2ToBracket) = some [] →
      ∃ (u₁ u₂ : List Dyck2Sym), u = u₁ ++ u₂ ∧ u₁ ≠ [] ∧
        stackReduce st (u₁.map dyck2ToBracket) = some [] ∧
        (∀ p : List Dyck2Sym, p.IsPrefix u₁ → p ≠ [] → p ≠ u₁ →
          ∃ st', st' ≠ [] ∧ stackReduce st (p.map dyck2ToBracket) = some st') := by
  intro k
  induction k with
  | zero =>
    intro st u hu hst hr
    cases u with
    | nil => simp [stackReduce] at hr; exact absurd hr hst
    | cons _ _ => simp at hu
  | succ k ihk =>
    intro st u hu hst hr
    cases u with
    | nil => simp [stackReduce] at hr; exact absurd hr hst
    | cons c cs =>
      have hcs : cs.length ≤ k := by simp at hu; omega
      cases c with
      | l0 =>
        obtain ⟨u₁, u₂, rfl, _, hr1, hmin⟩ :=
          ihk (false :: st) cs hcs (List.cons_ne_nil _ _) hr
        refine ⟨Dyck2Sym.l0 :: u₁, u₂, rfl, List.cons_ne_nil _ _, hr1, ?_⟩
        intro p hp hpne hpne'
        cases p with
        | nil => exact absurd rfl hpne
        | cons d ds =>
          obtain ⟨rfl, hpre⟩ := List.cons_prefix_cons.mp hp
          cases ds with
          | nil => exact ⟨false :: st, List.cons_ne_nil _ _, rfl⟩
          | cons d' ds' =>
            exact hmin (d' :: ds') hpre (List.cons_ne_nil _ _)
              (fun heq => hpne' (by rw [heq]))
      | l1 =>
        obtain ⟨u₁, u₂, rfl, _, hr1, hmin⟩ :=
          ihk (true :: st) cs hcs (List.cons_ne_nil _ _) hr
        refine ⟨Dyck2Sym.l1 :: u₁, u₂, rfl, List.cons_ne_nil _ _, hr1, ?_⟩
        intro p hp hpne hpne'
        cases p with
        | nil => exact absurd rfl hpne
        | cons d ds =>
          obtain ⟨rfl, hpre⟩ := List.cons_prefix_cons.mp hp
          cases ds with
          | nil => exact ⟨true :: st, List.cons_ne_nil _ _, rfl⟩
          | cons d' ds' =>
            exact hmin (d' :: ds') hpre (List.cons_ne_nil _ _)
              (fun heq => hpne' (by rw [heq]))
      | r0 =>
        cases st with
        | nil => exact absurd rfl hst
        | cons x xs =>
          simp only [List.map_cons, dyck2ToBracket, stackReduce] at hr
          split_ifs at hr with hx
          · subst hx
            cases xs with
            | nil =>
              refine ⟨[Dyck2Sym.r0], cs, rfl, List.cons_ne_nil _ _,
                by simp [dyck2ToBracket, stackReduce], ?_⟩
              intro p hp hpne hpne'
              cases p with
              | nil => exact absurd rfl hpne
              | cons d ds =>
                obtain ⟨rfl, hpre⟩ := List.cons_prefix_cons.mp hp
                cases ds with
                | nil => exact absurd rfl hpne'
                | cons _ _ => simp at hpre
            | cons y ys =>
              obtain ⟨u₁, u₂, rfl, _, hr1, hmin⟩ :=
                ihk (y :: ys) cs hcs (List.cons_ne_nil _ _) hr
              refine ⟨Dyck2Sym.r0 :: u₁, u₂, rfl, List.cons_ne_nil _ _, ?_, ?_⟩
              · simpa [dyck2ToBracket, stackReduce] using hr1
              · intro p hp hpne hpne'
                cases p with
                | nil => exact absurd rfl hpne
                | cons d ds =>
                  obtain ⟨rfl, hpre⟩ := List.cons_prefix_cons.mp hp
                  cases ds with
                  | nil =>
                    exact ⟨y :: ys, List.cons_ne_nil _ _, by simp [dyck2ToBracket, stackReduce]⟩
                  | cons d' ds' =>
                    simpa [dyck2ToBracket, stackReduce] using
                      hmin (d' :: ds') hpre (List.cons_ne_nil _ _)
                        (fun heq => hpne' (by rw [heq]))
      | r1 =>
        cases st with
        | nil => exact absurd rfl hst
        | cons x xs =>
          simp only [List.map_cons, dyck2ToBracket, stackReduce] at hr
          split_ifs at hr with hx
          · subst hx
            cases xs with
            | nil =>
              refine ⟨[Dyck2Sym.r1], cs, rfl, List.cons_ne_nil _ _,
                by simp [dyck2ToBracket, stackReduce], ?_⟩
              intro p hp hpne hpne'
              cases p with
              | nil => exact absurd rfl hpne
              | cons d ds =>
                obtain ⟨rfl, hpre⟩ := List.cons_prefix_cons.mp hp
                cases ds with
                | nil => exact absurd rfl hpne'
                | cons _ _ => simp at hpre
            | cons y ys =>
              obtain ⟨u₁, u₂, rfl, _, hr1, hmin⟩ :=
                ihk (y :: ys) cs hcs (List.cons_ne_nil _ _) hr
              refine ⟨Dyck2Sym.r1 :: u₁, u₂, rfl, List.cons_ne_nil _ _, ?_, ?_⟩
              · simpa [dyck2ToBracket, stackReduce] using hr1
              · intro p hp hpne hpne'
                cases p with
                | nil => exact absurd rfl hpne
                | cons d ds =>
                  obtain ⟨rfl, hpre⟩ := List.cons_prefix_cons.mp hp
                  cases ds with
                  | nil =>
                    exact ⟨y :: ys, List.cons_ne_nil _ _, by simp [dyck2ToBracket, stackReduce]⟩
                  | cons d' ds' =>
                    simpa [dyck2ToBracket, stackReduce] using
                      hmin (d' :: ds') hpre (List.cons_ne_nil _ _)
                        (fun heq => hpne' (by rw [heq]))

-- Helper: a word starting with `[b]` on stack that never empties its stack preserves bottom `[b]`.
private theorem stackReduce_bottom_preserved (b : Bool) :
    ∀ (p : List Dyck2Sym) (st_mid : List Bool),
      (∀ q : List Dyck2Sym, q.IsPrefix p → q ≠ [] →
        ∃ st', st' ≠ [] ∧ stackReduce [b] (q.map dyck2ToBracket) = some st') →
      stackReduce [b] (p.map dyck2ToBracket) = some st_mid →
      ∃ st0 : List Bool, st_mid = st0 ++ [b] ∧
        stackReduce [] (p.map dyck2ToBracket) = some st0 := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro st_mid _ hsm
    simp only [List.map_nil, stackReduce, Option.some.injEq] at hsm
    exact ⟨[], hsm.symm, rfl⟩
  | append_singleton p' c ihp =>
    intro st_mid hpos hsm
    have hpos' : ∀ q : List Dyck2Sym, q.IsPrefix p' → q ≠ [] →
        ∃ st', st' ≠ [] ∧ stackReduce [b] (q.map dyck2ToBracket) = some st' :=
      fun q hq hqne => hpos q (hq.trans (List.prefix_append p' [c])) hqne
    have hex_p' : ∃ st', stackReduce [b] (p'.map dyck2ToBracket) = some st' := by
      cases hp' : p' with
      | nil => exact ⟨[b], rfl⟩
      | cons _ _ =>
        obtain ⟨st', _, hst'⟩ := hpos' p' List.prefix_rfl (by simp [hp'])
        exact ⟨st', by simpa [hp'] using hst'⟩
    obtain ⟨st', hst'⟩ := hex_p'
    obtain ⟨st0, rfl, hst0⟩ := ihp st' hpos' hst'
    have hstep : stackReduce (st0 ++ [b]) [dyck2ToBracket c] = some st_mid := by
      have hcat : stackReduce [b] (p'.map dyck2ToBracket ++ [dyck2ToBracket c]) = some st_mid := by
        simpa [List.map_append] using hsm
      rwa [stackReduce_append [b] (st0 ++ [b]) _ _ hst'] at hcat
    cases c with
    | l0 =>
      simp only [dyck2ToBracket, stackReduce, Option.some.injEq] at hstep
      refine ⟨false :: st0, hstep.symm, ?_⟩
      rw [List.map_append, stackReduce_append [] st0 _ _ hst0]; rfl
    | l1 =>
      simp only [dyck2ToBracket, stackReduce, Option.some.injEq] at hstep
      refine ⟨true :: st0, hstep.symm, ?_⟩
      rw [List.map_append, stackReduce_append [] st0 _ _ hst0]; rfl
    | r0 =>
      cases st0 with
      | nil =>
        simp only [List.nil_append, dyck2ToBracket, stackReduce] at hstep
        split_ifs at hstep with hb
        · simp only [Option.some.injEq] at hstep
          subst hstep
          obtain ⟨st_ne, hne, hsm'⟩ := hpos (p' ++ [Dyck2Sym.r0]) List.prefix_rfl (by simp)
          rw [hsm] at hsm'
          exact absurd (Option.some.inj hsm').symm hne
      | cons x xs =>
        simp only [List.cons_append, dyck2ToBracket, stackReduce] at hstep
        split_ifs at hstep with hx
        · simp only [Option.some.injEq] at hstep
          refine ⟨xs, hstep.symm, ?_⟩
          rw [List.map_append, stackReduce_append [] (x :: xs) _ _ hst0]
          simp [dyck2ToBracket, stackReduce, hx]
    | r1 =>
      cases st0 with
      | nil =>
        simp only [List.nil_append, dyck2ToBracket, stackReduce] at hstep
        split_ifs at hstep with hb
        · simp only [Option.some.injEq] at hstep
          subst hstep
          obtain ⟨st_ne, hne, hsm'⟩ := hpos (p' ++ [Dyck2Sym.r1]) List.prefix_rfl (by simp)
          rw [hsm] at hsm'
          exact absurd (Option.some.inj hsm').symm hne
      | cons x xs =>
        simp only [List.cons_append, dyck2ToBracket, stackReduce] at hstep
        split_ifs at hstep with hx
        · simp only [Option.some.injEq] at hstep
          refine ⟨xs, hstep.symm, ?_⟩
          rw [List.map_append, stackReduce_append [] (x :: xs) _ _ hst0]
          simp [dyck2ToBracket, stackReduce, hx]

-- Equivalence between `IsDyck2` and `stackReduce [] (w.map dyck2ToBracket) = some []`.
private theorem isDyck2_of_stackReduce (n : ℕ) :
    ∀ (w : List Dyck2Sym), w.length ≤ n →
      stackReduce [] (w.map dyck2ToBracket) = some [] → IsDyck2 w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hred
    cases w with
    | nil => exact IsDyck2.nil
    | cons a ws =>
      have hopen : ∀ (b : Bool), a = dyck2Open b →
          stackReduce [b] (ws.map dyck2ToBracket) = some [] → IsDyck2 (a :: ws) := by
        intro b ha hred_b
        subst ha
        obtain ⟨u₁, u₂, rfl, hu1ne, hr1, hmin⟩ :=
          stackReduce_first_empty ws.length [b] ws le_rfl (List.cons_ne_nil _ _) hred_b
        have hr2 : stackReduce [] (u₂.map dyck2ToBracket) = some [] := by
          have hcat : stackReduce [b] (u₁.map dyck2ToBracket ++ u₂.map dyck2ToBracket) = some [] := by
            simpa [List.map_append] using hred_b
          rwa [stackReduce_append [b] [] _ _ hr1] at hcat
        have hex_last : ∃ mid last, u₁ = mid ++ [last] := by
          cases hrev : u₁.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hu1ne
          | cons last mid_rev =>
            exact ⟨mid_rev.reverse, last, by rw [← List.reverse_reverse u₁, hrev, List.reverse_cons]⟩
        obtain ⟨mid, last, rfl⟩ := hex_last
        have hpos_mid : ∀ q : List Dyck2Sym, q.IsPrefix mid → q ≠ [] →
            ∃ st', st' ≠ [] ∧ stackReduce [b] (q.map dyck2ToBracket) = some st' := by
          intro q hq hqne
          refine hmin q (hq.trans (List.prefix_append mid [last])) hqne ?_
          intro heq
          have hlen_q := hq.length_le
          have hlen_eq := congr_arg List.length heq
          simp at hlen_eq; omega
        have hex_mid : ∃ st_mid, stackReduce [b] (mid.map dyck2ToBracket) = some st_mid := by
          cases hmid : mid with
          | nil => exact ⟨[b], rfl⟩
          | cons _ _ =>
            obtain ⟨st', _, hst'⟩ := hpos_mid mid List.prefix_rfl (by simp [hmid])
            exact ⟨st', by simpa [hmid] using hst'⟩
        obtain ⟨st_mid, hst_mid⟩ := hex_mid
        obtain ⟨st0, rfl, hst0⟩ := stackReduce_bottom_preserved b mid st_mid hpos_mid hst_mid
        have hlast_step : stackReduce (st0 ++ [b]) [dyck2ToBracket last] = some [] := by
          have hcat : stackReduce [b] (mid.map dyck2ToBracket ++ [dyck2ToBracket last]) = some [] := by
            simpa [List.map_append] using hr1
          rwa [stackReduce_append [b] (st0 ++ [b]) _ _ hst_mid] at hcat
        cases st0 with
        | cons x xs =>
          cases last <;> simp [dyck2ToBracket, stackReduce] at hlast_step
        | nil =>
          have hlast_eq : last = dyck2Close b := by
            cases b <;> cases last <;> simp [dyck2ToBracket, stackReduce, dyck2Close] at hlast_step ⊢
          subst hlast_eq
          have hmid_dyck : IsDyck2 mid := ih mid.length (by simp at hlen; omega) mid le_rfl hst0
          have hu2_dyck : IsDyck2 u₂ := ih u₂.length (by simp at hlen; omega) u₂ le_rfl hr2
          have heq_w : dyck2Open b :: (mid ++ [dyck2Close b] ++ u₂) =
              (dyck2Open b :: mid ++ [dyck2Close b]) ++ u₂ := by simp [List.append_assoc]
          rw [heq_w]
          exact IsDyck2.append (isDyck2_wrap b hmid_dyck) hu2_dyck
      cases a with
      | l0 => exact hopen false rfl hred
      | l1 => exact hopen true rfl hred
      | r0 => simp [dyck2ToBracket, stackReduce] at hred
      | r1 => simp [dyck2ToBracket, stackReduce] at hred

/-- `w ∈ dyck2Lang` iff the two-symbol bracket stack reduces `w` from `[]` to `[]`. -/
theorem mem_dyck2Lang_iff_stackReduce (w : List Dyck2Sym) :
    w ∈ dyck2Lang ↔ stackReduce [] (w.map dyck2ToBracket) = some [] := by
  constructor
  · intro hw
    induction hw with
    | nil => rfl
    | wrap0 _ ih =>
      simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, dyck2ToBracket]
      change stackReduce [false] (_ ++ [Bracket.close false]) = some []
      have h1 := stackReduce_lift [] [] [false] _ ih
      rw [stackReduce_append [false] [false] _ _ (by simpa using h1)]
      rfl
    | wrap1 _ ih =>
      simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, dyck2ToBracket]
      change stackReduce [true] (_ ++ [Bracket.close true]) = some []
      have h1 := stackReduce_lift [] [] [true] _ ih
      rw [stackReduce_append [true] [true] _ _ (by simpa using h1)]
      rfl
    | append _ _ ih1 ih2 =>
      rw [List.map_append, stackReduce_append [] [] _ _ ih1, ih2]
  · exact isDyck2_of_stackReduce w.length w le_rfl

-- Shared semantic interpretation helper for CFG soundness proofs across `CFL` and `LinearCFL`.
private def SemList {T N : Type} (SemSym : Symbol T N → List T → Prop) :
    List (Symbol T N) → List T → Prop
  | [], v => v = []
  | s :: ss, v => ∃ v₁ v₂, v = v₁ ++ v₂ ∧ SemSym s v₁ ∧ SemList SemSym ss v₂

private theorem semList_append {T N : Type} {SemSym : Symbol T N → List T → Prop}
    {s₁ s₂ : List (Symbol T N)} {v₁ v₂ : List T}
    (h1 : SemList SemSym s₁ v₁) (h2 : SemList SemSym s₂ v₂) :
    SemList SemSym (s₁ ++ s₂) (v₁ ++ v₂) := by
  induction s₁ generalizing v₁ with
  | nil =>
    have hv1 : v₁ = [] := h1
    subst hv1; exact h2
  | cons s ss ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := h1
    exact ⟨a, b ++ v₂, by simp [List.append_assoc], ha, ih hb⟩

private theorem semList_split {T N : Type} {SemSym : Symbol T N → List T → Prop}
    {s₁ s₂ : List (Symbol T N)} {v : List T}
    (hv : SemList SemSym (s₁ ++ s₂) v) :
    ∃ v₁ v₂, v = v₁ ++ v₂ ∧ SemList SemSym s₁ v₁ ∧ SemList SemSym s₂ v₂ := by
  induction s₁ generalizing v with
  | nil => exact ⟨[], v, rfl, rfl, hv⟩
  | cons s ss ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    obtain ⟨b₁, b₂, rfl, hb1, hb2⟩ := ih hb
    exact ⟨a ++ b₁, b₂, by simp [List.append_assoc], ⟨a, b₁, rfl, ha, hb1⟩, hb2⟩

private theorem semList_term {T N : Type} {SemSym : Symbol T N → List T → Prop}
    (hterm : ∀ a v, SemSym (Symbol.terminal a) v ↔ v = [a])
    (w v : List T) : SemList SemSym (w.map Symbol.terminal) v ↔ v = w := by
  induction w generalizing v with
  | nil => rfl
  | cons b bs ih =>
    constructor
    · rintro ⟨v₁, v₂, rfl, h1, h2⟩
      rw [(hterm b v₁).mp h1, (ih v₂).mp h2]; rfl
    · rintro rfl
      exact ⟨[b], bs, rfl, (hterm b [b]).mpr rfl, (ih bs).mpr rfl⟩

private theorem semList_derives_sound {T : Type} {g : ContextFreeGrammar T}
    {SemSym : Symbol T g.NT → List T → Prop}
    (hrule : ∀ r ∈ g.rules, ∀ v : List T, SemList SemSym r.output v →
      SemSym (Symbol.nonterminal r.input) v) :
    ∀ {s₁ s₂ : List (Symbol T g.NT)}, g.Derives s₁ s₂ →
      ∀ v : List T, SemList SemSym s₂ v → SemList SemSym s₁ v := by
  have hprod : ∀ {u₁ u₂ : List (Symbol T g.NT)}, g.Produces u₁ u₂ →
      ∀ v : List T, SemList SemSym u₂ v → SemList SemSym u₁ v := by
    rintro u₁ u₂ ⟨r, hr, hrew⟩ v hv
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    obtain ⟨vpq, vq, rfl, hvpq, hvq⟩ := semList_split hv
    obtain ⟨vp, vr, rfl, hvp, hvr⟩ := semList_split hvpq
    refine semList_append (semList_append hvp ?_) hvq
    exact ⟨vr, [], by simp, hrule r hr vr hvr, rfl⟩
  intro s₁ s₂ hd
  induction hd with
  | refl => exact fun _ hv => hv
  | tail _ hstep ih => exact fun v hv => ih v (hprod hstep v hv)

-- Helper splitting lemmas for input-normalized `a`-transducers (used for both `CFL` and `LinearCFL`).
private theorem run_cons_of_inNormalized {α β : Type} {M : ATransducer α β}
    (hnorm : IsInNormalized M) {q₁ q₂ : M.Q} {a : α} {u : List α} {v : List β}
    (hr : M.Run q₁ q₂ (a :: u) v) :
    ∃ (q₁' q₁'' : M.Q) (v_pre v_a v_rest : List β),
      v = v_pre ++ v_a ++ v_rest ∧
      M.Run q₁ q₁' [] v_pre ∧
      ⟨q₁', [a], v_a, q₁''⟩ ∈ M.trans ∧
      M.Run q₁'' q₂ u v_rest := by
  generalize hu : a :: u = w at hr
  induction hr generalizing a u with
  | nil _ => cases hu
  | @step q₁ qm q₃ a₁ a₂ v₁ v₂ ht hrest ih =>
    have hlen : a₁.length ≤ 1 := hnorm ⟨q₁, a₁, v₁, qm⟩ ht
    cases a₁ with
    | nil =>
      simp only [List.nil_append] at hu
      obtain ⟨q₁', q₁'', vp, va, vr, rfl, hpre, hta, hrst⟩ := ih hu
      refine ⟨q₁', q₁'', v₁ ++ vp, va, vr, by simp [List.append_assoc], ?_, hta, hrst⟩
      simpa using ATransducer.Run.step ht hpre
    | cons c cs =>
      cases cs with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [List.singleton_append, List.cons.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨q₁, qm, [], v₁, v₂, by simp, ATransducer.Run.nil q₁, ht, hrest⟩

private theorem run_append_singleton_of_inNormalized {α β : Type} {M : ATransducer α β}
    (hnorm : IsInNormalized M) {q₁ q₂ : M.Q} {u : List α} {b : α} {v : List β}
    (hr : M.Run q₁ q₂ (u ++ [b]) v) :
    ∃ (q₂' q₂'' : M.Q) (v_rest v_b v_suf : List β),
      v = v_rest ++ v_b ++ v_suf ∧
      M.Run q₁ q₂' u v_rest ∧
      ⟨q₂', [b], v_b, q₂''⟩ ∈ M.trans ∧
      M.Run q₂'' q₂ [] v_suf := by
  obtain ⟨qm, v₁, v₂, rfl, h1, h2⟩ := run_split_append_of_inNormalized hnorm hr
  obtain ⟨q₂', q₂'', vp, vb, vs, rfl, hpre, htb, hsuf⟩ := run_cons_of_inNormalized hnorm h2
  refine ⟨q₂', q₂'', v₁ ++ vp, vb, vs, by simp [List.append_assoc], ?_, htb, hsuf⟩
  simpa using h1.trans hpre

-- Shared semantic predicate for the transducer-intersection CFGs (`dyck2Lang` and `linearDyck2Lang`).
private def TransSemSym {β : Type} (N : ATransducer Dyck2Sym β) (L : Language Dyck2Sym) :
    Symbol β (Option (N.Q × N.Q)) → List β → Prop
  | Symbol.terminal b, v => v = [b]
  | Symbol.nonterminal none, v => v ∈ N.transduce L
  | Symbol.nonterminal (some (q₁, q₂)), v => ∃ u ∈ L, N.Run q₁ q₂ u v

/-- Every `a`-transducer image of `dyck2Lang` is context-free (`aTransducer_dyck2_isContextFree`). -/
theorem aTransducer_dyck2_isContextFree {β : Type} (M : ATransducer Dyck2Sym β) :
    (M.transduce dyck2Lang).IsContextFree := by
  classical
  let N := normalizeIn M
  have hnorm : IsInNormalized N := normalizeIn_isInNormalized M
  let NT := Option (N.Q × N.Q)
  let startRules : Finset (ContextFreeRule β NT) :=
    ((Finset.univ : Finset N.Q).filter (fun q => N.accept q = true)).image
      (fun q => ⟨none, [Symbol.nonterminal (some (N.start, q))]⟩)
  let nilRules : Finset (ContextFreeRule β NT) :=
    (Finset.univ : Finset N.Q).image (fun q => ⟨some (q, q), []⟩)
  let epsRules : Finset (ContextFreeRule β NT) :=
    (N.trans.toFinset.filter (fun t => t.inp = [])).image
      (fun t => ⟨some (t.src, t.dst), t.out.map Symbol.terminal⟩)
  let compRules : Finset (ContextFreeRule β NT) :=
    ((Finset.univ : Finset N.Q) ×ˢ (Finset.univ : Finset N.Q) ×ˢ (Finset.univ : Finset N.Q)).image
      (fun q => ⟨some (q.1, q.2.2),
        [Symbol.nonterminal (some (q.1, q.2.1)), Symbol.nonterminal (some (q.2.1, q.2.2))]⟩)
  let wrap0Rules : Finset (ContextFreeRule β NT) :=
    ((N.trans.toFinset.filter (fun t => t.inp = [Dyck2Sym.l0])) ×ˢ
      (N.trans.toFinset.filter (fun t => t.inp = [Dyck2Sym.r0]))).image
      (fun tt => ⟨some (tt.1.src, tt.2.dst),
        tt.1.out.map Symbol.terminal ++ [Symbol.nonterminal (some (tt.1.dst, tt.2.src))] ++
          tt.2.out.map Symbol.terminal⟩)
  let wrap1Rules : Finset (ContextFreeRule β NT) :=
    ((N.trans.toFinset.filter (fun t => t.inp = [Dyck2Sym.l1])) ×ˢ
      (N.trans.toFinset.filter (fun t => t.inp = [Dyck2Sym.r1]))).image
      (fun tt => ⟨some (tt.1.src, tt.2.dst),
        tt.1.out.map Symbol.terminal ++ [Symbol.nonterminal (some (tt.1.dst, tt.2.src))] ++
          tt.2.out.map Symbol.terminal⟩)
  let g : ContextFreeGrammar β :=
    { NT := NT
      initial := none
      rules := startRules ∪ nilRules ∪ epsRules ∪ compRules ∪ wrap0Rules ∪ wrap1Rules }
  -- Semantic interpretation of a sentential form of `g`.
  let SemSym := TransSemSym N dyck2Lang
  have hterm : ∀ a v, SemSym (Symbol.terminal a) v ↔ v = [a] := fun _ _ => Iff.rfl
  -- Soundness of a single rule application.
  have hrule_sound : ∀ r ∈ g.rules, ∀ v : List β, SemList SemSym r.output v →
      SemSym (Symbol.nonterminal r.input) v := by
    intro r hr v hv
    simp only [g, Finset.mem_union] at hr
    rcases hr with (((((hStart | hNil) | hEps) | hComp) | hW0) | hW1)
    · obtain ⟨qf, hqf, rfl⟩ := Finset.mem_image.mp hStart
      have hacc : N.accept qf = true := (Finset.mem_filter.mp hqf).2
      obtain ⟨v₁, v₂, rfl, ⟨u, hu, hrun⟩, hv2⟩ := hv
      have hv2nil : v₂ = [] := hv2
      subst hv2nil
      exact ⟨u, hu, qf, hacc, by simpa using hrun⟩
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hNil
      have hvnil : v = [] := hv
      subst hvnil
      exact ⟨[], IsDyck2.nil, ATransducer.Run.nil q⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hEps
      obtain ⟨ht_mem, ht_inp⟩ := Finset.mem_filter.mp ht
      have hveq : v = t.out := (semList_term hterm t.out v).mp hv
      subst hveq
      refine ⟨[], IsDyck2.nil, ?_⟩
      rw [← ht_inp]
      exact ATransducer.Run.single (List.mem_toFinset.mp ht_mem)
    · obtain ⟨⟨q₁, qm, q₂⟩, _, rfl⟩ := Finset.mem_image.mp hComp
      obtain ⟨v₁, v23, rfl, ⟨u₁, hu₁, hr₁⟩, ⟨v₂, v₃, rfl, ⟨u₂, hu₂, hr₂⟩, hv3⟩⟩ := hv
      have hv3nil : v₃ = [] := hv3
      subst hv3nil
      refine ⟨u₁ ++ u₂, IsDyck2.append hu₁ hu₂, ?_⟩
      simpa using hr₁.trans hr₂
    · obtain ⟨⟨t₁, t₂⟩, htt, rfl⟩ := Finset.mem_image.mp hW0
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp htt
      obtain ⟨ht1m, ht1i⟩ := Finset.mem_filter.mp ht1
      obtain ⟨ht2m, ht2i⟩ := Finset.mem_filter.mp ht2
      obtain ⟨v12, v3, rfl, hv12, hv3⟩ := semList_split hv
      obtain ⟨v1, v2, rfl, hv1, hv2⟩ := semList_split hv12
      have hv1eq : v1 = t₁.out := (semList_term hterm t₁.out v1).mp hv1
      have hv3eq : v3 = t₂.out := (semList_term hterm t₂.out v3).mp hv3
      obtain ⟨v2a, v2b, rfl, ⟨u, hu, hru⟩, hv2b⟩ := hv2
      have hv2bnil : v2b = [] := hv2b
      subst hv1eq; subst hv3eq; subst hv2bnil
      refine ⟨Dyck2Sym.l0 :: u ++ [Dyck2Sym.r0], IsDyck2.wrap0 hu, ?_⟩
      have hr1 : N.Run t₁.src t₁.dst [Dyck2Sym.l0] t₁.out := by
        rw [← ht1i]; exact ATransducer.Run.single (List.mem_toFinset.mp ht1m)
      have hr2 : N.Run t₂.src t₂.dst [Dyck2Sym.r0] t₂.out := by
        rw [← ht2i]; exact ATransducer.Run.single (List.mem_toFinset.mp ht2m)
      simpa [List.append_assoc] using (hr1.trans hru).trans hr2
    · obtain ⟨⟨t₁, t₂⟩, htt, rfl⟩ := Finset.mem_image.mp hW1
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp htt
      obtain ⟨ht1m, ht1i⟩ := Finset.mem_filter.mp ht1
      obtain ⟨ht2m, ht2i⟩ := Finset.mem_filter.mp ht2
      obtain ⟨v12, v3, rfl, hv12, hv3⟩ := semList_split hv
      obtain ⟨v1, v2, rfl, hv1, hv2⟩ := semList_split hv12
      have hv1eq : v1 = t₁.out := (semList_term hterm t₁.out v1).mp hv1
      have hv3eq : v3 = t₂.out := (semList_term hterm t₂.out v3).mp hv3
      obtain ⟨v2a, v2b, rfl, ⟨u, hu, hru⟩, hv2b⟩ := hv2
      have hv2bnil : v2b = [] := hv2b
      subst hv1eq; subst hv3eq; subst hv2bnil
      refine ⟨Dyck2Sym.l1 :: u ++ [Dyck2Sym.r1], IsDyck2.wrap1 hu, ?_⟩
      have hr1 : N.Run t₁.src t₁.dst [Dyck2Sym.l1] t₁.out := by
        rw [← ht1i]; exact ATransducer.Run.single (List.mem_toFinset.mp ht1m)
      have hr2 : N.Run t₂.src t₂.dst [Dyck2Sym.r1] t₂.out := by
        rw [← ht2i]; exact ATransducer.Run.single (List.mem_toFinset.mp ht2m)
      simpa [List.append_assoc] using (hr1.trans hru).trans hr2
  -- Helper derivation constructors for completeness.
  have hder_nil : ∀ q : N.Q, g.Derives [Symbol.nonterminal (some (q, q))] [] := by
    intro q
    have hr : (⟨some (q, q), []⟩ : ContextFreeRule β NT) ∈ g.rules := by
      simp only [g, Finset.mem_union]
      left; left; left; left; right
      exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
    exact ContextFreeGrammar.Produces.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
  have hder_comp : ∀ q₁ qm q₂ : N.Q,
      g.Derives [Symbol.nonterminal (some (q₁, q₂))]
        [Symbol.nonterminal (some (q₁, qm)), Symbol.nonterminal (some (qm, q₂))] := by
    intro q₁ qm q₂
    have hr : (⟨some (q₁, q₂),
        [Symbol.nonterminal (some (q₁, qm)), Symbol.nonterminal (some (qm, q₂))]⟩ :
          ContextFreeRule β NT) ∈ g.rules := by
      simp only [g, Finset.mem_union]
      left; left; right
      exact Finset.mem_image.mpr ⟨(q₁, qm, q₂), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, rfl⟩
    exact ContextFreeGrammar.Produces.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
  have hder_trans : ∀ {q₁ qm q₂ : N.Q} {v₁ v₂ : List β},
      g.Derives [Symbol.nonterminal (some (q₁, qm))] (v₁.map Symbol.terminal) →
      g.Derives [Symbol.nonterminal (some (qm, q₂))] (v₂.map Symbol.terminal) →
      g.Derives [Symbol.nonterminal (some (q₁, q₂))] ((v₁ ++ v₂).map Symbol.terminal) := by
    intro q₁ qm q₂ v₁ v₂ h1 h2
    rw [List.map_append]
    have step1 := (hder_comp q₁ qm q₂).trans (h1.append_right [Symbol.nonterminal (some (qm, q₂))])
    exact step1.trans (h2.append_left (v₁.map Symbol.terminal))
  have hder_eps : ∀ {q₁ q₂ : N.Q} {v : List β}, N.Run q₁ q₂ [] v →
      g.Derives [Symbol.nonterminal (some (q₁, q₂))] (v.map Symbol.terminal) := by
    intro q₁ q₂ v hr
    generalize hu : ([] : List Dyck2Sym) = u at hr
    induction hr with
    | nil q => exact hder_nil q
    | @step q₁ qm q₃ u₁ u₂ v₁ v₂ ht _ ih =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hu.symm
      have hr_mem : (⟨some (q₁, qm), v₁.map Symbol.terminal⟩ : ContextFreeRule β NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]
        left; left; left; right
        exact Finset.mem_image.mpr ⟨⟨q₁, [], v₁, qm⟩,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, rfl⟩, rfl⟩
      have h1 : g.Derives [Symbol.nonterminal (some (q₁, qm))] (v₁.map Symbol.terminal) :=
        ContextFreeGrammar.Produces.single ⟨_, hr_mem, ContextFreeRule.Rewrites.input_output⟩
      exact hder_trans h1 (ih rfl)
  have hcomplete_dyck : ∀ {u : List Dyck2Sym}, IsDyck2 u →
      ∀ {q₁ q₂ : N.Q} {v : List β}, N.Run q₁ q₂ u v →
        g.Derives [Symbol.nonterminal (some (q₁, q₂))] (v.map Symbol.terminal) := by
    intro u hu
    induction hu with
    | nil => intro q₁ q₂ v hr; exact hder_eps hr
    | @append u₁ u₂ _ _ ih1 ih2 =>
      intro q₁ q₂ v hr
      obtain ⟨qm, v₁, v₂, rfl, h1, h2⟩ := run_split_append_of_inNormalized hnorm hr
      exact hder_trans (ih1 h1) (ih2 h2)
    | @wrap0 u' _ ih =>
      intro q₁ q₂ v hr
      obtain ⟨qa, qb, v_pre, v_l, v_midr, rfl, hpre, htl, hmidr⟩ :=
        run_cons_of_inNormalized hnorm hr
      obtain ⟨qc, qd, v_mid, v_r, v_suf, rfl, hmid, htr, hsuf⟩ :=
        run_append_singleton_of_inNormalized hnorm hmidr
      have hr_w : (⟨some (qa, qd),
          v_l.map Symbol.terminal ++ [Symbol.nonterminal (some (qb, qc))] ++
            v_r.map Symbol.terminal⟩ : ContextFreeRule β NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]
        left; right
        refine Finset.mem_image.mpr ⟨(⟨qa, [Dyck2Sym.l0], v_l, qb⟩, ⟨qc, [Dyck2Sym.r0], v_r, qd⟩),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htl, rfl⟩,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htr, rfl⟩⟩, rfl⟩
      have hmid_der := ih hmid
      have hwrap_der : g.Derives [Symbol.nonterminal (some (qa, qd))]
          ((v_l ++ v_mid ++ v_r).map Symbol.terminal) := by
        have hstep1 : g.Derives [Symbol.nonterminal (some (qa, qd))]
            (v_l.map Symbol.terminal ++ [Symbol.nonterminal (some (qb, qc))] ++
              v_r.map Symbol.terminal) :=
          ContextFreeGrammar.Produces.single ⟨_, hr_w, ContextFreeRule.Rewrites.input_output⟩
        have hstep2 := (hmid_der.append_left (v_l.map Symbol.terminal)).append_right
          (v_r.map Symbol.terminal)
        simpa [List.map_append, List.append_assoc] using hstep1.trans hstep2
      have hcomb := hder_trans (hder_eps hpre) (hder_trans hwrap_der (hder_eps hsuf))
      simpa [List.append_assoc] using hcomb
    | @wrap1 u' _ ih =>
      intro q₁ q₂ v hr
      obtain ⟨qa, qb, v_pre, v_l, v_midr, rfl, hpre, htl, hmidr⟩ :=
        run_cons_of_inNormalized hnorm hr
      obtain ⟨qc, qd, v_mid, v_r, v_suf, rfl, hmid, htr, hsuf⟩ :=
        run_append_singleton_of_inNormalized hnorm hmidr
      have hr_w : (⟨some (qa, qd),
          v_l.map Symbol.terminal ++ [Symbol.nonterminal (some (qb, qc))] ++
            v_r.map Symbol.terminal⟩ : ContextFreeRule β NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]
        right
        refine Finset.mem_image.mpr ⟨(⟨qa, [Dyck2Sym.l1], v_l, qb⟩, ⟨qc, [Dyck2Sym.r1], v_r, qd⟩),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htl, rfl⟩,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htr, rfl⟩⟩, rfl⟩
      have hmid_der := ih hmid
      have hwrap_der : g.Derives [Symbol.nonterminal (some (qa, qd))]
          ((v_l ++ v_mid ++ v_r).map Symbol.terminal) := by
        have hstep1 : g.Derives [Symbol.nonterminal (some (qa, qd))]
            (v_l.map Symbol.terminal ++ [Symbol.nonterminal (some (qb, qc))] ++
              v_r.map Symbol.terminal) :=
          ContextFreeGrammar.Produces.single ⟨_, hr_w, ContextFreeRule.Rewrites.input_output⟩
        have hstep2 := (hmid_der.append_left (v_l.map Symbol.terminal)).append_right
          (v_r.map Symbol.terminal)
        simpa [List.map_append, List.append_assoc] using hstep1.trans hstep2
      have hcomb := hder_trans (hder_eps hpre) (hder_trans hwrap_der (hder_eps hsuf))
      simpa [List.append_assoc] using hcomb
  refine ⟨g, ?_⟩
  rw [← normalizeIn_transduce M dyck2Lang]
  ext v
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro hd
    have hsem := semList_derives_sound (g := g) hrule_sound hd v ((semList_term hterm v v).mpr rfl)
    obtain ⟨v₁, v₂, rfl, h1, h2⟩ := hsem
    have hv2 : v₂ = [] := h2
    subst hv2
    simpa [SemSym, TransSemSym, g] using h1
  · rintro ⟨u, hu, qf, hacc, hrun⟩
    have hr_st : (⟨none, [Symbol.nonterminal (some (N.start, qf))]⟩ :
        ContextFreeRule β NT) ∈ g.rules := by
      simp only [g, Finset.mem_union]
      left; left; left; left; left
      exact Finset.mem_image.mpr ⟨qf, Finset.mem_filter.mpr ⟨Finset.mem_univ qf, hacc⟩, rfl⟩
    have h1 : g.Derives [Symbol.nonterminal none] [Symbol.nonterminal (some (N.start, qf))] :=
      ContextFreeGrammar.Produces.single ⟨_, hr_st, ContextFreeRule.Rewrites.input_output⟩
    exact h1.trans (hcomplete_dyck hu hrun)

/-- Generic `n`-bracket Dyck language `dyckN n` over `Bracket (Fin n)`. -/
def dyckN (n : ℕ) : Language (Bracket (Fin n)) :=
  { w | stackReduce [] w = some [] }

/-- Unary-delimited bracket encoding of `Fin n` brackets into `Dyck2Sym`:
`open_ i ↦ [l0] ++ replicate i l1 ++ [l0]`, `close i ↦ [r0] ++ replicate i r1 ++ [r0]`. -/
def encodeDyckN (n : ℕ) : Bracket (Fin n) → List Dyck2Sym
  | Bracket.open_ i => [Dyck2Sym.l0] ++ List.replicate i.1 Dyck2Sym.l1 ++ [Dyck2Sym.l0]
  | Bracket.close i => [Dyck2Sym.r0] ++ List.replicate i.1 Dyck2Sym.r1 ++ [Dyck2Sym.r0]

-- Stack image of a `Fin n` stack under `encodeDyckN`.
private def encodeStack (n : ℕ) : List (Fin n) → List Bool
  | [] => []
  | i :: st => (false :: List.replicate i.1 true ++ [false]) ++ encodeStack n st

-- Pushing `encodeDyckN (open_ i)` prepends `false :: replicate i true ++ [false]` to the stack.
private theorem stackReduce_encodeOpen (n : ℕ) (i : Fin n) (st : List Bool) :
    stackReduce st ((encodeDyckN n (Bracket.open_ i)).map dyck2ToBracket) =
      some ((false :: List.replicate i.1 true ++ [false]) ++ st) := by
  have hrep : ∀ (k : ℕ) (s : List Bool),
      stackReduce s ((List.replicate k Dyck2Sym.l1).map dyck2ToBracket) =
        some (List.replicate k true ++ s) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      simp only [List.replicate_succ, List.map_cons, dyck2ToBracket, stackReduce, ih,
        List.cons_append]
      have hrep1 : List.replicate k true ++ [true] = true :: List.replicate k true := by
        rw [← List.replicate_succ', List.replicate_succ]
      simpa [List.append_assoc] using congr_arg (fun l => some (l ++ s)) hrep1
  simp only [encodeDyckN, List.map_append, List.map_cons, List.map_nil, dyck2ToBracket,
    List.cons_append]
  change stackReduce (false :: st)
    ((List.replicate i.1 Dyck2Sym.l1).map dyck2ToBracket ++ [Bracket.open_ false]) = _
  rw [stackReduce_append (false :: st) (List.replicate i.1 true ++ false :: st) _ _ (hrep i.1 _)]
  simp [stackReduce, List.append_assoc]

-- Popping `encodeDyckN (close j)` on `encodeStack n st` matches iff `st = j :: st'`.
private theorem stackReduce_encodeClose (n : ℕ) (j : Fin n) (st : List (Fin n)) :
    stackReduce (encodeStack n st) ((encodeDyckN n (Bracket.close j)).map dyck2ToBracket) =
      match st with
      | [] => none
      | i :: rest => if i = j then some (encodeStack n rest) else none := by
  have hpop : ∀ (k m : ℕ) (s : List Bool),
      stackReduce (List.replicate m true ++ false :: s)
        ((List.replicate k Dyck2Sym.r1).map dyck2ToBracket) =
        if k ≤ m then some (List.replicate (m - k) true ++ false :: s) else none := by
    intro k
    induction k with
    | zero => intro m s; simp [stackReduce]
    | succ k ih =>
      intro m s
      cases m with
      | zero => simp [List.replicate_succ, dyck2ToBracket, stackReduce]
      | succ m =>
        simp only [List.replicate_succ, List.cons_append, List.map_cons, dyck2ToBracket,
          stackReduce, ite_true]
        rw [ih m s]
        by_cases hkm : k ≤ m
        · have hk1 : k + 1 ≤ m + 1 := Nat.succ_le_succ hkm
          simp [hkm, hk1, Nat.succ_sub_succ]
        · have hk1 : ¬ (k + 1 ≤ m + 1) := by omega
          simp [hkm, hk1]
  cases st with
  | nil => simp [encodeStack, encodeDyckN, dyck2ToBracket, stackReduce]
  | cons i rest =>
    simp only [encodeStack, encodeDyckN, List.map_append, List.map_cons, List.map_nil,
      dyck2ToBracket, List.cons_append, List.append_assoc]
    change (if (false : Bool) = false then
      stackReduce (List.replicate i.1 true ++ false :: encodeStack n rest)
        ((List.replicate j.1 Dyck2Sym.r1).map dyck2ToBracket ++ [Bracket.close false]) else none) = _
    simp only [ite_true]
    have hp := hpop j.1 i.1 (encodeStack n rest)
    by_cases hle : j.1 ≤ i.1
    · rw [stackReduce_append _ (List.replicate (i.1 - j.1) true ++ false :: encodeStack n rest) _ _
        (by simpa [hle] using hp)]
      cases hdiff : i.1 - j.1 with
      | zero =>
        have hij : i = j := Fin.ext (by omega)
        simp [hij, stackReduce]
      | succ d =>
        have hne : i ≠ j := fun h => by subst h; omega
        simp [hne, List.replicate_succ, stackReduce]
    · have hne : i ≠ j := fun h => by subst h; omega
      have hnone : stackReduce (List.replicate i.1 true ++ false :: encodeStack n rest)
          ((List.replicate j.1 Dyck2Sym.r1).map dyck2ToBracket) = none := by
        simpa [hle] using hp
      have hfail : ∀ (xs ys : List (Bracket Bool)) (s : List Bool),
          stackReduce s xs = none → stackReduce s (xs ++ ys) = none := by
        intro xs
        induction xs with
        | nil => intro _ s h; simp [stackReduce] at h
        | cons b bs ihx =>
          intro ys s h
          cases b with
          | open_ x => exact ihx ys (x :: s) h
          | close x =>
            cases s with
            | nil => rfl
            | cons y ys' =>
              simp only [List.cons_append, stackReduce] at h ⊢
              split_ifs at h ⊢ with hyx
              · exact ihx ys ys' h
              · rfl
      rw [hfail _ _ _ hnone]
      simp [hne]

/-- **Dyck Reduction Theorem (`dyckN_eq_invHom_dyck2`):**
Every `n`-bracket Dyck language reduces to the 2-bracket Dyck language `dyck2Lang` via a
single inverse homomorphism `invHom (encodeDyckN n) dyck2Lang`. -/
theorem dyckN_eq_invHom_dyck2 (n : ℕ) :
    dyckN n = invHom (encodeDyckN n) dyck2Lang := by
  have hsim : ∀ (w : List (Bracket (Fin n))) (st : List (Fin n)),
      stackReduce (encodeStack n st) ((homWord (encodeDyckN n) w).map dyck2ToBracket) =
        (stackReduce st w).map (encodeStack n) := by
    intro w
    induction w with
    | nil => intro st; rfl
    | cons b ws ih =>
      intro st
      simp only [homWord_cons, List.map_append]
      cases b with
      | open_ i =>
        have h1 := stackReduce_encodeOpen n i (encodeStack n st)
        rw [stackReduce_append _ _ _ _ h1]
        exact ih (i :: st)
      | close j =>
        have h1 := stackReduce_encodeClose n j st
        cases st with
        | nil =>
          have hfail : ∀ (xs ys : List (Bracket Bool)) (s : List Bool),
              stackReduce s xs = none → stackReduce s (xs ++ ys) = none := by
            intro xs
            induction xs with
            | nil => intro _ s h; simp [stackReduce] at h
            | cons c cs ihx =>
              intro ys s h
              cases c with
              | open_ x => exact ihx ys (x :: s) h
              | close x =>
                cases s with
                | nil => rfl
                | cons y ys' =>
                  simp only [List.cons_append, stackReduce] at h ⊢
                  split_ifs at h ⊢ with hyx
                  · exact ihx ys ys' h
                  · rfl
          exact hfail _ _ _ h1
        | cons i rest =>
          by_cases hij : i = j
          · subst hij
            rw [stackReduce_append _ (encodeStack n rest) _ _ (by simpa using h1)]
            simpa [stackReduce] using ih rest
          · have hnone : stackReduce (encodeStack n (i :: rest))
                ((encodeDyckN n (Bracket.close j)).map dyck2ToBracket) = none := by
              simpa [hij] using h1
            have hfail : ∀ (xs ys : List (Bracket Bool)) (s : List Bool),
                stackReduce s xs = none → stackReduce s (xs ++ ys) = none := by
              intro xs
              induction xs with
              | nil => intro _ s h; simp [stackReduce] at h
              | cons c cs ihx =>
                intro ys s h
                cases c with
                | open_ x => exact ihx ys (x :: s) h
                | close x =>
                  cases s with
                  | nil => rfl
                  | cons y ys' =>
                    simp only [List.cons_append, stackReduce] at h ⊢
                    split_ifs at h ⊢ with hyx
                    · exact ihx ys ys' h
                    · rfl
            rw [hfail _ _ _ hnone]
            simp [stackReduce, hij]
  ext w
  rw [mem_invHom, mem_dyck2Lang_iff_stackReduce]
  change stackReduce [] w = some [] ↔ _
  rw [show ([] : List Bool) = encodeStack n [] from rfl, hsim w []]
  cases hr : stackReduce [] w with
  | none => simp
  | some st =>
    simp only [Option.map_some, Option.some.injEq]
    cases st with
    | nil => simp [encodeStack]
    | cons i rest => simp [encodeStack]

/-- **Chomsky–Schützenberger Factorization (`cfl_in_principalFullTrio_dyck2`):**
Every context-free language over a finite alphabet belongs to `principalFullTrio dyck2Lang`. -/
theorem cfl_in_principalFullTrio_dyck2 {α : Type} [Fintype α] {L : Language α}
    (hL : L.IsContextFree) : principalFullTrio dyck2Lang L := by
  classical
  obtain ⟨g, rfl⟩ := hL
  -- Collect the finite set of active symbols (terminals + nonterminals appearing in `g`).
  let activeSyms : Finset (Symbol α g.NT) :=
    insert (Symbol.nonterminal g.initial)
      ((Finset.univ : Finset α).image Symbol.terminal ∪
        g.rules.biUnion (fun r => insert (Symbol.nonterminal r.input) r.output.toFinset))
  let n := activeSyms.card
  have hn_pos : 0 < n := Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩
  let e : activeSyms ≃ Fin n := activeSyms.equivFin
  let symIdx (s : Symbol α g.NT) : Fin n :=
    if h : s ∈ activeSyms then e ⟨s, h⟩ else ⟨0, hn_pos⟩
  have hinit_mem : Symbol.nonterminal g.initial ∈ activeSyms := Finset.mem_insert_self _ _
  have hterm_mem : ∀ a : α, Symbol.terminal a ∈ activeSyms := fun a =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
  have hrule_in_mem : ∀ r ∈ g.rules, Symbol.nonterminal r.input ∈ activeSyms := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩))
  have hrule_out_mem : ∀ r ∈ g.rules, ∀ s ∈ r.output, s ∈ activeSyms := fun r hr s hs =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hs)⟩))
  have hsymIdx_inj : ∀ {x y : Symbol α g.NT}, x ∈ activeSyms → y ∈ activeSyms →
      symIdx x = symIdx y → x = y := by
    intro x y hx hy heq
    simp only [symIdx, hx, hy, dite_true] at heq
    exact congr_arg Subtype.val (e.injective heq)
  -- Token alphabet: `none` = start push, `some (inl r)` = rule step, `some (inr a)` = terminal pop.
  let Tok := Option (g.rules ⊕ α)
  let hDyck : Tok → List (Bracket (Fin n)) := fun tok =>
    match tok with
    | none => [Bracket.open_ (symIdx (Symbol.nonterminal g.initial))]
    | some (Sum.inl r) =>
      Bracket.close (symIdx (Symbol.nonterminal r.1.input)) ::
        (r.1.output.reverse.map (fun s => Bracket.open_ (symIdx s)))
    | some (Sum.inr a) => [Bracket.close (symIdx (Symbol.terminal a))]
  let hOut : Tok → List α := fun tok =>
    match tok with
    | none => []
    | some (Sum.inl _) => []
    | some (Sum.inr a) => [a]
  -- Regular language `R`: words starting with `none` followed by `some _` tokens only.
  let RDFA : DFA Tok (Fin 3) :=
    { step := fun q tok => match q.1, tok with
        | 0, none => ⟨1, by omega⟩
        | 1, some _ => ⟨1, by omega⟩
        | _, _ => ⟨2, by omega⟩
      start := ⟨0, by omega⟩
      accept := {⟨1, by omega⟩} }
  let R : Language Tok := RDFA.accepts
  have hR : R.IsRegular := ⟨Fin 3, inferInstance, RDFA, rfl⟩
  have hRDFA_dead : ∀ ts : List Tok, RDFA.evalFrom ⟨2, by omega⟩ ts = ⟨2, by omega⟩ := by
    intro ts; induction ts with | nil => rfl | cons _ _ ih => exact ih
  have hRDFA_1 : ∀ ts : List Tok,
      RDFA.evalFrom ⟨1, by omega⟩ ts = ⟨1, by omega⟩ ↔ ∀ t ∈ ts, t ≠ none := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [DFA.evalFrom_cons]
      cases t with
      | none =>
        have hstep : RDFA.step ⟨1, by omega⟩ none = ⟨2, by omega⟩ := rfl
        rw [hstep, hRDFA_dead]
        simp
      | some x =>
        have hstep : RDFA.step ⟨1, by omega⟩ (some x) = ⟨1, by omega⟩ := rfl
        rw [hstep, ih]
        simp
  have hR_iff : ∀ ts : List Tok,
      ts ∈ R ↔ ∃ ts' : List (g.rules ⊕ α), ts = none :: ts'.map some := by
    intro ts
    change RDFA.evalFrom ⟨0, by omega⟩ ts = ⟨1, by omega⟩ ↔ _
    cases ts with
    | nil => simp [DFA.evalFrom_nil]
    | cons t ts =>
      rw [DFA.evalFrom_cons]
      cases t with
      | none =>
        have hstep : RDFA.step ⟨0, by omega⟩ none = ⟨1, by omega⟩ := rfl
        rw [hstep, hRDFA_1]
        constructor
        · intro hall
          have hex : ∀ s : List Tok, (∀ t ∈ s, t ≠ none) → ∃ s' : List (g.rules ⊕ α), s = s'.map some := by
            intro s
            induction s with
            | nil => intro _; exact ⟨[], rfl⟩
            | cons x xs ihs =>
              intro hx
              cases x with
              | none => exact absurd rfl (hx none List.mem_cons_self)
              | some y =>
                obtain ⟨xs', rfl⟩ := ihs (fun t ht => hx t (List.mem_cons_of_mem _ ht))
                exact ⟨y :: xs', rfl⟩
          obtain ⟨ts', rfl⟩ := hex ts hall
          exact ⟨ts', rfl⟩
        · rintro ⟨ts', heq⟩
          have htail : ts = ts'.map some := (List.cons.inj heq).2
          subst htail
          intro t ht
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp ht
          simp
      | some x =>
        have hstep : RDFA.step ⟨0, by omega⟩ (some x) = ⟨2, by omega⟩ := rfl
        rw [hstep, hRDFA_dead]
        simp
  -- Pushing `xs.reverse.map (Bracket.open_ ∘ symIdx)` prepends `xs.map symIdx` onto `st`.
  have hpush_rev : ∀ (xs : List (Symbol α g.NT)) (st : List (Fin n)),
      stackReduce st (xs.reverse.map (fun s => Bracket.open_ (symIdx s))) =
      some (xs.map symIdx ++ st) := by
    intro xs
    induction xs with
    | nil => intro st; rfl
    | cons x xs ih =>
      intro st
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [stackReduce_append st (xs.map symIdx ++ st) _ _ (ih st)]
      rfl
  -- Soundness: any token sequence reducing `s.map symIdx` to `[]` gives `g.Derives s (w.map .terminal)`.
  have hsound_tok : ∀ (ts : List (g.rules ⊕ α)) (s : List (Symbol α g.NT)),
      (∀ x ∈ s, x ∈ activeSyms) →
      stackReduce (s.map symIdx) (homWord hDyck (ts.map some)) = some [] →
      g.Derives s ((homWord hOut (ts.map some)).map Symbol.terminal) := by
    intro ts
    induction ts with
    | nil =>
      intro s _ hred
      simp only [List.map_nil, homWord_nil, stackReduce, Option.some.injEq] at hred
      cases s with
      | nil => exact ContextFreeGrammar.Derives.refl []
      | cons _ _ => simp at hred
    | cons tok ts ih =>
      intro s hs hred
      cases tok with
      | inl r =>
        cases s with
        | nil => simp [hDyck, stackReduce] at hred
        | cons x xs =>
          simp only [List.map_cons, homWord_cons, hDyck, List.cons_append, stackReduce] at hred
          split_ifs at hred with hxi
          · have hxeq : x = Symbol.nonterminal r.1.input :=
              hsymIdx_inj (hs x List.mem_cons_self) (hrule_in_mem r.1 r.2) hxi
            subst hxeq
            have hs_next : ∀ y ∈ r.1.output ++ xs, y ∈ activeSyms := fun y hy =>
              (List.mem_append.mp hy).elim (hrule_out_mem r.1 r.2 y)
                (fun h => hs y (List.mem_cons_of_mem _ h))
            rw [stackReduce_append _ _ _ _ (hpush_rev r.1.output (xs.map symIdx)), ← List.map_append] at hred
            have hder_rest := ih (r.1.output ++ xs) hs_next hred
            have hstep : g.Produces (Symbol.nonterminal r.1.input :: xs) (r.1.output ++ xs) :=
              ⟨r.1, r.2, ContextFreeRule.Rewrites.head xs⟩
            simpa [hOut] using hstep.trans_derives hder_rest
      | inr a =>
        cases s with
        | nil => simp [hDyck, stackReduce] at hred
        | cons x xs =>
          simp only [List.map_cons, homWord_cons, hDyck, List.singleton_append, stackReduce] at hred
          split_ifs at hred with hxa
          · have hxeq : x = Symbol.terminal a :=
              hsymIdx_inj (hs x List.mem_cons_self) (hterm_mem a) hxa
            subst hxeq
            have hder_rest := ih xs (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hred
            simpa [hOut] using hder_rest.append_left [Symbol.terminal a]
  -- Splitting lemma for completeness.
  have hsplit_tok : ∀ (ts : List (g.rules ⊕ α)) (s₁ s₂ : List (Symbol α g.NT)),
      (∀ x ∈ s₁, x ∈ activeSyms) →
      stackReduce (s₁.map symIdx ++ s₂.map symIdx) (homWord hDyck (ts.map some)) = some [] →
      ∃ ts₁ ts₂ : List (g.rules ⊕ α), ts = ts₁ ++ ts₂ ∧
        stackReduce (s₁.map symIdx) (homWord hDyck (ts₁.map some)) = some [] ∧
        stackReduce (s₂.map symIdx) (homWord hDyck (ts₂.map some)) = some [] := by
    intro ts
    induction ts with
    | nil =>
      intro s₁ s₂ _ hred
      simp only [List.map_nil, homWord_nil, stackReduce, Option.some.injEq,
        List.append_eq_nil_iff] at hred
      exact ⟨[], [], rfl, by simp [hred.1, stackReduce], by simp [hred.2, stackReduce]⟩
    | cons tok ts ih =>
      intro s₁ s₂ hs₁ hred
      cases s₁ with
      | nil => exact ⟨[], tok :: ts, rfl, rfl, by simpa using hred⟩
      | cons x xs =>
        have hxs : ∀ y ∈ xs, y ∈ activeSyms := fun y hy => hs₁ y (List.mem_cons_of_mem _ hy)
        cases tok with
        | inl r =>
          simp only [List.map_cons, homWord_cons, hDyck, List.cons_append, stackReduce] at hred
          split_ifs at hred with hxi
          · have hxeq : x = Symbol.nonterminal r.1.input :=
              hsymIdx_inj (hs₁ x List.mem_cons_self) (hrule_in_mem r.1 r.2) hxi
            subst hxeq
            have hs_next : ∀ y ∈ r.1.output ++ xs, y ∈ activeSyms := fun y hy =>
              (List.mem_append.mp hy).elim (hrule_out_mem r.1 r.2 y) (hxs y)
            rw [stackReduce_append _ _ _ _ (hpush_rev r.1.output (xs.map symIdx ++ s₂.map symIdx)),
              ← List.append_assoc, ← List.map_append] at hred
            obtain ⟨ts₁, ts₂, rfl, h1, h2⟩ := ih (r.1.output ++ xs) s₂ hs_next hred
            refine ⟨Sum.inl r :: ts₁, ts₂, rfl, ?_, h2⟩
            simp only [List.map_cons, homWord_cons, hDyck, List.cons_append, stackReduce, ite_true]
            rw [stackReduce_append _ _ _ _ (hpush_rev r.1.output (xs.map symIdx)), ← List.map_append]
            exact h1
        | inr a =>
          simp only [List.map_cons, homWord_cons, hDyck, List.cons_append, stackReduce] at hred
          split_ifs at hred with hxa
          · have hxeq : x = Symbol.terminal a :=
              hsymIdx_inj (hs₁ x List.mem_cons_self) (hterm_mem a) hxa
            subst hxeq
            obtain ⟨ts₁, ts₂, rfl, h1, h2⟩ := ih xs s₂ hxs hred
            refine ⟨Sum.inr a :: ts₁, ts₂, rfl, ?_, h2⟩
            simpa [List.map_cons, homWord_cons, hDyck, stackReduce] using h1
  -- Completeness: every derivation `g.Derives s (w.map .terminal)` yields a reducing token list.
  have hcomplete_tok : ∀ {s : List (Symbol α g.NT)} {w : List α},
      g.Derives s (w.map Symbol.terminal) →
      (∀ x ∈ s, x ∈ activeSyms) →
      ∃ ts : List (g.rules ⊕ α),
        stackReduce (s.map symIdx) (homWord hDyck (ts.map some)) = some [] ∧
        homWord hOut (ts.map some) = w := by
    intro s w hd
    induction hd using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _
      have hbase : ∀ u : List α,
          ∃ ts : List (g.rules ⊕ α),
            stackReduce ((u.map Symbol.terminal).map symIdx) (homWord hDyck (ts.map some)) = some [] ∧
            homWord hOut (ts.map some) = u := by
        intro u
        induction u with
        | nil => exact ⟨[], rfl, rfl⟩
        | cons a ws ihw =>
          obtain ⟨ts, hred, hout⟩ := ihw
          refine ⟨Sum.inr a :: ts, ?_, by simp [hOut, hout]⟩
          simpa [List.map_cons, homWord_cons, hDyck, stackReduce] using hred
      exact hbase w
    | @head s₁ s₂ hprod _ ih =>
      intro hs₁
      obtain ⟨r, hr, hrew⟩ := hprod
      obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
      have hp : ∀ x ∈ p, x ∈ activeSyms := fun x hx => hs₁ x (by simp [hx])
      have hq : ∀ x ∈ q, x ∈ activeSyms := fun x hx => hs₁ x (by simp [hx])
      have hs₂ : ∀ x ∈ p ++ r.output ++ q, x ∈ activeSyms := by
        intro x hx
        rcases List.mem_append.mp hx with hpr | hqx
        · rcases List.mem_append.mp hpr with hpx | hrx
          · exact hp x hpx
          · exact hrule_out_mem r hr x hrx
        · exact hq x hqx
      obtain ⟨ts, hred, hout⟩ := ih hs₂
      have hpr_mem : ∀ x ∈ p ++ r.output, x ∈ activeSyms := fun x hx =>
        (List.mem_append.mp hx).elim (hp x) (hrule_out_mem r hr x)
      rw [List.map_append] at hred
      obtain ⟨ts_pr, ts_q, rfl, hred_pr, hred_q⟩ := hsplit_tok ts (p ++ r.output) q hpr_mem hred
      rw [List.map_append] at hred_pr
      obtain ⟨ts_p, ts_r, rfl, hred_p, hred_r⟩ := hsplit_tok ts_pr p r.output hp hred_pr
      refine ⟨ts_p ++ (Sum.inl ⟨r, hr⟩ :: ts_r) ++ ts_q, ?_, ?_⟩
      · simp only [List.map_append, List.map_cons, homWord_append, homWord_cons,
          List.singleton_append, List.append_assoc]
        have hl1 := stackReduce_lift (p.map symIdx) []
          (symIdx (Symbol.nonterminal r.input) :: q.map symIdx) _ hred_p
        rw [stackReduce_append _ _ _ _ hl1]
        simp only [List.nil_append, hDyck, List.cons_append, stackReduce, ite_true]
        rw [stackReduce_append _ _ _ _ (hpush_rev r.output (q.map symIdx))]
        have hl2 := stackReduce_lift (r.output.map symIdx) [] (q.map symIdx) _ hred_r
        rw [stackReduce_append _ _ _ _ hl2]
        simpa [hDyck] using hred_q
      · simpa [List.map_append, homWord_append, hOut] using hout
  -- Assemble the Chomsky–Schützenberger identity `g.language = homImg hOut (invHom hDyck (dyckN n) ⊓ R)`.
  have hCS : g.language = homImg hOut (invHom hDyck (dyckN n) ⊓ R) := by
    ext w
    rw [ContextFreeGrammar.mem_language_iff, mem_homImg]
    constructor
    · intro hd
      have hs0 : ∀ x ∈ [Symbol.nonterminal g.initial], x ∈ activeSyms := fun x hx => by
        simp only [List.mem_singleton] at hx; exact hx ▸ hinit_mem
      obtain ⟨ts, hred, hout⟩ := hcomplete_tok hd hs0
      refine ⟨none :: ts.map some, ⟨?_, (hR_iff _).mpr ⟨ts, rfl⟩⟩, by simpa [hOut] using hout⟩
      change stackReduce [] (homWord hDyck (none :: ts.map some)) = some []
      simpa [homWord_cons, hDyck, stackReduce] using hred
    · rintro ⟨ts, ⟨hdyck, hRmem⟩, rfl⟩
      obtain ⟨ts', rfl⟩ := (hR_iff ts).mp hRmem
      have hs0 : ∀ x ∈ [Symbol.nonterminal g.initial], x ∈ activeSyms := fun x hx => by
        simp only [List.mem_singleton] at hx; exact hx ▸ hinit_mem
      have hdyck' : stackReduce [] (homWord hDyck (none :: ts'.map some)) = some [] := hdyck
      have hred : stackReduce ([Symbol.nonterminal g.initial].map symIdx)
          (homWord hDyck (ts'.map some)) = some [] := by
        simpa [homWord_cons, hDyck, stackReduce] using hdyck'
      simpa [hOut] using hsound_tok ts' [Symbol.nonterminal g.initial] hs0 hred
  rw [hCS, dyckN_eq_invHom_dyck2 n, invHom_comp]
  intro ℱ hFT hDyck2
  exact hFT.closed_hom hOut _
    (hFT.closed_interReg _ R (hFT.closed_invHom _ dyck2Lang hDyck2) hR)

/-- **Chomsky–Schützenberger Principal Full Trio Characterization
(`cfl_eq_principalFullTrio_dyck2`):**
A language `L` over a finite alphabet is context-free iff it belongs to the principal Full
Trio generated by `dyck2Lang` (`Dyck₂`), i.e., `CFL = M(Dyck₂)`. -/
theorem cfl_eq_principalFullTrio_dyck2 {α : Type} [Fintype α] (L : Language α) :
    CFLFamily L ↔ principalFullTrio dyck2Lang L := by
  constructor
  · exact cfl_in_principalFullTrio_dyck2
  · intro hP
    obtain ⟨M, rfl⟩ := (principalFullTrio_eq_aTransducerImages dyck2Lang L).mp hP
    exact aTransducer_dyck2_isContextFree M

/-- `CFLFamily` is a Principal Full Trio (generated by `Dyck₂`). -/
theorem cfl_isPrincipalFullTrio : IsPrincipalFullTrio CFLFamily :=
  ⟨Dyck2Sym, inferInstance, dyck2Lang, fun L => cfl_eq_principalFullTrio_dyck2 L⟩

/-- `CFLFamily` is a Full Trio (closed under arbitrary homomorphisms, inverse homomorphisms,
and regular intersection). -/
theorem cfl_isFullTrio : IsFullTrio CFLFamily where
  closed_hom := fun h L hL =>
    (cfl_eq_principalFullTrio_dyck2 _).mpr
      ((principalFullTrio_isFullTrio dyck2Lang).closed_hom h L
        ((cfl_eq_principalFullTrio_dyck2 L).mp hL))
  closed_invHom := fun h L hL =>
    (cfl_eq_principalFullTrio_dyck2 _).mpr
      ((principalFullTrio_isFullTrio dyck2Lang).closed_invHom h L
        ((cfl_eq_principalFullTrio_dyck2 L).mp hL))
  closed_interReg := fun L R hL hR =>
    (cfl_eq_principalFullTrio_dyck2 _).mpr
      ((principalFullTrio_isFullTrio dyck2Lang).closed_interReg L R
        ((cfl_eq_principalFullTrio_dyck2 L).mp hL) hR)

-- Lifting a symbol along a map on nonterminals.
private def liftSymbol {T N₁ N₂ : Type} (f : N₁ → N₂) : Symbol T N₁ → Symbol T N₂
  | Symbol.terminal a => Symbol.terminal a
  | Symbol.nonterminal A => Symbol.nonterminal (f A)

private def liftRule {T N₁ N₂ : Type} (f : N₁ → N₂) (r : ContextFreeRule T N₁) :
    ContextFreeRule T N₂ :=
  ⟨f r.input, r.output.map (liftSymbol f)⟩

private theorem liftRule_rewrites {T N₁ N₂ : Type} (f : N₁ → N₂)
    {r : ContextFreeRule T N₁} {u v : List (Symbol T N₁)} (hr : r.Rewrites u v) :
    (liftRule f r).Rewrites (u.map (liftSymbol f)) (v.map (liftSymbol f)) := by
  obtain ⟨p, q, rfl, rfl⟩ := hr.exists_parts
  simpa [liftRule, liftSymbol, List.map_append] using
    ContextFreeRule.rewrites_of_exists_parts (liftRule f r)
      (p.map (liftSymbol f)) (q.map (liftSymbol f))

-- Disjoint-union CFG construction shared by `cfl_closed_union` and `linearCFL_closed_union`.
open Classical in
private noncomputable def unionGrammar {α : Type} (g₁ g₂ : ContextFreeGrammar α) :
    ContextFreeGrammar α :=
  let f₁ : g₁.NT → Option (g₁.NT ⊕ g₂.NT) := fun A => some (Sum.inl A)
  let f₂ : g₂.NT → Option (g₁.NT ⊕ g₂.NT) := fun B => some (Sum.inr B)
  { NT := Option (g₁.NT ⊕ g₂.NT)
    initial := none
    rules :=
      {⟨none, [Symbol.nonterminal (f₁ g₁.initial)]⟩,
       ⟨none, [Symbol.nonterminal (f₂ g₂.initial)]⟩} ∪
      g₁.rules.image (liftRule f₁) ∪ g₂.rules.image (liftRule f₂) }

open Classical in
private theorem mem_unionGrammar_rules {α : Type} (g₁ g₂ : ContextFreeGrammar α)
    (r : ContextFreeRule α (Option (g₁.NT ⊕ g₂.NT))) :
    r ∈ (unionGrammar g₁ g₂).rules ↔
      r = ⟨none, [Symbol.nonterminal (some (Sum.inl g₁.initial))]⟩ ∨
      r = ⟨none, [Symbol.nonterminal (some (Sum.inr g₂.initial))]⟩ ∨
      (∃ r₁ ∈ g₁.rules, liftRule (fun A => some (Sum.inl A)) r₁ = r) ∨
      (∃ r₂ ∈ g₂.rules, liftRule (fun B => some (Sum.inr B)) r₂ = r) := by
  change r ∈
      ({⟨none, [Symbol.nonterminal (some (Sum.inl g₁.initial))]⟩,
        ⟨none, [Symbol.nonterminal (some (Sum.inr g₂.initial))]⟩} ∪
       g₁.rules.image (liftRule (fun A => some (Sum.inl A))) ∪
       g₂.rules.image (liftRule (fun B => some (Sum.inr B))) :
         Finset (ContextFreeRule α (Option (g₁.NT ⊕ g₂.NT)))) ↔ _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, or_assoc]

-- Semantic predicate for `unionGrammar`.
private def UnionSemSym {α : Type} (g₁ g₂ : ContextFreeGrammar α) :
    Symbol α (Option (g₁.NT ⊕ g₂.NT)) → List α → Prop
  | Symbol.terminal a, w => w = [a]
  | Symbol.nonterminal none, w => w ∈ g₁.language + g₂.language
  | Symbol.nonterminal (some (Sum.inl A)), w => g₁.Derives [Symbol.nonterminal A] (w.map Symbol.terminal)
  | Symbol.nonterminal (some (Sum.inr B)), w => g₂.Derives [Symbol.nonterminal B] (w.map Symbol.terminal)

private theorem unionGrammar_language {α : Type} (g₁ g₂ : ContextFreeGrammar α) :
    (unionGrammar g₁ g₂).language = g₁.language + g₂.language := by
  let NT := Option (g₁.NT ⊕ g₂.NT)
  let f₁ : g₁.NT → NT := fun A => some (Sum.inl A)
  let f₂ : g₂.NT → NT := fun B => some (Sum.inr B)
  let rStart₁ : ContextFreeRule α NT := ⟨none, [Symbol.nonterminal (f₁ g₁.initial)]⟩
  let rStart₂ : ContextFreeRule α NT := ⟨none, [Symbol.nonterminal (f₂ g₂.initial)]⟩
  let g := unionGrammar g₁ g₂
  have hmem_rules := mem_unionGrammar_rules g₁ g₂
  have hterm : ∀ a w, UnionSemSym g₁ g₂ (Symbol.terminal a) w ↔ w = [a] := fun _ _ => Iff.rfl
  have hlift₁ : ∀ (rhs : List (Symbol α g₁.NT)) (w : List α),
      SemList (UnionSemSym g₁ g₂) (rhs.map (liftSymbol f₁)) w →
      g₁.Derives rhs (w.map Symbol.terminal) := by
    intro rhs
    induction rhs with
    | nil => intro w hw; have : w = [] := hw; subst this; exact ContextFreeGrammar.Derives.refl []
    | cons s ss ih =>
      intro w hw
      obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hw
      have h2' := ih w₂ h2
      cases s with
      | terminal a =>
        have : w₁ = [a] := h1; subst this
        simpa using h2'.append_left [Symbol.terminal a]
      | nonterminal A =>
        have h1' : g₁.Derives [Symbol.nonterminal A] (w₁.map Symbol.terminal) := h1
        simpa [List.map_append] using
          (h1'.append_right ss).trans (h2'.append_left (w₁.map Symbol.terminal))
  have hlift₂ : ∀ (rhs : List (Symbol α g₂.NT)) (w : List α),
      SemList (UnionSemSym g₁ g₂) (rhs.map (liftSymbol f₂)) w →
      g₂.Derives rhs (w.map Symbol.terminal) := by
    intro rhs
    induction rhs with
    | nil => intro w hw; have : w = [] := hw; subst this; exact ContextFreeGrammar.Derives.refl []
    | cons s ss ih =>
      intro w hw
      obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hw
      have h2' := ih w₂ h2
      cases s with
      | terminal a =>
        have : w₁ = [a] := h1; subst this
        simpa using h2'.append_left [Symbol.terminal a]
      | nonterminal B =>
        have h1' : g₂.Derives [Symbol.nonterminal B] (w₁.map Symbol.terminal) := h1
        simpa [List.map_append] using
          (h1'.append_right ss).trans (h2'.append_left (w₁.map Symbol.terminal))
  have hrule_sound : ∀ r ∈ g.rules, ∀ w : List α,
      SemList (UnionSemSym g₁ g₂) r.output w → UnionSemSym g₁ g₂ (Symbol.nonterminal r.input) w := by
    intro r hr w hw
    rcases (hmem_rules r).mp hr with rfl | rfl | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩
    · obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hw
      have : w₂ = [] := h2; subst this
      have h1' : w₁ ∈ g₁.language := (ContextFreeGrammar.mem_language_iff (g := g₁) w₁).mpr h1
      rw [List.append_nil]
      change w₁ ∈ g₁.language + g₂.language
      rw [Language.mem_add]
      exact Or.inl h1'
    · obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hw
      have : w₂ = [] := h2; subst this
      have h1' : w₁ ∈ g₂.language := (ContextFreeGrammar.mem_language_iff (g := g₂) w₁).mpr h1
      rw [List.append_nil]
      change w₁ ∈ g₁.language + g₂.language
      rw [Language.mem_add]
      exact Or.inr h1'
    · exact ContextFreeGrammar.Produces.trans_derives
        ⟨r₁, hr₁, ContextFreeRule.Rewrites.input_output⟩ (hlift₁ r₁.output w hw)
    · exact ContextFreeGrammar.Produces.trans_derives
        ⟨r₂, hr₂, ContextFreeRule.Rewrites.input_output⟩ (hlift₂ r₂.output w hw)
  have hder₁ : ∀ {u v : List (Symbol α g₁.NT)}, g₁.Derives u v →
      g.Derives (u.map (liftSymbol f₁)) (v.map (liftSymbol f₁)) := by
    intro u v hd
    induction hd with
    | refl => exact ContextFreeGrammar.Derives.refl _
    | tail _ hstep ih =>
      obtain ⟨r, hr, hrew⟩ := hstep
      have hrm : liftRule f₁ r ∈ g.rules := (hmem_rules _).mpr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))
      exact ih.trans_produces ⟨liftRule f₁ r, hrm, liftRule_rewrites f₁ hrew⟩
  have hder₂ : ∀ {u v : List (Symbol α g₂.NT)}, g₂.Derives u v →
      g.Derives (u.map (liftSymbol f₂)) (v.map (liftSymbol f₂)) := by
    intro u v hd
    induction hd with
    | refl => exact ContextFreeGrammar.Derives.refl _
    | tail _ hstep ih =>
      obtain ⟨r, hr, hrew⟩ := hstep
      have hrm : liftRule f₂ r ∈ g.rules := (hmem_rules _).mpr (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))
      exact ih.trans_produces ⟨liftRule f₂ r, hrm, liftRule_rewrites f₂ hrew⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro hd
    have hsem := semList_derives_sound (g := g) hrule_sound hd w ((semList_term hterm w w).mpr rfl)
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hsem
    have : w₂ = [] := h2; subst this
    simpa [UnionSemSym, g, unionGrammar] using h1
  · intro hw
    rw [Language.mem_add] at hw
    rcases hw with hd₁ | hd₂
    · have hd₁' : g₁.Derives [Symbol.nonterminal g₁.initial] (w.map Symbol.terminal) :=
        (ContextFreeGrammar.mem_language_iff (g := g₁) w).mp hd₁
      have hst : g.Produces [Symbol.nonterminal none] [Symbol.nonterminal (f₁ g₁.initial)] :=
        ⟨rStart₁, (hmem_rules rStart₁).mpr (Or.inl rfl), ContextFreeRule.Rewrites.input_output⟩
      have hfin := hst.trans_derives (hder₁ hd₁')
      change g.Derives [Symbol.nonterminal none] (w.map Symbol.terminal)
      simpa [List.map_map, Function.comp_def, liftSymbol] using hfin
    · have hd₂' : g₂.Derives [Symbol.nonterminal g₂.initial] (w.map Symbol.terminal) :=
        (ContextFreeGrammar.mem_language_iff (g := g₂) w).mp hd₂
      have hst : g.Produces [Symbol.nonterminal none] [Symbol.nonterminal (f₂ g₂.initial)] :=
        ⟨rStart₂, (hmem_rules rStart₂).mpr (Or.inr (Or.inl rfl)), ContextFreeRule.Rewrites.input_output⟩
      have hfin := hst.trans_derives (hder₂ hd₂')
      change g.Derives [Symbol.nonterminal none] (w.map Symbol.terminal)
      simpa [List.map_map, Function.comp_def, liftSymbol] using hfin

/-- Context-free languages are closed under binary union. -/
theorem cfl_closed_union {α : Type} {L₁ L₂ : Language α}
    (h₁ : L₁.IsContextFree) (h₂ : L₂.IsContextFree) : (L₁ + L₂).IsContextFree := by
  obtain ⟨g₁, rfl⟩ := h₁
  obtain ⟨g₂, rfl⟩ := h₂
  exact ⟨unionGrammar g₁ g₂, unionGrammar_language g₁ g₂⟩

/-- Context-free languages are closed under positive Kleene closure `langPlus`. -/
theorem cfl_closed_plus {α : Type} {L : Language α} (hL : L.IsContextFree) :
    (langPlus L).IsContextFree := by
  classical
  obtain ⟨g₀, rfl⟩ := hL
  let NT := Option g₀.NT
  let f : g₀.NT → NT := some
  let rSingle : ContextFreeRule α NT := ⟨none, [Symbol.nonterminal (some g₀.initial)]⟩
  let rRec : ContextFreeRule α NT :=
    ⟨none, [Symbol.nonterminal (some g₀.initial), Symbol.nonterminal none]⟩
  let g : ContextFreeGrammar α :=
    { NT := NT
      initial := none
      rules := {rSingle, rRec} ∪ g₀.rules.image (liftRule f) }
  -- Semantic soundness via shared `SemList` helper.
  let SemSym (s : Symbol α NT) (w : List α) : Prop :=
    match s with
    | Symbol.terminal a => w = [a]
    | Symbol.nonterminal none => w ∈ langPlus g₀.language
    | Symbol.nonterminal (some A) => g₀.Derives [Symbol.nonterminal A] (w.map Symbol.terminal)
  have hterm : ∀ a w, SemSym (Symbol.terminal a) w ↔ w = [a] := fun _ _ => Iff.rfl
  have hSemList_lift : ∀ (rhs : List (Symbol α g₀.NT)) (w : List α),
      SemList SemSym (rhs.map (liftSymbol f)) w → g₀.Derives rhs (w.map Symbol.terminal) := by
    intro rhs
    induction rhs with
    | nil => intro w hw; have : w = [] := hw; subst this; exact ContextFreeGrammar.Derives.refl []
    | cons s ss ih =>
      intro w hw
      obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hw
      have h2' := ih w₂ h2
      cases s with
      | terminal a =>
        have : w₁ = [a] := h1; subst this
        simpa using h2'.append_left [Symbol.terminal a]
      | nonterminal A =>
        have h1' : g₀.Derives [Symbol.nonterminal A] (w₁.map Symbol.terminal) := h1
        simpa [List.map_append] using
          (h1'.append_right ss).trans (h2'.append_left (w₁.map Symbol.terminal))
  have hrule_sound : ∀ r ∈ g.rules, ∀ w : List α, SemList SemSym r.output w →
      SemSym (Symbol.nonterminal r.input) w := by
    intro r hr w hw
    simp only [g, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with ((rfl | rfl) | hlift)
    · obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hw
      have : w₂ = [] := h2; subst this
      have h1' : w₁ ∈ g₀.language := h1
      simpa using subset_langPlus h1'
    · obtain ⟨w₁, w23, rfl, h1, ⟨w₂, w₃, rfl, h2, h3⟩⟩ := hw
      have : w₃ = [] := h3; subst this
      have h1' : w₁ ∈ g₀.language := h1
      have h2' : w₂ ∈ langPlus g₀.language := h2
      simpa using append_mem_langPlus (subset_langPlus h1') h2'
    · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hlift
      have hder := hSemList_lift r₀.output w hw
      have hstep : g₀.Produces [Symbol.nonterminal r₀.input] r₀.output :=
        ⟨r₀, hr₀, ContextFreeRule.Rewrites.input_output⟩
      exact hstep.trans_derives hder
  have hder_lift : ∀ {u v : List (Symbol α g₀.NT)}, g₀.Derives u v →
      g.Derives (u.map (liftSymbol f)) (v.map (liftSymbol f)) := by
    intro u v hd
    induction hd with
    | refl => exact ContextFreeGrammar.Derives.refl _
    | tail _ hstep ih =>
      obtain ⟨r, hr, hrew⟩ := hstep
      have hrm : liftRule f r ∈ g.rules :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
      exact ih.trans_produces ⟨liftRule f r, hrm, liftRule_rewrites f hrew⟩
  refine ⟨g, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro hd
    have hsem := semList_derives_sound (g := g) hrule_sound hd w ((semList_term hterm w w).mpr rfl)
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := hsem
    have : w₂ = [] := h2; subst this
    simpa using h1
  · intro hw
    obtain ⟨S, hSne, rfl, hS⟩ := mem_langPlus.mp hw
    have hcomp : ∀ (L : List (List α)), L ≠ [] → (∀ y ∈ L, y ∈ g₀.language) →
        g.Derives [Symbol.nonterminal g.initial] (L.flatten.map Symbol.terminal) := by
      intro L
      induction L with
      | nil => intro hne _; exact absurd rfl hne
      | cons a S' ih =>
        intro _ hL
        have ha : g.Derives [Symbol.nonterminal (some g₀.initial)] (a.map Symbol.terminal) := by
          simpa [List.map_map, Function.comp_def, liftSymbol] using
            hder_lift (hL a List.mem_cons_self)
        cases S' with
        | nil =>
          have hst : g.Produces [Symbol.nonterminal none] [Symbol.nonterminal (some g₀.initial)] :=
            ⟨rSingle, by simp [g], ContextFreeRule.Rewrites.input_output⟩
          simpa using hst.trans_derives ha
        | cons b bs =>
          have hrest := ih (List.cons_ne_nil b bs) (fun y hy => hL y (List.mem_cons_of_mem a hy))
          have hst : g.Produces [Symbol.nonterminal none]
              [Symbol.nonterminal (some g₀.initial), Symbol.nonterminal none] :=
            ⟨rRec, by simp [g], ContextFreeRule.Rewrites.input_output⟩
          have h1 := hst.trans_derives (ha.append_right [Symbol.nonterminal none])
          simpa [List.flatten_cons, List.map_append] using h1.trans (hrest.append_left (a.map Symbol.terminal))
    exact hcomp S hSne hS

/-- `CFLFamily` is nontrivial (witnessed by `1 = {[]}` over `Unit`). -/
theorem cfl_nontrivial : IsNontrivialFamily CFLFamily := by
  refine ⟨Unit, inferInstance, 1, [], ?_, Language.nil_mem_one⟩
  refine ⟨⟨Unit, (), {⟨(), []⟩}⟩, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff, Language.mem_one]
  constructor
  · intro hd
    rcases hd.eq_or_head with heq | ⟨s, ⟨r, hr, hrew⟩, hrest⟩
    · cases w <;> simp at heq
    · simp only [Finset.mem_singleton] at hr; subst hr
      obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
      cases p with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hpq
        have hq : q = [] := hpq.2.symm
        subst hq
        rcases hrest.eq_or_head with heq' | ⟨_, ⟨r', _, hrew'⟩, _⟩
        · cases w <;> simp at heq' ⊢
        · have hmem := hrew'.nonterminal_input_mem; simp at hmem
      | cons _ _ => have hl := congr_arg List.length hpq; simp at hl
  · rintro rfl
    exact ContextFreeGrammar.Produces.single
      ⟨⟨(), []⟩, Finset.mem_singleton_self _, ContextFreeRule.Rewrites.input_output⟩

/-- **Flagship Theorem 3b (`cfl_isFullAFL`):**
The family of context-free languages `CFLFamily` is a Full AFL (deduced directly from
`cfl_isFullTrio`, `cfl_closed_union`, `cfl_closed_plus`, and Flagship Theorem 1). -/
theorem cfl_isFullAFL : IsFullAFL CFLFamily :=
  fullTrio_union_plus_nontrivial_implies_fullAFL cfl_isFullTrio
    (fun _ _ h₁ h₂ => cfl_closed_union h₁ h₂)
    (fun _ hL => cfl_closed_plus hL)
    cfl_nontrivial

/-! ## Section 3: `LinearCFL` as a Full Semi-AFL Separating `FullSemiAFL ⊊ FullAFL` -/

/-- A context-free rule is linear if its right-hand side contains at most one nonterminal. -/
def IsLinearRule {T N : Type} (r : ContextFreeRule T N) : Prop :=
  (∃ u : List T, r.output = u.map Symbol.terminal) ∨
  (∃ (u v : List T) (B : N),
    r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal)

/-- A context-free grammar is linear if every production rule is linear. -/
def IsLinearCFG {T : Type} (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, IsLinearRule r

/-- A language is linear context-free if it is generated by some linear CFG. -/
def IsLinearContextFree {T : Type} (L : Language T) : Prop :=
  ∃ g : ContextFreeGrammar T, IsLinearCFG g ∧ g.language = L

/-- The family of linear context-free languages. -/
def LinearCFLFamily : LangFamily := fun {_α} L => IsLinearContextFree L

/-- Every linear context-free language is context-free. -/
theorem linearCFL_subset_cfl {α : Type} {L : Language α}
    (h : LinearCFLFamily L) : CFLFamily L :=
  let ⟨g, _, hg⟩ := h
  ⟨g, hg⟩

/-- Inductive definition of the two-bracket linear Dyck language (mirror/nested brackets
without concatenation): `S → ε | l0 S r0 | l1 S r1`. -/
inductive IsLinearDyck2 : List Dyck2Sym → Prop
  | nil : IsLinearDyck2 []
  | wrap0 {w : List Dyck2Sym} : IsLinearDyck2 w → IsLinearDyck2 (Dyck2Sym.l0 :: w ++ [Dyck2Sym.r0])
  | wrap1 {w : List Dyck2Sym} : IsLinearDyck2 w → IsLinearDyck2 (Dyck2Sym.l1 :: w ++ [Dyck2Sym.r1])

/-- The linear Dyck language `linearDyck2Lang` over `Dyck2Sym`. -/
def linearDyck2Lang : Language Dyck2Sym := { w | IsLinearDyck2 w }

/-- Every `a`-transducer image of `linearDyck2Lang` is linear context-free. -/
theorem aTransducer_linearDyck2_isLinearCFL {β : Type} (M : ATransducer Dyck2Sym β) :
    IsLinearContextFree (M.transduce linearDyck2Lang) := by
  classical
  let N := normalizeIn M
  have hnorm : IsInNormalized N := normalizeIn_isInNormalized M
  let NT := Option (N.Q × N.Q)
  let startRules : Finset (ContextFreeRule β NT) :=
    ((Finset.univ : Finset N.Q).filter (fun q => N.accept q = true)).image
      (fun q => ⟨none, [Symbol.nonterminal (some (N.start, q))]⟩)
  let nilRules : Finset (ContextFreeRule β NT) :=
    (Finset.univ : Finset N.Q).image (fun q => ⟨some (q, q), []⟩)
  let leftEpsRules : Finset (ContextFreeRule β NT) :=
    ((N.trans.toFinset.filter (fun t => t.inp = [])) ×ˢ (Finset.univ : Finset N.Q)).image
      (fun tq => ⟨some (tq.1.src, tq.2),
        tq.1.out.map Symbol.terminal ++ [Symbol.nonterminal (some (tq.1.dst, tq.2))]⟩)
  let rightEpsRules : Finset (ContextFreeRule β NT) :=
    ((Finset.univ : Finset N.Q) ×ˢ (N.trans.toFinset.filter (fun t => t.inp = []))).image
      (fun qt => ⟨some (qt.1, qt.2.dst),
        [Symbol.nonterminal (some (qt.1, qt.2.src))] ++ qt.2.out.map Symbol.terminal⟩)
  let wrap0Rules : Finset (ContextFreeRule β NT) :=
    ((N.trans.toFinset.filter (fun t => t.inp = [Dyck2Sym.l0])) ×ˢ
      (N.trans.toFinset.filter (fun t => t.inp = [Dyck2Sym.r0]))).image
      (fun tt => ⟨some (tt.1.src, tt.2.dst),
        tt.1.out.map Symbol.terminal ++ [Symbol.nonterminal (some (tt.1.dst, tt.2.src))] ++
          tt.2.out.map Symbol.terminal⟩)
  let wrap1Rules : Finset (ContextFreeRule β NT) :=
    ((N.trans.toFinset.filter (fun t => t.inp = [Dyck2Sym.l1])) ×ˢ
      (N.trans.toFinset.filter (fun t => t.inp = [Dyck2Sym.r1]))).image
      (fun tt => ⟨some (tt.1.src, tt.2.dst),
        tt.1.out.map Symbol.terminal ++ [Symbol.nonterminal (some (tt.1.dst, tt.2.src))] ++
          tt.2.out.map Symbol.terminal⟩)
  let g : ContextFreeGrammar β :=
    { NT := NT
      initial := none
      rules := startRules ∪ nilRules ∪ leftEpsRules ∪ rightEpsRules ∪ wrap0Rules ∪ wrap1Rules }
  have hlin : IsLinearCFG g := by
    intro r hr
    simp only [g, Finset.mem_union] at hr
    rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h1
      exact Or.inr ⟨[], [], some (N.start, q), by simp⟩
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2
      exact Or.inl ⟨[], rfl⟩
    · obtain ⟨⟨t, q⟩, _, rfl⟩ := Finset.mem_image.mp h3
      exact Or.inr ⟨t.out, [], some (t.dst, q), by simp⟩
    · obtain ⟨⟨q, t⟩, _, rfl⟩ := Finset.mem_image.mp h4
      exact Or.inr ⟨[], t.out, some (q, t.src), by simp⟩
    · obtain ⟨⟨t₁, t₂⟩, _, rfl⟩ := Finset.mem_image.mp h5
      exact Or.inr ⟨t₁.out, t₂.out, some (t₁.dst, t₂.src), rfl⟩
    · obtain ⟨⟨t₁, t₂⟩, _, rfl⟩ := Finset.mem_image.mp h6
      exact Or.inr ⟨t₁.out, t₂.out, some (t₁.dst, t₂.src), rfl⟩
  let SemSym := TransSemSym N linearDyck2Lang
  have hterm : ∀ b v, SemSym (Symbol.terminal b) v ↔ v = [b] := fun _ _ => Iff.rfl
  have hrule_sound : ∀ r ∈ g.rules, ∀ v : List β, SemList SemSym r.output v →
      SemSym (Symbol.nonterminal r.input) v := by
    intro r hr v hv
    simp only [g, Finset.mem_union] at hr
    rcases hr with (((((hStart | hNil) | hLE) | hRE) | hW0) | hW1)
    · obtain ⟨qf, hqf, rfl⟩ := Finset.mem_image.mp hStart
      have hacc : N.accept qf = true := (Finset.mem_filter.mp hqf).2
      obtain ⟨v₁, v₂, rfl, ⟨u, hu, hrun⟩, hv2⟩ := hv
      have : v₂ = [] := hv2; subst this
      exact ⟨u, hu, qf, hacc, by simpa using hrun⟩
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hNil
      have : v = [] := hv; subst this
      exact ⟨[], IsLinearDyck2.nil, ATransducer.Run.nil q⟩
    · obtain ⟨⟨t, q₂⟩, htq, rfl⟩ := Finset.mem_image.mp hLE
      obtain ⟨ht_mem, ht_inp⟩ := Finset.mem_filter.mp (Finset.mem_product.mp htq).1
      obtain ⟨v₁, v₂, rfl, hv₁, ⟨v2a, v2b, rfl, ⟨u, hu, hru⟩, hv2b⟩⟩ := semList_split hv
      have hv1eq : v₁ = t.out := (semList_term hterm t.out v₁).mp hv₁
      have : v2b = [] := hv2b; subst hv1eq; subst this
      have hrt : N.Run t.src t.dst [] t.out := by
        rw [← ht_inp]; exact ATransducer.Run.single (List.mem_toFinset.mp ht_mem)
      exact ⟨u, hu, by simpa using hrt.trans hru⟩
    · obtain ⟨⟨q₁, t⟩, hqt, rfl⟩ := Finset.mem_image.mp hRE
      obtain ⟨ht_mem, ht_inp⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hqt).2
      obtain ⟨v₁, v₂, rfl, ⟨v1a, v1b, rfl, ⟨u, hu, hru⟩, hv1b⟩, hv₂⟩ := semList_split hv
      have hv2eq : v₂ = t.out := (semList_term hterm t.out v₂).mp hv₂
      have : v1b = [] := hv1b; subst hv2eq; subst this
      have hrt : N.Run t.src t.dst [] t.out := by
        rw [← ht_inp]; exact ATransducer.Run.single (List.mem_toFinset.mp ht_mem)
      exact ⟨u, hu, by simpa using hru.trans hrt⟩
    · obtain ⟨⟨t₁, t₂⟩, htt, rfl⟩ := Finset.mem_image.mp hW0
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp htt
      obtain ⟨ht1m, ht1i⟩ := Finset.mem_filter.mp ht1
      obtain ⟨ht2m, ht2i⟩ := Finset.mem_filter.mp ht2
      obtain ⟨v12, v3, rfl, hv12, hv3⟩ := semList_split hv
      obtain ⟨v1, v2, rfl, hv1, ⟨v2a, v2b, rfl, ⟨u, hu, hru⟩, hv2b⟩⟩ := semList_split hv12
      have hv1eq : v1 = t₁.out := (semList_term hterm t₁.out v1).mp hv1
      have hv3eq : v3 = t₂.out := (semList_term hterm t₂.out v3).mp hv3
      have : v2b = [] := hv2b; subst hv1eq; subst hv3eq; subst this
      have hr1 : N.Run t₁.src t₁.dst [Dyck2Sym.l0] t₁.out := by
        rw [← ht1i]; exact ATransducer.Run.single (List.mem_toFinset.mp ht1m)
      have hr2 : N.Run t₂.src t₂.dst [Dyck2Sym.r0] t₂.out := by
        rw [← ht2i]; exact ATransducer.Run.single (List.mem_toFinset.mp ht2m)
      exact ⟨Dyck2Sym.l0 :: u ++ [Dyck2Sym.r0], IsLinearDyck2.wrap0 hu,
        by simpa [List.append_assoc] using (hr1.trans hru).trans hr2⟩
    · obtain ⟨⟨t₁, t₂⟩, htt, rfl⟩ := Finset.mem_image.mp hW1
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp htt
      obtain ⟨ht1m, ht1i⟩ := Finset.mem_filter.mp ht1
      obtain ⟨ht2m, ht2i⟩ := Finset.mem_filter.mp ht2
      obtain ⟨v12, v3, rfl, hv12, hv3⟩ := semList_split hv
      obtain ⟨v1, v2, rfl, hv1, ⟨v2a, v2b, rfl, ⟨u, hu, hru⟩, hv2b⟩⟩ := semList_split hv12
      have hv1eq : v1 = t₁.out := (semList_term hterm t₁.out v1).mp hv1
      have hv3eq : v3 = t₂.out := (semList_term hterm t₂.out v3).mp hv3
      have : v2b = [] := hv2b; subst hv1eq; subst hv3eq; subst this
      have hr1 : N.Run t₁.src t₁.dst [Dyck2Sym.l1] t₁.out := by
        rw [← ht1i]; exact ATransducer.Run.single (List.mem_toFinset.mp ht1m)
      have hr2 : N.Run t₂.src t₂.dst [Dyck2Sym.r1] t₂.out := by
        rw [← ht2i]; exact ATransducer.Run.single (List.mem_toFinset.mp ht2m)
      exact ⟨Dyck2Sym.l1 :: u ++ [Dyck2Sym.r1], IsLinearDyck2.wrap1 hu,
        by simpa [List.append_assoc] using (hr1.trans hru).trans hr2⟩
  -- Completeness helpers: left ε-prefix, right ε-suffix, and inductive `IsLinearDyck2`.
  have hder_left_eps : ∀ {q₁ q₂ q₃ : N.Q} {v₁ v₂ : List β},
      N.Run q₁ q₂ [] v₁ →
      g.Derives [Symbol.nonterminal (some (q₂, q₃))] (v₂.map Symbol.terminal) →
      g.Derives [Symbol.nonterminal (some (q₁, q₃))] ((v₁ ++ v₂).map Symbol.terminal) := by
    intro q₁ q₂ q₃ v₁ v₂ hr h2
    generalize hu : ([] : List Dyck2Sym) = u at hr
    induction hr with
    | nil _ => simpa using h2
    | @step q₁ qm q₂ u₁ u₂ a₁ a₂ ht _ ih =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hu.symm
      have hr_le : (⟨some (q₁, q₃),
          a₁.map Symbol.terminal ++ [Symbol.nonterminal (some (qm, q₃))]⟩ :
            ContextFreeRule β NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]
        left; left; left; right
        exact Finset.mem_image.mpr ⟨(⟨q₁, [], a₁, qm⟩, q₃),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, rfl⟩,
            Finset.mem_univ q₃⟩, rfl⟩
      have h1 : g.Derives [Symbol.nonterminal (some (q₁, q₃))]
          (a₁.map Symbol.terminal ++ [Symbol.nonterminal (some (qm, q₃))]) :=
        ContextFreeGrammar.Produces.single ⟨_, hr_le, ContextFreeRule.Rewrites.input_output⟩
      have hrec := (ih h2 rfl).append_left (a₁.map Symbol.terminal)
      simpa [List.map_append, List.append_assoc] using h1.trans hrec
  have hder_right_eps : ∀ {q₁ q₂ q₃ : N.Q} {v₁ v₂ : List β},
      g.Derives [Symbol.nonterminal (some (q₁, q₂))] (v₁.map Symbol.terminal) →
      N.Run q₂ q₃ [] v₂ →
      g.Derives [Symbol.nonterminal (some (q₁, q₃))] ((v₁ ++ v₂).map Symbol.terminal) := by
    intro q₁ q₂ q₃ v₁ v₂ h1 hr
    generalize hu : ([] : List Dyck2Sym) = u at hr
    induction hr generalizing v₁ with
    | nil _ => simpa using h1
    | @step q₂ qm q₃ u₁ u₂ a₁ a₂ ht _ ih =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hu.symm
      have hr_re : (⟨some (q₁, qm),
          [Symbol.nonterminal (some (q₁, q₂))] ++ a₁.map Symbol.terminal⟩ :
            ContextFreeRule β NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]
        left; left; right
        exact Finset.mem_image.mpr ⟨(q₁, ⟨q₂, [], a₁, qm⟩),
          Finset.mem_product.mpr ⟨Finset.mem_univ q₁,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, rfl⟩⟩, rfl⟩
      have hstep : g.Derives [Symbol.nonterminal (some (q₁, qm))]
          ((v₁ ++ a₁).map Symbol.terminal) := by
        have hs1 : g.Derives [Symbol.nonterminal (some (q₁, qm))]
            ([Symbol.nonterminal (some (q₁, q₂))] ++ a₁.map Symbol.terminal) :=
          ContextFreeGrammar.Produces.single ⟨_, hr_re, ContextFreeRule.Rewrites.input_output⟩
        simpa [List.map_append] using hs1.trans (h1.append_right (a₁.map Symbol.terminal))
      simpa [List.append_assoc] using ih hstep rfl
  have hcomplete : ∀ {u : List Dyck2Sym}, IsLinearDyck2 u →
      ∀ {q₁ q₂ : N.Q} {v : List β}, N.Run q₁ q₂ u v →
        g.Derives [Symbol.nonterminal (some (q₁, q₂))] (v.map Symbol.terminal) := by
    intro u hu
    induction hu with
    | nil =>
      intro q₁ q₂ v hr
      have hnil : g.Derives [Symbol.nonterminal (some (q₂, q₂))] (([] : List β).map Symbol.terminal) := by
        have hrm : (⟨some (q₂, q₂), []⟩ : ContextFreeRule β NT) ∈ g.rules := by
          simp only [g, Finset.mem_union]; left; left; left; left; right
          exact Finset.mem_image.mpr ⟨q₂, Finset.mem_univ q₂, rfl⟩
        exact ContextFreeGrammar.Produces.single ⟨_, hrm, ContextFreeRule.Rewrites.input_output⟩
      simpa using hder_left_eps hr hnil
    | @wrap0 u' _ ih =>
      intro q₁ q₂ v hr
      obtain ⟨qa, qb, v_pre, v_l, v_midr, rfl, hpre, htl, hmidr⟩ :=
        run_cons_of_inNormalized hnorm hr
      obtain ⟨qc, qd, v_mid, v_r, v_suf, rfl, hmid, htr, hsuf⟩ :=
        run_append_singleton_of_inNormalized hnorm hmidr
      have hr_w : (⟨some (qa, qd),
          v_l.map Symbol.terminal ++ [Symbol.nonterminal (some (qb, qc))] ++
            v_r.map Symbol.terminal⟩ : ContextFreeRule β NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]; left; right
        exact Finset.mem_image.mpr ⟨(⟨qa, [Dyck2Sym.l0], v_l, qb⟩, ⟨qc, [Dyck2Sym.r0], v_r, qd⟩),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htl, rfl⟩,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htr, rfl⟩⟩, rfl⟩
      have hwrap : g.Derives [Symbol.nonterminal (some (qa, qd))]
          ((v_l ++ v_mid ++ v_r).map Symbol.terminal) := by
        have h1 : g.Derives [Symbol.nonterminal (some (qa, qd))]
            (v_l.map Symbol.terminal ++ [Symbol.nonterminal (some (qb, qc))] ++
              v_r.map Symbol.terminal) :=
          ContextFreeGrammar.Produces.single ⟨_, hr_w, ContextFreeRule.Rewrites.input_output⟩
        simpa [List.map_append, List.append_assoc] using
          h1.trans (((ih hmid).append_left (v_l.map Symbol.terminal)).append_right (v_r.map Symbol.terminal))
      simpa [List.append_assoc] using hder_left_eps hpre (hder_right_eps hwrap hsuf)
    | @wrap1 u' _ ih =>
      intro q₁ q₂ v hr
      obtain ⟨qa, qb, v_pre, v_l, v_midr, rfl, hpre, htl, hmidr⟩ :=
        run_cons_of_inNormalized hnorm hr
      obtain ⟨qc, qd, v_mid, v_r, v_suf, rfl, hmid, htr, hsuf⟩ :=
        run_append_singleton_of_inNormalized hnorm hmidr
      have hr_w : (⟨some (qa, qd),
          v_l.map Symbol.terminal ++ [Symbol.nonterminal (some (qb, qc))] ++
            v_r.map Symbol.terminal⟩ : ContextFreeRule β NT) ∈ g.rules := by
        simp only [g, Finset.mem_union]; right
        exact Finset.mem_image.mpr ⟨(⟨qa, [Dyck2Sym.l1], v_l, qb⟩, ⟨qc, [Dyck2Sym.r1], v_r, qd⟩),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htl, rfl⟩,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr htr, rfl⟩⟩, rfl⟩
      have hwrap : g.Derives [Symbol.nonterminal (some (qa, qd))]
          ((v_l ++ v_mid ++ v_r).map Symbol.terminal) := by
        have h1 : g.Derives [Symbol.nonterminal (some (qa, qd))]
            (v_l.map Symbol.terminal ++ [Symbol.nonterminal (some (qb, qc))] ++
              v_r.map Symbol.terminal) :=
          ContextFreeGrammar.Produces.single ⟨_, hr_w, ContextFreeRule.Rewrites.input_output⟩
        simpa [List.map_append, List.append_assoc] using
          h1.trans (((ih hmid).append_left (v_l.map Symbol.terminal)).append_right (v_r.map Symbol.terminal))
      simpa [List.append_assoc] using hder_left_eps hpre (hder_right_eps hwrap hsuf)
  refine ⟨g, hlin, ?_⟩
  rw [← normalizeIn_transduce M linearDyck2Lang]
  ext v
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro hd
    have hsem := semList_derives_sound (g := g) hrule_sound hd v ((semList_term hterm v v).mpr rfl)
    obtain ⟨v₁, v₂, rfl, h1, h2⟩ := hsem
    have : v₂ = [] := h2; subst this
    simpa [SemSym, TransSemSym, g] using h1
  · rintro ⟨u, hu, qf, hacc, hrun⟩
    have hr_st : (⟨none, [Symbol.nonterminal (some (N.start, qf))]⟩ :
        ContextFreeRule β NT) ∈ g.rules := by
      simp only [g, Finset.mem_union]; left; left; left; left; left
      exact Finset.mem_image.mpr ⟨qf, Finset.mem_filter.mpr ⟨Finset.mem_univ qf, hacc⟩, rfl⟩
    have h1 : g.Derives [Symbol.nonterminal none] [Symbol.nonterminal (some (N.start, qf))] :=
      ContextFreeGrammar.Produces.single ⟨_, hr_st, ContextFreeRule.Rewrites.input_output⟩
    exact h1.trans (hcomplete hu hrun)

-- Linear derivation chain for linear CFGs: used for BOTH `linearCFL_in_principalFullTrio`
-- AND the Linear Pumping Lemma!
private inductive LinChain {T : Type} (g : ContextFreeGrammar T) :
    g.NT → List (ContextFreeRule T g.NT) → List T → List T → List T → Prop
  | term {A : g.NT} {r : ContextFreeRule T g.NT} {u : List T}
      (hr : r ∈ g.rules) (hin : r.input = A) (hout : r.output = u.map Symbol.terminal) :
      LinChain g A [r] [] u []
  | step {A B : g.NT} {r : ContextFreeRule T g.NT} {rs : List (ContextFreeRule T g.NT)}
      {u₁ v₁ u₂ mid v₂ : List T}
      (hr : r ∈ g.rules) (hin : r.input = A)
      (hout : r.output = u₁.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v₁.map Symbol.terminal)
      (hrest : LinChain g B rs u₂ mid v₂) :
      LinChain g A (r :: rs) (u₁ ++ u₂) mid (v₂ ++ v₁)

private theorem linChain_derives {T : Type} {g : ContextFreeGrammar T}
    {A : g.NT} {rs : List (ContextFreeRule T g.NT)} {u mid v : List T}
    (hc : LinChain g A rs u mid v) :
    g.Derives [Symbol.nonterminal A] ((u ++ mid ++ v).map Symbol.terminal) := by
  induction hc with
  | term hr hin hout =>
    subst hin
    simpa [hout] using ContextFreeGrammar.Produces.single
      ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩
  | @step A B r rs u₁ v₁ u₂ mid v₂ hr hin hout _ ih =>
    subst hin
    have h1 : g.Produces [Symbol.nonterminal r.input]
        (u₁.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v₁.map Symbol.terminal) := by
      rw [← hout]; exact ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
    have h2 := (ih.append_left (u₁.map Symbol.terminal)).append_right (v₁.map Symbol.terminal)
    simpa [List.map_append, List.append_assoc] using h1.trans_derives h2

-- Every derivation of a terminal word in a linear CFG corresponds to a `LinChain`.
private theorem derives_of_linear_exists_linChain {T : Type} {g : ContextFreeGrammar T}
    (hlin : IsLinearCFG g) {A : g.NT} {w : List T}
    (hd : g.Derives [Symbol.nonterminal A] (w.map Symbol.terminal)) :
    ∃ (rs : List (ContextFreeRule T g.NT)) (u mid v : List T),
      w = u ++ mid ++ v ∧ LinChain g A rs u mid v := by
  have hgen : ∀ {s : List (Symbol T g.NT)}, g.Derives s (w.map Symbol.terminal) →
      ∀ (pre suf : List T) (B : g.NT),
        s = pre.map Symbol.terminal ++ [Symbol.nonterminal B] ++ suf.map Symbol.terminal →
        ∃ (rs : List (ContextFreeRule T g.NT)) (u mid v : List T),
          w = pre ++ (u ++ mid ++ v) ++ suf ∧ LinChain g B rs u mid v := by
    intro s hd
    induction hd using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro pre suf B heq
      have hmem : Symbol.nonterminal B ∈ w.map Symbol.terminal := by
        rw [heq]; simp
      obtain ⟨_, _, hne⟩ := List.mem_map.mp hmem
      cases hne
    | @head s₁ s₂ hprod _ ih =>
      intro pre suf B hs₁
      obtain ⟨r, hr, hrew⟩ := hprod
      obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
      -- In `pre.map terminal ++ [nonterminal B] ++ suf.map terminal`, the ONLY nonterminal is `B`!
      have hmatch : p = pre.map Symbol.terminal ∧ r.input = B ∧ q = suf.map Symbol.terminal := by
        have hnot_nt : ∀ (l : List T) (C : g.NT), Symbol.nonterminal C ∉ l.map Symbol.terminal := by
          intro l C hm; obtain ⟨_, _, hne⟩ := List.mem_map.mp hm; cases hne
        have hsplit : ∀ (l₁ : List T) (p' : List (Symbol T g.NT)) (C : g.NT) (q' : List (Symbol T g.NT)),
            p' ++ [Symbol.nonterminal C] ++ q' =
              l₁.map Symbol.terminal ++ [Symbol.nonterminal B] ++ suf.map Symbol.terminal →
            p' = l₁.map Symbol.terminal ∧ C = B ∧ q' = suf.map Symbol.terminal := by
          intro l₁
          induction l₁ with
          | nil =>
            intro p' C q' heq
            cases p' with
            | nil =>
              simp only [List.nil_append, List.map_nil, List.singleton_append,
                List.cons.injEq, Symbol.nonterminal.injEq] at heq
              exact ⟨rfl, heq.1, heq.2⟩
            | cons x xs =>
              simp only [List.cons_append, List.map_nil, List.nil_append, List.cons.injEq] at heq
              have hmem : Symbol.nonterminal C ∈ suf.map Symbol.terminal := by
                rw [← heq.2]; simp
              exact absurd hmem (hnot_nt suf C)
          | cons a as ihl =>
            intro p' C q' heq
            cases p' with
            | nil => simp at heq
            | cons x xs =>
              simp only [List.cons_append, List.map_cons, List.cons.injEq] at heq
              obtain ⟨rfl, htail⟩ := heq
              obtain ⟨rfl, rfl, rfl⟩ := ihl xs C q' htail
              exact ⟨rfl, rfl, rfl⟩
        exact hsplit pre p r.input q (hpq.symm.trans hs₁)
      obtain ⟨rfl, hrin, rfl⟩ := hmatch
      rcases hlin r hr with ⟨u, hout⟩ | ⟨u₁, v₁, B', hout⟩
      · -- Terminal rule `r : B → u.map terminal`: no nonterminals remain in `s₂`!
        have hs₂_term : pre.map Symbol.terminal ++ r.output ++ suf.map Symbol.terminal =
            (pre ++ u ++ suf).map Symbol.terminal := by
          simp [hout, List.map_append]
        have hder_eq : ∀ (x y : List T),
            g.Derives (x.map Symbol.terminal) (y.map Symbol.terminal) → x = y := by
          intro x y hxy
          rcases hxy.eq_or_head with heq | ⟨_, ⟨r', _, hrew'⟩, _⟩
          · exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) heq
          · have hm := hrew'.nonterminal_input_mem
            obtain ⟨_, _, hne⟩ := List.mem_map.mp hm; cases hne
        have hw_eq : pre ++ u ++ suf = w := by
          have : g.Derives ((pre ++ u ++ suf).map Symbol.terminal) (w.map Symbol.terminal) := by
            rwa [← hs₂_term]
          exact hder_eq _ _ this
        exact ⟨[r], [], u, [], by simpa using hw_eq.symm, LinChain.term hr hrin hout⟩
      · have hs₂_form : pre.map Symbol.terminal ++ r.output ++ suf.map Symbol.terminal =
            (pre ++ u₁).map Symbol.terminal ++ [Symbol.nonterminal B'] ++
              (v₁ ++ suf).map Symbol.terminal := by
          simp [hout, List.map_append, List.append_assoc]
        obtain ⟨rs, u₂, mid, v₂, hw_eq, hchain⟩ := ih (pre ++ u₁) (v₁ ++ suf) B' hs₂_form
        refine ⟨r :: rs, u₁ ++ u₂, mid, v₂ ++ v₁, ?_, LinChain.step hr hrin hout hchain⟩
        simpa [List.append_assoc] using hw_eq
  obtain ⟨rs, u, mid, v, hw, hc⟩ := hgen hd [] [] A (by simp)
  exact ⟨rs, u, mid, v, by simpa using hw, hc⟩

-- Exact outer-bracket inversion for `IsLinearDyck2`.
private theorem isLinearDyck2_inv_wrap0 (w : List Dyck2Sym) :
    IsLinearDyck2 (Dyck2Sym.l0 :: w ++ [Dyck2Sym.r0]) ↔ IsLinearDyck2 w := by
  constructor
  · intro h
    generalize heq : Dyck2Sym.l0 :: w ++ [Dyck2Sym.r0] = z at h
    cases h with
    | nil => simp at heq
    | wrap0 h' =>
      have h1 : w ++ [Dyck2Sym.r0] = _ ++ [Dyck2Sym.r0] := (List.cons.inj heq).2
      have h2 := List.append_cancel_right h1
      rwa [h2]
    | wrap1 _ => simp at heq
  · exact IsLinearDyck2.wrap0

private theorem isLinearDyck2_inv_wrap1 (w : List Dyck2Sym) :
    IsLinearDyck2 (Dyck2Sym.l1 :: w ++ [Dyck2Sym.r1]) ↔ IsLinearDyck2 w := by
  constructor
  · intro h
    generalize heq : Dyck2Sym.l1 :: w ++ [Dyck2Sym.r1] = z at h
    cases h with
    | nil => simp at heq
    | wrap0 _ => simp at heq
    | wrap1 h' =>
      have h1 : w ++ [Dyck2Sym.r1] = _ ++ [Dyck2Sym.r1] := (List.cons.inj heq).2
      have h2 := List.append_cancel_right h1
      rwa [h2]
  · exact IsLinearDyck2.wrap1

private theorem isLinearDyck2_not_l0_r1 (w : List Dyck2Sym) :
    ¬ IsLinearDyck2 (Dyck2Sym.l0 :: w ++ [Dyck2Sym.r1]) := by
  intro h
  generalize heq : Dyck2Sym.l0 :: w ++ [Dyck2Sym.r1] = z at h
  cases h with
  | nil => simp at heq
  | wrap0 _ =>
    have h1 := List.append_inj_right' (List.cons.inj heq).2 rfl
    simp at h1
  | wrap1 _ => simp at heq

private theorem isLinearDyck2_not_l1_r0 (w : List Dyck2Sym) :
    ¬ IsLinearDyck2 (Dyck2Sym.l1 :: w ++ [Dyck2Sym.r0]) := by
  intro h
  generalize heq : Dyck2Sym.l1 :: w ++ [Dyck2Sym.r0] = z at h
  cases h with
  | nil => simp at heq
  | wrap0 _ => simp at heq
  | wrap1 _ =>
    have h1 := List.append_inj_right' (List.cons.inj heq).2 rfl
    simp at h1

-- Every nonempty word in `IsLinearDyck2` starts with `l0`/`l1` and ends with `r0`/`r1`.
private theorem isLinearDyck2_first_last {w : List Dyck2Sym} (h : IsLinearDyck2 w) :
    w = [] ∨
    (∃ w', w = Dyck2Sym.l0 :: w' ++ [Dyck2Sym.r0] ∧ IsLinearDyck2 w') ∨
    (∃ w', w = Dyck2Sym.l1 :: w' ++ [Dyck2Sym.r1] ∧ IsLinearDyck2 w') := by
  cases h with
  | nil => exact Or.inl rfl
  | wrap0 h' => exact Or.inr (Or.inl ⟨_, rfl, h'⟩)
  | wrap1 h' => exact Or.inr (Or.inr ⟨_, rfl, h'⟩)

-- Exact linear-Dyck reduction for `open_ i :: w ++ [close j]`: matches iff `i = j` and `w` is valid.
private theorem encodeDyckN_linear_wrap (n : ℕ) (i j : Fin n) (w : List Dyck2Sym) :
    IsLinearDyck2 (encodeDyckN n (Bracket.open_ i) ++ w ++ encodeDyckN n (Bracket.close j)) ↔
      i = j ∧ IsLinearDyck2 w := by
  have hrep_iff : ∀ (a b : ℕ) (mid : List Dyck2Sym),
      IsLinearDyck2 (List.replicate a Dyck2Sym.l1 ++ (Dyck2Sym.l0 :: mid ++ [Dyck2Sym.r0]) ++
        List.replicate b Dyck2Sym.r1) ↔ a = b ∧ IsLinearDyck2 mid := by
    intro a
    induction a with
    | zero =>
      intro b mid
      cases b with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, List.append_nil, true_and]
        exact isLinearDyck2_inv_wrap0 mid
      | succ b =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ',
          ← List.append_assoc, Nat.zero_ne_add_one, false_and, iff_false]
        exact isLinearDyck2_not_l0_r1 _
    | succ a iha =>
      intro b mid
      cases b with
      | zero =>
        simp only [List.replicate_succ, List.replicate_zero, List.append_nil,
          List.cons_append, Nat.add_one_ne_zero, false_and, iff_false]
        have heq0 : Dyck2Sym.l1 :: (List.replicate a Dyck2Sym.l1 ++ Dyck2Sym.l0 :: (mid ++ [Dyck2Sym.r0])) =
            Dyck2Sym.l1 :: (List.replicate a Dyck2Sym.l1 ++ Dyck2Sym.l0 :: mid) ++ [Dyck2Sym.r0] := by
          simp [List.append_assoc]
        rw [heq0]
        exact isLinearDyck2_not_l1_r0 _
      | succ b =>
        have heq : List.replicate (a + 1) Dyck2Sym.l1 ++
            (Dyck2Sym.l0 :: mid ++ [Dyck2Sym.r0]) ++ List.replicate (b + 1) Dyck2Sym.r1 =
            Dyck2Sym.l1 :: (List.replicate a Dyck2Sym.l1 ++
              (Dyck2Sym.l0 :: mid ++ [Dyck2Sym.r0]) ++ List.replicate b Dyck2Sym.r1) ++
              [Dyck2Sym.r1] := by
          rw [List.replicate_succ, List.replicate_succ']
          simp [List.append_assoc]
        rw [heq, isLinearDyck2_inv_wrap1, iha b mid]
        simp
  have houter : encodeDyckN n (Bracket.open_ i) ++ w ++ encodeDyckN n (Bracket.close j) =
      Dyck2Sym.l0 :: (List.replicate i.1 Dyck2Sym.l1 ++ (Dyck2Sym.l0 :: w ++ [Dyck2Sym.r0]) ++
        List.replicate j.1 Dyck2Sym.r1) ++ [Dyck2Sym.r0] := by
    simp [encodeDyckN, List.append_assoc]
  rw [houter, isLinearDyck2_inv_wrap0, hrep_iff i.1 j.1 w]
  constructor
  · rintro ⟨hij, hw⟩; exact ⟨Fin.ext hij, hw⟩
  · rintro ⟨rfl, hw⟩; exact ⟨rfl, hw⟩

-- Matching open-list and close-list in `linearDyck2Lang`: `opens ++ closes` is valid iff `closes = opens.reverse`.
private theorem encodeDyckN_linear_opens_closes (n : ℕ) (xs ys : List (Fin n)) :
    IsLinearDyck2
      (homWord (encodeDyckN n) (xs.map Bracket.open_) ++
        homWord (encodeDyckN n) (ys.map Bracket.close)) ↔
      ys = xs.reverse := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.map_nil, homWord_nil, List.nil_append, List.reverse_nil]
    cases ys with
    | nil => simp [IsLinearDyck2.nil]
    | cons j js =>
      simp only [List.map_cons, homWord_cons, encodeDyckN,
        List.cons_append, List.cons_ne_nil, iff_false]
      intro h
      rcases isLinearDyck2_first_last h with h0 | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> simp at h0
  | cons i xs ih =>
    cases ys using List.reverseRecOn with
    | nil =>
      simp only [List.map_cons, List.map_nil, homWord_cons, homWord_nil, List.append_nil,
        encodeDyckN, List.cons_append]
      constructor
      · intro h
        have hlast := isLinearDyck2_first_last h
        -- Ends with `l0` (since `encodeDyckN (open_ _)` ends with `l0`), contradicting `r0`/`r1`.
        have hend_l0 : ∀ (as : List (Fin n)),
            ∃ p : List Dyck2Sym,
              encodeDyckN n (Bracket.open_ i) ++ homWord (encodeDyckN n) (as.map Bracket.open_) =
                p ++ [Dyck2Sym.l0] := by
          intro as
          induction as using List.reverseRecOn with
          | nil =>
            refine ⟨Dyck2Sym.l0 :: List.replicate i.1 Dyck2Sym.l1, ?_⟩
            simp [encodeDyckN]
          | append_singleton as' k _ =>
            refine ⟨encodeDyckN n (Bracket.open_ i) ++
              homWord (encodeDyckN n) (as'.map Bracket.open_) ++
              (Dyck2Sym.l0 :: List.replicate k.1 Dyck2Sym.l1), ?_⟩
            simp [List.map_append, homWord_append, encodeDyckN, List.append_assoc]
        obtain ⟨p, hp⟩ := hend_l0 xs
        have hp' : Dyck2Sym.l0 :: (List.replicate i.1 Dyck2Sym.l1 ++
            Dyck2Sym.l0 :: homWord (encodeDyckN n) (xs.map Bracket.open_)) =
            p ++ [Dyck2Sym.l0] := by simpa [encodeDyckN, List.append_assoc] using hp
        rcases hlast with h0 | ⟨w', h0, _⟩ | ⟨w', h0, _⟩
        · simp at h0
        · have h0' : Dyck2Sym.l0 :: (List.replicate i.1 Dyck2Sym.l1 ++
              Dyck2Sym.l0 :: homWord (encodeDyckN n) (xs.map Bracket.open_)) =
              Dyck2Sym.l0 :: w' ++ [Dyck2Sym.r0] := by
            simpa [List.append_assoc] using h0
          have heq := hp'.symm.trans h0'
          have h1 := List.append_inj_right' (show p ++ [Dyck2Sym.l0] = (Dyck2Sym.l0 :: w') ++ [Dyck2Sym.r0]
            by simpa using heq) rfl
          simp at h1
        · simp at h0
      · intro h; simp at h
    | append_singleton ys' j _ =>
      simp only [List.map_cons, List.map_append, List.map_nil, homWord_cons,
        homWord_append, homWord_nil, List.append_nil, List.reverse_cons]
      have heq : encodeDyckN n (Bracket.open_ i) ++ homWord (encodeDyckN n) (xs.map Bracket.open_) ++
          (homWord (encodeDyckN n) (ys'.map Bracket.close) ++ encodeDyckN n (Bracket.close j)) =
          encodeDyckN n (Bracket.open_ i) ++
            (homWord (encodeDyckN n) (xs.map Bracket.open_) ++
              homWord (encodeDyckN n) (ys'.map Bracket.close)) ++
            encodeDyckN n (Bracket.close j) := by simp [List.append_assoc]
      rw [heq, encodeDyckN_linear_wrap, ih ys']
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h
        have hlast := List.append_inj_right' h rfl
        have hhead := List.append_inj_left' h rfl
        exact ⟨(List.singleton_inj.mp hlast).symm, hhead⟩

-- Recursive predicate for a valid left-phase chain of linear rules ending at a terminal rule.
private def ValidLeftChain {NT R T : Type} (inR outR : R → NT) (inT : T → NT) :
    NT → List R → T → Prop
  | A, [], tr => inT tr = A
  | A, r :: ls, tr => inR r = A ∧ ValidLeftChain inR outR inT (outR r) ls tr

/-- Every linear context-free language over a finite alphabet belongs to
`principalFullTrio linearDyck2Lang`. -/
theorem linearCFL_in_principalFullTrio {α : Type} [Fintype α] {L : Language α}
    (hL : IsLinearContextFree L) : principalFullTrio linearDyck2Lang L := by
  classical
  obtain ⟨g, hlin, rfl⟩ := hL
  -- Classify each rule `r ∈ g.rules` into either terminal (`u`) or linear (`u, B, v`).
  let linRules : Finset (ContextFreeRule α g.NT) :=
    g.rules.filter (fun r => ∃ (u v : List α) (B : g.NT),
      r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal)
  let termRules : Finset (ContextFreeRule α g.NT) :=
    g.rules.filter (fun r => ∃ u : List α, r.output = u.map Symbol.terminal)
  let activeNTs : Finset g.NT :=
    insert g.initial (g.rules.biUnion (fun r =>
      insert r.input (r.output.filterMap (fun s => match s with
        | Symbol.nonterminal B => some B | Symbol.terminal _ => none)).toFinset))
  let n := linRules.card
  let eRule : linRules ≃ Fin n := linRules.equivFin
  -- Extract canonical `(u, v, B)` for linear rules and `u` for terminal rules.
  have hlinSpec : ∀ r : linRules, ∃ (u v : List α) (B : g.NT),
      r.1.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal :=
    fun r => (Finset.mem_filter.mp r.2).2
  let linU (r : linRules) : List α := (hlinSpec r).choose
  let linV (r : linRules) : List α := (hlinSpec r).choose_spec.choose
  let linB (r : linRules) : g.NT := (hlinSpec r).choose_spec.choose_spec.choose
  have hlinOut (r : linRules) :
      r.1.output = (linU r).map Symbol.terminal ++ [Symbol.nonterminal (linB r)] ++
        (linV r).map Symbol.terminal :=
    (hlinSpec r).choose_spec.choose_spec.choose_spec
  have htermSpec : ∀ r : termRules, ∃ u : List α, r.1.output = u.map Symbol.terminal :=
    fun r => (Finset.mem_filter.mp r.2).2
  let termU (r : termRules) : List α := (htermSpec r).choose
  have htermOut (r : termRules) : r.1.output = (termU r).map Symbol.terminal :=
    (htermSpec r).choose_spec
  -- Finite token alphabet: `inl r` (left half), `inr (inl r)` (middle terminal), `inr (inr r)` (right half).
  let Tok := linRules ⊕ (termRules ⊕ linRules)
  let hDyck : Tok → List Dyck2Sym := fun tok =>
    match tok with
    | Sum.inl r => encodeDyckN n (Bracket.open_ (eRule r))
    | Sum.inr (Sum.inl _) => []
    | Sum.inr (Sum.inr r) => encodeDyckN n (Bracket.close (eRule r))
  let hOut : Tok → List α := fun tok =>
    match tok with
    | Sum.inl r => linU r
    | Sum.inr (Sum.inl r) => termU r
    | Sum.inr (Sum.inr r) => linV r
  -- Regular language `R` checking valid left-phase nonterminal transitions + 1 terminal rule + right phase.
  let Q := Option (Option activeNTs)
  have hinit_nt : g.initial ∈ activeNTs := Finset.mem_insert_self _ _
  have hlinB_nt : ∀ r : linRules, linB r ∈ activeNTs := by
    intro r
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r.1, (Finset.mem_filter.mp r.2).1, ?_⟩)
    refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr ?_)
    refine List.mem_filterMap.mpr ⟨Symbol.nonterminal (linB r), ?_, rfl⟩
    rw [hlinOut r]; simp
  let RDFA : DFA Tok Q :=
    { step := fun q tok => match q, tok with
        | none, _ => none
        | some (some A), Sum.inl r =>
          if r.1.input = A.1 then some (some ⟨linB r, hlinB_nt r⟩) else none
        | some (some A), Sum.inr (Sum.inl r) =>
          if r.1.input = A.1 then some none else none
        | some (some _), Sum.inr (Sum.inr _) => none
        | some none, Sum.inr (Sum.inr _) => some none
        | some none, _ => none
      start := some (some ⟨g.initial, hinit_nt⟩)
      accept := {some none} }
  let R : Language Tok := RDFA.accepts
  have hR : R.IsRegular := ⟨Q, inferInstance, RDFA, rfl⟩
  have hRDFA_dead : ∀ ts : List Tok, RDFA.evalFrom none ts = none := by
    intro ts; induction ts with | nil => rfl | cons _ _ ih => exact ih
  have hRDFA_right : ∀ ts : List Tok,
      RDFA.evalFrom (some none) ts = some none ↔
        ∃ rs : List linRules, ts = rs.map (fun r => Sum.inr (Sum.inr r)) := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [DFA.evalFrom_cons]
      cases t with
      | inl _ =>
        change RDFA.evalFrom none ts = some none ↔ _
        rw [hRDFA_dead]; simp
        intro rs hrs; cases rs <;> simp at hrs
      | inr t' =>
        cases t' with
        | inl _ =>
          change RDFA.evalFrom none ts = some none ↔ _
          rw [hRDFA_dead]; simp
          intro rs hrs
          cases rs with
          | nil => simp at hrs
          | cons _ _ =>
            simp only [List.map_cons, List.cons.injEq] at hrs
            cases hrs.1
        | inr r =>
          change RDFA.evalFrom (some none) ts = some none ↔ _
          rw [ih]
          constructor
          · rintro ⟨rs, rfl⟩; exact ⟨r :: rs, rfl⟩
          · rintro ⟨rs, hrs⟩
            cases rs with
            | nil => simp at hrs
            | cons r' rs' =>
              simp only [List.map_cons, List.cons.injEq] at hrs
              exact ⟨rs', hrs.2⟩
  -- Clean recursive predicate for a valid left-phase chain of linear rules ending at `tr`.
  let VLC := ValidLeftChain (fun r : linRules => r.1.input) linB (fun tr : termRules => tr.1.input)
  have hRDFA_left : ∀ (ts : List Tok) (A : activeNTs),
      RDFA.evalFrom (some (some A)) ts = some none ↔
        ∃ (ls rs : List linRules) (tr : termRules),
          ts = ls.map Sum.inl ++ [Sum.inr (Sum.inl tr)] ++ rs.map (fun r => Sum.inr (Sum.inr r)) ∧
          VLC A.1 ls tr := by
    intro ts
    induction ts with
    | nil =>
      intro A
      simp only [DFA.evalFrom_nil]
      constructor
      · intro h; cases h
      · rintro ⟨ls, rs, tr, heq, _⟩
        have hl := congr_arg List.length heq; simp at hl
    | cons t ts ih =>
      intro A
      rw [DFA.evalFrom_cons]
      cases t with
      | inl r =>
        change RDFA.evalFrom (if r.1.input = A.1 then some (some ⟨linB r, hlinB_nt r⟩) else none) ts =
          some none ↔ _
        by_cases hrin : r.1.input = A.1
        · simp only [hrin, ite_true, ih ⟨linB r, hlinB_nt r⟩]
          constructor
          · rintro ⟨ls, rs, tr, rfl, hvc⟩
            exact ⟨r :: ls, rs, tr, by simp [List.append_assoc], hrin, hvc⟩
          · rintro ⟨ls, rs, tr, heq, hvc⟩
            cases ls with
            | nil => simp at heq
            | cons r' ls' =>
              simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
              have hr_eq : r = r' := Sum.inl.inj heq.1
              subst hr_eq
              exact ⟨ls', rs, tr, heq.2, hvc.2⟩
        · simp only [hrin, ite_false, hRDFA_dead]
          constructor
          · intro h; cases h
          · rintro ⟨ls, rs, tr, heq, hvc⟩
            cases ls with
            | nil => simp at heq
            | cons r' ls' =>
              simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
              have hr_eq : r = r' := Sum.inl.inj heq.1
              subst hr_eq
              exact absurd hvc.1 hrin
      | inr t' =>
        cases t' with
        | inl tr =>
          change RDFA.evalFrom (if tr.1.input = A.1 then some none else none) ts = some none ↔ _
          by_cases hrin : tr.1.input = A.1
          · simp only [hrin, ite_true, hRDFA_right]
            constructor
            · rintro ⟨rs, rfl⟩
              exact ⟨[], rs, tr, by simp, hrin⟩
            · rintro ⟨ls, rs, tr', heq, _⟩
              cases ls with
              | nil =>
                simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq] at heq
                exact ⟨rs, heq.2⟩
              | cons _ _ => simp at heq
          · simp only [hrin, ite_false, hRDFA_dead]
            constructor
            · intro h; cases h
            · rintro ⟨ls, rs, tr', heq, hvc⟩
              cases ls with
              | nil =>
                simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq] at heq
                have htr_eq : tr = tr' := Sum.inl.inj (Sum.inr.inj heq.1)
                subst htr_eq
                exact absurd hvc hrin
              | cons _ _ => simp at heq
        | inr _ =>
          change RDFA.evalFrom none ts = some none ↔ _
          rw [hRDFA_dead]
          constructor
          · intro h; cases h
          · rintro ⟨ls, rs, tr, heq, _⟩
            cases ls with
            | nil =>
              simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq] at heq
              cases heq.1
            | cons _ _ => simp at heq
  have hvc_to_chain : ∀ (ls : List linRules) (A : g.NT) (tr : termRules),
      VLC A ls tr →
      LinChain g A (ls.map Subtype.val ++ [tr.1])
        (ls.flatMap linU) (termU tr) (ls.reverse.flatMap linV) := by
    intro ls
    induction ls with
    | nil =>
      intro A tr hvc
      exact LinChain.term (Finset.mem_filter.mp tr.2).1 hvc (htermOut tr)
    | cons r ls ih =>
      intro A tr ⟨hrin, hvc⟩
      simpa [List.reverse_cons, List.flatMap_append] using
        LinChain.step (Finset.mem_filter.mp r.2).1 hrin (hlinOut r) (ih (linB r) tr hvc)
  -- Uniqueness of terminal/linear decomposition of a rule RHS.
  have hlin_decomp_eq : ∀ {u₁ v₁ u₂ v₂ : List α} {B₁ B₂ : g.NT},
      u₁.map Symbol.terminal ++ [Symbol.nonterminal B₁] ++ v₁.map Symbol.terminal =
      u₂.map Symbol.terminal ++ [Symbol.nonterminal B₂] ++ v₂.map Symbol.terminal →
      u₁ = u₂ ∧ B₁ = B₂ ∧ v₁ = v₂ := by
    intro u₁
    induction u₁ with
    | nil =>
      intro v₁ u₂ v₂ B₁ B₂ heq
      cases u₂ with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at heq
        exact ⟨rfl, heq.1, List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) heq.2⟩
      | cons _ _ => simp at heq
    | cons a as ih =>
      intro v₁ u₂ v₂ B₁ B₂ heq
      cases u₂ with
      | nil => simp at heq
      | cons b bs =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, Symbol.terminal.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := ih heq.2
        exact ⟨by rw [heq.1], rfl, rfl⟩
  have hchain_to_vc : ∀ {A : g.NT} {rs : List (ContextFreeRule α g.NT)} {u mid v : List α},
      LinChain g A rs u mid v →
      ∃ (ls : List linRules) (tr : termRules),
        VLC A ls tr ∧ ls.flatMap linU = u ∧ termU tr = mid ∧
          ls.reverse.flatMap linV = v := by
    intro A rs u mid v hc
    induction hc with
    | @term A r u hr hin hout =>
      let tr : termRules := ⟨r, Finset.mem_filter.mpr ⟨hr, u, hout⟩⟩
      have hu_eq : termU tr = u :=
        List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) ((htermOut tr).symm.trans hout)
      exact ⟨[], tr, hin, rfl, hu_eq, rfl⟩
    | @step A B r rs u₁ v₁ u₂ mid v₂ hr hin hout _ ih =>
      let rl : linRules := ⟨r, Finset.mem_filter.mpr ⟨hr, u₁, v₁, B, hout⟩⟩
      obtain ⟨hu1, hBeq, hv1⟩ := hlin_decomp_eq ((hlinOut rl).symm.trans hout)
      obtain ⟨ls, tr, hvc, hlu, htm, hlv⟩ := ih
      refine ⟨rl :: ls, tr, ⟨hin, hBeq ▸ hvc⟩, ?_, htm, ?_⟩
      · simp [hu1, hlu]
      · simp [List.reverse_cons, List.flatMap_append, hv1, hlv]
  -- Assemble `g.language = homImg hOut (invHom hDyck linearDyck2Lang ⊓ R)`.
  have hLinRep : g.language = homImg hOut (invHom hDyck linearDyck2Lang ⊓ R) := by
    have hdyck_decomp : ∀ (ls rs : List linRules) (tr : termRules),
        homWord hDyck (ls.map Sum.inl ++ [Sum.inr (Sum.inl tr)] ++
          rs.map (fun r => Sum.inr (Sum.inr r))) =
        homWord (encodeDyckN n) ((ls.map eRule).map Bracket.open_) ++
          homWord (encodeDyckN n) ((rs.map eRule).map Bracket.close) := by
      intro ls rs tr
      have h1 : homWord hDyck (ls.map Sum.inl) =
          homWord (encodeDyckN n) ((ls.map eRule).map Bracket.open_) := by
        induction ls with | nil => rfl | cons r ls ih => simp [hDyck, ih]
      have h2 : homWord hDyck (rs.map (fun r => Sum.inr (Sum.inr r))) =
          homWord (encodeDyckN n) ((rs.map eRule).map Bracket.close) := by
        induction rs with | nil => rfl | cons r rs ih => simp [hDyck, ih]
      simp [homWord_append, hDyck, h1, h2]
    have hout_decomp : ∀ (ls rs : List linRules) (tr : termRules),
        homWord hOut (ls.map Sum.inl ++ [Sum.inr (Sum.inl tr)] ++
          rs.map (fun r => Sum.inr (Sum.inr r))) =
        ls.flatMap linU ++ termU tr ++ rs.flatMap linV := by
      intro ls rs tr
      have h1 : homWord hOut (ls.map Sum.inl) = ls.flatMap linU := by
        induction ls with | nil => rfl | cons r ls ih => simp [hOut, ih]
      have h2 : homWord hOut (rs.map (fun r => Sum.inr (Sum.inr r))) = rs.flatMap linV := by
        induction rs with | nil => rfl | cons r rs ih => simp [hOut, ih]
      simp [homWord_append, hOut, h1, h2]
    ext w
    rw [ContextFreeGrammar.mem_language_iff, mem_homImg]
    constructor
    · intro hd
      obtain ⟨rs, u, mid, v, rfl, hch⟩ := derives_of_linear_exists_linChain hlin hd
      obtain ⟨ls, tr, hvc, hlu, htm, hlv⟩ := hchain_to_vc hch
      let ts : List Tok :=
        ls.map Sum.inl ++ [Sum.inr (Sum.inl tr)] ++ ls.reverse.map (fun r => Sum.inr (Sum.inr r))
      refine ⟨ts, ⟨?_, (hRDFA_left ts ⟨g.initial, hinit_nt⟩).mpr ⟨ls, ls.reverse, tr, rfl, hvc⟩⟩, ?_⟩
      · change IsLinearDyck2 (homWord hDyck ts)
        rw [hdyck_decomp, encodeDyckN_linear_opens_closes]
        simp [List.map_reverse]
      · rw [hout_decomp, hlu, htm, hlv]
    · rintro ⟨ts, ⟨hdyck, hRmem⟩, rfl⟩
      obtain ⟨ls, rs, tr, rfl, hvc⟩ := (hRDFA_left ts ⟨g.initial, hinit_nt⟩).mp hRmem
      have hd_mem : IsLinearDyck2 (homWord hDyck
          (ls.map Sum.inl ++ [Sum.inr (Sum.inl tr)] ++ rs.map (fun r => Sum.inr (Sum.inr r)))) := hdyck
      rw [hdyck_decomp, encodeDyckN_linear_opens_closes] at hd_mem
      have hrs_eq : rs = ls.reverse := by
        apply List.map_injective_iff.mpr eRule.injective
        simpa [List.map_reverse] using hd_mem
      subst hrs_eq
      rw [hout_decomp]
      exact linChain_derives (hvc_to_chain ls g.initial tr hvc)
  rw [hLinRep]
  intro ℱ hFT hLD2
  exact hFT.closed_hom hOut _
    (hFT.closed_interReg _ R (hFT.closed_invHom hDyck linearDyck2Lang hLD2) hR)

/-- **`LinearCFL` Principal Full Trio Characterization (`linearCFL_eq_principalFullTrio`):**
A language `L` over a finite alphabet is linear context-free iff it belongs to
`principalFullTrio linearDyck2Lang`. -/
theorem linearCFL_eq_principalFullTrio {α : Type} [Fintype α] (L : Language α) :
    LinearCFLFamily L ↔ principalFullTrio linearDyck2Lang L := by
  constructor
  · exact linearCFL_in_principalFullTrio
  · intro hP
    obtain ⟨M, rfl⟩ := (principalFullTrio_eq_aTransducerImages linearDyck2Lang L).mp hP
    exact aTransducer_linearDyck2_isLinearCFL M

/-- `LinearCFLFamily` is a Full Trio. -/
theorem linearCFL_isFullTrio : IsFullTrio LinearCFLFamily where
  closed_hom := fun h L hL =>
    (linearCFL_eq_principalFullTrio _).mpr
      ((principalFullTrio_isFullTrio linearDyck2Lang).closed_hom h L
        ((linearCFL_eq_principalFullTrio L).mp hL))
  closed_invHom := fun h L hL =>
    (linearCFL_eq_principalFullTrio _).mpr
      ((principalFullTrio_isFullTrio linearDyck2Lang).closed_invHom h L
        ((linearCFL_eq_principalFullTrio L).mp hL))
  closed_interReg := fun L R hL hR =>
    (linearCFL_eq_principalFullTrio _).mpr
      ((principalFullTrio_isFullTrio linearDyck2Lang).closed_interReg L R
        ((linearCFL_eq_principalFullTrio L).mp hL) hR)

/-- Linear context-free languages are closed under binary union. -/
theorem linearCFL_closed_union {α : Type} {L₁ L₂ : Language α}
    (h₁ : IsLinearContextFree L₁) (h₂ : IsLinearContextFree L₂) :
    IsLinearContextFree (L₁ + L₂) := by
  classical
  obtain ⟨g₁, hlin₁, rfl⟩ := h₁
  obtain ⟨g₂, hlin₂, rfl⟩ := h₂
  refine ⟨unionGrammar g₁ g₂, ?_, unionGrammar_language g₁ g₂⟩
  intro r hr
  rcases (mem_unionGrammar_rules g₁ g₂ r).mp hr with
    rfl | rfl | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩
  · exact Or.inr ⟨[], [], some (Sum.inl g₁.initial), rfl⟩
  · exact Or.inr ⟨[], [], some (Sum.inr g₂.initial), rfl⟩
  · rcases hlin₁ r₁ hr₁ with ⟨u, hu⟩ | ⟨u, v, B, huv⟩
    · exact Or.inl ⟨u, by simp [liftRule, hu, liftSymbol, List.map_map, Function.comp_def]; rfl⟩
    · exact Or.inr ⟨u, v, some (Sum.inl B),
        by simp [liftRule, huv, liftSymbol, List.map_map, Function.comp_def]; rfl⟩
  · rcases hlin₂ r₂ hr₂ with ⟨u, hu⟩ | ⟨u, v, B, huv⟩
    · exact Or.inl ⟨u, by simp [liftRule, hu, liftSymbol, List.map_map, Function.comp_def]; rfl⟩
    · exact Or.inr ⟨u, v, some (Sum.inr B),
        by simp [liftRule, huv, liftSymbol, List.map_map, Function.comp_def]; rfl⟩

/-- **`LinearCFL` is a Full Semi-AFL (`linearCFL_isFullSemiAFL`):**
Closed under arbitrary homomorphisms, inverse homomorphisms, regular intersection, and
binary union. -/
theorem linearCFL_isFullSemiAFL : IsFullSemiAFL LinearCFLFamily where
  toIsFullTrio := linearCFL_isFullTrio
  closed_union := fun _ _ h₁ h₂ => linearCFL_closed_union h₁ h₂

/-! ### Linear Pumping Lemma and Strict `FullSemiAFL ⊊ FullAFL` Separation -/

-- Prefix-segment of a `LinChain`: stepping from `A` to `B` in `k` steps with outer words `u, v`.
private inductive LinSeg {T : Type} (g : ContextFreeGrammar T) :
    ℕ → g.NT → g.NT → List T → List T → Prop
  | refl (A : g.NT) : LinSeg g 0 A A [] []
  | step {k : ℕ} {A B C : g.NT} {r : ContextFreeRule T g.NT} {u₁ v₁ u₂ v₂ : List T}
      (hr : r ∈ g.rules) (hin : r.input = A)
      (hout : r.output = u₁.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v₁.map Symbol.terminal)
      (hrest : LinSeg g k B C u₂ v₂) :
      LinSeg g (k + 1) A C (u₁ ++ u₂) (v₂ ++ v₁)

private theorem linSeg_derives {T : Type} {g : ContextFreeGrammar T}
    {k : ℕ} {A B : g.NT} {u v : List T} (h : LinSeg g k A B u v) :
    g.Derives [Symbol.nonterminal A]
      (u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal) := by
  induction h with
  | refl A => simpa using ContextFreeGrammar.Derives.refl [Symbol.nonterminal A]
  | @step k A B C r u₁ v₁ u₂ v₂ hr hin hout _ ih =>
    subst hin
    have h1 : g.Produces [Symbol.nonterminal r.input]
        (u₁.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v₁.map Symbol.terminal) := by
      rw [← hout]; exact ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
    simpa [List.map_append, List.append_assoc] using
      h1.trans_derives ((ih.append_left (u₁.map Symbol.terminal)).append_right (v₁.map Symbol.terminal))

private theorem linSeg_pow {T : Type} {g : ContextFreeGrammar T}
    {m : ℕ} {A : g.NT} {v y : List T} (h : LinSeg g m A A v y) :
    ∀ k : ℕ, g.Derives [Symbol.nonterminal A]
      ((wordPow v k).map Symbol.terminal ++ [Symbol.nonterminal A] ++ (wordPow y k).map Symbol.terminal) := by
  intro k
  induction k with
  | zero => simpa [wordPow] using ContextFreeGrammar.Derives.refl [Symbol.nonterminal A]
  | succ k ih =>
    have h1 := linSeg_derives h
    have h2 := (ih.append_left (v.map Symbol.terminal)).append_right (y.map Symbol.terminal)
    have hpow : wordPow y (k + 1) = wordPow y k ++ y := by
      have := wordPow_add y k 1
      simpa [wordPow] using this
    rw [hpow]
    simpa [wordPow, List.map_append, List.append_assoc] using h1.trans h2

-- Length bound for any `LinSeg` when every rule RHS has length `≤ M`.
private theorem linSeg_length_le {T : Type} {g : ContextFreeGrammar T} {M : ℕ}
    (hM : ∀ r ∈ g.rules, r.output.length ≤ M)
    {k : ℕ} {A B : g.NT} {u v : List T} (h : LinSeg g k A B u v) :
    u.length + v.length ≤ k * M := by
  induction h with
  | refl _ => simp
  | @step k A B C r u₁ v₁ u₂ v₂ hr _ hout _ ih =>
    have hstep : u₁.length + v₁.length ≤ M := by
      have hl := hM r hr
      rw [hout] at hl
      simp at hl
      omega
    simp only [List.length_append, Nat.succ_mul]
    omega

private theorem linChain_length_le {T : Type} {g : ContextFreeGrammar T} {M : ℕ}
    (hM : ∀ r ∈ g.rules, r.output.length ≤ M)
    {A : g.NT} {rs : List (ContextFreeRule T g.NT)} {u mid v : List T}
    (hc : LinChain g A rs u mid v) :
    u.length + mid.length + v.length ≤ rs.length * M := by
  induction hc with
  | @term A r u hr _ hout =>
    have hl := hM r hr; rw [hout] at hl; simp at hl ⊢; omega
  | @step A B r rs u₁ v₁ u₂ mid v₂ hr _ hout _ ih =>
    have hstep : u₁.length + v₁.length ≤ M := by
      have hl := hM r hr; rw [hout] at hl; simp at hl; omega
    simp only [List.length_cons, List.length_append, Nat.succ_mul]
    omega

-- Prefix `LinSeg` composition with `LinChain` gives a `LinChain` of length `k + rs.length`.
private theorem linSeg_append_linChain {T : Type} {g : ContextFreeGrammar T}
    {k : ℕ} {A B : g.NT} {u₁ v₁ u₂ mid v₂ : List T} {rs : List (ContextFreeRule T g.NT)}
    (hs : LinSeg g k A B u₁ v₁) (hc : LinChain g B rs u₂ mid v₂) :
    ∃ rs' : List (ContextFreeRule T g.NT), rs'.length = k + rs.length ∧
      LinChain g A rs' (u₁ ++ u₂) mid (v₂ ++ v₁) := by
  induction hs with
  | refl _ => exact ⟨rs, by simp, by simpa using hc⟩
  | @step k A B C r a₁ b₁ a₂ b₂ hr hin hout _ ih =>
    obtain ⟨rs', hlen, hch⟩ := ih hc
    refine ⟨r :: rs', by simp [hlen]; omega, ?_⟩
    simpa [List.append_assoc] using LinChain.step hr hin hout hch

/-- **Linear Pumping Lemma (`linearCFL_pumping_lemma`):**
For every linear context-free language `L : Language T`, there exists a pumping constant
`P ≥ 1` such that every word `w ∈ L` of length `≥ P` decomposes as `w = u ++ v ++ x ++ y ++ z`
with `u.length + v.length + y.length + z.length ≤ P`, `v ++ y ≠ []`, and
`∀ k : ℕ, u ++ wordPow v k ++ x ++ wordPow y k ++ z ∈ L`. -/
theorem linearCFL_pumping_lemma {T : Type} {L : Language T} (hL : IsLinearContextFree L) :
    ∃ P : ℕ, 0 < P ∧ ∀ w ∈ L, P ≤ w.length →
      ∃ u v x y z : List T,
        w = u ++ v ++ x ++ y ++ z ∧
        u.length + v.length + y.length + z.length ≤ P ∧
        v ++ y ≠ [] ∧
        ∀ k : ℕ, u ++ wordPow v k ++ x ++ wordPow y k ++ z ∈ L := by
  classical
  obtain ⟨g, hlin, rfl⟩ := hL
  let activeNTs : Finset g.NT :=
    insert g.initial (g.rules.biUnion (fun r =>
      insert r.input (r.output.filterMap (fun s => match s with
        | Symbol.nonterminal B => some B | Symbol.terminal _ => none)).toFinset))
  let M : ℕ := (g.rules.image (fun r => r.output.length)).max.unbotD 0 + 1
  have hM : ∀ r ∈ g.rules, r.output.length ≤ M := by
    intro r hr
    have hmem : r.output.length ∈ g.rules.image (fun r => r.output.length) :=
      Finset.mem_image.mpr ⟨r, hr, rfl⟩
    have hle := Finset.le_max hmem
    cases hm : (g.rules.image (fun r => r.output.length)).max with
    | bot => rw [hm] at hle; cases hle
    | coe m =>
      rw [hm] at hle
      have hle' : r.output.length ≤ m := WithBot.coe_le_coe.mp hle
      simp only [M, hm, WithBot.unbotD_coe]
      omega
  let N := activeNTs.card
  let P := (N + 1) * M + 1
  refine ⟨P, Nat.succ_pos _, fun w hw hlen => ?_⟩
  -- Pick a shortest-length `LinChain` deriving `w`.
  have hex : ∃ n : ℕ, ∃ (rs : List (ContextFreeRule T g.NT)) (u mid v : List T),
      rs.length = n ∧ w = u ++ mid ++ v ∧ LinChain g g.initial rs u mid v := by
    obtain ⟨rs, u, mid, v, hw_eq, hc⟩ := derives_of_linear_exists_linChain hlin hw
    exact ⟨rs.length, rs, u, mid, v, rfl, hw_eq, hc⟩
  let n_min := Nat.find hex
  have hn_spec := Nat.find_spec hex
  have hn_min : ∀ m < n_min, ¬ ∃ (rs : List (ContextFreeRule T g.NT)) (u mid v : List T),
      rs.length = m ∧ w = u ++ mid ++ v ∧ LinChain g g.initial rs u mid v :=
    fun m hm => Nat.find_min hex hm
  obtain ⟨rs, u0, mid0, v0, hrslen, hw_eq, hchain⟩ := hn_spec
  -- Since `w.length ≥ (N + 1) * M + 1`, we MUST have `rs.length ≥ N + 2`, so `N < rs.length`.
  have hN_lt : N + 1 < rs.length := by
    have hbound := linChain_length_le hM hchain
    have hwl : w.length = u0.length + mid0.length + v0.length := by
      rw [hw_eq]; simp [List.length_append, Nat.add_assoc]
    by_contra hle
    have h1 : rs.length ≤ N + 1 := by omega
    have h2 : rs.length * M ≤ (N + 1) * M := Nat.mul_le_mul_right M h1
    omega
  -- Pigeonhole on the first `N + 1` nonterminals along the shortest `LinChain` `rs`.
  have hcard : Fintype.card activeNTs < Fintype.card (Fin (N + 1)) := by
    simp [N]
  have hchain_head_input : ∀ {A : g.NT} {r : ContextFreeRule T g.NT} {rs' : List (ContextFreeRule T g.NT)}
      {u m v : List T}, LinChain g A (r :: rs') u m v → r.input = A := by
    intro A r rs' u m v hc
    cases hc with
    | term _ hin _ => exact hin
    | step _ hin _ _ => exact hin
  -- Since `rs` has length `> N + 1`, map `i : Fin (N + 1)` to `(rs.get ⟨i.1, _⟩).input` directly!
  have hnt_mem : ∀ (i : Fin (N + 1)), (rs.get ⟨i.1, by omega⟩).input ∈ activeNTs := by
    intro i
    -- Prove every rule in a `LinChain` belongs to `g.rules`.
    have hrules : ∀ {A : g.NT} {rs' : List (ContextFreeRule T g.NT)} {u m v : List T},
        LinChain g A rs' u m v → ∀ r ∈ rs', r ∈ g.rules := by
      intro A rs' u m v hc
      induction hc with
      | term hr _ _ => intro r' hr'; simp only [List.mem_singleton] at hr'; exact hr' ▸ hr
      | step hr _ _ _ ih =>
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr''
        · exact hr
        · exact ih r' hr''
    have hr_in : rs.get ⟨i.1, by omega⟩ ∈ g.rules := hrules hchain _ (List.get_mem rs _)
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_, hr_in, Finset.mem_insert_self _ _⟩)
  let NTFn : Fin (N + 1) → activeNTs := fun i => ⟨(rs.get ⟨i.1, by omega⟩).input, hnt_mem i⟩
  obtain ⟨i', j', hne', hBeq'⟩ := Fintype.exists_ne_map_eq_of_card_lt NTFn hcard
  have hsplit_exact : ∀ (k : ℕ) {A : g.NT} {rs' : List (ContextFreeRule T g.NT)} {u m v : List T},
      LinChain g A rs' u m v → (hk : k < rs'.length) →
      ∃ (u₁ u₂ v₁ v₂ : List T),
        u = u₁ ++ u₂ ∧ v = v₂ ++ v₁ ∧
        LinSeg g k A (rs'.get ⟨k, hk⟩).input u₁ v₁ ∧
        LinChain g (rs'.get ⟨k, hk⟩).input (rs'.drop k) u₂ m v₂ := by
    intro k
    induction k with
    | zero =>
      intro A rs' u m v hc hk
      cases rs' with
      | nil => simp at hk
      | cons r rs'' =>
        have hin := hchain_head_input hc
        refine ⟨[], u, [], v, by simp, by simp, ?_, ?_⟩
        · simpa [hin] using LinSeg.refl A
        · simpa [hin] using hc
    | succ k ihk =>
      intro A rs' u m v hc hk
      cases hc with
      | term _ _ _ => simp at hk
      | @step A B r rs'' u₁ v₁ u₂ m v₂ hr hin hout hrest =>
        have hk' : k < rs''.length := by simp at hk; omega
        obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, hseg, hch⟩ := ihk hrest hk'
        refine ⟨u₁ ++ a₁, a₂, b₁ ++ v₁, b₂, by simp [List.append_assoc], by simp [List.append_assoc],
          ?_, ?_⟩
        · simpa using LinSeg.step hr hin hout hseg
        · simpa using hch
  -- WLOG `i'.1 < j'.1` via explicit cases!
  have hmain : ∀ (a b : Fin (N + 1)), a.1 < b.1 → NTFn a = NTFn b →
      ∃ u v x y z : List T,
        w = u ++ v ++ x ++ y ++ z ∧
        u.length + v.length + y.length + z.length ≤ P ∧
        v ++ y ≠ [] ∧
        ∀ k : ℕ, u ++ wordPow v k ++ x ++ wordPow y k ++ z ∈ g.language := by
    intro a b hab hEq
    have hAeq : (rs.get ⟨a.1, by omega⟩).input = (rs.get ⟨b.1, by omega⟩).input :=
      congr_arg Subtype.val hEq
    obtain ⟨u_a, u_rest, v_a, v_rest, hu0_a, hv0_a, hseg_a, hch_a⟩ :=
      hsplit_exact a.1 hchain (by omega)
    have hba_lt : b.1 - a.1 < (rs.drop a.1).length := by simp; omega
    obtain ⟨v_cyc, u_in, y_cyc, v_in, hu_rest, hv_rest, hseg_ab, hch_b⟩ :=
      hsplit_exact (b.1 - a.1) hch_a hba_lt
    have hget_drop : ((rs.drop a.1).get ⟨b.1 - a.1, hba_lt⟩).input =
        (rs.get ⟨a.1, by omega⟩).input := by
      have hidx : a.1 + (b.1 - a.1) = b.1 := by omega
      have hgd : (rs.drop a.1).get ⟨b.1 - a.1, hba_lt⟩ = rs.get ⟨b.1, by omega⟩ := by
        simp [List.getElem_drop, hidx]
      rw [hgd, hAeq]
    rw [hget_drop] at hseg_ab hch_b
    refine ⟨u_a, v_cyc, u_in ++ mid0 ++ v_in, y_cyc, v_a, ?_, ?_, ?_, ?_⟩
    · rw [hw_eq, hu0_a, hu_rest, hv0_a, hv_rest]
      simp [List.append_assoc]
    · have h1 := linSeg_length_le hM hseg_a
      have h2 := linSeg_length_le hM hseg_ab
      have hmul : a.1 * M + (b.1 - a.1) * M = b.1 * M := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hab)]
      have hb_le : b.1 * M ≤ (N + 1) * M := Nat.mul_le_mul_right M (by omega)
      simp only [P]
      omega
    · -- Nonemptiness `v_cyc ++ y_cyc ≠ []` by minimality of `n_min = rs.length`!
      intro hvy_nil
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hvy_nil
      obtain ⟨rs_short, hshort_len, hshort_ch⟩ := linSeg_append_linChain hseg_a hch_b
      have hlt_min : rs_short.length < n_min := by
        rw [hshort_len, List.length_drop, List.length_drop]
        change _ < Nat.find hex
        rw [← hrslen]
        omega
      have hw_short : w = (u_a ++ u_in) ++ mid0 ++ (v_in ++ v_a) := by
        rw [hw_eq, hu0_a, hu_rest, hv0_a, hv_rest]; simp [List.append_assoc]
      exact hn_min rs_short.length hlt_min ⟨rs_short, u_a ++ u_in, mid0, v_in ++ v_a,
        rfl, hw_short, hshort_ch⟩
    · intro k
      rw [ContextFreeGrammar.mem_language_iff]
      have hd_a := linSeg_derives hseg_a
      have hd_cyc := linSeg_pow hseg_ab k
      have hd_in := linChain_derives hch_b
      have hstep1 : g.Derives [Symbol.nonterminal g.initial]
          ((u_a ++ wordPow v_cyc k).map Symbol.terminal ++
            [Symbol.nonterminal (rs.get ⟨a.1, by omega⟩).input] ++
            (wordPow y_cyc k ++ v_a).map Symbol.terminal) := by
        simpa [List.map_append, List.append_assoc] using hd_a.trans
          ((hd_cyc.append_left (u_a.map Symbol.terminal)).append_right (v_a.map Symbol.terminal))
      have hstep2 := hstep1.trans
        (((hd_in.append_left ((u_a ++ wordPow v_cyc k).map Symbol.terminal)).append_right
          ((wordPow y_cyc k ++ v_a).map Symbol.terminal)))
      simpa [List.map_append, List.append_assoc] using hstep2
  by_cases hlt : i'.1 < j'.1
  · exact hmain i' j' hlt hBeq'
  · exact hmain j' i' (by omega) hBeq'.symm

/-- The language `{ 0ⁿ 1ⁿ | n : ℕ }` over `Fin 4`. -/
def anbnFin4 : Language (Fin 4) :=
  { w | ∃ n : ℕ, w = List.replicate n 0 ++ List.replicate n 1 }

/-- The language `{ 2ᵐ 3ᵐ | m : ℕ }` over `Fin 4`. -/
def cmddFin4 : Language (Fin 4) :=
  { w | ∃ m : ℕ, w = List.replicate m 2 ++ List.replicate m 3 }

/-- The concatenated witness language `{ 0ⁿ 1ⁿ 2ᵐ 3ᵐ | n, m : ℕ }` over `Fin 4`. -/
def anbncmdmLang : Language (Fin 4) :=
  anbnFin4 * cmddFin4

-- Helper: a generic `{ aⁿ bⁿ }` grammar over any alphabet is linear context-free.
private theorem repPair_isLinearCFL {α : Type} (a b : α) :
    IsLinearContextFree
      ({ w : List α | ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b } : Language α) := by
  classical
  let rNil : ContextFreeRule α Unit := ⟨(), []⟩
  let rWrap : ContextFreeRule α Unit :=
    ⟨(), [Symbol.terminal a, Symbol.nonterminal (), Symbol.terminal b]⟩
  let g : ContextFreeGrammar α := ⟨Unit, (), {rNil, rWrap}⟩
  have hlin : IsLinearCFG g := by
    intro r hr
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Or.inl ⟨[], rfl⟩
    · exact Or.inr ⟨[a], [b], (), rfl⟩
  refine ⟨g, hlin, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro hd
    obtain ⟨rs, u, mid, v, rfl, hch⟩ := derives_of_linear_exists_linChain hlin hd
    have hch_eq : ∀ {A : g.NT} {rs' : List (ContextFreeRule α g.NT)} {x m y : List α},
        LinChain g A rs' x m y → ∃ n : ℕ, x ++ m ++ y = List.replicate n a ++ List.replicate n b := by
      intro A rs' x m y hc
      induction hc with
      | @term _ r u hr _ hout =>
        simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · have hu : u = [] := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hout.symm
          exact ⟨0, by simp [hu]⟩
        · have hmem : Symbol.nonterminal () ∈ (u.map Symbol.terminal : List (Symbol α Unit)) := by
            rw [← hout]; simp [rWrap]
          obtain ⟨_, _, hne⟩ := List.mem_map.mp hmem; cases hne
      | @step _ B r _ u₁ v₁ u₂ m' v₂ hr _ hout _ ih =>
        simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · have hl := congr_arg List.length hout; simp at hl
        · obtain ⟨n, hn⟩ := ih
          have hu1 : u₁ = [a] := by
            cases u₁ with
            | nil => simp [rWrap] at hout
            | cons x xs =>
              cases xs with
              | nil => simp [rWrap] at hout; exact congr_arg List.singleton hout.1.symm
              | cons _ _ => simp [rWrap] at hout
          have hv1 : v₁ = [b] := by
            subst hu1
            simp only [rWrap, List.map_singleton, List.singleton_append] at hout
            have hv : [Symbol.terminal b] = v₁.map Symbol.terminal :=
              (List.cons.inj (List.cons.inj hout).2).2
            cases v₁ with
            | nil => simp at hv
            | cons x xs =>
              cases xs with
              | nil => simp at hv; exact congr_arg List.singleton hv.symm
              | cons _ _ => simp at hv
          subst hu1; subst hv1
          refine ⟨n + 1, ?_⟩
          rw [List.replicate_succ, List.replicate_succ']
          simpa [List.append_assoc] using congr_arg (fun t => a :: t ++ [b]) hn
    exact hch_eq hch
  · rintro ⟨n, rfl⟩
    induction n with
    | zero =>
      exact ContextFreeGrammar.Produces.single
        ⟨rNil, by simp [g], ContextFreeRule.Rewrites.input_output⟩
    | succ n ih =>
      have hst : g.Produces [Symbol.nonterminal ()]
          [Symbol.terminal a, Symbol.nonterminal (), Symbol.terminal b] :=
        ⟨rWrap, by simp [g], ContextFreeRule.Rewrites.input_output⟩
      have h1 := (ih.append_left [Symbol.terminal a]).append_right [Symbol.terminal b]
      rw [List.replicate_succ, List.replicate_succ']
      simpa [List.map_append, List.append_assoc] using hst.trans_derives h1

/-- `anbnFin4` is linear context-free. -/
theorem anbnFin4_isLinearCFL : LinearCFLFamily anbnFin4 :=
  repPair_isLinearCFL (0 : Fin 4) 1

/-- `cmddFin4` is linear context-free. -/
theorem cmddFin4_isLinearCFL : LinearCFLFamily cmddFin4 :=
  repPair_isLinearCFL (2 : Fin 4) 3

/-- `anbncmdmLang` is context-free (as the concatenation of two linear CFLs). -/
theorem anbncmdmLang_isContextFree : CFLFamily anbncmdmLang :=
  cfl_isFullAFL.closed_concat anbnFin4 cmddFin4
    (linearCFL_subset_cfl anbnFin4_isLinearCFL)
    (linearCFL_subset_cfl cmddFin4_isLinearCFL)

/-- **Strict Non-Linearity of `{ aⁿ bⁿ cᵐ dᵐ }` (`anbncmdmLang_not_linearCFL`):**
By the Linear Pumping Lemma, `anbncmdmLang = anbnFin4 * cmddFin4` is NOT linear
context-free. -/
theorem anbncmdmLang_not_linearCFL : ¬ LinearCFLFamily anbncmdmLang := by
  intro hlin
  obtain ⟨P, hPpos, hpump⟩ := linearCFL_pumping_lemma hlin
  let w : List (Fin 4) :=
    List.replicate P 0 ++ List.replicate P 1 ++ List.replicate P 2 ++ List.replicate P 3
  have hw_mem : w ∈ anbncmdmLang :=
    ⟨List.replicate P 0 ++ List.replicate P 1, ⟨P, rfl⟩,
     List.replicate P 2 ++ List.replicate P 3, ⟨P, rfl⟩, by simp [w, List.append_assoc]⟩
  have hw_len : P ≤ w.length := by simp [w]
  obtain ⟨u, v, x, y, z, hw_split, hbound, hvyne, hk⟩ := hpump w hw_mem hw_len
  -- Pump with `k = 2`: `w' = u ++ v ++ v ++ x ++ y ++ y ++ z ∈ anbncmdmLang`.
  have hw2 : u ++ v ++ v ++ x ++ y ++ y ++ z ∈ anbncmdmLang := by
    simpa [wordPow, List.append_assoc] using hk 2
  -- Because `|u| + |v| ≤ P`, every symbol in `u ++ v` (hence `v`) is `0`.
  have hv_all0 : ∀ c ∈ v, c = (0 : Fin 4) := by
    intro c hc
    have hpre : u ++ v = w.take (u.length + v.length) := by
      have hgrp : w = (u ++ v) ++ (x ++ y ++ z) := by rw [hw_split]; simp [List.append_assoc]
      rw [hgrp, ← List.length_append, List.take_left]
    have htake : w.take (u.length + v.length) = List.replicate (u.length + v.length) (0 : Fin 4) := by
      have hle : u.length + v.length ≤ P := by omega
      simp only [w, List.append_assoc]
      rw [List.take_append_of_le_length (by simpa using hle), List.take_replicate,
        Nat.min_eq_left hle]
    have hc_uv : c ∈ u ++ v := List.mem_append_right u hc
    rw [hpre, htake] at hc_uv
    exact (List.mem_replicate.mp hc_uv).2
  -- Because `|y| + |z| ≤ P`, every symbol in `y ++ z` (hence `y`) is `3`.
  have hy_all3 : ∀ c ∈ y, c = (3 : Fin 4) := by
    intro c hc
    have hsuf : y ++ z = w.drop (w.length - (y.length + z.length)) := by
      have hlen_w : w.length = (u ++ v ++ x).length + (y.length + z.length) := by
        rw [hw_split]; simp [List.length_append]; omega
      rw [hlen_w, Nat.add_sub_cancel, hw_split]
      have hgrp : u ++ v ++ x ++ y ++ z = (u ++ v ++ x) ++ (y ++ z) := by simp [List.append_assoc]
      rw [hgrp, List.drop_left]
    have hdrop : w.drop (w.length - (y.length + z.length)) =
        List.replicate (y.length + z.length) (3 : Fin 4) := by
      have hle : y.length + z.length ≤ P := by omega
      have hlen3 : (List.replicate P (0 : Fin 4) ++ List.replicate P 1 ++ List.replicate P 2).length = 3 * P := by
        simp; omega
      have hlenw : w.length = 3 * P + P := by simp [w]; omega
      rw [hlenw]
      have hsub : 3 * P + P - (y.length + z.length) = 3 * P + (P - (y.length + z.length)) := by omega
      rw [hsub]
      simp only [w]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlen3,
        Nat.add_sub_cancel_left, List.drop_replicate]
      congr 1; omega
    have hc_yz : c ∈ y ++ z := List.mem_append_left z hc
    rw [hsuf, hdrop] at hc_yz
    exact (List.mem_replicate.mp hc_yz).2
  -- Count occurrences of `0, 1, 2, 3` in `w'` and compare!
  obtain ⟨s₁, ⟨n, rfl⟩, s₂, ⟨m, rfl⟩, heq2⟩ := hw2
  have hcnt : ∀ (c : Fin 4),
      (List.replicate n (0 : Fin 4) ++ List.replicate n 1 ++
        (List.replicate m 2 ++ List.replicate m 3)).count c =
      (u ++ v ++ v ++ x ++ y ++ y ++ z).count c := fun c => congr_arg (List.count c) heq2
  have hcnt_orig : ∀ (c : Fin 4),
      w.count c = (u ++ v ++ x ++ y ++ z).count c := fun c => congr_arg (List.count c) hw_split
  have hcnt_v0 : v.count 0 = v.length := List.count_eq_length.mpr (fun c hc => by simp [hv_all0 c hc])
  have hcnt_v1 : v.count 1 = 0 :=
    List.count_eq_zero.mpr (fun h => absurd (hv_all0 1 h) (by decide))
  have hcnt_v2 : v.count 2 = 0 :=
    List.count_eq_zero.mpr (fun h => absurd (hv_all0 2 h) (by decide))
  have hcnt_v3 : v.count 3 = 0 :=
    List.count_eq_zero.mpr (fun h => absurd (hv_all0 3 h) (by decide))
  have hcnt_y0 : y.count 0 = 0 :=
    List.count_eq_zero.mpr (fun h => absurd (hy_all3 0 h) (by decide))
  have hcnt_y1 : y.count 1 = 0 :=
    List.count_eq_zero.mpr (fun h => absurd (hy_all3 1 h) (by decide))
  have hcnt_y2 : y.count 2 = 0 :=
    List.count_eq_zero.mpr (fun h => absurd (hy_all3 2 h) (by decide))
  have hcnt_y3 : y.count 3 = y.length := List.count_eq_length.mpr (fun c hc => by simp [hy_all3 c hc])
  have h0 := hcnt 0; have h1 := hcnt 1; have h2 := hcnt 2; have h3 := hcnt 3
  have ho0 := hcnt_orig 0; have ho1 := hcnt_orig 1; have ho2 := hcnt_orig 2; have ho3 := hcnt_orig 3
  simp only [w, List.count_append, List.count_replicate] at h0 h1 h2 h3 ho0 ho1 ho2 ho3
  simp only [beq_self_eq_true, ite_true, show ((0 : Fin 4) == 1) = false by decide,
    show ((0 : Fin 4) == 2) = false by decide, show ((0 : Fin 4) == 3) = false by decide,
    show ((1 : Fin 4) == 0) = false by decide, show ((1 : Fin 4) == 2) = false by decide,
    show ((1 : Fin 4) == 3) = false by decide, show ((2 : Fin 4) == 0) = false by decide,
    show ((2 : Fin 4) == 1) = false by decide, show ((2 : Fin 4) == 3) = false by decide,
    show ((3 : Fin 4) == 0) = false by decide, show ((3 : Fin 4) == 1) = false by decide,
    show ((3 : Fin 4) == 2) = false by decide] at h0 h1 h2 h3 ho0 ho1 ho2 ho3
  have hv0 : v.length = 0 := by omega
  have hy0 : y.length = 0 := by omega
  exact hvyne (by rw [List.eq_nil_of_length_eq_zero hv0, List.eq_nil_of_length_eq_zero hy0]; rfl)

/-- **Strict `FullSemiAFL ⊊ AFL` Separation (`linearCFL_not_isAFL`):**
`LinearCFLFamily` is NOT closed under concatenation, hence is NOT an AFL (and NOT a Full AFL). -/
theorem linearCFL_not_isAFL : ¬ IsAFL LinearCFLFamily := fun hAFL =>
  anbncmdmLang_not_linearCFL
    (hAFL.closed_concat anbnFin4 cmddFin4 anbnFin4_isLinearCFL cmddFin4_isLinearCFL)

/-- `LinearCFLFamily` is NOT a Full AFL. -/
theorem linearCFL_not_isFullAFL : ¬ IsFullAFL LinearCFLFamily := fun hFA =>
  linearCFL_not_isAFL hFA.toIsAFL

/-! ## Section 4: `FinLang` Non-Trio & Intermediate Principal Full Trio `{ aⁿ bⁿ }` -/

/-- The family of finite languages (`L.Finite`). -/
def FinLangFamily : LangFamily := fun {_α} L => L.Finite

/-- **Finite Languages Fail Trio Axioms (`finLang_not_isTrio`):**
`FinLangFamily` is NOT closed under inverse homomorphism (hence NOT a Trio):
under `h(false) = []`, `h(true) = [true]`, the preimage `invHom h {[true]}` is infinite. -/
theorem finLang_not_isTrio : ¬ IsTrio FinLangFamily := by
  intro hT
  let L : Language Bool := {[true]}
  have hLfin : FinLangFamily L := Set.finite_singleton [true]
  let h : Bool → List Bool := fun b => if b then [true] else []
  have hinv_fin : (invHom h L).Finite := hT.closed_invHom h L hLfin
  let f : ℕ → List Bool := fun n => List.replicate n false ++ [true]
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hlen := congr_arg List.length hmn
    simp [f] at hlen; exact hlen
  have hf_mem : ∀ n : ℕ, f n ∈ invHom h L := by
    intro n
    change homWord h (List.replicate n false ++ [true]) = [true]
    rw [homWord_append, homWord_singleton]
    have hrep : homWord h (List.replicate n false) = [] := by
      induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ, h] using ih
    simp [hrep, h]
  exact Set.infinite_range_of_injective hf_inj
    (hinv_fin.subset (by rintro _ ⟨n, rfl⟩; exact hf_mem n))

/-- The binary language `{ falseⁿ ++ trueⁿ | n : ℕ }`. -/
def anbnBoolLang : Language Bool :=
  { w | ∃ n : ℕ, w = List.replicate n false ++ List.replicate n true }

/-- `anbnBoolLang` is linear context-free. -/
theorem anbnBoolLang_isLinearCFL : LinearCFLFamily anbnBoolLang :=
  repPair_isLinearCFL false true

/-- `anbnBoolLang` is NOT regular (proved via Mathlib's `DFA.pumping_lemma`). -/
theorem anbnBoolLang_not_regular : ¬ RegFamily anbnBoolLang := by
  rintro ⟨Q, hfin, D, hD⟩
  let N := Fintype.card Q
  let w : List Bool := List.replicate N false ++ List.replicate N true
  have hw_mem : w ∈ D.accepts := by rw [hD]; exact ⟨N, rfl⟩
  have hw_len : N ≤ w.length := by simp [w]
  obtain ⟨a, b, c, hw_split, hab_le, hb_ne, hpump⟩ := D.pumping_lemma hw_mem hw_len
  -- Pump `b` twice: `a ++ b ++ b ++ c ∈ D.accepts = anbnBoolLang`.
  have h2 : a ++ b ++ b ++ c ∈ anbnBoolLang := by
    rw [← hD]
    apply hpump
    refine ⟨a ++ (b ++ b), ⟨a, Set.mem_singleton a, b ++ b, ?_, rfl⟩, c, Set.mem_singleton c,
      by simp [List.append_assoc]⟩
    exact ⟨[b, b], by simp, fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact Set.mem_singleton _⟩
  -- Since `|a| + |b| ≤ N`, every symbol in `b` is `false`.
  have hb_all_false : ∀ x ∈ b, x = false := by
    intro x hx
    have hpre : a ++ b = w.take (a.length + b.length) := by
      have hgrp : w = (a ++ b) ++ c := by rw [hw_split]
      rw [hgrp, ← List.length_append, List.take_left]
    have htake : w.take (a.length + b.length) = List.replicate (a.length + b.length) false := by
      simp only [w]
      rw [List.take_append_of_le_length (by simpa using hab_le), List.take_replicate,
        Nat.min_eq_left hab_le]
    have hx_ab : x ∈ a ++ b := List.mem_append_right a hx
    rw [hpre, htake] at hx_ab
    exact (List.mem_replicate.mp hx_ab).2
  obtain ⟨m, hm⟩ := h2
  have hcf := congr_arg (List.count false) hm
  have hct := congr_arg (List.count true) hm
  have hof := congr_arg (List.count false) hw_split
  have hot := congr_arg (List.count true) hw_split
  have hbf : b.count false = b.length := List.count_eq_length.mpr (fun x hx => by simp [hb_all_false x hx])
  have hbt : b.count true = 0 := List.count_eq_zero.mpr (fun h => by have := hb_all_false true h; cases this)
  simp only [w, List.count_append, List.count_replicate, beq_self_eq_true, ite_true,
    show (false == true) = false by rfl, show (true == false) = false by rfl]
    at hcf hct hof hot
  have hbl0 : b.length = 0 := by omega
  exact hb_ne (List.eq_nil_of_length_eq_zero hbl0)

/-- **Strict Intermediate Principal Full Trio (`principalFullTrio_anbn_strict_between_reg_and_cfl`):**
`principalFullTrio anbnBoolLang` strictly contains `RegFamily` and is strictly contained
in `CFLFamily` (in fact contained in `LinearCFLFamily ⊊ CFLFamily`). -/
theorem principalFullTrio_anbn_strict_between_reg_and_cfl :
    (∀ {α : Type} [Fintype α] (R : Language α), RegFamily R → principalFullTrio anbnBoolLang R) ∧
    (principalFullTrio anbnBoolLang anbnBoolLang ∧ ¬ RegFamily anbnBoolLang) ∧
    (∀ {α : Type} [Fintype α] (L : Language α),
      principalFullTrio anbnBoolLang L → CFLFamily L) ∧
    (CFLFamily anbncmdmLang ∧ ¬ principalFullTrio anbnBoolLang anbncmdmLang) := by
  have hnt : IsNontrivialFamily (principalFullTrio anbnBoolLang) :=
    ⟨Bool, inferInstance, anbnBoolLang, [], mem_principalFullTrio_self anbnBoolLang, ⟨0, rfl⟩⟩
  refine ⟨fun R hR => reg_subset_fullTrio (principalFullTrio_isFullTrio anbnBoolLang) hnt R hR,
    ⟨mem_principalFullTrio_self anbnBoolLang, anbnBoolLang_not_regular⟩,
    fun L hL => hL CFLFamily cfl_isFullTrio (linearCFL_subset_cfl anbnBoolLang_isLinearCFL),
    anbncmdmLang_isContextFree, ?_⟩
  intro hmem
  exact anbncmdmLang_not_linearCFL (hmem LinearCFLFamily linearCFL_isFullTrio anbnBoolLang_isLinearCFL)

/-! ## Section 5: Strict Separation Between Trio / AFL (`ε`-Free) and Full Trio / Full AFL -/

/-- The family of `ε`-free regular languages (`L.IsRegular ∧ [] ∉ L`). -/
def EpsFreeRegFamily : LangFamily := fun {_α} L => L.IsRegular ∧ [] ∉ L

/-- **`EpsFreeRegFamily` is an `ε`-Free AFL (`epsFreeReg_isAFL`):**
Closed under `ε`-free homomorphisms, inverse homomorphisms, regular intersection, union,
concatenation, and positive Kleene closure `+`. -/
theorem epsFreeReg_isAFL : IsAFL EpsFreeRegFamily where
  closed_nonErasingHom := fun h hne L ⟨hreg, hnil⟩ =>
    ⟨isRegular_homImg h hreg, by
      rintro ⟨x, hx, h0⟩
      exact hnil (homWord_eq_nil_of_nonErasing hne h0 ▸ hx)⟩
  closed_invHom := fun h L ⟨hreg, hnil⟩ =>
    ⟨isRegular_invHom h hreg, fun h0 => hnil h0⟩
  closed_interReg := fun L R ⟨hreg, hnil⟩ hR =>
    ⟨hreg.inf hR, fun h0 => hnil h0.1⟩
  closed_union := fun L₁ L₂ ⟨hr₁, hn₁⟩ ⟨hr₂, hn₂⟩ =>
    ⟨hr₁.add hr₂, fun h0 => h0.elim hn₁ hn₂⟩
  closed_concat := fun L₁ L₂ ⟨hr₁, hn₁⟩ ⟨hr₂, _⟩ =>
    ⟨isRegular_mul hr₁ hr₂, by
      rintro ⟨u, hu, v, _, huv⟩
      exact hn₁ ((List.append_eq_nil_iff.mp huv).1 ▸ hu)⟩
  closed_plus := fun L ⟨hreg, hnil⟩ =>
    ⟨isRegular_langPlus hreg, by
      rintro ⟨u, hu, _, _, huv⟩
      exact hnil ((List.append_eq_nil_iff.mp huv).1 ▸ hu)⟩

/-- **Strict `IsAFL ⊊ IsFullTrio` Separation (`epsFreeReg_not_isFullTrio`):**
`EpsFreeRegFamily` is an `ε`-free AFL (and Trio) that is NOT a Full Trio, because an
erasing homomorphism maps `{[true]}` to `{[]}`. -/
theorem epsFreeReg_not_isFullTrio : ¬ IsFullTrio EpsFreeRegFamily := by
  intro hFT
  have h1 : EpsFreeRegFamily ({[true]} : Language Bool) :=
    ⟨isRegular_singleton [true], fun h => by cases h⟩
  let hErase : Bool → List Bool := fun _ => []
  have h2 := hFT.closed_hom hErase {[true]} h1
  exact h2.2 ⟨[true], Set.mem_singleton [true], rfl⟩

/-- The family of languages that are either regular OR `ε`-free (`L.IsRegular ∨ [] ∉ L`).
Unlike `EpsFreeRegFamily`, this family contains ALL regular languages (including `{[]}`). -/
def NonErasingOrRegFamily : LangFamily := fun {_α} L => L.IsRegular ∨ [] ∉ L

/-- `NonErasingOrRegFamily` is a Trio containing all regular languages. -/
theorem nonErasingOrReg_isTrio : IsTrio NonErasingOrRegFamily where
  closed_nonErasingHom := fun h hne L hL =>
    hL.elim (fun hreg => Or.inl (isRegular_homImg h hreg))
      (fun hnil => Or.inr (by
        rintro ⟨x, hx, h0⟩
        exact hnil (homWord_eq_nil_of_nonErasing hne h0 ▸ hx)))
  closed_invHom := fun h L hL =>
    hL.elim (fun hreg => Or.inl (isRegular_invHom h hreg))
      (fun hnil => Or.inr (fun h0 => hnil h0))
  closed_interReg := fun L R hL hR =>
    hL.elim (fun hreg => Or.inl (hreg.inf hR))
      (fun hnil => Or.inr (fun h0 => hnil h0.1))

/-- **Strict `IsTrio ⊊ IsFullTrio` Separation Containing All Regular Languages
(`nonErasingOrReg_not_isFullTrio`):**
Even though `NonErasingOrRegFamily` contains every regular language (including `{[]}`),
it fails closure under erasing homomorphisms: erasing the endmarker `none` from
`{ (falseⁿ ++ trueⁿ).map some ++ [none] }` yields `anbnBoolLang`, which is neither regular
nor `ε`-free. -/
theorem nonErasingOrReg_not_isFullTrio : ¬ IsFullTrio NonErasingOrRegFamily := by
  intro hFT
  let Lpad : Language (Option Bool) :=
    { w | ∃ n : ℕ, w = (List.replicate n false ++ List.replicate n true).map some ++ [none] }
  have hLpad : NonErasingOrRegFamily Lpad := Or.inr (by
    rintro ⟨n, hn⟩
    have hl := congr_arg List.length hn; simp at hl)
  let hErase : Option Bool → List Bool := fun o => match o with | some b => [b] | none => []
  have himg : homImg hErase Lpad = anbnBoolLang := by
    have hmap : ∀ u : List Bool, homWord hErase (u.map some ++ [none]) = u := by
      intro u
      rw [homWord_append, homWord_singleton]
      simp only [hErase, List.append_nil]
      induction u with | nil => rfl | cons b bs ih => simp [ih]
    ext w
    simp only [Lpad, anbnBoolLang]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, hmap _⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(List.replicate n false ++ List.replicate n true).map some ++ [none],
        ⟨n, rfl⟩, hmap _⟩
  have hmem := hFT.closed_hom hErase Lpad hLpad
  rw [himg] at hmem
  rcases hmem with hreg | hnil
  · exact anbnBoolLang_not_regular hreg
  · exact hnil ⟨0, rfl⟩

/-! ## Section 6: Kernel-Verified Concrete `a`-Transducer Witnesses & Master Summary -/

/-- Concrete deterministic GSM duplicating every Boolean input bit (`b ↦ [b, b]`). -/
def bitDoublerGSM : GSM Bool Bool where
  Q := Unit
  start := ()
  accept := fun _ => true
  step := fun _ _ => ()
  out := fun _ b => [b, b]

/-- Concrete `a`-transducer mapping balanced `Dyck₂` words over `l0`/`r0` into `falseⁿ ++ trueⁿ`. -/
def dyckToAnBnTransducer : ATransducer Dyck2Sym Bool where
  Q := Fin 2
  start := ⟨0, by omega⟩
  accept := fun _ => true
  trans :=
    [ ⟨⟨0, by omega⟩, [Dyck2Sym.l0], [false], ⟨0, by omega⟩⟩,
      ⟨⟨0, by omega⟩, [Dyck2Sym.r0], [true], ⟨1, by omega⟩⟩,
      ⟨⟨1, by omega⟩, [Dyck2Sym.r0], [true], ⟨1, by omega⟩⟩ ]

/-- **Kernel-Verified Concrete Transducer Witnesses (`gg69_concrete_transducer_witnesses`):**
Directly verified by kernel reduction (`decide`/`rfl`) plus `ATransducer.execPath_sound`:
1. `bitDoublerGSM` maps `[true, false, true]` to `[true, true, false, false, true, true]`.
2. `dyckToAnBnTransducer.execPath [0, 0, 1, 2]` certifies the valid transduction
   `[l0, l0, r0, r0] ↦ [false, false, true, true]`, yielding `[false, false, true, true] ∈
   dyckToAnBnTransducer.transduce dyck2Lang`. -/
theorem gg69_concrete_transducer_witnesses :
    bitDoublerGSM.evalOut bitDoublerGSM.start [true, false, true] =
      [true, true, false, false, true, true] ∧
    dyckToAnBnTransducer.execPath [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] =
      some ([Dyck2Sym.l0, Dyck2Sym.l0, Dyck2Sym.r0, Dyck2Sym.r0], [false, false, true, true]) ∧
    [false, false, true, true] ∈ dyckToAnBnTransducer.transduce dyck2Lang := by
  refine ⟨by decide, by decide, ?_⟩
  have hexec : dyckToAnBnTransducer.execPath
      [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] =
      some ([Dyck2Sym.l0, Dyck2Sym.l0, Dyck2Sym.r0, Dyck2Sym.r0], [false, false, true, true]) := by
    decide
  obtain ⟨qf, hacc, hrun⟩ := dyckToAnBnTransducer.execPath_sound _ _ _ hexec
  have hdyck : [Dyck2Sym.l0, Dyck2Sym.l0, Dyck2Sym.r0, Dyck2Sym.r0] ∈ dyck2Lang := by
    rw [mem_dyck2Lang_iff_stackReduce]; decide
  exact ⟨[Dyck2Sym.l0, Dyck2Sym.l0, Dyck2Sym.r0, Dyck2Sym.r0], hdyck, qf, hacc, hrun⟩

/-- **Flagship Theorem 3 (Canonical AFL Hierarchy Synthesis):**
Unites the entire Ginsburg–Greibach–Hopcroft (1969) classification across canonical
language families:
1. `RegFamily` is the unique minimum nontrivial Full AFL,
2. `CFLFamily` is a Full AFL and a Principal Full Trio generated by `Dyck₂`,
3. `LinearCFLFamily` is a Full Semi-AFL that is NOT an AFL (`FullSemiAFL ⊊ FullAFL`),
4. `FinLangFamily` is NOT a Trio, and `principalFullTrio anbnBoolLang` lies strictly
   between `RegFamily` and `CFLFamily`,
5. `EpsFreeRegFamily` (`IsAFL`) and `NonErasingOrRegFamily` (`IsTrio`, containing `REG`)
   both fail `IsFullTrio` (`Trio ⊊ FullTrio`). -/
theorem gg69_canonical_hierarchy_summary :
    (IsFullAFL RegFamily ∧ IsNontrivialFamily RegFamily ∧
      (∀ ℱ : LangFamily, IsFullAFL ℱ → IsNontrivialFamily ℱ →
        ∀ {α : Type} [Fintype α] (L : Language α), RegFamily L → ℱ L)) ∧
    (IsFullAFL CFLFamily ∧ IsPrincipalFullTrio CFLFamily) ∧
    (IsFullSemiAFL LinearCFLFamily ∧ ¬ IsAFL LinearCFLFamily) ∧
    (¬ IsTrio FinLangFamily ∧
      (CFLFamily anbncmdmLang ∧ ¬ principalFullTrio anbnBoolLang anbncmdmLang)) ∧
    ((IsAFL EpsFreeRegFamily ∧ ¬ IsFullTrio EpsFreeRegFamily) ∧
      (IsTrio NonErasingOrRegFamily ∧ ¬ IsFullTrio NonErasingOrRegFamily)) :=
  ⟨⟨reg_isFullAFL, reg_nontrivial, fun _ hFA hnt _ _ L hL => reg_minimal_fullAFL hFA hnt L hL⟩,
   ⟨cfl_isFullAFL, cfl_isPrincipalFullTrio⟩,
   ⟨linearCFL_isFullSemiAFL, linearCFL_not_isAFL⟩,
   ⟨finLang_not_isTrio, principalFullTrio_anbn_strict_between_reg_and_cfl.2.2.2⟩,
   ⟨⟨epsFreeReg_isAFL, epsFreeReg_not_isFullTrio⟩,
    ⟨nonErasingOrReg_isTrio, nonErasingOrReg_not_isFullTrio⟩⟩⟩

end PNP.GG69AFLExamplesAndSeparationTheorem



