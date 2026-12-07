/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BLS84QueryBoundedOracleCore

/-!
# Positive Relativization of `P = NP`, `NP = co-NP`, and `PSPACE` (BLS 1984 Core)

This module proves the flagship positive-relativization theorems of Ronald V. Book, Timothy J.
Long, and Alan L. Selman, *"Quantitative Relativizations of Complexity Classes"*, *SIAM Journal
on Computing* **13**(3):461–487 (August 1984), `doi:10.1137/0213030`:

1. **Syntactic Partial-Table Instrumentation (`simW`, `simB`, Section 1):**
   Constructs purely syntactic, oracle-free polynomial-time simulators `simW` and `simB` that
   evaluate any `PolyOracleWord` or `PolyOracleBool` against an encoded partial oracle table
   `tab` without making any oracle queries, returning `false :: val` when every encountered
   query lies in `tableDom tab` and `true :: q` for the **exact first unrecorded query**
   `q ∉ tableDom tab` otherwise (`sim_sound`).
2. **Unrelativized Auxiliary Languages (Section 2):**
   Defines the unrelativized prefix-fresh (`langPrefixFresh`), exact-fresh (`langExactFresh`),
   table-acceptance (`langTableAccept`), and alternating-table-acceptance (`langAltTableAccept`)
   languages, proving membership in `InNP` / `InCoNP` / `InPSPACE` using `simB`.
3. **Constructive Query-Pool Enumeration & Flagship Theorem 1 (Section 3):**
   Constructs the explicit deterministic `P(A)` bit-by-bit prefix search (`findFreshProg`) and
   iterative query-pool discovery machine (`discoverTableProg`), proving that if `P = NP` then
   every `NP_B(A)` query pool is enumerated in at most `b(|x|)` rounds (`bls84_query_pool_discovery`),
   yielding `NP_B(A) ⊆ NP_Q(A)` and **Theorem 3.3 of BLS (1984)**:
   - `bls84_positive_relativization_P_eq_NP`: `(∀ L, InP L ↔ InNP L) ↔ (∀ A L, InPA A L ↔ InNPB A L)`
   - `bls84_positive_relativization_P_eq_PSPACE`:
     `(∀ L, InP L ↔ InPSPACE L) ↔ (∀ A L, InPA A L ↔ InPSPACEB A L)`.
4. **Verified-Discovery `NP_B(A)` Machines & Flagship Theorem 2 (Section 4):**
   Constructs verified query-discovery `NP_B(A)` machines that verify `simB M.verifier ... =
   true :: q` BEFORE querying `A` on `q`, guaranteeing `AllTreeQueries M_ver A x ⊆ AllTreeQueries
   M A x` across ALL nondeterministic branches, and proves:
   - `bls84_positive_relativization_NP_eq_coNP`:
     `(∀ L, InNP L ↔ InCoNP L) ↔ (∀ A L, InNPB A L ↔ InCoNPB A L)`
   - `bls84_positive_relativization_NP_eq_PSPACE`:
     `(∀ L, InNP L ↔ InPSPACE L) ↔ (∀ A L, InNPB A L ↔ InPSPACEB A L)`.
-/

set_option autoImplicit false

namespace PNP.BLS84

/-! ## Section 1: Syntactic Partial-Table Instrumentation (`simW`, `simB`) -/

/-- Returns the first query in `qs` that is not recorded in encoded partial table `tab`. -/
def firstFreshInList (tab : Word) : List Word → Option Word
  | [] => none
  | q :: qs => if (tableLookup tab q).isSome then firstFreshInList tab qs else some q

/-- `firstFreshInList` distributes over list append, returning the earliest fresh query. -/
theorem firstFreshInList_append (tab : Word) (xs ys : List Word) :
    firstFreshInList tab (xs ++ ys) =
      match firstFreshInList tab xs with
      | some q => some q
      | none => firstFreshInList tab ys := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.cons_append, firstFreshInList]
    split_ifs
    · exact ih
    · rfl

/-- `firstFreshInList tab qs = none` iff every query in `qs` belongs to `tableDom tab`. -/
theorem firstFreshInList_eq_none_iff (tab : Word) (qs : List Word) :
    firstFreshInList tab qs = none ↔ ∀ q ∈ qs, q ∈ tableDom tab := by
  induction qs with
  | nil => simp [firstFreshInList]
  | cons q qs ih =>
    simp only [firstFreshInList, List.mem_cons]
    by_cases h : (tableLookup tab q).isSome
    · have hmem : q ∈ tableDom tab := (tableLookup_isSome_iff_mem_tableDom tab q).mp h
      simp only [h, ↓reduceIte, ih]
      exact ⟨fun hall x hx => hx.elim (fun h1 => h1 ▸ hmem) (hall x),
        fun hall x hx => hall x (Or.inr hx)⟩
    · have hnot : q ∉ tableDom tab := fun hm => h ((tableLookup_isSome_iff_mem_tableDom tab q).mpr hm)
      simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      exact hnot (hall q (Or.inl rfl))

/-- Soundness of `firstFreshInList`: returning `some q` implies `q ∈ qs` and `q ∉ tableDom tab`. -/
theorem firstFreshInList_eq_some_spec {tab : Word} {qs : List Word} {q : Word}
    (h : firstFreshInList tab qs = some q) :
    q ∈ qs ∧ q ∉ tableDom tab := by
  induction qs with
  | nil => simp [firstFreshInList] at h
  | cons q0 qs ih =>
    simp only [firstFreshInList] at h
    by_cases h0 : (tableLookup tab q0).isSome
    · simp only [h0, ↓reduceIte] at h
      obtain ⟨hm, hnf⟩ := ih h
      exact ⟨List.Mem.tail _ hm, hnf⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.Mem.head _, fun hm => h0 ((tableLookup_isSome_iff_mem_tableDom tab q0).mpr hm)⟩

/-- Helper combinator lifting a unary word operation over `StepResult` (`false :: v` vs `true :: q`). -/
def simLiftW1 (r : PolyOracleWord) (f : PolyOracleWord → PolyOracleWord) : PolyOracleWord :=
  .ite (.headIsTrue r) r (.cons false (f (.tail r)))

/-- Helper combinator lifting a binary word operation over `StepResult`. -/
def simLiftW2 (r₁ r₂ : PolyOracleWord)
    (f : PolyOracleWord → PolyOracleWord → PolyOracleWord) : PolyOracleWord :=
  .ite (.headIsTrue r₁) r₁ (.ite (.headIsTrue r₂) r₂ (.cons false (f (.tail r₁) (.tail r₂))))

/-- Helper combinator lifting a unary Boolean predicate over `StepResult`. -/
def simLiftB1 (r : PolyOracleWord) (p : PolyOracleWord → PolyOracleBool) : PolyOracleWord :=
  .ite (.headIsTrue r) r (.cons false (.ite (p (.tail r)) (.const [true]) (.const [false])))

/-- Helper combinator lifting a binary Boolean predicate over `StepResult`. -/
def simLiftB2 (r₁ r₂ : PolyOracleWord)
    (p : PolyOracleWord → PolyOracleWord → PolyOracleBool) : PolyOracleWord :=
  .ite (.headIsTrue r₁) r₁
    (.ite (.headIsTrue r₂) r₂
      (.cons false (.ite (p (.tail r₁) (.tail r₂)) (.const [true]) (.const [false]))))

mutual
  /-- Purely syntactic, oracle-free partial-table simulator for `PolyOracleWord`.
  On input `pairWord x tab`, returns `false :: evalW A e x` if all queries lie in `tab`,
  or `true :: q` for the exact first query `q ∉ tableDom tab`. -/
  def simW : PolyOracleWord → PolyOracleWord
    | .id => .cons false (.fst .id)
    | .const w => .cons false (.const w)
    | .cons b e => simLiftW1 (simW e) (.cons b)
    | .tail e => simLiftW1 (simW e) .tail
    | .append e₁ e₂ => simLiftW2 (simW e₁) (simW e₂) .append
    | .pair e₁ e₂ => simLiftW2 (simW e₁) (simW e₂) .pair
    | .fst e => simLiftW1 (simW e) .fst
    | .snd e => simLiftW1 (simW e) .snd
    | .takeLen eB e => simLiftW2 (simW eB) (simW e) .takeLen
    | .polyPad c d e => simLiftW1 (simW e) (.polyPad c d)
    | .ite b e₁ e₂ =>
      let rb := simB b
      .ite (.headIsTrue rb) rb (.ite (.headIsTrue (.tail rb)) (simW e₁) (simW e₂))
    | .comp e₁ e₂ =>
      let r₂ := simW e₂
      .ite (.headIsTrue r₂) r₂ (.comp (simW e₁) (.pair (.tail r₂) (.snd .id)))
    | .iter eS eC init step =>
      let rS := simW eS
      let rC := simW eC
      let rI := simW init
      let bSt := polyBoundW step
      let vC := .tail rC
      let eCap' := .cons false (.append vC (.polyPad bSt.1 bSt.2 (.pair (.fst .id) vC)))
      let st := .snd .id
      let rStep := .comp (simW step) (.pair (.pair (.fst (.fst .id)) (.tail st)) (.snd (.fst .id)))
      let vCIn := .tail (.comp rC (.fst .id))
      let step' := .ite (.headIsTrue st) st
        (.ite (.headIsTrue rStep) rStep (.cons false (.takeLen vCIn (.tail rStep))))
      .ite (.headIsTrue rS) rS
        (.ite (.headIsTrue rC) rC
          (.ite (.headIsTrue rI) rI
            (.iter (.tail rS) eCap' (.cons false (.takeLen vC (.tail rI))) step')))

  /-- Purely syntactic, oracle-free partial-table simulator for `PolyOracleBool`.
  On input `pairWord x tab`, returns `false :: [evalB A p x]` if all queries lie in `tab`,
  or `true :: q` for the exact first query `q ∉ tableDom tab`. -/
  def simB : PolyOracleBool → PolyOracleWord
    | .const b => .cons false (.const [b])
    | .eq e₁ e₂ => simLiftB2 (simW e₁) (simW e₂) .eq
    | .leLen e₁ e₂ => simLiftB2 (simW e₁) (simW e₂) .leLen
    | .isPrefix e₁ e₂ => simLiftB2 (simW e₁) (simW e₂) .isPrefix
    | .isTally e => simLiftB1 (simW e) .isTally
    | .headIsTrue e => simLiftB1 (simW e) .headIsTrue
    | .tableHas eT eQ => simLiftB2 (simW eT) (simW eQ) .tableHas
    | .tableGet eT eQ => simLiftB2 (simW eT) (simW eQ) .tableGet
    | .not p => simLiftB1 (simB p) fun v => .not (.headIsTrue v)
    | .and p₁ p₂ => simLiftB2 (simB p₁) (simB p₂) fun v₁ v₂ => .and (.headIsTrue v₁) (.headIsTrue v₂)
    | .or p₁ p₂ => simLiftB2 (simB p₁) (simB p₂) fun v₁ v₂ => .or (.headIsTrue v₁) (.headIsTrue v₂)
    | .ite b p₁ p₂ =>
      let rb := simB b
      .ite (.headIsTrue rb) rb (.ite (.headIsTrue (.tail rb)) (simB p₁) (simB p₂))
    | .query e =>
      let r := simW e
      .ite (.headIsTrue r) r
        (.ite (.tableHas (.snd .id) (.tail r))
          (.cons false (.ite (.tableGet (.snd .id) (.tail r)) (.const [true]) (.const [false])))
          (.cons true (.tail r)))
    | .comp p e =>
      let r := simW e
      .ite (.headIsTrue r) r (.comp (simB p) (.pair (.tail r) (.snd .id)))
end

/-- `simW` and `simB` always produce syntactically oracle-free programs. -/
theorem sim_isOracleFree :
    (∀ e, IsOracleFreeW (simW e)) ∧ (∀ p, IsOracleFreeW (simB p)) := by
  have hrec : ∀ e, IsOracleFreeW (simW e) := fun e =>
    PolyOracleWord.rec
      (motive_1 := fun e => IsOracleFreeW (simW e))
      (motive_2 := fun p => IsOracleFreeW (simB p))
      trivial
      (fun _ => trivial)
      (fun _ _ ih => ⟨ih, ih, ih⟩)
      (fun _ ih => ⟨ih, ih, ih⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₁, ih₂, ih₂, ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₁, ih₂, ih₂, ih₁, ih₂⟩)
      (fun _ ih => ⟨ih, ih, ih⟩)
      (fun _ ih => ⟨ih, ih, ih⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₁, ih₂, ih₂, ih₁, ih₂⟩)
      (fun _ _ _ ih => ⟨ih, ih, ih⟩)
      (fun _ _ _ ihb ih₁ ih₂ => ⟨ihb, ihb, ihb, ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₂, ih₂, ih₁, ih₂, trivial⟩)
      (fun _ _ _ _ ihS ihC ihI ihSt =>
        ⟨ihS, ihS, ihC, ihC, ihI, ihI, ihS, ⟨ihC, trivial, ihC⟩, ⟨ihC, ihI⟩,
          ⟨trivial, trivial, ⟨ihSt, ⟨trivial, trivial⟩, trivial⟩,
            ⟨ihSt, ⟨trivial, trivial⟩, trivial⟩, ⟨⟨ihC, trivial⟩, ⟨ihSt, ⟨trivial, trivial⟩, trivial⟩⟩⟩⟩)
      (fun _ => trivial)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₁, ih₂, ih₂, ⟨ih₁, ih₂⟩, trivial, trivial⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₁, ih₂, ih₂, ⟨ih₁, ih₂⟩, trivial, trivial⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₁, ih₂, ih₂, ⟨ih₁, ih₂⟩, trivial, trivial⟩)
      (fun _ ih => ⟨ih, ih, ih, trivial, trivial⟩)
      (fun _ ih => ⟨ih, ih, ih, trivial, trivial⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₁, ih₂, ih₂, ⟨ih₁, ih₂⟩, trivial, trivial⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₁, ih₂, ih₂, ⟨ih₁, ih₂⟩, trivial, trivial⟩)
      (fun _ ih => ⟨ih, ih, ih, trivial, trivial⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₁, ih₂, ih₂, ⟨ih₁, ih₂⟩, trivial, trivial⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₁, ih₂, ih₂, ⟨ih₁, ih₂⟩, trivial, trivial⟩)
      (fun _ _ _ ihb ih₁ ih₂ => ⟨ihb, ihb, ihb, ih₁, ih₂⟩)
      (fun _ ih => ⟨ih, ih, ⟨trivial, ih⟩, ⟨⟨trivial, ih⟩, trivial, trivial⟩, ih⟩)
      (fun _ _ ihp ihe => ⟨ihe, ihe, ihp, ihe, trivial⟩)
      e
  refine ⟨hrec, fun p => ?_⟩
  exact (hrec (.ite p (.const []) (.const []))).1

/-- `simW e` is syntactically oracle-free. -/
theorem isOracleFreeW_simW (e : PolyOracleWord) : IsOracleFreeW (simW e) :=
  sim_isOracleFree.1 e

/-- `simB p` is syntactically oracle-free. -/
theorem isOracleFreeW_simB (p : PolyOracleBool) : IsOracleFreeW (simB p) :=
  sim_isOracleFree.2 p

/-- Canonical expected output word of `simW` given value `v` and query list `qs`. -/
def simExpectedW (tab : Word) (v : Word) (qs : List Word) : Word :=
  match firstFreshInList tab qs with
  | none => false :: v
  | some q => true :: q

/-- Canonical expected output word of `simB` given Boolean `b` and query list `qs`. -/
def simExpectedB (tab : Word) (b : Bool) (qs : List Word) : Word :=
  match firstFreshInList tab qs with
  | none => false :: [b]
  | some q => true :: q

private theorem eval_simLiftW1 {r : PolyOracleWord} {f : PolyOracleWord → PolyOracleWord}
    {fn : Word → Word} {tab v : Word} {qs : List Word} {inp : Word}
    (hr : evalW emptyOracle r inp = simExpectedW tab v qs)
    (hf : ∀ u : PolyOracleWord, evalW emptyOracle (f u) inp = fn (evalW emptyOracle u inp)) :
    evalW emptyOracle (simLiftW1 r f) inp = simExpectedW tab (fn v) qs := by
  simp only [simLiftW1, evalW, evalB, hf, hr, simExpectedW]
  cases firstFreshInList tab qs <;> simp

private theorem eval_simLiftW2 {r₁ r₂ : PolyOracleWord}
    {f : PolyOracleWord → PolyOracleWord → PolyOracleWord}
    {fn : Word → Word → Word} {tab v₁ v₂ : Word} {qs₁ qs₂ : List Word} {inp : Word}
    (hr₁ : evalW emptyOracle r₁ inp = simExpectedW tab v₁ qs₁)
    (hr₂ : evalW emptyOracle r₂ inp = simExpectedW tab v₂ qs₂)
    (hf : ∀ u₁ u₂ : PolyOracleWord,
      evalW emptyOracle (f u₁ u₂) inp = fn (evalW emptyOracle u₁ inp) (evalW emptyOracle u₂ inp)) :
    evalW emptyOracle (simLiftW2 r₁ r₂ f) inp = simExpectedW tab (fn v₁ v₂) (qs₁ ++ qs₂) := by
  simp only [simLiftW2, evalW, evalB, hf, hr₁, hr₂, simExpectedW, firstFreshInList_append]
  cases firstFreshInList tab qs₁ with
  | some q => simp
  | none =>
    cases firstFreshInList tab qs₂ <;> simp

private theorem eval_simLiftB1 {r : PolyOracleWord} {p : PolyOracleWord → PolyOracleBool}
    {pred : Word → Bool} {tab v : Word} {qs : List Word} {inp : Word}
    (hr : evalW emptyOracle r inp = simExpectedW tab v qs)
    (hp : ∀ u : PolyOracleWord, evalB emptyOracle (p u) inp = pred (evalW emptyOracle u inp)) :
    evalW emptyOracle (simLiftB1 r p) inp = simExpectedB tab (pred v) qs := by
  simp only [simLiftB1, evalW, evalB, hp, hr, simExpectedW, simExpectedB]
  cases firstFreshInList tab qs with
  | some q => simp
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.tail_cons]
    by_cases hpv : pred v = true
    · simp [hpv]
    · have hpvf : pred v = false := Bool.eq_false_iff.mpr hpv
      simp [hpvf]

private theorem eval_simLiftB2 {r₁ r₂ : PolyOracleWord}
    {p : PolyOracleWord → PolyOracleWord → PolyOracleBool}
    {pred : Word → Word → Bool} {tab v₁ v₂ : Word} {qs₁ qs₂ : List Word} {inp : Word}
    (hr₁ : evalW emptyOracle r₁ inp = simExpectedW tab v₁ qs₁)
    (hr₂ : evalW emptyOracle r₂ inp = simExpectedW tab v₂ qs₂)
    (hp : ∀ u₁ u₂ : PolyOracleWord,
      evalB emptyOracle (p u₁ u₂) inp = pred (evalW emptyOracle u₁ inp) (evalW emptyOracle u₂ inp)) :
    evalW emptyOracle (simLiftB2 r₁ r₂ p) inp = simExpectedB tab (pred v₁ v₂) (qs₁ ++ qs₂) := by
  simp only [simLiftB2, evalW, evalB, hp, hr₁, hr₂, simExpectedW, simExpectedB, firstFreshInList_append]
  cases firstFreshInList tab qs₁ with
  | some q => simp
  | none =>
    cases firstFreshInList tab qs₂ with
    | some q => simp
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      by_cases hpv : pred v₁ v₂ = true
      · simp [hpv]
      · have hpvf : pred v₁ v₂ = false := Bool.eq_false_iff.mpr hpv
        simp [hpvf]

/-- **Master Partial-Table Simulation Theorem (`sim_sound`):**
For every oracle `A`, consistent encoded partial table `tab`, and input `x`, the oracle-free
programs `simW e` and `simB p` compute `simExpectedW` / `simExpectedB` identically. -/
theorem sim_sound {A : Word → Bool} {tab : Word} (hcon : TableConsistent A tab) :
    (∀ e x, evalW emptyOracle (simW e) (pairWord x tab) =
      simExpectedW tab (evalW A e x) (queriesW A e x)) ∧
    (∀ p x, evalW emptyOracle (simB p) (pairWord x tab) =
      simExpectedB tab (evalB A p x) (queriesB A p x)) := by
  have hrec : ∀ e x, evalW emptyOracle (simW e) (pairWord x tab) =
      simExpectedW tab (evalW A e x) (queriesW A e x) := fun e =>
    PolyOracleWord.rec
      (motive_1 := fun e => ∀ x, evalW emptyOracle (simW e) (pairWord x tab) =
        simExpectedW tab (evalW A e x) (queriesW A e x))
      (motive_2 := fun p => ∀ x, evalW emptyOracle (simB p) (pairWord x tab) =
        simExpectedB tab (evalB A p x) (queriesB A p x))
      (fun x => by simp [simW, evalW, queriesW, simExpectedW, firstFreshInList])
      (fun w x => by simp [simW, evalW, queriesW, simExpectedW, firstFreshInList])
      (fun b e ih x => eval_simLiftW1 (fn := (b :: ·)) (ih x) (fun _ => rfl))
      (fun e ih x => eval_simLiftW1 (fn := List.tail) (ih x) (fun _ => rfl))
      (fun e₁ e₂ ih₁ ih₂ x => eval_simLiftW2 (fn := (· ++ ·)) (ih₁ x) (ih₂ x) (fun _ _ => rfl))
      (fun e₁ e₂ ih₁ ih₂ x => eval_simLiftW2 (fn := pairWord) (ih₁ x) (ih₂ x) (fun _ _ => rfl))
      (fun e ih x => eval_simLiftW1 (fn := fun w => ((unpairWord w).map Prod.fst).getD []) (ih x) (fun _ => rfl))
      (fun e ih x => eval_simLiftW1 (fn := fun w => ((unpairWord w).map Prod.snd).getD []) (ih x) (fun _ => rfl))
      (fun eB e ihB ih x => eval_simLiftW2 (fn := fun wb w => w.take wb.length) (ihB x) (ih x) (fun _ _ => rfl))
      (fun c d e ih x => eval_simLiftW1 (fn := fun w => List.replicate (c * (w.length + 1) ^ d) true)
        (ih x) (fun _ => rfl))
      (fun b e₁ e₂ ihb ih₁ ih₂ x => by
        simp only [simW, evalW, evalB, ihb x, simExpectedB, queriesW, simExpectedW,
          firstFreshInList_append]
        cases firstFreshInList tab (queriesB A b x) with
        | some q => simp
        | none =>
          cases hb : evalB A b x
          · simp [ih₂ x, simExpectedW]
          · simp [ih₁ x, simExpectedW])
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp only [simW, evalW, evalB, ih₂ x, simExpectedW, queriesW, firstFreshInList_append]
        cases firstFreshInList tab (queriesW A e₂ x) with
        | some q => simp
        | none =>
          simp only [List.tail_cons, unpairWord_pairWord, Option.map_some, Option.getD_some,
            Bool.false_eq_true, ↓reduceIte]
          exact ih₁ (evalW A e₂ x))
      (fun eS eC init step ihS ihC ihI ihSt x => by
        simp only [simW, evalW, evalB, queriesW, simExpectedW, firstFreshInList_append,
          ihS x, ihC x, ihI x]
        cases hqS : firstFreshInList tab (queriesW A eS x) with
        | some q => simp
        | none =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hqC : firstFreshInList tab (queriesW A eC x) with
          | some q => simp
          | none =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hqI : firstFreshInList tab (queriesW A init x) with
            | some q => simp
            | none =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.tail_cons,
                unpairWord_pairWord, Option.map_some, Option.getD_some]
              set vC := evalW A eC x
              set vI := evalW A init x
              set bSt := polyBoundW step
              set cap' := 1 + (vC.length + bSt.1 * ((pairWord x vC).length + 1) ^ bSt.2)
              have hcap' : (false :: (vC ++ List.replicate
                  (bSt.1 * ((pairWord x vC).length + 1) ^ bSt.2) true)).length = cap' := by
                simp only [List.length_cons, List.length_append, List.length_replicate, cap']
                omega
              rw [hcap']
              have hloop : ∀ k,
                  iterLoop
                    (fun s =>
                      if match s with | true :: _ => true | _ => false then s
                      else if match evalW emptyOracle (simW step) (pairWord (pairWord x s.tail) tab) with
                              | true :: _ => true | _ => false then
                        evalW emptyOracle (simW step) (pairWord (pairWord x s.tail) tab)
                      else
                        false :: (evalW emptyOracle (simW step) (pairWord (pairWord x s.tail) tab)).tail.take vC.length)
                    cap' (false :: vI.take vC.length) k =
                  match firstFreshInList tab (iterQueries (fun s => evalW A step (pairWord x s))
                      (fun s => queriesW A step (pairWord x s)) vC.length vI k) with
                  | none => false :: iterLoop (fun s => evalW A step (pairWord x s)) vC.length vI k
                  | some q => true :: q := by
                intro k
                induction k with
                | zero =>
                  simp only [iterLoop, iterQueries, firstFreshInList]
                  exact List.take_of_length_le (by simp only [List.length_cons, List.length_take, cap']; omega)
                | succ k ihk =>
                  rw [iterLoop, ihk, iterQueries, firstFreshInList_append]
                  cases hqk : firstFreshInList tab (iterQueries (fun s => evalW A step (pairWord x s))
                      (fun s => queriesW A step (pairWord x s)) vC.length vI k) with
                  | some q =>
                    simp only [↓reduceIte]
                    have ⟨hmq, _⟩ := firstFreshInList_eq_some_spec hqk
                    have hqlen : q.length ≤ bSt.1 * ((pairWord x vC).length + 1) ^ bSt.2 := by
                      clear hqk ihk
                      induction k with
                      | zero => simp [iterQueries] at hmq
                      | succ m ihm =>
                        simp only [iterQueries, List.mem_append] at hmq
                        rcases hmq with hmq | hmq
                        · exact ihm hmq
                        · have hms := (polyBoundW_sound step A
                            (pairWord x (iterLoop (fun s => evalW A step (pairWord x s)) vC.length vI m))).2.2 q hmq
                          have hsl := iterLoop_length_le (fun s => evalW A step (pairWord x s)) vC.length vI m
                          have hpl : (pairWord x (iterLoop (fun s => evalW A step (pairWord x s))
                              vC.length vI m)).length ≤
                              (pairWord x vC).length := by simp [pairWord_length]; omega
                          exact Nat.le_trans hms (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
                            (Nat.add_le_add_right hpl 1) _))
                    exact List.take_of_length_le (by simp only [List.length_cons, cap']; omega)
                  | none =>
                    set sk := iterLoop (fun s => evalW A step (pairWord x s)) vC.length vI k
                    simp only [Bool.false_eq_true, ↓reduceIte, List.tail_cons, ihSt (pairWord x sk),
                      simExpectedW]
                    cases hqs : firstFreshInList tab (queriesW A step (pairWord x sk)) with
                    | some q =>
                      simp only [↓reduceIte]
                      have ⟨hmq, _⟩ := firstFreshInList_eq_some_spec hqs
                      have hms := (polyBoundW_sound step A (pairWord x sk)).2.2 q hmq
                      have hsl : sk.length ≤ vC.length :=
                        iterLoop_length_le (fun s => evalW A step (pairWord x s)) vC.length vI k
                      have hpl : (pairWord x sk).length ≤ (pairWord x vC).length := by
                        simp [pairWord_length]; omega
                      have hqlen : q.length ≤ bSt.1 * ((pairWord x vC).length + 1) ^ bSt.2 :=
                        Nat.le_trans hms (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
                          (Nat.add_le_add_right hpl 1) _))
                      exact List.take_of_length_le (by simp only [List.length_cons, cap']; omega)
                    | none =>
                      simp only [Bool.false_eq_true, ↓reduceIte, List.tail_cons]
                      rw [iterLoop]
                      exact List.take_of_length_le (by simp only [List.length_cons, List.length_take, cap']; omega)
              have hfin := hloop (evalW A eS x).length
              have hcongr : ∀ f₁ f₂ : Word → Word, (∀ s, f₁ s = f₂ s) →
                  ∀ c s0 k, iterLoop f₁ c s0 k = iterLoop f₂ c s0 k := by
                intro f₁ f₂ hf c s0 k
                induction k with
                | zero => rfl
                | succ k ihk => simp only [iterLoop, ihk, hf]
              rw [hcongr _ (fun s =>
                  if match s with | true :: _ => true | _ => false then s
                  else if match evalW emptyOracle (simW step) (pairWord (pairWord x s.tail) tab) with
                          | true :: _ => true | _ => false then
                    evalW emptyOracle (simW step) (pairWord (pairWord x s.tail) tab)
                  else
                    false :: (evalW emptyOracle (simW step) (pairWord (pairWord x s.tail) tab)).tail.take vC.length)
                (fun s => by
                  simp only [ihC x, simExpectedW, hqC, List.tail_cons]
                  rfl)]
              exact hfin)
      (fun _ _ => rfl)
      (fun e₁ e₂ ih₁ ih₂ x => eval_simLiftB2 (pred := (· == ·)) (ih₁ x) (ih₂ x) (fun _ _ => rfl))
      (fun e₁ e₂ ih₁ ih₂ x => eval_simLiftB2 (pred := fun w₁ w₂ => decide (w₁.length ≤ w₂.length))
        (ih₁ x) (ih₂ x) (fun _ _ => rfl))
      (fun e₁ e₂ ih₁ ih₂ x => eval_simLiftB2 (pred := fun w₁ w₂ => decide (w₁ <+: w₂))
        (ih₁ x) (ih₂ x) (fun _ _ => rfl))
      (fun e ih x => eval_simLiftB1 (pred := fun w => w.all (· == true)) (ih x) (fun _ => rfl))
      (fun e ih x => eval_simLiftB1 (pred := fun w => match w with | true :: _ => true | _ => false)
        (ih x) (fun _ => rfl))
      (fun eT eQ ihT ihQ x => eval_simLiftB2 (pred := fun wT wQ => (tableLookup wT wQ).isSome)
        (ihT x) (ihQ x) (fun _ _ => rfl))
      (fun eT eQ ihT ihQ x => eval_simLiftB2 (pred := fun wT wQ => (tableLookup wT wQ).getD false)
        (ihT x) (ihQ x) (fun _ _ => rfl))
      (fun p ih x => by
        simp only [simB, simLiftB1, evalW, evalB, ih x, simExpectedB, queriesB]
        cases firstFreshInList tab (queriesB A p x) with
        | some q => simp
        | none => cases evalB A p x <;> rfl)
      (fun p₁ p₂ ih₁ ih₂ x => by
        simp only [simB, simLiftB2, evalW, evalB, ih₁ x, ih₂ x, simExpectedB, queriesB,
          firstFreshInList_append]
        cases firstFreshInList tab (queriesB A p₁ x) with
        | some q => simp
        | none =>
          cases firstFreshInList tab (queriesB A p₂ x) with
          | some q => simp
          | none => cases evalB A p₁ x <;> cases evalB A p₂ x <;> rfl)
      (fun p₁ p₂ ih₁ ih₂ x => by
        simp only [simB, simLiftB2, evalW, evalB, ih₁ x, ih₂ x, simExpectedB, queriesB,
          firstFreshInList_append]
        cases firstFreshInList tab (queriesB A p₁ x) with
        | some q => simp
        | none =>
          cases firstFreshInList tab (queriesB A p₂ x) with
          | some q => simp
          | none => cases evalB A p₁ x <;> cases evalB A p₂ x <;> rfl)
      (fun b p₁ p₂ ihb ih₁ ih₂ x => by
        simp only [simB, evalW, evalB, ihb x, simExpectedB, queriesB, firstFreshInList_append]
        cases firstFreshInList tab (queriesB A b x) with
        | some q => simp
        | none =>
          cases hb : evalB A b x
          · simp [ih₂ x, simExpectedB]
          · simp [ih₁ x, simExpectedB])
      (fun e ih x => by
        simp only [simB, evalW, evalB, ih x, simExpectedW, queriesB, simExpectedB,
          firstFreshInList_append]
        cases firstFreshInList tab (queriesW A e x) with
        | some q => simp
        | none =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.tail_cons,
            unpairWord_pairWord, Option.map_some, Option.getD_some, firstFreshInList]
          cases hlu : tableLookup tab (evalW A e x) with
          | none => simp
          | some b =>
            have hAb : A (evalW A e x) = b := hcon _ _ hlu
            cases b <;> simp [hAb])
      (fun p e ihp ihe x => by
        simp only [simB, evalW, evalB, ihe x, simExpectedW, queriesB, simExpectedB,
          firstFreshInList_append]
        cases firstFreshInList tab (queriesW A e x) with
        | some q => simp
        | none =>
          simp only [List.tail_cons, unpairWord_pairWord, Option.map_some, Option.getD_some,
            Bool.false_eq_true, ↓reduceIte]
          exact ihp (evalW A e x))
      e
  refine ⟨hrec, ?_⟩
  intro p x
  exact PolyOracleBool.rec
    (motive_1 := fun e => ∀ x, evalW emptyOracle (simW e) (pairWord x tab) =
      simExpectedW tab (evalW A e x) (queriesW A e x))
    (motive_2 := fun p => ∀ x, evalW emptyOracle (simB p) (pairWord x tab) =
      simExpectedB tab (evalB A p x) (queriesB A p x))
    (fun x => hrec .id x)
    (fun w x => hrec (.const w) x)
    (fun b e _ x => hrec (.cons b e) x)
    (fun e _ x => hrec (.tail e) x)
    (fun e₁ e₂ _ _ x => hrec (.append e₁ e₂) x)
    (fun e₁ e₂ _ _ x => hrec (.pair e₁ e₂) x)
    (fun e _ x => hrec (.fst e) x)
    (fun e _ x => hrec (.snd e) x)
    (fun eB e _ _ x => hrec (.takeLen eB e) x)
    (fun c d e _ x => hrec (.polyPad c d e) x)
    (fun b e₁ e₂ _ _ _ x => hrec (.ite b e₁ e₂) x)
    (fun e₁ e₂ _ _ x => hrec (.comp e₁ e₂) x)
    (fun eS eC init step _ _ _ _ x => hrec (.iter eS eC init step) x)
    (fun _ _ => rfl)
    (fun e₁ e₂ ih₁ ih₂ x => eval_simLiftB2 (pred := (· == ·)) (ih₁ x) (ih₂ x) (fun _ _ => rfl))
    (fun e₁ e₂ ih₁ ih₂ x => eval_simLiftB2 (pred := fun w₁ w₂ => decide (w₁.length ≤ w₂.length))
      (ih₁ x) (ih₂ x) (fun _ _ => rfl))
    (fun e₁ e₂ ih₁ ih₂ x => eval_simLiftB2 (pred := fun w₁ w₂ => decide (w₁ <+: w₂))
      (ih₁ x) (ih₂ x) (fun _ _ => rfl))
    (fun e ih x => eval_simLiftB1 (pred := fun w => w.all (· == true)) (ih x) (fun _ => rfl))
    (fun e ih x => eval_simLiftB1 (pred := fun w => match w with | true :: _ => true | _ => false)
      (ih x) (fun _ => rfl))
    (fun eT eQ ihT ihQ x => eval_simLiftB2 (pred := fun wT wQ => (tableLookup wT wQ).isSome)
      (ihT x) (ihQ x) (fun _ _ => rfl))
    (fun eT eQ ihT ihQ x => eval_simLiftB2 (pred := fun wT wQ => (tableLookup wT wQ).getD false)
      (ihT x) (ihQ x) (fun _ _ => rfl))
    (fun p ih x => by
      simp only [simB, simLiftB1, evalW, evalB, ih x, simExpectedB, queriesB]
      cases firstFreshInList tab (queriesB A p x) with
      | some q => simp
      | none => cases evalB A p x <;> rfl)
    (fun p₁ p₂ ih₁ ih₂ x => by
      simp only [simB, simLiftB2, evalW, evalB, ih₁ x, ih₂ x, simExpectedB, queriesB,
        firstFreshInList_append]
      cases firstFreshInList tab (queriesB A p₁ x) with
      | some q => simp
      | none =>
        cases firstFreshInList tab (queriesB A p₂ x) with
        | some q => simp
        | none => cases evalB A p₁ x <;> cases evalB A p₂ x <;> rfl)
    (fun p₁ p₂ ih₁ ih₂ x => by
      simp only [simB, simLiftB2, evalW, evalB, ih₁ x, ih₂ x, simExpectedB, queriesB,
        firstFreshInList_append]
      cases firstFreshInList tab (queriesB A p₁ x) with
      | some q => simp
      | none =>
        cases firstFreshInList tab (queriesB A p₂ x) with
        | some q => simp
        | none => cases evalB A p₁ x <;> cases evalB A p₂ x <;> rfl)
    (fun b p₁ p₂ ihb ih₁ ih₂ x => by
      simp only [simB, evalW, evalB, ihb x, simExpectedB, queriesB, firstFreshInList_append]
      cases firstFreshInList tab (queriesB A b x) with
      | some q => simp
      | none =>
        cases hb : evalB A b x
        · simp [ih₂ x, simExpectedB]
        · simp [ih₁ x, simExpectedB])
    (fun e ih x => by
      simp only [simB, evalW, evalB, ih x, simExpectedW, queriesB, simExpectedB,
        firstFreshInList_append]
      cases firstFreshInList tab (queriesW A e x) with
      | some q => simp
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          unpairWord_pairWord, Option.map_some, Option.getD_some, firstFreshInList]
        cases hlu : tableLookup tab (evalW A e x) with
        | none => simp
        | some b =>
          have hAb : A (evalW A e x) = b := hcon _ _ hlu
          cases b <;> simp [hAb])
    (fun p e ihp ihe x => by
      simp only [simB, evalW, evalB, ihe x, simExpectedW, queriesB, simExpectedB,
        firstFreshInList_append]
      cases firstFreshInList tab (queriesW A e x) with
      | some q => simp
      | none =>
        simp only [List.tail_cons, unpairWord_pairWord, Option.map_some, Option.getD_some,
          Bool.false_eq_true, ↓reduceIte]
        exact ihp (evalW A e x))
    p x

/-- Direct corollary of `sim_sound` for `PolyOracleBool`. -/
theorem evalW_simB_sound {A : Word → Bool} {tab : Word} (hcon : TableConsistent A tab)
    (p : PolyOracleBool) (x : Word) :
    evalW emptyOracle (simB p) (pairWord x tab) =
      simExpectedB tab (evalB A p x) (queriesB A p x) :=
  (sim_sound hcon).2 p x

/-! ## Section 2: Unrelativized Auxiliary Languages (`InNP`, `InCoNP`, `InPSPACE`) -/

/-- Witness length predicate parameterized by `exactLen`: `|w| = bound` if `exactLen = true`,
else `|w| ≤ bound`. -/
def witnessLenOk (exactLen : Bool) (bound : Nat) (w : Word) : Prop :=
  if exactLen then w.length = bound else w.length ≤ bound

/-- Oracle-free `PolyOracleBool` checking `witnessLenOk exactLen (M.wBound |x|) w` given
expressions `eX` and `eW`. -/
def witnessLenProg (exactLen : Bool) (M : NDetOracleMachine)
    (eX eW : PolyOracleWord) : PolyOracleBool :=
  let pad := .polyPad M.wCoeff M.wDeg eX
  if exactLen then .and (.leLen eW pad) (.leLen pad eW) else .leLen eW pad

/-- `witnessLenProg` is oracle-free whenever `eX` and `eW` are oracle-free. -/
theorem isOracleFreeB_witnessLenProg (exactLen : Bool) (M : NDetOracleMachine)
    {eX eW : PolyOracleWord} (hX : IsOracleFreeW eX) (hW : IsOracleFreeW eW) :
    IsOracleFreeB (witnessLenProg exactLen M eX eW) := by
  cases exactLen <;> simp [witnessLenProg, IsOracleFreeB, IsOracleFreeW, hX, hW]

/-- `witnessLenProg` evaluates to `decide (witnessLenOk exactLen (M.wBound |x|) w)`. -/
theorem evalB_witnessLenProg (A : Word → Bool) (exactLen : Bool) (M : NDetOracleMachine)
    (eX eW : PolyOracleWord) (arg : Word) :
    evalB A (witnessLenProg exactLen M eX eW) arg = true ↔
      witnessLenOk exactLen (M.wBound (evalW A eX arg).length) (evalW A eW arg) := by
  cases exactLen
  · simp [witnessLenProg, witnessLenOk, NDetOracleMachine.wBound, evalB, evalW]
  · simp only [witnessLenProg, witnessLenOk, NDetOracleMachine.wBound, ↓reduceIte, evalB, evalW,
      List.length_replicate, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ => Nat.le_antisymm h1 h2, fun h => ⟨Nat.le_of_eq h, Nat.le_of_eq h.symm⟩⟩

/-- Unrelativized prefix-fresh language `langPrefixFresh M exactLen z`:
decodes `z = pairWord (pairWord x tab) pref` and accepts iff some valid branch witness `w`
blocks on a fresh query `q` having `pref` as a prefix. -/
def langPrefixFresh (M : NDetOracleMachine) (exactLen : Bool) (z : Word) : Bool :=
  match unpairWord z with
  | some (xt, pref) =>
    match unpairWord xt with
    | some (x, tab) =>
      (wordsUpTo (M.wBound x.length)).any fun w =>
        (if exactLen then decide (w.length = M.wBound x.length) else true) &&
        match evalW emptyOracle (simB M.verifier) (pairWord (pairWord x w) tab) with
        | true :: q => decide (pref <+: q)
        | _ => false
    | none => false
  | none => false

/-- Exact characterization of `langPrefixFresh M exactLen (pairWord (pairWord x tab) pref)`. -/
theorem langPrefixFresh_spec (M : NDetOracleMachine) (exactLen : Bool)
    (x tab pref : Word) :
    langPrefixFresh M exactLen (pairWord (pairWord x tab) pref) = true ↔
      ∃ w q : Word, witnessLenOk exactLen (M.wBound x.length) w ∧
        evalW emptyOracle (simB M.verifier) (pairWord (pairWord x w) tab) = true :: q ∧
        pref <+: q := by
  simp only [langPrefixFresh, unpairWord_pairWord, List.any_eq_true, mem_wordsUpTo_iff,
    Bool.and_eq_true]
  constructor
  · rintro ⟨w, hw, hlen, hsim⟩
    cases hr : evalW emptyOracle (simB M.verifier) (pairWord (pairWord x w) tab) with
    | nil => simp [hr] at hsim
    | cons b q =>
      cases b
      · simp [hr] at hsim
      · simp only [hr, decide_eq_true_eq] at hsim
        refine ⟨w, q, ?_, hr, hsim⟩
        cases exactLen
        · exact hw
        · simpa [witnessLenOk] using hlen
  · rintro ⟨w, q, hwok, hsim, hpref⟩
    have hwle : w.length ≤ M.wBound x.length := by
      cases exactLen <;> simp [witnessLenOk] at hwok <;> omega
    refine ⟨w, hwle, ?_, by simp [hsim, hpref]⟩
    cases exactLen
    · simp [witnessLenOk] at hwok ⊢
    · simp [witnessLenOk] at hwok ⊢; exact hwok

/-- Unrelativized exact-fresh language `langExactFresh M exactLen z`:
decodes `z = pairWord (pairWord x tab) pref` and accepts iff some valid branch witness `w`
blocks on the exact fresh query `pref`. -/
def langExactFresh (M : NDetOracleMachine) (exactLen : Bool) (z : Word) : Bool :=
  match unpairWord z with
  | some (xt, pref) =>
    match unpairWord xt with
    | some (x, tab) =>
      (wordsUpTo (M.wBound x.length)).any fun w =>
        (if exactLen then decide (w.length = M.wBound x.length) else true) &&
        (evalW emptyOracle (simB M.verifier) (pairWord (pairWord x w) tab) == true :: pref)
    | none => false
  | none => false

/-- Exact characterization of `langExactFresh M exactLen (pairWord (pairWord x tab) pref)`. -/
theorem langExactFresh_spec (M : NDetOracleMachine) (exactLen : Bool)
    (x tab pref : Word) :
    langExactFresh M exactLen (pairWord (pairWord x tab) pref) = true ↔
      ∃ w : Word, witnessLenOk exactLen (M.wBound x.length) w ∧
        evalW emptyOracle (simB M.verifier) (pairWord (pairWord x w) tab) = true :: pref := by
  simp only [langExactFresh, unpairWord_pairWord, List.any_eq_true, mem_wordsUpTo_iff,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨w, hw, hlen, hsim⟩
    refine ⟨w, ?_, hsim⟩
    cases exactLen
    · exact hw
    · simpa [witnessLenOk] using hlen
  · rintro ⟨w, hwok, hsim⟩
    have hwle : w.length ≤ M.wBound x.length := by
      cases exactLen <;> simp [witnessLenOk] at hwok <;> omega
    refine ⟨w, hwle, ?_, hsim⟩
    cases exactLen
    · simp [witnessLenOk] at hwok ⊢
    · simp [witnessLenOk] at hwok ⊢; exact hwok

/-- Unrelativized table-acceptance language `langTableAccept M z`:
decodes `z = pairWord x tab` and accepts iff some bounded witness `w` evaluates under `simB`
to `false :: [true]` (completed acceptance using only entries recorded in `tab`). -/
def langTableAccept (M : NDetOracleMachine) (z : Word) : Bool :=
  match unpairWord z with
  | some (x, tab) =>
    (wordsUpTo (M.wBound x.length)).any fun w =>
      evalW emptyOracle (simB M.verifier) (pairWord (pairWord x w) tab) == false :: [true]
  | none => false

/-- Exact characterization of `langTableAccept M (pairWord x tab)`. -/
theorem langTableAccept_spec (M : NDetOracleMachine) (x tab : Word) :
    langTableAccept M (pairWord x tab) = true ↔
      ∃ w : Word, w.length ≤ M.wBound x.length ∧
        evalW emptyOracle (simB M.verifier) (pairWord (pairWord x w) tab) = false :: [true] := by
  simp only [langTableAccept, unpairWord_pairWord, List.any_eq_true, mem_wordsUpTo_iff, beq_iff_eq]

/-- Unrelativized has-fresh-query language `langHasFresh M exactLen z`:
decodes `z = pairWord x tab` and accepts iff `langPrefixFresh M exactLen (pairWord (pairWord x tab) [])`. -/
def langHasFresh (M : NDetOracleMachine) (exactLen : Bool) (z : Word) : Bool :=
  match unpairWord z with
  | some (x, tab) => langPrefixFresh M exactLen (pairWord (pairWord x tab) [])
  | none => false

/-- Exact characterization of `langHasFresh M exactLen (pairWord x tab)`. -/
theorem langHasFresh_spec (M : NDetOracleMachine) (exactLen : Bool) (x tab : Word) :
    langHasFresh M exactLen (pairWord x tab) = true ↔
      ∃ w q : Word, witnessLenOk exactLen (M.wBound x.length) w ∧
        evalW emptyOracle (simB M.verifier) (pairWord (pairWord x w) tab) = true :: q := by
  simp only [langHasFresh, unpairWord_pairWord, langPrefixFresh_spec, List.nil_prefix, and_true]

/-- Helper proving `x.length ≤ z.length` when `unpairWord z = some (x, y)`. -/
private theorem fst_le_of_unpair {z x y : Word} (h : unpairWord z = some (x, y)) :
    x.length ≤ z.length := by
  rw [unpairWord_sound h, pairWord_length]
  omega

/-- `langPrefixFresh M exactLen` belongs to unrelativized `InNP`. -/
theorem langPrefixFresh_inNP (M : NDetOracleMachine) (exactLen : Bool) :
    InNP (langPrefixFresh M exactLen) := by
  let z := PolyOracleWord.fst .id
  let w := PolyOracleWord.snd .id
  let xt := PolyOracleWord.fst z
  let pref := PolyOracleWord.snd z
  let x := PolyOracleWord.fst xt
  let tab := PolyOracleWord.snd xt
  let validZ := PolyOracleBool.and (.eq (.pair xt pref) z) (.eq (.pair x tab) xt)
  let r := PolyOracleWord.comp (simB M.verifier) (.pair (.pair x w) tab)
  let ver : PolyOracleBool :=
    .and validZ (.and (witnessLenProg exactLen M x w) (.and (.headIsTrue r) (.isPrefix pref (.tail r))))
  refine ⟨⟨M.wCoeff, M.wDeg, ver⟩, ?_, fun inp => ?_⟩
  · have hf := isOracleFreeW_simB M.verifier
    have hwl := isOracleFreeB_witnessLenProg exactLen M (eX := x) (eW := w) trivial trivial
    exact ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩,
      ⟨hwl, ⟨⟨hf, ⟨trivial, trivial⟩, trivial⟩, ⟨trivial, ⟨hf, ⟨trivial, trivial⟩, trivial⟩⟩⟩⟩⟩
  · apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff]
    cases hup1 : unpairWord inp with
    | none =>
      simp only [langPrefixFresh, hup1, Bool.false_eq_true, iff_false, not_exists, not_and]
      intro w0 _ hv
      simp only [ver, validZ, z, xt, pref, x, tab, evalB, evalW, unpairWord_pairWord,
        Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hv
      have hpair := hv.1.1
      rw [← hpair, unpairWord_pairWord] at hup1
      simp at hup1
    | some p1 =>
      rcases p1 with ⟨xt0, pref0⟩
      have hinp : inp = pairWord xt0 pref0 := unpairWord_sound hup1
      cases hup2 : unpairWord xt0 with
      | none =>
        simp only [langPrefixFresh, hup1, hup2, Bool.false_eq_true, iff_false, not_exists, not_and]
        intro w0 _ hv
        simp only [ver, validZ, z, xt, pref, x, tab, evalB, evalW, unpairWord_pairWord,
          Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq, hup1] at hv
        have hpair := hv.1.2
        rw [← hpair, unpairWord_pairWord] at hup2
        simp at hup2
      | some p2 =>
        rcases p2 with ⟨x0, tab0⟩
        have hxt : xt0 = pairWord x0 tab0 := unpairWord_sound hup2
        subst hinp; subst hxt
        rw [langPrefixFresh_spec]
        constructor
        · rintro ⟨w0, _, hv⟩
          simp only [ver, validZ, z, w, xt, pref, x, tab, r, evalB, evalW, unpairWord_pairWord,
            Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hv
          have hwl : witnessLenOk exactLen (M.wBound x0.length) w0 := by
            have := (evalB_witnessLenProg emptyOracle exactLen M x w
              (pairWord (pairWord (pairWord x0 tab0) pref0) w0)).mp hv.2.1
            simpa [x, w, xt, z, evalW] using this
          cases hr : evalW emptyOracle (simB M.verifier) (pairWord (pairWord x0 w0) tab0) with
          | nil => simp [hr] at hv
          | cons b q =>
            cases b
            · simp [hr] at hv
            · refine ⟨w0, q, hwl, hr, ?_⟩
              simpa [hr] using hv.2.2.2
        · rintro ⟨w0, q, hwl, hsim, hpref⟩
          have hwle : w0.length ≤ M.wBound x0.length := by
            cases exactLen <;> simp [witnessLenOk] at hwl <;> omega
          have hxle : x0.length ≤ (pairWord (pairWord x0 tab0) pref0).length := by
            simp [pairWord_length]; omega
          have hwbound : w0.length ≤ M.wBound (pairWord (pairWord x0 tab0) pref0).length :=
            Nat.le_trans hwle (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hxle 1) _))
          refine ⟨w0, hwbound, ?_⟩
          have hwlB : evalB emptyOracle (witnessLenProg exactLen M x w)
              (pairWord (pairWord (pairWord x0 tab0) pref0) w0) = true :=
            (evalB_witnessLenProg emptyOracle exactLen M x w _).mpr (by simpa [x, w, xt, z, evalW] using hwl)
          simp only [ver, validZ, z, w, xt, pref, x, tab, r, evalB, evalW, unpairWord_pairWord,
            Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq]
          refine ⟨⟨trivial, trivial⟩, ?_, by simp [hsim], by simp [hsim, hpref]⟩
          simpa [ver, validZ, z, w, xt, pref, x, tab, evalB, evalW] using hwlB

/-- `langExactFresh M exactLen` belongs to unrelativized `InNP`. -/
theorem langExactFresh_inNP (M : NDetOracleMachine) (exactLen : Bool) :
    InNP (langExactFresh M exactLen) := by
  let z := PolyOracleWord.fst .id
  let w := PolyOracleWord.snd .id
  let xt := PolyOracleWord.fst z
  let pref := PolyOracleWord.snd z
  let x := PolyOracleWord.fst xt
  let tab := PolyOracleWord.snd xt
  let validZ := PolyOracleBool.and (.eq (.pair xt pref) z) (.eq (.pair x tab) xt)
  let r := PolyOracleWord.comp (simB M.verifier) (.pair (.pair x w) tab)
  let ver : PolyOracleBool :=
    .and validZ (.and (witnessLenProg exactLen M x w) (.eq r (.cons true pref)))
  refine ⟨⟨M.wCoeff, M.wDeg, ver⟩, ?_, fun inp => ?_⟩
  · have hf := isOracleFreeW_simB M.verifier
    have hwl := isOracleFreeB_witnessLenProg exactLen M (eX := x) (eW := w) trivial trivial
    exact ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩,
      ⟨hwl, ⟨⟨hf, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩
  · apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff]
    cases hup1 : unpairWord inp with
    | none =>
      simp only [langExactFresh, hup1, Bool.false_eq_true, iff_false, not_exists, not_and]
      intro w0 _ hv
      simp only [ver, validZ, z, xt, pref, x, tab, evalB, evalW, unpairWord_pairWord,
        Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hv
      have hpair := hv.1.1
      rw [← hpair, unpairWord_pairWord] at hup1
      simp at hup1
    | some p1 =>
      rcases p1 with ⟨xt0, pref0⟩
      have hinp : inp = pairWord xt0 pref0 := unpairWord_sound hup1
      cases hup2 : unpairWord xt0 with
      | none =>
        simp only [langExactFresh, hup1, hup2, Bool.false_eq_true, iff_false, not_exists, not_and]
        intro w0 _ hv
        simp only [ver, validZ, z, xt, pref, x, tab, evalB, evalW, unpairWord_pairWord,
          Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq, hup1] at hv
        have hpair := hv.1.2
        rw [← hpair, unpairWord_pairWord] at hup2
        simp at hup2
      | some p2 =>
        rcases p2 with ⟨x0, tab0⟩
        have hxt : xt0 = pairWord x0 tab0 := unpairWord_sound hup2
        subst hinp; subst hxt
        rw [langExactFresh_spec]
        constructor
        · rintro ⟨w0, _, hv⟩
          simp only [ver, validZ, z, w, xt, pref, x, tab, r, evalB, evalW, unpairWord_pairWord,
            Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hv
          have hwl : witnessLenOk exactLen (M.wBound x0.length) w0 := by
            have := (evalB_witnessLenProg emptyOracle exactLen M x w
              (pairWord (pairWord (pairWord x0 tab0) pref0) w0)).mp hv.2.1
            simpa [x, w, xt, z, evalW] using this
          exact ⟨w0, hwl, hv.2.2⟩
        · rintro ⟨w0, hwl, hsim⟩
          have hwle : w0.length ≤ M.wBound x0.length := by
            cases exactLen <;> simp [witnessLenOk] at hwl <;> omega
          have hxle : x0.length ≤ (pairWord (pairWord x0 tab0) pref0).length := by
            simp [pairWord_length]; omega
          have hwbound : w0.length ≤ M.wBound (pairWord (pairWord x0 tab0) pref0).length :=
            Nat.le_trans hwle (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hxle 1) _))
          refine ⟨w0, hwbound, ?_⟩
          have hwlB : evalB emptyOracle (witnessLenProg exactLen M x w)
              (pairWord (pairWord (pairWord x0 tab0) pref0) w0) = true :=
            (evalB_witnessLenProg emptyOracle exactLen M x w _).mpr (by simpa [x, w, xt, z, evalW] using hwl)
          simp only [ver, validZ, z, w, xt, pref, x, tab, r, evalB, evalW, unpairWord_pairWord,
            Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq]
          refine ⟨⟨trivial, trivial⟩, ?_, hsim⟩
          simpa [ver, validZ, z, w, xt, pref, x, tab, evalB, evalW] using hwlB

/-- `langHasFresh M exactLen` belongs to unrelativized `InNP`. -/
theorem langHasFresh_inNP (M : NDetOracleMachine) (exactLen : Bool) :
    InNP (langHasFresh M exactLen) := by
  let z := PolyOracleWord.fst .id
  let w := PolyOracleWord.snd .id
  let x := PolyOracleWord.fst z
  let tab := PolyOracleWord.snd z
  let validZ := PolyOracleBool.eq (.pair x tab) z
  let r := PolyOracleWord.comp (simB M.verifier) (.pair (.pair x w) tab)
  let ver : PolyOracleBool := .and validZ (.and (witnessLenProg exactLen M x w) (.headIsTrue r))
  refine ⟨⟨M.wCoeff, M.wDeg, ver⟩, ?_, fun inp => ?_⟩
  · have hf := isOracleFreeW_simB M.verifier
    have hwl := isOracleFreeB_witnessLenProg exactLen M (eX := x) (eW := w) trivial trivial
    exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨hwl, ⟨hf, ⟨trivial, trivial⟩, trivial⟩⟩⟩
  · apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff]
    cases hup : unpairWord inp with
    | none =>
      simp only [langHasFresh, hup, Bool.false_eq_true, iff_false, not_exists, not_and]
      intro w0 _ hv
      simp only [ver, validZ, z, x, tab, evalB, evalW, unpairWord_pairWord,
        Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hv
      have hpair := hv.1
      rw [← hpair, unpairWord_pairWord] at hup
      simp at hup
    | some p =>
      rcases p with ⟨x0, tab0⟩
      have hinp : inp = pairWord x0 tab0 := unpairWord_sound hup
      subst hinp
      rw [langHasFresh_spec]
      constructor
      · rintro ⟨w0, _, hv⟩
        simp only [ver, validZ, z, w, x, tab, r, evalB, evalW, unpairWord_pairWord,
          Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hv
        have hwl : witnessLenOk exactLen (M.wBound x0.length) w0 := by
          have := (evalB_witnessLenProg emptyOracle exactLen M x w (pairWord (pairWord x0 tab0) w0)).mp hv.2.1
          simpa [x, w, z, evalW] using this
        cases hr : evalW emptyOracle (simB M.verifier) (pairWord (pairWord x0 w0) tab0) with
        | nil => simp [hr] at hv
        | cons b q =>
          cases b
          · simp [hr] at hv
          · exact ⟨w0, q, hwl, hr⟩
      · rintro ⟨w0, q, hwl, hsim⟩
        have hwle : w0.length ≤ M.wBound x0.length := by
          cases exactLen <;> simp [witnessLenOk] at hwl <;> omega
        have hxle : x0.length ≤ (pairWord x0 tab0).length := by simp [pairWord_length]; omega
        have hwbound : w0.length ≤ M.wBound (pairWord x0 tab0).length :=
          Nat.le_trans hwle (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hxle 1) _))
        refine ⟨w0, hwbound, ?_⟩
        have hwlB : evalB emptyOracle (witnessLenProg exactLen M x w) (pairWord (pairWord x0 tab0) w0) = true :=
          (evalB_witnessLenProg emptyOracle exactLen M x w _).mpr (by simpa [x, w, z, evalW] using hwl)
        simp only [ver, validZ, z, w, x, tab, r, evalB, evalW, unpairWord_pairWord,
          Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq]
        refine ⟨trivial, ?_, by simp [hsim]⟩
        simpa [ver, validZ, z, w, x, tab, evalB, evalW] using hwlB

/-- `langTableAccept M` belongs to unrelativized `InNP`. -/
theorem langTableAccept_inNP (M : NDetOracleMachine) : InNP (langTableAccept M) := by
  let z := PolyOracleWord.fst .id
  let w := PolyOracleWord.snd .id
  let x := PolyOracleWord.fst z
  let tab := PolyOracleWord.snd z
  let validZ := PolyOracleBool.eq (.pair x tab) z
  let r := PolyOracleWord.comp (simB M.verifier) (.pair (.pair x w) tab)
  let ver : PolyOracleBool :=
    .and validZ (.and (.leLen w (.polyPad M.wCoeff M.wDeg x)) (.eq r (.const [false, true])))
  refine ⟨⟨M.wCoeff, M.wDeg, ver⟩, ?_, fun inp => ?_⟩
  · have hf := isOracleFreeW_simB M.verifier
    exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨hf, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩
  · apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff]
    cases hup : unpairWord inp with
    | none =>
      simp only [langTableAccept, hup, Bool.false_eq_true, iff_false, not_exists, not_and]
      intro w0 _ hv
      simp only [ver, validZ, z, x, tab, evalB, evalW, unpairWord_pairWord,
        Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hv
      have hpair := hv.1
      rw [← hpair, unpairWord_pairWord] at hup
      simp at hup
    | some p =>
      rcases p with ⟨x0, tab0⟩
      have hinp : inp = pairWord x0 tab0 := unpairWord_sound hup
      subst hinp
      rw [langTableAccept_spec]
      constructor
      · rintro ⟨w0, _, hv⟩
        simp only [ver, validZ, z, w, x, tab, r, evalB, evalW, unpairWord_pairWord,
          Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq,
          List.length_replicate, decide_eq_true_eq] at hv
        exact ⟨w0, hv.2.1, hv.2.2⟩
      · rintro ⟨w0, hwle, hsim⟩
        have hxle : x0.length ≤ (pairWord x0 tab0).length := by simp [pairWord_length]; omega
        have hwbound : w0.length ≤ M.wBound (pairWord x0 tab0).length :=
          Nat.le_trans hwle (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hxle 1) _))
        refine ⟨w0, hwbound, ?_⟩
        simp only [ver, validZ, z, w, x, tab, r, evalB, evalW, unpairWord_pairWord,
          Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq,
          List.length_replicate, decide_eq_true_eq]
        exact ⟨trivial, hwle, hsim⟩

/-- Unrelativized alternating table-acceptance language `langAltTableAccept M z`:
decodes `z = pairWord x tab` and evaluates `evalAltBits` over `simB M.verifier`. -/
def langAltTableAccept (M : NDetOracleMachine) (z : Word) : Bool :=
  match unpairWord z with
  | some (x, tab) =>
    evalAltBits
      (fun w => evalW emptyOracle (simB M.verifier) (pairWord (pairWord x w) tab) == [false, true])
      true (M.wBound x.length) []
  | none => false

/-- Helper: `evalAltBits` of depth `k₁ + d` whose leaf predicate depends only on the first `k₁`
bits collapses identically to `evalAltBits` of depth `k₁`. -/
private theorem evalAltBits_take_collapse (f : Word → Bool) (k₁ : Nat) :
    ∀ (d : Nat) (ex : Bool) (rem : Nat) (pref : Word),
      pref.length + rem = k₁ →
      evalAltBits (fun u => f (u.take k₁)) ex (rem + d) pref = evalAltBits f ex rem pref := by
  intro d ex rem
  induction rem generalizing ex with
  | zero =>
    intro pref hp
    have hplen : pref.length = k₁ := by omega
    have hcon : ∀ suf : Word, suf.length = d → f ((pref ++ suf).take k₁) = f pref := by
      intro suf _
      rw [List.take_append_of_le_length (Nat.le_of_eq hplen.symm), List.take_of_length_le (Nat.le_of_eq hplen)]
    simp only [Nat.zero_add, evalAltBits]
    rw [evalAltBits_congr (g := fun _ => f pref) ex d pref hcon]
    exact evalAltBits_const_pub (f pref) ex d pref
  | succ rem ih =>
    intro pref hp
    have hstep : rem + 1 + d = (rem + d) + 1 := by omega
    rw [hstep]
    cases ex
    · simp only [evalAltBits]
      rw [ih true (pref ++ [false]) (by simp; omega), ih true (pref ++ [true]) (by simp; omega)]
    · simp only [evalAltBits]
      rw [ih false (pref ++ [false]) (by simp; omega), ih false (pref ++ [true]) (by simp; omega)]
where
  evalAltBits_const_pub (c : Bool) : ∀ (ex : Bool) (k : Nat) (pref : Word),
      evalAltBits (fun _ => c) ex k pref = c
    | _, 0, _ => rfl
    | true, k + 1, pref => by simp [evalAltBits, evalAltBits_const_pub c false k]
    | false, k + 1, pref => by simp [evalAltBits, evalAltBits_const_pub c true k]

/-- `langAltTableAccept M` belongs to unrelativized `InPSPACE`. -/
theorem langAltTableAccept_inPSPACE (M : NDetOracleMachine) : InPSPACE (langAltTableAccept M) := by
  let z := PolyOracleWord.fst .id
  let w := PolyOracleWord.snd .id
  let x := PolyOracleWord.fst z
  let tab := PolyOracleWord.snd z
  let validZ := PolyOracleBool.eq (.pair x tab) z
  let wTrim := PolyOracleWord.takeLen (.polyPad M.wCoeff M.wDeg x) w
  let r := PolyOracleWord.comp (simB M.verifier) (.pair (.pair x wTrim) tab)
  let ver : PolyOracleBool := .and validZ (.eq r (.const [false, true]))
  refine ⟨⟨M.wCoeff, M.wDeg, ver⟩, ?_, fun inp => ?_⟩
  · have hf := isOracleFreeW_simB M.verifier
    exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨hf, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩⟩
  · unfold NDetOracleMachine.acceptsAlt
    cases hup : unpairWord inp with
    | none =>
      simp only [langAltTableAccept, hup]
      have hfalse : ∀ suf : Word, suf.length = M.wBound inp.length →
          evalB emptyOracle ver (pairWord inp ([] ++ suf)) = false := by
        intro suf _
        simp only [ver, validZ, z, x, tab, evalB, evalW, unpairWord_pairWord,
          Option.map_some, Option.getD_some, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        left
        intro heq
        rw [← heq, unpairWord_pairWord] at hup
        simp at hup
      change evalAltBits (fun w => evalB emptyOracle ver (pairWord inp w)) true (M.wBound inp.length) [] = false
      rw [evalAltBits_congr (g := fun _ => false) true (M.wBound inp.length) [] hfalse]
      exact evalAltBits_take_collapse.evalAltBits_const_pub false true _ []
    | some p =>
      rcases p with ⟨x0, tab0⟩
      have hinp : inp = pairWord x0 tab0 := unpairWord_sound hup
      subst hinp
      simp only [langAltTableAccept, unpairWord_pairWord]
      have hxle : x0.length ≤ (pairWord x0 tab0).length := by simp [pairWord_length]; omega
      have hkle : M.wBound x0.length ≤ M.wBound (pairWord x0 tab0).length :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hxle 1) _)
      have hsplit : M.wBound (pairWord x0 tab0).length =
          M.wBound x0.length + (M.wBound (pairWord x0 tab0).length - M.wBound x0.length) :=
        (Nat.add_sub_of_le hkle).symm
      have hpred : (fun w0 => evalB emptyOracle ver (pairWord (pairWord x0 tab0) w0)) =
          (fun u => (evalW emptyOracle (simB M.verifier)
            (pairWord (pairWord x0 (u.take (M.wBound x0.length))) tab0) == [false, true])) := by
        funext u
        simp [ver, validZ, z, w, x, tab, wTrim, r, evalB, evalW, NDetOracleMachine.wBound]
      change evalAltBits (fun w0 => evalB emptyOracle ver (pairWord (pairWord x0 tab0) w0)) true
        (M.wBound (pairWord x0 tab0).length) [] = _
      rw [hpred, hsplit]
      exact evalAltBits_take_collapse
        (fun w0 => evalW emptyOracle (simB M.verifier) (pairWord (pairWord x0 w0) tab0) == [false, true])
        (M.wBound x0.length) _ true (M.wBound x0.length) [] (by simp)

/-! ## Section 3: Constructive Query-Pool Discovery & Flagship Theorem 1 (`P = NP ↔ ∀ A, P(A) = NP_B(A)`) -/

/-- Constructive bit-by-bit prefix-search program `findFreshProg`: given oracle-free `P`-deciders
`pPref` and `pExact` for `langPrefixFresh` and `langExactFresh` and query-length polynomial
`(cQ, dQ)`, locates a fresh query `q` on input `pairWord x tab` in `cQ * (|x| + 1)^dQ + 1` steps. -/
def findFreshProg (pPref pExact : PolyOracleBool) (cQ dQ : Nat) : PolyOracleWord :=
  let eSteps := PolyOracleWord.cons true (.polyPad cQ dQ (.fst .id))
  let eCap := PolyOracleWord.cons true (.pair (.polyPad cQ dQ (.fst .id)) (.const [true]))
  let init := PolyOracleWord.pair (.const []) (.const [])
  -- Step receives `arg = pairWord (pairWord x tab) (pairWord pref found)`
  let xt := PolyOracleWord.fst .id
  let st := PolyOracleWord.snd .id
  let pref := PolyOracleWord.fst st
  let found := PolyOracleWord.snd st
  let step : PolyOracleWord :=
    .ite (.headIsTrue found) st
      (.ite (.comp pExact (.pair xt pref)) (.pair pref (.const [true]))
        (.ite (.comp pPref (.pair xt (.append pref (.const [false]))))
          (.pair (.append pref (.const [false])) (.const []))
          (.pair (.append pref (.const [true])) (.const []))))
  .fst (.iter eSteps eCap init step)

/-- `findFreshProg` is oracle-free whenever `pPref` and `pExact` are oracle-free. -/
theorem isOracleFreeW_findFreshProg {pPref pExact : PolyOracleBool}
    (hp : IsOracleFreeB pPref) (he : IsOracleFreeB pExact) (cQ dQ : Nat) :
    IsOracleFreeW (findFreshProg pPref pExact cQ dQ) := by
  simp [findFreshProg, IsOracleFreeW, IsOracleFreeB, hp, he]

/-- **Bit-by-Bit Prefix Search Soundness (`findFreshProg_sound`):**
Whenever `tab` is consistent with `A` and there exists at least one fresh query on `(x, tab)`
(with all queries bounded by `cQ * (|x| + 1)^dQ`), `findFreshProg` finds an exact fresh query `q`
such that `langExactFresh M exactLen (pairWord (pairWord x tab) q) = true`. -/
theorem findFreshProg_sound (M : NDetOracleMachine) (exactLen : Bool)
    {pPref pExact : PolyOracleBool}
    (hpF : IsOracleFreeB pPref) (heF : IsOracleFreeB pExact)
    (hpSpec : ∀ z, evalB emptyOracle pPref z = langPrefixFresh M exactLen z)
    (heSpec : ∀ z, evalB emptyOracle pExact z = langExactFresh M exactLen z)
    {A : Word → Bool} {tab x : Word} (hcon : TableConsistent A tab)
    (hhas : langPrefixFresh M exactLen (pairWord (pairWord x tab) []) = true) :
    langExactFresh M exactLen
      (pairWord (pairWord x tab)
        (evalW A (findFreshProg pPref pExact M.maxQueryLenPoly.1 M.maxQueryLenPoly.2)
          (pairWord x tab))) = true := by
  set cQ := M.maxQueryLenPoly.1
  set dQ := M.maxQueryLenPoly.2
  set qMax := cQ * (x.length + 1) ^ dQ
  set cap := 1 + (2 * qMax + 1 + 1)
  have hfree := isOracleFreeW_findFreshProg hpF heF cQ dQ
  rw [evalW_oracleFree_congr hfree emptyOracle A]
  have hqLenBound : ∀ pref : Word,
      langPrefixFresh M exactLen (pairWord (pairWord x tab) pref) = true →
      pref.length ≤ qMax := by
    intro pref hpf
    obtain ⟨w, q, hwok, hsim, hpref⟩ := (langPrefixFresh_spec M exactLen x tab pref).mp hpf
    rw [evalW_simB_sound hcon M.verifier (pairWord x w)] at hsim
    simp only [simExpectedB] at hsim
    cases hfq : firstFreshInList tab (queriesB A M.verifier (pairWord x w)) with
    | none => simp [hfq] at hsim
    | some q0 =>
      rw [hfq] at hsim
      have hqq : q0 = q := by simpa using hsim
      subst hqq
      have ⟨hmq, _⟩ := firstFreshInList_eq_some_spec hfq
      have hwle : w.length ≤ M.wBound x.length := by
        cases exactLen <;> simp [witnessLenOk] at hwok <;> omega
      have hqmem : q0 ∈ AllTreeQueries M A x :=
        (mem_allTreeQueries_iff M A x q0).mpr ⟨w, hwle, hmq⟩
      exact Nat.le_trans hpref.length_le (allTreeQueries_len_le M A x q0 hqmem)
  let stepFn : Word → Word := fun s =>
    let pref := ((unpairWord s).map Prod.fst).getD []
    let found := ((unpairWord s).map Prod.snd).getD []
    if match found with | true :: _ => true | _ => false then s
    else if evalB emptyOracle pExact (pairWord (pairWord x tab) pref) then pairWord pref [true]
    else if evalB emptyOracle pPref (pairWord (pairWord x tab) (pref ++ [false])) then
      pairWord (pref ++ [false]) []
    else pairWord (pref ++ [true]) []
  have hinv : ∀ k : Nat,
      (∃ pref, iterLoop stepFn cap (pairWord [] []) k = pairWord pref [true] ∧
        langExactFresh M exactLen (pairWord (pairWord x tab) pref) = true) ∨
      (∃ pref, iterLoop stepFn cap (pairWord [] []) k = pairWord pref [] ∧
        pref.length = k ∧
        langPrefixFresh M exactLen (pairWord (pairWord x tab) pref) = true) := by
    intro k
    induction k with
    | zero =>
      right
      refine ⟨[], ?_, rfl, hhas⟩
      simp only [iterLoop]
      exact List.take_of_length_le (by simp [cap])
    | succ k ih =>
      rcases ih with ⟨pref, hst, hex⟩ | ⟨pref, hst, hlen, hpf⟩
      · left
        refine ⟨pref, ?_, hex⟩
        have hplen : pref.length ≤ qMax := by
          obtain ⟨w, hwok, hsim⟩ := (langExactFresh_spec M exactLen x tab pref).mp hex
          exact hqLenBound pref ((langPrefixFresh_spec M exactLen x tab pref).mpr
            ⟨w, pref, hwok, hsim, List.prefix_refl pref⟩)
        rw [iterLoop, hst]
        have hstep : stepFn (pairWord pref [true]) = pairWord pref [true] := by
          simp [stepFn]
        rw [hstep]
        exact List.take_of_length_le (by simp [cap]; omega)
      · have hplen : pref.length ≤ qMax := hqLenBound pref hpf
        rw [iterLoop, hst]
        by_cases hex : langExactFresh M exactLen (pairWord (pairWord x tab) pref) = true
        · left
          refine ⟨pref, ?_, hex⟩
          have hstep : stepFn (pairWord pref []) = pairWord pref [true] := by
            simp [stepFn, heSpec, hex]
          rw [hstep]
          exact List.take_of_length_le (by simp [cap]; omega)
        · have hexF : langExactFresh M exactLen (pairWord (pairWord x tab) pref) = false :=
            Bool.eq_false_iff.mpr hex
          obtain ⟨w, q, hwok, hsim, hpref⟩ := (langPrefixFresh_spec M exactLen x tab pref).mp hpf
          have hne : q ≠ pref := by
            intro heq
            subst heq
            exact hex ((langExactFresh_spec M exactLen x tab q).mpr ⟨w, hwok, hsim⟩)
          obtain ⟨suf, hsuf⟩ := hpref
          cases suf with
          | nil =>
            simp at hsuf
            exact absurd hsuf.symm hne
          | cons b rest =>
            have hqlen : (pref ++ [b]).length ≤ qMax := by
              have hpb : pref ++ [b] <+: q := ⟨rest, by simpa [List.append_assoc] using hsuf⟩
              exact hqLenBound (pref ++ [b]) ((langPrefixFresh_spec M exactLen x tab (pref ++ [b])).mpr
                ⟨w, q, hwok, hsim, hpb⟩)
            by_cases hf0 : langPrefixFresh M exactLen (pairWord (pairWord x tab) (pref ++ [false])) = true
            · right
              refine ⟨pref ++ [false], ?_, by simp [hlen], hf0⟩
              have hstep : stepFn (pairWord pref []) = pairWord (pref ++ [false]) [] := by
                simp [stepFn, heSpec, hexF, hpSpec, hf0]
              rw [hstep]
              have hlen0 : (pref ++ [false]).length ≤ qMax := hqLenBound _ hf0
              exact List.take_of_length_le (by simp [cap]; omega)
            · have hf0F : langPrefixFresh M exactLen (pairWord (pairWord x tab) (pref ++ [false])) = false :=
                Bool.eq_false_iff.mpr hf0
              have hbtrue : b = true := by
                cases b
                · exfalso
                  have hpb : pref ++ [false] <+: q := ⟨rest, by simpa [List.append_assoc] using hsuf⟩
                  exact hf0 ((langPrefixFresh_spec M exactLen x tab (pref ++ [false])).mpr
                    ⟨w, q, hwok, hsim, hpb⟩)
                · rfl
              subst hbtrue
              have hf1 : langPrefixFresh M exactLen (pairWord (pairWord x tab) (pref ++ [true])) = true :=
                (langPrefixFresh_spec M exactLen x tab (pref ++ [true])).mpr
                  ⟨w, q, hwok, hsim, ⟨rest, by simpa [List.append_assoc] using hsuf⟩⟩
              right
              refine ⟨pref ++ [true], ?_, by simp [hlen], hf1⟩
              have hstep : stepFn (pairWord pref []) = pairWord (pref ++ [true]) [] := by
                simp [stepFn, heSpec, hexF, hpSpec, hf0F]
              rw [hstep]
              exact List.take_of_length_le (by simp [cap]; omega)
  have hfinal := hinv (qMax + 1)
  rcases hfinal with ⟨pref, hst, hex⟩ | ⟨pref, _, hlen, hpf⟩
  · have hcap_eq : (true :: pairWord (List.replicate (cQ * (x.length + 1) ^ dQ) true) [true]).length = cap := by
      simp [cap, qMax]; omega
    have hsteps_eq : (true :: List.replicate (cQ * (x.length + 1) ^ dQ) true).length = qMax + 1 := by
      simp [qMax]
    have heval : evalW emptyOracle (findFreshProg pPref pExact cQ dQ) (pairWord x tab) = pref := by
      unfold findFreshProg
      rw [evalW, evalW]
      have hC : (evalW emptyOracle (.cons true (.pair (.polyPad cQ dQ (.fst .id)) (.const [true])))
          (pairWord x tab)).length = cap := by
        simpa [evalW] using hcap_eq
      have hS : (evalW emptyOracle (.cons true (.polyPad cQ dQ (.fst .id)))
          (pairWord x tab)).length = qMax + 1 := by
        simpa [evalW] using hsteps_eq
      have hI : evalW emptyOracle (.pair (.const []) (.const [])) (pairWord x tab) = pairWord [] [] := rfl
      rw [hC, hS, hI]
      have hfn_eq : (fun s => evalW emptyOracle
          (.ite (.headIsTrue (.snd (.snd .id))) (.snd .id)
            (.ite (.comp pExact (.pair (.fst .id) (.fst (.snd .id))))
              (.pair (.fst (.snd .id)) (.const [true]))
              (.ite (.comp pPref (.pair (.fst .id) (.append (.fst (.snd .id)) (.const [false]))))
                (.pair (.append (.fst (.snd .id)) (.const [false])) (.const []))
                (.pair (.append (.fst (.snd .id)) (.const [true])) (.const [])))))
          (pairWord (pairWord x tab) s)) = stepFn := by
        funext s
        simp [stepFn, evalW, evalB]
        rfl
      rw [hfn_eq, hst]
      simp
    rw [heval]
    exact hex
  · exfalso
    have hle := hqLenBound pref hpf
    omega

/-- Constructive iterative query-pool discovery machine `discoverTableProg`: runs `cB * (|x| + 1)^dB`
rounds of `findFreshProg` + one oracle query `.query q`, building a complete consistent table
covering the entire query pool of `M^A(x)`. -/
def discoverTableProg (pPref pExact : PolyOracleBool) (cB dB cQ dQ : Nat) : PolyOracleWord :=
  let eSteps := PolyOracleWord.polyPad cB dB .id
  let eCap := PolyOracleWord.polyPad (cB * (2 * cQ + 3)) (dB + dQ) .id
  let init := PolyOracleWord.const []
  let x := PolyOracleWord.fst .id
  let tab := PolyOracleWord.snd .id
  let hasFresh := PolyOracleBool.comp pPref (.pair (.pair x tab) (.const []))
  let freshQ := PolyOracleWord.comp (findFreshProg pPref pExact cQ dQ) (.pair x tab)
  let step : PolyOracleWord :=
    .ite hasFresh
      (.pair (.ite (.query freshQ) (.cons true freshQ) (.cons false freshQ)) tab)
      tab
  .iter eSteps eCap init step

/-- **Constructive Query-Pool Enumeration Lemma (`bls84_query_pool_discovery`):**
Given `M`, query-pool bound `cB * (|x| + 1)^dB`, and oracle-free `P`-deciders for
`langPrefixFresh` and `langExactFresh`, `discoverTableProg` produces on every input `x` an
encoded partial table `tabF` that is consistent with `A` AND covers EVERY query in the
computation tree of `M^A(x)`. -/
theorem bls84_query_pool_discovery (M : NDetOracleMachine) (exactLen : Bool)
    {cB dB : Nat} {pPref pExact : PolyOracleBool}
    (hpF : IsOracleFreeB pPref) (heF : IsOracleFreeB pExact)
    (hpSpec : ∀ z, evalB emptyOracle pPref z = langPrefixFresh M exactLen z)
    (heSpec : ∀ z, evalB emptyOracle pExact z = langExactFresh M exactLen z)
    {A : Word → Bool} {x : Word}
    (hpool : (if exactLen then AllAltTreeQueries M A x else AllTreeQueries M A x).card ≤
      cB * (x.length + 1) ^ dB) :
    let tabF := evalW A (discoverTableProg pPref pExact cB dB
      M.maxQueryLenPoly.1 M.maxQueryLenPoly.2) x
    TableConsistent A tabF ∧
      (∀ q ∈ (if exactLen then AllAltTreeQueries M A x else AllTreeQueries M A x),
        q ∈ tableDom tabF) := by
  set cQ := M.maxQueryLenPoly.1
  set dQ := M.maxQueryLenPoly.2
  set B := cB * (x.length + 1) ^ dB
  set qMax := cQ * (x.length + 1) ^ dQ
  set cap := (cB * (2 * cQ + 3)) * (x.length + 1) ^ (dB + dQ)
  set pool := if exactLen then AllAltTreeQueries M A x else AllTreeQueries M A x
  have hcap_ge : B * (2 * qMax + 3) ≤ cap := by
    have h1 : 1 ≤ (x.length + 1) ^ dQ := Nat.one_le_pow dQ (x.length + 1) (Nat.succ_pos _)
    have h3 : 2 * qMax + 3 ≤ (2 * cQ + 3) * (x.length + 1) ^ dQ := by
      have : (2 * cQ + 3) * (x.length + 1) ^ dQ =
          2 * (cQ * (x.length + 1) ^ dQ) + 3 * (x.length + 1) ^ dQ := by ring
      omega
    have hmul := Nat.mul_le_mul_left B h3
    have hrhs : B * ((2 * cQ + 3) * (x.length + 1) ^ dQ) = cap := by
      simp only [B, cap, Nat.pow_add]; ring
    omega
  have hmem_pool : ∀ w q, witnessLenOk exactLen (M.wBound x.length) w →
      q ∈ queriesB A M.verifier (pairWord x w) → q ∈ pool := by
    intro w q hwok hq
    cases exactLen
    · simp only [pool, Bool.false_eq_true, ↓reduceIte, mem_allTreeQueries_iff]
      exact ⟨w, hwok, hq⟩
    · simp only [pool, ↓reduceIte, mem_allAltTreeQueries_iff]
      exact ⟨w, hwok, hq⟩
  have hnot_fresh_cov : ∀ tab, TableConsistent A tab →
      langPrefixFresh M exactLen (pairWord (pairWord x tab) []) = false →
      ∀ q ∈ pool, q ∈ tableDom tab := by
    intro tab hcon hno q hq
    have ⟨w, hwok, hqw⟩ : ∃ w, witnessLenOk exactLen (M.wBound x.length) w ∧
        q ∈ queriesB A M.verifier (pairWord x w) := by
      cases exactLen
      · simp only [pool, Bool.false_eq_true, ↓reduceIte, mem_allTreeQueries_iff] at hq
        exact hq
      · simp only [pool, ↓reduceIte, mem_allAltTreeQueries_iff] at hq
        exact hq
    cases hfq : firstFreshInList tab (queriesB A M.verifier (pairWord x w)) with
    | none =>
      exact (firstFreshInList_eq_none_iff tab _).mp hfq q hqw
    | some q' =>
      exfalso
      have hsim := evalW_simB_sound hcon M.verifier (pairWord x w)
      simp only [simExpectedB, hfq] at hsim
      have htrue : langPrefixFresh M exactLen (pairWord (pairWord x tab) []) = true :=
        (langPrefixFresh_spec M exactLen x tab []).mpr ⟨w, q', hwok, hsim, List.nil_prefix⟩
      rw [htrue] at hno
      simp at hno
  let stepFn : Word → Word := fun tab =>
    if evalB A pPref (pairWord (pairWord x tab) []) then
      let q := evalW A (findFreshProg pPref pExact cQ dQ) (pairWord x tab)
      tableConsWord q (A q) tab
    else tab
  have hinv : ∀ r ≤ B,
      let tab := iterLoop stepFn cap [] r
      TableConsistent A tab ∧
      tableDom tab ⊆ pool ∧
      tab.length ≤ r * (2 * qMax + 3) ∧
      ((∀ q ∈ pool, q ∈ tableDom tab) ∨ r ≤ (tableDom tab).card) := by
    intro r hr
    induction r with
    | zero =>
      simp only [iterLoop, List.take_nil]
      refine ⟨tableConsistent_nil A, by rw [tableDom_nil]; exact Finset.empty_subset _, by simp, Or.inr (Nat.zero_le _)⟩
    | succ r ih =>
      obtain ⟨hcon, hsub, hlen, hprog⟩ := ih (Nat.le_of_succ_le hr)
      set tab := iterLoop stepFn cap [] r
      have hpf_eq : evalB A pPref (pairWord (pairWord x tab) []) =
          langPrefixFresh M exactLen (pairWord (pairWord x tab) []) := by
        rw [evalB_oracleFree_congr hpF emptyOracle A, hpSpec]
      rw [iterLoop]
      by_cases hhas : langPrefixFresh M exactLen (pairWord (pairWord x tab) []) = true
      · have hstep : stepFn tab = tableConsWord
            (evalW A (findFreshProg pPref pExact cQ dQ) (pairWord x tab))
            (A (evalW A (findFreshProg pPref pExact cQ dQ) (pairWord x tab))) tab := by
          simp [stepFn, hpf_eq, hhas]
        set q := evalW A (findFreshProg pPref pExact cQ dQ) (pairWord x tab)
        have hex : langExactFresh M exactLen (pairWord (pairWord x tab) q) = true :=
          findFreshProg_sound M exactLen hpF heF hpSpec heSpec hcon hhas
        obtain ⟨w, hwok, hsim⟩ := (langExactFresh_spec M exactLen x tab q).mp hex
        rw [evalW_simB_sound hcon M.verifier (pairWord x w)] at hsim
        simp only [simExpectedB] at hsim
        have ⟨hq_in_pool, hq_fresh⟩ : q ∈ pool ∧ q ∉ tableDom tab := by
          cases hfq : firstFreshInList tab (queriesB A M.verifier (pairWord x w)) with
          | none => simp [hfq] at hsim
          | some q0 =>
            rw [hfq] at hsim
            have hqq : q0 = q := by simpa using hsim
            rw [← hqq]
            obtain ⟨hmw, hnf⟩ := firstFreshInList_eq_some_spec hfq
            exact ⟨hmem_pool w q0 hwok hmw, hnf⟩
        have hqlen : q.length ≤ qMax := by
          have hq_all : q ∈ AllTreeQueries M A x := by
            cases exactLen
            · simpa [pool] using hq_in_pool
            · exact allAltTreeQueries_subset_allTreeQueries M A x (by simpa [pool] using hq_in_pool)
          exact allTreeQueries_len_le M A x q hq_all
        have hcons_len : (tableConsWord q (A q) tab).length ≤ (r + 1) * (2 * qMax + 3) := by
          have hmul : (r + 1) * (2 * qMax + 3) = r * (2 * qMax + 3) + (2 * qMax + 3) := by ring
          simp only [tableConsWord, pairWord_length, List.length_cons]
          omega
        have htake : (tableConsWord q (A q) tab).take cap = tableConsWord q (A q) tab :=
          List.take_of_length_le (Nat.le_trans hcons_len (Nat.le_trans (Nat.mul_le_mul_right _ hr) hcap_ge))
        rw [hstep, htake]
        refine ⟨tableConsistent_tableConsWord hcon q,
          by rw [tableDom_tableConsWord]; exact Finset.insert_subset hq_in_pool hsub,
          hcons_len, ?_⟩
        rcases hprog with hcov | hcard
        · exact absurd (hcov q hq_in_pool) hq_fresh
        · right
          rw [tableDom_tableConsWord_card hq_fresh]
          omega
      · have hno : langPrefixFresh M exactLen (pairWord (pairWord x tab) []) = false :=
          Bool.eq_false_iff.mpr hhas
        have hstep : stepFn tab = tab := by simp [stepFn, hpf_eq, hno]
        have htake : tab.take cap = tab :=
          List.take_of_length_le (Nat.le_trans hlen (Nat.le_trans
            (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hr)) hcap_ge))
        rw [hstep, htake]
        have hlen' : tab.length ≤ (r + 1) * (2 * qMax + 3) :=
          Nat.le_trans hlen (Nat.mul_le_mul_right _ (Nat.le_succ r))
        exact ⟨hcon, hsub, hlen', Or.inl (hnot_fresh_cov tab hcon hno)⟩
  obtain ⟨hcon, hsub, _, hprog⟩ := hinv B (Nat.le_refl B)
  have heval : evalW A (discoverTableProg pPref pExact cB dB cQ dQ) x = iterLoop stepFn cap [] B := by
    unfold discoverTableProg
    rw [evalW]
    have hS : (evalW A (.polyPad cB dB .id) x).length = B := by simp [evalW, B]
    have hC : (evalW A (.polyPad (cB * (2 * cQ + 3)) (dB + dQ) .id) x).length = cap := by
      simp [evalW, cap]
    have hI : evalW A (.const []) x = [] := rfl
    rw [hS, hC, hI]
    congr 1
    funext s
    simp only [stepFn, tableConsWord, evalW, evalB, unpairWord_pairWord,
      Option.map_some, Option.getD_some]
    by_cases hpf : evalB A pPref (pairWord (pairWord x s) []) = true
    · simp only [hpf, ↓reduceIte]
      generalize evalW A (findFreshProg pPref pExact cQ dQ) (pairWord x s) = q
      cases A q <;> rfl
    · simp [hpf]
  simp only [heval]
  refine ⟨hcon, ?_⟩
  rcases hprog with hcov | hcard
  · exact hcov
  · have heq : tableDom (iterLoop stepFn cap [] B) = pool :=
      Finset.eq_of_subset_of_card_le hsub (Nat.le_trans hpool hcard)
    intro q hq
    rw [heq]
    exact hq

/-- If `P = NP` (unrelativized), then `NP_B(A) ⊆ NP_Q(A)` for every oracle `A`. -/
theorem bls84_p_eq_np_implies_npb_subset_npq (hPNP : ∀ L, InNP L → InP L)
    (A : Word → Bool) (L : Word → Bool) (hL : InNPB A L) :
    InNPQ A L := by
  obtain ⟨M, cB, dB, hacc, hpool⟩ := hL
  obtain ⟨pPref, hpF, hpSpec⟩ := hPNP _ (langPrefixFresh_inNP M false)
  obtain ⟨pExact, heF, heSpec⟩ := hPNP _ (langExactFresh_inNP M false)
  let gen := discoverTableProg pPref pExact cB dB M.maxQueryLenPoly.1 M.maxQueryLenPoly.2
  let x := PolyOracleWord.fst (.fst .id)
  let tab := PolyOracleWord.snd (.fst .id)
  let w := PolyOracleWord.snd .id
  let v : PolyOracleBool := .eq (.comp (simB M.verifier) (.pair (.pair x w) tab)) (.const [false, true])
  refine ⟨gen, M.wCoeff, M.wDeg, v, ⟨⟨isOracleFreeW_simB M.verifier, ⟨trivial, trivial⟩, trivial⟩, trivial⟩,
    fun inp => ?_⟩
  obtain ⟨hcon, hcov⟩ := bls84_query_pool_discovery M false hpF heF hpSpec heSpec (hpool inp)
  rw [← hacc inp, NDetOracleMachine.accepts_eq_true_iff]
  constructor
  · rintro ⟨w0, hw0, hv0⟩
    refine ⟨w0, hw0, ?_⟩
    have hsim := evalW_simB_sound hcon M.verifier (pairWord inp w0)
    have hnone : firstFreshInList (evalW A gen inp) (queriesB A M.verifier (pairWord inp w0)) = none :=
      (firstFreshInList_eq_none_iff _ _).mpr fun q hq =>
        hcov q ((mem_allTreeQueries_iff M A inp q).mpr ⟨w0, hw0, hq⟩)
    simp only [gen] at hnone
    simp only [simExpectedB, hnone, hv0] at hsim
    simpa [v, x, tab, w, gen, evalB, evalW] using hsim
  · rintro ⟨w0, hw0, hv0⟩
    refine ⟨w0, hw0, ?_⟩
    have hsim := evalW_simB_sound hcon M.verifier (pairWord inp w0)
    have hnone : firstFreshInList (evalW A gen inp) (queriesB A M.verifier (pairWord inp w0)) = none :=
      (firstFreshInList_eq_none_iff _ _).mpr fun q hq =>
        hcov q ((mem_allTreeQueries_iff M A inp q).mpr ⟨w0, hw0, hq⟩)
    simp only [gen] at hnone
    simp only [simExpectedB, hnone] at hsim
    simp only [v, x, tab, w, gen, evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some,
      beq_iff_eq] at hv0
    rw [hsim] at hv0
    simpa using hv0

/-- **Flagship Theorem 1 (Book–Long–Selman 1984, Theorem 3.3 — Positive Relativization of `P = NP`):**
Unrelativized `P = NP` holds if and only if `P(A) = NP_B(A)` holds for EVERY oracle `A`. -/
theorem bls84_positive_relativization_P_eq_NP :
    (∀ L : Word → Bool, InP L ↔ InNP L) ↔
      (∀ (A : Word → Bool) (L : Word → Bool), InPA A L ↔ InNPB A L) := by
  constructor
  · intro hPNP A L
    refine ⟨inPA_subset_inNPB, fun hL => ?_⟩
    obtain ⟨M, cB, dB, hacc, hpool⟩ := hL
    obtain ⟨pPref, hpF, hpSpec⟩ := (hPNP _).mpr (langPrefixFresh_inNP M false)
    obtain ⟨pExact, heF, heSpec⟩ := (hPNP _).mpr (langExactFresh_inNP M false)
    obtain ⟨pAcc, haF, haSpec⟩ := (hPNP _).mpr (langTableAccept_inNP M)
    let gen := discoverTableProg pPref pExact cB dB M.maxQueryLenPoly.1 M.maxQueryLenPoly.2
    refine ⟨.comp pAcc (.pair .id gen), fun x => ?_⟩
    obtain ⟨hcon, hcov⟩ := bls84_query_pool_discovery M false hpF heF hpSpec heSpec (hpool x)
    simp only [evalB, evalW]
    rw [evalB_oracleFree_congr haF emptyOracle A, haSpec]
    apply Bool.eq_iff_iff.mpr
    rw [langTableAccept_spec, ← hacc x, NDetOracleMachine.accepts_eq_true_iff]
    constructor
    · rintro ⟨w0, hw0, hsim0⟩
      have hsim := evalW_simB_sound hcon M.verifier (pairWord x w0)
      have hnone : firstFreshInList (evalW A gen x) (queriesB A M.verifier (pairWord x w0)) = none :=
        (firstFreshInList_eq_none_iff _ _).mpr fun q hq =>
          hcov q ((mem_allTreeQueries_iff M A x q).mpr ⟨w0, hw0, hq⟩)
      simp only [gen] at hnone
      simp only [simExpectedB, hnone] at hsim
      simp only [gen] at hsim0
      rw [hsim] at hsim0
      exact ⟨w0, hw0, by simpa using hsim0⟩
    · rintro ⟨w0, hw0, hv0⟩
      have hsim := evalW_simB_sound hcon M.verifier (pairWord x w0)
      have hnone : firstFreshInList (evalW A gen x) (queriesB A M.verifier (pairWord x w0)) = none :=
        (firstFreshInList_eq_none_iff _ _).mpr fun q hq =>
          hcov q ((mem_allTreeQueries_iff M A x q).mpr ⟨w0, hw0, hq⟩)
      simp only [gen] at hnone
      simp only [simExpectedB, hnone, hv0] at hsim
      exact ⟨w0, hw0, hsim⟩
  · intro hall L
    have h0 := hall emptyOracle L
    rwa [inPA_empty_iff_inP, inNPB_empty_iff_inNP] at h0

/-- **Positive Relativization of `P = PSPACE` (Book–Long–Selman 1984):**
Unrelativized `P = PSPACE` holds if and only if `P(A) = PSPACE_B(A)` holds for EVERY oracle `A`. -/
theorem bls84_positive_relativization_P_eq_PSPACE :
    (∀ L : Word → Bool, InP L ↔ InPSPACE L) ↔
      (∀ (A : Word → Bool) (L : Word → Bool), InPA A L ↔ InPSPACEB A L) := by
  constructor
  · intro hPPS A L
    refine ⟨inPA_subset_inPSPACEB, fun hL => ?_⟩
    obtain ⟨M, cB, dB, hacc, hpool⟩ := hL
    obtain ⟨pPref, hpF, hpSpec⟩ := (hPPS _).mpr (inNP_subset_inPSPACE (langPrefixFresh_inNP M true))
    obtain ⟨pExact, heF, heSpec⟩ := (hPPS _).mpr (inNP_subset_inPSPACE (langExactFresh_inNP M true))
    obtain ⟨pAcc, haF, haSpec⟩ := (hPPS _).mpr (langAltTableAccept_inPSPACE M)
    let gen := discoverTableProg pPref pExact cB dB M.maxQueryLenPoly.1 M.maxQueryLenPoly.2
    refine ⟨.comp pAcc (.pair .id gen), fun x => ?_⟩
    obtain ⟨hcon, hcov⟩ := bls84_query_pool_discovery M true hpF heF hpSpec heSpec (hpool x)
    simp only [evalB, evalW]
    rw [evalB_oracleFree_congr haF emptyOracle A, haSpec]
    simp only [langAltTableAccept, unpairWord_pairWord]
    rw [← hacc x]
    unfold NDetOracleMachine.acceptsAlt
    exact evalAltBits_congr true (M.wBound x.length) [] fun w0 hw0 => by
      simp only [List.nil_append]
      have hsim := evalW_simB_sound hcon M.verifier (pairWord x w0)
      have hnone : firstFreshInList (evalW A gen x) (queriesB A M.verifier (pairWord x w0)) = none :=
        (firstFreshInList_eq_none_iff _ _).mpr fun q hq =>
          hcov q ((mem_allAltTreeQueries_iff M A x q).mpr ⟨w0, hw0, hq⟩)
      simp only [gen] at hnone
      simp only [simExpectedB, hnone] at hsim
      simp only [gen]
      rw [hsim]
      cases evalB A M.verifier (pairWord x w0) <;> rfl
  · intro hall L
    have h0 := hall emptyOracle L
    rwa [inPA_empty_iff_inP, inPSPACEB_empty_iff_inPSPACE] at h0

/-! ## Section 4: Verified-Discovery `NP_B(A)` Machines & Flagship Theorem 2 (`NP = co-NP`, `NP = PSPACE`) -/

/-- Encodes a finite list of verified `(query, witness)` discovery steps as a nested `pairWord`-list. -/
def encodeStepList : List (Word × Word) → Word
  | [] => []
  | (q, w) :: rest => pairWord (pairWord q w) (encodeStepList rest)

/-- Length bound for `encodeStepList` when all queries have length `≤ Mq` and witnesses `≤ Mw`. -/
theorem encodeStepList_length_le (Mq Mw : Nat) :
    ∀ steps : List (Word × Word), (∀ p ∈ steps, p.1.length ≤ Mq ∧ p.2.length ≤ Mw) →
      (encodeStepList steps).length ≤ steps.length * (4 * Mq + 2 * Mw + 3)
  | [], _ => by simp [encodeStepList]
  | (q, w) :: rest, h => by
    obtain ⟨hq, hw⟩ := h (q, w) (List.Mem.head _)
    dsimp only at hq hw
    have hr := encodeStepList_length_le Mq Mw rest fun p hp => h p (List.Mem.tail _ hp)
    simp only [encodeStepList, pairWord_length, List.length_cons]
    have hmul : (rest.length + 1) * (4 * Mq + 2 * Mw + 3) =
        rest.length * (4 * Mq + 2 * Mw + 3) + (4 * Mq + 2 * Mw + 3) := by ring
    omega

/-- Builds the verified-discovery loop body for `verifiedDiscoveryNPB`.
Crucially, BEFORE issuing `.query q`, it checks using oracle-free `simB M.verifier` that `q`
is the exact first fresh query of a valid branch `w` under the already-verified table `tab`,
guaranteeing that EVERY oracle query on EVERY nondeterministic branch belongs to the query pool
of `M^A(x)`. -/
def verifiedDiscoveryLoop (M : NDetOracleMachine) (exactLen : Bool) (cB dB : Nat) :
    PolyOracleWord :=
  let cQ := M.maxQueryLenPoly.1
  let dQ := M.maxQueryLenPoly.2
  let x := PolyOracleWord.fst .id
  let stepList := PolyOracleWord.fst (.snd .id)
  let eSteps := PolyOracleWord.polyPad cB dB x
  let eCap := PolyOracleWord.pair (.const [true])
    (.pair stepList (.polyPad (cB * (2 * cQ + 3)) (dB + dQ) x))
  let init := PolyOracleWord.pair (.const [true]) (.pair stepList (.const []))
  -- Loop step receives `arg = pairWord (pairWord x wAll) state`
  let xIn := PolyOracleWord.fst (.fst .id)
  let st := PolyOracleWord.snd .id
  let ok := PolyOracleWord.fst st
  let rem := PolyOracleWord.fst (.snd st)
  let tab := PolyOracleWord.snd (.snd st)
  let entry := PolyOracleWord.fst rem
  let rest := PolyOracleWord.snd rem
  let q := PolyOracleWord.fst entry
  let w := PolyOracleWord.snd entry
  let validStep : PolyOracleBool :=
    .and (witnessLenProg exactLen M xIn w)
      (.and (.leLen q (.polyPad cQ dQ xIn))
        (.eq (.comp (simB M.verifier) (.pair (.pair xIn w) tab)) (.cons true q)))
  let step : PolyOracleWord :=
    .ite (.or (.not (.headIsTrue ok)) (.eq rem (.const []))) st
      (.ite validStep
        (.pair (.const [true])
          (.pair rest (.pair (.ite (.query q) (.cons true q) (.cons false q)) tab)))
        (.pair (.const []) (.pair (.const []) tab)))
  .iter eSteps eCap init step

/-- **Master Verified-Discovery `NP_B(A)` Reduction (`verified_discovery_in_NPB`):**
Given a query-pool-bounded machine `M` (`|pool(x)| ≤ cB * (|x| + 1)^dB`), an oracle-free `NP`
machine `MComp` deciding `langComplement (langHasFresh M exactLen)`, and an oracle-free `NP`
machine `MTarg` deciding a table property agreeing with `L x` on every complete consistent table,
constructs an `NP_B(A)` machine deciding `L` whose tree-wide query pool is a SUBSET of `M`'s
query pool. -/
theorem verified_discovery_in_NPB (M : NDetOracleMachine) (exactLen : Bool)
    {cB dB : Nat} {A L : Word → Bool}
    (hpool : ∀ x, (if exactLen then AllAltTreeQueries M A x else AllTreeQueries M A x).card ≤
      cB * (x.length + 1) ^ dB)
    {MComp MTarg : NDetOracleMachine}
    (hCompF : IsOracleFreeB MComp.verifier) (hTargF : IsOracleFreeB MTarg.verifier)
    (hCompSpec : ∀ x tab, MComp.accepts emptyOracle (pairWord x tab) =
      !langHasFresh M exactLen (pairWord x tab))
    (hTargSpec : ∀ x tab, TableConsistent A tab →
      (∀ q ∈ (if exactLen then AllAltTreeQueries M A x else AllTreeQueries M A x), q ∈ tableDom tab) →
      MTarg.accepts emptyOracle (pairWord x tab) = L x) :
    InNPB A L := by
  set cQ := M.maxQueryLenPoly.1
  set dQ := M.maxQueryLenPoly.2
  let x := PolyOracleWord.fst .id
  let wAll := PolyOracleWord.snd .id
  let uComp := PolyOracleWord.fst (.snd wAll)
  let uTarg := PolyOracleWord.snd (.snd wAll)
  let loopRes := verifiedDiscoveryLoop M exactLen cB dB
  let okExpr := PolyOracleWord.fst loopRes
  let remExpr := PolyOracleWord.fst (.snd loopRes)
  let tabExpr := PolyOracleWord.snd (.snd loopRes)
  let xtExpr := PolyOracleWord.pair x tabExpr
  let ver : PolyOracleBool :=
    .and (.headIsTrue okExpr)
      (.and (.eq remExpr (.const []))
        (.and (.leLen uComp (.polyPad MComp.wCoeff MComp.wDeg xtExpr))
          (.and (.leLen uTarg (.polyPad MTarg.wCoeff MTarg.wDeg xtExpr))
            (.and (.comp MComp.verifier (.pair xtExpr uComp))
              (.comp MTarg.verifier (.pair xtExpr uTarg))))))
  -- Compute polynomial upper bound on witness length `|pairWord stepList (pairWord uComp uTarg)|`:
  let bTab : Nat × Nat := (cB * (2 * cQ + 3), dB + dQ)
  let bXT : Nat × Nat := (2 + bTab.1 + 1, max 1 bTab.2)
  let bComp : Nat × Nat := polyComp (MComp.wCoeff, MComp.wDeg) bXT
  let bTarg : Nat × Nat := polyComp (MTarg.wCoeff, MTarg.wDeg) bXT
  let bEntry : Nat × Nat := (4 * cQ + 2 * M.wCoeff + 3, max dQ M.wDeg)
  let bSteps : Nat × Nat := polyMul (cB, dB) bEntry
  let bWAll : Nat × Nat :=
    (2 * bSteps.1 + (2 * bComp.1 + bTarg.1 + 1) + 1, max bSteps.2 (max bComp.2 bTarg.2))
  let MOut : NDetOracleMachine := ⟨bWAll.1, bWAll.2, ver⟩
  -- Helper proving the loop invariant on EVERY input `x` and EVERY witness `wAll`:
  have hloop_inv : ∀ (x0 wAll0 : Word),
      let B := cB * (x0.length + 1) ^ dB
      let qMax := cQ * (x0.length + 1) ^ dQ
      let pool := if exactLen then AllAltTreeQueries M A x0 else AllTreeQueries M A x0
      let res := evalW A loopRes (pairWord x0 wAll0)
      let tabOut := ((unpairWord (((unpairWord res).map Prod.snd).getD [])).map Prod.snd).getD []
      TableConsistent A tabOut ∧
      ∀ q ∈ queriesW A loopRes (pairWord x0 wAll0), q ∈ pool := by
    intro x0 wAll0
    set B := cB * (x0.length + 1) ^ dB
    set qMax := cQ * (x0.length + 1) ^ dQ
    set pool := if exactLen then AllAltTreeQueries M A x0 else AllTreeQueries M A x0
    set sl0 := ((unpairWord wAll0).map Prod.fst).getD []
    set cap := (pairWord [true] (pairWord sl0
      (List.replicate (cB * (2 * cQ + 3) * (x0.length + 1) ^ (dB + dQ)) true))).length
    have hcap_tab : B * (2 * qMax + 3) ≤ cB * (2 * cQ + 3) * (x0.length + 1) ^ (dB + dQ) := by
      have h1 : 1 ≤ (x0.length + 1) ^ dQ := Nat.one_le_pow dQ (x0.length + 1) (Nat.succ_pos _)
      have h3 : 2 * qMax + 3 ≤ (2 * cQ + 3) * (x0.length + 1) ^ dQ := by
        have : (2 * cQ + 3) * (x0.length + 1) ^ dQ =
            2 * (cQ * (x0.length + 1) ^ dQ) + 3 * (x0.length + 1) ^ dQ := by ring
        omega
      have hmul := Nat.mul_le_mul_left B h3
      have hrhs : B * ((2 * cQ + 3) * (x0.length + 1) ^ dQ) =
          cB * (2 * cQ + 3) * (x0.length + 1) ^ (dB + dQ) := by
        simp only [B, Nat.pow_add]; ring
      omega
    have hmem_pool : ∀ w0 q0, witnessLenOk exactLen (M.wBound x0.length) w0 →
        q0 ∈ queriesB A M.verifier (pairWord x0 w0) → q0 ∈ pool := by
      intro w0 q0 hwok hq
      cases exactLen
      · simp only [pool, Bool.false_eq_true, ↓reduceIte, mem_allTreeQueries_iff]
        exact ⟨w0, hwok, hq⟩
      · simp only [pool, ↓reduceIte, mem_allAltTreeQueries_iff]
        exact ⟨w0, hwok, hq⟩
    let stepProg : PolyOracleWord :=
      let xIn := PolyOracleWord.fst (.fst .id)
      let st := PolyOracleWord.snd .id
      let ok := PolyOracleWord.fst st
      let rem := PolyOracleWord.fst (.snd st)
      let tab := PolyOracleWord.snd (.snd st)
      let entry := PolyOracleWord.fst rem
      let rest := PolyOracleWord.snd rem
      let q := PolyOracleWord.fst entry
      let w := PolyOracleWord.snd entry
      let validStep : PolyOracleBool :=
        .and (witnessLenProg exactLen M xIn w)
          (.and (.leLen q (.polyPad cQ dQ xIn))
            (.eq (.comp (simB M.verifier) (.pair (.pair xIn w) tab)) (.cons true q)))
      .ite (.or (.not (.headIsTrue ok)) (.eq rem (.const []))) st
        (.ite validStep
          (.pair (.const [true])
            (.pair rest (.pair (.ite (.query q) (.cons true q) (.cons false q)) tab)))
          (.pair (.const []) (.pair (.const []) tab)))
    have hiter_inv : ∀ r ≤ B,
        ∃ (okb : Bool) (rem tab : Word),
          iterLoop (fun s => evalW A stepProg (pairWord (pairWord x0 wAll0) s))
            cap (pairWord [true] (pairWord sl0 [])) r =
            pairWord (if okb then [true] else []) (pairWord rem tab) ∧
          rem.length ≤ sl0.length ∧
          tab.length ≤ r * (2 * qMax + 3) ∧
          TableConsistent A tab ∧
          ∀ q ∈ iterQueries (fun s => evalW A stepProg (pairWord (pairWord x0 wAll0) s))
            (fun s => queriesW A stepProg (pairWord (pairWord x0 wAll0) s))
            cap (pairWord [true] (pairWord sl0 [])) r, q ∈ pool := by
      intro r hr
      induction r with
      | zero =>
        refine ⟨true, sl0, [], ?_, Nat.le_refl _, by simp, tableConsistent_nil A,
          fun _ h => by simp [iterQueries] at h⟩
        simp only [iterLoop, ↓reduceIte]
        exact List.take_of_length_le (by simp [cap, pairWord_length])
      | succ r ih =>
        obtain ⟨okb, rem, tab, hst, hremlen, htablen, hcon, hqprev⟩ := ih (Nat.le_of_succ_le hr)
        set cur := pairWord (if okb then [true] else []) (pairWord rem tab)
        have hcur_len : cur.length ≤ cap := by
          have h1 : tab.length ≤ cB * (2 * cQ + 3) * (x0.length + 1) ^ (dB + dQ) :=
            Nat.le_trans htablen (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hr)) hcap_tab)
          cases okb
          · simp [cur, cap, pairWord_length]; omega
          · simp [cur, cap, pairWord_length]; omega
        rw [iterLoop, iterQueries, hst]
        by_cases hstop : okb = false ∨ rem = []
        · have hcond : evalB A (.or (.not (.headIsTrue (.fst (.snd .id))))
              (.eq (.fst (.snd (.snd .id))) (.const []))) (pairWord (pairWord x0 wAll0) cur) = true := by
            rcases hstop with rfl | rfl <;> simp [cur, evalB, evalW]
          have hstep_e : evalW A stepProg (pairWord (pairWord x0 wAll0) cur) = cur := by
            simp [stepProg, evalW, hcond]
          have hstep_q : queriesW A stepProg (pairWord (pairWord x0 wAll0) cur) = [] := by
            simp [stepProg, queriesW, queriesB, hcond]
          rw [hstep_e, List.take_of_length_le hcur_len, hstep_q, List.append_nil]
          exact ⟨okb, rem, tab, rfl, hremlen,
            Nat.le_trans htablen (Nat.mul_le_mul_right _ (Nat.le_succ r)), hcon, hqprev⟩
        · push Not at hstop
          rcases hstop with ⟨hokt, hremne⟩
          have hoktrue : okb = true := by cases okb <;> simp_all
          subst hoktrue
          have hcond : evalB A (.or (.not (.headIsTrue (.fst (.snd .id))))
              (.eq (.fst (.snd (.snd .id))) (.const []))) (pairWord (pairWord x0 wAll0) cur) = false := by
            simp [cur, evalB, evalW, hremne]
          set entry := ((unpairWord rem).map Prod.fst).getD []
          set rest := ((unpairWord rem).map Prod.snd).getD []
          set q0 := ((unpairWord entry).map Prod.fst).getD []
          set w0 := ((unpairWord entry).map Prod.snd).getD []
          let validStepB : PolyOracleBool :=
            .and (witnessLenProg exactLen M (.fst (.fst .id)) (.snd (.fst (.fst (.snd (.snd .id))))))
              (.and (.leLen (.fst (.fst (.fst (.snd (.snd .id))))) (.polyPad cQ dQ (.fst (.fst .id))))
                (.eq (.comp (simB M.verifier)
                    (.pair (.pair (.fst (.fst .id)) (.snd (.fst (.fst (.snd (.snd .id))))))
                      (.snd (.snd (.snd .id)))))
                  (.cons true (.fst (.fst (.fst (.snd (.snd .id))))))))
          have hvalid_free : IsOracleFreeB validStepB := by
            have hf := isOracleFreeW_simB M.verifier
            have hwl := isOracleFreeB_witnessLenProg exactLen M
              (eX := .fst (.fst .id)) (eW := .snd (.fst (.fst (.snd (.snd .id))))) trivial trivial
            exact ⟨hwl, ⟨⟨trivial, trivial⟩, ⟨⟨hf, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩
          have hvalid_q : queriesB A validStepB (pairWord (pairWord x0 wAll0) cur) = [] :=
            queriesB_eq_nil_of_oracleFree hvalid_free A _
          by_cases hv : evalB A validStepB (pairWord (pairWord x0 wAll0) cur) = true
          · have hv0 : evalB emptyOracle validStepB (pairWord (pairWord x0 wAll0) cur) = true := by
              rwa [evalB_oracleFree_congr hvalid_free emptyOracle A] at hv
            have hv_parts := hv0
            simp only [validStepB, evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some,
              Bool.and_eq_true, beq_iff_eq, List.length_replicate, decide_eq_true_eq] at hv_parts
            have hwl : witnessLenOk exactLen (M.wBound x0.length) w0 := by
              have := (evalB_witnessLenProg emptyOracle exactLen M (.fst (.fst .id))
                (.snd (.fst (.fst (.snd (.snd .id))))) (pairWord (pairWord x0 wAll0) cur)).mp hv_parts.1
              simpa [cur, entry, w0, evalW] using this
            have hqlen : q0.length ≤ qMax := by
              simpa [cur, entry, q0, qMax, evalW] using hv_parts.2.1
            have hsim : evalW emptyOracle (simB M.verifier) (pairWord (pairWord x0 w0) tab) = true :: q0 := by
              simpa [cur, entry, q0, w0, evalW] using hv_parts.2.2
            have hq0_pool : q0 ∈ pool := by
              rw [evalW_simB_sound hcon M.verifier (pairWord x0 w0)] at hsim
              simp only [simExpectedB] at hsim
              cases hfq : firstFreshInList tab (queriesB A M.verifier (pairWord x0 w0)) with
              | none => simp [hfq] at hsim
              | some q' =>
                rw [hfq] at hsim
                have hqq : q' = q0 := by simpa using hsim
                rw [← hqq]
                exact hmem_pool w0 q' hwl (firstFreshInList_eq_some_spec hfq).1
            have hrest_le : rest.length ≤ sl0.length := by
              simp only [rest]
              cases hup : unpairWord rem with
              | none => simp
              | some p =>
                have hlt := unpairWord_snd_lt hup
                simp only [Option.map_some, Option.getD_some]
                omega
            have htab'_len : (tableConsWord q0 (A q0) tab).length ≤ (r + 1) * (2 * qMax + 3) := by
              have hmul : (r + 1) * (2 * qMax + 3) = r * (2 * qMax + 3) + (2 * qMax + 3) := by ring
              simp only [tableConsWord, pairWord_length, List.length_cons]
              omega
            have hnext_len : (pairWord [true] (pairWord rest (tableConsWord q0 (A q0) tab))).length ≤ cap := by
              have h1 : (tableConsWord q0 (A q0) tab).length ≤
                  cB * (2 * cQ + 3) * (x0.length + 1) ^ (dB + dQ) :=
                Nat.le_trans htab'_len (Nat.le_trans (Nat.mul_le_mul_right _ hr) hcap_tab)
              simp [cap, pairWord_length]; omega
            have hstep_e : evalW A stepProg (pairWord (pairWord x0 wAll0) cur) =
                pairWord [true] (pairWord rest (tableConsWord q0 (A q0) tab)) := by
              unfold stepProg
              rw [evalW, hcond]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalW]
              change (if evalB A validStepB (pairWord (pairWord x0 wAll0) cur) = true then _ else _) = _
              rw [hv]
              simp only [↓reduceIte, evalW, evalB, cur, entry, rest, q0, tableConsWord,
                unpairWord_pairWord, Option.map_some, Option.getD_some]
              cases A q0 <;> rfl
            have hstep_q : queriesW A stepProg (pairWord (pairWord x0 wAll0) cur) = [q0] := by
              unfold stepProg
              rw [queriesW, hcond]
              have hcq : queriesB A (.or (.not (.headIsTrue (.fst (.snd .id))))
                  (.eq (.fst (.snd (.snd .id))) (.const []))) (pairWord (pairWord x0 wAll0) cur) = [] := by
                simp [queriesB, queriesW]
              rw [hcq, List.nil_append]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [queriesW]
              change queriesB A validStepB (pairWord (pairWord x0 wAll0) cur) ++
                (if evalB A validStepB (pairWord (pairWord x0 wAll0) cur) = true then _ else _) = _
              rw [hvalid_q, hv, List.nil_append]
              simp only [↓reduceIte, queriesW, queriesB, evalB, evalW, cur, entry, q0,
                unpairWord_pairWord, Option.map_some, Option.getD_some, List.nil_append, List.append_nil]
              cases A q0 <;> rfl
            rw [hstep_e, List.take_of_length_le hnext_len, hstep_q]
            refine ⟨true, rest, tableConsWord q0 (A q0) tab, rfl, hrest_le, htab'_len,
              tableConsistent_tableConsWord hcon q0, fun q hq => ?_⟩
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact hqprev q hq
            · exact hq0_pool
          · have hvF : evalB A validStepB (pairWord (pairWord x0 wAll0) cur) = false :=
              Bool.eq_false_iff.mpr hv
            have hstep_e : evalW A stepProg (pairWord (pairWord x0 wAll0) cur) =
                pairWord [] (pairWord [] tab) := by
              unfold stepProg
              rw [evalW, hcond]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalW]
              change (if evalB A validStepB (pairWord (pairWord x0 wAll0) cur) = true then _ else _) = _
              rw [hvF]
              simp [cur, evalW]
            have hstep_q : queriesW A stepProg (pairWord (pairWord x0 wAll0) cur) = [] := by
              unfold stepProg
              rw [queriesW, hcond]
              have hcq : queriesB A (.or (.not (.headIsTrue (.fst (.snd .id))))
                  (.eq (.fst (.snd (.snd .id))) (.const []))) (pairWord (pairWord x0 wAll0) cur) = [] := by
                simp [queriesB, queriesW]
              rw [hcq, List.nil_append]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [queriesW]
              change queriesB A validStepB (pairWord (pairWord x0 wAll0) cur) ++
                (if evalB A validStepB (pairWord (pairWord x0 wAll0) cur) = true then _ else _) = _
              rw [hvalid_q, hvF]
              simp [queriesW]
            have hfail_len : (pairWord [] (pairWord [] tab)).length ≤ cap := by
              have h1 : tab.length ≤ cB * (2 * cQ + 3) * (x0.length + 1) ^ (dB + dQ) :=
                Nat.le_trans htablen (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hr)) hcap_tab)
              simp [cap, pairWord_length]; omega
            rw [hstep_e, List.take_of_length_le hfail_len, hstep_q, List.append_nil]
            exact ⟨false, [], tab, rfl, Nat.zero_le _,
              Nat.le_trans htablen (Nat.mul_le_mul_right _ (Nat.le_succ r)), hcon, hqprev⟩
    obtain ⟨okb, rem, tab, hst, _, _, hcon, hqall⟩ := hiter_inv B (Nat.le_refl B)
    have hres_eq : evalW A loopRes (pairWord x0 wAll0) =
        pairWord (if okb then [true] else []) (pairWord rem tab) := by
      simpa [loopRes, verifiedDiscoveryLoop, evalW, stepProg, B, cap, sl0] using hst
    have hq_eq : queriesW A loopRes (pairWord x0 wAll0) =
        iterQueries (fun s => evalW A stepProg (pairWord (pairWord x0 wAll0) s))
          (fun s => queriesW A stepProg (pairWord (pairWord x0 wAll0) s))
          cap (pairWord [true] (pairWord sl0 [])) B := by
      unfold loopRes verifiedDiscoveryLoop
      rw [queriesW]
      have hpre : queriesW A (.polyPad cB dB (.fst .id)) (pairWord x0 wAll0) = [] ∧
          queriesW A (.pair (.const [true]) (.pair (.fst (.snd .id))
            (.polyPad (cB * (2 * cQ + 3)) (dB + dQ) (.fst .id)))) (pairWord x0 wAll0) = [] ∧
          queriesW A (.pair (.const [true]) (.pair (.fst (.snd .id)) (.const []))) (pairWord x0 wAll0) = [] := by
        simp [queriesW]
      rw [hpre.1, hpre.2.1, hpre.2.2]
      simp only [List.nil_append]
      have hevalS : (evalW A (.polyPad cB dB (.fst .id)) (pairWord x0 wAll0)).length = B := by
        simp [evalW, B]
      have hevalC : (evalW A (.pair (.const [true]) (.pair (.fst (.snd .id))
          (.polyPad (cB * (2 * cQ + 3)) (dB + dQ) (.fst .id)))) (pairWord x0 wAll0)).length = cap := by
        simp [evalW, cap, sl0]
      have hevalI : evalW A (.pair (.const [true]) (.pair (.fst (.snd .id)) (.const []))) (pairWord x0 wAll0) =
          pairWord [true] (pairWord sl0 []) := by
        simp [evalW, sl0]
      rw [hevalS, hevalC, hevalI]
    refine ⟨by simpa [hres_eq] using hcon, fun q hq => by rw [hq_eq] at hq; exact hqall q hq⟩
  -- Assemble `InNPB A L` witness using `MOut`:
  refine ⟨MOut, cB, dB, ?_, ?_⟩
  · intro x0
    set pool := if exactLen then AllAltTreeQueries M A x0 else AllTreeQueries M A x0
    set B := cB * (x0.length + 1) ^ dB
    set qMax := cQ * (x0.length + 1) ^ dQ
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff]
    constructor
    · -- Soundness: accepted branch yields a complete consistent table accepted by `MTarg`
      rintro ⟨wAll0, _, hv⟩
      have hcon := (hloop_inv x0 wAll0).1
      set res := evalW A loopRes (pairWord x0 wAll0)
      set tabOut := ((unpairWord (((unpairWord res).map Prod.snd).getD [])).map Prod.snd).getD []
      set uC := ((unpairWord (((unpairWord wAll0).map Prod.snd).getD [])).map Prod.fst).getD []
      set uT := ((unpairWord (((unpairWord wAll0).map Prod.snd).getD [])).map Prod.snd).getD []
      simp only [MOut, ver, okExpr, remExpr, tabExpr, xtExpr, x, wAll, uComp, uTarg, evalB, evalW,
        unpairWord_pairWord, Option.map_some, Option.getD_some, Bool.and_eq_true,
        beq_iff_eq, List.length_replicate, decide_eq_true_eq] at hv
      have huC_le : uC.length ≤ MComp.wBound (pairWord x0 tabOut).length := hv.2.2.1
      have huT_le : uT.length ≤ MTarg.wBound (pairWord x0 tabOut).length := hv.2.2.2.1
      have hCompAcc : MComp.accepts emptyOracle (pairWord x0 tabOut) = true := by
        rw [NDetOracleMachine.accepts_eq_true_iff]
        refine ⟨uC, huC_le, ?_⟩
        rw [← evalB_oracleFree_congr hCompF emptyOracle A]
        exact hv.2.2.2.2.1
      have hTargAcc : MTarg.accepts emptyOracle (pairWord x0 tabOut) = true := by
        rw [NDetOracleMachine.accepts_eq_true_iff]
        refine ⟨uT, huT_le, ?_⟩
        rw [← evalB_oracleFree_congr hTargF emptyOracle A]
        exact hv.2.2.2.2.2
      rw [hCompSpec x0 tabOut, Bool.not_eq_true'] at hCompAcc
      have hcov : ∀ q ∈ pool, q ∈ tableDom tabOut := by
        intro q hq
        have ⟨w0, hwok, hqw⟩ : ∃ w0, witnessLenOk exactLen (M.wBound x0.length) w0 ∧
            q ∈ queriesB A M.verifier (pairWord x0 w0) := by
          cases exactLen
          · simp only [pool, Bool.false_eq_true, ↓reduceIte, mem_allTreeQueries_iff] at hq; exact hq
          · simp only [pool, ↓reduceIte, mem_allAltTreeQueries_iff] at hq; exact hq
        cases hfq : firstFreshInList tabOut (queriesB A M.verifier (pairWord x0 w0)) with
        | none => exact (firstFreshInList_eq_none_iff tabOut _).mp hfq q hqw
        | some q' =>
          exfalso
          have hsim := evalW_simB_sound hcon M.verifier (pairWord x0 w0)
          simp only [simExpectedB, hfq] at hsim
          have hhf : langHasFresh M exactLen (pairWord x0 tabOut) = true :=
            (langHasFresh_spec M exactLen x0 tabOut).mpr ⟨w0, q', hwok, hsim⟩
          rw [hhf] at hCompAcc
          simp at hCompAcc
      rw [hTargSpec x0 tabOut hcon hcov] at hTargAcc
      exact hTargAcc
    · -- Completeness: inductively construct a verified step list of length `≤ B` covering `pool`
      intro hLx
      let stepProgB : PolyOracleWord :=
        let xIn := PolyOracleWord.fst (.fst .id)
        let st := PolyOracleWord.snd .id
        let ok := PolyOracleWord.fst st
        let rem := PolyOracleWord.fst (.snd st)
        let tab := PolyOracleWord.snd (.snd st)
        let entry := PolyOracleWord.fst rem
        let rest := PolyOracleWord.snd rem
        let q := PolyOracleWord.fst entry
        let w := PolyOracleWord.snd entry
        let validStep : PolyOracleBool :=
          .and (witnessLenProg exactLen M xIn w)
            (.and (.leLen q (.polyPad cQ dQ xIn))
              (.eq (.comp (simB M.verifier) (.pair (.pair xIn w) tab)) (.cons true q)))
        .ite (.or (.not (.headIsTrue ok)) (.eq rem (.const []))) st
          (.ite validStep
            (.pair (.const [true])
              (.pair rest (.pair (.ite (.query q) (.cons true q) (.cons false q)) tab)))
            (.pair (.const []) (.pair (.const []) tab)))
      have hbuild : ∀ (k : Nat) (tab0 : Word),
          TableConsistent A tab0 → tableDom tab0 ⊆ pool →
          pool.card - (tableDom tab0).card ≤ k →
          ∃ (steps : List (Word × Word)) (tabF : Word),
            steps.length ≤ k ∧
            (∀ p ∈ steps, p.1.length ≤ qMax ∧ p.2.length ≤ M.wBound x0.length) ∧
            TableConsistent A tabF ∧
            (∀ q ∈ pool, q ∈ tableDom tabF) ∧
            tabF.length ≤ tab0.length + steps.length * (2 * qMax + 3) ∧
            (∀ (sl0 : Word) (cap0 : Nat),
              (∀ (rem tab : Word), rem.length ≤ sl0.length → tab.length ≤ tab0.length + steps.length * (2 * qMax + 3) →
                (pairWord [true] (pairWord rem tab)).length ≤ cap0) →
              (encodeStepList steps).length ≤ sl0.length →
              ∀ r ≥ steps.length,
                ∀ wAll0, iterLoop (fun s => evalW A stepProgB (pairWord (pairWord x0 wAll0) s))
                  cap0 (pairWord [true] (pairWord (encodeStepList steps) tab0)) r =
                  pairWord [true] (pairWord [] tabF)) := by
        intro k
        induction k with
        | zero =>
          intro tab0 hcon hsub hdiff
          have hcard : pool.card ≤ (tableDom tab0).card := by omega
          have heq : tableDom tab0 = pool := Finset.eq_of_subset_of_card_le hsub hcard
          refine ⟨[], tab0, Nat.le_refl _, fun _ h => by simp at h, hcon,
            fun q hq => heq ▸ hq, by simp, fun sl0 cap0 hcap _ r _ wAll0 => ?_⟩
          have hlen0 : (pairWord [true] (pairWord [] tab0)).length ≤ cap0 :=
            hcap [] tab0 (Nat.zero_le _) (by simp)
          induction r with
          | zero => exact List.take_of_length_le hlen0
          | succ r ihr =>
            rw [iterLoop, ihr (Nat.zero_le r)]
            have hstay : evalW A stepProgB (pairWord (pairWord x0 wAll0) (pairWord [true] (pairWord [] tab0))) =
                pairWord [true] (pairWord [] tab0) := by
              simp [stepProgB, evalW, evalB]
            rw [hstay]
            exact List.take_of_length_le hlen0
        | succ k ih =>
          intro tab0 hcon hsub hdiff
          by_cases hcov : ∀ q ∈ pool, q ∈ tableDom tab0
          · refine ⟨[], tab0, Nat.zero_le _, fun _ h => by simp at h, hcon, hcov, by simp,
              fun sl0 cap0 hcap _ r _ wAll0 => ?_⟩
            have hlen0 : (pairWord [true] (pairWord [] tab0)).length ≤ cap0 :=
              hcap [] tab0 (Nat.zero_le _) (by simp)
            induction r with
            | zero => exact List.take_of_length_le hlen0
            | succ r ihr =>
              rw [iterLoop, ihr (Nat.zero_le r)]
              have hstay : evalW A stepProgB (pairWord (pairWord x0 wAll0) (pairWord [true] (pairWord [] tab0))) =
                  pairWord [true] (pairWord [] tab0) := by
                simp [stepProgB, evalW, evalB]
              rw [hstay]
              exact List.take_of_length_le hlen0
          · push Not at hcov
            obtain ⟨qAny, hqAnyPool, hqAnyNot⟩ := hcov
            -- Pick a witness branch `w1` witnessing `qAny` and take its FIRST fresh query `q1`
            have ⟨w1, hw1ok, hqw1⟩ : ∃ w1, witnessLenOk exactLen (M.wBound x0.length) w1 ∧
                qAny ∈ queriesB A M.verifier (pairWord x0 w1) := by
              cases exactLen
              · simp only [pool, Bool.false_eq_true, ↓reduceIte, mem_allTreeQueries_iff] at hqAnyPool
                exact hqAnyPool
              · simp only [pool, ↓reduceIte, mem_allAltTreeQueries_iff] at hqAnyPool
                exact hqAnyPool
            cases hfq : firstFreshInList tab0 (queriesB A M.verifier (pairWord x0 w1)) with
            | none =>
              exact absurd ((firstFreshInList_eq_none_iff tab0 _).mp hfq qAny hqw1) hqAnyNot
            | some q1 =>
              obtain ⟨hq1mem, hq1fresh⟩ := firstFreshInList_eq_some_spec hfq
              have hq1pool : q1 ∈ pool := by
                cases exactLen
                · exact (mem_allTreeQueries_iff M A x0 q1).mpr ⟨w1, hw1ok, hq1mem⟩
                · exact (mem_allAltTreeQueries_iff M A x0 q1).mpr ⟨w1, hw1ok, hq1mem⟩
              have hq1len : q1.length ≤ qMax := by
                have hq1all : q1 ∈ AllTreeQueries M A x0 := by
                  cases exactLen
                  · simpa [pool] using hq1pool
                  · exact allAltTreeQueries_subset_allTreeQueries M A x0 (by simpa [pool] using hq1pool)
                exact allTreeQueries_len_le M A x0 q1 hq1all
              have hw1le : w1.length ≤ M.wBound x0.length := by
                cases exactLen <;> simp [witnessLenOk] at hw1ok <;> omega
              set tab1 := tableConsWord q1 (A q1) tab0
              have hcon1 : TableConsistent A tab1 := tableConsistent_tableConsWord hcon q1
              have hsub1 : tableDom tab1 ⊆ pool := by
                rw [show tab1 = tableConsWord q1 (A q1) tab0 from rfl, tableDom_tableConsWord]
                exact Finset.insert_subset hq1pool hsub
              have hcard1 : (tableDom tab1).card = (tableDom tab0).card + 1 :=
                tableDom_tableConsWord_card hq1fresh
              have hdiff1 : pool.card - (tableDom tab1).card ≤ k := by omega
              obtain ⟨restSteps, tabF, hrestLen, hrestBounds, hconF, hcovF, htabFLen, hrunRest⟩ :=
                ih tab1 hcon1 hsub1 hdiff1
              refine ⟨(q1, w1) :: restSteps, tabF, Nat.succ_le_succ hrestLen, ?_, hconF, hcovF, ?_, ?_⟩
              · intro p hp
                rw [List.mem_cons] at hp
                rcases hp with rfl | hp
                · exact ⟨hq1len, hw1le⟩
                · exact hrestBounds p hp
              · have ht1 : tab1.length ≤ tab0.length + (2 * qMax + 3) := by
                  simp only [tab1, tableConsWord, pairWord_length, List.length_cons]; omega
                have hmul : (restSteps.length + 1) * (2 * qMax + 3) =
                    (2 * qMax + 3) + restSteps.length * (2 * qMax + 3) := by ring
                simp only [List.length_cons]
                omega
              · intro sl0 cap0 hcap hsl_le r hr wAll0
                cases r with
                | zero => simp at hr
                | succ r =>
                  have hr' : restSteps.length ≤ r := Nat.le_of_succ_le_succ hr
                  have hshift : ∀ (f : Word → Word) (c : Nat) (s0 : Word) (n : Nat),
                      iterLoop f c s0 (n + 1) = iterLoop f c ((f (s0.take c)).take c) n := by
                    intro f c s0 n
                    induction n with
                    | zero => simp [iterLoop]
                    | succ n ihn =>
                      calc iterLoop f c s0 (n + 2)
                          = (f (iterLoop f c s0 (n + 1))).take c := rfl
                        _ = (f (iterLoop f c ((f (s0.take c)).take c) n)).take c := by rw [ihn]
                        _ = iterLoop f c ((f (s0.take c)).take c) (n + 1) := rfl
                  rw [hshift]
                  have hlen0 : (pairWord [true]
                      (pairWord (encodeStepList ((q1, w1) :: restSteps)) tab0)).length ≤ cap0 :=
                    hcap _ tab0 hsl_le (by omega)
                  rw [List.take_of_length_le hlen0]
                  have hne_rem : encodeStepList ((q1, w1) :: restSteps) ≠ [] := by
                    intro h0
                    have := congrArg List.length h0
                    simp [encodeStepList, pairWord_length] at this
                  have hsim1 : evalW emptyOracle (simB M.verifier) (pairWord (pairWord x0 w1) tab0) = true :: q1 := by
                    rw [evalW_simB_sound hcon M.verifier (pairWord x0 w1)]
                    simp [simExpectedB, hfq]
                  have hsim1A : evalW A (simB M.verifier) (pairWord (pairWord x0 w1) tab0) = true :: q1 := by
                    rw [evalW_oracleFree_congr (isOracleFreeW_simB M.verifier) emptyOracle A]
                    exact hsim1
                  have hwlB : evalB A (witnessLenProg exactLen M (.fst (.fst .id))
                      (.snd (.fst (.fst (.snd (.snd .id))))))
                      (pairWord (pairWord x0 wAll0)
                        (pairWord [true] (pairWord (encodeStepList ((q1, w1) :: restSteps)) tab0))) = true := by
                    rw [evalB_witnessLenProg]
                    simpa [encodeStepList, evalW] using hw1ok
                  have hstep1 : evalW A stepProgB
                      (pairWord (pairWord x0 wAll0)
                        (pairWord [true] (pairWord (encodeStepList ((q1, w1) :: restSteps)) tab0))) =
                      pairWord [true] (pairWord (encodeStepList restSteps) tab1) := by
                    unfold stepProgB
                    rw [evalW]
                    have hc0 : evalB A (.or (.not (.headIsTrue (.fst (.snd .id))))
                        (.eq (.fst (.snd (.snd .id))) (.const [])))
                        (pairWord (pairWord x0 wAll0)
                          (pairWord [true] (pairWord (encodeStepList ((q1, w1) :: restSteps)) tab0))) = false := by
                      simp [evalB, evalW, hne_rem]
                    rw [hc0]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [evalW]
                    have hv0 : evalB A (.and (witnessLenProg exactLen M (.fst (.fst .id))
                        (.snd (.fst (.fst (.snd (.snd .id))))))
                        (.and (.leLen (.fst (.fst (.fst (.snd (.snd .id))))) (.polyPad cQ dQ (.fst (.fst .id))))
                          (.eq (.comp (simB M.verifier)
                              (.pair (.pair (.fst (.fst .id)) (.snd (.fst (.fst (.snd (.snd .id))))))
                                (.snd (.snd (.snd .id)))))
                            (.cons true (.fst (.fst (.fst (.snd (.snd .id)))))))))
                        (pairWord (pairWord x0 wAll0)
                          (pairWord [true] (pairWord (encodeStepList ((q1, w1) :: restSteps)) tab0))) = true := by
                      rw [evalB, hwlB, Bool.true_and]
                      have hq1_le' : q1.length ≤ cQ * (x0.length + 1) ^ dQ := hq1len
                      simp only [evalB, evalW, encodeStepList, unpairWord_pairWord, Option.map_some,
                        Option.getD_some, hsim1A, List.length_replicate, hq1_le', decide_true,
                        beq_self_eq_true, Bool.and_self]
                    rw [hv0]
                    simp only [↓reduceIte, evalW, evalB, encodeStepList, unpairWord_pairWord,
                      Option.map_some, Option.getD_some]
                    cases hAq : A q1 <;> simp [tab1, tableConsWord, hAq]
                  rw [hstep1]
                  have hrest_sl_le : (encodeStepList restSteps).length ≤ sl0.length := by
                    have hlt : (encodeStepList restSteps).length < (encodeStepList ((q1, w1) :: restSteps)).length := by
                      simp [encodeStepList, pairWord_length]; omega
                    omega
                  have ht1_le : tab1.length ≤ tab0.length + (2 * qMax + 3) := by
                    simp only [tab1, tableConsWord, pairWord_length, List.length_cons]; omega
                  have hlen1 : (pairWord [true] (pairWord (encodeStepList restSteps) tab1)).length ≤ cap0 := by
                    apply hcap _ tab1 hrest_sl_le
                    have hmul : (restSteps.length + 1) * (2 * qMax + 3) =
                        (2 * qMax + 3) + restSteps.length * (2 * qMax + 3) := by ring
                    simp only [List.length_cons]
                    omega
                  rw [List.take_of_length_le hlen1]
                  apply hrunRest sl0 cap0 (fun rem tab hr_le ht_le => hcap rem tab hr_le (by
                    have hmul : (restSteps.length + 1) * (2 * qMax + 3) =
                        (2 * qMax + 3) + restSteps.length * (2 * qMax + 3) := by ring
                    simp only [List.length_cons]; omega)) hrest_sl_le r hr' wAll0
      obtain ⟨steps, tabF, hstepsLen, hstepBounds, hconF, hcovF, htabFLen, hrunF⟩ :=
        hbuild B [] (tableConsistent_nil A) (by rw [tableDom_nil]; exact Finset.empty_subset _)
          (by simpa using hpool x0)
      -- Obtain `MComp` and `MTarg` witnesses for `(x0, tabF)`:
      have hnoFresh : langHasFresh M exactLen (pairWord x0 tabF) = false := by
        apply Bool.eq_false_iff.mpr
        intro htrue
        obtain ⟨w0, q0, hwok, hsim⟩ := (langHasFresh_spec M exactLen x0 tabF).mp htrue
        rw [evalW_simB_sound hconF M.verifier (pairWord x0 w0)] at hsim
        simp only [simExpectedB] at hsim
        cases hfq : firstFreshInList tabF (queriesB A M.verifier (pairWord x0 w0)) with
        | none => simp [hfq] at hsim
        | some q' =>
          obtain ⟨hmw, hnf⟩ := firstFreshInList_eq_some_spec hfq
          have hqpool : q' ∈ pool := by
            cases exactLen
            · exact (mem_allTreeQueries_iff M A x0 q').mpr ⟨w0, hwok, hmw⟩
            · exact (mem_allAltTreeQueries_iff M A x0 q').mpr ⟨w0, hwok, hmw⟩
          exact hnf (hcovF q' hqpool)
      have hCompTrue : MComp.accepts emptyOracle (pairWord x0 tabF) = true := by
        rw [hCompSpec, hnoFresh]; rfl
      have hTargTrue : MTarg.accepts emptyOracle (pairWord x0 tabF) = true := by
        rw [hTargSpec x0 tabF hconF hcovF, hLx]
      obtain ⟨uC, huC_le, huC_acc⟩ := (NDetOracleMachine.accepts_eq_true_iff MComp emptyOracle _).mp hCompTrue
      obtain ⟨uT, huT_le, huT_acc⟩ := (NDetOracleMachine.accepts_eq_true_iff MTarg emptyOracle _).mp hTargTrue
      let sl := encodeStepList steps
      let wAll0 := pairWord sl (pairWord uC uT)
      -- Verify polynomial length bound on `wAll0`:
      have htabF_bTab : tabF.length ≤ bTab.1 * (x0.length + 1) ^ bTab.2 := by
        have h1 : 1 ≤ (x0.length + 1) ^ dQ := Nat.one_le_pow dQ (x0.length + 1) (Nat.succ_pos _)
        have h3 : 2 * qMax + 3 ≤ (2 * cQ + 3) * (x0.length + 1) ^ dQ := by
          have : (2 * cQ + 3) * (x0.length + 1) ^ dQ =
              2 * (cQ * (x0.length + 1) ^ dQ) + 3 * (x0.length + 1) ^ dQ := by ring
          omega
        have hmul := Nat.mul_le_mul hstepsLen h3
        have hrhs : B * ((2 * cQ + 3) * (x0.length + 1) ^ dQ) = bTab.1 * (x0.length + 1) ^ bTab.2 := by
          simp only [B, bTab, Nat.pow_add]; ring
        simp at htabFLen
        omega
      have hxt_bXT : (pairWord x0 tabF).length ≤ bXT.1 * (x0.length + 1) ^ bXT.2 := by
        have hx1 : x0.length ≤ (x0.length + 1) ^ bXT.2 :=
          Nat.le_trans (Nat.le_succ _) (by
            simpa using Nat.pow_le_pow_right (Nat.succ_pos x0.length) (Nat.le_max_left 1 bTab.2))
        have ht1 : tabF.length ≤ bTab.1 * (x0.length + 1) ^ bXT.2 :=
          Nat.le_trans htabF_bTab (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
            (Nat.le_max_right 1 bTab.2)))
        have h1 : 1 ≤ (x0.length + 1) ^ bXT.2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hmul : bXT.1 * (x0.length + 1) ^ bXT.2 =
            2 * (x0.length + 1) ^ bXT.2 + bTab.1 * (x0.length + 1) ^ bXT.2 +
            (x0.length + 1) ^ bXT.2 := by simp only [bXT]; ring
        rw [pairWord_length]; omega
      have huC_bComp : uC.length ≤ bComp.1 * (x0.length + 1) ^ bComp.2 :=
        Nat.le_trans huC_le (Nat.le_trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hxt_bXT 1) _))
          (by
            have hbase : bXT.1 * (x0.length + 1) ^ bXT.2 + 1 ≤ (bXT.1 + 1) * (x0.length + 1) ^ bXT.2 := by
              have h1 : 1 ≤ (x0.length + 1) ^ bXT.2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
              have hmul : (bXT.1 + 1) * (x0.length + 1) ^ bXT.2 =
                  bXT.1 * (x0.length + 1) ^ bXT.2 + (x0.length + 1) ^ bXT.2 := by ring
              omega
            have hpow := Nat.pow_le_pow_left hbase MComp.wDeg
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm bXT.2 MComp.wDeg] at hpow
            simpa [bComp, polyComp, Nat.mul_assoc] using Nat.mul_le_mul_left MComp.wCoeff hpow))
      have huT_bTarg : uT.length ≤ bTarg.1 * (x0.length + 1) ^ bTarg.2 :=
        Nat.le_trans huT_le (Nat.le_trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hxt_bXT 1) _))
          (by
            have hbase : bXT.1 * (x0.length + 1) ^ bXT.2 + 1 ≤ (bXT.1 + 1) * (x0.length + 1) ^ bXT.2 := by
              have h1 : 1 ≤ (x0.length + 1) ^ bXT.2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
              have hmul : (bXT.1 + 1) * (x0.length + 1) ^ bXT.2 =
                  bXT.1 * (x0.length + 1) ^ bXT.2 + (x0.length + 1) ^ bXT.2 := by ring
              omega
            have hpow := Nat.pow_le_pow_left hbase MTarg.wDeg
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm bXT.2 MTarg.wDeg] at hpow
            simpa [bTarg, polyComp, Nat.mul_assoc] using Nat.mul_le_mul_left MTarg.wCoeff hpow))
      have hsl_bSteps : sl.length ≤ bSteps.1 * (x0.length + 1) ^ bSteps.2 := by
        have hlen : sl.length ≤ steps.length * (4 * qMax + 2 * M.wBound x0.length + 3) :=
          encodeStepList_length_le qMax (M.wBound x0.length) steps hstepBounds
        have h1 : 1 ≤ (x0.length + 1) ^ bEntry.2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hq1 : qMax ≤ cQ * (x0.length + 1) ^ bEntry.2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _))
        have hw1 : M.wBound x0.length ≤ M.wCoeff * (x0.length + 1) ^ bEntry.2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _))
        have hent : 4 * qMax + 2 * M.wBound x0.length + 3 ≤ bEntry.1 * (x0.length + 1) ^ bEntry.2 := by
          have : bEntry.1 * (x0.length + 1) ^ bEntry.2 =
              4 * (cQ * (x0.length + 1) ^ bEntry.2) + 2 * (M.wCoeff * (x0.length + 1) ^ bEntry.2) +
              3 * (x0.length + 1) ^ bEntry.2 := by simp only [bEntry]; ring
          omega
        have hmul := Nat.mul_le_mul hstepsLen hent
        have hrhs : B * (bEntry.1 * (x0.length + 1) ^ bEntry.2) =
            bSteps.1 * (x0.length + 1) ^ bSteps.2 := by
          simp only [B, bSteps, polyMul, Nat.pow_add]; ring
        exact Nat.le_trans hlen (Nat.le_trans hmul (Nat.le_of_eq hrhs))
      have hwAll_le : wAll0.length ≤ MOut.wBound x0.length := by
        have h1 : 1 ≤ (x0.length + 1) ^ bWAll.2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hs1 : sl.length ≤ bSteps.1 * (x0.length + 1) ^ bWAll.2 :=
          Nat.le_trans hsl_bSteps (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
            (Nat.le_max_left _ _)))
        have hc1 : uC.length ≤ bComp.1 * (x0.length + 1) ^ bWAll.2 :=
          Nat.le_trans huC_bComp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
        have ht1 : uT.length ≤ bTarg.1 * (x0.length + 1) ^ bWAll.2 :=
          Nat.le_trans huT_bTarg (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
        have hmul : bWAll.1 * (x0.length + 1) ^ bWAll.2 =
            2 * (bSteps.1 * (x0.length + 1) ^ bWAll.2) +
            (2 * (bComp.1 * (x0.length + 1) ^ bWAll.2) + bTarg.1 * (x0.length + 1) ^ bWAll.2 +
            (x0.length + 1) ^ bWAll.2) + (x0.length + 1) ^ bWAll.2 := by
          simp only [bWAll]; ring
        simp only [MOut, NDetOracleMachine.wBound, wAll0, pairWord_length]
        omega
      refine ⟨wAll0, hwAll_le, ?_⟩
      -- Evaluate `loopRes` on `pairWord x0 wAll0` using `hrunF`:
      have hcap0_ok : ∀ (rem tab : Word), rem.length ≤ sl.length →
          tab.length ≤ ([] : Word).length + steps.length * (2 * qMax + 3) →
          (pairWord [true] (pairWord rem tab)).length ≤
            (pairWord [true] (pairWord sl
              (List.replicate (cB * (2 * cQ + 3) * (x0.length + 1) ^ (dB + dQ)) true))).length := by
        intro rem tab hr_le ht_le
        have h1 : 1 ≤ (x0.length + 1) ^ dQ := Nat.one_le_pow dQ (x0.length + 1) (Nat.succ_pos _)
        have h3 : 2 * qMax + 3 ≤ (2 * cQ + 3) * (x0.length + 1) ^ dQ := by
          have : (2 * cQ + 3) * (x0.length + 1) ^ dQ =
              2 * (cQ * (x0.length + 1) ^ dQ) + 3 * (x0.length + 1) ^ dQ := by ring
          omega
        have hmul := Nat.mul_le_mul hstepsLen h3
        have hrhs : B * ((2 * cQ + 3) * (x0.length + 1) ^ dQ) =
            cB * (2 * cQ + 3) * (x0.length + 1) ^ (dB + dQ) := by
          simp only [B, Nat.pow_add]; ring
        simp [pairWord_length] at ht_le ⊢
        omega
      have hloop_eq : evalW A loopRes (pairWord x0 wAll0) = pairWord [true] (pairWord [] tabF) := by
        have h := hrunF sl _ hcap0_ok (Nat.le_refl _) B hstepsLen wAll0
        unfold loopRes verifiedDiscoveryLoop
        rw [evalW]
        have hS : (evalW A (.polyPad cB dB (.fst .id)) (pairWord x0 wAll0)).length = B := by
          simp [evalW, B]
        have hC : (evalW A (.pair (.const [true]) (.pair (.fst (.snd .id))
            (.polyPad (cB * (2 * cQ + 3)) (dB + dQ) (.fst .id)))) (pairWord x0 wAll0)).length =
            (pairWord [true] (pairWord sl
              (List.replicate (cB * (2 * cQ + 3) * (x0.length + 1) ^ (dB + dQ)) true))).length := by
          simp [evalW, wAll0]
        have hI : evalW A (.pair (.const [true]) (.pair (.fst (.snd .id)) (.const []))) (pairWord x0 wAll0) =
            pairWord [true] (pairWord sl []) := by
          simp [evalW, wAll0]
        rw [hS, hC, hI]
        exact h
      simp only [MOut, ver, okExpr, remExpr, tabExpr, xtExpr, x, wAll, uComp, uTarg, evalB, evalW,
        hloop_eq, wAll0, unpairWord_pairWord, Option.map_some, Option.getD_some,
        Bool.and_eq_true, beq_iff_eq, List.length_replicate, decide_eq_true_eq]
      refine ⟨trivial, trivial, huC_le, huT_le, ?_, ?_⟩
      · rw [evalB_oracleFree_congr hCompF emptyOracle A]; exact huC_acc
      · rw [evalB_oracleFree_congr hTargF emptyOracle A]; exact huT_acc
  · -- Query-pool bound: `AllTreeQueries MOut A x0 ⊆ pool`, hence card `≤ cB * (|x0| + 1)^dB`!
    intro x0
    set pool := if exactLen then AllAltTreeQueries M A x0 else AllTreeQueries M A x0
    have hsub : AllTreeQueries MOut A x0 ⊆ pool := by
      intro q hq
      obtain ⟨wAll0, _, hqw⟩ := (mem_allTreeQueries_iff MOut A x0 q).mp hq
      have hqC := queriesB_eq_nil_of_oracleFree hCompF A
      have hqT := queriesB_eq_nil_of_oracleFree hTargF A
      simp only [MOut, ver, okExpr, remExpr, tabExpr, xtExpr, x, wAll, uComp, uTarg, queriesB, queriesW,
        hqC, hqT, List.mem_append, List.not_mem_nil, or_false, false_or] at hqw
      rcases hqw with hqw | hqw | hqw | hqw | hqw | hqw
      · exact (hloop_inv x0 wAll0).2 q hqw
      · exact (hloop_inv x0 wAll0).2 q hqw
      · exact (hloop_inv x0 wAll0).2 q hqw
      · exact (hloop_inv x0 wAll0).2 q hqw
      · exact (hloop_inv x0 wAll0).2 q hqw
      · exact (hloop_inv x0 wAll0).2 q hqw
    exact Nat.le_trans (Finset.card_le_card hsub) (hpool x0)

/-- **Flagship Theorem 2a (Book–Long–Selman 1984 — Positive Relativization of `NP = co-NP`):**
Unrelativized `NP = co-NP` holds if and only if `NP_B(A) = co-NP_B(A)` holds for EVERY oracle `A`. -/
theorem bls84_positive_relativization_NP_eq_coNP :
    (∀ L : Word → Bool, InNP L ↔ InCoNP L) ↔
      (∀ (A : Word → Bool) (L : Word → Bool), InNPB A L ↔ InCoNPB A L) := by
  constructor
  · intro hNPco A
    have hdir : ∀ L, InNPB A L → InCoNPB A L := by
      intro L hL
      obtain ⟨M, cB, dB, hacc, hpool⟩ := hL
      obtain ⟨MComp, hCompF, hCompSpec⟩ :=
        (hNPco (langHasFresh M false)).mp (langHasFresh_inNP M false)
      obtain ⟨MTarg, hTargF, hTargSpec⟩ :=
        (hNPco (langTableAccept M)).mp (langTableAccept_inNP M)
      exact verified_discovery_in_NPB M false (cB := cB) (dB := dB) (A := A) (L := langComplement L)
        hpool hCompF hTargF
        (fun x tab => by simpa [langComplement] using hCompSpec (pairWord x tab))
        (fun x tab hcon hcov => by
          rw [hTargSpec (pairWord x tab)]
          simp only [langComplement, ← hacc x]
          congr 1
          apply Bool.eq_iff_iff.mpr
          rw [langTableAccept_spec, NDetOracleMachine.accepts_eq_true_iff]
          constructor
          · rintro ⟨w0, hw0, hsim0⟩
            have hsim := evalW_simB_sound hcon M.verifier (pairWord x w0)
            have hnone : firstFreshInList tab (queriesB A M.verifier (pairWord x w0)) = none :=
              (firstFreshInList_eq_none_iff tab _).mpr fun q hq =>
                hcov q ((mem_allTreeQueries_iff M A x q).mpr ⟨w0, hw0, hq⟩)
            simp only [simExpectedB, hnone] at hsim
            rw [hsim] at hsim0
            exact ⟨w0, hw0, by simpa using hsim0⟩
          · rintro ⟨w0, hw0, hv0⟩
            have hsim := evalW_simB_sound hcon M.verifier (pairWord x w0)
            have hnone : firstFreshInList tab (queriesB A M.verifier (pairWord x w0)) = none :=
              (firstFreshInList_eq_none_iff tab _).mpr fun q hq =>
                hcov q ((mem_allTreeQueries_iff M A x q).mpr ⟨w0, hw0, hq⟩)
            simp only [simExpectedB, hnone, hv0] at hsim
            exact ⟨w0, hw0, hsim⟩)
    intro L
    refine ⟨hdir L, fun hco => ?_⟩
    have h2 := hdir (langComplement L) hco
    simpa [InCoNPB, langComplement_involutive] using h2
  · intro hall L
    have h0 := hall emptyOracle L
    rwa [inNPB_empty_iff_inNP, inCoNPB_empty_iff_inCoNP] at h0

/-- Helper: `co-NP ⊆ PSPACE` (via complementation of alternating leaf predicate). -/
theorem inCoNP_subset_inPSPACE {L : Word → Bool} (h : InCoNP L) : InPSPACE L := by
  obtain ⟨M, hMf, hM⟩ := inNP_subset_inPSPACE h
  have hneg : ∀ (f : Word → Bool) (ex : Bool) (k : Nat) (pref : Word),
      evalAltBits (fun w => !f w) (!ex) k pref = !evalAltBits f ex k pref := by
    intro f ex k
    induction k generalizing ex with
    | zero => intro pref; rfl
    | succ k ih =>
      intro pref
      cases ex
      · simp only [Bool.not_false, evalAltBits, Bool.not_and]
        rw [← ih true, ← ih true]
        rfl
      · simp only [Bool.not_true, evalAltBits, Bool.not_or]
        rw [← ih false, ← ih false]
        rfl
  -- Prepend one dummy `∃` bit (shift depth by +1) and truncate to `M.wBound |x|` to flip `∀` to `∃`:
  let v' : PolyOracleBool :=
    .not (.comp M.verifier (.pair (.fst .id)
      (.takeLen (.polyPad M.wCoeff M.wDeg (.fst .id)) (.tail (.snd .id)))))
  let M' : NDetOracleMachine := ⟨M.wCoeff + 1, M.wDeg, v'⟩
  refine ⟨M', ⟨hMf, trivial, trivial, trivial⟩, fun x => ?_⟩
  have hw : M'.wBound x.length = (M.wBound x.length) + (x.length + 1) ^ M.wDeg := by
    simp [M', NDetOracleMachine.wBound, Nat.add_mul]
  have hpos : 1 ≤ (x.length + 1) ^ M.wDeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hsplit : M'.wBound x.length = (M.wBound x.length + 1) + ((x.length + 1) ^ M.wDeg - 1) := by
    omega
  unfold NDetOracleMachine.acceptsAlt
  rw [hsplit]
  have hpred : (fun u => evalB emptyOracle v' (pairWord x u)) =
      (fun u => !(evalB emptyOracle M.verifier (pairWord x ((u.take (M.wBound x.length + 1)).tail)))) := by
    funext u
    simp only [v', evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some,
      List.length_replicate, NDetOracleMachine.wBound]
    cases u with
    | nil => simp
    | cons b rs => simp [List.take_succ_cons]
  change evalAltBits (fun u => evalB emptyOracle v' (pairWord x u)) true _ [] = L x
  rw [hpred]
  rw [evalAltBits_take_collapse
    (fun u => !evalB emptyOracle M.verifier (pairWord x u.tail))
    (M.wBound x.length + 1) _ true (M.wBound x.length + 1) [] (by simp)]
  simp only [evalAltBits, List.nil_append]
  have hshift_b : ∀ (b : Bool),
      evalAltBits (fun u => !evalB emptyOracle M.verifier (pairWord x u.tail))
        false (M.wBound x.length) [b] =
      evalAltBits (fun u => !evalB emptyOracle M.verifier (pairWord x u))
        false (M.wBound x.length) [] := by
    intro b
    have h1 : ∀ (ex : Bool) (k : Nat) (pref : Word),
        evalAltBits (fun u => !evalB emptyOracle M.verifier (pairWord x u.tail)) ex k (b :: pref) =
        evalAltBits (fun u => !evalB emptyOracle M.verifier (pairWord x u)) ex k pref := by
      intro ex k
      induction k generalizing ex with
      | zero => intro pref; simp [evalAltBits]
      | succ k ihk =>
        intro pref
        cases ex
        · simp only [evalAltBits]
          rw [show (b :: pref) ++ [false] = b :: (pref ++ [false]) from rfl,
              show (b :: pref) ++ [true] = b :: (pref ++ [true]) from rfl,
              ihk true, ihk true]
        · simp only [evalAltBits]
          rw [show (b :: pref) ++ [false] = b :: (pref ++ [false]) from rfl,
              show (b :: pref) ++ [true] = b :: (pref ++ [true]) from rfl,
              ihk false, ihk false]
    exact h1 false (M.wBound x.length) []
  rw [hshift_b false, hshift_b true, Bool.or_self]
  have hflip := hneg (fun w => evalB emptyOracle M.verifier (pairWord x w)) true (M.wBound x.length) []
  simp only [Bool.not_true] at hflip
  rw [hflip]
  have hMx : evalAltBits (fun w => evalB emptyOracle M.verifier (pairWord x w)) true (M.wBound x.length) [] =
      langComplement L x := hM x
  rw [hMx]
  simp [langComplement]

/-- **Flagship Theorem 2b (Book–Long–Selman 1984 — Positive Relativization of `NP = PSPACE`):**
Unrelativized `NP = PSPACE` holds if and only if `NP_B(A) = PSPACE_B(A)` holds for EVERY oracle `A`. -/
theorem bls84_positive_relativization_NP_eq_PSPACE :
    (∀ L : Word → Bool, InNP L ↔ InPSPACE L) ↔
      (∀ (A : Word → Bool) (L : Word → Bool), InNPB A L ↔ InPSPACEB A L) := by
  constructor
  · intro hNPPS A L
    refine ⟨inNPB_subset_inPSPACEB, fun hL => ?_⟩
    obtain ⟨M, cB, dB, hacc, hpool⟩ := hL
    have hCompNP : InNP (langComplement (langHasFresh M true)) :=
      (hNPPS _).mpr (inCoNP_subset_inPSPACE (by
        simpa [InCoNP, langComplement_involutive] using langHasFresh_inNP M true))
    obtain ⟨MComp, hCompF, hCompSpec⟩ := hCompNP
    obtain ⟨MTarg, hTargF, hTargSpec⟩ := (hNPPS _).mpr (langAltTableAccept_inPSPACE M)
    exact verified_discovery_in_NPB M true (cB := cB) (dB := dB) (A := A) (L := L)
      hpool hCompF hTargF
      (fun x tab => by simpa [langComplement] using hCompSpec (pairWord x tab))
      (fun x tab hcon hcov => by
        rw [hTargSpec (pairWord x tab)]
        simp only [langAltTableAccept, unpairWord_pairWord, ← hacc x]
        unfold NDetOracleMachine.acceptsAlt
        exact evalAltBits_congr true (M.wBound x.length) [] fun w0 hw0 => by
          simp only [List.nil_append]
          have hsim := evalW_simB_sound hcon M.verifier (pairWord x w0)
          have hnone : firstFreshInList tab (queriesB A M.verifier (pairWord x w0)) = none :=
            (firstFreshInList_eq_none_iff tab _).mpr fun q hq =>
              hcov q ((mem_allAltTreeQueries_iff M A x q).mpr ⟨w0, hw0, hq⟩)
          simp only [simExpectedB, hnone] at hsim
          rw [hsim]
          cases evalB A M.verifier (pairWord x w0) <;> rfl)
  · intro hall L
    have h0 := hall emptyOracle L
    rwa [inNPB_empty_iff_inNP, inPSPACEB_empty_iff_inPSPACE] at h0

end PNP.BLS84
