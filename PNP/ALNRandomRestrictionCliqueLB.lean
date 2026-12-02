/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ALNRelativizedCliqueCNFCore
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Atserias–Lauria–Nordström Random-Restriction `DAGRes` Size Lower Bound

This module proves that every general (DAG-like) Resolution refutation of the relativized
pigeonhole / layered-clique formula `alnCNF k m h` has size at least `m ^ h / choose k h`
(`aln_dagRes_size_lower_bound`). For `h = k - 1` this is `m ^ (k - 1) / k`, i.e. `n^{Ω(k)}`,
even though the same formula has a refutation of width `O(k)`
(`ALNRelativizedCliqueCNFCore.alnCNF_narrow_refutation`).

## The argument

The proof is the restriction argument of Atserias, Lauria, and Nordström, adapted to the
block-structured formula and carried out by exact finite counting instead of probabilities.

**Restrictions.** A restriction `ω : Omega k m` chooses, for every slot `u`, a selected
pigeon `sel ω u` of block `u` and a bit vector `b u : Fin m → Bool`. It fixes `p u j` to
`j = sel ω u`, the chain variable `y u j` to `j ≤ sel ω u`, and every hole variable `q u j w` of
an unselected pigeon `j ≠ sel ω u` to `b u j`; the hole variables of the selected pigeons stay
alive. After the restriction, the formula is a pigeonhole formula for the `k` selected pigeons
and `h` holes.

**Pigeon-width invariant.** Call a clause `C` *bad* for `ω` if `ω` does not fix any literal of
`C` to true and `C` mentions alive hole variables of at least `h` selected pigeons
(`Bad`). If no clause of a refutation is bad for `ω`, then every clause `C` of the refutation is
satisfied by the assignment `β ω μ` obtained from `ω` by sending the selected pigeons to holes
along any partial injection `μ` defined on the selected pigeons mentioned by `C` (`Inv`). The
resolution step uses that a non-bad, unfixed clause mentions fewer than `h` selected pigeons,
so the injection restricted to them can be extended to the pivot's pigeon. The empty clause
would then be satisfied, which is absurd (`no_good_restriction`). So for every restriction some
clause of the refutation is bad (`exists_bad_clause`).

**Counting.** For a fixed clause `C`, a bad restriction must, for some set `U` of `h` slots,
select in every slot `u ∈ U` one of the pigeons of block `u` mentioned by `C` and set the bits
of all other mentioned pigeons of block `u` to the value that falsifies their witness literal.
Per slot this event has at most `2 ^ m` outcomes out of `m * 2 ^ m` (`card_slotEvent_le`),
because `r * 2 ^ (m - r + 1) ≤ 2 ^ m` for `r ≥ 1`. Hence at most `choose k h * |Ω| / m ^ h`
restrictions are bad for `C` (`card_bad_mul_pow_le`). A union bound over the `S` clauses of the
refutation, together with `exists_bad_clause`, gives `m ^ h ≤ choose k h * S`.

## Main results

* `exists_bad_clause` — every restriction makes some clause of every refutation bad (the
  restricted pigeon-width lower bound, the analogue of ALN's Lemma 3.3).
* `card_bad_mul_pow_le` — the counting lemma (the analogue of ALN's Lemma 3.2).
* `aln_dagRes_size_lower_bound` — `m ^ h ≤ choose k h * π.size` for every
  `π : DAGResProof (alnCNF k m h)`, with no side conditions.
* `aln_dagRes_size_lower_bound_pred` — the case `h = k - 1`: `m ^ (k - 1) ≤ k * π.size`.

## References

* Albert Atserias, Massimo Lauria, and Jakob Nordström, *Narrow proofs may be maximally long*,
  ACM Transactions on Computational Logic 17(3), Article 19, 2016, Section 3.3.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ALNRandomRestrictionCliqueLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ALNRelativizedCliqueCNFCore

/-! ## Section 1: Restrictions -/

/-- The finite space of restrictions: for each slot, a selected pigeon and a bit vector. -/
abbrev Omega (k m : Nat) : Type := Fin k → (Fin m × (Fin m → Bool))

/-- The pigeon selected by restriction `ω` in slot `u`. -/
def sel {k m : Nat} (ω : Omega k m) (u : Fin k) : Fin m := (ω u).1

/-- The value `ω` gives to the hole variables of the unselected pigeon `(u, j)`. -/
def bit {k m : Nat} (ω : Omega k m) (u : Fin k) (j : Fin m) : Bool := (ω u).2 j

/-- The value restriction `ω` assigns to a variable, or `none` if the variable stays alive
(exactly the hole variables of selected pigeons). -/
def restrictVal {k m h : Nat} (ω : Omega k m) (v : Fin (alnN k m h)) : Option Bool :=
  if (vDec v).2.2.val = 0 then some (decide ((vDec v).2.1 = sel ω (vDec v).1))
  else if (vDec v).2.2.val = 1 then some (decide ((vDec v).2.1 ≤ sel ω (vDec v).1))
  else if (vDec v).2.1 = sel ω (vDec v).1 then none
  else some (bit ω (vDec v).1 (vDec v).2.1)

/-- Restriction of selector variables. -/
@[simp] theorem restrictVal_pVar {k m h : Nat} (ω : Omega k m) (u : Fin k) (j : Fin m) :
    restrictVal (h := h) ω (pVar u j) = some (decide (j = sel ω u)) := by
  simp [restrictVal, tP]

/-- Restriction of chain variables. -/
@[simp] theorem restrictVal_yVar {k m h : Nat} (ω : Omega k m) (u : Fin k) (j : Fin m) :
    restrictVal (h := h) ω (yVar u j) = some (decide (j ≤ sel ω u)) := by
  simp [restrictVal, tY]

/-- Restriction of hole variables. -/
@[simp] theorem restrictVal_qVar {k m h : Nat} (ω : Omega k m) (u : Fin k) (j : Fin m)
    (w : Fin h) :
    restrictVal ω (qVar u j w) = if j = sel ω u then none else some (bit ω u j) := by
  simp [restrictVal, tQ]

/-- A variable is alive under `ω` iff it is a hole variable of a selected pigeon. -/
theorem restrictVal_eq_none_iff {k m h : Nat} (ω : Omega k m) (v : Fin (alnN k m h)) :
    restrictVal ω v = none ↔ 2 ≤ (vDec v).2.2.val ∧ (vDec v).2.1 = sel ω (vDec v).1 := by
  unfold restrictVal
  by_cases h0 : (vDec v).2.2.val = 0
  · simp [h0]
  · by_cases h1 : (vDec v).2.2.val = 1
    · simp [h1]
    · by_cases hs : (vDec v).2.1 = sel ω (vDec v).1
      · simp [h0, h1, hs]
        omega
      · simp [h0, h1, hs]

/-- `ω` fixes some literal of clause `c` to true. -/
def FixedTrue {k m h : Nat} (ω : Omega k m) (c : Clause (alnN k m h)) : Prop :=
  ∃ l ∈ c, restrictVal ω l.var = some l.sign

/-- Literal `l` mentions the alive hole variables of the selected pigeon of slot `u`. -/
def MentionsSel {k m h : Nat} (ω : Omega k m) (u : Fin k) (l : Lit (alnN k m h)) : Prop :=
  (vDec l.var).1 = u ∧ (vDec l.var).2.1 = sel ω u ∧ 2 ≤ (vDec l.var).2.2.val

instance {k m h : Nat} (ω : Omega k m) (u : Fin k) (l : Lit (alnN k m h)) :
    Decidable (MentionsSel ω u l) := by
  unfold MentionsSel
  infer_instance

/-- The set of slots whose selected pigeon is mentioned (through an alive hole variable) by
clause `c`; its cardinality is the *restricted pigeon-width* of `c`. -/
def chosenPig {k m h : Nat} (ω : Omega k m) (c : Clause (alnN k m h)) : Finset (Fin k) :=
  Finset.univ.filter fun u => ∃ l ∈ c, MentionsSel ω u l

/-- Membership in `chosenPig`. -/
theorem mem_chosenPig {k m h : Nat} {ω : Omega k m} {c : Clause (alnN k m h)} {u : Fin k} :
    u ∈ chosenPig ω c ↔ ∃ l ∈ c, MentionsSel ω u l := by
  simp [chosenPig]

/-- A clause is *bad* for `ω`: not fixed to true, and of restricted pigeon-width `≥ h`. -/
def Bad {k m h : Nat} (ω : Omega k m) (c : Clause (alnN k m h)) : Prop :=
  ¬ FixedTrue ω c ∧ h ≤ (chosenPig ω c).card

/-! ## Section 2: The pigeon-width invariant -/

/-- Partial injections from slots to holes. -/
def PInj {k h : Nat} (μ : Fin k → Option (Fin h)) : Prop :=
  ∀ u u' w, μ u = some w → μ u' = some w → u = u'

/-- The total assignment obtained from `ω` by sending each selected pigeon `sel ω u` to hole
`μ u` (alive variables of slots outside the domain of `μ` are set to false). -/
def beta {k m h : Nat} (ω : Omega k m) (μ : Fin k → Option (Fin h)) :
    Assignment (alnN k m h) := fun v =>
  match restrictVal ω v with
  | some b => b
  | none => decide ((μ (vDec v).1).map (fun w => w.val + 2) = some (vDec v).2.2.val)

/-- `beta` agrees with `ω` on fixed variables. -/
theorem beta_of_some {k m h : Nat} {ω : Omega k m} {μ : Fin k → Option (Fin h)}
    {v : Fin (alnN k m h)} {b : Bool} (hv : restrictVal ω v = some b) : beta ω μ v = b := by
  simp [beta, hv]

/-- Value of `beta` on the alive hole variables. -/
theorem beta_qVar_sel {k m h : Nat} (ω : Omega k m) (μ : Fin k → Option (Fin h)) (u : Fin k)
    (w : Fin h) : beta ω μ (qVar u (sel ω u) w) = decide (μ u = some w) := by
  have hn : restrictVal ω (qVar u (sel ω u) w) = none := by simp
  simp only [beta, hn, vDec_qVar, tQ]
  cases hμ : μ u with
  | none => simp
  | some w' =>
      simp only [Option.map_some, Option.some.injEq, decide_eq_decide]
      constructor
      · intro he
        exact Fin.ext (by omega)
      · intro he
        subst he
        rfl

/-- `beta` on selector variables. -/
@[simp] theorem beta_pVar {k m h : Nat} (ω : Omega k m) (μ : Fin k → Option (Fin h))
    (u : Fin k) (j : Fin m) : beta ω μ (pVar u j) = decide (j = sel ω u) :=
  beta_of_some (restrictVal_pVar ω u j)

/-- `beta` on chain variables. -/
@[simp] theorem beta_yVar {k m h : Nat} (ω : Omega k m) (μ : Fin k → Option (Fin h))
    (u : Fin k) (j : Fin m) : beta ω μ (yVar u j) = decide (j ≤ sel ω u) :=
  beta_of_some (restrictVal_yVar ω u j)

/-- A clause fixed to true by `ω` is satisfied by every `beta ω μ`. -/
theorem eval_of_fixedTrue {k m h : Nat} {ω : Omega k m} {c : Clause (alnN k m h)}
    (hft : FixedTrue ω c) (μ : Fin k → Option (Fin h)) : c.eval (beta ω μ) = true := by
  obtain ⟨l, hl, hv⟩ := hft
  exact (Clause.eval_eq_true_iff c _).mpr ⟨l, hl, by simp [Lit.eval, beta_of_some hv]⟩

/-- If `μ` and `μ'` agree on the selected pigeons mentioned by `c`, then `beta ω μ` and
`beta ω μ'` agree on every variable of `c`. -/
theorem beta_congr {k m h : Nat} {ω : Omega k m} {c : Clause (alnN k m h)}
    {μ μ' : Fin k → Option (Fin h)} (hag : ∀ u ∈ chosenPig ω c, μ u = μ' u)
    {l : Lit (alnN k m h)} (hl : l ∈ c) : beta ω μ l.var = beta ω μ' l.var := by
  cases hv : restrictVal ω l.var with
  | some b => rw [beta_of_some hv, beta_of_some hv]
  | none =>
      obtain ⟨h2, hs⟩ := (restrictVal_eq_none_iff ω l.var).mp hv
      have hu : (vDec l.var).1 ∈ chosenPig ω c := mem_chosenPig.mpr ⟨l, hl, rfl, hs, h2⟩
      simp only [beta, hv, hag _ hu]

/-- Transfer of satisfaction along `beta_congr`. -/
theorem eval_beta_congr {k m h : Nat} {ω : Omega k m} {c : Clause (alnN k m h)}
    {μ μ' : Fin k → Option (Fin h)} (hag : ∀ u ∈ chosenPig ω c, μ u = μ' u)
    (hev : c.eval (beta ω μ') = true) : c.eval (beta ω μ) = true := by
  obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff c _).mp hev
  refine (Clause.eval_eq_true_iff c _).mpr ⟨l, hl, ?_⟩
  simpa [Lit.eval, beta_congr hag hl] using hle

/-- `chosenPig` is monotone under literal inclusion. -/
theorem chosenPig_mono {k m h : Nat} {ω : Omega k m} {c₀ c : Clause (alnN k m h)}
    (hsub : ∀ l ∈ c₀, l ∈ c) : chosenPig ω c₀ ⊆ chosenPig ω c := by
  intro u hu
  obtain ⟨l, hl, hm⟩ := mem_chosenPig.mp hu
  exact mem_chosenPig.mpr ⟨l, hsub l hl, hm⟩

/-- The invariant: `c` is satisfied by `beta ω μ` for every partial injection `μ` defined on
all selected pigeons mentioned by `c`. -/
def Inv {k m h : Nat} (ω : Omega k m) (c : Clause (alnN k m h)) : Prop :=
  ∀ μ : Fin k → Option (Fin h), PInj μ → (∀ u ∈ chosenPig ω c, (μ u).isSome) →
    c.eval (beta ω μ) = true

/-- **Axiom case:** every initial clause satisfies the invariant (for `1 ≤ h`). -/
theorem inv_axiom {k m h : Nat} (hh : 1 ≤ h) (ω : Omega k m) {c : Clause (alnN k m h)}
    (hc : c ∈ alnCNF k m h) : Inv ω c := by
  intro μ hμ hdom
  rw [Clause.eval_eq_true_iff]
  rcases mem_alnCNF.mp hc with ⟨u, j, hj, rfl⟩ | ⟨u, j, rfl⟩ | ⟨u, j, rfl⟩ |
      ⟨u, j, u', j', w, huu, rfl⟩
  · refine ⟨posL (yVar u j), by simp [startClause], ?_⟩
    have : j ≤ sel ω u := by rw [Fin.le_def]; omega
    simp [posL, Lit.eval, this]
  · by_cases hy : j ≤ sel ω u
    · by_cases hjs : j = sel ω u
      · exact ⟨posL (pVar u j), by simp [chainClause], by simp [posL, Lit.eval, hjs]⟩
      · have hlt : j.val < (sel ω u).val := by
          have := Fin.le_def.mp hy
          have : j.val ≠ (sel ω u).val := fun he => hjs (Fin.ext he)
          omega
        have hj1 : j.val + 1 < m := Nat.lt_of_le_of_lt hlt (sel ω u).isLt
        refine ⟨posL (yVar u ⟨j.val + 1, hj1⟩), ?_, ?_⟩
        · simp [chainClause, chainNext, hj1]
        · have : (⟨j.val + 1, hj1⟩ : Fin m) ≤ sel ω u := by rw [Fin.le_def]; simp only; omega
          simp [posL, Lit.eval, this]
    · exact ⟨negL (yVar u j), by simp [chainClause], by simp [negL, Lit.eval, hy]⟩
  · by_cases hjs : j = sel ω u
    · subst hjs
      have hu : u ∈ chosenPig ω (holeClause (h := h) u (sel ω u)) := by
        refine mem_chosenPig.mpr ⟨posL (qVar u (sel ω u) ⟨0, hh⟩), ?_, ?_⟩
        · simp [holeClause]
        · simp [MentionsSel, posL, tQ]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hdom u hu)
      refine ⟨posL (qVar u (sel ω u) w), by simp [holeClause], ?_⟩
      simp [posL, Lit.eval, beta_qVar_sel, hw]
    · exact ⟨negL (pVar u j), by simp [holeClause], by simp [negL, Lit.eval, hjs]⟩
  · by_cases hjs : j = sel ω u
    · by_cases hjs' : j' = sel ω u'
      · subst hjs hjs'
        have hu : u ∈ chosenPig ω (collClause u (sel ω u) u' (sel ω u') w) :=
          mem_chosenPig.mpr ⟨negL (qVar u (sel ω u) w), by simp [collClause],
            by simp [MentionsSel, negL, tQ]⟩
        have hu' : u' ∈ chosenPig ω (collClause u (sel ω u) u' (sel ω u') w) :=
          mem_chosenPig.mpr ⟨negL (qVar u' (sel ω u') w), by simp [collClause],
            by simp [MentionsSel, negL, tQ]⟩
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hdom u hu)
        obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (hdom u' hu')
        by_cases haw : a = w
        · subst haw
          refine ⟨negL (qVar u' (sel ω u') a), by simp [collClause], ?_⟩
          have hne : ¬ μ u' = some a := fun he => huu (hμ u u' a ha he)
          simp [negL, Lit.eval, beta_qVar_sel, hne]
        · refine ⟨negL (qVar u (sel ω u) w), by simp [collClause], ?_⟩
          simp [negL, Lit.eval, beta_qVar_sel, ha, haw]
      · exact ⟨negL (pVar u' j'), by simp [collClause], by simp [negL, Lit.eval, hjs']⟩
    · exact ⟨negL (pVar u j), by simp [collClause], by simp [negL, Lit.eval, hjs]⟩

/-- If fewer than `h` selected pigeons are mentioned, some hole is unused by `μ` on them. -/
theorem exists_free_hole {k m h : Nat} {ω : Omega k m} {c : Clause (alnN k m h)}
    (μ : Fin k → Option (Fin h)) (hlt : (chosenPig ω c).card < h) :
    ∃ w : Fin h, ∀ u ∈ chosenPig ω c, μ u ≠ some w := by
  have hh : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  by_contra hno
  simp only [not_exists, not_forall, not_not] at hno
  let g : Fin k → Fin h := fun u => (μ u).getD ⟨0, hh⟩
  have hsub : (Finset.univ : Finset (Fin h)) ⊆ (chosenPig ω c).image g := by
    intro w _
    obtain ⟨u, hu, hμ⟩ := hno w
    exact Finset.mem_image.mpr ⟨u, hu, by simp [g, hμ]⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := chosenPig ω c) (f := g)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **Resolution/weakening/axiom step of the invariant.** -/
theorem inv_step {k m h : Nat} (hh : 1 ≤ h) (ω : Omega k m)
    {prev : List (Clause (alnN k m h))} (hprev : ∀ c ∈ prev, Inv ω c)
    {s : DAGResStep (alnN k m h)} (hv : s.isValid (alnCNF k m h) prev = true)
    (hgood : ¬ Bad ω s.clause) : Inv ω s.clause := by
  cases s with
  | axiomClause c => exact inv_axiom hh ω (of_decide_eq_true hv)
  | weaken idx c =>
      intro μ hμ hdom
      dsimp only [DAGResStep.isValid] at hv
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hv
        cases hv
      · rw [hget] at hv
        have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
          of_decide_eq_true (List.all_eq_true.mp hv lt hlt)
        have hc₀ := hprev c₀ (List.mem_of_getElem? hget) μ hμ
          (fun u hu => hdom u (chosenPig_mono hsub hu))
        obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c₀ _).mp hc₀
        exact (Clause.eval_eq_true_iff c _).mpr ⟨lt, hsub lt hlt, hev⟩
  | resolve v iL iR c =>
      intro μ hμ hdom
      dsimp only [DAGResStep.clause] at hgood hdom ⊢
      by_cases hft : FixedTrue ω c
      · exact eval_of_fixedTrue hft μ
      have hlt : (chosenPig ω c).card < h := by
        by_contra hge
        exact hgood ⟨hft, by omega⟩
      dsimp only [DAGResStep.isValid] at hv
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv
        cases hv
      rcases hR : prev[iR]? with _ | cR
      · rw [hL, hR] at hv
        cases hv
      rw [hL, hR] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hv
      obtain ⟨wf, hwf⟩ := exists_free_hole (ω := ω) μ hlt
      let P := chosenPig ω c
      let u0 := (vDec v).1
      let μ' : Fin k → Option (Fin h) := fun u =>
        if u ∈ P then μ u else if u = u0 then some wf else none
      have hagree : ∀ u ∈ P, μ u = μ' u := fun u hu => by simp [μ', hu]
      have hμ' : PInj μ' := by
        intro a a' w ha ha'
        by_cases haP : a ∈ P
        · by_cases ha'P : a' ∈ P
          · simp only [μ', haP, ha'P, ↓reduceIte] at ha ha'
            exact hμ a a' w ha ha'
          · simp only [μ', haP, ha'P, ↓reduceIte] at ha ha'
            by_cases ha'0 : a' = u0
            · simp only [ha'0, ↓reduceIte, Option.some.injEq] at ha'
              subst ha'
              exact absurd ha (hwf a haP)
            · simp [ha'0] at ha'
        · by_cases ha'P : a' ∈ P
          · simp only [μ', haP, ha'P, ↓reduceIte] at ha ha'
            by_cases ha0 : a = u0
            · simp only [ha0, ↓reduceIte, Option.some.injEq] at ha
              subst ha
              exact absurd ha' (hwf a' ha'P)
            · simp [ha0] at ha
          · simp only [μ', haP, ha'P, ↓reduceIte] at ha ha'
            by_cases ha0 : a = u0
            · by_cases ha'0 : a' = u0
              · rw [ha0, ha'0]
              · simp [ha'0] at ha'
            · simp [ha0] at ha
      have hdomPrem : ∀ (cP : Clause (alnN k m h)) (b : Bool),
          (∀ lt ∈ cP, lt = ⟨v, b⟩ ∨ lt ∈ c) → ∀ u ∈ chosenPig ω cP, (μ' u).isSome := by
        intro cP b hsubP u hu
        obtain ⟨lt, hlt, hmen⟩ := mem_chosenPig.mp hu
        by_cases huP : u ∈ P
        · simp only [μ', huP, ↓reduceIte]
          exact hdom u huP
        · rcases hsubP lt hlt with rfl | hinc
          · have hu0 : u = u0 := hmen.1.symm
            rw [hu0] at huP ⊢
            simp [μ', huP]
          · exact absurd (mem_chosenPig.mpr ⟨lt, hinc, hmen⟩) huP
      have hcL := hprev cL (List.mem_of_getElem? hL) μ' hμ'
        (hdomPrem cL true (fun lt hlt => by simpa using hsubL lt hlt))
      have hcR := hprev cR (List.mem_of_getElem? hR) μ' hμ'
        (hdomPrem cR false (fun lt hlt => by simpa using hsubR lt hlt))
      refine eval_beta_congr hagree ?_
      cases hav : beta ω μ' v with
      | false =>
          obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff cL _).mp hcL
          rcases hsubL lt hmem with heq | hinc
          · simp only [heq, Lit.eval, hav] at hev
            cases hev
          · exact (Clause.eval_eq_true_iff c _).mpr ⟨lt, hinc, hev⟩
      | true =>
          obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff cR _).mp hcR
          rcases hsubR lt hmem with heq | hinc
          · simp only [heq, Lit.eval, hav] at hev
            cases hev
          · exact (Clause.eval_eq_true_iff c _).mpr ⟨lt, hinc, hev⟩

/-- Inductive propagation of the invariant along a valid step list. -/
theorem inv_steps {k m h : Nat} (hh : 1 ≤ h) (ω : Omega k m) :
    ∀ (steps : List (DAGResStep (alnN k m h))) (prev : List (Clause (alnN k m h))),
      (∀ c ∈ prev, Inv ω c) → dagStepsValid (alnCNF k m h) prev steps = true →
      (∀ s ∈ steps, ¬ Bad ω s.clause) → ∀ s ∈ steps, Inv ω s.clause := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ s hs; cases hs
  | cons s ss ih =>
      intro prev hprev hv hgood s' hs'
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hs := inv_step hh ω hprev hv.1 (hgood s List.mem_cons_self)
      rcases List.mem_cons.mp hs' with rfl | hmem
      · exact hs
      · refine ih (prev ++ [s.clause]) (fun c hc => ?_) hv.2
          (fun x hx => hgood x (List.mem_cons_of_mem _ hx)) s' hmem
        rcases List.mem_append.mp hc with hc | hc
        · exact hprev c hc
        · obtain rfl := List.mem_singleton.mp hc
          exact hs

/-- **No good restriction (`no_good_restriction`):** for `1 ≤ h`, no restriction `ω` makes
all clauses of a refutation non-bad; otherwise the empty clause would satisfy the invariant. -/
theorem no_good_restriction {k m h : Nat} (hh : 1 ≤ h) (ω : Omega k m)
    (π : DAGResProof (alnCNF k m h)) (hgood : ∀ s ∈ π.steps, ¬ Bad ω s.clause) : False := by
  have hinv := inv_steps hh ω π.steps [] (fun _ hc => by cases hc) π.valid hgood
    (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
  rw [π.last_nil] at hinv
  have hev := hinv (fun _ => none) (fun _ _ _ h₁ _ => by cases h₁)
    (fun u hu => by simp [chosenPig] at hu)
  cases hev

/-- **Restricted pigeon-width lower bound (`exists_bad_clause`):** for `1 ≤ h`, every
restriction `ω` leaves some clause of every refutation unfixed with restricted pigeon-width
`≥ h` (the analogue of Lemma 3.3 of Atserias–Lauria–Nordström). -/
theorem exists_bad_clause {k m h : Nat} (hh : 1 ≤ h) (ω : Omega k m)
    (π : DAGResProof (alnCNF k m h)) : ∃ s ∈ π.steps, Bad ω s.clause := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  exact no_good_restriction hh ω π hno

/-! ## Section 3: Counting bad restrictions -/

instance {k m h : Nat} (ω : Omega k m) (c : Clause (alnN k m h)) : Decidable (FixedTrue ω c) := by
  unfold FixedTrue
  infer_instance

instance {k m h : Nat} (ω : Omega k m) (c : Clause (alnN k m h)) : Decidable (Bad ω c) := by
  unfold Bad
  infer_instance

/-- Literal `l` mentions a hole variable of pigeon `(u, j)`. -/
def MentionsPig {k m h : Nat} (u : Fin k) (j : Fin m) (l : Lit (alnN k m h)) : Prop :=
  (vDec l.var).1 = u ∧ (vDec l.var).2.1 = j ∧ 2 ≤ (vDec l.var).2.2.val

instance {k m h : Nat} (u : Fin k) (j : Fin m) (l : Lit (alnN k m h)) :
    Decidable (MentionsPig u j l) := by
  unfold MentionsPig
  infer_instance

/-- The pigeons of block `u` whose hole variables are mentioned by clause `c`. -/
def mentioned {k m h : Nat} (c : Clause (alnN k m h)) (u : Fin k) : Finset (Fin m) :=
  Finset.univ.filter fun j => ∃ l ∈ c, MentionsPig u j l

/-- The bit that makes the first literal of `c` mentioning pigeon `(u, j)` false once the
hole variables of `(u, j)` are fixed to it. -/
def wrongBit {k m h : Nat} (c : Clause (alnN k m h)) (u : Fin k) (j : Fin m) : Bool :=
  match c.find? (fun l => decide (MentionsPig u j l)) with
  | some l => !l.sign
  | none => false

/-- `wrongBit` is the negated sign of an actual literal of `c` mentioning `(u, j)`. -/
theorem wrongBit_spec {k m h : Nat} {c : Clause (alnN k m h)} {u : Fin k} {j : Fin m}
    (hj : j ∈ mentioned c u) : ∃ l ∈ c, MentionsPig u j l ∧ wrongBit c u j = !l.sign := by
  simp only [mentioned, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨l0, hl0, hm0⟩ := hj
  cases hf : c.find? (fun l => decide (MentionsPig u j l)) with
  | none =>
      exfalso
      have := List.find?_eq_none.mp hf l0 hl0
      simp [hm0] at this
  | some l =>
      have hp := List.find?_some hf
      refine ⟨l, List.mem_of_find?_eq_some hf, of_decide_eq_true hp, ?_⟩
      simp [wrongBit, hf]

/-- Restriction value of a literal mentioning an unselected pigeon. -/
theorem restrictVal_of_mentionsPig {k m h : Nat} {ω : Omega k m} {u : Fin k} {j : Fin m}
    {l : Lit (alnN k m h)} (hm : MentionsPig u j l) (hne : j ≠ sel ω u) :
    restrictVal ω l.var = some (bit ω u j) := by
  obtain ⟨h1, h2, h3⟩ := hm
  have h0 : ¬ (vDec l.var).2.2.val = 0 := by omega
  have h1' : ¬ (vDec l.var).2.2.val = 1 := by omega
  unfold restrictVal
  rw [h1, h2]
  simp [h0, h1', hne]

/-- The per-slot event: slot `u` selects a pigeon mentioned by `c`, and the bits of all other
mentioned pigeons of block `u` falsify their witness literals. -/
def slotEvent {k m h : Nat} (c : Clause (alnN k m h)) (u : Fin k) :
    Finset (Fin m × (Fin m → Bool)) :=
  Finset.univ.filter fun x =>
    x.1 ∈ mentioned c u ∧ ∀ j ∈ mentioned c u, j ≠ x.1 → x.2 j = wrongBit c u j

/-- The event that every slot of `U` realizes its per-slot event. -/
def setEvent {k m h : Nat} (c : Clause (alnN k m h)) (U : Finset (Fin k)) :
    Finset (Omega k m) :=
  Fintype.piFinset fun u => if u ∈ U then slotEvent c u else Finset.univ

/-- Every bad restriction realizes the event of some `h`-set of slots. -/
theorem bad_mem_setEvent {k m h : Nat} {ω : Omega k m} {c : Clause (alnN k m h)}
    (hbad : Bad ω c) :
    ∃ U ∈ Finset.powersetCard h (Finset.univ : Finset (Fin k)), ω ∈ setEvent c U := by
  obtain ⟨hnft, hcard⟩ := hbad
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUcard⟩, ?_⟩
  rw [setEvent, Fintype.mem_piFinset]
  intro u
  by_cases hu : u ∈ U
  · simp only [hu, ↓reduceIte, slotEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨l, hl, hmen⟩ := mem_chosenPig.mp (hUsub hu)
    refine ⟨?_, ?_⟩
    · simp only [mentioned, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨l, hl, hmen.1, hmen.2.1, hmen.2.2⟩
    · intro j hj hne
      obtain ⟨l', hl', hm', hw⟩ := wrongBit_spec hj
      rw [hw]
      have hrv := restrictVal_of_mentionsPig (ω := ω) hm' hne
      have hne' : bit ω u j ≠ l'.sign := fun he => hnft ⟨l', hl', by rw [hrv, he]⟩
      have : bit ω u j = !l'.sign := by
        cases hb : bit ω u j <;> cases hs : l'.sign <;> simp_all
      exact this
  · simp [hu]

/-- `r ≤ 2 ^ (r - 1)` for every natural number `r`. -/
theorem le_two_pow_pred (r : Nat) : r ≤ 2 ^ (r - 1) := by
  have key : ∀ r : Nat, r + 1 ≤ 2 ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.pow_succ]; omega
  rcases r with _ | r
  · simp
  · simpa using key r

/-- **Per-slot counting (`card_slotEvent_le`):** the per-slot event has at most `2 ^ m`
outcomes among the `m * 2 ^ m` outcomes of a slot. -/
theorem card_slotEvent_le {k m h : Nat} (c : Clause (alnN k m h)) (u : Fin k) :
    (slotEvent c u).card ≤ 2 ^ m := by
  set P := mentioned c u with hPdef
  let T : Fin m → Finset (Fin m → Bool) := fun s =>
    Fintype.piFinset fun j => if j ∈ P ∧ j ≠ s then {wrongBit c u j} else Finset.univ
  have hsub : slotEvent c u ⊆ P.biUnion (fun s => (T s).image (fun β => (s, β))) := by
    intro x hx
    simp only [slotEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.mem_biUnion.mpr ⟨x.1, hx.1, Finset.mem_image.mpr ⟨x.2, ?_, rfl⟩⟩
    rw [Fintype.mem_piFinset]
    intro j
    split
    · rename_i hj
      exact Finset.mem_singleton.mpr (hx.2 j hj.1 hj.2)
    · exact Finset.mem_univ _
  have hT : ∀ s ∈ P, (T s).card * 2 ^ (P.card - 1) = 2 ^ m := by
    intro s hs
    have hcardT : (T s).card = ∏ j : Fin m, (if j ∈ P ∧ j ≠ s then 1 else 2) := by
      simp only [T, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun j _ => ?_
      split <;> simp
    have hfilt : (Finset.univ.filter fun j : Fin m => j ∈ P ∧ j ≠ s) = P.erase s := by
      ext j
      simp [and_comm]
    have h2 : 2 ^ (P.card - 1) = ∏ j : Fin m, (if j ∈ P ∧ j ≠ s then 2 else 1) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hfilt,
        Finset.card_erase_of_mem hs]
    rw [hcardT, h2, ← Finset.prod_mul_distrib]
    have hpt : ∀ j : Fin m,
        (if j ∈ P ∧ j ≠ s then 1 else 2) * (if j ∈ P ∧ j ≠ s then 2 else 1) = 2 := by
      intro j
      split <;> rfl
    simp only [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (slotEvent c u).card ≤ ∑ s ∈ P, (T s).card :=
    (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => Finset.card_image_le))
  have h2 : (∑ s ∈ P, (T s).card) * 2 ^ (P.card - 1) = P.card * 2 ^ m := by
    rw [Finset.sum_mul, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul]
  have h3 := le_two_pow_pred P.card
  have hmul : (slotEvent c u).card * 2 ^ (P.card - 1) ≤ 2 ^ m * 2 ^ (P.card - 1) :=
    calc (slotEvent c u).card * 2 ^ (P.card - 1)
        ≤ (∑ s ∈ P, (T s).card) * 2 ^ (P.card - 1) := Nat.mul_le_mul_right _ h1
      _ = P.card * 2 ^ m := h2
      _ ≤ 2 ^ (P.card - 1) * 2 ^ m := Nat.mul_le_mul_right _ h3
      _ = 2 ^ m * 2 ^ (P.card - 1) := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)

/-- **Set-event counting:** `|E_U| * m ^ |U| ≤ |Ω|`. -/
theorem card_setEvent_mul_le {k m h : Nat} (c : Clause (alnN k m h)) (U : Finset (Fin k)) :
    (setEvent c U).card * m ^ U.card ≤ Fintype.card (Omega k m) := by
  rw [setEvent, Fintype.card_piFinset, Fintype.card_pi]
  have hpow : m ^ U.card = ∏ u : Fin k, (if u ∈ U then m else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun u _ => ?_
  by_cases hu : u ∈ U
  · simp only [hu, ↓reduceIte, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool]
    calc (slotEvent c u).card * m ≤ 2 ^ m * m := Nat.mul_le_mul_right m (card_slotEvent_le c u)
      _ = m * 2 ^ m := Nat.mul_comm _ _
  · simp [hu]

/-- The restrictions that make clause `c` bad. -/
def badSet {k m h : Nat} (c : Clause (alnN k m h)) : Finset (Omega k m) :=
  Finset.univ.filter fun ω => Bad ω c

/-- **Counting lemma (`card_bad_mul_pow_le`):** at most `choose k h * |Ω| / m ^ h`
restrictions make a fixed clause bad (the analogue of Lemma 3.2 of Atserias–Lauria–Nordström,
with exact finite counting). -/
theorem card_bad_mul_pow_le {k m h : Nat} (c : Clause (alnN k m h)) :
    (badSet c).card * m ^ h ≤ Nat.choose k h * Fintype.card (Omega k m) := by
  have hsub : badSet c ⊆ (Finset.powersetCard h Finset.univ).biUnion (setEvent c) := by
    intro ω hω
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨U, hU, hωU⟩ := bad_mem_setEvent hω
    exact Finset.mem_biUnion.mpr ⟨U, hU, hωU⟩
  calc (badSet c).card * m ^ h
      ≤ (∑ U ∈ Finset.powersetCard h Finset.univ, (setEvent c U).card) * m ^ h :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ U ∈ Finset.powersetCard h (Finset.univ : Finset (Fin k)),
          (setEvent c U).card * m ^ U.card := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [(Finset.mem_powersetCard.mp hU).2]
    _ ≤ ∑ _U ∈ Finset.powersetCard h (Finset.univ : Finset (Fin k)),
          Fintype.card (Omega k m) :=
        Finset.sum_le_sum fun U _ => card_setEvent_mul_le c U
    _ = Nat.choose k h * Fintype.card (Omega k m) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

/-! ## Section 4: The size lower bound -/

/-- **ALN `DAGRes` size lower bound (`aln_dagRes_size_lower_bound`):** every general
Resolution refutation `π` of `alnCNF k m h` satisfies `m ^ h ≤ choose k h * π.size`. -/
theorem aln_dagRes_size_lower_bound {k m h : Nat} (π : DAGResProof (alnCNF k m h)) :
    m ^ h ≤ Nat.choose k h * π.size := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simpa using π.one_le_size
  by_contra hlt
  simp only [not_le] at hlt
  have hmpos : 0 < m ^ h := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Nat.zero_pow hh] at hmpos
    · exact hm
  have hΩ : 0 < Fintype.card (Omega k m) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => (⟨0, hm⟩, fun _ => false)⟩
  let S := π.steps.toFinset
  let allBad : Finset (Omega k m) := S.biUnion fun s => badSet s.clause
  have hsum : allBad.card * m ^ h ≤ π.size * (Nat.choose k h * Fintype.card (Omega k m)) :=
    calc allBad.card * m ^ h ≤ (∑ s ∈ S, (badSet s.clause).card) * m ^ h :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ s ∈ S, (badSet s.clause).card * m ^ h := Finset.sum_mul _ _ _
      _ ≤ ∑ _s ∈ S, Nat.choose k h * Fintype.card (Omega k m) :=
          Finset.sum_le_sum fun s _ => card_bad_mul_pow_le s.clause
      _ = S.card * (Nat.choose k h * Fintype.card (Omega k m)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ π.size * (Nat.choose k h * Fintype.card (Omega k m)) :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le _)
  have hstrict : allBad.card * m ^ h < Fintype.card (Omega k m) * m ^ h := by
    calc allBad.card * m ^ h ≤ π.size * (Nat.choose k h * Fintype.card (Omega k m)) := hsum
      _ = (Nat.choose k h * π.size) * Fintype.card (Omega k m) := by ring
      _ < m ^ h * Fintype.card (Omega k m) := Nat.mul_lt_mul_of_pos_right hlt hΩ
      _ = Fintype.card (Omega k m) * m ^ h := Nat.mul_comm _ _
  have hcard : allBad.card < Fintype.card (Omega k m) := Nat.lt_of_mul_lt_mul_right hstrict
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ allBad := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have : (Finset.univ : Finset (Omega k m)) ⊆ allBad := fun ω _ => hall ω
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    omega
  refine no_good_restriction hh ω π fun s hs hbad => hω ?_
  exact Finset.mem_biUnion.mpr ⟨s, List.mem_toFinset.mpr hs,
    by simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hbad⟩

/-- **The case `h = k - 1` (`aln_dagRes_size_lower_bound_pred`):** for `1 ≤ k`, every
`π : DAGResProof (alnCNF k m (k - 1))` satisfies `m ^ (k - 1) ≤ k * π.size`. -/
theorem aln_dagRes_size_lower_bound_pred {k m : Nat} (hk : 1 ≤ k)
    (π : DAGResProof (alnCNF k m (k - 1))) : m ^ (k - 1) ≤ k * π.size := by
  have h := aln_dagRes_size_lower_bound π
  have hc : Nat.choose k (k - 1) = k := by
    rw [Nat.choose_symm (by omega : 1 ≤ k), Nat.choose_one_right]
  rwa [hc] at h

/-! ## Section 5: Width lower bound -/

/-- The restricted pigeon-width of a clause is at most its width. -/
theorem card_chosenPig_le_clauseWidth {k m h : Nat} (ω : Omega k m)
    (c : Clause (alnN k m h)) : (chosenPig ω c).card ≤ clauseWidth c := by
  have hsub : chosenPig ω c ⊆ (dedupLits c).toFinset.image (fun l => (vDec l.var).1) := by
    intro u hu
    obtain ⟨l, hl, hmen⟩ := mem_chosenPig.mp hu
    exact Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr (mem_dedupLits.mpr hl), hmen.1⟩
  calc (chosenPig ω c).card ≤ ((dedupLits c).toFinset.image (fun l => (vDec l.var).1)).card :=
        Finset.card_le_card hsub
    _ ≤ (dedupLits c).toFinset.card := Finset.card_image_le
    _ ≤ (dedupLits c).length := List.toFinset_card_le _
    _ = clauseWidth c := rfl

/-- **Width lower bound (`aln_dagRes_width_lower_bound`):** every refutation of
`alnCNF k m h` has width `≥ h` (when `1 ≤ m`, so that restrictions exist). -/
theorem aln_dagRes_width_lower_bound {k m h : Nat} (hm : 1 ≤ m)
    (π : DAGResProof (alnCNF k m h)) : h ≤ π.width := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact Nat.zero_le _
  let ω : Omega k m := fun _ => (⟨0, hm⟩, fun _ => false)
  obtain ⟨s, hs, -, hcard⟩ := exists_bad_clause hh ω π
  exact Nat.le_trans hcard (Nat.le_trans (card_chosenPig_le_clauseWidth ω s.clause)
    (clauseWidth_le_dagStepsWidth hs))

end PNP.ALNRandomRestrictionCliqueLB
