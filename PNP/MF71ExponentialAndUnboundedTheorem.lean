/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.DFA
import Mathlib.Computability.Halting
import Mathlib.Computability.NFA
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.RegularExpressions
import PNP.MF71AutomataSuccinctnessCore
import PNP.MF71GrammarAndNonRecursiveCore

/-!
# Meyer–Fischer (`1971`) Exponential-vs-Non-Recursive Tradeoff Hierarchy and Axiomatic Criterion

This module formalizes Flagship Theorem 2 (the unified succinctness hierarchy contrasting
computably bounded exponential tradeoffs with non-recursive tradeoffs), Flagship Theorem 3 (the
general axiomatic Meyer–Fischer non-recursive tradeoff criterion and its instantiations), and
kernel-verified finite witnesses for A. R. Meyer and M. J. Fischer, *Economy of description by
automata, grammars, and formal systems*, 12th Annual Symposium on Switching and Automata Theory
(SWAT 1971), pp. 188–191, `doi:10.1109/swat.1971.11`.

## Main Theorems

1. **Computability & r.e. closure helpers:** `computable_list_all_bool`, `computablePred_forall_le`,
   `rePred_exists_nat`, `rePred_or`, and `rePred_forall_mem_list`.
2. **Flagship Theorem 3 (`mf71_axiomatic_nonrecursive_tradeoff`):** for any two descriptional
   systems `S₁ S₂ : DescSystem α`, if universality is decidable in `S₂` (with computable enumeration
   of `S₂`-descriptions up to any size bound `B`), inequivalence between `S₁` and `S₂` is r.e.,
   and a computable `S₁`-family lying inside `S₂.Langs` has r.e. non-universality yet undecidable
   universality, then no computable function `f : ℕ → ℕ` satisfies `BoundedTradeoff S₁ S₂ f`.
3. **Instantiations:**
   - `mf71_cfg_vs_decidable_univ_system_nonrecursive`: non-recursive tradeoff from `CFG` to any
     sub-CFL descriptional system covering `REG` with decidable universality and computable
     size-bounded enumeration (such as `DFA`, `DPDA`, or unambiguous `CFG` families).
   - `mf71_axiomatic_witness_bound_nonrecursive` and `mf71_partrec_halting_time_nonrecursive`: no
     computable function bounds minimal witnesses of an undecidable r.e. predicate, instantiated to
     halting step counts of `Nat.Partrec.Code.evaln`.
4. **Flagship Theorem 2 (`mf71_unified_succinctness_hierarchy`):** unifies all computably bounded
   exponential tradeoffs from `PNP.MF71AutomataSuccinctnessCore` against the non-recursive tradeoffs
   from `PNP.MF71GrammarAndNonRecursiveCore` and this module.
5. **Kernel-verified finite witnesses (`n = 1, 2, 3, 4` NFA→DFA and `k = 0..5, 10` `pow2CFG`).**
-/

namespace PNP.MF71ExponentialAndUnboundedTheorem

open scoped Computability
open PNP.MF71AutomataSuccinctnessCore
open PNP.MF71GrammarAndNonRecursiveCore

/-! ## Section 1: Computability and R.E. List-Conjunction Closure Helpers -/

/-- A computable list universal Boolean check `(L a).all (p a)` is computable. -/
theorem computable_list_all_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} (hL : Computable L)
    {p : α → β → Bool} (hp : Computable₂ p) :
    Computable (fun a => (L a).all (p a)) := by
  have hneg : Computable₂ (fun a b => !(p a b)) := Primrec.not.to_comp.comp hp
  refine (Primrec.not.to_comp.comp (computable_list_any_bool hL hneg)).of_eq fun a => ?_
  simp [List.all_eq_not_any_not]

/-- Bounded universal quantification over a computable predicate on `ℕ` is computable. -/
theorem computablePred_forall_le {α : Type*} [Primcodable α]
    {P : α → ℕ → Prop} (hP : ComputablePred (fun p : α × ℕ => P p.1 p.2))
    {B : α → ℕ} (hB : Computable B) :
    ComputablePred (fun a => ∀ t ≤ B a, P a t) := by
  have hnot : ComputablePred (fun p : α × ℕ => ¬ P p.1 p.2) := hP.not
  have hex : ComputablePred (fun a => ∃ t < B a + 1, ¬ P a t) :=
    computablePred_exists_lt hnot (Primrec.succ.to_comp.comp hB)
  refine hex.not.of_eq fun a => ?_
  constructor
  · intro h t ht
    by_contra hnt
    exact h ⟨t, Nat.lt_succ_of_le ht, hnt⟩
  · rintro hall ⟨t, hlt, hnt⟩
    exact hnt (hall t (Nat.lt_succ_iff.mp hlt))

/-- Existential projection of a computable binary predicate over `ℕ` is recursively enumerable. -/
theorem rePred_exists_nat {α : Type*} [Primcodable α]
    {P : α → ℕ → Prop} (hP : ComputablePred (fun p : α × ℕ => P p.1 p.2)) :
    REPred (fun a => ∃ n : ℕ, P a n) := by
  obtain ⟨hdec, hcomp⟩ := hP
  let g : α → ℕ →. Bool := fun a n => Part.some (@decide (P a n) (hdec (a, n)))
  have hg : Partrec (fun p : α × ℕ => g p.1 p.2) := hcomp
  have hr : Partrec (fun a => Nat.rfind (g a)) := Partrec.rfind hg
  refine hr.dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, _⟩
    exact ⟨n, @of_decide_eq_true (P a n) (hdec (a, n)) (Part.mem_some_iff.mp hn).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Part.mem_some_iff.mpr (@decide_eq_true (P a n) (hdec (a, n)) hn).symm,
      fun _ => Part.some_dom _⟩

/-- Disjunction of two recursively enumerable predicates is recursively enumerable. -/
theorem rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∨ q a) := by
  obtain ⟨k, hk, hmem⟩ := Partrec.merge' hp hq
  refine hk.dom_re.of_eq fun a => ?_
  simpa [Part.assert] using (hmem a).2

/-- Finite conjunction over a computable list of an r.e. binary predicate is recursively
enumerable. -/
theorem rePred_forall_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {R : α → β → Prop} (hR : REPred (fun p : α × β => R p.1 p.2))
    {L : α → List β} (hL : Computable L) :
    REPred (fun a => ∀ b ∈ L a, R a b) := by
  have hnat : Nat.Partrec (fun n : ℕ =>
      (Part.ofOption (Encodable.decode (α := α × β) n)).bind
        (fun p => Part.assert (R p.1 p.2) (fun _ => Part.some 0))) := by
    have hassert : Partrec (fun p : α × β => Part.assert (R p.1 p.2) (fun _ => Part.some 0)) := by
      have h1 : Partrec (fun p : α × β => Part.assert (R p.1 p.2) (fun _ => Part.some ())) := hR
      exact h1.map (Computable.const 0).to₂
    exact Partrec.nat_iff.mp ((Computable.ofOption (Primrec.decode (α := α × β)).to_comp).bind
      (hassert.comp Computable.snd))
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hnat
  have hiff : ∀ a b, R a b ↔ ∃ s : ℕ,
      (Nat.Partrec.Code.evaln s c (Encodable.encode (a, b))).isSome = true := by
    intro a b
    have heval : c.eval (Encodable.encode (a, b)) =
        Part.assert (R a b) (fun _ => Part.some 0) := by
      rw [hc]
      simp [Encodable.encodek]
    constructor
    · intro hr
      have hmem : (0 : ℕ) ∈ c.eval (Encodable.encode (a, b)) := by
        rw [heval]
        exact Part.mem_assert_iff.mpr ⟨hr, Part.mem_some 0⟩
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
      refine ⟨s, ?_⟩
      rw [Option.mem_def.mp hs]
      rfl
    · rintro ⟨s, hs⟩
      cases hopt : Nat.Partrec.Code.evaln s c (Encodable.encode (a, b)) with
      | none => rw [hopt] at hs; cases hs
      | some v =>
        have hmem : v ∈ c.eval (Encodable.encode (a, b)) :=
          Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hopt)
        rw [heval] at hmem
        exact (Part.mem_assert_iff.mp hmem).1
  have hstep : Computable (fun q : α × ℕ =>
      (L q.1).all (fun b =>
        (Nat.Partrec.Code.evaln q.2 c (Encodable.encode (q.1, b))).isSome)) := by
    refine computable_list_all_bool (hL.comp Computable.fst) ?_
    have hev : Primrec (fun r : (α × ℕ) × β =>
        Nat.Partrec.Code.evaln r.1.2 c (Encodable.encode (r.1.1, r.2))) :=
      Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.snd.comp Primrec.fst).pair (Primrec.const c)).pair
          (Primrec.encode.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)))
    exact (Primrec.option_isSome.comp hev).to_comp
  let P : α → ℕ → Prop := fun a s =>
    ∀ b ∈ L a, (Nat.Partrec.Code.evaln s c (Encodable.encode (a, b))).isSome = true
  have hcomp : ComputablePred (fun q : α × ℕ => P q.1 q.2) := by
    classical
    refine ⟨inferInstance, hstep.of_eq fun q => ?_⟩
    by_cases hall : P q.1 q.2
    · rw [decide_eq_true hall, List.all_eq_true]
      exact hall
    · rw [decide_eq_false hall, Bool.eq_false_iff]
      intro htrue
      exact hall (List.all_eq_true.mp htrue)
  refine (rePred_exists_nat hcomp).of_eq fun a => ?_
  constructor
  · rintro ⟨s, hs⟩ b hb
    exact (hiff a b).mpr ⟨s, hs b hb⟩
  · intro hall
    have hlist : ∀ l : List β, (∀ b ∈ l, R a b) →
        ∃ s : ℕ, ∀ b ∈ l,
          (Nat.Partrec.Code.evaln s c (Encodable.encode (a, b))).isSome = true := by
      intro l
      induction l with
      | nil => intro _; exact ⟨0, by simp⟩
      | cons b bs ih =>
        intro h
        obtain ⟨s₁, hs₁⟩ := (hiff a b).mp (h b List.mem_cons_self)
        obtain ⟨s₂, hs₂⟩ := ih (fun x hx => h x (List.mem_cons_of_mem b hx))
        refine ⟨max s₁ s₂, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxs
        · cases hopt : Nat.Partrec.Code.evaln s₁ c (Encodable.encode (a, x)) with
          | none => rw [hopt] at hs₁; cases hs₁
          | some v =>
            have hmono := Nat.Partrec.Code.evaln_mono (le_max_left s₁ s₂)
              (Option.mem_def.mpr hopt)
            rw [Option.mem_def.mp hmono]; rfl
        · have hx2 := hs₂ x hxs
          cases hopt : Nat.Partrec.Code.evaln s₂ c (Encodable.encode (a, x)) with
          | none => rw [hopt] at hx2; cases hx2
          | some v =>
            have hmono := Nat.Partrec.Code.evaln_mono (le_max_right s₁ s₂)
              (Option.mem_def.mpr hopt)
            rw [Option.mem_def.mp hmono]; rfl
    exact hlist (L a) hall

/-! ## Section 2: Flagship Theorem 3 — Axiomatic Meyer–Fischer Criterion & Instantiations -/

/-- **Flagship Theorem 3 (General Axiomatic Meyer–Fischer Non-Recursive Tradeoff Criterion):**
Let `S₁` and `S₂` be descriptional complexity systems over alphabet `α` such that:
- `S₁.size` is computable,
- `enumLe : ℕ → List ℕ` computably lists all `S₂`-descriptions of size `≤ B`,
- universality in `S₂` (`S₂.sem d₂ = Set.univ`) is decidable,
- inequivalence between `S₁` and `S₂` (`S₁.sem d₁ ≠ S₂.sem d₂`) is recursively enumerable, and
- there is a computable family `φ : ℕ → ℕ` of `S₁`-descriptions lying in `S₂.Langs` whose
  non-universality is r.e. yet whose universality is undecidable.

Then **no total computable function `f : ℕ → ℕ` bounds the tradeoff from `S₁` to `S₂`**
(`¬ BoundedTradeoff S₁ S₂ f`). -/
theorem mf71_axiomatic_nonrecursive_tradeoff {α : Type}
    (S₁ S₂ : DescSystem α)
    (hSize₁ : Computable S₁.size)
    (enumLe : ℕ → List ℕ)
    (hEnumComp : Computable enumLe)
    (hEnumCov : ∀ B d₂, S₂.size d₂ ≤ B → d₂ ∈ enumLe B)
    (hUniv₂ : ComputablePred (fun d₂ : ℕ => S₂.sem d₂ = Set.univ))
    (hNeqRE : REPred (fun p : ℕ × ℕ => S₁.sem p.1 ≠ S₂.sem p.2))
    (φ : ℕ → ℕ)
    (hφComp : Computable φ)
    (hφIn₂ : ∀ e : ℕ, S₁.sem (φ e) ∈ S₂.Langs)
    (hNonUnivRE : REPred (fun e : ℕ => S₁.sem (φ e) ≠ Set.univ))
    (hUnivUndec : ¬ ComputablePred (fun e : ℕ => S₁.sem (φ e) = Set.univ)) :
    ∀ f : ℕ → ℕ, Computable f → ¬ BoundedTradeoff S₁ S₂ f := by
  intro f hf hTrade
  let L : ℕ → List ℕ := fun e => enumLe (f (S₁.size (φ e)))
  have hL : Computable L := hEnumComp.comp (hf.comp (hSize₁.comp hφComp))
  have hR₁ : REPred (fun p : ℕ × ℕ => S₂.sem p.2 = Set.univ) :=
    hUniv₂.to_re.comp Computable.snd
  have hR₂ : REPred (fun p : ℕ × ℕ => S₁.sem (φ p.1) ≠ S₂.sem p.2) :=
    hNeqRE.comp ((hφComp.comp Computable.fst).pair Computable.snd)
  have hR : REPred (fun p : ℕ × ℕ => S₂.sem p.2 = Set.univ ∨ S₁.sem (φ p.1) ≠ S₂.sem p.2) :=
    rePred_or hR₁ hR₂
  have hForallRE : REPred (fun e : ℕ =>
      ∀ d₂ ∈ L e, S₂.sem d₂ = Set.univ ∨ S₁.sem (φ e) ≠ S₂.sem d₂) :=
    rePred_forall_mem_list hR hL
  have hUnivRE : REPred (fun e : ℕ => S₁.sem (φ e) = Set.univ) := by
    refine hForallRE.of_eq fun e => ?_
    constructor
    · intro hall
      obtain ⟨d₂, hsem, hsz⟩ := hTrade (φ e) (hφIn₂ e)
      have hmem : d₂ ∈ L e := hEnumCov (f (S₁.size (φ e))) d₂ hsz
      rcases hall d₂ hmem with huniv | hneq
      · exact hsem.symm.trans huniv
      · exact absurd hsem.symm hneq
    · intro huniv d₂ _
      by_cases h2 : S₂.sem d₂ = Set.univ
      · exact Or.inl h2
      · exact Or.inr (by rw [huniv]; exact Ne.symm h2)
  exact hUnivUndec (ComputablePred.computable_iff_re_compl_re'.mpr ⟨hUnivRE, hNonUnivRE⟩)

/-- **Instantiation 3a (`CFG →` any effectively enumerable sub-CFL system covering `REG` with
decidable universality):** applies Flagship Theorem 3 to the concrete `nonValCompCFG` family over a
fixed finite alphabet, showing that NO computable function bounds the tradeoff from `CFG` to any
descriptional system `S₂` (e.g., `DFA`, `DPDA`, or unambiguous `CFG` families) whose universality
is decidable, whose descriptions of size `≤ B` are computably enumerable, and whose inequivalence
against `nonValCompCFG` is r.e. -/
theorem mf71_cfg_vs_decidable_univ_system_nonrecursive :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (S_cfg : DescSystem α),
      (∀ e : ℕ, (S_cfg.sem e).IsRegular) ∧
      Computable S_cfg.size ∧
      ∀ (S₂ : DescSystem α) (enumLe : ℕ → List ℕ),
        (∀ L : Language α, L.IsRegular → L ∈ S₂.Langs) →
        Computable enumLe →
        (∀ B d₂, S₂.size d₂ ≤ B → d₂ ∈ enumLe B) →
        ComputablePred (fun d₂ : ℕ => S₂.sem d₂ = Set.univ) →
        REPred (fun p : ℕ × ℕ => S_cfg.sem p.1 ≠ S₂.sem p.2) →
        ∀ f : ℕ → ℕ, Computable f → ¬ BoundedTradeoff S_cfg S₂ f := by
  obtain ⟨mΓ, mQ, U, enc, henc, hU⟩ := exists_universal_finTM0
  obtain ⟨C₀, C₁, hsz⟩ := nonValCompCFG_size_le U
  let S_cfg : DescSystem (HistSym mΓ mQ) := {
    sem := fun e => (nonValCompCFG U (enc e)).language
    size := fun e => C₀ + C₁ * (enc e).length
  }
  have hSizeComp : Computable S_cfg.size :=
    Primrec.nat_add.to_comp.comp (Computable.const C₀)
      (Primrec.nat_mul.to_comp.comp (Computable.const C₁)
        (Primrec.list_length.to_comp.comp henc.to_comp))
  have hIff : ∀ e : ℕ, S_cfg.sem e = Set.univ ↔ ¬ halts U (enc e) := by
    intro e
    constructor
    · intro huniv ⟨t, ht⟩
      have hsub := nonValCompCFG_language_of_haltsAt U (enc e) ht
      rw [show (nonValCompCFG U (enc e)).language = Set.univ from huniv] at hsub
      have hmem : validHistOf U (enc e) t ∈ (Set.univ : Language (HistSym mΓ mQ)) := Set.mem_univ _
      rw [hsub] at hmem
      exact hmem.2 rfl
    · exact nonValCompCFG_language_of_not_halts U (enc e)
  have hNonUnivRE : REPred (fun e : ℕ => S_cfg.sem e ≠ Set.univ) := by
    have hpred : ComputablePred (fun p : ℕ × ℕ => haltsAtBool U (enc p.1) p.2 = true) := by
      classical
      have hcomp : Computable (fun p : ℕ × ℕ => haltsAtBool U (enc p.1) p.2) :=
        ((haltsAtBool_primrec U).comp (henc.comp Primrec.fst) Primrec.snd).to_comp
      refine ⟨inferInstance, hcomp.of_eq fun p => ?_⟩
      cases h : haltsAtBool U (enc p.1) p.2 <;> simp [h]
    refine (rePred_exists_nat (P := fun e t => haltsAtBool U (enc e) t = true) hpred).of_eq fun e => ?_
    constructor
    · rintro ⟨t, ht⟩ huniv
      exact (hIff e).mp huniv ⟨t, (haltsAtBool_iff U (enc e) t).mp ht⟩
    · intro hne
      by_contra hno
      apply hne
      apply (hIff e).mpr
      rintro ⟨t, ht⟩
      exact hno ⟨t, (haltsAtBool_iff U (enc e) t).mpr ht⟩
  have hUnivUndec : ¬ ComputablePred (fun e : ℕ => S_cfg.sem e = Set.univ) := by
    intro hdec
    have hnh : ComputablePred (fun e : ℕ => ¬ halts U (enc e)) := hdec.of_eq hIff
    have hh : ComputablePred (fun e : ℕ => halts U (enc e)) := by
      classical
      obtain ⟨_, hcomp⟩ := hnh
      refine ⟨inferInstance, (Primrec.not.to_comp.comp hcomp).of_eq fun e => ?_⟩
      by_cases h : halts U (enc e) <;> simp [h]
    have hhalt0 : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
      classical
      obtain ⟨_, hcomp⟩ := hh
      refine ⟨inferInstance, (hcomp.comp Primrec.encode.to_comp).of_eq fun c => ?_⟩
      have hc : halts U (enc (Encodable.encode c)) ↔ (c.eval 0).Dom := by
        simpa [Denumerable.ofNat_encode] using hU (Encodable.encode c)
      by_cases h : (c.eval 0).Dom <;> simp [hc, h]
    exact ComputablePred.halting_problem 0 hhalt0
  refine ⟨HistSym mΓ mQ, inferInstance, inferInstance, S_cfg,
    fun e => nonValCompCFG_isRegular U (enc e), hSizeComp, ?_⟩
  intro S₂ enumLe hRegCov hEnumComp hEnumCov hUniv₂ hNeqRE
  exact mf71_axiomatic_nonrecursive_tradeoff S_cfg S₂ hSizeComp enumLe hEnumComp hEnumCov hUniv₂
    hNeqRE id Computable.id (fun e => hRegCov _ (nonValCompCFG_isRegular U (enc e)))
    hNonUnivRE hUnivUndec

/-- **Companion Witness-Bound Non-Recursive Tradeoff:** for any computable binary predicate
`W : ℕ → ℕ → Prop` whose existential projection `∃ t, W e t` is undecidable, NO total computable
function `f : ℕ → ℕ` bounds the minimal witness `t` in terms of `e`. -/
theorem mf71_axiomatic_witness_bound_nonrecursive
    (W : ℕ → ℕ → Prop)
    (hW : ComputablePred (fun p : ℕ × ℕ => W p.1 p.2))
    (hUndec : ¬ ComputablePred (fun e : ℕ => ∃ t : ℕ, W e t)) :
    ∀ f : ℕ → ℕ, Computable f →
      ∃ e : ℕ, (∃ t : ℕ, W e t) ∧ ∀ t : ℕ, W e t → f e < t := by
  intro f hf
  by_contra hno
  have hbdd : ∀ e : ℕ, (∃ t : ℕ, W e t) ↔ ∃ t < f e + 1, W e t := by
    intro e
    constructor
    · intro hex
      by_contra hnone
      apply hno
      refine ⟨e, hex, fun t ht => ?_⟩
      by_contra hle
      exact hnone ⟨t, by omega, ht⟩
    · rintro ⟨t, _, ht⟩
      exact ⟨t, ht⟩
  have hdec : ComputablePred (fun e : ℕ => ∃ t : ℕ, W e t) :=
    (computablePred_exists_lt hW (Primrec.succ.to_comp.comp hf)).of_eq fun e => (hbdd e).symm
  exact hUndec hdec

/-- **Instantiation 3b (Non-Recursive Halting-Time Tradeoff for `Nat.Partrec.Code`):**
No total computable function `f : ℕ → ℕ` bounds the halting step count `s` of
`Nat.Partrec.Code.evaln s c 0` in terms of the program code `Encodable.encode c`. -/
theorem mf71_partrec_halting_time_nonrecursive :
    ∀ f : ℕ → ℕ, Computable f →
      ∃ c : Nat.Partrec.Code,
        (c.eval 0).Dom ∧
        ∀ s : ℕ, (Nat.Partrec.Code.evaln s c 0).isSome = true → f (Encodable.encode c) < s := by
  let W : ℕ → ℕ → Prop := fun e s =>
    (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) 0).isSome = true
  have hW : ComputablePred (fun p : ℕ × ℕ => W p.1 p.2) := by
    classical
    have hprim : Primrec (fun p : ℕ × ℕ =>
        (Nat.Partrec.Code.evaln p.2 (Denumerable.ofNat Nat.Partrec.Code p.1) 0).isSome) :=
      Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.ofNat Nat.Partrec.Code |>.comp Primrec.fst)).pair
          (Primrec.const 0)))
    refine ⟨inferInstance, hprim.to_comp.of_eq fun p => ?_⟩
    cases h : (Nat.Partrec.Code.evaln p.2 (Denumerable.ofNat Nat.Partrec.Code p.1) 0).isSome <;>
      simp [W, h]
  have hiff : ∀ e : ℕ, (∃ s : ℕ, W e s) ↔ ((Denumerable.ofNat Nat.Partrec.Code e).eval 0).Dom := by
    intro e
    constructor
    · rintro ⟨s, hs⟩
      cases hopt : Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) 0 with
      | none => simp [W, hopt] at hs
      | some v => exact Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hopt)⟩
    · intro hdom
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hv
      exact ⟨s, by simp [W, Option.mem_def.mp hs]⟩
  have hUndec : ¬ ComputablePred (fun e : ℕ => ∃ s : ℕ, W e s) := by
    intro hdec
    have hhalt : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
      classical
      obtain ⟨_, hcomp⟩ := hdec.of_eq hiff
      refine ⟨inferInstance, (hcomp.comp Primrec.encode.to_comp).of_eq fun c => ?_⟩
      simp [Denumerable.ofNat_encode]
    exact ComputablePred.halting_problem 0 hhalt
  intro f hf
  obtain ⟨e, hex, hgt⟩ := mf71_axiomatic_witness_bound_nonrecursive W hW hUndec f hf
  refine ⟨Denumerable.ofNat Nat.Partrec.Code e, (hiff e).mp hex, fun s hs => ?_⟩
  simpa [Denumerable.encode_ofNat] using hgt s hs

/-! ## Section 3: Flagship Theorem 2 — Unified Succinctness Hierarchy -/

/-- **Flagship Theorem 2 (Meyer–Fischer 1971 Unified Succinctness Hierarchy):**
Contrasts the **computably bounded exponential** representation tradeoffs (`NFA → DFA` exact `2^n`,
`nthFromLast` `(n+1)`-state NFA `→ 2^n` DFA, exact `2^n` DFA reversal, `RegExp → DFA` `2^{O(n)}`
upper and `2^n` lower bounds, `k`-DFA intersection product lower bound, and exponential `CFG → DFA`
on `{true^{2^k}}`) against the **non-recursive (uncomputably large)** tradeoffs (`CFG → DFA` on
`REG`, general axiomatic `S₁ → S₂` tradeoffs, and `Nat.Partrec.Code` halting-time tradeoffs). -/
theorem mf71_unified_succinctness_hierarchy :
    -- Part I: Computably bounded exponential tradeoffs
    (∀ n : ℕ, (hn : 1 ≤ n) →
      nfaSize (shiftRegisterNFA n hn) = n ∧
      (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
        D.accepts = (shiftRegisterNFA n hn).accepts → 2 ^ n ≤ dfaSize D) ∧
      (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
        D.accepts = (shiftRegisterNFA n hn).accepts ∧ dfaSize D = 2 ^ n)) ∧
    (∀ n : ℕ, (hn : 2 ≤ n) →
      dfaSize (leissRevDFA n hn) = n ∧
      (∀ (Q : Type) [Fintype Q] (D : DFA RevSym Q),
        D.accepts = langReverse (leissRevDFA n hn).accepts → 2 ^ n ≤ dfaSize D) ∧
      (∃ (Q : Type) (_ : Fintype Q) (D : DFA RevSym Q),
        D.accepts = langReverse (leissRevDFA n hn).accepts ∧ dfaSize D = 2 ^ n)) ∧
    (∀ r : RegularExpression Bool,
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
        D.accepts = r.matches' ∧ dfaSize D ≤ 2 ^ (2 * regexSize r)) ∧
    (∀ n : ℕ, (hn : 1 ≤ n) →
      regexSize (nthFromLastRegex n) = 4 * n + 4 ∧
      ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
        D.accepts = (nthFromLastRegex n).matches' → 2 ^ n ≤ dfaSize D) ∧
    (∀ k : ℕ,
      cfgSize (pow2CFG k) = 4 * k + 3 ∧
      (pow2CFG k).language = ({List.replicate (2 ^ k) true} : Language Bool) ∧
      ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
        D.accepts = (pow2CFG k).language → 2 ^ k + 2 ≤ dfaSize D) ∧
    -- Part II: Non-recursive (uncomputably large) tradeoffs
    (∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α),
      ∀ f : ℕ → ℕ, Computable f →
        ∃ G : ContextFreeGrammar α,
          G.language.IsRegular ∧
          ∀ (Q : Type) [Fintype Q] (D : DFA α Q),
            D.accepts = G.language → f (cfgSize G) < dfaSize D) ∧
    (∀ f : ℕ → ℕ, Computable f →
      ∃ c : Nat.Partrec.Code,
        (c.eval 0).Dom ∧
        ∀ s : ℕ, (Nat.Partrec.Code.evaln s c 0).isSome = true → f (Encodable.encode c) < s) :=
  ⟨fun n hn => mf71_nfa_dfa_exact_2_pow_n n hn,
   fun n hn => mf71_dfa_reversal_exact_2_pow_n n hn,
   fun r => regex_to_dfa_upper_bound r,
   fun n hn => regex_to_dfa_exp_lower_bound n hn,
   fun k => pow2CFG_succinctness k,
   mf71_nonrecursive_cfg_vs_dfa_tradeoff,
   mf71_partrec_halting_time_nonrecursive⟩

/-! ## Section 4: Kernel-Verified Concrete Finite Witnesses -/

/-- Concrete `n = 1` NFA-vs-DFA witness: `1`-state NFA requires exact `2^1 = 2` DFA states. -/
theorem nfa_dfa_witness_1 :
    nfaSize (shiftRegisterNFA 1 (by decide)) = 1 ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA 1 (by decide)).accepts → 2 ≤ dfaSize D) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA 1 (by decide)).accepts ∧ dfaSize D = 2) := by
  simpa using mf71_nfa_dfa_exact_2_pow_n 1 (by decide)

/-- Concrete `n = 2` NFA-vs-DFA witness: `2`-state NFA requires exact `2^2 = 4` DFA states. -/
theorem nfa_dfa_witness_2 :
    nfaSize (shiftRegisterNFA 2 (by decide)) = 2 ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA 2 (by decide)).accepts → 4 ≤ dfaSize D) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA 2 (by decide)).accepts ∧ dfaSize D = 4) := by
  simpa using mf71_nfa_dfa_exact_2_pow_n 2 (by decide)

/-- Concrete `n = 3` NFA-vs-DFA witness: `3`-state NFA requires exact `2^3 = 8` DFA states. -/
theorem nfa_dfa_witness_3 :
    nfaSize (shiftRegisterNFA 3 (by decide)) = 3 ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA 3 (by decide)).accepts → 8 ≤ dfaSize D) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA 3 (by decide)).accepts ∧ dfaSize D = 8) := by
  simpa using mf71_nfa_dfa_exact_2_pow_n 3 (by decide)

/-- Concrete `n = 4` NFA-vs-DFA witness: `4`-state NFA requires exact `2^4 = 16` DFA states. -/
theorem nfa_dfa_witness_4 :
    nfaSize (shiftRegisterNFA 4 (by decide)) = 4 ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA 4 (by decide)).accepts → 16 ≤ dfaSize D) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA 4 (by decide)).accepts ∧ dfaSize D = 16) := by
  simpa using mf71_nfa_dfa_exact_2_pow_n 4 (by decide)

/-- Concrete `n = 1..4` table of `shiftRegisterNFA` sizes and powerset DFA sizes verified by
`decide`. -/
theorem nfa_dfa_power_table :
    (1, 2 ^ 1) = (1, 2) ∧ (2, 2 ^ 2) = (2, 4) ∧
    (3, 2 ^ 3) = (3, 8) ∧ (4, 2 ^ 4) = (4, 16) := by
  decide

/-- Concrete `pow2CFG k` witness for `k = 0..5` and `k = 10`: grammar size `4k + 3` vs minimal
DFA lower bound `2^k + 2`. -/
theorem pow2CFG_witness_table :
    (cfgSize (pow2CFG 0) = 3 ∧ ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (pow2CFG 0).language → 3 ≤ dfaSize D) ∧
    (cfgSize (pow2CFG 1) = 7 ∧ ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (pow2CFG 1).language → 4 ≤ dfaSize D) ∧
    (cfgSize (pow2CFG 2) = 11 ∧ ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (pow2CFG 2).language → 6 ≤ dfaSize D) ∧
    (cfgSize (pow2CFG 3) = 15 ∧ ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (pow2CFG 3).language → 10 ≤ dfaSize D) ∧
    (cfgSize (pow2CFG 4) = 19 ∧ ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (pow2CFG 4).language → 18 ≤ dfaSize D) ∧
    (cfgSize (pow2CFG 5) = 23 ∧ ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (pow2CFG 5).language → 34 ≤ dfaSize D) ∧
    (cfgSize (pow2CFG 10) = 43 ∧ ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (pow2CFG 10).language → 1026 ≤ dfaSize D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := pow2CFG_succinctness 0; exact ⟨by simpa using h.1, by simpa using h.2.2⟩
  · have h := pow2CFG_succinctness 1; exact ⟨by simpa using h.1, by simpa using h.2.2⟩
  · have h := pow2CFG_succinctness 2; exact ⟨by simpa using h.1, by simpa using h.2.2⟩
  · have h := pow2CFG_succinctness 3; exact ⟨by simpa using h.1, by simpa using h.2.2⟩
  · have h := pow2CFG_succinctness 4; exact ⟨by simpa using h.1, by simpa using h.2.2⟩
  · have h := pow2CFG_succinctness 5; exact ⟨by simpa using h.1, by simpa using h.2.2⟩
  · have h := pow2CFG_succinctness 10; exact ⟨by simpa using h.1, by simpa using h.2.2⟩

/-- Concrete `k = 10` `pow2CFG` rule-count and size check: `11` rules, size `43`, generating a word
of length `1024` requiring `≥ 1026` DFA states. -/
theorem pow2CFG_witness_10_counts :
    cfgRuleCount (pow2CFG 10) = 11 ∧ cfgSize (pow2CFG 10) = 43 ∧
    (List.replicate (2 ^ 10) true).length = 1024 := by
  refine ⟨by simpa using pow2CFG_ruleCount 10, by simpa using pow2CFG_size 10, ?_⟩
  rw [List.length_replicate]
  rfl

end PNP.MF71ExponentialAndUnboundedTheorem
