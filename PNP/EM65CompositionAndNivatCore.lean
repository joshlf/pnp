/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EM65FiniteTransducerCore

/-!
# Transducer Composition, Nivat's Bimorphism Theorem, and Sequential Decomposition

This module proves the central structural theorems for rational word relations from C. C. Elgot
and J. E. Mezei, *On Relations Defined by Generalized Finite Automata*, IBM Journal of Research
and Development 9(1):47–68 (1965), `doi:10.1147/rd.91.0047`, together with Nivat's bimorphism
characterization (M. Nivat, 1968).

## Main Definitions and Theorems

1. **Elgot–Mezei Composition Theorem (`em65_composition_rational`):**
   - `fstCompose T₁ T₂` constructs the executable product transducer on `Q₁ × Q₂` directly from
     two normalized transducers `NormFST`, synchronizing `(a, some b)` with `(some b, c)` while
     stepping `(a, none)` and `(none, c)` independently without intermediate buffering.
   - `fstCompose_rel` proves `(fstCompose T₁ T₂).rel = relComp T₁.rel T₂.rel` exactly, yielding
     closure of rational word relations under relational composition (`em65_composition_rational`).
2. **Nivat's Bimorphism Theorem (`em65_nivat_bimorphism`):**
   - `em65_nivat_bimorphism` proves that a word relation `R ⊆ List α × List β` is rational iff
     there exist a finite alphabet `δ`, a regular language `K ⊆ List δ`, and two word
     homomorphisms `h₁ : δ → List α` and `h₂ : δ → List β` such that
     `R = {(w.flatMap h₁, w.flatMap h₂) | w ∈ K}`.
   - The forward direction constructs the run-edge `NFA` directly over `Fin T.trans.length`; the
     reverse direction compiles any DFA-recognized `K` into an `FST`, and `em65_nivat_factoring`
     exhibits the classical `h₁⁻¹ ∘ Id_K ∘ h₂` relational factorization.
3. **Sequential Transducers & Elgot–Mezei Left-Right Decomposition:**
   - `SeqFST` (deterministic subsequential transducers), `seqCompose`, and
     `em65_seq_composition` prove that the composition of two deterministic subsequential
     transducers is deterministic subsequential.
   - `RevSeqFST` (right-sequential / reverse-sequential transducers), `Bimachine`, and
     `em65_bimachine_left_right_seq_decomp` prove that every bimachine map factors as the
     composition of a left-sequential transducer followed by a right-sequential transducer,
     yielding a single-valued rational relation.
-/

namespace PNP.EM65CompositionAndNivatCore

open PNP.EM65FiniteTransducerCore

section RelationalComposition

variable {α β γ δ : Type}

/-- Relational composition of two word relations `R₁ ⊆ α* × β*` and `R₂ ⊆ β* × γ*`. -/
def relComp (R₁ : Set (List α × List β)) (R₂ : Set (List β × List γ)) :
    Set (List α × List γ) :=
  {p | ∃ v : List β, (p.1, v) ∈ R₁ ∧ (v, p.2) ∈ R₂}

/-- Relational composition is associative. -/
theorem relComp_assoc (R₁ : Set (List α × List β)) (R₂ : Set (List β × List γ))
    (R₃ : Set (List γ × List δ)) :
    relComp (relComp R₁ R₂) R₃ = relComp R₁ (relComp R₂ R₃) := by
  ext ⟨u, x⟩
  simp only [relComp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨v, h1, h2⟩, h3⟩
    exact ⟨v, h1, w, h2, h3⟩
  · rintro ⟨v, h1, w, h2, h3⟩
    exact ⟨w, ⟨v, h1, h2⟩, h3⟩

/-- Identity relation is a left unit for relational composition. -/
theorem relComp_id_left (R : Set (List α × List β)) : relComp (idRel α) R = R := by
  ext ⟨u, v⟩
  simp [relComp, idRel]

/-- Identity relation is a right unit for relational composition. -/
theorem relComp_id_right (R : Set (List α × List β)) : relComp R (idRel β) = R := by
  ext ⟨u, v⟩
  simp [relComp, idRel]

end RelationalComposition

section ProductComposition

variable {Q₁ Q₂ α β γ : Type}

/-- Synchronized product-transducer transitions for composing two normalized transducers
`T₁ : NormFST Q₁ α β` and `T₂ : NormFST Q₂ β γ` without intermediate buffering:
1. `T₁` takes an `out = none` edge while `T₂` idles in any used state `q₂ ∈ T₂.usedStates`.
2. `T₂` takes an `inp = none` edge while `T₁` idles in any used state `q₁ ∈ T₁.usedStates`.
3. `T₁` takes an `out = some b` edge simultaneously with a matching `inp = some b` edge of `T₂`. -/
def composeTrans [DecidableEq β] (T₁ : NormFST Q₁ α β) (T₂ : NormFST Q₂ β γ) :
    List (NormTrans (Q₁ × Q₂) α γ) :=
  let leftEps := T₁.trans.flatMap (fun e₁ =>
    match e₁.out with
    | none => T₂.usedStates.map (fun q₂ => ⟨(e₁.src, q₂), e₁.inp, none, (e₁.dst, q₂)⟩)
    | some _ => [])
  let rightEps := T₂.trans.flatMap (fun e₂ =>
    match e₂.inp with
    | none => T₁.usedStates.map (fun q₁ => ⟨(q₁, e₂.src), none, e₂.out, (q₁, e₂.dst)⟩)
    | some _ => [])
  let sync := T₁.trans.flatMap (fun e₁ =>
    match e₁.out with
    | none => []
    | some b₁ =>
        T₂.trans.flatMap (fun e₂ =>
          match e₂.inp with
          | none => []
          | some b₂ =>
              if b₁ = b₂ then [⟨(e₁.src, e₂.src), e₁.inp, e₂.out, (e₁.dst, e₂.dst)⟩] else []))
  leftEps ++ rightEps ++ sync

/-- Constructive product transducer composing two normalized transducers `T₁` and `T₂` over
state space `Q₁ × Q₂`. Fully executable (requires no `Fintype` instance to construct). -/
def fstCompose [DecidableEq β] (T₁ : NormFST Q₁ α β) (T₂ : NormFST Q₂ β γ) :
    NormFST (Q₁ × Q₂) α γ where
  init := T₁.init.flatMap (fun q₁ => T₂.init.map (fun q₂ => (q₁, q₂)))
  accept := T₁.accept.flatMap (fun q₁ => T₂.accept.map (fun q₂ => (q₁, q₂)))
  trans := composeTrans T₁ T₂

/-- Helper: characterizing membership in `composeTrans T₁ T₂`. -/
private theorem mem_composeTrans_iff [DecidableEq β] (T₁ : NormFST Q₁ α β) (T₂ : NormFST Q₂ β γ)
    (e : NormTrans (Q₁ × Q₂) α γ) :
    e ∈ composeTrans T₁ T₂ ↔
      (∃ e₁ ∈ T₁.trans, e₁.out = none ∧ ∃ q₂ ∈ T₂.usedStates,
        e = ⟨(e₁.src, q₂), e₁.inp, none, (e₁.dst, q₂)⟩) ∨
      (∃ e₂ ∈ T₂.trans, e₂.inp = none ∧ ∃ q₁ ∈ T₁.usedStates,
        e = ⟨(q₁, e₂.src), none, e₂.out, (q₁, e₂.dst)⟩) ∨
      (∃ e₁ ∈ T₁.trans, ∃ e₂ ∈ T₂.trans, ∃ b : β,
        e₁.out = some b ∧ e₂.inp = some b ∧
        e = ⟨(e₁.src, e₂.src), e₁.inp, e₂.out, (e₁.dst, e₂.dst)⟩) := by
  simp only [composeTrans, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ((⟨e₁, he₁, h1⟩ | ⟨e₂, he₂, h2⟩) | ⟨e₁, he₁, h3⟩)
    · cases hout : e₁.out with
      | none =>
          rw [hout] at h1
          simp only [List.mem_map] at h1
          rcases h1 with ⟨q₂, hq₂, rfl⟩
          exact Or.inl ⟨e₁, he₁, hout, q₂, hq₂, rfl⟩
      | some _ => rw [hout] at h1; cases h1
    · cases hinp : e₂.inp with
      | none =>
          rw [hinp] at h2
          simp only [List.mem_map] at h2
          rcases h2 with ⟨q₁, hq₁, rfl⟩
          exact Or.inr (Or.inl ⟨e₂, he₂, hinp, q₁, hq₁, rfl⟩)
      | some _ => rw [hinp] at h2; cases h2
    · cases hout : e₁.out with
      | none => rw [hout] at h3; cases h3
      | some b₁ =>
          rw [hout] at h3
          simp only [List.mem_flatMap] at h3
          rcases h3 with ⟨e₂, he₂, h4⟩
          cases hinp : e₂.inp with
          | none => rw [hinp] at h4; cases h4
          | some b₂ =>
              rw [hinp] at h4
              by_cases hb : b₁ = b₂
              · subst hb
                simp only [↓reduceIte, List.mem_singleton] at h4
                exact Or.inr (Or.inr ⟨e₁, he₁, e₂, he₂, b₁, hout, hinp, h4⟩)
              · simp only [hb, ↓reduceIte, List.not_mem_nil] at h4
  · rintro (⟨e₁, he₁, hout, q₂, hq₂, rfl⟩ | ⟨e₂, he₂, hinp, q₁, hq₁, rfl⟩ |
      ⟨e₁, he₁, e₂, he₂, b, hout, hinp, rfl⟩)
    · refine Or.inl (Or.inl ⟨e₁, he₁, ?_⟩)
      rw [hout]
      exact List.mem_map.mpr ⟨q₂, hq₂, rfl⟩
    · refine Or.inl (Or.inr ⟨e₂, he₂, ?_⟩)
      rw [hinp]
      exact List.mem_map.mpr ⟨q₁, hq₁, rfl⟩
    · refine Or.inr ⟨e₁, he₁, ?_⟩
      rw [hout]
      refine List.mem_flatMap.mpr ⟨e₂, he₂, ?_⟩
      rw [hinp]
      simp

/-- Soundness of `fstCompose`: every product run projects to a pair of runs sharing an
intermediate word `v : List β`. -/
theorem fstCompose_run_sound [DecidableEq β] (T₁ : NormFST Q₁ α β) (T₂ : NormFST Q₂ β γ)
    {p₁ p₂ : Q₁ × Q₂} {u : List α} {w : List γ} (h : (fstCompose T₁ T₂).Run p₁ p₂ u w) :
    ∃ v : List β, T₁.Run p₁.1 p₂.1 u v ∧ T₂.Run p₁.2 p₂.2 v w := by
  induction h with
  | nil p => exact ⟨[], NormFST.Run.nil p.1, NormFST.Run.nil p.2⟩
  | @step s₁ s₂ s₃ a c u' w' ht _ ih =>
      rcases ih with ⟨v, h1, h2⟩
      change ⟨s₁, a, c, s₂⟩ ∈ composeTrans T₁ T₂ at ht
      rw [mem_composeTrans_iff] at ht
      rcases ht with ⟨e₁, he₁, hout, q₂, _, hEq⟩ | ⟨e₂, he₂, hinp, q₁, _, hEq⟩ |
        ⟨e₁, he₁, e₂, he₂, b, hout, hinp, hEq⟩
      · rcases NormTrans.mk.inj hEq with ⟨rfl, rfl, rfl, rfl⟩
        cases e₁
        simp only at hout
        subst hout
        refine ⟨v, ?_, by simpa [optToList] using h2⟩
        simpa [optToList] using NormFST.Run.step he₁ h1
      · rcases NormTrans.mk.inj hEq with ⟨rfl, rfl, rfl, rfl⟩
        cases e₂
        simp only at hinp
        subst hinp
        refine ⟨v, by simpa [optToList] using h1, ?_⟩
        simpa [optToList] using NormFST.Run.step he₂ h2
      · rcases NormTrans.mk.inj hEq with ⟨rfl, rfl, rfl, rfl⟩
        cases e₁
        cases e₂
        simp only at hout hinp
        subst hout hinp
        exact ⟨b :: v, NormFST.Run.step he₁ h1, NormFST.Run.step he₂ h2⟩

/-- Step-counted run predicate for strong induction in composition completeness. -/
private inductive CRunN (T : NormFST Q₁ α β) : ℕ → Q₁ → Q₁ → List α → List β → Prop where
  | nil (q : Q₁) : CRunN T 0 q q [] []
  | step {n : ℕ} {q₁ q₂ q₃ : Q₁} {a : Option α} {b : Option β} {u : List α} {v : List β}
      (ht : ⟨q₁, a, b, q₂⟩ ∈ T.trans) (hr : CRunN T n q₂ q₃ u v) :
      CRunN T (n + 1) q₁ q₃ (optToList a ++ u) (optToList b ++ v)

private theorem cRunN_of_run {T : NormFST Q₁ α β} {q₁ q₂ : Q₁} {u : List α} {v : List β}
    (h : T.Run q₁ q₂ u v) : ∃ n, CRunN T n q₁ q₂ u v := by
  induction h with
  | nil q => exact ⟨0, CRunN.nil q⟩
  | step ht _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, CRunN.step ht hn⟩

private theorem cRunN_src_used {T : NormFST Q₁ α β} {n : ℕ} {q₁ q₂ : Q₁} {u : List α} {v : List β}
    (h : CRunN T n q₁ q₂ u v) (h2 : q₂ ∈ T.usedStates) : q₁ ∈ T.usedStates := by
  cases h with
  | nil _ => exact h2
  | step ht _ => exact NormFST.mem_usedStates_of_trans_src ht

/-- Completeness of `fstCompose`: any pair of runs sharing intermediate word `v` (whose final
states lie in `usedStates`) synchronizes into a run of `fstCompose T₁ T₂`. -/
theorem fstCompose_run_complete [DecidableEq β] (T₁ : NormFST Q₁ α β) (T₂ : NormFST Q₂ β γ)
    {q₁ qf₁ : Q₁} {q₂ qf₂ : Q₂} {u : List α} {v : List β} {w : List γ}
    (hqf₁ : qf₁ ∈ T₁.usedStates) (hqf₂ : qf₂ ∈ T₂.usedStates)
    (h₁ : T₁.Run q₁ qf₁ u v) (h₂ : T₂.Run q₂ qf₂ v w) :
    (fstCompose T₁ T₂).Run (q₁, q₂) (qf₁, qf₂) u w := by
  obtain ⟨n₁, hn₁⟩ := cRunN_of_run h₁
  obtain ⟨n₂, hn₂⟩ := cRunN_of_run h₂
  have hstrong : ∀ (N : ℕ) (n₁ n₂ : ℕ), n₁ + n₂ ≤ N →
      ∀ (q₁ : Q₁) (q₂ : Q₂) (u : List α) (v : List β) (w : List γ),
      CRunN T₁ n₁ q₁ qf₁ u v → CRunN T₂ n₂ q₂ qf₂ v w →
      (fstCompose T₁ T₂).Run (q₁, q₂) (qf₁, qf₂) u w := by
    intro N
    induction N with
    | zero =>
        intro n₁ n₂ hle q₁ q₂ u v w r1 r2
        have h01 : n₁ = 0 := by omega
        have h02 : n₂ = 0 := by omega
        subst h01 h02
        cases r1
        cases r2
        exact NormFST.Run.nil (qf₁, qf₂)
    | succ N ih =>
        intro n₁ n₂ hle q₁ q₂ u v w r1 r2
        have hu1 : q₁ ∈ T₁.usedStates := cRunN_src_used r1 hqf₁
        have hu2 : q₂ ∈ T₂.usedStates := cRunN_src_used r2 hqf₂
        cases r1 with
        | nil _ =>
            generalize hv0 : ([] : List β) = v0 at r2
            cases r2 with
            | nil _ => exact NormFST.Run.nil (qf₁, qf₂)
            | @step m₂ _ q₂' _ b c v' w' ht₂ hr₂ =>
                cases b with
                | none =>
                    simp only [optToList, List.nil_append] at hv0
                    subst hv0
                    have htr : ⟨(qf₁, q₂), none, c, (qf₁, q₂')⟩ ∈ (fstCompose T₁ T₂).trans :=
                      (mem_composeTrans_iff T₁ T₂ _).mpr
                        (Or.inr (Or.inl ⟨⟨q₂, none, c, q₂'⟩, ht₂, rfl, qf₁, hqf₁, rfl⟩))
                    have hrest := ih 0 m₂ (by omega) qf₁ q₂' [] [] w' (CRunN.nil qf₁) hr₂
                    simpa [optToList] using NormFST.Run.step htr hrest
                | some x =>
                    simp [optToList] at hv0
        | @step m₁ _ q₁' _ a b₁ u' v₁ ht₁ hr₁ =>
            cases b₁ with
            | none =>
                have htr : ⟨(q₁, q₂), a, none, (q₁', q₂)⟩ ∈ (fstCompose T₁ T₂).trans :=
                  (mem_composeTrans_iff T₁ T₂ _).mpr
                    (Or.inl ⟨⟨q₁, a, none, q₁'⟩, ht₁, rfl, q₂, hu2, rfl⟩)
                have hrest := ih m₁ n₂ (by omega) q₁' q₂ u' v₁ w hr₁ (by simpa [optToList] using r2)
                simpa [optToList] using NormFST.Run.step htr hrest
            | some x =>
                simp only [optToList, List.cons_append, List.nil_append] at r2
                generalize hvx : x :: v₁ = vx at r2
                cases r2 with
                | nil _ => cases hvx
                | @step m₂ _ q₂' _ b₂ c v₂ w' ht₂ hr₂ =>
                    cases b₂ with
                    | none =>
                        simp only [optToList, List.nil_append] at hvx
                        subst hvx
                        have htr : ⟨(q₁, q₂), none, c, (q₁, q₂')⟩ ∈ (fstCompose T₁ T₂).trans :=
                          (mem_composeTrans_iff T₁ T₂ _).mpr
                            (Or.inr (Or.inl ⟨⟨q₂, none, c, q₂'⟩, ht₂, rfl, q₁, hu1, rfl⟩))
                        have hrest := ih (m₁ + 1) m₂ (by omega) q₁ q₂' (optToList a ++ u')
                          (x :: v₁) w' (CRunN.step ht₁ hr₁) hr₂
                        simpa [optToList] using NormFST.Run.step htr hrest
                    | some y =>
                        simp only [optToList, List.cons_append, List.nil_append,
                          List.cons.injEq] at hvx
                        rcases hvx with ⟨rfl, rfl⟩
                        have htr : ⟨(q₁, q₂), a, c, (q₁', q₂')⟩ ∈ (fstCompose T₁ T₂).trans :=
                          (mem_composeTrans_iff T₁ T₂ _).mpr
                            (Or.inr (Or.inr ⟨⟨q₁, a, some x, q₁'⟩, ht₁, ⟨q₂, some x, c, q₂'⟩,
                              ht₂, x, rfl, rfl, rfl⟩))
                        have hrest := ih m₁ m₂ (by omega) q₁' q₂' u' v₁ w' hr₁ hr₂
                        exact NormFST.Run.step htr hrest
  exact hstrong (n₁ + n₂) n₁ n₂ (le_refl _) q₁ q₂ u v w hn₁ hn₂

/-- Exact correctness of constructive product composition:
`(fstCompose T₁ T₂).rel = relComp T₁.rel T₂.rel`. -/
theorem fstCompose_rel [DecidableEq β] (T₁ : NormFST Q₁ α β) (T₂ : NormFST Q₂ β γ) :
    (fstCompose T₁ T₂).rel = relComp T₁.rel T₂.rel := by
  ext ⟨u, w⟩
  simp only [NormFST.rel, relComp, Set.mem_ofPred_eq, fstCompose, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, _, ⟨qf₁, hqf₁, qf₂, hqf₂, rfl⟩, hrun⟩
    obtain ⟨v, h1, h2⟩ := fstCompose_run_sound T₁ T₂ hrun
    exact ⟨v, ⟨q₁, hq₁, qf₁, hqf₁, h1⟩, ⟨q₂, hq₂, qf₂, hqf₂, h2⟩⟩
  · rintro ⟨v, ⟨q₁, hq₁, qf₁, hqf₁, h1⟩, ⟨q₂, hq₂, qf₂, hqf₂, h2⟩⟩
    exact ⟨(q₁, q₂), ⟨q₁, hq₁, q₂, hq₂, rfl⟩, (qf₁, qf₂), ⟨qf₁, hqf₁, qf₂, hqf₂, rfl⟩,
      fstCompose_run_complete T₁ T₂
        (NormFST.mem_usedStates_of_accept hqf₁)
        (NormFST.mem_usedStates_of_accept hqf₂) h1 h2⟩

/-- **Flagship Theorem 1 — Elgot–Mezei Composition Theorem (`em65_composition_rational`):**
The relational composition of any two rational word relations is a rational word relation. -/
theorem em65_composition_rational {R₁ : Set (List α × List β)} {R₂ : Set (List β × List γ)}
    (h₁ : IsRationalRel R₁) (h₂ : IsRationalRel R₂) :
    IsRationalRel (relComp R₁ R₂) := by
  rw [isRationalRel_iff_normFST] at h₁ h₂ ⊢
  rcases h₁ with ⟨Q₁, hF₁, T₁, rfl⟩
  rcases h₂ with ⟨Q₂, hF₂, T₂, rfl⟩
  let _ := hF₁
  let _ := hF₂
  let _ := Classical.decEq β
  exact ⟨Q₁ × Q₂, inferInstance, fstCompose T₁ T₂, fstCompose_rel T₁ T₂⟩

end ProductComposition

section NivatBimorphism

variable {Q α β δ : Type}

/-- The bimorphism image `{(w.flatMap h₁, w.flatMap h₂) | w ∈ K}` of a language `K ⊆ δ*`
under two word homomorphisms `h₁ : δ → List α` and `h₂ : δ → List β`. -/
def bimorphismRel (K : Language δ) (h₁ : δ → List α) (h₂ : δ → List β) :
    Set (List α × List β) :=
  {p | ∃ w ∈ K, p = (w.flatMap h₁, w.flatMap h₂)}

/-- The run-edge `NFA` of an `FST T` over the finite edge alphabet `Fin T.trans.length`:
state `none` represents the start before reading any edge, and `some q` represents arriving
at transducer state `q`. -/
def fstRunNFA (T : FST Q α β) : NFA (Fin T.trans.length) (Option Q) where
  step s i :=
    match s with
    | none => {s' | (T.trans[i]).src ∈ T.init ∧ s' = some (T.trans[i]).dst}
    | some q => {s' | (T.trans[i]).src = q ∧ s' = some (T.trans[i]).dst}
  start := {none}
  accept := {s | match s with
    | none => ∃ q ∈ T.init, q ∈ T.accept
    | some q => q ∈ T.accept}

/-- Exact validity predicate for an edge-index sequence `w` forming a path from `q₁` to `q₂`
in `T`. -/
inductive ValidEdgePath (T : FST Q α β) : Q → Q → List (Fin T.trans.length) → Prop where
  -- Empty edge sequence stays at `q`.
  | nil (q : Q) : ValidEdgePath T q q []
  -- Prepending an edge `i` starting at `(T.trans[i]).src` and landing at `(T.trans[i]).dst`.
  | cons (i : Fin T.trans.length) {q₂ : Q} {w : List (Fin T.trans.length)}
      (h : ValidEdgePath T (T.trans[i]).dst q₂ w) :
      ValidEdgePath T (T.trans[i]).src q₂ (i :: w)

/-- Every valid edge path produces a run of `T` consuming the flat-mapped input words and
emitting the flat-mapped output words. -/
theorem ValidEdgePath.toRun {T : FST Q α β} {q₁ q₂ : Q} {w : List (Fin T.trans.length)}
    (h : ValidEdgePath T q₁ q₂ w) :
    T.Run q₁ q₂ (w.flatMap (fun i => (T.trans[i]).inp))
      (w.flatMap (fun i => (T.trans[i]).out)) := by
  induction h with
  | nil q => exact FST.Run.nil q
  | cons i _ ih =>
      exact FST.Run.step (List.getElem_mem i.isLt) ih

/-- Every run of `T` is witnessed by a valid edge-index sequence `w : List (Fin T.trans.length)`. -/
theorem exists_validEdgePath_of_run {T : FST Q α β} {q₁ q₂ : Q} {u : List α} {v : List β}
    (h : T.Run q₁ q₂ u v) :
    ∃ w : List (Fin T.trans.length),
      ValidEdgePath T q₁ q₂ w ∧
      w.flatMap (fun i => (T.trans[i]).inp) = u ∧
      w.flatMap (fun i => (T.trans[i]).out) = v := by
  induction h with
  | nil q => exact ⟨[], ValidEdgePath.nil q, rfl, rfl⟩
  | @step q₁' q₂' q₃' u₁' u₂' v₁' v₂' ht _ ih =>
      obtain ⟨idx, hlt, hEq⟩ := List.getElem_of_mem ht
      rcases ih with ⟨w, hp, hu, hv⟩
      let i : Fin T.trans.length := ⟨idx, hlt⟩
      have hsrc : (T.trans[i]).src = q₁' := congrArg Trans.src hEq
      have hdst : (T.trans[i]).dst = q₂' := congrArg Trans.dst hEq
      have hinp : (T.trans[i]).inp = u₁' := congrArg Trans.inp hEq
      have hout : (T.trans[i]).out = v₁' := congrArg Trans.out hEq
      refine ⟨i :: w, ?_, ?_, ?_⟩
      · rw [← hsrc]
        exact ValidEdgePath.cons i (by rwa [hdst])
      · rw [List.flatMap_cons, hu]
        exact congrArg (· ++ u₂') hinp
      · rw [List.flatMap_cons, hv]
        exact congrArg (· ++ v₂') hout

private theorem nfa_evalFrom_empty {ι σ : Type} (M : NFA ι σ) (w : List ι) :
    M.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [NFA.evalFrom_cons]
      have hs : M.stepSet ∅ a = ∅ := by
        ext s
        simp [NFA.stepSet]
      rw [hs, ih]

private theorem fstRunNFA_evalFrom_some_valid (T : FST Q α β) (q : Q) (s : Option Q)
    (w : List (Fin T.trans.length)) :
    s ∈ (fstRunNFA T).evalFrom {some q} w ↔
      ∃ q' : Q, s = some q' ∧ ValidEdgePath T q q' w := by
  induction w generalizing q with
  | nil =>
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff]
      constructor
      · intro hs
        exact ⟨q, hs, ValidEdgePath.nil q⟩
      · rintro ⟨q', rfl, hp⟩
        cases hp
        rfl
  | cons i w ih =>
      rw [NFA.evalFrom_cons]
      have hstepSet : (fstRunNFA T).stepSet {some q} i =
          {s' | (T.trans[i]).src = q ∧ s' = some (T.trans[i]).dst} := by
        ext s'
        simp [NFA.stepSet, fstRunNFA]
      rw [hstepSet]
      by_cases hsrc : (T.trans[i]).src = q
      · have hsing : {s' : Option Q | (T.trans[i]).src = q ∧ s' = some (T.trans[i]).dst} =
            {some (T.trans[i]).dst} := by
          ext s'
          exact ⟨fun h => h.2, fun h => ⟨hsrc, h⟩⟩
        rw [hsing, ih (T.trans[i]).dst]
        constructor
        · rintro ⟨q', rfl, hp⟩
          exact ⟨q', rfl, by rw [← hsrc]; exact ValidEdgePath.cons i hp⟩
        · rintro ⟨q', rfl, hp⟩
          cases hp with
          | cons _ hp' => exact ⟨q', rfl, hp'⟩
      · have hempty : {s' : Option Q | (T.trans[i]).src = q ∧ s' = some (T.trans[i]).dst} = ∅ := by
          ext s'
          exact ⟨fun h => hsrc h.1, False.elim⟩
        rw [hempty, nfa_evalFrom_empty]
        constructor
        · intro h; cases h
        · rintro ⟨q', _, hp⟩
          cases hp
          exact hsrc rfl

/-- Exact acceptance characterization of `fstRunNFA T`: it accepts `w` iff `w` is a valid
accepting edge-index path of `T`. -/
theorem fstRunNFA_accepts_iff (T : FST Q α β) (w : List (Fin T.trans.length)) :
    w ∈ (fstRunNFA T).accepts ↔
      ∃ q₀ ∈ T.init, ∃ qf ∈ T.accept, ValidEdgePath T q₀ qf w := by
  cases w with
  | nil =>
      rw [NFA.mem_accepts, NFA.evalFrom_nil]
      change (∃ s ∈ (fstRunNFA T).accept, s ∈ ({none} : Set (Option Q))) ↔ _
      simp only [Set.mem_singleton_iff, exists_eq_right]
      constructor
      · rintro ⟨q, hq₀, hqf⟩
        exact ⟨q, hq₀, q, hqf, ValidEdgePath.nil q⟩
      · rintro ⟨q₀, hq₀, qf, hqf, hp⟩
        cases hp
        exact ⟨q₀, hq₀, hqf⟩
  | cons i w =>
      rw [NFA.mem_accepts, NFA.evalFrom_cons]
      have hstepSet : (fstRunNFA T).stepSet (fstRunNFA T).start i =
          {s' | (T.trans[i]).src ∈ T.init ∧ s' = some (T.trans[i]).dst} := by
        ext s'
        simp [NFA.stepSet, fstRunNFA]
      rw [hstepSet]
      by_cases hinit : (T.trans[i]).src ∈ T.init
      · have hsing : {s' : Option Q | (T.trans[i]).src ∈ T.init ∧ s' = some (T.trans[i]).dst} =
            {some (T.trans[i]).dst} := by
          ext s'
          exact ⟨fun h => h.2, fun h => ⟨hinit, h⟩⟩
        rw [hsing]
        constructor
        · rintro ⟨s, hs, hev⟩
          rw [fstRunNFA_evalFrom_some_valid] at hev
          rcases hev with ⟨qf, rfl, hp⟩
          exact ⟨(T.trans[i]).src, hinit, qf, hs, ValidEdgePath.cons i hp⟩
        · rintro ⟨q₀, _, qf, hqf, hp⟩
          cases hp with
          | cons _ hp' =>
              exact ⟨some qf, hqf, (fstRunNFA_evalFrom_some_valid T _ _ _).mpr ⟨qf, rfl, hp'⟩⟩
      · have hempty :
            {s' : Option Q | (T.trans[i]).src ∈ T.init ∧ s' = some (T.trans[i]).dst} = ∅ := by
          ext s'
          exact ⟨fun h => hinit h.1, False.elim⟩
        rw [hempty, nfa_evalFrom_empty]
        constructor
        · rintro ⟨_, _, h⟩; cases h
        · rintro ⟨q₀, hq₀, _, _, hp⟩
          cases hp
          exact (hinit hq₀).elim

/-- Forward Nivat representation directly from `fstRunNFA T`. -/
theorem fst_rel_eq_bimorphism (T : FST Q α β) :
    T.rel = bimorphismRel (fstRunNFA T).accepts
      (fun i => (T.trans[i]).inp) (fun i => (T.trans[i]).out) := by
  ext ⟨u, v⟩
  simp only [FST.rel, bimorphismRel, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    obtain ⟨w, hp, hu, hv⟩ := exists_validEdgePath_of_run hrun
    exact ⟨w, (fstRunNFA_accepts_iff T w).mpr ⟨q₀, hq₀, qf, hqf, hp⟩, hu.symm, hv.symm⟩
  · rintro ⟨w, hw, rfl, rfl⟩
    obtain ⟨q₀, hq₀, qf, hqf, hp⟩ := (fstRunNFA_accepts_iff T w).mp hw
    exact ⟨q₀, hq₀, qf, hqf, hp.toRun⟩

/-- Compiles a DFA `M : DFA δ S` and two word homomorphisms `h₁`, `h₂` into an `FST S α β`
accepting `bimorphismRel M.accepts h₁ h₂`. -/
noncomputable def bimorphismFST {S : Type} [Fintype δ] [Fintype S]
    (M : DFA δ S) (h₁ : δ → List α) (h₂ : δ → List β) : FST S α β :=
  letI := Classical.decPred (· ∈ M.accept)
  { init := [M.start]
    accept := (Finset.univ.filter (· ∈ M.accept)).toList
    trans := ((Finset.univ : Finset S) ×ˢ (Finset.univ : Finset δ)).toList.map
      (fun p => ⟨p.1, h₁ p.2, h₂ p.2, M.step p.1 p.2⟩) }

/-- `bimorphismFST M h₁ h₂` accepts `bimorphismRel M.accepts h₁ h₂`. -/
theorem bimorphismFST_rel {S : Type} [Fintype δ] [Fintype S]
    (M : DFA δ S) (h₁ : δ → List α) (h₂ : δ → List β) :
    (bimorphismFST M h₁ h₂).rel = bimorphismRel M.accepts h₁ h₂ := by
  have hrun_iff : ∀ (s s' : S) (u : List α) (v : List β),
      (bimorphismFST M h₁ h₂).Run s s' u v ↔
        ∃ w : List δ, M.evalFrom s w = s' ∧ w.flatMap h₁ = u ∧ w.flatMap h₂ = v := by
    intro s s' u v
    constructor
    · intro h
      induction h with
      | nil q => exact ⟨[], rfl, rfl, rfl⟩
      | step ht _ ih =>
          simp only [bimorphismFST, List.mem_map, Finset.mem_toList, Finset.mem_product,
            Finset.mem_univ, and_self, true_and] at ht
          rcases ht with ⟨⟨s₀, d⟩, hEq⟩
          cases hEq
          rcases ih with ⟨w, he, hu, hv⟩
          exact ⟨d :: w, by simpa [DFA.evalFrom_cons] using he, by simp [hu], by simp [hv]⟩
    · rintro ⟨w, he, rfl, rfl⟩
      induction w generalizing s with
      | nil =>
          simp only [DFA.evalFrom_nil] at he
          subst he
          exact FST.Run.nil s
      | cons d w ih =>
          simp only [DFA.evalFrom_cons] at he
          have hmem : ⟨s, h₁ d, h₂ d, M.step s d⟩ ∈ (bimorphismFST M h₁ h₂).trans := by
            simp only [bimorphismFST, List.mem_map, Finset.mem_toList, Finset.mem_product,
              Finset.mem_univ, and_self, true_and]
            exact ⟨(s, d), rfl⟩
          exact FST.Run.step hmem (ih (M.step s d) he)
  ext ⟨u, v⟩
  simp only [FST.rel, bimorphismRel, Set.mem_ofPred_eq, bimorphismFST, List.mem_singleton,
    exists_eq_left, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    DFA.mem_accepts, DFA.eval, Prod.mk.injEq]
  constructor
  · rintro ⟨qf, hqf, hrun⟩
    obtain ⟨w, he, hu, hv⟩ := (hrun_iff M.start qf u v).mp hrun
    exact ⟨w, by rwa [he], hu.symm, hv.symm⟩
  · rintro ⟨w, hw, rfl, rfl⟩
    exact ⟨M.evalFrom M.start w, hw,
      (hrun_iff M.start (M.evalFrom M.start w) _ _).mpr ⟨w, rfl, rfl, rfl⟩⟩

/-- **Flagship Theorem 2 — Nivat's Bimorphism Theorem (`em65_nivat_bimorphism`):**
A word relation `R ⊆ List α × List β` is rational iff there exist a finite alphabet `δ`, a
regular language `K ⊆ List δ`, and two word homomorphisms `h₁ : δ → List α`, `h₂ : δ → List β`
with `R = {(w.flatMap h₁, w.flatMap h₂) | w ∈ K}`. -/
theorem em65_nivat_bimorphism (R : Set (List α × List β)) :
    IsRationalRel R ↔
      ∃ (δ : Type) (_ : Fintype δ) (K : Language δ), K.IsRegular ∧
        ∃ (h₁ : δ → List α) (h₂ : δ → List β), R = bimorphismRel K h₁ h₂ := by
  constructor
  · rintro ⟨Q, hF, T, rfl⟩
    let _ := hF
    refine ⟨Fin T.trans.length, inferInstance, (fstRunNFA T).accepts, ?_,
      fun i => (T.trans[i]).inp, fun i => (T.trans[i]).out, fst_rel_eq_bimorphism T⟩
    exact ⟨Set (Option Q), inferInstance, (fstRunNFA T).toDFA, (fstRunNFA T).toDFA_correct⟩
  · rintro ⟨δ, hFδ, K, ⟨S, hFS, M, rfl⟩, h₁, h₂, rfl⟩
    let _ := hFδ
    let _ := hFS
    exact ⟨S, inferInstance, bimorphismFST M h₁ h₂, bimorphismFST_rel M h₁ h₂⟩

/-- **Nivat Relational Factorization (`em65_nivat_factoring`):**
Every bimorphism relation factors algebraically as `h₁⁻¹ ∘ Id_K ∘ h₂`. -/
theorem em65_nivat_factoring (K : Language δ) (h₁ : δ → List α) (h₂ : δ → List β) :
    bimorphismRel K h₁ h₂ =
      relComp (relComp {p : List α × List δ | p.1 = p.2.flatMap h₁}
        {p : List δ × List δ | p.1 = p.2 ∧ p.1 ∈ K})
        {p : List δ × List β | p.2 = p.1.flatMap h₂} := by
  ext ⟨u, v⟩
  simp only [bimorphismRel, relComp, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    exact ⟨w, ⟨w, rfl, rfl, hw⟩, rfl⟩
  · rintro ⟨w₂, ⟨w₁, hu, rfl, hw⟩, hv⟩
    exact ⟨w₁, hw, hu, hv⟩

end NivatBimorphism

section SequentialTransducers

variable {Q Q₁ Q₂ Qₗ Qᵣ α β γ : Type}

/-- A deterministic subsequential finite-state transducer (Elgot & Mezei 1965): reading each
input symbol `a` from state `q` deterministically advances to `next q a` emitting `emit q a`,
and at end-of-input emits an optional terminal suffix `terminal q` (`none` rejects). -/
structure SeqFST (Q α β : Type) where
  -- Initial state.
  start : Q
  -- Deterministic state transition function.
  next : Q → α → Q
  -- Deterministic per-symbol output word.
  emit : Q → α → List β
  -- Optional terminal output suffix (`none` denotes rejection).
  terminal : Q → Option (List β)

/-- State reached by `T : SeqFST Q α β` after reading word `u` starting from state `q`. -/
def SeqFST.evalState (T : SeqFST Q α β) : Q → List α → Q
  | q, [] => q
  | q, a :: u => T.evalState (T.next q a) u

/-- Output word emitted by `T : SeqFST Q α β` while reading `u` starting from state `q`. -/
def SeqFST.evalOut (T : SeqFST Q α β) : Q → List α → List β
  | _, [] => []
  | q, a :: u => T.emit q a ++ T.evalOut (T.next q a) u

/-- `evalState` distributes over list concatenation. -/
theorem SeqFST.evalState_append (T : SeqFST Q α β) (q : Q) (u₁ u₂ : List α) :
    T.evalState q (u₁ ++ u₂) = T.evalState (T.evalState q u₁) u₂ := by
  induction u₁ generalizing q with
  | nil => rfl
  | cons a u₁ ih => exact ih (T.next q a)

/-- `evalOut` distributes over list concatenation. -/
theorem SeqFST.evalOut_append (T : SeqFST Q α β) (q : Q) (u₁ u₂ : List α) :
    T.evalOut q (u₁ ++ u₂) = T.evalOut q u₁ ++ T.evalOut (T.evalState q u₁) u₂ := by
  induction u₁ generalizing q with
  | nil => rfl
  | cons a u₁ ih =>
      simp only [List.cons_append, SeqFST.evalOut, SeqFST.evalState, ih, List.append_assoc]

/-- Partial function `List α → Option (List β)` realized by `T : SeqFST Q α β`. -/
def SeqFST.eval (T : SeqFST Q α β) (u : List α) : Option (List β) :=
  (T.terminal (T.evalState T.start u)).map (T.evalOut T.start u ++ ·)

/-- Graph word relation of a deterministic subsequential transducer. -/
def SeqFST.rel (T : SeqFST Q α β) : Set (List α × List β) :=
  {p | T.eval p.1 = some p.2}

/-- Every `SeqFST` defines a single-valued (functional) word relation. -/
theorem SeqFST.single_valued (T : SeqFST Q α β) {u : List α} {v₁ v₂ : List β}
    (h₁ : (u, v₁) ∈ T.rel) (h₂ : (u, v₂) ∈ T.rel) : v₁ = v₂ := by
  simp only [SeqFST.rel, Set.mem_ofPred_eq] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- Compiles a finite-state `SeqFST` over a finite input alphabet into an equivalent `FST`
using `none` as the unique accepting sink reached via terminal output edges. -/
noncomputable def seqFSTToFST [Fintype Q] [Fintype α] (T : SeqFST Q α β) :
    FST (Option Q) α β where
  init := [some T.start]
  accept := [none]
  trans :=
    ((Finset.univ : Finset Q) ×ˢ (Finset.univ : Finset α)).toList.map
      (fun p => ⟨some p.1, [p.2], T.emit p.1 p.2, some (T.next p.1 p.2)⟩) ++
    (Finset.univ : Finset Q).toList.flatMap (fun q =>
      match T.terminal q with
      | none => []
      | some suf => [⟨some q, [], suf, none⟩])

/-- `seqFSTToFST T` accepts the exact graph relation `T.rel`. -/
theorem seqFSTToFST_rel [Fintype Q] [Fintype α] (T : SeqFST Q α β) :
    (seqFSTToFST T).rel = T.rel := by
  have hrun_some : ∀ (q : Q) (u : List α) (v : List β),
      (seqFSTToFST T).Run (some q) none u v ↔
        ∃ suf : List β, T.terminal (T.evalState q u) = some suf ∧ v = T.evalOut q u ++ suf := by
    intro q u v
    constructor
    · intro h
      generalize h1 : (some q : Option Q) = s₁ at h
      generalize h2 : (none : Option Q) = s₂ at h
      induction h generalizing q with
      | nil _ =>
          rw [← h1] at h2
          cases h2
      | step ht hr ih =>
          subst h1 h2
          simp only [seqFSTToFST, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_product, Finset.mem_univ, and_self, true_and, List.mem_flatMap] at ht
          rcases ht with ⟨⟨q', a⟩, hEq⟩ | ⟨q', hterm⟩
          · cases hEq
            obtain ⟨suf, hsuf, hv⟩ := ih (T.next q' a) rfl rfl
            refine ⟨suf, hsuf, ?_⟩
            simp [SeqFST.evalOut, hv, List.append_assoc]
          · cases hq : T.terminal q' with
            | none => rw [hq] at hterm; cases hterm
            | some suf =>
                rw [hq] at hterm
                simp only [List.mem_singleton] at hterm
                cases hterm
                cases hr with
                | nil _ => exact ⟨_, hq, by simp [SeqFST.evalOut]⟩
                | step ht₂ _ =>
                    simp only [seqFSTToFST, List.mem_append, List.mem_map, Finset.mem_toList,
                      Finset.mem_product, Finset.mem_univ, and_self, true_and,
                      List.mem_flatMap] at ht₂
                    rcases ht₂ with ⟨⟨_, _⟩, hEq₂⟩ | ⟨q'', ht''⟩
                    · cases hEq₂
                    · cases hq'' : T.terminal q'' with
                      | none => rw [hq''] at ht''; cases ht''
                      | some _ =>
                          rw [hq''] at ht''
                          simp only [List.mem_singleton] at ht''
                          cases ht''
    · rintro ⟨suf, hsuf, rfl⟩
      induction u generalizing q with
      | nil =>
          change T.terminal q = some suf at hsuf
          have hterm : ⟨some q, ([] : List α), suf, none⟩ ∈ (seqFSTToFST T).trans := by
            simp only [seqFSTToFST, List.mem_append, List.mem_flatMap, Finset.mem_toList,
              Finset.mem_univ, true_and]
            refine Or.inr ⟨q, ?_⟩
            rw [hsuf]
            simp
          simpa [SeqFST.evalOut] using FST.Run.single hterm
      | cons a u ih =>
          have hstep : ⟨some q, [a], T.emit q a, some (T.next q a)⟩ ∈ (seqFSTToFST T).trans := by
            simp only [seqFSTToFST, List.mem_append, List.mem_map, Finset.mem_toList,
              Finset.mem_product, Finset.mem_univ, and_self, true_and]
            exact Or.inl ⟨(q, a), rfl⟩
          simpa [SeqFST.evalOut, List.append_assoc] using
            FST.Run.step hstep (ih (T.next q a) hsuf)
  have hinit : (seqFSTToFST T).init = [some T.start] := rfl
  have hacc : (seqFSTToFST T).accept = [none] := rfl
  ext ⟨u, v⟩
  simp only [FST.rel, SeqFST.rel, SeqFST.eval, Set.mem_ofPred_eq, hinit, hacc,
    List.mem_singleton, exists_eq_left, Option.map_eq_some_iff]
  rw [hrun_some]
  constructor
  · rintro ⟨suf, hsuf, rfl⟩
    exact ⟨suf, hsuf, rfl⟩
  · rintro ⟨suf, hsuf, hv⟩
    exact ⟨suf, hsuf, hv.symm⟩

/-- Every finite-state deterministic subsequential transducer realizes a rational relation. -/
theorem SeqFST.isRationalRel [Fintype Q] [Fintype α] (T : SeqFST Q α β) :
    IsRationalRel T.rel :=
  ⟨Option Q, inferInstance, seqFSTToFST T, seqFSTToFST_rel T⟩

/-- Constructive composition of two deterministic subsequential transducers `T₁` and `T₂`
(Elgot & Mezei 1965, Theorem 6.1). -/
def seqCompose (T₁ : SeqFST Q₁ α β) (T₂ : SeqFST Q₂ β γ) : SeqFST (Q₁ × Q₂) α γ where
  start := (T₁.start, T₂.start)
  next p a := (T₁.next p.1 a, T₂.evalState p.2 (T₁.emit p.1 a))
  emit p a := T₂.evalOut p.2 (T₁.emit p.1 a)
  terminal p :=
    (T₁.terminal p.1).bind (fun tail =>
      (T₂.terminal (T₂.evalState p.2 tail)).map (T₂.evalOut p.2 tail ++ ·))

private theorem seqCompose_evalState (T₁ : SeqFST Q₁ α β) (T₂ : SeqFST Q₂ β γ)
    (q₁ : Q₁) (q₂ : Q₂) (u : List α) :
    (seqCompose T₁ T₂).evalState (q₁, q₂) u =
      (T₁.evalState q₁ u, T₂.evalState q₂ (T₁.evalOut q₁ u)) := by
  induction u generalizing q₁ q₂ with
  | nil => rfl
  | cons a u ih =>
      show (seqCompose T₁ T₂).evalState (T₁.next q₁ a, T₂.evalState q₂ (T₁.emit q₁ a)) u = _
      rw [ih, SeqFST.evalState, SeqFST.evalOut, SeqFST.evalState_append]

private theorem seqCompose_evalOut (T₁ : SeqFST Q₁ α β) (T₂ : SeqFST Q₂ β γ)
    (q₁ : Q₁) (q₂ : Q₂) (u : List α) :
    (seqCompose T₁ T₂).evalOut (q₁, q₂) u = T₂.evalOut q₂ (T₁.evalOut q₁ u) := by
  induction u generalizing q₁ q₂ with
  | nil => rfl
  | cons a u ih =>
      show T₂.evalOut q₂ (T₁.emit q₁ a) ++
          (seqCompose T₁ T₂).evalOut (T₁.next q₁ a, T₂.evalState q₂ (T₁.emit q₁ a)) u = _
      rw [ih, SeqFST.evalOut, SeqFST.evalOut_append]

/-- **Elgot–Mezei Sequential Composition Theorem (`em65_seq_composition`):**
Evaluating `seqCompose T₁ T₂` equals the monadic composition of `T₁.eval` followed by `T₂.eval`,
so deterministic subsequential functions are closed under composition. -/
theorem em65_seq_composition (T₁ : SeqFST Q₁ α β) (T₂ : SeqFST Q₂ β γ) (u : List α) :
    (seqCompose T₁ T₂).eval u = (T₁.eval u).bind T₂.eval := by
  rw [SeqFST.eval, SeqFST.eval]
  have hs : (seqCompose T₁ T₂).start = (T₁.start, T₂.start) := rfl
  rw [hs, seqCompose_evalState, seqCompose_evalOut]
  change ((T₁.terminal (T₁.evalState T₁.start u)).bind (fun tail =>
      (T₂.terminal (T₂.evalState (T₂.evalState T₂.start (T₁.evalOut T₁.start u)) tail)).map
        (T₂.evalOut (T₂.evalState T₂.start (T₁.evalOut T₁.start u)) tail ++ ·))).map
      (T₂.evalOut T₂.start (T₁.evalOut T₁.start u) ++ ·) = _
  cases hterm : T₁.terminal (T₁.evalState T₁.start u) with
  | none => rfl
  | some tail =>
      simp only [Option.map_some, Option.bind_some, SeqFST.eval, SeqFST.evalState_append,
        SeqFST.evalOut_append]
      cases hterm₂ : T₂.terminal (T₂.evalState (T₂.evalState T₂.start (T₁.evalOut T₁.start u)) tail) with
      | none => rfl
      | some suf₂ => simp [List.append_assoc]

/-- Relational form of Elgot–Mezei's Sequential Composition Theorem. -/
theorem em65_seq_composition_rel (T₁ : SeqFST Q₁ α β) (T₂ : SeqFST Q₂ β γ) :
    (seqCompose T₁ T₂).rel = relComp T₁.rel T₂.rel := by
  ext ⟨u, w⟩
  simp only [SeqFST.rel, relComp, Set.mem_ofPred_eq, em65_seq_composition, Option.bind_eq_some_iff]

/-- A right-sequential (reverse-sequential) transducer: applies a deterministic `SeqFST` from
right to left on the reversed input word and reverses the output word. -/
structure RevSeqFST (Q α β : Type) where
  -- Underlying deterministic sequential transducer running right-to-left.
  core : SeqFST Q α β

/-- Partial function realized by a right-sequential transducer. -/
def RevSeqFST.eval (R : RevSeqFST Q α β) (u : List α) : Option (List β) :=
  (R.core.eval u.reverse).map List.reverse

/-- Graph word relation of a right-sequential transducer. -/
def RevSeqFST.rel (R : RevSeqFST Q α β) : Set (List α × List β) :=
  {p | R.eval p.1 = some p.2}

/-- The relation of a right-sequential transducer is the reversal of its core `SeqFST` relation. -/
theorem RevSeqFST.rel_eq_relRev (R : RevSeqFST Q α β) : R.rel = relRev R.core.rel := by
  ext ⟨u, v⟩
  simp only [RevSeqFST.rel, RevSeqFST.eval, relRev, SeqFST.rel, Set.mem_ofPred_eq,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [List.reverse_reverse] using hw
  · intro h
    exact ⟨v.reverse, h, List.reverse_reverse v⟩

/-- Every finite-state right-sequential transducer realizes a rational relation. -/
theorem RevSeqFST.isRationalRel [Fintype Q] [Fintype α] (R : RevSeqFST Q α β) :
    IsRationalRel R.rel := by
  rw [R.rel_eq_relRev]
  exact isRationalRel_reverse R.core.isRationalRel

/-- Every right-sequential transducer defines a single-valued word relation. -/
theorem RevSeqFST.single_valued (R : RevSeqFST Q α β) {u : List α} {v₁ v₂ : List β}
    (h₁ : (u, v₁) ∈ R.rel) (h₂ : (u, v₂) ∈ R.rel) : v₁ = v₂ := by
  simp only [RevSeqFST.rel, Set.mem_ofPred_eq] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- An Elgot–Mezei bimachine (Schützenberger–Elgot–Mezei): a deterministic left automaton
`(startL, nextL)`, a deterministic right automaton `(startR, nextR)` scanning from right to left,
an output map `out qₗ a qᵣ` determined by the left prefix state, current symbol, and right
suffix state, and a left-state acceptance predicate `acceptL` for domain restriction. -/
structure Bimachine (Qₗ Qᵣ α β : Type) where
  -- Initial state of the left-to-right automaton.
  startL : Qₗ
  -- Transition function of the left-to-right automaton.
  nextL : Qₗ → α → Qₗ
  -- Initial state of the right-to-left automaton.
  startR : Qᵣ
  -- Transition function of the right-to-left automaton.
  nextR : Qᵣ → α → Qᵣ
  -- Output word emitted at each position from left context, symbol, and right context.
  out : Qₗ → α → Qᵣ → List β
  -- Regular domain acceptance predicate on the final left state.
  acceptL : Qₗ → Bool

/-- Evaluates the left automaton of a bimachine from state `qₗ` on word `u`. -/
def Bimachine.runL (B : Bimachine Qₗ Qᵣ α β) : Qₗ → List α → Qₗ
  | qₗ, [] => qₗ
  | qₗ, a :: u => B.runL (B.nextL qₗ a) u

/-- Evaluates the right automaton of a bimachine from state `qᵣ` on reversed word `u`. -/
def Bimachine.runR (B : Bimachine Qₗ Qᵣ α β) : Qᵣ → List α → Qᵣ
  | qᵣ, [] => qᵣ
  | qᵣ, a :: u => B.nextR (B.runR qᵣ u) a

/-- Evaluates the bimachine output body from left state `qₗ` over remaining input `u`. -/
def Bimachine.evalBody (B : Bimachine Qₗ Qᵣ α β) : Qₗ → List α → List β
  | _, [] => []
  | qₗ, a :: u => B.out qₗ a (B.runR B.startR u) ++ B.evalBody (B.nextL qₗ a) u

/-- Partial function realized by a bimachine `B`. -/
def Bimachine.eval (B : Bimachine Qₗ Qᵣ α β) (u : List α) : Option (List β) :=
  if B.acceptL (B.runL B.startL u) then some (B.evalBody B.startL u) else none

/-- Graph word relation of a bimachine `B`. -/
def Bimachine.rel (B : Bimachine Qₗ Qᵣ α β) : Set (List α × List β) :=
  {p | B.eval p.1 = some p.2}

/-- Left-sequential factor of a bimachine `B`: scans left-to-right annotating every symbol `a`
with the current left state `qₗ`, and accepts iff `B.acceptL` holds on the final left state. -/
def bimachineLeft (B : Bimachine Qₗ Qᵣ α β) : SeqFST Qₗ α (Qₗ × α) where
  start := B.startL
  next := B.nextL
  emit qₗ a := [(qₗ, a)]
  terminal qₗ := if B.acceptL qₗ then some [] else none

/-- Right-sequential factor of a bimachine `B`: scans the left-annotated stream from right to
left, tracking the right state `qᵣ` and emitting `(B.out qₗ a qᵣ).reverse`. -/
def bimachineRight (B : Bimachine Qₗ Qᵣ α β) : RevSeqFST Qᵣ (Qₗ × α) β where
  core :=
    { start := B.startR
      next := fun qᵣ p => B.nextR qᵣ p.2
      emit := fun qᵣ p => (B.out p.1 p.2 qᵣ).reverse
      terminal := fun _ => some [] }

private theorem bimachineLeft_evalState (B : Bimachine Qₗ Qᵣ α β) (qₗ : Qₗ) (u : List α) :
    (bimachineLeft B).evalState qₗ u = B.runL qₗ u := by
  induction u generalizing qₗ with
  | nil => rfl
  | cons a u ih => exact ih (B.nextL qₗ a)

private theorem bimachineRight_core_evalState (B : Bimachine Qₗ Qᵣ α β) (qₗ : Qₗ) (u : List α) :
    (bimachineRight B).core.evalState B.startR ((bimachineLeft B).evalOut qₗ u).reverse =
      B.runR B.startR u := by
  induction u generalizing qₗ with
  | nil => rfl
  | cons a u ih =>
      have hcons : (bimachineLeft B).evalOut qₗ (a :: u) =
          (qₗ, a) :: (bimachineLeft B).evalOut (B.nextL qₗ a) u := rfl
      rw [hcons, List.reverse_cons, SeqFST.evalState_append, ih (B.nextL qₗ a)]
      rfl

private theorem bimachineRight_core_evalOut (B : Bimachine Qₗ Qᵣ α β) (qₗ : Qₗ) (u : List α) :
    (bimachineRight B).core.evalOut B.startR ((bimachineLeft B).evalOut qₗ u).reverse =
      (B.evalBody qₗ u).reverse := by
  induction u generalizing qₗ with
  | nil => rfl
  | cons a u ih =>
      have hcons : (bimachineLeft B).evalOut qₗ (a :: u) =
          (qₗ, a) :: (bimachineLeft B).evalOut (B.nextL qₗ a) u := rfl
      rw [hcons, List.reverse_cons, SeqFST.evalOut_append, ih (B.nextL qₗ a),
        bimachineRight_core_evalState]
      simp [bimachineRight, SeqFST.evalOut, Bimachine.evalBody, List.reverse_append]

/-- **Elgot–Mezei Left-Right Sequential Decomposition (`em65_bimachine_left_right_seq_decomp`):**
Every bimachine map factors cleanly as the composition of a deterministic left-sequential
transducer `bimachineLeft B` followed by a deterministic right-sequential transducer
`bimachineRight B`. -/
theorem em65_bimachine_left_right_seq_decomp (B : Bimachine Qₗ Qᵣ α β) (u : List α) :
    B.eval u = ((bimachineLeft B).eval u).bind (bimachineRight B).eval := by
  simp only [Bimachine.eval, SeqFST.eval, bimachineLeft_evalState]
  cases hacc : B.acceptL (B.runL B.startL u) with
  | false =>
      simp [bimachineLeft, hacc]
  | true =>
      simp only [bimachineLeft, hacc, ↓reduceIte, Option.map_some, List.append_nil,
        Option.bind_some, RevSeqFST.eval, SeqFST.eval]
      change some (B.evalBody B.startL u) =
        ((some [] : Option (List β)).map
          ((bimachineRight B).core.evalOut B.startR
            ((bimachineLeft B).evalOut B.startL u).reverse ++ ·)).map List.reverse
      rw [bimachineRight_core_evalOut]
      simp

/-- Relational form of Elgot–Mezei's Left-Right Sequential Decomposition. -/
theorem em65_bimachine_rel_eq_comp (B : Bimachine Qₗ Qᵣ α β) :
    B.rel = relComp (bimachineLeft B).rel (bimachineRight B).rel := by
  ext ⟨u, v⟩
  simp only [Bimachine.rel, relComp, SeqFST.rel, RevSeqFST.rel, Set.mem_ofPred_eq,
    em65_bimachine_left_right_seq_decomp, Option.bind_eq_some_iff]

/-- Every finite-state bimachine over a finite input alphabet realizes a rational relation,
via `em65_bimachine_rel_eq_comp` and `em65_composition_rational`. -/
theorem Bimachine.isRationalRel [Fintype Qₗ] [Fintype Qᵣ] [Fintype α] (B : Bimachine Qₗ Qᵣ α β) :
    IsRationalRel B.rel := by
  rw [em65_bimachine_rel_eq_comp]
  exact em65_composition_rational (bimachineLeft B).isRationalRel (bimachineRight B).isRationalRel

/-- Every bimachine defines a single-valued (functional) word relation. -/
theorem Bimachine.single_valued (B : Bimachine Qₗ Qᵣ α β) {u : List α} {v₁ v₂ : List β}
    (h₁ : (u, v₁) ∈ B.rel) (h₂ : (u, v₂) ∈ B.rel) : v₁ = v₂ := by
  simp only [Bimachine.rel, Set.mem_ofPred_eq] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- Every Mealy (length-uniform-terminal, i.e., `terminal q = some []` or `none`) sequential
transducer embeds directly as a bimachine with trivial one-state right automaton `Unit`. -/
def seqMealyToBimachine (T : SeqFST Q α β) : Bimachine Q Unit α β where
  startL := T.start
  nextL := T.next
  startR := ()
  nextR _ _ := ()
  out q a _ := T.emit q a
  acceptL q := (T.terminal q).isSome

/-- When every accepting state of `T` has empty terminal suffix (`terminal q = some []`),
`seqMealyToBimachine T` realizes the exact same partial function as `T`. -/
theorem seqMealyToBimachine_eval (T : SeqFST Q α β)
    (hTerm : ∀ q : Q, T.terminal q = none ∨ T.terminal q = some []) (u : List α) :
    (seqMealyToBimachine T).eval u = T.eval u := by
  have hbody : ∀ (q : Q) (w : List α), (seqMealyToBimachine T).evalBody q w = T.evalOut q w := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
        show T.emit q a ++ (seqMealyToBimachine T).evalBody (T.next q a) w =
          T.emit q a ++ T.evalOut (T.next q a) w
        rw [ih (T.next q a)]
  have hrunL : ∀ (q : Q) (w : List α), (seqMealyToBimachine T).runL q w = T.evalState q w := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => exact ih (T.next q a)
  simp only [Bimachine.eval, SeqFST.eval, hrunL, hbody]
  rcases hTerm (T.evalState T.start u) with hnone | hsome
  · simp [seqMealyToBimachine, hnone]
  · simp [seqMealyToBimachine, hsome]

end SequentialTransducers

end PNP.EM65CompositionAndNivatCore
