/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResXorLinearAlgebraCore
import PNP.BlackboardProofSpaceCore

/-!
# Extensible Formulas in `Res(⊕)`, Blackboard Proof Space, & `PHP_n^m` Bounds (`GOR '24` §3)

Formalizes the combinatorial `m`-extensibility framework of Gryaznov, Ovcharov, and Riazanov
(*ACM Trans. Comput. Theory*, 2024, `doi:10.1145/3675415`; full preprint `arXiv:2404.08370v2`,
`doi:10.48550/arXiv.2404.08370`, Section 3):

1. **Blackboard `Res(⊕)` Proof Space (`Section 1`):**
   - Defines deduplicated clause sets `linClauseSet`, configuration clause space
     `cfgResXorClauseSpace` (mirroring `BlackboardProofSpaceCore.cfgResClauseSpace`), and total
     literal space `cfgResXorTotalSpace`.
   - Defines both computable certificate-checked blackboard parity resolution `ResXorSpaceProof`
     (with `resXorSpace_sound`, `resXorSpace_to_dagResXor`, `resXorSpace_p_simulates_resSpace`,
     and `0`-space variable zero-restriction `resXorSpace_zeroRestrict`) and general semantic-rule
     blackboard parity resolution `ResXorSemSpaceProof` (`resXorSemSpace_sound`,
     `resXorSpace_to_semSpace`, and `resXorSemSpace_zeroRestrict`).

2. **`𝔽₂` Kernel & Solution-Counting Utilities (`Section 2`):**
   - Self-contained RREF-based underdetermined solver `f2_exists_nonzero_hom_of_lt` and
     `f2_exists_distinct_sol_of_lt` built directly on `ResXorLinearAlgebraCore.{homRREF,
     rref_sols_length, f2Dim_cons_le}` (`0` external linear-algebra axioms).

3. **`m`-Extensibility Engine (`Section 3`, `Thms 3.1–3.2`):**
   - Defines `IsFProper` and `IsMExtensible phi F m`.
   - Proves unconditional `2 ^ m` tree-like size/leaf lower bounds (`extensible_treeResXor_lb`,
     `Thm 3.1`) via Prover–Delayer coin games (together with a bridge to
     `ResXorLinearAlgebraCore.prover_delayer_treeResXor_lb`), and unconditional `m` clause-space
     lower bounds (`extensible_resXorSemSpace_lb`, `extensible_resXorSpace_lb`, `Thm 3.2`)
     holding even against semantic weakening rules.

4. **Weak Pigeonhole Principle `PHP_n^m` (`Section 4`, `Lem 3.3`, `Thm 3.4`):**
   - Defines `phpMN_CNF m n` (generalizing `PigeonholeTreeResolution.phpCNF n`), proves the
     `k ≤ n - 1`-hardened `(n - 1)`-extensibility lemma w.r.t. `phpMNHolesCNF m n`
     (`phpMN_extensible`, `Lem 3.3`), derives `2 ^ (n - 1)` tree-size and `n - 1` clause-space
     lower bounds (`phpMN_treeResXor_and_space_lb`, `Thm 3.4`), and pairs them with a
     constructive `n + 3` blackboard space upper bound on `phpCNF n` and `phpMN_CNF m n`
     (`phpCNF_resXorSpace_ub`, `phpMN_resXorSpace_ub`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ResXorExtensibleSpaceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.BlackboardProofSpaceCore
open PNP.ResXorLinearAlgebraCore

/-! ## Section 1: Blackboard `Res(⊕)` Proof Space & Zero-Restrictions -/

section BlackboardResXorSpace

private theorem foldl_max_le_of_init_and_all {α : Type*} (f : α → Nat) (xs : List α)
    (init bound : Nat) (hinit : init ≤ bound) (hall : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun m x => max m (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      apply ih (max init (f x))
      · exact max_le hinit (hall x List.mem_cons_self)
      · exact fun y hy => hall y (List.mem_cons_of_mem x hy)

private theorem init_le_foldl_max {α : Type*} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun m x => max m (f x)) init := by
  induction xs generalizing init with
  | nil => exact le_refl _
  | cons x xs ih =>
      exact le_trans (le_max_left init (f x)) (ih (max init (f x)))

private theorem mem_le_foldl_max {α : Type*} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun m x => max m (f x)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right init (f x)) (init_le_foldl_max f ys (max init (f x)))
      · exact ih hmem (max init (f y))

/-- Normalize a `LinClause n` to a deduplicated `Finset (LinLit n)` for clause-space counting. -/
def linClauseSet {n : Nat} (C : LinClause n) : Finset (LinLit n) :=
  C.toFinset

/-- Distinct linear-clause count of a `Res(⊕)` blackboard configuration `cfg`. -/
def cfgResXorClauseSpace {n : Nat} (cfg : List (LinClause n)) : Nat :=
  (cfg.map linClauseSet).toFinset.card

/-- Total literal space of a `Res(⊕)` blackboard configuration `cfg`:
sum of deduplicated literal counts across distinct linear clauses in `cfg`. -/
def cfgResXorTotalSpace {n : Nat} (cfg : List (LinClause n)) : Nat :=
  ∑ s ∈ (cfg.map linClauseSet).toFinset, s.card

/-- `cfgResXorClauseSpace cfg` is always at most `cfg.length`. -/
theorem cfgResXorClauseSpace_le_length {n : Nat} (cfg : List (LinClause n)) :
    cfgResXorClauseSpace cfg ≤ cfg.length := by
  dsimp only [cfgResXorClauseSpace]
  calc
    (cfg.map linClauseSet).toFinset.card ≤ (cfg.map linClauseSet).length :=
      List.toFinset_card_le _
    _ = cfg.length := List.length_map _

/-- `cfgResXorClauseSpace` is monotone under subset inclusion of configurations. -/
theorem cfgResXorClauseSpace_le_of_subset {n : Nat} {cfg₁ cfg₂ : List (LinClause n)}
    (hsub : ∀ C ∈ cfg₁, C ∈ cfg₂) :
    cfgResXorClauseSpace cfg₁ ≤ cfgResXorClauseSpace cfg₂ := by
  apply Finset.card_le_card
  intro s hs
  rw [List.mem_toFinset, List.mem_map] at hs ⊢
  obtain ⟨C, hC, rfl⟩ := hs
  exact ⟨C, hsub C hC, rfl⟩

/-- `cfgResXorClauseSpace` is invariant under list-membership equivalence. -/
theorem cfgResXorClauseSpace_congr_set {n : Nat} {cfg₁ cfg₂ : List (LinClause n)}
    (hmap : ∀ C ∈ cfg₁, ∃ D ∈ cfg₂, linClauseSet C = linClauseSet D)
    (hmap2 : ∀ D ∈ cfg₂, ∃ C ∈ cfg₁, linClauseSet D = linClauseSet C) :
    cfgResXorClauseSpace cfg₁ = cfgResXorClauseSpace cfg₂ := by
  dsimp only [cfgResXorClauseSpace]
  have heq : (cfg₁.map linClauseSet).toFinset = (cfg₂.map linClauseSet).toFinset := by
    ext s
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨D, hD, hCD⟩ := hmap C hC
      exact ⟨D, hD, hCD.symm⟩
    · rintro ⟨D, hD, rfl⟩
      obtain ⟨C, hC, hDC⟩ := hmap2 D hD
      exact ⟨C, hC, hDC.symm⟩
  rw [heq]

/-- Appending one clause increases `cfgResXorClauseSpace` by at most `1`. -/
theorem cfgResXorClauseSpace_append_singleton_le {n : Nat} (cfg : List (LinClause n))
    (C : LinClause n) :
    cfgResXorClauseSpace (cfg ++ [C]) ≤ cfgResXorClauseSpace cfg + 1 := by
  dsimp only [cfgResXorClauseSpace]
  have hsub : ((cfg ++ [C]).map linClauseSet).toFinset ⊆
      insert (linClauseSet C) (cfg.map linClauseSet).toFinset := by
    intro s hs
    rw [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨D, hD, rfl⟩ := hs
    rcases List.mem_append.mp hD with h1 | h2
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨D, h1, rfl⟩))
    · rcases List.mem_singleton.mp h2 with rfl
      exact Finset.mem_insert_self _ _
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- `cfgResXorClauseSpace cfg ≤ cfgResXorTotalSpace cfg + 1`. -/
theorem cfgResXorClauseSpace_le_total_add_one {n : Nat} (cfg : List (LinClause n)) :
    cfgResXorClauseSpace cfg ≤ cfgResXorTotalSpace cfg + 1 := by
  classical
  dsimp only [cfgResXorClauseSpace, cfgResXorTotalSpace]
  let S := (cfg.map linClauseSet).toFinset
  change S.card ≤ (∑ s ∈ S, s.card) + 1
  have hpart : S.card ≤ (S.erase ∅).card + 1 := by
    by_cases h0 : (∅ : Finset (LinLit n)) ∈ S
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨∅, h0⟩
      rw [Finset.card_erase_of_mem h0]; omega
    · rw [Finset.erase_eq_of_notMem h0]; omega
  have hsum : (S.erase ∅).card ≤ ∑ s ∈ S, s.card := by
    have h1 : (S.erase ∅).card = ∑ _ ∈ S.erase ∅, 1 := by simp
    rw [h1]
    calc
      ∑ _ ∈ S.erase ∅, 1 ≤ ∑ s ∈ S.erase ∅, s.card := by
        apply Finset.sum_le_sum
        intro s hs
        exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs))
      _ ≤ ∑ s ∈ S, s.card := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  omega

/-- A single configuration transition step in certified blackboard `Res(⊕)`. -/
inductive ResXorSpaceStep (n : Nat) where
  | axiomClause (C : Clause n)
  | taut (C S : LinClause n)
  | weaken (idx : Nat) (C : LinClause n) (W : List (LinLit n × LinClause n))
  | resolve (l : LinLit n) (iL iR : Nat) (C : LinClause n)
  | erase (keep : List Nat)
  deriving DecidableEq

/-- Apply a `ResXorSpaceStep` to a linear-clause configuration `cfg`. -/
def ResXorSpaceStep.next {n : Nat} (cfg : List (LinClause n)) :
    ResXorSpaceStep n → List (LinClause n)
  | .axiomClause C => cfg ++ [clauseToLinClause C]
  | .taut C _ => cfg ++ [C]
  | .weaken _ C _ => cfg ++ [C]
  | .resolve _ _ _ C => cfg ++ [C]
  | .erase keep => keep.map (fun i => cfg.getD i [])

/-- Computable validity predicate for a single `ResXorSpaceStep`. -/
def ResXorSpaceStep.isValid {n : Nat} (cnf : CNF n) (cfg : List (LinClause n)) :
    ResXorSpaceStep n → Bool
  | .axiomClause C => decide (C ∈ cnf)
  | .taut C S => isLinTautCert C S
  | .weaken idx C W =>
      match cfg[idx]? with
      | none => false
      | some C₀ => isLinWeakenCert C₀ C W
  | .resolve l iL iR C =>
      match cfg[iL]?, cfg[iR]? with
      | some C₁, some C₂ =>
          decide (l ∈ C₁) && decide (l.neg ∈ C₂) &&
          C₁.all (fun e => decide (e = l) || decide (e ∈ C)) &&
          C₂.all (fun e => decide (e = l.neg) || decide (e ∈ C))
      | _, _ => false
  | .erase keep => decide (keep.Nodup) && keep.all (fun i => decide (i < cfg.length))

/-- Final configuration reached after executing `steps` from `cfg`. -/
def resXorSpaceRun {n : Nat} (cfg : List (LinClause n)) :
    List (ResXorSpaceStep n) → List (LinClause n)
  | [] => cfg
  | s :: ss => resXorSpaceRun (s.next cfg) ss

/-- List of all blackboard configurations visited along `steps` starting at `cfg`. -/
def resXorSpaceTrace {n : Nat} (cfg : List (LinClause n)) :
    List (ResXorSpaceStep n) → List (List (LinClause n))
  | [] => [cfg]
  | s :: ss => cfg :: resXorSpaceTrace (s.next cfg) ss

/-- Sequential validity checker for a list of `ResXorSpaceStep`s. -/
def resXorSpaceValid {n : Nat} (cnf : CNF n) (cfg : List (LinClause n)) :
    List (ResXorSpaceStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf cfg && resXorSpaceValid cnf (s.next cfg) ss

/-- `resXorSpaceRun` distributes over step concatenation. -/
theorem resXorSpaceRun_append {n : Nat} (cfg : List (LinClause n))
    (s₁ s₂ : List (ResXorSpaceStep n)) :
    resXorSpaceRun cfg (s₁ ++ s₂) = resXorSpaceRun (resXorSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, resXorSpaceRun, ih]

/-- `resXorSpaceValid` splits across step concatenation. -/
theorem resXorSpaceValid_append {n : Nat} (cnf : CNF n) (cfg : List (LinClause n))
    (s₁ s₂ : List (ResXorSpaceStep n)) :
    resXorSpaceValid cnf cfg (s₁ ++ s₂) =
      (resXorSpaceValid cnf cfg s₁ && resXorSpaceValid cnf (resXorSpaceRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, resXorSpaceValid, resXorSpaceRun, ih, Bool.and_assoc]

/-- Splitting `resXorSpaceTrace` along `s₁ ++ s₂`. -/
theorem mem_resXorSpaceTrace_append {n : Nat} (cfg : List (LinClause n))
    (s₁ s₂ : List (ResXorSpaceStep n)) {m : List (LinClause n)}
    (hm : m ∈ resXorSpaceTrace cfg (s₁ ++ s₂)) :
    m ∈ resXorSpaceTrace cfg s₁ ∨ m ∈ resXorSpaceTrace (resXorSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, resXorSpaceTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Maximum clause space attained along `resXorSpaceTrace cfg ss`. -/
def resXorTraceClauseSpace {n : Nat} (cfg : List (LinClause n))
    (ss : List (ResXorSpaceStep n)) : Nat :=
  (resXorSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgResXorClauseSpace m)) 0

/-- Maximum total literal space attained along `resXorSpaceTrace cfg ss`. -/
def resXorTraceTotalSpace {n : Nat} (cfg : List (LinClause n))
    (ss : List (ResXorSpaceStep n)) : Nat :=
  (resXorSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgResXorTotalSpace m)) 0

/-- Bound `resXorTraceClauseSpace` uniformly across all trace configurations. -/
theorem resXorTraceClauseSpace_le {n : Nat} (cfg : List (LinClause n))
    (ss : List (ResXorSpaceStep n)) (B : Nat)
    (h : ∀ m ∈ resXorSpaceTrace cfg ss, cfgResXorClauseSpace m ≤ B) :
    resXorTraceClauseSpace cfg ss ≤ B :=
  foldl_max_le_of_init_and_all cfgResXorClauseSpace (resXorSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Composition bound for `resXorTraceClauseSpace` along `s₁ ++ s₂`. -/
theorem resXorTraceClauseSpace_append_le {n : Nat} (cfg : List (LinClause n))
    (s₁ s₂ : List (ResXorSpaceStep n)) {B : Nat}
    (h1 : resXorTraceClauseSpace cfg s₁ ≤ B)
    (h2 : resXorTraceClauseSpace (resXorSpaceRun cfg s₁) s₂ ≤ B) :
    resXorTraceClauseSpace cfg (s₁ ++ s₂) ≤ B := by
  apply resXorTraceClauseSpace_le
  intro m hm
  rcases mem_resXorSpaceTrace_append cfg s₁ s₂ hm with hL | hR
  · exact le_trans (mem_le_foldl_max cfgResXorClauseSpace hL 0) h1
  · exact le_trans (mem_le_foldl_max cfgResXorClauseSpace hR 0) h2

/-- Certified blackboard `Res(⊕)` refutation of `cnf` starting from `𝕄₀ = []`. -/
structure ResXorSpaceProof {n : Nat} (cnf : CNF n) where
  steps : List (ResXorSpaceStep n)
  valid : resXorSpaceValid cnf [] steps = true
  derives_nil : [] ∈ resXorSpaceRun [] steps

/-- Clause space of a `ResXorSpaceProof` (`max_t |𝕄_t|`). -/
def resXorClauseSpace {n : Nat} {cnf : CNF n} (π : ResXorSpaceProof cnf) : Nat :=
  resXorTraceClauseSpace [] π.steps

/-- Total literal space of a `ResXorSpaceProof`. -/
def resXorTotalSpace {n : Nat} {cnf : CNF n} (π : ResXorSpaceProof cnf) : Nat :=
  resXorTraceTotalSpace [] π.steps

/-- Every configuration in the trace of `π` has clause space `≤ resXorClauseSpace π`. -/
theorem cfgResXorClauseSpace_le_resXorClauseSpace {n : Nat} {cnf : CNF n}
    (π : ResXorSpaceProof cnf) {m : List (LinClause n)}
    (hm : m ∈ resXorSpaceTrace [] π.steps) :
    cfgResXorClauseSpace m ≤ resXorClauseSpace π :=
  mem_le_foldl_max cfgResXorClauseSpace hm 0

/-- Every `ResXorSpaceProof` has clause space at least `1` (since `[]` is in the final config). -/
theorem one_le_resXorClauseSpace {n : Nat} {cnf : CNF n} (π : ResXorSpaceProof cnf) :
    1 ≤ resXorClauseSpace π := by
  have hmem_run : resXorSpaceRun [] π.steps ∈ resXorSpaceTrace [] π.steps := by
    suffices h : ∀ (cfg : List (LinClause n)) (ss : List (ResXorSpaceStep n)),
        resXorSpaceRun cfg ss ∈ resXorSpaceTrace cfg ss from h [] π.steps
    intro cfg ss
    induction ss generalizing cfg with
    | nil => exact List.mem_cons_self
    | cons s rest ih => exact List.mem_cons_of_mem _ (ih (s.next cfg))
  have hle := cfgResXorClauseSpace_le_resXorClauseSpace π hmem_run
  have hpos : 1 ≤ cfgResXorClauseSpace (resXorSpaceRun [] π.steps) := by
    dsimp only [cfgResXorClauseSpace]
    exact Finset.card_pos.mpr ⟨linClauseSet [],
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩)⟩
  omega

/-- Soundness of a single `ResXorSpaceStep`. -/
theorem resXorSpaceStep_sound {n : Nat} {cnf : CNF n} {cfg : List (LinClause n)}
    {s : ResXorSpaceStep n} (hs : s.isValid cnf cfg = true) {a : F2Vec n}
    (ha : cnf.eval a = true) (hcfg : ∀ C ∈ cfg, C.eval a = true) :
    ∀ C ∈ s.next cfg, C.eval a = true := by
  intro C hC
  cases s with
  | axiomClause C₀ =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        rw [eval_clauseToLinClause]
        exact (CNF.eval_eq_true_iff cnf a).mp ha C₀ (of_decide_eq_true hs)
  | taut C₀ S =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        exact isLinTautCert_sound hs a
  | weaken idx C₀ W =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        dsimp only [ResXorSpaceStep.isValid] at hs
        cases hget : cfg[idx]? with
        | none => rw [hget] at hs; cases hs
        | some D =>
            rw [hget] at hs
            exact isLinWeakenCert_sound hs (hcfg D (List.mem_of_getElem? hget))
  | resolve l iL iR C₀ =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        dsimp only [ResXorSpaceStep.isValid] at hs
        cases hL : cfg[iL]? with
        | none => rw [hL] at hs; cases hs
        | some C₁ =>
            cases hR : cfg[iR]? with
            | none => rw [hL, hR] at hs; cases hs
            | some C₂ =>
                rw [hL, hR] at hs
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true] at hs
                obtain ⟨⟨⟨_, _⟩, h1⟩, h2⟩ := hs
                have hC1 := hcfg C₁ (List.mem_of_getElem? hL)
                have hC2 := hcfg C₂ (List.mem_of_getElem? hR)
                cases hl : l.eval a with
                | false =>
                    obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp hC1
                    rcases h1 e he1 with rfl | heC
                    · rw [hl] at hea; cases hea
                    · exact List.any_eq_true.mpr ⟨e, heC, hea⟩
                | true =>
                    obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp hC2
                    rcases h2 e he2 with rfl | heC
                    · rw [LinLit.eval_neg, hl] at hea; cases hea
                    · exact List.any_eq_true.mpr ⟨e, heC, hea⟩
  | erase keep =>
      dsimp only [ResXorSpaceStep.isValid] at hs
      obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp hs
      dsimp only [ResXorSpaceStep.next] at hC
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
      have hlt : i < cfg.length := of_decide_eq_true (List.all_eq_true.mp hall i hi)
      rw [bbGetD_eq_getElem cfg hlt []]
      exact hcfg _ (List.getElem_mem hlt)

/-- Soundness of `ResXorSpaceProof`: every refutation witnesses `cnf.Unsatisfiable`. -/
theorem resXorSpace_sound {n : Nat} {cnf : CNF n} (π : ResXorSpaceProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hrun : ∀ (cfg : List (LinClause n)) (ss : List (ResXorSpaceStep n)),
          resXorSpaceValid cnf cfg ss = true →
          (∀ C ∈ cfg, C.eval a = true) →
          ∀ C ∈ resXorSpaceRun cfg ss, C.eval a = true := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ hcfg C hC; exact hcfg C hC
        | cons s ss ih =>
            intro hval hcfg C hC
            obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
            exact ih (s.next cfg) hrest (resXorSpaceStep_sound hs ha hcfg) C hC
      have hnil := hrun [] π.steps π.valid (fun _ h => by cases h) [] π.derives_nil
      cases hnil

private def resXorInv {n : Nat} (cfg dagPrev : List (LinClause n)) (idxMap : List Nat) : Prop :=
  idxMap.length = cfg.length ∧
  ∀ k : Nat, k < cfg.length →
    idxMap.getD k 0 < dagPrev.length ∧ dagPrev.getD (idxMap.getD k 0) [] = cfg.getD k []

private theorem resXorInv_append_step {n : Nat} {cfg dagPrev : List (LinClause n)}
    {idxMap : List Nat} (hinv : resXorInv cfg dagPrev idxMap) (sDAG : DAGResXorStep n) :
    resXorInv (cfg ++ [sDAG.clause]) (dagPrev ++ [sDAG.clause])
      (idxMap ++ [dagPrev.length]) := by
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < cfg.length
  · have hstep := hinv.2 k hlt
    have hkMap : k < idxMap.length := hinv.1.symm ▸ hlt
    rw [bbGetD_append_left idxMap [dagPrev.length] hkMap 0]
    refine ⟨Nat.lt_of_lt_of_le hstep.1 (by simp), ?_⟩
    rw [bbGetD_append_left dagPrev [sDAG.clause] hstep.1 [],
      bbGetD_append_left cfg [sDAG.clause] hlt [], hstep.2]
  · have hkeq : k = cfg.length := by omega
    subst hkeq
    have hkMap : idxMap.length = cfg.length := hinv.1
    have hidx : (idxMap ++ [dagPrev.length]).getD cfg.length 0 = dagPrev.length := by
      rw [← hkMap]
      exact bbGetD_append_self idxMap dagPrev.length [] 0
    rw [hidx]
    refine ⟨by simp, ?_⟩
    rw [bbGetD_append_self dagPrev sDAG.clause [] [],
      bbGetD_append_self cfg sDAG.clause [] []]

private theorem resXorInv_erase {n : Nat} {cfg dagPrev : List (LinClause n)} {idxMap : List Nat}
    (hinv : resXorInv cfg dagPrev idxMap) (keep : List Nat)
    (hkeep : ∀ i ∈ keep, i < cfg.length) :
    resXorInv (keep.map fun i => cfg.getD i []) dagPrev (keep.map fun i => idxMap.getD i 0) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [List.length_map] at hk
  have hiLt := hkeep _ (List.getElem_mem hk)
  have hstep := hinv.2 (keep[k]'hk) hiLt
  have hmap1 : (keep.map fun i => idxMap.getD i 0).getD k 0 = idxMap.getD (keep[k]'hk) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  have hmap2 : (keep.map fun i => cfg.getD i []).getD k [] = cfg.getD (keep[k]'hk) [] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rw [hmap1, hmap2]
  exact hstep

private structure ResXorDAGOut (n : Nat) (cnf : CNF n)
    (cfg : List (LinClause n)) (ss : List (ResXorSpaceStep n)) (dagPrev : List (LinClause n)) where
  extra : List (DAGResXorStep n)
  valid : dagResXorStepsValid cnf dagPrev extra = true
  sizeLe : extra.length ≤ ss.length
  outMap : List Nat
  inv : resXorInv (resXorSpaceRun cfg ss) (dagPrev ++ extra.map DAGResXorStep.clause) outMap

private theorem dagResXorStepsValid_cons_clause {n : Nat} (cnf : CNF n)
    (prev : List (LinClause n)) (s : DAGResXorStep n) (ss : List (DAGResXorStep n)) :
    dagResXorStepsValid cnf prev (s :: ss) =
      (s.isValid cnf prev && dagResXorStepsValid cnf (prev ++ [s.clause]) ss) := rfl

private theorem resXorCompileAux_append {n : Nat} (prev : List (LinClause n))
    (s : DAGResXorStep n) (extra : List (DAGResXorStep n)) :
    (prev ++ [s.clause]) ++ extra.map DAGResXorStep.clause =
      prev ++ (s :: extra).map DAGResXorStep.clause := by
  simp [List.append_assoc]

private def resXorCompileAux {n : Nat} (cnf : CNF n) :
    ∀ (cfg : List (LinClause n)) (ss : List (ResXorSpaceStep n))
      (dagPrev : List (LinClause n)) (idxMap : List Nat),
      resXorInv cfg dagPrev idxMap →
      resXorSpaceValid cnf cfg ss = true →
      ResXorDAGOut n cnf cfg ss dagPrev
  | cfg, [], dagPrev, idxMap, hinv, _ =>
      { extra := []
        valid := rfl
        sizeLe := le_refl 0
        outMap := idxMap
        inv := by simpa [resXorSpaceRun, List.map_nil, List.append_nil] using hinv }
  | cfg, s :: ss, dagPrev, idxMap, hinv, hval =>
      let hvalParts := Bool.and_eq_true _ _ |>.mp hval
      let hs := hvalParts.1
      let hrest := hvalParts.2
      match hstep : s with
      | .axiomClause C =>
          let sDAG : DAGResXorStep n := .axiomClause C
          let hinv' := resXorInv_append_step hinv sDAG
          let tail := resXorCompileAux cnf (ResXorSpaceStep.next cfg (.axiomClause C)) ss
            (dagPrev ++ [sDAG.clause]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr
              ⟨by rw [hstep] at hs; exact hs, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := by rw [← resXorCompileAux_append]; exact tail.inv }
      | .taut C S =>
          let sDAG : DAGResXorStep n := .taut C S
          let hinv' := resXorInv_append_step hinv sDAG
          let tail := resXorCompileAux cnf (ResXorSpaceStep.next cfg (.taut C S)) ss
            (dagPrev ++ [sDAG.clause]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr
              ⟨by rw [hstep] at hs; exact hs, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := by rw [← resXorCompileAux_append]; exact tail.inv }
      | .weaken idx C W =>
          let hs' : (ResXorSpaceStep.weaken idx C W).isValid cnf cfg = true := hstep ▸ hs
          let hkOpt : ∃ (hidx : idx < cfg.length),
              isLinWeakenCert (cfg[idx]'hidx) C W = true := by
            dsimp only [ResXorSpaceStep.isValid] at hs'
            cases hq : cfg[idx]? with
            | none => rw [hq] at hs'; cases hs'
            | some C₀ =>
                rw [hq] at hs'
                have hlt : idx < cfg.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq
                  cases hq
                have hC₀ : cfg[idx]'hlt = C₀ :=
                  Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hq)
                exact ⟨hlt, hC₀ ▸ hs'⟩
          let hidx := hkOpt.choose
          let hw := hkOpt.choose_spec
          let hmapped := hinv.2 idx hidx
          let mIdx := idxMap.getD idx 0
          let sDAG : DAGResXorStep n := .weaken mIdx C W
          let hinv' := resXorInv_append_step hinv sDAG
          let tail := resXorCompileAux cnf (ResXorSpaceStep.next cfg (.weaken idx C W)) ss
            (dagPrev ++ [sDAG.clause]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          have hvalDAG : sDAG.isValid cnf dagPrev = true := by
            dsimp only [sDAG, DAGResXorStep.isValid]
            have hget : dagPrev[mIdx]? = some (cfg[idx]'hidx) := by
              rw [List.getElem?_eq_getElem hmapped.1,
                ← bbGetD_eq_getElem dagPrev hmapped.1 [],
                hmapped.2, bbGetD_eq_getElem cfg hidx []]
            rw [hget]; exact hw
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨hvalDAG, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := by rw [← resXorCompileAux_append]; exact tail.inv }
      | .resolve l iL iR C =>
          let hs' : (ResXorSpaceStep.resolve l iL iR C).isValid cnf cfg = true := hstep ▸ hs
          let hOpt : ∃ (hL : iL < cfg.length) (hR : iR < cfg.length),
              (decide (l ∈ cfg[iL]'hL) && decide (l.neg ∈ cfg[iR]'hR) &&
              (cfg[iL]'hL).all (fun e => decide (e = l) || decide (e ∈ C)) &&
              (cfg[iR]'hR).all (fun e => decide (e = l.neg) || decide (e ∈ C))) = true := by
            dsimp only [ResXorSpaceStep.isValid] at hs'
            cases hqL : cfg[iL]? with
            | none => rw [hqL] at hs'; cases hs'
            | some C₁ =>
                cases hqR : cfg[iR]? with
                | none => rw [hqL, hqR] at hs'; cases hs'
                | some C₂ =>
                    rw [hqL, hqR] at hs'
                    have hltL : iL < cfg.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hqL
                      cases hqL
                    have hltR : iR < cfg.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hqR
                      cases hqR
                    have hC₁ : cfg[iL]'hltL = C₁ :=
                      Option.some.inj ((List.getElem?_eq_getElem hltL).symm.trans hqL)
                    have hC₂ : cfg[iR]'hltR = C₂ :=
                      Option.some.inj ((List.getElem?_eq_getElem hltR).symm.trans hqR)
                    refine ⟨hltL, hltR, ?_⟩
                    rw [hC₁, hC₂]
                    exact hs'
          let hL := hOpt.choose
          let hR := hOpt.choose_spec.choose
          let hres := hOpt.choose_spec.choose_spec
          let mL := idxMap.getD iL 0
          let mR := idxMap.getD iR 0
          let sDAG : DAGResXorStep n := .resolve l mL mR C
          let hinv' := resXorInv_append_step hinv sDAG
          let tail := resXorCompileAux cnf (ResXorSpaceStep.next cfg (.resolve l iL iR C)) ss
            (dagPrev ++ [sDAG.clause]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          have hvalDAG : sDAG.isValid cnf dagPrev = true := by
            dsimp only [sDAG, DAGResXorStep.isValid]
            have hmL := hinv.2 iL hL
            have hmR := hinv.2 iR hR
            have hgetL : dagPrev[mL]? = some (cfg[iL]'hL) := by
              rw [List.getElem?_eq_getElem hmL.1, ← bbGetD_eq_getElem dagPrev hmL.1 [],
                hmL.2, bbGetD_eq_getElem cfg hL []]
            have hgetR : dagPrev[mR]? = some (cfg[iR]'hR) := by
              rw [List.getElem?_eq_getElem hmR.1, ← bbGetD_eq_getElem dagPrev hmR.1 [],
                hmR.2, bbGetD_eq_getElem cfg hR []]
            rw [hgetL, hgetR]; exact hres
          { extra := sDAG :: tail.extra
            valid := Bool.and_eq_true _ _ |>.mpr ⟨hvalDAG, tail.valid⟩
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := by rw [← resXorCompileAux_append]; exact tail.inv }
      | .erase keep =>
          let hs' : (ResXorSpaceStep.erase keep).isValid cnf cfg = true := hstep ▸ hs
          have hkeep : ∀ i ∈ keep, i < cfg.length := by
            intro i hi
            dsimp only [ResXorSpaceStep.isValid] at hs'
            have hall := (Bool.and_eq_true _ _ |>.mp hs').2
            exact of_decide_eq_true (List.all_eq_true.mp hall i hi)
          let hinv' := resXorInv_erase hinv keep hkeep
          let tail := resXorCompileAux cnf (ResXorSpaceStep.next cfg (.erase keep)) ss
            dagPrev (keep.map fun i => idxMap.getD i 0) hinv'
            (by simpa [hstep] using hrest)
          { extra := tail.extra
            valid := tail.valid
            sizeLe := Nat.le_trans tail.sizeLe (Nat.le_succ _)
            outMap := tail.outMap
            inv := tail.inv }

private theorem dagResXorStepsValid_append_local {n : Nat} (cnf : CNF n)
    (prev : List (LinClause n)) (s₁ s₂ : List (DAGResXorStep n)) :
    dagResXorStepsValid cnf prev (s₁ ++ s₂) =
      (dagResXorStepsValid cnf prev s₁ &&
        dagResXorStepsValid cnf (prev ++ s₁.map DAGResXorStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagResXorStepsValid]
  | cons s ss ih =>
      dsimp only [List.cons_append, dagResXorStepsValid, List.map_cons]
      rw [ih (prev ++ [s.clause]), ← Bool.and_assoc]
      simp [List.append_assoc]

/-- Compile any blackboard `ResXorSpaceProof cnf` into a `DAGResXorProof cnf` of size
`≤ π.steps.length + 1`. -/
noncomputable def resXorSpace_to_dagResXor {n : Nat} {cnf : CNF n} (π : ResXorSpaceProof cnf) :
    { δ : DAGResXorProof cnf // δ.size ≤ π.steps.length + 1 } := by
  let out := resXorCompileAux cnf [] π.steps [] [] ⟨rfl, fun _ hk => by cases hk⟩ π.valid
  have hnil := out.inv
  let runCfg := resXorSpaceRun [] π.steps
  have hmem := List.mem_iff_getElem.mp π.derives_nil
  let k := hmem.choose
  have hk : k < runCfg.length := hmem.choose_spec.1
  have hkEq : runCfg[k]'hk = [] := hmem.choose_spec.2
  have hspec := hnil.2 k hk
  let prev := out.extra.map DAGResXorStep.clause
  have hlenPrev : prev.length = out.extra.length := List.length_map _
  let finalIdx := out.outMap.getD k 0
  have hfinLt : finalIdx < prev.length := by
    simpa [prev, finalIdx, List.getD_eq_getElem?_getD] using hspec.1
  have hfinEq : prev[finalIdx]'hfinLt = [] := by
    have h1 := hspec.2
    rw [bbGetD_eq_getElem _ hk [], hkEq,
      bbGetD_eq_getElem _ (by simpa [prev, finalIdx, List.getD_eq_getElem?_getD] using hspec.1) []] at h1
    exact h1
  let finalStep : DAGResXorStep n := .weaken finalIdx [] []
  let steps := out.extra ++ [finalStep]
  have hvalFinal : finalStep.isValid cnf prev = true := by
    dsimp only [finalStep, DAGResXorStep.isValid]
    rw [List.getElem?_eq_getElem hfinLt, hfinEq]; rfl
  have hvalid : dagResXorStepsValid cnf [] steps = true := by
    rw [dagResXorStepsValid_append_local, Bool.and_eq_true]
    exact ⟨out.valid, Bool.and_eq_true _ _ |>.mpr ⟨hvalFinal, rfl⟩⟩
  have hne : steps ≠ [] := by simp [steps]
  have hlast : (steps.getLast hne).clause = [] := by
    have : steps.getLast hne = finalStep := List.getLast_append_right (List.cons_ne_nil _ _)
    rw [this]; rfl
  refine ⟨⟨steps, hvalid, hne, hlast⟩, ?_⟩
  dsimp only [DAGResXorProof.size, steps]
  rw [List.length_append, List.length_singleton]
  exact Nat.add_le_add_right out.sizeLe 1

private def resSpace_to_resXorSpace_aux {n : Nat} (cnf : CNF n) :
    ∀ (cfg : List (Clause n)) (ss : List (ResSpaceStep n)),
      resSpaceValid cnf cfg ss = true →
      { ss' : List (ResXorSpaceStep n) //
        resXorSpaceValid cnf (cfg.map clauseToLinClause) ss' = true ∧
        resXorSpaceRun (cfg.map clauseToLinClause) ss' =
          (resSpaceRun cfg ss).map clauseToLinClause ∧
        (resXorSpaceTrace (cfg.map clauseToLinClause) ss').map (List.map linClauseSet) =
          (resSpaceTrace cfg ss).map (fun m => m.map (fun C => (clauseToLinClause C).toFinset)) }
  | cfg, [], _ =>
      ⟨[], rfl, rfl, by simp [resXorSpaceTrace, resSpaceTrace, linClauseSet]⟩
  | cfg, s :: rest, hval => by
      have hsplit : s.isValid cnf cfg = true ∧ resSpaceValid cnf (s.next cfg) rest = true :=
        Bool.and_eq_true_iff.mp hval
      let hs := hsplit.1
      let hrest := hsplit.2
      let stepPair : { s' : ResXorSpaceStep n //
          s'.isValid cnf (cfg.map clauseToLinClause) = true ∧
          s'.next (cfg.map clauseToLinClause) = (s.next cfg).map clauseToLinClause } := by
        cases s with
        | axiomClause C =>
            exact ⟨.axiomClause C, hs, by simp [ResXorSpaceStep.next, ResSpaceStep.next]⟩
        | weaken idx C =>
            cases hget : cfg[idx]? with
            | none =>
                exfalso
                dsimp only [ResSpaceStep.isValid] at hs
                rw [hget] at hs; cases hs
            | some C₀ =>
                refine ⟨.weaken idx (clauseToLinClause C) (subsetWeakenCert (clauseToLinClause C₀)),
                  ?_, by simp [ResXorSpaceStep.next, ResSpaceStep.next]⟩
                dsimp only [ResSpaceStep.isValid] at hs
                rw [hget] at hs
                dsimp only [ResXorSpaceStep.isValid]
                rw [List.getElem?_map, hget]
                refine isLinWeakenCert_subset fun e he => ?_
                obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
                exact List.mem_map.mpr ⟨l, of_decide_eq_true (List.all_eq_true.mp hs l hl), rfl⟩
        | resolve v iL iR C =>
            cases hL : cfg[iL]? with
            | none =>
                exfalso
                dsimp only [ResSpaceStep.isValid] at hs
                rw [hL] at hs; cases hs
            | some C₁ =>
                cases hR : cfg[iR]? with
                | none =>
                    exfalso
                    dsimp only [ResSpaceStep.isValid] at hs
                    rw [hL, hR] at hs; cases hs
                | some C₂ =>
                    refine ⟨.resolve (litToLinLit ⟨v, true⟩) iL iR (clauseToLinClause C),
                      ?_, by simp [ResXorSpaceStep.next, ResSpaceStep.next]⟩
                    dsimp only [ResSpaceStep.isValid] at hs
                    rw [hL, hR] at hs
                    obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hs
                    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
                    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
                    dsimp only [ResXorSpaceStep.isValid]
                    rw [List.getElem?_map, hL, List.getElem?_map, hR]
                    have hneg : (litToLinLit ⟨v, true⟩).neg = litToLinLit ⟨v, false⟩ := rfl
                    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
                      ⟨decide_eq_true (List.mem_map.mpr ⟨⟨v, true⟩, of_decide_eq_true h1, rfl⟩),
                       decide_eq_true (hneg ▸ List.mem_map.mpr ⟨⟨v, false⟩, of_decide_eq_true h2, rfl⟩)⟩,
                      List.all_eq_true.mpr fun e he => ?_⟩,
                      List.all_eq_true.mpr fun e he => ?_⟩
                    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
                      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h3 l hl) with heq | hm
                      · exact Bool.or_eq_true_iff.mpr
                          (Or.inl (decide_eq_true (congrArg litToLinLit (of_decide_eq_true heq))))
                      · exact Bool.or_eq_true_iff.mpr
                          (Or.inr (decide_eq_true (List.mem_map.mpr ⟨l, of_decide_eq_true hm, rfl⟩)))
                    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
                      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 l hl) with heq | hm
                      · exact Bool.or_eq_true_iff.mpr
                          (Or.inl (decide_eq_true (hneg ▸ congrArg litToLinLit (of_decide_eq_true heq))))
                      · exact Bool.or_eq_true_iff.mpr
                          (Or.inr (decide_eq_true (List.mem_map.mpr ⟨l, of_decide_eq_true hm, rfl⟩)))
        | erase keep =>
            refine ⟨.erase keep,
              by simpa [ResXorSpaceStep.isValid, ResSpaceStep.isValid] using hs, ?_⟩
            dsimp only [ResXorSpaceStep.next, ResSpaceStep.next]
            clear * -
            induction keep with
            | nil => rfl
            | cons i is ihk =>
                simp only [List.map_cons, ihk]; congr 1
                by_cases hi : i < cfg.length
                · rw [bbGetD_eq_getElem (cfg.map clauseToLinClause) (by simpa using hi) [],
                    bbGetD_eq_getElem cfg hi [], List.getElem_map]
                · have hge : cfg.length ≤ i := Nat.le_of_not_lt hi
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hge),
                    List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
      let tail := resSpace_to_resXorSpace_aux cnf (s.next cfg) rest hrest
      have hvalTail :
          resXorSpaceValid cnf ((stepPair.1).next (cfg.map clauseToLinClause)) tail.1 = true := by
        simpa [stepPair.2.2] using tail.2.1
      exact ⟨stepPair.1 :: tail.1,
        Bool.and_eq_true_iff.mpr ⟨stepPair.2.1, hvalTail⟩,
        by simpa [resXorSpaceRun, resSpaceRun, stepPair.2.2] using tail.2.2.1,
        by simp only [resXorSpaceTrace, resSpaceTrace, List.map_cons, stepPair.2.2,
          tail.2.2.2, linClauseSet, List.map_map, Function.comp_def]⟩

/-- Compile any standard Resolution space proof `ResSpaceProof cnf` into a `ResXorSpaceProof cnf`
with identical clause space (`resXorClauseSpace = resClauseSpace`). -/
def resSpace_to_resXorSpace {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf) :
    { π' : ResXorSpaceProof cnf // resXorClauseSpace π' = resClauseSpace π } := by
  let res := resSpace_to_resXorSpace_aux cnf [] π.steps π.valid
  let ss' := res.1
  have hval' := res.2.1
  have hrun' := res.2.2.1
  have htr' := res.2.2.2
  have hnil' : [] ∈ resXorSpaceRun [] ss' := by
    rw [show ([] : List (LinClause n)) = ([] : List (Clause n)).map clauseToLinClause from rfl, hrun']
    exact List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩
  refine ⟨⟨ss', hval', hnil'⟩, ?_⟩
  have hlitInj : Function.Injective (@litToLinLit n) := by
    intro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ hEq
    have hv := congrArg LinLit.vec hEq
    have hs := congrArg LinLit.rhs hEq
    dsimp only [litToLinLit] at hv hs
    have hv1 : v₁ = v₂ := by
      by_contra hne
      have h1 := congrFun hv v₁
      dsimp only [f2Unit] at h1
      simp [hne] at h1
    subst hv1; subst hs; rfl
  dsimp only [resXorClauseSpace, resXorTraceClauseSpace, resClauseSpace, resTraceClauseSpace]
  have hmapCfg : ∀ (m' : List (LinClause n)) (m : List (Clause n)),
      m'.map linClauseSet = m.map (fun C => (clauseToLinClause C).toFinset) →
      cfgResXorClauseSpace m' = cfgResClauseSpace m := by
    intro m' m hm
    dsimp only [cfgResXorClauseSpace, cfgResClauseSpace]
    have himg : (m.map (fun C => (clauseToLinClause C).toFinset)).toFinset =
        (m.map clauseSet).toFinset.image (fun s : Finset (Lit n) => s.image litToLinLit) := by
      ext s
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨C, hC, rfl⟩
        refine ⟨clauseSet C, ⟨C, hC, rfl⟩, ?_⟩
        ext e
        simp only [clauseToLinClause, List.mem_toFinset, List.mem_map, Finset.mem_image,
          clauseSet]
      · rintro ⟨s₀, ⟨C, hC, rfl⟩, rfl⟩
        refine ⟨C, hC, ?_⟩
        ext e
        simp only [clauseToLinClause, List.mem_toFinset, List.mem_map, Finset.mem_image,
          clauseSet]
    rw [hm, himg, Finset.card_image_of_injective]
    intro s₁ s₂ hs
    dsimp only at hs
    ext l
    have hmem : ∀ s : Finset (Lit n), l ∈ s ↔ litToLinLit l ∈ s.image litToLinLit := fun s => by
      simp only [Finset.mem_image]
      exact ⟨fun hl => ⟨l, hl, rfl⟩, fun ⟨l', hl', he⟩ => (hlitInj he) ▸ hl'⟩
    rw [hmem s₁, hmem s₂, hs]
  have hfold_eq : ∀ (tr' : List (List (LinClause n))) (tr : List (List (Clause n))) (init : Nat),
      tr'.map (List.map linClauseSet) =
        tr.map (fun m => m.map (fun C => (clauseToLinClause C).toFinset)) →
      tr'.foldl (fun acc m => max acc (cfgResXorClauseSpace m)) init =
        tr.foldl (fun acc m => max acc (cfgResClauseSpace m)) init := by
    intro tr'
    induction tr' with
    | nil =>
        intro tr init h
        cases tr with
        | nil => rfl
        | cons _ _ => simp at h
    | cons m' rs' ih =>
        intro tr init h
        cases tr with
        | nil => simp at h
        | cons m rs =>
            simp only [List.map_cons, List.cons.injEq] at h
            simp only [List.foldl_cons, hmapCfg m' m h.1]
            exact ih rs (max init (cfgResClauseSpace m)) h.2
  exact hfold_eq _ _ 0 htr'

/-! ### Semantic Blackboard `Res(⊕)` (`ResXorSemSpaceProof`) and Zero-Restriction -/

/-- A step in general semantic-rule blackboard `Res(⊕)` (allowing semantic tautology and
semantic weakening inferences as in Gryaznov–Ovcharov–Riazanov §2.4). -/
inductive ResXorSemSpaceStep (n : Nat) where
  | axiomClause (C : Clause n)
  | taut (C : LinClause n)
  | weaken (idx : Nat) (C : LinClause n)
  | resolve (l : LinLit n) (iL iR : Nat) (C : LinClause n)
  | erase (keep : List Nat)

/-- Next configuration for a semantic `Res(⊕)` space step. -/
def ResXorSemSpaceStep.next {n : Nat} (cfg : List (LinClause n)) :
    ResXorSemSpaceStep n → List (LinClause n)
  | .axiomClause C => cfg ++ [clauseToLinClause C]
  | .taut C => cfg ++ [C]
  | .weaken _ C => cfg ++ [C]
  | .resolve _ _ _ C => cfg ++ [C]
  | .erase keep => keep.map (fun i => cfg.getD i [])

/-- Semantic validity predicate for a single `ResXorSemSpaceStep`. -/
def ResXorSemSpaceStep.Valid {n : Nat} (cnf : CNF n) (cfg : List (LinClause n)) :
    ResXorSemSpaceStep n → Prop
  | .axiomClause C => C ∈ cnf
  | .taut C => ∀ a : F2Vec n, C.eval a = true
  | .weaken idx C =>
      ∃ C₀, cfg[idx]? = some C₀ ∧ ∀ a : F2Vec n, C₀.eval a = true → C.eval a = true
  | .resolve l iL iR C =>
      ∃ C₁ C₂, cfg[iL]? = some C₁ ∧ cfg[iR]? = some C₂ ∧
        l ∈ C₁ ∧ l.neg ∈ C₂ ∧
        (∀ e ∈ C₁, e = l ∨ e ∈ C) ∧ (∀ e ∈ C₂, e = l.neg ∨ e ∈ C)
  | .erase keep => keep.Nodup ∧ ∀ i ∈ keep, i < cfg.length

/-- Execute a sequence of semantic `Res(⊕)` space steps from `cfg`. -/
def resXorSemSpaceRun {n : Nat} (cfg : List (LinClause n)) :
    List (ResXorSemSpaceStep n) → List (LinClause n)
  | [] => cfg
  | s :: ss => resXorSemSpaceRun (s.next cfg) ss

/-- Trace of all configurations visited along a semantic `Res(⊕)` space proof. -/
def resXorSemSpaceTrace {n : Nat} (cfg : List (LinClause n)) :
    List (ResXorSemSpaceStep n) → List (List (LinClause n))
  | [] => [cfg]
  | s :: ss => cfg :: resXorSemSpaceTrace (s.next cfg) ss

/-- Inductive validity of a sequence of semantic `Res(⊕)` space steps. -/
def resXorSemSpaceValid {n : Nat} (cnf : CNF n) :
    List (LinClause n) → List (ResXorSemSpaceStep n) → Prop
  | _, [] => True
  | cfg, s :: ss => s.Valid cnf cfg ∧ resXorSemSpaceValid cnf (s.next cfg) ss

/-- Maximum clause space attained along `resXorSemSpaceTrace cfg ss`. -/
def resXorSemTraceClauseSpace {n : Nat} (cfg : List (LinClause n))
    (ss : List (ResXorSemSpaceStep n)) : Nat :=
  (resXorSemSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgResXorClauseSpace m)) 0

/-- General semantic-rule blackboard `Res(⊕)` refutation of `cnf` starting from `𝕄₀ = []`. -/
structure ResXorSemSpaceProof {n : Nat} (cnf : CNF n) where
  steps : List (ResXorSemSpaceStep n)
  valid : resXorSemSpaceValid cnf [] steps
  derives_nil : [] ∈ resXorSemSpaceRun [] steps

/-- Clause space of a semantic blackboard `Res(⊕)` refutation. -/
def resXorSemClauseSpace {n : Nat} {cnf : CNF n} (π : ResXorSemSpaceProof cnf) : Nat :=
  resXorSemTraceClauseSpace [] π.steps

/-- Every configuration in the semantic trace has clause space `≤ resXorSemClauseSpace π`. -/
theorem cfgResXorClauseSpace_le_resXorSemClauseSpace {n : Nat} {cnf : CNF n}
    (π : ResXorSemSpaceProof cnf) {m : List (LinClause n)}
    (hm : m ∈ resXorSemSpaceTrace [] π.steps) :
    cfgResXorClauseSpace m ≤ resXorSemClauseSpace π :=
  mem_le_foldl_max cfgResXorClauseSpace hm 0

/-- Bound `resXorSemTraceClauseSpace` uniformly across all trace configurations. -/
theorem resXorSemTraceClauseSpace_le {n : Nat} (cfg : List (LinClause n))
    (ss : List (ResXorSemSpaceStep n)) (B : Nat)
    (h : ∀ m ∈ resXorSemSpaceTrace cfg ss, cfgResXorClauseSpace m ≤ B) :
    resXorSemTraceClauseSpace cfg ss ≤ B :=
  foldl_max_le_of_init_and_all cfgResXorClauseSpace (resXorSemSpaceTrace cfg ss)
    0 B (Nat.zero_le B) h

/-- Soundness of a single `ResXorSemSpaceStep`. -/
theorem resXorSemSpaceStep_sound {n : Nat} {cnf : CNF n} {cfg : List (LinClause n)}
    {s : ResXorSemSpaceStep n} (hs : s.Valid cnf cfg) {a : F2Vec n}
    (ha : cnf.eval a = true) (hcfg : ∀ C ∈ cfg, C.eval a = true) :
    ∀ C ∈ s.next cfg, C.eval a = true := by
  intro C hC
  cases s with
  | axiomClause C₀ =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        rw [eval_clauseToLinClause]
        exact (CNF.eval_eq_true_iff cnf a).mp ha C₀ hs
  | taut C₀ =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        exact hs a
  | weaken idx C₀ =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        obtain ⟨D, hget, himp⟩ := hs
        exact himp a (hcfg D (List.mem_of_getElem? hget))
  | resolve l iL iR C₀ =>
      rcases List.mem_append.mp hC with h1 | h2
      · exact hcfg C h1
      · rcases List.mem_singleton.mp h2 with rfl
        obtain ⟨C₁, C₂, hL, hR, _, _, h1, h2⟩ := hs
        have hC1 := hcfg C₁ (List.mem_of_getElem? hL)
        have hC2 := hcfg C₂ (List.mem_of_getElem? hR)
        cases hl : l.eval a with
        | false =>
            obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp hC1
            rcases h1 e he1 with rfl | heC
            · rw [hl] at hea; cases hea
            · exact List.any_eq_true.mpr ⟨e, heC, hea⟩
        | true =>
            obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp hC2
            rcases h2 e he2 with rfl | heC
            · rw [LinLit.eval_neg, hl] at hea; cases hea
            · exact List.any_eq_true.mpr ⟨e, heC, hea⟩
  | erase keep =>
      dsimp only [ResXorSemSpaceStep.next] at hC
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
      have hlt : i < cfg.length := hs.2 i hi
      rw [bbGetD_eq_getElem cfg hlt []]
      exact hcfg _ (List.getElem_mem hlt)

/-- Soundness of `ResXorSemSpaceProof`. -/
theorem resXorSemSpace_sound {n : Nat} {cnf : CNF n} (π : ResXorSemSpaceProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hrun : ∀ (cfg : List (LinClause n)) (ss : List (ResXorSemSpaceStep n)),
          resXorSemSpaceValid cnf cfg ss →
          (∀ C ∈ cfg, C.eval a = true) →
          ∀ C ∈ resXorSemSpaceRun cfg ss, C.eval a = true := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ hcfg C hC; exact hcfg C hC
        | cons s ss ih =>
            intro ⟨hs, hrest⟩ hcfg C hC
            exact ih (s.next cfg) hrest (resXorSemSpaceStep_sound hs ha hcfg) C hC
      have hnil := hrun [] π.steps π.valid (fun _ h => by cases h) [] π.derives_nil
      cases hnil

/-- Embed any certified `ResXorSpaceProof cnf` into `ResXorSemSpaceProof cnf` with identical
clause space. -/
def resXorSpace_to_semSpace {n : Nat} {cnf : CNF n} (π : ResXorSpaceProof cnf) :
    { π' : ResXorSemSpaceProof cnf // resXorSemClauseSpace π' = resXorClauseSpace π } := by
  let conv : ResXorSpaceStep n → ResXorSemSpaceStep n
    | .axiomClause C => .axiomClause C
    | .taut C _ => .taut C
    | .weaken idx C _ => .weaken idx C
    | .resolve l iL iR C => .resolve l iL iR C
    | .erase keep => .erase keep
  have hnext : ∀ (cfg : List (LinClause n)) (s : ResXorSpaceStep n),
      (conv s).next cfg = s.next cfg := fun cfg s => by cases s <;> rfl
  have hval : ∀ (cfg : List (LinClause n)) (ss : List (ResXorSpaceStep n)),
      resXorSpaceValid cnf cfg ss = true →
      resXorSemSpaceValid cnf cfg (ss.map conv) := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro _; trivial
    | cons s rest ih =>
        intro h
        obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp h
        refine ⟨?_, ?_⟩
        · cases s with
          | axiomClause C =>
              dsimp only [conv, ResXorSemSpaceStep.Valid]
              exact of_decide_eq_true hs
          | taut C S => exact isLinTautCert_sound hs
          | weaken idx C W =>
              dsimp only [ResXorSpaceStep.isValid] at hs
              cases hget : cfg[idx]? with
              | none => rw [hget] at hs; cases hs
              | some C₀ =>
                  rw [hget] at hs
                  exact ⟨C₀, hget, fun a h0 => isLinWeakenCert_sound hs h0⟩
          | resolve l iL iR C =>
              dsimp only [ResXorSpaceStep.isValid] at hs
              cases hL : cfg[iL]? with
              | none => rw [hL] at hs; cases hs
              | some C₁ =>
                  cases hR : cfg[iR]? with
                  | none => rw [hL, hR] at hs; cases hs
                  | some C₂ =>
                      rw [hL, hR] at hs
                      obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hs
                      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
                      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
                      exact ⟨C₁, C₂, hL, hR, of_decide_eq_true h1, of_decide_eq_true h2,
                        fun e he => by
                          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h3 e he) with h | h
                          · exact Or.inl (of_decide_eq_true h)
                          · exact Or.inr (of_decide_eq_true h),
                        fun e he => by
                          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 e he) with h | h
                          · exact Or.inl (of_decide_eq_true h)
                          · exact Or.inr (of_decide_eq_true h)⟩
          | erase keep =>
              dsimp only [ResXorSpaceStep.isValid] at hs
              obtain ⟨hnd, hall⟩ := Bool.and_eq_true_iff.mp hs
              exact ⟨of_decide_eq_true hnd, fun i hi => of_decide_eq_true (List.all_eq_true.mp hall i hi)⟩
        · rw [hnext]
          exact ih (s.next cfg) hrest
  have hrun : ∀ (cfg : List (LinClause n)) (ss : List (ResXorSpaceStep n)),
      resXorSemSpaceRun cfg (ss.map conv) = resXorSpaceRun cfg ss := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => rfl
    | cons s rest ih => simp only [List.map_cons, resXorSemSpaceRun, resXorSpaceRun, hnext, ih]
  have htr : ∀ (cfg : List (LinClause n)) (ss : List (ResXorSpaceStep n)),
      resXorSemSpaceTrace cfg (ss.map conv) = resXorSpaceTrace cfg ss := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => rfl
    | cons s rest ih => simp only [List.map_cons, resXorSemSpaceTrace, resXorSpaceTrace, hnext, ih]
  refine ⟨⟨π.steps.map conv, hval [] π.steps π.valid, by rw [hrun]; exact π.derives_nil⟩, ?_⟩
  dsimp only [resXorSemClauseSpace, resXorSemTraceClauseSpace, resXorClauseSpace, resXorTraceClauseSpace]
  rw [htr]

/-- Zero-restriction of a linear literal under `r : Fin n → Option (Fin m)` (`none` sets variable
to `0`, `some j` renames to `j`). -/
def linLitZeroRestrict {n m : Nat} (r : Fin n → Option (Fin m)) (l : LinLit n) : LinLit m :=
  ⟨fun j => (List.finRange n).foldr
      (fun i acc => if r i == some j then xor (l.vec i) acc else acc) false,
   l.rhs⟩

/-- Zero-extension pullback of an assignment `a : F2Vec m` along `r : Fin n → Option (Fin m)`. -/
def pullbackZero {n m : Nat} (r : Fin n → Option (Fin m)) (a : F2Vec m) : F2Vec n :=
  fun i => match r i with
    | some j => a j
    | none => false

private theorem foldr_xor_distrib {α : Type} (l : List α) (g h : α → Bool) :
    l.foldr (fun x acc => xor (xor (g x) (h x)) acc) false =
      xor (l.foldr (fun x acc => xor (g x) acc) false)
          (l.foldr (fun x acc => xor (h x) acc) false) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr_cons, ih]
      cases g x <;> cases h x <;>
        cases (xs.foldr (fun x acc => xor (g x) acc) false) <;>
        cases (xs.foldr (fun x acc => xor (h x) acc) false) <;> rfl

private theorem foldr_xor_cond_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Bool) :
    l₁.foldr (fun x acc => xor (l₂.foldr (fun y acc' => xor (f x y) acc') false) acc) false =
      l₂.foldr (fun y acc' => xor (l₁.foldr (fun x acc => xor (f x y) acc) false) acc') false := by
  induction l₁ with
  | nil =>
      have hzero : ∀ l : List β, l.foldr (fun _ acc => acc) false = false := fun l => by
        induction l with
        | nil => rfl
        | cons _ _ ihl => simp [ihl]
      simp [hzero]
  | cons x xs ih =>
      simp only [List.foldr_cons, ih]
      exact (foldr_xor_distrib l₂ (fun y => f x y)
        (fun y => xs.foldr (fun x' acc => xor (f x' y) acc) false)).symm

private theorem foldr_xor_ite_single {m : Nat} (g : Fin m → Bool) (r_i : Option (Fin m))
    (v_i : Bool) :
    ∀ (L : List (Fin m)), L.Nodup → (∀ j : Fin m, r_i = some j → j ∈ L) →
      L.foldr (fun j acc => xor ((if r_i == some j then v_i else false) && g j) acc) false =
        (v_i && match r_i with | some j => g j | none => false) := by
  intro L hnd hmem
  cases r_i with
  | none =>
      induction L with
      | nil => simp
      | cons x xs ih => simp [ih]
  | some j =>
      have hjL : j ∈ L := hmem j rfl
      clear hmem
      induction L with
      | nil => cases hjL
      | cons x xs ih =>
          obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hjL with hjx | hjxs
          · subst hjx
            clear hjL
            have hrest : xs.foldr (fun y acc =>
                xor ((if some j == some y then v_i else false) && g y) acc) false = false := by
              clear ih hnd
              induction xs with
              | nil => rfl
              | cons y ys ihy =>
                  obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hxs_nd
                  have hne : j ≠ y := fun h => hx_nin (h ▸ List.mem_cons_self)
                  have hb : (some j == some y) = false :=
                    beq_false_of_ne (by intro h; injection h with h'; exact hne h')
                  simp only [List.foldr_cons, hb, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
                    Bool.false_xor]
                  exact ihy hys_nd (fun hm => hx_nin (List.mem_cons_of_mem _ hm))
            rw [hrest, Bool.xor_false]; simp
          · clear hjL
            have hne : x ≠ j := fun h => hx_nin (h ▸ hjxs)
            have hb : (some j == some x) = false :=
              beq_false_of_ne (by intro h; injection h with h'; exact hne h'.symm)
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor]
            exact ih hxs_nd hjxs

/-- Semantic pullback identity for `linLitZeroRestrict`. -/
theorem linLitZeroRestrict_eval {n m : Nat} (r : Fin n → Option (Fin m)) (l : LinLit n)
    (a : F2Vec m) :
    (linLitZeroRestrict r l).eval a = l.eval (pullbackZero r a) := by
  dsimp only [LinLit.eval, linLitZeroRestrict]
  congr 1
  dsimp only [f2Dot]
  have h1 : (List.finRange m).foldr (fun j acc =>
      xor ((List.finRange n).foldr
        (fun i acc' => if r i == some j then xor (l.vec i) acc' else acc') false && a j) acc) false =
      (List.finRange m).foldr (fun j acc =>
        xor ((List.finRange n).foldr
          (fun i acc' => xor ((if r i == some j then l.vec i else false) && a j) acc') false) acc) false := by
    congr 1; funext j acc; congr 1
    clear * -
    induction List.finRange n with
    | nil => simp
    | cons i is ih =>
        simp only [List.foldr_cons]
        by_cases h : (r i == some j) = true
        · have hxor : ∀ b c d : Bool, (xor b c && d) = xor (b && d) (c && d) := by decide
          simp only [h, ↓reduceIte]
          rw [hxor, ih]
        · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor]
          exact ih
  rw [h1, ← foldr_xor_cond_swap]
  congr 1; funext i acc; congr 1
  exact foldr_xor_ite_single a (r i) (l.vec i) (List.finRange m) (List.nodup_finRange m)
    (fun j _ => List.mem_finRange j)

/-- `linLitZeroRestrict` commutes with literal negation. -/
theorem linLitZeroRestrict_neg {n m : Nat} (r : Fin n → Option (Fin m)) (l : LinLit n) :
    linLitZeroRestrict r l.neg = (linLitZeroRestrict r l).neg := rfl

/-- Zero-restriction of a `LinClause n` with unsatisfiable `0 = 1` disjuncts stripped. -/
def linClauseZeroRestrict {n m : Nat} (r : Fin n → Option (Fin m)) (C : LinClause n) :
    LinClause m :=
  (C.map (linLitZeroRestrict r)).filter fun e => decide (e ≠ ⟨f2Zero m, true⟩)

/-- Semantic pullback identity for `linClauseZeroRestrict`. -/
theorem linClauseZeroRestrict_eval {n m : Nat} (r : Fin n → Option (Fin m)) (C : LinClause n)
    (a : F2Vec m) :
    (linClauseZeroRestrict r C).eval a = C.eval (pullbackZero r a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [linClauseZeroRestrict, LinClause.eval, List.any_eq_true, List.mem_filter,
    List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨⟨l, hl, rfl⟩, _⟩, hea⟩
    exact ⟨l, hl, by rwa [← linLitZeroRestrict_eval]⟩
  · rintro ⟨l, hl, hla⟩
    have hne : linLitZeroRestrict r l ≠ ⟨f2Zero m, true⟩ := by
      intro heq
      rw [← linLitZeroRestrict_eval, heq] at hla
      dsimp only [LinLit.eval] at hla
      rw [f2Dot_zero_left] at hla
      cases hla
    exact ⟨linLitZeroRestrict r l, ⟨⟨l, hl, rfl⟩, hne⟩, by rwa [linLitZeroRestrict_eval]⟩

private theorem linClause_eval_eq_of_toFinset {m : Nat} {C₁ C₂ : LinClause m}
    (h : C₁.toFinset = C₂.toFinset) (a : F2Vec m) : C₁.eval a = C₂.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [LinClause.eval, List.any_eq_true]
  have hmem : ∀ e, e ∈ C₁ ↔ e ∈ C₂ := fun e => by
    simpa [List.mem_toFinset] using congrArg (e ∈ ·) h
  exact ⟨fun ⟨e, he, ha⟩ => ⟨e, (hmem e).mp he, ha⟩, fun ⟨e, he, ha⟩ => ⟨e, (hmem e).mpr he, ha⟩⟩

/-- Restrict a `ResXorSemSpaceProof` of `cnf₁` along `r : Fin n → Option (Fin m)` into `cnf₂`
without increasing clause space (`resXorSemClauseSpace π' ≤ resXorSemClauseSpace π`). -/
theorem resXorSemSpace_zeroRestrict {n m : Nat} {cnf₁ : CNF n} {cnf₂ : CNF m}
    (r : Fin n → Option (Fin m))
    (hmap : ∀ C ∈ cnf₁,
      (∀ a : F2Vec m, (linClauseZeroRestrict r (clauseToLinClause C)).eval a = true) ∨
      (∃ D ∈ cnf₂, (linClauseZeroRestrict r (clauseToLinClause C)).toFinset =
        (clauseToLinClause D).toFinset))
    (π : ResXorSemSpaceProof cnf₁) :
    ∃ π' : ResXorSemSpaceProof cnf₂, resXorSemClauseSpace π' ≤ resXorSemClauseSpace π := by
  let cfgRel : List (LinClause n) → List (LinClause m) → Prop := fun cfg cfg' =>
    cfg'.length = cfg.length ∧
    ∀ (i : Nat) (hi₁ : i < cfg'.length) (hi₂ : i < cfg.length),
      (cfg'[i]'hi₁).toFinset = (linClauseZeroRestrict r (cfg[i]'hi₂)).toFinset
  let mapSet : Finset (LinLit n) → Finset (LinLit m) := fun S =>
    (S.image (linLitZeroRestrict r)).filter (fun e => e ≠ ⟨f2Zero m, true⟩)
  have hmapSet : ∀ C : LinClause n, (linClauseZeroRestrict r C).toFinset = mapSet (linClauseSet C) := by
    intro C
    ext e
    simp only [linClauseZeroRestrict, linClauseSet, mapSet, List.mem_toFinset, List.mem_filter,
      List.mem_map, Finset.mem_filter, Finset.mem_image, decide_eq_true_eq]
  have hspace_rel : ∀ cfg cfg', cfgRel cfg cfg' →
      cfgResXorClauseSpace cfg' ≤ cfgResXorClauseSpace cfg := by
    intro cfg cfg' hrel
    dsimp only [cfgResXorClauseSpace]
    have hsub : (cfg'.map linClauseSet).toFinset ⊆
        ((cfg.map linClauseSet).toFinset).image mapSet := by
      intro S hS
      obtain ⟨C', hC', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
      obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hC'
      have hi : i < cfg.length := hrel.1 ▸ hi'
      refine Finset.mem_image.mpr ⟨linClauseSet (cfg[i]'hi),
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨cfg[i]'hi, List.getElem_mem hi, rfl⟩), ?_⟩
      rw [← hmapSet]
      exact (hrel.2 i hi' hi).symm
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hrel_append : ∀ {cfg cfg' C C'},
      cfgRel cfg cfg' → C'.toFinset = (linClauseZeroRestrict r C).toFinset →
      cfgRel (cfg ++ [C]) (cfg' ++ [C']) := by
    intro cfg cfg' C C' hrel hC
    refine ⟨by simp [hrel.1], fun i hi₁ hi₂ => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi₁ hi₂
    by_cases hlt : i < cfg'.length
    · have hlt₂ : i < cfg.length := hrel.1 ▸ hlt
      rw [List.getElem_append_left hlt, List.getElem_append_left hlt₂]
      exact hrel.2 i hlt hlt₂
    · have hi_eq₁ : i = cfg'.length := by omega
      have hi_eq₂ : i = cfg.length := by omega
      subst hi_eq₁
      have heq_len : cfg'.length = cfg.length := hrel.1
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have hsub2 : cfg.length ≤ cfg'.length := Nat.le_of_eq heq_len.symm
      rw [List.getElem_append_right hsub2]
      simp only [heq_len, Nat.sub_self, List.getElem_cons_zero]
      exact hC
  have hsim : ∀ (ss : List (ResXorSemSpaceStep n)) (cfg : List (LinClause n)) (cfg' : List (LinClause m)),
      cfgRel cfg cfg' → resXorSemSpaceValid cnf₁ cfg ss →
      ∃ ss' : List (ResXorSemSpaceStep m),
        resXorSemSpaceValid cnf₂ cfg' ss' ∧
        cfgRel (resXorSemSpaceRun cfg ss) (resXorSemSpaceRun cfg' ss') ∧
        ∀ m' ∈ resXorSemSpaceTrace cfg' ss',
          ∃ m₀ ∈ resXorSemSpaceTrace cfg ss, cfgRel m₀ m' := by
    intro ss
    induction ss with
    | nil =>
        intro cfg cfg' hrel _
        exact ⟨[], trivial, hrel, fun m' hm' => by
          rcases List.mem_singleton.mp hm' with rfl
          exact ⟨cfg, List.mem_cons_self, hrel⟩⟩
    | cons s rest ih =>
        intro cfg cfg' hrel hval
        obtain ⟨hs, hrest⟩ := hval
        have hstep : ∃ s' : ResXorSemSpaceStep m,
            s'.Valid cnf₂ cfg' ∧ cfgRel (s.next cfg) (s'.next cfg') := by
          cases s with
          | axiomClause C =>
              rcases hmap C hs with htaut | ⟨D, hD, hset⟩
              · exact ⟨.taut (linClauseZeroRestrict r (clauseToLinClause C)), htaut,
                  hrel_append hrel rfl⟩
              · exact ⟨.axiomClause D, hD, hrel_append hrel hset.symm⟩
          | taut C =>
              refine ⟨.taut (linClauseZeroRestrict r C), ?_, hrel_append hrel rfl⟩
              intro a; rw [linClauseZeroRestrict_eval]; exact hs (pullbackZero r a)
          | weaken idx C =>
              obtain ⟨C₀, hget, himp⟩ := hs
              obtain ⟨hlt, hC0⟩ := List.getElem?_eq_some_iff.mp hget
              have hlt' : idx < cfg'.length := hrel.1 ▸ hlt
              let C₀' := cfg'[idx]'hlt'
              refine ⟨.weaken idx (linClauseZeroRestrict r C),
                ⟨C₀', List.getElem?_eq_getElem hlt', fun a ha => ?_⟩, hrel_append hrel rfl⟩
              have ha' : (linClauseZeroRestrict r C₀).eval a = true := by
                rw [← linClause_eval_eq_of_toFinset (hC0 ▸ hrel.2 idx hlt' hlt)]
                exact ha
              rw [linClauseZeroRestrict_eval] at ha' ⊢
              exact himp (pullbackZero r a) ha'
          | resolve l iL iR C =>
              obtain ⟨C₁, C₂, hL, hR, hl1, hl2, hc1, hc2⟩ := hs
              obtain ⟨hltL, hC1⟩ := List.getElem?_eq_some_iff.mp hL
              obtain ⟨hltR, hC2⟩ := List.getElem?_eq_some_iff.mp hR
              have hltL' : iL < cfg'.length := hrel.1 ▸ hltL
              have hltR' : iR < cfg'.length := hrel.1 ▸ hltR
              let C₁' := cfg'[iL]'hltL'
              let C₂' := cfg'[iR]'hltR'
              let l' := linLitZeroRestrict r l
              have hrelL : C₁'.toFinset = (linClauseZeroRestrict r C₁).toFinset :=
                hC1 ▸ hrel.2 iL hltL' hltL
              have hrelR : C₂'.toFinset = (linClauseZeroRestrict r C₂).toFinset :=
                hC2 ▸ hrel.2 iR hltR' hltR
              by_cases hbad1 : l' = ⟨f2Zero m, true⟩
              · refine ⟨.weaken iL (linClauseZeroRestrict r C),
                  ⟨C₁', List.getElem?_eq_getElem hltL', fun a ha => ?_⟩, hrel_append hrel rfl⟩
                rw [linClause_eval_eq_of_toFinset hrelL] at ha
                obtain ⟨e', he', hea⟩ := List.any_eq_true.mp ha
                simp only [linClauseZeroRestrict, List.mem_filter, List.mem_map, decide_eq_true_eq] at he'
                obtain ⟨⟨e, he1, rfl⟩, hne⟩ := he'
                rcases hc1 e he1 with rfl | heC
                · exact absurd hbad1 hne
                · refine List.any_eq_true.mpr ⟨linLitZeroRestrict r e, ?_, hea⟩
                  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e, heC, rfl⟩, decide_eq_true hne⟩
              · by_cases hbad2 : l'.neg = ⟨f2Zero m, true⟩
                · refine ⟨.weaken iR (linClauseZeroRestrict r C),
                    ⟨C₂', List.getElem?_eq_getElem hltR', fun a ha => ?_⟩, hrel_append hrel rfl⟩
                  rw [linClause_eval_eq_of_toFinset hrelR] at ha
                  obtain ⟨e', he', hea⟩ := List.any_eq_true.mp ha
                  simp only [linClauseZeroRestrict, List.mem_filter, List.mem_map, decide_eq_true_eq] at he'
                  obtain ⟨⟨e, he2, rfl⟩, hne⟩ := he'
                  rcases hc2 e he2 with rfl | heC
                  · rw [linLitZeroRestrict_neg] at hne
                    exact absurd hbad2 hne
                  · refine List.any_eq_true.mpr ⟨linLitZeroRestrict r e, ?_, hea⟩
                    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e, heC, rfl⟩, decide_eq_true hne⟩
                · have hmem1 : l' ∈ C₁' := by
                    have h1 : l' ∈ linClauseZeroRestrict r C₁ :=
                      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hl1, rfl⟩, decide_eq_true hbad1⟩
                    have h1s := List.mem_toFinset.mpr h1
                    rw [← hrelL] at h1s
                    exact List.mem_toFinset.mp h1s
                  have hmem2 : l'.neg ∈ C₂' := by
                    have h2 : l'.neg ∈ linClauseZeroRestrict r C₂ := by
                      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l.neg, hl2, ?_⟩, decide_eq_true hbad2⟩
                      exact linLitZeroRestrict_neg r l
                    have h2s := List.mem_toFinset.mpr h2
                    rw [← hrelR] at h2s
                    exact List.mem_toFinset.mp h2s
                  refine ⟨.resolve l' iL iR (linClauseZeroRestrict r C),
                    ⟨C₁', C₂', List.getElem?_eq_getElem hltL', List.getElem?_eq_getElem hltR',
                      hmem1, hmem2, fun e' he' => ?_, fun e' he' => ?_⟩,
                    hrel_append hrel rfl⟩
                  · have he'' : e' ∈ linClauseZeroRestrict r C₁ := by
                      have h1s := List.mem_toFinset.mpr he'
                      rw [hrelL] at h1s
                      exact List.mem_toFinset.mp h1s
                    simp only [linClauseZeroRestrict, List.mem_filter, List.mem_map, decide_eq_true_eq] at he''
                    obtain ⟨⟨e, heC1, rfl⟩, hne⟩ := he''
                    rcases hc1 e heC1 with rfl | heC
                    · exact Or.inl rfl
                    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e, heC, rfl⟩, decide_eq_true hne⟩)
                  · have he'' : e' ∈ linClauseZeroRestrict r C₂ := by
                      have h2s := List.mem_toFinset.mpr he'
                      rw [hrelR] at h2s
                      exact List.mem_toFinset.mp h2s
                    simp only [linClauseZeroRestrict, List.mem_filter, List.mem_map, decide_eq_true_eq] at he''
                    obtain ⟨⟨e, heC2, rfl⟩, hne⟩ := he''
                    rcases hc2 e heC2 with rfl | heC
                    · exact Or.inl (linLitZeroRestrict_neg r l)
                    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e, heC, rfl⟩, decide_eq_true hne⟩)
          | erase keep =>
              refine ⟨.erase keep, ⟨hs.1, fun i hi => hrel.1 ▸ hs.2 i hi⟩, ?_⟩
              refine ⟨by simp [ResXorSemSpaceStep.next], fun j hj₁ hj₂ => ?_⟩
              have hjk : j < keep.length := by simpa [ResXorSemSpaceStep.next] using hj₂
              simp only [ResXorSemSpaceStep.next, List.getElem_map]
              have hk₁ : keep[j]'hjk < cfg'.length := hrel.1 ▸ hs.2 _ (List.getElem_mem hjk)
              have hk₂ : keep[j]'hjk < cfg.length := hs.2 _ (List.getElem_mem hjk)
              rw [bbGetD_eq_getElem cfg' hk₁ [], bbGetD_eq_getElem cfg hk₂ []]
              exact hrel.2 (keep[j]'hjk) hk₁ hk₂
        obtain ⟨s', hs', hnext⟩ := hstep
        obtain ⟨ss', hval', hrun', htr'⟩ := ih (s.next cfg) (s'.next cfg') hnext hrest
        refine ⟨s' :: ss', ⟨hs', hval'⟩, hrun', fun m' hm' => ?_⟩
        rcases List.mem_cons.mp hm' with rfl | hm_rest
        · exact ⟨cfg, List.mem_cons_self, hrel⟩
        · obtain ⟨m₀, hm0, hrelm⟩ := htr' m' hm_rest
          exact ⟨m₀, List.mem_cons_of_mem _ hm0, hrelm⟩
  have hrel0 : cfgRel [] [] := ⟨rfl, fun _ h _ => by cases h⟩
  obtain ⟨ss', hval', hrun', htr'⟩ := hsim π.steps [] [] hrel0 π.valid
  have hnil' : [] ∈ resXorSemSpaceRun [] ss' := by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp π.derives_nil
    let run' := resXorSemSpaceRun [] ss'
    have hi' : i < run'.length := hrun'.1 ▸ hi
    have hset0 : (run'[i]'hi').toFinset = ∅ := by
      have h := hrun'.2 i hi' hi
      rw [heq] at h
      simpa [linClauseZeroRestrict] using h
    have hempty : run'[i]'hi' = [] := by
      cases hc : run'[i]'hi' with
      | nil => rfl
      | cons a as =>
          rw [hc] at hset0
          have : a ∈ (∅ : Finset (LinLit m)) := hset0 ▸ List.mem_toFinset.mpr List.mem_cons_self
          exact absurd this (Finset.notMem_empty a)
    exact hempty ▸ List.getElem_mem hi'
  refine ⟨⟨ss', hval', hnil'⟩, ?_⟩
  apply resXorSemTraceClauseSpace_le
  intro m' hm'
  obtain ⟨m₀, hm0, hrelm⟩ := htr' m' hm'
  exact le_trans (hspace_rel m₀ m' hrelm) (cfgResXorClauseSpace_le_resXorSemClauseSpace π hm0)

/-- Clause-subset monotonicity for `ResXorSpaceProof`. -/
def resXorSpace_of_subset {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ C ∈ cnf₁, C ∈ cnf₂) (π : ResXorSpaceProof cnf₁) :
    { π' : ResXorSpaceProof cnf₂ // resXorClauseSpace π' = resXorClauseSpace π } := by
  have hval : ∀ (cfg : List (LinClause n)) (ss : List (ResXorSpaceStep n)),
      resXorSpaceValid cnf₁ cfg ss = true → resXorSpaceValid cnf₂ cfg ss = true := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro h; exact h
    | cons s rest ih =>
        intro h
        obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp h
        refine Bool.and_eq_true_iff.mpr ⟨?_, ih (s.next cfg) hrest⟩
        cases s with
        | axiomClause C => exact decide_eq_true (hsub C (of_decide_eq_true hs))
        | taut _ _ | weaken _ _ _ | resolve _ _ _ _ | erase _ => exact hs
  exact ⟨⟨π.steps, hval [] π.steps π.valid, π.derives_nil⟩, rfl⟩

/-- Clause-subset monotonicity for `ResXorSemSpaceProof`. -/
def resXorSemSpace_of_subset {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ C ∈ cnf₁, C ∈ cnf₂) (π : ResXorSemSpaceProof cnf₁) :
    { π' : ResXorSemSpaceProof cnf₂ // resXorSemClauseSpace π' = resXorSemClauseSpace π } := by
  have hval : ∀ (cfg : List (LinClause n)) (ss : List (ResXorSemSpaceStep n)),
      resXorSemSpaceValid cnf₁ cfg ss → resXorSemSpaceValid cnf₂ cfg ss := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro _; trivial
    | cons s rest ih =>
        intro ⟨hs, hrest⟩
        refine ⟨?_, ih (s.next cfg) hrest⟩
        cases s with
        | axiomClause C => exact hsub C hs
        | taut _ | weaken _ _ | resolve _ _ _ _ | erase _ => exact hs
  exact ⟨⟨π.steps, hval [] π.steps π.valid, π.derives_nil⟩, rfl⟩

end BlackboardResXorSpace

/-! ## Section 2: `𝔽₂` Kernel & Solution-Counting Utilities -/

section F2KernelUtils

/-- The `𝔽₂`-dimension `f2Dim vecs` never exceeds the number of rows `vecs.length`. -/
theorem f2Dim_le_length {n : Nat} (vecs : List (F2Vec n)) : f2Dim vecs ≤ vecs.length := by
  induction vecs with
  | nil =>
      have hempty : homRREF [] (List.finRange n) ([] : List (F2Vec n)) = [] := by
        simp [homRREF, rrefBuild]
      simp [f2Dim, hempty]
  | cons v vs ih =>
      have h1 := f2Dim_cons_le v vs
      simp only [List.length_cons]
      omega

/-- Any underdetermined homogeneous `𝔽₂` system (`vecs.length < n`) admits a nonzero solution. -/
theorem f2_exists_nonzero_hom_of_lt {n : Nat} (vecs : List (F2Vec n)) (hlt : vecs.length < n) :
    ∃ a : F2Vec n, a ≠ f2Zero n ∧ ∀ v ∈ vecs, f2Dot v a = false := by
  let B := homRREF [] (List.finRange n) vecs
  obtain ⟨hR, hrhs, hker, _⟩ :=
    homRREF_spec [] (List.finRange n) (fun i => List.mem_finRange i) vecs
  have hBlen : B.length < n := by
    have hdim : B.length = f2Dim vecs := rfl
    exact lt_of_le_of_lt (hdim ▸ f2Dim_le_length vecs) hlt
  let pivSet := (B.map Prod.fst).toFinset
  have hpivCard : pivSet.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (le_trans (List.toFinset_card_le _) (by simp [B])) hBlen
  have hnotAll : ¬ (∀ p : Fin n, p ∈ pivSet) := fun hall => by
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ pivSet := fun p _ => hall p
    have := Finset.card_le_card hsub
    omega
  obtain ⟨p, hpnot⟩ := Classical.not_forall.mp hnotAll
  have hpnot_list : p ∉ B.map Prod.fst := fun h => hpnot (List.mem_toFinset.mpr h)
  let a := rrefSolve B (f2Unit n p)
  refine ⟨a, ?_, ?_⟩
  · intro heq
    have hap : a p = true := by
      dsimp only [a]
      rw [rrefSolve_nonpivot B (f2Unit n p) hpnot_list]
      simp [f2Unit]
    have h0 : f2Zero n p = false := rfl
    rw [heq, h0] at hap
    cases hap
  · have hsat := rrefSolve_sat hR (f2Unit n p)
    refine (hker a).mp fun pr hpr => ?_
    have hev := hsat pr hpr
    dsimp only [LinLit.eval] at hev
    rw [hrhs pr hpr] at hev
    exact eq_of_beq hev

private theorem f2Dot_add_right_ext {n : Nat} (u a b : F2Vec n) :
    f2Dot u (f2Add a b) = xor (f2Dot u a) (f2Dot u b) := by
  dsimp only [f2Dot, f2Add]
  induction List.finRange n with
  | nil => rfl
  | cons i is ih =>
      simp only [List.foldr_cons, ih]
      cases u i <;> cases a i <;> cases b i <;>
        cases (is.foldr (fun k acc => xor (u k && a k) acc) false) <;>
        cases (is.foldr (fun k acc => xor (u k && b k) acc) false) <;> rfl

/-- Any consistent linear system over `𝔽₂` with fewer equations than variables has at least two
distinct solutions. -/
theorem f2_exists_distinct_sol_of_lt {n : Nat} (eqs : List (LinLit n)) (hlt : eqs.length < n)
    {a₀ : F2Vec n} (ha₀ : ∀ e ∈ eqs, e.eval a₀ = true) :
    ∃ a₁ : F2Vec n, a₁ ≠ a₀ ∧ ∀ e ∈ eqs, e.eval a₁ = true := by
  obtain ⟨h, hne0, hker⟩ :=
    f2_exists_nonzero_hom_of_lt (eqs.map LinLit.vec) (by simpa using hlt)
  refine ⟨f2Add a₀ h, ?_, ?_⟩
  · intro heq
    apply hne0
    funext i
    have hi := congrFun heq i
    dsimp only [f2Add, f2Zero] at hi ⊢
    cases ha : a₀ i <;> cases hh : h i <;> simp [ha, hh] at hi ⊢
  · intro e he
    have hdot : f2Dot e.vec h = false := hker e.vec (List.mem_map.mpr ⟨e, he, rfl⟩)
    have h0 := ha₀ e he
    dsimp only [LinLit.eval] at h0 ⊢
    rw [f2Dot_add_right_ext, hdot, Bool.xor_false]
    exact h0

private theorem foldr_xor_perm {α : Type} (f : α → Bool) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      l₁.foldr (fun x acc => xor (f x) acc) false =
        l₂.foldr (fun x acc => xor (f x) acc) false
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp only [List.foldr_cons, foldr_xor_perm f h]
  | _, _, .swap a b l => by
      simp only [List.foldr_cons]
      cases f a <;> cases f b <;> cases (l.foldr (fun z acc => xor (f z) acc) false) <;> rfl
  | _, _, .trans h1 h2 => (foldr_xor_perm f h1).trans (foldr_xor_perm f h2)

private theorem foldr_xor_filter_of_zero {α : Type} (P : α → Bool) (f : α → Bool)
    (h0 : ∀ x, P x = false → f x = false) :
    ∀ l : List α, l.foldr (fun x acc => xor (f x) acc) false =
      (l.filter P).foldr (fun x acc => xor (f x) acc) false
  | [] => rfl
  | x :: xs => by
      simp only [List.foldr_cons, List.filter_cons]
      cases hp : P x with
      | true => simp only [↓reduceIte, List.foldr_cons, foldr_xor_filter_of_zero P f h0 xs]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, h0 x hp, Bool.false_xor,
            foldr_xor_filter_of_zero P f h0 xs]

private theorem foldr_xor_eq_finRange {α : Type} (f : α → Bool) :
    ∀ (l : List α),
      l.foldr (fun x acc => xor (f x) acc) false =
        (List.finRange l.length).foldr
          (fun k acc => xor (f (l[k.val]'k.isLt)) acc) false
  | [] => rfl
  | x :: xs => by
      simp only [List.length_cons, List.finRange_succ, List.foldr_cons, Fin.val_zero,
        List.getElem_cons_zero]
      congr 1
      rw [foldr_xor_eq_finRange f xs]
      let y := x :: xs
      suffices h : ∀ (L : List (Fin xs.length)),
          (L.map Fin.succ).foldr
            (fun k acc => xor (f (y[k.val]'k.isLt)) acc) false =
            L.foldr (fun k acc => xor (f (xs[k.val]'k.isLt)) acc) false from
        (h (List.finRange xs.length)).symm
      intro L
      induction L with
      | nil => rfl
      | cons k ks ih => simp only [List.map_cons, List.foldr_cons, Fin.val_succ,
          List.getElem_cons_succ, ih, y]

private theorem list_idxOf?_getElem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (_hl : l.Nodup) (k : Nat) (hk : k < l.length),
      l.idxOf? (l[k]'hk) = some k
  | [], _, _, hk => by cases hk
  | x :: xs, hl, 0, _ => by simp [List.idxOf?_cons]
  | x :: xs, hl, k + 1, hk => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hl
      have hne : x ≠ xs[k]'(by simp at hk; omega) := fun h =>
        hx_nin (h ▸ List.getElem_mem _)
      have hb : (x == xs[k]'(by simp at hk; omega)) = false := beq_false_of_ne hne
      simp only [List.getElem_cons_succ, List.idxOf?_cons, hb, Bool.false_eq_true, ↓reduceIte]
      rw [list_idxOf?_getElem xs hxs_nd k (by simp at hk; omega)]
      rfl

/-- Any homogeneous `𝔽₂` system restricted to a duplicate-free subset `coords` of coordinates
with `vecs.length < coords.length` admits a nonzero solution supported strictly on `coords`. -/
theorem f2_exists_nonzero_supported_hom_of_lt {n : Nat} (coords : List (Fin n))
    (hnd : coords.Nodup) (vecs : List (F2Vec n)) (hlt : vecs.length < coords.length) :
    ∃ a : F2Vec n,
      (∃ i ∈ coords, a i = true) ∧
      (∀ i : Fin n, i ∉ coords → a i = false) ∧
      ∀ v ∈ vecs, f2Dot v a = false := by
  let vecs' : List (F2Vec coords.length) := vecs.map fun v k => v (coords[k.val]'k.isLt)
  obtain ⟨g, hgn0, hgker⟩ :=
    f2_exists_nonzero_hom_of_lt vecs' (by simpa [vecs'] using hlt)
  let a : F2Vec n := fun i =>
    match coords.idxOf? i with
    | some k => if hk : k < coords.length then g ⟨k, hk⟩ else false
    | none => false
  have hout : ∀ i : Fin n, i ∉ coords → a i = false := fun i hi => by
    dsimp only [a]
    rw [List.idxOf?_eq_none_iff.mpr hi]
  have hag : ∀ (k : Nat) (hk : k < coords.length), a (coords[k]'hk) = g ⟨k, hk⟩ := fun k hk => by
    dsimp only [a]
    rw [list_idxOf?_getElem coords hnd k hk]
    simp [hk]
  refine ⟨a, ?_, hout, ?_⟩
  · have hkex : ∃ k : Fin coords.length, g k = true := by
      by_contra hall
      apply hgn0
      funext k
      have hk : g k ≠ true := fun ht => hall ⟨k, ht⟩
      exact Bool.eq_false_iff.mpr hk
    obtain ⟨k, hgk⟩ := hkex
    exact ⟨coords[k.val]'k.isLt, List.getElem_mem k.isLt, by rw [hag k.val k.isLt, hgk]⟩
  · intro v hv
    have hdot_eq : f2Dot v a = f2Dot (fun k => v (coords[k.val]'k.isLt)) g := by
      dsimp only [f2Dot]
      rw [foldr_xor_filter_of_zero (fun i => decide (i ∈ coords)) (fun i => v i && a i)
        (fun i hi => by
          have hnin : i ∉ coords := of_decide_eq_false hi
          simp [hout i hnin])]
      have hperm : ((List.finRange n).filter fun i => decide (i ∈ coords)).Perm coords := by
        refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) hnd).mpr fun i => ?_
        simp
      rw [foldr_xor_perm _ hperm, foldr_xor_eq_finRange]
      congr 1; funext k acc; congr 1
      rw [hag k.val k.isLt]
    rw [hdot_eq]
    exact hgker _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

end F2KernelUtils

/-! ## Section 3: `m`-Extensibility Engine (`GOR '24` `Thms 3.1–3.2`) -/

section MExtensibleEngine

/-- An assignment `σ : F2Vec n` is `F`-proper if it satisfies every clause in `F`. -/
def IsFProper {n : Nat} (F : CNF n) (σ : F2Vec n) : Prop :=
  ∀ C ∈ F, C.eval σ = true

/-- A formula `phi : CNF n` is `m`-extensible with respect to `F : CNF n` (`GOR '24` Definition 3.1,
incorporating base-case `F`-proper feasibility so `m = 0` and root states are non-vacuous):
1. Every clause of `F` belongs to `phi`.
2. There exists at least one `F`-proper assignment.
3. Any consistent `< m`-equation system `eqs` witnessed by an `F`-proper solution `σ`, together
   with any clause `C ∈ phi \ F`, admits an `F`-proper solution `τ` still satisfying `eqs` and
   satisfying `C`. -/
def IsMExtensible {n : Nat} (phi F : CNF n) (m : Nat) : Prop :=
  (∀ C ∈ F, C ∈ phi) ∧
  (∃ σ : F2Vec n, IsFProper F σ) ∧
  ∀ (eqs : List (LinLit n)) (σ : F2Vec n),
    eqs.length < m → IsFProper F σ → (∀ e ∈ eqs, e.eval σ = true) →
    ∀ C ∈ phi, C ∉ F →
    ∃ τ : F2Vec n, IsFProper F τ ∧ (∀ e ∈ eqs, e.eval τ = true) ∧ C.eval τ = true

/-- **`GOR '24` Theorem 3.1:** Every `TreeResXorProof phi` of an `m`-extensible formula `phi` has
at least `2 ^ m` leaves and total size at least `2 ^ m`. -/
theorem extensible_treeResXor_lb {n : Nat} {phi F : CNF n} {m : Nat}
    (hm : IsMExtensible phi F m) (π : TreeResXorProof phi) :
    2 ^ m ≤ π.leaves ∧ 2 ^ m ≤ π.size := by
  have htree : ∀ {D : LinClause n} (t : TreeResXorTree phi D) (eqs : List (LinLit n)),
      eqs.length ≤ m →
      (∃ σ : F2Vec n, IsFProper F σ ∧ ∀ e ∈ eqs, e.eval σ = true) →
      (∀ a : F2Vec n, IsFProper F a → (∀ e ∈ eqs, e.eval a = true) → D.eval a = false) →
      2 ^ (m - eqs.length) ≤ t.leaves := by
    intro D t
    induction t with
    | axiomClause C hC =>
        intro eqs hlen ⟨σ, hσF, hσeq⟩ hfal
        by_cases hrem : eqs.length = m
        · rw [hrem, Nat.sub_self, Nat.pow_zero]; exact TreeResXorTree.leaves_pos _
        · have hlt : eqs.length < m := lt_of_le_of_ne hlen hrem
          by_cases hCF : C ∈ F
          · have h1 := hfal σ hσF hσeq
            rw [eval_clauseToLinClause, hσF C hCF] at h1
            cases h1
          · obtain ⟨τ, hτF, hτeq, hτC⟩ := hm.2.2 eqs σ hlt hσF hσeq C hC hCF
            have h1 := hfal τ hτF hτeq
            rw [eval_clauseToLinClause, hτC] at h1
            cases h1
    | taut C S ht =>
        intro eqs _ ⟨σ, hσF, hσeq⟩ hfal
        have h1 := hfal σ hσF hσeq
        rw [isLinTautCert_sound ht σ] at h1
        cases h1
    | @weaken C₀ C W hw t ih =>
        intro eqs hlen hsat hfal
        refine ih eqs hlen hsat fun a haF haeq => ?_
        cases h0 : C₀.eval a with
        | false => rfl
        | true =>
            have h1 := isLinWeakenCert_sound hw h0
            rw [hfal a haF haeq] at h1
            cases h1
    | @resolve l C₁ C₂ C h1 h2 hs1 hs2 t₁ t₂ ih₁ ih₂ =>
        intro eqs hlen hsat hfal
        by_cases hrem : eqs.length = m
        · rw [hrem, Nat.sub_self, Nat.pow_zero]; exact TreeResXorTree.leaves_pos _
        · have hlt : eqs.length < m := lt_of_le_of_ne hlen hrem
          have hC1_fal_ext : ∀ a : F2Vec n, IsFProper F a →
              (∀ e ∈ l.neg :: eqs, e.eval a = true) → C₁.eval a = false := by
            intro a haF haeq
            have hln : l.neg.eval a = true := haeq l.neg List.mem_cons_self
            have hlF : l.eval a = false := by
              rw [LinLit.eval_neg] at hln; cases h : l.eval a <;> simp [h] at hln ⊢
            have hCF := hfal a haF fun e he => haeq e (List.mem_cons_of_mem _ he)
            cases hc : C₁.eval a with
            | false => rfl
            | true =>
                obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp hc
                rcases hs1 e he1 with rfl | heC
                · rw [hlF] at hea; cases hea
                · have ht : C.eval a = true := List.any_eq_true.mpr ⟨e, heC, hea⟩
                  rw [ht] at hCF; cases hCF
          have hC2_fal_ext : ∀ a : F2Vec n, IsFProper F a →
              (∀ e ∈ l :: eqs, e.eval a = true) → C₂.eval a = false := by
            intro a haF haeq
            have hlT : l.eval a = true := haeq l List.mem_cons_self
            have hCF := hfal a haF fun e he => haeq e (List.mem_cons_of_mem _ he)
            cases hc : C₂.eval a with
            | false => rfl
            | true =>
                obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp hc
                rcases hs2 e he2 with rfl | heC
                · rw [LinLit.eval_neg, hlT] at hea; cases hea
                · have ht : C.eval a = true := List.any_eq_true.mpr ⟨e, heC, hea⟩
                  rw [ht] at hCF; cases hCF
          by_cases hF1 : ∃ τ₁ : F2Vec n, IsFProper F τ₁ ∧ ∀ e ∈ l.neg :: eqs, e.eval τ₁ = true
          · by_cases hF2 : ∃ τ₂ : F2Vec n, IsFProper F τ₂ ∧ ∀ e ∈ l :: eqs, e.eval τ₂ = true
            · have hl1 := ih₁ (l.neg :: eqs) (by simpa using hlt) hF1 hC1_fal_ext
              have hl2 := ih₂ (l :: eqs) (by simpa using hlt) hF2 hC2_fal_ext
              have hsub : m - eqs.length = (m - (eqs.length + 1)) + 1 := by omega
              dsimp only [TreeResXorTree.leaves] at *
              rw [List.length_cons] at hl1 hl2
              rw [hsub, Nat.pow_succ, Nat.mul_two]
              exact Nat.add_le_add hl1 hl2
            · have hC1_fal : ∀ a : F2Vec n, IsFProper F a →
                  (∀ e ∈ eqs, e.eval a = true) → C₁.eval a = false := by
                intro a haF haeq
                have hln : l.neg.eval a = true := by
                  rw [LinLit.eval_neg]
                  cases hl : l.eval a with
                  | false => rfl
                  | true =>
                      exfalso
                      refine hF2 ⟨a, haF, fun e he => ?_⟩
                      rcases List.mem_cons.mp he with rfl | he'
                      · exact hl
                      · exact haeq e he'
                exact hC1_fal_ext a haF fun e he => by
                  rcases List.mem_cons.mp he with rfl | he'
                  · exact hln
                  · exact haeq e he'
              exact le_trans (ih₁ eqs hlen hsat hC1_fal)
                (Nat.le_add_right t₁.leaves t₂.leaves)
          · have hC2_fal : ∀ a : F2Vec n, IsFProper F a →
                (∀ e ∈ eqs, e.eval a = true) → C₂.eval a = false := by
              intro a haF haeq
              have hlT : l.eval a = true := by
                cases hl : l.eval a with
                | true => rfl
                | false =>
                    exfalso
                    refine hF1 ⟨a, haF, fun e he => ?_⟩
                    rcases List.mem_cons.mp he with rfl | he'
                    · rw [LinLit.eval_neg, hl]; rfl
                    · exact haeq e he'
              exact hC2_fal_ext a haF fun e he => by
                rcases List.mem_cons.mp he with rfl | he'
                · exact hlT
                · exact haeq e he'
            exact le_trans (ih₂ eqs hlen hsat hC2_fal)
              (Nat.le_add_left t₂.leaves t₁.leaves)
  obtain ⟨σ₀, hσ₀⟩ := hm.2.1
  have hleaves := htree π.tree [] (Nat.zero_le m) ⟨σ₀, hσ₀, fun _ h => by cases h⟩
    (fun _ _ _ => rfl)
  rw [List.length_nil, Nat.sub_zero] at hleaves
  exact ⟨hleaves, le_trans hleaves π.tree.leaves_le_size⟩

/-- Bridge connecting `IsMExtensible phi F m` directly to the general `prover_delayer_treeResXor_lb`
coin-game engine of `ResXorLinearAlgebraCore` at coin budget `m - 1`. -/
theorem extensible_prover_delayer_bridge {n : Nat} {phi F : CNF n} {m : Nat}
    (hm : IsMExtensible phi F m) (hpos : 1 ≤ m) (π : TreeResXorProof phi) :
    2 ^ (m - 1) ≤ π.leaves := by
  let Good : Unit → List (LinLit n) → Nat → Prop := fun _ A rem =>
    rem ≤ m - 1 ∧
      ∃ eqs : List (LinLit n), eqs.length + rem ≤ m - 1 ∧
        (∀ a : F2Vec n, IsFProper F a →
          ((∀ e ∈ A, e.eval a = true) ↔ (∀ e ∈ eqs, e.eval a = true))) ∧
        ∃ σ : F2Vec n, IsFProper F σ ∧ ∀ e ∈ eqs, e.eval σ = true
  have hleaf : ∀ (_ : Unit) A rem, Good () A rem →
      (∃ a : F2Vec n, ∀ e ∈ A, e.eval a = true) ∧
      ∀ C ∈ phi, ∃ a : F2Vec n, (∀ e ∈ A, e.eval a = true) ∧ C.eval a = true := by
    rintro _ A rem ⟨_, eqs, hlen, hequiv, σ, hσF, hσeq⟩
    have hσA : ∀ e ∈ A, e.eval σ = true := (hequiv σ hσF).mpr hσeq
    refine ⟨⟨σ, hσA⟩, fun C hC => ?_⟩
    by_cases hCF : C ∈ F
    · exact ⟨σ, hσA, hσF C hCF⟩
    · have hlt : eqs.length < m := by omega
      obtain ⟨τ, hτF, hτeq, hτC⟩ := hm.2.2 eqs σ hlt hσF hσeq C hC hCF
      exact ⟨τ, (hequiv τ hτF).mpr hτeq, hτC⟩
  have hstep : ∀ (_ : Unit) A rem (l : LinLit n), 1 ≤ rem → Good () A rem →
      (∃ a : F2Vec n, (∀ e ∈ A, e.eval a = true) ∧ l.eval a = true) →
      (∃ a : F2Vec n, (∀ e ∈ A, e.eval a = true) ∧ l.eval a = false) →
      (∃ u, Good u (l.neg :: A) rem) ∨
      (∃ u, Good u (l :: A) rem) ∨
      ((∃ u, Good u (l.neg :: A) (rem - 1)) ∧ (∃ u, Good u (l :: A) (rem - 1))) := by
    rintro _ A rem l hrem1 ⟨hrm, eqs, hlen, hequiv, σ, hσF, hσeq⟩ _ _
    by_cases h1 : ∃ σ₁ : F2Vec n, IsFProper F σ₁ ∧ ∀ e ∈ l.neg :: eqs, e.eval σ₁ = true
    · by_cases h2 : ∃ σ₂ : F2Vec n, IsFProper F σ₂ ∧ ∀ e ∈ l :: eqs, e.eval σ₂ = true
      · refine Or.inr (Or.inr ⟨⟨(), by omega, l.neg :: eqs, by simp; omega, ?_, h1⟩,
            ⟨(), by omega, l :: eqs, by simp; omega, ?_, h2⟩⟩)
        · intro a haF
          simp only [List.mem_cons, forall_eq_or_imp, hequiv a haF]
        · intro a haF
          simp only [List.mem_cons, forall_eq_or_imp, hequiv a haF]
      · refine Or.inl ⟨(), hrm, eqs, hlen, fun a haF => ?_, h1.choose, h1.choose_spec.1,
            fun e he => h1.choose_spec.2 e (List.mem_cons_of_mem _ he)⟩
        constructor
        · intro hA
          exact (hequiv a haF).mp fun e he => hA e (List.mem_cons_of_mem _ he)
        · intro heq e he
          rcases List.mem_cons.mp he with he_eq | he_in
          · subst he_eq
            rw [LinLit.eval_neg]
            cases hl : l.eval a with
            | false => rfl
            | true =>
                exfalso
                refine h2 ⟨a, haF, fun e' he' => ?_⟩
                rcases List.mem_cons.mp he' with rfl | he''
                · exact hl
                · exact heq e' he''
          · exact (hequiv a haF).mpr heq e he_in
    · refine Or.inr (Or.inl ⟨(), hrm, eqs, hlen, fun a haF => ?_, σ, hσF, hσeq⟩)
      constructor
      · intro hA
        exact (hequiv a haF).mp fun e he => hA e (List.mem_cons_of_mem _ he)
      · intro heq e he
        rcases List.mem_cons.mp he with he_eq | he_in
        · subst he_eq
          cases hl : e.eval a with
          | true => rfl
          | false =>
              exfalso
              refine h1 ⟨a, haF, fun e' he' => ?_⟩
              rcases List.mem_cons.mp he' with rfl | he''
              · rw [LinLit.eval_neg, hl]; rfl
              · exact heq e' he''
        · exact (hequiv a haF).mpr heq e he_in
  obtain ⟨σ₀, hσ₀⟩ := hm.2.1
  exact prover_delayer_treeResXor_lb Good hleaf hstep π.tree () [] (m - 1)
    ⟨le_rfl, [], by simp, fun _ _ => Iff.rfl, σ₀, hσ₀, fun _ h => by cases h⟩
    (fun _ _ => rfl)

/-- **`GOR '24` Theorem 3.2:** Every semantic-rule blackboard `Res(⊕)` refutation `π` of an
`m`-extensible formula `phi` has clause space at least `m` (`m ≤ resXorSemClauseSpace π`). -/
theorem extensible_resXorSemSpace_lb {n : Nat} {phi F : CNF n} {m : Nat}
    (hm : IsMExtensible phi F m) (π : ResXorSemSpaceProof phi) :
    m ≤ resXorSemClauseSpace π := by
  by_contra hlt
  have hlt' : resXorSemClauseSpace π < m := Nat.lt_of_not_le hlt
  have hstep : ∀ (ss : List (ResXorSemSpaceStep n)) (cfg : List (LinClause n)),
      resXorSemSpaceValid phi cfg ss →
      (∀ cfg' ∈ resXorSemSpaceTrace cfg ss, cfgResXorClauseSpace cfg' < m) →
      (∃ σ : F2Vec n, IsFProper F σ ∧ ∀ C ∈ cfg, C.eval σ = true) →
      ∃ σ' : F2Vec n, IsFProper F σ' ∧ ∀ C ∈ resXorSemSpaceRun cfg ss, C.eval σ' = true := by
    intro ss
    induction ss with
    | nil =>
        intro cfg _ _ hsat
        exact hsat
    | cons s rest ih =>
        intro cfg hval htr ⟨σ, hσF, hσcfg⟩
        obtain ⟨hs, hrest⟩ := hval
        have hcfg_lt : cfgResXorClauseSpace cfg < m :=
          htr cfg List.mem_cons_self
        have hnext_sat : ∃ σ₁ : F2Vec n, IsFProper F σ₁ ∧ ∀ C ∈ s.next cfg, C.eval σ₁ = true := by
          cases s with
          | axiomClause C =>
              by_cases hCF : C ∈ F
              · refine ⟨σ, hσF, fun D hD => ?_⟩
                rcases List.mem_append.mp hD with h1 | h2
                · exact hσcfg D h1
                · rcases List.mem_singleton.mp h2 with rfl
                  rw [eval_clauseToLinClause]
                  exact hσF C hCF
              · let uniqueSets := (cfg.map linClauseSet).toFinset
                let eqs : List (LinLit n) :=
                  uniqueSets.toList.filterMap fun S => S.toList.find? (fun l => l.eval σ)
                have heqsLen : eqs.length < m := by
                  have h1 : eqs.length ≤ uniqueSets.toList.length := by
                    dsimp only [eqs]; exact List.length_filterMap_le _ _
                  have h2 : uniqueSets.toList.length = uniqueSets.card := Finset.length_toList _
                  have h3 : uniqueSets.card = cfgResXorClauseSpace cfg := rfl
                  omega
                have heqsSat : ∀ e ∈ eqs, e.eval σ = true := by
                  intro e he
                  obtain ⟨S, _, hfind⟩ := List.mem_filterMap.mp he
                  exact List.find?_some (p := fun l : LinLit n => l.eval σ) hfind
                obtain ⟨τ, hτF, hτeq, hτC⟩ := hm.2.2 eqs σ heqsLen hσF heqsSat C hs hCF
                refine ⟨τ, hτF, fun D hD => ?_⟩
                rcases List.mem_append.mp hD with h1 | h2
                · have hSmem : linClauseSet D ∈ uniqueSets :=
                    List.mem_toFinset.mpr (List.mem_map.mpr ⟨D, h1, rfl⟩)
                  have hDtrue := hσcfg D h1
                  obtain ⟨l, hlD, hlσ⟩ := List.any_eq_true.mp hDtrue
                  have hlS : l ∈ (linClauseSet D).toList :=
                    Finset.mem_toList.mpr (List.mem_toFinset.mpr hlD)
                  have hfind_ne : (linClauseSet D).toList.find? (fun e => e.eval σ) ≠ none := by
                    intro hnone
                    have hf := List.find?_eq_none.mp hnone l hlS
                    exact hf hlσ
                  cases hres : (linClauseSet D).toList.find? (fun e => e.eval σ) with
                  | none => exact absurd hres hfind_ne
                  | some l₀ =>
                      have hl0_S : l₀ ∈ (linClauseSet D).toList := List.mem_of_find?_eq_some hres
                      have hl0_D : l₀ ∈ D := List.mem_toFinset.mp (Finset.mem_toList.mp hl0_S)
                      have hl0_eqs : l₀ ∈ eqs := List.mem_filterMap.mpr
                        ⟨linClauseSet D, Finset.mem_toList.mpr hSmem, hres⟩
                      exact List.any_eq_true.mpr ⟨l₀, hl0_D, hτeq l₀ hl0_eqs⟩
                · rcases List.mem_singleton.mp h2 with rfl
                  rw [eval_clauseToLinClause]; exact hτC
          | taut C =>
              exact ⟨σ, hσF, fun D hD => by
                rcases List.mem_append.mp hD with h1 | h2
                · exact hσcfg D h1
                · rcases List.mem_singleton.mp h2 with rfl; exact hs σ⟩
          | weaken idx C =>
              obtain ⟨C₀, hget, himp⟩ := hs
              exact ⟨σ, hσF, fun D hD => by
                rcases List.mem_append.mp hD with h1 | h2
                · exact hσcfg D h1
                · rcases List.mem_singleton.mp h2 with rfl
                  exact himp σ (hσcfg C₀ (List.mem_of_getElem? hget))⟩
          | resolve l iL iR C =>
              obtain ⟨C₁, C₂, hL, hR, _, _, hc1, hc2⟩ := hs
              have hC1 := hσcfg C₁ (List.mem_of_getElem? hL)
              have hC2 := hσcfg C₂ (List.mem_of_getElem? hR)
              refine ⟨σ, hσF, fun D hD => ?_⟩
              rcases List.mem_append.mp hD with h1 | h2
              · exact hσcfg D h1
              · rcases List.mem_singleton.mp h2 with rfl
                cases hl : l.eval σ with
                | false =>
                    obtain ⟨e, he1, heσ⟩ := List.any_eq_true.mp hC1
                    rcases hc1 e he1 with rfl | heC
                    · rw [hl] at heσ; cases heσ
                    · exact List.any_eq_true.mpr ⟨e, heC, heσ⟩
                | true =>
                    obtain ⟨e, he2, heσ⟩ := List.any_eq_true.mp hC2
                    rcases hc2 e he2 with rfl | heC
                    · rw [LinLit.eval_neg, hl] at heσ; cases heσ
                    · exact List.any_eq_true.mpr ⟨e, heC, heσ⟩
          | erase keep =>
              refine ⟨σ, hσF, fun D hD => ?_⟩
              dsimp only [ResXorSemSpaceStep.next] at hD
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hD
              have hlti : i < cfg.length := hs.2 i hi
              rw [bbGetD_eq_getElem cfg hlti []]
              exact hσcfg _ (List.getElem_mem hlti)
        exact ih (s.next cfg) hrest
          (fun cfg' hcfg' => htr cfg' (List.mem_cons_of_mem _ hcfg')) hnext_sat
  obtain ⟨σ₀, hσ₀⟩ := hm.2.1
  obtain ⟨σ', _, hsatRun⟩ := hstep π.steps [] π.valid
    (fun cfg' hcfg' => lt_of_le_of_lt (cfgResXorClauseSpace_le_resXorSemClauseSpace π hcfg') hlt')
    ⟨σ₀, hσ₀, fun _ h => by cases h⟩
  have hnil := hsatRun [] π.derives_nil
  cases hnil

/-- Certified blackboard `Res(⊕)` space lower bound (`m ≤ resXorClauseSpace π`) for any
`m`-extensible formula `phi`. -/
theorem extensible_resXorSpace_lb {n : Nat} {phi F : CNF n} {m : Nat}
    (hm : IsMExtensible phi F m) (π : ResXorSpaceProof phi) :
    m ≤ resXorClauseSpace π := by
  let πs := resXorSpace_to_semSpace π
  rw [← πs.2]
  exact extensible_resXorSemSpace_lb hm πs.1

end MExtensibleEngine

/-! ## Section 4: Weak Pigeonhole Principle `PHP_n^m` (`Lem 3.3` & `Thm 3.4`) -/

section PHPMNLowerBounds

/-- Variable index `x_{i, j}` (`i * n + j`) for pigeon `i : Fin m` and hole `j : Fin n`. -/
def phpMNVar (m n : Nat) (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val + 1 ≤ m := Nat.succ_le_of_lt i.isLt
    have hmul : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at hmul
    omega⟩

/-- Injectivity of `phpMNVar m n`. -/
theorem phpMNVar_inj {m n : Nat} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (h : phpMNVar m n i₁ j₁ = phpMNVar m n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.val * n + j₁.val = i₂.val * n + j₂.val := congrArg Fin.val h
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  have hi : i₁.val = i₂.val := by
    cases Nat.lt_trichotomy i₁.val i₂.val with
    | inl hlt =>
        have hle : (i₁.val + 1) * n ≤ i₂.val * n := Nat.mul_le_mul_right n hlt
        rw [Nat.succ_mul] at hle; omega
    | inr hge =>
        rcases hge with heq | hgt
        · exact heq
        · have hle : (i₂.val + 1) * n ≤ i₁.val * n := Nat.mul_le_mul_right n hgt
          rw [Nat.succ_mul] at hle; omega
  have hj : j₁.val = j₂.val := by rw [hi] at hv; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Decode a variable index `v : Fin (m * n)` back to `(pigeon, hole)`. -/
def decodePhpMNVar (m n : Nat) (v : Fin (m * n)) : Fin m × Fin n :=
  if hn : n = 0 then
    False.elim (by subst hn; exact Nat.not_lt_zero _ v.isLt)
  else
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    (⟨v.val / n, by
      cases Nat.lt_or_ge (v.val / n) m with
      | inl hlt => exact hlt
      | inr hge =>
          exfalso
          have hmul : m * n ≤ (v.val / n) * n := Nat.mul_le_mul_right n hge
          have hdm := Nat.div_add_mod v.val n
          rw [Nat.mul_comm] at hdm
          omega⟩,
     ⟨v.val % n, Nat.mod_lt v.val hn_pos⟩)

/-- `phpMNVar` left-inverts `decodePhpMNVar`. -/
@[simp] theorem phpMNVar_decodePhpMNVar (m n : Nat) (v : Fin (m * n)) :
    phpMNVar m n (decodePhpMNVar m n v).1 (decodePhpMNVar m n v).2 = v := by
  by_cases hn : n = 0
  · subst hn; exact False.elim (Nat.not_lt_zero _ v.isLt)
  · ext
    simp only [decodePhpMNVar, hn, ↓reduceDIte, phpMNVar]
    have hdm := Nat.div_add_mod v.val n
    rw [Nat.mul_comm] at hdm
    exact hdm

/-- Pigeon totality clause `P_i = ⋁_{j < n} x_{i, j}` in `PHP_n^m`. -/
def phpMNTotalityClause (m n : Nat) (i : Fin m) : Clause (m * n) :=
  (List.finRange n).map (fun j => ⟨phpMNVar m n i j, true⟩)

/-- Hole injectivity clause `H_{i₁, i₂, j} = ¬x_{i₁, j} ∨ ¬x_{i₂, j}` in `PHP_n^m`. -/
def phpMNInjectivityClause (m n : Nat) (i₁ i₂ : Fin m) (j : Fin n) : Clause (m * n) :=
  [⟨phpMNVar m n i₁ j, false⟩, ⟨phpMNVar m n i₂ j, false⟩]

/-- All pigeon totality axioms `{P_i : i < m}` of `PHP_n^m`. -/
def phpMNPigeonsCNF (m n : Nat) : CNF (m * n) :=
  (List.finRange m).map (phpMNTotalityClause m n)

/-- All hole injectivity axioms `HOLES_n^m` (`H_{i₁, i₂, j}` with `i₁ < i₂`). -/
def phpMNHolesCNF (m n : Nat) : CNF (m * n) :=
  (List.finRange m).flatMap fun i₁ =>
    ((List.finRange m).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
      (List.finRange n).map fun j => phpMNInjectivityClause m n i₁ i₂ j

/-- Full weak Pigeonhole Principle formula `PHP_n^m` (`phpMNPigeonsCNF m n ++ phpMNHolesCNF m n`). -/
def phpMN_CNF (m n : Nat) : CNF (m * n) :=
  phpMNPigeonsCNF m n ++ phpMNHolesCNF m n

/-- For `m = n + 1`, `phpMN_CNF (n + 1) n` coincides definitionally with `phpCNF n`. -/
theorem phpMN_CNF_succ_eq (n : Nat) : phpMN_CNF (n + 1) n = phpCNF n := rfl

/-- Characterization of `HOLES_n^m`-proper assignments (`partial injective mappings`). -/
theorem phpMNHolesCNF_proper_iff (m n : Nat) (σ : F2Vec (m * n)) :
    IsFProper (phpMNHolesCNF m n) σ ↔
      ∀ (i₁ i₂ : Fin m), i₁ ≠ i₂ → ∀ j : Fin n,
        ¬ (σ (phpMNVar m n i₁ j) = true ∧ σ (phpMNVar m n i₂ j) = true) := by
  constructor
  · intro h i₁ i₂ hne j ⟨h1, h2⟩
    rcases Nat.lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · have hc : phpMNInjectivityClause m n i₁ i₂ j ∈ phpMNHolesCNF m n := by
        dsimp only [phpMNHolesCNF]
        exact List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁,
          List.mem_flatMap.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hlt⟩,
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩
      have hev := h _ hc
      simp [phpMNInjectivityClause, Clause.eval, Lit.eval, h1, h2] at hev
    · exact hne (Fin.ext heq)
    · have hc : phpMNInjectivityClause m n i₂ i₁ j ∈ phpMNHolesCNF m n := by
        dsimp only [phpMNHolesCNF]
        exact List.mem_flatMap.mpr ⟨i₂, List.mem_finRange i₂,
          List.mem_flatMap.mpr ⟨i₁, List.mem_filter.mpr ⟨List.mem_finRange i₁, decide_eq_true hgt⟩,
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩
      have hev := h _ hc
      simp [phpMNInjectivityClause, Clause.eval, Lit.eval, h1, h2] at hev
  · intro h C hC
    dsimp only [phpMNHolesCNF] at hC
    obtain ⟨i₁, _, hC1⟩ := List.mem_flatMap.mp hC
    obtain ⟨i₂, hi2, hC2⟩ := List.mem_flatMap.mp hC1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC2
    have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi2).2
    have hne : i₁ ≠ i₂ := fun heq => by subst heq; exact Nat.lt_irrefl _ hlt
    have hnot := h i₁ i₂ hne j
    simp only [phpMNInjectivityClause, Clause.eval_cons, Clause.eval_nil, Lit.eval, beq_false,
      Bool.or_false, Bool.or_eq_true]
    cases h1 : σ (phpMNVar m n i₁ j) <;> cases h2 : σ (phpMNVar m n i₂ j)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hnot ⟨h1, h2⟩)

/-- Non-empty pigeon axioms cannot belong to `HOLES_n^m` (`C ∈ phpMNPigeonsCNF` has positive
literals, whereas `phpMNHolesCNF` clauses have only negated literals). -/
theorem phpMNTotalityClause_not_mem_holes {m n : Nat} (hn : 1 ≤ n) (i : Fin m) :
    phpMNTotalityClause m n i ∉ phpMNHolesCNF m n := by
  intro hm
  dsimp only [phpMNHolesCNF] at hm
  obtain ⟨i₁, _, hm1⟩ := List.mem_flatMap.mp hm
  obtain ⟨i₂, _, hm2⟩ := List.mem_flatMap.mp hm1
  obtain ⟨j, _, heq⟩ := List.mem_map.mp hm2
  have hmem : (⟨phpMNVar m n i ⟨0, hn⟩, true⟩ : Lit (m * n)) ∈ phpMNTotalityClause m n i :=
    List.mem_map.mpr ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩
  rw [← heq] at hmem
  simp [phpMNInjectivityClause] at hmem

/-- Core `k ≤ n - 1` extension lemma (`GOR '24` Lemma 3.3 with `[GOR24-E2]` explicit guard):
any `HOLES_n^m`-proper solution of `≤ n - 1` linear equations can be modified to a
`HOLES_n^m`-proper solution also satisfying any chosen pigeon axiom `P_i` when `k < n`. -/
theorem phpMN_extensible_aux (m n : Nat) (eqs : List (LinLit (m * n))) (hle : eqs.length < n)
    (σ : F2Vec (m * n)) (hσF : IsFProper (phpMNHolesCNF m n) σ)
    (hσeq : ∀ e ∈ eqs, e.eval σ = true) (i : Fin m) :
    ∃ τ : F2Vec (m * n),
      IsFProper (phpMNHolesCNF m n) τ ∧
      (∀ e ∈ eqs, e.eval τ = true) ∧
      (phpMNTotalityClause m n i).eval τ = true := by
  classical
  let onesList : F2Vec (m * n) → List (Fin (m * n)) := fun a =>
    (List.finRange (m * n)).filter (fun v => a v)
  let hasWeight (w : Nat) : Prop :=
    ∃ a : F2Vec (m * n), IsFProper (phpMNHolesCNF m n) a ∧
      (∀ e ∈ eqs, e.eval a = true) ∧ (onesList a).length = w
  have hex : ∃ w, hasWeight w := ⟨(onesList σ).length, σ, hσF, hσeq, rfl⟩
  let wMin := Nat.find hex
  obtain ⟨σ₀, hσ0F, hσ0eq, hσ0len⟩ := Nat.find_spec hex
  have hmin : ∀ a : F2Vec (m * n), IsFProper (phpMNHolesCNF m n) a →
      (∀ e ∈ eqs, e.eval a = true) → wMin ≤ (onesList a).length := fun a haF haeq =>
    Nat.find_min' hex ⟨a, haF, haeq, rfl⟩
  -- Auxiliary helper: flipping 1s inside `onesList a` strictly shrinks `onesList` while keeping properness.
  have hshrink_proper : ∀ (a ρ : F2Vec (m * n)),
      IsFProper (phpMNHolesCNF m n) a →
      (∀ v : Fin (m * n), v ∉ onesList a → ρ v = false) →
      (∃ v ∈ onesList a, ρ v = true) →
      IsFProper (phpMNHolesCNF m n) (f2Add a ρ) ∧
        (onesList (f2Add a ρ)).length < (onesList a).length := by
    intro a ρ haF hout ⟨v₀, hv₀, hρv0⟩
    have hsub : ∀ v, v ∈ onesList (f2Add a ρ) → v ∈ onesList a := by
      intro v hv
      have hva : (f2Add a ρ) v = true := (List.mem_filter.mp hv).2
      have ha_true : a v = true := by
        by_contra hna
        have hvn : v ∉ onesList a := fun hm => hna (List.mem_filter.mp hm).2
        have h0 : ρ v = false := hout v hvn
        have hfalse : a v = false := Bool.eq_false_iff.mpr hna
        simp [f2Add, hfalse, h0] at hva
      exact List.mem_filter.mpr ⟨List.mem_finRange v, ha_true⟩
    refine ⟨?_, ?_⟩
    · refine (phpMNHolesCNF_proper_iff m n (f2Add a ρ)).mpr fun i₁ i₂ hne j ⟨h1, h2⟩ => ?_
      have hmem1 : a (phpMNVar m n i₁ j) = true :=
        (List.mem_filter.mp (hsub _ (List.mem_filter.mpr ⟨List.mem_finRange _, h1⟩))).2
      have hmem2 : a (phpMNVar m n i₂ j) = true :=
        (List.mem_filter.mp (hsub _ (List.mem_filter.mpr ⟨List.mem_finRange _, h2⟩))).2
      exact (phpMNHolesCNF_proper_iff m n a).mp haF i₁ i₂ hne j ⟨hmem1, hmem2⟩
    · have hnd1 : (onesList (f2Add a ρ)).Nodup := (List.nodup_finRange _).filter _
      have hv0_not : v₀ ∉ onesList (f2Add a ρ) := by
        intro hm
        have h1 : (f2Add a ρ) v₀ = true := (List.mem_filter.mp hm).2
        have ha0 : a v₀ = true := (List.mem_filter.mp hv₀).2
        simp [f2Add, ha0, hρv0] at h1
      have hsub_cons : ∀ v, v ∈ v₀ :: onesList (f2Add a ρ) → v ∈ onesList a := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hv₀
        · exact hsub v hv'
      have hnd_cons : (v₀ :: onesList (f2Add a ρ)).Nodup := List.nodup_cons.mpr ⟨hv0_not, hnd1⟩
      have hle := nodup_length_le_of_subset (v₀ :: onesList (f2Add a ρ)) (onesList a)
        hnd_cons hsub_cons
      simp only [List.length_cons] at hle
      omega
  -- Part 1: minimality forces `(onesList σ₀).length ≤ eqs.length`.
  have hw_le : (onesList σ₀).length ≤ eqs.length := by
    by_contra hgt
    have hlt' : eqs.length < (onesList σ₀).length := Nat.lt_of_not_le hgt
    have hndI : (onesList σ₀).Nodup := (List.nodup_finRange _).filter _
    obtain ⟨τ, hτex, hτout, hτker⟩ :=
      f2_exists_nonzero_supported_hom_of_lt (onesList σ₀) hndI (eqs.map LinLit.vec)
        (by simpa using hlt')
    obtain ⟨hτF, hτlen⟩ := hshrink_proper σ₀ τ hσ0F hτout hτex
    have hτeq : ∀ e ∈ eqs, e.eval (f2Add σ₀ τ) = true := fun e he => by
      have hdot : f2Dot e.vec τ = false := hτker e.vec (List.mem_map.mpr ⟨e, he, rfl⟩)
      have h0 := hσ0eq e he
      dsimp only [LinLit.eval] at h0 ⊢
      rw [f2Dot_add_right_ext, hdot, Bool.xor_false]
      exact h0
    have hm1 := hmin (f2Add σ₀ τ) hτF hτeq
    omega
  -- Part 2: check if `σ₀` already satisfies `P_i`; otherwise enlarge onto empty holes.
  by_cases hsat : (phpMNTotalityClause m n i).eval σ₀ = true
  · exact ⟨σ₀, hσ0F, hσ0eq, hsat⟩
  · have hpi0 : ∀ j : Fin n, σ₀ (phpMNVar m n i j) = false := fun j => by
      cases hv : σ₀ (phpMNVar m n i j) with
      | false => rfl
      | true =>
          exfalso; apply hsat
          refine (Clause.eval_eq_true_iff _ _).mpr ?_
          exact ⟨⟨phpMNVar m n i j, true⟩, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
            by simp [Lit.eval, hv]⟩
    let emptyHoles : List (Fin n) :=
      (List.finRange n).filter fun j => !((List.finRange m).any fun s => σ₀ (phpMNVar m n s j))
    let usedHoles : List (Fin n) :=
      (List.finRange n).filter fun j => (List.finRange m).any fun s => σ₀ (phpMNVar m n s j)
    have hsplit_holes : emptyHoles.length + usedHoles.length = n := by
      have hperm := List.length_finRange (n := n)
      suffices h : ∀ l : List (Fin n),
          (l.filter fun j => !((List.finRange m).any fun s => σ₀ (phpMNVar m n s j))).length +
          (l.filter fun j => (List.finRange m).any fun s => σ₀ (phpMNVar m n s j)).length =
            l.length by
        simpa [emptyHoles, usedHoles, hperm] using h (List.finRange n)
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.filter_cons]
          cases (List.finRange m).any fun s => σ₀ (phpMNVar m n s x) <;>
            simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] <;> omega
    have hused_le : usedHoles.length ≤ (onesList σ₀).length := by
      let projHoles := (onesList σ₀).map fun v => (decodePhpMNVar m n v).2
      have hsub_u : ∀ j ∈ usedHoles, j ∈ projHoles := by
        intro j hj
        have hany := (List.mem_filter.mp hj).2
        obtain ⟨s, _, hs⟩ := List.any_eq_true.mp hany
        refine List.mem_map.mpr ⟨phpMNVar m n s j, List.mem_filter.mpr ⟨List.mem_finRange _, hs⟩, ?_⟩
        have hinj := phpMNVar_inj (phpMNVar_decodePhpMNVar m n (phpMNVar m n s j))
        exact hinj.2
      have hnd_u : usedHoles.Nodup := (List.nodup_finRange n).filter _
      have hlen := nodup_length_le_of_subset usedHoles projHoles hnd_u hsub_u
      simpa [projHoles] using hlen
    let emptyPairs : List (Fin (m * n)) := emptyHoles.map (phpMNVar m n i)
    let coords := onesList σ₀ ++ emptyPairs
    have hnd_ep : emptyPairs.Nodup := by
      refine ((List.nodup_finRange n).filter _).map ?_
      intro j₁ j₂ heq
      exact (phpMNVar_inj heq).2
    have hnd_coords : coords.Nodup := by
      refine List.nodup_append.mpr ⟨(List.nodup_finRange _).filter _, hnd_ep, ?_⟩
      intro v hvI w hvE heq
      subst heq
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hvE
      have h1 : σ₀ (phpMNVar m n i j) = true := (List.mem_filter.mp hvI).2
      rw [hpi0 j] at h1; cases h1
    have hcoords_len : eqs.length < coords.length := by
      have h1 : coords.length = (onesList σ₀).length + emptyHoles.length := by
        simp [coords, emptyPairs]
      omega
    obtain ⟨ρ, hρex, hρout, hρker⟩ :=
      f2_exists_nonzero_supported_hom_of_lt coords hnd_coords (eqs.map LinLit.vec)
        (by simpa using hcoords_len)
    have hρ_on_empty : ∃ j ∈ emptyHoles, ρ (phpMNVar m n i j) = true := by
      by_contra hnone
      have houtI : ∀ v : Fin (m * n), v ∉ onesList σ₀ → ρ v = false := fun v hvI => by
        by_cases hvE : v ∈ emptyPairs
        · obtain ⟨j, hjE, rfl⟩ := List.mem_map.mp hvE
          exact Bool.eq_false_iff.mpr fun ht => hnone ⟨j, hjE, ht⟩
        · exact hρout v (fun hm => by rcases List.mem_append.mp hm with h1 | h2 <;> contradiction)
      have hexI : ∃ v ∈ onesList σ₀, ρ v = true := by
        obtain ⟨v, hvC, hρv⟩ := hρex
        rcases List.mem_append.mp hvC with h1 | h2
        · exact ⟨v, h1, hρv⟩
        · obtain ⟨j, hjE, rfl⟩ := List.mem_map.mp h2
          exact False.elim (hnone ⟨j, hjE, hρv⟩)
      obtain ⟨hρF, hρlen⟩ := hshrink_proper σ₀ ρ hσ0F houtI hexI
      have hρeq : ∀ e ∈ eqs, e.eval (f2Add σ₀ ρ) = true := fun e he => by
        have hdot : f2Dot e.vec ρ = false := hρker e.vec (List.mem_map.mpr ⟨e, he, rfl⟩)
        have h0 := hσ0eq e he
        dsimp only [LinLit.eval] at h0 ⊢
        rw [f2Dot_add_right_ext, hdot, Bool.xor_false]; exact h0
      have hm1 := hmin (f2Add σ₀ ρ) hρF hρeq
      omega
    refine ⟨f2Add σ₀ ρ, ?_, ?_, ?_⟩
    · refine (phpMNHolesCNF_proper_iff m n (f2Add σ₀ ρ)).mpr fun i₁ i₂ hne j ⟨h1, h2⟩ => ?_
      have horigin : ∀ (s : Fin m), s ≠ i → (f2Add σ₀ ρ) (phpMNVar m n s j) = true →
          σ₀ (phpMNVar m n s j) = true := by
        intro s hsne htrue
        have hnotE : phpMNVar m n s j ∉ emptyPairs := by
          intro hm
          obtain ⟨j', _, heq⟩ := List.mem_map.mp hm
          exact hsne (phpMNVar_inj heq).1.symm
        by_contra hfalse
        have hf0 : σ₀ (phpMNVar m n s j) = false := Bool.eq_false_iff.mpr hfalse
        have hnotI : phpMNVar m n s j ∉ onesList σ₀ := fun hm =>
          hfalse (List.mem_filter.mp hm).2
        have hnotC : phpMNVar m n s j ∉ coords := fun hm => by
          rcases List.mem_append.mp hm with hI | hE
          · exact hnotI hI
          · exact hnotE hE
        have hρ0 : ρ (phpMNVar m n s j) = false := hρout _ hnotC
        simp [f2Add, hf0, hρ0] at htrue
      by_cases hi1 : i₁ = i
      · subst hi1
        have hs2 := horigin i₂ hne.symm h2
        have hnotEmpty : j ∉ emptyHoles := by
          intro hjE
          have hany := (List.mem_filter.mp hjE).2
          have hsome : (List.finRange m).any (fun s => σ₀ (phpMNVar m n s j)) = true :=
            List.any_eq_true.mpr ⟨i₂, List.mem_finRange i₂, hs2⟩
          rw [hsome] at hany; cases hany
        have hnotE : phpMNVar m n i₁ j ∉ emptyPairs := by
          intro hm
          obtain ⟨j', hj', heq⟩ := List.mem_map.mp hm
          exact hnotEmpty ((phpMNVar_inj heq).2 ▸ hj')
        have hρ0 : ρ (phpMNVar m n i₁ j) = false := by
          by_contra hnt
          have hmemC : phpMNVar m n i₁ j ∈ coords := by
            by_contra hnotC
            have := hρout _ hnotC
            exact hnt this
          rcases List.mem_append.mp hmemC with hI | hE
          · have htr : σ₀ (phpMNVar m n i₁ j) = true := (List.mem_filter.mp hI).2
            rw [hpi0 j] at htr; cases htr
          · exact hnotE hE
        have h1' : (f2Add σ₀ ρ) (phpMNVar m n i₁ j) = false := by
          simp [f2Add, hpi0 j, hρ0]
        rw [h1'] at h1; cases h1
      · have hs1 := horigin i₁ hi1 h1
        have hnotEmpty : j ∉ emptyHoles := by
          intro hjE
          have hany := (List.mem_filter.mp hjE).2
          have hsome : (List.finRange m).any (fun s => σ₀ (phpMNVar m n s j)) = true :=
            List.any_eq_true.mpr ⟨i₁, List.mem_finRange i₁, hs1⟩
          rw [hsome] at hany; cases hany
        by_cases hi2 : i₂ = i
        · subst hi2
          have hnotE : phpMNVar m n i₂ j ∉ emptyPairs := by
            intro hm
            obtain ⟨j', hj', heq⟩ := List.mem_map.mp hm
            exact hnotEmpty ((phpMNVar_inj heq).2 ▸ hj')
          have hρ0 : ρ (phpMNVar m n i₂ j) = false := by
            by_contra hnt
            have hmemC : phpMNVar m n i₂ j ∈ coords := by
              by_contra hnotC
              have := hρout _ hnotC
              exact hnt this
            rcases List.mem_append.mp hmemC with hI | hE
            · have htr : σ₀ (phpMNVar m n i₂ j) = true := (List.mem_filter.mp hI).2
              rw [hpi0 j] at htr; cases htr
            · exact hnotE hE
          have h2' : (f2Add σ₀ ρ) (phpMNVar m n i₂ j) = false := by
            simp [f2Add, hpi0 j, hρ0]
          rw [h2'] at h2; cases h2
        · have hs2 := horigin i₂ hi2 h2
          exact (phpMNHolesCNF_proper_iff m n σ₀).mp hσ0F i₁ i₂ hne j ⟨hs1, hs2⟩
    · intro e he
      have hdot : f2Dot e.vec ρ = false := hρker e.vec (List.mem_map.mpr ⟨e, he, rfl⟩)
      have h0 := hσ0eq e he
      dsimp only [LinLit.eval] at h0 ⊢
      rw [f2Dot_add_right_ext, hdot, Bool.xor_false]; exact h0
    · obtain ⟨j, _, hρj⟩ := hρ_on_empty
      refine (Clause.eval_eq_true_iff _ _).mpr ?_
      exact ⟨⟨phpMNVar m n i j, true⟩, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
        by simp [Lit.eval, f2Add, hpi0 j, hρj]⟩

/-- **`GOR '24` Lemma 3.3:** `PHP_n^m` (`phpMN_CNF m n`) is `(n - 1)`-extensible with respect
to `HOLES_n^m` (`phpMNHolesCNF m n`). -/
theorem phpMN_extensible (m n : Nat) :
    IsMExtensible (phpMN_CNF m n) (phpMNHolesCNF m n) (n - 1) := by
  refine ⟨fun _ hC => List.mem_append_right _ hC, ?_, ?_⟩
  · refine ⟨f2Zero (m * n), (phpMNHolesCNF_proper_iff m n (f2Zero (m * n))).mpr ?_⟩
    intro i₁ i₂ _ j ⟨h1, _⟩
    cases h1
  · intro eqs σ heqLen hσF hσeq C hC hCF
    rcases List.mem_append.mp hC with hP | hH
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
      exact phpMN_extensible_aux m n eqs (by omega) σ hσF hσeq i
    · exact False.elim (hCF hH)

/-- **`GOR '24` Theorem 3.4:** Unconditional `2 ^ (n - 1)` tree-like `Res(⊕)` size/leaf lower
bound and `n - 1` semantic/syntactic blackboard `Res(⊕)` space lower bound for `PHP_n^m`. -/
theorem phpMN_treeResXor_and_space_lb (m n : Nat) :
    (∀ π : TreeResXorProof (phpMN_CNF m n), 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ (n - 1) ≤ π.size) ∧
    (∀ π : ResXorSemSpaceProof (phpMN_CNF m n), n - 1 ≤ resXorSemClauseSpace π) ∧
    (∀ π : ResXorSpaceProof (phpMN_CNF m n), n - 1 ≤ resXorClauseSpace π) :=
  ⟨fun π => extensible_treeResXor_lb (phpMN_extensible m n) π,
   fun π => extensible_resXorSemSpace_lb (phpMN_extensible m n) π,
   fun π => extensible_resXorSpace_lb (phpMN_extensible m n) π⟩

/-- Specializing `GOR '24` Lemma 3.3 to `phpCNF n` (`m = n + 1`). -/
theorem phpCNF_extensible (n : Nat) :
    IsMExtensible (phpCNF n) (phpMNHolesCNF (n + 1) n) (n - 1) := by
  simpa [phpMN_CNF_succ_eq] using phpMN_extensible (n + 1) n

/-- Unconditional `2 ^ (n - 1)` tree-like `Res(⊕)` leaf and size lower bound for `phpCNF n`. -/
theorem phpCNF_treeResXor_exp_lb (n : Nat) (π : TreeResXorProof (phpCNF n)) :
    2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ (n - 1) ≤ π.size :=
  extensible_treeResXor_lb (phpCNF_extensible n) π

/-- Unconditional `n - 1` semantic blackboard `Res(⊕)` clause-space lower bound for `phpCNF n`. -/
theorem phpCNF_resXorSemSpace_lb (n : Nat) (π : ResXorSemSpaceProof (phpCNF n)) :
    n - 1 ≤ resXorSemClauseSpace π :=
  extensible_resXorSemSpace_lb (phpCNF_extensible n) π

/-- Unconditional `n - 1` certified blackboard `Res(⊕)` clause-space lower bound for `phpCNF n`. -/
theorem phpCNF_resXorSpace_lb (n : Nat) (π : ResXorSpaceProof (phpCNF n)) :
    n - 1 ≤ resXorClauseSpace π :=
  extensible_resXorSpace_lb (phpCNF_extensible n) π

private structure PHPSeg {n : Nat} (base : List (Clause ((n + 1) * n)))
    (target : Clause ((n + 1) * n)) (B : Nat) where
  steps : List (ResSpaceStep ((n + 1) * n))
  valid : resSpaceValid (phpCNF n) base steps = true
  run_eq : resSpaceRun base steps = base ++ [target]
  trace_le : ∀ m ∈ resSpaceTrace base steps, m.length ≤ B

private def phpNegClause (n : Nat) (pref : List (Fin (n + 1) × Fin n)) :
    Clause ((n + 1) * n) :=
  pref.map fun x => ⟨phpVar n x.1 x.2, false⟩

private def phpStripClause (n : Nat) (p : Fin (n + 1)) (pref : List (Fin (n + 1) × Fin n))
    (H : List (Fin n)) : Clause ((n + 1) * n) :=
  phpNegClause n pref ++ H.map fun h => ⟨phpVar n p h, true⟩

private theorem map_getD_range_php {α : Type} (dflt : α) (base ext : List α) :
    (List.range base.length).map (fun i => (base ++ ext).getD i dflt) = base := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.length_map, List.length_range] at hi1
    rw [List.getElem_map, List.getElem_range]
    rw [bbGetD_eq_getElem (base ++ ext) (by simp; omega) dflt, List.getElem_append_left hi2]

private theorem phpTotalityClause_mem_phpCNF (n : Nat) (p : Fin (n + 1)) :
    phpTotalityClause n p ∈ phpCNF n :=
  List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)

private theorem phpInjClause_mem_phpCNF (n : Nat) (i₁ i₂ : Fin (n + 1)) (h : i₁.val < i₂.val)
    (j : Fin n) : phpInjectivityClause n i₁ i₂ j ∈ phpCNF n :=
  List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁,
      List.mem_flatMap.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true h⟩,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩)

private def phpResolveTopSteps {n B : Nat} (base : List (Clause ((n + 1) * n)))
    (C₁ C₂ res : Clause ((n + 1) * n)) (v : Fin ((n + 1) * n))
    (h1 : ⟨v, true⟩ ∈ C₁) (h2 : ⟨v, false⟩ ∈ C₂)
    (hc1 : ∀ l ∈ C₁, l = ⟨v, true⟩ ∨ l ∈ res)
    (hc2 : ∀ l ∈ C₂, l = ⟨v, false⟩ ∨ l ∈ res)
    (hB : base.length + 3 ≤ B) :
    { ss : List (ResSpaceStep ((n + 1) * n)) //
      resSpaceValid (phpCNF n) (base ++ [C₁, C₂]) ss = true ∧
      resSpaceRun (base ++ [C₁, C₂]) ss = base ++ [res] ∧
      ∀ m ∈ resSpaceTrace (base ++ [C₁, C₂]) ss, m.length ≤ B } := by
  let s1 : ResSpaceStep ((n + 1) * n) := .resolve v base.length (base.length + 1) res
  let keep := List.range base.length ++ [base.length + 2]
  let s2 : ResSpaceStep ((n + 1) * n) := .erase keep
  let cfg0 := base ++ [C₁, C₂]
  let cfg1 := base ++ [C₁, C₂, res]
  have hnext1 : s1.next (base ++ [C₁, C₂]) = cfg1 := by
    simp [s1, ResSpaceStep.next, cfg1, List.append_assoc]
  have hval1 : s1.isValid (phpCNF n) (base ++ [C₁, C₂]) = true := by
    dsimp only [s1, ResSpaceStep.isValid]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    have hlt2 : base.length ≤ base.length + 1 := Nat.le_succ _
    rw [List.getElem?_append_right hlt2]
    have hsub : base.length + 1 - base.length = 1 := by omega
    rw [hsub, List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true h1, decide_eq_true h2⟩,
      List.all_eq_true.mpr fun l hl => by
        rcases hc1 l hl with rfl | hres
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hres))⟩,
      List.all_eq_true.mpr fun l hl => by
        rcases hc2 l hl with rfl | hres
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hres))⟩
  have hnd : keep.Nodup := by
    dsimp only [keep]
    refine List.nodup_append.mpr ⟨List.nodup_range, List.nodup_singleton _, ?_⟩
    intro x hx y hy heq
    subst heq
    have hx' : x < base.length := List.mem_range.mp hx
    rcases List.mem_singleton.mp hy with rfl
    omega
  have hall : ∀ i ∈ keep, i < cfg1.length := fun i hi => by
    have hlen1 : cfg1.length = base.length + 3 := by simp [cfg1]
    rcases List.mem_append.mp hi with h1' | h2'
    · have := List.mem_range.mp h1'; omega
    · rcases List.mem_singleton.mp h2' with rfl; omega
  have hval2 : s2.isValid (phpCNF n) cfg1 = true := by
    dsimp only [s2, ResSpaceStep.isValid]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hnd,
      List.all_eq_true.mpr fun i hi => decide_eq_true (hall i hi)⟩
  have hnext2 : s2.next cfg1 = base ++ [res] := by
    have h1' : (List.range base.length).map (fun i => cfg1.getD i []) = base := by
      simpa [cfg1] using map_getD_range_php ([] : Clause ((n + 1) * n)) base [C₁, C₂, res]
    have h2' : cfg1.getD (base.length + 2) [] = res := by
      dsimp only [cfg1]
      have hlt : base.length + 2 < (base ++ [C₁, C₂, res]).length := by simp
      rw [bbGetD_eq_getElem _ hlt []]
      rw [List.getElem_append_right (by omega)]
      have : base.length + 2 - base.length = 2 := by omega
      simp [this]
    simp only [s2, ResSpaceStep.next, keep, List.map_append, List.map_singleton, h1', h2']
  refine ⟨[s1, s2], ?_, ?_, ?_⟩
  · simp only [resSpaceValid, Bool.and_true]
    rw [hval1, hnext1, hval2]
    rfl
  · simp only [resSpaceRun]
    rw [hnext1, hnext2]
  · intro m hm
    dsimp only [resSpaceTrace] at hm
    rw [hnext1, hnext2] at hm
    simp only [List.mem_cons, List.mem_singleton, or_false] at hm
    rcases hm with rfl | rfl | rfl | hmEmpty
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [cfg1, List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [List.length_append, List.length_singleton]; omega
    · cases hmEmpty

private def phpDeriveStripAux {n B : Nat} (p : Fin (n + 1)) (H : List (Fin n)) :
    ∀ (todo done : List (Fin (n + 1) × Fin n))
      (base : List (Clause ((n + 1) * n)))
      (_hp : ∀ x ∈ todo, x.1 ≠ p)
      (_hB : base.length + 3 ≤ B),
      { ss : List (ResSpaceStep ((n + 1) * n)) //
        resSpaceValid (phpCNF n) (base ++ [phpStripClause n p done (H ++ todo.map Prod.snd)]) ss = true ∧
        resSpaceRun (base ++ [phpStripClause n p done (H ++ todo.map Prod.snd)]) ss =
          base ++ [phpStripClause n p (done ++ todo) H] ∧
        ∀ m ∈ resSpaceTrace (base ++ [phpStripClause n p done (H ++ todo.map Prod.snd)]) ss,
          m.length ≤ B }
  | [], done, base, _, hB =>
      ⟨[], rfl, by simp [resSpaceRun, phpStripClause], fun m hm => by
        rcases List.mem_singleton.mp hm with rfl
        simp only [List.length_append, List.length_singleton]; omega⟩
  | (q, h) :: rest, done, base, hp, hB => by
      have hqp : q ≠ p := hp (q, h) List.mem_cons_self
      let ax := if q.val < p.val then phpInjectivityClause n q p h
        else phpInjectivityClause n p q h
      have hax_mem : ax ∈ phpCNF n := by
        dsimp only [ax]
        split_ifs with hlt
        · exact phpInjClause_mem_phpCNF n q p hlt h
        · have hgt : p.val < q.val := by
            cases Nat.lt_or_gt_of_ne (fun heq => hqp (Fin.ext heq)) with
            | inl h1 => exact absurd h1 hlt
            | inr h2 => exact h2
          exact phpInjClause_mem_phpCNF n p q hgt h
      let C₁ := phpStripClause n p done (H ++ ((q, h) :: rest).map Prod.snd)
      let C₂ := ax
      let res := phpStripClause n p (done ++ [(q, h)]) (H ++ rest.map Prod.snd)
      let sAx : ResSpaceStep ((n + 1) * n) := .axiomClause ax
      have hvAx : sAx.isValid (phpCNF n) (base ++ [C₁]) = true := decide_eq_true hax_mem
      have hnAx : sAx.next (base ++ [C₁]) = base ++ [C₁, C₂] := by
        simp [sAx, ResSpaceStep.next, C₂, List.append_assoc]
      have hmem1 : ⟨phpVar n p h, true⟩ ∈ C₁ := by
        dsimp only [C₁, phpStripClause]
        refine List.mem_append_right _ (List.mem_map.mpr ⟨h, ?_, rfl⟩)
        exact List.mem_append_right _ List.mem_cons_self
      have hmem2 : ⟨phpVar n p h, false⟩ ∈ C₂ := by
        dsimp only [C₂, ax]
        split_ifs <;> simp [phpInjectivityClause]
      have hc1 : ∀ l ∈ C₁, l = ⟨phpVar n p h, true⟩ ∨ l ∈ res := by
        intro l hl
        rcases List.mem_append.mp hl with hneg | hpos
        · exact Or.inr (List.mem_append_left _ (by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hneg
            exact List.mem_map.mpr ⟨x, List.mem_append_left _ hx, rfl⟩))
        · obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hpos
          rcases List.mem_append.mp hh' with hH | hT
          · exact Or.inr (List.mem_append_right _
              (List.mem_map.mpr ⟨h', List.mem_append_left _ hH, rfl⟩))
          · rcases List.mem_cons.mp hT with rfl | hR
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _
                (List.mem_map.mpr ⟨h', List.mem_append_right _ hR, rfl⟩))
      have hc2 : ∀ l ∈ C₂, l = ⟨phpVar n p h, false⟩ ∨ l ∈ res := by
        intro l hl
        have hpair : l = ⟨phpVar n q h, false⟩ ∨ l = ⟨phpVar n p h, false⟩ := by
          dsimp only [C₂, ax] at hl
          split_ifs at hl <;> simp [phpInjectivityClause] at hl <;> tauto
        rcases hpair with rfl | rfl
        · exact Or.inr (List.mem_append_left _
            (List.mem_map.mpr ⟨(q, h), List.mem_append_right _ List.mem_cons_self, rfl⟩))
        · exact Or.inl rfl
      let topRes := phpResolveTopSteps base C₁ C₂ res (phpVar n p h) hmem1 hmem2 hc1 hc2 hB
      let step1 := sAx :: topRes.1
      have hval1 : resSpaceValid (phpCNF n) (base ++ [C₁]) step1 = true := by
        simp only [step1, resSpaceValid, hvAx, hnAx, topRes.2.1, Bool.and_self]
      have hrun1 : resSpaceRun (base ++ [C₁]) step1 = base ++ [res] := by
        simp only [step1, resSpaceRun, hnAx, topRes.2.2.1]
      have htr1 : ∀ m ∈ resSpaceTrace (base ++ [C₁]) step1, m.length ≤ B := by
        intro m hm
        simp only [step1, resSpaceTrace, hnAx, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · simp only [List.length_append, List.length_singleton]; omega
        · exact topRes.2.2.2 m hm'
      let tail := phpDeriveStripAux p H rest (done ++ [(q, h)]) base
        (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hB
      have hrunEq : resSpaceRun (base ++ [C₁]) (step1 ++ tail.1) =
          base ++ [phpStripClause n p (done ++ ((q, h) :: rest)) H] := by
        rw [resSpaceRun_append, hrun1]
        have heq : done ++ ((q, h) :: rest) = (done ++ [(q, h)]) ++ rest := by simp
        rw [heq]
        exact tail.2.2.1
      refine ⟨step1 ++ tail.1, ?_, hrunEq, ?_⟩
      · rw [resSpaceValid_append, hval1, hrun1]
        exact Bool.and_eq_true_iff.mpr ⟨rfl, tail.2.1⟩
      · intro m hm
        rcases mem_resSpaceTrace_append _ step1 tail.1 hm with hL | hR
        · exact htr1 m hL
        · rw [hrun1] at hR; exact tail.2.2.2 m hR

private def phpDeriveStripSeg {n B : Nat} (base : List (Clause ((n + 1) * n)))
    (p : Fin (n + 1)) (pref : List (Fin (n + 1) × Fin n)) (H : List (Fin n))
    (hp : ∀ x ∈ pref, x.1 ≠ p) (hcov : ∀ j : Fin n, j ∈ H ∨ j ∈ pref.map Prod.snd)
    (hB : base.length + 3 ≤ B) :
    PHPSeg base (phpStripClause n p pref H) B := by
  let C₀ := phpStripClause n p [] (H ++ pref.map Prod.snd)
  let sAx : ResSpaceStep ((n + 1) * n) := .axiomClause (phpTotalityClause n p)
  let sW : ResSpaceStep ((n + 1) * n) := .weaken base.length C₀
  let keep := List.range base.length ++ [base.length + 1]
  let sE : ResSpaceStep ((n + 1) * n) := .erase keep
  let initSteps := [sAx, sW, sE]
  have hvAx : sAx.isValid (phpCNF n) base = true :=
    decide_eq_true (phpTotalityClause_mem_phpCNF n p)
  have hnAx : sAx.next base = base ++ [phpTotalityClause n p] := rfl
  have hvW : sW.isValid (phpCNF n) (base ++ [phpTotalityClause n p]) = true := by
    dsimp only [sW, ResSpaceStep.isValid]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    refine List.all_eq_true.mpr fun l hl => decide_eq_true ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
    dsimp only [C₀, phpStripClause]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨j, ?_, rfl⟩)
    rcases hcov j with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ h2
  have hnW : sW.next (base ++ [phpTotalityClause n p]) =
      base ++ [phpTotalityClause n p, C₀] := by
    simp [sW, ResSpaceStep.next, List.append_assoc]
  let cfg2 := base ++ [phpTotalityClause n p, C₀]
  have hnd : keep.Nodup := by
    dsimp only [keep]
    refine List.nodup_append.mpr ⟨List.nodup_range, List.nodup_singleton _, ?_⟩
    intro x hx y hy heq; subst heq
    have hx' := List.mem_range.mp hx
    rcases List.mem_singleton.mp hy with rfl; omega
  have hall : ∀ i ∈ keep, i < cfg2.length := fun i hi => by
    have hlen : cfg2.length = base.length + 2 := by simp [cfg2]
    rcases List.mem_append.mp hi with h1 | h2
    · have := List.mem_range.mp h1; omega
    · rcases List.mem_singleton.mp h2 with rfl; omega
  have hvE : sE.isValid (phpCNF n) cfg2 = true := by
    dsimp only [sE, ResSpaceStep.isValid]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hnd,
      List.all_eq_true.mpr fun i hi => decide_eq_true (hall i hi)⟩
  have hnE : sE.next cfg2 = base ++ [C₀] := by
    have h1' : (List.range base.length).map (fun i => cfg2.getD i []) = base := by
      simpa [cfg2] using map_getD_range_php ([] : Clause ((n + 1) * n)) base [phpTotalityClause n p, C₀]
    have h2' : cfg2.getD (base.length + 1) [] = C₀ := by
      dsimp only [cfg2]
      have hlt : base.length + 1 < (base ++ [phpTotalityClause n p, C₀]).length := by simp
      rw [bbGetD_eq_getElem _ hlt [], List.getElem_append_right (by omega)]
      have : base.length + 1 - base.length = 1 := by omega
      simp [this]
    simp only [sE, ResSpaceStep.next, keep, List.map_append, List.map_singleton, h1', h2']
  let tail := phpDeriveStripAux p H pref [] base hp hB
  refine ⟨initSteps ++ tail.1, ?_, ?_, ?_⟩
  · rw [resSpaceValid_append]
    have hvi : resSpaceValid (phpCNF n) base initSteps = true := by
      simp only [initSteps, resSpaceValid, Bool.and_true]
      rw [hvAx, hnAx, hvW, hnW, hvE]
      rfl
    have hri : resSpaceRun base initSteps = base ++ [C₀] := by
      simp only [initSteps, resSpaceRun]
      rw [hnAx, hnW, hnE]
    rw [hvi, hri]
    exact tail.2.1
  · have hri : resSpaceRun base initSteps = base ++ [C₀] := by
      simp only [initSteps, resSpaceRun]
      rw [hnAx, hnW, hnE]
    rw [resSpaceRun_append, hri]
    simpa [C₀] using tail.2.2.1
  · intro m hm
    rcases mem_resSpaceTrace_append base initSteps tail.1 hm with hL | hR
    · dsimp only [initSteps, resSpaceTrace] at hL
      rw [hnAx, hnW, hnE] at hL
      simp only [List.mem_cons, List.mem_singleton, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl | hmEmpty
      · omega
      · simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_append, List.length_singleton]; omega
      · cases hmEmpty
    · have hri : resSpaceRun base initSteps = base ++ [C₀] := by
        simp only [initSteps, resSpaceRun]
        rw [hnAx, hnW, hnE]
      rw [hri] at hR
      exact tail.2.2.2 m hR

private theorem list_filter_ne_length_lt {α : Type} [DecidableEq α] :
    ∀ (l : List α) (_hnd : l.Nodup) (a : α), a ∈ l →
      (l.filter fun x => decide (x ≠ a)).length + 1 = l.length
  | [], _, _, ha => by cases ha
  | x :: xs, hnd, a, ha => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp ha with rfl | haxs
      · have hrest : (xs.filter fun y => decide (y ≠ a)).length = xs.length := by
          clear * - hx_nin
          induction xs with
          | nil => rfl
          | cons y ys ih =>
              have hne : y ≠ a := fun h => hx_nin (h ▸ List.mem_cons_self)
              simp only [List.filter_cons, decide_eq_true hne, ↓reduceIte, List.length_cons]
              rw [ih (fun h => hx_nin (List.mem_cons_of_mem _ h))]
        have hdec : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
        rw [hdec]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hrest]
      · have hne : x ≠ a := fun h => hx_nin (h ▸ haxs)
        simp only [decide_eq_true hne, ↓reduceIte, List.length_cons]
        have := list_filter_ne_length_lt xs hxs_nd a haxs
        omega

private def phpLoopHoles (n B : Nat) (base : List (Clause ((n + 1) * n)))
    (p : Fin (n + 1)) (pref : List (Fin (n + 1) × Fin n)) (H : List (Fin n))
    (hB0 : base.length + 3 ≤ B)
    (deriveSingle : ∀ (h' : Fin n) (rest : List (Fin n)), h' ∈ H →
      PHPSeg (base ++ [phpStripClause n p pref (h' :: rest)])
        (phpNegClause n (pref ++ [(p, h')])) B) :
    ∀ (todo : List (Fin n)), (∀ x ∈ todo, x ∈ H) →
      { ss : List (ResSpaceStep ((n + 1) * n)) //
        resSpaceValid (phpCNF n) (base ++ [phpStripClause n p pref todo]) ss = true ∧
        resSpaceRun (base ++ [phpStripClause n p pref todo]) ss = base ++ [phpNegClause n pref] ∧
        ∀ m ∈ resSpaceTrace (base ++ [phpStripClause n p pref todo]) ss, m.length ≤ B }
  | [], _ =>
      ⟨[], rfl, by simp [resSpaceRun, phpStripClause], fun m hm => by
        rcases List.mem_singleton.mp hm with rfl
        simp only [List.length_append, List.length_singleton]; omega⟩
  | h' :: rest, hsub => by
      have hh' : h' ∈ H := hsub h' List.mem_cons_self
      let segH := deriveSingle h' rest hh'
      let Ccurr := phpStripClause n p pref (h' :: rest)
      let base' := base ++ [Ccurr]
      let A' := phpNegClause n (pref ++ [(p, h')])
      have hA'_eq : A' = phpNegClause n pref ++ [⟨phpVar n p h', false⟩] := by
        simp [A', phpNegClause]
      let Cnext := phpStripClause n p pref rest
      have hm1 : ⟨phpVar n p h', true⟩ ∈ Ccurr := by
        dsimp only [Ccurr, phpStripClause]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨h', List.mem_cons_self, rfl⟩)
      have hm2 : ⟨phpVar n p h', false⟩ ∈ A' := by
        rw [hA'_eq]; exact List.mem_append_right _ List.mem_cons_self
      have hca : ∀ l ∈ Ccurr, l = ⟨phpVar n p h', true⟩ ∨ l ∈ Cnext := by
        intro l hl
        dsimp only [Ccurr, phpStripClause] at hl
        rcases List.mem_append.mp hl with h1 | h2
        · exact Or.inr (List.mem_append_left _ h1)
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h2
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨x, hrest, rfl⟩))
      have hcb : ∀ l ∈ A', l = ⟨phpVar n p h', false⟩ ∨ l ∈ Cnext := by
        intro l hl
        rw [hA'_eq] at hl
        rcases List.mem_append.mp hl with h1 | h2
        · exact Or.inr (List.mem_append_left _ h1)
        · rcases List.mem_singleton.mp h2 with rfl; exact Or.inl rfl
      let top := phpResolveTopSteps base Ccurr A' Cnext (phpVar n p h') hm1 hm2 hca hcb hB0
      let tail := phpLoopHoles n B base p pref H hB0 deriveSingle rest
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      have hrun12 : resSpaceRun (base ++ [Ccurr]) (segH.steps ++ top.1) = base ++ [Cnext] := by
        rw [resSpaceRun_append, segH.run_eq]
        simpa [base', List.append_assoc] using top.2.2.1
      have hv12 : resSpaceValid (phpCNF n) (base ++ [Ccurr]) (segH.steps ++ top.1) = true := by
        rw [resSpaceValid_append, segH.valid, segH.run_eq]
        simpa [base', List.append_assoc] using top.2.1
      refine ⟨segH.steps ++ top.1 ++ tail.1, ?_, ?_, ?_⟩
      · rw [resSpaceValid_append, hv12, hrun12]
        exact Bool.and_eq_true_iff.mpr ⟨rfl, tail.2.1⟩
      · rw [resSpaceRun_append, hrun12]; exact tail.2.2.1
      · intro m hm
        rcases mem_resSpaceTrace_append _ (segH.steps ++ top.1) tail.1 hm with hL | hR
        · rcases mem_resSpaceTrace_append _ segH.steps top.1 hL with hL1 | hL2
          · exact segH.trace_le m hL1
          · rw [segH.run_eq] at hL2
            exact top.2.2.2 m (by simpa [base', List.append_assoc] using hL2)
        · rw [hrun12] at hR; exact tail.2.2.2 m hR

private def phpDerivePrefixAux (n B : Nat) :
    ∀ (k : Nat) (base : List (Clause ((n + 1) * n)))
      (pref : List (Fin (n + 1) × Fin n)) (H : List (Fin n)) (P : List (Fin (n + 1))),
      H.length = k →
      P.Nodup → H.Nodup → P.length = H.length + 1 →
      (∀ x ∈ pref, x.1 ∉ P) →
      (∀ j : Fin n, j ∈ H ∨ j ∈ pref.map Prod.snd) →
      base.length + 3 ≤ B →
      base.length + H.length + 3 ≤ B →
      PHPSeg base (phpNegClause n pref) B
  | 0, base, pref, H, P, hk, _, _, hLen, hdisjP, hcov, hB0, _ => by
      have hHnil : H = [] := List.length_eq_zero_iff.mp hk
      subst hHnil
      cases P with
      | nil => simp at hLen
      | cons p restP =>
          have hp : ∀ x ∈ pref, x.1 ≠ p := fun x hx hEq =>
            hdisjP x hx (hEq ▸ List.mem_cons_self)
          have hcov' : ∀ j : Fin n, j ∈ ([] : List (Fin n)) ∨ j ∈ pref.map Prod.snd := hcov
          simpa [phpStripClause, List.map_nil, List.append_nil] using
            phpDeriveStripSeg base p pref [] hp hcov' hB0
  | k + 1, base, pref, H, P, hk, hPnd, hHnd, hLen, hdisjP, hcov, hB0, hB => by
      cases H with
      | nil => simp at hk
      | cons h hs =>
          cases P with
          | nil => simp at hLen
          | cons p restP =>
              obtain ⟨hp_nin, hrestP_nd⟩ := List.nodup_cons.mp hPnd
              obtain ⟨hh_nin, hhs_nd⟩ := List.nodup_cons.mp hHnd
              have hhs_len : hs.length = k := by simp at hk; exact hk
              have hrest_len : restP.length = hs.length + 1 := by simp at hLen ⊢; exact hLen
              have hdisj_sub : ∀ x ∈ pref ++ [(p, h)], x.1 ∉ restP := by
                intro x hx hxP
                rcases List.mem_append.mp hx with h1 | h2
                · exact hdisjP x h1 (List.mem_cons_of_mem _ hxP)
                · rcases List.mem_singleton.mp h2 with rfl
                  exact hp_nin hxP
              have hcov_sub : ∀ j : Fin n, j ∈ hs ∨ j ∈ (pref ++ [(p, h)]).map Prod.snd := by
                intro j
                rcases hcov j with hH | hP
                · rcases List.mem_cons.mp hH with hjh | hhs
                  · exact Or.inr (List.mem_map.mpr
                      ⟨(p, h), List.mem_append_right _ List.mem_cons_self, hjh.symm⟩)
                  · exact Or.inl hhs
                · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hP
                  exact Or.inr (List.mem_map.mpr ⟨x, List.mem_append_left _ hx, rfl⟩)
              have hsegA := phpDerivePrefixAux n B k base (pref ++ [(p, h)]) hs restP
                hhs_len hrestP_nd hhs_nd hrest_len hdisj_sub hcov_sub hB0 (by simp at hB ⊢; omega)
              let A₀ := phpNegClause n (pref ++ [(p, h)])
              have hA0_eq : A₀ = phpNegClause n pref ++ [⟨phpVar n p h, false⟩] := by
                simp [A₀, phpNegClause]
              let base1 := base ++ [A₀]
              have hB1 : base1.length + 3 ≤ B := by
                simp only [base1, List.length_append, List.length_singleton]
                simp only [List.length_cons] at hB
                omega
              have hp_not : ∀ x ∈ pref, x.1 ≠ p := fun x hx hEq =>
                hdisjP x hx (hEq ▸ List.mem_cons_self)
              have hsegB := phpDeriveStripSeg base1 p pref (h :: hs) hp_not hcov hB1
              let B₀ := phpStripClause n p pref (h :: hs)
              let C₁ := phpStripClause n p pref hs
              have hB0_eq : B₀ = phpNegClause n pref ++
                  ([⟨phpVar n p h, true⟩] ++ hs.map fun x => ⟨phpVar n p x, true⟩) := by
                simp [B₀, phpStripClause]
              have hmem1 : ⟨phpVar n p h, true⟩ ∈ B₀ := by
                rw [hB0_eq]
                exact List.mem_append_right _ List.mem_cons_self
              have hmem2 : ⟨phpVar n p h, false⟩ ∈ A₀ := by
                rw [hA0_eq]
                exact List.mem_append_right _ List.mem_cons_self
              have hc1 : ∀ l ∈ B₀, l = ⟨phpVar n p h, true⟩ ∨ l ∈ C₁ := by
                intro l hl
                dsimp only [B₀, phpStripClause] at hl
                rcases List.mem_append.mp hl with h1 | h2
                · exact Or.inr (List.mem_append_left _ h1)
                · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h2
                  rcases List.mem_cons.mp hx with rfl | hhs'
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨x, hhs', rfl⟩))
              have hc2 : ∀ l ∈ A₀, l = ⟨phpVar n p h, false⟩ ∨ l ∈ C₁ := by
                intro l hl
                rw [hA0_eq] at hl
                rcases List.mem_append.mp hl with h1 | h2
                · exact Or.inr (List.mem_append_left _ h1)
                · rcases List.mem_singleton.mp h2 with rfl
                  exact Or.inl rfl
              -- ResSpaceStep.resolve requires ⟨v, true⟩ in cfg[iL] (B₀) and ⟨v, false⟩ in cfg[iR] (A₀);
              -- since A₀ is at base.length and B₀ is at base.length + 1, pass iL = base.length + 1.
              let sRes : ResSpaceStep ((n + 1) * n) :=
                .resolve (phpVar n p h) (base.length + 1) base.length C₁
              let keep1 := List.range base.length ++ [base.length + 2]
              let sEr : ResSpaceStep ((n + 1) * n) := .erase keep1
              let cfgMid := base ++ [A₀, B₀]
              let cfgAfter := base ++ [A₀, B₀, C₁]
              have hnRes : sRes.next cfgMid = cfgAfter := by
                simp [sRes, ResSpaceStep.next, cfgMid, cfgAfter, List.append_assoc]
              have hvRes : sRes.isValid (phpCNF n) cfgMid = true := by
                dsimp only [sRes, ResSpaceStep.isValid, cfgMid]
                have hgt : base.length ≤ base.length + 1 := Nat.le_succ _
                rw [List.getElem?_append_right hgt]
                have hsub : base.length + 1 - base.length = 1 := by omega
                rw [hsub, List.getElem?_cons_succ, List.getElem?_cons_zero]
                rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
                refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
                  ⟨decide_eq_true hmem1, decide_eq_true hmem2⟩,
                  List.all_eq_true.mpr fun l hl => by
                    rcases hc1 l hl with rfl | hc
                    · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
                    · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hc))⟩,
                  List.all_eq_true.mpr fun l hl => by
                    rcases hc2 l hl with rfl | hc
                    · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
                    · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hc))⟩
              have hnd1 : keep1.Nodup := by
                dsimp only [keep1]
                refine List.nodup_append.mpr ⟨List.nodup_range, List.nodup_singleton _, ?_⟩
                intro x hx y hy heq; subst heq
                have := List.mem_range.mp hx
                rcases List.mem_singleton.mp hy with rfl; omega
              have hall1 : ∀ i ∈ keep1, i < cfgAfter.length := fun i hi => by
                have hlen : cfgAfter.length = base.length + 3 := by simp [cfgAfter]
                rcases List.mem_append.mp hi with h1 | h2
                · have := List.mem_range.mp h1; omega
                · rcases List.mem_singleton.mp h2 with rfl; omega
              have hvEr : sEr.isValid (phpCNF n) cfgAfter = true := by
                dsimp only [sEr, ResSpaceStep.isValid]
                exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hnd1,
                  List.all_eq_true.mpr fun i hi => decide_eq_true (hall1 i hi)⟩
              have hnEr : sEr.next cfgAfter = base ++ [C₁] := by
                have h1' : (List.range base.length).map (fun i => cfgAfter.getD i []) = base := by
                  simpa [cfgAfter] using map_getD_range_php ([] : Clause ((n + 1) * n)) base [A₀, B₀, C₁]
                have h2' : cfgAfter.getD (base.length + 2) [] = C₁ := by
                  dsimp only [cfgAfter]
                  have hlt : base.length + 2 < (base ++ [A₀, B₀, C₁]).length := by simp
                  rw [bbGetD_eq_getElem _ hlt [], List.getElem_append_right (by omega)]
                  have : base.length + 2 - base.length = 2 := by omega
                  simp [this]
                simp only [sEr, ResSpaceStep.next, keep1, List.map_append, List.map_singleton, h1', h2']
              let segRest := phpLoopHoles n B base p pref (h :: hs) hB0
                (fun h' rest hh'_mem => by
                  let remH := (h :: hs).filter (fun x => decide (x ≠ h'))
                  have hrem_len : remH.length = k := by
                    have hlt1 := list_filter_ne_length_lt (h :: hs) hHnd h' hh'_mem
                    simp only [List.length_cons] at hlt1
                    change ((h :: hs).filter (fun x => decide (x ≠ h'))).length = k
                    omega
                  have hrem_nd : remH.Nodup := hHnd.filter _
                  have hrestP_rem : restP.length = remH.length + 1 := by
                    rw [hrem_len, ← hhs_len]; exact hrest_len
                  have hdisj_rem : ∀ x ∈ pref ++ [(p, h')], x.1 ∉ restP := fun x hx hxP => by
                    rcases List.mem_append.mp hx with h1 | h2
                    · exact hdisjP x h1 (List.mem_cons_of_mem _ hxP)
                    · rcases List.mem_singleton.mp h2 with rfl
                      exact hp_nin hxP
                  have hcov_rem : ∀ j : Fin n,
                      j ∈ remH ∨ j ∈ (pref ++ [(p, h')]).map Prod.snd := fun j => by
                    rcases hcov j with hH | hP
                    · by_cases hj : j = h'
                      · subst hj
                        exact Or.inr (List.mem_map.mpr
                          ⟨(p, j), List.mem_append_right _ List.mem_cons_self, rfl⟩)
                      · exact Or.inl (List.mem_filter.mpr ⟨hH, decide_eq_true hj⟩)
                    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hP
                      exact Or.inr (List.mem_map.mpr ⟨x, List.mem_append_left _ hx, rfl⟩)
                  let Ccurr := phpStripClause n p pref (h' :: rest)
                  let base' := base ++ [Ccurr]
                  have hB_base' : base'.length + 3 ≤ B := by
                    simp only [base', List.length_append, List.length_singleton]
                    simp only [List.length_cons] at hB
                    omega
                  exact phpDerivePrefixAux n B k base' (pref ++ [(p, h')]) remH restP
                    hrem_len hrestP_nd hrem_nd hrestP_rem hdisj_rem hcov_rem hB_base'
                    (by simp only [base', List.length_append, List.length_singleton, hrem_len]
                        simp only [List.length_cons] at hB; omega))
                hs (fun x hx => List.mem_cons_of_mem _ hx)
              let midSteps := hsegA.steps ++ hsegB.steps ++ [sRes, sEr]
              have hrunB : resSpaceRun base (hsegA.steps ++ hsegB.steps) = cfgMid := by
                rw [resSpaceRun_append, hsegA.run_eq]
                simpa [base1, cfgMid, List.append_assoc] using hsegB.run_eq
              have hvalB : resSpaceValid (phpCNF n) base (hsegA.steps ++ hsegB.steps) = true := by
                rw [resSpaceValid_append, hsegA.valid, hsegA.run_eq]
                exact Bool.and_eq_true_iff.mpr ⟨rfl, hsegB.valid⟩
              have hrunMid : resSpaceRun base midSteps = base ++ [C₁] := by
                dsimp only [midSteps]
                rw [resSpaceRun_append, hrunB]
                simp [resSpaceRun, hnRes, hnEr]
              refine ⟨midSteps ++ segRest.1, ?_, ?_, ?_⟩
              · rw [resSpaceValid_append]
                have hvm : resSpaceValid (phpCNF n) base midSteps = true := by
                  dsimp only [midSteps]
                  rw [resSpaceValid_append, hvalB, hrunB]
                  simp [resSpaceValid, hvRes, hnRes, hvEr]
                rw [hvm, hrunMid]
                exact Bool.and_eq_true_iff.mpr ⟨rfl, segRest.2.1⟩
              · rw [resSpaceRun_append, hrunMid]; exact segRest.2.2.1
              · intro m hm
                rcases mem_resSpaceTrace_append base midSteps segRest.1 hm with hL | hR
                · dsimp only [midSteps] at hL
                  rcases mem_resSpaceTrace_append base (hsegA.steps ++ hsegB.steps) [sRes, sEr] hL with hL1 | hL2
                  · rcases mem_resSpaceTrace_append base hsegA.steps hsegB.steps hL1 with h1 | h2
                    · exact hsegA.trace_le m h1
                    · rw [hsegA.run_eq] at h2; exact hsegB.trace_le m h2
                  · rw [hrunB] at hL2
                    dsimp only [resSpaceTrace] at hL2
                    rw [hnRes, hnEr] at hL2
                    simp only [List.mem_cons, List.mem_singleton, or_false] at hL2
                    rcases hL2 with rfl | rfl | rfl | hmEmpty
                    · simp only [cfgMid, List.length_append, List.length_cons, List.length_nil]
                      simp only [List.length_cons] at hB; omega
                    · simp only [cfgAfter, List.length_append, List.length_cons, List.length_nil]
                      simp only [List.length_cons] at hB; omega
                    · simp only [List.length_append, List.length_singleton]; omega
                    · cases hmEmpty
                · rw [hrunMid] at hR; exact segRest.2.2.2 m hR

/-- Constructive `n + 3` clause-space upper bound for `phpCNF n` in standard blackboard
Resolution (`ResSpaceProof (phpCNF n)`). -/
theorem phpCNF_resSpace_ub (n : Nat) :
    ∃ π : ResSpaceProof (phpCNF n), resClauseSpace π ≤ n + 3 := by
  let H := List.finRange n
  let P := List.finRange (n + 1)
  have hseg := phpDerivePrefixAux n (n + 3) n [] [] H P (List.length_finRange)
    (List.nodup_finRange (n + 1)) (List.nodup_finRange n) (by simp [P, H])
    (fun x hx => by cases hx) (fun j => Or.inl (List.mem_finRange j))
    (by simp) (by simp [H])
  have hnil : [] ∈ resSpaceRun [] hseg.steps := by
    rw [hseg.run_eq]
    exact List.mem_singleton.mpr rfl
  refine ⟨⟨hseg.steps, hseg.valid, hnil⟩, ?_⟩
  apply resTraceClauseSpace_le
  intro m hm
  have hcard : cfgResClauseSpace m ≤ m.length := by
    dsimp only [cfgResClauseSpace]
    exact le_trans (List.toFinset_card_le _) (by simp)
  exact le_trans hcard (hseg.trace_le m hm)

/-- Tight `n + 3` blackboard `Res(⊕)` clause-space upper bound for `phpCNF n`, pairing with
the `n - 1` lower bound of `phpCNF_resXorSpace_lb`. -/
theorem phpCNF_resXorSpace_ub (n : Nat) :
    ∃ π : ResXorSpaceProof (phpCNF n), resXorClauseSpace π ≤ n + 3 := by
  obtain ⟨π₀, hle⟩ := phpCNF_resSpace_ub n
  refine ⟨(resSpace_to_resXorSpace π₀).1, ?_⟩
  rw [(resSpace_to_resXorSpace π₀).2]
  exact hle

private theorem resXorSpace_lift_vars {a b : Nat} (f : Fin a → Fin b)
    {cnf₁ : CNF a} {cnf₂ : CNF b}
    (hsub : ∀ C ∈ cnf₁, C.map (fun l => ⟨f l.var, l.sign⟩) ∈ cnf₂)
    (π : ResXorSpaceProof cnf₁) :
    ∃ π' : ResXorSpaceProof cnf₂, resXorClauseSpace π' ≤ resXorClauseSpace π := by
  let liftVec : F2Vec a → F2Vec b := fun v j =>
    (List.finRange a).foldr (fun i acc => if f i == j then xor (v i) acc else acc) false
  let liftLit : LinLit a → LinLit b := fun l => ⟨liftVec l.vec, l.rhs⟩
  let liftClause : LinClause a → LinClause b := List.map liftLit
  have hliftLit_neg : ∀ l : LinLit a, liftLit l.neg = (liftLit l).neg := fun _ => rfl
  have hliftClause_std : ∀ C : Clause a,
      liftClause (clauseToLinClause C) =
        clauseToLinClause (C.map fun l => ⟨f l.var, l.sign⟩) := by
    intro C
    dsimp only [liftClause, clauseToLinClause]
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    dsimp only [Function.comp_def, liftLit, litToLinLit]
    congr 1
    funext j
    dsimp only [liftVec]
    have hf : ∀ (L : List (Fin a)), L.Nodup →
        L.foldr (fun i acc => if f i == j then xor (f2Unit a l.var i) acc else acc) false =
          (decide (l.var ∈ L) && (f l.var == j)) := by
      intro L hnd
      induction L with
      | nil => simp
      | cons x xs ih =>
          obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons]
          by_cases hxl : x = l.var
          · subst hxl
            have h0 : xs.foldr (fun i acc =>
                if f i == j then xor (f2Unit a l.var i) acc else acc) false = false := by
              have hsub := ih hxs_nd
              rw [decide_eq_false hx_nin, Bool.false_and] at hsub
              exact hsub
            have htrue : f2Unit a l.var l.var = true := by simp [f2Unit]
            rw [h0, htrue]
            cases hfx : f l.var == j <;> simp [hfx]
          · have hfalse : f2Unit a l.var x = false := by
              dsimp only [f2Unit]
              exact decide_eq_false hxl
            rw [hfalse, ih hxs_nd]
            have hmem : (l.var ∈ x :: xs) ↔ (l.var ∈ xs) := by
              simp [List.mem_cons, Ne.symm hxl]
            cases hfx : f x == j <;> simp [hmem]
    rw [hf (List.finRange a) (List.nodup_finRange a)]
    simp only [List.mem_finRange, decide_true, Bool.true_and, f2Unit]
    by_cases hfj : (f l.var == j) = true
    · have heq : f l.var = j := eq_of_beq hfj
      rw [hfj, heq]; simp
    · have hfb : (f l.var == j) = false := Bool.eq_false_iff.mpr hfj
      have hne : j ≠ f l.var := fun he => hfj (he ▸ beq_self_eq_true j)
      rw [hfb]; simp [hne]
  have hliftVec_add : ∀ u v : F2Vec a, liftVec (f2Add u v) = f2Add (liftVec u) (liftVec v) := by
    intro u v; funext j; dsimp only [liftVec, f2Add]
    clear * -
    induction List.finRange a with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.foldr_cons, ih]
        by_cases hfx : (f x == j) = true
        · simp only [hfx, ↓reduceIte]
          cases u x <;> cases v x <;>
            cases (xs.foldr (fun i acc => if f i == j then xor (u i) acc else acc) false) <;>
            cases (xs.foldr (fun i acc => if f i == j then xor (v i) acc else acc) false) <;> rfl
        · simp only [hfx, Bool.false_eq_true, ↓reduceIte]
  have hliftVec_zero : liftVec (f2Zero a) = f2Zero b := by
    funext j; dsimp only [liftVec, f2Zero]
    clear * -
    induction List.finRange a with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.foldr_cons, ih]
        split_ifs <;> simp
  have hliftLit_add : ∀ l₁ l₂ : LinLit a, liftLit (l₁.add l₂) = (liftLit l₁).add (liftLit l₂) := by
    intro l₁ l₂
    dsimp only [liftLit, LinLit.add]
    rw [hliftVec_add]
  have hliftNegSum : ∀ C : LinClause a, liftLit (linNegSum C) = linNegSum (liftClause C) := by
    intro C
    induction C with
    | nil => simp only [liftClause, List.map_nil, linNegSum, liftLit, hliftVec_zero]
    | cons e es ih =>
        simp only [liftClause, List.map_cons, linNegSum, hliftLit_add, hliftLit_neg, ih]
  let liftCert : List (LinLit a × LinClause a) → List (LinLit b × LinClause b) :=
    List.map fun pr => (liftLit pr.1, liftClause pr.2)
  have hliftStep : ∀ (cfg : List (LinClause a)) (s : ResXorSpaceStep a),
      s.isValid cnf₁ cfg = true →
      ∃ s' : ResXorSpaceStep b,
        s'.isValid cnf₂ (cfg.map liftClause) = true ∧
        s'.next (cfg.map liftClause) = (s.next cfg).map liftClause := by
    intro cfg s hs
    cases s with
    | axiomClause C =>
        refine ⟨.axiomClause (C.map fun l => ⟨f l.var, l.sign⟩),
          decide_eq_true (hsub C (of_decide_eq_true hs)), ?_⟩
        simp [ResXorSpaceStep.next, hliftClause_std]
    | taut C S =>
        refine ⟨.taut (liftClause C) (liftClause S), ?_, by simp [ResXorSpaceStep.next]⟩
        dsimp only [ResXorSpaceStep.isValid, isLinTautCert] at hs ⊢
        obtain ⟨hsub, hsum⟩ := Bool.and_eq_true_iff.mp hs
        refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
        · refine List.all_eq_true.mpr fun e he => ?_
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
          exact decide_eq_true (List.mem_map.mpr
            ⟨e₀, of_decide_eq_true (List.all_eq_true.mp hsub e₀ he₀), rfl⟩)
        · rw [← hliftNegSum]
          rw [of_decide_eq_true hsum]
          simp [liftLit, hliftVec_zero]
    | weaken idx C W =>
        dsimp only [ResXorSpaceStep.isValid] at hs
        cases hget : cfg[idx]? with
        | none => rw [hget] at hs; cases hs
        | some C₀ =>
            rw [hget] at hs
            refine ⟨.weaken idx (liftClause C) (liftCert W), ?_, by simp [ResXorSpaceStep.next]⟩
            dsimp only [ResXorSpaceStep.isValid, isLinWeakenCert] at hs ⊢
            rw [List.getElem?_map, hget]
            have h1 := List.all_eq_true.mp hs
            refine List.all_eq_true.mpr fun e₀ he₀ => ?_
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp he₀
            have heW := h1 e he
            rw [List.any_eq_true] at heW ⊢
            obtain ⟨⟨l, S⟩, hW, hpair⟩ := heW
            obtain ⟨h1', h2'⟩ := Bool.and_eq_true_iff.mp hpair
            obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1'
            refine ⟨(liftLit l, liftClause S),
              List.mem_map.mpr ⟨(l, S), hW, rfl⟩, ?_⟩
            refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
            · exact decide_eq_true (congrArg liftLit (of_decide_eq_true h1a))
            · refine List.all_eq_true.mpr fun u hu => ?_
              obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
              exact decide_eq_true (List.mem_map.mpr
                ⟨u₀, of_decide_eq_true (List.all_eq_true.mp h1b u₀ hu₀), rfl⟩)
            · rw [← hliftLit_neg, ← hliftNegSum]
              have hS := of_decide_eq_true h2'
              rw [hS]; simp [liftLit, hliftVec_zero]
    | resolve l iL iR C =>
        dsimp only [ResXorSpaceStep.isValid] at hs
        cases hL : cfg[iL]? with
        | none => rw [hL] at hs; cases hs
        | some C₁ =>
            cases hR : cfg[iR]? with
            | none => rw [hL, hR] at hs; cases hs
            | some C₂ =>
                rw [hL, hR] at hs
                obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hs
                obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
                obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
                refine ⟨.resolve (liftLit l) iL iR (liftClause C),
                  ?_, by simp [ResXorSpaceStep.next]⟩
                dsimp only [ResXorSpaceStep.isValid]
                rw [List.getElem?_map, hL, List.getElem?_map, hR]
                refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
                  ⟨decide_eq_true (List.mem_map.mpr ⟨l, of_decide_eq_true h1, rfl⟩),
                   decide_eq_true (hliftLit_neg l ▸
                     List.mem_map.mpr ⟨l.neg, of_decide_eq_true h2, rfl⟩)⟩,
                  List.all_eq_true.mpr fun e he => ?_⟩,
                  List.all_eq_true.mpr fun e he => ?_⟩
                · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
                  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h3 e₀ he₀) with heq | hc
                  · exact Bool.or_eq_true_iff.mpr
                      (Or.inl (decide_eq_true (congrArg liftLit (of_decide_eq_true heq))))
                  · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true
                      (List.mem_map.mpr ⟨e₀, of_decide_eq_true hc, rfl⟩)))
                · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
                  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 e₀ he₀) with heq | hc
                  · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true
                      (hliftLit_neg l ▸ congrArg liftLit (of_decide_eq_true heq))))
                  · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true
                      (List.mem_map.mpr ⟨e₀, of_decide_eq_true hc, rfl⟩)))
    | erase keep =>
        refine ⟨.erase keep, by simpa [ResXorSpaceStep.isValid] using hs, ?_⟩
        dsimp only [ResXorSpaceStep.next]
        clear * -
        induction keep with
        | nil => rfl
        | cons i is ihk =>
            simp only [List.map_cons, ihk]; congr 1
            by_cases hi : i < cfg.length
            · rw [bbGetD_eq_getElem (cfg.map liftClause) (by simpa using hi) [],
                bbGetD_eq_getElem cfg hi [], List.getElem_map]
            · have hge : cfg.length ≤ i := Nat.le_of_not_lt hi
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hge),
                List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
  have hsim : ∀ (ss : List (ResXorSpaceStep a)) (cfg : List (LinClause a)),
      resXorSpaceValid cnf₁ cfg ss = true →
      ∃ ss' : List (ResXorSpaceStep b),
        resXorSpaceValid cnf₂ (cfg.map liftClause) ss' = true ∧
        resXorSpaceRun (cfg.map liftClause) ss' = (resXorSpaceRun cfg ss).map liftClause ∧
        ∀ m' ∈ resXorSpaceTrace (cfg.map liftClause) ss',
          ∃ m ∈ resXorSpaceTrace cfg ss, m' = m.map liftClause := by
    intro ss
    induction ss with
    | nil =>
        intro cfg _
        exact ⟨[], rfl, rfl, fun m' hm' => by
          rcases List.mem_singleton.mp hm' with rfl; exact ⟨cfg, List.mem_cons_self, rfl⟩⟩
    | cons s rest ih =>
        intro cfg hval
        obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
        obtain ⟨s', hs', hnext⟩ := hliftStep cfg s hs
        obtain ⟨ss', hval', hrun', htr'⟩ := ih (s.next cfg) hrest
        refine ⟨s' :: ss', Bool.and_eq_true_iff.mpr ⟨hs', by simpa [hnext] using hval'⟩,
          by simpa [resXorSpaceRun, hnext] using hrun', fun m' hm' => ?_⟩
        rcases List.mem_cons.mp hm' with rfl | hm_rest
        · exact ⟨cfg, List.mem_cons_self, rfl⟩
        · rw [hnext] at hm_rest
          obtain ⟨m, hm0, heqm⟩ := htr' m' hm_rest
          exact ⟨m, List.mem_cons_of_mem _ hm0, heqm⟩
  obtain ⟨ss', hval', hrun', htr'⟩ := hsim π.steps [] π.valid
  have hnil' : [] ∈ resXorSpaceRun [] ss' := by
    rw [show ([] : List (LinClause b)) = ([] : List (LinClause a)).map liftClause from rfl, hrun']
    exact List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩
  refine ⟨⟨ss', hval', hnil'⟩, ?_⟩
  apply resXorTraceClauseSpace_le
  intro m' hm'
  obtain ⟨m, hm0, rfl⟩ := htr' m' hm'
  have hspace_le : cfgResXorClauseSpace (m.map liftClause) ≤ cfgResXorClauseSpace m := by
    dsimp only [cfgResXorClauseSpace]
    have himg : ((m.map liftClause).map linClauseSet).toFinset ⊆
        ((m.map linClauseSet).toFinset).image (fun S => S.image liftLit) := by
      intro S hS
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
      obtain ⟨C₀, hC0, rfl⟩ := List.mem_map.mp hC
      refine Finset.mem_image.mpr ⟨linClauseSet C₀,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨C₀, hC0, rfl⟩), ?_⟩
      ext e
      simp [linClauseSet, liftClause]
    exact le_trans (Finset.card_le_card himg) Finset.card_image_le
  exact le_trans hspace_le (cfgResXorClauseSpace_le_resXorClauseSpace π hm0)

/-- Tight `n + 3` blackboard `Res(⊕)` clause-space upper bound for `phpMN_CNF m n` whenever
`n + 1 ≤ m`, complementing `phpMN_treeResXor_and_space_lb` (`Thm 3.4`). -/
theorem phpMN_resXorSpace_ub {m n : Nat} (hmn : n + 1 ≤ m) :
    ∃ π : ResXorSpaceProof (phpMN_CNF m n), resXorClauseSpace π ≤ n + 3 := by
  obtain ⟨π₀, hle⟩ := phpCNF_resXorSpace_ub n
  let f : Fin ((n + 1) * n) → Fin (m * n) := fun v =>
    let d := decodePhpVar n v
    phpMNVar m n ⟨d.1.val, Nat.lt_of_lt_of_le d.1.isLt hmn⟩ d.2
  have hf_var : ∀ (i : Fin (n + 1)) (j : Fin n),
      f (phpVar n i j) = phpMNVar m n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ j := by
    intro i j
    dsimp only [f]
    have hinj := phpVar_inj (phpVar_decodePhpVar n (phpVar n i j))
    rw [hinj.1, hinj.2]
  have hsub : ∀ C ∈ phpCNF n, C.map (fun l => ⟨f l.var, l.sign⟩) ∈ phpMN_CNF m n := by
    intro C hC
    rcases List.mem_append.mp hC with hP | hH
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
      refine List.mem_append_left _ (List.mem_map.mpr
        ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩, List.mem_finRange _, ?_⟩)
      dsimp only [phpTotalityClause, phpMNTotalityClause]
      rw [List.map_map]
      exact List.map_congr_left fun j _ => by simp [hf_var]
    · obtain ⟨i₁, _, hm1⟩ := List.mem_flatMap.mp hH
      obtain ⟨i₂, hi2, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm2
      have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi2).2
      refine List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨⟨i₁.val, Nat.lt_of_lt_of_le i₁.isLt hmn⟩, List.mem_finRange _,
          List.mem_flatMap.mpr ⟨⟨i₂.val, Nat.lt_of_lt_of_le i₂.isLt hmn⟩,
            List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlt⟩,
            List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩⟩⟩)
      simp [phpInjectivityClause, phpMNInjectivityClause, hf_var]
  obtain ⟨π', hle'⟩ := resXorSpace_lift_vars f hsub π₀
  exact ⟨π', le_trans hle' hle⟩

end PHPMNLowerBounds

end PNP.ResXorExtensibleSpaceCore
