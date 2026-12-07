/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeletionAndSubstitutionRedundancyCore

/-!
# Polynomial-Size `SPR⁻` Refutations of the Bit Pigeonhole Principle

This module formalizes Section 4.2 of Samuel R. Buss and Neil Thapen,
*"DRAT and Propagation Redundancy Proofs Without New Variables"* (*SAT* 2019; *Logical Methods in
Computer Science* 17(2):12, 2021, `doi:10.23638/LMCS-17(2:12)2021`): the bit pigeonhole principle
`bitPHPCNF m` (`2 ^ m + 1` pigeons, `2 ^ m` holes) has polynomial-size refutations in deletion-free
subset propagation redundancy without new variables (`SPR⁻`, Buss–Thapen Theorem 4.4).

## Main Results

1. **Sequential validity toolkit (Section 1):** splitting `sprLinesValid` along list concatenation,
   `RUP`-only chains (`RupChainOK`) with weakening monotonicity, and size accounting.
2. **Buss–Thapen Lemma 4.2 (Section 2):** a schedule of `SPR` steps `(¬α_i, τ_i)` can be appended
   one after another without deletion when (1) `Γ|α_i ⊇ Γ|τ_i` up to subsumption (witnessed by an
   explicit chooser), (2) `τ_i ⊨ ¬α_i` with `dom τ_i = vars(¬α_i)`, and (3) every earlier clause
   `¬α_j` is either satisfied by `τ_i` or untouched by it (`lemma42_valid`). The certificates are
   concrete `subsumeCert`s. The symmetry form of condition (1) (`τ = α ∘ π` for a variable
   renaming `π`) is `renamedLit_mem_of_reduceClause`.
3. **Buss–Thapen Theorem 4.4 + Lemma 4.5 (Sections 3–5):** the explicit refutation
   `bitPHPSPRProof m : SPRProof (bitPHPCNF m)`: all clauses
   `C_{p,x,y} = (p ↛ y) ∨ (x ↛ p)` are introduced first by `SPR` steps with witness
   `τ = (p → p) ∧ (x → y)` (the pigeon swap `p ↔ x` applied to `α = (p → y) ∧ (x → p)`), followed by
   the Lemma 4.5 resolution refutation as `RUP` lines (weakenings via `subsumeCert`, binary bit-tree
   resolutions via `resolveCert`). Exported bounds: `bitPHPCNF_poly_sprNoDel` and
   `bitPHPCNF_poly_srNoDel` (size at most `8 * (2 ^ m + 1) ^ 6`).
4. **Genuine substitution redundancy from symmetries (Section 6):** a variable-to-literal symmetry
   `f` of `F` yields an `SRStep F C (α ∘ f)` (`srStepOfSymmetry`); on `bitPHPCNF m` the bit-flip
   symmetry adds `(0 ↛ y)` for `y ≠ 0` with a witness that is provably not a partial assignment
   (`bitFlipSubst_not_partialAssign`). This single step illustrates the extra power of `SR` over
   `PR`; it is not used by the refutation above.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.BussThapen

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse _ => rfl

private theorem dite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : p) : (if h : p then a h else b h) = a hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private theorem dite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : ¬p) : (if h : p then a h else b h) = b hp := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse _ => rfl

/-! ## Section 1: Sequential Validity Toolkit -/

/-- Validity of a concatenation of `SPRLine` lists splits at the seam. -/
theorem sprLinesValid_append {n : Nat} :
    ∀ (F : CNF n) (l₁ l₂ : List (SPRLine n)),
      sprLinesValid F (l₁ ++ l₂) =
        (sprLinesValid F l₁ && sprLinesValid (F ++ l₁.map SPRLine.clause) l₂)
  | F, [], l₂ => by
      rw [List.nil_append, List.map_nil, List.append_nil]
      rfl
  | F, l :: ls, l₂ => by
      rw [List.cons_append]
      show (l.isValid F && sprLinesValid (F ++ [l.clause]) (ls ++ l₂)) =
        ((l.isValid F && sprLinesValid (F ++ [l.clause]) ls) &&
          sprLinesValid (F ++ (l :: ls).map SPRLine.clause) l₂)
      rw [sprLinesValid_append (F ++ [l.clause]) ls l₂, List.map_cons, List.append_assoc,
        List.singleton_append, Bool.and_assoc]

/-- `RUP`-only `SPR` lines built from clause/certificate pairs. -/
def rupLines {n : Nat} (ls : List (Clause n × RUPCert n)) : List (SPRLine n) :=
  ls.map fun p => SPRLine.rup p.1 p.2

/-- Clauses added by `rupLines ls` are the first components of `ls`. -/
theorem rupLines_clauses {n : Nat} (ls : List (Clause n × RUPCert n)) :
    (rupLines ls).map SPRLine.clause = ls.map Prod.fst := by
  dsimp only [rupLines]
  rw [List.map_map]
  rfl

/-- Sequential validity of a `RUP` chain: each certificate is valid against the starting formula
extended by all earlier clauses of the chain. -/
def RupChainOK {n : Nat} : CNF n → List (Clause n × RUPCert n) → Prop
  | _, [] => True
  | F, p :: ps => p.2.isValid F p.1 = true ∧ RupChainOK (F ++ [p.1]) ps

/-- A valid `RUP` chain yields valid `SPR` lines. -/
theorem sprLinesValid_rupLines {n : Nat} :
    ∀ (F : CNF n) (ls : List (Clause n × RUPCert n)), RupChainOK F ls →
      sprLinesValid F (rupLines ls) = true
  | _, [], _ => rfl
  | F, p :: ps, h => by
      obtain ⟨h1, h2⟩ := h
      show ((SPRLine.rup p.1 p.2).isValid F && sprLinesValid (F ++ [p.1]) (rupLines ps)) = true
      rw [Bool.and_eq_true]
      exact ⟨h1, sprLinesValid_rupLines _ ps h2⟩

/-- `RUP` chains compose along concatenation. -/
theorem rupChainOK_append {n : Nat} :
    ∀ (F : CNF n) (l₁ l₂ : List (Clause n × RUPCert n)), RupChainOK F l₁ →
      RupChainOK (F ++ l₁.map Prod.fst) l₂ → RupChainOK F (l₁ ++ l₂)
  | F, [], l₂, _, h => by
      rw [List.map_nil, List.append_nil] at h
      exact h
  | F, p :: ps, l₂, h₁, h => by
      obtain ⟨h1, h2⟩ := h₁
      refine ⟨h1, rupChainOK_append _ ps l₂ h2 ?_⟩
      rw [List.append_assoc, List.singleton_append]
      rw [List.map_cons] at h
      exact h

/-- `RUP` chains are monotone under enlarging the starting formula (as a clause set). -/
theorem rupChainOK_mono {n : Nat} :
    ∀ {F G : CNF n} (ls : List (Clause n × RUPCert n)), (∀ D ∈ F, D ∈ G) →
      RupChainOK F ls → RupChainOK G ls
  | _, _, [], _, _ => trivial
  | F, G, p :: ps, hsub, h => by
      obtain ⟨h1, h2⟩ := h
      refine ⟨rupCert_mono_cnf hsub h1, rupChainOK_mono ps (fun D hD => ?_) h2⟩
      rcases List.mem_append.mp hD with hF | hp
      · exact List.mem_append_left _ (hsub D hF)
      · exact List.mem_append_right _ hp

/-- Independent blocks: if every block is a valid chain from `F`, so is their concatenation. -/
theorem rupChainOK_flatMap {n : Nat} {ι : Type} (f : ι → List (Clause n × RUPCert n)) :
    ∀ (xs : List ι) (F : CNF n), (∀ i ∈ xs, RupChainOK F (f i)) → RupChainOK F (xs.flatMap f)
  | [], _, _ => trivial
  | i :: is, F, h => by
      rw [List.flatMap_cons]
      refine rupChainOK_append F _ _ (h i List.mem_cons_self) ?_
      refine rupChainOK_flatMap f is _ fun j hj => ?_
      exact rupChainOK_mono _ (fun D hD => List.mem_append_left _ hD)
        (h j (List.mem_cons_of_mem _ hj))

/-- Independent single lines: if every line is valid against `F`, the list is a valid chain. -/
theorem rupChainOK_map {n : Nat} {ι : Type} (g : ι → Clause n × RUPCert n) :
    ∀ (xs : List ι) (F : CNF n), (∀ i ∈ xs, (g i).2.isValid F (g i).1 = true) →
      RupChainOK F (xs.map g)
  | [], _, _ => trivial
  | i :: is, F, h => by
      rw [List.map_cons]
      refine ⟨h i List.mem_cons_self, rupChainOK_map g is _ fun j hj => ?_⟩
      exact rupCert_mono_cnf (fun D hD => List.mem_append_left _ hD)
        (h j (List.mem_cons_of_mem _ hj))

/-- Left-fold of line sizes equals the initial value plus the sum of sizes. -/
theorem foldl_sprLine_size {n : Nat} :
    ∀ (ls : List (SPRLine n)) (init : Nat),
      ls.foldl (fun acc l => acc + l.size) init = init + (ls.map SPRLine.size).sum
  | [], init => (Nat.add_zero init).symm
  | l :: ls, init => by
      rw [List.foldl_cons, foldl_sprLine_size ls (init + l.size), List.map_cons, List.sum_cons,
        Nat.add_assoc]

/-- `SPRProof.size` as a sum of line sizes. -/
theorem sprProof_size_eq {n : Nat} {cnf : CNF n} (π : SPRProof cnf) :
    π.size = (π.lines.map SPRLine.size).sum := by
  dsimp only [SPRProof.size]
  rw [foldl_sprLine_size, Nat.zero_add]

/-- A sum of a mapped list is at most length times a pointwise bound. -/
theorem sum_map_le_length_mul {α : Type} (f : α → Nat) (b : Nat) :
    ∀ (xs : List α), (∀ a ∈ xs, f a ≤ b) → (xs.map f).sum ≤ xs.length * b
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ b]
      exact Nat.add_le_add (h a List.mem_cons_self)
        (sum_map_le_length_mul f b as fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Length of a `flatMap` is at most length times a pointwise bound. -/
theorem length_flatMap_le_mul {α β : Type} (f : α → List β) (b : Nat) :
    ∀ (xs : List α), (∀ a ∈ xs, (f a).length ≤ b) → (xs.flatMap f).length ≤ xs.length * b
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ b]
      exact Nat.add_le_add (h a List.mem_cons_self)
        (length_flatMap_le_mul f b as fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Size of `rupLines`: the sum of certificate sizes. -/
theorem rupLines_size {n : Nat} (ls : List (Clause n × RUPCert n)) :
    ((rupLines ls).map SPRLine.size).sum = (ls.map fun p => p.2.size).sum := by
  dsimp only [rupLines]
  rw [List.map_map]
  rfl

/-! ## Section 2: Buss–Thapen Lemma 4.2 (Deletion-Free Schedules of `SPR` Steps) -/

/-- If `D|_τ = D'` (`reduceClause τ D = some D'`), then `τ` satisfies no literal of `D` and `D'` keeps
exactly the literals of `D` not falsified by `τ`. -/
theorem reduceClause_eq_some {n : Nat} {τ : PartialAssign n} {D D' : Clause n}
    (h : reduceClause τ D = some D') :
    (∀ l ∈ D, τ l.var ≠ some l.sign) ∧ D' = D.filter (fun l => !(l.falsifiedBy τ)) := by
  dsimp only [reduceClause] at h
  by_cases hs : evalClausePartial τ D = some true
  · rw [hs] at h
    cases h
  · have hb : (evalClausePartial τ D == some true) = false := by
      cases hev : evalClausePartial τ D with
      | none => rfl
      | some b =>
          cases b
          · rfl
          · exact absurd hev hs
    rw [hb] at h
    injection h with h
    refine ⟨fun l hl heq => hs ((evalClausePartial_eq_some_true_iff τ D).mpr ⟨l, hl, heq⟩), h.symm⟩

/-- A clause untouched by `τ` is reduced to itself. -/
theorem reduceClause_of_untouched {n : Nat} {τ : PartialAssign n} {D : Clause n}
    (h : ∀ l ∈ D, τ l.var = none) : reduceClause τ D = some D := by
  have hs : evalClausePartial τ D ≠ some true := by
    intro hev
    obtain ⟨l, hl, heq⟩ := (evalClausePartial_eq_some_true_iff τ D).mp hev
    rw [h l hl] at heq
    cases heq
  have hb : (evalClausePartial τ D == some true) = false := by
    cases hev : evalClausePartial τ D with
    | none => rfl
    | some b =>
        cases b
        · rfl
        · exact absurd hev hs
  dsimp only [reduceClause]
  rw [hb]
  refine congrArg some (List.filter_eq_self.mpr fun l hl => ?_)
  dsimp only [Lit.falsifiedBy]
  rw [h l hl]
  rfl

/-- **Symmetry form of Lemma 4.2 (1):** if `τ = α ∘ π` for a variable renaming `π` that fixes every
variable outside `dom τ`, and `C` contains every literal falsified by `α` (so `C ⊇ ¬α`), then for
every `D` with `D|_τ = D'` the renamed clause `π(D)` lies inside `C ∪ D'`. Hence any `E ∈ F`
with `E ⊆ π(D)` subsumes `C ∨ D'`. -/
theorem renamedLit_mem_of_reduceClause {n : Nat} (π : Fin n → Fin n) {α τ : PartialAssign n}
    {C D D' : Clause n} (hτ : ∀ v, τ v = α (π v)) (hfix : ∀ v, τ v = none → π v = v)
    (hC : ∀ l : Lit n, α l.var = some (!l.sign) → l ∈ C) (hred : reduceClause τ D = some D') :
    ∀ l ∈ D, (⟨π l.var, l.sign⟩ : Lit n) ∈ C ++ D' := by
  obtain ⟨hns, hD'⟩ := reduceClause_eq_some hred
  intro l hl
  cases hv : τ l.var with
  | none =>
      have hpi : π l.var = l.var := hfix _ hv
      refine List.mem_append_right _ ?_
      rw [hD', hpi]
      refine List.mem_filter.mpr ⟨hl, ?_⟩
      dsimp only [Lit.falsifiedBy]
      rw [hv]
      rfl
  | some b =>
      have hb : b = !l.sign := by
        have hne := hns l hl
        rw [hv] at hne
        cases b <;> cases hs : l.sign <;> rw [hs] at hne <;> first | rfl | exact absurd rfl hne
      refine List.mem_append_left _ (hC _ ?_)
      dsimp only
      rw [← hτ, hv, hb]

/-- Certificate list for a subsumption-based `SPR` step: for each `D ∈ F` not satisfied by `τ`, the
reduced clause `D|_τ` with a `subsumeCert` from the chosen clause `g D`. -/
def symCerts {n : Nat} (F : CNF n) (C : Clause n) (τ : PartialAssign n)
    (g : Clause n → Clause n) : List (Clause n × RUPCert n) :=
  F.filterMap fun D => (reduceClause τ D).map fun D' => (D', subsumeCert (C ++ D') (g D))

/-- `symCerts` has total certificate size at most `2 * |F|`. -/
theorem symCerts_size_le {n : Nat} (C : Clause n) (τ : PartialAssign n) (g : Clause n → Clause n) :
    ∀ F : CNF n, certsSize (symCerts F C τ g) ≤ 2 * F.length
  | [] => Nat.zero_le _
  | D :: Ds => by
      have ih := symCerts_size_le C τ g Ds
      dsimp only [symCerts] at ih ⊢
      rw [List.filterMap_cons, List.length_cons]
      cases hr : reduceClause τ D with
      | none =>
          rw [Option.map_none]
          exact Nat.le_trans ih (by omega)
      | some D' =>
          rw [Option.map_some]
          show certsSize ((D', subsumeCert (C ++ D') (g D)) :: _) ≤ _
          rw [certsSize_cons]
          have := subsumeCert_size_le (C ++ D') (g D)
          dsimp only
          omega

/-- **Validity of one subsumption-based `SPR` line:** `dom τ = vars C`, `τ ⊨ C`, and every reduced
clause `D|_τ` (`D ∈ F`) has a listed `subsumeCert` from some `E ∈ F` with `E ⊆ C ∨ D|_τ`. -/
theorem sprLine_valid_of_cover {n : Nat} {F : CNF n} {C : Clause n} {τ : PartialAssign n}
    {certs : List (Clause n × RUPCert n)}
    (hdom : ∀ v : Fin n, (τ v).isSome = occursInClause v C)
    (hsat : evalClausePartial τ C = some true)
    (hcov : ∀ D ∈ F, ∀ D', reduceClause τ D = some D' →
      ∃ E ∈ F, (∀ l ∈ E, l ∈ C ++ D') ∧ (D', subsumeCert (C ++ D') E) ∈ certs) :
    (SPRLine.spr C τ certs).isValid F = true := by
  dsimp only [SPRLine.isValid]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact List.all_eq_true.mpr fun v _ => decide_eq_true (hdom v)
  · rw [hsat]
    rfl
  · refine List.all_eq_true.mpr fun D' hD' => ?_
    have hD'' : D' ∈ F.filterMap (reduceClause τ) := hD'
    obtain ⟨D, hD, hred⟩ := List.mem_filterMap.mp hD''
    obtain ⟨E, hE, hsub, hmem⟩ := hcov D hD D' hred
    exact List.any_eq_true.mpr ⟨_, hmem,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, subsumeCert_valid hE hsub⟩⟩

/-- Validity of an `SPR` line with `symCerts`, given a chooser `g` covering every reduced clause. -/
theorem sprLine_symCerts_valid {n : Nat} {F : CNF n} {C : Clause n} {τ : PartialAssign n}
    {g : Clause n → Clause n}
    (hdom : ∀ v : Fin n, (τ v).isSome = occursInClause v C)
    (hsat : evalClausePartial τ C = some true)
    (hg : ∀ D ∈ F, ∀ D', reduceClause τ D = some D' → g D ∈ F ∧ ∀ l ∈ g D, l ∈ C ++ D') :
    (SPRLine.spr C τ (symCerts F C τ g)).isValid F = true := by
  refine sprLine_valid_of_cover hdom hsat fun D hD D' hred => ?_
  refine ⟨g D, (hg D hD D' hred).1, (hg D hD D' hred).2, List.mem_filterMap.mpr ⟨D, hD, ?_⟩⟩
  rw [hred]
  rfl

/-- One step of a Lemma 4.2 schedule: the added clause `clause = ¬α`, the `SPR` witness
`witness = τ`, and a `chooser` mapping each clause `D` of the base formula `Γ` to a clause of `Γ`
subsuming `¬α ∨ D|_τ`. -/
structure SymStep (n : Nat) where
  clause : Clause n
  witness : PartialAssign n
  chooser : Clause n → Clause n

/-- Chooser extended by the identity outside the base formula `Γ`. -/
def extChooser {n : Nat} (Γ : CNF n) (g : Clause n → Clause n) : Clause n → Clause n :=
  fun D => if D ∈ Γ then g D else D

/-- The `SPR` lines of a Lemma 4.2 schedule appended to the current formula. -/
def lemma42Lines {n : Nat} (Γ : CNF n) : CNF n → List (SymStep n) → List (SPRLine n)
  | _, [] => []
  | F, s :: ss =>
      SPRLine.spr s.clause s.witness (symCerts F s.clause s.witness (extChooser Γ s.chooser)) ::
        lemma42Lines Γ (F ++ [s.clause]) ss

/-- Clauses added by a Lemma 4.2 schedule. -/
theorem lemma42Lines_clauses {n : Nat} (Γ : CNF n) :
    ∀ (F : CNF n) (ss : List (SymStep n)),
      (lemma42Lines Γ F ss).map SPRLine.clause = ss.map SymStep.clause
  | _, [] => rfl
  | F, s :: ss => by
      show s.clause :: (lemma42Lines Γ (F ++ [s.clause]) ss).map SPRLine.clause =
        s.clause :: ss.map SymStep.clause
      rw [lemma42Lines_clauses Γ (F ++ [s.clause]) ss]

/-- Number of lines of a Lemma 4.2 schedule. -/
theorem lemma42Lines_length {n : Nat} (Γ : CNF n) :
    ∀ (F : CNF n) (ss : List (SymStep n)), (lemma42Lines Γ F ss).length = ss.length
  | _, [] => rfl
  | F, s :: ss => by
      show (lemma42Lines Γ (F ++ [s.clause]) ss).length + 1 = ss.length + 1
      rw [lemma42Lines_length Γ (F ++ [s.clause]) ss]

/-- Each line of a Lemma 4.2 schedule has size at most `2 * (|F| + #steps) + 1`. -/
theorem lemma42Lines_size_le {n : Nat} (Γ : CNF n) :
    ∀ (F : CNF n) (ss : List (SymStep n)),
      ∀ l ∈ lemma42Lines Γ F ss, l.size ≤ 2 * (F.length + ss.length) + 1
  | _, [] => fun _ h => by cases h
  | F, s :: ss => by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · show certsSize _ + 1 ≤ _
        have := symCerts_size_le s.clause s.witness (extChooser Γ s.chooser) F
        rw [List.length_cons]
        omega
      · have := lemma42Lines_size_le Γ (F ++ [s.clause]) ss l hl
        rw [List.length_append, List.length_singleton] at this
        rw [List.length_cons]
        omega

/-- Lemma 4.2 (3): an earlier clause `D` is compatible with a later witness `τ` if `τ` satisfies it
or leaves all its variables unassigned. -/
def Compat {n : Nat} (D : Clause n) (τ : PartialAssign n) : Prop :=
  (∃ l ∈ D, τ l.var = some l.sign) ∨ ∀ l ∈ D, τ l.var = none

/-- Lemma 4.2 (1), up to subsumption: the chooser covers every base clause reduced by the witness. -/
def SymStep.GammaOK {n : Nat} (Γ : CNF n) (s : SymStep n) : Prop :=
  ∀ D ∈ Γ, ∀ D', reduceClause s.witness D = some D' →
    s.chooser D ∈ Γ ∧ ∀ l ∈ s.chooser D, l ∈ s.clause ++ D'

/-- Lemma 4.2 (2): `dom τ = vars(¬α)` and `τ ⊨ ¬α`. -/
def SymStep.LocalOK {n : Nat} (s : SymStep n) : Prop :=
  (∀ v : Fin n, (s.witness v).isSome = occursInClause v s.clause) ∧
    evalClausePartial s.witness s.clause = some true

/-- Inductive core of Lemma 4.2 with an arbitrary current formula `F ⊇ Γ`. -/
theorem lemma42_valid_aux {n : Nat} (Γ : CNF n) :
    ∀ (ss : List (SymStep n)) (F : CNF n), (∀ D ∈ Γ, D ∈ F) →
      (∀ D ∈ F, D ∈ Γ ∨ ∀ s ∈ ss, Compat D s.witness) →
      (∀ s ∈ ss, s.GammaOK Γ ∧ s.LocalOK) →
      ss.Pairwise (fun s t => Compat s.clause t.witness) →
      sprLinesValid F (lemma42Lines Γ F ss) = true
  | [], _, _, _, _, _ => rfl
  | s :: ss, F, hΓF, hF, hok, hpw => by
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
      obtain ⟨hG, hdom, hsat⟩ := hok s List.mem_cons_self
      show ((SPRLine.spr s.clause s.witness
          (symCerts F s.clause s.witness (extChooser Γ s.chooser))).isValid F &&
        sprLinesValid (F ++ [s.clause]) (lemma42Lines Γ (F ++ [s.clause]) ss)) = true
      refine Bool.and_eq_true_iff.mpr ⟨sprLine_symCerts_valid hdom hsat ?_, ?_⟩
      · intro D hD D' hred
        by_cases hDΓ : D ∈ Γ
        · dsimp only [extChooser]
          rw [ite_pos_eq hDΓ]
          exact ⟨hΓF _ (hG D hDΓ D' hred).1, (hG D hDΓ D' hred).2⟩
        · dsimp only [extChooser]
          rw [ite_neg_eq hDΓ]
          rcases hF D hD with h | h
          · exact absurd h hDΓ
          · rcases h s List.mem_cons_self with ⟨l, hl, hsl⟩ | hun
            · exact absurd hsl ((reduceClause_eq_some hred).1 l hl)
            · rw [reduceClause_of_untouched hun] at hred
              injection hred with hred
              subst hred
              exact ⟨hD, fun l hl => List.mem_append_right _ hl⟩
      · refine lemma42_valid_aux Γ ss (F ++ [s.clause])
          (fun D hD => List.mem_append_left _ (hΓF D hD)) (fun D hD => ?_)
          (fun t ht => hok t (List.mem_cons_of_mem _ ht)) htail
        rcases List.mem_append.mp hD with hD | hD
        · rcases hF D hD with h | h
          · exact Or.inl h
          · exact Or.inr fun t ht => h t (List.mem_cons_of_mem _ ht)
        · obtain rfl := List.mem_singleton.mp hD
          exact Or.inr hhead

/-- **Buss–Thapen Lemma 4.2:** for a schedule `(¬α_0, τ_0), …, (¬α_k, τ_k)` over a base formula
`Γ` satisfying (1) `GammaOK` (`Γ|α_i ⊇ Γ|τ_i` up to subsumption, via the chooser), (2) `LocalOK`
(`τ_i ⊨ ¬α_i`, `dom τ_i = vars(¬α_i)`), and (3) pairwise compatibility (each earlier `¬α_j` is
satisfied or untouched by `τ_i`), the clauses `¬α_i` can be added to `Γ` by consecutive valid
`SPR` steps without deletion. -/
theorem lemma42_valid {n : Nat} (Γ : CNF n) (ss : List (SymStep n))
    (hok : ∀ s ∈ ss, s.GammaOK Γ ∧ s.LocalOK)
    (hpw : ss.Pairwise (fun s t => Compat s.clause t.witness)) :
    sprLinesValid Γ (lemma42Lines Γ Γ ss) = true :=
  lemma42_valid_aux Γ ss Γ (fun _ h => h) (fun _ h => Or.inl h) hok hpw

/-! ## Section 3: Pigeon Placements and the `SPR` Schedule for `BPHP` (Theorem 4.4) -/

/-- Partial assignment placing pigeon `a` in hole `ya` and pigeon `b` in hole `yb` (all bits),
leaving every other variable unassigned. -/
def placeTwo (m : Nat) (a : Fin (2 ^ m + 1)) (ya : Fin (2 ^ m)) (b : Fin (2 ^ m + 1))
    (yb : Fin (2 ^ m)) : PartialAssign ((2 ^ m + 1) * m) :=
  fun v => if bpPigeon m v = a then some (holeBit ya (bpBit m v))
    else if bpPigeon m v = b then some (holeBit yb (bpBit m v)) else none

/-- `placeTwo` on the bits of the first pigeon. -/
theorem placeTwo_left (m : Nat) (a : Fin (2 ^ m + 1)) (ya : Fin (2 ^ m)) (b : Fin (2 ^ m + 1))
    (yb : Fin (2 ^ m)) (i : Fin m) : placeTwo m a ya b yb (bpVar m a i) = some (holeBit ya i) := by
  dsimp only [placeTwo]
  rw [bpPigeon_bpVar, bpBit_bpVar, ite_pos_eq rfl]

/-- `placeTwo` on the bits of the second pigeon. -/
theorem placeTwo_right {m : Nat} {a b : Fin (2 ^ m + 1)} (ya yb : Fin (2 ^ m)) (hba : b ≠ a)
    (i : Fin m) : placeTwo m a ya b yb (bpVar m b i) = some (holeBit yb i) := by
  dsimp only [placeTwo]
  rw [bpPigeon_bpVar, bpBit_bpVar, ite_neg_eq hba, ite_pos_eq rfl]

/-- `placeTwo` leaves the bits of every other pigeon unassigned. -/
theorem placeTwo_other {m : Nat} {a b q : Fin (2 ^ m + 1)} (ya yb : Fin (2 ^ m)) (hqa : q ≠ a)
    (hqb : q ≠ b) (i : Fin m) : placeTwo m a ya b yb (bpVar m q i) = none := by
  dsimp only [placeTwo]
  rw [bpPigeon_bpVar, ite_neg_eq hqa, ite_neg_eq hqb]

/-- Two distinct holes differ in some bit. -/
theorem exists_holeBit_ne {m : Nat} {h y : Fin (2 ^ m)} (hne : h ≠ y) :
    ∃ i : Fin m, holeBit h i = !holeBit y i := by
  by_contra hc
  apply hne
  apply hole_ext
  intro i
  cases hh : holeBit h i <;> cases hy : holeBit y i
  · rfl
  · exact absurd ⟨i, by simp only [hh, hy, Bool.not_true]⟩ hc
  · exact absurd ⟨i, by simp only [hh, hy, Bool.not_false]⟩ hc
  · rfl

/-- Membership in `(q ↛ y)`. -/
theorem mem_notAtHole {m : Nat} {q : Fin (2 ^ m + 1)} {y : Fin (2 ^ m)}
    {l : Lit ((2 ^ m + 1) * m)} : l ∈ notAtHole m q y ↔ ∃ i : Fin m, l = holeLit m q y i := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- `(q ↛ y)` has exactly `m` literals. -/
theorem notAtHole_length (m : Nat) (q : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) :
    (notAtHole m q y).length = m := by
  dsimp only [notAtHole]
  rw [List.length_map, List.length_finRange]

/-- If a partial assignment places pigeon `q` in hole `h ≠ y`, it satisfies a literal of
`(q ↛ y)`. -/
theorem notAtHole_sat_of_place {m : Nat} {σ : PartialAssign ((2 ^ m + 1) * m)}
    {q : Fin (2 ^ m + 1)} {h y : Fin (2 ^ m)}
    (hplace : ∀ i : Fin m, σ (bpVar m q i) = some (holeBit h i)) (hne : h ≠ y) :
    ∃ l ∈ notAtHole m q y, σ l.var = some l.sign := by
  obtain ⟨i, hi⟩ := exists_holeBit_ne hne
  refine ⟨holeLit m q y i, mem_notAtHole.mpr ⟨i, rfl⟩, ?_⟩
  dsimp only [holeLit]
  rw [hplace, hi]

/-- Occurrence is disjunctive over clause concatenation. -/
theorem occursInClause_append {n : Nat} (v : Fin n) (A B : Clause n) :
    occursInClause v (A ++ B) = (occursInClause v A || occursInClause v B) := by
  dsimp only [occursInClause]
  rw [List.any_append]

/-- A bit variable of pigeon `q` occurs in `(a ↛ y)` iff `q = a`. -/
theorem occursInClause_notAtHole (m : Nat) (q a : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) (i : Fin m) :
    occursInClause (bpVar m q i) (notAtHole m a y) = decide (q = a) := by
  by_cases hqa : q = a
  · rw [hqa, decide_eq_true rfl]
    exact List.any_eq_true.mpr ⟨holeLit m a y i, mem_notAtHole.mpr ⟨i, rfl⟩, decide_eq_true rfl⟩
  · rw [decide_eq_false hqa]
    refine List.any_eq_false.mpr fun l hl hd => ?_
    obtain ⟨j, rfl⟩ := mem_notAtHole.mp hl
    have hv : bpVar m a j = bpVar m q i := of_decide_eq_true hd
    exact hqa (bpVar_inj hv).1.symm

/-- Transposition of two pigeons. -/
def pigeonSwap {N : Nat} (a b c : Fin N) : Fin N :=
  if c = a then b else if c = b then a else c

/-- `pigeonSwap` is an involution. -/
theorem pigeonSwap_invol {N : Nat} (a b c : Fin N) : pigeonSwap a b (pigeonSwap a b c) = c := by
  by_cases hca : c = a
  · dsimp only [pigeonSwap]
    rw [ite_pos_eq hca]
    by_cases hba : b = a
    · rw [ite_pos_eq hba, hca, hba]
    · rw [ite_neg_eq hba, ite_pos_eq rfl, hca]
  · by_cases hcb : c = b
    · dsimp only [pigeonSwap]
      rw [ite_neg_eq hca, ite_pos_eq hcb, ite_pos_eq rfl, hcb]
    · dsimp only [pigeonSwap]
      rw [ite_neg_eq hca, ite_neg_eq hcb, ite_neg_eq hca, ite_neg_eq hcb]

/-- `pigeonSwap` is injective. -/
theorem pigeonSwap_injective {N : Nat} {a b c d : Fin N} (h : pigeonSwap a b c = pigeonSwap a b d) :
    c = d := by
  rw [← pigeonSwap_invol a b c, h, pigeonSwap_invol]

/-- Variable renaming swapping all bits of pigeons `a` and `b`. -/
def swapVar (m : Nat) (a b : Fin (2 ^ m + 1)) (v : Fin ((2 ^ m + 1) * m)) : Fin ((2 ^ m + 1) * m) :=
  bpVar m (pigeonSwap a b (bpPigeon m v)) (bpBit m v)

/-- Literal renaming induced by `swapVar` (polarity kept). -/
def swapLit (m : Nat) (a b : Fin (2 ^ m + 1)) (l : Lit ((2 ^ m + 1) * m)) : Lit ((2 ^ m + 1) * m) :=
  ⟨swapVar m a b l.var, l.sign⟩

/-- Renaming a hole literal moves it to the swapped pigeon. -/
theorem swapLit_holeLit (m : Nat) (a b q : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) (i : Fin m) :
    swapLit m a b (holeLit m q y i) = holeLit m (pigeonSwap a b q) y i := by
  dsimp only [swapLit, swapVar, holeLit]
  rw [bpPigeon_bpVar, bpBit_bpVar]

/-- Renaming `(q ↛ y)` gives `(π(q) ↛ y)`. -/
theorem map_swapLit_notAtHole (m : Nat) (a b q : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) :
    (notAtHole m q y).map (swapLit m a b) = notAtHole m (pigeonSwap a b q) y := by
  dsimp only [notAtHole]
  rw [List.map_map]
  congr 1
  funext i
  exact swapLit_holeLit m a b q y i

/-- Chooser for the pigeon-swap symmetry: the renamed clause if it is a `BPHP` axiom, otherwise
its halves exchanged (`(π(x') ↛ z) ∨ (π(x) ↛ z)`). -/
def bpChooser (m : Nat) (a b : Fin (2 ^ m + 1)) (D : Clause ((2 ^ m + 1) * m)) :
    Clause ((2 ^ m + 1) * m) :=
  if D.map (swapLit m a b) ∈ bitPHPCNF m then D.map (swapLit m a b)
  else (D.map (swapLit m a b)).drop m ++ (D.map (swapLit m a b)).take m

/-- The pigeon swap maps `BPHP` axioms to `BPHP` axioms (up to literal order): `bpChooser` returns
an axiom whose literals all lie in the renamed clause. -/
theorem bpChooser_spec (m : Nat) (a b : Fin (2 ^ m + 1)) {D : Clause ((2 ^ m + 1) * m)}
    (hD : D ∈ bitPHPCNF m) :
    bpChooser m a b D ∈ bitPHPCNF m ∧ ∀ l ∈ bpChooser m a b D, l ∈ D.map (swapLit m a b) := by
  obtain ⟨x, x', z, hlt, rfl⟩ := mem_bitPHPCNF.mp hD
  have hR : (bitPHPClause m x x' z).map (swapLit m a b) =
      notAtHole m (pigeonSwap a b x) z ++ notAtHole m (pigeonSwap a b x') z := by
    dsimp only [bitPHPClause]
    rw [List.map_append, map_swapLit_notAtHole, map_swapLit_notAtHole]
  dsimp only [bpChooser]
  by_cases hin : (bitPHPClause m x x' z).map (swapLit m a b) ∈ bitPHPCNF m
  · rw [ite_pos_eq hin]
    exact ⟨hin, fun l hl => hl⟩
  · rw [ite_neg_eq hin]
    refine ⟨?_, fun l hl => ?_⟩
    · rw [hR, List.drop_left' (notAtHole_length _ _ _), List.take_left' (notAtHole_length _ _ _)]
      have hne : pigeonSwap a b x ≠ pigeonSwap a b x' := fun h =>
        (Fin.ne_of_lt hlt) (pigeonSwap_injective h)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact absurd (by rw [hR]; exact mem_bitPHPCNF.mpr ⟨_, _, z, h1, rfl⟩) hin
      · exact mem_bitPHPCNF.mpr ⟨_, _, z, h2, rfl⟩
    · rcases List.mem_append.mp hl with h | h
      · exact List.mem_of_mem_drop h
      · exact List.mem_of_mem_take h

/-- The clause `C_{p,x,y} = (p ↛ y) ∨ (x ↛ p)` of Buss–Thapen Theorem 4.4 (`p` is used both as a
pigeon and as a hole). -/
def sprClause (m : Nat) (p : Fin (2 ^ m)) (x : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) :
    Clause ((2 ^ m + 1) * m) :=
  notAtHole m p.castSucc y ++ notAtHole m x p

/-- The `SPR` witness `τ_{p,x,y} = (p → p) ∧ (x → y)`. -/
def sprWitness (m : Nat) (p : Fin (2 ^ m)) (x : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) :
    PartialAssign ((2 ^ m + 1) * m) :=
  placeTwo m p.castSucc p x y

/-- The Lemma 4.2 step adding `C_{p,x,y}` with witness `τ_{p,x,y}` and the pigeon-swap chooser. -/
def sprStep (m : Nat) (p : Fin (2 ^ m)) (x : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) :
    SymStep ((2 ^ m + 1) * m) :=
  ⟨sprClause m p x y, sprWitness m p x y, bpChooser m p.castSucc x⟩

/-- Lemma 4.2 (2) for `C_{p,x,y}`: `dom τ = vars(C)` and `τ ⊨ C` (since `p ≠ y`). -/
theorem sprStep_localOK {m : Nat} {p : Fin (2 ^ m)} {x : Fin (2 ^ m + 1)} {y : Fin (2 ^ m)}
    (hx : p.castSucc < x) (hy : p < y) : (sprStep m p x y).LocalOK := by
  have hxp : x ≠ p.castSucc := Fin.ne_of_gt hx
  refine ⟨fun v => ?_, ?_⟩
  · show (placeTwo m p.castSucc p x y v).isSome =
      occursInClause v (notAtHole m p.castSucc y ++ notAtHole m x p)
    rw [← bpVar_bpPigeon_bpBit m v]
    generalize bpPigeon m v = q
    generalize bpBit m v = i
    rw [occursInClause_append, occursInClause_notAtHole, occursInClause_notAtHole]
    by_cases hq1 : q = p.castSucc
    · rw [hq1, placeTwo_left, decide_eq_true rfl, Bool.true_or]
      rfl
    · by_cases hq2 : q = x
      · rw [hq2, placeTwo_right _ _ hxp, decide_eq_false hxp, decide_eq_true rfl, Bool.or_true]
        rfl
      · rw [placeTwo_other _ _ hq1 hq2, decide_eq_false hq1, decide_eq_false hq2]
        rfl
  · show evalClausePartial (placeTwo m p.castSucc p x y)
      (notAtHole m p.castSucc y ++ notAtHole m x p) = some true
    refine (evalClausePartial_eq_some_true_iff _ _).mpr ?_
    obtain ⟨l, hl, hs⟩ := notAtHole_sat_of_place
      (fun i => placeTwo_left m p.castSucc p x y i) (Fin.ne_of_lt hy)
    exact ⟨l, List.mem_append_left _ hl, hs⟩

/-- Lemma 4.2 (1) for `C_{p,x,y}`: `τ = α ∘ π` for `α = (p → y) ∧ (x → p)` and the pigeon swap
`π = (p x)`, a symmetry of `BPHP`; hence `bpChooser` covers every reduced axiom. -/
theorem sprStep_gammaOK {m : Nat} {p : Fin (2 ^ m)} {x : Fin (2 ^ m + 1)} {y : Fin (2 ^ m)}
    (hx : p.castSucc < x) : (sprStep m p x y).GammaOK (bitPHPCNF m) := by
  intro D hD D' hred
  have hxp : x ≠ p.castSucc := Fin.ne_of_gt hx
  have hτ : ∀ v, sprWitness m p x y v =
      placeTwo m p.castSucc y x p (swapVar m p.castSucc x v) := by
    intro v
    rw [← bpVar_bpPigeon_bpBit m v]
    generalize bpPigeon m v = q
    generalize bpBit m v = i
    dsimp only [swapVar, sprWitness]
    rw [bpPigeon_bpVar, bpBit_bpVar]
    by_cases hq1 : q = p.castSucc
    · rw [hq1]
      dsimp only [pigeonSwap]
      rw [ite_pos_eq rfl, placeTwo_left, placeTwo_right _ _ hxp]
    · by_cases hq2 : q = x
      · rw [hq2]
        dsimp only [pigeonSwap]
        rw [ite_neg_eq hxp, ite_pos_eq rfl, placeTwo_right _ _ hxp, placeTwo_left]
      · dsimp only [pigeonSwap]
        rw [ite_neg_eq hq1, ite_neg_eq hq2, placeTwo_other _ _ hq1 hq2, placeTwo_other _ _ hq1 hq2]
  have hfix : ∀ v, sprWitness m p x y v = none → swapVar m p.castSucc x v = v := by
    intro v hv
    rw [← bpVar_bpPigeon_bpBit m v] at hv ⊢
    generalize bpPigeon m v = q at hv ⊢
    generalize bpBit m v = i at hv ⊢
    dsimp only [sprWitness] at hv
    by_cases hq1 : q = p.castSucc
    · rw [hq1, placeTwo_left] at hv
      cases hv
    · by_cases hq2 : q = x
      · rw [hq2, placeTwo_right _ _ hxp] at hv
        cases hv
      · dsimp only [swapVar, pigeonSwap]
        rw [bpPigeon_bpVar, bpBit_bpVar, ite_neg_eq hq1, ite_neg_eq hq2]
  have hC : ∀ l : Lit ((2 ^ m + 1) * m), placeTwo m p.castSucc y x p l.var = some (!l.sign) →
      l ∈ (sprStep m p x y).clause := by
    rintro ⟨v, s⟩ h
    dsimp only at h
    show (⟨v, s⟩ : Lit _) ∈ notAtHole m p.castSucc y ++ notAtHole m x p
    rw [← bpVar_bpPigeon_bpBit m v] at h ⊢
    generalize bpPigeon m v = q at h ⊢
    generalize bpBit m v = i at h ⊢
    by_cases hq1 : q = p.castSucc
    · rw [hq1, placeTwo_left] at h
      have hb := Option.some.inj h
      rw [hq1]
      refine List.mem_append_left _ (mem_notAtHole.mpr ⟨i, ?_⟩)
      dsimp only [holeLit]
      rw [hb, Bool.not_not]
    · by_cases hq2 : q = x
      · rw [hq2, placeTwo_right _ _ hxp] at h
        have hb := Option.some.inj h
        rw [hq2]
        refine List.mem_append_right _ (mem_notAtHole.mpr ⟨i, ?_⟩)
        dsimp only [holeLit]
        rw [hb, Bool.not_not]
      · rw [placeTwo_other _ _ hq1 hq2] at h
        cases h
  have hren := renamedLit_mem_of_reduceClause (swapVar m p.castSucc x) hτ hfix hC hred
  obtain ⟨hmem, hsub⟩ := bpChooser_spec m p.castSucc x hD
  refine ⟨hmem, fun l hl => ?_⟩
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp (hsub l hl)
  exact hren l0 hl0

/-- Lemma 4.2 (3) for the `BPHP` schedule: `C_{p₁,x₁,y₁}` is compatible with `τ_{p₂,x₂,y₂}` whenever
`p₁ ≤ p₂` (satisfied when the two share pigeon `p₁ = p₂` or pigeon `x₁`, untouched otherwise). -/
theorem sprStep_compat {m : Nat} {p₁ p₂ : Fin (2 ^ m)} {x₁ x₂ : Fin (2 ^ m + 1)}
    {y₁ y₂ : Fin (2 ^ m)} (hy₁ : p₁ < y₁) (hx₂ : p₂.castSucc < x₂) (hy₂ : p₂ < y₂)
    (hp : p₁ ≤ p₂) : Compat (sprClause m p₁ x₁ y₁) (sprWitness m p₂ x₂ y₂) := by
  have hx2p : x₂ ≠ p₂.castSucc := Fin.ne_of_gt hx₂
  rcases Fin.lt_or_eq_of_le hp with hlt | heq
  · by_cases ha : x₁ = p₂.castSucc
    · left
      obtain ⟨l, hl, hs⟩ := notAtHole_sat_of_place (σ := sprWitness m p₂ x₂ y₂) (q := x₁)
        (h := p₂) (fun i => by rw [ha]; exact placeTwo_left m _ _ _ _ i) (Fin.ne_of_gt hlt)
      exact ⟨l, List.mem_append_right _ hl, hs⟩
    · by_cases hb : x₁ = x₂
      · left
        obtain ⟨l, hl, hs⟩ := notAtHole_sat_of_place (σ := sprWitness m p₂ x₂ y₂) (q := x₁)
          (h := y₂) (fun i => by rw [hb]; exact placeTwo_right _ _ hx2p i)
          (Fin.ne_of_gt (Fin.lt_trans hlt hy₂))
        exact ⟨l, List.mem_append_right _ hl, hs⟩
      · right
        have h1 : p₁.castSucc ≠ p₂.castSucc := Fin.ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hlt)
        have h2 : p₁.castSucc ≠ x₂ :=
          Fin.ne_of_lt (Fin.lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) hx₂)
        intro l hl
        rcases List.mem_append.mp hl with h | h
        · obtain ⟨i, rfl⟩ := mem_notAtHole.mp h
          exact placeTwo_other _ _ h1 h2 i
        · obtain ⟨i, rfl⟩ := mem_notAtHole.mp h
          exact placeTwo_other _ _ ha hb i
  · left
    subst heq
    obtain ⟨l, hl, hs⟩ := notAtHole_sat_of_place (σ := sprWitness m p₁ x₂ y₂) (q := p₁.castSucc)
      (h := p₁) (fun i => placeTwo_left m _ _ _ _ i) (Fin.ne_of_lt hy₁)
    exact ⟨l, List.mem_append_left _ hl, hs⟩

/-- All Theorem 4.4 steps for a fixed `p`: `C_{p,x,y}` for pigeons `x > p` and holes `y > p`. -/
def sprBlock (m : Nat) (p : Fin (2 ^ m)) : List (SymStep ((2 ^ m + 1) * m)) :=
  (List.finRange (2 ^ m + 1)).flatMap fun x => (List.finRange (2 ^ m)).flatMap fun y =>
    if p.castSucc < x ∧ p < y then [sprStep m p x y] else []

/-- The full Theorem 4.4 schedule, ordered by increasing `p`. -/
def sprSchedule (m : Nat) : List (SymStep ((2 ^ m + 1) * m)) :=
  (List.finRange (2 ^ m)).flatMap (sprBlock m)

/-- Membership in `sprBlock`. -/
theorem mem_sprBlock {m : Nat} {p : Fin (2 ^ m)} {s : SymStep ((2 ^ m + 1) * m)}
    (h : s ∈ sprBlock m p) : ∃ x y, p.castSucc < x ∧ p < y ∧ s = sprStep m p x y := by
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hx
  by_cases hc : p.castSucc < x ∧ p < y
  · rw [ite_pos_eq hc] at hy
    exact ⟨x, y, hc.1, hc.2, List.mem_singleton.mp hy⟩
  · rw [ite_neg_eq hc] at hy
    cases hy

/-- Every admissible `C_{p,x,y}` is added by the schedule. -/
theorem sprClause_mem_schedule {m : Nat} {p : Fin (2 ^ m)} {x : Fin (2 ^ m + 1)} {y : Fin (2 ^ m)}
    (hx : p.castSucc < x) (hy : p < y) :
    sprClause m p x y ∈ (sprSchedule m).map SymStep.clause := by
  refine List.mem_map.mpr ⟨sprStep m p x y, ?_, rfl⟩
  refine List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩
  refine List.mem_flatMap.mpr ⟨x, List.mem_finRange x, ?_⟩
  refine List.mem_flatMap.mpr ⟨y, List.mem_finRange y, ?_⟩
  rw [ite_pos_eq ⟨hx, hy⟩]
  exact List.mem_singleton_self _

/-- A list whose elements are pairwise related in both orders is `Pairwise`. -/
theorem pairwise_of_forall_mem {β : Type} {R : β → β → Prop} :
    ∀ (l : List β), (∀ a ∈ l, ∀ b ∈ l, R a b) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: as, h => List.pairwise_cons.mpr
      ⟨fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem _ hb),
        pairwise_of_forall_mem as fun x hx y hy =>
          h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩

/-- `flatMap` over an `r`-sorted index list is `R`-pairwise if each block is internally related and
blocks with `r`-related indices are related across. -/
theorem pairwise_flatMap_of_sorted {ι β : Type} {R : β → β → Prop} {r : ι → ι → Prop}
    (f : ι → List β) (hsame : ∀ i, ∀ a ∈ f i, ∀ b ∈ f i, R a b)
    (hcross : ∀ i j, r i j → ∀ a ∈ f i, ∀ b ∈ f j, R a b) :
    ∀ xs : List ι, xs.Pairwise r → (xs.flatMap f).Pairwise R
  | [], _ => List.Pairwise.nil
  | i :: is, h => by
      obtain ⟨hi, his⟩ := List.pairwise_cons.mp h
      rw [List.flatMap_cons]
      refine List.pairwise_append.mpr ⟨pairwise_of_forall_mem _ (hsame i),
        pairwise_flatMap_of_sorted f hsame hcross is his, fun a ha b hb => ?_⟩
      obtain ⟨j, hj, hbj⟩ := List.mem_flatMap.mp hb
      exact hcross i j (hi j hj) a ha b hbj

/-- Lemma 4.2 (3) for the whole schedule. -/
theorem sprSchedule_pairwise (m : Nat) :
    (sprSchedule m).Pairwise (fun s t => Compat s.clause t.witness) := by
  refine pairwise_flatMap_of_sorted (r := (· < ·)) (sprBlock m) ?_ ?_ _
    (List.pairwise_lt_finRange _)
  · intro p a ha b hb
    obtain ⟨_, _, _, hy₁, rfl⟩ := mem_sprBlock ha
    obtain ⟨_, _, hx₂, hy₂, rfl⟩ := mem_sprBlock hb
    exact sprStep_compat hy₁ hx₂ hy₂ (Fin.le_refl _)
  · intro p₁ p₂ hlt a ha b hb
    obtain ⟨_, _, _, hy₁, rfl⟩ := mem_sprBlock ha
    obtain ⟨_, _, hx₂, hy₂, rfl⟩ := mem_sprBlock hb
    exact sprStep_compat hy₁ hx₂ hy₂ (Fin.le_of_lt hlt)

/-- Lemma 4.2 (1) and (2) for every step of the schedule. -/
theorem sprSchedule_ok (m : Nat) :
    ∀ s ∈ sprSchedule m, s.GammaOK (bitPHPCNF m) ∧ s.LocalOK := by
  intro s hs
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hs
  obtain ⟨x, y, hx, hy, rfl⟩ := mem_sprBlock hp
  exact ⟨sprStep_gammaOK hx, sprStep_localOK hx hy⟩

/-- The `SPR` part of the refutation: all clauses `C_{p,x,y}` added by Lemma 4.2. -/
def sprPart (m : Nat) : List (SPRLine ((2 ^ m + 1) * m)) :=
  lemma42Lines (bitPHPCNF m) (bitPHPCNF m) (sprSchedule m)

/-- The `SPR` part is valid from `bitPHPCNF m` without deletion. -/
theorem sprPart_valid (m : Nat) : sprLinesValid (bitPHPCNF m) (sprPart m) = true :=
  lemma42_valid _ _ (sprSchedule_ok m) (sprSchedule_pairwise m)

/-! ## Section 4: Binary Bit-Tree Resolution (Lemma 4.5 Building Block) -/

/-- Hole `y` with bit `k` flipped. -/
def flipHole (m : Nat) (y : Fin (2 ^ m)) (k : Fin m) : Fin (2 ^ m) :=
  PNP.BitPigeonholeCPLowerBound.bitDecode m (fun i => if i = k then !holeBit y i else holeBit y i)

/-- Bits of `flipHole`. -/
theorem holeBit_flipHole (m : Nat) (y : Fin (2 ^ m)) (k i : Fin m) :
    holeBit (flipHole m y k) i = if i = k then !holeBit y i else holeBit y i :=
  PNP.BitPigeonholeCPLowerBound.bitDecode_testBit m _ i

/-- Partial clause `(q ↛ y)` restricted to bit positions `≥ k`, followed by a side clause `S`. -/
def tailHole (m : Nat) (q : Fin (2 ^ m + 1)) (S : Clause ((2 ^ m + 1) * m)) (k : Nat)
    (y : Fin (2 ^ m)) : Clause ((2 ^ m + 1) * m) :=
  ((List.finRange m).filter (fun i => decide (k ≤ i.val))).map (holeLit m q y) ++ S

/-- Membership in `tailHole`. -/
theorem mem_tailHole {m : Nat} {q : Fin (2 ^ m + 1)} {S : Clause ((2 ^ m + 1) * m)} {k : Nat}
    {y : Fin (2 ^ m)} {l : Lit ((2 ^ m + 1) * m)} :
    l ∈ tailHole m q S k y ↔ (∃ i : Fin m, k ≤ i.val ∧ l = holeLit m q y i) ∨ l ∈ S := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨i, of_decide_eq_true (List.mem_filter.mp hi).2, rfl⟩
    · exact Or.inr h
  · rintro (⟨i, hi, rfl⟩ | h)
    · exact List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩, rfl⟩)
    · exact List.mem_append_right _ h

/-- With no bit positions left, `tailHole` is the side clause. -/
theorem tailHole_top (m : Nat) (q : Fin (2 ^ m + 1)) (S : Clause ((2 ^ m + 1) * m))
    (y : Fin (2 ^ m)) : tailHole m q S m y = S := by
  dsimp only [tailHole]
  rw [List.filter_eq_nil_iff.mpr fun i _ h => absurd (of_decide_eq_true h) (Nat.not_le.mpr i.isLt),
    List.map_nil, List.nil_append]

/-- Level `0` of a bit tree: weaken a source clause `e y ⊆ (q ↛ y) ∨ S` to `tailHole … 0 y`. -/
def treeLevel0 (m : Nat) (q : Fin (2 ^ m + 1)) (S : Clause ((2 ^ m + 1) * m))
    (e : Fin (2 ^ m) → Clause ((2 ^ m + 1) * m)) : List (Clause ((2 ^ m + 1) * m) ×
      RUPCert ((2 ^ m + 1) * m)) :=
  (List.finRange (2 ^ m)).map fun y => (tailHole m q S 0 y, subsumeCert (tailHole m q S 0 y) (e y))

/-- Level `k + 1` of a bit tree: resolve `tailHole … k y` with `tailHole … k (flip y k)` on bit `k`
of pigeon `q`. -/
def treeLevelSucc (m : Nat) (q : Fin (2 ^ m + 1)) (S : Clause ((2 ^ m + 1) * m)) (k : Fin m) :
    List (Clause ((2 ^ m + 1) * m) × RUPCert ((2 ^ m + 1) * m)) :=
  (List.finRange (2 ^ m)).map fun y =>
    (tailHole m q S (k.val + 1) y,
      resolveCert (tailHole m q S (k.val + 1) y) (tailHole m q S k.val y)
        (tailHole m q S k.val (flipHole m y k)) (holeLit m q y k))

/-- Bit-tree levels `0, …, k`. -/
def treeUpTo (m : Nat) (q : Fin (2 ^ m + 1)) (S : Clause ((2 ^ m + 1) * m))
    (e : Fin (2 ^ m) → Clause ((2 ^ m + 1) * m)) :
    Nat → List (Clause ((2 ^ m + 1) * m) × RUPCert ((2 ^ m + 1) * m))
  | 0 => treeLevel0 m q S e
  | k + 1 => treeUpTo m q S e k ++ (if hk : k < m then treeLevelSucc m q S ⟨k, hk⟩ else [])

/-- The complete bit tree deriving `S` from the `2 ^ m` sources `e y ⊆ (q ↛ y) ∨ S`. -/
def bitTree (m : Nat) (q : Fin (2 ^ m + 1)) (S : Clause ((2 ^ m + 1) * m))
    (e : Fin (2 ^ m) → Clause ((2 ^ m + 1) * m)) :
    List (Clause ((2 ^ m + 1) * m) × RUPCert ((2 ^ m + 1) * m)) :=
  treeUpTo m q S e m

/-- Validity of the bit-tree levels up to `k`, together with the availability of every
`tailHole … k y`. -/
theorem treeUpTo_valid {m : Nat} {q : Fin (2 ^ m + 1)} {S : Clause ((2 ^ m + 1) * m)}
    {e : Fin (2 ^ m) → Clause ((2 ^ m + 1) * m)} (F : CNF ((2 ^ m + 1) * m))
    (he : ∀ y, e y ∈ F ∧ ∀ l ∈ e y, l ∈ notAtHole m q y ++ S)
    (hS : ∀ l ∈ S, ∀ i : Fin m, l.var ≠ bpVar m q i) :
    ∀ k, k ≤ m → RupChainOK F (treeUpTo m q S e k) ∧
      ∀ y, tailHole m q S k y ∈ F ++ (treeUpTo m q S e k).map Prod.fst
  | 0, _ => by
      show RupChainOK F (treeLevel0 m q S e) ∧
        ∀ y, tailHole m q S 0 y ∈ F ++ (treeLevel0 m q S e).map Prod.fst
      refine ⟨rupChainOK_map _ _ F fun y _ => subsumeCert_valid (he y).1 fun l hl => ?_,
        fun y => List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩, rfl⟩)⟩
      rcases List.mem_append.mp ((he y).2 l hl) with h | h
      · obtain ⟨i, rfl⟩ := mem_notAtHole.mp h
        exact mem_tailHole.mpr (Or.inl ⟨i, Nat.zero_le _, rfl⟩)
      · exact mem_tailHole.mpr (Or.inr h)
  | k + 1, hk => by
      have hkm : k < m := hk
      obtain ⟨ihc, ihm⟩ := treeUpTo_valid F he hS k (Nat.le_of_lt hkm)
      show RupChainOK F (treeUpTo m q S e k ++
          (if h : k < m then treeLevelSucc m q S ⟨k, h⟩ else [])) ∧
        ∀ y, tailHole m q S (k + 1) y ∈ F ++ (treeUpTo m q S e k ++
          (if h : k < m then treeLevelSucc m q S ⟨k, h⟩ else [])).map Prod.fst
      rw [dite_pos_eq hkm]
      refine ⟨rupChainOK_append _ _ _ ihc (rupChainOK_map _ _ _ fun y _ => ?_), fun y => ?_⟩
      · refine resolveCert_valid (ihm y) (ihm (flipHole m y ⟨k, hkm⟩))
          (mem_tailHole.mpr (Or.inl ⟨⟨k, hkm⟩, Nat.le_refl _, rfl⟩)) ?_ ?_ ?_
        · intro l hl
          rcases mem_tailHole.mp hl with ⟨i, hi, rfl⟩ | hlS
          · by_cases hik : i.val = k
            · left
              rw [Fin.ext (show i.val = (⟨k, hkm⟩ : Fin m).val from hik)]
            · right
              have hi' : k ≤ i.val := hi
              exact mem_tailHole.mpr (Or.inl ⟨i, show k + 1 ≤ i.val by omega, rfl⟩)
          · exact Or.inr (mem_tailHole.mpr (Or.inr hlS))
        · intro l hl
          rcases mem_tailHole.mp hl with ⟨i, hi, rfl⟩ | hlS
          · by_cases hik : i.val = k
            · left
              have hi' : i = ⟨k, hkm⟩ := Fin.ext hik
              subst hi'
              dsimp only [holeLit, Lit.neg]
              rw [holeBit_flipHole, ite_pos_eq rfl]
            · right
              have hi' : k ≤ i.val := hi
              refine mem_tailHole.mpr (Or.inl ⟨i, show k + 1 ≤ i.val by omega, ?_⟩)
              dsimp only [holeLit]
              rw [holeBit_flipHole, ite_neg_eq (fun h => hik (congrArg Fin.val h))]
          · exact Or.inr (mem_tailHole.mpr (Or.inr hlS))
        · intro l hl
          rcases mem_tailHole.mp hl with ⟨i, hi, rfl⟩ | hlS
          · intro h
            have hv : bpVar m q i = bpVar m q ⟨k, hkm⟩ := h
            have h2 : i.val = k := congrArg Fin.val (bpVar_inj hv).2
            have hi' : k + 1 ≤ i.val := hi
            omega
          · exact hS l hlS ⟨k, hkm⟩
      · rw [List.map_append, ← List.append_assoc]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩, rfl⟩)

/-- **Bit-tree resolution:** from sources `e y ∈ F` with `e y ⊆ (q ↛ y) ∨ S` for all holes `y`
(`S` avoiding pigeon `q`), the bit tree is a valid `RUP` chain deriving `S`. -/
theorem bitTree_valid {m : Nat} {q : Fin (2 ^ m + 1)} {S : Clause ((2 ^ m + 1) * m)}
    {e : Fin (2 ^ m) → Clause ((2 ^ m + 1) * m)} (F : CNF ((2 ^ m + 1) * m))
    (he : ∀ y, e y ∈ F ∧ ∀ l ∈ e y, l ∈ notAtHole m q y ++ S)
    (hS : ∀ l ∈ S, ∀ i : Fin m, l.var ≠ bpVar m q i) :
    RupChainOK F (bitTree m q S e) ∧ S ∈ F ++ (bitTree m q S e).map Prod.fst := by
  obtain ⟨h1, h2⟩ := treeUpTo_valid F he hS m (Nat.le_refl m)
  refine ⟨h1, ?_⟩
  have h := h2 ⟨0, Nat.two_pow_pos m⟩
  rw [tailHole_top] at h
  exact h

/-- Every certificate of a bit tree has size at most `2`. -/
theorem treeUpTo_cert_size {m : Nat} {q : Fin (2 ^ m + 1)} {S : Clause ((2 ^ m + 1) * m)}
    {e : Fin (2 ^ m) → Clause ((2 ^ m + 1) * m)} :
    ∀ k, ∀ p ∈ treeUpTo m q S e k, p.2.size ≤ 2
  | 0, p, hp => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
      exact subsumeCert_size_le _ _
  | k + 1, p, hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact treeUpTo_cert_size k p hp
      · by_cases hk : k < m
        · rw [dite_pos_eq hk] at hp
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
          exact resolveCert_size_le _ _ _ _
        · rw [dite_neg_eq hk] at hp
          cases hp

/-- Number of lines of the bit-tree levels up to `k ≤ m`. -/
theorem treeUpTo_length {m : Nat} {q : Fin (2 ^ m + 1)} {S : Clause ((2 ^ m + 1) * m)}
    {e : Fin (2 ^ m) → Clause ((2 ^ m + 1) * m)} :
    ∀ k, k ≤ m → (treeUpTo m q S e k).length = (k + 1) * 2 ^ m
  | 0, _ => by
      show (treeLevel0 m q S e).length = _
      dsimp only [treeLevel0]
      rw [List.length_map, List.length_finRange, Nat.zero_add, Nat.one_mul]
  | k + 1, hk => by
      have hkm : k < m := hk
      show (treeUpTo m q S e k ++ (if h : k < m then treeLevelSucc m q S ⟨k, h⟩ else [])).length = _
      rw [dite_pos_eq hkm, List.length_append, treeUpTo_length k (Nat.le_of_lt hkm)]
      dsimp only [treeLevelSucc]
      rw [List.length_map, List.length_finRange, Nat.succ_mul (k + 1)]

/-! ## Section 5: Lemma 4.5 and the Explicit `SPR⁻` Refutation (Theorem 4.4) -/

/-- The formula after the `SPR` part: `BPHP` together with all clauses `C_{p,x,y}`. -/
def sprBase (m : Nat) : CNF ((2 ^ m + 1) * m) :=
  bitPHPCNF m ++ (sprSchedule m).map SymStep.clause

/-- Sources for deriving `(x ↛ h)`: `(h ↛ y)` for `y < h` (derived earlier), the axiom
`(h ↛ h) ∨ (x ↛ h)`, and `C_{h,x,y} = (h ↛ y) ∨ (x ↛ h)` for `y > h`. -/
def blockSrc (m : Nat) (h : Fin (2 ^ m)) (x : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) :
    Clause ((2 ^ m + 1) * m) :=
  if y < h then notAtHole m h.castSucc y else notAtHole m h.castSucc y ++ notAtHole m x h

/-- Lemma 4.5 block for hole `h`: one bit tree deriving `(x ↛ h)` for every pigeon `x > h`. -/
def holeBlock (m : Nat) (h : Fin (2 ^ m)) :
    List (Clause ((2 ^ m + 1) * m) × RUPCert ((2 ^ m + 1) * m)) :=
  (List.finRange (2 ^ m + 1)).flatMap fun x =>
    if h.castSucc < x then bitTree m h.castSucc (notAtHole m x h) (blockSrc m h x) else []

/-- Validity of the block for hole `h`, given all `(x ↛ y)` for holes `y < h` and pigeons `x > y`. -/
theorem holeBlock_valid {m : Nat} (h₀ : Fin (2 ^ m)) (G : CNF ((2 ^ m + 1) * m))
    (hbase : ∀ D ∈ sprBase m, D ∈ G)
    (ih : ∀ (y : Fin (2 ^ m)) (x : Fin (2 ^ m + 1)), y < h₀ → y.castSucc < x → notAtHole m x y ∈ G) :
    RupChainOK G (holeBlock m h₀) ∧
      ∀ x, h₀.castSucc < x → notAtHole m x h₀ ∈ G ++ (holeBlock m h₀).map Prod.fst := by
  have htree : ∀ x, h₀.castSucc < x →
      RupChainOK G (bitTree m h₀.castSucc (notAtHole m x h₀) (blockSrc m h₀ x)) ∧
        notAtHole m x h₀ ∈ G ++
          (bitTree m h₀.castSucc (notAtHole m x h₀) (blockSrc m h₀ x)).map Prod.fst := by
    intro x hx
    refine bitTree_valid G (fun y => ⟨?_, ?_⟩) ?_
    · dsimp only [blockSrc]
      by_cases hyh : y < h₀
      · rw [ite_pos_eq hyh]
        exact ih y h₀.castSucc hyh (Fin.castSucc_lt_castSucc_iff.mpr hyh)
      · rw [ite_neg_eq hyh]
        refine hbase _ ?_
        rcases Fin.lt_or_eq_of_le (Fin.not_lt.mp hyh) with hlt | heq
        · exact List.mem_append_right _ (sprClause_mem_schedule hx hlt)
        · rw [← heq]
          exact List.mem_append_left _ (mem_bitPHPCNF.mpr ⟨h₀.castSucc, x, h₀, hx, rfl⟩)
    · dsimp only [blockSrc]
      by_cases hyh : y < h₀
      · rw [ite_pos_eq hyh]
        exact fun l hl => List.mem_append_left _ hl
      · rw [ite_neg_eq hyh]
        exact fun l hl => hl
    · intro l hl i hv
      obtain ⟨j, rfl⟩ := mem_notAtHole.mp hl
      have hv' : bpVar m x j = bpVar m h₀.castSucc i := hv
      exact Fin.ne_of_gt hx (bpVar_inj hv').1
  refine ⟨rupChainOK_flatMap _ _ G fun x _ => ?_, fun x hx => ?_⟩
  · by_cases hx : h₀.castSucc < x
    · rw [ite_pos_eq hx]
      exact (htree x hx).1
    · rw [ite_neg_eq hx]
      trivial
  · rcases List.mem_append.mp (htree x hx).2 with hm | hm
    · exact List.mem_append_left _ hm
    · refine List.mem_append_right _ ?_
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      refine List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨x, List.mem_finRange x, ?_⟩, hpe⟩
      rw [ite_pos_eq hx]
      exact hp

/-- Lemma 4.5 blocks for holes `0, …, j - 1`. -/
def stage (m : Nat) : Nat → List (Clause ((2 ^ m + 1) * m) × RUPCert ((2 ^ m + 1) * m))
  | 0 => []
  | j + 1 => stage m j ++ (if hj : j < 2 ^ m then holeBlock m ⟨j, hj⟩ else [])

/-- Validity of the first `j` blocks, deriving `(x ↛ h)` for all holes `h < j` and pigeons
`x > h`. -/
theorem stage_valid (m : Nat) :
    ∀ j, j ≤ 2 ^ m → RupChainOK (sprBase m) (stage m j) ∧
      ∀ (h : Fin (2 ^ m)) (x : Fin (2 ^ m + 1)), h.val < j → h.castSucc < x →
        notAtHole m x h ∈ sprBase m ++ (stage m j).map Prod.fst
  | 0, _ => ⟨trivial, fun _ _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
  | j + 1, hj => by
      have hjm : j < 2 ^ m := hj
      obtain ⟨ihc, ihm⟩ := stage_valid m j (Nat.le_of_lt hjm)
      obtain ⟨hbc, hbm⟩ := holeBlock_valid (m := m) ⟨j, hjm⟩ (sprBase m ++ (stage m j).map Prod.fst)
        (fun D hD => List.mem_append_left _ hD) (fun y x hy hx => ihm y x hy hx)
      show RupChainOK (sprBase m) (stage m j ++
          (if h : j < 2 ^ m then holeBlock m ⟨j, h⟩ else [])) ∧
        ∀ (h : Fin (2 ^ m)) (x : Fin (2 ^ m + 1)), h.val < j + 1 → h.castSucc < x →
          notAtHole m x h ∈ sprBase m ++ (stage m j ++
            (if h : j < 2 ^ m then holeBlock m ⟨j, h⟩ else [])).map Prod.fst
      rw [dite_pos_eq hjm]
      refine ⟨rupChainOK_append _ _ _ ihc hbc, fun h x hh hx => ?_⟩
      rw [List.map_append, ← List.append_assoc]
      by_cases hhj : h.val < j
      · exact List.mem_append_left _ (ihm h x hhj hx)
      · have hh0 : h = ⟨j, hjm⟩ := Fin.ext (by dsimp only; omega)
        rw [hh0] at hx ⊢
        exact hbm x hx

/-- Final bit tree on the last pigeon `2 ^ m` with empty side clause, deriving `⊥`. -/
def finalTree (m : Nat) : List (Clause ((2 ^ m + 1) * m) × RUPCert ((2 ^ m + 1) * m)) :=
  bitTree m (Fin.last (2 ^ m)) [] (fun y => notAtHole m (Fin.last (2 ^ m)) y)

/-- The `RUP` part (Lemma 4.5): all blocks, the final tree, and an explicit empty-clause line. -/
def rupPart (m : Nat) : List (Clause ((2 ^ m + 1) * m) × RUPCert ((2 ^ m + 1) * m)) :=
  stage m (2 ^ m) ++ finalTree m ++ [([], subsumeCert [] [])]

/-- **Buss–Thapen Lemma 4.5:** `BPHP ∪ {C_{p,x,y}}` has the explicit resolution refutation
`rupPart m`, as a valid `RUP` chain. -/
theorem rupPart_valid (m : Nat) : RupChainOK (sprBase m) (rupPart m) := by
  obtain ⟨hsc, hsm⟩ := stage_valid m (2 ^ m) (Nat.le_refl _)
  obtain ⟨hfc, hfm⟩ := bitTree_valid (q := Fin.last (2 ^ m)) (S := [])
    (e := fun y => notAtHole m (Fin.last (2 ^ m)) y) (sprBase m ++ (stage m (2 ^ m)).map Prod.fst)
    (fun y => ⟨hsm y _ y.isLt (Fin.castSucc_lt_last y), fun l hl => by rw [List.append_nil]; exact hl⟩)
    (fun l hl => by cases hl)
  refine rupChainOK_append _ _ _ (rupChainOK_append _ _ _ hsc hfc) ⟨?_, trivial⟩
  refine subsumeCert_valid ?_ (fun l hl => by cases hl)
  rw [List.map_append, ← List.append_assoc]
  exact hfm

/-- Lines of the explicit `SPR⁻` refutation of `bitPHPCNF m`. -/
def bitPHPSPRLines (m : Nat) : List (SPRLine ((2 ^ m + 1) * m)) :=
  sprPart m ++ rupLines (rupPart m)

/-- Validity of the explicit `SPR⁻` refutation lines. -/
theorem bitPHPSPRLines_valid (m : Nat) : sprLinesValid (bitPHPCNF m) (bitPHPSPRLines m) = true := by
  dsimp only [bitPHPSPRLines]
  rw [sprLinesValid_append, sprPart_valid, Bool.true_and]
  dsimp only [sprPart]
  rw [lemma42Lines_clauses]
  exact sprLinesValid_rupLines _ _ (rupPart_valid m)

/-- The refutation lines end with the empty clause. -/
theorem bitPHPSPRLines_eq (m : Nat) :
    bitPHPSPRLines m = (sprPart m ++ rupLines (stage m (2 ^ m) ++ finalTree m)) ++
      [SPRLine.rup [] (subsumeCert [] [])] := by
  dsimp only [bitPHPSPRLines, rupPart, rupLines]
  rw [List.map_append, List.append_assoc]
  rfl

/-- **Buss–Thapen Theorem 4.4 (explicit):** an `SPR⁻` refutation of `bitPHPCNF m` (all `SPR`
steps first by Lemma 4.2, then the Lemma 4.5 resolution refutation as `RUP` lines). -/
def bitPHPSPRProof (m : Nat) : SPRProof (bitPHPCNF m) where
  lines := bitPHPSPRLines m
  valid := bitPHPSPRLines_valid m
  nonempty := by
    rw [bitPHPSPRLines_eq]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  last_nil := by
    simp only [bitPHPSPRLines_eq, List.getLast_concat, SPRLine.clause]

/-- Size of the `SPR` part: at most `#steps * (2 * (|BPHP| + #steps) + 1)`. -/
theorem sprPart_size_le (m : Nat) :
    ((sprPart m).map SPRLine.size).sum ≤
      (sprSchedule m).length * (2 * ((bitPHPCNF m).length + (sprSchedule m).length) + 1) := by
  have h := sum_map_le_length_mul SPRLine.size _ (sprPart m)
    (lemma42Lines_size_le (bitPHPCNF m) (bitPHPCNF m) (sprSchedule m))
  dsimp only [sprPart] at h ⊢
  rw [lemma42Lines_length] at h
  exact h

/-- Number of `SPR` steps: at most `2 ^ m * (2 ^ m + 1) * 2 ^ m`. -/
theorem sprSchedule_length_le (m : Nat) :
    (sprSchedule m).length ≤ 2 ^ m * ((2 ^ m + 1) * (2 ^ m * 1)) := by
  have h := length_flatMap_le_mul (sprBlock m) ((2 ^ m + 1) * (2 ^ m * 1))
    (List.finRange (2 ^ m)) (fun p _ => by
      have h2 := length_flatMap_le_mul _ (2 ^ m * 1) (List.finRange (2 ^ m + 1)) (fun x _ => by
        have h3 := length_flatMap_le_mul
          (fun y : Fin (2 ^ m) => if p.castSucc < x ∧ p < y then [sprStep m p x y] else []) 1
          (List.finRange (2 ^ m)) (fun y _ => by
            by_cases hc : p.castSucc < x ∧ p < y
            · rw [ite_pos_eq hc]
              exact Nat.le_refl _
            · rw [ite_neg_eq hc]
              exact Nat.zero_le _)
        rw [List.length_finRange] at h3
        exact h3)
      rw [List.length_finRange] at h2
      exact h2)
  rw [List.length_finRange] at h
  exact h

/-- Every certificate of the `RUP` part has size at most `2`. -/
theorem rupPart_cert_size (m : Nat) : ∀ p ∈ rupPart m, p.2.size ≤ 2 := by
  have hstage : ∀ j, ∀ p ∈ stage m j, p.2.size ≤ 2 := by
    intro j
    induction j with
    | zero => intro p hp; cases hp
    | succ j ih =>
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ih p hp
        · by_cases hj : j < 2 ^ m
          · rw [dite_pos_eq hj] at hp
            obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hp
            by_cases hc : (⟨j, hj⟩ : Fin (2 ^ m)).castSucc < x
            · rw [ite_pos_eq hc] at hx
              exact treeUpTo_cert_size _ p hx
            · rw [ite_neg_eq hc] at hx
              cases hx
          · rw [dite_neg_eq hj] at hp
            cases hp
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact hstage _ p hp
    · exact treeUpTo_cert_size _ p hp
  · obtain rfl := List.mem_singleton.mp hp
    exact subsumeCert_size_le (n := (2 ^ m + 1) * m) [] []

/-- Number of lines of the `RUP` part. -/
theorem rupPart_length_le (m : Nat) :
    (rupPart m).length ≤ 2 ^ m * ((2 ^ m + 1) * ((m + 1) * 2 ^ m)) + (m + 1) * 2 ^ m + 1 := by
  have hblock : ∀ h : Fin (2 ^ m), (holeBlock m h).length ≤ (2 ^ m + 1) * ((m + 1) * 2 ^ m) := by
    intro h
    have := length_flatMap_le_mul (fun x : Fin (2 ^ m + 1) => if h.castSucc < x then
        bitTree m h.castSucc (notAtHole m x h) (blockSrc m h x) else [])
      ((m + 1) * 2 ^ m) (List.finRange (2 ^ m + 1)) (fun x _ => by
      by_cases hx : h.castSucc < x
      · rw [ite_pos_eq hx]
        exact Nat.le_of_eq (treeUpTo_length m (Nat.le_refl m))
      · rw [ite_neg_eq hx]
        exact Nat.zero_le _)
    rw [List.length_finRange] at this
    exact this
  have hstage : ∀ j, j ≤ 2 ^ m → (stage m j).length ≤ j * ((2 ^ m + 1) * ((m + 1) * 2 ^ m)) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
        intro hj
        have hjm : j < 2 ^ m := hj
        show (stage m j ++ (if h : j < 2 ^ m then holeBlock m ⟨j, h⟩ else [])).length ≤ _
        rw [dite_pos_eq hjm, List.length_append]
        have e : (j + 1) * ((2 ^ m + 1) * ((m + 1) * 2 ^ m)) =
            j * ((2 ^ m + 1) * ((m + 1) * 2 ^ m)) + (2 ^ m + 1) * ((m + 1) * 2 ^ m) :=
          Nat.succ_mul j _
        have h1 := ih (Nat.le_of_lt hjm)
        have h2 := hblock ⟨j, hjm⟩
        omega
  dsimp only [rupPart, finalTree, bitTree]
  rw [List.length_append, List.length_append, List.length_singleton,
    treeUpTo_length m (Nat.le_refl m)]
  exact Nat.add_le_add_right (Nat.add_le_add_right (hstage _ (Nat.le_refl _)) _) _

/-- Arithmetic closing the size bound. -/
theorem bitPHP_size_arith (N A B C : Nat) (hN : 2 ≤ N) (hA : A ≤ N * N * N) (hB : B ≤ N * N * N)
    (hC : C ≤ N * N * N * N + N * N + 1) :
    A * (2 * (B + A) + 1) + 2 * C ≤ 8 * N ^ 6 := by
  have h6 : N ^ 6 = (N * N * N) * (N * N * N) := by ring
  rw [h6]
  have hA' : A * (2 * (B + A) + 1) ≤ (N * N * N) * (2 * (N * N * N + N * N * N) + 1) :=
    Nat.mul_le_mul hA (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add hB hA)) 1)
  have hN2 : 4 ≤ N * N := by nlinarith
  have hN3 : 8 ≤ N * N * N := by nlinarith
  have hN4 : N * N * N * N ≤ (N * N * N) * (N * N * N) / 2 := by
    have : 2 * (N * N * N * N) ≤ (N * N * N) * (N * N * N) := by nlinarith
    omega
  nlinarith

/-- Counting bounds in terms of `N = 2 ^ m + 1`, from `n = 2 ^ m ≤ N` and `k = m + 1 ≤ N`. -/
theorem bitPHP_counts_le {n N k A B C : Nat} (hn : n ≤ N) (hk : k ≤ N) (hA : A ≤ n * (N * (n * 1)))
    (hB : B ≤ N * N * n) (hC : C ≤ n * (N * (k * n)) + k * n + 1) :
    A ≤ N * N * N ∧ B ≤ N * N * N ∧ C ≤ N * N * N * N + N * N + 1 := by
  refine ⟨Nat.le_trans hA ?_, Nat.le_trans hB (Nat.mul_le_mul_left _ hn), Nat.le_trans hC ?_⟩
  · rw [Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm n N]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left N hn) hn
  · have h1 : n * (N * (k * n)) ≤ N * (N * (N * N)) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul_left N (Nat.mul_le_mul hk hn))
    have h2 : k * n ≤ N * N := Nat.mul_le_mul hk hn
    have h3 : N * (N * (N * N)) = N * N * N * N := by ring
    omega

/-- **Buss–Thapen Theorem 4.4:** the bit pigeonhole principle `bitPHPCNF m` has an `SPR⁻`
refutation (deletion-free, without new variables) of size at most `8 * (2 ^ m + 1) ^ 6`. -/
theorem bitPHPCNF_poly_sprNoDel (m : Nat) :
    ∃ π : SPRProof (bitPHPCNF m), π.size ≤ 8 * (2 ^ m + 1) ^ 6 := by
  refine ⟨bitPHPSPRProof m, ?_⟩
  rw [sprProof_size_eq]
  show ((bitPHPSPRLines m).map SPRLine.size).sum ≤ _
  dsimp only [bitPHPSPRLines]
  rw [List.map_append, List.sum_append, rupLines_size]
  have hspr := sprPart_size_le m
  have hrup := sum_map_le_length_mul (fun p : Clause _ × RUPCert _ => p.2.size) 2 (rupPart m)
    (rupPart_cert_size m)
  have hlen := rupPart_length_le m
  have hsched := sprSchedule_length_le m
  have hΓ := bitPHPCNF_length m
  have hn : 2 ^ m ≤ 2 ^ m + 1 := Nat.le_succ _
  have hm : m + 1 ≤ 2 ^ m + 1 := Nat.succ_le_succ (Nat.le_of_lt Nat.lt_two_pow_self)
  have hN : 2 ≤ 2 ^ m + 1 := Nat.succ_le_succ (Nat.two_pow_pos m)
  obtain ⟨hA, hB, hC⟩ := bitPHP_counts_le hn hm hsched hΓ hlen
  have hrup' : ((rupPart m).map fun p => p.2.size).sum ≤ 2 * (rupPart m).length :=
    Nat.le_trans hrup (Nat.le_of_eq (Nat.mul_comm _ _))
  exact Nat.le_trans (Nat.add_le_add hspr hrup') (bitPHP_size_arith (2 ^ m + 1) _ _ _ hN hA hB hC)

/-- The same refutation as a deletion-free `SR⁻` proof (via `SPR⁻ ≤ PR⁻ ≤ SR⁻`), with the same size
bound. -/
theorem bitPHPCNF_poly_srNoDel (m : Nat) :
    ∃ π : SRNoNewVarsProof (bitPHPCNF m), π.size ≤ 8 * (2 ^ m + 1) ^ 6 := by
  obtain ⟨π, hπ⟩ := bitPHPCNF_poly_sprNoDel m
  refine ⟨prProof_to_srProof (sprProof_to_prProof π), ?_⟩
  rw [prProof_to_srProof_size, sprProof_to_prProof_size]
  exact hπ

/-! ## Section 6: Genuine Substitution Redundancy from Variable-to-Literal Symmetries -/

/-- Image of a literal under a variable-to-literal map `f` (`f(v)` for `v`, `¬f(v)` for `¬v`). -/
def imgLit {n : Nat} (f : Fin n → Lit n) (l : Lit n) : Lit n :=
  if l.sign then f l.var else (f l.var).neg

/-- The substitution `α ∘ f` (Buss–Thapen §4, `τ = α ∘ π`): variable `v` goes to the value of the
literal `f(v)` under `α` when its variable is assigned, and to the literal `f(v)` otherwise. -/
def assignAfter {n : Nat} (α : PartialAssign n) (f : Fin n → Lit n) : LitSubst n :=
  fun v => match α (f v).var with
    | some b => .const (b == (f v).sign)
    | none => .ofLit (f v)

/-- Literal-level description of `α ∘ f`. -/
theorem substLit_assignAfter {n : Nat} (α : PartialAssign n) (f : Fin n → Lit n) (l : Lit n) :
    substLit (assignAfter α f) l = match α (imgLit f l).var with
      | some b => .const (b == (imgLit f l).sign)
      | none => .ofLit (imgLit f l) := by
  rcases l with ⟨v, (_ | _)⟩
  · dsimp only [substLit, imgLit, assignAfter]
    rw [ite_neg_eq (by decide), ite_neg_eq (by decide)]
    dsimp only [Lit.neg]
    cases α (f v).var with
    | none => rfl
    | some b =>
        dsimp only [SubstVal.neg]
        cases b <;> cases (f v).sign <;> rfl
  · dsimp only [substLit, imgLit, assignAfter]
    rw [ite_pos_eq rfl, ite_pos_eq rfl]

/-- Subsumption certificates for an `SR` step: for each `D ∈ F` not satisfied by `σ`, the reduced
clause `D|_σ` with a `subsumeCert` from the chosen clause `g D`. -/
def symCertsSubst {n : Nat} (F : CNF n) (C : Clause n) (σ : LitSubst n)
    (g : Clause n → Clause n) : List (Clause n × RUPCert n) :=
  F.filterMap fun D => (reduceClauseSubst σ D).map fun D' => (D', subsumeCert (C ++ D') (g D))

/-- If `C ⊇ ¬α` and `D|_{α ∘ f} = D'`, then the image `f(D)` lies inside `C ∪ D'`. -/
theorem imgLit_mem_of_reduceClauseSubst {n : Nat} {α : PartialAssign n} {f : Fin n → Lit n}
    {C D D' : Clause n} (hC : ∀ l : Lit n, α l.var = some (!l.sign) → l ∈ C)
    (hred : reduceClauseSubst (assignAfter α f) D = some D') :
    ∀ l ∈ D, imgLit f l ∈ C ++ D' := by
  dsimp only [reduceClauseSubst] at hred
  by_cases hany : D.any (mapsToTrue (assignAfter α f)) = true
  · rw [ite_pos_eq hany] at hred
    cases hred
  · rw [ite_neg_eq hany] at hred
    injection hred with hred
    subst hred
    intro l hl
    have hnt : mapsToTrue (assignAfter α f) l = false := by
      cases h : mapsToTrue (assignAfter α f) l
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨l, hl, h⟩) hany
    cases hα : α (imgLit f l).var with
    | some b =>
        refine List.mem_append_left _ (hC _ ?_)
        rw [hα]
        dsimp only [mapsToTrue] at hnt
        rw [substLit_assignAfter, hα] at hnt
        dsimp only at hnt
        have hne := beq_eq_false_iff_ne.mp hnt
        have hb : (b == (imgLit f l).sign) ≠ true := fun h => hne (by rw [h])
        revert hb
        generalize (imgLit f l).sign = s
        cases b <;> cases s <;> intro hb <;> first | rfl | exact absurd rfl hb
    | none =>
        refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨l, hl, ?_⟩)
        dsimp only [litImage]
        rw [substLit_assignAfter, hα]

/-- **Symmetry-based `SR` step (Buss–Thapen §4, observation after Definition 4.1):** if the
variable-to-literal map `f` sends every clause of `F` to a clause of `F` (a symmetry of `F`),
`C ⊇ ¬α`, and `α ∘ f ⊨ C`, then `C` can be added to `F` by an `SR` step with the substitution
`α ∘ f`, certified by subsumption from the image clauses. -/
def srStepOfSymmetry {n : Nat} (F : CNF n) (C : Clause n) (α : PartialAssign n)
    (f : Fin n → Lit n) (hsym : ∀ D ∈ F, D.map (imgLit f) ∈ F)
    (hC : ∀ l : Lit n, α l.var = some (!l.sign) → l ∈ C)
    (hsat : substSatClause (assignAfter α f) C = true) : SRStep F C (assignAfter α f) where
  sat_clause := hsat
  certs := symCertsSubst F C (assignAfter α f) (fun D => D.map (imgLit f))
  valid_certs := by
    refine List.all_eq_true.mpr fun D' hD' => ?_
    have hD'' : D' ∈ F.filterMap (reduceClauseSubst (assignAfter α f)) := hD'
    obtain ⟨D, hD, hred⟩ := List.mem_filterMap.mp hD''
    refine List.any_eq_true.mpr ⟨(D', subsumeCert (C ++ D') (D.map (imgLit f))),
      List.mem_filterMap.mpr ⟨D, hD, by rw [hred]; rfl⟩,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, subsumeCert_valid (hsym D hD) fun l hl => ?_⟩⟩
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    exact imgLit_mem_of_reduceClauseSubst hC hred l0 hl0

/-- The same step as a valid `SRLine`. -/
theorem srLine_of_symmetry_valid {n : Nat} (F : CNF n) (C : Clause n) (α : PartialAssign n)
    (f : Fin n → Lit n) (hsym : ∀ D ∈ F, D.map (imgLit f) ∈ F)
    (hC : ∀ l : Lit n, α l.var = some (!l.sign) → l ∈ C)
    (hsat : substSatClause (assignAfter α f) C = true) :
    (SRLine.sr C (assignAfter α f)
      (symCertsSubst F C (assignAfter α f) (fun D => D.map (imgLit f)))).isValid F = true :=
  Bool.and_eq_true_iff.mpr ⟨hsat, (srStepOfSymmetry F C α f hsym hC hsat).valid_certs⟩

/-- Bit-flip map on `bitPHPCNF m`: bit `k` of every pigeon goes to its negation, all other
variables are fixed. -/
def bitFlipMap (m : Nat) (k : Fin m) (v : Fin ((2 ^ m + 1) * m)) : Lit ((2 ^ m + 1) * m) :=
  ⟨v, decide (bpBit m v ≠ k)⟩

/-- The bit flip maps hole literals of `y` to hole literals of `y` with bit `k` flipped. -/
theorem imgLit_bitFlip_holeLit (m : Nat) (k : Fin m) (x : Fin (2 ^ m + 1)) (z : Fin (2 ^ m))
    (i : Fin m) : imgLit (bitFlipMap m k) (holeLit m x z i) = holeLit m x (flipHole m z k) i := by
  dsimp only [imgLit, bitFlipMap, holeLit, Lit.neg]
  rw [bpBit_bpVar, holeBit_flipHole]
  by_cases hik : i = k
  · rw [ite_pos_eq hik, decide_eq_false (fun h => h hik)]
    cases holeBit z i <;> rfl
  · rw [ite_neg_eq hik, decide_eq_true hik]
    cases holeBit z i <;> rfl

/-- The bit flip maps `(x ↛ z)` to `(x ↛ flip(z, k))`. -/
theorem map_bitFlip_notAtHole (m : Nat) (k : Fin m) (x : Fin (2 ^ m + 1)) (z : Fin (2 ^ m)) :
    (notAtHole m x z).map (imgLit (bitFlipMap m k)) = notAtHole m x (flipHole m z k) := by
  dsimp only [notAtHole]
  rw [List.map_map]
  congr 1
  funext i
  exact imgLit_bitFlip_holeLit m k x z i

/-- The bit flip is a symmetry of `bitPHPCNF m` (each axiom goes literally to an axiom). -/
theorem bitFlip_symmetry (m : Nat) (k : Fin m) :
    ∀ D ∈ bitPHPCNF m, D.map (imgLit (bitFlipMap m k)) ∈ bitPHPCNF m := by
  intro D hD
  obtain ⟨x, x', z, hlt, rfl⟩ := mem_bitPHPCNF.mp hD
  dsimp only [bitPHPClause]
  rw [List.map_append, map_bitFlip_notAtHole, map_bitFlip_notAtHole]
  exact mem_bitPHPCNF.mpr ⟨x, x', _, hlt, rfl⟩

/-- Pigeon `0`. -/
def pigeon0 (m : Nat) : Fin (2 ^ m + 1) := ⟨0, Nat.succ_pos _⟩

/-- Pigeon `1`. -/
def pigeon1 (m : Nat) : Fin (2 ^ m + 1) := ⟨1, Nat.succ_lt_succ (Nat.two_pow_pos m)⟩

/-- Partial assignment placing pigeon `a` in hole `ya`. -/
def placeOne (m : Nat) (a : Fin (2 ^ m + 1)) (ya : Fin (2 ^ m)) : PartialAssign ((2 ^ m + 1) * m) :=
  fun v => if bpPigeon m v = a then some (holeBit ya (bpBit m v)) else none

/-- `(a ↛ y)` contains every literal falsified by `placeOne m a y`. -/
theorem placeOne_falsified_mem (m : Nat) (a : Fin (2 ^ m + 1)) (y : Fin (2 ^ m))
    (l : Lit ((2 ^ m + 1) * m)) (h : placeOne m a y l.var = some (!l.sign)) :
    l ∈ notAtHole m a y := by
  rcases l with ⟨v, s⟩
  dsimp only at h
  rw [← bpVar_bpPigeon_bpBit m v] at h ⊢
  generalize bpPigeon m v = q at h ⊢
  generalize bpBit m v = i at h ⊢
  dsimp only [placeOne] at h
  rw [bpPigeon_bpVar, bpBit_bpVar] at h
  by_cases hq : q = a
  · rw [ite_pos_eq hq] at h
    have hb := Option.some.inj h
    rw [hq]
    refine mem_notAtHole.mpr ⟨i, ?_⟩
    dsimp only [holeLit]
    rw [hb, Bool.not_not]
  · rw [ite_neg_eq hq] at h
    cases h

/-- The `SR` witness `α ∘ f` for adding `(0 ↛ y)`: `α = (0 → y)` composed with the bit-`k` flip. -/
def bitFlipSubst (m : Nat) (y : Fin (2 ^ m)) (k : Fin m) : LitSubst ((2 ^ m + 1) * m) :=
  assignAfter (placeOne m (pigeon0 m) y) (bitFlipMap m k)

/-- `α ∘ f ⊨ (0 ↛ y)` when bit `k` of `y` is `1`: the substitution sends pigeon `0` to the hole
`flip(y, k) ≠ y`. -/
theorem bitFlipSubst_sat (m : Nat) (y : Fin (2 ^ m)) (k : Fin m) (hk : holeBit y k = true) :
    substSatClause (bitFlipSubst m y k) (notAtHole m (pigeon0 m) y) = true := by
  dsimp only [substSatClause]
  have hany : (notAtHole m (pigeon0 m) y).any (mapsToTrue (bitFlipSubst m y k)) = true := by
    refine List.any_eq_true.mpr ⟨holeLit m (pigeon0 m) y k, mem_notAtHole.mpr ⟨k, rfl⟩, ?_⟩
    dsimp only [mapsToTrue, bitFlipSubst]
    rw [substLit_assignAfter, imgLit_bitFlip_holeLit]
    have h1 : placeOne m (pigeon0 m) y (holeLit m (pigeon0 m) (flipHole m y k) k).var =
        some true := by
      dsimp only [holeLit, placeOne]
      rw [bpPigeon_bpVar, ite_pos_eq rfl, bpBit_bpVar, hk]
    rw [h1]
    dsimp only [holeLit]
    rw [holeBit_flipHole, ite_pos_eq rfl, hk]
    all_goals rfl
  rw [hany, Bool.true_or]

/-- **The bit-flip witness is not a partial assignment:** it maps bit `k` of pigeon `1` to the
negated literal of the same variable, which no `PartialAssign.toSubst ω` does. -/
theorem bitFlipSubst_not_partialAssign (m : Nat) (y : Fin (2 ^ m)) (k : Fin m) :
    ∀ ω : PartialAssign ((2 ^ m + 1) * m), bitFlipSubst m y k ≠ PartialAssign.toSubst ω := by
  intro ω h
  have h1 := congrFun h (bpVar m (pigeon1 m) k)
  have hp : placeOne m (pigeon0 m) y (bpVar m (pigeon1 m) k) = none := by
    dsimp only [placeOne]
    rw [bpPigeon_bpVar, ite_neg_eq (fun h => Nat.one_ne_zero (congrArg Fin.val h))]
  dsimp only [bitFlipSubst, assignAfter, bitFlipMap, PartialAssign.toSubst] at h1
  rw [hp, bpBit_bpVar, decide_eq_false (fun h => h rfl)] at h1
  dsimp only at h1
  cases hω : ω (bpVar m (pigeon1 m) k) with
  | none =>
      rw [hω] at h1
      cases h1
  | some b =>
      rw [hω] at h1
      cases h1

/-- A nonzero hole has a bit equal to `1`. -/
theorem exists_holeBit_true {m : Nat} (y : Fin (2 ^ m)) (hy : y.val ≠ 0) :
    ∃ k : Fin m, holeBit y k = true := by
  by_contra hc
  apply hy
  have h0 : y = ⟨0, Nat.two_pow_pos m⟩ := hole_ext fun i => by
    cases hb : holeBit y i
    · exact (Nat.zero_testBit i.val).symm
    · exact absurd ⟨i, hb⟩ hc
  rw [h0]

/-- **Genuine-substitution `SR` step on `BPHP`:** for every nonzero hole `y`, the clause `(0 ↛ y)`
can be added to `bitPHPCNF m` by an `SR` step (with explicit certificates from the bit-flip
symmetry) whose substitution is not a partial assignment. This illustrates Buss–Thapen
Example 1.14 / §4; the single step is not part of the `SPR⁻` refutation above. -/
theorem bitPHP_genuine_srStep (m : Nat) (y : Fin (2 ^ m)) (hy : y.val ≠ 0) :
    ∃ σ : LitSubst ((2 ^ m + 1) * m), (∀ ω : PartialAssign ((2 ^ m + 1) * m),
      σ ≠ PartialAssign.toSubst ω) ∧ Nonempty (SRStep (bitPHPCNF m) (notAtHole m (pigeon0 m) y) σ) := by
  obtain ⟨k, hk⟩ := exists_holeBit_true y hy
  exact ⟨bitFlipSubst m y k, bitFlipSubst_not_partialAssign m y k,
    ⟨srStepOfSymmetry _ _ _ _ (bitFlip_symmetry m k) (placeOne_falsified_mem m (pigeon0 m) y)
      (bitFlipSubst_sat m y k hk)⟩⟩

end PNP.BussThapen
