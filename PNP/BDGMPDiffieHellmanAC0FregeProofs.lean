/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BDGMPRedundantArithmeticAC0Core
import PNP.BonetPitassiRazFregeBarrier

/-!
# BDGMP (`2004`) Constant-Depth `AC⁰`-Frege Compression & Diffie–Hellman / Blum-Integer Refutations

This module formalizes the constant-depth propositional proof compression and Diffie–Hellman /
Blum-integer contradiction refutations of Bonet, Domingo, Gavaldà, Maciel, & Pitassi
(*Comput. Complex.* **13(1–2)**:47–68, 2004, `doi:10.1007/s00037-004-0183-5`):

1. **Height-Stratified Block-Wise `BForm → AC⁰` Depth-Compression Compiler (`Section 1`):**
   - Compiles any binary propositional formula `φ : BForm` of depth `≤ r * h` into an XOR-free
     `AC02Formula n` (`compressBForm n h r φ`) of constant alternation depth `≤ 2 * r` and size
     `≤ (4 * (2 ^ h + 1) * 2 ^ (2 ^ h)) ^ r`, preserving Boolean semantics on `extendAssign`.
   - Proves all propositional connective rules (`neg`, `and`, `or`, `imp`, `top`, `bot`) inside
     `AC0FregeBuilder` at depth `≤ 2 * t` via single calls to `ac0DeriveBasisTaut`, derives all
     `13` Hilbert `FregeAxiom` schemas and Modus Ponens, bridges `cnf` to `cnfToBalBForm cnf`,
     and establishes `ac0Frege_of_dagFrege_depth_bounded`: every `DAGFregeProof` refuting
     `cnfToBalBForm cnf` at formula depth `≤ t * h` compiles to an explicit
     `AC0FregeRefutation cnf (2 * t)` of size
     `≤ (π.dagSize + 2) ^ 3 * 2 ^ ((t + 4) * (4 * 2 ^ h + 12))`.
2. **BDGMP Constant-Depth Subexponential `AC⁰_{d₀}`-Frege Refutations of `dhSplitCNF` (`Section 2`):**
   - Applies `ac0Frege_of_dagFrege_depth_bounded` to
     `BonetPitassiRazFregeBarrier.nc1_frege_proves_dh_split_poly_size` to construct explicit
     constant-depth `AC⁰_{d₀(q)}`-Frege refutations of `(dhSplitCNF k m g idx).toCNF` of
     subexponential size `≤ 2 ^ (A_q * (r + 1))` with `r ^ q ≤ k + 2` (i.e., `2 ^ (O(k ^ (1/q)))`)
     for every positive integer `q ≥ 1` (`bdgmp_ac0Frege_refutes_dhSplitCNF`).
3. **Polynomial-Size `AC⁰_2`-Frege Witnessed-Trace Split & Blum-Integer Factoring Witness
   (`Section 3`):**
   - Exhibits `bdgmpCarrySaveAddSplit` (`AC⁰`-verifiable ripple-carry addition split contradiction
     refuted in polynomial size at depth `2` via `ac0Frege_addTrace_unique`) and formalizes the
     Blum-integer (`p ≡ q ≡ 3 (mod 4)`) non-trivial square-root factoring lemma
     (`blum_distinct_sqrt_factors_N`) underlying the factoring formulation of BDGMP (`2004`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BDGMPDiffieHellmanAC0FregeProofs

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.AC02FregeWRPBarrier
  (AC02Formula litToAC02 litToAC02_eval clauseToAC02 clauseToAC02_eval)
open PNP.ParisWilkieAC0FregeIndependence
  (AC0Sequent AC0FregeStep ac0FregeRun ac0FregeStepsValid ac0FregeRun_length
    ac0FregeRun_append ac0FregeStepsValid_append AC0FregeDerivation AC0FregeRefutation
    ac0PKFregeSystem AC0FregeBuilder ac0FregeGet ac0FregeRun_mono_get)
open PNP.FregeTreeAndDepth
  (BForm FregeAxiom DAGStep DAGStepsValid DAGFregeProof BalTree BalForest
    forestForm forestLeaves balAnd balAndForest balAndForest_invariants)
open PNP.FregeTreeAndLogDepth
  (litToBForm balOr clauseToBalBForm cnfToBalBForm logDepthFregeCNFSystem)
open PNP.BonetPitassiRazFregeBarrier
  (dhSplitCNF dh_split_unsat nc1_frege_proves_dh_split_poly_size)
open PNP.BDGMPRedundantArithmeticAC0Core

/-! ## Section 1: Height-Stratified `BForm → AC⁰` Depth-Compression Compiler -/

section DepthCompression

/-- Extend a finite Boolean assignment `α : Assignment n` to `Nat → Bool` by padding with `false`. -/
def extendAssign {n : Nat} (α : Assignment n) : Nat → Bool :=
  fun i => if h : i < n then α ⟨i, h⟩ else false

/-- Deduplicate a list of `BForm`s, keeping the first occurrence of each distinct formula. -/
def dedupBForm : List BForm → List BForm
  | [] => []
  | x :: xs => x :: (dedupBForm xs).filter (fun y => decide (y ≠ x))

/-- Membership in `dedupBForm l` coincides with membership in `l`. -/
theorem mem_dedupBForm {x : BForm} : ∀ {l : List BForm}, x ∈ dedupBForm l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: ys => by
      dsimp only [dedupBForm]
      simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq]
      rw [mem_dedupBForm]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]

/-- `dedupBForm l` has no duplicate elements. -/
theorem nodup_dedupBForm : ∀ l : List BForm, (dedupBForm l).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
      dsimp only [dedupBForm]
      refine List.nodup_cons.mpr ⟨?_, (nodup_dedupBForm ys).filter _⟩
      intro hmem
      have := (List.mem_filter.mp hmem).2
      simp at this

/-- Deduplication does not increase list length. -/
theorem length_dedupBForm_le : ∀ l : List BForm, (dedupBForm l).length ≤ l.length
  | [] => Nat.le_refl 0
  | _ :: ys => by
      dsimp only [dedupBForm, List.length_cons]
      exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) (length_dedupBForm_le ys))

/-- Find the first index of `φ` in `L`, if present. -/
def idxOfBForm : (L : List BForm) → BForm → Option (Fin L.length)
  | [], _ => none
  | x :: xs, φ =>
      if x = φ then some ⟨0, Nat.zero_lt_succ xs.length⟩
      else (idxOfBForm xs φ).map Fin.succ

/-- If `idxOfBForm L φ = some j`, then `L[j] = φ`. -/
theorem idxOfBForm_getElem : ∀ {L : List BForm} {φ : BForm} {j : Fin L.length},
    idxOfBForm L φ = some j → L[j.val]'j.isLt = φ
  | [], _, _, h => by cases h
  | x :: xs, φ, j, h => by
      dsimp only [idxOfBForm] at h
      split_ifs at h with heq
      · injection h with hj; subst hj; exact heq
      · cases hsub : idxOfBForm xs φ with
        | none => rw [hsub] at h; cases h
        | some j' =>
            rw [hsub] at h; simp only [Option.map_some, Option.some.injEq] at h
            subst h; exact idxOfBForm_getElem (L := xs) hsub

/-- If `φ ∈ L`, then `idxOfBForm L φ` returns `some j` with `L[j] = φ`. -/
theorem idxOfBForm_of_mem : ∀ {L : List BForm} {φ : BForm},
    φ ∈ L → ∃ j : Fin L.length, idxOfBForm L φ = some j ∧ L[j.val]'j.isLt = φ
  | [], _, h => by cases h
  | x :: xs, φ, h => by
      dsimp only [idxOfBForm]
      by_cases heq : x = φ
      · subst heq; exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, rfl⟩
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact False.elim (heq rfl)
        · obtain ⟨j', hj', hget⟩ := idxOfBForm_of_mem hxs
          exact ⟨j'.succ, by simp [heq, hj'], hget⟩

/-- Uniqueness of `idxOfBForm` on a `Nodup` list: if `L[j] = φ`, then `idxOfBForm L φ = some j`. -/
theorem idxOfBForm_eq_some_of_nodup : ∀ {L : List BForm} (_ : L.Nodup) {j : Fin L.length},
    idxOfBForm L (L[j.val]'j.isLt) = some j
  | [], _, j => Fin.elim0 j
  | x :: xs, hnd, j => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      cases j using Fin.cases with
      | zero => simp [idxOfBForm]
      | succ j' =>
          have hne : x ≠ xs[j'.val]'j'.isLt := fun heq => hx_nin (heq ▸ List.getElem_mem j'.isLt)
          change idxOfBForm (x :: xs) (xs[j'.val]'j'.isLt) = some j'.succ
          dsimp only [idxOfBForm]
          simp only [hne, ↓reduceIte, idxOfBForm_eq_some_of_nodup hxs_nd, Option.map_some]

/-- Height-stratified cut leaves of `φ` at depth threshold `bound`: descends through connectives
while `bDepth > bound`, stopping at non-constant leaves of depth `≤ bound` (constants `.bot`/`.top`
are absorbed directly and emit no leaves). -/
def cutLeaves (bound : Nat) : BForm → List BForm
  | .var k => [.var k]
  | .bot => []
  | .top => []
  | .neg a => if (BForm.neg a).bDepth ≤ bound then [.neg a] else cutLeaves bound a
  | .and a b => if (BForm.and a b).bDepth ≤ bound then [.and a b] else cutLeaves bound a ++ cutLeaves bound b
  | .or a b => if (BForm.or a b).bDepth ≤ bound then [.or a b] else cutLeaves bound a ++ cutLeaves bound b
  | .imp a b => if (BForm.imp a b).bDepth ≤ bound then [.imp a b] else cutLeaves bound a ++ cutLeaves bound b

/-- Every leaf emitted by `cutLeaves bound φ` has `bDepth ≤ bound`. -/
theorem cutLeaves_bDepth_le (bound : Nat) :
    ∀ (φ : BForm) (u : BForm), u ∈ cutLeaves bound φ → u.bDepth ≤ bound
  | .var _, u, hu => by obtain rfl := List.mem_singleton.mp hu; exact Nat.zero_le _
  | .bot, _, hu | .top, _, hu => by cases hu
  | .neg a, u, hu => by
      dsimp only [cutLeaves] at hu
      split_ifs at hu with hle
      · obtain rfl := List.mem_singleton.mp hu; exact hle
      · exact cutLeaves_bDepth_le bound a u hu
  | .and a b, u, hu | .or a b, u, hu | .imp a b, u, hu => by
      dsimp only [cutLeaves] at hu
      split_ifs at hu with hle
      · obtain rfl := List.mem_singleton.mp hu; exact hle
      · rcases List.mem_append.mp hu with h1 | h2
        · exact cutLeaves_bDepth_le bound a u h1
        · exact cutLeaves_bDepth_le bound b u h2

/-- Leaf count bound: if `φ.bDepth ≤ bound + k`, then `(cutLeaves bound φ).length ≤ 2 ^ k`. -/
theorem cutLeaves_length_le (bound : Nat) :
    ∀ (k : Nat) (φ : BForm), φ.bDepth ≤ bound + k → (cutLeaves bound φ).length ≤ 2 ^ k
  | 0, φ, hle => by
      cases φ with
      | var _ => simp [cutLeaves]
      | bot | top => simp [cutLeaves]
      | neg a =>
          have h : (BForm.neg a).bDepth ≤ bound := by omega
          simp [cutLeaves, h]
      | and a b =>
          have h : (BForm.and a b).bDepth ≤ bound := by omega
          simp [cutLeaves, h]
      | or a b =>
          have h : (BForm.or a b).bDepth ≤ bound := by omega
          simp [cutLeaves, h]
      | imp a b =>
          have h : (BForm.imp a b).bDepth ≤ bound := by omega
          simp [cutLeaves, h]
  | k + 1, φ, hle => by
      cases φ with
      | var _ => simp [cutLeaves]; exact Nat.one_le_pow _ _ (by decide)
      | bot | top => simp [cutLeaves]
      | neg a =>
          dsimp only [cutLeaves]
          split_ifs with h
          · simp; exact Nat.one_le_pow _ _ (by decide)
          · dsimp only [BForm.bDepth] at hle
            have h1 := cutLeaves_length_le bound k a (by omega)
            rw [Nat.pow_succ]; omega
      | and a b | or a b | imp a b =>
          dsimp only [cutLeaves]
          split_ifs with h
          · simp; exact Nat.one_le_pow _ _ (by decide)
          · dsimp only [BForm.bDepth] at hle
            have h1 := cutLeaves_length_le bound k a (by omega)
            have h2 := cutLeaves_length_le bound k b (by omega)
            rw [List.length_append, Nat.pow_succ]; omega

/-- Evaluate `φ : BForm` relative to a cut-leaf basis `L` at depth threshold `bound` and leaf
truth assignment `v : Fin L.length → Bool`. -/
def evalOnCut (L : List BForm) (v : Fin L.length → Bool) (bound : Nat) : BForm → Bool
  | .var k => match idxOfBForm L (.var k) with | some j => v j | none => false
  | .bot => false
  | .top => true
  | .neg a =>
      if (BForm.neg a).bDepth ≤ bound then
        match idxOfBForm L (.neg a) with | some j => v j | none => false
      else !(evalOnCut L v bound a)
  | .and a b =>
      if (BForm.and a b).bDepth ≤ bound then
        match idxOfBForm L (.and a b) with | some j => v j | none => false
      else evalOnCut L v bound a && evalOnCut L v bound b
  | .or a b =>
      if (BForm.or a b).bDepth ≤ bound then
        match idxOfBForm L (.or a b) with | some j => v j | none => false
      else evalOnCut L v bound a || evalOnCut L v bound b
  | .imp a b =>
      if (BForm.imp a b).bDepth ≤ bound then
        match idxOfBForm L (.imp a b) with | some j => v j | none => false
      else !(evalOnCut L v bound a) || evalOnCut L v bound b

/-- Pulling back `evalOnCut` along an index-preserving embedding `f : Fin L₁.length → Fin L₂.length`. -/
theorem evalOnCut_mapFin {L₁ L₂ : List BForm} (_ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (f : Fin L₁.length → Fin L₂.length) (hf : ∀ i, L₂[(f i).val]'(f i).isLt = L₁[i.val]'i.isLt)
    (v : Fin L₂.length → Bool) (bound : Nat) :
    ∀ φ : BForm, (∀ u ∈ cutLeaves bound φ, u ∈ L₁) →
      evalOnCut L₁ (fun i => v (f i)) bound φ = evalOnCut L₂ v bound φ := by
  have hLookup : ∀ u, u ∈ L₁ →
      (match idxOfBForm L₁ u with | some j => v (f j) | none => false) =
      (match idxOfBForm L₂ u with | some j => v j | none => false) := by
    intro u hu
    obtain ⟨j₁, hj₁, hget₁⟩ := idxOfBForm_of_mem hu
    have hget₂ : L₂[(f j₁).val]'(f j₁).isLt = u := (hf j₁).trans hget₁
    have hj₂ : idxOfBForm L₂ u = some (f j₁) := hget₂ ▸ idxOfBForm_eq_some_of_nodup hnd₂
    rw [hj₁, hj₂]
  intro φ
  induction φ with
  | var k => intro hsub; exact hLookup (.var k) (hsub _ List.mem_cons_self)
  | bot | top => intro _; rfl
  | neg a ih =>
      intro hsub
      dsimp only [evalOnCut, cutLeaves] at hsub ⊢
      split_ifs at hsub ⊢ with hle
      · exact hLookup (.neg a) (hsub _ List.mem_cons_self)
      · rw [ih hsub]
  | and a b iha ihb =>
      intro hsub
      dsimp only [evalOnCut, cutLeaves] at hsub ⊢
      split_ifs at hsub ⊢ with hle
      · exact hLookup (.and a b) (hsub _ List.mem_cons_self)
      · rw [iha (fun u hu => hsub u (List.mem_append_left _ hu)),
            ihb (fun u hu => hsub u (List.mem_append_right _ hu))]
  | or a b iha ihb =>
      intro hsub
      dsimp only [evalOnCut, cutLeaves] at hsub ⊢
      split_ifs at hsub ⊢ with hle
      · exact hLookup (.or a b) (hsub _ List.mem_cons_self)
      · rw [iha (fun u hu => hsub u (List.mem_append_left _ hu)),
            ihb (fun u hu => hsub u (List.mem_append_right _ hu))]
  | imp a b iha ihb =>
      intro hsub
      dsimp only [evalOnCut, cutLeaves] at hsub ⊢
      split_ifs at hsub ⊢ with hle
      · exact hLookup (.imp a b) (hsub _ List.mem_cons_self)
      · rw [iha (fun u hu => hsub u (List.mem_append_left _ hu)),
            ihb (fun u hu => hsub u (List.mem_append_right _ hu))]

/-- Enumerate all `2 ^ m` Boolean assignments `Fin m → Bool`. -/
def allBoolVecs : ∀ m : Nat, List (Fin m → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
      (allBoolVecs m).map (fun v i => Fin.cases false v i) ++
      (allBoolVecs m).map (fun v i => Fin.cases true v i)

/-- Exact length `(allBoolVecs m).length = 2 ^ m`. -/
theorem allBoolVecs_length : ∀ m : Nat, (allBoolVecs m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
      dsimp only [allBoolVecs]
      rw [List.length_append, List.length_map, List.length_map, allBoolVecs_length m,
        Nat.pow_succ, Nat.mul_two]

/-- Exhaustiveness: every truth vector `v : Fin m → Bool` appears in `allBoolVecs m`. -/
theorem mem_allBoolVecs : ∀ {m : Nat} (v : Fin m → Bool), v ∈ allBoolVecs m
  | 0, v => by
      dsimp only [allBoolVecs]
      have heq : v = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [heq]; exact List.mem_cons_self
  | m + 1, v => by
      dsimp only [allBoolVecs]
      have htail : (fun i : Fin m => v i.succ) ∈ allBoolVecs m := mem_allBoolVecs _
      cases h0 : v ⟨0, Nat.zero_lt_succ m⟩ with
      | false =>
          refine List.mem_append_left _ (List.mem_map.mpr ⟨fun i => v i.succ, htail, ?_⟩)
          funext i; cases i using Fin.cases with
          | zero => exact h0.symm
          | succ j => rfl
      | true =>
          refine List.mem_append_right _ (List.mem_map.mpr ⟨fun i => v i.succ, htail, ?_⟩)
          funext i; cases i using Fin.cases with
          | zero => exact h0.symm
          | succ j => rfl

/-- Complete cube of `m` literals matching truth vector `v : Fin m → Bool`. -/
def cubeOfVec {m : Nat} (v : Fin m → Bool) : List (BasisLit m) :=
  (List.finRange m).map fun j => if v j then .pos j else .neg j

/-- Exact length `(cubeOfVec v).length = m`. -/
theorem cubeOfVec_length {m : Nat} (v : Fin m → Bool) : (cubeOfVec v).length = m := by
  simp [cubeOfVec]

/-- `cubeOfVec v` evaluates to `true` under `w` iff `w = v`. -/
theorem cubeOfVec_eval_eq_true_iff {m : Nat} (v w : Fin m → Bool) :
    (cubeOfVec v).all (BasisLit.eval w) = true ↔ w = v := by
  dsimp only [cubeOfVec]
  rw [List.all_map, List.all_eq_true]
  constructor
  · intro hall
    funext j
    have hj := hall j (List.mem_finRange j)
    dsimp only [Function.comp_apply] at hj
    cases hv : v j <;> cases hw : w j <;> simp [hv, hw, BasisLit.eval] at hj ⊢
  · intro heq; subst heq; intro j _
    dsimp only [Function.comp_apply]
    cases hv : w j <;> simp [hv, BasisLit.eval]

/-- Complete truth-table DNF `BasisForm m` representing any Boolean function `g : (Fin m → Bool) → Bool`. -/
def truthTableBasis {m : Nat} (g : (Fin m → Bool) → Bool) : BasisForm m :=
  .dnf (((allBoolVecs m).filter g).map cubeOfVec)

/-- Semantic exactness of `truthTableBasis`: `(truthTableBasis g).eval w = g w`. -/
theorem truthTableBasis_eval {m : Nat} (g : (Fin m → Bool) → Bool) (w : Fin m → Bool) :
    (truthTableBasis g).eval w = g w := by
  dsimp only [truthTableBasis, BasisForm.eval]
  cases hgw : g w with
  | true =>
      rw [List.any_eq_true]
      refine ⟨cubeOfVec w, List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨mem_allBoolVecs w, hgw⟩, rfl⟩,
        (cubeOfVec_eval_eq_true_iff w w).mpr rfl⟩
  | false =>
      cases hany : (((allBoolVecs m).filter g).map cubeOfVec).any (fun t => t.all (BasisLit.eval w)) with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨t, ht, hev⟩ := List.any_eq_true.mp hany
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
          have hwv : w = v := (cubeOfVec_eval_eq_true_iff v w).mp hev
          have hgv := (List.mem_filter.mp hv).2
          rw [← hwv, hgw] at hgv; cases hgv

/-- Term-count bound for `truthTableBasis`: `≤ 2 ^ m`. -/
theorem truthTableBasis_terms_le {m : Nat} (g : (Fin m → Bool) → Bool) :
    (((allBoolVecs m).filter g).map cubeOfVec).length ≤ 2 ^ m := by
  rw [List.length_map, ← allBoolVecs_length m]
  exact List.length_filter_le g (allBoolVecs m)

/-- Step-weight bound for `truthTableBasis g`: `≤ (3 * m + 4) * 2 ^ m + 3`. -/
theorem truthTableBasis_stepWeight_le {m : Nat} (g : (Fin m → Bool) → Bool) :
    (truthTableBasis g).stepWeight ≤ (3 * m + 4) * 2 ^ m + 3 := by
  dsimp only [truthTableBasis, BasisForm.stepWeight]
  have hlen := truthTableBasis_terms_le g
  have hsum : ((((allBoolVecs m).filter g).map cubeOfVec).map List.length).sum ≤ m * 2 ^ m := by
    have haux : ∀ (ts : List (List (BasisLit m))),
        (∀ t ∈ ts, t.length = m) → (ts.map List.length).sum = ts.length * m := by
      intro ts
      induction ts with
      | nil => intro _; simp
      | cons t rest ih =>
          intro hall
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          rw [hall t List.mem_cons_self, ih fun u hu => hall u (List.mem_cons_of_mem _ hu), Nat.add_comm]
    rw [haux _ fun t ht => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht; exact cubeOfVec_length v,
      Nat.mul_comm]
    exact Nat.mul_le_mul_left m hlen
  have h4 : 4 * (((allBoolVecs m).filter g).map cubeOfVec).length ≤ 4 * 2 ^ m :=
    Nat.mul_le_mul_left 4 hlen
  have h3 : 3 * ((((allBoolVecs m).filter g).map cubeOfVec).map List.length).sum ≤ 3 * (m * 2 ^ m) :=
    Nat.mul_le_mul_left 3 hsum
  have hdist : (3 * m + 4) * 2 ^ m = 3 * (m * 2 ^ m) + 4 * 2 ^ m := by
    rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Size bound for `(truthTableBasis g).toAC02 Fs` when every `Fs j` has size `≤ B` (`1 ≤ B`). -/
theorem truthTableBasis_size_le {m n B : Nat} (hB : 1 ≤ B) (g : (Fin m → Bool) → Bool)
    (Fs : Fin m → AC02Formula n) (hFs : ∀ j, (Fs j).size ≤ B) :
    ((truthTableBasis g).toAC02 Fs).size ≤ 4 * (m + 1) * 2 ^ m * B := by
  dsimp only [truthTableBasis, BasisForm.toAC02, AC02Formula.size]
  have hterm : ∀ f ∈ (((allBoolVecs m).filter g).map cubeOfVec).map
      (fun t => AC02Formula.andList (t.map (BasisLit.toAC02 Fs))),
      f.size ≤ 1 + m * (B + 1) := by
    intro f hf
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
    dsimp only [AC02Formula.size]
    have hs := sumSize_le_of_forall ((cubeOfVec v).map (BasisLit.toAC02 Fs)) (B + 1)
      fun l hl => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl; exact x.size_toAC02_le hFs
    rw [List.length_map, cubeOfVec_length] at hs; omega
  have hsum := sumSize_le_of_forall _ (1 + m * (B + 1)) hterm
  rw [List.length_map] at hsum
  have hlen := truthTableBasis_terms_le g
  have hmul1 : (((allBoolVecs m).filter g).map cubeOfVec).length * (1 + m * (B + 1)) ≤
      2 ^ m * (1 + m * (B + 1)) := Nat.mul_le_mul_right _ hlen
  have h1 : 1 + m * (B + 1) ≤ (2 * m + 1) * B := by
    have hmb : m * (B + 1) = m * B + m := by rw [Nat.mul_add, Nat.mul_one]
    have hmle : m ≤ m * B := by simpa using Nat.mul_le_mul_left m hB
    rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul]; omega
  have hmul2 : 2 ^ m * (1 + m * (B + 1)) ≤ 2 ^ m * ((2 * m + 1) * B) :=
    Nat.mul_le_mul_left _ h1
  have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have h2m : 1 + 2 ^ m * ((2 * m + 1) * B) ≤ 4 * (m + 1) * 2 ^ m * B := by
    have hexp : 4 * (m + 1) * 2 ^ m * B = 2 ^ m * ((4 * m + 4) * B) := by
      have h0 : 4 * (m + 1) = 4 * m + 4 := by omega
      rw [h0, Nat.mul_comm (4 * m + 4) (2 ^ m), Nat.mul_assoc]
    have hleB : 1 ≤ 2 ^ m * (2 * B) := by
      have : 1 ≤ 2 * B := by omega
      exact Nat.le_trans this (by simpa using Nat.mul_le_mul_right (2 * B) hpow_pos)
    have hsplit : 2 ^ m * ((4 * m + 4) * B) = 2 ^ m * ((2 * m + 1) * B) + 2 ^ m * ((2 * m + 3) * B) := by
      rw [← Nat.mul_add, ← Nat.add_mul]; congr 2; omega
    have hge2 : 2 ^ m * (2 * B) ≤ 2 ^ m * ((2 * m + 3) * B) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right B (by omega))
    rw [hexp, hsplit]; omega
  omega

/-- Per-layer size growth factor for block height `h`. -/
def compressFactor (h : Nat) : Nat :=
  4 * (2 ^ h + 1) * 2 ^ (2 ^ h)

/-- `compressFactor h` is at least `8`. -/
theorem compressFactor_ge_8 (h : Nat) : 8 ≤ compressFactor h := by
  dsimp only [compressFactor]
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ≤ 2 ^ (2 ^ h) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 ^ h) := Nat.pow_le_pow_right (by decide) h1
  have h3 : 8 ≤ 4 * (2 ^ h + 1) := by omega
  have h4 : 8 ≤ 4 * (2 ^ h + 1) * 2 ^ (2 ^ h) :=
    Nat.le_trans h3 (by simpa using Nat.mul_le_mul_left (4 * (2 ^ h + 1)) (by omega : 1 ≤ 2 ^ (2 ^ h)))
  exact h4

/-- Height-stratified block-wise `BForm → AC⁰` compiler (`compressBForm n h r φ`):
compresses any `φ : BForm` of depth `≤ r * h` into an XOR-free `AC02Formula n` of constant
alternation depth `≤ 2 * r` by cutting `φ` at depth strata `0, h, 2h, ..., (r - 1)h`. -/
def compressBForm (n h : Nat) : Nat → BForm → AC02Formula n
  | 0, .var k => if hk : k < n then .var ⟨k, hk⟩ else .const false
  | 0, .bot => .const false
  | 0, .top => .const true
  | 0, _ => .const false
  | r + 1, φ =>
      if φ.bDepth ≤ r * h then compressBForm n h r φ
      else
        let L := dedupBForm (cutLeaves (r * h) φ)
        let Fs : Fin L.length → AC02Formula n := fun j => compressBForm n h r (L[j.val]'j.isLt)
        (truthTableBasis (fun v => evalOnCut L v (r * h) φ)).toAC02 Fs

/-- Stabilization: if `φ.bDepth ≤ r₁ * h` and `r₁ ≤ r₂`, then `compressBForm n h r₂ φ = compressBForm n h r₁ φ`. -/
theorem compressBForm_eq_of_le (n h : Nat) :
    ∀ {r₁ r₂ : Nat} (_ : r₁ ≤ r₂) {φ : BForm},
      φ.bDepth ≤ r₁ * h → compressBForm n h r₂ φ = compressBForm n h r₁ φ := by
  intro r₁ r₂ hle φ hd
  induction hle with
  | refl => rfl
  | @step m hrm ih =>
      dsimp only [compressBForm]
      have hdm : φ.bDepth ≤ m * h := Nat.le_trans hd (Nat.mul_le_mul_right h hrm)
      simp only [hdm, ↓reduceIte, ih]

/-- Constant-depth bound: `(compressBForm n h r φ).depth ≤ 2 * r`. -/
theorem compressBForm_depth_le (n h : Nat) :
    ∀ (r : Nat) (φ : BForm), (compressBForm n h r φ).depth ≤ 2 * r
  | 0, φ => by
      cases φ <;> dsimp only [compressBForm]
      · split_ifs <;> rfl
      all_goals rfl
  | r + 1, φ => by
      dsimp only [compressBForm]
      split_ifs with hle
      · exact Nat.le_trans (compressBForm_depth_le n h r φ) (by omega)
      · exact BasisForm.depth_toAC02_le (fun j => compressBForm_depth_le n h r _) _

/-- XOR-freeness: `(compressBForm n h r φ).hasNoXor = true`. -/
theorem compressBForm_hasNoXor (n h : Nat) :
    ∀ (r : Nat) (φ : BForm), (compressBForm n h r φ).hasNoXor = true
  | 0, φ => by
      cases φ <;> dsimp only [compressBForm]
      · split_ifs <;> rfl
      all_goals rfl
  | r + 1, φ => by
      dsimp only [compressBForm]
      split_ifs with hle
      · exact compressBForm_hasNoXor n h r φ
      · exact BasisForm.hasNoXor_toAC02 (fun j => compressBForm_hasNoXor n h r _) _

/-- Size bound: if `φ.bDepth ≤ r * h`, then `(compressBForm n h r φ).size ≤ (compressFactor h) ^ r`. -/
theorem compressBForm_size_le (n h : Nat) :
    ∀ (r : Nat) (φ : BForm), φ.bDepth ≤ r * h →
      (compressBForm n h r φ).size ≤ (compressFactor h) ^ r
  | 0, φ, _ => by
      cases φ <;> dsimp only [compressBForm]
      · split_ifs <;> simp [AC02Formula.size]
      all_goals simp [AC02Formula.size]
  | r + 1, φ, hd => by
      dsimp only [compressBForm]
      split_ifs with hle
      · have ih := compressBForm_size_le n h r φ hle
        have hcf := compressFactor_ge_8 h
        rw [Nat.pow_succ]
        exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (by omega))
      · set L := dedupBForm (cutLeaves (r * h) φ)
        have hLlen : L.length ≤ 2 ^ h := by
          have h1 := length_dedupBForm_le (cutLeaves (r * h) φ)
          have h2 : φ.bDepth ≤ r * h + h := by rw [Nat.add_mul, Nat.one_mul] at hd; exact hd
          exact Nat.le_trans h1 (cutLeaves_length_le (r * h) h φ h2)
        have hFs : ∀ j : Fin L.length, (compressBForm n h r (L[j.val]'j.isLt)).size ≤
            (compressFactor h) ^ r := fun j =>
          compressBForm_size_le n h r _
            (cutLeaves_bDepth_le (r * h) φ _ (mem_dedupBForm.mp (List.getElem_mem j.isLt)))
        have hBpos : 1 ≤ (compressFactor h) ^ r :=
          Nat.one_le_pow _ _ (by have := compressFactor_ge_8 h; omega)
        have hsz := truthTableBasis_size_le hBpos (fun v => evalOnCut L v (r * h) φ)
          (fun j => compressBForm n h r (L[j.val]'j.isLt)) hFs
        have hmono : 4 * (L.length + 1) * 2 ^ L.length ≤ compressFactor h := by
          dsimp only [compressFactor]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hLlen))
            (Nat.pow_le_pow_right (by decide) hLlen)
        rw [Nat.pow_succ, Nat.mul_comm ((compressFactor h) ^ r)]
        exact Nat.le_trans hsz (Nat.mul_le_mul_right _ hmono)

/-- **Uniform `BasisForm` Representation Lemma (`basisRepOf`):**
For any `Nodup` basis list `L : List BForm` containing `cutLeaves (r * h) ψ` and any formula `ψ`
with `ψ.bDepth ≤ (r + 1) * h`, `compressBForm n h (r + 1) ψ` is realized identically as
`bf.toAC02 Fs_L` for an explicit `bf : BasisForm L.length` whose evaluation agrees with
`evalOnCut L v (r * h) ψ` for all `v : Fin L.length → Bool` and whose `stepWeight` is bounded
uniformly in `2 ^ h`. -/
def basisRepOf (n h r : Nat) (L : List BForm) (hnd : L.Nodup) (ψ : BForm)
    (hd : ψ.bDepth ≤ (r + 1) * h) (hsub : ∀ u ∈ cutLeaves (r * h) ψ, u ∈ L) :
    { bf : BasisForm L.length //
      bf.toAC02 (fun j => compressBForm n h r (L[j.val]'j.isLt)) = compressBForm n h (r + 1) ψ ∧
      (∀ v : Fin L.length → Bool, bf.eval v = evalOnCut L v (r * h) ψ) ∧
      bf.stepWeight ≤ (3 * 2 ^ h + 4) * 2 ^ (2 ^ h) + 3 } := by
  let Fs : Fin L.length → AC02Formula n := fun j => compressBForm n h r (L[j.val]'j.isLt)
  by_cases hle : ψ.bDepth ≤ r * h
  · cases ψ with
    | bot =>
        refine ⟨.const false, ?_, fun _ => rfl, by dsimp only [BasisForm.stepWeight]; omega⟩
        dsimp only [compressBForm]; simp only [hle, ↓reduceIte]
        rw [compressBForm_eq_of_le n h (Nat.zero_le r) (Nat.zero_le _)]; rfl
    | top =>
        refine ⟨.const true, ?_, fun _ => rfl, by dsimp only [BasisForm.stepWeight]; omega⟩
        dsimp only [compressBForm]; simp only [hle, ↓reduceIte]
        rw [compressBForm_eq_of_le n h (Nat.zero_le r) (Nat.zero_le _)]; rfl
    | var k =>
        have hmem : BForm.var k ∈ L := hsub _ List.mem_cons_self
        have hex := idxOfBForm_of_mem hmem
        match hidx : idxOfBForm L (.var k) with
        | none => exfalso; obtain ⟨_, hs, _⟩ := hex; rw [hidx] at hs; cases hs
        | some j =>
            have hget : L[j.val]'j.isLt = .var k := idxOfBForm_getElem hidx
            refine ⟨.atom (.pos j), ?_, fun v => ?_, by dsimp only [BasisForm.stepWeight]; omega⟩
            · dsimp only [BasisForm.toAC02, BasisLit.toAC02, compressBForm]
              simp only [hle, ↓reduceIte, hget]
            · dsimp only [BasisForm.eval, BasisLit.eval, evalOnCut]; rw [hidx]
    | neg a =>
        have hmem : BForm.neg a ∈ L := by
          apply hsub; dsimp only [cutLeaves]; simp only [hle, ↓reduceIte]; exact List.mem_cons_self
        have hex := idxOfBForm_of_mem hmem
        match hidx : idxOfBForm L (.neg a) with
        | none => exfalso; obtain ⟨_, hs, _⟩ := hex; rw [hidx] at hs; cases hs
        | some j =>
            have hget : L[j.val]'j.isLt = .neg a := idxOfBForm_getElem hidx
            refine ⟨.atom (.pos j), ?_, fun v => ?_, by dsimp only [BasisForm.stepWeight]; omega⟩
            · dsimp only [BasisForm.toAC02, BasisLit.toAC02, compressBForm]
              simp only [hle, ↓reduceIte, hget]
            · dsimp only [BasisForm.eval, BasisLit.eval, evalOnCut]; simp only [hle, ↓reduceIte, hidx]
    | and a b =>
        have hmem : BForm.and a b ∈ L := by
          apply hsub; dsimp only [cutLeaves]; simp only [hle, ↓reduceIte]; exact List.mem_cons_self
        have hex := idxOfBForm_of_mem hmem
        match hidx : idxOfBForm L (.and a b) with
        | none => exfalso; obtain ⟨_, hs, _⟩ := hex; rw [hidx] at hs; cases hs
        | some j =>
            have hget : L[j.val]'j.isLt = .and a b := idxOfBForm_getElem hidx
            refine ⟨.atom (.pos j), ?_, fun v => ?_, by dsimp only [BasisForm.stepWeight]; omega⟩
            · dsimp only [BasisForm.toAC02, BasisLit.toAC02, compressBForm]
              simp only [hle, ↓reduceIte, hget]
            · dsimp only [BasisForm.eval, BasisLit.eval, evalOnCut]; simp only [hle, ↓reduceIte, hidx]
    | or a b =>
        have hmem : BForm.or a b ∈ L := by
          apply hsub; dsimp only [cutLeaves]; simp only [hle, ↓reduceIte]; exact List.mem_cons_self
        have hex := idxOfBForm_of_mem hmem
        match hidx : idxOfBForm L (.or a b) with
        | none => exfalso; obtain ⟨_, hs, _⟩ := hex; rw [hidx] at hs; cases hs
        | some j =>
            have hget : L[j.val]'j.isLt = .or a b := idxOfBForm_getElem hidx
            refine ⟨.atom (.pos j), ?_, fun v => ?_, by dsimp only [BasisForm.stepWeight]; omega⟩
            · dsimp only [BasisForm.toAC02, BasisLit.toAC02, compressBForm]
              simp only [hle, ↓reduceIte, hget]
            · dsimp only [BasisForm.eval, BasisLit.eval, evalOnCut]; simp only [hle, ↓reduceIte, hidx]
    | imp a b =>
        have hmem : BForm.imp a b ∈ L := by
          apply hsub; dsimp only [cutLeaves]; simp only [hle, ↓reduceIte]; exact List.mem_cons_self
        have hex := idxOfBForm_of_mem hmem
        match hidx : idxOfBForm L (.imp a b) with
        | none => exfalso; obtain ⟨_, hs, _⟩ := hex; rw [hidx] at hs; cases hs
        | some j =>
            have hget : L[j.val]'j.isLt = .imp a b := idxOfBForm_getElem hidx
            refine ⟨.atom (.pos j), ?_, fun v => ?_, by dsimp only [BasisForm.stepWeight]; omega⟩
            · dsimp only [BasisForm.toAC02, BasisLit.toAC02, compressBForm]
              simp only [hle, ↓reduceIte, hget]
            · dsimp only [BasisForm.eval, BasisLit.eval, evalOnCut]; simp only [hle, ↓reduceIte, hidx]
  · let Lψ := dedupBForm (cutLeaves (r * h) ψ)
    have hndψ : Lψ.Nodup := nodup_dedupBForm _
    have hLψ_sub : ∀ i : Fin Lψ.length, Lψ[i.val]'i.isLt ∈ L := fun i =>
      hsub _ (mem_dedupBForm.mp (List.getElem_mem i.isLt))
    let f : Fin Lψ.length → Fin L.length := fun i =>
      match idxOfBForm L (Lψ[i.val]'i.isLt) with
      | some j => j
      | none => ⟨0, List.length_pos_of_mem (hLψ_sub i)⟩
    have hf : ∀ i : Fin Lψ.length, L[(f i).val]'(f i).isLt = Lψ[i.val]'i.isLt := fun i => by
      obtain ⟨j, hj, hget⟩ := idxOfBForm_of_mem (hLψ_sub i)
      have hfi : f i = j := by dsimp only [f]; rw [hj]
      simp only [hfi, hget]
    let bf0 := truthTableBasis (fun v => evalOnCut Lψ v (r * h) ψ)
    refine ⟨bf0.mapFin f, ?_, fun v => ?_, ?_⟩
    · rw [BasisForm.toAC02_mapFin]
      dsimp only [compressBForm]
      simp only [hle, ↓reduceIte]
      congr 1; funext i; rw [hf i]
    · rw [BasisForm.eval_mapFin, truthTableBasis_eval]
      exact evalOnCut_mapFin hndψ hnd f hf v (r * h) ψ (fun u hu => mem_dedupBForm.mpr hu)
    · have hmapW : (bf0.mapFin f).stepWeight = bf0.stepWeight := by
        dsimp only [bf0, truthTableBasis, BasisForm.mapFin, BasisForm.stepWeight]
        simp only [List.length_map, List.map_map]
        congr 2; congr 1; congr 1
        apply List.map_congr_left; intro v _; simp
      rw [hmapW]
      have hLψ_len : Lψ.length ≤ 2 ^ h := by
        have h1 := length_dedupBForm_le (cutLeaves (r * h) ψ)
        have h2 : ψ.bDepth ≤ r * h + h := by rw [Nat.add_mul, Nat.one_mul] at hd; exact hd
        exact Nat.le_trans h1 (cutLeaves_length_le (r * h) h ψ h2)
      have hw : bf0.stepWeight ≤ (3 * Lψ.length + 4) * 2 ^ Lψ.length + 3 :=
        truthTableBasis_stepWeight_le (fun v => evalOnCut Lψ v (r * h) ψ)
      have hmono : (3 * Lψ.length + 4) * 2 ^ Lψ.length ≤ (3 * 2 ^ h + 4) * 2 ^ (2 ^ h) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hLψ_len)
      exact Nat.le_trans hw (Nat.add_le_add_right hmono 3)

/-- Find the smallest stratum `r` with `r * h < d ≤ (r + 1) * h` (for `1 ≤ h` and `1 ≤ d ≤ t * h`). -/
theorem exists_stratum {h t d : Nat} (hh : 1 ≤ h) (hd1 : 1 ≤ d) (hdt : d ≤ t * h) :
    ∃ r : Nat, r + 1 ≤ t ∧ r * h < d ∧ d ≤ (r + 1) * h := by
  let r := (d - 1) / h
  have h1 := Nat.div_add_mod (d - 1) h
  have h2 : (d - 1) % h < h := Nat.mod_lt _ (by omega)
  have hr_mul : r * h = h * ((d - 1) / h) := Nat.mul_comm _ _
  have hlt : r * h < d := by omega
  have hle : d ≤ (r + 1) * h := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hrt : r + 1 ≤ t := by
    by_contra hgt
    have hge : t ≤ r := by omega
    have htm : t * h ≤ r * h := Nat.mul_le_mul_right h hge
    omega
  exact ⟨r, hrt, hlt, hle⟩

/-- Unified step-count ceiling per single `ac0DeriveBasisTaut` call at block height `h`. -/
def blockTautSteps (h : Nat) : Nat :=
  2 ^ (2 ^ h) * ((3 * 2 ^ h + 4) * 2 ^ (2 ^ h) + 6)

/-- Per-sequent size ceiling for `compressBForm n h t` tautologies and `AC0FregeBuilder` steps. -/
def blockMaxSz (h t extra : Nat) : Nat :=
  (2 ^ h + 12) * (compressFactor h) ^ t + extra + 32

/-- **Generic Compound-Connective Local Tautology Engine (`ac0CompressLocalTaut`):**
For any compound formula `φ` (`.neg a`, `.and a b`, `.or a b`, or `.imp a b`) with
`φ.bDepth ≤ t * h` (`1 ≤ h`, `1 ≤ t`), and any lists `Γ_bf Δ_bf` selected from `φ` and its direct
children whose `evalOnCut` truth tables satisfy `(∀ g ∈ Γ_bf, g) → (∃ g ∈ Δ_bf, g)`, produces an
explicit `AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra)` deriving
`Γ_bf.map (compressBForm n h t) ⇒ Δ_bf.map (compressBForm n h t)` in `≤ blockTautSteps h` steps. -/
def ac0CompressLocalTaut {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (_ht : 1 ≤ t)
    (φ : BForm) (hφ1 : 1 ≤ φ.bDepth) (hφt : φ.bDepth ≤ t * h)
    (Γ Δ : List BForm)
    (hΓLen : Γ.length ≤ 3) (hΔLen : Δ.length ≤ 3)
    (hSub : ∀ ψ ∈ Γ ++ Δ, ψ.bDepth ≤ φ.bDepth ∧ ∀ u ∈ cutLeaves (((φ.bDepth - 1) / h) * h) ψ,
      u ∈ cutLeaves (((φ.bDepth - 1) / h) * h) φ)
    (hSem : ∀ (L : List BForm) (v : Fin L.length → Bool),
      (∀ ψ ∈ Γ, evalOnCut L v (((φ.bDepth - 1) / h) * h) ψ = true) →
      ∃ χ ∈ Δ, evalOnCut L v (((φ.bDepth - 1) / h) * h) χ = true) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧
      bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨Γ.map (compressBForm n h t), Δ.map (compressBForm n h t)⟩ } := by
  let r := (φ.bDepth - 1) / h
  have hStr : r + 1 ≤ t ∧ r * h < φ.bDepth ∧ φ.bDepth ≤ (r + 1) * h := by
    have h1 := Nat.div_add_mod (φ.bDepth - 1) h
    have h2 : (φ.bDepth - 1) % h < h := Nat.mod_lt _ (by omega)
    have hrm : r * h = h * ((φ.bDepth - 1) / h) := Nat.mul_comm _ _
    have hlt : r * h < φ.bDepth := by omega
    have hle : φ.bDepth ≤ (r + 1) * h := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hrt : r + 1 ≤ t := by
      by_contra hgt
      have htm : t * h ≤ r * h := Nat.mul_le_mul_right h (by omega)
      omega
    exact ⟨hrt, hlt, hle⟩
  let L := dedupBForm (cutLeaves (r * h) φ)
  have hnd : L.Nodup := nodup_dedupBForm _
  have hLlen : L.length ≤ 2 ^ h := by
    have h1 := length_dedupBForm_le (cutLeaves (r * h) φ)
    have h2 : φ.bDepth ≤ r * h + h := by rw [Nat.add_mul, Nat.one_mul] at hStr; exact hStr.2.2
    exact Nat.le_trans h1 (cutLeaves_length_le (r * h) h φ h2)
  let Fs : Fin L.length → AC02Formula n := fun j => compressBForm n h r (L[j.val]'j.isLt)
  have hFsD : ∀ j, (Fs j).depth ≤ 2 * r := fun j => compressBForm_depth_le n h r _
  have hFsNX : ∀ j, (Fs j).hasNoXor = true := fun j => compressBForm_hasNoXor n h r _
  have hCF_pos : 1 ≤ compressFactor h := by have := compressFactor_ge_8 h; omega
  have hPowMono : ∀ a b, a ≤ b → (compressFactor h) ^ a ≤ (compressFactor h) ^ b := fun a b hab =>
    Nat.pow_le_pow_right hCF_pos hab
  have hFsz : ∀ j, (Fs j).size ≤ (compressFactor h) ^ t := fun j =>
    Nat.le_trans
      (compressBForm_size_le n h r _
        (cutLeaves_bDepth_le (r * h) φ _ (mem_dedupBForm.mp (List.getElem_mem j.isLt))))
      (hPowMono r t (by omega))
  -- Build BasisForm lists for Γ and Δ via `basisRepOf`
  let mapSide (xs : List BForm) (hxs : ∀ ψ ∈ xs, ψ.bDepth ≤ (r + 1) * h ∧
      ∀ u ∈ cutLeaves (r * h) ψ, u ∈ L) :
      { bs : List (BasisForm L.length) //
        bs.map (BasisForm.toAC02 Fs) = xs.map (compressBForm n h t) ∧
        (∀ v : Fin L.length → Bool,
          (∀ b ∈ bs, b.eval v = true) ↔ (∀ ψ ∈ xs, evalOnCut L v (r * h) ψ = true)) ∧
        (∀ v : Fin L.length → Bool,
          (∃ b ∈ bs, b.eval v = true) ↔ (∃ ψ ∈ xs, evalOnCut L v (r * h) ψ = true)) ∧
        (∀ b ∈ bs, b.stepWeight ≤ (3 * 2 ^ h + 4) * 2 ^ (2 ^ h) + 3) ∧
        (∀ b ∈ bs, (b.toAC02 Fs).size ≤ (compressFactor h) ^ t) } := by
    induction xs with
    | nil =>
        refine ⟨[], rfl, ?_, ?_, ?_, ?_⟩
        · intro _; constructor <;> simp
        · intro _; constructor <;> simp
        · intro _ h; cases h
        · intro _ h; cases h
    | cons x rest ih =>
        have hx := hxs x List.mem_cons_self
        have hrep := basisRepOf n h r L hnd x hx.1 hx.2
        have hrest := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        have hEqT : compressBForm n h (r + 1) x = compressBForm n h t x :=
          (compressBForm_eq_of_le n h hStr.1 hx.1).symm
        refine ⟨hrep.1 :: hrest.1, ?_, fun v => ?_, fun v => ?_, ?_, ?_⟩
        · simp only [List.map_cons]; dsimp only [Fs]; rw [hrep.2.1, hEqT, hrest.2.1]
        · simp only [List.mem_cons, forall_eq_or_imp, hrep.2.2.1 v, hrest.2.2.1 v]
        · simp only [List.mem_cons, exists_eq_or_imp, hrep.2.2.1 v, hrest.2.2.2.1 v]
        · intro b hb; rcases List.mem_cons.mp hb with rfl | hr
          · exact hrep.2.2.2
          · exact hrest.2.2.2.2.1 b hr
        · intro b hb; rcases List.mem_cons.mp hb with rfl | hr
          · dsimp only [Fs]; rw [hrep.2.1]
            exact Nat.le_trans (compressBForm_size_le n h (r + 1) x hx.1)
              (hPowMono (r + 1) t hStr.1)
          · exact hrest.2.2.2.2.2 b hr
  have hΓ_ok : ∀ ψ ∈ Γ, ψ.bDepth ≤ (r + 1) * h ∧ ∀ u ∈ cutLeaves (r * h) ψ, u ∈ L := fun ψ hψ => by
    have hs := hSub ψ (List.mem_append_left _ hψ)
    exact ⟨Nat.le_trans hs.1 hStr.2.2, fun u hu => mem_dedupBForm.mpr (hs.2 u hu)⟩
  have hΔ_ok : ∀ ψ ∈ Δ, ψ.bDepth ≤ (r + 1) * h ∧ ∀ u ∈ cutLeaves (r * h) ψ, u ∈ L := fun ψ hψ => by
    have hs := hSub ψ (List.mem_append_right _ hψ)
    exact ⟨Nat.le_trans hs.1 hStr.2.2, fun u hu => mem_dedupBForm.mpr (hs.2 u hu)⟩
  have mΓ := mapSide Γ hΓ_ok
  have mΔ := mapSide Δ hΔ_ok
  have hVal : ∀ v : Fin L.length → Bool,
      (∀ b ∈ mΓ.1, b.eval v = true) → ∃ c ∈ mΔ.1, c.eval v = true := fun v hall =>
    (mΔ.2.2.2.1 v).mpr (hSem L v ((mΓ.2.2.1 v).mp hall))
  let B := (compressFactor h) ^ t
  have hBpos : 1 ≤ B := Nat.one_le_pow _ _ hCF_pos
  have hΓsum : AC02Formula.size.sumSize (mΓ.1.map (BasisForm.toAC02 Fs)) ≤ 3 * B := by
    have h1 := sumSize_le_of_forall (mΓ.1.map (BasisForm.toAC02 Fs)) B fun f hf => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf; exact mΓ.2.2.2.2.2 b hb
    have hlen : (mΓ.1.map (BasisForm.toAC02 Fs)).length = Γ.length := by
      rw [mΓ.2.1, List.length_map]
    rw [hlen] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right B hΓLen)
  have hΔsum : AC02Formula.size.sumSize (mΔ.1.map (BasisForm.toAC02 Fs)) ≤ 3 * B := by
    have h1 := sumSize_le_of_forall (mΔ.1.map (BasisForm.toAC02 Fs)) B fun f hf => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf; exact mΔ.2.2.2.2.2 b hb
    have hlen : (mΔ.1.map (BasisForm.toAC02 Fs)).length = Δ.length := by
      rw [mΔ.2.1, List.length_map]
    rw [hlen] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right B hΔLen)
  have hB1 : 2 * B + 1 ≤ blockMaxSz h t extra := by
    dsimp only [blockMaxSz, B]
    have h1 : 2 ≤ 2 ^ h + 12 := by omega
    have h2 := Nat.mul_le_mul_right ((compressFactor h) ^ t) h1
    omega
  have hB2 : AC02Formula.size.sumSize (mΓ.1.map (BasisForm.toAC02 Fs)) +
      AC02Formula.size.sumSize (mΔ.1.map (BasisForm.toAC02 Fs)) +
      L.length * B + B + B + 2 ≤ blockMaxSz h t extra := by
    have hLm : L.length * B ≤ 2 ^ h * B := Nat.mul_le_mul_right B hLlen
    have hexp : (2 ^ h + 12) * B = 2 ^ h * B + 12 * B := Nat.add_mul _ _ _
    have hms : blockMaxSz h t extra = (2 ^ h + 12) * B + extra + 32 := rfl
    omega
  have rTaut := ac0DeriveBasisTaut (d_b := 2 * r) (maxSz := blockMaxSz h t extra)
    Fs hFsD hFsNX B hFsz mΓ.1 mΔ.1 hVal ((3 * 2 ^ h + 4) * 2 ^ (2 ^ h) + 3)
    mΓ.2.2.2.2.1 mΔ.2.2.2.2.1 B mΓ.2.2.2.2.2 mΔ.2.2.2.2.2 hB1 hB2
  let bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) :=
    (ac0BuilderLiftCNF cnf rTaut.1).widen (by omega) (Nat.le_refl _)
  have hSteps : bld.steps.length ≤ blockTautSteps h := by
    dsimp only [bld, AC0FregeBuilder.widen, ac0BuilderLiftCNF, blockTautSteps]
    have h1 := rTaut.2.2.1
    have h2 : 2 ^ L.length ≤ 2 ^ (2 ^ h) := Nat.pow_le_pow_right (by decide) hLlen
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
  have hLast : ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
      some ⟨Γ.map (compressBForm n h t), Δ.map (compressBForm n h t)⟩ := by
    dsimp only [bld, AC0FregeBuilder.widen, ac0BuilderLiftCNF]
    rw [rTaut.2.2.2, mΓ.2.1, mΔ.2.1]
  exact ⟨bld, rTaut.2.1, hSteps, hLast⟩

/-! ### Derived Propositional Sequent Rules for `compressBForm n h t` -/

private theorem cutLeaves_neg_child (bound : Nat) (a : BForm) (hgt : bound < (BForm.neg a).bDepth) :
    ∀ u ∈ cutLeaves bound a, u ∈ cutLeaves bound (.neg a) := by
  intro u hu; dsimp only [cutLeaves]
  have hne : ¬ (BForm.neg a).bDepth ≤ bound := by omega
  simp only [hne, ↓reduceIte]; exact hu

private theorem cutLeaves_bin_left (bound : Nat) (a b : BForm) :
    (bound < (BForm.and a b).bDepth → ∀ u ∈ cutLeaves bound a, u ∈ cutLeaves bound (.and a b)) ∧
    (bound < (BForm.or a b).bDepth → ∀ u ∈ cutLeaves bound a, u ∈ cutLeaves bound (.or a b)) ∧
    (bound < (BForm.imp a b).bDepth → ∀ u ∈ cutLeaves bound a, u ∈ cutLeaves bound (.imp a b)) :=
  ⟨fun hgt u hu => by
      dsimp only [cutLeaves]; have hne : ¬ (BForm.and a b).bDepth ≤ bound := by omega
      simp only [hne, ↓reduceIte]; exact List.mem_append_left _ hu,
   fun hgt u hu => by
      dsimp only [cutLeaves]; have hne : ¬ (BForm.or a b).bDepth ≤ bound := by omega
      simp only [hne, ↓reduceIte]; exact List.mem_append_left _ hu,
   fun hgt u hu => by
      dsimp only [cutLeaves]; have hne : ¬ (BForm.imp a b).bDepth ≤ bound := by omega
      simp only [hne, ↓reduceIte]; exact List.mem_append_left _ hu⟩

private theorem cutLeaves_bin_right (bound : Nat) (a b : BForm) :
    (bound < (BForm.and a b).bDepth → ∀ u ∈ cutLeaves bound b, u ∈ cutLeaves bound (.and a b)) ∧
    (bound < (BForm.or a b).bDepth → ∀ u ∈ cutLeaves bound b, u ∈ cutLeaves bound (.or a b)) ∧
    (bound < (BForm.imp a b).bDepth → ∀ u ∈ cutLeaves bound b, u ∈ cutLeaves bound (.imp a b)) :=
  ⟨fun hgt u hu => by
      dsimp only [cutLeaves]; have hne : ¬ (BForm.and a b).bDepth ≤ bound := by omega
      simp only [hne, ↓reduceIte]; exact List.mem_append_right _ hu,
   fun hgt u hu => by
      dsimp only [cutLeaves]; have hne : ¬ (BForm.or a b).bDepth ≤ bound := by omega
      simp only [hne, ↓reduceIte]; exact List.mem_append_right _ hu,
   fun hgt u hu => by
      dsimp only [cutLeaves]; have hne : ¬ (BForm.imp a b).bDepth ≤ bound := by omega
      simp only [hne, ↓reduceIte]; exact List.mem_append_right _ hu⟩

private theorem stratum_gt {h d : Nat} (hh : 1 ≤ h) (hd : 1 ≤ d) :
    ((d - 1) / h) * h < d := by
  have h1 := Nat.div_add_mod (d - 1) h
  have h2 : (d - 1) % h < h := Nat.mod_lt _ (by omega)
  have hm : ((d - 1) / h) * h = h * ((d - 1) / h) := Nat.mul_comm _ _
  omega

/-- Local `AC⁰`-Frege implication rules for `compressBForm n h t (.imp A B)`:
(1) `[A → B, A] ⇒ [B]`, (2) `[] ⇒ [A, A → B]`, (3) `[B] ⇒ [A → B]`. -/
def ac0CompressImpElim {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A B : BForm) (hd : (BForm.imp A B).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[compressBForm n h t (.imp A B), compressBForm n h t A], [compressBForm n h t B]⟩ } :=
  ac0CompressLocalTaut hh ht (.imp A B) (by dsimp only [BForm.bDepth]; omega) hd
    [.imp A B, A] [B] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.imp A B).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with (hψ | hψ) | hψ
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_left (((BForm.imp A B).bDepth - 1) / h * h) A B).2.2 hgt⟩
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_right (((BForm.imp A B).bDepth - 1) / h * h) A B).2.2 hgt⟩)
    (fun L v hall => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.imp A B).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.imp A B).bDepth ≤ ((BForm.imp A B).bDepth - 1) / h * h := by omega
      have h1 := hall (.imp A B) List.mem_cons_self
      have h2 := hall A (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [evalOnCut] at h1
      simp only [hne, ↓reduceIte, h2] at h1
      exact ⟨B, List.mem_cons_self, by simpa using h1⟩)

/-- Local `AC⁰`-Frege rule `[] ⇒ [compress A, compress (A → B)]`. -/
def ac0CompressImpIntroL {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A B : BForm) (hd : (BForm.imp A B).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[], [compressBForm n h t A, compressBForm n h t (.imp A B)]⟩ } :=
  ac0CompressLocalTaut hh ht (.imp A B) (by dsimp only [BForm.bDepth]; omega) hd
    [] [A, .imp A B] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.imp A B).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with hψ | hψ
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_left (((BForm.imp A B).bDepth - 1) / h * h) A B).2.2 hgt⟩
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩)
    (fun L v _ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.imp A B).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.imp A B).bDepth ≤ ((BForm.imp A B).bDepth - 1) / h * h := by omega
      cases hA : evalOnCut L v (((BForm.imp A B).bDepth - 1) / h * h) A with
      | true => exact ⟨A, List.mem_cons_self, hA⟩
      | false =>
          refine ⟨.imp A B, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          dsimp only [evalOnCut]; simp only [hne, ↓reduceIte, hA]; rfl)

/-- Local `AC⁰`-Frege rule `[compress B] ⇒ [compress (A → B)]`. -/
def ac0CompressImpIntroR {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A B : BForm) (hd : (BForm.imp A B).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[compressBForm n h t B], [compressBForm n h t (.imp A B)]⟩ } :=
  ac0CompressLocalTaut hh ht (.imp A B) (by dsimp only [BForm.bDepth]; omega) hd
    [B] [.imp A B] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.imp A B).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with hψ | hψ
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_right (((BForm.imp A B).bDepth - 1) / h * h) A B).2.2 hgt⟩
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩)
    (fun L v hall => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.imp A B).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.imp A B).bDepth ≤ ((BForm.imp A B).bDepth - 1) / h * h := by omega
      have hB := hall B List.mem_cons_self
      refine ⟨.imp A B, List.mem_cons_self, ?_⟩
      dsimp only [evalOnCut]; simp only [hne, ↓reduceIte, hB, Bool.or_true])

/-- Local `AC⁰`-Frege rule `[compress (¬ A), compress A] ⇒ []`. -/
def ac0CompressNegElim {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A : BForm) (hd : (BForm.neg A).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[compressBForm n h t (.neg A), compressBForm n h t A], []⟩ } :=
  ac0CompressLocalTaut hh ht (.neg A) (by dsimp only [BForm.bDepth]; omega) hd
    [.neg A, A] [] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.neg A).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with hψ | hψ
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          cutLeaves_neg_child (((BForm.neg A).bDepth - 1) / h * h) A hgt⟩)
    (fun L v hall => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.neg A).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.neg A).bDepth ≤ ((BForm.neg A).bDepth - 1) / h * h := by omega
      have h1 := hall (.neg A) List.mem_cons_self
      have h2 := hall A (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [evalOnCut] at h1
      simp only [hne, ↓reduceIte, h2] at h1; cases h1)

/-- Local `AC⁰`-Frege rule `[] ⇒ [compress (¬ A), compress A]`. -/
def ac0CompressNegIntro {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A : BForm) (hd : (BForm.neg A).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[], [compressBForm n h t (.neg A), compressBForm n h t A]⟩ } :=
  ac0CompressLocalTaut hh ht (.neg A) (by dsimp only [BForm.bDepth]; omega) hd
    [] [.neg A, A] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.neg A).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with hψ | hψ
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          cutLeaves_neg_child (((BForm.neg A).bDepth - 1) / h * h) A hgt⟩)
    (fun L v _ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.neg A).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.neg A).bDepth ≤ ((BForm.neg A).bDepth - 1) / h * h := by omega
      cases hA : evalOnCut L v (((BForm.neg A).bDepth - 1) / h * h) A with
      | true => exact ⟨A, List.mem_cons_of_mem _ List.mem_cons_self, hA⟩
      | false =>
          refine ⟨.neg A, List.mem_cons_self, ?_⟩
          dsimp only [evalOnCut]; simp only [hne, ↓reduceIte, hA]; rfl)

/-- Local `AC⁰`-Frege conjunction rules: `[A, B] ⇒ [A ∧ B]`, `[A ∧ B] ⇒ [A]`, `[A ∧ B] ⇒ [B]`. -/
def ac0CompressAndIntro {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A B : BForm) (hd : (BForm.and A B).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[compressBForm n h t A, compressBForm n h t B], [compressBForm n h t (.and A B)]⟩ } :=
  ac0CompressLocalTaut hh ht (.and A B) (by dsimp only [BForm.bDepth]; omega) hd
    [A, B] [.and A B] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.and A B).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with (hψ | hψ) | hψ
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_left (((BForm.and A B).bDepth - 1) / h * h) A B).1 hgt⟩
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_right (((BForm.and A B).bDepth - 1) / h * h) A B).1 hgt⟩
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩)
    (fun L v hall => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.and A B).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.and A B).bDepth ≤ ((BForm.and A B).bDepth - 1) / h * h := by omega
      refine ⟨.and A B, List.mem_cons_self, ?_⟩
      dsimp only [evalOnCut]
      simp only [hne, ↓reduceIte, hall A List.mem_cons_self,
        hall B (List.mem_cons_of_mem _ List.mem_cons_self)]; rfl)

/-- Local `AC⁰`-Frege conjunction elimination `[A ∧ B] ⇒ [A]`. -/
def ac0CompressAndElimL {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A B : BForm) (hd : (BForm.and A B).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[compressBForm n h t (.and A B)], [compressBForm n h t A]⟩ } :=
  ac0CompressLocalTaut hh ht (.and A B) (by dsimp only [BForm.bDepth]; omega) hd
    [.and A B] [A] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.and A B).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with hψ | hψ
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_left (((BForm.and A B).bDepth - 1) / h * h) A B).1 hgt⟩)
    (fun L v hall => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.and A B).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.and A B).bDepth ≤ ((BForm.and A B).bDepth - 1) / h * h := by omega
      have h1 := hall (.and A B) List.mem_cons_self
      dsimp only [evalOnCut] at h1; simp only [hne, ↓reduceIte, Bool.and_eq_true] at h1
      exact ⟨A, List.mem_cons_self, h1.1⟩)

/-- Local `AC⁰`-Frege conjunction elimination `[A ∧ B] ⇒ [B]`. -/
def ac0CompressAndElimR {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A B : BForm) (hd : (BForm.and A B).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[compressBForm n h t (.and A B)], [compressBForm n h t B]⟩ } :=
  ac0CompressLocalTaut hh ht (.and A B) (by dsimp only [BForm.bDepth]; omega) hd
    [.and A B] [B] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.and A B).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with hψ | hψ
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_right (((BForm.and A B).bDepth - 1) / h * h) A B).1 hgt⟩)
    (fun L v hall => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.and A B).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.and A B).bDepth ≤ ((BForm.and A B).bDepth - 1) / h * h := by omega
      have h1 := hall (.and A B) List.mem_cons_self
      dsimp only [evalOnCut] at h1; simp only [hne, ↓reduceIte, Bool.and_eq_true] at h1
      exact ⟨B, List.mem_cons_self, h1.2⟩)

/-- Local `AC⁰`-Frege disjunction introduction `[A] ⇒ [A ∨ B]`. -/
def ac0CompressOrIntroL {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A B : BForm) (hd : (BForm.or A B).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[compressBForm n h t A], [compressBForm n h t (.or A B)]⟩ } :=
  ac0CompressLocalTaut hh ht (.or A B) (by dsimp only [BForm.bDepth]; omega) hd
    [A] [.or A B] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.or A B).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with hψ | hψ
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_left (((BForm.or A B).bDepth - 1) / h * h) A B).2.1 hgt⟩
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩)
    (fun L v hall => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.or A B).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.or A B).bDepth ≤ ((BForm.or A B).bDepth - 1) / h * h := by omega
      refine ⟨.or A B, List.mem_cons_self, ?_⟩
      dsimp only [evalOnCut]; simp only [hne, ↓reduceIte, hall A List.mem_cons_self]; rfl)

/-- Local `AC⁰`-Frege disjunction introduction `[B] ⇒ [A ∨ B]`. -/
def ac0CompressOrIntroR {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A B : BForm) (hd : (BForm.or A B).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[compressBForm n h t B], [compressBForm n h t (.or A B)]⟩ } :=
  ac0CompressLocalTaut hh ht (.or A B) (by dsimp only [BForm.bDepth]; omega) hd
    [B] [.or A B] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.or A B).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with hψ | hψ
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_right (((BForm.or A B).bDepth - 1) / h * h) A B).2.1 hgt⟩
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩)
    (fun L v hall => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.or A B).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.or A B).bDepth ≤ ((BForm.or A B).bDepth - 1) / h * h := by omega
      refine ⟨.or A B, List.mem_cons_self, ?_⟩
      dsimp only [evalOnCut]; simp only [hne, ↓reduceIte, hall B List.mem_cons_self, Bool.or_true])

/-- Local `AC⁰`-Frege disjunction elimination `[A ∨ B] ⇒ [A, B]`. -/
def ac0CompressOrElim {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (A B : BForm) (hd : (BForm.or A B).bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧ bld.steps.length ≤ blockTautSteps h ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[compressBForm n h t (.or A B)], [compressBForm n h t A, compressBForm n h t B]⟩ } :=
  ac0CompressLocalTaut hh ht (.or A B) (by dsimp only [BForm.bDepth]; omega) hd
    [.or A B] [A, B] (by simp) (by simp)
    (fun ψ hψ => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.or A B).bDepth by dsimp only [BForm.bDepth]; omega)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with hψ | hψ | hψ
      · rw [hψ]; exact ⟨Nat.le_refl _, fun _ hu => hu⟩
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_left (((BForm.or A B).bDepth - 1) / h * h) A B).2.1 hgt⟩
      · rw [hψ]; exact ⟨by dsimp only [BForm.bDepth]; omega,
          (cutLeaves_bin_right (((BForm.or A B).bDepth - 1) / h * h) A B).2.1 hgt⟩)
    (fun L v hall => by
      have hgt := stratum_gt hh (show 1 ≤ (BForm.or A B).bDepth by dsimp only [BForm.bDepth]; omega)
      have hne : ¬ (BForm.or A B).bDepth ≤ ((BForm.or A B).bDepth - 1) / h * h := by omega
      have h1 := hall (.or A B) List.mem_cons_self
      dsimp only [evalOnCut] at h1; simp only [hne, ↓reduceIte, Bool.or_eq_true] at h1
      rcases h1 with hA | hB
      · exact ⟨A, List.mem_cons_self, hA⟩
      · exact ⟨B, List.mem_cons_of_mem _ List.mem_cons_self, hB⟩)

/-! ### Compact Sequent Combinators, `FregeAxiom`s, `DAGFregeProof` Simulation & CNF Bridge -/

private theorem compressSeq_depth_le {n h t : Nat} (Γ Δ : List BForm) :
    (⟨Γ.map (compressBForm n h t), Δ.map (compressBForm n h t)⟩ : AC0Sequent n).depth ≤ 2 * t := by
  dsimp only [AC0Sequent.depth]
  exact Nat.max_le.mpr
    ⟨maxDepth_le_of_forall _ _ fun f hf => by
        obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hf; exact compressBForm_depth_le n h t ψ,
     maxDepth_le_of_forall _ _ fun f hf => by
        obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hf; exact compressBForm_depth_le n h t ψ⟩

private theorem compressSeq_size_le {n h t extra : Nat} (Γ Δ : List BForm)
    (hLen : Γ.length + Δ.length ≤ 12) (hD : ∀ ψ ∈ Γ ++ Δ, ψ.bDepth ≤ t * h) :
    (⟨Γ.map (compressBForm n h t), Δ.map (compressBForm n h t)⟩ : AC0Sequent n).size ≤
      blockMaxSz h t extra := by
  dsimp only [AC0Sequent.size, blockMaxSz]
  let B := (compressFactor h) ^ t
  have hL : AC02Formula.size.sumSize (Γ.map (compressBForm n h t)) ≤ Γ.length * B := by
    have h1 := sumSize_le_of_forall (Γ.map (compressBForm n h t)) B fun f hf => by
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hf
      exact compressBForm_size_le n h t ψ (hD ψ (List.mem_append_left _ hψ))
    rwa [List.length_map] at h1
  have hR : AC02Formula.size.sumSize (Δ.map (compressBForm n h t)) ≤ Δ.length * B := by
    have h1 := sumSize_le_of_forall (Δ.map (compressBForm n h t)) B fun f hf => by
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hf
      exact compressBForm_size_le n h t ψ (hD ψ (List.mem_append_right _ hψ))
    rwa [List.length_map] at h1
  have hsum : Γ.length * B + Δ.length * B ≤ (2 ^ h + 12) * B := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right B (Nat.le_trans hLen (Nat.le_add_left 12 (2 ^ h)))
  change _ + _ + 1 ≤ (2 ^ h + 12) * B + extra + 32
  omega

private theorem compressBForm_top (n h t : Nat) : compressBForm n h t .top = .const true := by
  rw [compressBForm_eq_of_le n h (Nat.zero_le t) (Nat.zero_le _)]; rfl

private theorem compressBForm_bot (n h t : Nat) : compressBForm n h t .bot = .const false := by
  rw [compressBForm_eq_of_le n h (Nat.zero_le t) (Nat.zero_le _)]; rfl

private theorem compressBForm_var {n h t : Nat} (v : Fin n) :
    compressBForm n h t (.var v.val) = .var v := by
  rw [compressBForm_eq_of_le n h (Nat.zero_le t) (Nat.zero_le _)]
  dsimp only [compressBForm]
  simp only [v.isLt, ↓reduceDIte]

private theorem steps_len_push {α : Type} {s₁ s₂ : List α} {x : α} (heq : s₂ = s₁ ++ [x]) :
    s₂.length = s₁.length + 1 := by
  rw [heq, List.length_append, List.length_singleton]

private theorem steps_len_splice {n : Nat} {s₁ s₂ : List (AC0FregeStep n)}
    {sub : List (AC0FregeStep n)} {off : Nat} (heq : s₂ = s₁ ++ sub.map (shiftAC0Step off)) :
    s₂.length = s₁.length + sub.length := by
  rw [heq, List.length_append, List.length_map]

private theorem get_mono_push {n : Nat} {s₁ s₂ : List (AC0FregeStep n)} {x : AC0FregeStep n}
    (heq : s₂ = s₁ ++ [x]) {i : Nat} {S : AC0Sequent n}
    (h : ac0FregeGet (ac0FregeRun [] s₁) i = some S) :
    ac0FregeGet (ac0FregeRun [] s₂) i = some S := by
  rw [heq]; exact ac0FregeGet_append_left h

private theorem get_mono_splice {n : Nat} {s₁ s₂ sub : List (AC0FregeStep n)} {off : Nat}
    (heq : s₂ = s₁ ++ sub.map (shiftAC0Step off)) {i : Nat} {S : AC0Sequent n}
    (h : ac0FregeGet (ac0FregeRun [] s₁) i = some S) :
    ac0FregeGet (ac0FregeRun [] s₂) i = some S := by
  rw [heq]; exact ac0FregeGet_append_left h

private def ac0SpliceRule {n h t extra : Nat} {cnf : CNF n}
    (b : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra))
    (sub : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra))
    (hne : sub.steps ≠ []) (hlen : sub.steps.length ≤ blockTautSteps h)
    {S : AC0Sequent n}
    (hlast : ac0FregeGet (ac0FregeRun [] sub.steps) (sub.steps.length - 1) = some S) :
    { p : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × Nat //
      p.1.steps.length ≤ b.steps.length + blockTautSteps h ∧
      (∀ i T, ac0FregeGet (ac0FregeRun [] b.steps) i = some T →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some T) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some S } := by
  have r := ac0BuilderSplice b sub
  have hpos : 0 < sub.steps.length := List.length_pos_of_ne_nil hne
  have hidx : r.1.2 = b.steps.length + (sub.steps.length - 1) := by
    rw [r.2.2.1]; omega
  refine ⟨r.1, ?_, fun i T hT => get_mono_splice r.2.1 hT, ?_⟩
  · have := steps_len_splice r.2.1; omega
  · rw [hidx, r.2.2.2 (sub.steps.length - 1) (by omega), hlast]

private def ac0StructCompressed {n h t extra : Nat} {cnf : CNF n}
    (b : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra))
    (i : Nat) (Γ₁ Δ₁ : List BForm)
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i =
      some ⟨Γ₁.map (compressBForm n h t), Δ₁.map (compressBForm n h t)⟩)
    (Γ₂ Δ₂ : List BForm)
    (hL : ∀ ψ ∈ Γ₁, ψ ∈ Γ₂) (hR : ∀ ψ ∈ Δ₁, ψ ∈ Δ₂)
    (hLen : Γ₂.length + Δ₂.length ≤ 12) (hD : ∀ ψ ∈ Γ₂ ++ Δ₂, ψ.bDepth ≤ t * h) :
    { p : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × Nat //
      p.1.steps.length = b.steps.length + 1 ∧
      p.2 = b.steps.length ∧
      (∀ k T, ac0FregeGet (ac0FregeRun [] b.steps) k = some T →
        ac0FregeGet (ac0FregeRun [] p.1.steps) k = some T) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨Γ₂.map (compressBForm n h t), Δ₂.map (compressBForm n h t)⟩ } := by
  have r := ac0PushStruct b i ⟨Γ₁.map (compressBForm n h t), Δ₁.map (compressBForm n h t)⟩ hi
    (Γ₂.map (compressBForm n h t)) (Δ₂.map (compressBForm n h t))
    (fun f hf => by obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hf; exact List.mem_map_of_mem (hL ψ hψ))
    (fun f hf => by obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hf; exact List.mem_map_of_mem (hR ψ hψ))
    (fun f hf => by obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hf; exact compressBForm_hasNoXor n h t ψ)
    (fun f hf => by obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hf; exact compressBForm_hasNoXor n h t ψ)
    (compressSeq_depth_le Γ₂ Δ₂) (compressSeq_size_le Γ₂ Δ₂ hLen hD)
  exact ⟨r.1, steps_len_push r.2.1, r.2.2.1, fun k T hT => get_mono_push r.2.1 hT, r.2.2.2⟩

private def ac0CutCompressed {n h t extra : Nat} {cnf : CNF n}
    (b : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra))
    (i j : Nat) (φ : BForm) (Γ Δ : List BForm)
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i =
      some ⟨Γ.map (compressBForm n h t), (φ :: Δ).map (compressBForm n h t)⟩)
    (hj : ac0FregeGet (ac0FregeRun [] b.steps) j =
      some ⟨(φ :: Γ).map (compressBForm n h t), Δ.map (compressBForm n h t)⟩)
    (hLen : Γ.length + Δ.length ≤ 12) (hD : ∀ ψ ∈ Γ ++ Δ, ψ.bDepth ≤ t * h) :
    { p : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × Nat //
      p.1.steps.length = b.steps.length + 1 ∧
      p.2 = b.steps.length ∧
      (∀ k T, ac0FregeGet (ac0FregeRun [] b.steps) k = some T →
        ac0FregeGet (ac0FregeRun [] p.1.steps) k = some T) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨Γ.map (compressBForm n h t), Δ.map (compressBForm n h t)⟩ } := by
  have r := ac0PushCut b i j (compressBForm n h t φ)
    (Γ.map (compressBForm n h t)) (Δ.map (compressBForm n h t)) hi hj
    (compressSeq_depth_le Γ Δ) (compressSeq_size_le Γ Δ hLen hD)
  exact ⟨r.1, steps_len_push r.2.1, r.2.2.1, fun k T hT => get_mono_push r.2.1 hT, r.2.2.2⟩

/-- **Derived `AC⁰`-Frege Implication Introduction Combinator (`ac0ImpIntro`):**
From line `i : A :: Γ ⇒ B :: Δ` (over `compressBForm n h t`), derives `Γ ⇒ (A → B) :: Δ` in
`≤ 2 * blockTautSteps h + 5` additional steps. -/
def ac0ImpIntro {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (b : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra))
    (i : Nat) (A B : BForm) (Γ Δ : List BForm)
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i =
      some ⟨(A :: Γ).map (compressBForm n h t), (B :: Δ).map (compressBForm n h t)⟩)
    (hAB : (BForm.imp A B).bDepth ≤ t * h)
    (hLen : Γ.length + Δ.length ≤ 8)
    (hD : ∀ ψ ∈ Γ ++ Δ, ψ.bDepth ≤ t * h) :
    { p : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × Nat //
      p.1.steps ≠ [] ∧
      p.1.steps.length ≤ b.steps.length + 2 * blockTautSteps h + 5 ∧
      p.2 = p.1.steps.length - 1 ∧
      (∀ k T, ac0FregeGet (ac0FregeRun [] b.steps) k = some T →
        ac0FregeGet (ac0FregeRun [] p.1.steps) k = some T) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨Γ.map (compressBForm n h t), (BForm.imp A B :: Δ).map (compressBForm n h t)⟩ } := by
  have hAd : A.bDepth ≤ t * h := by dsimp only [BForm.bDepth] at hAB; omega
  have hBd : B.bDepth ≤ t * h := by dsimp only [BForm.bDepth] at hAB; omega
  have hLrule := ac0CompressImpIntroL (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
    hh ht A B hAB
  have s1 := ac0SpliceRule b hLrule.1 hLrule.2.1 hLrule.2.2.1 hLrule.2.2.2
  have s2 := ac0StructCompressed s1.1.1 s1.1.2 [] [A, .imp A B] s1.2.2.2
    Γ (A :: .imp A B :: Δ)
    (fun _ h => by cases h)
    (fun ψ hψ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ ⊢
      rcases hψ with rfl | rfl <;> simp)
    (by simp; omega)
    (fun ψ hψ => by
      simp only [List.mem_append, List.mem_cons] at hψ
      rcases hψ with h1 | rfl | rfl | h2
      · exact hD ψ (List.mem_append_left _ h1)
      · exact hAd
      · exact hAB
      · exact hD ψ (List.mem_append_right _ h2))
  have hRrule := ac0CompressImpIntroR (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
    hh ht A B hAB
  have s3 := ac0SpliceRule s2.1.1 hRrule.1 hRrule.2.1 hRrule.2.2.1 hRrule.2.2.2
  have s4 := ac0StructCompressed s3.1.1 s3.1.2 [B] [.imp A B] s3.2.2.2
    (B :: A :: Γ) (.imp A B :: Δ)
    (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; exact List.mem_cons_self)
    (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; exact List.mem_cons_self)
    (by simp; omega)
    (fun ψ hψ => by
      simp only [List.mem_append, List.mem_cons] at hψ
      rcases hψ with (rfl | rfl | h1) | (rfl | h2)
      · exact hBd
      · exact hAd
      · exact hD ψ (List.mem_append_left _ h1)
      · exact hAB
      · exact hD ψ (List.mem_append_right _ h2))
  have hi4 := s4.2.2.2.1 _ _ (s3.2.2.1 _ _ (s2.2.2.2.1 _ _ (s1.2.2.1 _ _ hi)))
  have s5 := ac0StructCompressed s4.1.1 i (A :: Γ) (B :: Δ) hi4
    (A :: Γ) (B :: .imp A B :: Δ)
    (fun _ h => h)
    (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | h2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))
    (by simp; omega)
    (fun ψ hψ => by
      simp only [List.mem_append, List.mem_cons] at hψ
      rcases hψ with (rfl | h1) | (rfl | rfl | h2)
      · exact hAd
      · exact hD ψ (List.mem_append_left _ h1)
      · exact hBd
      · exact hAB
      · exact hD ψ (List.mem_append_right _ h2))
  have s6 := ac0CutCompressed s5.1.1 s5.1.2 s4.1.2 B (A :: Γ) (.imp A B :: Δ)
    s5.2.2.2.2 (s5.2.2.2.1 _ _ s4.2.2.2.2)
    (by simp; omega)
    (fun ψ hψ => by
      simp only [List.mem_append, List.mem_cons] at hψ
      rcases hψ with (rfl | h1) | (rfl | h2)
      · exact hAd
      · exact hD ψ (List.mem_append_left _ h1)
      · exact hAB
      · exact hD ψ (List.mem_append_right _ h2))
  have hi2_6 := s6.2.2.2.1 _ _ (s5.2.2.2.1 _ _ (s4.2.2.2.1 _ _ (s3.2.2.1 _ _ s2.2.2.2.2)))
  have s7 := ac0CutCompressed s6.1.1 s2.1.2 s6.1.2 A Γ (.imp A B :: Δ)
    hi2_6 s6.2.2.2.2
    (by simp; omega)
    (fun ψ hψ => by
      simp only [List.mem_append, List.mem_cons] at hψ
      rcases hψ with h1 | (rfl | h2)
      · exact hD ψ (List.mem_append_left _ h1)
      · exact hAB
      · exact hD ψ (List.mem_append_right _ h2))
  have h1 := s1.2.1; have h2 := s2.2.1; have h3 := s3.2.1; have h4 := s4.2.1
  have h5 := s5.2.1; have h6 := s6.2.1; have h7 := s7.2.1
  refine ⟨s7.1, ?_, by omega, by rw [s7.2.2.1]; omega,
    fun k T hT => s7.2.2.2.1 _ _ (s6.2.2.2.1 _ _ (s5.2.2.2.1 _ _ (s4.2.2.2.1 _ _
      (s3.2.2.1 _ _ (s2.2.2.2.1 _ _ (s1.2.2.1 _ _ hT)))))), s7.2.2.2.2⟩
  intro hnil; rw [hnil] at h7; simp at h7

/-- Helper: finish any `AC0FregeBuilder` with `ac0ImpIntro` on the last line into the standard
`ac0DeriveFregeAxiom` return signature. -/
private def ac0FinishImp {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (b : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra))
    (i : Nat) (A B : BForm)
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i =
      some ⟨[A].map (compressBForm n h t), [B].map (compressBForm n h t)⟩)
    (hAB : (BForm.imp A B).bDepth ≤ t * h)
    (hblen : b.steps.length ≤ 7 * blockTautSteps h + 25) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧
      bld.steps.length ≤ 9 * blockTautSteps h + 30 ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[], [compressBForm n h t (.imp A B)]⟩ } := by
  have r := ac0ImpIntro hh ht b i A B [] [] hi hAB (by simp) (fun _ h => by cases h)
  have hlen := r.2.2.1
  refine ⟨r.1.1, r.2.1, by omega, ?_⟩
  rw [← r.2.2.2.1, r.2.2.2.2.2]; rfl

/-- **Complete 13-Schema Hilbert `FregeAxiom` Compiler into `AC⁰`-Frege (`ac0DeriveFregeAxiom`):**
For every `a : FregeAxiom` with `a.formula.bDepth ≤ t * h`, derives
`[] ⇒ [compressBForm n h t a.formula]` at constant depth `≤ 2 * t` in `≤ 9 * blockTautSteps h + 30`
steps. -/
def ac0DeriveFregeAxiom {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (a : FregeAxiom) (hd : a.formula.bDepth ≤ t * h) :
    { bld : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) //
      bld.steps ≠ [] ∧
      bld.steps.length ≤ 9 * blockTautSteps h + 30 ∧
      ac0FregeGet (ac0FregeRun [] bld.steps) (bld.steps.length - 1) =
        some ⟨[], [compressBForm n h t a.formula]⟩ } := by
  let b0 := AC0FregeBuilder.empty cnf (2 * t) (blockMaxSz h t extra)
  have hEmptyLen : b0.steps.length = 0 := rfl
  cases a with
  | axTop =>
      have r1 := b0.push .constTrueR rfl
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
              AC02Formula.depth]; omega)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
              AC02Formula.size, blockMaxSz]; omega)
      have hl1 := steps_len_push r1.2.1
      refine ⟨r1.1.1, by rw [r1.2.1]; simp, by omega, ?_⟩
      have hidx : r1.1.1.steps.length - 1 = r1.1.2 := by rw [hl1, r1.2.2.1]; omega
      rw [hidx, r1.2.2.2]; dsimp only [AC0FregeStep.sequent, FregeAxiom.formula]
      rw [compressBForm_top]
  | axBotE φ =>
      have hφ : φ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have r1 := b0.push .constFalseL rfl
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
              AC02Formula.depth]; omega)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
              AC02Formula.size, blockMaxSz]; omega)
      have h1get : ac0FregeGet (ac0FregeRun [] r1.1.1.steps) r1.1.2 =
          some ⟨([BForm.bot]).map (compressBForm n h t), ([] : List BForm).map (compressBForm n h t)⟩ := by
        rw [r1.2.2.2]; dsimp only [AC0FregeStep.sequent, List.map]; rw [compressBForm_bot]
      have r2 := ac0StructCompressed r1.1.1 r1.1.2 [.bot] [] h1get [.bot] [φ]
        (fun _ h => h) (fun _ h => by cases h) (by simp)
        (fun ψ hψ => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl
          · exact Nat.zero_le _
          · exact hφ)
      have hl1 := steps_len_push r1.2.1; have hl2 := r2.2.1
      exact ac0FinishImp hh ht r2.1.1 r2.1.2 .bot φ r2.2.2.2.2 hd (by omega)
  | axK φ ψ =>
      have hφ : φ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hψ : ψ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hψφ : (BForm.imp ψ φ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have r1 := b0.push (.ax (compressBForm n h t φ)) (compressBForm_hasNoXor n h t φ)
        (compressSeq_depth_le [φ] [φ])
        (compressSeq_size_le [φ] [φ] (by simp)
          (fun u hu => by simp at hu; subst hu; exact hφ))
      have r2 := ac0StructCompressed r1.1.1 r1.1.2 [φ] [φ] r1.2.2.2 [ψ, φ] [φ]
        (fun u hu => by simp at hu; subst hu; simp) (fun _ h => h) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl) | rfl
          · exact hψ
          · exact hφ
          · exact hφ)
      have r3 := ac0ImpIntro hh ht r2.1.1 r2.1.2 ψ φ [φ] [] r2.2.2.2.2 hψφ (by simp)
        (fun u hu => by simp at hu; subst hu; exact hφ)
      have hl1 := steps_len_push r1.2.1; have hl2 := r2.2.1; have hl3 := r3.2.2.1
      exact ac0FinishImp hh ht r3.1.1 r3.1.2 φ (.imp ψ φ) r3.2.2.2.2.2 hd (by omega)
  | axAndEL φ ψ =>
      have hrule := ac0CompressAndElimL (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ ψ (by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega)
      have r1 := ac0SpliceRule b0 hrule.1 hrule.2.1 hrule.2.2.1 hrule.2.2.2
      have hl1 := r1.2.1
      exact ac0FinishImp hh ht r1.1.1 r1.1.2 (.and φ ψ) φ r1.2.2.2 hd (by omega)
  | axAndER φ ψ =>
      have hrule := ac0CompressAndElimR (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ ψ (by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega)
      have r1 := ac0SpliceRule b0 hrule.1 hrule.2.1 hrule.2.2.1 hrule.2.2.2
      have hl1 := r1.2.1
      exact ac0FinishImp hh ht r1.1.1 r1.1.2 (.and φ ψ) ψ r1.2.2.2 hd (by omega)
  | axOrIL φ ψ =>
      have hrule := ac0CompressOrIntroL (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ ψ (by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega)
      have r1 := ac0SpliceRule b0 hrule.1 hrule.2.1 hrule.2.2.1 hrule.2.2.2
      have hl1 := r1.2.1
      exact ac0FinishImp hh ht r1.1.1 r1.1.2 φ (.or φ ψ) r1.2.2.2 hd (by omega)
  | axOrIR φ ψ =>
      have hrule := ac0CompressOrIntroR (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ ψ (by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega)
      have r1 := ac0SpliceRule b0 hrule.1 hrule.2.1 hrule.2.2.1 hrule.2.2.2
      have hl1 := r1.2.1
      exact ac0FinishImp hh ht r1.1.1 r1.1.2 ψ (.or φ ψ) r1.2.2.2 hd (by omega)
  | axAndI φ ψ =>
      have hφ : φ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hψ : ψ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hAnd : (BForm.and φ ψ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hInner : (BForm.imp ψ (.and φ ψ)).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hrule := ac0CompressAndIntro (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ ψ hAnd
      have r1 := ac0SpliceRule b0 hrule.1 hrule.2.1 hrule.2.2.1 hrule.2.2.2
      have r2 := ac0StructCompressed r1.1.1 r1.1.2 [φ, ψ] [.and φ ψ] r1.2.2.2 [ψ, φ] [.and φ ψ]
        (fun u hu => by simp at hu ⊢; tauto) (fun _ h => h) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl) | rfl
          · exact hψ
          · exact hφ
          · exact hAnd)
      have r3 := ac0ImpIntro hh ht r2.1.1 r2.1.2 ψ (.and φ ψ) [φ] [] r2.2.2.2.2 hInner (by simp)
        (fun u hu => by simp at hu; subst hu; exact hφ)
      have hl1 := r1.2.1; have hl2 := r2.2.1; have hl3 := r3.2.2.1
      exact ac0FinishImp hh ht r3.1.1 r3.1.2 φ (.imp ψ (.and φ ψ)) r3.2.2.2.2.2 hd (by omega)
  | axNegE φ =>
      have hφ : φ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hNφ : (BForm.neg φ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hInner : (BForm.imp φ .bot).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hrule := ac0CompressNegElim (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ hNφ
      have r1 := ac0SpliceRule b0 hrule.1 hrule.2.1 hrule.2.2.1 hrule.2.2.2
      have r2 := ac0StructCompressed r1.1.1 r1.1.2 [.neg φ, φ] [] r1.2.2.2 [φ, .neg φ] [.bot]
        (fun u hu => by simp at hu ⊢; tauto) (fun _ h => by cases h) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl) | rfl
          · exact hφ
          · exact hNφ
          · exact Nat.zero_le _)
      have r3 := ac0ImpIntro hh ht r2.1.1 r2.1.2 φ .bot [.neg φ] [] r2.2.2.2.2 hInner (by simp)
        (fun u hu => by simp at hu; subst hu; exact hNφ)
      have hl1 := r1.2.1; have hl2 := r2.2.1; have hl3 := r3.2.2.1
      exact ac0FinishImp hh ht r3.1.1 r3.1.2 (.neg φ) (.imp φ .bot) r3.2.2.2.2.2 hd (by omega)
  | axNegI φ =>
      have hφ : φ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hNφ : (BForm.neg φ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hImp : (BForm.imp φ .bot).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have r1 := b0.push .constFalseL rfl
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
              AC02Formula.depth]; omega)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
              AC02Formula.size, blockMaxSz]; omega)
      have h1get : ac0FregeGet (ac0FregeRun [] r1.1.1.steps) r1.1.2 =
          some ⟨([BForm.bot]).map (compressBForm n h t), ([] : List BForm).map (compressBForm n h t)⟩ := by
        rw [r1.2.2.2]; dsimp only [AC0FregeStep.sequent, List.map]; rw [compressBForm_bot]
      have r2 := ac0StructCompressed r1.1.1 r1.1.2 [.bot] [] h1get
        [.bot, φ, .imp φ .bot] [.neg φ]
        (fun u hu => by obtain rfl := List.mem_singleton.mp hu; exact List.mem_cons_self)
        (fun _ h => by cases h) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl) | rfl
          · exact Nat.zero_le _
          · exact hφ
          · exact hImp
          · exact hNφ)
      have hIE := ac0CompressImpElim (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ .bot hImp
      have r3 := ac0SpliceRule r2.1.1 hIE.1 hIE.2.1 hIE.2.2.1 hIE.2.2.2
      have r4 := ac0StructCompressed r3.1.1 r3.1.2 [.imp φ .bot, φ] [.bot] r3.2.2.2
        [φ, .imp φ .bot] [.bot, .neg φ]
        (fun u hu => by simp at hu ⊢; tauto) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl) | (rfl | rfl)
          · exact hφ
          · exact hImp
          · exact Nat.zero_le _
          · exact hNφ)
      have r5 := ac0CutCompressed r4.1.1 r4.1.2 r2.1.2 .bot [φ, .imp φ .bot] [.neg φ]
        r4.2.2.2.2 (r4.2.2.2.1 _ _ (r3.2.2.1 _ _ r2.2.2.2.2)) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl) | rfl
          · exact hφ
          · exact hImp
          · exact hNφ)
      have hNI := ac0CompressNegIntro (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ hNφ
      have r6 := ac0SpliceRule r5.1.1 hNI.1 hNI.2.1 hNI.2.2.1 hNI.2.2.2
      have r7 := ac0StructCompressed r6.1.1 r6.1.2 [] [.neg φ, φ] r6.2.2.2
        [.imp φ .bot] [φ, .neg φ]
        (fun _ h => by cases h) (fun u hu => by simp at hu ⊢; tauto) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | (rfl | rfl)
          · exact hImp
          · exact hφ
          · exact hNφ)
      have r8 := ac0CutCompressed r7.1.1 r7.1.2 r5.1.2 φ [.imp φ .bot] [.neg φ]
        r7.2.2.2.2 (r7.2.2.2.1 _ _ (r6.2.2.1 _ _ r5.2.2.2.2)) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hImp
          · exact hNφ)
      have hl1 := steps_len_push r1.2.1; have hl2 := r2.2.1; have hl3 := r3.2.1
      have hl4 := r4.2.1; have hl5 := r5.2.1; have hl6 := r6.2.1; have hl7 := r7.2.1
      have hl8 := r8.2.1
      exact ac0FinishImp hh ht r8.1.1 r8.1.2 (.imp φ .bot) (.neg φ) r8.2.2.2.2 hd (by omega)
  | axDNE φ =>
      have hφ : φ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hNφ : (BForm.neg φ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hNNφ : (BForm.neg (.neg φ)).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hNI := ac0CompressNegIntro (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ hNφ
      have r1 := ac0SpliceRule b0 hNI.1 hNI.2.1 hNI.2.2.1 hNI.2.2.2
      have r2 := ac0StructCompressed r1.1.1 r1.1.2 [] [.neg φ, φ] r1.2.2.2
        [.neg (.neg φ)] [.neg φ, φ]
        (fun _ h => by cases h) (fun _ h => h) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | (rfl | rfl)
          · exact hNNφ
          · exact hNφ
          · exact hφ)
      have hNE := ac0CompressNegElim (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht (.neg φ) hNNφ
      have r3 := ac0SpliceRule r2.1.1 hNE.1 hNE.2.1 hNE.2.2.1 hNE.2.2.2
      have r4 := ac0StructCompressed r3.1.1 r3.1.2 [.neg (.neg φ), .neg φ] [] r3.2.2.2
        [.neg φ, .neg (.neg φ)] [φ]
        (fun u hu => by simp at hu ⊢; tauto) (fun _ h => by cases h) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl) | rfl
          · exact hNφ
          · exact hNNφ
          · exact hφ)
      have r5 := ac0CutCompressed r4.1.1 r2.1.2 r4.1.2 (.neg φ) [.neg (.neg φ)] [φ]
        (r4.2.2.2.1 _ _ (r3.2.2.1 _ _ r2.2.2.2.2)) r4.2.2.2.2 (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hNNφ
          · exact hφ)
      have hl1 := r1.2.1; have hl2 := r2.2.1; have hl3 := r3.2.1; have hl4 := r4.2.1; have hl5 := r5.2.1
      exact ac0FinishImp hh ht r5.1.1 r5.1.2 (.neg (.neg φ)) φ r5.2.2.2.2 hd (by omega)
  | axS φ ψ χ =>
      have hφ : φ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hψ : ψ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hχ : χ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hψχ : (BForm.imp ψ χ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hφψ : (BForm.imp φ ψ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hφχ : (BForm.imp φ χ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hA : (BForm.imp φ (.imp ψ χ)).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hBC : (BForm.imp (.imp φ ψ) (.imp φ χ)).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hIE1 := ac0CompressImpElim (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ (.imp ψ χ) hA
      have r1 := ac0SpliceRule b0 hIE1.1 hIE1.2.1 hIE1.2.2.1 hIE1.2.2.2
      have r2 := ac0StructCompressed r1.1.1 r1.1.2 [.imp φ (.imp ψ χ), φ] [.imp ψ χ] r1.2.2.2
        [ψ, φ, .imp φ ψ, .imp φ (.imp ψ χ)] [.imp ψ χ, χ]
        (fun u hu => by simp at hu ⊢; tauto) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl | rfl) | (rfl | rfl)
          · exact hψ
          · exact hφ
          · exact hφψ
          · exact hA
          · exact hψχ
          · exact hχ)
      have hIE2 := ac0CompressImpElim (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht ψ χ hψχ
      have r3 := ac0SpliceRule r2.1.1 hIE2.1 hIE2.2.1 hIE2.2.2.1 hIE2.2.2.2
      have r4 := ac0StructCompressed r3.1.1 r3.1.2 [.imp ψ χ, ψ] [χ] r3.2.2.2
        [.imp ψ χ, ψ, φ, .imp φ ψ, .imp φ (.imp ψ χ)] [χ]
        (fun u hu => by simp at hu ⊢; tauto) (fun _ h => h) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl | rfl | rfl) | rfl
          · exact hψχ
          · exact hψ
          · exact hφ
          · exact hφψ
          · exact hA
          · exact hχ)
      have r5 := ac0CutCompressed r4.1.1 r2.1.2 r4.1.2 (.imp ψ χ)
        [ψ, φ, .imp φ ψ, .imp φ (.imp ψ χ)] [χ]
        (r4.2.2.2.1 _ _ (r3.2.2.1 _ _ r2.2.2.2.2)) r4.2.2.2.2 (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl | rfl) | rfl
          · exact hψ
          · exact hφ
          · exact hφψ
          · exact hA
          · exact hχ)
      have hIE3 := ac0CompressImpElim (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ ψ hφψ
      have r6 := ac0SpliceRule r5.1.1 hIE3.1 hIE3.2.1 hIE3.2.2.1 hIE3.2.2.2
      have r7 := ac0StructCompressed r6.1.1 r6.1.2 [.imp φ ψ, φ] [ψ] r6.2.2.2
        [φ, .imp φ ψ, .imp φ (.imp ψ χ)] [ψ, χ]
        (fun u hu => by simp at hu ⊢; tauto) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl) | (rfl | rfl)
          · exact hφ
          · exact hφψ
          · exact hA
          · exact hψ
          · exact hχ)
      have r8 := ac0CutCompressed r7.1.1 r7.1.2 r5.1.2 ψ [φ, .imp φ ψ, .imp φ (.imp ψ χ)] [χ]
        r7.2.2.2.2 (r7.2.2.2.1 _ _ (r6.2.2.1 _ _ r5.2.2.2.2)) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl) | rfl
          · exact hφ
          · exact hφψ
          · exact hA
          · exact hχ)
      have r9 := ac0ImpIntro hh ht r8.1.1 r8.1.2 φ χ [.imp φ ψ, .imp φ (.imp ψ χ)] []
        r8.2.2.2.2 hφχ (by simp)
        (fun u hu => by simp at hu; rcases hu with rfl | rfl; exact hφψ; exact hA)
      have r10 := ac0ImpIntro hh ht r9.1.1 r9.1.2 (.imp φ ψ) (.imp φ χ) [.imp φ (.imp ψ χ)] []
        r9.2.2.2.2.2 hBC (by simp) (fun u hu => by simp at hu; subst hu; exact hA)
      have hl1 := r1.2.1; have hl2 := r2.2.1; have hl3 := r3.2.1; have hl4 := r4.2.1
      have hl5 := r5.2.1; have hl6 := r6.2.1; have hl7 := r7.2.1; have hl8 := r8.2.1
      have hl9 := r9.2.2.1; have hl10 := r10.2.2.1
      exact ac0FinishImp hh ht r10.1.1 r10.1.2 (.imp φ (.imp ψ χ))
        (.imp (.imp φ ψ) (.imp φ χ)) r10.2.2.2.2.2 hd (by omega)
  | axOrE φ ψ χ =>
      have hφ : φ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hψ : ψ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hχ : χ.bDepth ≤ t * h := by dsimp only [FregeAxiom.formula, BForm.bDepth] at hd; omega
      have hOr : (BForm.or φ ψ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hφχ : (BForm.imp φ χ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hψχ : (BForm.imp ψ χ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hOrχ : (BForm.imp (.or φ ψ) χ).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hMid : (BForm.imp (.imp ψ χ) (.imp (.or φ ψ) χ)).bDepth ≤ t * h := by
        dsimp only [FregeAxiom.formula, BForm.bDepth] at hd ⊢; omega
      have hOE := ac0CompressOrElim (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ ψ hOr
      have r1 := ac0SpliceRule b0 hOE.1 hOE.2.1 hOE.2.2.1 hOE.2.2.2
      have r2 := ac0StructCompressed r1.1.1 r1.1.2 [.or φ ψ] [φ, ψ] r1.2.2.2
        [.or φ ψ, .imp ψ χ, .imp φ χ] [φ, ψ, χ]
        (fun u hu => by obtain rfl := List.mem_singleton.mp hu; exact List.mem_cons_self)
        (fun u hu => by simp at hu ⊢; tauto) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl) | (rfl | rfl | rfl)
          · exact hOr
          · exact hψχ
          · exact hφχ
          · exact hφ
          · exact hψ
          · exact hχ)
      have hIE1 := ac0CompressImpElim (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht φ χ hφχ
      have r3 := ac0SpliceRule r2.1.1 hIE1.1 hIE1.2.1 hIE1.2.2.1 hIE1.2.2.2
      have r4 := ac0StructCompressed r3.1.1 r3.1.2 [.imp φ χ, φ] [χ] r3.2.2.2
        [φ, .or φ ψ, .imp ψ χ, .imp φ χ] [ψ, χ]
        (fun u hu => by simp at hu ⊢; tauto) (fun u hu => by simp at hu ⊢; exact Or.inr hu) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl | rfl) | (rfl | rfl)
          · exact hφ
          · exact hOr
          · exact hψχ
          · exact hφχ
          · exact hψ
          · exact hχ)
      have r5 := ac0CutCompressed r4.1.1 r2.1.2 r4.1.2 φ [.or φ ψ, .imp ψ χ, .imp φ χ] [ψ, χ]
        (r4.2.2.2.1 _ _ (r3.2.2.1 _ _ r2.2.2.2.2)) r4.2.2.2.2 (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl) | (rfl | rfl)
          · exact hOr
          · exact hψχ
          · exact hφχ
          · exact hψ
          · exact hχ)
      have hIE2 := ac0CompressImpElim (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht ψ χ hψχ
      have r6 := ac0SpliceRule r5.1.1 hIE2.1 hIE2.2.1 hIE2.2.2.1 hIE2.2.2.2
      have r7 := ac0StructCompressed r6.1.1 r6.1.2 [.imp ψ χ, ψ] [χ] r6.2.2.2
        [ψ, .or φ ψ, .imp ψ χ, .imp φ χ] [χ]
        (fun u hu => by simp at hu ⊢; tauto) (fun _ h => h) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl | rfl) | rfl
          · exact hψ
          · exact hOr
          · exact hψχ
          · exact hφχ
          · exact hχ)
      have r8 := ac0CutCompressed r7.1.1 r5.1.2 r7.1.2 ψ [.or φ ψ, .imp ψ χ, .imp φ χ] [χ]
        (r7.2.2.2.1 _ _ (r6.2.2.1 _ _ r5.2.2.2.2)) r7.2.2.2.2 (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with (rfl | rfl | rfl) | rfl
          · exact hOr
          · exact hψχ
          · exact hφχ
          · exact hχ)
      have r9 := ac0ImpIntro hh ht r8.1.1 r8.1.2 (.or φ ψ) χ [.imp ψ χ, .imp φ χ] []
        r8.2.2.2.2 hOrχ (by simp)
        (fun u hu => by simp at hu; rcases hu with rfl | rfl; exact hψχ; exact hφχ)
      have r10 := ac0ImpIntro hh ht r9.1.1 r9.1.2 (.imp ψ χ) (.imp (.or φ ψ) χ) [.imp φ χ] []
        r9.2.2.2.2.2 hMid (by simp) (fun u hu => by simp at hu; subst hu; exact hφχ)
      have hl1 := r1.2.1; have hl2 := r2.2.1; have hl3 := r3.2.1; have hl4 := r4.2.1
      have hl5 := r5.2.1; have hl6 := r6.2.1; have hl7 := r7.2.1; have hl8 := r8.2.1
      have hl9 := r9.2.2.1; have hl10 := r10.2.2.1
      exact ac0FinishImp hh ht r10.1.1 r10.1.2 (.imp φ χ)
        (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)) r10.2.2.2.2.2 hd (by omega)

/-- Helper: every line of a `DAGFregeProof` has `bDepth ≤ π.dagMaxDepth`. -/
private theorem dagStep_bDepth_le_dagMaxDepth {φ : BForm} (π : DAGFregeProof φ) :
    ∀ k (hk : k < π.steps.length), (π.steps[k]'hk).formula.bDepth ≤ π.dagMaxDepth := by
  have hfold : ∀ (l : List BForm) (acc : Nat),
      acc ≤ l.foldl (fun a ψ => max a ψ.bDepth) acc ∧
      ∀ ψ ∈ l, ψ.bDepth ≤ l.foldl (fun a ψ => max a ψ.bDepth) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
        intro acc
        have h1 := ih (max acc x.bDepth)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1.1, fun ψ hψ => ?_⟩
        rcases List.mem_cons.mp hψ with rfl | hmem
        · exact Nat.le_trans (Nat.le_max_right _ _) h1.1
        · exact h1.2 ψ hmem
  intro k hk
  have hmem : (π.steps[k]'hk).formula ∈ π.lines :=
    List.mem_map.mpr ⟨π.steps[k]'hk, List.getElem_mem hk, rfl⟩
  exact (hfold π.lines 0).2 _ hmem

/-- Helper: `π.steps.length ≤ π.dagSize` because every `BForm` has `bSize ≥ 1`. -/
private theorem dagSteps_length_le_dagSize {φ : BForm} (π : DAGFregeProof φ) :
    π.steps.length ≤ π.dagSize := by
  have aux : ∀ (l : List BForm), l.length ≤ (l.map BForm.bSize).sum := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := x.bSize_pos; omega
  have h := aux π.lines
  dsimp only [DAGFregeProof.lines] at h
  rw [List.length_map] at h
  exact h

/-- Simulate a valid prefix of `k` lines of `steps : List DAGStep` inside an `AC0FregeBuilder` at
constant depth `≤ 2 * t`. -/
private def ac0SimulateDAGPrefix {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (steps : List DAGStep) (hvalid : DAGStepsValid steps)
    (hDepth : ∀ m (hm : m < steps.length), (steps[m]'hm).formula.bDepth ≤ t * h) :
    ∀ k (hk : k ≤ steps.length),
      { p : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × (Fin k → Nat) //
        p.1.steps.length ≤ k * (9 * blockTautSteps h + 30) ∧
        ∀ m : Fin k,
          ac0FregeGet (ac0FregeRun [] p.1.steps) (p.2 m) =
            some ⟨[], [compressBForm n h t (steps[m.val]'(by omega)).formula]⟩ }
  | 0, _ =>
      ⟨(AC0FregeBuilder.empty cnf (2 * t) (blockMaxSz h t extra), fun m => Fin.elim0 m),
        by simp [AC0FregeBuilder.empty], fun m => Fin.elim0 m⟩
  | k + 1, hk => by
      have prev := ac0SimulateDAGPrefix (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht steps hvalid hDepth k (by omega)
      have hklt : k < steps.length := by omega
      let s := steps[k]'hklt
      have hsD : s.formula.bDepth ≤ t * h := hDepth k hklt
      have hsv : s.isValid ((steps.take k).map DAGStep.formula) = true := hvalid k hklt
      cases hs : s with
      | ax a =>
          have haD : a.formula.bDepth ≤ t * h := by rw [hs] at hsD; exact hsD
          have rAx := ac0DeriveFregeAxiom (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
            hh ht a haD
          have sp := ac0BuilderSplice prev.1.1 rAx.1
          have hpos : 0 < rAx.1.steps.length := List.length_pos_of_ne_nil rAx.2.1
          have hidx : sp.1.2 = prev.1.1.steps.length + (rAx.1.steps.length - 1) := by
            rw [sp.2.2.1]; omega
          have hlast : ac0FregeGet (ac0FregeRun [] sp.1.1.steps) sp.1.2 =
              some ⟨[], [compressBForm n h t a.formula]⟩ := by
            rw [hidx, sp.2.2.2 (rAx.1.steps.length - 1) (by omega), rAx.2.2.2]
          refine ⟨(sp.1.1, fun m => if hm : m.val < k then prev.1.2 ⟨m.val, hm⟩ else sp.1.2), ?_, ?_⟩
          · have h1 := steps_len_splice sp.2.1
            have h2 := prev.2.1; have h3 := rAx.2.2.1
            change sp.1.1.steps.length ≤ (k + 1) * (9 * blockTautSteps h + 30)
            rw [Nat.add_mul, Nat.one_mul]; omega
          · intro m
            by_cases hm : m.val < k
            · simp only [hm, ↓reduceDIte]
              exact get_mono_splice sp.2.1 (prev.2.2 ⟨m.val, hm⟩)
            · have heq : m.val = k := by omega
              simp only [hm, ↓reduceDIte]
              have hstep : steps[m.val]'(by omega) = .ax a := by
                have h1 : steps[m.val]'(by omega) = steps[k]'hklt := by congr 1
                rw [h1]; exact hs
              rw [hstep]; exact hlast
      | mp i j concl =>
          rw [hs] at hsv
          let prevF := (steps.take k).map DAGStep.formula
          have hsv' : (match prevF[i]?, prevF[j]? with
            | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl)
            | _, _ => false) = true := hsv
          cases hi_eq : prevF[i]? with
          | none => rw [hi_eq] at hsv'; cases hsv'
          | some f₁ =>
              cases f₁ with
              | var _ | bot | top | neg _ | and _ _ | or _ _ => rw [hi_eq] at hsv'; cases hsv'
              | imp ant c =>
                  cases hj_eq : prevF[j]? with
                  | none => rw [hi_eq, hj_eq] at hsv'; cases hsv'
                  | some ant' =>
                      rw [hi_eq, hj_eq] at hsv'
                      have hpair := of_decide_eq_true hsv'
                      rw [hpair.2] at hi_eq
                      rw [← hpair.1] at hj_eq
                      have hi_lt : i < k := by
                        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.mp hi_eq
                        dsimp only [prevF] at h1; rw [List.length_map, List.length_take] at h1; omega
                      have hj_lt : j < k := by
                        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.mp hj_eq
                        dsimp only [prevF] at h1; rw [List.length_map, List.length_take] at h1; omega
                      have hf_i : (steps[i]'(by omega)).formula = .imp ant concl := by
                        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hi_eq
                        dsimp only [prevF] at h2
                        simp only [List.getElem_map, List.getElem_take] at h2; exact h2
                      have hf_j : (steps[j]'(by omega)).formula = ant := by
                        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hj_eq
                        dsimp only [prevF] at h2
                        simp only [List.getElem_map, List.getElem_take] at h2; exact h2
                      have hImpD : (BForm.imp ant concl).bDepth ≤ t * h := by
                        rw [← hf_i]; exact hDepth i (by omega)
                      have hAntD : ant.bDepth ≤ t * h := by dsimp only [BForm.bDepth] at hImpD; omega
                      have hConclD : concl.bDepth ≤ t * h := by dsimp only [BForm.bDepth] at hImpD; omega
                      have hpi := prev.2.2 ⟨i, hi_lt⟩
                      rw [hf_i] at hpi
                      have hpj := prev.2.2 ⟨j, hj_lt⟩
                      rw [hf_j] at hpj
                      have hIE := ac0CompressImpElim (n := n) (h := h) (t := t) (extra := extra)
                        (cnf := cnf) hh ht ant concl hImpD
                      have r1 := ac0SpliceRule prev.1.1 hIE.1 hIE.2.1 hIE.2.2.1 hIE.2.2.2
                      have r2 := ac0StructCompressed r1.1.1 r1.1.2 [.imp ant concl, ant] [concl]
                        r1.2.2.2 [.imp ant concl, ant] [concl]
                        (fun _ h => h) (fun _ h => h) (by simp)
                        (fun u hu => by
                          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                          rcases hu with (rfl | rfl) | rfl
                          · exact hImpD
                          · exact hAntD
                          · exact hConclD)
                      have hpi2 := r2.2.2.2.1 _ _ (r1.2.2.1 _ _ hpi)
                      have r3 := ac0StructCompressed r2.1.1 (prev.1.2 ⟨i, hi_lt⟩) [] [.imp ant concl]
                        hpi2 [ant] [.imp ant concl, concl]
                        (fun _ h => by cases h) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
                        (fun u hu => by
                          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                          rcases hu with rfl | (rfl | rfl)
                          · exact hAntD
                          · exact hImpD
                          · exact hConclD)
                      have r4 := ac0CutCompressed r3.1.1 r3.1.2 r2.1.2 (.imp ant concl) [ant] [concl]
                        r3.2.2.2.2 (r3.2.2.2.1 _ _ r2.2.2.2.2) (by simp)
                        (fun u hu => by
                          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                          rcases hu with rfl | rfl
                          · exact hAntD
                          · exact hConclD)
                      have hpj4 := r4.2.2.2.1 _ _ (r3.2.2.2.1 _ _ (r2.2.2.2.1 _ _ (r1.2.2.1 _ _ hpj)))
                      have r5 := ac0StructCompressed r4.1.1 (prev.1.2 ⟨j, hj_lt⟩) [] [ant] hpj4
                        [] [ant, concl]
                        (fun _ h => by cases h) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
                        (fun u hu => by
                          simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                          rcases hu with rfl | rfl
                          · exact hAntD
                          · exact hConclD)
                      have r6 := ac0CutCompressed r5.1.1 r5.1.2 r4.1.2 ant [] [concl]
                        r5.2.2.2.2 (r5.2.2.2.1 _ _ r4.2.2.2.2) (by simp)
                        (fun u hu => by simp at hu; subst hu; exact hConclD)
                      refine ⟨(r6.1.1, fun m => if hm : m.val < k then prev.1.2 ⟨m.val, hm⟩ else r6.1.2),
                        ?_, ?_⟩
                      · have h1 := prev.2.1; have hl1 := r1.2.1; have hl2 := r2.2.1; have hl3 := r3.2.1
                        have hl4 := r4.2.1; have hl5 := r5.2.1; have hl6 := r6.2.1
                        change r6.1.1.steps.length ≤ (k + 1) * (9 * blockTautSteps h + 30)
                        rw [Nat.add_mul, Nat.one_mul]; omega
                      · intro m
                        by_cases hm : m.val < k
                        · simp only [hm, ↓reduceDIte]
                          exact r6.2.2.2.1 _ _ (r5.2.2.2.1 _ _ (r4.2.2.2.1 _ _ (r3.2.2.2.1 _ _
                            (r2.2.2.2.1 _ _ (r1.2.2.1 _ _ (prev.2.2 ⟨m.val, hm⟩))))))
                        · have heq : m.val = k := by omega
                          simp only [hm, ↓reduceDIte]
                          have hstep : steps[m.val]'(by omega) = .mp i j concl := by
                            have h1 : steps[m.val]'(by omega) = steps[k]'hklt := by congr 1
                            rw [h1]; exact hs
                          rw [hstep]; exact r6.2.2.2.2

/-- Derive `[litToAC02 l] ⇒ [compressBForm n h t (litToBForm l)]` inside `AC0FregeBuilder`. -/
private def ac0DeriveLitToCompress {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (b : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra)) (l : Lit n) :
    { p : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × Nat //
      p.1.steps.length ≤ b.steps.length + blockTautSteps h + 3 ∧
      (∀ k T, ac0FregeGet (ac0FregeRun [] b.steps) k = some T →
        ac0FregeGet (ac0FregeRun [] p.1.steps) k = some T) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨[litToAC02 l], [compressBForm n h t (litToBForm l)]⟩ } := by
  have h1th : 1 ≤ t * h := by
    have := Nat.mul_le_mul ht hh; simpa using this
  cases hsign : l.sign with
  | true =>
      have hlit : litToAC02 l = .var l.var := by dsimp only [litToAC02]; rw [hsign]; rfl
      have hbf : litToBForm l = .var l.var.val := by dsimp only [litToBForm]; rw [hsign]; rfl
      have r1 := b.push (.ax (.var l.var)) rfl
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
              AC02Formula.depth]; omega)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
              AC02Formula.size, blockMaxSz]; omega)
      have hl1 := steps_len_push r1.2.1
      refine ⟨r1.1, by omega, fun k T hT => get_mono_push r1.2.1 hT, ?_⟩
      rw [r1.2.2.2, hlit, hbf, compressBForm_var]; rfl
  | false =>
      have hlit : litToAC02 l = .neg (.var l.var) := by dsimp only [litToAC02]; rw [hsign]; rfl
      have hbf : litToBForm l = .neg (.var l.var.val) := by dsimp only [litToBForm]; rw [hsign]; rfl
      have hNI := ac0CompressNegIntro (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht (.var l.var.val) (by dsimp only [BForm.bDepth]; omega)
      have r1 := ac0SpliceRule b hNI.1 hNI.2.1 hNI.2.2.1 hNI.2.2.2
      have r2 := ac0StructCompressed r1.1.1 r1.1.2 [] [.neg (.var l.var.val), .var l.var.val]
        r1.2.2.2 [] [.var l.var.val, .neg (.var l.var.val)]
        (fun _ h => by cases h) (fun u hu => by simp at hu ⊢; tauto) (by simp)
        (fun u hu => by
          simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> (dsimp only [BForm.bDepth]; omega))
      have h2get : ac0FregeGet (ac0FregeRun [] r2.1.1.steps) r2.1.2 =
          some ⟨[], [.var l.var, compressBForm n h t (.neg (.var l.var.val))]⟩ := by
        rw [r2.2.2.2.2]; simp only [List.map, compressBForm_var]
      have r3 := r2.1.1.push (.negL r2.1.2 (.var l.var) [] [compressBForm n h t (.neg (.var l.var.val))])
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at h2get ⊢; rw [h2get]; exact decide_eq_true rfl)
        (by
          dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
          have := compressBForm_depth_le n h t (.neg (.var l.var.val)); omega)
        (by
          dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
          have hsz := compressBForm_size_le n h t (.neg (.var l.var.val))
            (by dsimp only [BForm.bDepth]; omega)
          have hcf := compressFactor_ge_8 h
          have hpow : 1 ≤ (compressFactor h) ^ t := Nat.one_le_pow _ _ (by omega)
          have h12 : 1 * (compressFactor h) ^ t ≤ (2 ^ h + 12) * (compressFactor h) ^ t :=
            Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 1 ≤ 12) (Nat.le_add_left 12 (2 ^ h)))
          dsimp only [blockMaxSz]; omega)
      have hl1 := r1.2.1; have hl2 := r2.2.1; have hl3 := steps_len_push r3.2.1
      refine ⟨r3.1, by omega, fun k T hT => get_mono_push r3.2.1 (r2.2.2.2.1 _ _ (r1.2.2.1 _ _ hT)), ?_⟩
      rw [r3.2.2.2, hlit, hbf]; rfl

private theorem bDepth_mem_le_balOr (xs : List BForm) (x : BForm) (hx : x ∈ xs) :
    x.bDepth ≤ (balOr xs).bDepth := by
  match xs with
  | [] => cases hx
  | [y] =>
      obtain rfl := List.mem_singleton.mp hx
      simp [balOr]
  | y :: z :: rs =>
      have hsp : (y :: z :: rs) = (y :: z :: rs).take ((y :: z :: rs).length / 2) ++
          (y :: z :: rs).drop ((y :: z :: rs).length / 2) := (List.take_append_drop _ _).symm
      rw [balOr.eq_def]; dsimp only [BForm.bDepth]
      have hx' : x ∈ (y :: z :: rs).take ((y :: z :: rs).length / 2) ++
          (y :: z :: rs).drop ((y :: z :: rs).length / 2) := by rwa [← hsp]
      rcases List.mem_append.mp hx' with h1 | h2
      · have := bDepth_mem_le_balOr ((y :: z :: rs).take ((y :: z :: rs).length / 2)) x h1; omega
      · have := bDepth_mem_le_balOr ((y :: z :: rs).drop ((y :: z :: rs).length / 2)) x h2; omega
termination_by xs.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- Derive `[compress φ] ⇒ [compress (balOr ls)]` for any `φ ∈ ls` by strong induction on `ls.length`. -/
private def ac0DeriveBalOrOfMem {n h t extra : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t) :
    ∀ (k : Nat) (ls : List BForm), ls.length ≤ k →
      ∀ (φ : BForm), φ ∈ ls → (balOr ls).bDepth ≤ t * h →
      (b : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra)) →
      { p : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × Nat //
        p.1.steps.length ≤ b.steps.length + ls.length * (blockTautSteps h + 4) + 1 ∧
        (∀ i T, ac0FregeGet (ac0FregeRun [] b.steps) i = some T →
          ac0FregeGet (ac0FregeRun [] p.1.steps) i = some T) ∧
        ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
          some ⟨[compressBForm n h t φ], [compressBForm n h t (balOr ls)]⟩ }
  | 0, [], _, _, hmem, _, _ => False.elim (by cases hmem)
  | 0, _ :: _, hlen, _, _, _, _ => False.elim (by simp at hlen)
  | k + 1, ls, hlen, φ, hmem, hd, b => by
      match ls with
      | [] => exact False.elim (by cases hmem)
      | [ψ] =>
          obtain rfl := List.mem_singleton.mp hmem
          have hbal1 : balOr [φ] = φ := by rw [balOr.eq_def]
          have hψD : φ.bDepth ≤ t * h := by rw [hbal1] at hd; exact hd
          have r1 := b.push (.ax (compressBForm n h t φ)) (compressBForm_hasNoXor n h t φ)
            (compressSeq_depth_le [φ] [φ])
            (compressSeq_size_le [φ] [φ] (by simp)
              (fun u hu => by simp at hu; subst hu; exact hψD))
          have hl1 := steps_len_push r1.2.1
          refine ⟨r1.1, by simp; omega, fun i T hT => get_mono_push r1.2.1 hT, ?_⟩
          rw [hbal1]; exact r1.2.2.2
      | a :: c :: rest =>
          let L := a :: c :: rest
          have hLlen : 2 ≤ L.length := by simp [L]
          let half := L.length / 2
          let L₁ := L.take half
          let L₂ := L.drop half
          have hL1_le : L₁.length ≤ k := by
            dsimp only [L₁, half, L] at hlen ⊢; rw [List.length_take]; simp at hlen ⊢; omega
          have hL2_le : L₂.length ≤ k := by
            dsimp only [L₂, half, L] at hlen ⊢; rw [List.length_drop]; simp at hlen ⊢; omega
          have hBalEq : balOr L = .or (balOr L₁) (balOr L₂) := by
            rw [balOr.eq_def]
          have hOrD : (BForm.or (balOr L₁) (balOr L₂)).bDepth ≤ t * h := by
            rw [← hBalEq]; exact hd
          have hD1 : (balOr L₁).bDepth ≤ t * h := by dsimp only [BForm.bDepth] at hOrD; omega
          have hD2 : (balOr L₂).bDepth ≤ t * h := by dsimp only [BForm.bDepth] at hOrD; omega
          have hsplit : L = L₁ ++ L₂ := (List.take_append_drop half L).symm
          have hmem12 : φ ∈ L₁ ∨ φ ∈ L₂ := by
            have h1 : φ ∈ L₁ ++ L₂ := hsplit ▸ hmem
            exact List.mem_append.mp h1
          have hφD : φ.bDepth ≤ t * h := Nat.le_trans (bDepth_mem_le_balOr L φ hmem) hd
          by_cases hIn1 : φ ∈ L₁
          · have rSub := ac0DeriveBalOrOfMem hh ht k L₁ hL1_le φ hIn1 hD1 b
            have hRule := ac0CompressOrIntroL (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
              hh ht (balOr L₁) (balOr L₂) hOrD
            have r1 := ac0SpliceRule rSub.1.1 hRule.1 hRule.2.1 hRule.2.2.1 hRule.2.2.2
            have r2 := ac0StructCompressed r1.1.1 rSub.1.2 [φ] [balOr L₁]
              (r1.2.2.1 _ _ rSub.2.2.2) [φ] [balOr L₁, .or (balOr L₁) (balOr L₂)]
              (fun _ h => h) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
              (fun u hu => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | (rfl | rfl)
                · exact hφD
                · exact hD1
                · exact hOrD)
            have r3 := ac0StructCompressed r2.1.1 r1.1.2 [balOr L₁] [.or (balOr L₁) (balOr L₂)]
              (r2.2.2.2.1 _ _ r1.2.2.2) [balOr L₁, φ] [.or (balOr L₁) (balOr L₂)]
              (fun u hu => by simp at hu ⊢; exact Or.inl hu) (fun _ h => h) (by simp)
              (fun u hu => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with (rfl | rfl) | rfl
                · exact hD1
                · exact hφD
                · exact hOrD)
            have r4 := ac0CutCompressed r3.1.1 r2.1.2 r3.1.2 (balOr L₁) [φ] [.or (balOr L₁) (balOr L₂)]
              (r3.2.2.2.1 _ _ r2.2.2.2.2) r3.2.2.2.2 (by simp)
              (fun u hu => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl
                · exact hφD
                · exact hOrD)
            refine ⟨r4.1, ?_, fun i T hT => r4.2.2.2.1 _ _ (r3.2.2.2.1 _ _ (r2.2.2.2.1 _ _
              (r1.2.2.1 _ _ (rSub.2.2.1 _ _ hT)))), ?_⟩
            · have hs := rSub.2.1; have hl1 := r1.2.1; have hl2 := r2.2.1
              have hl3 := r3.2.1; have hl4 := r4.2.1
              have hL1lt : L₁.length + 1 ≤ L.length := by
                dsimp only [L₁, half, L]; rw [List.length_take]; simp; omega
              have hmul : (L₁.length + 1) * (blockTautSteps h + 4) ≤
                  L.length * (blockTautSteps h + 4) := Nat.mul_le_mul_right _ hL1lt
              rw [Nat.add_mul, Nat.one_mul] at hmul
              change r4.1.1.steps.length ≤ b.steps.length + L.length * (blockTautSteps h + 4) + 1
              omega
            · rw [r4.2.2.2.2, ← hBalEq]; rfl
          · have hIn2 : φ ∈ L₂ := hmem12.resolve_left hIn1
            have rSub := ac0DeriveBalOrOfMem hh ht k L₂ hL2_le φ hIn2 hD2 b
            have hRule := ac0CompressOrIntroR (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
              hh ht (balOr L₁) (balOr L₂) hOrD
            have r1 := ac0SpliceRule rSub.1.1 hRule.1 hRule.2.1 hRule.2.2.1 hRule.2.2.2
            have r2 := ac0StructCompressed r1.1.1 rSub.1.2 [φ] [balOr L₂]
              (r1.2.2.1 _ _ rSub.2.2.2) [φ] [balOr L₂, .or (balOr L₁) (balOr L₂)]
              (fun _ h => h) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
              (fun u hu => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | (rfl | rfl)
                · exact hφD
                · exact hD2
                · exact hOrD)
            have r3 := ac0StructCompressed r2.1.1 r1.1.2 [balOr L₂] [.or (balOr L₁) (balOr L₂)]
              (r2.2.2.2.1 _ _ r1.2.2.2) [balOr L₂, φ] [.or (balOr L₁) (balOr L₂)]
              (fun u hu => by simp at hu ⊢; exact Or.inl hu) (fun _ h => h) (by simp)
              (fun u hu => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with (rfl | rfl) | rfl
                · exact hD2
                · exact hφD
                · exact hOrD)
            have r4 := ac0CutCompressed r3.1.1 r2.1.2 r3.1.2 (balOr L₂) [φ] [.or (balOr L₁) (balOr L₂)]
              (r3.2.2.2.1 _ _ r2.2.2.2.2) r3.2.2.2.2 (by simp)
              (fun u hu => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl
                · exact hφD
                · exact hOrD)
            refine ⟨r4.1, ?_, fun i T hT => r4.2.2.2.1 _ _ (r3.2.2.2.1 _ _ (r2.2.2.2.1 _ _
              (r1.2.2.1 _ _ (rSub.2.2.1 _ _ hT)))), ?_⟩
            · have hs := rSub.2.1; have hl1 := r1.2.1; have hl2 := r2.2.1
              have hl3 := r3.2.1; have hl4 := r4.2.1
              have hL2lt : L₂.length + 1 ≤ L.length := by
                dsimp only [L₂, half, L]; rw [List.length_drop]; simp; omega
              have hmul : (L₂.length + 1) * (blockTautSteps h + 4) ≤
                  L.length * (blockTautSteps h + 4) := Nat.mul_le_mul_right _ hL2lt
              rw [Nat.add_mul, Nat.one_mul] at hmul
              change r4.1.1.steps.length ≤ b.steps.length + L.length * (blockTautSteps h + 4) + 1
              omega
            · rw [r4.2.2.2.2, ← hBalEq]; rfl

/-- Derive `[] ⇒ [compressBForm n h t (clauseToBalBForm C)]` from hypothesis `C ∈ cnf` (`C.length ≤ W`,
`2 * W + 4 ≤ extra`). -/
private def ac0DeriveClauseToBal {n h t extra W : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (hExtra : 2 * W + 4 ≤ extra)
    (C : Clause n) (hC : C ∈ cnf) (hCW : C.length ≤ W) (hCD : (clauseToBalBForm C).bDepth ≤ t * h)
    (b : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra)) :
    { p : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × Nat //
      p.1.steps.length ≤ b.steps.length + (W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 6 ∧
      (∀ i T, ac0FregeGet (ac0FregeRun [] b.steps) i = some T →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some T) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨[], [compressBForm n h t (clauseToBalBForm C)]⟩ } := by
  let target := compressBForm n h t (clauseToBalBForm C)
  have hTD : target.depth ≤ 2 * t := compressBForm_depth_le n h t _
  have hTNX : target.hasNoXor = true := compressBForm_hasNoXor n h t _
  have hTSz : target.size ≤ (compressFactor h) ^ t := compressBForm_size_le n h t _ hCD
  have hCF := compressFactor_ge_8 h
  have hBpos : 1 ≤ (compressFactor h) ^ t := Nat.one_le_pow _ _ (by omega)
  have h12B : 4 * (compressFactor h) ^ t ≤ (2 ^ h + 12) * (compressFactor h) ^ t :=
    Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 4 ≤ 12) (Nat.le_add_left 12 (2 ^ h)))
  have hLitD : ∀ l : Lit n, (litToAC02 l).depth ≤ 2 * t := fun l => by
    have := PNP.AC02FregeWRPBarrier.litToAC02_depth l; omega
  have hLitNX : ∀ l : Lit n, (litToAC02 l).hasNoXor = true := fun l => by
    dsimp only [litToAC02]; cases l.sign <;> rfl
  have hLitSz : ∀ l : Lit n, (litToAC02 l).size ≤ 2 := fun l => by
    dsimp only [litToAC02]; cases l.sign <;> simp [AC02Formula.size]
  -- Derive `[litToAC02 l] ⇒ [target]` for every `l` in any sublist `ls` of `C`.
  have hBuildList : ∀ (ls : List (Lit n)), (∀ l ∈ ls, l ∈ C) →
      ∀ (b0 : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra)),
      { q : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × List Nat //
        q.1.steps.length ≤ b0.steps.length + ls.length * ((W + 1) * (blockTautSteps h + 8) + 8) ∧
        q.2.length = ls.length ∧
        (∀ i T, ac0FregeGet (ac0FregeRun [] b0.steps) i = some T →
          ac0FregeGet (ac0FregeRun [] q.1.steps) i = some T) ∧
        ∀ p ∈ q.2.zip (ls.map litToAC02),
          ac0FregeGet (ac0FregeRun [] q.1.steps) p.1 = some ⟨[p.2], [target]⟩ } := by
    intro ls
    induction ls with
    | nil =>
        intro _ b0
        exact ⟨(b0, []), by simp, rfl, fun _ _ h => h, fun _ h => by cases h⟩
    | cons l rest ih =>
        intro hsub b0
        have hlC : l ∈ C := hsub l List.mem_cons_self
        have r1 := ac0DeriveLitToCompress hh ht b0 l
        have r2 := ac0DeriveBalOrOfMem hh ht (C.map litToBForm).length (C.map litToBForm)
          (Nat.le_refl _) (litToBForm l) (List.mem_map_of_mem hlC) hCD r1.1.1
        have hlenC : (C.map litToBForm).length = C.length := List.length_map _
        have hLbfD : (litToBForm l).bDepth ≤ t * h := by
          have := PNP.FregeTreeAndLogDepth.bDepth_litToBForm_le l
          have : 1 ≤ t * h := by have := Nat.mul_le_mul ht hh; simpa using this
          omega
        have hLbfSz : (compressBForm n h t (litToBForm l)).size ≤ (compressFactor h) ^ t :=
          compressBForm_size_le n h t _ hLbfD
        have r3 := ac0PushStruct r2.1.1 r1.1.2 ⟨[litToAC02 l], [compressBForm n h t (litToBForm l)]⟩
          (r2.2.2.1 _ _ r1.2.2.2) [litToAC02 l] [compressBForm n h t (litToBForm l), target]
          (fun _ h => h) (fun f hf => by simp at hf ⊢; exact Or.inl hf)
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hLitNX l)
          (fun f hf => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl
            · exact compressBForm_hasNoXor n h t _
            · exact hTNX)
          (by
            dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
            have := hLitD l; have := compressBForm_depth_le n h t (litToBForm l); omega)
          (by
            dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, blockMaxSz]
            have := hLitSz l; omega)
        have r4 := ac0PushStruct r3.1.1 r2.1.2
          ⟨[compressBForm n h t (litToBForm l)], [target]⟩ (get_mono_push r3.2.1 r2.2.2.2)
          [compressBForm n h t (litToBForm l), litToAC02 l] [target]
          (fun f hf => by simp at hf ⊢; exact Or.inl hf) (fun _ h => h)
          (fun f hf => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl
            · exact compressBForm_hasNoXor n h t _
            · exact hLitNX l)
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hTNX)
          (by
            dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
            have := hLitD l; have := compressBForm_depth_le n h t (litToBForm l); omega)
          (by
            dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, blockMaxSz]
            have := hLitSz l; omega)
        have r5 := ac0PushCut r4.1.1 r3.1.2 r4.1.2 (compressBForm n h t (litToBForm l))
          [litToAC02 l] [target] (get_mono_push r4.2.1 r3.2.2.2) r4.2.2.2
          (by
            dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
            have := hLitD l; omega)
          (by
            dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, blockMaxSz]
            have := hLitSz l; omega)
        have rRest := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) r5.1.1
        refine ⟨(rRest.1.1, r5.1.2 :: rRest.1.2), ?_, by simp [rRest.2.2.1], ?_, ?_⟩
        · have hl1 := r1.2.1
          have hl2 : r2.1.1.steps.length ≤ r1.1.1.steps.length + C.length * (blockTautSteps h + 4) + 1 := by
            simpa [List.length_map] using r2.2.1
          have hl3 := steps_len_push r3.2.1; have hl4 := steps_len_push r4.2.1
          have hl5 := steps_len_push r5.2.1; have hlr := rRest.2.1
          have hCmul : C.length * (blockTautSteps h + 4) ≤ W * (blockTautSteps h + 4) :=
            Nat.mul_le_mul_right _ hCW
          have hWmul : W * (blockTautSteps h + 4) + (blockTautSteps h + 4) ≤
              (W + 1) * (blockTautSteps h + 8) := by
            rw [Nat.add_mul, Nat.one_mul]
            have := Nat.mul_le_mul_left W (show blockTautSteps h + 4 ≤ blockTautSteps h + 8 by omega)
            omega
          have hstep5 : r5.1.1.steps.length ≤ b0.steps.length + ((W + 1) * (blockTautSteps h + 8) + 8) := by
            omega
          change rRest.1.1.steps.length ≤
            b0.steps.length + (l :: rest).length * ((W + 1) * (blockTautSteps h + 8) + 8)
          rw [List.length_cons, Nat.add_mul rest.length 1 ((W + 1) * (blockTautSteps h + 8) + 8),
            Nat.one_mul]
          omega
        · intro i T hT
          exact rRest.2.2.2.1 _ _ (get_mono_push r5.2.1 (get_mono_push r4.2.1
            (get_mono_push r3.2.1 (r2.2.2.1 _ _ (r1.2.2.1 _ _ hT)))))
        · intro p hp
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | htail
          · exact rRest.2.2.2.1 _ _ r5.2.2.2
          · exact rRest.2.2.2.2 p htail
  have rAll := hBuildList C (fun _ h => h) b
  have hClSz : (clauseToAC02 C).size ≤ 1 + 2 * W := by
    dsimp only [clauseToAC02, AC02Formula.size]
    have h1 := sumSize_le_of_forall (C.map litToAC02) 2 fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact hLitSz l
    rw [List.length_map] at h1; omega
  have hClD : (clauseToAC02 C).depth ≤ 2 * t := by
    have := PNP.AC02FregeWRPBarrier.clauseToAC02_depth C; omega
  have rOrL := rAll.1.1.push (.orL rAll.1.2 (C.map litToAC02) [] [target])
    (by
      dsimp only [AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, List.all_eq_true, List.length_map]
      refine ⟨⟨⟨decide_eq_true rAll.2.2.1, fun _ h => by cases h⟩,
        fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hTNX⟩, fun p hp => ?_⟩
      have hget := rAll.2.2.2.2 p hp
      dsimp only [ac0FregeGet] at hget; rw [hget]; exact decide_eq_true rfl)
    (by
      change max (max (clauseToAC02 C).depth 0) (max target.depth 0) ≤ 2 * t; omega)
    (by
      change ((clauseToAC02 C).size + 0) + (target.size + 0) + 1 ≤ blockMaxSz h t extra
      dsimp only [blockMaxSz]; omega)
  have rHyp := rOrL.1.1.push (.hyp C) (decide_eq_true hC)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, blockMaxSz]; omega)
  have rHypW := ac0PushStruct rHyp.1.1 rHyp.1.2 ⟨[], [clauseToAC02 C]⟩ rHyp.2.2.2
    [] [clauseToAC02 C, target]
    (fun _ h => by cases h) (fun f hf => by simp at hf ⊢; exact Or.inl hf)
    (fun _ h => by cases h)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · dsimp only [clauseToAC02]
        rw [ac02_hasNoXor_orList, List.all_eq_true]; intro g hg
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg; exact hLitNX l
      · exact hTNX)
    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, blockMaxSz]; omega)
  have rCut := ac0PushCut rHypW.1.1 rHypW.1.2 rOrL.1.2 (clauseToAC02 C) [] [target]
    rHypW.2.2.2 (get_mono_push rHypW.2.1 (get_mono_push rHyp.2.1 rOrL.2.2.2))
    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, blockMaxSz]; omega)
  refine ⟨rCut.1, ?_, fun i T hT => get_mono_push rCut.2.1 (get_mono_push rHypW.2.1
    (get_mono_push rHyp.2.1 (get_mono_push rOrL.2.1 (rAll.2.2.2.1 _ _ hT)))), rCut.2.2.2⟩
  have h1 := rAll.2.1; have h2 := steps_len_push rOrL.2.1; have h3 := steps_len_push rHyp.2.1
  have h4 := steps_len_push rHypW.2.1; have h5 := steps_len_push rCut.2.1
  have hCm : C.length * ((W + 1) * (blockTautSteps h + 8) + 8) ≤
      (W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Derive `[] ⇒ [compressBForm n h t tr.toForm]` for any `BalTree` whose leaves are clauses in `cnf`. -/
private def ac0DeriveBalTree {n h t extra W : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (hExtra : 2 * W + 4 ≤ extra) (hW : ∀ C ∈ cnf, C.length ≤ W) :
    ∀ (tr : BalTree),
      (∀ φ ∈ tr.leaves, φ ∈ cnf.map clauseToBalBForm) →
      tr.toForm.bDepth ≤ t * h →
      (b : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra)) →
      { p : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × Nat //
        p.1.steps.length ≤ b.steps.length + tr.toForm.bSize *
          ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 12) ∧
        (∀ i T, ac0FregeGet (ac0FregeRun [] b.steps) i = some T →
          ac0FregeGet (ac0FregeRun [] p.1.steps) i = some T) ∧
        ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
          some ⟨[], [compressBForm n h t tr.toForm]⟩ }
  | .leaf φ, hsub, hd, b => by
      have hmem : φ ∈ cnf.map clauseToBalBForm := hsub φ List.mem_cons_self
      -- Computably locate `C ∈ cnf` with `clauseToBalBForm C = φ` via `List.find?`
      have hfind : ∃ C ∈ cnf, clauseToBalBForm C = φ := by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hmem; exact ⟨C, hC, rfl⟩
      match hf : cnf.find? (fun C => decide (clauseToBalBForm C = φ)) with
      | none =>
          exfalso; obtain ⟨C, hC, hEq⟩ := hfind
          have := List.find?_eq_none.mp hf C hC
          simp [hEq] at this
      | some C =>
          have hC : C ∈ cnf := List.mem_of_find?_eq_some hf
          have hEq : clauseToBalBForm C = φ :=
            of_decide_eq_true (List.find?_some (p := fun C => decide (clauseToBalBForm C = φ)) hf)
          have r := ac0DeriveClauseToBal hh ht hExtra C hC (hW C hC) (hEq ▸ hd) b
          refine ⟨r.1, ?_, r.2.2.1, ?_⟩
          · have h1 := r.2.1; have hpos := φ.bSize_pos
            have hmul : 1 * ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 12) ≤
                φ.bSize * ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 12) :=
              Nat.mul_le_mul_right _ hpos
            dsimp only [BalTree.toForm]; rw [Nat.one_mul] at hmul; omega
          · rw [r.2.2.2, hEq]; rfl
  | .node l r, hsub, hd, b => by
      have hLD : l.toForm.bDepth ≤ t * h := by dsimp only [BalTree.toForm, BForm.bDepth] at hd; omega
      have hRD : r.toForm.bDepth ≤ t * h := by dsimp only [BalTree.toForm, BForm.bDepth] at hd; omega
      have rl := ac0DeriveBalTree hh ht hExtra hW l
        (fun ψ hψ => hsub ψ (List.mem_append_left _ hψ)) hLD b
      have rr := ac0DeriveBalTree hh ht hExtra hW r
        (fun ψ hψ => hsub ψ (List.mem_append_right _ hψ)) hRD rl.1.1
      have hRule := ac0CompressAndIntro (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht l.toForm r.toForm hd
      have s1 := ac0SpliceRule rr.1.1 hRule.1 hRule.2.1 hRule.2.2.1 hRule.2.2.2
      have s2 := ac0StructCompressed s1.1.1 rl.1.2 [] [l.toForm]
        (s1.2.2.1 _ _ (rr.2.2.1 _ _ rl.2.2.2)) [r.toForm] [l.toForm, .and l.toForm r.toForm]
        (fun _ h => by cases h) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | (rfl | rfl)
          · exact hRD
          · exact hLD
          · exact hd)
      have s3 := ac0CutCompressed s2.1.1 s2.1.2 s1.1.2 l.toForm [r.toForm] [.and l.toForm r.toForm]
        s2.2.2.2.2 (s2.2.2.2.1 _ _ s1.2.2.2) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hRD
          · exact hd)
      have s4 := ac0StructCompressed s3.1.1 rr.1.2 [] [r.toForm]
        (s3.2.2.2.1 _ _ (s2.2.2.2.1 _ _ (s1.2.2.1 _ _ rr.2.2.2))) [] [r.toForm, .and l.toForm r.toForm]
        (fun _ h => by cases h) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
        (fun u hu => by
          simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hRD
          · exact hd)
      have s5 := ac0CutCompressed s4.1.1 s4.1.2 s3.1.2 r.toForm [] [.and l.toForm r.toForm]
        s4.2.2.2.2 (s4.2.2.2.1 _ _ s3.2.2.2.2) (by simp)
        (fun u hu => by simp at hu; subst hu; exact hd)
      refine ⟨s5.1, ?_, fun i T hT => s5.2.2.2.1 _ _ (s4.2.2.2.1 _ _ (s3.2.2.2.1 _ _
        (s2.2.2.2.1 _ _ (s1.2.2.1 _ _ (rr.2.2.1 _ _ (rl.2.2.1 _ _ hT)))))), s5.2.2.2.2⟩
      let K := (W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 12
      have h1 : rl.1.1.steps.length ≤ b.steps.length + l.toForm.bSize * K := rl.2.1
      have h2 : rr.1.1.steps.length ≤ rl.1.1.steps.length + r.toForm.bSize * K := rr.2.1
      have hs1 := s1.2.1; have hs2 := s2.2.1
      have hs3 := s3.2.1; have hs4 := s4.2.1; have hs5 := s5.2.1
      have hK : blockTautSteps h + 4 ≤ K := by
        dsimp only [K]
        have : 1 * (1 * (blockTautSteps h + 8) + 8) ≤ (W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 8)
        omega
      have hexp : (l.toForm.bSize + r.toForm.bSize + 1) * K =
          l.toForm.bSize * K + r.toForm.bSize * K + K := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      change s5.1.1.steps.length ≤ b.steps.length + (l.toForm.bSize + r.toForm.bSize + 1) * K
      omega

/-- Derive `[] ⇒ [compressBForm n h t (forestForm F)]` for any `BalForest` whose leaves are clauses
in `cnf`. -/
private def ac0DeriveBalForest {n h t extra W : Nat} {cnf : CNF n} (hh : 1 ≤ h) (ht : 1 ≤ t)
    (hExtra : 2 * W + 4 ≤ extra) (hW : ∀ C ∈ cnf, C.length ≤ W) :
    ∀ (F : BalForest),
      (∀ φ ∈ forestLeaves F, φ ∈ cnf.map clauseToBalBForm) →
      (forestForm F).bDepth ≤ t * h →
      (b : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra)) →
      { p : AC0FregeBuilder cnf (2 * t) (blockMaxSz h t extra) × Nat //
        p.1.steps.length ≤ b.steps.length + (forestForm F).bSize *
          ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 12) ∧
        (∀ i T, ac0FregeGet (ac0FregeRun [] b.steps) i = some T →
          ac0FregeGet (ac0FregeRun [] p.1.steps) i = some T) ∧
        ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
          some ⟨[], [compressBForm n h t (forestForm F)]⟩ }
  | [], _, _, b => by
      have r1 := b.push .constTrueR rfl
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
              AC02Formula.depth]; omega)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
              AC02Formula.size, blockMaxSz]; omega)
      have hl1 := steps_len_push r1.2.1
      refine ⟨r1.1, ?_, fun i T hT => get_mono_push r1.2.1 hT, ?_⟩
      · dsimp only [forestForm, BForm.bSize]; rw [Nat.one_mul]; omega
      · rw [r1.2.2.2]; dsimp only [AC0FregeStep.sequent, forestForm]; rw [compressBForm_top]
  | none :: rest, hsub, hd, b =>
      ac0DeriveBalForest hh ht hExtra hW rest hsub hd b
  | some tr :: rest, hsub, hd, b => by
      have hTD : tr.toForm.bDepth ≤ t * h := by dsimp only [forestForm, BForm.bDepth] at hd; omega
      have hRD : (forestForm rest).bDepth ≤ t * h := by dsimp only [forestForm, BForm.bDepth] at hd; omega
      have rt := ac0DeriveBalTree hh ht hExtra hW tr
        (fun ψ hψ => hsub ψ (List.mem_append_left _ hψ)) hTD b
      have rr := ac0DeriveBalForest hh ht hExtra hW rest
        (fun ψ hψ => hsub ψ (List.mem_append_right _ hψ)) hRD rt.1.1
      have hRule := ac0CompressAndIntro (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
        hh ht tr.toForm (forestForm rest) hd
      have s1 := ac0SpliceRule rr.1.1 hRule.1 hRule.2.1 hRule.2.2.1 hRule.2.2.2
      have s2 := ac0StructCompressed s1.1.1 rt.1.2 [] [tr.toForm]
        (s1.2.2.1 _ _ (rr.2.2.1 _ _ rt.2.2.2)) [forestForm rest]
        [tr.toForm, .and tr.toForm (forestForm rest)]
        (fun _ h => by cases h) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | (rfl | rfl)
          · exact hRD
          · exact hTD
          · exact hd)
      have s3 := ac0CutCompressed s2.1.1 s2.1.2 s1.1.2 tr.toForm [forestForm rest]
        [.and tr.toForm (forestForm rest)]
        s2.2.2.2.2 (s2.2.2.2.1 _ _ s1.2.2.2) (by simp)
        (fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hRD
          · exact hd)
      have s4 := ac0StructCompressed s3.1.1 rr.1.2 [] [forestForm rest]
        (s3.2.2.2.1 _ _ (s2.2.2.2.1 _ _ (s1.2.2.1 _ _ rr.2.2.2))) []
        [forestForm rest, .and tr.toForm (forestForm rest)]
        (fun _ h => by cases h) (fun u hu => by simp at hu ⊢; exact Or.inl hu) (by simp)
        (fun u hu => by
          simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hRD
          · exact hd)
      have s5 := ac0CutCompressed s4.1.1 s4.1.2 s3.1.2 (forestForm rest) []
        [.and tr.toForm (forestForm rest)]
        s4.2.2.2.2 (s4.2.2.2.1 _ _ s3.2.2.2.2) (by simp)
        (fun u hu => by simp at hu; subst hu; exact hd)
      refine ⟨s5.1, ?_, fun i T hT => s5.2.2.2.1 _ _ (s4.2.2.2.1 _ _ (s3.2.2.2.1 _ _
        (s2.2.2.2.1 _ _ (s1.2.2.1 _ _ (rr.2.2.1 _ _ (rt.2.2.1 _ _ hT)))))), s5.2.2.2.2⟩
      let K := (W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 12
      have h1 : rt.1.1.steps.length ≤ b.steps.length + tr.toForm.bSize * K := rt.2.1
      have h2 : rr.1.1.steps.length ≤ rt.1.1.steps.length + (forestForm rest).bSize * K := rr.2.1
      have hs1 := s1.2.1; have hs2 := s2.2.1
      have hs3 := s3.2.1; have hs4 := s4.2.1; have hs5 := s5.2.1
      have hK : blockTautSteps h + 4 ≤ K := by
        dsimp only [K]
        have : 1 * (1 * (blockTautSteps h + 8) + 8) ≤ (W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 8)
        omega
      have hexp : (tr.toForm.bSize + (forestForm rest).bSize + 1) * K =
          tr.toForm.bSize * K + (forestForm rest).bSize * K + K := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      change s5.1.1.steps.length ≤ b.steps.length + (tr.toForm.bSize + (forestForm rest).bSize + 1) * K
      omega

/-- **Main Depth-Compression Theorem (`ac0Frege_of_dagFrege_depth_bounded`):**
Every `DAGFregeProof (.neg (cnfToBalBForm cnf))` whose maximum formula depth satisfies
`π.dagMaxDepth ≤ t * h` (`1 ≤ h`, `1 ≤ t`) over a `W`-CNF (`∀ C ∈ cnf, C.length ≤ W`) compiles
into an explicit constant-depth pure `AC⁰`-Frege refutation `π' : AC0FregeRefutation cnf (2 * t)`
of symbol size bounded explicitly in terms of `π.dagSize`, `W`, `h`, and `t`. -/
def ac0Frege_of_dagFrege_depth_bounded {n h t W : Nat} {cnf : CNF n}
    (hh : 1 ≤ h) (ht : 1 ≤ t) (hW : ∀ C ∈ cnf, C.length ≤ W)
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (hD : π.dagMaxDepth ≤ t * h) :
    { π' : AC0FregeRefutation cnf (2 * t) //
      π'.symbolSize ≤
        (π.dagSize * ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 9 * blockTautSteps h + 42) +
          blockTautSteps h + 10) *
        blockMaxSz h t (2 * W + 4) + 1 } := by
  let extra := 2 * W + 4
  have hStepsD : ∀ m (hm : m < π.steps.length), (π.steps[m]'hm).formula.bDepth ≤ t * h :=
    fun m hm => Nat.le_trans (dagStep_bDepth_le_dagMaxDepth π m hm) hD
  have hSim := ac0SimulateDAGPrefix (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
    hh ht π.steps π.valid hStepsD π.steps.length (Nat.le_refl _)
  have hPos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let lastIdx : Fin π.steps.length := ⟨π.steps.length - 1, by omega⟩
  have hLastForm : (π.steps[lastIdx.val]'lastIdx.isLt).formula = .neg (cnfToBalBForm cnf) := by
    have h1 := List.getLast_eq_getElem π.nonempty
    rw [← h1]; exact π.concl_eq
  have hNegLine := hSim.2.2 lastIdx
  rw [hLastForm] at hNegLine
  have hNegD : (BForm.neg (cnfToBalBForm cnf)).bDepth ≤ t * h := by
    rw [← hLastForm]; exact hStepsD lastIdx.val lastIdx.isLt
  have hCnfD : (cnfToBalBForm cnf).bDepth ≤ t * h := by dsimp only [BForm.bDepth] at hNegD; omega
  have hCnfSz : (cnfToBalBForm cnf).bSize ≤ π.dagSize := by
    have h1 := π.line_bSize_le_dagSize (k := lastIdx.val) lastIdx.isLt
    rw [hLastForm] at h1; dsimp only [BForm.bSize] at h1; omega
  have hInv := (balAndForest_invariants (cnf.map clauseToBalBForm)).2.2.2.2
  have hFor := ac0DeriveBalForest hh ht (Nat.le_refl extra) hW
    (balAndForest (cnf.map clauseToBalBForm)) (fun φ hφ => (hInv φ).mp hφ) hCnfD hSim.1.1
  have hNE := ac0CompressNegElim (n := n) (h := h) (t := t) (extra := extra) (cnf := cnf)
    hh ht (cnfToBalBForm cnf) hNegD
  have s1 := ac0SpliceRule hFor.1.1 hNE.1 hNE.2.1 hNE.2.2.1 hNE.2.2.2
  have hNegLine1 := s1.2.2.1 _ _ (hFor.2.2.1 _ _ hNegLine)
  have hPosLine1 := s1.2.2.1 _ _ hFor.2.2.2
  have s2 := ac0StructCompressed s1.1.1 (hSim.1.2 lastIdx) [] [.neg (cnfToBalBForm cnf)]
    hNegLine1 [cnfToBalBForm cnf] [.neg (cnfToBalBForm cnf)]
    (fun _ h => by cases h) (fun _ h => h) (by simp)
    (fun u hu => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hCnfD
      · exact hNegD)
  have s3 := ac0CutCompressed s2.1.1 s2.1.2 s1.1.2 (.neg (cnfToBalBForm cnf)) [cnfToBalBForm cnf] []
    s2.2.2.2.2 (s2.2.2.2.1 _ _ s1.2.2.2) (by simp)
    (fun u hu => by simp at hu; subst hu; exact hCnfD)
  have s4 := ac0CutCompressed s3.1.1 hFor.1.2 s3.1.2 (cnfToBalBForm cnf) [] []
    (s3.2.2.2.1 _ _ (s2.2.2.2.1 _ _ hPosLine1)) s3.2.2.2.2 (by simp)
    (fun _ h => by cases h)
  have hne : s4.1.1.steps ≠ [] := by
    intro hnil; have := s4.2.1; rw [hnil] at this; simp at this
  have hlast : ac0FregeGet (ac0FregeRun [] s4.1.1.steps) (s4.1.1.steps.length - 1) = some ⟨[], []⟩ := by
    have hidx : s4.1.1.steps.length - 1 = s4.1.2 := by rw [s4.2.1, s4.2.2.1]; omega
    rw [hidx, s4.2.2.2.2]; rfl
  let ref : AC0FregeRefutation cnf (2 * t) := s4.1.1.toDerivation hne hlast
  refine ⟨ref, ?_⟩
  have hSym := s4.1.1.toDerivation_symbolSize_le hne hlast
  have hLenStep : s4.1.1.steps.length ≤
      π.dagSize * ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 9 * blockTautSteps h + 42) +
        blockTautSteps h + 10 := by
    have h0 := hSim.2.1
    have h1 : hFor.1.1.steps.length ≤ hSim.1.1.steps.length +
        (cnfToBalBForm cnf).bSize * ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 12) :=
      hFor.2.1
    have h2 := s1.2.1; have h3 := s2.2.1; have h4 := s3.2.1; have h5 := s4.2.1
    have hStLe := dagSteps_length_le_dagSize π
    have hSimB : π.steps.length * (9 * blockTautSteps h + 30) ≤
        π.dagSize * (9 * blockTautSteps h + 30) := Nat.mul_le_mul_right _ hStLe
    have hForB : (cnfToBalBForm cnf).bSize * ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 12) ≤
        π.dagSize * ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 12) :=
      Nat.mul_le_mul_right _ hCnfSz
    have hDist : π.dagSize * ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) +
        9 * blockTautSteps h + 42) =
        π.dagSize * ((W + 1) * ((W + 1) * (blockTautSteps h + 8) + 8) + 12) +
        π.dagSize * (9 * blockTautSteps h + 30) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  exact Nat.le_trans hSym (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLenStep) 1)

end DepthCompression

/-! ## Section 2: Constant-Depth Subexponential `AC⁰_{d₀}`-Frege Refutations of `dhSplitCNF` -/

section BDGMPDiffieHellmanRefutations

/-- Alias for the Diffie–Hellman split contradiction family `dhSplitCNF` used in the BDGMP
constant-depth `AC⁰`-Frege non-interpolation and non-automatability barriers. -/
abbrev bdgmpDHCNF := dhSplitCNF

/-- Depth monotonicity of `ac0PKFregeSystem`: any depth-`d₁` refutation is also a valid depth-`d₂`
refutation (`d₁ ≤ d₂`) with identical symbol size. -/
def ac0PKFrege_depth_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {n : Nat} {cnf : CNF n}
    (π : (ac0PKFregeSystem d₁).Proof cnf) :
    { π' : (ac0PKFregeSystem d₂).Proof cnf //
      (ac0PKFregeSystem d₂).size π' = (ac0PKFregeSystem d₁).size π } :=
  ⟨{ steps := π.steps
     valid := π.valid
     nonempty := π.nonempty
     last_eq := π.last_eq
     depth_le := Nat.le_trans π.depth_le hle
     no_xor := π.no_xor }, rfl⟩

private theorem nat_le_two_pow : ∀ x : Nat, x ≤ 2 ^ x
  | 0 => by decide
  | x + 1 => by
      have ih := nat_le_two_pow x
      have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow _ _ (by decide)
      rw [Nat.pow_succ]; omega

private theorem two_pow_mul_le {a b e₁ e₂ : Nat} (ha : a ≤ 2 ^ e₁) (hb : b ≤ 2 ^ e₂) :
    a * b ≤ 2 ^ (e₁ + e₂) := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul ha hb

private theorem two_pow_add_le {a b e₁ e₂ : Nat} (ha : a ≤ 2 ^ e₁) (hb : b ≤ 2 ^ e₂) :
    a + b ≤ 2 ^ (max e₁ e₂ + 1) := by
  have h1 : a ≤ 2 ^ max e₁ e₂ := Nat.le_trans ha (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  have h2 : b ≤ 2 ^ max e₁ e₂ := Nat.le_trans hb (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  rw [Nat.pow_succ]; omega

private theorem log2_mono_local {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

private theorem log2_mul_le_local (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases h : a * b = 0
  · rw [h]; exact Nat.zero_le _
  · have ha : a ≠ 0 := fun h0 => h (by simp [h0])
    have hb : b ≠ 0 := fun h0 => h (by simp [h0])
    by_contra hgt
    have hp1 := Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (by omega : Nat.log2 a + Nat.log2 b + 2 ≤ Nat.log2 (a * b))) (Nat.log2_self_le h)
    have hmul := Nat.mul_lt_mul_of_lt_of_lt ((Nat.log2_lt ha).mp (Nat.lt_succ_self _))
      ((Nat.log2_lt hb).mp (Nat.lt_succ_self _))
    rw [← Nat.pow_add,
      show Nat.log2 a + 1 + (Nat.log2 b + 1) = Nat.log2 a + Nat.log2 b + 2 by omega] at hmul
    omega

private theorem log2_pow_le_local (x : Nat) : ∀ k : Nat, Nat.log2 (x ^ k) ≤ k * (Nat.log2 x + 1)
  | 0 => by simp only [Nat.pow_zero, Nat.zero_mul]; decide
  | k + 1 => by
      rw [Nat.pow_succ', Nat.add_mul, Nat.one_mul]
      have h1 := log2_mul_le_local x (x ^ k)
      have h2 := log2_pow_le_local x k
      omega

private theorem compressFactor_le_two_pow (h : Nat) :
    compressFactor h ≤ 2 ^ (2 * 2 ^ h + 4) := by
  dsimp only [compressFactor]
  let M := 2 ^ h
  have hMpos : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have h1 : 4 * (M + 1) ≤ 8 * M := by omega
  have h2 : 8 * M ≤ 2 ^ (M + 3) := by
    have hM2 : M ≤ 2 ^ M := nat_le_two_pow M
    have h8 : 8 * M ≤ 2 ^ 3 * 2 ^ M := Nat.mul_le_mul_left 8 hM2
    rw [← Nat.pow_add, Nat.add_comm 3 M] at h8; exact h8
  have h3 : 4 * (M + 1) * 2 ^ M ≤ 2 ^ (2 * M + 3) := by
    have := two_pow_mul_le (Nat.le_trans h1 h2) (Nat.le_refl (2 ^ M))
    rw [show M + 3 + M = 2 * M + 3 by omega] at this; exact this
  exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) (by omega))

private theorem blockTautSteps_le_two_pow (h : Nat) :
    blockTautSteps h ≤ 2 ^ (3 * 2 ^ h + 8) := by
  dsimp only [blockTautSteps]
  let M := 2 ^ h
  have hMpos : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have h1 : 3 * M + 4 ≤ 8 * M := by omega
  have h2 : 8 * M ≤ 2 ^ (M + 3) := by
    have hM2 := nat_le_two_pow M
    have h8 : 8 * M ≤ 2 ^ 3 * 2 ^ M := Nat.mul_le_mul_left 8 hM2
    rw [← Nat.pow_add, Nat.add_comm 3 M] at h8; exact h8
  have h3 : (3 * M + 4) * 2 ^ M ≤ 2 ^ (2 * M + 3) := by
    have := two_pow_mul_le (Nat.le_trans h1 h2) (Nat.le_refl (2 ^ M))
    rw [show M + 3 + M = 2 * M + 3 by omega] at this; exact this
  have h4 : (3 * M + 4) * 2 ^ M + 6 ≤ 2 ^ (2 * M + 4) := by
    have h6 : 6 ≤ 2 ^ (2 * M + 3) :=
      Nat.le_trans (by decide : 6 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_succ]; omega
  have h5 : 2 ^ M * ((3 * M + 4) * 2 ^ M + 6) ≤ 2 ^ (3 * M + 4) := by
    have := two_pow_mul_le (Nat.le_refl (2 ^ M)) h4
    rw [show M + (2 * M + 4) = 3 * M + 4 by omega] at this; exact this
  exact Nat.le_trans h5 (Nat.pow_le_pow_right (by decide) (by omega))

private theorem blockMaxSz_le_two_pow (h t : Nat) :
    blockMaxSz h t 10 ≤ 2 ^ ((t + 1) * (2 * 2 ^ h + 4) + 8) := by
  dsimp only [blockMaxSz]
  let M := 2 ^ h
  have hMpos : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have hcf : (compressFactor h) ^ t ≤ 2 ^ (t * (2 * M + 4)) := by
    have h1 := Nat.pow_le_pow_left (compressFactor_le_two_pow h) t
    rwa [← Nat.pow_mul, Nat.mul_comm] at h1
  have h12 : M + 12 ≤ 2 ^ (2 * M + 4) := by
    have hM2 := nat_le_two_pow M
    have h16 : M + 12 ≤ 16 * M := by omega
    have h16p : 16 * M ≤ 2 ^ (M + 4) := by
      have := Nat.mul_le_mul_left 16 hM2
      change 16 * M ≤ 2 ^ 4 * 2 ^ M at this
      rw [← Nat.pow_add, Nat.add_comm 4 M] at this; exact this
    exact Nat.le_trans (Nat.le_trans h16 h16p) (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : (M + 12) * (compressFactor h) ^ t ≤ 2 ^ ((t + 1) * (2 * M + 4)) := by
    have := two_pow_mul_le h12 hcf
    rw [show (2 * M + 4) + t * (2 * M + 4) = (t + 1) * (2 * M + 4) by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]] at this
    exact this
  have h42 : 42 ≤ 2 ^ ((t + 1) * (2 * M + 4) + 6) :=
    Nat.le_trans (by decide : 42 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod6 : (M + 12) * (compressFactor h) ^ t ≤ 2 ^ ((t + 1) * (2 * M + 4) + 6) :=
    Nat.le_trans hprod (Nat.pow_le_pow_right (by decide) (by omega))
  have hsum : (M + 12) * (compressFactor h) ^ t + 10 + 32 ≤ 2 ^ ((t + 1) * (2 * M + 4) + 7) := by
    rw [Nat.pow_succ]; omega
  change (M + 12) * (compressFactor h) ^ t + 10 + 32 ≤ 2 ^ ((t + 1) * (2 * M + 4) + 8)
  exact Nat.le_trans hsum (Nat.pow_le_pow_right (by decide) (by omega))

private theorem termsToClauses_width_le_3_local {N : Nat}
    (ts : List (PNP.BoundedDepthFregeAndInterpolation.TseitinTerm N)) (hts : ts.length ≤ 3) :
    ∀ C ∈ PNP.BoundedDepthFregeAndInterpolation.termsToClauses ts, C.length ≤ 3 := by
  dsimp only [PNP.BoundedDepthFregeAndInterpolation.termsToClauses]
  split_ifs with h
  · intro _ hC; cases hC
  · intro C hC
    obtain rfl := List.mem_singleton.mp hC
    exact Nat.le_trans (List.length_filterMap_le _ _) hts

private theorem gateTseitinClauses_width_le_3_local {m N : Nat}
    (wireTerm : PNP.BoundedDepthFregeAndInterpolation.InterpWire m → Bool →
      PNP.BoundedDepthFregeAndInterpolation.TseitinTerm N)
    (outVar : Fin N) (g : PNP.BoundedDepthFregeAndInterpolation.InterpGate m) :
    ∀ C ∈ PNP.BoundedDepthFregeAndInterpolation.gateTseitinClauses wireTerm outVar g, C.length ≤ 3 := by
  cases g with
  | not w =>
      dsimp only [PNP.BoundedDepthFregeAndInterpolation.gateTseitinClauses]; intro C hC
      rcases List.mem_append.mp hC with h | h <;> exact termsToClauses_width_le_3_local _ (by simp) C h
  | and l r | or l r =>
      dsimp only [PNP.BoundedDepthFregeAndInterpolation.gateTseitinClauses]; intro C hC
      rcases List.mem_append.mp hC with h12 | h3
      · rcases List.mem_append.mp h12 with h | h <;> exact termsToClauses_width_le_3_local _ (by simp) C h
      · exact termsToClauses_width_le_3_local _ (by simp) C h3

private theorem tseitinGatesAux_width_le_3_local {m N : Nat}
    (wireTerm : PNP.BoundedDepthFregeAndInterpolation.InterpWire m → Bool →
      PNP.BoundedDepthFregeAndInterpolation.TseitinTerm N)
    (outVar : Nat → Option (Fin N)) (idx : Nat)
    (gs : List (PNP.BoundedDepthFregeAndInterpolation.InterpGate m)) :
    ∀ C ∈ PNP.BoundedDepthFregeAndInterpolation.tseitinGatesAux wireTerm outVar idx gs, C.length ≤ 3 := by
  induction gs generalizing idx with
  | nil => intro _ hC; cases hC
  | cons g gs ih =>
      dsimp only [PNP.BoundedDepthFregeAndInterpolation.tseitinGatesAux]
      cases outVar idx with
      | none => intro _ hC; cases hC
      | some v =>
          intro C hC
          rcases List.mem_append.mp hC with hg | hgs
          · exact gateTseitinClauses_width_le_3_local wireTerm v g C hg
          · exact ih (idx + 1) C hgs

private theorem dhSplitCNF_width_le_3_local (k m g idx : Nat) :
    ∀ C ∈ (dhSplitCNF k m g idx).toCNF, C.length ≤ 3 := by
  intro C hC
  dsimp only [dhSplitCNF, PNP.BoundedDepthFregeAndInterpolation.SplitCNF.toCNF,
    PNP.BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF] at hC
  rcases List.mem_append.mp hC with hA | hB
  · rcases List.mem_append.mp hA with hg | ho
    · exact tseitinGatesAux_width_le_3_local _ _ _ _ C hg
    · exact termsToClauses_width_le_3_local _ (by simp) C ho
  · rcases List.mem_append.mp hB with hg | ho
    · exact tseitinGatesAux_width_le_3_local _ _ _ _ C hg
    · exact termsToClauses_width_le_3_local _ (by simp) C ho

private theorem bdgmp_size_exp_bound (C_sz d_sz q t K_h S M BT BM r : Nat)
    (hS : S ≤ 2 ^ ((C_sz + 2) + 3 * d_sz * q * (r + 1)))
    (hM : M ≤ K_h * (r + 1))
    (hBT : BT ≤ 2 ^ (3 * M + 8))
    (hBM : BM ≤ 2 ^ ((t + 1) * (2 * M + 4) + 8)) :
    (S * ((3 + 1) * ((3 + 1) * (BT + 8) + 8) + 9 * BT + 42) + BT + 10) * BM + 1 ≤
      2 ^ (((C_sz + 2) + 3 * d_sz * q + (2 * t + 8) * K_h + 4 * t + 64) * (r + 1)) := by
  have hCoeff : (3 + 1) * ((3 + 1) * (BT + 8) + 8) + 9 * BT + 42 ≤ 2 ^ (3 * M + 15) := by
    have h1 : (3 + 1) * ((3 + 1) * (BT + 8) + 8) + 9 * BT + 42 = 25 * BT + 202 := by omega
    have h25 : 25 * BT ≤ 2 ^ (6 + (3 * M + 8)) := two_pow_mul_le (by decide : 25 ≤ 2 ^ 6) hBT
    have h202 : 202 ≤ 2 ^ 8 := by decide
    have hsum := two_pow_add_le h25 h202
    rw [h1]
    exact Nat.le_trans hsum (Nat.pow_le_pow_right (by decide) (by omega))
  have hStepsPow : S * ((3 + 1) * ((3 + 1) * (BT + 8) + 8) + 9 * BT + 42) + BT + 10 ≤
      2 ^ ((C_sz + 2) + 3 * d_sz * q * (r + 1) + 3 * M + 17) := by
    have hmul := two_pow_mul_le hS hCoeff
    have htail : BT + 10 ≤ 2 ^ (max (3 * M + 8) 4 + 1) :=
      two_pow_add_le hBT (by decide : 10 ≤ 2 ^ 4)
    have hsum := two_pow_add_le hmul htail
    have hle : S * ((3 + 1) * ((3 + 1) * (BT + 8) + 8) + 9 * BT + 42) + BT + 10 =
        S * ((3 + 1) * ((3 + 1) * (BT + 8) + 8) + 9 * BT + 42) + (BT + 10) := by omega
    rw [hle]
    exact Nat.le_trans hsum (Nat.pow_le_pow_right (by decide) (by omega))
  have hProd := two_pow_mul_le hStepsPow hBM
  have hTot1 := two_pow_add_le hProd (by decide : 1 ≤ 2 ^ 0)
  have hExpLe : max ((C_sz + 2) + 3 * d_sz * q * (r + 1) + 3 * M + 17 + ((t + 1) * (2 * M + 4) + 8)) 0 + 1 ≤
      ((C_sz + 2) + 3 * d_sz * q + (2 * t + 8) * K_h + 4 * t + 64) * (r + 1) := by
    have hM_mul : (2 * t + 5) * M ≤ (2 * t + 8) * K_h * (r + 1) := by
      have h1 : (2 * t + 5) * M ≤ (2 * t + 5) * (K_h * (r + 1)) := Nat.mul_le_mul_left _ hM
      have h2 : (2 * t + 5) * (K_h * (r + 1)) ≤ (2 * t + 8) * K_h * (r + 1) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K_h (by omega))
      exact Nat.le_trans h1 h2
    have hExpand : 3 * M + (t + 1) * (2 * M + 4) = (2 * t + 5) * M + 4 * t + 4 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
      have : t * (2 * M) = 2 * t * M := by rw [← Nat.mul_assoc, Nat.mul_comm t 2]
      rw [Nat.add_mul]; omega
    have hAexp : ((C_sz + 2) + 3 * d_sz * q + (2 * t + 8) * K_h + 4 * t + 64) * (r + 1) =
        (C_sz + 2) * (r + 1) + 3 * d_sz * q * (r + 1) +
        (2 * t + 8) * K_h * (r + 1) + 4 * t * (r + 1) + 64 * (r + 1) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have h1 : C_sz + 2 ≤ (C_sz + 2) * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : 4 * t ≤ 4 * t * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : 64 ≤ 64 * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact Nat.le_trans hTot1 (Nat.pow_le_pow_right (by decide) hExpLe)

/-- **BDGMP (`2004`) Constant-Depth Subexponential `AC⁰_{d₀}`-Frege Refutations of `dhSplitCNF`:**
For every integer `q ≥ 1`, there exist fixed constants `d₀ ≥ 1` and `A` (depending only on `q`)
such that for all valid Diffie–Hellman parameters `(k, m, g, idx)` and every `r` with `k ≤ r ^ q`
(so `r ≈ ⌈k ^ (1 / q)⌉`), and every depth `d ≥ d₀`, `ac0PKFregeSystem d` refutes
`(dhSplitCNF k m g idx).toCNF` in subexponential size `≤ 2 ^ (A * (r + 1))`. -/
theorem bdgmp_ac0Frege_refutes_dhSplitCNF (q : Nat) (hq : 1 ≤ q) :
    ∃ d₀ A : Nat, 1 ≤ d₀ ∧
      ∀ {k m g idx r : Nat},
        1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k → k ≤ r ^ q →
        ∀ {d : Nat}, d₀ ≤ d →
          ∃ π : (ac0PKFregeSystem d).Proof (dhSplitCNF k m g idx).toCNF,
            (ac0PKFregeSystem d).size π ≤ 2 ^ (A * (r + 1)) := by
  obtain ⟨C₁, C₂, C_sz, d_sz, hnc1⟩ := nc1_frege_proves_dh_split_poly_size
  let t : Nat := C₁ * (d_sz * q) + 1
  let d₀ : Nat := 2 * t
  let C_const : Nat := C₁ * (Nat.log2 (C_sz + 2) + d_sz * q + 1) + C₂
  let K_h : Nat := 3 * 2 ^ (C_const + 1)
  let A : Nat := (C_sz + 2) + 3 * d_sz * q + (2 * t + 8) * K_h + 4 * t + 64
  refine ⟨d₀, A, by dsimp only [d₀, t]; omega, fun {k m g idx r} hk hm2 hmk hgm hidx hkr {d} hd => ?_⟩
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have hpow0 : 0 ^ q = 0 := Nat.zero_pow (by omega)
    rw [hpow0] at hkr; omega
  obtain ⟨π, hπsz⟩ := hnc1 hk hm2 hmk hgm hidx
  let S := π.1.dagSize
  have hk2_le : k + 2 ≤ (3 * r) ^ q := by
    have h3q : 3 ≤ 3 ^ q := by
      calc 3 = 3 ^ 1 := rfl
        _ ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hq
    have hrq_pos : 1 ≤ r ^ q := Nat.one_le_pow _ _ hr1
    have h1 : k + 2 ≤ 3 * r ^ q := by omega
    rw [Nat.mul_pow]
    exact Nat.le_trans h1 (Nat.mul_le_mul_right (r ^ q) h3q)
  have hS_le : S + 2 ≤ (C_sz + 2) * (3 * r) ^ (d_sz * q) := by
    have h1 : (k + 2) ^ d_sz ≤ (3 * r) ^ (d_sz * q) := by
      have := Nat.pow_le_pow_left hk2_le d_sz
      rwa [← Nat.pow_mul, Nat.mul_comm q d_sz] at this
    have h2 : S ≤ C_sz * (3 * r) ^ (d_sz * q) := Nat.le_trans hπsz (Nat.mul_le_mul_left C_sz h1)
    have hpow_pos : 1 ≤ (3 * r) ^ (d_sz * q) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.add_mul]; omega
  have hlogS : Nat.log2 (S + 2) ≤
      Nat.log2 (C_sz + 2) + (d_sz * q) * (Nat.log2 (3 * r) + 1) + 1 := by
    have h1 := log2_mono_local hS_le
    have h2 := log2_mul_le_local (C_sz + 2) ((3 * r) ^ (d_sz * q))
    have h3 := log2_pow_le_local (3 * r) (d_sz * q)
    omega
  let h : Nat := Nat.log2 (3 * r) + C_const + 1
  have hh1 : 1 ≤ h := by dsimp only [h]; omega
  have ht1 : 1 ≤ t := by dsimp only [t]; omega
  have hD_le : π.1.dagMaxDepth ≤ t * h := by
    have hD1 : π.1.dagMaxDepth ≤ C₁ * Nat.log2 (S + 2) + C₂ := π.2
    have hC1_log : C₁ * Nat.log2 (S + 2) ≤
        C₁ * (d_sz * q) * Nat.log2 (3 * r) + C₁ * (Nat.log2 (C_sz + 2) + d_sz * q + 1) := by
      have h1 := Nat.mul_le_mul_left C₁ hlogS
      have hdist : C₁ * (Nat.log2 (C_sz + 2) + (d_sz * q) * (Nat.log2 (3 * r) + 1) + 1) =
          C₁ * (d_sz * q) * Nat.log2 (3 * r) + C₁ * (Nat.log2 (C_sz + 2) + d_sz * q + 1) := by
        have ha : (d_sz * q) * (Nat.log2 (3 * r) + 1) = (d_sz * q) * Nat.log2 (3 * r) + d_sz * q := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [ha, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
          ← Nat.mul_assoc C₁ (d_sz * q)]
        omega
      omega
    have hth : t * h = C₁ * (d_sz * q) * Nat.log2 (3 * r) +
        C₁ * (d_sz * q) * (C_const + 1) + (Nat.log2 (3 * r) + C_const + 1) := by
      have h1 : t * h = (C₁ * (d_sz * q)) * h + h := by
        dsimp only [t]; rw [Nat.add_mul, Nat.one_mul]
      have h2 : (C₁ * (d_sz * q)) * h =
          C₁ * (d_sz * q) * Nat.log2 (3 * r) + C₁ * (d_sz * q) * (C_const + 1) := by
        have heq : h = Nat.log2 (3 * r) + (C_const + 1) := by dsimp only [h]; omega
        rw [heq, Nat.mul_add]
      rw [h1, h2]
    have hCc : C_const = C₁ * (Nat.log2 (C_sz + 2) + d_sz * q + 1) + C₂ := rfl
    omega
  have h2h_le : 2 ^ h ≤ K_h * (r + 1) := by
    have h1 : 2 ^ h = 2 ^ Nat.log2 (3 * r) * 2 ^ (C_const + 1) := by
      have heq : h = Nat.log2 (3 * r) + (C_const + 1) := by dsimp only [h]; omega
      rw [heq, Nat.pow_add]
    have h2 : 2 ^ Nat.log2 (3 * r) ≤ 3 * r := Nat.log2_self_le (by omega)
    have h3 : 2 ^ Nat.log2 (3 * r) * 2 ^ (C_const + 1) ≤ (3 * r) * 2 ^ (C_const + 1) :=
      Nat.mul_le_mul_right _ h2
    have h4 : (3 * r) * 2 ^ (C_const + 1) = K_h * r := by
      dsimp only [K_h]; rw [Nat.mul_assoc, Nat.mul_comm r, ← Nat.mul_assoc]
    have h5 : K_h * r ≤ K_h * (r + 1) := Nat.mul_le_mul_left K_h (by omega)
    omega
  have hComp := ac0Frege_of_dagFrege_depth_bounded (W := 3) hh1 ht1
    (dhSplitCNF_width_le_3_local k m g idx) π.1 hD_le
  have hMono := ac0PKFrege_depth_mono hd hComp.1
  refine ⟨hMono.1, ?_⟩
  rw [hMono.2]
  have hS_pow : S ≤ 2 ^ ((C_sz + 2) + 3 * d_sz * q * (r + 1)) := by
    have hCsz : C_sz + 2 ≤ 2 ^ (C_sz + 2) := nat_le_two_pow _
    have h3r : 3 * r ≤ 2 ^ (3 * (r + 1)) :=
      Nat.le_trans (nat_le_two_pow (3 * r)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow : (3 * r) ^ (d_sz * q) ≤ 2 ^ (3 * d_sz * q * (r + 1)) := by
      have h1 := Nat.pow_le_pow_left h3r (d_sz * q)
      rw [← Nat.pow_mul] at h1
      have heq : 3 * (r + 1) * (d_sz * q) = 3 * d_sz * q * (r + 1) := by
        rw [Nat.mul_assoc 3 (r + 1), Nat.mul_comm (r + 1), ← Nat.mul_assoc, ← Nat.mul_assoc]
      rwa [heq] at h1
    exact Nat.le_trans (by omega : S ≤ S + 2) (Nat.le_trans hS_le (two_pow_mul_le hCsz hpow))
  exact Nat.le_trans hComp.2 (bdgmp_size_exp_bound C_sz d_sz q t K_h S (2 ^ h)
    (blockTautSteps h) (blockMaxSz h t 10) r hS_pow h2h_le
    (blockTautSteps_le_two_pow h) (blockMaxSz_le_two_pow h t))

end BDGMPDiffieHellmanRefutations

/-! ## Section 3: Polynomial `AC⁰_2`-Frege Carry-Save Split & Blum-Integer Factoring Witness -/

section CarrySaveSplitAndBlum

/-- **Polynomial-Size `AC⁰_2`-Frege Witnessed-Addition Disagreement Refutation:**
Given any two `W`-bit ripple-carry addition traces sharing identical inputs (`ac0Iff (a i) (a' i)`,
`ac0Iff (b i) (b' i)`), equal initial carry (`ac0Iff c₀ c'₀`), all depth-2 gate verification
formulas in `Γ`, and a negated agreement `¬(ac0Iff (s j) (s' j))` at any bit `j < W`, `AC⁰_2`-Frege
derives the contradiction `Γ ⇒ []` in linear step count `≤ 2 + W * (2 * (256 * 140) + 6) + 4`
at constant alternation depth `2`. -/
theorem bdgmp_ac0Frege_addTrace_disagreement_refutable {n W : Nat} {cnf : CNF n}
    (Γ : List (AC02Formula n)) (hΓD : AC02Formula.depth.maxDepth Γ ≤ 2)
    (hΓNX : ∀ f ∈ Γ, f.hasNoXor = true)
    (a b s a' b' s' : Fin W → AC02Formula n) (c c' : Fin (W + 1) → AC02Formula n)
    (hD : (∀ i, (a i).depth = 0 ∧ (b i).depth = 0 ∧ (s i).depth = 0 ∧
      (a' i).depth = 0 ∧ (b' i).depth = 0 ∧ (s' i).depth = 0) ∧
      (∀ i, (c i).depth = 0 ∧ (c' i).depth = 0))
    (hNX : (∀ i, (a i).hasNoXor = true ∧ (b i).hasNoXor = true ∧ (s i).hasNoXor = true ∧
      (a' i).hasNoXor = true ∧ (b' i).hasNoXor = true ∧ (s' i).hasNoXor = true) ∧
      (∀ i, (c i).hasNoXor = true ∧ (c' i).hasNoXor = true))
    (hSz : (∀ i, (a i).size ≤ 2 ∧ (b i).size ≤ 2 ∧ (s i).size ≤ 2 ∧
      (a' i).size ≤ 2 ∧ (b' i).size ≤ 2 ∧ (s' i).size ≤ 2) ∧
      (∀ i, (c i).size ≤ 2 ∧ (c' i).size ≤ 2))
    (hc0 : ac0Iff (c ⟨0, Nat.zero_lt_succ W⟩) (c' ⟨0, Nat.zero_lt_succ W⟩) ∈ Γ)
    (hin : ∀ i : Fin W, ac0Iff (a i) (a' i) ∈ Γ ∧ ac0Iff (b i) (b' i) ∈ Γ)
    (hchk : ∀ i : Fin W,
      csaSumCheckAC0 (a i) (b i) (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (s i) ∈ Γ ∧
      csaSumCheckAC0 (a' i) (b' i) (c' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (s' i) ∈ Γ ∧
      csaCarryCheckAC0 (a i) (b i) (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ∈ Γ ∧
      csaCarryCheckAC0 (a' i) (b' i) (c' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (c' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ∈ Γ)
    (j : Fin W) (hDis : AC02Formula.neg (ac0Iff (s j) (s' j)) ∈ Γ) :
    ∃ π : AC0FregeDerivation cnf 2 ⟨Γ, []⟩,
      π.stepCount ≤ 2 + W * (2 * (256 * 140) + 6) + 3 := by
  obtain ⟨bld, _, iS, hlen, _, hiS⟩ :=
    ac0Frege_addTrace_unique (cnf := cnf) Γ hΓD hΓNX a b s a' b' s' c c' hD hNX hSz hc0 hin hchk W
      (Nat.le_refl W)
  let eqj := ac0Iff (s j) (s' j)
  have hjGet : ac0FregeGet (ac0FregeRun [] bld.steps) (iS j) = some ⟨Γ, [eqj]⟩ := hiS j
  have hNeg := bld.push (.negL (iS j) eqj Γ [])
    (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hjGet ⊢; rw [hjGet]; exact decide_eq_true rfl)
    (by
      dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
        AC02Formula.depth, eqj]
      have h1 := ac0Iff_depth_le (s j) (s' j)
      rw [(hD.1 j).2.2.1, (hD.1 j).2.2.2.2.2] at h1; omega)
    (by
      dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
        AC02Formula.size, eqj]
      have h1 := ac0Iff_size_le_15 (hSz.1 j).2.2.1 (hSz.1 j).2.2.2.2.2; omega)
  have hCont := ac0PushStruct hNeg.1.1 hNeg.1.2 ⟨.neg eqj :: Γ, []⟩ hNeg.2.2.2 Γ []
    (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hmem
      · exact hDis
      · exact hmem)
    (fun _ h => by cases h) hΓNX (fun _ h => by cases h)
    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hl1 := steps_len_push hNeg.2.1; have hl2 := steps_len_push hCont.2.1
  have hne : hCont.1.1.steps ≠ [] := by rw [hCont.2.1]; simp
  have hlast : ac0FregeGet (ac0FregeRun [] hCont.1.1.steps) (hCont.1.1.steps.length - 1) = some ⟨Γ, []⟩ := by
    have hidx : hCont.1.1.steps.length - 1 = hCont.1.2 := by rw [hl2, hCont.2.2.1]; omega
    rw [hidx, hCont.2.2.2]
  refine ⟨hCont.1.1.toDerivation hne hlast, ?_⟩
  dsimp only [AC0FregeBuilder.toDerivation, AC0FregeDerivation.stepCount]
  omega

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- **Blum Integer (`IsBlumInteger N p q`):** `N = p * q` is the product of two distinct primes
`p ≠ q` satisfying `p ≡ 3 (mod 4)` and `q ≡ 3 (mod 4)`. -/
def IsBlumInteger (N p q : Nat) : Prop :=
  IsPrimeNat p ∧ IsPrimeNat q ∧ p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ N = p * q

private theorem dvd_of_prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hgdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hg1 : Nat.gcd p a = 1 := by
      rcases hp.2 _ hgdvd with h1 | hp'
      · exact h1
      · exfalso; exact hpa (hp' ▸ Nat.gcd_dvd_right p a)
    have hcop : Nat.Coprime p a := hg1
    exact hcop.dvd_of_dvd_mul_left h

private theorem mul_dvd_of_distinct_primes {p q m : Nat}
    (hp : IsPrimeNat p) (hq : IsPrimeNat q) (hne : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) :
    p * q ∣ m := by
  have hcop : Nat.Coprime p q := by
    dsimp only [Nat.Coprime]
    rcases hp.2 _ (Nat.gcd_dvd_left p q) with h1 | hp'
    · exact h1
    · exfalso
      have hpq : p ∣ q := hp' ▸ Nat.gcd_dvd_right p q
      rcases hq.2 p hpq with h1 | heq
      · have := hp.1; omega
      · exact hne heq
  exact hcop.mul_dvd_of_dvd_of_dvd hpm hqm

/-- **Blum-Integer Non-Trivial Square-Root Factoring Lemma (`blum_distinct_sqrt_factors_N`):**
If `N = p * q` is a Blum integer and `x, y` satisfy `x ^ 2 ≡ y ^ 2 (mod N)` with
`x ≢ y (mod N)` and `x + y ≢ 0 (mod N)`, then `Nat.gcd (x + y) N` is a non-trivial factor of `N`
(`1 < Nat.gcd (x + y) N < N` and `Nat.gcd (x + y) N ∣ N`), recovering one of the prime factors
`p` or `q`. -/
theorem blum_distinct_sqrt_factors_N {N p q x y : Nat}
    (hBlum : IsBlumInteger N p q)
    (hSq : x ^ 2 % N = y ^ 2 % N)
    (hNe : x % N ≠ y % N)
    (hAddNe : (x + y) % N ≠ 0) :
    1 < Nat.gcd (x + y) N ∧ Nat.gcd (x + y) N < N ∧ Nat.gcd (x + y) N ∣ N := by
  obtain ⟨hp, hq, hne, _, _, hN⟩ := hBlum
  have hNpos : 0 < N := by
    have := hp.1; have := hq.1; rw [hN]; exact Nat.mul_pos (by omega) (by omega)
  have hN_dvd_diff : ∀ u v : Nat, v ≤ u → u ^ 2 % N = v ^ 2 % N → N ∣ (u + v) * (u - v) := by
    intro u v hle hsq
    have hprod : (u + v) * (u - v) = u ^ 2 - v ^ 2 := by
      have h1 : (u + v) * (u - v) + v * v = u * u := by
        rw [Nat.add_mul, Nat.mul_sub, Nat.mul_sub]
        have hvv : v * v ≤ v * u := Nat.mul_le_mul_left v hle
        have hvu : v * u ≤ u * u := Nat.mul_le_mul_right u hle
        rw [Nat.mul_comm u v]
        omega
      rw [Nat.pow_two, Nat.pow_two]; omega
    rw [hprod]
    have hv2 : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hle 2
    have h1 := Nat.div_add_mod (u ^ 2) N
    have h2 := Nat.div_add_mod (v ^ 2) N
    have hqle : v ^ 2 / N ≤ u ^ 2 / N := Nat.div_le_div_right hv2
    refine ⟨u ^ 2 / N - v ^ 2 / N, ?_⟩
    rw [Nat.mul_sub]; omega
  have hDvdEither : ∀ u v : Nat, v ≤ u → u ^ 2 % N = v ^ 2 % N → u % N ≠ v % N →
      (u + v) % N ≠ 0 → (p ∣ u + v ∧ ¬ q ∣ u + v) ∨ (q ∣ u + v ∧ ¬ p ∣ u + v) := by
    intro u v hle hsq hne' hadd'
    have hNdvd := hN_dvd_diff u v hle hsq
    have hpDvd : p ∣ (u + v) * (u - v) := Nat.dvd_trans (hN ▸ Nat.dvd_mul_right p q) hNdvd
    have hqDvd : q ∣ (u + v) * (u - v) := Nat.dvd_trans (hN ▸ Nat.dvd_mul_left q p) hNdvd
    have hNotBothAdd : ¬ (p ∣ u + v ∧ q ∣ u + v) := by
      rintro ⟨hpa, hqa⟩
      have hNa : N ∣ u + v := hN ▸ mul_dvd_of_distinct_primes hp hq hne hpa hqa
      exact hadd' (Nat.mod_eq_zero_of_dvd hNa)
    have hNotBothSub : ¬ (p ∣ u - v ∧ q ∣ u - v) := by
      rintro ⟨hps, hqs⟩
      have hNs : N ∣ u - v := hN ▸ mul_dvd_of_distinct_primes hp hq hne hps hqs
      obtain ⟨k, hk⟩ := hNs
      have hu : u = v + N * k := by omega
      have hmod : u % N = v % N := by rw [hu, Nat.add_mul_mod_self_left]
      exact hne' hmod
    rcases dvd_of_prime_dvd_mul hp hpDvd with hpa | hps
    · exact Or.inl ⟨hpa, fun hqa => hNotBothAdd ⟨hpa, hqa⟩⟩
    · rcases dvd_of_prime_dvd_mul hq hqDvd with hqa | hqs
      · exact Or.inr ⟨hqa, fun hpa => hNotBothAdd ⟨hpa, hqa⟩⟩
      · exact False.elim (hNotBothSub ⟨hps, hqs⟩)
  have hCase : (p ∣ x + y ∧ ¬ q ∣ x + y) ∨ (q ∣ x + y ∧ ¬ p ∣ x + y) := by
    rcases Nat.le_total y x with hle | hle
    · exact hDvdEither x y hle hSq hNe hAddNe
    · have h := hDvdEither y x hle hSq.symm (Ne.symm hNe) (by rwa [Nat.add_comm])
      rwa [Nat.add_comm] at h
  have hgdvd : Nat.gcd (x + y) N ∣ N := Nat.gcd_dvd_right (x + y) N
  rcases hCase with ⟨hpa, hqna⟩ | ⟨hqa, hpna⟩
  · have hpg : p ∣ Nat.gcd (x + y) N := Nat.dvd_gcd hpa (hN ▸ Nat.dvd_mul_right p q)
    have hgt1 : 1 < Nat.gcd (x + y) N := by
      have hgpos : 0 < Nat.gcd (x + y) N := Nat.gcd_pos_of_pos_right _ hNpos
      have hp_le := Nat.le_of_dvd hgpos hpg
      have := hp.1; omega
    have hltN : Nat.gcd (x + y) N < N := by
      have hle := Nat.le_of_dvd hNpos hgdvd
      have hneN : Nat.gcd (x + y) N ≠ N := by
        intro heq
        have hNd : N ∣ x + y := heq ▸ Nat.gcd_dvd_left (x + y) N
        exact hqna (Nat.dvd_trans (hN ▸ Nat.dvd_mul_left q p) hNd)
      omega
    exact ⟨hgt1, hltN, hgdvd⟩
  · have hqg : q ∣ Nat.gcd (x + y) N := Nat.dvd_gcd hqa (hN ▸ Nat.dvd_mul_left q p)
    have hgt1 : 1 < Nat.gcd (x + y) N := by
      have hgpos : 0 < Nat.gcd (x + y) N := Nat.gcd_pos_of_pos_right _ hNpos
      have hq_le := Nat.le_of_dvd hgpos hqg
      have := hq.1; omega
    have hltN : Nat.gcd (x + y) N < N := by
      have hle := Nat.le_of_dvd hNpos hgdvd
      have hneN : Nat.gcd (x + y) N ≠ N := by
        intro heq
        have hNd : N ∣ x + y := heq ▸ Nat.gcd_dvd_left (x + y) N
        exact hpna (Nat.dvd_trans (hN ▸ Nat.dvd_mul_right p q) hNd)
      omega
    exact ⟨hgt1, hltN, hgdvd⟩

end CarrySaveSplitAndBlum

end PNP.BDGMPDiffieHellmanAC0FregeProofs
