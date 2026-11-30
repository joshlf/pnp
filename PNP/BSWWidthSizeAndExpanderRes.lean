/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundaryExpanderKCNFCore
import PNP.ABSRWGeneratorLowerBounds

/-!
# Ben-Sasson–Wigderson Size–Width Tradeoff & Boundary-Expander `DAGRes` Lower Bounds

Formalizes the general Ben-Sasson–Wigderson (*STOC* 1999 / *JACM* 2001) Resolution size–width
theorem for arbitrary `CNF n` formulas together with a valid-domain `(r, c)`-boundary-expander
width engine (`ValidRowBlockSystem`, `bsw_expander_width_lb`), partial-restriction variable
projections (`projectDAGResProof`), and unconditional `Ω(n)` width and `2^{Ω(n)}` `DAGRes` size
lower bounds for `expanderMod2CNF`, `expanderMod3CNF`, and `universalExpanderKCNF`.

## Main Results

1. **General Ben-Sasson–Wigderson Size–Width Theorem (`bsw_general_width_size_tradeoff`):**
   - Packages the intrinsic refutation-width invariants `minTreeResWidth cnf` and
     `minDAGResWidth cnf` (`minDAGResWidth_le_minTreeResWidth`) and proves both the intrinsic
     `w(F ⊢ ⊥)` and parametric width-to-size tradeoffs for `TreeResProof`
     (`2 ^ (w - w(F)) ≤ S`) and general `DAGResProof`
     (`2 ^ ((w - w(F)) ^ 2 / (8 * n)) ≤ S`).

2. **Valid-Domain `(r, c)`-Boundary-Expander Width Engine (`bsw_expander_width_lb`):**
   - Generalizes `RowBlockSystem` to `ValidRowBlockSystem`, allowing background domain clauses
     (such as the `Mod_3` state-exclusion clauses `[¬u_j, ¬v_j]`) that hold across all valid
     assignments (`μ = 0`), while row equations have `μ ≤ 1`.
   - Proves `S.cExp * (S.r / 2 + 1) ≤ S.blameDeg * π.width` for every `DAGResProof` when
     `2 ≤ S.r`.

3. **Partial-Assignment & Variable-Projection Pullback (`projectDAGResProof`):**
   - Maps any `DAGResProof cnf₁` along `varMap : Fin N₁ → Sum Bool (Fin N₂)` to a
     `DAGResProof cnf₂` without increasing `.size` or `.width`.

4. **Exponential `DAGRes` Lower Bounds on `Mod_2`, `Mod_3`, & Universal Expander `k`-CNFs:**
   - `mod3LinearSystem_dagRes_exp_lower_bound`: general `(r, c)`-boundary-expander `Mod_3`
     width `≥ c * (r / 2 + 1)` and `DAGRes` size `≥ 2 ^ ((c * (r / 2 + 1) - max 2 (2 * D))^2 / (16 * n))`.
   - `expanderMod2CNF_dagRes_lower_bound`, `expanderMod3CNF_dagRes_lower_bound`, and
     `universalExpanderKCNF_dagRes_lower_bound`: explicit `Ω(n)` width and `2^{Ω(n)}` `DAGRes`
     size lower bounds on all three explicit constant-width expander CNF families.

## Prior Art & Attribution

- Vašek Chvátal and Endre Szemerédi (1988), *Many hard examples for resolution*, J. ACM
  35(4):759–766.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2):149–169 (*STOC* 1999).
- Constructively complements `cslib-community/cslib-frontier`
  (`Logics/Propositional/Resolution/SpaceWidth.lean` and
  `Logics/Propositional/Resolution/TseitinExpander.lean`) by uniting general `TreeRes`/`DAGRes`
  width-to-size tradeoffs with explicit `(r, c)`-boundary-expander `Mod_2`, `Mod_3`, and
  selector-branched constant-width `k`-CNFs.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BSWWidthSizeAndExpanderRes

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore

/-! ## Section 1: Intrinsic Refutation Width & General BSW Size–Width Tradeoff -/

/-- Minimum `treeResWidth` attained by a `TreeResProof cnf` (`0` if no `TreeResProof` exists). -/
noncomputable def minTreeResWidth {n : Nat} (cnf : CNF n) : Nat := by
  classical
  exact if h : ∃ w : Nat, ∃ t : TreeResProof cnf, treeResWidth t.tree = w
    then Nat.find h else 0

/-- Minimum `.width` attained by a `DAGResProof cnf` (`0` if no `DAGResProof` exists). -/
noncomputable def minDAGResWidth {n : Nat} (cnf : CNF n) : Nat := by
  classical
  exact if h : ∃ w : Nat, ∃ π : DAGResProof cnf, π.width = w
    then Nat.find h else 0

/-- `minTreeResWidth cnf` is a lower bound on the width of every `TreeResProof cnf`. -/
theorem minTreeResWidth_le {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) :
    minTreeResWidth cnf ≤ treeResWidth t.tree := by
  classical
  have hex : ∃ w : Nat, ∃ t' : TreeResProof cnf, treeResWidth t'.tree = w :=
    ⟨treeResWidth t.tree, t, rfl⟩
  dsimp only [minTreeResWidth]
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨t, rfl⟩

/-- `minDAGResWidth cnf` is a lower bound on the width of every `DAGResProof cnf`. -/
theorem minDAGResWidth_le {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    minDAGResWidth cnf ≤ π.width := by
  classical
  have hex : ∃ w : Nat, ∃ π' : DAGResProof cnf, π'.width = w :=
    ⟨π.width, π, rfl⟩
  dsimp only [minDAGResWidth]
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨π, rfl⟩

/-- Every `TreeResProof` embeds width-preservingly into `DAGResProof`, so
`minDAGResWidth cnf ≤ minTreeResWidth cnf` whenever `TreeResProof cnf` is nonempty. -/
theorem minDAGResWidth_le_minTreeResWidth {n : Nat} {cnf : CNF n}
    (hne : Nonempty (TreeResProof cnf)) :
    minDAGResWidth cnf ≤ minTreeResWidth cnf := by
  classical
  obtain ⟨t₀⟩ := hne
  have hex : ∃ w : Nat, ∃ t : TreeResProof cnf, treeResWidth t.tree = w :=
    ⟨treeResWidth t₀.tree, t₀, rfl⟩
  have hdef : minTreeResWidth cnf = Nat.find hex := by
    dsimp only [minTreeResWidth]; simp only [hex, ↓reduceDIte]
  obtain ⟨tStar, htStar⟩ := Nat.find_spec hex
  obtain ⟨πStar, _, hπw⟩ := treeRes_embeds_in_dagRes tStar
  rw [hdef, ← htStar, ← hπw]
  exact minDAGResWidth_le πStar

/-- **General Ben-Sasson–Wigderson (*JACM* 2001) Size–Width Tradeoff
(`bsw_general_width_size_tradeoff`):**
for any `n : Nat` and `cnf : CNF n`, refutation size in `TreeRes` is bounded below by
`2 ^ (w(cnf ⊢ ⊥) - w(cnf))` and refutation size in general `DAGRes` is bounded below by
`2 ^ ((w(cnf ⊢ ⊥) - w(cnf)) ^ 2 / (8 * n))`, in both intrinsic and parametric width forms. -/
theorem bsw_general_width_size_tradeoff {n : Nat} (cnf : CNF n) :
    (∀ t : TreeResProof cnf,
      2 ^ (minTreeResWidth cnf - cnfWidth cnf) ≤ t.tree.leaves ∧
      2 ^ (minTreeResWidth cnf - cnfWidth cnf) ≤ t.tree.size ∧
      minTreeResWidth cnf - cnfWidth cnf ≤ Nat.log2 t.tree.size) ∧
    (∀ π : DAGResProof cnf,
      2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ w : Nat, (∀ t' : TreeResProof cnf, w ≤ treeResWidth t'.tree) →
      ∀ t : TreeResProof cnf, 2 ^ (w - cnfWidth cnf) ≤ t.tree.size) ∧
    (∀ w : Nat, (∀ π' : DAGResProof cnf, w ≤ π'.width) →
      ∀ π : DAGResProof cnf, 2 ^ ((w - cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact bsw_tree_width_to_size (fun t' => minTreeResWidth_le t') t
  · intro π
    exact bsw_dag_width_to_size (fun π' => minDAGResWidth_le π') π
  · intro w hw t
    exact (bsw_tree_width_to_size hw t).2.1
  · intro w hw π
    exact bsw_dag_width_to_size hw π

/-! ## Section 2: Valid-Domain `(r, c)`-Boundary-Expander Resolution Width Engine -/

private def dedupFinList {m : Nat} : List (Fin m) → List (Fin m)
  | [] => []
  | x :: xs => if memBool x xs then dedupFinList xs else x :: dedupFinList xs

private theorem mem_dedupFinList_iff {m : Nat} (l : List (Fin m)) (y : Fin m) :
    y ∈ dedupFinList l ↔ y ∈ l := by
  induction l with
  | nil => simp [dedupFinList]
  | cons x xs ih =>
      dsimp only [dedupFinList]
      cases hm : memBool x xs with
      | true =>
          have hxin : x ∈ xs := by
            have := (List.any_eq_true (p := fun z => decide (x = z)) (l := xs)).mp hm
            obtain ⟨z, hz, hxz⟩ := this
            exact (of_decide_eq_true hxz) ▸ hz
          simp only [↓reduceIte, ih, List.mem_cons]
          exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => h1 ▸ hxin) id⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private theorem dedupFinList_nodup {m : Nat} (l : List (Fin m)) : (dedupFinList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      dsimp only [dedupFinList]
      cases hm : memBool x xs with
      | true => simp only [↓reduceIte]; exact ih
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih⟩
          have hxin : x ∈ xs := (mem_dedupFinList_iff xs x).mp hmem
          have htrue : memBool x xs = true :=
            (List.any_eq_true (p := fun z => decide (x = z)) (l := xs)).mpr
              ⟨x, hxin, decide_eq_true rfl⟩
          rw [htrue] at hm; cases hm

private theorem dedupFinList_length_le {m : Nat} (l : List (Fin m)) :
    (dedupFinList l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      dsimp only [dedupFinList]
      cases memBool x xs <;> simp <;> omega

private theorem flatMap_len_le_mul {α β : Type} (l : List α) (f : α → List β) (D : Nat)
    (hD : ∀ x ∈ l, (f x).length ≤ D) : (l.flatMap f).length ≤ D * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have h1 := hD x List.mem_cons_self
      have h2 := ih fun y hy => hD y (List.mem_cons_of_mem x hy)
      omega

private theorem clause_diff_var_in_dedupLits {N : Nat} {c : Clause N} {a a' : Assignment N}
    (hf : Clause.eval c a = false) (ht : Clause.eval c a' = true) :
    ∃ l ∈ dedupLits c, a l.var ≠ a' l.var := by
  obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff c a').mp ht
  refine ⟨l, mem_dedupLits.mpr hl, fun heq => ?_⟩
  have hla : l.eval a = true := by
    dsimp only [Lit.eval] at hlt ⊢
    rw [heq]; exact hlt
  have hct : Clause.eval c a = true := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hla⟩
  rw [hct] at hf; cases hf

/-- Semantic implication from a row subset `I` relative to a valid assignment domain `Valid`:
every valid assignment satisfying all row constraints in `I` satisfies clause `c`. -/
def ImpliesValidRows {N m : Nat} (Valid : Assignment N → Prop)
    (RowSat : Fin m → Assignment N → Prop) (I : List (Fin m)) (c : Clause N) : Prop :=
  ∀ a : Assignment N, Valid a → (∀ i ∈ I, RowSat i a) → Clause.eval c a = true

private theorem impliesValidRows_subset {N m : Nat} {Valid : Assignment N → Prop}
    {RowSat : Fin m → Assignment N → Prop} {I J : List (Fin m)} {c : Clause N}
    (hsub : ∀ i ∈ I, i ∈ J) (hI : ImpliesValidRows Valid RowSat I c) :
    ImpliesValidRows Valid RowSat J c :=
  fun a hv ha => hI a hv fun i hi => ha i (hsub i hi)

private theorem impliesValidRows_weaken {N m : Nat} {Valid : Assignment N → Prop}
    {RowSat : Fin m → Assignment N → Prop} {I : List (Fin m)} {c₀ c : Clause N}
    (hsub : ∀ l ∈ c₀, l ∈ c) (hI : ImpliesValidRows Valid RowSat I c₀) :
    ImpliesValidRows Valid RowSat I c := by
  intro a hv ha
  obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff c₀ a).mp (hI a hv ha)
  exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hsub l hl, hle⟩

private theorem impliesValidRows_resolve {N m : Nat} {Valid : Assignment N → Prop}
    {RowSat : Fin m → Assignment N → Prop} {I₁ I₂ : List (Fin m)} {v : Fin N}
    {cL cR c : Clause N}
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (hL : ImpliesValidRows Valid RowSat I₁ cL)
    (hR : ImpliesValidRows Valid RowSat I₂ cR) :
    ImpliesValidRows Valid RowSat (I₁ ++ I₂) c := by
  intro a hv ha
  have haL := hL a hv fun i hi => ha i (List.mem_append_left I₂ hi)
  have haR := hR a hv fun i hi => ha i (List.mem_append_right I₁ hi)
  cases hav : a v with
  | false =>
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff cL a).mp haL
      rcases hsubL l hl with rfl | hinc
      · simp only [Lit.eval, hav] at hle; cases hle
      · exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hinc, hle⟩
  | true =>
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff cR a).mp haR
      rcases hsubR l hl with rfl | hinc
      · simp only [Lit.eval, hav] at hle; cases hle
      · exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hinc, hle⟩

/-- **Valid-Domain Row-Block Boundary-Expander System (`ValidRowBlockSystem`):**
packages a `CNF N` over a domain `Valid : Assignment N → Prop` (e.g. `Mod3ValidAssign`) whose
axiom clauses are either domain-valid (`ImpliesValidRows Valid RowSat [] c`, contributing `0` rows)
or single-row-implied (`ImpliesValidRows Valid RowSat [i] c`, contributing `≤ 1` row), backed by an
`(r, cExp)`-boundary expander `mat` with unique-neighbor column repair preserving `Valid`. -/
structure ValidRowBlockSystem (N m colCount : Nat) (cnf : CNF N) where
  Valid : Assignment N → Prop
  RowSat : Fin m → Assignment N → Prop
  mat : F2Matrix m colCount
  r : Nat
  cExp : Nat
  blameDeg : Nat
  blameCols : Fin N → List (Fin colCount)
  blameDeg_le : ∀ v : Fin N, (blameCols v).length ≤ blameDeg
  boundary_exp : IsBoundaryExpander mat r cExp
  axiom_covered :
    ∀ c ∈ cnf,
      ImpliesValidRows Valid RowSat [] c ∨
      ∃ i : Fin m, ImpliesValidRows Valid RowSat [i] c
  local_sat :
    ∀ I : List (Fin m), I.Nodup → I.length ≤ r →
      ∃ a : Assignment N, Valid a ∧ ∀ i ∈ I, RowSat i a
  unique_flip_repair :
    ∀ (I : List (Fin m)) (j : Fin colCount) (i₀ : Fin m),
      i₀ ∈ I → mat i₀ j = true → (∀ i ∈ I, i ≠ i₀ → mat i j = false) →
      ∀ a : Assignment N, Valid a → (∀ i ∈ I, i ≠ i₀ → RowSat i a) →
        ∃ a' : Assignment N,
          Valid a' ∧
          (∀ i ∈ I, RowSat i a') ∧
          ∀ v : Fin N, a v ≠ a' v → j ∈ blameCols v

private theorem exists_nodup_valid_implies {N m : Nat} {Valid : Assignment N → Prop}
    {RowSat : Fin m → Assignment N → Prop} {I : List (Fin m)} {c : Clause N}
    (hI : ImpliesValidRows Valid RowSat I c) :
    ∃ I' : List (Fin m), I'.Nodup ∧ I'.length ≤ I.length ∧
      ImpliesValidRows Valid RowSat I' c :=
  ⟨dedupFinList I, dedupFinList_nodup I, dedupFinList_length_le I,
    impliesValidRows_subset (fun i hi => (mem_dedupFinList_iff I i).mpr hi) hI⟩

/-- Minimum duplicate-free row-subset size `|I|` implying `c` over `S.Valid` (`m + 1` if none). -/
noncomputable def validRowBlockMu {N m colCount : Nat} {cnf : CNF N}
    (S : ValidRowBlockSystem N m colCount cnf) (c : Clause N) : Nat := by
  classical
  exact if h : ∃ k : Nat, ∃ I : List (Fin m),
      I.Nodup ∧ I.length = k ∧ ImpliesValidRows S.Valid S.RowSat I c
    then Nat.find h else m + 1

private theorem validRowBlockMu_le_of_implies {N m colCount : Nat} {cnf : CNF N}
    (S : ValidRowBlockSystem N m colCount cnf) {I : List (Fin m)} {c : Clause N}
    (hI : ImpliesValidRows S.Valid S.RowSat I c) :
    validRowBlockMu S c ≤ I.length := by
  classical
  obtain ⟨I', hnd, hlen, hI'⟩ := exists_nodup_valid_implies hI
  have hex : ∃ k : Nat, ∃ J : List (Fin m),
      J.Nodup ∧ J.length = k ∧ ImpliesValidRows S.Valid S.RowSat J c :=
    ⟨I'.length, I', hnd, rfl, hI'⟩
  dsimp only [validRowBlockMu]
  simp only [hex, ↓reduceDIte]
  exact Nat.le_trans (Nat.find_min' hex ⟨I', hnd, rfl, hI'⟩) hlen

private theorem validRowBlockMu_spec {N m colCount : Nat} {cnf : CNF N}
    (S : ValidRowBlockSystem N m colCount cnf) {c : Clause N}
    (hex : ∃ I : List (Fin m), ImpliesValidRows S.Valid S.RowSat I c) :
    ∃ I : List (Fin m), I.Nodup ∧ I.length = validRowBlockMu S c ∧
      ImpliesValidRows S.Valid S.RowSat I c ∧
      ∀ i₀ ∈ I, ¬ ImpliesValidRows S.Valid S.RowSat (I.filter fun i => decide (i ≠ i₀)) c := by
  classical
  obtain ⟨I₀, hI₀⟩ := hex
  obtain ⟨I₁, hnd₁, _, hI₁⟩ := exists_nodup_valid_implies hI₀
  have hexk : ∃ k : Nat, ∃ J : List (Fin m),
      J.Nodup ∧ J.length = k ∧ ImpliesValidRows S.Valid S.RowSat J c :=
    ⟨I₁.length, I₁, hnd₁, rfl, hI₁⟩
  have hmu : validRowBlockMu S c = Nat.find hexk := by
    dsimp only [validRowBlockMu]; simp only [hexk, ↓reduceDIte]
  obtain ⟨I, hnd, hlen, himp⟩ := Nat.find_spec hexk
  refine ⟨I, hnd, by rw [hlen, hmu], himp, fun i₀ hi₀ hfilt => ?_⟩
  let I' := I.filter fun i => decide (i ≠ i₀)
  have hnd' : I'.Nodup := hnd.filter _
  have hlt : I'.length < I.length := by
    have hsub : I'.Sublist I := List.filter_sublist
    have hle := hsub.length_le
    have hne : I'.length ≠ I.length := by
      intro heq
      have hIeq : I' = I := hsub.eq_of_length heq
      have hm : i₀ ∈ I' := hIeq ▸ hi₀
      have hne0 := (List.mem_filter.mp hm).2
      simp at hne0
    omega
  have hmin := Nat.find_min hexk (by rw [← hlen]; exact hlt)
  exact hmin ⟨I', hnd', rfl, hfilt⟩

/-- Every unique neighbor `j ∈ ∂₁(I)` of a minimal valid-domain implicating subset `I` for `c`
must appear in `S.blameCols l.var` for some literal `l ∈ dedupLits c`. -/
theorem validRowBlock_uniqueNeighbors_le_width {N m colCount : Nat} {cnf : CNF N}
    (S : ValidRowBlockSystem N m colCount cnf) {I : List (Fin m)} {c : Clause N}
    (himp : ImpliesValidRows S.Valid S.RowSat I c)
    (hmin : ∀ i₀ ∈ I, ¬ ImpliesValidRows S.Valid S.RowSat (I.filter fun i => decide (i ≠ i₀)) c) :
    (uniqueNeighbors S.mat I).length ≤ S.blameDeg * clauseWidth c := by
  let blamed := (dedupLits c).flatMap fun l => S.blameCols l.var
  have hsub : ∀ j ∈ uniqueNeighbors S.mat I, j ∈ blamed := by
    intro j hj
    obtain ⟨i₀, hi₀, hA0, huniq, _⟩ := uniqueNeighbor_unique_row S.mat hj
    have hnot := hmin i₀ hi₀
    dsimp only [ImpliesValidRows] at hnot
    have hex_bad : ∃ a : Assignment N,
        S.Valid a ∧ (∀ i ∈ I.filter (fun i => decide (i ≠ i₀)), S.RowSat i a) ∧
          Clause.eval c a = false := by
      by_contra hno
      apply hnot
      intro a hval ha
      cases hc : Clause.eval c a with
      | true => rfl
      | false => exact False.elim (hno ⟨a, hval, ha, hc⟩)
    obtain ⟨a, hval, ha_sat, ha_false⟩ := hex_bad
    have ha_other : ∀ i ∈ I, i ≠ i₀ → S.RowSat i a := fun i hi hne =>
      ha_sat i (List.mem_filter.mpr ⟨hi, decide_eq_true hne⟩)
    obtain ⟨a', hval', ha'_sat, hdiff⟩ :=
      S.unique_flip_repair I j i₀ hi₀ hA0 huniq a hval ha_other
    have ha'_true : Clause.eval c a' = true := himp a' hval' ha'_sat
    obtain ⟨l, hl_dedup, hne_val⟩ := clause_diff_var_in_dedupLits ha_false ha'_true
    exact List.mem_flatMap.mpr ⟨l, hl_dedup, hdiff l.var hne_val⟩
  have hnd_u : (uniqueNeighbors S.mat I).Nodup := uniqueNeighbors_nodup S.mat I
  have h1 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd_u hsub
  have h2 := flatMap_len_le_mul (dedupLits c) (fun l => S.blameCols l.var) S.blameDeg
    (fun l _ => S.blameDeg_le l.var)
  exact Nat.le_trans h1 h2

/-- **General `(r, c)`-Boundary-Expander Resolution Width Lower Bound (`bsw_expander_width_lb`):**
for any `ValidRowBlockSystem S` with `2 ≤ S.r`, every valid `DAGResProof cnf` contains an
intermediate clause of medium row complexity `S.r / 2 < μ(c) ≤ S.r`, forcing
`S.cExp * (S.r / 2 + 1) ≤ S.blameDeg * π.width`. -/
theorem bsw_expander_width_lb {N m colCount : Nat} {cnf : CNF N}
    (S : ValidRowBlockSystem N m colCount cnf) (hr : 2 ≤ S.r) (π : DAGResProof cnf) :
    S.cExp * (S.r / 2 + 1) ≤ S.blameDeg * π.width := by
  have hunsat : cnf.Unsatisfiable := dagRes_sound π
  have hnil_imp : ImpliesValidRows S.Valid S.RowSat (List.finRange m) ([] : Clause N) := by
    intro a hval ha
    exfalso
    have hcnf_true : CNF.eval cnf a = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      rcases S.axiom_covered c hc with h0 | ⟨i, hi⟩
      · exact h0 a hval (fun _ h => by cases h)
      · exact hi a hval fun j hj => by
          obtain rfl := List.mem_singleton.mp hj
          exact ha j (List.mem_finRange j)
    have hf := hunsat a
    rw [hcnf_true] at hf; cases hf
  have hnil_gt : S.r < validRowBlockMu S ([] : Clause N) := by
    by_contra hle
    have hle' : validRowBlockMu S ([] : Clause N) ≤ S.r := by omega
    obtain ⟨I, hnd, hlen, himp, _⟩ := validRowBlockMu_spec S ⟨List.finRange m, hnil_imp⟩
    obtain ⟨a, hval, ha⟩ := S.local_sat I hnd (by rw [hlen]; exact hle')
    have hfalse := himp a hval ha
    cases hfalse
  have hstep_sub : ∀ (prev : List (Clause N)) (s : DAGResStep N),
      s.isValid cnf prev = true →
      (∀ c ∈ prev, ∃ I, ImpliesValidRows S.Valid S.RowSat I c) →
      (∃ I, ImpliesValidRows S.Valid S.RowSat I s.clause) ∧
      (validRowBlockMu S s.clause ≤ 1 ∨
        ∃ c₀ ∈ prev, validRowBlockMu S s.clause ≤ validRowBlockMu S c₀ ∨
        ∃ c₁ ∈ prev, ∃ c₂ ∈ prev,
          validRowBlockMu S s.clause ≤ validRowBlockMu S c₁ + validRowBlockMu S c₂) := by
    intro prev s hv hprev
    cases s with
    | axiomClause c =>
        have hc : c ∈ cnf := of_decide_eq_true hv
        rcases S.axiom_covered c hc with h0 | ⟨i, hi⟩
        · have hle0 := validRowBlockMu_le_of_implies S h0
          exact ⟨⟨[], h0⟩, Or.inl (Nat.le_trans hle0 (Nat.zero_le 1))⟩
        · exact ⟨⟨[i], hi⟩, Or.inl (validRowBlockMu_le_of_implies S hi)⟩
    | weaken idx c =>
        dsimp only [DAGResStep.isValid] at hv
        rcases hget : prev[idx]? with _ | c₀
        · rw [hget] at hv; cases hv
        · rw [hget] at hv
          have hc₀_mem : c₀ ∈ prev := List.mem_of_getElem? hget
          have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
            of_decide_eq_true (List.all_eq_true.mp hv l hl)
          obtain ⟨I₀, _, hlen₀, himp₀, _⟩ := validRowBlockMu_spec S (hprev c₀ hc₀_mem)
          have himp := impliesValidRows_weaken hsub himp₀
          have hle : validRowBlockMu S c ≤ validRowBlockMu S c₀ := by
            rw [← hlen₀]; exact validRowBlockMu_le_of_implies S himp
          exact ⟨⟨I₀, himp⟩, Or.inr ⟨c₀, hc₀_mem, Or.inl hle⟩⟩
    | resolve v iL iR c =>
        dsimp only [DAGResStep.isValid] at hv
        rcases hL : prev[iL]? with _ | cL
        · rw [hL] at hv; cases hv
        · rcases hR : prev[iR]? with _ | cR
          · rw [hL, hR] at hv; cases hv
          · rw [hL, hR] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
            obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hv
            have hcL_mem : cL ∈ prev := List.mem_of_getElem? hL
            have hcR_mem : cR ∈ prev := List.mem_of_getElem? hR
            obtain ⟨IL, _, hlenL, himpL, _⟩ := validRowBlockMu_spec S (hprev cL hcL_mem)
            obtain ⟨IR, _, hlenR, himpR, _⟩ := validRowBlockMu_spec S (hprev cR hcR_mem)
            have himp := impliesValidRows_resolve hsubL hsubR himpL himpR
            have hle : validRowBlockMu S c ≤ validRowBlockMu S cL + validRowBlockMu S cR := by
              have h1 := validRowBlockMu_le_of_implies S himp
              rw [List.length_append, hlenL, hlenR] at h1
              exact h1
            exact ⟨⟨IL ++ IR, himp⟩,
              Or.inr ⟨cL, hcL_mem, Or.inr ⟨cL, hcL_mem, cR, hcR_mem, hle⟩⟩⟩
  have hwalk : ∀ (ss : List (DAGResStep N)) (prev : List (Clause N)),
      dagStepsValid cnf prev ss = true →
      (∀ c ∈ prev,
        (∃ I, ImpliesValidRows S.Valid S.RowSat I c) ∧ validRowBlockMu S c ≤ S.r / 2) →
      (∃ s ∈ ss, S.r / 2 < validRowBlockMu S s.clause) →
      ∃ s ∈ ss, (∃ I, ImpliesValidRows S.Valid S.RowSat I s.clause) ∧
        S.r / 2 < validRowBlockMu S s.clause ∧ validRowBlockMu S s.clause ≤ S.r := by
    intro ss
    induction ss with
    | nil => intro _ _ _ ⟨_, h, _⟩; cases h
    | cons s rest ih =>
        intro prev hv hprev hbig
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        obtain ⟨hex_s, hsub_s⟩ := hstep_sub prev s hv.1 (fun c hc => (hprev c hc).1)
        by_cases hgt : S.r / 2 < validRowBlockMu S s.clause
        · refine ⟨s, List.mem_cons_self, hex_s, hgt, ?_⟩
          rcases hsub_s with h1 | ⟨c₀, hc₀, hle0 | ⟨c₁, hc₁, c₂, hc₂, hle12⟩⟩
          · omega
          · have := (hprev c₀ hc₀).2; omega
          · have h1 := (hprev c₁ hc₁).2
            have h2 := (hprev c₂ hc₂).2
            omega
        · have hle_s : validRowBlockMu S s.clause ≤ S.r / 2 := by omega
          have hbig_rest : ∃ s' ∈ rest, S.r / 2 < validRowBlockMu S s'.clause := by
            obtain ⟨s', hs', hgt'⟩ := hbig
            rcases List.mem_cons.mp hs' with rfl | hrest
            · exact False.elim (hgt hgt')
            · exact ⟨s', hrest, hgt'⟩
          have hprev' : ∀ c ∈ prev ++ [s.clause],
              (∃ I, ImpliesValidRows S.Valid S.RowSat I c) ∧ validRowBlockMu S c ≤ S.r / 2 := by
            intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hprev c h1
            · obtain rfl := List.mem_singleton.mp h2
              exact ⟨hex_s, hle_s⟩
          obtain ⟨s', hs', hex', hgt', hle'⟩ := ih (prev ++ [s.clause]) hv.2 hprev' hbig_rest
          exact ⟨s', List.mem_cons_of_mem s hs', hex', hgt', hle'⟩
  have hbig_last : ∃ s ∈ π.steps, S.r / 2 < validRowBlockMu S s.clause := by
    refine ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, ?_⟩
    rw [π.last_nil]; omega
  obtain ⟨sStar, hsStar_mem, hexStar, hgtStar, hleStar⟩ :=
    hwalk π.steps [] π.valid (fun _ h => by cases h) hbig_last
  obtain ⟨IStar, hndStar, hlenStar, himpStar, hminStar⟩ := validRowBlockMu_spec S hexStar
  have hI_le : IStar.length ≤ S.r := by rw [hlenStar]; exact hleStar
  have hexp := S.boundary_exp IStar hndStar hI_le
  have hw_s := validRowBlock_uniqueNeighbors_le_width S himpStar hminStar
  have hw_pi : clauseWidth sStar.clause ≤ π.width := clauseWidth_le_dagStepsWidth hsStar_mem
  have hmul_le : S.cExp * (S.r / 2 + 1) ≤ S.cExp * IStar.length :=
    Nat.mul_le_mul_left S.cExp (by omega)
  have hw_mul : S.blameDeg * clauseWidth sStar.clause ≤ S.blameDeg * π.width :=
    Nat.mul_le_mul_left S.blameDeg hw_pi
  exact Nat.le_trans hmul_le (Nat.le_trans hexp (Nat.le_trans hw_s hw_mul))

/-! ## Section 3: Variable-Projection & Partial-Restriction Pullback for `DAGResProof` -/

/-- Test whether literal `l : Lit N₁` is fixed to `true` under `varMap : Fin N₁ → Sum Bool (Fin N₂)`. -/
def litFixedTrue {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) (l : Lit N₁) : Bool :=
  match varMap l.var with
  | Sum.inl b => b == l.sign
  | Sum.inr _ => false

/-- Test whether clause `c : Clause N₁` contains any literal fixed to `true` by `varMap`. -/
def clauseFixedTrue {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) (c : Clause N₁) : Bool :=
  c.any (litFixedTrue varMap)

/-- Project an unsatisfied clause `c : Clause N₁` along `varMap`, dropping falsified fixed literals
and renaming surviving `Sum.inr u` literals to `Lit N₂`. -/
def projClause {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) (c : Clause N₁) : Clause N₂ :=
  c.filterMap fun l =>
    match varMap l.var with
    | Sum.inl _ => none
    | Sum.inr u => some ⟨u, l.sign⟩

/-- Projecting a clause along `varMap` never increases `clauseWidth`. -/
theorem clauseWidth_projClause_le {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (c : Clause N₁) :
    clauseWidth (projClause varMap c) ≤ clauseWidth c := by
  have hsub : ∀ x ∈ dedupLits (projClause varMap c),
      x ∈ projClause varMap (dedupLits c) := by
    intro x hx
    have hx' := mem_dedupLits.mp hx
    obtain ⟨l, hl_c, hmap⟩ := List.mem_filterMap.mp hx'
    exact List.mem_filterMap.mpr ⟨l, mem_dedupLits.mpr hl_c, hmap⟩
  have h1 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
    (nodup_dedupLits _) hsub
  have h2 : (projClause varMap (dedupLits c)).length ≤ (dedupLits c).length :=
    List.length_filterMap_le _ _
  exact Nat.le_trans h1 h2

private def projStepEmit {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (mapped : List (Option Nat)) (s : DAGResStep N₁) : DAGResStep N₂ :=
  let c' := projClause varMap s.clause
  match s with
  | .axiomClause _ => .axiomClause c'
  | .weaken idx _ =>
      match mapped[idx]? with
      | some (some j) => .weaken j c'
      | _ => .weaken 0 c'
  | .resolve v iL iR _ =>
      match varMap v with
      | Sum.inl true =>
          match mapped[iR]? with
          | some (some jR) => .weaken jR c'
          | _ => .weaken 0 c'
      | Sum.inl false =>
          match mapped[iL]? with
          | some (some jL) => .weaken jL c'
          | _ => .weaken 0 c'
      | Sum.inr u =>
          match mapped[iL]?, mapped[iR]? with
          | some (some jL), some (some jR) => .resolve u jL jR c'
          | _, _ => .weaken 0 c'

private theorem projStepEmit_clause {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (mapped : List (Option Nat)) (s : DAGResStep N₁) :
    (projStepEmit varMap mapped s).clause = projClause varMap s.clause := by
  cases s with
  | axiomClause _ => rfl
  | weaken idx _ =>
      dsimp only [projStepEmit]
      cases mapped[idx]? with
      | none => rfl
      | some o => cases o <;> rfl
  | resolve v iL iR _ =>
      dsimp only [projStepEmit]
      cases varMap v with
      | inl b =>
          cases b with
          | false =>
              cases mapped[iL]? with
              | none => rfl
              | some o => cases o <;> rfl
          | true =>
              cases mapped[iR]? with
              | none => rfl
              | some o => cases o <;> rfl
      | inr u =>
          cases mapped[iL]? with
          | none => rfl
          | some oL =>
              cases oL with
              | none => rfl
              | some jL =>
                  cases mapped[iR]? with
                  | none => rfl
                  | some oR => cases oR <;> rfl

private def projStepsAux {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) :
    List (Clause N₁) → List (Option Nat) → List (DAGResStep N₂) →
    List (DAGResStep N₁) → List (DAGResStep N₂)
  | _, _, acc, [] => acc
  | origPrev, mapped, acc, s :: ss =>
      if clauseFixedTrue varMap s.clause then
        projStepsAux varMap (origPrev ++ [s.clause]) (mapped ++ [none]) acc ss
      else
        let newStep := projStepEmit varMap mapped s
        projStepsAux varMap (origPrev ++ [s.clause]) (mapped ++ [some acc.length])
          (acc ++ [newStep]) ss

private theorem projStepsAux_clauses {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂)) :
    ∀ (origPrev : List (Clause N₁)) (mapped : List (Option Nat))
      (acc : List (DAGResStep N₂)) (ss : List (DAGResStep N₁)),
      (projStepsAux varMap origPrev mapped acc ss).map DAGResStep.clause =
        acc.map DAGResStep.clause ++
          (ss.filter fun s => !clauseFixedTrue varMap s.clause).map
            (fun s => projClause varMap s.clause) := by
  intro origPrev mapped acc ss
  induction ss generalizing origPrev mapped acc with
  | nil => exact (List.append_nil _).symm
  | cons s ss ih =>
      dsimp only [projStepsAux]
      cases hft : clauseFixedTrue varMap s.clause with
      | true =>
          simp only [↓reduceIte, ih, List.filter_cons, hft, Bool.not_true, Bool.false_eq_true]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ih, List.map_append, List.map_cons,
            List.map_nil, projStepEmit_clause, List.filter_cons, hft, Bool.not_false,
            List.append_assoc, List.cons_append, List.nil_append]

private def ProjInv {N₁ N₂ : Nat} (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (origPrev : List (Clause N₁)) (mapped : List (Option Nat))
    (acc : List (DAGResStep N₂)) : Prop :=
  mapped.length = origPrev.length ∧
  ∀ i (hi : i < origPrev.length),
    match mapped[i]? with
    | some none => clauseFixedTrue varMap origPrev[i] = true
    | some (some j) =>
        j < acc.length ∧
        clauseFixedTrue varMap origPrev[i] = false ∧
        (acc[j]?.map DAGResStep.clause) = some (projClause varMap origPrev[i])
    | none => False

private theorem projStepEmit_valid {N₁ N₂ : Nat} {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (hax : ∀ c ∈ cnf₁, clauseFixedTrue varMap c = false → projClause varMap c ∈ cnf₂)
    {origPrev : List (Clause N₁)} {mapped : List (Option Nat)} {acc : List (DAGResStep N₂)}
    {s : DAGResStep N₁}
    (hinv : ProjInv varMap origPrev mapped acc)
    (hs : s.isValid cnf₁ origPrev = true)
    (hnf : clauseFixedTrue varMap s.clause = false) :
    (projStepEmit varMap mapped s).isValid cnf₂ (acc.map DAGResStep.clause) = true := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf₁ := of_decide_eq_true hs
      exact decide_eq_true (hax c hc hnf)
  | weaken idx c =>
      dsimp only [DAGResStep.clause] at hnf
      dsimp only [DAGResStep.isValid] at hs
      rcases hget : origPrev[idx]? with _ | c₀
      · rw [hget] at hs; cases hs
      · rw [hget] at hs
        have hlt : idx < origPrev.length := (List.getElem?_eq_some_iff.mp hget).1
        have hc₀_eq : origPrev[idx] = c₀ := (List.getElem?_eq_some_iff.mp hget).2
        have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt0 =>
          of_decide_eq_true (List.all_eq_true.mp hs lt hlt0)
        have hi := hinv.2 idx hlt
        rw [hc₀_eq] at hi
        rcases hm : mapped[idx]? with _ | o
        · rw [hm] at hi; cases hi
        · rw [hm] at hi
          rcases o with _ | j
          · exfalso
            obtain ⟨lt, hlt0, hft⟩ := List.any_eq_true.mp hi
            have hc_ft : clauseFixedTrue varMap c = true :=
              List.any_eq_true.mpr ⟨lt, hsub lt hlt0, hft⟩
            rw [hc_ft] at hnf; cases hnf
          · obtain ⟨_, _, hacc⟩ := hi
            dsimp only [projStepEmit]
            rw [hm]
            dsimp only [DAGResStep.isValid]
            rw [List.getElem?_map, hacc]
            refine List.all_eq_true.mpr fun x hx => ?_
            obtain ⟨lt, hlt0, hmap⟩ := List.mem_filterMap.mp hx
            exact decide_eq_true (List.mem_filterMap.mpr ⟨lt, hsub lt hlt0, hmap⟩)
  | resolve v iL iR c =>
      dsimp only [DAGResStep.clause] at hnf
      dsimp only [DAGResStep.isValid] at hs
      rcases hL : origPrev[iL]? with _ | cL
      · rw [hL] at hs; cases hs
      · rcases hR : origPrev[iR]? with _ | cR
        · rw [hL, hR] at hs; cases hs
        · rw [hL, hR] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
          obtain ⟨⟨⟨hvT, hvF⟩, hsubL⟩, hsubR⟩ := hs
          have hltL : iL < origPrev.length := (List.getElem?_eq_some_iff.mp hL).1
          have hltR : iR < origPrev.length := (List.getElem?_eq_some_iff.mp hR).1
          have hcL_eq : origPrev[iL] = cL := (List.getElem?_eq_some_iff.mp hL).2
          have hcR_eq : origPrev[iR] = cR := (List.getElem?_eq_some_iff.mp hR).2
          have hiL := hinv.2 iL hltL; rw [hcL_eq] at hiL
          have hiR := hinv.2 iR hltR; rw [hcR_eq] at hiR
          dsimp only [projStepEmit]
          cases hvm : varMap v with
          | inl b =>
              cases b with
              | true =>
                  rcases hmR : mapped[iR]? with _ | oR
                  · rw [hmR] at hiR; cases hiR
                  · rw [hmR] at hiR
                    rcases oR with _ | jR
                    · exfalso
                      obtain ⟨lt, hltR0, hft⟩ := List.any_eq_true.mp hiR
                      rcases hsubR lt hltR0 with rfl | hinc
                      · dsimp only [litFixedTrue] at hft
                        rw [hvm] at hft; cases hft
                      · have hc_ft : clauseFixedTrue varMap c = true :=
                          List.any_eq_true.mpr ⟨lt, hinc, hft⟩
                        rw [hc_ft] at hnf; cases hnf
                    · obtain ⟨_, _, haccR⟩ := hiR
                      dsimp only [DAGResStep.isValid]
                      rw [List.getElem?_map, haccR]
                      refine List.all_eq_true.mpr fun x hx => ?_
                      obtain ⟨lt, hltR0, hmap⟩ := List.mem_filterMap.mp hx
                      rcases hsubR lt hltR0 with rfl | hinc
                      · rw [hvm] at hmap; cases hmap
                      · exact decide_eq_true (List.mem_filterMap.mpr ⟨lt, hinc, hmap⟩)
              | false =>
                  rcases hmL : mapped[iL]? with _ | oL
                  · rw [hmL] at hiL; cases hiL
                  · rw [hmL] at hiL
                    rcases oL with _ | jL
                    · exfalso
                      obtain ⟨lt, hltL0, hft⟩ := List.any_eq_true.mp hiL
                      rcases hsubL lt hltL0 with rfl | hinc
                      · dsimp only [litFixedTrue] at hft
                        rw [hvm] at hft; cases hft
                      · have hc_ft : clauseFixedTrue varMap c = true :=
                          List.any_eq_true.mpr ⟨lt, hinc, hft⟩
                        rw [hc_ft] at hnf; cases hnf
                    · obtain ⟨_, _, haccL⟩ := hiL
                      dsimp only [DAGResStep.isValid]
                      rw [List.getElem?_map, haccL]
                      refine List.all_eq_true.mpr fun x hx => ?_
                      obtain ⟨lt, hltL0, hmap⟩ := List.mem_filterMap.mp hx
                      rcases hsubL lt hltL0 with rfl | hinc
                      · rw [hvm] at hmap; cases hmap
                      · exact decide_eq_true (List.mem_filterMap.mpr ⟨lt, hinc, hmap⟩)
          | inr u =>
              rcases hmL : mapped[iL]? with _ | oL
              · rw [hmL] at hiL; cases hiL
              · rw [hmL] at hiL
                rcases oL with _ | jL
                · exfalso
                  obtain ⟨lt, hltL0, hft⟩ := List.any_eq_true.mp hiL
                  rcases hsubL lt hltL0 with rfl | hinc
                  · dsimp only [litFixedTrue] at hft
                    rw [hvm] at hft; cases hft
                  · have hc_ft : clauseFixedTrue varMap c = true :=
                      List.any_eq_true.mpr ⟨lt, hinc, hft⟩
                    rw [hc_ft] at hnf; cases hnf
                · rcases hmR : mapped[iR]? with _ | oR
                  · rw [hmR] at hiR; cases hiR
                  · rw [hmR] at hiR
                    rcases oR with _ | jR
                    · exfalso
                      obtain ⟨lt, hltR0, hft⟩ := List.any_eq_true.mp hiR
                      rcases hsubR lt hltR0 with rfl | hinc
                      · dsimp only [litFixedTrue] at hft
                        rw [hvm] at hft; cases hft
                      · have hc_ft : clauseFixedTrue varMap c = true :=
                          List.any_eq_true.mpr ⟨lt, hinc, hft⟩
                        rw [hc_ft] at hnf; cases hnf
                    · obtain ⟨_, _, haccL⟩ := hiL
                      obtain ⟨_, _, haccR⟩ := hiR
                      dsimp only [DAGResStep.isValid]
                      rw [List.getElem?_map, List.getElem?_map, haccL, haccR]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true]
                      have huT : ⟨u, true⟩ ∈ projClause varMap cL :=
                        List.mem_filterMap.mpr ⟨⟨v, true⟩, hvT, by simp [hvm]⟩
                      have huF : ⟨u, false⟩ ∈ projClause varMap cR :=
                        List.mem_filterMap.mpr ⟨⟨v, false⟩, hvF, by simp [hvm]⟩
                      refine ⟨⟨⟨huT, huF⟩, ?_⟩, ?_⟩
                      · intro x hx
                        obtain ⟨lt, hlt0, hmap⟩ := List.mem_filterMap.mp hx
                        rcases hsubL lt hlt0 with rfl | hinc
                        · simp only [hvm, Option.some.injEq] at hmap
                          exact Or.inl hmap.symm
                        · exact Or.inr (List.mem_filterMap.mpr ⟨lt, hinc, hmap⟩)
                      · intro x hx
                        obtain ⟨lt, hlt0, hmap⟩ := List.mem_filterMap.mp hx
                        rcases hsubR lt hlt0 with rfl | hinc
                        · simp only [hvm, Option.some.injEq] at hmap
                          exact Or.inl hmap.symm
                        · exact Or.inr (List.mem_filterMap.mpr ⟨lt, hinc, hmap⟩)

private theorem dagStepsValid_append_local {n : Nat} {cnf : CNF n}
    {s₁ s₂ : List (DAGResStep n)} :
    ∀ {prev : List (Clause n)},
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ &&
          dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil =>
      intro prev
      simp only [List.nil_append, dagStepsValid, List.map_nil, List.append_nil, Bool.true_and]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
        List.singleton_append, Bool.and_assoc]
      rfl

private theorem projStepsAux_valid {N₁ N₂ : Nat} {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (hax : ∀ c ∈ cnf₁, clauseFixedTrue varMap c = false → projClause varMap c ∈ cnf₂) :
    ∀ (ss : List (DAGResStep N₁)) (origPrev : List (Clause N₁))
      (mapped : List (Option Nat)) (acc : List (DAGResStep N₂)),
      ProjInv varMap origPrev mapped acc →
      dagStepsValid cnf₂ [] acc = true →
      dagStepsValid cnf₁ origPrev ss = true →
      dagStepsValid cnf₂ [] (projStepsAux varMap origPrev mapped acc ss) = true := by
  intro ss
  induction ss with
  | nil => intro _ _ acc _ hacc _; exact hacc
  | cons s ss ih =>
      intro origPrev mapped acc hinv hacc hss
      simp only [dagStepsValid, Bool.and_eq_true] at hss
      dsimp only [projStepsAux]
      cases hft : clauseFixedTrue varMap s.clause with
      | true =>
          simp only [↓reduceIte]
          refine ih (origPrev ++ [s.clause]) (mapped ++ [none]) acc ?_ hacc hss.2
          refine ⟨by rw [List.length_append, List.length_append, List.length_singleton,
            List.length_singleton, hinv.1], fun i hi => ?_⟩
          rw [List.length_append, List.length_singleton] at hi
          let orig' := origPrev ++ [s.clause]
          let map' := mapped ++ [none]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · have hprev_i : orig'[i] = origPrev[i] := List.getElem_append_left hlt
            have hm_i : map'[i]? = mapped[i]? :=
              List.getElem?_append_left (by rw [hinv.1]; exact hlt)
            change (match map'[i]? with | some none => _ | some (some _) => _ | none => False)
            rw [hm_i, hprev_i]
            exact hinv.2 i hlt
          · subst heq
            have hm_i : map'[origPrev.length]? = some none := by
              dsimp only [map']
              rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self]
              rfl
            have hprev_i : orig'[origPrev.length] = s.clause := by
              dsimp only [orig']
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
            change (match map'[origPrev.length]? with
              | some none => _ | some (some _) => _ | none => False)
            rw [hm_i, hprev_i]
            exact hft
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          let newStep := projStepEmit varMap mapped s
          have hstep_v := projStepEmit_valid varMap hax hinv hss.1 hft
          have hacc' : dagStepsValid cnf₂ [] (acc ++ [newStep]) = true := by
            rw [dagStepsValid_append_local, List.nil_append, Bool.and_eq_true]
            exact ⟨hacc, by dsimp only [dagStepsValid]; rw [hstep_v]; rfl⟩
          refine ih (origPrev ++ [s.clause]) (mapped ++ [some acc.length]) (acc ++ [newStep])
            ?_ hacc' hss.2
          refine ⟨by rw [List.length_append, List.length_append, List.length_singleton,
            List.length_singleton, hinv.1], fun i hi => ?_⟩
          rw [List.length_append, List.length_singleton] at hi
          let orig' := origPrev ++ [s.clause]
          let map' := mapped ++ [some acc.length]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · have hprev_i : orig'[i] = origPrev[i] := List.getElem_append_left hlt
            have hm_i : map'[i]? = mapped[i]? :=
              List.getElem?_append_left (by rw [hinv.1]; exact hlt)
            change (match map'[i]? with | some none => _ | some (some _) => _ | none => False)
            rw [hm_i, hprev_i]
            have hi0 := hinv.2 i hlt
            rcases hm0 : mapped[i]? with _ | o
            · rw [hm0] at hi0; cases hi0
            · rw [hm0] at hi0
              rcases o with _ | j
              · exact hi0
              · obtain ⟨hj, hnf0, heq_c⟩ := hi0
                refine ⟨by rw [List.length_append, List.length_singleton]; omega, hnf0, ?_⟩
                rw [List.getElem?_append_left hj]
                exact heq_c
          · subst heq
            have hm_i : map'[origPrev.length]? = some (some acc.length) := by
              dsimp only [map']
              rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self]
              rfl
            have hprev_i : orig'[origPrev.length] = s.clause := by
              dsimp only [orig']
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
            change (match map'[origPrev.length]? with
              | some none => _ | some (some _) => _ | none => False)
            rw [hm_i, hprev_i]
            refine ⟨by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
              hft, ?_⟩
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            dsimp only [List.getElem?_cons_zero, Option.map_some, newStep]
            exact congrArg some (projStepEmit_clause varMap mapped s)

/-- **Partial-Restriction & Variable-Projection Pullback (`projectDAGResProof`):**
any `DAGResProof cnf₁` projects along `varMap : Fin N₁ → Sum Bool (Fin N₂)` to a valid
`DAGResProof cnf₂` whenever every non-fixed-true axiom of `cnf₁` projects into `cnf₂`. -/
def projectDAGResProof {N₁ N₂ : Nat} {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (hax : ∀ c ∈ cnf₁, clauseFixedTrue varMap c = false → projClause varMap c ∈ cnf₂)
    (π : DAGResProof cnf₁) : DAGResProof cnf₂ := by
  let steps' := projStepsAux varMap [] [] [] π.steps
  have hcl : steps'.map DAGResStep.clause =
      (π.steps.filter fun s => !clauseFixedTrue varMap s.clause).map
        (fun s => projClause varMap s.clause) := by
    simpa [steps'] using projStepsAux_clauses varMap [] [] [] π.steps
  have hlast_in_filt : π.steps.getLast π.nonempty ∈
      π.steps.filter (fun s => !clauseFixedTrue varMap s.clause) := by
    refine List.mem_filter.mpr ⟨List.getLast_mem π.nonempty, ?_⟩
    rw [π.last_nil]; rfl
  have hne' : steps' ≠ [] := by
    intro hnil
    rw [hnil, List.map_nil] at hcl
    have hmem : projClause varMap (π.steps.getLast π.nonempty).clause ∈
        ([] : List (Clause N₂)) := by
      rw [hcl]
      exact List.mem_map.mpr ⟨_, hlast_in_filt, rfl⟩
    cases hmem
  have hval' : dagStepsValid cnf₂ [] steps' = true :=
    projStepsAux_valid varMap hax π.steps [] [] [] ⟨rfl, fun _ hi => by cases hi⟩ rfl π.valid
  have hlast' : (steps'.getLast hne').clause = [] := by
    have hmap_ne : (steps'.map DAGResStep.clause) ≠ [] :=
      fun h => hne' (List.map_eq_nil_iff.mp h)
    have h1 : (steps'.map DAGResStep.clause).getLast hmap_ne = (steps'.getLast hne').clause :=
      List.getLast_map hmap_ne
    rw [← h1]
    let sLast := π.steps.getLast π.nonempty
    let pref := π.steps.dropLast
    have hsLast_cl : sLast.clause = [] := π.last_nil
    have hpref : π.steps = pref ++ [sLast] :=
      (List.dropLast_append_getLast π.nonempty).symm
    have hft_last : (!clauseFixedTrue varMap sLast.clause) = true := by
      rw [hsLast_cl]; rfl
    have hcl_end : steps'.map DAGResStep.clause =
        ((pref.filter fun s => !clauseFixedTrue varMap s.clause).map
          (fun s => projClause varMap s.clause)) ++
        [projClause varMap sLast.clause] := by
      rw [hcl, hpref]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, hft_last, ↓reduceIte,
        List.map_append, List.map_singleton]
    have hlast_eq : (steps'.map DAGResStep.clause).getLast hmap_ne =
        projClause varMap sLast.clause := by
      simp only [hcl_end, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_singleton]
    rw [hlast_eq, hsLast_cl]
    rfl
  exact ⟨steps', hval', hne', hlast'⟩

/-- `projectDAGResProof` never increases proof size (`.size`) or proof width (`.width`). -/
theorem projectDAGResProof_size_and_width_le {N₁ N₂ : Nat} {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (hax : ∀ c ∈ cnf₁, clauseFixedTrue varMap c = false → projClause varMap c ∈ cnf₂)
    (π : DAGResProof cnf₁) :
    (projectDAGResProof varMap hax π).size ≤ π.size ∧
    (projectDAGResProof varMap hax π).width ≤ π.width := by
  have hcl : (projectDAGResProof varMap hax π).steps.map DAGResStep.clause =
      (π.steps.filter fun s => !clauseFixedTrue varMap s.clause).map
        (fun s => projClause varMap s.clause) := by
    simpa [projectDAGResProof] using projStepsAux_clauses varMap [] [] [] π.steps
  refine ⟨?_, ?_⟩
  · have hlen := congrArg List.length hcl
    simp only [List.length_map] at hlen
    dsimp only [DAGResProof.size]
    rw [hlen]
    exact List.length_filter_le _ _
  · refine dagStepsWidth_le_of_all fun s' hs' => ?_
    have hc_mem : s'.clause ∈ (projectDAGResProof varMap hax π).steps.map DAGResStep.clause :=
      List.mem_map.mpr ⟨s', hs', rfl⟩
    rw [hcl] at hc_mem
    obtain ⟨s, hs_filt, heq⟩ := List.mem_map.mp hc_mem
    have hs_in : s ∈ π.steps := (List.mem_filter.mp hs_filt).1
    rw [← heq]
    exact Nat.le_trans (clauseWidth_projClause_le varMap s.clause)
      (clauseWidth_le_dagStepsWidth hs_in)

/-! ## Section 4: `Ω(n)` Width & `2^{Ω(n)}` `DAGRes` Lower Bounds on `Mod_2`, `Mod_3`, & Universal CNFs -/

/-- **Boundary-Expander `Mod_3` Width & Exponential `DAGRes` Lower Bound
(`mod3LinearSystem_dagRes_exp_lower_bound`):**
for any `(r, c)`-boundary expander `A : F2Matrix m n` (`1 ≤ c`, `2 ≤ r`, `1 ≤ n`) of row weight
`≤ D` and any `b : Fin m → ZMod 3`, every `π : DAGResProof (mod3LinearSystemCNF A b)` satisfies
`c * (r / 2 + 1) ≤ π.width` and `2 ^ ((c * (r / 2 + 1) - max 2 (2 * D)) ^ 2 / (16 * n)) ≤ π.size`. -/
theorem mod3LinearSystem_dagRes_exp_lower_bound {m n r c D : Nat}
    (A : F2Matrix m n) (b : Fin m → ZMod 3)
    (_hn : 1 ≤ n) (hwt : HasBoundedRowWeight A D) (hexp : IsBoundaryExpander A r c)
    (hc : 1 ≤ c) (hr : 2 ≤ r) :
    (∀ π : DAGResProof (mod3LinearSystemCNF A b), c * (r / 2 + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (mod3LinearSystemCNF A b),
      2 ^ ((c * (r / 2 + 1) - max 2 (2 * D)) ^ 2 / (16 * n)) ≤ π.size) := by
  let S : ValidRowBlockSystem (2 * n) m n (mod3LinearSystemCNF A b) :=
    { Valid := Mod3ValidAssign
      RowSat := fun i a => zmodRowEval A (mod3ColVal a) i = b i
      mat := A
      r := r
      cExp := c
      blameDeg := 1
      blameCols := fun w => [⟨w.val / 2, by omega⟩]
      blameDeg_le := fun _ => Nat.le_refl 1
      boundary_exp := hexp
      axiom_covered := fun cl hcl => by
        dsimp only [mod3LinearSystemCNF] at hcl
        rcases List.mem_append.mp hcl with hexcl | hrows
        · left
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hexcl
          intro a hval _
          have hj := hval j
          dsimp only [mod3ExclClause, Clause.eval, Lit.eval]
          cases h1 : a (mod3VarU j) <;> cases h2 : a (mod3VarV j) <;> simp_all
        · right
          obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hrows
          refine ⟨i, fun a hval ha => ?_⟩
          have hi : zmodRowEval A (mod3ColVal a) i = b i := ha i List.mem_cons_self
          have hev : (mod3RowClauses (rowSupport A i) (b i)).eval a = true := by
            rw [mod3RowClauses_eval (rowSupport_nodup A i) (b i) a (fun j _ => hval j)]
            exact decide_eq_true hi
          exact (CNF.eval_eq_true_iff _ a).mp hev cl hci
      local_sat := fun I hnd hlen => mod3BoundaryExpander_subsys_sat A hexp hc b I hnd hlen
      unique_flip_repair := fun I j i₀ hi₀ hA0 huniq a hval ha_other => by
        obtain ⟨a', hval', ha'_sat, hdiff⟩ :=
          mod3_unique_flip_repair A b I j i₀ hi₀ hA0 huniq a hval ha_other
        refine ⟨a', hval', ha'_sat, fun w hw => ?_⟩
        rcases hdiff w hw with rfl | rfl
        · refine List.mem_singleton.mpr (Fin.ext ?_)
          dsimp only [mod3VarU]; omega
        · refine List.mem_singleton.mpr (Fin.ext ?_)
          dsimp only [mod3VarV]; omega }
  have hw_all : ∀ π : DAGResProof (mod3LinearSystemCNF A b), c * (r / 2 + 1) ≤ π.width :=
    fun π => by
      have h := bsw_expander_width_lb S hr π
      simpa only [S, Nat.one_mul] using h
  obtain ⟨_, _, hcnf_w, _⟩ := mod3LinearSystemCNF_props A b hwt
  refine ⟨hw_all, fun π => ?_⟩
  have hbsw := bsw_dag_width_to_size hw_all π
  have h16 : 8 * (2 * n) = 16 * n := by omega
  rw [h16] at hbsw
  refine Nat.le_trans (Nat.pow_le_pow_right (by omega) ?_) hbsw
  have hsub : c * (r / 2 + 1) - max 2 (2 * D) ≤
      c * (r / 2 + 1) - cnfWidth (mod3LinearSystemCNF A b) := by omega
  exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)

/-- Explicit `Ω(n)` width and `2^{Ω(n)}` `DAGRes` size lower bounds on `expanderMod2CNF n`
for every `1208 ≤ n`. -/
theorem expanderMod2CNF_dagRes_lower_bound {n : Nat} (hn : 1208 ≤ n) :
    (∀ π : DAGResProof (expanderMod2CNF n), 2 * ((n / 604) / 2 + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (expanderMod2CNF n),
      2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size) := by
  have hn0 : n ≠ 0 := by omega
  have hdef : expanderMod2CNF n = f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
    simp [expanderMod2CNF, hn0]
  rw [hdef]
  exact absrw_f2LinearSystem_dagRes_exp_lower_bound (explicitExpanderMat n) (expanderMod2RHS n)
    (explicitExpanderMat_rowWeight_le_8 n (by omega))
    (explicitExpanderMat_boundary_expander n (by omega))
    (by omega) (by omega)

/-- Explicit `Ω(n)` width and `2^{Ω(n)}` `DAGRes` size lower bounds on `expanderMod3CNF n`
for every `1208 ≤ n`. -/
theorem expanderMod3CNF_dagRes_lower_bound {n : Nat} (hn : 1208 ≤ n) :
    (∀ π : DAGResProof (expanderMod3CNF n), 2 * ((n / 604) / 2 + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (expanderMod3CNF n),
      2 ^ ((2 * ((n / 604) / 2 + 1) - 16) ^ 2 / (16 * n)) ≤ π.size) := by
  have hn0 : n ≠ 0 := by omega
  have hdef : expanderMod3CNF n =
      mod3LinearSystemCNF (explicitExpanderMat n) (expanderMod3RHS n) := by
    simp [expanderMod3CNF, hn0]
  rw [hdef]
  have h := mod3LinearSystem_dagRes_exp_lower_bound (explicitExpanderMat n) (expanderMod3RHS n)
    (by omega) (explicitExpanderMat_rowWeight_le_8 n (by omega))
    (explicitExpanderMat_boundary_expander n (by omega))
    (by omega) (by omega)
  have hmax : max 2 (2 * 8) = 16 := by decide
  rw [hmax] at h
  exact h

/-- Variable map projecting `universalExpanderKCNF n` onto `expanderMod2CNF n` via `z := true`
and `y := false`. -/
def univToMod2VarMap (n : Nat) : Fin (3 * n + 1) → Sum Bool (Fin n) :=
  fun w =>
    if hw0 : w.val = 0 then Sum.inl true
    else if hw1 : w.val < 1 + n then Sum.inr ⟨w.val - 1, by omega⟩
    else Sum.inl false

/-- Variable map projecting `universalExpanderKCNF n` onto `expanderMod3CNF n` via `z := false`
and `x := false`. -/
def univToMod3VarMap (n : Nat) : Fin (3 * n + 1) → Sum Bool (Fin (2 * n)) :=
  fun w =>
    if hw0 : w.val = 0 then Sum.inl false
    else if hw1 : w.val < 1 + n then Sum.inl false
    else Sum.inr ⟨w.val - (1 + n), by omega⟩

private theorem univToMod2VarMap_sel (n : Nat) :
    univToMod2VarMap n (univSelVar n) = Sum.inl true := rfl

private theorem univToMod2VarMap_mod2 {n : Nat} (j : Fin n) :
    univToMod2VarMap n (univMod2Var j) = Sum.inr j := by
  dsimp only [univToMod2VarMap, univMod2Var]
  have h0 : 1 + j.val ≠ 0 := by omega
  have h1 : 1 + j.val < 1 + n := by omega
  simp only [h0, ↓reduceDIte, h1]
  congr 1; apply Fin.ext; dsimp; omega

private theorem univToMod3VarMap_sel (n : Nat) :
    univToMod3VarMap n (univSelVar n) = Sum.inl false := rfl

private theorem univToMod3VarMap_mod3 {n : Nat} (k : Fin (2 * n)) :
    univToMod3VarMap n (univMod3Var k) = Sum.inr k := by
  dsimp only [univToMod3VarMap, univMod3Var]
  have h0 : 1 + n + k.val ≠ 0 := by omega
  have h1 : ¬ (1 + n + k.val < 1 + n) := by omega
  simp only [h0, ↓reduceDIte, h1]
  congr 1; apply Fin.ext; dsimp; omega

private theorem univToMod2_axiom_ok {n : Nat} :
    ∀ C ∈ universalExpanderKCNF n,
      clauseFixedTrue (univToMod2VarMap n) C = false →
      projClause (univToMod2VarMap n) C ∈ expanderMod2CNF n := by
  intro C hC hnf
  dsimp only [universalExpanderKCNF] at hC
  rcases List.mem_append.mp hC with hm2 | hm3
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm2
    have hproj : projClause (univToMod2VarMap n) (guardMod2Clause c) = c := by
      dsimp only [guardMod2Clause, projClause]
      rw [List.filterMap_cons]
      simp only [univToMod2VarMap_sel]
      have htail : ∀ xs : Clause n,
          List.filterMap
            (fun l : Lit (3 * n + 1) =>
              match univToMod2VarMap n l.var with
              | Sum.inl _ => none
              | Sum.inr u => some ⟨u, l.sign⟩)
            (xs.map fun l : Lit n => (⟨univMod2Var l.var, l.sign⟩ : Lit (3 * n + 1))) = xs := by
        intro xs
        induction xs with
        | nil => rfl
        | cons l ls ih =>
            rw [List.map_cons, List.filterMap_cons]
            simp only [univToMod2VarMap_mod2, ih]
      exact htail c
    rw [hproj]
    exact hc
  · exfalso
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hm3
    have hft : clauseFixedTrue (univToMod2VarMap n) (guardMod3Clause d) = true := by
      dsimp only [guardMod3Clause, clauseFixedTrue]
      rw [List.any_cons]
      simp [litFixedTrue, univToMod2VarMap_sel]
    rw [hft] at hnf; cases hnf

private theorem univToMod3_axiom_ok {n : Nat} :
    ∀ C ∈ universalExpanderKCNF n,
      clauseFixedTrue (univToMod3VarMap n) C = false →
      projClause (univToMod3VarMap n) C ∈ expanderMod3CNF n := by
  intro C hC hnf
  dsimp only [universalExpanderKCNF] at hC
  rcases List.mem_append.mp hC with hm2 | hm3
  · exfalso
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm2
    have hft : clauseFixedTrue (univToMod3VarMap n) (guardMod2Clause c) = true := by
      dsimp only [guardMod2Clause, clauseFixedTrue]
      rw [List.any_cons]
      simp [litFixedTrue, univToMod3VarMap_sel]
    rw [hft] at hnf; cases hnf
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm3
    have hproj : projClause (univToMod3VarMap n) (guardMod3Clause d) = d := by
      have htail : ∀ xs : Clause (2 * n),
          projClause (univToMod3VarMap n)
            (xs.map fun l => ⟨univMod3Var l.var, l.sign⟩) = xs := by
        intro xs
        induction xs with
        | nil => rfl
        | cons l ls ih =>
            dsimp only [projClause] at ih ⊢
            rw [List.map_cons, List.filterMap_cons]
            simp only [univToMod3VarMap_mod3, ih]
      dsimp only [guardMod3Clause, projClause]
      rw [List.filterMap_cons]
      simp only [univToMod3VarMap_sel]
      exact htail d
    rw [hproj]
    exact hd

/-- Project any `DAGResProof (universalExpanderKCNF n)` onto `expanderMod2CNF n` without
increasing size or width. -/
def projectUnivDAGResToMod2 {n : Nat} (π : DAGResProof (universalExpanderKCNF n)) :
    DAGResProof (expanderMod2CNF n) :=
  projectDAGResProof (univToMod2VarMap n) univToMod2_axiom_ok π

/-- Project any `DAGResProof (universalExpanderKCNF n)` onto `expanderMod3CNF n` without
increasing size or width. -/
def projectUnivDAGResToMod3 {n : Nat} (π : DAGResProof (universalExpanderKCNF n)) :
    DAGResProof (expanderMod3CNF n) :=
  projectDAGResProof (univToMod3VarMap n) univToMod3_axiom_ok π

/-- Size and width monotonicity of `projectUnivDAGResToMod2` and `projectUnivDAGResToMod3`. -/
theorem projectUnivDAGRes_bounds {n : Nat} (π : DAGResProof (universalExpanderKCNF n)) :
    (projectUnivDAGResToMod2 π).size ≤ π.size ∧
    (projectUnivDAGResToMod2 π).width ≤ π.width ∧
    (projectUnivDAGResToMod3 π).size ≤ π.size ∧
    (projectUnivDAGResToMod3 π).width ≤ π.width := by
  obtain ⟨h2s, h2w⟩ :=
    projectDAGResProof_size_and_width_le (univToMod2VarMap n) univToMod2_axiom_ok π
  obtain ⟨h3s, h3w⟩ :=
    projectDAGResProof_size_and_width_le (univToMod3VarMap n) univToMod3_axiom_ok π
  exact ⟨h2s, h2w, h3s, h3w⟩

/-- **Explicit `Ω(n)` Width & `2^{Ω(n)}` `DAGRes` Lower Bound on `universalExpanderKCNF n`
(`universalExpanderKCNF_dagRes_lower_bound`):**
for every `1208 ≤ n`, every `π : DAGResProof (universalExpanderKCNF n)` has width
`≥ 2 * ((n / 604) / 2 + 1)` and size bounded below both by the projected `Mod_2` bound
`2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n))` and by the direct `3 * n + 1`-variable
BSW bound `2 ^ ((2 * ((n / 604) / 2 + 1) - 17) ^ 2 / (8 * (3 * n + 1)))`. -/
theorem universalExpanderKCNF_dagRes_lower_bound {n : Nat} (hn : 1208 ≤ n) :
    (∀ π : DAGResProof (universalExpanderKCNF n), 2 * ((n / 604) / 2 + 1) ≤ π.width) ∧
    (∀ π : DAGResProof (universalExpanderKCNF n),
      2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ π : DAGResProof (universalExpanderKCNF n),
      2 ^ ((2 * ((n / 604) / 2 + 1) - 17) ^ 2 / (8 * (3 * n + 1))) ≤ π.size) := by
  obtain ⟨hw2, hs2⟩ := expanderMod2CNF_dagRes_lower_bound hn
  have hw_univ : ∀ π : DAGResProof (universalExpanderKCNF n),
      2 * ((n / 604) / 2 + 1) ≤ π.width := fun π =>
    Nat.le_trans (hw2 (projectUnivDAGResToMod2 π)) (projectUnivDAGRes_bounds π).2.1
  have hs_proj : ∀ π : DAGResProof (universalExpanderKCNF n),
      2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size := fun π =>
    Nat.le_trans (hs2 (projectUnivDAGResToMod2 π)) (projectUnivDAGRes_bounds π).1
  obtain ⟨_, _, hcw, _⟩ := universalExpanderKCNF_props n
  have hcw17 : cnfWidth (universalExpanderKCNF n) ≤ 17 := hcw (by omega)
  refine ⟨hw_univ, hs_proj, fun π => ?_⟩
  have hbsw := bsw_dag_width_to_size hw_univ π
  refine Nat.le_trans (Nat.pow_le_pow_right (by omega) ?_) hbsw
  have hsub : 2 * ((n / 604) / 2 + 1) - 17 ≤
      2 * ((n / 604) / 2 + 1) - cnfWidth (universalExpanderKCNF n) := by omega
  exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)

/-- Uniform `2 ^ (n / C)` exponential `DAGRes` lower bound across `expanderMod2CNF`,
`expanderMod3CNF`, and `universalExpanderKCNF`. -/
theorem expanderKCNF_families_exp_dagRes_lb :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n →
      (∀ π : DAGResProof (expanderMod2CNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : DAGResProof (expanderMod3CNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : DAGResProof (universalExpanderKCNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) := by
  refine ⟨30000000, by omega, fun n hn => ?_⟩
  obtain ⟨hw2, hs2⟩ := expanderMod2CNF_dagRes_lower_bound (n := n) (by omega)
  obtain ⟨hw3, hs3⟩ := expanderMod3CNF_dagRes_lower_bound (n := n) (by omega)
  obtain ⟨hwU, hsU, _⟩ := universalExpanderKCNF_dagRes_lower_bound (n := n) (by omega)
  have hw_gt : n / 604 < 2 * ((n / 604) / 2 + 1) := by omega
  have hexp2 : n / 30000000 ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n) := by
    let q := n / 1250
    have hq_lb : 24000 ≤ q := by dsimp only [q]; omega
    have hw_sub : q ≤ 2 * ((n / 604) / 2 + 1) - 8 := by dsimp only [q]; omega
    have hn_ub : 8 * n ≤ 24000 * q := by
      have hdm := Nat.div_add_mod n 1250
      have hmod := Nat.mod_lt n (by decide : 0 < 1250)
      dsimp only [q] at hdm ⊢
      omega
    have hdiv_eq : n / 30000000 = q / 24000 := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul]
    have hmul : (n / 30000000) * (8 * n) ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 := by
      calc (n / 30000000) * (8 * n)
          ≤ (q / 24000) * (24000 * q) := by
            rw [hdiv_eq]; exact Nat.mul_le_mul_left _ hn_ub
        _ = ((q / 24000) * 24000) * q := by ring
        _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 24000)
        _ ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul hw_sub hw_sub
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hexp3 : n / 30000000 ≤ (2 * ((n / 604) / 2 + 1) - 16) ^ 2 / (16 * n) := by
    let q := n / 1250
    have hq_lb : 24000 ≤ q := by dsimp only [q]; omega
    have hw_sub : q ≤ 2 * ((n / 604) / 2 + 1) - 16 := by dsimp only [q]; omega
    have hn_ub : 16 * n ≤ 24000 * q := by
      have hdm := Nat.div_add_mod n 1250
      have hmod := Nat.mod_lt n (by decide : 0 < 1250)
      dsimp only [q] at hdm ⊢
      omega
    have hdiv_eq : n / 30000000 = q / 24000 := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul]
    have hmul : (n / 30000000) * (16 * n) ≤ (2 * ((n / 604) / 2 + 1) - 16) ^ 2 := by
      calc (n / 30000000) * (16 * n)
          ≤ (q / 24000) * (24000 * q) := by
            rw [hdiv_eq]; exact Nat.mul_le_mul_left _ hn_ub
        _ = ((q / 24000) * 24000) * q := by ring
        _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 24000)
        _ ≤ (2 * ((n / 604) / 2 + 1) - 16) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul hw_sub hw_sub
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  refine ⟨fun π => ⟨Nat.lt_of_lt_of_le hw_gt (hw2 π),
      Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp2) (hs2 π)⟩,
    fun π => ⟨Nat.lt_of_lt_of_le hw_gt (hw3 π),
      Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp3) (hs3 π)⟩,
    fun π => ⟨Nat.lt_of_lt_of_le hw_gt (hwU π),
      Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp2) (hsU π)⟩⟩

end PNP.BSWWidthSizeAndExpanderRes
