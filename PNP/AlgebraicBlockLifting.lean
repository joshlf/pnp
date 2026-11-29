import PNP.AlgebraicProofSimulations

/-!
# Block-Structured Gadget Lifting and Size–Block-Degree Tradeoffs (`blockLiftCNF`)

This module formalizes the block-aware gadget lifting transformation `Lift(F)` of
de Rezende–Göös–Nordström–Pitassi–Robere–Sokolov (*STOC 2021* / `ECCC TR20-064` Rev 2, §§6 and 10)
over arbitrary nontrivial commutative rings `R`:

1. **Section 1 (`blockLiftCNF` Syntax and Satisfiability Equivalence):**
   Given `blockOf : Fin n → Fin B` and `F₀ : CNF n`, replaces every variable `x_v` with the
   3-variable block-shared selector gadget `(1 - s_{blockOf v}) x_{v,0} + s_{blockOf v} x_{v,1}`
   over `2 * n + B` variables, proving exact clause count `2 ^ blockWidth`, clause width
   `blockWidth + c.length`, and exact satisfiability equivalence (`blockLiftCNF_sat_iff`).
2. **Section 2 (Block-Collapsed Nullstellensatz Upper Bound, `ns_blockLift_poly_ub`):**
   Constructs the block-collapsed polynomial lift `liftPoly` whose monomial blowup depends only on
   **block-degree** (`≤ 3 ^ bdeg`, not total degree!), proves the exact clause-sum identity
   `sum_clausePoly_blockLiftClause`, and lifts any `AlgNSRefutation` of `F₀` with block-degree `≤ D`
   on a block-width-`≤ W` CNF into an `AlgNSRefutation` of `blockLiftCNF blockOf F₀` of size
   `O((D + 1) * 4^W * 3^(D + W) * π.size)` over any `[CommRing R]`.
3. **Section 3 (Random-Restriction Lower Bounds for `PCR` and `NS`):**
   Proves by elementary finite counting over `(Fin B → Bool) × (Fin n → Bool)` that if every
   `PCR` (resp. `NS`) refutation of `F₀` has block-degree `≥ L`, then every `PCR` (resp. `NS`)
   refutation `π` of `blockLiftCNF blockOf F₀` satisfies `4 ^ L ≤ π.size * 3 ^ L` and hence
   `2 ^ (L / 3) ≤ π.size` over every `[CommRing R] [Nontrivial R]`.

*Historical note:* Revision 1 of `ECCC TR20-064` claimed non-automatability for Sherali–Adams
(`SA`), which was formally retracted in Revision 2 / *STOC 2021*; this module targets `NS` and
`PC`/`PCR`.
-/

namespace PNP.AlgebraicBlockLifting

open Classical

open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.IdealProofSystem
open PigeonholeTreeResolution hiding Word

/-! ## Section 1: Block-Lifted CNF Formula (`blockLiftCNF`) -/

section BlockLiftDefs

/-- Copy-`0` lifted variable `x_{v,0}` in `Fin (2 * n + B)`. -/
def liftX0 {n B : Nat} (v : Fin n) : Fin (2 * n + B) :=
  ⟨v.val, by omega⟩

/-- Copy-`1` lifted variable `x_{v,1}` in `Fin (2 * n + B)`. -/
def liftX1 {n B : Nat} (v : Fin n) : Fin (2 * n + B) :=
  ⟨n + v.val, by omega⟩

/-- Block selector variable `s_b` in `Fin (2 * n + B)`. -/
def liftSel {n B : Nat} (b : Fin B) : Fin (2 * n + B) :=
  ⟨2 * n + b.val, by omega⟩

/-- `liftX0` is injective. -/
theorem liftX0_injective {n B : Nat} : Function.Injective (@liftX0 n B) := fun _ _ h =>
  Fin.ext (by simpa [liftX0] using congrArg Fin.val h)

/-- `liftX1` is injective. -/
theorem liftX1_injective {n B : Nat} : Function.Injective (@liftX1 n B) := fun _ _ h => by
  have hv := congrArg Fin.val h
  dsimp only [liftX1] at hv
  exact Fin.ext (by omega)

/-- `liftSel` is injective. -/
theorem liftSel_injective {n B : Nat} : Function.Injective (@liftSel n B) := fun _ _ h => by
  have hv := congrArg Fin.val h
  dsimp only [liftSel] at hv
  exact Fin.ext (by omega)

/-- `liftX0` and `liftX1` have disjoint ranges. -/
theorem liftX0_ne_liftX1 {n B : Nat} (u v : Fin n) :
    (liftX0 u : Fin (2 * n + B)) ≠ liftX1 v := by
  intro h; have hv := congrArg Fin.val h; dsimp only [liftX0, liftX1] at hv; omega

/-- `liftX0` and `liftSel` have disjoint ranges. -/
theorem liftX0_ne_liftSel {n B : Nat} (u : Fin n) (b : Fin B) :
    (liftX0 u : Fin (2 * n + B)) ≠ liftSel b := by
  intro h; have hv := congrArg Fin.val h; dsimp only [liftX0, liftSel] at hv; omega

/-- `liftX1` and `liftSel` have disjoint ranges. -/
theorem liftX1_ne_liftSel {n B : Nat} (u : Fin n) (b : Fin B) :
    (liftX1 u : Fin (2 * n + B)) ≠ liftSel b := by
  intro h; have hv := congrArg Fin.val h; dsimp only [liftX1, liftSel] at hv; omega

/-- Partition any sum over `Fin (2 * n + B)` into copy-`0`, copy-`1`, and selector sums. -/
theorem sum_lift_split {M : Type} [AddCommMonoid M] {n B : Nat}
    (f : Fin (2 * n + B) → M) :
    (∑ idx : Fin (2 * n + B), f idx) =
      (∑ v : Fin n, f (liftX0 v)) + (∑ v : Fin n, f (liftX1 v)) +
        (∑ b : Fin B, f (liftSel b)) := by
  let s0 : Finset (Fin (2 * n + B)) := Finset.univ.image liftX0
  let s1 : Finset (Fin (2 * n + B)) := Finset.univ.image liftX1
  let s2 : Finset (Fin (2 * n + B)) := Finset.univ.image liftSel
  have hdisj01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]; intro idx h0 h1
    rcases Finset.mem_image.mp h0 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨v, _, hv⟩
    exact liftX0_ne_liftX1 u v hv.symm
  have hdisj012 : Disjoint (s0 ∪ s1) s2 := by
    rw [Finset.disjoint_left]; intro idx h01 h2
    rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
    rcases Finset.mem_union.mp h01 with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨u, _, hu⟩; exact liftX0_ne_liftSel u b hu
    · rcases Finset.mem_image.mp h1 with ⟨v, _, hv⟩; exact liftX1_ne_liftSel v b hv
  have hunion : (s0 ∪ s1) ∪ s2 = Finset.univ := by
    ext idx
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, s0, s1, s2, Finset.mem_image, true_and]
    by_cases h0 : idx.val < n
    · exact Or.inl (Or.inl ⟨⟨idx.val, h0⟩, Fin.ext rfl⟩)
    · by_cases h1 : idx.val < 2 * n
      · exact Or.inl (Or.inr ⟨⟨idx.val - n, by omega⟩, Fin.ext (by dsimp [liftX1]; omega)⟩)
      · exact Or.inr ⟨⟨idx.val - 2 * n, by omega⟩, Fin.ext (by dsimp [liftSel]; omega)⟩
  rw [← hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01,
    Finset.sum_image (fun _ _ _ _ h => liftX0_injective h),
    Finset.sum_image (fun _ _ _ _ h => liftX1_injective h),
    Finset.sum_image (fun _ _ _ _ h => liftSel_injective h)]

/-- Lifted block assignment mapping every copy variable `x_{v,0}`, `x_{v,1}` and selector `s_b`
back to its block `Fin B`. -/
def liftedBlockOf {n B : Nat} (blockOf : Fin n → Fin B) (idx : Fin (2 * n + B)) : Fin B :=
  if h0 : idx.val < n then blockOf ⟨idx.val, h0⟩
  else if h1 : idx.val < 2 * n then blockOf ⟨idx.val - n, by omega⟩
  else ⟨idx.val - 2 * n, by omega⟩

/-- `liftedBlockOf` on copy-`0` variables agrees with `blockOf`. -/
@[simp] theorem liftedBlockOf_liftX0 {n B : Nat} (blockOf : Fin n → Fin B) (v : Fin n) :
    liftedBlockOf blockOf (liftX0 v) = blockOf v := by
  simp [liftedBlockOf, liftX0, v.isLt]

/-- `liftedBlockOf` on copy-`1` variables agrees with `blockOf`. -/
@[simp] theorem liftedBlockOf_liftX1 {n B : Nat} (blockOf : Fin n → Fin B) (v : Fin n) :
    liftedBlockOf blockOf (liftX1 v) = blockOf v := by
  have hnot : ¬ (n + v.val < n) := by omega
  have hlt : n + v.val < 2 * n := by omega
  simp [liftedBlockOf, liftX1, hnot, hlt]

/-- `liftedBlockOf` on selector variable `s_b` returns `b`. -/
@[simp] theorem liftedBlockOf_liftSel {n B : Nat} (blockOf : Fin n → Fin B) (b : Fin B) :
    liftedBlockOf blockOf (liftSel b) = b := by
  have hnot0 : ¬ (2 * n + b.val < n) := by omega
  have hnot1 : ¬ (2 * n + b.val < 2 * n) := by omega
  simp [liftedBlockOf, liftSel, hnot0, hnot1]

/-- Distinct blocks touched by a clause `c : Clause n`. -/
def clauseBlocks {n B : Nat} (blockOf : Fin n → Fin B) (c : Clause n) : List (Fin B) :=
  (c.map fun l => blockOf l.var).dedup

/-- Block-width of a clause `c : Clause n` under partition `blockOf`. -/
def blockWidth {n B : Nat} (blockOf : Fin n → Fin B) (c : Clause n) : Nat :=
  (clauseBlocks blockOf c).length

/-- `clauseBlocks` has no duplicate blocks. -/
theorem nodup_clauseBlocks {n B : Nat} (blockOf : Fin n → Fin B) (c : Clause n) :
    (clauseBlocks blockOf c).Nodup :=
  List.nodup_dedup _

/-- Membership characterization for `clauseBlocks`. -/
theorem mem_clauseBlocks_iff {n B : Nat} (blockOf : Fin n → Fin B) (c : Clause n) (b : Fin B) :
    b ∈ clauseBlocks blockOf c ↔ ∃ l ∈ c, blockOf l.var = b := by
  simp [clauseBlocks, List.mem_dedup]

private theorem clausePoly_support_subset_vars {R : Type} [CommRing R] {n : Nat}
    (c : Clause n) {μ : Fin n →₀ Nat} (hμ : μ ∈ (clausePoly R c).support)
    {v : Fin n} (hv : v ∈ μ.support) :
    ∃ l ∈ c, l.var = v := by
  induction c generalizing μ with
  | nil =>
      simp only [clausePoly, List.map_nil, List.prod_nil] at hμ
      rw [mem_support_one_eq_zero hμ] at hv
      simp at hv
  | cons l ls ih =>
      simp only [clausePoly, List.map_cons, List.prod_cons] at hμ
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ) with ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
      have hv_or : v ∈ μ₁.support ∨ v ∈ μ₂.support := by
        by_contra hboth
        push Not at hboth
        have h1 := Finsupp.notMem_support_iff.mp hboth.1
        have h2 := Finsupp.notMem_support_iff.mp hboth.2
        have h3 := Finsupp.mem_support_iff.mp hv
        simp [h1, h2] at h3
      rcases hv_or with hv1 | hv2
      · refine ⟨l, List.mem_cons_self, ?_⟩
        dsimp only [litPoly] at hμ₁
        split_ifs at hμ₁
        · rcases Finset.mem_union.mp (MvPolynomial.support_add
            (p := (1 : MvPolynomial (Fin n) R)) (q := -MvPolynomial.X l.var)
            (by simpa [sub_eq_add_neg] using hμ₁)) with h1 | h2
          · rw [mem_support_one_eq_zero h1] at hv1; simp at hv1
          · have h2' : μ₁ ∈ (MvPolynomial.X l.var : MvPolynomial (Fin n) R).support := by
              simpa [MvPolynomial.mem_support_iff] using h2
            rw [mem_support_X_eq_single h2'] at hv1
            exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hv1)).symm
        · rw [mem_support_X_eq_single hμ₁] at hv1
          exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hv1)).symm
      · rcases ih hμ₂ hv2 with ⟨l', hl', rfl⟩
        exact ⟨l', List.mem_cons_of_mem _ hl', rfl⟩

/-- Block-degree of `clausePoly R c` is at most `blockWidth blockOf c`. -/
theorem polyBdeg_clausePoly_le_blockWidth {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (c : Clause n) :
    polyBdeg blockOf (clausePoly R c) ≤ blockWidth blockOf c := by
  dsimp only [polyBdeg, blockWidth]
  apply Finset.sup_le
  intro μ hμ
  have hsub : μ.support.image blockOf ⊆ (clauseBlocks blockOf c).toFinset := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    obtain ⟨l, hl, rfl⟩ := clausePoly_support_subset_vars c hμ hv
    rw [List.mem_toFinset, mem_clauseBlocks_iff]
    exact ⟨l, hl, rfl⟩
  calc
    monoBdeg blockOf μ = (μ.support.image blockOf).card := rfl
    _ ≤ (clauseBlocks blockOf c).toFinset.card := Finset.card_le_card hsub
    _ = (clauseBlocks blockOf c).length := List.toFinset_card_of_nodup (nodup_clauseBlocks blockOf c)

/-- Recursive generator emitting the `2 ^ bs.length` lifted clauses of `c` over selector blocks `bs`.
For each assignment `σ` on `bs`, selector literal `⟨liftSel b, !(σ b)⟩` is false precisely when
`s_b = σ b`, activating copy `σ b` of all literals of `c` in block `b`. -/
def blockLiftClauseGo {n B : Nat} (blockOf : Fin n → Fin B) :
    List (Fin B) → Clause n → List (Lit (2 * n + B)) → (Fin B → Bool) → CNF (2 * n + B)
  | [], c, selAcc, σ =>
      [selAcc.reverse ++ c.map fun l =>
        ⟨if σ (blockOf l.var) then liftX1 l.var else liftX0 l.var, l.sign⟩]
  | b :: rest, c, selAcc, σ =>
      blockLiftClauseGo blockOf rest c (⟨liftSel b, true⟩ :: selAcc)
        (fun b' => if b' = b then false else σ b') ++
      blockLiftClauseGo blockOf rest c (⟨liftSel b, false⟩ :: selAcc)
        (fun b' => if b' = b then true else σ b')

/-- Block-lifted CNF expansion of a single clause `c : Clause n`. -/
def blockLiftClause {n B : Nat} (blockOf : Fin n → Fin B) (c : Clause n) : CNF (2 * n + B) :=
  blockLiftClauseGo blockOf (clauseBlocks blockOf c) c [] (fun _ => false)

/-- Block-lifted CNF formula `Lift(F₀)` over `2 * n + B` variables. -/
def blockLiftCNF {n B : Nat} (blockOf : Fin n → Fin B) (F₀ : CNF n) : CNF (2 * n + B) :=
  F₀.flatMap (blockLiftClause blockOf)

private theorem blockLiftClauseGo_length {n B : Nat} (blockOf : Fin n → Fin B)
    (bs : List (Fin B)) (c : Clause n) (selAcc : List (Lit (2 * n + B))) (σ : Fin B → Bool) :
    (blockLiftClauseGo blockOf bs c selAcc σ).length = 2 ^ bs.length := by
  induction bs generalizing selAcc σ with
  | nil => simp [blockLiftClauseGo]
  | cons b rest ih =>
      simp only [blockLiftClauseGo, List.length_append, ih, List.length_cons, Nat.pow_succ]
      omega

/-- Exact clause count of `blockLiftClause`: `2 ^ blockWidth blockOf c`. -/
theorem blockLiftClause_length {n B : Nat} (blockOf : Fin n → Fin B) (c : Clause n) :
    (blockLiftClause blockOf c).length = 2 ^ blockWidth blockOf c :=
  blockLiftClauseGo_length blockOf (clauseBlocks blockOf c) c [] (fun _ => false)

private theorem blockLiftClauseGo_clause_length {n B : Nat} (blockOf : Fin n → Fin B)
    (bs : List (Fin B)) (c : Clause n) (selAcc : List (Lit (2 * n + B))) (σ : Fin B → Bool) :
    ∀ c' ∈ blockLiftClauseGo blockOf bs c selAcc σ,
      c'.length = selAcc.length + bs.length + c.length := by
  induction bs generalizing selAcc σ with
  | nil =>
      intro c' hc'
      simp only [blockLiftClauseGo, List.mem_singleton] at hc'
      subst hc'; simp
  | cons b rest ih =>
      intro c' hc'
      rcases List.mem_append.mp hc' with h0 | h1
      · have h := ih _ _ c' h0; simp only [List.length_cons] at h ⊢; omega
      · have h := ih _ _ c' h1; simp only [List.length_cons] at h ⊢; omega

/-- Every clause in `blockLiftClause blockOf c` has width `blockWidth blockOf c + c.length`. -/
theorem blockLiftClause_clause_length {n B : Nat} (blockOf : Fin n → Fin B) (c : Clause n)
    {c' : Clause (2 * n + B)} (hc' : c' ∈ blockLiftClause blockOf c) :
    c'.length = blockWidth blockOf c + c.length := by
  simpa [blockWidth] using blockLiftClauseGo_clause_length blockOf (clauseBlocks blockOf c) c []
    (fun _ => false) c' hc'

/-- Gadget-projected assignment `α(v) := β(x_{v, β(s_{blockOf v})})` induced by a lifted
assignment `β : Fin (2 * n + B) → Bool`. -/
def projectLiftAssign {n B : Nat} (blockOf : Fin n → Fin B)
    (β : Fin (2 * n + B) → Bool) : Fin n → Bool :=
  fun v => if β (liftSel (blockOf v)) then β (liftX1 v) else β (liftX0 v)

/-- Canonical lifted assignment extending `α : Fin n → Bool` by copying `α` to both copies and
setting all selectors to `false`. -/
def embedLiftAssign {n B : Nat} (α : Fin n → Bool) : Fin (2 * n + B) → Bool :=
  fun idx =>
    if h0 : idx.val < n then α ⟨idx.val, h0⟩
    else if h1 : idx.val < 2 * n then α ⟨idx.val - n, by omega⟩
    else false

/-- `projectLiftAssign` is a left inverse to `embedLiftAssign`. -/
theorem projectLiftAssign_embedLiftAssign {n B : Nat} (blockOf : Fin n → Fin B)
    (α : Fin n → Bool) :
    projectLiftAssign blockOf (embedLiftAssign α) = α := by
  funext v
  have hsel : embedLiftAssign (B := B) α (liftSel (blockOf v)) = false := by
    have h0 : ¬ (2 * n + (blockOf v).val < n) := by omega
    have h1 : ¬ (2 * n + (blockOf v).val < 2 * n) := by omega
    simp [embedLiftAssign, liftSel, h0, h1]
  have hx0 : embedLiftAssign (B := B) α (liftX0 v) = α v := by
    simp [embedLiftAssign, liftX0, v.isLt]
  simp [projectLiftAssign, hsel, hx0]

private theorem blockLiftClauseGo_sat_of_sel {n B : Nat} (blockOf : Fin n → Fin B)
    (c : Clause n) (β : Fin (2 * n + B) → Bool) :
    ∀ (bs : List (Fin B)) (sel : List (Lit (2 * n + B))) (σ : Fin B → Bool),
      Clause.eval sel β = true →
      CNF.eval (blockLiftClauseGo blockOf bs c sel σ) β = true := by
  intro bs
  induction bs with
  | nil =>
      intro sel σ hsel
      simp only [blockLiftClauseGo, CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
        Clause.eval, List.any_append, List.any_reverse, Bool.or_eq_true]
      exact Or.inl hsel
  | cons b0 r0 ihr =>
      intro sel σ hsel
      simp only [blockLiftClauseGo, CNF.eval, List.all_append, Bool.and_eq_true]
      have hcons : ∀ sbit : Bool, Clause.eval (⟨liftSel b0, sbit⟩ :: sel) β = true := fun sbit => by
        simp only [Clause.eval, List.any_cons, Bool.or_eq_true]
        exact Or.inr hsel
      exact ⟨ihr _ _ (hcons true), ihr _ _ (hcons false)⟩

private theorem eval_blockLiftClauseGo_iff {n B : Nat} (blockOf : Fin n → Fin B)
    (bs : List (Fin B)) (c : Clause n) (selAcc : List (Lit (2 * n + B))) (σ : Fin B → Bool)
    (β : Fin (2 * n + B) → Bool)
    (hcover : ∀ l ∈ c, blockOf l.var ∈ bs ∨ σ (blockOf l.var) = β (liftSel (blockOf l.var))) :
    CNF.eval (blockLiftClauseGo blockOf bs c selAcc σ) β = true ↔
      (Clause.eval selAcc β = true ∨ c.eval (projectLiftAssign blockOf β) = true) := by
  induction bs generalizing selAcc σ with
  | nil =>
      simp only [blockLiftClauseGo, CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
        Clause.eval, List.any_append, Bool.or_eq_true, List.any_reverse]
      have hmap :
          (c.map fun l => (⟨if σ (blockOf l.var) then liftX1 l.var else liftX0 l.var,
              l.sign⟩ : Lit (2 * n + B))).any (fun l => l.eval β) =
            c.any (fun l => l.eval (projectLiftAssign blockOf β)) := by
        clear selAcc
        induction c with
        | nil => rfl
        | cons l ls ihc =>
            have hσ : σ (blockOf l.var) = β (liftSel (blockOf l.var)) := by
              rcases hcover l List.mem_cons_self with hm | heq
              · cases hm
              · exact heq
            simp only [List.map_cons, List.any_cons]
            congr 1
            · cases hsb : β (liftSel (blockOf l.var)) <;>
                simp [Lit.eval, projectLiftAssign, hσ, hsb]
            · exact ihc (fun x hx => hcover x (List.mem_cons_of_mem _ hx))
      rw [hmap]
  | cons b rest ih =>
      simp only [blockLiftClauseGo, CNF.eval, List.all_append, Bool.and_eq_true]
      have hsel_eq : ∀ sbit : Bool,
          Clause.eval (⟨liftSel b, sbit⟩ :: selAcc) β = true ↔
            (β (liftSel b) = sbit ∨ Clause.eval selAcc β = true) := by
        intro sbit
        simp only [Clause.eval, List.any_cons, Bool.or_eq_true, Lit.eval]
        cases sbit <;> cases β (liftSel b) <;> simp
      by_cases hb : β (liftSel b) = true
      · have hleft := blockLiftClauseGo_sat_of_sel blockOf c β rest (⟨liftSel b, true⟩ :: selAcc)
          (fun b' => if b' = b then false else σ b') ((hsel_eq true).mpr (Or.inl hb))
        dsimp only [CNF.eval] at hleft
        have hcov1 : ∀ l ∈ c, blockOf l.var ∈ rest ∨
            (if blockOf l.var = b then true else σ (blockOf l.var)) =
              β (liftSel (blockOf l.var)) := by
          intro l hl
          by_cases heq : blockOf l.var = b
          · right; simp [heq, hb]
          · rcases hcover l hl with hm | hσ
            · rcases List.mem_cons.mp hm with rfl | hrest
              · exact absurd rfl heq
              · exact Or.inl hrest
            · right; simp [heq, hσ]
        simp only [hleft, true_and]
        have hr := ih (⟨liftSel b, false⟩ :: selAcc) (fun b' => if b' = b then true else σ b') hcov1
        dsimp only [CNF.eval] at hr
        rw [hr, hsel_eq false]; simp [hb]
      · have hbf : β (liftSel b) = false := Bool.eq_false_iff.mpr hb
        have hright := blockLiftClauseGo_sat_of_sel blockOf c β rest (⟨liftSel b, false⟩ :: selAcc)
          (fun b' => if b' = b then true else σ b') ((hsel_eq false).mpr (Or.inl hbf))
        dsimp only [CNF.eval] at hright
        have hcov0 : ∀ l ∈ c, blockOf l.var ∈ rest ∨
            (if blockOf l.var = b then false else σ (blockOf l.var)) =
              β (liftSel (blockOf l.var)) := by
          intro l hl
          by_cases heq : blockOf l.var = b
          · right; simp [heq, hbf]
          · rcases hcover l hl with hm | hσ
            · rcases List.mem_cons.mp hm with rfl | hrest
              · exact absurd rfl heq
              · exact Or.inl hrest
            · right; simp [heq, hσ]
        simp only [hright, and_true]
        have hl := ih (⟨liftSel b, true⟩ :: selAcc) (fun b' => if b' = b then false else σ b') hcov0
        dsimp only [CNF.eval] at hl
        rw [hl, hsel_eq true]; simp [hbf]

/-- Pointwise evaluation of `blockLiftClause blockOf c` at `β` matches `c` at `projectLiftAssign β`. -/
theorem eval_blockLiftClause_iff {n B : Nat} (blockOf : Fin n → Fin B) (c : Clause n)
    (β : Fin (2 * n + B) → Bool) :
    CNF.eval (blockLiftClause blockOf c) β = true ↔
      c.eval (projectLiftAssign blockOf β) = true := by
  have h := eval_blockLiftClauseGo_iff blockOf (clauseBlocks blockOf c) c [] (fun _ => false) β
    (fun l hl => Or.inl ((mem_clauseBlocks_iff blockOf c _).mpr ⟨l, hl, rfl⟩))
  simpa [blockLiftClause, Clause.eval] using h

/-- Pointwise evaluation of `blockLiftCNF blockOf F₀` at `β` matches `F₀` at `projectLiftAssign β`. -/
theorem eval_blockLiftCNF_iff {n B : Nat} (blockOf : Fin n → Fin B) (F₀ : CNF n)
    (β : Fin (2 * n + B) → Bool) :
    CNF.eval (blockLiftCNF blockOf F₀) β = true ↔
      CNF.eval F₀ (projectLiftAssign blockOf β) = true := by
  simp only [blockLiftCNF, CNF.eval, List.all_eq_true, List.mem_flatMap]
  constructor
  · intro h c hc
    have hc' : CNF.eval (blockLiftClause blockOf c) β = true := by
      simp only [CNF.eval, List.all_eq_true]; intro c' hc'_mem; exact h c' ⟨c, hc, hc'_mem⟩
    exact (eval_blockLiftClause_iff blockOf c β).mp hc'
  · intro h c' ⟨c, hc, hc'_mem⟩
    have hcl := (eval_blockLiftClause_iff blockOf c β).mpr (h c hc)
    simp only [CNF.eval, List.all_eq_true] at hcl
    exact hcl c' hc'_mem

/-- Exact satisfiability equivalence between `blockLiftCNF blockOf F₀` and `F₀`. -/
theorem blockLiftCNF_sat_iff {n B : Nat} (blockOf : Fin n → Fin B) (F₀ : CNF n) :
    (∃ β : Fin (2 * n + B) → Bool, CNF.eval (blockLiftCNF blockOf F₀) β = true) ↔
      (∃ α : Fin n → Bool, CNF.eval F₀ α = true) := by
  constructor
  · rintro ⟨β, hβ⟩; exact ⟨projectLiftAssign blockOf β, (eval_blockLiftCNF_iff blockOf F₀ β).mp hβ⟩
  · rintro ⟨α, hα⟩
    exact ⟨embedLiftAssign α, (eval_blockLiftCNF_iff blockOf F₀ _).mpr
      (by rwa [projectLiftAssign_embedLiftAssign])⟩

/-- Exact unsatisfiability equivalence between `blockLiftCNF blockOf F₀` and `F₀`. -/
theorem blockLiftCNF_unsat_iff {n B : Nat} (blockOf : Fin n → Fin B) (F₀ : CNF n) :
    CNF.Unsatisfiable (blockLiftCNF blockOf F₀) ↔ CNF.Unsatisfiable F₀ := by
  constructor
  · intro hu α; have h := hu (embedLiftAssign α); by_contra hne
    have hlt := (eval_blockLiftCNF_iff blockOf F₀ (embedLiftAssign α)).mpr
      (by rw [projectLiftAssign_embedLiftAssign]; exact Bool.eq_true_of_not_eq_false hne)
    rw [hlt] at h; cases h
  · intro hu β; by_contra hne
    have ht := (eval_blockLiftCNF_iff blockOf F₀ β).mp (Bool.eq_true_of_not_eq_false hne)
    rw [hu (projectLiftAssign blockOf β)] at ht; cases ht

end BlockLiftDefs

/-! ## Section 2: Block-Collapsed Polynomial Lift and Nullstellensatz Upper Bound -/

section NSBlockLiftUpperBound

/-- Exponent vector restricting `μ : Fin n →₀ Nat` to copy-`0` variables inside block `b`. -/
noncomputable def blockSubMono0 {n B : Nat} (blockOf : Fin n → Fin B)
    (b : Fin B) (μ : Fin n →₀ Nat) : Fin (2 * n + B) →₀ Nat :=
  (μ.filter (fun v => blockOf v = b)).mapDomain liftX0

/-- Exponent vector restricting `μ : Fin n →₀ Nat` to copy-`1` variables inside block `b`. -/
noncomputable def blockSubMono1 {n B : Nat} (blockOf : Fin n → Fin B)
    (b : Fin B) (μ : Fin n →₀ Nat) : Fin (2 * n + B) →₀ Nat :=
  (μ.filter (fun v => blockOf v = b)).mapDomain liftX1

private theorem blockSubMono0_add {n B : Nat} (blockOf : Fin n → Fin B)
    (b : Fin B) (μ ν : Fin n →₀ Nat) :
    blockSubMono0 blockOf b (μ + ν) =
      blockSubMono0 blockOf b μ + blockSubMono0 blockOf b ν := by
  dsimp only [blockSubMono0]; rw [← Finsupp.mapDomain_add]; congr 1
  ext v; simp only [Finsupp.filter_apply, Finsupp.add_apply]; split_ifs <;> simp

private theorem blockSubMono1_add {n B : Nat} (blockOf : Fin n → Fin B)
    (b : Fin B) (μ ν : Fin n →₀ Nat) :
    blockSubMono1 blockOf b (μ + ν) =
      blockSubMono1 blockOf b μ + blockSubMono1 blockOf b ν := by
  dsimp only [blockSubMono1]; rw [← Finsupp.mapDomain_add]; congr 1
  ext v; simp only [Finsupp.filter_apply, Finsupp.add_apply]; split_ifs <;> simp

private theorem blockSubMono0_eq_zero_of_notMem {n B : Nat} (blockOf : Fin n → Fin B)
    {b : Fin B} {μ : Fin n →₀ Nat} (hnot : b ∉ μ.support.image blockOf) :
    blockSubMono0 blockOf b μ = 0 := by
  dsimp only [blockSubMono0]
  have hfilt : μ.filter (fun v => blockOf v = b) = 0 := by
    ext v; simp only [Finsupp.filter_apply, Finsupp.zero_apply]
    split_ifs with hvb
    · by_contra hne
      exact hnot (Finset.mem_image.mpr ⟨v, Finsupp.mem_support_iff.mpr hne, hvb⟩)
    · rfl
  rw [hfilt, Finsupp.mapDomain_zero]

private theorem blockSubMono1_eq_zero_of_notMem {n B : Nat} (blockOf : Fin n → Fin B)
    {b : Fin B} {μ : Fin n →₀ Nat} (hnot : b ∉ μ.support.image blockOf) :
    blockSubMono1 blockOf b μ = 0 := by
  dsimp only [blockSubMono1]
  have hfilt : μ.filter (fun v => blockOf v = b) = 0 := by
    ext v; simp only [Finsupp.filter_apply, Finsupp.zero_apply]
    split_ifs with hvb
    · by_contra hne
      exact hnot (Finset.mem_image.mpr ⟨v, Finsupp.mem_support_iff.mpr hne, hvb⟩)
    · rfl
  rw [hfilt, Finsupp.mapDomain_zero]

private theorem polySize_monomial_le_one {R : Type} [CommRing R] {m : Nat}
    (e : Fin m →₀ Nat) (c : R) :
    polySize (MvPolynomial.monomial e c) ≤ 1 :=
  Finset.card_le_one.mpr fun _ hx _ hy =>
    (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx)).trans
      (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hy)).symm

/-- Single-block factor `(1 - s_b) * X^{μ_{b,0}} + s_b * X^{μ_{b,1}}` for monomial `μ` at block `b`. -/
noncomputable def liftMonoFactor (R : Type) [CommRing R] {n B : Nat} (blockOf : Fin n → Fin B)
    (b : Fin B) (μ : Fin n →₀ Nat) : MvPolynomial (Fin (2 * n + B)) R :=
  (1 - MvPolynomial.X (liftSel b)) * MvPolynomial.monomial (blockSubMono0 blockOf b μ) 1 +
    MvPolynomial.X (liftSel b) * MvPolynomial.monomial (blockSubMono1 blockOf b μ) 1

/-- Every single-block factor `liftMonoFactor` has monomial size at most `3`. -/
theorem polySize_liftMonoFactor_le (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (b : Fin B) (μ : Fin n →₀ Nat) :
    polySize (liftMonoFactor R blockOf b μ) ≤ 3 := by
  have heq : liftMonoFactor R blockOf b μ =
      MvPolynomial.monomial (blockSubMono0 blockOf b μ) 1 +
        (-(MvPolynomial.X (liftSel b) * MvPolynomial.monomial (blockSubMono0 blockOf b μ) 1) +
          MvPolynomial.X (liftSel b) * MvPolynomial.monomial (blockSubMono1 blockOf b μ) 1) := by
    dsimp only [liftMonoFactor]; ring
  rw [heq]
  have h1 := polySize_monomial_le_one (R := R) (blockSubMono0 blockOf b μ) 1
  have h2 := le_trans (polySize_mul_le (MvPolynomial.X (liftSel b) : MvPolynomial (Fin (2 * n + B)) R)
    (MvPolynomial.monomial (blockSubMono0 blockOf b μ) 1)) (Nat.mul_le_mul (polySize_X_le _) h1)
  have h3 := le_trans (polySize_mul_le (MvPolynomial.X (liftSel b) : MvPolynomial (Fin (2 * n + B)) R)
    (MvPolynomial.monomial (blockSubMono1 blockOf b μ) 1))
    (Nat.mul_le_mul (polySize_X_le _) (polySize_monomial_le_one _ _))
  have ha1 := polySize_add_le
    (-(MvPolynomial.X (liftSel b) * MvPolynomial.monomial (blockSubMono0 blockOf b μ) (1 : R)))
    (MvPolynomial.X (liftSel b) * MvPolynomial.monomial (blockSubMono1 blockOf b μ) 1)
  rw [polySize_neg] at ha1
  have ha2 := polySize_add_le
    (MvPolynomial.monomial (blockSubMono0 blockOf b μ) (1 : R))
    (-(MvPolynomial.X (liftSel b) * MvPolynomial.monomial (blockSubMono0 blockOf b μ) 1) +
      MvPolynomial.X (liftSel b) * MvPolynomial.monomial (blockSubMono1 blockOf b μ) 1)
  omega

/-- If block `b` is not touched by `μ`, `liftMonoFactor R blockOf b μ = 1`. -/
theorem liftMonoFactor_eq_one_of_notMem (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) {b : Fin B} {μ : Fin n →₀ Nat}
    (hnot : b ∉ μ.support.image blockOf) :
    liftMonoFactor R blockOf b μ = 1 := by
  dsimp only [liftMonoFactor]
  rw [blockSubMono0_eq_zero_of_notMem blockOf hnot, blockSubMono1_eq_zero_of_notMem blockOf hnot,
    MvPolynomial.monomial_zero', map_one]
  ring

/-- Block-collapsed polynomial lift of a single monomial `μ : Fin n →₀ Nat`. -/
noncomputable def liftMonoPoly (R : Type) [CommRing R] {n B : Nat} (blockOf : Fin n → Fin B)
    (μ : Fin n →₀ Nat) : MvPolynomial (Fin (2 * n + B)) R :=
  ∏ b ∈ μ.support.image blockOf, liftMonoFactor R blockOf b μ

/-- Extending the product of `liftMonoFactor` over any superset `S ⊇ μ.support.image blockOf`
leaves `liftMonoPoly` unchanged. -/
theorem liftMonoPoly_eq_prod_superset (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (μ : Fin n →₀ Nat) {S : Finset (Fin B)}
    (hsub : μ.support.image blockOf ⊆ S) :
    liftMonoPoly R blockOf μ = ∏ b ∈ S, liftMonoFactor R blockOf b μ := by
  dsimp only [liftMonoPoly]
  exact Finset.prod_subset hsub fun _ _ hnot => liftMonoFactor_eq_one_of_notMem R blockOf hnot

/-- `liftMonoPoly` of the constant monomial `0` is `1`. -/
@[simp] theorem liftMonoPoly_zero (R : Type) [CommRing R] {n B : Nat} (blockOf : Fin n → Fin B) :
    liftMonoPoly R blockOf (0 : Fin n →₀ Nat) = 1 := by
  simp [liftMonoPoly]

private theorem polySize_prod_liftMonoFactor_le (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (μ : Fin n →₀ Nat) (S : Finset (Fin B)) :
    polySize (∏ b ∈ S, liftMonoFactor R blockOf b μ) ≤ 3 ^ S.card := by
  induction S using Finset.induction with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
      exact polySize_C_le (1 : R)
  | @insert b T hb ih =>
      rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, pow_succ']
      exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul (polySize_liftMonoFactor_le R blockOf b μ) ih)

/-- Monomial size of `liftMonoPoly R blockOf μ` is at most `3 ^ monoBdeg blockOf μ`. -/
theorem polySize_liftMonoPoly_le (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (μ : Fin n →₀ Nat) :
    polySize (liftMonoPoly R blockOf μ) ≤ 3 ^ monoBdeg blockOf μ :=
  polySize_prod_liftMonoFactor_le R blockOf μ _

/-- `R`-linear block-collapsed lift `liftPoly` of any polynomial `p : MvPolynomial (Fin n) R`. -/
noncomputable def liftPoly (R : Type) [CommRing R] {n B : Nat} (blockOf : Fin n → Fin B)
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin (2 * n + B)) R :=
  ∑ μ ∈ p.support, MvPolynomial.C (p.coeff μ) * liftMonoPoly R blockOf μ

/-- `liftPoly 0 = 0`. -/
@[simp] theorem liftPoly_zero (R : Type) [CommRing R] {n B : Nat} (blockOf : Fin n → Fin B) :
    liftPoly R blockOf (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [liftPoly]

/-- `liftPoly 1 = 1`. -/
@[simp] theorem liftPoly_one (R : Type) [CommRing R] {n B : Nat} (blockOf : Fin n → Fin B) :
    liftPoly R blockOf (1 : MvPolynomial (Fin n) R) = 1 := by
  dsimp only [liftPoly]
  rw [Finset.sum_subset (s₂ := {0}) (fun _ hμ => Finset.mem_singleton.mpr (mem_support_one_eq_zero hμ))
    (fun _ _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, zero_mul])]
  simp

/-- `liftPoly` on a single monomial. -/
theorem liftPoly_monomial (R : Type) [CommRing R] {n B : Nat} (blockOf : Fin n → Fin B)
    (μ : Fin n →₀ Nat) (c : R) :
    liftPoly R blockOf (MvPolynomial.monomial μ c) = MvPolynomial.C c * liftMonoPoly R blockOf μ := by
  dsimp only [liftPoly]
  rw [Finset.sum_subset (s₂ := {μ}) MvPolynomial.support_monomial_subset
    (fun _ _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, zero_mul])]
  simp

/-- `liftPoly` distributes over addition. -/
theorem liftPoly_add (R : Type) [CommRing R] {n B : Nat} (blockOf : Fin n → Fin B)
    (p q : MvPolynomial (Fin n) R) :
    liftPoly R blockOf (p + q) = liftPoly R blockOf p + liftPoly R blockOf q := by
  let U := p.support ∪ q.support
  have h1 : liftPoly R blockOf (p + q) =
      ∑ μ ∈ U, MvPolynomial.C ((p + q).coeff μ) * liftMonoPoly R blockOf μ :=
    Finset.sum_subset MvPolynomial.support_add fun _ _ hnot => by
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, zero_mul]
  have h2 : liftPoly R blockOf p =
      ∑ μ ∈ U, MvPolynomial.C (p.coeff μ) * liftMonoPoly R blockOf μ :=
    Finset.sum_subset Finset.subset_union_left fun _ _ hnot => by
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, zero_mul]
  have h3 : liftPoly R blockOf q =
      ∑ μ ∈ U, MvPolynomial.C (q.coeff μ) * liftMonoPoly R blockOf μ :=
    Finset.sum_subset Finset.subset_union_right fun _ _ hnot => by
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, zero_mul]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul]

/-- `liftPoly` distributes over finite sums. -/
theorem liftPoly_sum {R ι : Type} [CommRing R] {n B : Nat} (blockOf : Fin n → Fin B)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    liftPoly R blockOf (∑ i ∈ s, f i) = ∑ i ∈ s, liftPoly R blockOf (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, liftPoly_add, ih]

/-- Monomial size of `liftPoly R blockOf p` is bounded by `3 ^ polyBdeg blockOf p * polySize p`. -/
theorem polySize_liftPoly_le (R : Type) [CommRing R] {n B : Nat} (blockOf : Fin n → Fin B)
    (p : MvPolynomial (Fin n) R) :
    polySize (liftPoly R blockOf p) ≤ 3 ^ polyBdeg blockOf p * polySize p := by
  dsimp only [liftPoly]
  calc
    polySize (∑ μ ∈ p.support, MvPolynomial.C (p.coeff μ) * liftMonoPoly R blockOf μ)
        ≤ ∑ μ ∈ p.support, polySize (MvPolynomial.C (p.coeff μ) * liftMonoPoly R blockOf μ) :=
          polySize_sum_le _ _
    _ ≤ ∑ _ ∈ p.support, 3 ^ polyBdeg blockOf p := by
          apply Finset.sum_le_sum; intro μ hμ
          have hsmul : MvPolynomial.C (p.coeff μ) * liftMonoPoly R blockOf μ =
              p.coeff μ • liftMonoPoly R blockOf μ := by rw [Algebra.smul_def]; rfl
          rw [hsmul]
          exact le_trans (polySize_smul_le _ _)
            (le_trans (polySize_liftMonoPoly_le R blockOf μ)
              (Nat.pow_le_pow_right (by decide) (Finset.le_sup (f := monoBdeg blockOf) hμ)))
    _ = 3 ^ polyBdeg blockOf p * polySize p := by simp [polySize, Nat.mul_comm]

private theorem liftMonoPoly_mul_disjoint (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) {μ ν : Fin n →₀ Nat}
    (hdisj : Disjoint (μ.support.image blockOf) (ν.support.image blockOf)) :
    liftMonoPoly R blockOf (μ + ν) = liftMonoPoly R blockOf μ * liftMonoPoly R blockOf ν := by
  have hsupp_add : (μ + ν).support = μ.support ∪ ν.support := by
    ext v; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]; omega
  dsimp only [liftMonoPoly]
  rw [hsupp_add, Finset.image_union, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun b hb => ?_
    have hnot := Finset.disjoint_left.mp hdisj hb
    dsimp only [liftMonoFactor]
    rw [blockSubMono0_add, blockSubMono1_add, blockSubMono0_eq_zero_of_notMem blockOf hnot,
      blockSubMono1_eq_zero_of_notMem blockOf hnot, add_zero, add_zero]
  · refine Finset.prod_congr rfl fun b hb => ?_
    have hnot := Finset.disjoint_right.mp hdisj hb
    dsimp only [liftMonoFactor]
    rw [blockSubMono0_add, blockSubMono1_add, blockSubMono0_eq_zero_of_notMem blockOf hnot,
      blockSubMono1_eq_zero_of_notMem blockOf hnot, zero_add, zero_add]

private theorem liftPoly_mul_disjoint (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) {p q : MvPolynomial (Fin n) R}
    (hdisj : ∀ μ ∈ p.support, ∀ ν ∈ q.support,
      Disjoint (μ.support.image blockOf) (ν.support.image blockOf)) :
    liftPoly R blockOf (p * q) = liftPoly R blockOf p * liftPoly R blockOf q := by
  conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
  rw [Finset.sum_mul, liftPoly_sum]
  conv_rhs => rw [liftPoly, liftPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  conv_lhs => rw [Finset.mul_sum, liftPoly_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [MvPolynomial.monomial_mul_monomial, liftPoly_monomial,
    liftMonoPoly_mul_disjoint R blockOf (hdisj μ hμ ν hν), map_mul]
  ring

private theorem liftPoly_single_block (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (b : Fin B) {p : MvPolynomial (Fin n) R}
    (hb : ∀ μ ∈ p.support, ∀ v ∈ μ.support, blockOf v = b) :
    liftPoly R blockOf p =
      (1 - MvPolynomial.X (liftSel b)) * MvPolynomial.rename liftX0 p +
        MvPolynomial.X (liftSel b) * MvPolynomial.rename liftX1 p := by
  have hsub : ∀ μ ∈ p.support, μ.support.image blockOf ⊆ {b} := fun μ hμ _ hb' => by
    rcases Finset.mem_image.mp hb' with ⟨v, hv, rfl⟩
    exact Finset.mem_singleton.mpr (hb μ hμ v hv)
  have hfilt : ∀ μ ∈ p.support, μ.filter (fun v => blockOf v = b) = μ := fun μ hμ => by
    ext v; simp only [Finsupp.filter_apply]; split_ifs with hvb
    · rfl
    · by_contra hne; exact hvb (hb μ hμ v (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  dsimp only [liftPoly]
  conv_rhs => rw [MvPolynomial.as_sum p]
  simp only [map_sum, MvPolynomial.rename_monomial, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [liftMonoPoly_eq_prod_superset R blockOf μ (hsub μ hμ), Finset.prod_singleton]
  dsimp only [liftMonoFactor, blockSubMono0, blockSubMono1]
  rw [hfilt μ hμ]
  rw [show MvPolynomial.monomial (Finsupp.mapDomain liftX0 μ) (p.coeff μ) =
      MvPolynomial.C (p.coeff μ) * MvPolynomial.monomial (Finsupp.mapDomain liftX0 μ) 1 by
        rw [MvPolynomial.C_mul_monomial, mul_one]]
  rw [show MvPolynomial.monomial (Finsupp.mapDomain liftX1 μ) (p.coeff μ) =
      MvPolynomial.C (p.coeff μ) * MvPolynomial.monomial (Finsupp.mapDomain liftX1 μ) 1 by
        rw [MvPolynomial.C_mul_monomial, mul_one]]
  ring

private theorem clausePoly_append_eq {R : Type} [CommRing R] {n : Nat} (c₁ c₂ : Clause n) :
    clausePoly R (c₁ ++ c₂) = clausePoly R c₁ * clausePoly R c₂ := by
  simp [clausePoly, List.map_append, List.prod_append]

private theorem clausePoly_reverse_eq {R : Type} [CommRing R] {n : Nat} (c : Clause n) :
    clausePoly R c.reverse = clausePoly R c := by
  induction c with
  | nil => simp [clausePoly]
  | cons l ls ih =>
      rw [List.reverse_cons, clausePoly_append_eq, ih]
      simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      ring

private theorem rename_clausePoly (R : Type) [CommRing R] {n m : Nat}
    (f : Fin n → Fin m) (c : Clause n) :
    MvPolynomial.rename f (clausePoly R c) =
      clausePoly R (c.map fun l => ⟨f l.var, l.sign⟩) := by
  induction c with
  | nil => simp [clausePoly]
  | cons l ls ih =>
      simp only [clausePoly, List.map_cons, List.prod_cons, map_mul]
      dsimp only [clausePoly] at ih
      rw [ih]
      congr 1; dsimp only [litPoly]; split_ifs <;> simp

private theorem sum_clausePoly_blockLiftClauseGo (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (bs : List (Fin B)) (hnodup : bs.Nodup) (c : Clause n)
    (selAcc : List (Lit (2 * n + B))) (σ : Fin B → Bool)
    (hcover : ∀ l ∈ c, blockOf l.var ∈ bs) :
    ((blockLiftClauseGo blockOf bs c selAcc σ).map (clausePoly R)).sum =
      clausePoly R selAcc * liftPoly R blockOf (clausePoly R c) := by
  induction bs generalizing c selAcc σ with
  | nil =>
      have hc : c = [] := by
        cases c with
        | nil => rfl
        | cons l _ => exact absurd (hcover l List.mem_cons_self) (by simp)
      subst hc
      simp only [blockLiftClauseGo, List.map_nil, List.append_nil, List.map_cons, List.sum_cons,
        List.sum_nil, add_zero, clausePoly_reverse_eq]
      have h1 : clausePoly R ([] : Clause n) = 1 := rfl
      rw [h1, liftPoly_one, mul_one]
  | cons b rest ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hb_not, hrest_nodup⟩
      let cb : Clause n := c.filter (fun l => decide (blockOf l.var = b))
      let crest : Clause n := c.filter (fun l => !(decide (blockOf l.var = b)))
      have hc_split : clausePoly R c = clausePoly R cb * clausePoly R crest := by
        dsimp only [cb, crest]
        clear hcover selAcc σ
        induction c with
        | nil => simp [clausePoly]
        | cons l ls ihc =>
            simp only [clausePoly, List.map_cons, List.prod_cons, List.filter_cons]
            cases decide (blockOf l.var = b)
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
              dsimp only [clausePoly] at ihc; rw [ihc]; ring
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
              dsimp only [clausePoly] at ihc; rw [ihc, mul_assoc]
      have hcb_blk : ∀ μ ∈ (clausePoly R cb).support, ∀ v ∈ μ.support, blockOf v = b := by
        intro μ hμ v hv
        obtain ⟨l, hl, rfl⟩ := clausePoly_support_subset_vars cb hμ hv
        exact of_decide_eq_true (List.mem_filter.mp hl).2
      have hcrest_cov : ∀ l ∈ crest, blockOf l.var ∈ rest := by
        intro l hl
        have hmem := List.mem_filter.mp hl
        have hne : blockOf l.var ≠ b := fun heq => by simp [heq] at hmem
        rcases List.mem_cons.mp (hcover l hmem.1) with heq | hr
        · exact absurd heq hne
        · exact hr
      have hdisj : ∀ μ ∈ (clausePoly R cb).support, ∀ ν ∈ (clausePoly R crest).support,
          Disjoint (μ.support.image blockOf) (ν.support.image blockOf) := by
        intro μ hμ ν hν
        rw [Finset.disjoint_left]; intro b' hb1 hb2
        rcases Finset.mem_image.mp hb1 with ⟨v1, hv1, rfl⟩
        rcases Finset.mem_image.mp hb2 with ⟨v2, hv2, hvb⟩
        obtain ⟨l2, hl2, rfl⟩ := clausePoly_support_subset_vars crest hν hv2
        have hmem2 := hcrest_cov l2 hl2
        rw [hvb, hcb_blk μ hμ v1 hv1] at hmem2
        exact hb_not hmem2
      have hbranch : ∀ (sbit : Bool),
          ((blockLiftClauseGo blockOf rest c (⟨liftSel b, !sbit⟩ :: selAcc)
              (fun b' => if b' = b then sbit else σ b')).map (clausePoly R)).sum =
            litPoly R ⟨liftSel b, !sbit⟩ *
              (MvPolynomial.rename (if sbit then liftX1 else liftX0) (clausePoly R cb)) *
              (clausePoly R selAcc * liftPoly R blockOf (clausePoly R crest)) := by
        intro sbit
        have hstep_map : ∀ (bs' : List (Fin B)) (sel' : List (Lit (2 * n + B))) (σ' : Fin B → Bool),
            (∀ b' ∈ bs', b' ≠ b) →
            ((blockLiftClauseGo blockOf bs' c sel'
                (fun b' => if b' = b then sbit else σ' b')).map (clausePoly R)).sum =
              MvPolynomial.rename (if sbit then liftX1 else liftX0) (clausePoly R cb) *
                ((blockLiftClauseGo blockOf bs' crest sel'
                  (fun b' => if b' = b then sbit else σ' b')).map (clausePoly R)).sum := by
          intro bs'
          induction bs' with
          | nil =>
              intro sel' σ' _
              simp only [blockLiftClauseGo, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, add_zero, clausePoly_append_eq]
              have hcl_split :
                  clausePoly R (c.map fun l =>
                      (⟨if (if blockOf l.var = b then sbit else σ' (blockOf l.var)) then
                          liftX1 l.var else liftX0 l.var, l.sign⟩ : Lit (2 * n + B))) =
                    MvPolynomial.rename (if sbit then (liftX1 (B := B)) else (liftX0 (B := B)))
                        (clausePoly R cb) *
                      clausePoly R (crest.map fun l =>
                        (⟨if (if blockOf l.var = b then sbit else σ' (blockOf l.var)) then
                            liftX1 l.var else liftX0 l.var, l.sign⟩ : Lit (2 * n + B))) := by
                rw [rename_clausePoly]
                let g : Lit n → Lit (2 * n + B) := fun l =>
                  ⟨if (if blockOf l.var = b then sbit else σ' (blockOf l.var)) then
                      liftX1 l.var else liftX0 l.var, l.sign⟩
                have hcb_g : cb.map (fun l => (⟨(if sbit then liftX1 else liftX0) l.var, l.sign⟩ :
                    Lit (2 * n + B))) = cb.map g := by
                  apply List.map_congr_left; intro l hl
                  have hlb : blockOf l.var = b := of_decide_eq_true (List.mem_filter.mp hl).2
                  cases sbit <;> simp [g, hlb]
                rw [hcb_g]
                change clausePoly R (c.map g) =
                  clausePoly R ((c.filter fun l => decide (blockOf l.var = b)).map g) *
                    clausePoly R ((c.filter fun l => !(decide (blockOf l.var = b))).map g)
                suffices hsp : ∀ cl : Clause n,
                    clausePoly R (cl.map g) =
                      clausePoly R ((cl.filter fun l => decide (blockOf l.var = b)).map g) *
                        clausePoly R ((cl.filter fun l => !(decide (blockOf l.var = b))).map g) from
                  hsp c
                intro cl
                induction cl with
                | nil => simp [clausePoly]
                | cons l ls ihc =>
                    simp only [List.filter_cons, List.map_cons, clausePoly, List.prod_cons]
                    dsimp only [clausePoly] at ihc
                    by_cases hlb : blockOf l.var = b
                    · simp only [hlb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        List.map_cons, List.prod_cons]
                      rw [ihc]; ring
                    · simp only [hlb, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                        List.map_cons, List.prod_cons]
                      rw [ihc]; ring
              rw [hcl_split]; ring
          | cons b0 r0 ihr =>
              intro sel' σ' hne
              have hb0_ne : b0 ≠ b := hne b0 List.mem_cons_self
              have hfun_eq : ∀ val : Bool,
                  (fun b' => if b' = b0 then val else if b' = b then sbit else σ' b') =
                    (fun b' => if b' = b then sbit else if b' = b0 then val else σ' b') := by
                intro val; funext b'
                by_cases h1 : b' = b0 <;> by_cases h2 : b' = b
                · exact absurd (h1.symm.trans h2) hb0_ne
                · subst h1; simp [hb0_ne]
                · subst h2; simp [hb0_ne.symm]
                · simp [h1, h2]
              simp only [blockLiftClauseGo, List.map_append, List.sum_append]
              rw [hfun_eq false, hfun_eq true,
                ihr _ _ (fun b' hb' => hne b' (List.mem_cons_of_mem _ hb')),
                ihr _ _ (fun b' hb' => hne b' (List.mem_cons_of_mem _ hb'))]
              ring
        rw [hstep_map rest _ σ (fun b' hb' heq => hb_not (heq ▸ hb')),
          ih hrest_nodup crest _ _ hcrest_cov]
        simp only [clausePoly, List.map_cons, List.prod_cons]; ring
      simp only [blockLiftClauseGo, List.map_append, List.sum_append]
      have h0 := hbranch false
      have h1 := hbranch true
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0 h1
      rw [h0, h1, hc_split, liftPoly_mul_disjoint R blockOf hdisj,
        liftPoly_single_block R blockOf b hcb_blk]
      simp only [litPoly, ↓reduceIte, Bool.false_eq_true]; ring

/-- Exact clause-sum identity: the sum of `clausePoly R` over all clauses in
`blockLiftClause blockOf c` is syntactically equal to `liftPoly R blockOf (clausePoly R c)`. -/
theorem sum_clausePoly_blockLiftClause (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (c : Clause n) :
    ((blockLiftClause blockOf c).map (clausePoly R)).sum =
      liftPoly R blockOf (clausePoly R c) := by
  have h := sum_clausePoly_blockLiftClauseGo R blockOf (clauseBlocks blockOf c)
    (nodup_clauseBlocks blockOf c) c [] (fun _ => false)
    (fun l hl => (mem_clauseBlocks_iff blockOf c _).mpr ⟨l, hl, rfl⟩)
  simpa [blockLiftClause, clausePoly] using h

private theorem liftMonoFactor_mul_sub (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (b : Fin B) (μ ν : Fin n →₀ Nat) :
    liftMonoFactor R blockOf b μ * liftMonoFactor R blockOf b ν -
      liftMonoFactor R blockOf b (μ + ν) =
    ((MvPolynomial.monomial (blockSubMono0 blockOf b μ) (1 : R) -
      MvPolynomial.monomial (blockSubMono1 blockOf b μ) 1) *
     (MvPolynomial.monomial (blockSubMono0 blockOf b ν) 1 -
      MvPolynomial.monomial (blockSubMono1 blockOf b ν) 1)) *
      (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)) := by
  dsimp only [liftMonoFactor]
  rw [blockSubMono0_add, blockSubMono1_add]
  have hm0 : MvPolynomial.monomial (blockSubMono0 blockOf b μ + blockSubMono0 blockOf b ν) (1 : R) =
      MvPolynomial.monomial (blockSubMono0 blockOf b μ) 1 *
        MvPolynomial.monomial (blockSubMono0 blockOf b ν) 1 := by
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
  have hm1 : MvPolynomial.monomial (blockSubMono1 blockOf b μ + blockSubMono1 blockOf b ν) (1 : R) =
      MvPolynomial.monomial (blockSubMono1 blockOf b μ) 1 *
        MvPolynomial.monomial (blockSubMono1 blockOf b ν) 1 := by
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hm0, hm1]; ring

private theorem polySize_liftMonoFactor_err_le (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (b : Fin B) (μ ν : Fin n →₀ Nat) :
    polySize (((MvPolynomial.monomial (blockSubMono0 blockOf b μ) (1 : R) -
      MvPolynomial.monomial (blockSubMono1 blockOf b μ) 1) *
     (MvPolynomial.monomial (blockSubMono0 blockOf b ν) 1 -
      MvPolynomial.monomial (blockSubMono1 blockOf b ν) 1))) ≤ 4 := by
  have hsub : ∀ e₁ e₂ : Fin (2 * n + B) →₀ Nat,
      polySize (MvPolynomial.monomial e₁ (1 : R) - MvPolynomial.monomial e₂ 1) ≤ 2 := fun e₁ e₂ => by
    rw [sub_eq_add_neg]
    have h := polySize_add_le (MvPolynomial.monomial e₁ (1 : R)) (-MvPolynomial.monomial e₂ 1)
    rw [polySize_neg] at h
    have h1 := polySize_monomial_le_one (R := R) e₁ 1
    have h2 := polySize_monomial_le_one (R := R) e₂ 1
    omega
  exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul (hsub _ _) (hsub _ _))

private theorem liftMonoPoly_mul_sub_decomp (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (μ ν : Fin n →₀ Nat) :
    ∃ Q : Fin B → MvPolynomial (Fin (2 * n + B)) R,
      liftMonoPoly R blockOf μ * liftMonoPoly R blockOf ν - liftMonoPoly R blockOf (μ + ν) =
        ∑ b : Fin B, Q b * (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)) ∧
      (∑ b : Fin B, polySize (Q b)) ≤
        4 * monoBdeg blockOf μ * 3 ^ (monoBdeg blockOf μ + monoBdeg blockOf ν) := by
  let Sμ := μ.support.image blockOf
  let Sν := ν.support.image blockOf
  let U := Sμ ∪ Sν
  have hsub_add : (μ + ν).support.image blockOf ⊆ U := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    have hv' : μ v ≠ 0 ∨ ν v ≠ 0 := by
      have hne := Finsupp.mem_support_iff.mp hv; rw [Finsupp.add_apply] at hne; omega
    rcases hv' with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finsupp.mem_support_iff.mpr h1, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finsupp.mem_support_iff.mpr h2, rfl⟩)
  have hU_eq : liftMonoPoly R blockOf μ * liftMonoPoly R blockOf ν -
      liftMonoPoly R blockOf (μ + ν) =
      (∏ b ∈ U, (liftMonoFactor R blockOf b μ * liftMonoFactor R blockOf b ν)) -
        (∏ b ∈ U, liftMonoFactor R blockOf b (μ + ν)) := by
    rw [liftMonoPoly_eq_prod_superset R blockOf μ Finset.subset_union_left,
      liftMonoPoly_eq_prod_superset R blockOf ν Finset.subset_union_right,
      liftMonoPoly_eq_prod_superset R blockOf (μ + ν) hsub_add, Finset.prod_mul_distrib]
  let S := Sμ ∩ Sν
  let Rrest := U \ S
  have hdisj_SR : Disjoint S Rrest := Finset.disjoint_sdiff
  have hSR_union : S ∪ Rrest = U := Finset.union_sdiff_of_subset fun _ hb =>
    Finset.mem_union_left _ (Finset.mem_inter.mp hb).1
  have hRrest_prod_eq :
      (∏ b ∈ Rrest, (liftMonoFactor R blockOf b μ * liftMonoFactor R blockOf b ν)) =
        ∏ b ∈ Rrest, liftMonoFactor R blockOf b (μ + ν) := by
    refine Finset.prod_congr rfl fun b hb => ?_
    have hbU := (Finset.mem_sdiff.mp hb).1
    have hbS := (Finset.mem_sdiff.mp hb).2
    rcases Finset.mem_union.mp hbU with h1 | h2
    · have hnot : b ∉ Sν := fun h2 => hbS (Finset.mem_inter.mpr ⟨h1, h2⟩)
      rw [liftMonoFactor_eq_one_of_notMem R blockOf hnot, mul_one]
      dsimp only [liftMonoFactor]
      rw [blockSubMono0_add, blockSubMono1_add, blockSubMono0_eq_zero_of_notMem blockOf hnot,
        blockSubMono1_eq_zero_of_notMem blockOf hnot, add_zero, add_zero]
    · have hnot : b ∉ Sμ := fun h1 => hbS (Finset.mem_inter.mpr ⟨h1, h2⟩)
      rw [liftMonoFactor_eq_one_of_notMem R blockOf hnot, one_mul]
      dsimp only [liftMonoFactor]
      rw [blockSubMono0_add, blockSubMono1_add, blockSubMono0_eq_zero_of_notMem blockOf hnot,
        blockSubMono1_eq_zero_of_notMem blockOf hnot, zero_add, zero_add]
  let P_rest := ∏ b ∈ Rrest, liftMonoFactor R blockOf b (μ + ν)
  have hP_rest_sz : polySize P_rest ≤ 3 ^ Rrest.card :=
    polySize_prod_liftMonoFactor_le R blockOf (μ + ν) Rrest
  have htele : ∀ T : Finset (Fin B),
      ∃ QT : Fin B → MvPolynomial (Fin (2 * n + B)) R,
        (∏ b ∈ T, (liftMonoFactor R blockOf b μ * liftMonoFactor R blockOf b ν)) -
          (∏ b ∈ T, liftMonoFactor R blockOf b (μ + ν)) =
          ∑ b : Fin B, QT b * (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)) ∧
        (∑ b : Fin B, polySize (QT b)) ≤ 4 * T.card * 9 ^ T.card := by
    intro T
    induction T using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp, by simp [polySize]⟩
    | @insert b T' hb ih =>
        obtain ⟨QT', hQT'_eq, hQT'_sz⟩ := ih
        let A := liftMonoFactor R blockOf b μ * liftMonoFactor R blockOf b ν
        let W := liftMonoFactor R blockOf b (μ + ν)
        let E := (MvPolynomial.monomial (blockSubMono0 blockOf b μ) (1 : R) -
            MvPolynomial.monomial (blockSubMono1 blockOf b μ) 1) *
          (MvPolynomial.monomial (blockSubMono0 blockOf b ν) 1 -
            MvPolynomial.monomial (blockSubMono1 blockOf b ν) 1)
        let P_T := ∏ b' ∈ T', liftMonoFactor R blockOf b' (μ + ν)
        have hA_sz : polySize A ≤ 9 := le_trans (polySize_mul_le _ _)
          (Nat.mul_le_mul (polySize_liftMonoFactor_le _ _ _ _) (polySize_liftMonoFactor_le _ _ _ _))
        have hP_T_sz : polySize P_T ≤ 9 ^ T'.card :=
          le_trans (polySize_prod_liftMonoFactor_le R blockOf (μ + ν) T')
            (Nat.pow_le_pow_left (by decide) _)
        let Qnew : Fin B → MvPolynomial (Fin (2 * n + B)) R := fun b' =>
          A * QT' b' + if b' = b then E * P_T else 0
        refine ⟨Qnew, ?_, ?_⟩
        · rw [Finset.prod_insert hb, Finset.prod_insert hb]
          have hstep : A * (∏ b' ∈ T', (liftMonoFactor R blockOf b' μ * liftMonoFactor R blockOf b' ν)) -
              W * P_T =
              A * ((∏ b' ∈ T', (liftMonoFactor R blockOf b' μ * liftMonoFactor R blockOf b' ν)) - P_T) +
                (A - W) * P_T := by ring
          rw [hstep, hQT'_eq, liftMonoFactor_mul_sub R blockOf b μ ν]
          simp only [Qnew, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
          congr 1; dsimp only [E]; ring
        · rw [Finset.card_insert_of_notMem hb]
          have hite : (∑ b' : Fin B, polySize (if b' = b then E * P_T else 0)) = polySize (E * P_T) := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hne; simp [hne, polySize]
            · intro h; exact absurd (Finset.mem_univ b) h
          calc
            ∑ b' : Fin B, polySize (Qnew b')
                ≤ (∑ b' : Fin B, polySize (A * QT' b')) +
                    ∑ b' : Fin B, polySize (if b' = b then E * P_T else 0) :=
                  le_trans (Finset.sum_le_sum fun _ _ => polySize_add_le _ _) (le_of_eq Finset.sum_add_distrib)
            _ ≤ 9 * (∑ b' : Fin B, polySize (QT' b')) + polySize (E * P_T) := by
                  rw [hite, Finset.mul_sum]
                  exact Nat.add_le_add_right (Finset.sum_le_sum fun _ _ =>
                    le_trans (polySize_mul_le _ _) (Nat.mul_le_mul_right _ hA_sz)) _
            _ ≤ 9 * (4 * T'.card * 9 ^ T'.card) + 4 * 9 ^ T'.card :=
                  Nat.add_le_add (Nat.mul_le_mul_left 9 hQT'_sz)
                    (le_trans (polySize_mul_le _ _)
                      (Nat.mul_le_mul (polySize_liftMonoFactor_err_le R blockOf b μ ν) hP_T_sz))
            _ ≤ 4 * (T'.card + 1) * 9 ^ (T'.card + 1) := by
                  rw [pow_succ']; nlinarith
  obtain ⟨QS, hQS_eq, hQS_sz⟩ := htele S
  refine ⟨fun b => P_rest * QS b, ?_, ?_⟩
  · rw [hU_eq, ← hSR_union, Finset.prod_union hdisj_SR, Finset.prod_union hdisj_SR, hRrest_prod_eq]
    have hfac :
        (∏ b ∈ S, liftMonoFactor R blockOf b μ * liftMonoFactor R blockOf b ν) * P_rest -
          (∏ b ∈ S, liftMonoFactor R blockOf b (μ + ν)) * P_rest =
        P_rest * ((∏ b ∈ S, liftMonoFactor R blockOf b μ * liftMonoFactor R blockOf b ν) -
          (∏ b ∈ S, liftMonoFactor R blockOf b (μ + ν))) := by ring
    rw [hfac, hQS_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · have hcard_sum : Rrest.card + 2 * S.card = Sμ.card + Sν.card := by
      have h1 : S.card + Rrest.card = U.card := by
        rw [← Finset.card_union_of_disjoint hdisj_SR, hSR_union]
      have h2 : U.card + S.card = Sμ.card + Sν.card := Finset.card_union_add_card_inter Sμ Sν
      omega
    have hpow_eq : 3 ^ Rrest.card * 9 ^ S.card = 3 ^ (monoBdeg blockOf μ + monoBdeg blockOf ν) := by
      rw [show (9 : Nat) ^ S.card = 3 ^ (2 * S.card) by
        rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul], ← Nat.pow_add, hcard_sum]
      rfl
    calc
      ∑ b : Fin B, polySize (P_rest * QS b)
          ≤ 3 ^ Rrest.card * ∑ b : Fin B, polySize (QS b) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun _ _ =>
              le_trans (polySize_mul_le _ _) (Nat.mul_le_mul_right _ hP_rest_sz)
      _ ≤ 3 ^ Rrest.card * (4 * S.card * 9 ^ S.card) := Nat.mul_le_mul_left _ hQS_sz
      _ = 4 * S.card * (3 ^ Rrest.card * 9 ^ S.card) := by ring
      _ = 4 * S.card * 3 ^ (monoBdeg blockOf μ + monoBdeg blockOf ν) := by rw [hpow_eq]
      _ ≤ 4 * monoBdeg blockOf μ * 3 ^ (monoBdeg blockOf μ + monoBdeg blockOf ν) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Finset.card_le_card Finset.inter_subset_left))

/-- Multiplicativity defect of `liftPoly` lies in the selector Boolean ideal `⟨s_b^2 - s_b⟩` with
monomial size bounded purely in terms of block-degrees `polyBdeg`. -/
theorem liftPoly_mul_sub_decomp (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (p q : MvPolynomial (Fin n) R) :
    ∃ Q : Fin B → MvPolynomial (Fin (2 * n + B)) R,
      liftPoly R blockOf p * liftPoly R blockOf q - liftPoly R blockOf (p * q) =
        ∑ b : Fin B, Q b * (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)) ∧
      (∑ b : Fin B, polySize (Q b)) ≤
        4 * polyBdeg blockOf p * 3 ^ (polyBdeg blockOf p + polyBdeg blockOf q) *
          polySize p * polySize q := by
  choose Qm hQm_eq hQm_sz using fun μ ν => liftMonoPoly_mul_sub_decomp R blockOf μ ν
  let Q : Fin B → MvPolynomial (Fin (2 * n + B)) R := fun b =>
    ∑ μ ∈ p.support, ∑ ν ∈ q.support, MvPolynomial.C (p.coeff μ * q.coeff ν) * Qm μ ν b
  refine ⟨Q, ?_, ?_⟩
  · have hmul : liftPoly R blockOf (p * q) =
        ∑ μ ∈ p.support, ∑ ν ∈ q.support,
          MvPolynomial.C (p.coeff μ * q.coeff ν) * liftMonoPoly R blockOf (μ + ν) := by
      conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
      rw [Finset.sum_mul, liftPoly_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum, liftPoly_sum]
      exact Finset.sum_congr rfl fun ν _ => by rw [MvPolynomial.monomial_mul_monomial, liftPoly_monomial]
    have hprod : liftPoly R blockOf p * liftPoly R blockOf q =
        ∑ μ ∈ p.support, ∑ ν ∈ q.support,
          MvPolynomial.C (p.coeff μ * q.coeff ν) *
            (liftMonoPoly R blockOf μ * liftMonoPoly R blockOf ν) := by
      dsimp only [liftPoly]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by rw [map_mul]; ring
    rw [hprod, hmul, ← Finset.sum_sub_distrib]
    have hinner :
        ∑ μ ∈ p.support,
          ((∑ ν ∈ q.support, MvPolynomial.C (p.coeff μ * q.coeff ν) *
              (liftMonoPoly R blockOf μ * liftMonoPoly R blockOf ν)) -
           (∑ ν ∈ q.support, MvPolynomial.C (p.coeff μ * q.coeff ν) *
              liftMonoPoly R blockOf (μ + ν))) =
        ∑ μ ∈ p.support, ∑ ν ∈ q.support, ∑ b : Fin B,
          (MvPolynomial.C (p.coeff μ * q.coeff ν) * Qm μ ν b) *
            (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← mul_sub, hQm_eq μ ν, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hinner]
    trans ∑ b : Fin B, ∑ μ ∈ p.support, ∑ ν ∈ q.support,
        (MvPolynomial.C (p.coeff μ * q.coeff ν) * Qm μ ν b) *
          (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b))
    · exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    · refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [Q]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  · calc
      ∑ b : Fin B, polySize (Q b)
          ≤ ∑ b : Fin B, ∑ μ ∈ p.support, ∑ ν ∈ q.support, polySize (Qm μ ν b) := by
            apply Finset.sum_le_sum; intro b _
            refine le_trans (polySize_sum_le _ _) (Finset.sum_le_sum fun μ _ =>
              le_trans (polySize_sum_le _ _) (Finset.sum_le_sum fun ν _ => ?_))
            have hsmul : MvPolynomial.C (p.coeff μ * q.coeff ν) * Qm μ ν b =
                (p.coeff μ * q.coeff ν) • Qm μ ν b := by rw [Algebra.smul_def]; rfl
            rw [hsmul]; exact polySize_smul_le _ _
      _ = ∑ μ ∈ p.support, ∑ ν ∈ q.support, ∑ b : Fin B, polySize (Qm μ ν b) := by
            exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
      _ ≤ ∑ μ ∈ p.support, ∑ ν ∈ q.support,
            4 * polyBdeg blockOf p * 3 ^ (polyBdeg blockOf p + polyBdeg blockOf q) := by
            apply Finset.sum_le_sum; intro μ hμ
            apply Finset.sum_le_sum; intro ν hν
            have hμb : monoBdeg blockOf μ ≤ polyBdeg blockOf p := Finset.le_sup (f := monoBdeg blockOf) hμ
            have hνb : monoBdeg blockOf ν ≤ polyBdeg blockOf q := Finset.le_sup (f := monoBdeg blockOf) hν
            exact le_trans (hQm_sz μ ν)
              (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hμb)
                (Nat.pow_le_pow_right (by decide) (Nat.add_le_add hμb hνb)))
      _ = 4 * polyBdeg blockOf p * 3 ^ (polyBdeg blockOf p + polyBdeg blockOf q) *
            polySize p * polySize q := by
            simp only [Finset.sum_const, smul_eq_mul, polySize]; ring

private theorem liftPoly_boolAx (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (v : Fin n) :
    liftPoly R blockOf (MvPolynomial.X v ^ 2 - MvPolynomial.X v) =
      (1 - MvPolynomial.X (liftSel (blockOf v))) *
        (MvPolynomial.X (liftX0 v) ^ 2 - MvPolynomial.X (liftX0 v)) +
      MvPolynomial.X (liftSel (blockOf v)) *
        (MvPolynomial.X (liftX1 v) ^ 2 - MvPolynomial.X (liftX1 v)) := by
  have hb : ∀ μ ∈ (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin n) R).support,
      ∀ u ∈ μ.support, blockOf u = blockOf v := by
    intro μ hμ u hu
    rw [sub_eq_add_neg] at hμ
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
    · rw [MvPolynomial.X_pow_eq_monomial] at h1
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)] at hu
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
    · have h2' : μ ∈ (MvPolynomial.X v : MvPolynomial (Fin n) R).support := by
        simpa [MvPolynomial.mem_support_iff] using h2
      rw [mem_support_X_eq_single h2'] at hu
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
  rw [liftPoly_single_block R blockOf (blockOf v) hb]
  simp [map_sub, map_pow]

private theorem polySize_boolAx_le (R : Type) [CommRing R] {m : Nat} (v : Fin m) :
    polySize (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin m) R) ≤ 2 := by
  rw [sub_eq_add_neg]
  have ha := polySize_add_le (MvPolynomial.X v ^ 2 : MvPolynomial (Fin m) R) (-MvPolynomial.X v)
  rw [polySize_neg] at ha
  have h1 : polySize (MvPolynomial.X v ^ 2 : MvPolynomial (Fin m) R) ≤ 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]; exact polySize_monomial_le_one _ _
  have h2 := polySize_X_le (R := R) (n := m) v
  omega

private theorem polyBdeg_boolAx_le (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (v : Fin n) :
    polyBdeg blockOf (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 1 := by
  dsimp only [polyBdeg]
  apply Finset.sup_le; intro μ hμ
  rw [sub_eq_add_neg] at hμ
  have hsub : μ.support.image blockOf ⊆ {blockOf v} := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
    · rw [MvPolynomial.X_pow_eq_monomial] at h1
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)] at hu
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
      exact Finset.mem_singleton_self _
    · have h2' : μ ∈ (MvPolynomial.X v : MvPolynomial (Fin n) R).support := by
        simpa [MvPolynomial.mem_support_iff] using h2
      rw [mem_support_X_eq_single h2'] at hu
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
      exact Finset.mem_singleton_self _
  exact le_trans (Finset.card_le_card hsub) (by simp)

private theorem polySize_clausePoly_blockLiftClause_le (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (c : Clause n) {c' : Clause (2 * n + B)}
    (hc' : c' ∈ blockLiftClause blockOf c) :
    polySize (clausePoly R c') ≤ 2 ^ blockWidth blockOf c * polySize (clausePoly R c) := by
  have hgo : ∀ (bs : List (Fin B)) (selAcc : List (Lit (2 * n + B))) (σ : Fin B → Bool),
      ∀ cl ∈ blockLiftClauseGo blockOf bs c selAcc σ,
        polySize (clausePoly R cl) ≤ 2 ^ (selAcc.length + bs.length) * polySize (clausePoly R c) := by
    intro bs
    induction bs with
    | nil =>
        intro selAcc σ cl hcl
        simp only [blockLiftClauseGo, List.mem_singleton] at hcl
        subst hcl
        rw [clausePoly_append_eq, clausePoly_reverse_eq]
        have hsel_sz : polySize (clausePoly R selAcc) ≤ 2 ^ selAcc.length := by
          clear σ
          induction selAcc with
          | nil =>
              simp only [clausePoly, List.map_nil, List.prod_nil, List.length_nil, pow_zero]
              exact polySize_C_le (1 : R)
          | cons l ls ihs =>
              simp only [clausePoly, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
              have hlit : polySize (litPoly R l) ≤ 2 := by
                dsimp only [litPoly]; split_ifs
                · rw [sub_eq_add_neg]
                  have ha := polySize_add_le (1 : MvPolynomial (Fin (2 * n + B)) R) (-MvPolynomial.X l.var)
                  rw [polySize_neg] at ha
                  have h1 : polySize (1 : MvPolynomial (Fin (2 * n + B)) R) ≤ 1 := polySize_C_le 1
                  have h2 := polySize_X_le (R := R) (n := 2 * n + B) l.var
                  omega
                · exact le_trans (polySize_X_le _) (by decide)
              exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hlit ihs)
        let f : Fin n → Fin (2 * n + B) := fun v => if σ (blockOf v) then liftX1 v else liftX0 v
        have hf_inj : Function.Injective f := by
          intro u v huv; dsimp only [f] at huv
          by_cases hu : σ (blockOf u) = true <;> by_cases hv : σ (blockOf v) = true
          · simp only [hu, hv, ↓reduceIte] at huv; exact liftX1_injective huv
          · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at huv
            exact absurd huv.symm (liftX0_ne_liftX1 v u)
          · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at huv
            exact absurd huv (liftX0_ne_liftX1 u v)
          · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at huv; exact liftX0_injective huv
        have hmap_sz :
            polySize (clausePoly R (c.map fun l => (⟨f l.var, l.sign⟩ : Lit (2 * n + B)))) =
              polySize (clausePoly R c) := by
          rw [← rename_clausePoly]
          dsimp only [polySize]
          rw [MvPolynomial.support_rename_of_injective hf_inj, Finset.card_image_of_injective]
          exact Finsupp.mapDomain_injective hf_inj
        calc
          polySize (clausePoly R selAcc *
              clausePoly R (c.map fun l => (⟨f l.var, l.sign⟩ : Lit (2 * n + B))))
              ≤ polySize (clausePoly R selAcc) * polySize (clausePoly R c) := by
                rw [← hmap_sz]; exact polySize_mul_le _ _
          _ ≤ 2 ^ (selAcc.length + 0) * polySize (clausePoly R c) :=
                Nat.mul_le_mul_right _ (by simpa using hsel_sz)
    | cons b rest ihr =>
        intro selAcc σ cl hcl
        rcases List.mem_append.mp hcl with h0 | h1
        · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using
            ihr (⟨liftSel b, true⟩ :: selAcc) _ cl h0
        · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using
            ihr (⟨liftSel b, false⟩ :: selAcc) _ cl h1
  simpa [blockWidth] using hgo (clauseBlocks blockOf c) [] (fun _ => false) c' hc'

private theorem sum_fin_eq_zip_sum {α β γ : Type} [AddCommMonoid γ]
    (xs : List α) (ys : List β) (hlen : xs.length = ys.length) (f : α → β → γ) :
    (∑ j : Fin ys.length, f (xs[j.val]'(by omega)) ys[j.val]) =
      ((xs.zip ys).map fun p => f p.1 p.2).sum := by
  have hzip : (xs.zip ys).map (fun p => f p.1 p.2) =
      (List.finRange ys.length).map (fun j => f (xs[j.val]'(by omega)) ys[j.val]) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2; simp
  rw [hzip, ← Fin.sum_univ_def]

/-- **Block-Lifted Nullstellensatz Upper Bound (`ns_blockLift_poly_ub`, dRGNPRS21 §10.1):**
Over any `[CommRing R]`, any `AlgNSRefutation` `π` of `F₀` whose multipliers have block-degree
at most `D` (on a CNF of block-width at most `W`) lifts to an `AlgNSRefutation` `π'` of
`blockLiftCNF blockOf F₀` with monomial size bounded purely in terms of `D`, `W`, and `π.size`
(completely independent of total variable degree!). -/
theorem ns_blockLift_poly_ub {R : Type} [CommRing R] {n B D W : Nat}
    (blockOf : Fin n → Fin B) (F₀ : CNF n)
    (hW : ∀ c ∈ F₀, blockWidth blockOf c ≤ W)
    (π : AlgNSRefutation R (F₀.map (clausePoly R)))
    (hD_ax : ∀ j : Fin F₀.length,
      polyBdeg blockOf (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) ≤ D)
    (hD_bool : ∀ v : Fin n, polyBdeg blockOf (π.boolPolys v) ≤ D) :
    ∃ π' : AlgNSRefutation R ((blockLiftCNF blockOf F₀).map (clausePoly R)),
      π'.size ≤ 16 * (D + 1) * 4 ^ W * 3 ^ (D + W + 1) * π.size := by
  have hlen : π.axPolys.length = F₀.length := by rw [π.axLen, List.length_map]
  let axF₀ : List (MvPolynomial (Fin n) R) := F₀.map (clausePoly R)
  let axLift : List (MvPolynomial (Fin (2 * n + B)) R) := (blockLiftCNF blockOf F₀).map (clausePoly R)
  let pOf : Fin F₀.length → MvPolynomial (Fin n) R := fun j => π.axPolys[j.val]'(by omega)
  let axPair : List (Clause n × MvPolynomial (Fin n) R) :=
    (List.finRange F₀.length).map fun j => (F₀[j.val], pOf j)
  let liftedCoeffs : List (MvPolynomial (Fin (2 * n + B)) R) :=
    axPair.flatMap fun cp =>
      List.replicate (blockLiftClause blockOf cp.1).length (liftPoly R blockOf cp.2)
  have hflat_eq : axPair.flatMap (fun cp => blockLiftClause blockOf cp.1) =
      blockLiftCNF blockOf F₀ := by
    dsimp only [axPair, blockLiftCNF]
    rw [List.flatMap_map]
    have hF : (List.finRange F₀.length).map (fun j => F₀[j.val]) = F₀ := by
      apply List.ext_getElem <;> simp
    conv_rhs => rw [← hF]
    rw [List.flatMap_map]
  have hlifted_len : liftedCoeffs.length = ((blockLiftCNF blockOf F₀).map (clausePoly R)).length := by
    rw [List.length_map, ← hflat_eq]
    dsimp only [liftedCoeffs]
    rw [List.length_flatMap, List.length_flatMap]
    congr 1; apply List.map_congr_left; intro cp _; simp
  choose Qax hQax_eq hQax_sz using fun j : Fin F₀.length =>
    liftPoly_mul_sub_decomp R blockOf (pOf j) (clausePoly R F₀[j.val])
  choose Qbool hQbool_eq hQbool_sz using fun v : Fin n =>
    liftPoly_mul_sub_decomp R blockOf (π.boolPolys v) (MvPolynomial.X v ^ 2 - MvPolynomial.X v)
  let Qsel : Fin B → MvPolynomial (Fin (2 * n + B)) R := fun b =>
    -(∑ j : Fin F₀.length, Qax j b) - ∑ v : Fin n, Qbool v b
  let liftedBool : Fin (2 * n + B) → MvPolynomial (Fin (2 * n + B)) R := fun idx =>
    if h0 : idx.val < n then
      let v : Fin n := ⟨idx.val, h0⟩
      liftPoly R blockOf (π.boolPolys v) * (1 - MvPolynomial.X (liftSel (blockOf v)))
    else if h1 : idx.val < 2 * n then
      let v : Fin n := ⟨idx.val - n, by omega⟩
      liftPoly R blockOf (π.boolPolys v) * MvPolynomial.X (liftSel (blockOf v))
    else
      Qsel ⟨idx.val - 2 * n, by omega⟩
  have hl0 : ∀ v : Fin n, liftedBool (liftX0 v) =
      liftPoly R blockOf (π.boolPolys v) * (1 - MvPolynomial.X (liftSel (blockOf v))) := fun v => by
    simp [liftedBool, liftX0, v.isLt]
  have hl1 : ∀ v : Fin n, liftedBool (liftX1 v) =
      liftPoly R blockOf (π.boolPolys v) * MvPolynomial.X (liftSel (blockOf v)) := fun v => by
    have hnot : ¬ (n + v.val < n) := by omega
    have hlt : n + v.val < 2 * n := by omega
    simp [liftedBool, liftX1, hnot, hlt]
  have hl2 : ∀ b : Fin B, liftedBool (liftSel b) = Qsel b := fun b => by
    have hnot0 : ¬ (2 * n + b.val < n) := by omega
    have hnot1 : ¬ (2 * n + b.val < 2 * n) := by omega
    simp [liftedBool, liftSel, hnot0, hnot1]
  have hsum_ax_zip :
      ((liftedCoeffs.zip ((blockLiftCNF blockOf F₀).map (clausePoly R))).map
        fun pf => pf.1 * pf.2).sum =
      ∑ j : Fin F₀.length, liftPoly R blockOf (pOf j) * liftPoly R blockOf (clausePoly R F₀[j.val]) := by
    have hpair_zip : ∀ (l : List (Clause n × MvPolynomial (Fin n) R)),
        (((l.flatMap fun cp => List.replicate (blockLiftClause blockOf cp.1).length
            (liftPoly R blockOf cp.2)).zip
          ((l.flatMap fun cp => blockLiftClause blockOf cp.1).map (clausePoly R))).map
            fun pf => pf.1 * pf.2).sum =
        (l.map fun cp => liftPoly R blockOf cp.2 * liftPoly R blockOf (clausePoly R cp.1)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons cp rest ih =>
          simp only [List.flatMap_cons, List.map_append]
          have hlen_hd : (List.replicate (blockLiftClause blockOf cp.1).length
              (liftPoly R blockOf cp.2)).length =
              ((blockLiftClause blockOf cp.1).map (clausePoly R)).length := by simp
          rw [List.zip_append hlen_hd, List.map_append, List.sum_append, ih, List.map_cons,
            List.sum_cons]
          congr 1
          have hrep : ∀ (p : MvPolynomial (Fin (2 * n + B)) R)
              (ys : List (MvPolynomial (Fin (2 * n + B)) R)),
              (((List.replicate ys.length p).zip ys).map fun pf => pf.1 * pf.2).sum = p * ys.sum := by
            intro p ys
            induction ys with
            | nil => simp
            | cons y ys ihy =>
                simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons,
                  List.map_cons, List.sum_cons, ihy, mul_add]
          rw [← List.length_map (f := clausePoly R), hrep, sum_clausePoly_blockLiftClause]
    dsimp only [liftedCoeffs]
    rw [← hflat_eq, hpair_zip axPair]
    dsimp only [axPair]; rw [List.map_map, ← Fin.sum_univ_def]; rfl
  have hpi_sum_eq :
      (∑ j : Fin axF₀.length,
        (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axF₀[j.val]) =
      ∑ j : Fin F₀.length, pOf j * clausePoly R F₀[j.val] := by
    rw [sum_fin_eq_zip_sum π.axPolys axF₀ π.axLen]
    have hzip : (π.axPolys.zip axF₀).map (fun pf => pf.1 * pf.2) =
        (List.finRange F₀.length).map (fun j => pOf j * clausePoly R F₀[j.val]) := by
      apply List.ext_getElem
      · simp [axF₀, hlen]
      · intro i hi1 hi2; simp [axF₀, pOf]
    rw [hzip, ← Fin.sum_univ_def]
  have hident :
      (∑ j : Fin axLift.length,
        (liftedCoeffs[j.val]'(by rw [hlifted_len]; exact j.isLt)) *
          axLift[j.val]) +
      ∑ idx : Fin (2 * n + B), liftedBool idx * (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx) = 1 := by
    rw [sum_fin_eq_zip_sum liftedCoeffs _ hlifted_len, hsum_ax_zip, sum_lift_split]
    have hbool_split :
        (∑ v : Fin n, liftedBool (liftX0 v) * (MvPolynomial.X (liftX0 v) ^ 2 - MvPolynomial.X (liftX0 v))) +
        (∑ v : Fin n, liftedBool (liftX1 v) * (MvPolynomial.X (liftX1 v) ^ 2 - MvPolynomial.X (liftX1 v))) =
        ∑ v : Fin n, liftPoly R blockOf (π.boolPolys v) *
          liftPoly R blockOf (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [hl0, hl1, liftPoly_boolAx]; ring
    rw [hbool_split]
    have h1 := congrArg (liftPoly R blockOf) π.sum_eq_one
    rw [liftPoly_add, hpi_sum_eq, liftPoly_sum, liftPoly_sum, liftPoly_one] at h1
    have hdiff_ax :
        (∑ j : Fin F₀.length, liftPoly R blockOf (pOf j) * liftPoly R blockOf (clausePoly R F₀[j.val])) -
          (∑ j : Fin F₀.length, liftPoly R blockOf (pOf j * clausePoly R F₀[j.val])) =
        ∑ b : Fin B, (∑ j : Fin F₀.length, Qax j b) *
          (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)) := by
      rw [← Finset.sum_sub_distrib]
      trans ∑ j : Fin F₀.length, ∑ b : Fin B,
          Qax j b * (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b))
      · exact Finset.sum_congr rfl fun j _ => hQax_eq j
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    have hdiff_bool :
        (∑ v : Fin n, liftPoly R blockOf (π.boolPolys v) *
            liftPoly R blockOf (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) -
          (∑ v : Fin n, liftPoly R blockOf (π.boolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v))) =
        ∑ b : Fin B, (∑ v : Fin n, Qbool v b) *
          (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)) := by
      rw [← Finset.sum_sub_distrib]
      trans ∑ v : Fin n, ∑ b : Fin B,
          Qbool v b * (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b))
      · exact Finset.sum_congr rfl fun v _ => hQbool_eq v
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    have hsel_sum :
        ∑ b : Fin B, liftedBool (liftSel b) * (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)) =
        -(∑ b : Fin B, (∑ j : Fin F₀.length, Qax j b) *
            (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b))) -
        (∑ b : Fin B, (∑ v : Fin n, Qbool v b) *
            (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b))) := by
      simp only [hl2, Qsel, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hsel_sum, ← hdiff_ax, ← hdiff_bool]
    have hcancel : ∀ a b c d : MvPolynomial (Fin (2 * n + B)) R,
        a + (b + (-(a - c) - (b - d))) = c + d := fun _ _ _ _ => by ring
    rw [hcancel]; exact h1
  let π' : AlgNSRefutation R ((blockLiftCNF blockOf F₀).map (clausePoly R)) :=
    { axPolys := liftedCoeffs
      axLen := hlifted_len
      boolPolys := liftedBool
      sum_eq_one := hident }
  refine ⟨π', ?_⟩
  let S_ax := ∑ j : Fin F₀.length, polySize (pOf j) * polySize (clausePoly R F₀[j.val])
  let S_bool := ∑ v : Fin n, polySize (π.boolPolys v)
  have hpi_size_eq : π.size = S_ax + 2 * S_bool + 1 := by
    dsimp only [AlgNSRefutation.size, S_ax, S_bool]
    rw [sum_fin_eq_zip_sum π.axPolys (F₀.map (clausePoly R)) π.axLen (fun a b => polySize a * polySize b)]
    have hzip : (π.axPolys.zip (F₀.map (clausePoly R))).map (fun pf => polySize pf.1 * polySize pf.2) =
        (List.finRange F₀.length).map (fun j => polySize (pOf j) * polySize (clausePoly R F₀[j.val])) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2; simp [pOf]
    rw [hzip, ← Fin.sum_univ_def, Finset.mul_sum]
    have hb2 : (∑ v : Fin n, polySize (π.boolPolys v) * 2) =
        ∑ v : Fin n, 2 * polySize (π.boolPolys v) := Finset.sum_congr rfl fun _ _ => by ring
    rw [hb2]
  have hax'_le :
      (∑ j : Fin axLift.length,
        polySize (liftedCoeffs[j.val]'(by rw [hlifted_len]; exact j.isLt)) *
          polySize axLift[j.val]) ≤
      4 ^ W * 3 ^ D * S_ax := by
    rw [sum_fin_eq_zip_sum liftedCoeffs _ hlifted_len (fun a b => polySize a * polySize b)]
    have hpair_sz : ∀ (l : List (Clause n × MvPolynomial (Fin n) R)),
        (∀ cp ∈ l, blockWidth blockOf cp.1 ≤ W ∧ polyBdeg blockOf cp.2 ≤ D) →
        (((l.flatMap fun cp => List.replicate (blockLiftClause blockOf cp.1).length
            (liftPoly R blockOf cp.2)).zip
          ((l.flatMap fun cp => blockLiftClause blockOf cp.1).map (clausePoly R))).map
            fun pf => polySize pf.1 * polySize pf.2).sum ≤
        4 ^ W * 3 ^ D * (l.map fun cp => polySize cp.2 * polySize (clausePoly R cp.1)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons cp rest ih =>
          have hcp := hl cp List.mem_cons_self
          have hrest := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simp only [List.flatMap_cons, List.map_append]
          have hlen_hd : (List.replicate (blockLiftClause blockOf cp.1).length
              (liftPoly R blockOf cp.2)).length =
              ((blockLiftClause blockOf cp.1).map (clausePoly R)).length := by simp
          rw [List.zip_append hlen_hd, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons, Nat.mul_add]
          apply Nat.add_le_add _ hrest
          have hrep_sz : ∀ (p : MvPolynomial (Fin (2 * n + B)) R) (cs : CNF (2 * n + B))
              (M : Nat), (∀ c' ∈ cs, polySize (clausePoly R c') ≤ M) →
              (((List.replicate cs.length p).zip (cs.map (clausePoly R))).map
                fun pf => polySize pf.1 * polySize pf.2).sum ≤ cs.length * (polySize p * M) := by
            intro p cs M hM
            induction cs with
            | nil => simp
            | cons c' rest' ihc =>
                simp only [List.length_cons, List.replicate_succ, List.map_cons, List.zip_cons_cons,
                  List.sum_cons]
                have h1 := Nat.mul_le_mul_left (polySize p) (hM c' List.mem_cons_self)
                have h2 := ihc (fun x hx => hM x (List.mem_cons_of_mem _ hx))
                nlinarith
          have hhd := hrep_sz (liftPoly R blockOf cp.2) (blockLiftClause blockOf cp.1)
            (2 ^ W * polySize (clausePoly R cp.1)) (fun c' hc' => le_trans
              (polySize_clausePoly_blockLiftClause_le R blockOf cp.1 hc')
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcp.1)))
          have hlen_c : (blockLiftClause blockOf cp.1).length ≤ 2 ^ W := by
            rw [blockLiftClause_length]; exact Nat.pow_le_pow_right (by decide) hcp.1
          have hlp : polySize (liftPoly R blockOf cp.2) ≤ 3 ^ D * polySize cp.2 :=
            le_trans (polySize_liftPoly_le R blockOf cp.2)
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcp.2))
          have h4w : 2 ^ W * 2 ^ W = 4 ^ W := by rw [← Nat.mul_pow]
          calc
            _ ≤ (blockLiftClause blockOf cp.1).length *
                  (polySize (liftPoly R blockOf cp.2) * (2 ^ W * polySize (clausePoly R cp.1))) := hhd
            _ ≤ 2 ^ W * ((3 ^ D * polySize cp.2) * (2 ^ W * polySize (clausePoly R cp.1))) :=
                  Nat.mul_le_mul hlen_c (Nat.mul_le_mul_right _ hlp)
            _ = (2 ^ W * 2 ^ W) * 3 ^ D * (polySize cp.2 * polySize (clausePoly R cp.1)) := by ring
            _ = 4 ^ W * 3 ^ D * (polySize cp.2 * polySize (clausePoly R cp.1)) := by rw [h4w]
    dsimp only [liftedCoeffs]
    rw [← hflat_eq]
    refine le_trans (hpair_sz axPair fun cp hcp => ?_) ?_
    · rcases List.mem_map.mp hcp with ⟨j, _, rfl⟩
      exact ⟨hW _ (List.getElem_mem j.isLt), hD_ax j⟩
    · dsimp only [axPair, S_ax]; rw [List.map_map, ← Fin.sum_univ_def]; exact le_refl _
  have hbool'_le :
      (∑ idx : Fin (2 * n + B), polySize (liftedBool idx) * 2) ≤
      (6 * 3 ^ D) * S_bool + (8 * D * 3 ^ (D + W + 1)) * (S_ax + 2 * S_bool) := by
    rw [sum_lift_split]
    have hs0_le : (∑ v : Fin n, polySize (liftedBool (liftX0 v)) * 2) ≤ 4 * 3 ^ D * S_bool := by
      calc
        ∑ v : Fin n, polySize (liftedBool (liftX0 v)) * 2
            ≤ ∑ v : Fin n, (3 ^ D * polySize (π.boolPolys v) * 2) * 2 := by
              apply Finset.sum_le_sum; intro v _
              rw [hl0]
              have h1m : polySize (1 - MvPolynomial.X (liftSel (blockOf v)) :
                  MvPolynomial (Fin (2 * n + B)) R) ≤ 2 := by
                rw [sub_eq_add_neg]
                have ha := polySize_add_le (1 : MvPolynomial (Fin (2 * n + B)) R)
                  (-MvPolynomial.X (liftSel (blockOf v)))
                rw [polySize_neg] at ha
                have h1 : polySize (1 : MvPolynomial (Fin (2 * n + B)) R) ≤ 1 := polySize_C_le 1
                have h2 := polySize_X_le (R := R) (n := 2 * n + B) (liftSel (blockOf v))
                omega
              have hlp := le_trans (polySize_liftPoly_le R blockOf (π.boolPolys v))
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hD_bool v)))
              exact Nat.mul_le_mul_right 2 (le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hlp h1m))
        _ = 4 * 3 ^ D * S_bool := by
              dsimp only [S_bool]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hs1_le : (∑ v : Fin n, polySize (liftedBool (liftX1 v)) * 2) ≤ 2 * 3 ^ D * S_bool := by
      calc
        ∑ v : Fin n, polySize (liftedBool (liftX1 v)) * 2
            ≤ ∑ v : Fin n, (3 ^ D * polySize (π.boolPolys v) * 1) * 2 := by
              apply Finset.sum_le_sum; intro v _
              rw [hl1]
              have hlp := le_trans (polySize_liftPoly_le R blockOf (π.boolPolys v))
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hD_bool v)))
              exact Nat.mul_le_mul_right 2
                (le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hlp (polySize_X_le _)))
        _ = 2 * 3 ^ D * S_bool := by
              dsimp only [S_bool]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hs2_le : (∑ b : Fin B, polySize (liftedBool (liftSel b)) * 2) ≤
        8 * D * 3 ^ (D + W + 1) * (S_ax + 2 * S_bool) := by
      have hQsel_le : ∑ b : Fin B, polySize (Qsel b) ≤
          4 * D * 3 ^ (D + W + 1) * (S_ax + 2 * S_bool) := by
        have hsplit : ∑ b : Fin B, polySize (Qsel b) ≤
            (∑ j : Fin F₀.length, ∑ b : Fin B, polySize (Qax j b)) +
            (∑ v : Fin n, ∑ b : Fin B, polySize (Qbool v b)) := by
          calc
            ∑ b : Fin B, polySize (Qsel b)
                ≤ ∑ b : Fin B, ((∑ j : Fin F₀.length, polySize (Qax j b)) +
                    (∑ v : Fin n, polySize (Qbool v b))) := by
                  apply Finset.sum_le_sum; intro b _
                  dsimp only [Qsel]; rw [sub_eq_add_neg]
                  have ha := polySize_add_le (-(∑ j : Fin F₀.length, Qax j b))
                    (-(∑ v : Fin n, Qbool v b))
                  rw [polySize_neg, polySize_neg] at ha
                  exact le_trans ha (Nat.add_le_add (polySize_sum_le _ _) (polySize_sum_le _ _))
            _ = (∑ b : Fin B, ∑ j : Fin F₀.length, polySize (Qax j b)) +
                (∑ b : Fin B, ∑ v : Fin n, polySize (Qbool v b)) := Finset.sum_add_distrib
            _ = _ := congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
        have hax_part : (∑ j : Fin F₀.length, ∑ b : Fin B, polySize (Qax j b)) ≤
            4 * D * 3 ^ (D + W + 1) * S_ax := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro j _
          have hcb := le_trans (polyBdeg_clausePoly_le_blockWidth (R := R) blockOf F₀[j.val])
            (hW _ (List.getElem_mem j.isLt))
          have hDj : polyBdeg blockOf (pOf j) ≤ D := hD_ax j
          refine le_trans (hQax_sz j) ?_
          have h1 : 4 * polyBdeg blockOf (pOf j) *
              3 ^ (polyBdeg blockOf (pOf j) + polyBdeg blockOf (clausePoly R F₀[j.val])) ≤
              4 * D * 3 ^ (D + W + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hDj) (Nat.pow_le_pow_right (by decide) (by omega))
          simpa only [Nat.mul_assoc] using
            Nat.mul_le_mul_right (polySize (pOf j) * polySize (clausePoly R F₀[j.val])) h1
        have hbool_part : (∑ v : Fin n, ∑ b : Fin B, polySize (Qbool v b)) ≤
            4 * D * 3 ^ (D + W + 1) * (2 * S_bool) := by
          calc
            ∑ v : Fin n, ∑ b : Fin B, polySize (Qbool v b)
                ≤ ∑ v : Fin n, 4 * D * 3 ^ (D + W + 1) * (2 * polySize (π.boolPolys v)) := by
                  apply Finset.sum_le_sum; intro v _
                  have hbv := polyBdeg_boolAx_le R blockOf v
                  have hDv := hD_bool v
                  have hsz_b := polySize_boolAx_le R v
                  refine le_trans (hQbool_sz v) ?_
                  have h1 : 4 * polyBdeg blockOf (π.boolPolys v) *
                      3 ^ (polyBdeg blockOf (π.boolPolys v) +
                        polyBdeg blockOf (MvPolynomial.X v ^ 2 - MvPolynomial.X v :
                          MvPolynomial (Fin n) R)) ≤ 4 * D * 3 ^ (D + W + 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 4 hDv)
                      (Nat.pow_le_pow_right (by decide) (by omega))
                  have h2 : polySize (π.boolPolys v) *
                      polySize (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin n) R) ≤
                      2 * polySize (π.boolPolys v) := by
                    calc _ ≤ polySize (π.boolPolys v) * 2 := Nat.mul_le_mul_left _ hsz_b
                      _ = 2 * polySize (π.boolPolys v) := Nat.mul_comm _ _
                  calc
                    4 * polyBdeg blockOf (π.boolPolys v) *
                        3 ^ (polyBdeg blockOf (π.boolPolys v) +
                          polyBdeg blockOf (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin n) R)) *
                        polySize (π.boolPolys v) *
                        polySize (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin n) R)
                        = (4 * polyBdeg blockOf (π.boolPolys v) *
                            3 ^ (polyBdeg blockOf (π.boolPolys v) +
                              polyBdeg blockOf (MvPolynomial.X v ^ 2 - MvPolynomial.X v :
                                MvPolynomial (Fin n) R))) *
                          (polySize (π.boolPolys v) *
                            polySize (MvPolynomial.X v ^ 2 - MvPolynomial.X v :
                              MvPolynomial (Fin n) R)) := by ring
                    _ ≤ (4 * D * 3 ^ (D + W + 1)) * (2 * polySize (π.boolPolys v)) :=
                          Nat.mul_le_mul h1 h2
            _ = 4 * D * 3 ^ (D + W + 1) * (2 * S_bool) := by
                  dsimp only [S_bool]; rw [← Finset.mul_sum, ← Finset.mul_sum]
        calc
          ∑ b : Fin B, polySize (Qsel b)
              ≤ 4 * D * 3 ^ (D + W + 1) * S_ax + 4 * D * 3 ^ (D + W + 1) * (2 * S_bool) :=
                le_trans hsplit (Nat.add_le_add hax_part hbool_part)
          _ = 4 * D * 3 ^ (D + W + 1) * (S_ax + 2 * S_bool) := by ring
      calc
        ∑ b : Fin B, polySize (liftedBool (liftSel b)) * 2
            = 2 * ∑ b : Fin B, polySize (Qsel b) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [hl2]; ring
        _ ≤ 2 * (4 * D * 3 ^ (D + W + 1) * (S_ax + 2 * S_bool)) := Nat.mul_le_mul_left 2 hQsel_le
        _ = 8 * D * 3 ^ (D + W + 1) * (S_ax + 2 * S_bool) := by ring
    calc
      (∑ v : Fin n, polySize (liftedBool (liftX0 v)) * 2) +
          (∑ v : Fin n, polySize (liftedBool (liftX1 v)) * 2) +
          (∑ b : Fin B, polySize (liftedBool (liftSel b)) * 2)
          ≤ 4 * 3 ^ D * S_bool + 2 * 3 ^ D * S_bool +
              8 * D * 3 ^ (D + W + 1) * (S_ax + 2 * S_bool) :=
            Nat.add_le_add (Nat.add_le_add hs0_le hs1_le) hs2_le
      _ = 6 * 3 ^ D * S_bool + 8 * D * 3 ^ (D + W + 1) * (S_ax + 2 * S_bool) := by ring
  rw [hpi_size_eq]
  dsimp only [π', AlgNSRefutation.size]
  have h3pow : 3 ^ D ≤ 3 ^ (D + W + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4pow : 1 ≤ 4 ^ W := Nat.one_le_pow W 4 (by decide)
  have h3pos : 1 ≤ 3 ^ (D + W + 1) := Nat.one_le_pow _ 3 (by decide)
  have hax_bound : 4 ^ W * 3 ^ D * S_ax ≤ 4 ^ W * 3 ^ (D + W + 1) * S_ax :=
    Nat.mul_le_mul_right S_ax (Nat.mul_le_mul_left (4 ^ W) h3pow)
  have hbool_bound : 6 * 3 ^ D * S_bool ≤ 3 * 3 ^ (D + W + 1) * (2 * S_bool) := by
    have h2 := Nat.mul_le_mul_right S_bool (Nat.mul_le_mul_left 6 h3pow)
    calc 6 * 3 ^ D * S_bool ≤ 6 * 3 ^ (D + W + 1) * S_bool := h2
      _ = 3 * 3 ^ (D + W + 1) * (2 * S_bool) := by ring
  have h16 : (4 + 8 * D) * 4 ^ W * 3 ^ (D + W + 1) ≤ 16 * (D + 1) * 4 ^ W * 3 ^ (D + W + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hA : 4 ^ W * 3 ^ (D + W + 1) ≤ (4 * 4 ^ W) * 3 ^ (D + W + 1) := by nlinarith
  have hB : 3 * 3 ^ (D + W + 1) ≤ (4 * 4 ^ W) * 3 ^ (D + W + 1) := by nlinarith
  have hC : 8 * D * 3 ^ (D + W + 1) ≤ (8 * D * 4 ^ W) * 3 ^ (D + W + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h4pow)
  nlinarith

end NSBlockLiftUpperBound

/-! ## Section 3: Random-Restriction Block-Degree-to-Size Lower Bounds (`PCR` and `NS`) -/

section RandomRestrictionLowerBound

/-- Finite restriction space `(s, a) : (Fin B → Bool) × (Fin n → Bool)` for `blockLiftCNF`:
`s b` picks the live copy (`0` or `1`) of every variable in block `b`, and `a v` fixes the killed
copy of variable `v`. -/
abbrev LiftRestriction (B n : Nat) : Type := (Fin B → Bool) × (Fin n → Bool)

/-- Elementary `2^(L/3) ≤ S` extraction from `4^L ≤ S * 3^L`. -/
theorem two_pow_div3_le_of_four_le_mul_three {S L : Nat} (h : 4 ^ L ≤ S * 3 ^ L) :
    2 ^ (L / 3) ≤ S := by
  let q := L / 3
  have h3q : 3 * q ≤ L := Nat.mul_div_le L 3
  have hpow : 2 ^ q * 3 ^ L ≤ 4 ^ L := by
    have hstep : 2 ^ q * 3 ^ (3 * q) ≤ 4 ^ (3 * q) := by
      have h54 : (2 * 27 : Nat) ≤ 64 := by decide
      calc
        2 ^ q * 3 ^ (3 * q) = 2 ^ q * (3 ^ 3) ^ q := by rw [Nat.pow_mul]
        _ = (2 * 27) ^ q := by rw [← Nat.mul_pow]; rfl
        _ ≤ 64 ^ q := Nat.pow_le_pow_left h54 q
        _ = (4 ^ 3) ^ q := rfl
        _ = 4 ^ (3 * q) := by rw [← Nat.pow_mul]
    have hrem : 3 ^ (L - 3 * q) ≤ 4 ^ (L - 3 * q) := Nat.pow_le_pow_left (by decide) _
    have h3 : 3 ^ (3 * q) * 3 ^ (L - 3 * q) = 3 ^ L := by rw [← Nat.pow_add, Nat.add_sub_of_le h3q]
    have h4 : 4 ^ (3 * q) * 4 ^ (L - 3 * q) = 4 ^ L := by rw [← Nat.pow_add, Nat.add_sub_of_le h3q]
    calc
      2 ^ q * 3 ^ L = (2 ^ q * 3 ^ (3 * q)) * 3 ^ (L - 3 * q) := by rw [← h3]; ring
      _ ≤ 4 ^ (3 * q) * 4 ^ (L - 3 * q) := Nat.mul_le_mul hstep hrem
      _ = 4 ^ L := h4
  have h3pos : 0 < 3 ^ L := Nat.pow_pos (by decide)
  by_contra hlt
  have hcontra : S * 3 ^ L < 4 ^ L :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_le hlt) h3pos) hpow
  omega

private theorem fin_split_lift {n B : Nat} (u : Fin (2 * n + B)) :
    (∃ v : Fin n, u = liftX0 v) ∨ (∃ v : Fin n, u = liftX1 v) ∨ (∃ b : Fin B, u = liftSel b) := by
  by_cases h0 : u.val < n
  · exact Or.inl ⟨⟨u.val, h0⟩, Fin.ext rfl⟩
  · by_cases h1 : u.val < 2 * n
    · exact Or.inr (Or.inl ⟨⟨u.val - n, by omega⟩, Fin.ext (by dsimp [liftX1]; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨u.val - 2 * n, by omega⟩, Fin.ext (by dsimp [liftSel]; omega)⟩)

private theorem mapDomain_apply_of_inj {α β : Type} (f : α → β) (hf : Function.Injective f)
    (μ : α →₀ Nat) (x : α) :
    (μ.mapDomain f) (f x) = μ x := by
  rw [Finsupp.mapDomain_apply]
  dsimp only [Finsupp.sum]
  by_cases hx : x ∈ μ.support
  · rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hne
      have hfa : f a ≠ f x := fun h => hne (hf h)
      simp [hfa]
    · intro hnot; exact absurd hx hnot
  · rw [Finsupp.notMem_support_iff.mp hx, Finset.sum_eq_zero]
    intro a ha
    have hne : a ≠ x := fun h => hx (h ▸ ha)
    have hfa : f a ≠ f x := fun h => hne (hf h)
    simp [hfa]

private theorem support_mapDomain_inj {α β : Type} [DecidableEq β]
    (f : α → β) (hf : Function.Injective f)
    (μ : α →₀ Nat) :
    (μ.mapDomain f).support = μ.support.image f := by
  ext y
  simp only [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro hy
    by_cases hr : ∃ x, f x = y
    · rcases hr with ⟨x, rfl⟩
      rw [mapDomain_apply_of_inj f hf μ x] at hy
      exact ⟨x, hy, rfl⟩
    · exfalso
      have h0 : μ.mapDomain f y = 0 := Finsupp.mapDomain_of_notMem_range μ y (by simpa using hr)
      exact hy h0
  · rintro ⟨x, hx, rfl⟩
    rwa [mapDomain_apply_of_inj f hf μ x]

private theorem monomial_one_eq_prod_X_pow {R : Type} [CommRing R] {m : Nat}
    (μ : Fin m →₀ Nat) :
    MvPolynomial.monomial μ (1 : R) = ∏ idx ∈ μ.support, MvPolynomial.X idx ^ μ idx := by
  induction μ using Finsupp.induction with
  | zero => simp
  | @single_add a b f ha hb ih =>
      have hsupp : (Finsupp.single a b + f).support = insert a f.support := by
        ext x
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
          Finset.mem_insert]
        by_cases hxa : x = a
        · subst hxa; simp; omega
        · simp [hxa, Ne.symm hxa]
      have hfa : f a = 0 := Finsupp.notMem_support_iff.mp ha
      rw [hsupp, Finset.prod_insert ha]
      have hmul : MvPolynomial.monomial (Finsupp.single a b + f) (1 : R) =
          MvPolynomial.monomial (Finsupp.single a b) 1 * MvPolynomial.monomial f 1 := by
        rw [MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmul, ← MvPolynomial.X_pow_eq_monomial, ih]
      congr 1
      · simp [hfa]
      · refine Finset.prod_congr rfl fun idx hidx => ?_
        have hne : idx ≠ a := fun h => ha (h ▸ hidx)
        simp [hne.symm]

/-- Restriction variable map on `PCR` twin variables `Fin (2 * (2 * n + B))` into `Fin (2 * n)`. -/
noncomputable def pcrLiftRestrictVar (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n)
    (idx : Fin (2 * (2 * n + B))) : MvPolynomial (Fin (2 * n)) R :=
  let u := pcrUnvar idx
  let pol := pcrPol idx
  if h0 : u.val < n then
    let v : Fin n := ⟨u.val, h0⟩
    if ρ.1 (blockOf v) = false then MvPolynomial.X (pcrVar v pol)
    else MvPolynomial.C (if (if pol then ρ.2 v else !(ρ.2 v)) then 1 else 0)
  else if h1 : u.val < 2 * n then
    let v : Fin n := ⟨u.val - n, by omega⟩
    if ρ.1 (blockOf v) = true then MvPolynomial.X (pcrVar v pol)
    else MvPolynomial.C (if (if pol then ρ.2 v else !(ρ.2 v)) then 1 else 0)
  else
    let b : Fin B := ⟨u.val - 2 * n, by omega⟩
    MvPolynomial.C (if (if pol then ρ.1 b else !(ρ.1 b)) then 1 else 0)

/-- Ring homomorphism applying `pcrLiftRestrictVar` to polynomials in `PCR` over `blockLiftCNF`. -/
noncomputable def pcrLiftRestrictHom (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) :
    MvPolynomial (Fin (2 * (2 * n + B))) R →+* MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (pcrLiftRestrictVar R blockOf ρ)

@[simp] private theorem pcrLiftRestrictHom_X (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (idx : Fin (2 * (2 * n + B))) :
    pcrLiftRestrictHom R blockOf ρ (MvPolynomial.X idx) = pcrLiftRestrictVar R blockOf ρ idx :=
  MvPolynomial.eval₂Hom_X' _ _ idx

@[simp] private theorem pcrLiftRestrictHom_C (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (a : R) :
    pcrLiftRestrictHom R blockOf ρ (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem pcrLiftRestrictHom_smul (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (a : R)
    (p : MvPolynomial (Fin (2 * (2 * n + B))) R) :
    pcrLiftRestrictHom R blockOf ρ (a • p) = a • pcrLiftRestrictHom R blockOf ρ p := by
  rw [← MvPolynomial.C_mul', map_mul, pcrLiftRestrictHom_C, MvPolynomial.C_mul']

private theorem pcrLiftRestrictVar_liftX0 (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (v : Fin n) (pol : Bool) :
    pcrLiftRestrictVar R blockOf ρ (pcrVar (liftX0 v) pol) =
      if ρ.1 (blockOf v) = false then MvPolynomial.X (pcrVar v pol)
      else MvPolynomial.C (if (if pol then ρ.2 v else !(ρ.2 v)) then 1 else 0) := by
  simp [pcrLiftRestrictVar, liftX0, v.isLt]

private theorem pcrLiftRestrictVar_liftX1 (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (v : Fin n) (pol : Bool) :
    pcrLiftRestrictVar R blockOf ρ (pcrVar (liftX1 v) pol) =
      if ρ.1 (blockOf v) = true then MvPolynomial.X (pcrVar v pol)
      else MvPolynomial.C (if (if pol then ρ.2 v else !(ρ.2 v)) then 1 else 0) := by
  have h0 : ¬ (n + v.val < n) := by omega
  have h1 : n + v.val < 2 * n := by omega
  simp [pcrLiftRestrictVar, liftX1, h0, h1]

private theorem pcrLiftRestrictVar_liftSel (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (b : Fin B) (pol : Bool) :
    pcrLiftRestrictVar R blockOf ρ (pcrVar (liftSel b) pol) =
      MvPolynomial.C (if (if pol then ρ.1 b else !(ρ.1 b)) then 1 else 0) := by
  have h0 : ¬ (2 * n + b.val < n) := by omega
  have h1 : ¬ (2 * n + b.val < 2 * n) := by omega
  simp [pcrLiftRestrictVar, liftSel, h0, h1]

private theorem pcrLiftRestrictVar_cases (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (idx : Fin (2 * (2 * n + B))) :
    (∃ v : Fin n, liftedBlockOf blockOf (pcrUnvar idx) = blockOf v ∧
      pcrLiftRestrictVar R blockOf ρ idx = MvPolynomial.X (pcrVar v (pcrPol idx))) ∨
    (∃ b : Bool, pcrLiftRestrictVar R blockOf ρ idx = MvPolynomial.C (if b then 1 else 0)) := by
  rw [← pcrVar_pcrUnvar_pcrPol idx]
  rcases fin_split_lift (pcrUnvar idx) with ⟨v, h⟩ | ⟨v, h⟩ | ⟨b, h⟩
  · rw [h, pcrLiftRestrictVar_liftX0, pcrPol_pcrVar, pcrUnvar_pcrVar, liftedBlockOf_liftX0]
    cases hs : ρ.1 (blockOf v)
    · exact Or.inl ⟨v, rfl, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · rw [h, pcrLiftRestrictVar_liftX1, pcrPol_pcrVar, pcrUnvar_pcrVar, liftedBlockOf_liftX1]
    cases hs : ρ.1 (blockOf v)
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨v, rfl, rfl⟩
  · rw [h, pcrLiftRestrictVar_liftSel]
    exact Or.inr ⟨_, rfl⟩

private theorem pcrLiftRestrictHom_twinBoolAx (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (u : Fin (2 * n + B)) :
    pcrLiftRestrictHom R blockOf ρ (twinBoolAx R u) = 0 ∨
      ∃ v : Fin n, pcrLiftRestrictHom R blockOf ρ (twinBoolAx R u) = twinBoolAx R v := by
  dsimp only [twinBoolAx]
  simp only [map_sub, map_add, map_one, pcrLiftRestrictHom_X]
  rcases fin_split_lift u with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨b, rfl⟩
  · rw [pcrLiftRestrictVar_liftX0, pcrLiftRestrictVar_liftX0]
    cases ρ.1 (blockOf v)
    · right; exact ⟨v, rfl⟩
    · left; cases ρ.2 v <;> simp
  · rw [pcrLiftRestrictVar_liftX1, pcrLiftRestrictVar_liftX1]
    cases ρ.1 (blockOf v)
    · left; cases ρ.2 v <;> simp
    · right; exact ⟨v, rfl⟩
  · rw [pcrLiftRestrictVar_liftSel, pcrLiftRestrictVar_liftSel]
    left; cases ρ.1 b <;> simp

private theorem pcrLiftRestrictHom_blockLiftClauseGo (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n)
    (bs : List (Fin B)) (c : Clause n) (selAcc : List (Lit (2 * n + B))) (σ : Fin B → Bool)
    (hcover : ∀ l ∈ c, blockOf l.var ∈ bs ∨ σ (blockOf l.var) = ρ.1 (blockOf l.var))
    (hsel : ∀ l ∈ selAcc, ∃ b : Fin B, ∃ sbit : Bool, l = ⟨liftSel b, !sbit⟩) :
    ∀ c' ∈ blockLiftClauseGo blockOf bs c selAcc σ,
      pcrLiftRestrictHom R blockOf ρ (pcrClausePoly R c') = 0 ∨
      pcrLiftRestrictHom R blockOf ρ (pcrClausePoly R c') = pcrClausePoly R c := by
  have hkill : ∀ (b : Fin B) (litSign : Bool),
      pcrLiftRestrictHom R blockOf ρ (MvPolynomial.X (pcrVar (liftSel b) (!litSign))) = 0 →
      ∀ bs' sel' σ', ⟨liftSel b, litSign⟩ ∈ sel' →
        ∀ cl ∈ blockLiftClauseGo blockOf bs' c sel' σ',
          pcrLiftRestrictHom R blockOf ρ (pcrClausePoly R cl) = 0 := by
    intro b litSign hfac0 bs'
    induction bs' with
    | nil =>
        intro sel' σ' hmem cl hcl
        simp only [blockLiftClauseGo, List.mem_singleton] at hcl
        subst hcl
        have hmem' : (⟨liftSel b, litSign⟩ : Lit (2 * n + B)) ∈
            sel'.reverse ++ c.map fun l =>
              (⟨if σ' (blockOf l.var) then liftX1 l.var else liftX0 l.var, l.sign⟩ :
                Lit (2 * n + B)) :=
          List.mem_append_left _ (List.mem_reverse.mpr hmem)
        dsimp only [pcrClausePoly]; rw [map_list_prod]
        exact List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr
          ⟨⟨liftSel b, litSign⟩, hmem', rfl⟩, hfac0⟩)
    | cons _ _ ihr =>
        intro sel' σ' hmem cl hcl
        rcases List.mem_append.mp hcl with ha | hb
        · exact ihr _ _ (List.mem_cons_of_mem _ hmem) cl ha
        · exact ihr _ _ (List.mem_cons_of_mem _ hmem) cl hb
  induction bs generalizing selAcc σ with
  | nil =>
      intro c' hc'
      simp only [blockLiftClauseGo, List.mem_singleton] at hc'
      subst hc'
      have happ : pcrClausePoly R (selAcc.reverse ++ c.map fun l =>
          (⟨if σ (blockOf l.var) then liftX1 l.var else liftX0 l.var, l.sign⟩ : Lit (2 * n + B))) =
        pcrClausePoly R selAcc.reverse * pcrClausePoly R (c.map fun l =>
          (⟨if σ (blockOf l.var) then liftX1 l.var else liftX0 l.var, l.sign⟩ : Lit (2 * n + B))) := by
        simp [pcrClausePoly, List.map_append, List.prod_append]
      rw [happ, map_mul]
      have hsel_01 : pcrLiftRestrictHom R blockOf ρ (pcrClausePoly R selAcc.reverse) = 0 ∨
          pcrLiftRestrictHom R blockOf ρ (pcrClausePoly R selAcc.reverse) = 1 := by
        have hmem : ∀ l ∈ selAcc.reverse, ∃ b : Fin B, ∃ sbit : Bool, l = ⟨liftSel b, !sbit⟩ :=
          fun l hl => hsel l (List.mem_reverse.mp hl)
        clear hsel happ hcover σ hkill
        generalize hr : selAcc.reverse = rev at hmem ⊢
        clear hr selAcc
        induction rev with
        | nil => right; simp [pcrClausePoly]
        | cons l ls ihs =>
            simp only [pcrClausePoly, List.map_cons, List.prod_cons, map_mul]
            rcases hmem l List.mem_cons_self with ⟨b, sbit, rfl⟩
            have hl_val : pcrLiftRestrictHom R blockOf ρ
                (MvPolynomial.X (pcrVar (liftSel b) (!(!sbit)))) = 0 ∨
                pcrLiftRestrictHom R blockOf ρ
                (MvPolynomial.X (pcrVar (liftSel b) (!(!sbit)))) = 1 := by
              rw [pcrLiftRestrictHom_X, pcrLiftRestrictVar_liftSel]
              cases sbit <;> cases ρ.1 b <;> simp
            rcases hl_val with h0 | h1
            · left; rw [h0, zero_mul]
            · rcases ihs (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) with hr0 | hr1
              · dsimp only [pcrClausePoly] at hr0; left; rw [h1, hr0, mul_zero]
              · dsimp only [pcrClausePoly] at hr1; right; rw [h1, hr1, mul_one]
      rcases hsel_01 with h0 | h1
      · left; rw [h0, zero_mul]
      · right; rw [h1, one_mul]
        clear h1 happ hsel hkill
        induction c with
        | nil => simp [pcrClausePoly]
        | cons l ls ihc =>
            simp only [pcrClausePoly, List.map_cons, List.prod_cons, map_mul]
            have hσ : σ (blockOf l.var) = ρ.1 (blockOf l.var) := by
              rcases hcover l List.mem_cons_self with hm | heq
              · cases hm
              · exact heq
            have hl_eq : pcrLiftRestrictHom R blockOf ρ
                (MvPolynomial.X (pcrVar (if σ (blockOf l.var) then liftX1 l.var else liftX0 l.var)
                  (!l.sign))) = MvPolynomial.X (pcrVar l.var (!l.sign)) := by
              rw [pcrLiftRestrictHom_X, hσ]
              cases hb : ρ.1 (blockOf l.var)
              · simp [pcrLiftRestrictVar_liftX0, hb]
              · simp [pcrLiftRestrictVar_liftX1, hb]
            have hrec := ihc (fun x hx => hcover x (List.mem_cons_of_mem _ hx))
            dsimp only [pcrClausePoly] at hrec
            rw [hl_eq, hrec]
  | cons b rest ih =>
      intro c' hc'
      rcases List.mem_append.mp hc' with h0 | h1
      · by_cases hsb : ρ.1 b = false
        · exact ih (⟨liftSel b, true⟩ :: selAcc) (fun b' => if b' = b then false else σ b')
            (fun l hl => by
              by_cases heq : blockOf l.var = b
              · right; simp [heq, hsb]
              · rcases hcover l hl with hm | hσ
                · rcases List.mem_cons.mp hm with rfl | hr
                  · exact absurd rfl heq
                  · exact Or.inl hr
                · right; simp [heq, hσ])
            (fun l hl => by
              rcases List.mem_cons.mp hl with rfl | hr
              · exact ⟨b, false, rfl⟩
              · exact hsel l hr) c' h0
        · left
          have hst : ρ.1 b = true := Bool.eq_true_of_not_eq_false hsb
          exact hkill b true (by
            rw [pcrLiftRestrictHom_X, pcrLiftRestrictVar_liftSel]; simp [hst])
            rest _ _ List.mem_cons_self c' h0
      · by_cases hsb : ρ.1 b = true
        · exact ih (⟨liftSel b, false⟩ :: selAcc) (fun b' => if b' = b then true else σ b')
            (fun l hl => by
              by_cases heq : blockOf l.var = b
              · right; simp [heq, hsb]
              · rcases hcover l hl with hm | hσ
                · rcases List.mem_cons.mp hm with rfl | hr
                  · exact absurd rfl heq
                  · exact Or.inl hr
                · right; simp [heq, hσ])
            (fun l hl => by
              rcases List.mem_cons.mp hl with rfl | hr
              · exact ⟨b, true, rfl⟩
              · exact hsel l hr) c' h1
        · left
          have hsf : ρ.1 b = false := Bool.eq_false_iff.mpr hsb
          exact hkill b false (by
            rw [pcrLiftRestrictHom_X, pcrLiftRestrictVar_liftSel]; simp [hsf])
            rest _ _ List.mem_cons_self c' h1

private theorem pcrLiftRestrictHom_pcrAxiom (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (F₀ : CNF n) (ρ : LiftRestriction B n) (j : Nat) :
    pcrLiftRestrictHom R blockOf ρ ((pcrAxioms R (blockLiftCNF blockOf F₀)).getD j 0) = 0 ∨
    ∃ j' : Nat, j' < (pcrAxioms R F₀).length ∧
      pcrLiftRestrictHom R blockOf ρ ((pcrAxioms R (blockLiftCNF blockOf F₀)).getD j 0) =
        (pcrAxioms R F₀).getD j' 0 := by
  let pcrAxG := pcrAxioms R (blockLiftCNF blockOf F₀)
  by_cases hj : j < pcrAxG.length
  · have hget : pcrAxG.getD j 0 = pcrAxG[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    change pcrLiftRestrictHom R blockOf ρ (pcrAxG.getD j 0) = 0 ∨
      ∃ j' < (pcrAxioms R F₀).length,
        pcrLiftRestrictHom R blockOf ρ (pcrAxG.getD j 0) = (pcrAxioms R F₀).getD j' 0
    rw [hget]
    have hmem : pcrAxG[j]'hj ∈ (blockLiftCNF blockOf F₀).map (pcrClausePoly R) ++
        (List.finRange (2 * n + B)).map (twinBoolAx R) := List.getElem_mem hj
    rcases List.mem_append.mp hmem with hcl | htw
    · rcases List.mem_map.mp hcl with ⟨c', hc', hce⟩
      rw [← hce]
      rcases List.mem_flatMap.mp hc' with ⟨c, hc, hc'_bl⟩
      rcases pcrLiftRestrictHom_blockLiftClauseGo R blockOf ρ (clauseBlocks blockOf c) c []
          (fun _ => false)
          (fun l hl => Or.inl ((mem_clauseBlocks_iff blockOf c _).mpr ⟨l, hl, rfl⟩))
          (fun l hl => by cases hl) c' hc'_bl with h0 | heq
      · exact Or.inl h0
      · right
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        refine ⟨k, by dsimp only [pcrAxioms]; rw [List.length_append, List.length_map]; omega, ?_⟩
        rw [heq]; dsimp only [pcrAxioms]
        have hk' : k < (F₀.map (pcrClausePoly R)).length := by simp [hk]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk',
          List.getElem?_eq_getElem hk', Option.getD_some, List.getElem_map]
    · rcases List.mem_map.mp htw with ⟨u, _, hue⟩
      rw [← hue]
      rcases pcrLiftRestrictHom_twinBoolAx R blockOf ρ u with h0 | ⟨v, hv⟩
      · exact Or.inl h0
      · right
        refine ⟨F₀.length + v.val, by
          dsimp only [pcrAxioms]
          rw [List.length_append, List.length_map, List.length_map, List.length_finRange]; omega, ?_⟩
        rw [hv]; dsimp only [pcrAxioms]
        have hge : (F₀.map (pcrClausePoly R)).length ≤ F₀.length + v.val := by simp
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.length_map,
          Nat.add_sub_cancel_left]
        have hv' : v.val < ((List.finRange n).map (twinBoolAx R)).length := by simp
        rw [List.getElem?_eq_getElem hv', Option.getD_some, List.getElem_map, List.getElem_finRange]
        rfl
  · left
    change pcrLiftRestrictHom R blockOf ρ (pcrAxG.getD j 0) = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
      Option.getD_none, map_zero]

/-- Applying a restriction `ρ : LiftRestriction B n` to a `PCRProof` of `blockLiftCNF blockOf F₀`
yields a `PCRProof` of `F₀` whose lines are `pcrLiftRestrictHom ρ` images of the original lines. -/
theorem restrictPCRProof_exists {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (F₀ : CNF n) (ρ : LiftRestriction B n)
    (π : PCRProof R (blockLiftCNF blockOf F₀)) :
    ∃ π' : PCRProof R F₀,
      ∀ q ∈ pcLines (pcrAxioms R F₀) π'.steps,
        ∃ p ∈ pcLines (pcrAxioms R (blockLiftCNF blockOf F₀)) π.steps,
          q = pcrLiftRestrictHom R blockOf ρ p := by
  let axG := pcrAxioms R (blockLiftCNF blockOf F₀)
  let axF := pcrAxioms R F₀
  let φ := pcrLiftRestrictHom R blockOf ρ
  have hstep : ∀ (steps : List (PCStep R (2 * (2 * n + B))))
      (accG : List (MvPolynomial (Fin (2 * (2 * n + B))) R))
      (accF : List (MvPolynomial (Fin (2 * n)) R)),
      accF = accG.map φ →
      ∃ stepsF : List (PCStep R (2 * n)),
        pcLinesAux axF accF stepsF = (pcLinesAux axG accG steps).map φ := by
    intro steps
    induction steps with
    | nil => intro accG accF heq; exact ⟨[], by simpa [pcLinesAux] using heq⟩
    | @cons s rest ih =>
        intro accG accF heq
        let pNew := pcEvalStep axG accG s
        have hget : ∀ idx, accF.getD idx 0 = φ (accG.getD idx 0) := fun idx => by
          rw [heq]
          by_cases hi : idx < accG.length
          · have hi' : idx < (accG.map φ).length := by simp [hi]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
              List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              Option.getD_some]
          · have hi' : (accG.map φ).length ≤ idx := by simp; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi', Option.getD_none,
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
              Option.getD_none, map_zero]
        have h1 : ∃ sF : PCStep R (2 * n), pcEvalStep axF accF sF = φ pNew := by
          cases s with
          | axiomStep j =>
              rcases pcrLiftRestrictHom_pcrAxiom R blockOf F₀ ρ j with h0 | ⟨j', _, hj'⟩
              · refine ⟨.lincomb 0 0 0 0, ?_⟩
                dsimp only [pNew, pcEvalStep, φ, axG]
                rw [h0]; simp
              · refine ⟨.axiomStep j', ?_⟩
                dsimp only [pNew, pcEvalStep, φ, axG, axF]
                rw [hj']
          | boolStep idx =>
              rcases pcrLiftRestrictVar_cases R blockOf ρ idx with ⟨v, _, hv⟩ | ⟨b, hb⟩
              · refine ⟨.boolStep (pcrVar v (pcrPol idx)), ?_⟩
                simp [pNew, pcEvalStep, φ, hv]
              · refine ⟨.lincomb 0 0 0 0, ?_⟩
                simp only [pNew, pcEvalStep, zero_smul, add_zero, φ, map_sub, map_pow,
                  pcrLiftRestrictHom_X, hb]
                cases b <;> simp
          | lincomb a i₁ b i₂ =>
              refine ⟨.lincomb a i₁ b i₂, ?_⟩
              dsimp only [pNew, pcEvalStep, φ]
              rw [map_add, pcrLiftRestrictHom_smul, pcrLiftRestrictHom_smul, ← hget i₁, ← hget i₂]
          | mulVar i idx =>
              rcases pcrLiftRestrictVar_cases R blockOf ρ idx with ⟨v, _, hv⟩ | ⟨b, hb⟩
              · refine ⟨.mulVar i (pcrVar v (pcrPol idx)), ?_⟩
                dsimp only [pNew, pcEvalStep, φ]
                rw [map_mul, pcrLiftRestrictHom_X, hv, ← hget i]
              · refine ⟨.lincomb (if b then 1 else 0) i 0 0, ?_⟩
                dsimp only [pNew, pcEvalStep, φ]
                rw [map_mul, pcrLiftRestrictHom_X, hb, ← hget i, zero_smul, add_zero,
                  MvPolynomial.C_mul']
        obtain ⟨sF, hsF⟩ := h1
        obtain ⟨restF, hrestF⟩ := ih (accG ++ [pNew]) (accF ++ [pcEvalStep axF accF sF])
          (by rw [List.map_append, List.map_singleton, ← heq, hsF])
        exact ⟨sF :: restF, hrestF⟩
  obtain ⟨stepsF, hlines⟩ := hstep π.steps [] [] rfl
  have hlast : (pcLines axF stepsF).getLast? = some 1 := by
    have hlast1 : (pcLinesAux axG [] π.steps).getLast? = some 1 := π.last_one
    dsimp only [pcLines]; rw [hlines, List.getLast?_map, hlast1]; simp [φ]
  refine ⟨⟨stepsF, hlast⟩, fun q hq => ?_⟩
  dsimp only [pcLines] at hq; rw [hlines] at hq
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

private theorem polyBdeg_pcrLiftRestrictHom_monomial_le {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n)
    (μ : Fin (2 * (2 * n + B)) →₀ Nat) :
    polyBdeg (blockOf ∘ pcrUnvar)
      (pcrLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R))) ≤
      monoBdeg (liftedBlockOf blockOf ∘ pcrUnvar) μ := by
  rw [monomial_one_eq_prod_X_pow μ, map_prod]
  simp only [map_pow]
  have hsub :
      ∀ (S : Finset (Fin (2 * (2 * n + B)))),
        ∀ ν ∈ (∏ idx ∈ S, (pcrLiftRestrictHom R blockOf ρ (MvPolynomial.X idx)) ^ μ idx).support,
          ν.support.image (blockOf ∘ pcrUnvar) ⊆ S.image (liftedBlockOf blockOf ∘ pcrUnvar) := by
    intro S
    induction S using Finset.induction with
    | empty =>
        intro ν hν; simp only [Finset.prod_empty] at hν
        rw [mem_support_one_eq_zero hν]; simp
    | @insert idx T hidx ih =>
        intro ν hν
        rw [Finset.prod_insert hidx] at hν
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν) with ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩
        have h1 : ν₁.support.image (blockOf ∘ pcrUnvar) ⊆
            {liftedBlockOf blockOf (pcrUnvar idx)} := by
          have hpow : ∀ k : Nat,
              ∀ τ ∈ ((pcrLiftRestrictHom R blockOf ρ (MvPolynomial.X idx)) ^ k).support,
                τ.support.image (blockOf ∘ pcrUnvar) ⊆
                  {liftedBlockOf blockOf (pcrUnvar idx)} := by
            intro k
            induction k with
            | zero => intro τ hτ; simp only [pow_zero] at hτ; rw [mem_support_one_eq_zero hτ]; simp
            | succ k ihk =>
                intro τ hτ; rw [pow_succ] at hτ
                rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hτ) with
                  ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩
                have hbase : τ₂.support.image (blockOf ∘ pcrUnvar) ⊆
                    {liftedBlockOf blockOf (pcrUnvar idx)} := by
                  rcases pcrLiftRestrictVar_cases R blockOf ρ idx with ⟨v, hblk, hv⟩ | ⟨b, hb⟩
                  · rw [pcrLiftRestrictHom_X, hv] at hτ₂
                    rw [mem_support_X_eq_single hτ₂]
                    intro b' hb'; rcases Finset.mem_image.mp hb' with ⟨w, hw, rfl⟩
                    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hw)]
                    simp [hblk]
                  · rw [pcrLiftRestrictHom_X, hb] at hτ₂
                    rw [mem_support_C_eq_zero hτ₂]; simp
                refine le_trans (Finset.image_subset_image Finsupp.support_add) ?_
                rw [Finset.image_union]
                exact Finset.union_subset (ihk τ₁ hτ₁) hbase
          exact hpow (μ idx) ν₁ hν₁
        refine le_trans (Finset.image_subset_image Finsupp.support_add) ?_
        rw [Finset.image_union, Finset.image_insert]
        exact Finset.union_subset
          (Finset.Subset.trans h1 (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
          (Finset.Subset.trans (ih ν₂ hν₂) (Finset.subset_insert _ _))
  dsimp only [polyBdeg, monoBdeg]
  exact Finset.sup_le fun ν hν => Finset.card_le_card (hsub μ.support ν hν)

/-- Predicate stating that a single twin variable `idx` survives (is not mapped to `0`) under `ρ`. -/
def pcrVarSurvives {n B : Nat} (blockOf : Fin n → Fin B)
    (idx : Fin (2 * (2 * n + B))) (ρ : LiftRestriction B n) : Bool :=
  let u := pcrUnvar idx
  let pol := pcrPol idx
  if h0 : u.val < n then
    let v : Fin n := ⟨u.val, h0⟩
    !(ρ.1 (blockOf v)) || (if pol then ρ.2 v else !(ρ.2 v))
  else if h1 : u.val < 2 * n then
    let v : Fin n := ⟨u.val - n, by omega⟩
    (ρ.1 (blockOf v)) || (if pol then ρ.2 v else !(ρ.2 v))
  else
    let b : Fin B := ⟨u.val - 2 * n, by omega⟩
    if pol then ρ.1 b else !(ρ.1 b)

@[simp] private theorem pcrVarSurvives_liftX0 {n B : Nat} (blockOf : Fin n → Fin B)
    (v : Fin n) (pol : Bool) (ρ : LiftRestriction B n) :
    pcrVarSurvives blockOf (pcrVar (liftX0 v) pol) ρ =
      (!(ρ.1 (blockOf v)) || (if pol then ρ.2 v else !(ρ.2 v))) := by
  simp [pcrVarSurvives, liftX0, v.isLt]

@[simp] private theorem pcrVarSurvives_liftX1 {n B : Nat} (blockOf : Fin n → Fin B)
    (v : Fin n) (pol : Bool) (ρ : LiftRestriction B n) :
    pcrVarSurvives blockOf (pcrVar (liftX1 v) pol) ρ =
      ((ρ.1 (blockOf v)) || (if pol then ρ.2 v else !(ρ.2 v))) := by
  have h0 : ¬ (n + v.val < n) := by omega
  have h1 : n + v.val < 2 * n := by omega
  simp [pcrVarSurvives, liftX1, h0, h1]

@[simp] private theorem pcrVarSurvives_liftSel {n B : Nat} (blockOf : Fin n → Fin B)
    (b : Fin B) (pol : Bool) (ρ : LiftRestriction B n) :
    pcrVarSurvives blockOf (pcrVar (liftSel b) pol) ρ =
      (if pol then ρ.1 b else !(ρ.1 b)) := by
  have h0 : ¬ (2 * n + b.val < n) := by omega
  have h1 : ¬ (2 * n + b.val < 2 * n) := by omega
  simp [pcrVarSurvives, liftSel, h0, h1]

private theorem pcrLiftRestrictHom_X_eq_zero_of_not_survives {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) {idx : Fin (2 * (2 * n + B))} {ρ : LiftRestriction B n}
    (hf : pcrVarSurvives blockOf idx ρ = false) :
    pcrLiftRestrictHom R blockOf ρ (MvPolynomial.X idx) = 0 := by
  rw [← pcrVar_pcrUnvar_pcrPol idx] at hf ⊢
  rw [pcrLiftRestrictHom_X]
  rcases fin_split_lift (pcrUnvar idx) with ⟨v, h⟩ | ⟨v, h⟩ | ⟨b, h⟩
  · rw [h, pcrVarSurvives_liftX0] at hf
    rw [h, pcrLiftRestrictVar_liftX0]
    cases hs : ρ.1 (blockOf v) <;> cases hp : pcrPol idx <;> cases ha : ρ.2 v <;>
      simp_all
  · rw [h, pcrVarSurvives_liftX1] at hf
    rw [h, pcrLiftRestrictVar_liftX1]
    cases hs : ρ.1 (blockOf v) <;> cases hp : pcrPol idx <;> cases ha : ρ.2 v <;>
      simp_all
  · rw [h, pcrVarSurvives_liftSel] at hf
    rw [h, pcrLiftRestrictVar_liftSel]
    cases hp : pcrPol idx <;> cases hs : ρ.1 b <;> simp_all

private theorem card_four_fiber_ratio {n B : Nat} {P : LiftRestriction B n → Prop}
    [DecidablePred P] (b : Fin B) (v : Fin n) (sKill aKill : Bool)
    (hinv : ∀ (ρ : LiftRestriction B n) (sbit abit : Bool),
      P (Function.update ρ.1 b sbit, Function.update ρ.2 v abit) ↔ P ρ)
    (Q : LiftRestriction B n → Prop) [DecidablePred Q]
    (hkill : ∀ ρ, P ρ → ρ.1 b = sKill → ρ.2 v = aKill → ¬ Q ρ) :
    ((Finset.univ.filter P).filter Q).card * 4 ≤ 3 * (Finset.univ.filter P).card := by
  let S := Finset.univ.filter P
  have h4_eq : S.card = ∑ p : Bool × Bool, (S.filter fun ρ => ρ.1 b = p.1 ∧ ρ.2 v = p.2).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ρ; simp [Finset.mem_biUnion, Finset.mem_filter]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro ρ h1 h2
      have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      exact hne (Prod.ext (hp1.1.symm.trans hp2.1) (hp1.2.symm.trans hp2.2))
  have hfib_eq : ∀ p₁ p₂ : Bool × Bool,
      (S.filter fun ρ => ρ.1 b = p₁.1 ∧ ρ.2 v = p₁.2).card =
        (S.filter fun ρ => ρ.1 b = p₂.1 ∧ ρ.2 v = p₂.2).card := fun p₁ p₂ =>
    Finset.card_bij (fun ρ _ => (Function.update ρ.1 b p₂.1, Function.update ρ.2 v p₂.2))
      (fun ρ hρ => by
        have hρ' := Finset.mem_filter.mp hρ
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hinv ρ p₂.1 p₂.2).mpr (Finset.mem_filter.mp hρ'.1).2⟩, by simp⟩)
      (fun ρ₁ h1 ρ₂ h2 heq => by
        have hp1 := (Finset.mem_filter.mp h1).2
        have hp2 := (Finset.mem_filter.mp h2).2
        rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
        apply Prod.ext
        · funext b'; by_cases hb' : b' = b
          · rw [hb', hp1.1, hp2.1]
          · have h := congrFun heq1 b'
            rwa [Function.update_of_ne hb', Function.update_of_ne hb'] at h
        · funext v'; by_cases hv' : v' = v
          · rw [hv', hp1.2, hp2.2]
          · have h := congrFun heq2 v'
            rwa [Function.update_of_ne hv', Function.update_of_ne hv'] at h)
      (fun ρ hρ => by
        have hρ' := Finset.mem_filter.mp hρ
        refine ⟨(Function.update ρ.1 b p₁.1, Function.update ρ.2 v p₁.2),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hinv ρ p₁.1 p₁.2).mpr (Finset.mem_filter.mp hρ'.1).2⟩, by simp⟩, ?_⟩
        apply Prod.ext
        · funext b'; by_cases hb' : b' = b <;> simp [hb', hρ'.2.1]
        · funext v'; by_cases hv' : v' = v <;> simp [hv', hρ'.2.2])
  let C0 := (S.filter fun ρ => ρ.1 b = sKill ∧ ρ.2 v = aKill).card
  have hS_4C : S.card = 4 * C0 := by
    rw [h4_eq, Finset.sum_congr rfl fun p _ => hfib_eq p (sKill, aKill),
      Finset.sum_const, Finset.card_univ]
    rfl
  have hsub : (S.filter fun ρ => ρ.1 b = sKill ∧ ρ.2 v = aKill) ⊆ S.filter (fun ρ => ¬ Q ρ) := by
    intro ρ hρ
    have hρ' := Finset.mem_filter.mp hρ
    exact Finset.mem_filter.mpr ⟨hρ'.1, hkill ρ (Finset.mem_filter.mp hρ'.1).2 hρ'.2.1 hρ'.2.2⟩
  have hcomp := Finset.card_filter_add_card_filter_not (s := S) (p := Q)
  have hle := Finset.card_le_card hsub
  dsimp only [S, C0] at hS_4C hcomp hle
  omega

/-- Pure `Nat` counting lemma over `LiftRestriction B n`: for any `T : Finset (Fin B)` and witness
variables `w : Fin B → Fin (2 * (2 * n + B))` with `liftedBlockOf blockOf (pcrUnvar (w b)) = b`,
at most `(3/4)^|T|` of all restrictions let every `w b` (`b ∈ T`) survive. -/
theorem card_pcr_surviving_blocks_le {n B : Nat} (blockOf : Fin n → Fin B)
    (T : Finset (Fin B)) (w : Fin B → Fin (2 * (2 * n + B)))
    (hw : ∀ b ∈ T, liftedBlockOf blockOf (pcrUnvar (w b)) = b) :
    (Finset.univ.filter fun ρ : LiftRestriction B n =>
      ∀ b ∈ T, pcrVarSurvives blockOf (w b) ρ = true).card * 4 ^ T.card ≤
    3 ^ T.card * Fintype.card (LiftRestriction B n) := by
  induction T using Finset.induction with
  | empty => simp
  | @insert b T' hb ih =>
      have hw' : ∀ b' ∈ T', liftedBlockOf blockOf (pcrUnvar (w b')) = b' :=
        fun b' hb' => hw b' (Finset.mem_insert_of_mem hb')
      have hwb : liftedBlockOf blockOf (pcrUnvar (w b)) = b := hw b (Finset.mem_insert_self _ _)
      have ih_bd := ih hw'
      let P_T' : LiftRestriction B n → Prop :=
        fun ρ => ∀ b' ∈ T', pcrVarSurvives blockOf (w b') ρ = true
      let S_T' := Finset.univ.filter P_T'
      let S_ins := Finset.univ.filter fun ρ : LiftRestriction B n =>
        ∀ b' ∈ insert b T', pcrVarSurvives blockOf (w b') ρ = true
      have hS_ins_eq : S_ins = S_T'.filter (fun ρ => pcrVarSurvives blockOf (w b) ρ = true) := by
        ext ρ; simp [S_ins, S_T', P_T', Finset.mem_filter, Finset.mem_insert, and_comm]
      have hinv_T' : ∀ (v : Fin n), blockOf v = b →
          ∀ (ρ : LiftRestriction B n) (sbit abit : Bool),
            (P_T' (Function.update ρ.1 b sbit, Function.update ρ.2 v abit) ↔ P_T' ρ) := by
        intro v hvb ρ sbit abit
        have hstep : ∀ b' ∈ T',
            pcrVarSurvives blockOf (w b') (Function.update ρ.1 b sbit, Function.update ρ.2 v abit) =
              pcrVarSurvives blockOf (w b') ρ := by
          intro b' hb'
          have hne_b : b' ≠ b := fun heq => hb (heq ▸ hb')
          have hwb' := hw' b' hb'
          rw [← pcrVar_pcrUnvar_pcrPol (w b')]
          rcases fin_split_lift (pcrUnvar (w b')) with ⟨v', h⟩ | ⟨v', h⟩ | ⟨b0, h⟩
          · rw [h, liftedBlockOf_liftX0] at hwb'
            have hne_v : v' ≠ v := fun heq => hne_b (by rw [← hwb', heq, hvb])
            rw [h, pcrVarSurvives_liftX0, pcrVarSurvives_liftX0]
            dsimp only
            rw [Function.update_of_ne (by rw [hwb']; exact hne_b), Function.update_of_ne hne_v]
          · rw [h, liftedBlockOf_liftX1] at hwb'
            have hne_v : v' ≠ v := fun heq => hne_b (by rw [← hwb', heq, hvb])
            rw [h, pcrVarSurvives_liftX1, pcrVarSurvives_liftX1]
            dsimp only
            rw [Function.update_of_ne (by rw [hwb']; exact hne_b), Function.update_of_ne hne_v]
          · rw [h, liftedBlockOf_liftSel] at hwb'
            rw [h, pcrVarSurvives_liftSel, pcrVarSurvives_liftSel]
            dsimp only
            rw [Function.update_of_ne (by rw [hwb']; exact hne_b)]
        constructor <;> intro h b' hb'
        · rw [← hstep b' hb']; exact h b' hb'
        · rw [hstep b' hb']; exact h b' hb'
      have hratio : S_ins.card * 4 ≤ 3 * S_T'.card := by
        rw [hS_ins_eq]
        let pol := pcrPol (w b)
        rcases fin_split_lift (pcrUnvar (w b)) with ⟨v, h⟩ | ⟨v, h⟩ | ⟨b0, h⟩
        · have hvb : blockOf v = b := by rw [h, liftedBlockOf_liftX0] at hwb; exact hwb
          dsimp only [S_T']
          exact card_four_fiber_ratio b v true (!pol) (hinv_T' v hvb)
            (fun ρ => pcrVarSurvives blockOf (w b) ρ = true) (fun ρ _ hs ha => by
              rw [← pcrVar_pcrUnvar_pcrPol (w b), h, pcrVarSurvives_liftX0]
              change ¬ ((!ρ.1 (blockOf v) || if pol then ρ.2 v else !ρ.2 v) = true)
              rw [hvb, hs, ha]; cases pol <;> simp)
        · have hvb : blockOf v = b := by rw [h, liftedBlockOf_liftX1] at hwb; exact hwb
          dsimp only [S_T']
          exact card_four_fiber_ratio b v false (!pol) (hinv_T' v hvb)
            (fun ρ => pcrVarSurvives blockOf (w b) ρ = true) (fun ρ _ hs ha => by
              rw [← pcrVar_pcrUnvar_pcrPol (w b), h, pcrVarSurvives_liftX1]
              change ¬ ((ρ.1 (blockOf v) || if pol then ρ.2 v else !ρ.2 v) = true)
              rw [hvb, hs, ha]; cases pol <;> simp)
        · have hb_eq : b0 = b := by rw [h, liftedBlockOf_liftSel] at hwb; exact hwb
          have hinv_s : ∀ (ρ : LiftRestriction B n) (sbit : Bool),
              P_T' (Function.update ρ.1 b sbit, ρ.2) ↔ P_T' ρ := by
            intro ρ sbit
            have hstep : ∀ b' ∈ T',
                pcrVarSurvives blockOf (w b') (Function.update ρ.1 b sbit, ρ.2) =
                  pcrVarSurvives blockOf (w b') ρ := by
              intro b' hb'
              have hne_b : b' ≠ b := fun heq => hb (heq ▸ hb')
              have hwb' := hw' b' hb'
              rw [← pcrVar_pcrUnvar_pcrPol (w b')]
              rcases fin_split_lift (pcrUnvar (w b')) with ⟨v', h'⟩ | ⟨v', h'⟩ | ⟨b1, h'⟩
              · rw [h', liftedBlockOf_liftX0] at hwb'
                rw [h', pcrVarSurvives_liftX0, pcrVarSurvives_liftX0]
                dsimp only
                rw [Function.update_of_ne (by rw [hwb']; exact hne_b)]
              · rw [h', liftedBlockOf_liftX1] at hwb'
                rw [h', pcrVarSurvives_liftX1, pcrVarSurvives_liftX1]
                dsimp only
                rw [Function.update_of_ne (by rw [hwb']; exact hne_b)]
              · rw [h', liftedBlockOf_liftSel] at hwb'
                rw [h', pcrVarSurvives_liftSel, pcrVarSurvives_liftSel]
                dsimp only
                rw [Function.update_of_ne (by rw [hwb']; exact hne_b)]
            constructor <;> intro h' b' hb'
            · rw [← hstep b' hb']; exact h' b' hb'
            · rw [hstep b' hb']; exact h' b' hb'
          have h2_eq : S_T'.card =
              (S_T'.filter fun ρ => ρ.1 b = false).card +
                (S_T'.filter fun ρ => ρ.1 b = true).card := by
            have hc := Finset.card_filter_add_card_filter_not
              (s := S_T') (p := fun ρ => ρ.1 b = false)
            rw [← hc]; congr 1; congr 1
            ext ρ; simp only [Finset.mem_filter]; cases ρ.1 b <;> simp
          have hfib2 : (S_T'.filter fun ρ => ρ.1 b = false).card =
              (S_T'.filter fun ρ => ρ.1 b = true).card :=
            Finset.card_bij (fun ρ _ => (Function.update ρ.1 b true, ρ.2))
              (fun ρ hρ => by
                have hρ' := Finset.mem_filter.mp hρ
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (hinv_s ρ true).mpr (Finset.mem_filter.mp hρ'.1).2⟩, by simp⟩)
              (fun ρ₁ ha ρ₂ hb' heq => by
                have hp1 := (Finset.mem_filter.mp ha).2
                have hp2 := (Finset.mem_filter.mp hb').2
                rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
                apply Prod.ext
                · funext b'; by_cases hb0 : b' = b
                  · rw [hb0, hp1, hp2]
                  · have hfun := congrFun heq1 b'
                    rwa [Function.update_of_ne hb0, Function.update_of_ne hb0] at hfun
                · exact heq2)
              (fun ρ hρ => by
                have hρ' := Finset.mem_filter.mp hρ
                refine ⟨(Function.update ρ.1 b false, ρ.2),
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (hinv_s ρ false).mpr (Finset.mem_filter.mp hρ'.1).2⟩, by simp⟩, ?_⟩
                apply Prod.ext
                · funext b'; by_cases hb0 : b' = b <;> simp [hb0, hρ'.2]
                · rfl)
          have hkill_sub : (S_T'.filter fun ρ => ρ.1 b = !pol) ⊆
              S_T'.filter (fun ρ => ¬ (pcrVarSurvives blockOf (w b) ρ = true)) := by
            intro ρ hρ
            have hρ' := Finset.mem_filter.mp hρ
            refine Finset.mem_filter.mpr ⟨hρ'.1, ?_⟩
            rw [← pcrVar_pcrUnvar_pcrPol (w b), h, hb_eq, pcrVarSurvives_liftSel]
            change ¬ ((if pol then ρ.1 b else !ρ.1 b) = true)
            rw [hρ'.2]; cases pol <;> simp
          have hcomp := Finset.card_filter_add_card_filter_not
            (s := S_T') (p := fun ρ => pcrVarSurvives blockOf (w b) ρ = true)
          have hle := Finset.card_le_card hkill_sub
          cases hpol : pol
          · rw [show (!pol) = true by simp [hpol]] at hle
            omega
          · rw [show (!pol) = false by simp [hpol]] at hle
            omega
      rw [Finset.card_insert_of_notMem hb, pow_succ', pow_succ']
      calc
        S_ins.card * (4 * 4 ^ T'.card) = (S_ins.card * 4) * 4 ^ T'.card := by ring
        _ ≤ (3 * S_T'.card) * 4 ^ T'.card := Nat.mul_le_mul_right _ hratio
        _ = 3 * (S_T'.card * 4 ^ T'.card) := by ring
        _ ≤ 3 * (3 ^ T'.card * Fintype.card (LiftRestriction B n)) := Nat.mul_le_mul_left 3 ih_bd
        _ = 3 * 3 ^ T'.card * Fintype.card (LiftRestriction B n) := by ring

/-- Monomial survival count: any monomial `μ` of lifted block-degree at least `L` survives under at
most `(3/4)^L` of all restrictions `ρ : LiftRestriction B n`. -/
theorem card_pcr_monomial_survives_le {R : Type} [CommRing R] {n B L : Nat}
    (blockOf : Fin n → Fin B) {μ : Fin (2 * (2 * n + B)) →₀ Nat}
    (hL : L ≤ monoBdeg (liftedBlockOf blockOf ∘ pcrUnvar) μ) :
    (Finset.univ.filter fun ρ : LiftRestriction B n =>
      pcrLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card * 4 ^ L ≤
    3 ^ L * Fintype.card (LiftRestriction B n) := by
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hL
  have hpick : ∀ b : Fin B, b ∈ T →
      ∃ idx ∈ μ.support, liftedBlockOf blockOf (pcrUnvar idx) = b := fun b hb => by
    rcases Finset.mem_image.mp (hT_sub hb) with ⟨idx, hidx, rfl⟩; exact ⟨idx, hidx, rfl⟩
  let w : Fin B → Fin (2 * (2 * n + B)) := fun b =>
    if hb : b ∈ T then (hpick b hb).choose else ⟨0, by
      have : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt; omega⟩
  have hw_mem : ∀ b ∈ T, w b ∈ μ.support := fun b hb => by
    dsimp only [w]; simp only [hb, ↓reduceDIte]; exact (hpick b hb).choose_spec.1
  have hw_blk : ∀ b ∈ T, liftedBlockOf blockOf (pcrUnvar (w b)) = b := fun b hb => by
    dsimp only [w]; simp only [hb, ↓reduceDIte]; exact (hpick b hb).choose_spec.2
  have hsub_filt :
      (Finset.univ.filter fun ρ : LiftRestriction B n =>
        pcrLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0) ⊆
      (Finset.univ.filter fun ρ : LiftRestriction B n =>
        ∀ b ∈ T, pcrVarSurvives blockOf (w b) ρ = true) := by
    intro ρ hρ
    have hne := (Finset.mem_filter.mp hρ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
    by_contra hnot
    have hX0 := pcrLiftRestrictHom_X_eq_zero_of_not_survives (R := R) blockOf
      (Bool.eq_false_iff.mpr hnot)
    have hwb_pos : 0 < μ (w b) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hw_mem b hb))
    exact hne (by
      rw [monomial_one_eq_prod_X_pow μ, map_prod]
      exact Finset.prod_eq_zero (hw_mem b hb) (by rw [map_pow, hX0, zero_pow (by omega)]))
  have hbd := card_pcr_surviving_blocks_le blockOf T w hw_blk
  rw [hT_card] at hbd
  exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hsub_filt)) hbd

/-- **Block-Degree-to-Size Lifting for `PCR` (`pcr_blockLift_size_lb`, dRGNPRS21 §10.2):**
Over any `[CommRing R] [Nontrivial R]`, if every `PCR` refutation of `F₀` has block-degree at least
`L` under `blockOf`, then every `PCR` refutation `π` of `blockLiftCNF blockOf F₀` satisfies
`4 ^ L ≤ π.size * 3 ^ L`. -/
theorem pcr_blockLift_size_lb {R : Type} [CommRing R] [Nontrivial R] {n B L : Nat}
    (blockOf : Fin n → Fin B) (F₀ : CNF n)
    (hLB : ∀ π' : PCRProof R F₀, L ≤ π'.bdeg blockOf)
    (π : PCRProof R (blockLiftCNF blockOf F₀)) :
    4 ^ L ≤ π.size * 3 ^ L := by
  by_contra hlt
  have hsmall : π.size * 3 ^ L < 4 ^ L := Nat.lt_of_not_le hlt
  let lines := pcLines (pcrAxioms R (blockLiftCNF blockOf F₀)) π.steps
  let heavy (p : MvPolynomial (Fin (2 * (2 * n + B))) R) :
      Finset (Fin (2 * (2 * n + B)) →₀ Nat) :=
    p.support.filter fun μ => L ≤ monoBdeg (liftedBlockOf blockOf ∘ pcrUnvar) μ
  let badCount (ρ : LiftRestriction B n) : Nat :=
    ∑ i : Fin lines.length,
      ((heavy lines[i.val]).filter fun μ =>
        pcrLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card
  have hsum_bad :
      (∑ ρ : LiftRestriction B n, badCount ρ) * 4 ^ L ≤
        (lines.map polySize).sum * 3 ^ L * Fintype.card (LiftRestriction B n) := by
    have hswap :
        ∑ ρ : LiftRestriction B n, badCount ρ =
        ∑ i : Fin lines.length, ∑ μ ∈ heavy lines[i.val],
          (Finset.univ.filter fun ρ : LiftRestriction B n =>
            pcrLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card := by
      dsimp only [badCount]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    rw [hswap, Finset.sum_mul]
    calc
      ∑ i : Fin lines.length,
          (∑ μ ∈ heavy lines[i.val],
            (Finset.univ.filter fun ρ : LiftRestriction B n =>
              pcrLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card) * 4 ^ L
          ≤ ∑ i : Fin lines.length,
              polySize lines[i.val] * (3 ^ L * Fintype.card (LiftRestriction B n)) := by
            apply Finset.sum_le_sum; intro i _; rw [Finset.sum_mul]
            calc
              _ ≤ ∑ _ ∈ heavy lines[i.val], 3 ^ L * Fintype.card (LiftRestriction B n) :=
                    Finset.sum_le_sum fun μ hμ =>
                      card_pcr_monomial_survives_le blockOf (Finset.mem_filter.mp hμ).2
              _ ≤ polySize lines[i.val] * (3 ^ L * Fintype.card (LiftRestriction B n)) := by
                    simp only [Finset.sum_const, smul_eq_mul]
                    exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = (lines.map polySize).sum * 3 ^ L * Fintype.card (LiftRestriction B n) := by
            rw [← Finset.sum_mul]
            have hlm : lines.map polySize =
                (List.finRange lines.length).map (fun i => polySize lines[i.val]) := by
              apply List.ext_getElem <;> simp
            have hmap : (lines.map polySize).sum = ∑ i : Fin lines.length, polySize lines[i.val] := by
              rw [hlm, ← Fin.sum_univ_def]
            rw [hmap]; ring
  have hcard_pos : 0 < Fintype.card (LiftRestriction B n) := Fintype.card_pos
  have hlines_lt : (lines.map polySize).sum < π.size := by dsimp only [PCProof.size, lines]; omega
  have hlt_tot : ∑ ρ : LiftRestriction B n, badCount ρ < ∑ _ : LiftRestriction B n, (1 : Nat) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hle : (lines.map polySize).sum * 3 ^ L < 4 ^ L :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hlines_lt)) hsmall
    have h1 : (lines.map polySize).sum * 3 ^ L * Fintype.card (LiftRestriction B n) <
        Fintype.card (LiftRestriction B n) * 4 ^ L := by
      simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hle hcard_pos
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hsum_bad h1)
  obtain ⟨ρ₀, _, hbad0⟩ := Finset.exists_lt_of_sum_lt hlt_tot
  have hbad_zero : badCount ρ₀ = 0 := Nat.lt_one_iff.mp hbad0
  obtain ⟨π', hπ'_lines⟩ := restrictPCRProof_exists blockOf F₀ ρ₀ π
  by_cases hL0 : L = 0
  · subst hL0; simp only [pow_zero, mul_one] at hsmall; have := π.one_le_size; omega
  · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL0
    have hπ'_bdeg : π'.bdeg blockOf < L := by
      dsimp only [PCRProof.bdeg, PCProof.bdeg]
      have hfold : ∀ (l : List Nat) (acc : Nat), acc < L → (∀ x ∈ l, x < L) →
          l.foldl max acc < L := by
        intro l; induction l with
        | nil => intro acc h _; exact h
        | cons a as ihl =>
            intro acc h ha
            exact ihl (max acc a) (max_lt h (ha a List.mem_cons_self))
              (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      apply hfold _ 0 hL_pos
      intro b hb
      rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
      rcases hπ'_lines q hq with ⟨p, hp, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hi_zero :
          ((heavy (lines[i]'hi)).filter fun μ =>
            pcrLiftRestrictHom R blockOf ρ₀ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card = 0 := by
        have hle := Finset.single_le_sum (f := fun j : Fin lines.length =>
            ((heavy lines[j.val]).filter fun μ =>
              pcrLiftRestrictHom R blockOf ρ₀ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : Fin lines.length))
        exact Nat.eq_zero_of_le_zero (hbad_zero ▸ hle)
      have hlight : ∀ μ ∈ (lines[i]'hi).support,
          L ≤ monoBdeg (liftedBlockOf blockOf ∘ pcrUnvar) μ →
          pcrLiftRestrictHom R blockOf ρ₀ (MvPolynomial.monomial μ (1 : R)) = 0 := by
        intro μ hμ hμL; by_contra hne
        have hm1 : μ ∈ heavy (lines[i]'hi) := Finset.mem_filter.mpr ⟨hμ, hμL⟩
        have hm2 : μ ∈ (heavy (lines[i]'hi)).filter
            (fun ν => pcrLiftRestrictHom R blockOf ρ₀ (MvPolynomial.monomial ν (1 : R)) ≠ 0) :=
          Finset.mem_filter.mpr ⟨hm1, hne⟩
        have hpos := Finset.card_pos.mpr ⟨μ, hm2⟩
        omega
      rw [MvPolynomial.as_sum (lines[i]'hi), map_sum]
      refine lt_of_le_of_lt (polyBdeg_sum_le _ _ _) ?_
      rw [Finset.sup_lt_iff hL_pos]; intro μ hμ
      have hsc : MvPolynomial.monomial μ ((lines[i]'hi).coeff μ) =
          ((lines[i]'hi).coeff μ) • MvPolynomial.monomial μ (1 : R) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsc, pcrLiftRestrictHom_smul]
      by_cases hμL : L ≤ monoBdeg (liftedBlockOf blockOf ∘ pcrUnvar) μ
      · rw [hlight μ hμ hμL, smul_zero, polyBdeg_zero]; exact hL_pos
      · exact lt_of_le_of_lt (le_trans (polyBdeg_smul_le _ _ _)
          (polyBdeg_pcrLiftRestrictHom_monomial_le blockOf ρ₀ μ)) (Nat.lt_of_not_le hμL)
    have hge := hLB π'; omega

/-- Exponential corollary of `pcr_blockLift_size_lb`: `2 ^ (L / 3) ≤ π.size` over every
`[CommRing R] [Nontrivial R]`. -/
theorem pcr_blockLift_exp_size_lb {R : Type} [CommRing R] [Nontrivial R] {n B L : Nat}
    (blockOf : Fin n → Fin B) (F₀ : CNF n)
    (hLB : ∀ π' : PCRProof R F₀, L ≤ π'.bdeg blockOf)
    (π : PCRProof R (blockLiftCNF blockOf F₀)) :
    2 ^ (L / 3) ≤ π.size :=
  two_pow_div3_le_of_four_le_mul_three (pcr_blockLift_size_lb blockOf F₀ hLB π)

/-- Direct restriction variable map on plain (non-twin) `NS` variables `Fin (2 * n + B)` into `Fin n`. -/
noncomputable def nsLiftRestrictVar (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n)
    (u : Fin (2 * n + B)) : MvPolynomial (Fin n) R :=
  if h0 : u.val < n then
    let v : Fin n := ⟨u.val, h0⟩
    if ρ.1 (blockOf v) = false then MvPolynomial.X v else MvPolynomial.C (if ρ.2 v then 1 else 0)
  else if h1 : u.val < 2 * n then
    let v : Fin n := ⟨u.val - n, by omega⟩
    if ρ.1 (blockOf v) = true then MvPolynomial.X v else MvPolynomial.C (if ρ.2 v then 1 else 0)
  else
    let b : Fin B := ⟨u.val - 2 * n, by omega⟩
    MvPolynomial.C (if ρ.1 b then 1 else 0)

private theorem nsLiftRestrictVar_liftX0 (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (v : Fin n) :
    nsLiftRestrictVar R blockOf ρ (liftX0 v) =
      if ρ.1 (blockOf v) = false then MvPolynomial.X v
      else MvPolynomial.C (if ρ.2 v then 1 else 0) := by
  dsimp only [nsLiftRestrictVar, liftX0]
  simp only [v.isLt, ↓reduceDIte]

private theorem nsLiftRestrictVar_liftX1 (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (v : Fin n) :
    nsLiftRestrictVar R blockOf ρ (liftX1 v) =
      if ρ.1 (blockOf v) = true then MvPolynomial.X v
      else MvPolynomial.C (if ρ.2 v then 1 else 0) := by
  have h0 : ¬ (n + v.val < n) := by omega
  have h1 : n + v.val < 2 * n := by omega
  dsimp only [nsLiftRestrictVar, liftX1]
  simp only [h0, h1, ↓reduceDIte]
  have hv_eq : (⟨n + v.val - n, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
  rw [hv_eq]

private theorem nsLiftRestrictVar_liftSel (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (b : Fin B) :
    nsLiftRestrictVar R blockOf ρ (liftSel b) =
      MvPolynomial.C (if ρ.1 b then 1 else 0) := by
  have h0 : ¬ (2 * n + b.val < n) := by omega
  have h1 : ¬ (2 * n + b.val < 2 * n) := by omega
  simp [nsLiftRestrictVar, liftSel, h0, h1]

/-- Ring homomorphism applying `nsLiftRestrictVar` to `NS` polynomials over `blockLiftCNF`. -/
noncomputable def nsLiftRestrictHom (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) :
    MvPolynomial (Fin (2 * n + B)) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (nsLiftRestrictVar R blockOf ρ)

@[simp] private theorem nsLiftRestrictHom_X (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (u : Fin (2 * n + B)) :
    nsLiftRestrictHom R blockOf ρ (MvPolynomial.X u) = nsLiftRestrictVar R blockOf ρ u :=
  MvPolynomial.eval₂Hom_X' _ _ u

@[simp] private theorem nsLiftRestrictHom_C (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (a : R) :
    nsLiftRestrictHom R blockOf ρ (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem nsLiftRestrictHom_smul (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n) (a : R)
    (p : MvPolynomial (Fin (2 * n + B)) R) :
    nsLiftRestrictHom R blockOf ρ (a • p) = a • nsLiftRestrictHom R blockOf ρ p := by
  rw [← MvPolynomial.C_mul', map_mul, nsLiftRestrictHom_C, MvPolynomial.C_mul']

private theorem pcToPcrHom_nsLiftRestrictHom (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n)
    (p : MvPolynomial (Fin (2 * n + B)) R) :
    pcToPcrHom R n (nsLiftRestrictHom R blockOf ρ p) =
      pcrLiftRestrictHom R blockOf ρ (pcToPcrHom R (2 * n + B) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pcToPcrHom]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p u ih =>
      simp only [map_mul, ih]; congr 1
      dsimp only [pcToPcrHom]
      rw [nsLiftRestrictHom_X, MvPolynomial.rename_X, pcrLiftRestrictHom_X]
      rcases fin_split_lift u with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨b, rfl⟩
      · rw [nsLiftRestrictVar_liftX0, pcrLiftRestrictVar_liftX0]
        cases ρ.1 (blockOf v) <;> cases ρ.2 v <;> simp
      · rw [nsLiftRestrictVar_liftX1, pcrLiftRestrictVar_liftX1]
        cases ρ.1 (blockOf v) <;> cases ρ.2 v <;> simp
      · rw [nsLiftRestrictVar_liftSel, pcrLiftRestrictVar_liftSel]
        cases ρ.1 b <;> simp

private theorem nsLiftRestrictHom_blockLiftClauseGo (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n)
    (bs : List (Fin B)) (c : Clause n) (selAcc : List (Lit (2 * n + B))) (σ : Fin B → Bool)
    (hcover : ∀ l ∈ c, blockOf l.var ∈ bs ∨ σ (blockOf l.var) = ρ.1 (blockOf l.var))
    (hsel : ∀ l ∈ selAcc, ∃ b : Fin B, ∃ sbit : Bool, l = ⟨liftSel b, !sbit⟩) :
    ∀ c' ∈ blockLiftClauseGo blockOf bs c selAcc σ,
      nsLiftRestrictHom R blockOf ρ (clausePoly R c') = 0 ∨
      nsLiftRestrictHom R blockOf ρ (clausePoly R c') = clausePoly R c := by
  intro c' hc'
  have h := pcrLiftRestrictHom_blockLiftClauseGo R blockOf ρ bs c selAcc σ hcover hsel c' hc'
  have hcomm : ∀ q : MvPolynomial (Fin (2 * (2 * n + B))) R,
      pcrToPcHom R n (pcrLiftRestrictHom R blockOf ρ q) =
        nsLiftRestrictHom R blockOf ρ (pcrToPcHom R (2 * n + B) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [pcrToPcHom]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p idx ih =>
        simp only [map_mul, ih]; congr 1
        rw [← pcrVar_pcrUnvar_pcrPol idx]
        cases hp : pcrPol idx
        · rw [pcrLiftRestrictHom_X, pcrToPcHom_var_false, map_sub, map_one, nsLiftRestrictHom_X]
          rcases fin_split_lift (pcrUnvar idx) with ⟨v, hu⟩ | ⟨v, hu⟩ | ⟨b, hu⟩
          · rw [hu, pcrLiftRestrictVar_liftX0, nsLiftRestrictVar_liftX0]
            cases ρ.1 (blockOf v) <;> cases ρ.2 v <;> simp
          · rw [hu, pcrLiftRestrictVar_liftX1, nsLiftRestrictVar_liftX1]
            cases ρ.1 (blockOf v) <;> cases ρ.2 v <;> simp
          · rw [hu, pcrLiftRestrictVar_liftSel, nsLiftRestrictVar_liftSel]
            cases ρ.1 b <;> simp
        · rw [pcrLiftRestrictHom_X, pcrToPcHom_var_true, nsLiftRestrictHom_X]
          rcases fin_split_lift (pcrUnvar idx) with ⟨v, hu⟩ | ⟨v, hu⟩ | ⟨b, hu⟩
          · rw [hu, pcrLiftRestrictVar_liftX0, nsLiftRestrictVar_liftX0]
            cases ρ.1 (blockOf v) <;> cases ρ.2 v <;> simp
          · rw [hu, pcrLiftRestrictVar_liftX1, nsLiftRestrictVar_liftX1]
            cases ρ.1 (blockOf v) <;> cases ρ.2 v <;> simp
          · rw [hu, pcrLiftRestrictVar_liftSel, nsLiftRestrictVar_liftSel]
            cases ρ.1 b <;> simp
  have heq_pcr : pcrToPcHom R n (pcrLiftRestrictHom R blockOf ρ (pcrClausePoly R c')) =
      nsLiftRestrictHom R blockOf ρ (clausePoly R c') := by
    rw [← pcrToPcHom_pcrClausePoly]; exact hcomm (pcrClausePoly R c')
  rw [← heq_pcr]
  rcases h with h0 | h1
  · left; rw [h0, map_zero]
  · right; rw [h1, pcrToPcHom_pcrClausePoly]

/-- Direct Nullstellensatz block-degree-to-size lower bound (`algNS_blockLift_size_lb`) over every
`[CommRing R] [Nontrivial R]`: if `F₀` has block-width at most `W` and every `AlgNSRefutation` of
`F₀` has block-degree at least `L`, then every `AlgNSRefutation` `π` of `blockLiftCNF blockOf F₀`
satisfies `4 ^ (L - max W 1) ≤ π.size * 3 ^ (L - max W 1)`. -/
theorem algNS_blockLift_size_lb {R : Type} [CommRing R] [Nontrivial R] {n B L W : Nat}
    (blockOf : Fin n → Fin B) (F₀ : CNF n)
    (hW : ∀ c ∈ F₀, blockWidth blockOf c ≤ W)
    (hLB : ∀ π' : AlgNSRefutation R (F₀.map (clausePoly R)), L ≤ π'.bdeg blockOf)
    (π : AlgNSRefutation R ((blockLiftCNF blockOf F₀).map (clausePoly R))) :
    4 ^ (L - max W 1) ≤ π.size * 3 ^ (L - max W 1) := by
  let L' := L - max W 1
  by_contra hlt
  have hsmall : π.size * 3 ^ L' < 4 ^ L' := Nat.lt_of_not_le hlt
  have hL'_pos : 0 < L' := by
    by_contra h0
    have hz : L' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hsmall; simp only [pow_zero, mul_one] at hsmall
    have := π.one_le_size; omega
  have hpcr_inj : ∀ {m : Nat}, Function.Injective (fun u : Fin m => pcrVar u true) := by
    intro m a b h
    have hv := congrArg Fin.val h
    simp only [pcrVar, ↓reduceIte, Nat.add_zero] at hv
    exact Fin.ext (by omega)
  let G := blockLiftCNF blockOf F₀
  let axG : List (MvPolynomial (Fin (2 * n + B)) R) := G.map (clausePoly R)
  let axF₀ : List (MvPolynomial (Fin n) R) := F₀.map (clausePoly R)
  have hlenG : π.axPolys.length = G.length := by rw [π.axLen, List.length_map]
  let coeffAx (j : Fin G.length) : MvPolynomial (Fin (2 * n + B)) R :=
    if clausePoly R G[j.val] = 0 then 0 else π.axPolys[j.val]'(by omega)
  let heavy (p : MvPolynomial (Fin (2 * n + B)) R) : Finset (Fin (2 * n + B) →₀ Nat) :=
    p.support.filter fun μ => L' ≤ monoBdeg (liftedBlockOf blockOf) μ
  let badCount (ρ : LiftRestriction B n) : Nat :=
    (∑ j : Fin G.length,
      ((heavy (coeffAx j)).filter fun μ =>
        nsLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card) +
    (∑ u : Fin (2 * n + B),
      ((heavy (π.boolPolys u)).filter fun μ =>
        nsLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card)
  have hmono_ns : ∀ {μ : Fin (2 * n + B) →₀ Nat},
      L' ≤ monoBdeg (liftedBlockOf blockOf) μ →
      (Finset.univ.filter fun ρ : LiftRestriction B n =>
        nsLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card * 4 ^ L' ≤
      3 ^ L' * Fintype.card (LiftRestriction B n) := by
    intro μ hμL
    let μ' : Fin (2 * (2 * n + B)) →₀ Nat := μ.mapDomain (fun u => pcrVar u true)
    have hμ'_bdeg : monoBdeg (liftedBlockOf blockOf ∘ pcrUnvar) μ' =
        monoBdeg (liftedBlockOf blockOf) μ := by
      dsimp only [monoBdeg, μ']
      rw [support_mapDomain_inj _ hpcr_inj, Finset.image_image]
      congr 1; ext b; simp [Function.comp_def]
    have hfilt_eq :
        (Finset.univ.filter fun ρ : LiftRestriction B n =>
          nsLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0) =
        (Finset.univ.filter fun ρ : LiftRestriction B n =>
          pcrLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ' (1 : R)) ≠ 0) := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcomm := pcToPcrHom_nsLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R))
      have hren : pcToPcrHom R (2 * n + B) (MvPolynomial.monomial μ (1 : R)) =
          MvPolynomial.monomial μ' (1 : R) := MvPolynomial.rename_monomial _ _ _
      rw [hren] at hcomm
      have hinj_pc : Function.Injective (pcToPcrHom R n) := MvPolynomial.rename_injective _ hpcr_inj
      constructor
      · intro hne h0; exact hne (hinj_pc (by rw [hcomm, h0, map_zero]))
      · intro hne h0; exact hne (by rw [← hcomm, h0, map_zero])
    rw [hfilt_eq]
    exact card_pcr_monomial_survives_le blockOf (hμ'_bdeg ▸ hμL)
  have hsum_bad :
      (∑ ρ : LiftRestriction B n, badCount ρ) * 4 ^ L' ≤
        (π.size - 1) * 3 ^ L' * Fintype.card (LiftRestriction B n) := by
    have hterm_sz :
        (∑ j : Fin G.length, polySize (coeffAx j)) +
          (∑ u : Fin (2 * n + B), polySize (π.boolPolys u)) ≤ π.size - 1 := by
      have hax_eq :
          (∑ j : Fin axG.length,
            polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
              polySize axG[j.val]) =
          ∑ j : Fin G.length,
            polySize (π.axPolys[j.val]'(by omega)) * polySize (clausePoly R G[j.val]) := by
        rw [sum_fin_eq_zip_sum π.axPolys axG π.axLen (fun a b => polySize a * polySize b)]
        have hzip : (π.axPolys.zip axG).map (fun pf => polySize pf.1 * polySize pf.2) =
            (List.finRange G.length).map (fun j =>
              polySize (π.axPolys[j.val]'(by omega)) * polySize (clausePoly R G[j.val])) := by
          apply List.ext_getElem
          · simp [axG, hlenG]
          · intro i hi1 hi2; simp [axG]
        rw [hzip, ← Fin.sum_univ_def]
      dsimp only [AlgNSRefutation.size]; rw [hax_eq]
      have h1 : ∑ j : Fin G.length, polySize (coeffAx j) ≤
          ∑ j : Fin G.length,
            polySize (π.axPolys[j.val]'(by omega)) * polySize (clausePoly R G[j.val]) := by
        apply Finset.sum_le_sum; intro j _
        dsimp only [coeffAx]
        split_ifs with hz
        · simp [polySize]
        · have hpos : 1 ≤ polySize (clausePoly R G[j.val]) :=
            Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hz)
          exact Nat.le_mul_of_pos_right _ hpos
      have h2 : ∑ u : Fin (2 * n + B), polySize (π.boolPolys u) ≤
          ∑ u : Fin (2 * n + B), polySize (π.boolPolys u) * 2 :=
        Finset.sum_le_sum fun _ _ => by omega
      omega
    have hpart : ∀ {ι : Type} [Fintype ι] (f : ι → MvPolynomial (Fin (2 * n + B)) R),
        (∑ ρ : LiftRestriction B n, ∑ i : ι,
          ((heavy (f i)).filter fun μ =>
            nsLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card) * 4 ^ L' ≤
        (∑ i : ι, polySize (f i)) * (3 ^ L' * Fintype.card (LiftRestriction B n)) := by
      intro ι _ f
      have hswap :
          (∑ ρ : LiftRestriction B n, ∑ i : ι,
            ((heavy (f i)).filter fun μ =>
              nsLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card) =
          ∑ i : ι, ∑ μ ∈ heavy (f i),
            (Finset.univ.filter fun ρ : LiftRestriction B n =>
              nsLiftRestrictHom R blockOf ρ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
      rw [hswap, Finset.sum_mul]
      calc
        _ ≤ ∑ i : ι, polySize (f i) * (3 ^ L' * Fintype.card (LiftRestriction B n)) := by
              apply Finset.sum_le_sum; intro i _; rw [Finset.sum_mul]
              calc
                _ ≤ ∑ _ ∈ heavy (f i), 3 ^ L' * Fintype.card (LiftRestriction B n) :=
                      Finset.sum_le_sum fun μ hμ => hmono_ns (Finset.mem_filter.mp hμ).2
                _ ≤ polySize (f i) * (3 ^ L' * Fintype.card (LiftRestriction B n)) := by
                      simp only [Finset.sum_const, smul_eq_mul]
                      exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
        _ = (∑ i : ι, polySize (f i)) * (3 ^ L' * Fintype.card (LiftRestriction B n)) := by
              rw [← Finset.sum_mul]
    dsimp only [badCount]
    rw [Finset.sum_add_distrib, Nat.add_mul]
    calc
      _ ≤ ((∑ j : Fin G.length, polySize (coeffAx j)) +
            (∑ u : Fin (2 * n + B), polySize (π.boolPolys u))) *
            (3 ^ L' * Fintype.card (LiftRestriction B n)) := by
          rw [Nat.add_mul]; exact Nat.add_le_add (hpart coeffAx) (hpart π.boolPolys)
      _ ≤ (π.size - 1) * (3 ^ L' * Fintype.card (LiftRestriction B n)) :=
            Nat.mul_le_mul_right _ hterm_sz
      _ = (π.size - 1) * 3 ^ L' * Fintype.card (LiftRestriction B n) := by ring
  have hcard_pos : 0 < Fintype.card (LiftRestriction B n) := Fintype.card_pos
  have hlt_tot : ∑ ρ : LiftRestriction B n, badCount ρ < ∑ _ : LiftRestriction B n, (1 : Nat) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hsub_lt : π.size - 1 < π.size := by have := π.one_le_size; omega
    have hle : (π.size - 1) * 3 ^ L' < 4 ^ L' :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hsub_lt)) hsmall
    have h1 : (π.size - 1) * 3 ^ L' * Fintype.card (LiftRestriction B n) <
        Fintype.card (LiftRestriction B n) * 4 ^ L' := by
      simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hle hcard_pos
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hsum_bad h1)
  obtain ⟨ρ₀, _, hbad0⟩ := Finset.exists_lt_of_sum_lt hlt_tot
  have hbad_zero : badCount ρ₀ = 0 := Nat.lt_one_iff.mp hbad0
  let φ := nsLiftRestrictHom R blockOf ρ₀
  have hmap_cl : ∀ j : Fin G.length,
      φ (clausePoly R G[j.val]) = 0 ∨
        ∃ k : Fin F₀.length, φ (clausePoly R G[j.val]) = clausePoly R F₀[k.val] := fun j => by
    rcases List.mem_flatMap.mp (List.getElem_mem j.isLt) with ⟨c, hc, hc'_bl⟩
    rcases nsLiftRestrictHom_blockLiftClauseGo R blockOf ρ₀ (clauseBlocks blockOf c) c []
        (fun _ => false)
        (fun l hl => Or.inl ((mem_clauseBlocks_iff blockOf c _).mpr ⟨l, hl, rfl⟩))
        (fun l hl => by cases hl) G[j.val] hc'_bl with h0 | heq
    · exact Or.inl h0
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      exact Or.inr ⟨⟨k, hk⟩, heq⟩
  let tagAx (j : Fin G.length) : Option (Fin F₀.length) :=
    if h0 : φ (clausePoly R G[j.val]) = 0 then none
    else some ((hmap_cl j).resolve_left h0).choose
  have htagAx_spec : ∀ j : Fin G.length,
      match tagAx j with
      | none => φ (clausePoly R G[j.val]) = 0
      | some k => φ (clausePoly R G[j.val]) = clausePoly R F₀[k.val] := fun j => by
    dsimp only [tagAx]; split_ifs with h0
    · exact h0
    · exact ((hmap_cl j).resolve_left h0).choose_spec
  have htag_coeff : ∀ j : Fin G.length, ∀ k : Fin F₀.length,
      tagAx j = some k → coeffAx j = π.axPolys[j.val]'(by omega) := by
    intro j k htk
    dsimp only [coeffAx]
    split_ifs with hz
    · exfalso
      have h0 : φ (clausePoly R G[j.val]) = 0 := by rw [hz, map_zero]
      dsimp only [tagAx] at htk
      simp only [h0, ↓reduceDIte] at htk
      cases htk
    · rfl
  let newAxPolys : List (MvPolynomial (Fin n) R) :=
    (List.finRange F₀.length).map fun k =>
      ∑ j : Fin G.length, if tagAx j = some k then φ (coeffAx j) else 0
  let newBoolPolys : Fin n → MvPolynomial (Fin n) R := fun v =>
    if ρ₀.1 (blockOf v) = false then φ (π.boolPolys (liftX0 v))
    else φ (π.boolPolys (liftX1 v))
  have hnew_len : newAxPolys.length = axF₀.length := by simp [newAxPolys, axF₀]
  have hnew_ident :
      (∑ k : Fin axF₀.length,
        (newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt)) * axF₀[k.val]) +
      ∑ v : Fin n, newBoolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) = 1 := by
    have h1 := congrArg φ π.sum_eq_one
    rw [map_add, map_one] at h1
    have hax_old :
        φ (∑ j : Fin axG.length,
          (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axG[j.val]) =
        ∑ j : Fin G.length, φ ((π.axPolys[j.val]'(by omega)) * clausePoly R G[j.val]) := by
      rw [sum_fin_eq_zip_sum π.axPolys axG π.axLen]
      have hzip : (π.axPolys.zip axG).map (fun pf => pf.1 * pf.2) =
          (List.finRange G.length).map (fun j =>
            (π.axPolys[j.val]'(by omega)) * clausePoly R G[j.val]) := by
        apply List.ext_getElem
        · simp [axG, hlenG]
        · intro i hi1 hi2; simp [axG]
      rw [hzip, ← Fin.sum_univ_def, map_sum]
    have hax_new :
        (∑ k : Fin axF₀.length,
          (newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt)) * axF₀[k.val]) =
        ∑ j : Fin G.length, φ ((π.axPolys[j.val]'(by omega)) * clausePoly R G[j.val]) := by
      rw [sum_fin_eq_zip_sum newAxPolys axF₀ hnew_len]
      have hzip : (newAxPolys.zip axF₀).map (fun pf => pf.1 * pf.2) =
          (List.finRange F₀.length).map fun k =>
            (∑ j : Fin G.length, if tagAx j = some k then φ (coeffAx j) else 0) *
              clausePoly R F₀[k.val] := by
        apply List.ext_getElem <;> simp [newAxPolys, axF₀]
      rw [hzip, ← Fin.sum_univ_def]
      calc
        _ = ∑ j : Fin G.length, ∑ k : Fin F₀.length,
              (if tagAx j = some k then φ (coeffAx j) else 0) * clausePoly R F₀[k.val] := by
              simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        _ = ∑ j : Fin G.length, φ ((π.axPolys[j.val]'(by omega)) * clausePoly R G[j.val]) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul]
              have ht := htagAx_spec j
              cases htj : tagAx j with
              | none =>
                  rw [htj] at ht; rw [ht, mul_zero]
                  exact Finset.sum_eq_zero fun _ _ => by simp
              | some k₀ =>
                  rw [htj] at ht
                  rw [ht, Finset.sum_eq_single k₀]
                  · simp [htag_coeff j k₀ htj]
                  · intro k _ hne; simp [hne.symm]
                  · intro h; exact absurd (Finset.mem_univ k₀) h
    have hbool_eq :
        φ (∑ u : Fin (2 * n + B), π.boolPolys u * (MvPolynomial.X u ^ 2 - MvPolynomial.X u)) =
        ∑ v : Fin n, newBoolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
      rw [map_sum, sum_lift_split]
      have hs2_zero :
          (∑ b : Fin B, φ (π.boolPolys (liftSel b) *
            (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)))) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          dsimp only [φ]
          simp only [map_mul, map_sub, map_pow, nsLiftRestrictHom_X, nsLiftRestrictVar_liftSel]
          cases ρ₀.1 b <;> simp
      rw [hs2_zero, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [newBoolPolys, φ]
      simp only [map_mul, map_sub, map_pow, nsLiftRestrictHom_X,
        nsLiftRestrictVar_liftX0, nsLiftRestrictVar_liftX1]
      cases ρ₀.1 (blockOf v)
      · simp only [↓reduceIte, Bool.false_eq_true]; cases ρ₀.2 v <;> simp
      · simp only [↓reduceIte, Bool.true_eq_false]; cases ρ₀.2 v <;> simp
    rw [hax_new, ← hax_old, ← hbool_eq]; exact h1
  let π' : AlgNSRefutation R (F₀.map (clausePoly R)) :=
    { axPolys := newAxPolys
      axLen := hnew_len
      boolPolys := newBoolPolys
      sum_eq_one := hnew_ident }
  have hpoly_bdeg_lt : ∀ (p : MvPolynomial (Fin (2 * n + B)) R),
      ((heavy p).filter fun μ => φ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card = 0 →
      polyBdeg blockOf (φ p) < L' := by
    intro p hp0
    have hlight : ∀ μ ∈ p.support,
        L' ≤ monoBdeg (liftedBlockOf blockOf) μ → φ (MvPolynomial.monomial μ (1 : R)) = 0 := by
      intro μ hμ hμL; by_contra hne
      have hm1 : μ ∈ heavy p := Finset.mem_filter.mpr ⟨hμ, hμL⟩
      have hm2 : μ ∈ (heavy p).filter (fun ν => φ (MvPolynomial.monomial ν (1 : R)) ≠ 0) :=
        Finset.mem_filter.mpr ⟨hm1, hne⟩
      have hpos := Finset.card_pos.mpr ⟨μ, hm2⟩
      omega
    rw [MvPolynomial.as_sum p, map_sum]
    refine lt_of_le_of_lt (polyBdeg_sum_le _ _ _) ?_
    rw [Finset.sup_lt_iff hL'_pos]; intro μ hμ
    have hsc : MvPolynomial.monomial μ (p.coeff μ) =
        p.coeff μ • MvPolynomial.monomial μ (1 : R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsc, nsLiftRestrictHom_smul]
    by_cases hμL : L' ≤ monoBdeg (liftedBlockOf blockOf) μ
    · rw [hlight μ hμ hμL, smul_zero, polyBdeg_zero]; exact hL'_pos
    · refine lt_of_le_of_lt (polyBdeg_smul_le _ _ _) ?_
      let μ' : Fin (2 * (2 * n + B)) →₀ Nat := μ.mapDomain (fun u => pcrVar u true)
      have h1 := polyBdeg_pcrLiftRestrictHom_monomial_le (R := R) blockOf ρ₀ μ'
      have hren : pcrLiftRestrictHom R blockOf ρ₀ (MvPolynomial.monomial μ' (1 : R)) =
          pcToPcrHom R n (φ (MvPolynomial.monomial μ (1 : R))) := by
        rw [pcToPcrHom_nsLiftRestrictHom]
        exact congrArg (pcrLiftRestrictHom R blockOf ρ₀) (MvPolynomial.rename_monomial _ _ _).symm
      have hb_eq : polyBdeg (blockOf ∘ pcrUnvar)
          (pcToPcrHom R n (φ (MvPolynomial.monomial μ (1 : R)))) =
          polyBdeg blockOf (φ (MvPolynomial.monomial μ (1 : R))) := by
        dsimp only [polyBdeg, pcToPcrHom]
        rw [MvPolynomial.support_rename_of_injective hpcr_inj, Finset.sup_image]
        congr 1; funext ν; dsimp only [monoBdeg, Function.comp_def]
        rw [support_mapDomain_inj _ hpcr_inj, Finset.image_image]
        congr 1; ext b; simp [Function.comp_def]
      have hμ'_bdeg : monoBdeg (liftedBlockOf blockOf ∘ pcrUnvar) μ' =
          monoBdeg (liftedBlockOf blockOf) μ := by
        dsimp only [monoBdeg, μ']
        rw [support_mapDomain_inj _ hpcr_inj, Finset.image_image]
        congr 1; ext b; simp [Function.comp_def]
      rw [hren, hb_eq, hμ'_bdeg] at h1
      exact lt_of_le_of_lt h1 (Nat.lt_of_not_le hμL)
  have hax_zero : ∀ j : Fin G.length,
      ((heavy (coeffAx j)).filter fun μ => φ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card = 0 := by
    intro j
    have hle := Finset.single_le_sum (f := fun i : Fin G.length =>
        ((heavy (coeffAx i)).filter fun μ => φ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hsum0 : (∑ i : Fin G.length,
        ((heavy (coeffAx i)).filter fun μ => φ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card) = 0 := by
      dsimp only [badCount, φ] at hbad_zero ⊢; omega
    exact Nat.eq_zero_of_le_zero (hsum0 ▸ hle)
  have hbool_zero : ∀ u : Fin (2 * n + B),
      ((heavy (π.boolPolys u)).filter fun μ => φ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card = 0 := by
    intro u
    have hle := Finset.single_le_sum (f := fun i : Fin (2 * n + B) =>
        ((heavy (π.boolPolys i)).filter fun μ => φ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have hsum0 : (∑ i : Fin (2 * n + B),
        ((heavy (π.boolPolys i)).filter fun μ => φ (MvPolynomial.monomial μ (1 : R)) ≠ 0).card) = 0 := by
      dsimp only [badCount, φ] at hbad_zero ⊢; omega
    exact Nat.eq_zero_of_le_zero (hsum0 ▸ hle)
  have hL_pos : 0 < L := by dsimp only [L'] at hL'_pos; omega
  have hπ'_bdeg : π'.bdeg blockOf < L := by
    dsimp only [AlgNSRefutation.bdeg, π']
    apply max_lt
    · rw [Finset.sup_lt_iff hL_pos]
      intro k _
      split_ifs
      · exact hL_pos
      · have hk_lt : k.val < F₀.length := by simpa using k.isLt
        have hget_ax : newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt) =
            ∑ j : Fin G.length, if tagAx j = some ⟨k.val, hk_lt⟩ then φ (coeffAx j) else 0 := by
          simp [newAxPolys]
        have hget_cl : axF₀[k.val]'k.isLt = clausePoly R (F₀[k.val]'hk_lt) := by
          simp [axF₀]
        change polyBdeg blockOf (newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt)) +
          polyBdeg blockOf (axF₀[k.val]'k.isLt) < L
        rw [hget_ax, hget_cl]
        have hsum_lt : polyBdeg blockOf
            (∑ j : Fin G.length, if tagAx j = some ⟨k.val, hk_lt⟩ then φ (coeffAx j) else 0) < L' := by
          refine lt_of_le_of_lt (polyBdeg_sum_le _ _ _) ?_
          rw [Finset.sup_lt_iff hL'_pos]
          intro j _
          split_ifs
          · exact hpoly_bdeg_lt (coeffAx j) (hax_zero j)
          · rw [polyBdeg_zero]; exact hL'_pos
        have hcl_le : polyBdeg blockOf (clausePoly R (F₀[k.val]'hk_lt)) ≤ max W 1 :=
          le_trans (polyBdeg_clausePoly_le_blockWidth blockOf _)
            (le_trans (hW _ (List.getElem_mem hk_lt)) (le_max_left _ _))
        dsimp only [L'] at hsum_lt
        omega
    · rw [Finset.sup_lt_iff hL_pos]
      intro v _
      split_ifs
      · exact hL_pos
      · have hbp_lt : polyBdeg blockOf (newBoolPolys v) < L' := by
          dsimp only [newBoolPolys]
          split_ifs
          · exact hpoly_bdeg_lt _ (hbool_zero (liftX0 v))
          · exact hpoly_bdeg_lt _ (hbool_zero (liftX1 v))
        have h1_le : 1 ≤ max W 1 := le_max_right _ _
        dsimp only [L'] at hbp_lt
        omega
  have hge := hLB π'
  omega

/-- Exponential corollary of `algNS_blockLift_size_lb`: `2 ^ ((L - max W 1) / 3) ≤ π.size` over
every `[CommRing R] [Nontrivial R]`. -/
theorem algNS_blockLift_exp_size_lb {R : Type} [CommRing R] [Nontrivial R] {n B L W : Nat}
    (blockOf : Fin n → Fin B) (F₀ : CNF n)
    (hW : ∀ c ∈ F₀, blockWidth blockOf c ≤ W)
    (hLB : ∀ π' : AlgNSRefutation R (F₀.map (clausePoly R)), L ≤ π'.bdeg blockOf)
    (π : AlgNSRefutation R ((blockLiftCNF blockOf F₀).map (clausePoly R))) :
    2 ^ ((L - max W 1) / 3) ≤ π.size :=
  two_pow_div3_le_of_four_le_mul_three (algNS_blockLift_size_lb blockOf F₀ hW hLB π)

end RandomRestrictionLowerBound

end PNP.AlgebraicBlockLifting
