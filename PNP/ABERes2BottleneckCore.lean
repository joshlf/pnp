/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SBISmallRestrictionSwitchingLemma
import PNP.ResKSwitchingAndSeparations

/-!
# `2`-DNF Resolution `Res(2)`: Restriction Closure, `2`-DNF Collapse, and Bottleneck Counting

This module isolates the structural core of the lower-bound method of Atserias, Bonet, and Esteban
(*Lower Bounds for the Weak Pigeonhole Principle and Random Formulas Beyond Resolution*,
*Information and Computation* 176(2):136–152, 2002, `doi:10.1006/inco.2002.3114`) for `2`-DNF
Resolution `Res(2)`, built on the library's `Res(k)` calculus `ResKProof k`.

The method has three parts.

1. **Restriction closure.** A partial restriction maps every `2`-DNF to a `2`-DNF, and a term
   that mentions a fixed variable either dies or loses that literal.
2. **`2`-DNF collapse.** If a set `C` of variables meets every nonempty term of a `2`-DNF `G`,
   then fixing the variables of `C` turns `G` into a disjunction of literals (a clause). Querying
   `C` and then the surviving literals gives a decision tree of height at most
   `|C| + offCover C G`, where `offCover C G` counts the literal occurrences of `G` outside `C`
   (`twoDNF_collapse`). Combined with a maximal variable-disjoint packing of terms (whose
   variables form such a `C`), this gives the matching-or-cover dichotomy
   `abe_two_dnf_dichotomy`: a `2`-DNF either contains `s` pairwise variable-disjoint terms, or it
   is computed by a decision tree of height `< 2 * s + offCover`.
3. **Bottleneck counting.** If, for every `2`-DNF line, all but a `2 ^ (-t)` fraction of the
   restrictions in a finite space make the line shallow, then a `Res(2)` refutation with fewer
   than `2 ^ t` lines leaves some restriction under which every line is shallow, and the
   decision-tree-to-width reduction of the library turns the restricted refutation into a narrow
   DAG-like Resolution refutation (`res2_bottleneck_narrow`). Contrapositively, a width lower
   bound for all restricted formulas forces `2 ^ t` lines (`res2_bottleneck_lower_bound`). The
   ABE-style instance `abe_res2_bottleneck_lower_bound` uses the dichotomy above as the shallowness
   criterion; `res2_bernoulli_narrow_reduction` is the unconditional instance for independent
   small restrictions, using the small-restriction switching lemma of the library at `k = 2`.

The module also records the position of `Res(2)` in the library's simulation order:
`DAGRes ≤_p Res(1) ≤_p Res(2) ≤_p AC⁰`-Frege, with `Res(1) <_p Res(2) <_p Res(3)` strict.

**Scope.** The counting hypothesis of `abe_res2_bottleneck_lower_bound` is not proved here for the
random-restriction distributions of the paper; concrete lower bounds for `Res(2)` are derived in the
companion modules from other library results.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace PNP.ABERes2BottleneckCore

open scoped Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BussFregePHP
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations
open PNP.SBISmallRestrictionCore
open PNP.SBISmallRestrictionSwitchingLemma
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word

/-! ## Section 1: The System `Res(2)` -/

/-- A `Res(2)` refutation of `cnf`: a `Res(k)` refutation whose lines are `2`-DNFs. -/
abbrev Res2Proof {n : Nat} (cnf : CNF n) := ResKProof 2 cnf

/-- `Res(2)` packaged as a `CNFProofSystem`, sized by total symbol count. -/
abbrev res2System : CNFProofSystem := resKSystem 2

/-- Every `Res(2)` refutation certifies unsatisfiability. -/
theorem res2_sound {n : Nat} {cnf : CNF n} (π : Res2Proof cnf) : cnf.Unsatisfiable :=
  resK_sound π

/-- Every line of a `Res(2)` refutation is a `2`-DNF. -/
theorem res2_line_isTwoDNF {n : Nat} {cnf : CNF n} (π : Res2Proof cnf) {s : ResKStep n}
    (hs : s ∈ π.steps) : isKDNF 2 s.dnf = true :=
  π.step_isKDNF hs

/-- **DAG-like Resolution embeds into `Res(2)`.** Every DAG-like Resolution refutation `δ` of
`cnf` yields a `Res(2)` refutation of symbol size at most `δ.size * (2 * |cnf| + 8 * n + 2) + 1`. -/
theorem dagRes_to_res2 {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf) :
    ∃ π : Res2Proof cnf, π.symbolSize ≤ δ.size * (2 * cnfSize cnf + 8 * n + 2) + 1 :=
  ⟨resK_embed_le (by decide : 1 ≤ 2) (dagRes_to_res1_poly δ),
    (resK_embed_le_size (by decide : 1 ≤ 2) (dagRes_to_res1_poly δ)).2 ▸
      dagRes_to_res1_poly_symbolSize δ⟩

/-- `Res(2)` `p`-simulates DAG-like Resolution. -/
theorem res2_p_simulates_dagRes : PSimulates res2System dagResSystem := by
  refine ⟨9, 2, fun {n cnf} δ => ?_⟩
  obtain ⟨π, hπ⟩ := dagRes_to_res2 (cnf := cnf) δ
  refine ⟨π, ?_⟩
  change π.symbolSize ≤ 9 * (δ.size + cnfSize cnf + n + 2) ^ 2
  have hX : δ.size * (2 * cnfSize cnf + 8 * n + 2) + 1 ≤ 9 * (δ.size + cnfSize cnf + n + 2) ^ 2 := by
    have h1 : δ.size * (2 * cnfSize cnf + 8 * n + 2) ≤
        (δ.size + cnfSize cnf + n + 2) * (8 * (δ.size + cnfSize cnf + n + 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 1 ≤ (δ.size + cnfSize cnf + n + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith [h1, h2]
  omega

/-- `Res(2)` `p`-simulates `Res(1)`, and `Res(1)` is `p`-equivalent to DAG-like Resolution. -/
theorem res2_above_res1 :
    PSimulates res2System (resKSystem 1) ∧
      PSimulates (resKSystem 1) dagResSystem ∧ PSimulates dagResSystem (resKSystem 1) :=
  ⟨resK_p_simulates_le (by decide), res1_p_simulates_dagRes, dagRes_p_simulates_res1⟩

/-- **Strict position of `Res(2)`.** `Res(1)` is strictly below `Res(2)`, and `Res(2)` is strictly
below `Res(3)`, in the `p`-simulation order. -/
theorem res2_strict_position :
    (PSimulates res2System (resKSystem 1) ∧ ¬ PSimulates (resKSystem 1) res2System) ∧
      (PSimulates (resKSystem 3) res2System ∧ ¬ PSimulates res2System (resKSystem 3)) :=
  ⟨resK_strictly_p_dominated_by_succ 1 (le_refl 1),
    resK_strictly_p_dominated_by_succ 2 (by decide)⟩

/-- **`Res(2)` inside bounded-depth Frege.** Every `Res(2)` refutation compiles into a depth-`d`
`AC⁰`-Frege refutation of size at most `200 * (|π| + |cnf| + 2) ^ 4`, for every `d ≥ 1`. -/
theorem res2_to_ac0Frege {n d : Nat} {cnf : CNF n} (hd : 1 ≤ d) (π : Res2Proof cnf) :
    ∃ π' : AC0FregeRefutation cnf d,
      π'.symbolSize ≤ 200 * (π.symbolSize + cnfSize cnf + 2) ^ 4 :=
  resK_to_ac0Frege hd π

/-! ## Section 2: Restriction Closure for `2`-DNFs -/

/-- **Restriction closure.** Restricting a `2`-DNF yields a `2`-DNF. -/
theorem twoDNF_restrict_closed {n : Nat} (ρ : PartialRes n) {F : ResKDNF n}
    (hF : isKDNF 2 F = true) : isKDNF 2 (applyResDNF ρ F) = true :=
  isKDNF_applyResDNF ρ hF

/-- Composition of restrictions: restricting by `ρ` and then by `α` agrees semantically with
restricting by `ρ` on the assignment patched by `α`. -/
theorem twoDNF_restrict_comp_eval {n : Nat} (ρ α : PartialRes n) (F : ResKDNF n)
    (a : Assignment n) :
    (applyResDNF α (applyResDNF ρ F)).eval a = F.eval (patchAssign ρ (patchAssign α a)) := by
  rw [applyResDNF_eval, applyResDNF_eval]

/-- A surviving restricted term is a sublist of the original term. -/
theorem applyResTerm_sublist {n : Nat} {ρ : PartialRes n} {t t' : ResKTerm n}
    (h : applyResTerm ρ t = some t') : t' = t.filter (fun l => !(litSatBy ρ l)) := by
  dsimp only [applyResTerm] at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- A surviving term contains no literal killed by the restriction. -/
theorem applyResTerm_not_killed {n : Nat} {ρ : PartialRes n} {t t' : ResKTerm n}
    (h : applyResTerm ρ t = some t') : ∀ l ∈ t, litKilledBy ρ l = false := by
  dsimp only [applyResTerm] at h
  split_ifs at h with hk
  intro l hl
  cases hlk : litKilledBy ρ l with
  | false => rfl
  | true => exact absurd (List.any_eq_true.mpr ⟨l, hl, hlk⟩) hk

/-- A literal whose variable is fixed and which is not killed is satisfied. -/
theorem litSatBy_of_fixed_not_killed {n : Nat} {ρ : PartialRes n} {l : Lit n}
    (hfix : ρ l.var ≠ none) (hk : litKilledBy ρ l = false) : litSatBy ρ l = true := by
  dsimp only [litKilledBy] at hk
  dsimp only [litSatBy]
  cases h : ρ l.var with
  | none => exact absurd h hfix
  | some b =>
      rw [h] at hk
      rcases l with ⟨v, (_ | _)⟩ <;> cases b <;> simp_all

/-- **Shrinking.** If a surviving term mentions a fixed variable, the restricted term is strictly
shorter. -/
theorem applyResTerm_length_lt {n : Nat} {ρ : PartialRes n} {t t' : ResKTerm n}
    (h : applyResTerm ρ t = some t') {l : Lit n} (hl : l ∈ t) (hfix : ρ l.var ≠ none) :
    t'.length < t.length := by
  rw [applyResTerm_sublist h]
  have hsat := litSatBy_of_fixed_not_killed hfix (applyResTerm_not_killed h l hl)
  exact List.length_filter_lt_length_iff_exists.mpr ⟨l, hl, by simp [hsat]⟩

/-- Every literal of a surviving restricted term has a free variable. -/
theorem applyResTerm_free {n : Nat} {ρ : PartialRes n} {t t' : ResKTerm n}
    (h : applyResTerm ρ t = some t') : ∀ l ∈ t', ρ l.var = none := by
  rw [applyResTerm_sublist h]
  intro l hl
  obtain ⟨hlt, hns⟩ := List.mem_filter.mp hl
  have hk := applyResTerm_not_killed h l hlt
  by_contra hfix
  have hsat := litSatBy_of_fixed_not_killed hfix hk
  simp [hsat] at hns

/-! ## Section 3: Linear Decision Trees for Clauses -/

/-- The linear decision tree for the disjunction of a list of literals: query the literals in
order and answer `true` at the first satisfied one. -/
def litsDT {n : Nat} : List (Lit n) → ResKDT n
  | [] => .leaf false
  | l :: ls =>
      if l.sign then .branch l.var (litsDT ls) (.leaf true)
      else .branch l.var (.leaf true) (litsDT ls)

/-- The linear decision tree has height at most the number of literals. -/
theorem litsDT_height_le {n : Nat} : ∀ ls : List (Lit n), (litsDT ls).height ≤ ls.length
  | [] => Nat.le_refl 0
  | l :: ls => by
      have ih := litsDT_height_le ls
      cases hs : l.sign <;> simp [litsDT, hs, ResKDT.height] <;> omega

/-- The linear decision tree computes the disjunction of its literals. -/
theorem litsDT_eval {n : Nat} :
    ∀ (ls : List (Lit n)) (a : Assignment n), (litsDT ls).eval a = ls.any (fun l => l.eval a)
  | [], _ => rfl
  | l :: ls, a => by
      have ih := litsDT_eval ls a
      rcases l with ⟨v, sgn⟩
      cases sgn <;> cases hv : a v <;> simp [litsDT, ResKDT.eval, Lit.eval, hv, ih]

/-- The decision tree for a DNF whose terms have at most one literal: answer `true` if the empty
term occurs, and otherwise query the literals linearly. -/
def oneDNFDT {n : Nat} (G : ResKDNF n) : ResKDT n :=
  if ([] : ResKTerm n) ∈ G then .leaf true else litsDT G.flatten

/-- The height of `oneDNFDT G` is at most the total number of literal occurrences of `G`. -/
theorem oneDNFDT_height_le {n : Nat} (G : ResKDNF n) :
    (oneDNFDT G).height ≤ G.flatten.length := by
  unfold oneDNFDT
  split_ifs
  · exact Nat.zero_le _
  · exact litsDT_height_le _

/-- On a DNF without the empty term whose terms have at most one literal, evaluation agrees with
the disjunction of all literal occurrences. -/
theorem eval_eq_flatten_any {n : Nat} (a : Assignment n) :
    ∀ G : ResKDNF n, (∀ t ∈ G, t.length ≤ 1) → ([] : ResKTerm n) ∉ G →
      G.eval a = G.flatten.any (fun l => l.eval a)
  | [], _, _ => rfl
  | t :: G, h1, hne => by
      have ih := eval_eq_flatten_any a G (fun t' ht' => h1 t' (List.mem_cons_of_mem _ ht'))
        (fun hm => hne (List.mem_cons_of_mem _ hm))
      have ht1 := h1 t List.mem_cons_self
      have htne : t ≠ [] := fun he => hne (he ▸ List.mem_cons_self)
      obtain ⟨l, ls, rfl⟩ := List.exists_cons_of_ne_nil htne
      have hls : ls = [] := by
        simp only [List.length_cons] at ht1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hls
      dsimp only [ResKDNF.eval] at ih ⊢
      simp only [List.any_cons, List.flatten_cons, List.any_append, ResKTerm.eval_singleton,
        List.any_nil, Bool.or_false]
      rw [ih]

/-- **Correctness of `oneDNFDT`.** On a DNF whose terms have at most one literal, `oneDNFDT G`
computes `G`. -/
theorem oneDNFDT_eval {n : Nat} {G : ResKDNF n} (h1 : ∀ t ∈ G, t.length ≤ 1)
    (a : Assignment n) : (oneDNFDT G).eval a = G.eval a := by
  unfold oneDNFDT
  split_ifs with hnil
  · exact ((ResKDNF.eval_eq_true_iff G a).mpr ⟨[], hnil, rfl⟩).symm
  · rw [litsDT_eval, eval_eq_flatten_any a G h1 hnil]

/-! ## Section 4: The `2`-DNF Collapse -/

/-- Query the variables of `C` (refining the restriction `σ` along the path), then decide the
restricted DNF with `oneDNFDT`. -/
def queryDT {n : Nat} (G : ResKDNF n) : List (Fin n) → PartialRes n → ResKDT n
  | [], σ => oneDNFDT (applyResDNF σ G)
  | v :: vs, σ => .branch v (queryDT G vs (setRes σ v false)) (queryDT G vs (setRes σ v true))

/-- The restriction `σ` agrees with the total assignment `a` on its fixed variables. -/
def Agrees {n : Nat} (σ : PartialRes n) (a : Assignment n) : Prop :=
  ∀ v b, σ v = some b → a v = b

/-- Patching an assignment by an agreeing restriction leaves it unchanged. -/
theorem patchAssign_of_agrees {n : Nat} {σ : PartialRes n} {a : Assignment n}
    (h : Agrees σ a) : patchAssign σ a = a := by
  funext v
  dsimp only [patchAssign]
  cases hv : σ v with
  | none => rfl
  | some b => exact (h v b hv).symm

/-- Extending an agreeing restriction by the value of `a` at `v` keeps it agreeing. -/
theorem agrees_setRes {n : Nat} {σ : PartialRes n} {a : Assignment n} (h : Agrees σ a)
    (v : Fin n) : Agrees (setRes σ v (a v)) a := by
  intro u b hu
  dsimp only [setRes] at hu
  split_ifs at hu with huv
  · subst huv; exact (Option.some.inj hu)
  · exact h u b hu

/-- `setRes σ v b` fixes `v` and every variable fixed by `σ`. -/
theorem setRes_fixed {n : Nat} (σ : PartialRes n) (v : Fin n) (b : Bool) (u : Fin n) :
    (u = v ∨ σ u ≠ none) → setRes σ v b u ≠ none := by
  intro h
  dsimp only [setRes]
  split_ifs with huv
  · simp
  · rcases h with h | h
    · exact absurd h huv
    · exact h

/-- **Correctness of `queryDT`.** If every refinement of `σ` fixing `C` leaves only terms with at
most one literal, then `queryDT G C σ` computes `G` on every assignment agreeing with `σ`. -/
theorem queryDT_eval {n : Nat} (G : ResKDNF n) :
    ∀ (C : List (Fin n)) (σ : PartialRes n) (a : Assignment n), Agrees σ a →
      (∀ σ' : PartialRes n, (∀ v ∈ C, σ' v ≠ none) → (∀ v, σ v ≠ none → σ' v ≠ none) →
        ∀ t ∈ applyResDNF σ' G, t.length ≤ 1) →
      (queryDT G C σ).eval a = G.eval a
  | [], σ, a, hag, hleaf => by
      dsimp only [queryDT]
      rw [oneDNFDT_eval (hleaf σ (fun _ h => by cases h) fun _ h => h), applyResDNF_eval,
        patchAssign_of_agrees hag]
  | v :: vs, σ, a, hag, hleaf => by
      have hrec : ∀ b : Bool, a v = b →
          (queryDT G vs (setRes σ v b)).eval a = G.eval a := by
        intro b hb
        subst hb
        refine queryDT_eval G vs _ a (agrees_setRes hag v) fun σ' hvs hext => ?_
        refine hleaf σ' (fun u hu => ?_) (fun u hu => hext u (setRes_fixed σ v _ u (Or.inr hu)))
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hext u (setRes_fixed σ u _ u (Or.inl rfl))
        · exact hvs u hu'
      dsimp only [queryDT, ResKDT.eval]
      cases hv : a v
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec false hv
      · simp only [↓reduceIte]; exact hrec true hv

/-- **Height of `queryDT`.** If every refinement of `σ` fixing `C` leaves at most `w` literal
occurrences, then `queryDT G C σ` has height at most `|C| + w`. -/
theorem queryDT_height_le {n : Nat} (G : ResKDNF n) (w : Nat) :
    ∀ (C : List (Fin n)) (σ : PartialRes n),
      (∀ σ' : PartialRes n, (∀ v ∈ C, σ' v ≠ none) → (∀ v, σ v ≠ none → σ' v ≠ none) →
        (applyResDNF σ' G).flatten.length ≤ w) →
      (queryDT G C σ).height ≤ C.length + w
  | [], σ, hleaf => by
      dsimp only [queryDT]
      exact Nat.le_trans (oneDNFDT_height_le _)
        (by simpa using hleaf σ (fun _ h => by cases h) fun _ h => h)
  | v :: vs, σ, hleaf => by
      have hrec : ∀ b : Bool, (queryDT G vs (setRes σ v b)).height ≤ vs.length + w := by
        intro b
        refine queryDT_height_le G w vs _ fun σ' hvs hext => ?_
        refine hleaf σ' (fun u hu => ?_) (fun u hu => hext u (setRes_fixed σ v _ u (Or.inr hu)))
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hext u (setRes_fixed σ u _ u (Or.inl rfl))
        · exact hvs u hu'
      dsimp only [queryDT, ResKDT.height]
      have h0 := hrec false
      have h1 := hrec true
      simp only [List.length_cons]
      omega

/-- The number of literal occurrences of `G` whose variable lies outside `C`. -/
def offCover {n : Nat} (C : List (Fin n)) (G : ResKDNF n) : Nat :=
  (G.map fun t => (t.filter fun l => decide (l.var ∉ C)).length).sum

/-- Monotonicity of filter length under implication of predicates. -/
theorem length_filter_le_of_imp {α : Type} {p q : α → Bool} :
    ∀ t : List α, (∀ x ∈ t, p x = true → q x = true) → (t.filter p).length ≤ (t.filter q).length
  | [], _ => Nat.le_refl 0
  | x :: t, h => by
      have ih := length_filter_le_of_imp t fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hx := h x List.mem_cons_self
      simp only [List.filter_cons]
      cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- If `σ'` fixes `C`, the restricted term keeps at most the literals of `t` outside `C`. -/
theorem applyResTerm_length_le_off {n : Nat} {σ' : PartialRes n} {C : List (Fin n)}
    (hfix : ∀ v ∈ C, σ' v ≠ none) {t t' : ResKTerm n} (h : applyResTerm σ' t = some t') :
    t'.length ≤ (t.filter fun l => decide (l.var ∉ C)).length := by
  rw [applyResTerm_sublist h]
  refine length_filter_le_of_imp t fun l hl hns => ?_
  have hk := applyResTerm_not_killed h l hl
  simp only [decide_eq_true_eq]
  intro hC
  have hsat := litSatBy_of_fixed_not_killed (hfix l.var hC) hk
  simp [hsat] at hns

/-- If `σ'` fixes `C`, the restricted DNF has at most `offCover C G` literal occurrences. -/
theorem flatten_length_le_offCover {n : Nat} {σ' : PartialRes n} {C : List (Fin n)}
    (hfix : ∀ v ∈ C, σ' v ≠ none) :
    ∀ G : ResKDNF n, (applyResDNF σ' G).flatten.length ≤ offCover C G
  | [] => Nat.le_refl 0
  | t :: G => by
      have ih := flatten_length_le_offCover hfix G
      dsimp only [applyResDNF, offCover] at ih ⊢
      rw [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases h : applyResTerm σ' t with
      | none => simp only; omega
      | some t' =>
          simp only [List.flatten_cons, List.length_append]
          have := applyResTerm_length_le_off hfix h
          omega

/-- If `C` meets every nonempty term of a `2`-DNF `G` and `σ'` fixes `C`, every restricted term
has at most one literal. -/
theorem restricted_terms_short {n : Nat} {G : ResKDNF n} (hG : isKDNF 2 G = true)
    {C : List (Fin n)} (hC : ∀ t ∈ G, t ≠ [] → ∃ l ∈ t, l.var ∈ C) {σ' : PartialRes n}
    (hfix : ∀ v ∈ C, σ' v ≠ none) : ∀ t' ∈ applyResDNF σ' G, t'.length ≤ 1 := by
  intro t' ht'
  obtain ⟨t, ht, hmap⟩ := List.mem_filterMap.mp ht'
  have h2 := isKDNF_eq_true_iff.mp hG t ht
  by_cases hne : t = []
  · subst hne
    rw [applyResTerm_sublist hmap]
    simp
  · obtain ⟨l, hl, hlC⟩ := hC t ht hne
    have := applyResTerm_length_lt hmap hl (hfix l.var hlC)
    omega

/-- **`2`-DNF collapse.** If the variable list `C` meets every nonempty term of the `2`-DNF `G`,
then `G` is computed by a decision tree of height at most `|C| + offCover C G`: query `C`, after
which `G` is a clause on the remaining variables. -/
theorem twoDNF_collapse {n : Nat} {G : ResKDNF n} (hG : isKDNF 2 G = true) (C : List (Fin n))
    (hC : ∀ t ∈ G, t ≠ [] → ∃ l ∈ t, l.var ∈ C) :
    ∃ T : ResKDT n, T.height ≤ C.length + offCover C G ∧ ∀ a : Assignment n, T.eval a = G.eval a :=
  ⟨queryDT G C (fun _ => none),
    queryDT_height_le G _ C _ fun _ hfix _ => flatten_length_le_offCover hfix G,
    fun a => queryDT_eval G C _ a (fun _ _ h => by cases h)
      fun _ hfix _ => restricted_terms_short hG hC hfix⟩

/-! ## Section 5: The Matching-or-Cover Dichotomy -/

/-- **Matching-or-cover dichotomy for `2`-DNFs.** For every `2`-DNF `G` and every `s`, either
the consistent part of `G` contains `s` pairwise variable-disjoint terms, or there is a variable
list `C` with `|C| < 2 * s` meeting every nonempty consistent term, and `G` is computed by a
decision tree of height at most `|C| + offCover C (consistentPart G)`. -/
theorem abe_two_dnf_dichotomy {n : Nat} {G : ResKDNF n} (hG : isKDNF 2 G = true) (s : Nat) :
    (s ≤ (greedyDisjoint (consistentPart G)).length ∧
        PairwiseVarDisjoint (greedyDisjoint (consistentPart G)) ∧
        ∀ t ∈ greedyDisjoint (consistentPart G), t ∈ G ∧ TermConsistent t) ∨
      ∃ C : List (Fin n), C.length < 2 * s ∧
        (∀ t ∈ G, TermConsistent t → t ≠ [] → ∃ l ∈ t, l.var ∈ C) ∧
        ∃ T : ResKDT n, T.height ≤ C.length + offCover C (consistentPart G) ∧
          ∀ a : Assignment n, T.eval a = G.eval a := by
  have hGc : isKDNF 2 (consistentPart G) = true := isKDNF_consistentPart hG
  by_cases hs : s ≤ (greedyDisjoint (consistentPart G)).length
  · obtain ⟨hpw, _⟩ := greedyDisjoint_pairwise (consistentPart G)
    exact Or.inl ⟨hs, hpw, fun t ht => mem_consistentPart.mp (greedyDisjoint_subset ht)⟩
  · right
    obtain ⟨hlen, hcov⟩ := sbi_small_cover (consistentPart G) hGc
    refine ⟨termVarList (greedyDisjoint (consistentPart G)), by omega,
      fun t ht hct hne => hcov t (mem_consistentPart.mpr ⟨ht, hct⟩) hct hne, ?_⟩
    obtain ⟨T, hT, hTe⟩ := twoDNF_collapse hGc (termVarList (greedyDisjoint (consistentPart G)))
      fun t ht hne => hcov t ht (mem_consistentPart.mp ht).2 hne
    exact ⟨T, hT, fun a => (hTe a).trans (consistentPart_eval G a)⟩

/-- The consistent part of the restriction of the line `φ` by `ρ`. -/
noncomputable def abeCore {n : Nat} (φ : ResKDNF n) (ρ : PartialRes n) : ResKDNF n :=
  consistentPart (applyResDNF ρ φ)

/-- The greedy variable-disjoint packing of `abeCore φ ρ`. -/
noncomputable def abeMatch {n : Nat} (φ : ResKDNF n) (ρ : PartialRes n) : List (ResKTerm n) :=
  greedyDisjoint (abeCore φ ρ)

/-- The variables of `abeMatch φ ρ`, which meet every nonempty term of `abeCore φ ρ`. -/
noncomputable def abeCover {n : Nat} (φ : ResKDNF n) (ρ : PartialRes n) : List (Fin n) :=
  termVarList (abeMatch φ ρ)

/-- **ABE good event.** Under `ρ`, the line `φ` has a packing of fewer than `s` pairwise
variable-disjoint terms, and at most `w` literal occurrences outside the cover. -/
def AbeGood {n : Nat} (s w : Nat) (φ : ResKDNF n) (ρ : PartialRes n) : Prop :=
  (abeMatch φ ρ).length < s ∧ offCover (abeCover φ ρ) (abeCore φ ρ) ≤ w

/-- **Good lines are shallow.** If `φ` is a `2`-DNF and `AbeGood s w φ ρ` holds, then the
restriction of `φ` by `ρ` is computed by a decision tree of height at most `2 * s + w`. -/
theorem abeGood_representable {n : Nat} {s w : Nat} {φ : ResKDNF n} {ρ : PartialRes n}
    (hφ : isKDNF 2 φ = true) (hg : AbeGood s w φ ρ) : RepresentableBy φ ρ (2 * s + w) := by
  have hG : isKDNF 2 (abeCore φ ρ) = true :=
    isKDNF_consistentPart (isKDNF_applyResDNF ρ hφ)
  obtain ⟨hlen, hcov⟩ := sbi_small_cover (abeCore φ ρ) hG
  obtain ⟨T, hT, hTe⟩ := twoDNF_collapse hG (abeCover φ ρ)
    fun t ht hne => hcov t ht (mem_consistentPart.mp ht).2 hne
  refine ⟨T, ?_, fun a => (hTe a).trans (consistentPart_eval _ a)⟩
  have h1 : (abeCover φ ρ).length ≤ 2 * (abeMatch φ ρ).length := hlen
  have h2 := hg.1
  have h3 := hg.2
  omega

/-- **Killing.** If `ρ` satisfies every literal of some term of `φ`, the restricted line is the
constant `true` (a decision tree of height `0`). -/
theorem twoDNF_killed {n : Nat} {φ : ResKDNF n} {ρ : PartialRes n} {t : ResKTerm n}
    (ht : t ∈ φ) (hsat : termSatBy ρ t) : RepresentableBy φ ρ 0 :=
  representableBy_zero_of_termSatBy ht hsat

/-! ## Section 6: Bottleneck Counting -/

/-- Union bound in multiplicative form: if each of the events indexed by `A` has count at most a
`2 ^ (-t)` fraction of the space, their union has count times `2 ^ t` at most `|A|` times the
size of the space. -/
theorem sum_cnt_mul_le {ι α : Type} [Fintype ι] (P : α → ι → Prop) (t : Nat)
    (h : ∀ a, cnt (P a) * 2 ^ t ≤ Fintype.card ι) :
    ∀ A : List α, (A.map fun a => cnt (P a)).sum * 2 ^ t ≤ A.length * Fintype.card ι
  | [] => by simp
  | a :: A => by
      have ih := sum_cnt_mul_le P t h A
      have ha := h a
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
      omega

/-- **Bottleneck counting for `Res(2)`.** Let `R` be a nonempty finite restriction space, and let
`Fail φ i` be an event outside of which the `2`-DNF `φ` restricted by `R i` has a decision tree of
height at most `h`. If each `Fail φ` has count at most a `2 ^ (-t)` fraction of the space and the
refutation has fewer than `2 ^ t` lines, then for some restriction `R i` the restricted formula has
a DAG-like Resolution refutation of width at most `max (cnfWidth (R i cnf)) (3 * h)`. -/
theorem res2_bottleneck_narrow {n : Nat} {cnf : CNF n} (π : Res2Proof cnf) {ι : Type}
    [Fintype ι] (R : ι → PartialRes n) (h t : Nat) (Fail : ResKDNF n → ι → Prop)
    (hfail : ∀ φ i, isKDNF 2 φ = true → ¬ Fail φ i → RepresentableBy φ (R i) h)
    (hcount : ∀ φ, isKDNF 2 φ = true → cnt (Fail φ) * 2 ^ t ≤ Fintype.card ι)
    (hne : 0 < Fintype.card ι) (hsmall : π.lineCount < 2 ^ t) :
    ∃ i, ∃ δ : DAGResProof (applyResCNF (R i) cnf),
      δ.width ≤ max (cnfWidth (applyResCNF (R i) cnf)) (3 * h) := by
  let P : ResKStep n → ι → Prop := fun s i => Fail s.dnf i
  have hP : ∀ s ∈ π.steps, cnt (P s) * 2 ^ t ≤ Fintype.card ι :=
    fun s hs => hcount s.dnf (res2_line_isTwoDNF π hs)
  have hsum : (π.steps.map fun s => cnt (P s)).sum * 2 ^ t ≤ π.steps.length * Fintype.card ι := by
    have key : ∀ A : List (ResKStep n), (∀ s ∈ A, s ∈ π.steps) →
        (A.map fun s => cnt (P s)).sum * 2 ^ t ≤ A.length * Fintype.card ι := by
      intro A
      induction A with
      | nil => intro _; simp
      | cons a A ih =>
          intro hA
          have h1 := ih fun s hs => hA s (List.mem_cons_of_mem _ hs)
          have h2 := hP a (hA a List.mem_cons_self)
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
          omega
    exact key π.steps fun _ h => h
  have hunion := cnt_exists_le_sum P π.steps
  have hlt : cnt (fun i => ∃ s ∈ π.steps, P s i) < Fintype.card ι := by
    have hpow : 0 < 2 ^ t := Nat.two_pow_pos t
    have h1 : cnt (fun i => ∃ s ∈ π.steps, P s i) * 2 ^ t ≤ π.steps.length * Fintype.card ι :=
      Nat.le_trans (Nat.mul_le_mul_right _ hunion) hsum
    have h2 : π.steps.length * Fintype.card ι < 2 ^ t * Fintype.card ι :=
      Nat.mul_lt_mul_of_pos_right hsmall hne
    by_contra hge
    have h3 : Fintype.card ι * 2 ^ t ≤ cnt (fun i => ∃ s ∈ π.steps, P s i) * 2 ^ t :=
      Nat.mul_le_mul_right _ (Nat.le_of_not_lt hge)
    rw [Nat.mul_comm (Fintype.card ι)] at h3
    omega
  obtain ⟨i, hi⟩ := exists_not_of_cnt_lt hlt
  refine ⟨i, resK_dt_height_to_dagRes_width (R i) h π fun s hs => ?_⟩
  exact hfail s.dnf i (res2_line_isTwoDNF π hs) fun hf => hi ⟨s, hs, hf⟩

/-- **Bottleneck lower bound for `Res(2)`.** Under the hypotheses of `res2_bottleneck_narrow`, if
for every restriction `R i` every DAG-like Resolution refutation of the restricted formula has width
above `max (cnfWidth (R i cnf)) (3 * h)`, then every `Res(2)` refutation has at least `2 ^ t` lines
and more than `2 ^ t` symbols. -/
theorem res2_bottleneck_lower_bound {n : Nat} {cnf : CNF n} (π : Res2Proof cnf) {ι : Type}
    [Fintype ι] (R : ι → PartialRes n) (h t : Nat) (Fail : ResKDNF n → ι → Prop)
    (hfail : ∀ φ i, isKDNF 2 φ = true → ¬ Fail φ i → RepresentableBy φ (R i) h)
    (hcount : ∀ φ, isKDNF 2 φ = true → cnt (Fail φ) * 2 ^ t ≤ Fintype.card ι)
    (hne : 0 < Fintype.card ι)
    (hwide : ∀ i, ∀ δ : DAGResProof (applyResCNF (R i) cnf),
      max (cnfWidth (applyResCNF (R i) cnf)) (3 * h) < δ.width) :
    2 ^ t ≤ π.lineCount ∧ 2 ^ t < π.symbolSize := by
  have hlines : 2 ^ t ≤ π.lineCount := by
    by_contra hlt
    obtain ⟨i, δ, hδ⟩ := res2_bottleneck_narrow π R h t Fail hfail hcount hne (Nat.lt_of_not_le hlt)
    exact absurd (hwide i δ) (Nat.not_lt_of_le hδ)
  exact ⟨hlines, Nat.lt_of_le_of_lt hlines π.lineCount_lt_symbolSize⟩

/-- **ABE bottleneck lower bound.** If, for every `2`-DNF `φ`, the event `¬ AbeGood s w φ (R i)`
(a packing of at least `s` disjoint terms survives, or more than `w` literal occurrences lie outside
the cover) has count at most a `2 ^ (-t)` fraction of the restriction space, and every restricted
formula requires DAG-like Resolution width above `max (cnfWidth (R i cnf)) (3 * (2 * s + w))`,
then every `Res(2)` refutation has at least `2 ^ t` lines. -/
theorem abe_res2_bottleneck_lower_bound {n : Nat} {cnf : CNF n} (π : Res2Proof cnf) {ι : Type}
    [Fintype ι] (R : ι → PartialRes n) (s w t : Nat)
    (hcount : ∀ φ, isKDNF 2 φ = true → cnt (fun i => ¬ AbeGood s w φ (R i)) * 2 ^ t ≤
      Fintype.card ι)
    (hne : 0 < Fintype.card ι)
    (hwide : ∀ i, ∀ δ : DAGResProof (applyResCNF (R i) cnf),
      max (cnfWidth (applyResCNF (R i) cnf)) (3 * (2 * s + w)) < δ.width) :
    2 ^ t ≤ π.lineCount ∧ 2 ^ t < π.symbolSize :=
  res2_bottleneck_lower_bound π R (2 * s + w) t (fun φ i => ¬ AbeGood s w φ (R i))
    (fun _ _ hφ hg => abeGood_representable hφ (not_not.mp hg)) hcount hne hwide

/-! ## Section 7: The Unconditional Instance for Independent Small Restrictions -/

/-- Independent small restrictions (each variable fixed to each sign with probability `b / W`)
are regular for `2`-term packings with ratio `(W ^ 2 - b ^ 2) / W ^ 2`. -/
theorem bernoulli_twoRegular (n W b : Nat) (hb : 2 * b ≤ W) (hW : 0 < W) :
    SBIRegular (bernoulliRes n W b) 2 (W ^ 2 - b ^ 2) (W ^ 2) :=
  bernoulli_sbiRegular n W b 2 hb hW

/-- **Matching kill for `2`-DNFs.** Under a regular space for `2`-terms with ratio `num / den`, if
the consistent part of the `2`-DNF `φ` has a packing of at least `m` disjoint terms, then at most a
`(num / den) ^ m` fraction of the restrictions fails to make `φ` the constant `true`. -/
theorem twoDNF_matching_kill {n num den : Nat} {ι : Type} [Fintype ι] {R : ι → PartialRes n}
    (hreg : SBIRegular R 2 num den) (φ : ResKDNF n) (hφ : isKDNF 2 φ = true) (m : Nat)
    (hm : m ≤ (greedyDisjoint (consistentPart φ)).length) :
    cnt (fun i => sbiFail φ 0 (R i)) * den ^ m ≤ num ^ m * Fintype.card ι :=
  sbi_covering_number_lemma hreg φ hφ m hm 0

/-- **`2`-DNF switching under regular spaces.** If `num ^ c * 2 ≤ den ^ c`, at most a `2 ^ (-s)`
fraction of a regular space for `2`-terms leaves a `2`-DNF without a decision tree of height
`sbiHeight c 2 s < (1 + 2 * c) ^ 2 * (s + 1)`. -/
theorem twoDNF_switching {n num den c : Nat} {ι : Type} [Fintype ι] {R : ι → PartialRes n}
    (hreg : SBIRegular R 2 num den) (hc : num ^ c * 2 ≤ den ^ c) (φ : ResKDNF n)
    (hφ : isKDNF 2 φ = true) (s : Nat) :
    cnt (fun i => sbiFail φ (sbiHeight c 2 s) (R i)) * 2 ^ s ≤ Fintype.card ι ∧
      sbiHeight c 2 s < (1 + 2 * c) ^ 2 * (s + 1) :=
  ⟨by rw [Nat.mul_comm]; exact sbi_switching_lemma hreg hc φ hφ s, sbiHeight_lt c 2 s⟩

/-- **Unconditional narrow-width reduction for `Res(2)`.** For a regular space for `2`-terms with
`num ^ c * 2 ≤ den ^ c`, every `Res(2)` refutation with fewer than `2 ^ s` lines leaves a
restriction under which the restricted formula has a DAG-like Resolution refutation of width at
most `max (cnfWidth (R i cnf)) (3 * sbiHeight c 2 s)`. -/
theorem res2_regular_narrow_reduction {n num den c : Nat} {ι : Type} [Fintype ι]
    {R : ι → PartialRes n} (hreg : SBIRegular R 2 num den) (hc : num ^ c * 2 ≤ den ^ c)
    (hne : 0 < Fintype.card ι) {cnf : CNF n} (π : Res2Proof cnf) (s : Nat)
    (hsmall : π.lineCount < 2 ^ s) :
    ∃ i, ∃ δ : DAGResProof (applyResCNF (R i) cnf),
      δ.width ≤ max (cnfWidth (applyResCNF (R i) cnf)) (3 * sbiHeight c 2 s) :=
  res2_bottleneck_narrow π R (sbiHeight c 2 s) s (fun φ i => sbiFail φ (sbiHeight c 2 s) (R i))
    (fun _ _ _ hf => not_not.mp hf) (fun φ hφ => (twoDNF_switching hreg hc φ hφ s).1) hne hsmall

/-- **Independent small restrictions.** The narrow-width reduction for the independent space
`bernoulliRes n W b` with `2 * b ≤ W`, `0 < W`, and `(W ^ 2 - b ^ 2) ^ c * 2 ≤ (W ^ 2) ^ c`. -/
theorem res2_bernoulli_narrow_reduction {n W b c : Nat} (hb : 2 * b ≤ W) (hW : 0 < W)
    (hc : (W ^ 2 - b ^ 2) ^ c * 2 ≤ (W ^ 2) ^ c) {cnf : CNF n} (π : Res2Proof cnf) (s : Nat)
    (hsmall : π.lineCount < 2 ^ s) :
    ∃ f : Fin n → Fin W, ∃ δ : DAGResProof (applyResCNF (bernoulliRes n W b f) cnf),
      δ.width ≤ max (cnfWidth (applyResCNF (bernoulliRes n W b f) cnf)) (3 * sbiHeight c 2 s) := by
  have hne : 0 < Fintype.card (Fin n → Fin W) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_pos hW
  exact res2_regular_narrow_reduction (bernoulli_twoRegular n W b hb hW) hc hne π s hsmall

/-! ## Section 8: Core Summary -/

/-- **Core summary.** The restriction closure, the `2`-DNF collapse, the matching-or-cover
dichotomy, and the ABE bottleneck lower bound, in one statement. -/
theorem abe_res2_core_summary :
    (∀ (n : Nat) (ρ : PartialRes n) (F : ResKDNF n), isKDNF 2 F = true →
      isKDNF 2 (applyResDNF ρ F) = true) ∧
    (∀ (n : Nat) (G : ResKDNF n) (C : List (Fin n)), isKDNF 2 G = true →
      (∀ t ∈ G, t ≠ [] → ∃ l ∈ t, l.var ∈ C) →
      ∃ T : ResKDT n, T.height ≤ C.length + offCover C G ∧ ∀ a, T.eval a = G.eval a) ∧
    (∀ (n s w : Nat) (φ : ResKDNF n) (ρ : PartialRes n), isKDNF 2 φ = true →
      AbeGood s w φ ρ → RepresentableBy φ ρ (2 * s + w)) ∧
    (∀ (n : Nat) (cnf : CNF n) (π : Res2Proof cnf) (ι : Type) [Fintype ι]
      (R : ι → PartialRes n) (s w t : Nat),
      (∀ φ, isKDNF 2 φ = true → cnt (fun i => ¬ AbeGood s w φ (R i)) * 2 ^ t ≤
        Fintype.card ι) →
      0 < Fintype.card ι →
      (∀ i, ∀ δ : DAGResProof (applyResCNF (R i) cnf),
        max (cnfWidth (applyResCNF (R i) cnf)) (3 * (2 * s + w)) < δ.width) →
      2 ^ t ≤ π.lineCount) ∧
    PSimulates res2System dagResSystem ∧
    (PSimulates (resKSystem 3) res2System ∧ ¬ PSimulates res2System (resKSystem 3)) :=
  ⟨fun _ ρ _ hF => twoDNF_restrict_closed ρ hF,
    fun _ _ C hG hC => twoDNF_collapse hG C hC,
    fun _ _ _ _ _ hφ hg => abeGood_representable hφ hg,
    fun _ _ π _ _ R s w t hcount hne hwide =>
      (abe_res2_bottleneck_lower_bound π R s w t hcount hne hwide).1,
    res2_p_simulates_dagRes, res2_strict_position.2⟩

end PNP.ABERes2BottleneckCore
