/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.AC0FregePHPSwitchingCore
import PNP.ParisWilkieAC0FregeCore

/-!
# Iterated PHP-Switching Depth Collapse, `k`-Evaluations, and `AC⁰`-Frege `PHP` Size Lower Bound

Builds directly on `PNP.AC0FregePHPSwitchingCore` (the Razborov-encoding PHP-Switching Lemma) and
`PNP.ParisWilkieAC0FregeCore` (the concrete pure `AC⁰`-Frege sequent calculus `AC0FregeDerivation` /
`AC0FregeRefutation` over XOR-free `AC02Formula`s) to establish the Krajíček–Pudlák–Woods (1995) /
Pitassi–Beame–Impagliazzo (1993) exponential lower bound for constant-depth `AC⁰`-Frege refutations
of `PHP(n + 1, n)`:

1. **Residual-Graph Lifting (`exists_good_extension_for_family`):**
   - For any partial matching `ρ₀ : PMatch n` leaving `m := n - ρ₀.size` free holes and `m + 1` free
     pigeons, constructs canonical order-preserving bijections `embP ρ₀ : Fin (m + 1) → Fin (n + 1)`
     and `embH ρ₀ : Fin m → Fin n` onto the residual free pigeons and free holes, along with pushing
     (`pushPMatch`) and pulling (`pullTerm`, `pullDNF`) of partial matchings and DNFs.
   - Proves exact canonical-tree height invariance `canonPHPTree_push_height` and lifts
     `exists_good_matching_for_family` to `exists_good_extension_for_family` over any base `ρ₀`.

2. **Iterated Depth Collapse (`iterated_php_switching_collapse`) & Total `k`-Evaluations (`kevalTree`):**
   - Represents every derived sequent `S = (Γ ⇒ Δ)` as a single depth-`(d + 1)` disjunction
     `seqFormula S := .orList (S.lhs.map .neg ++ S.rhs)` inside the subformula closure
     `proofClosure π` of size `< 2 * π.symbolSize`.
   - Defines a backwards shrinkage tower `towerSize d s r` (`m_D = 8 * s`, `m_{r - 1} = 64 * s * m_r ^ 4`)
     with exact integer upper bound `towerSize_zero_le : towerSize d s 0 ≤ (64 * s) ^ (5 ^ (d + 1))`.
   - Constructs by iterated application of `exists_good_extension_for_family` a monotone chain
     `ρ : Nat → PMatch n` leaving `8 * s` free holes at level `d + 1` such that every formula
     `φ ∈ proofClosure π` has `(kevalTree ρ φ).height ≤ 2 * s`.

3. **Soundness of `k`-Evaluations over `AC0FregeDerivation` (`keval_sound_for_ac0Frege`) & Size Bound:**
   - Proves local preservation of `(kevalTree ρ (seqFormula S)).allTrue (ρ (d + 1))` across all twelve
     rules of `AC0FregeStep` (`ax`, `hyp` on `phpCNF n`, `constFalseL`, `constTrueR`, `struct`, `cut`,
     `negL`, `negR`, `andL`, `andR`, `orL`, `orR`), refining at most three trees of height `≤ 2 * s`
     (total extension `≤ 6 * s + 1 ≤ 8 * s`) per inference step.
   - Derives a contradiction at the empty sequent `⟨[], []⟩` (whose `kevalTree` is `PHPTree.leaf false`),
     yielding the parametric exponential lower bound `ac0Frege_php_size_lower_bound_of_param`:
     whenever `2 ≤ s` and `(64 * s) ^ (5 ^ (d + 1)) ≤ n`, every `π : AC0FregeRefutation (phpCNF n) d`
     satisfies `2 ^ (s - 1) ≤ π.symbolSize`.
-/

namespace PNP.AC0FregePHPKEval

open PNP.AC0FregePHPSwitching
open PNP.AC02FregeWRPBarrier
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.ParisWilkieAC0FregeIndependence hiding Word

/-! ## Section 1: Residual-Graph Embeddings & Lifting of the PHP-Switching Lemma -/

private theorem foldl_max_le_iff {α : Type} (f : α → Nat) (l : List α) (init b : Nat) :
    l.foldl (fun acc y => max acc (f y)) init ≤ b ↔ init ≤ b ∧ ∀ x ∈ l, f x ≤ b := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨hm, hall⟩
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right _ _) hm
      · exact hall x hrest
    · rintro ⟨hi, hall⟩
      exact ⟨Nat.max_le.mpr ⟨hi, hall y List.mem_cons_self⟩,
        fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩

private theorem foldl_max_le_of_mem {α : Type} (f : α → Nat) (l : List α) (init : Nat)
    {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) init :=
  ((foldl_max_le_iff f l init _).mp (Nat.le_refl _)).2 x hx

private theorem foldl_max_eq_of_corresp {n m : Nat} (f : Fin n → Nat) (g : Fin m → Nat)
    (hf : ∀ j : Fin n, (∃ l : Fin m, f j = g l) ∨ f j = 0)
    (hg : ∀ l : Fin m, (∃ j : Fin n, g l = f j) ∨ g l = 0) :
    (List.finRange n).foldl (fun acc j => max acc (f j)) 0 =
      (List.finRange m).foldl (fun acc l => max acc (g l)) 0 := by
  apply Nat.le_antisymm
  · refine (foldl_max_le_iff f (List.finRange n) 0 _).mpr ⟨Nat.zero_le _, fun j _ => ?_⟩
    rcases hf j with ⟨l, hfl⟩ | hf0
    · rw [hfl]; exact foldl_max_le_of_mem g (List.finRange m) 0 (List.mem_finRange l)
    · rw [hf0]; exact Nat.zero_le _
  · refine (foldl_max_le_iff g (List.finRange m) 0 _).mpr ⟨Nat.zero_le _, fun l _ => ?_⟩
    rcases hg l with ⟨j, hgj⟩ | hg0
    · rw [hgj]; exact foldl_max_le_of_mem f (List.finRange n) 0 (List.mem_finRange j)
    · rw [hg0]; exact Nat.zero_le _

private theorem filterMap_filter_eq {α β : Type} (l : List α) (q : α → Bool) (p : α → Option β)
    (hnone : ∀ x, q x = false → p x = none) :
    (l.filter q).filterMap p = l.filterMap p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.filterMap_cons]
    cases hqx : q x with
    | true => simp only [↓reduceIte, List.filterMap_cons, ih]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, hnone x hqx, ih]

/-- Canonical order-preserving embedding of residual free pigeons into `Fin (n + 1)`. -/
def embP {n : Nat} (ρ₀ : PMatch n) (k : Fin (n - ρ₀.size + 1)) : Fin (n + 1) :=
  ρ₀.freePigeons[k.val]'(by rw [ρ₀.freePigeons_length]; have := ρ₀.size_le; omega)

/-- Canonical order-preserving embedding of residual free holes into `Fin n`. -/
def embH {n : Nat} (ρ₀ : PMatch n) (k : Fin (n - ρ₀.size)) : Fin n :=
  ρ₀.freeHoles[k.val]'(by rw [ρ₀.freeHoles_length]; exact k.isLt)

/-- Every embedded residual pigeon `embP ρ₀ k` is unmatched in `ρ₀`. -/
theorem embP_free {n : Nat} (ρ₀ : PMatch n) (k : Fin (n - ρ₀.size + 1)) :
    ρ₀.toFun (embP ρ₀ k) = none :=
  (ρ₀.mem_freePigeons_iff _).mp (List.getElem_mem _)

/-- Every embedded residual hole `embH ρ₀ k` is unmatched in `ρ₀`. -/
theorem embH_free {n : Nat} (ρ₀ : PMatch n) (k : Fin (n - ρ₀.size)) :
    ρ₀.holeOwner (embH ρ₀ k) = none :=
  (ρ₀.mem_freeHoles_iff _).mp (List.getElem_mem _)

/-- Injectivity of the residual pigeon embedding `embP ρ₀`. -/
theorem embP_inj {n : Nat} (ρ₀ : PMatch n) {k₁ k₂ : Fin (n - ρ₀.size + 1)}
    (h : embP ρ₀ k₁ = embP ρ₀ k₂) : k₁ = k₂ := by
  dsimp only [embP] at h
  have hnd : ρ₀.freePigeons.Nodup := (List.nodup_finRange (n + 1)).filter _
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)

/-- Injectivity of the residual hole embedding `embH ρ₀`. -/
theorem embH_inj {n : Nat} (ρ₀ : PMatch n) {k₁ k₂ : Fin (n - ρ₀.size)}
    (h : embH ρ₀ k₁ = embH ρ₀ k₂) : k₁ = k₂ := by
  dsimp only [embH] at h
  have hnd : ρ₀.freeHoles.Nodup := (List.nodup_finRange n).filter _
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)

/-- Partial inverse of `embP ρ₀` mapping each free pigeon of `ρ₀` to its residual index. -/
def invP {n : Nat} (ρ₀ : PMatch n) (i : Fin (n + 1)) : Option (Fin (n - ρ₀.size + 1)) :=
  if h : i ∈ ρ₀.freePigeons then
    some ⟨findIdxOf i ρ₀.freePigeons, by
      have hlt := findIdxOf_lt h
      rw [ρ₀.freePigeons_length] at hlt; have := ρ₀.size_le; omega⟩
  else none

/-- Partial inverse of `embH ρ₀` mapping each free hole of `ρ₀` to its residual index. -/
def invH {n : Nat} (ρ₀ : PMatch n) (j : Fin n) : Option (Fin (n - ρ₀.size)) :=
  if h : j ∈ ρ₀.freeHoles then
    some ⟨findIdxOf j ρ₀.freeHoles, by
      have hlt := findIdxOf_lt h
      rw [ρ₀.freeHoles_length] at hlt; exact hlt⟩
  else none

/-- Left inverse law: `invP ρ₀ (embP ρ₀ k) = some k`. -/
theorem invP_embP {n : Nat} (ρ₀ : PMatch n) (k : Fin (n - ρ₀.size + 1)) :
    invP ρ₀ (embP ρ₀ k) = some k := by
  have hmem : embP ρ₀ k ∈ ρ₀.freePigeons := List.getElem_mem _
  dsimp only [invP]
  simp only [hmem, ↓reduceDIte, Option.some.injEq]
  apply embP_inj ρ₀
  dsimp only [embP]
  exact getElem_findIdxOf hmem

/-- Left inverse law: `invH ρ₀ (embH ρ₀ k) = some k`. -/
theorem invH_embH {n : Nat} (ρ₀ : PMatch n) (k : Fin (n - ρ₀.size)) :
    invH ρ₀ (embH ρ₀ k) = some k := by
  have hmem : embH ρ₀ k ∈ ρ₀.freeHoles := List.getElem_mem _
  dsimp only [invH]
  simp only [hmem, ↓reduceDIte, Option.some.injEq]
  apply embH_inj ρ₀
  dsimp only [embH]
  exact getElem_findIdxOf hmem

/-- Right inverse characterization for `invP`: `invP ρ₀ i = some k ↔ embP ρ₀ k = i`. -/
theorem invP_eq_some_iff {n : Nat} (ρ₀ : PMatch n) (i : Fin (n + 1))
    (k : Fin (n - ρ₀.size + 1)) :
    invP ρ₀ i = some k ↔ embP ρ₀ k = i := by
  constructor
  · intro h
    dsimp only [invP] at h
    by_cases hm : i ∈ ρ₀.freePigeons
    · simp only [hm, ↓reduceDIte, Option.some.injEq] at h
      subst h; exact getElem_findIdxOf hm
    · simp only [hm, ↓reduceDIte] at h; cases h
  · intro h; subst h; exact invP_embP ρ₀ k

/-- Right inverse characterization for `invH`: `invH ρ₀ j = some k ↔ embH ρ₀ k = j`. -/
theorem invH_eq_some_iff {n : Nat} (ρ₀ : PMatch n) (j : Fin n) (k : Fin (n - ρ₀.size)) :
    invH ρ₀ j = some k ↔ embH ρ₀ k = j := by
  constructor
  · intro h
    dsimp only [invH] at h
    by_cases hm : j ∈ ρ₀.freeHoles
    · simp only [hm, ↓reduceDIte, Option.some.injEq] at h
      subst h; exact getElem_findIdxOf hm
    · simp only [hm, ↓reduceDIte] at h; cases h
  · intro h; subst h; exact invH_embH ρ₀ k

/-- Surjectivity of `embP ρ₀` onto free pigeons of `ρ₀`. -/
theorem exists_embP_of_free {n : Nat} (ρ₀ : PMatch n) {i : Fin (n + 1)} (hi : ρ₀.toFun i = none) :
    ∃ k : Fin (n - ρ₀.size + 1), embP ρ₀ k = i := by
  have hm : i ∈ ρ₀.freePigeons := (ρ₀.mem_freePigeons_iff i).mpr hi
  refine ⟨⟨findIdxOf i ρ₀.freePigeons, ?_⟩, getElem_findIdxOf hm⟩
  have hlt := findIdxOf_lt hm; rw [ρ₀.freePigeons_length] at hlt; have := ρ₀.size_le; omega

/-- Surjectivity of `embH ρ₀` onto free holes of `ρ₀`. -/
theorem exists_embH_of_free {n : Nat} (ρ₀ : PMatch n) {j : Fin n} (hj : ρ₀.holeOwner j = none) :
    ∃ k : Fin (n - ρ₀.size), embH ρ₀ k = j := by
  have hm : j ∈ ρ₀.freeHoles := (ρ₀.mem_freeHoles_iff j).mpr hj
  refine ⟨⟨findIdxOf j ρ₀.freeHoles, ?_⟩, getElem_findIdxOf hm⟩
  have hlt := findIdxOf_lt hm; rw [ρ₀.freeHoles_length] at hlt; exact hlt

/-- Push a residual partial matching `δ : PMatch (n - ρ₀.size)` forward into `PMatch n` on the
free pigeons and free holes of `ρ₀`. -/
def pushPMatch {n : Nat} (ρ₀ : PMatch n) (δ : PMatch (n - ρ₀.size)) : PMatch n where
  toFun i :=
    match invP ρ₀ i with
    | some k => (δ.toFun k).map (embH ρ₀)
    | none => none
  inj := by
    intro i₁ i₂ j h1 h2
    cases hk1 : invP ρ₀ i₁ with
    | none => rw [hk1] at h1; cases h1
    | some k1 =>
      rw [hk1] at h1; dsimp only at h1
      cases hk2 : invP ρ₀ i₂ with
      | none => rw [hk2] at h2; cases h2
      | some k2 =>
        rw [hk2] at h2; dsimp only at h2
        cases hd1 : δ.toFun k1 with
        | none => rw [hd1] at h1; cases h1
        | some l1 =>
          rw [hd1] at h1
          cases hd2 : δ.toFun k2 with
          | none => rw [hd2] at h2; cases h2
          | some l2 =>
            rw [hd2] at h2
            simp only [Option.map_some, Option.some.injEq] at h1 h2
            have hl : l1 = l2 := embH_inj ρ₀ (h1.trans h2.symm)
            subst hl
            have hk : k1 = k2 := δ.inj k1 k2 l1 hd1 hd2
            subst hk
            exact ((invP_eq_some_iff ρ₀ i₁ k1).mp hk1).symm.trans
              ((invP_eq_some_iff ρ₀ i₂ k1).mp hk2)

/-- `pushPMatch ρ₀ δ` is always disjoint from `ρ₀`. -/
theorem pushPMatch_disjoint {n : Nat} (ρ₀ : PMatch n) (δ : PMatch (n - ρ₀.size)) :
    (pushPMatch ρ₀ δ).disjointFrom ρ₀ := by
  intro i j hij
  dsimp only [pushPMatch] at hij
  cases hk : invP ρ₀ i with
  | none => rw [hk] at hij; cases hij
  | some k =>
    rw [hk] at hij; dsimp only at hij
    cases hd : δ.toFun k with
    | none => rw [hd] at hij; cases hij
    | some l =>
      rw [hd] at hij
      simp only [Option.map_some, Option.some.injEq] at hij
      subst hij
      have hi := (invP_eq_some_iff ρ₀ i k).mp hk
      subst hi
      exact ⟨embP_free ρ₀ k, embH_free ρ₀ l⟩

/-- Evaluation of `pushPMatch ρ₀ δ` on an embedded pigeon `embP ρ₀ k`. -/
theorem pushPMatch_toFun_embP {n : Nat} (ρ₀ : PMatch n) (δ : PMatch (n - ρ₀.size))
    (k : Fin (n - ρ₀.size + 1)) :
    (pushPMatch ρ₀ δ).toFun (embP ρ₀ k) = (δ.toFun k).map (embH ρ₀) := by
  dsimp only [pushPMatch]
  rw [invP_embP]

/-- Evaluation of `pushPMatch ρ₀ δ` on any pigeon matched by `ρ₀` is `none`. -/
theorem pushPMatch_toFun_of_some {n : Nat} (ρ₀ : PMatch n) (δ : PMatch (n - ρ₀.size))
    {i : Fin (n + 1)} {j : Fin n} (hi : ρ₀.toFun i = some j) :
    (pushPMatch ρ₀ δ).toFun i = none := by
  dsimp only [pushPMatch]
  have hnin : i ∉ ρ₀.freePigeons := fun h => by
    have := (ρ₀.mem_freePigeons_iff i).mp h; rw [hi] at this; cases this
  dsimp only [invP]; simp only [hnin, ↓reduceDIte]

/-- Union of base matching `ρ₀` with pushed residual matching `δ`. -/
def liftPMatch {n : Nat} (ρ₀ : PMatch n) (δ : PMatch (n - ρ₀.size)) : PMatch n :=
  ρ₀.union (pushPMatch ρ₀ δ) (PMatch.compat_of_disjointFrom (pushPMatch_disjoint ρ₀ δ))

/-- `ρ₀` is a submatching of `liftPMatch ρ₀ δ`. -/
theorem le_liftPMatch {n : Nat} (ρ₀ : PMatch n) (δ : PMatch (n - ρ₀.size)) :
    ρ₀.le (liftPMatch ρ₀ δ) :=
  ρ₀.le_union_left (pushPMatch ρ₀ δ) _

/-- Value of `liftPMatch ρ₀ δ` on an embedded pigeon `embP ρ₀ k`. -/
theorem liftPMatch_toFun_embP {n : Nat} (ρ₀ : PMatch n) (δ : PMatch (n - ρ₀.size))
    (k : Fin (n - ρ₀.size + 1)) :
    (liftPMatch ρ₀ δ).toFun (embP ρ₀ k) = (δ.toFun k).map (embH ρ₀) := by
  dsimp only [liftPMatch, PMatch.union]
  rw [embP_free, pushPMatch_toFun_embP]

/-- Free-hole correspondence between `liftPMatch ρ₀ δ` and `δ`. -/
theorem liftPMatch_holeOwner_embH_none_iff {n : Nat} (ρ₀ : PMatch n)
    (δ : PMatch (n - ρ₀.size)) (l : Fin (n - ρ₀.size)) :
    (liftPMatch ρ₀ δ).holeOwner (embH ρ₀ l) = none ↔ δ.holeOwner l = none := by
  rw [(liftPMatch ρ₀ δ).holeOwner_eq_none_iff, δ.holeOwner_eq_none_iff]
  constructor
  · intro h k hk
    have h1 := h (embP ρ₀ k)
    rw [liftPMatch_toFun_embP, hk] at h1
    exact h1 rfl
  · intro h i hi
    dsimp only [liftPMatch, PMatch.union] at hi
    cases hρ : ρ₀.toFun i with
    | some j' =>
      rw [hρ] at hi
      have heq := Option.some.inj hi; subst heq
      have hfree := (ρ₀.holeOwner_eq_none_iff (embH ρ₀ l)).mp (embH_free ρ₀ l) i
      exact hfree hρ
    | none =>
      rw [hρ] at hi
      obtain ⟨k, rfl⟩ := exists_embP_of_free ρ₀ hρ
      rw [pushPMatch_toFun_embP] at hi
      cases hd : δ.toFun k with
      | none => rw [hd] at hi; cases hi
      | some l' =>
        rw [hd] at hi
        simp only [Option.map_some, Option.some.injEq] at hi
        have hl : l' = l := embH_inj ρ₀ hi
        subst hl; exact h k hd

/-- `liftPMatch ρ₀` commutes with single-edge extension. -/
theorem liftPMatch_extend {n : Nat} (ρ₀ : PMatch n) (δ : PMatch (n - ρ₀.size))
    (k : Fin (n - ρ₀.size + 1)) (l : Fin (n - ρ₀.size))
    (hk : δ.toFun k = none) (hl : δ.holeOwner l = none)
    (hk' : (liftPMatch ρ₀ δ).toFun (embP ρ₀ k) = none)
    (hl' : (liftPMatch ρ₀ δ).holeOwner (embH ρ₀ l) = none) :
    (liftPMatch ρ₀ δ).extend (embP ρ₀ k) (embH ρ₀ l) hk' hl' =
      liftPMatch ρ₀ (δ.extend k l hk hl) := by
  apply PMatch.ext; intro i
  by_cases hi : i = embP ρ₀ k
  · subst hi
    rw [PMatch.extend_toFun_self, liftPMatch_toFun_embP, δ.extend_toFun_self]; rfl
  · rw [PMatch.extend_toFun_ne _ _ hk' hl' hi]
    dsimp only [liftPMatch, PMatch.union]
    cases hρ : ρ₀.toFun i with
    | some _ => rfl
    | none =>
      obtain ⟨k', rfl⟩ := exists_embP_of_free ρ₀ hρ
      have hkne : k' ≠ k := fun h => hi (congrArg (embP ρ₀) h)
      rw [pushPMatch_toFun_embP, pushPMatch_toFun_embP, δ.extend_toFun_ne l hk hl hkne]

/-- Pushing preserves matching cardinality: `(pushPMatch ρ₀ δ).size = δ.size`. -/
theorem pushPMatch_size {n : Nat} (ρ₀ : PMatch n) (δ : PMatch (n - ρ₀.size)) :
    (pushPMatch ρ₀ δ).size = δ.size := by
  dsimp only [PMatch.size, PMatch.pairs]
  have hfilt := filterMap_filter_eq (List.finRange (n + 1))
    (fun i => (ρ₀.toFun i).isNone)
    (fun i => ((pushPMatch ρ₀ δ).toFun i).map (i, ·))
    (fun i hi => by
      cases hρ : ρ₀.toFun i with
      | none => rw [hρ] at hi; cases hi
      | some j => rw [pushPMatch_toFun_of_some ρ₀ δ hρ]; rfl)
  rw [← hfilt]
  change (ρ₀.freePigeons.filterMap fun i => ((pushPMatch ρ₀ δ).toFun i).map (i, ·)).length = _
  have hlist : ρ₀.freePigeons = (List.finRange (n - ρ₀.size + 1)).map (embP ρ₀) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, ρ₀.freePigeons_length]; have := ρ₀.size_le; omega
    · intro idx h1 h2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, embP]
  rw [hlist, List.filterMap_map]
  have hstep : ∀ l : List (Fin (n - ρ₀.size + 1)),
      (l.filterMap fun k => ((pushPMatch ρ₀ δ).toFun (embP ρ₀ k)).map (embP ρ₀ k, ·)).length =
        (l.filterMap fun k => (δ.toFun k).map (k, ·)).length := by
    intro l; induction l with
    | nil => rfl
    | cons k ks ih =>
      rw [List.filterMap_cons, List.filterMap_cons, pushPMatch_toFun_embP]
      cases δ.toFun k <;> simp only [Option.map_none, Option.map_some, List.length_cons, ih]
  exact hstep (List.finRange (n - ρ₀.size + 1))

/-- Exact size of `liftPMatch ρ₀ δ`: `ρ₀.size + δ.size`. -/
theorem liftPMatch_size {n : Nat} (ρ₀ : PMatch n) (δ : PMatch (n - ρ₀.size)) :
    (liftPMatch ρ₀ δ).size = ρ₀.size + δ.size := by
  have h1 : ∀ l : List (Fin (n + 1)),
      (l.filter fun x => ((liftPMatch ρ₀ δ).toFun x).isSome).length =
      (l.filter fun x => (ρ₀.toFun x).isSome).length +
      (l.filter fun x => ((pushPMatch ρ₀ δ).toFun x).isSome).length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      have hu : (liftPMatch ρ₀ δ).toFun x =
          match ρ₀.toFun x with | some j => some j | none => (pushPMatch ρ₀ δ).toFun x := rfl
      rw [hu]
      cases hρ : ρ₀.toFun x with
      | none =>
        cases hp : (pushPMatch ρ₀ δ).toFun x <;>
          simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
      | some j =>
        rw [pushPMatch_toFun_of_some ρ₀ δ hρ]
        simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
  have hfm : ∀ (ρ : PMatch n),
      ρ.size = ((List.finRange (n + 1)).filter fun x => (ρ.toFun x).isSome).length := by
    intro ρ
    dsimp only [PMatch.size, PMatch.pairs]
    have haux : ∀ l : List (Fin (n + 1)),
        (l.filterMap fun i => (ρ.toFun i).map (i, ·)).length =
          (l.filter fun i => (ρ.toFun i).isSome).length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases ρ.toFun x <;> simp [ih]
    exact haux _
  rw [hfm (liftPMatch ρ₀ δ), h1, ← hfm ρ₀, ← hfm (pushPMatch ρ₀ δ), pushPMatch_size]

/-- Pull a partial matching `C : PMatch n` compatible with `ρ₀` back to the residual graph of `ρ₀`. -/
def pullTerm {n : Nat} (ρ₀ C : PMatch n) (_hc : ρ₀.compat C = true) :
    PMatch (n - ρ₀.size) where
  toFun k :=
    match C.toFun (embP ρ₀ k) with
    | some j => invH ρ₀ j
    | none => none
  inj := by
    intro k₁ k₂ l h1 h2
    cases hC1 : C.toFun (embP ρ₀ k₁) with
    | none => rw [hC1] at h1; cases h1
    | some j1 =>
      rw [hC1] at h1; dsimp only at h1
      cases hC2 : C.toFun (embP ρ₀ k₂) with
      | none => rw [hC2] at h2; cases h2
      | some j2 =>
        rw [hC2] at h2; dsimp only at h2
        have hj1 : embH ρ₀ l = j1 := (invH_eq_some_iff ρ₀ j1 l).mp h1
        have hj2 : embH ρ₀ l = j2 := (invH_eq_some_iff ρ₀ j2 l).mp h2
        have hj : j1 = j2 := hj1.symm.trans hj2
        subst hj
        exact embP_inj ρ₀ (C.inj _ _ j1 hC1 hC2)

private theorem pullTerm_toFun_eq_some_iff {n : Nat} (ρ₀ C : PMatch n) (hc : ρ₀.compat C = true)
    (k : Fin (n - ρ₀.size + 1)) (l : Fin (n - ρ₀.size)) :
    (pullTerm ρ₀ C hc).toFun k = some l ↔ C.toFun (embP ρ₀ k) = some (embH ρ₀ l) := by
  dsimp only [pullTerm]
  constructor
  · intro h
    cases hC : C.toFun (embP ρ₀ k) with
    | none => rw [hC] at h; cases h
    | some j =>
      rw [hC] at h; dsimp only at h
      have hj := (invH_eq_some_iff ρ₀ j l).mp h
      subst hj; rfl
  · intro h; rw [h]; exact invH_embH ρ₀ l

private theorem pullTerm_toFun_of_some {n : Nat} (ρ₀ C : PMatch n) (hc : ρ₀.compat C = true)
    {k : Fin (n - ρ₀.size + 1)} {j : Fin n} (hC : C.toFun (embP ρ₀ k) = some j) :
    ∃ l : Fin (n - ρ₀.size), embH ρ₀ l = j ∧ (pullTerm ρ₀ C hc).toFun k = some l := by
  have hj_free : ρ₀.holeOwner j = none := (ρ₀.holeOwner_eq_none_iff j).mpr fun i' hi' => by
    have heq := ((ρ₀.compat_eq_true_iff C).mp hc).2 i' (embP ρ₀ k) j hi' hC
    subst heq; rw [embP_free] at hi'; cases hi'
  obtain ⟨l, hl⟩ := exists_embH_of_free ρ₀ hj_free
  exact ⟨l, hl, (pullTerm_toFun_eq_some_iff ρ₀ C hc k l).mpr (hl.symm ▸ hC)⟩

/-- Pulling a compatible term never increases its cardinality. -/
theorem pullTerm_size_le {n : Nat} (ρ₀ C : PMatch n) (hc : ρ₀.compat C = true) :
    (pullTerm ρ₀ C hc).size ≤ C.size := by
  have hinj : ∀ p ∈ (pullTerm ρ₀ C hc).pairs, (embP ρ₀ p.1, embH ρ₀ p.2) ∈ C.pairs := by
    intro p hp
    have hto := ((pullTerm ρ₀ C hc).mem_pairs_iff p.1 p.2).mp hp
    exact (C.mem_pairs_iff _ _).mpr ((pullTerm_toFun_eq_some_iff ρ₀ C hc p.1 p.2).mp hto)
  exact nodup_length_le_of_inj (pullTerm ρ₀ C hc).pairs C.pairs (pullTerm ρ₀ C hc).nodup_pairs
    (fun p => (embP ρ₀ p.1, embH ρ₀ p.2)) hinj
    (fun p₁ _ p₂ _ heq => Prod.ext (embP_inj ρ₀ (Prod.mk.inj heq).1)
      (embH_inj ρ₀ (Prod.mk.inj heq).2))

/-- Compatibility of `liftPMatch ρ₀ δ` with `C` matches compatibility of `δ` with `pullTerm`. -/
theorem liftPMatch_compat_iff {n : Nat} (ρ₀ C : PMatch n) (hc : ρ₀.compat C = true)
    (δ : PMatch (n - ρ₀.size)) :
    (liftPMatch ρ₀ δ).compat C = δ.compat (pullTerm ρ₀ C hc) := by
  have hiff : (liftPMatch ρ₀ δ).compat C = true ↔ δ.compat (pullTerm ρ₀ C hc) = true := by
    rw [(liftPMatch ρ₀ δ).compat_eq_true_iff, δ.compat_eq_true_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun k l₁ l₂ hδ hpt => ?_, fun k₁ k₂ l hδ hpt => ?_⟩
      · have hσ : (liftPMatch ρ₀ δ).toFun (embP ρ₀ k) = some (embH ρ₀ l₁) := by
          rw [liftPMatch_toFun_embP, hδ]; rfl
        have hC := (pullTerm_toFun_eq_some_iff ρ₀ C hc k l₂).mp hpt
        exact embH_inj ρ₀ (h1 _ _ _ hσ hC)
      · have hσ : (liftPMatch ρ₀ δ).toFun (embP ρ₀ k₁) = some (embH ρ₀ l) := by
          rw [liftPMatch_toFun_embP, hδ]; rfl
        have hC := (pullTerm_toFun_eq_some_iff ρ₀ C hc k₂ l).mp hpt
        exact embP_inj ρ₀ (h2 _ _ _ hσ hC)
    · rintro ⟨h1, h2⟩
      obtain ⟨hρ1, hρ2⟩ := (ρ₀.compat_eq_true_iff C).mp hc
      refine ⟨fun i j₁ j₂ hσ hC => ?_, fun i₁ i₂ j hσ hC => ?_⟩
      · dsimp only [liftPMatch, PMatch.union] at hσ
        cases hρi : ρ₀.toFun i with
        | some j0 =>
          rw [hρi] at hσ; have := Option.some.inj hσ; subst this; exact hρ1 i j0 j₂ hρi hC
        | none =>
          rw [hρi] at hσ
          obtain ⟨k, rfl⟩ := exists_embP_of_free ρ₀ hρi
          rw [pushPMatch_toFun_embP] at hσ
          cases hδ : δ.toFun k with
          | none => rw [hδ] at hσ; cases hσ
          | some l1 =>
            rw [hδ] at hσ; simp only [Option.map_some, Option.some.injEq] at hσ; subst hσ
            obtain ⟨l2, rfl, hpt⟩ := pullTerm_toFun_of_some ρ₀ C hc hC
            exact congrArg (embH ρ₀) (h1 k l1 l2 hδ hpt)
      · dsimp only [liftPMatch, PMatch.union] at hσ
        cases hρ1i : ρ₀.toFun i₁ with
        | some j0 =>
          rw [hρ1i] at hσ; have := Option.some.inj hσ; subst this; exact hρ2 i₁ i₂ j0 hρ1i hC
        | none =>
          rw [hρ1i] at hσ
          obtain ⟨k1, rfl⟩ := exists_embP_of_free ρ₀ hρ1i
          rw [pushPMatch_toFun_embP] at hσ
          cases hδ : δ.toFun k1 with
          | none => rw [hδ] at hσ; cases hσ
          | some l =>
            rw [hδ] at hσ; simp only [Option.map_some, Option.some.injEq] at hσ; subst hσ
            have hi2_free : ρ₀.toFun i₂ = none := by
              cases hρ2i : ρ₀.toFun i₂ with
              | none => rfl
              | some j' =>
                have hj' := hρ1 i₂ j' (embH ρ₀ l) hρ2i hC
                subst hj'
                exact False.elim ((ρ₀.holeOwner_eq_none_iff _).mp (embH_free ρ₀ l) i₂ hρ2i)
            obtain ⟨k2, rfl⟩ := exists_embP_of_free ρ₀ hi2_free
            have hpt := (pullTerm_toFun_eq_some_iff ρ₀ C hc k2 l).mpr hC
            exact congrArg (embP ρ₀) (h2 k1 k2 l hδ hpt)
  cases hA : (liftPMatch ρ₀ δ).compat C <;> cases hB : δ.compat (pullTerm ρ₀ C hc)
  · rfl
  · exact False.elim (by have := hiff.mpr hB; rw [hA] at this; cases this)
  · exact False.elim (by have := hiff.mp hA; rw [hB] at this; cases this)
  · rfl

/-- Containment `C ≤ liftPMatch ρ₀ δ` matches `pullTerm ρ₀ C hc ≤ δ`. -/
theorem pullTerm_leBool_iff {n : Nat} (ρ₀ C : PMatch n) (hc : ρ₀.compat C = true)
    (δ : PMatch (n - ρ₀.size)) :
    C.leBool (liftPMatch ρ₀ δ) = (pullTerm ρ₀ C hc).leBool δ := by
  have hiff : C.le (liftPMatch ρ₀ δ) ↔ (pullTerm ρ₀ C hc).le δ := by
    constructor
    · intro h k l hpt
      have hC := (pullTerm_toFun_eq_some_iff ρ₀ C hc k l).mp hpt
      have hσ := h (embP ρ₀ k) (embH ρ₀ l) hC
      rw [liftPMatch_toFun_embP] at hσ
      cases hδ : δ.toFun k with
      | none => rw [hδ] at hσ; cases hσ
      | some l' =>
        rw [hδ] at hσ; simp only [Option.map_some, Option.some.injEq] at hσ
        rw [embH_inj ρ₀ hσ]
    · intro h i j hC
      cases hρ : ρ₀.toFun i with
      | some j0 =>
        have heq := ((ρ₀.compat_eq_true_iff C).mp hc).1 i j0 j hρ hC
        subst heq; exact le_liftPMatch ρ₀ δ i j0 hρ
      | none =>
        obtain ⟨k, rfl⟩ := exists_embP_of_free ρ₀ hρ
        obtain ⟨l, rfl, hpt⟩ := pullTerm_toFun_of_some ρ₀ C hc hC
        rw [liftPMatch_toFun_embP, h k l hpt]; rfl
  cases hA : C.leBool (liftPMatch ρ₀ δ) <;> cases hB : (pullTerm ρ₀ C hc).leBool δ
  · rfl
  · exfalso
    have h1 := hiff.mpr ((pullTerm ρ₀ C hc).leBool_eq_true_iff δ |>.mp hB)
    have h2 := (C.leBool_eq_true_iff (liftPMatch ρ₀ δ)).mpr h1
    rw [hA] at h2; cases h2
  · exfalso
    have h1 := hiff.mp ((C.leBool_eq_true_iff (liftPMatch ρ₀ δ)).mp hA)
    have h2 := ((pullTerm ρ₀ C hc).leBool_eq_true_iff δ).mpr h1
    rw [hB] at h2; cases h2
  · rfl

/-- Exact order-preserving correspondence between `diffPairs C (liftPMatch ρ₀ δ)` and
`diffPairs (pullTerm ρ₀ C hc) δ`. -/
theorem diffPairs_liftPMatch {n : Nat} (ρ₀ C : PMatch n) (hc : ρ₀.compat C = true)
    (δ : PMatch (n - ρ₀.size)) :
    diffPairs C (liftPMatch ρ₀ δ) =
      (diffPairs (pullTerm ρ₀ C hc) δ).map (fun p => (embP ρ₀ p.1, embH ρ₀ p.2)) := by
  have hfilterMap_filter : ∀ {α β : Type} (l : List α) (f : α → Option β) (q : β → Bool),
      (l.filterMap f).filter q =
        l.filterMap (fun x => (f x).bind fun y => if q y then some y else none) := by
    intro α β l f q; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons]
      cases f x with
      | none => exact ih
      | some y =>
        simp only [List.filter_cons, Option.bind_some]
        cases q y <;> simp [ih]
  dsimp only [diffPairs, PMatch.pairs]
  rw [hfilterMap_filter, hfilterMap_filter]
  rw [← filterMap_filter_eq (List.finRange (n + 1)) (fun i => (ρ₀.toFun i).isNone) _ (fun i hi => by
    cases hρ : ρ₀.toFun i with
    | none => rw [hρ] at hi; cases hi
    | some j0 =>
      cases hC : C.toFun i with
      | none => rfl
      | some j =>
        have hj := ((ρ₀.compat_eq_true_iff C).mp hc).1 i j0 j hρ hC
        subst hj
        have hσ := le_liftPMatch ρ₀ δ i j0 hρ
        simp [hσ])]
  have hfp_def : (List.finRange (n + 1)).filter (fun i => (ρ₀.toFun i).isNone) = ρ₀.freePigeons := rfl
  rw [hfp_def]
  have hlist : ρ₀.freePigeons = (List.finRange (n - ρ₀.size + 1)).map (embP ρ₀) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, ρ₀.freePigeons_length]; have := ρ₀.size_le; omega
    · intro idx h1 h2; simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, embP]
  rw [hlist, List.filterMap_map]
  have hmap_fm : ∀ (l : List (Fin (n - ρ₀.size + 1))),
      l.filterMap (fun k =>
        (Option.map (fun x_1 => (embP ρ₀ k, x_1)) (C.toFun (embP ρ₀ k))).bind
          (fun y => if (!decide ((liftPMatch ρ₀ δ).toFun y.1 = some y.2)) = true then some y else none)) =
      (l.filterMap (fun k =>
        (Option.map (fun x_1 => (k, x_1)) ((pullTerm ρ₀ C hc).toFun k)).bind
          (fun y => if (!decide (δ.toFun y.1 = some y.2)) = true then some y else none))).map
            (fun p => (embP ρ₀ p.1, embH ρ₀ p.2)) := by
    intro l; induction l with
    | nil => rfl
    | cons k ks ih =>
      rw [List.filterMap_cons, List.filterMap_cons]
      cases hC : C.toFun (embP ρ₀ k) with
      | none =>
        have hpt : (pullTerm ρ₀ C hc).toFun k = none := by dsimp only [pullTerm]; rw [hC]
        rw [hpt]; exact ih
      | some j =>
        obtain ⟨l', rfl, hpt⟩ := pullTerm_toFun_of_some ρ₀ C hc hC
        rw [hpt]
        dsimp only [Option.map_some, Option.bind_some]
        rw [liftPMatch_toFun_embP]
        have hneq : (!decide ((δ.toFun k).map (embH ρ₀) = some (embH ρ₀ l'))) =
            !decide (δ.toFun k = some l') := by
          cases hδ : δ.toFun k with
          | none => simp
          | some l0 =>
            simp only [Option.map_some, Option.some.injEq]
            by_cases hll : l0 = l'
            · subst hll; simp
            · have hne : embH ρ₀ l0 ≠ embH ρ₀ l' := fun h => hll (embH_inj ρ₀ h)
              simp [hll, hne]
        rw [hneq]
        cases !decide (δ.toFun k = some l') <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
  exact hmap_fm (List.finRange (n - ρ₀.size + 1))

/-- Pull a DNF `F` of partial matchings to the residual graph of `ρ₀`, discarding incompatible terms. -/
def pullDNF {n : Nat} (ρ₀ : PMatch n) (F : List (PMatch n)) : List (PMatch (n - ρ₀.size)) :=
  F.filterMap fun C => if hc : ρ₀.compat C = true then some (pullTerm ρ₀ C hc) else none

/-- Every term of `pullDNF ρ₀ F` has size bounded by the maximum term size of `F`. -/
theorem pullDNF_size_le {n t : Nat} (ρ₀ : PMatch n) (F : List (PMatch n))
    (hF : ∀ C ∈ F, C.size ≤ t) :
    ∀ C' ∈ pullDNF ρ₀ F, C'.size ≤ t := by
  intro C' hC'
  obtain ⟨C, hCm, hCeq⟩ := List.mem_filterMap.mp hC'
  by_cases hc : ρ₀.compat C = true
  · simp only [hc, ↓reduceDIte, Option.some.injEq] at hCeq
    subst hCeq; exact Nat.le_trans (pullTerm_size_le ρ₀ C hc) (hF C hCm)
  · simp only [hc] at hCeq; cases hCeq

private theorem find?_pullDNF {n : Nat} (ρ₀ : PMatch n) (F : List (PMatch n))
    (δ : PMatch (n - ρ₀.size)) :
    match F.find? (fun C => (liftPMatch ρ₀ δ).compat C),
        (pullDNF ρ₀ F).find? (fun C' => δ.compat C') with
    | none, none => True
    | some C, some C' => ∃ hc : ρ₀.compat C = true, C' = pullTerm ρ₀ C hc
    | _, _ => False := by
  induction F with
  | nil => trivial
  | cons C rest ih =>
    dsimp only [pullDNF, List.filterMap_cons, List.find?]
    by_cases hc : ρ₀.compat C = true
    · simp only [hc, ↓reduceDIte, List.find?, liftPMatch_compat_iff ρ₀ C hc δ]
      cases δ.compat (pullTerm ρ₀ C hc) with
      | true => exact ⟨hc, rfl⟩
      | false => exact ih
    · simp only [hc]
      have hfalse : (liftPMatch ρ₀ δ).compat C = false := by
        cases hσ : (liftPMatch ρ₀ δ).compat C with
        | false => rfl
        | true => exact absurd (PMatch.compat_of_le (le_liftPMatch ρ₀ δ) hσ) hc
      rw [hfalse]; exact ih

private def queryHoleStep {n : Nat} (f : PMatch n → PHPTree n) (j : Fin n) (σ : PMatch n) :
    PHPTree n :=
  if hj : σ.holeOwner j = none then
    .queryHole j fun i' =>
      if hi' : σ.toFun i' = none then f (σ.extend i' j hi' hj) else .leaf false
  else f σ

private theorem queryHole_step_height {n : Nat} (ρ₀ : PMatch n)
    (f₁ : PMatch n → PHPTree n) (f₂ : PMatch (n - ρ₀.size) → PHPTree (n - ρ₀.size))
    (hf : ∀ δ : PMatch (n - ρ₀.size), (f₁ (liftPMatch ρ₀ δ)).height = (f₂ δ).height)
    (l : Fin (n - ρ₀.size)) (δ : PMatch (n - ρ₀.size)) :
    (queryHoleStep f₁ (embH ρ₀ l) (liftPMatch ρ₀ δ)).height =
      (queryHoleStep f₂ l δ).height := by
  dsimp only [queryHoleStep]
  by_cases hho2 : δ.holeOwner l = none
  · have hho1 : (liftPMatch ρ₀ δ).holeOwner (embH ρ₀ l) = none :=
      (liftPMatch_holeOwner_embH_none_iff ρ₀ δ l).mpr hho2
    simp only [hho1, hho2, ↓reduceDIte, PHPTree.height]
    congr 1
    refine foldl_max_eq_of_corresp _ _ (fun i' => ?_) (fun k' => ?_)
    · by_cases hi' : (liftPMatch ρ₀ δ).toFun i' = none
      · have hρi' : ρ₀.toFun i' = none := by
          cases hr : ρ₀.toFun i' with
          | none => rfl
          | some j0 => have := le_liftPMatch ρ₀ δ i' j0 hr; rw [hi'] at this; cases this
        obtain ⟨k', rfl⟩ := exists_embP_of_free ρ₀ hρi'
        have hk' : δ.toFun k' = none := by
          rw [liftPMatch_toFun_embP] at hi'
          cases hd : δ.toFun k' with
          | none => rfl
          | some _ => rw [hd] at hi'; cases hi'
        refine Or.inl ⟨k', ?_⟩
        simp only [hi', hk', ↓reduceDIte]
        rw [liftPMatch_extend ρ₀ δ k' l hk' hho2 hi' hho1]
        exact hf _
      · exact Or.inr (by simp [hi', PHPTree.height])
    · by_cases hk' : δ.toFun k' = none
      · have hi' : (liftPMatch ρ₀ δ).toFun (embP ρ₀ k') = none := by
          rw [liftPMatch_toFun_embP, hk']; rfl
        refine Or.inl ⟨embP ρ₀ k', ?_⟩
        simp only [hi', hk', ↓reduceDIte]
        rw [liftPMatch_extend ρ₀ δ k' l hk' hho2 hi' hho1]
        exact (hf _).symm
      · exact Or.inr (by simp [hk', PHPTree.height])
  · have hho1 : (liftPMatch ρ₀ δ).holeOwner (embH ρ₀ l) ≠ none :=
      fun h => hho2 ((liftPMatch_holeOwner_embH_none_iff ρ₀ δ l).mp h)
    simp only [hho1, hho2, ↓reduceDIte]
    exact hf δ

private theorem queryPairs_cons_of_some {n : Nat} (cont : PMatch n → PHPTree n)
    (i : Fin (n + 1)) (j : Fin n) (rest : List (Fin (n + 1) × Fin n)) (σ : PMatch n)
    (hfull : σ.size ≠ n) {j0 : Fin n} (hi : σ.toFun i = some j0) :
    queryPairs cont ((i, j) :: rest) σ = queryHoleStep (queryPairs cont rest) j σ := by
  dsimp only [queryPairs, queryHoleStep]
  simp only [hfull, ↓reduceDIte]
  split
  · split
    · rename_i _ hsome; simp [hsome]
    · rename_i hnone; simp [hnone]
  · rename_i hnone; rw [hi] at hnone; cases hnone

private theorem queryPairs_cons_of_none {n : Nat} (cont : PMatch n → PHPTree n)
    (i : Fin (n + 1)) (j : Fin n) (rest : List (Fin (n + 1) × Fin n)) (σ : PMatch n)
    (hfull : σ.size ≠ n) (hi : σ.toFun i = none) :
    queryPairs cont ((i, j) :: rest) σ =
      .queryPigeon i fun j' =>
        if hj' : σ.holeOwner j' = none then
          queryHoleStep (queryPairs cont rest) j (σ.extend i j' hi hj')
        else .leaf false := by
  dsimp only [queryPairs]
  simp only [hfull, ↓reduceDIte]
  split
  · rename_i _ hsome; rw [hi] at hsome; cases hsome
  · congr 1; funext j'
    by_cases hj' : σ.holeOwner j' = none
    · simp only [hj', ↓reduceDIte, queryHoleStep]
      split
      · rename_i _ hsome; simp [hsome]
      · rename_i hnone; simp [hnone]
    · simp only [hj', ↓reduceDIte]

private theorem queryPairs_push_height {n : Nat} (ρ₀ : PMatch n)
    (cont₁ : PMatch n → PHPTree n)
    (cont₂ : PMatch (n - ρ₀.size) → PHPTree (n - ρ₀.size))
    (hcont : ∀ δ : PMatch (n - ρ₀.size), (cont₁ (liftPMatch ρ₀ δ)).height = (cont₂ δ).height) :
    ∀ (ps : List (Fin (n - ρ₀.size + 1) × Fin (n - ρ₀.size))) (δ : PMatch (n - ρ₀.size)),
      (queryPairs cont₁ (ps.map fun p => (embP ρ₀ p.1, embH ρ₀ p.2)) (liftPMatch ρ₀ δ)).height =
        (queryPairs cont₂ ps δ).height
  | [], δ => hcont δ
  | (k, l) :: rest, δ => by
    rw [List.map_cons]
    have hfull_iff : (liftPMatch ρ₀ δ).size = n ↔ δ.size = n - ρ₀.size := by
      have hsz := liftPMatch_size ρ₀ δ; have hle := ρ₀.size_le; have hle2 := δ.size_le; omega
    by_cases hfull : δ.size = n - ρ₀.size
    · have hfull1 : (liftPMatch ρ₀ δ).size = n := hfull_iff.mpr hfull
      dsimp only [queryPairs]; simp only [hfull, hfull1, ↓reduceDIte]; exact hcont δ
    · have hfull1 : (liftPMatch ρ₀ δ).size ≠ n := fun h => hfull (hfull_iff.mp h)
      have hih : ∀ δ' : PMatch (n - ρ₀.size),
          (queryPairs cont₁ (rest.map fun p => (embP ρ₀ p.1, embH ρ₀ p.2))
            (liftPMatch ρ₀ δ')).height = (queryPairs cont₂ rest δ').height :=
        queryPairs_push_height ρ₀ cont₁ cont₂ hcont rest
      cases hδk : δ.toFun k with
      | some lv =>
        have hto1 : (liftPMatch ρ₀ δ).toFun (embP ρ₀ k) = some (embH ρ₀ lv) := by
          rw [liftPMatch_toFun_embP, hδk]; rfl
        rw [queryPairs_cons_of_some _ _ _ _ _ hfull1 hto1,
            queryPairs_cons_of_some _ _ _ _ _ hfull hδk]
        exact queryHole_step_height ρ₀
          (queryPairs cont₁ (rest.map fun p => (embP ρ₀ p.1, embH ρ₀ p.2)))
          (queryPairs cont₂ rest) hih l δ
      | none =>
        have hto1 : (liftPMatch ρ₀ δ).toFun (embP ρ₀ k) = none := by
          rw [liftPMatch_toFun_embP, hδk]; rfl
        rw [queryPairs_cons_of_none _ _ _ _ _ hfull1 hto1,
            queryPairs_cons_of_none _ _ _ _ _ hfull hδk]
        dsimp only [PHPTree.height]
        congr 1
        refine foldl_max_eq_of_corresp _ _ (fun j' => ?_) (fun l' => ?_)
        · by_cases hj' : (liftPMatch ρ₀ δ).holeOwner j' = none
          · have hρj' : ρ₀.holeOwner j' = none := (ρ₀.holeOwner_eq_none_iff j').mpr fun x hx =>
              ((liftPMatch ρ₀ δ).holeOwner_eq_none_iff j').mp hj' x (le_liftPMatch ρ₀ δ x j' hx)
            obtain ⟨l', rfl⟩ := exists_embH_of_free ρ₀ hρj'
            have hl' : δ.holeOwner l' = none := (liftPMatch_holeOwner_embH_none_iff ρ₀ δ l').mp hj'
            refine Or.inl ⟨l', ?_⟩
            simp only [hj', hl', ↓reduceDIte]
            rw [liftPMatch_extend ρ₀ δ k l' hδk hl' hto1 hj']
            exact queryHole_step_height ρ₀
              (queryPairs cont₁ (rest.map fun p => (embP ρ₀ p.1, embH ρ₀ p.2)))
              (queryPairs cont₂ rest) hih l (δ.extend k l' hδk hl')
          · exact Or.inr (by simp [hj', PHPTree.height])
        · by_cases hl' : δ.holeOwner l' = none
          · have hj' : (liftPMatch ρ₀ δ).holeOwner (embH ρ₀ l') = none :=
              (liftPMatch_holeOwner_embH_none_iff ρ₀ δ l').mpr hl'
            refine Or.inl ⟨embH ρ₀ l', ?_⟩
            simp only [hj', hl', ↓reduceDIte]
            rw [liftPMatch_extend ρ₀ δ k l' hδk hl' hto1 hj']
            exact (queryHole_step_height ρ₀
              (queryPairs cont₁ (rest.map fun p => (embP ρ₀ p.1, embH ρ₀ p.2)))
              (queryPairs cont₂ rest) hih l (δ.extend k l' hδk hl')).symm
          · exact Or.inr (by simp [hl', PHPTree.height])

private theorem canonPHPTreeAux_push_height {n : Nat} (ρ₀ : PMatch n) (F : List (PMatch n)) :
    ∀ (fuel : Nat) (δ : PMatch (n - ρ₀.size)),
      (canonPHPTreeAux fuel F (liftPMatch ρ₀ δ)).height =
        (canonPHPTreeAux fuel (pullDNF ρ₀ F) δ).height
  | 0, δ => by
    have h0 : ∀ {m : Nat} (G : List (PMatch m)) (σ : PMatch m), (canonPHPTreeAux 0 G σ).height = 0 := by
      intro m G σ; dsimp only [canonPHPTreeAux]
      cases G.find? (fun C => σ.compat C) with
      | none => rfl
      | some C => dsimp only; cases C.leBool σ <;> rfl
    rw [h0, h0]
  | fuel + 1, δ => by
    dsimp only [canonPHPTreeAux]
    have hfind := find?_pullDNF ρ₀ F δ
    cases h1 : F.find? (fun C => (liftPMatch ρ₀ δ).compat C) <;>
    cases h2 : (pullDNF ρ₀ F).find? (fun C' => δ.compat C')
    · rfl
    · rw [h1, h2] at hfind; exact False.elim hfind
    · rw [h1, h2] at hfind; exact False.elim hfind
    · rw [h1, h2] at hfind
      obtain ⟨hc, rfl⟩ := hfind
      dsimp only
      rw [pullTerm_leBool_iff ρ₀ _ hc δ]
      cases (pullTerm ρ₀ _ hc).leBool δ with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [diffPairs_liftPMatch ρ₀ _ hc δ]
        exact queryPairs_push_height ρ₀ (canonPHPTreeAux fuel F)
          (canonPHPTreeAux fuel (pullDNF ρ₀ F))
          (canonPHPTreeAux_push_height ρ₀ F fuel) _ δ

/-- **Residual-Graph Height Invariance (`canonPHPTree_push_height`):**
The canonical PHP-decision tree of `F` over `liftPMatch ρ₀ δ` has the exact same height as the
canonical tree of `pullDNF ρ₀ F` over `δ` in the residual graph of size `n - ρ₀.size`. -/
theorem canonPHPTree_push_height {n : Nat} (ρ₀ : PMatch n) (F : List (PMatch n))
    (δ : PMatch (n - ρ₀.size)) :
    (canonPHPTree F (liftPMatch ρ₀ δ)).height = (canonPHPTree (pullDNF ρ₀ F) δ).height := by
  dsimp only [canonPHPTree]
  have hfuel : n - (liftPMatch ρ₀ δ).size = (n - ρ₀.size) - δ.size := by
    rw [liftPMatch_size]; omega
  rw [hfuel]
  exact canonPHPTreeAux_push_height ρ₀ F _ δ

/-- **Lifted Multi-Formula PHP-Switching Corollary (`exists_good_extension_for_family`):**
Given any base matching `ρ₀ : PMatch n` leaving `m := n - ρ₀.size` free holes, any target
residual hole count `ℓ` (`1 ≤ s ≤ ℓ ≤ m`), and any family `ℱ` of `t`-DNFs satisfying
`ℱ.length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s < (m - ℓ + 1) ^ s`, there exists an extension
`ρ₁ : PMatch n` with `ρ₀.le ρ₁`, `n - ρ₁.size = ℓ`, and `(canonPHPTree F ρ₁).height < 2 * s`
for every `F ∈ ℱ`. -/
theorem exists_good_extension_for_family {n : Nat} (ρ₀ : PMatch n) (ℓ s t : Nat)
    (hs : 1 ≤ s) (hsℓ : s ≤ ℓ) (hℓm : ℓ ≤ n - ρ₀.size)
    (ℱ : List (List (PMatch n)))
    (hℱ : ∀ F ∈ ℱ, ∀ C ∈ F, C.size ≤ t)
    (hbound : ℱ.length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s < (n - ρ₀.size - ℓ + 1) ^ s) :
    ∃ ρ₁ : PMatch n, ρ₀.le ρ₁ ∧ n - ρ₁.size = ℓ ∧
      ∀ F ∈ ℱ, (canonPHPTree F ρ₁).height < 2 * s := by
  let ℱ' := ℱ.map (pullDNF ρ₀)
  have hℱ' : ∀ F' ∈ ℱ', ∀ C' ∈ F', C'.size ≤ t := by
    intro F' hF'
    obtain ⟨F, hFm, rfl⟩ := List.mem_map.mp hF'
    exact pullDNF_size_le ρ₀ F (hℱ F hFm)
  have hbound' : ℱ'.length * (2 * t * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s < (n - ρ₀.size - ℓ + 1) ^ s := by
    dsimp only [ℱ']; rw [List.length_map]; exact hbound
  obtain ⟨δ, hδsz, hδgood⟩ :=
    exists_good_matching_for_family (n - ρ₀.size) ℓ s t hs hsℓ hℓm ℱ' hℱ' hbound'
  refine ⟨liftPMatch ρ₀ δ, le_liftPMatch ρ₀ δ, ?_, fun F hFm => ?_⟩
  · have hsz := liftPMatch_size ρ₀ δ; have hle := ρ₀.size_le; omega
  · rw [canonPHPTree_push_height]
    exact hδgood (pullDNF ρ₀ F) (List.mem_map.mpr ⟨F, hFm, rfl⟩)

/-! ## Section 2: Subformula Closure, Total `k`-Evaluations, & Iterated Depth Collapse -/

/-- Inverse law `decodePhpVar n (phpVar n i j) = (i, j)`. -/
theorem decodePhpVar_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have h := phpVar_decodePhpVar n (phpVar n i j)
  obtain ⟨h1, h2⟩ := phpVar_inj h
  exact Prod.ext h1 h2

/-- Represent a two-sided sequent `Γ ⇒ Δ` as the single bounded-depth disjunction
`⋁_{φ ∈ Γ} ¬φ ∨ ⋁_{ψ ∈ Δ} ψ`. -/
def seqFormula {n : Nat} (S : AC0Sequent n) : AC02Formula n :=
  .orList (S.lhs.map .neg ++ S.rhs)

private theorem maxDepth_append {n : Nat} :
    ∀ (xs ys : List (AC02Formula n)),
      AC02Formula.depth.maxDepth (xs ++ ys) =
        max (AC02Formula.depth.maxDepth xs) (AC02Formula.depth.maxDepth ys)
  | [], ys => by simp [AC02Formula.depth.maxDepth]
  | x :: xs, ys => by
    simp only [List.cons_append, AC02Formula.depth.maxDepth, maxDepth_append xs ys, Nat.max_assoc]

private theorem maxDepth_map_neg {n : Nat} :
    ∀ (xs : List (AC02Formula n)),
      AC02Formula.depth.maxDepth (xs.map .neg) = AC02Formula.depth.maxDepth xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, AC02Formula.depth.maxDepth, AC02Formula.depth, maxDepth_map_neg xs]

/-- The disjunction encoding `seqFormula S` has depth `S.depth + 1`. -/
theorem seqFormula_depth {n : Nat} (S : AC0Sequent n) :
    (seqFormula S).depth = S.depth + 1 := by
  dsimp only [seqFormula, AC02Formula.depth, AC0Sequent.depth]
  rw [maxDepth_append, maxDepth_map_neg, Nat.add_comm]

private theorem sumSize_append {n : Nat} :
    ∀ (xs ys : List (AC02Formula n)),
      AC02Formula.size.sumSize (xs ++ ys) =
        AC02Formula.size.sumSize xs + AC02Formula.size.sumSize ys
  | [], ys => by simp [AC02Formula.size.sumSize]
  | x :: xs, ys => by
    simp only [List.cons_append, AC02Formula.size.sumSize, sumSize_append xs ys, Nat.add_assoc]

private theorem size_pos {n : Nat} : ∀ φ : AC02Formula n, 1 ≤ φ.size
  | .var _ | .const _ => Nat.le_refl 1
  | .neg _ | .andList _ | .orList _ | .xorList _ => by dsimp only [AC02Formula.size]; omega

private theorem sumSize_map_neg_le {n : Nat} :
    ∀ (xs : List (AC02Formula n)),
      AC02Formula.size.sumSize (xs.map .neg) ≤ 2 * AC02Formula.size.sumSize xs
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.map_cons, AC02Formula.size.sumSize, AC02Formula.size]
    have h1 := size_pos x
    have h2 := sumSize_map_neg_le xs
    omega

/-- The AST size of `seqFormula S` is at most `2 * S.size`. -/
theorem seqFormula_size_le {n : Nat} (S : AC0Sequent n) :
    (seqFormula S).size ≤ 2 * S.size := by
  dsimp only [seqFormula, AC02Formula.size, AC0Sequent.size]
  rw [sumSize_append]
  have h := sumSize_map_neg_le S.lhs
  omega

private theorem allNoXor_eq_all {n : Nat} :
    ∀ (fs : List (AC02Formula n)),
      AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor
  | [] => rfl
  | f :: fs => by simp only [AC02Formula.hasNoXor.allNoXor, List.all_cons, allNoXor_eq_all fs]

/-- `seqFormula S` is XOR-free iff `S` is XOR-free. -/
theorem seqFormula_hasNoXor {n : Nat} (S : AC0Sequent n) :
    (seqFormula S).hasNoXor = S.hasNoXor := by
  dsimp only [seqFormula, AC02Formula.hasNoXor, AC0Sequent.hasNoXor]
  rw [allNoXor_eq_all, List.all_append, List.all_map]
  rfl

mutual
  /-- Complete list of all subformulas of an `AC02Formula n` (including itself). -/
  def subformulas {n : Nat} : AC02Formula n → List (AC02Formula n)
    | .var v => [.var v]
    | .const b => [.const b]
    | .neg φ => .neg φ :: subformulas φ
    | .andList fs => .andList fs :: subformulasList fs
    | .orList fs => .orList fs :: subformulasList fs
    | .xorList fs => .xorList fs :: subformulasList fs

  /-- Concatenated subformulas of every formula in a list. -/
  def subformulasList {n : Nat} : List (AC02Formula n) → List (AC02Formula n)
    | [] => []
    | f :: fs => subformulas f ++ subformulasList fs
end

mutual
  /-- Exact length of `subformulas φ` equals `φ.size`. -/
  theorem subformulas_length {n : Nat} : ∀ φ : AC02Formula n, (subformulas φ).length = φ.size
    | .var _ | .const _ => rfl
    | .neg φ => by simp only [subformulas, List.length_cons, AC02Formula.size, subformulas_length φ]; omega
    | .andList fs => by
        simp only [subformulas, List.length_cons, AC02Formula.size, subformulasList_length fs]; omega
    | .orList fs => by
        simp only [subformulas, List.length_cons, AC02Formula.size, subformulasList_length fs]; omega
    | .xorList fs => by
        simp only [subformulas, List.length_cons, AC02Formula.size, subformulasList_length fs]; omega

  /-- Exact length of `subformulasList fs` equals `AC02Formula.size.sumSize fs`. -/
  theorem subformulasList_length {n : Nat} :
      ∀ fs : List (AC02Formula n), (subformulasList fs).length = AC02Formula.size.sumSize fs
    | [] => rfl
    | f :: fs => by
        simp only [subformulasList, List.length_append, AC02Formula.size.sumSize,
          subformulas_length f, subformulasList_length fs]
end

/-- Every formula belongs to its own `subformulas` list. -/
theorem mem_subformulas_self {n : Nat} : ∀ φ : AC02Formula n, φ ∈ subformulas φ
  | .var _ | .const _ => List.mem_cons_self
  | .neg _ | .andList _ | .orList _ | .xorList _ => List.mem_cons_self

private theorem mem_subformulasList_iff {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (χ : AC02Formula n),
      χ ∈ subformulasList fs ↔ ∃ f ∈ fs, χ ∈ subformulas f
  | [], _ => by simp [subformulasList]
  | f :: fs, χ => by
    simp only [subformulasList, List.mem_append, mem_subformulasList_iff fs χ]
    constructor
    · rintro (h | ⟨g, hg, hχ⟩)
      · exact ⟨f, List.mem_cons_self, h⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, hχ⟩
    · rintro ⟨g, hg, hχ⟩
      rcases List.mem_cons.mp hg with rfl | hrest
      · exact Or.inl hχ
      · exact Or.inr ⟨g, hrest, hχ⟩

mutual
  /-- Transitivity of subformula membership: `χ ∈ subformulas ψ → subformulas χ ⊆ subformulas ψ`. -/
  theorem subformulas_trans {n : Nat} :
      ∀ (ψ χ θ : AC02Formula n), χ ∈ subformulas ψ → θ ∈ subformulas χ → θ ∈ subformulas ψ
    | .var _, _, _, h1, h2 => by
        rcases List.mem_singleton.mp h1 with rfl; exact h2
    | .const _, _, _, h1, h2 => by
        rcases List.mem_singleton.mp h1 with rfl; exact h2
    | .neg φ, χ, θ, h1, h2 => by
        rcases List.mem_cons.mp h1 with rfl | hrest
        · exact h2
        · exact List.mem_cons_of_mem _ (subformulas_trans φ χ θ hrest h2)
    | .andList fs, χ, θ, h1, h2 => by
        rcases List.mem_cons.mp h1 with rfl | hrest
        · exact h2
        · exact List.mem_cons_of_mem _ (subformulasList_trans fs χ θ hrest h2)
    | .orList fs, χ, θ, h1, h2 => by
        rcases List.mem_cons.mp h1 with rfl | hrest
        · exact h2
        · exact List.mem_cons_of_mem _ (subformulasList_trans fs χ θ hrest h2)
    | .xorList fs, χ, θ, h1, h2 => by
        rcases List.mem_cons.mp h1 with rfl | hrest
        · exact h2
        · exact List.mem_cons_of_mem _ (subformulasList_trans fs χ θ hrest h2)

  private theorem subformulasList_trans {n : Nat} :
      ∀ (fs : List (AC02Formula n)) (χ θ : AC02Formula n),
        χ ∈ subformulasList fs → θ ∈ subformulas χ → θ ∈ subformulasList fs
    | [], _, _, h1, _ => by cases h1
    | f :: fs, χ, θ, h1, h2 => by
        simp only [subformulasList, List.mem_append] at h1 ⊢
        rcases h1 with hf | hfs
        · exact Or.inl (subformulas_trans f χ θ hf h2)
        · exact Or.inr (subformulasList_trans fs χ θ hfs h2)
end

private theorem depth_le_maxDepth_of_mem {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (f : AC02Formula n),
      f ∈ fs → f.depth ≤ AC02Formula.depth.maxDepth fs
  | [], _, h => by cases h
  | g :: gs, f, hf => by
    dsimp only [AC02Formula.depth.maxDepth]
    rcases List.mem_cons.mp hf with rfl | hrest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (depth_le_maxDepth_of_mem gs f hrest) (Nat.le_max_right _ _)

mutual
  /-- Every subformula has alternation depth at most that of the enclosing formula. -/
  theorem subformulas_depth_le {n : Nat} :
      ∀ (ψ χ : AC02Formula n), χ ∈ subformulas ψ → χ.depth ≤ ψ.depth
    | .var _, _, h => by rcases List.mem_singleton.mp h with rfl; exact Nat.le_refl _
    | .const _, _, h => by rcases List.mem_singleton.mp h with rfl; exact Nat.le_refl _
    | .neg φ, χ, h => by
        rcases List.mem_cons.mp h with rfl | hrest
        · exact Nat.le_refl _
        · exact subformulas_depth_le φ χ hrest
    | .andList fs, χ, h => by
        rcases List.mem_cons.mp h with rfl | hrest
        · exact Nat.le_refl _
        · have := subformulasList_depth_le fs χ hrest; dsimp only [AC02Formula.depth]; omega
    | .orList fs, χ, h => by
        rcases List.mem_cons.mp h with rfl | hrest
        · exact Nat.le_refl _
        · have := subformulasList_depth_le fs χ hrest; dsimp only [AC02Formula.depth]; omega
    | .xorList fs, χ, h => by
        rcases List.mem_cons.mp h with rfl | hrest
        · exact Nat.le_refl _
        · have := subformulasList_depth_le fs χ hrest; dsimp only [AC02Formula.depth]; omega

  private theorem subformulasList_depth_le {n : Nat} :
      ∀ (fs : List (AC02Formula n)) (χ : AC02Formula n),
        χ ∈ subformulasList fs → χ.depth ≤ AC02Formula.depth.maxDepth fs
    | [], _, h => by cases h
    | f :: fs, χ, h => by
        simp only [subformulasList, List.mem_append] at h
        dsimp only [AC02Formula.depth.maxDepth]
        rcases h with hf | hfs
        · exact Nat.le_trans (subformulas_depth_le f χ hf) (Nat.le_max_left _ _)
        · exact Nat.le_trans (subformulasList_depth_le fs χ hfs) (Nat.le_max_right _ _)
end

mutual
  /-- Every subformula of an XOR-free formula is XOR-free. -/
  theorem subformulas_hasNoXor {n : Nat} :
      ∀ (ψ χ : AC02Formula n), ψ.hasNoXor = true → χ ∈ subformulas ψ → χ.hasNoXor = true
    | .var _, _, _, h => by rcases List.mem_singleton.mp h with rfl; rfl
    | .const _, _, _, h => by rcases List.mem_singleton.mp h with rfl; rfl
    | .neg φ, χ, hnx, h => by
        rcases List.mem_cons.mp h with rfl | hrest
        · exact hnx
        · exact subformulas_hasNoXor φ χ hnx hrest
    | .andList fs, χ, hnx, h => by
        rcases List.mem_cons.mp h with rfl | hrest
        · exact hnx
        · exact subformulasList_hasNoXor fs χ hnx hrest
    | .orList fs, χ, hnx, h => by
        rcases List.mem_cons.mp h with rfl | hrest
        · exact hnx
        · exact subformulasList_hasNoXor fs χ hnx hrest
    | .xorList _, _, hnx, _ => by cases hnx

  private theorem subformulasList_hasNoXor {n : Nat} :
      ∀ (fs : List (AC02Formula n)) (χ : AC02Formula n),
        AC02Formula.hasNoXor.allNoXor fs = true → χ ∈ subformulasList fs → χ.hasNoXor = true
    | [], _, _, h => by cases h
    | f :: fs, χ, hnx, h => by
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hnx
        simp only [subformulasList, List.mem_append] at h
        rcases h with hf | hfs
        · exact subformulas_hasNoXor f χ hnx.1 hf
        · exact subformulasList_hasNoXor fs χ hnx.2 hfs
end

/-- Complete subformula closure of every sequent disjunction `seqFormula S` in an `AC0FregeDerivation`. -/
def proofClosure {n d : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : AC0FregeDerivation cnf d target) : List (AC02Formula n) :=
  (ac0FregeRun [] π.steps).flatMap fun S => subformulas (seqFormula S)

private theorem foldl_sum_seqSize_add {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (init : Nat),
      l.foldl (fun acc S => acc + S.size) init = init + l.foldl (fun acc S => acc + S.size) 0
  | [], init => by simp
  | S :: ss, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_sum_seqSize_add ss (init + S.size), foldl_sum_seqSize_add ss S.size, Nat.add_assoc]

/-- The subformula closure of `π` has strictly fewer than `2 * π.symbolSize` formulas. -/
theorem proofClosure_length_lt {n d : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : AC0FregeDerivation cnf d target) :
    (proofClosure π).length < 2 * π.symbolSize := by
  have haux : ∀ (l : List (AC0Sequent n)),
      (l.flatMap fun S => subformulas (seqFormula S)).length ≤
        2 * l.foldl (fun acc S => acc + S.size) 0 := by
    intro l; induction l with
    | nil => simp
    | cons S ss ih =>
      simp only [List.flatMap_cons, List.length_append, subformulas_length,
        List.foldl_cons, Nat.zero_add]
      rw [foldl_sum_seqSize_add ss S.size]
      have hS := seqFormula_size_le S
      omega
  dsimp only [proofClosure, AC0FregeDerivation.symbolSize]
  have h := haux (ac0FregeRun [] π.steps)
  omega

/-- Every formula in `proofClosure π` is XOR-free and has depth at most `d + 1`. -/
theorem proofClosure_props {n d : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : AC0FregeDerivation cnf d target) :
    ∀ φ ∈ proofClosure π, φ.hasNoXor = true ∧ φ.depth ≤ d + 1 := by
  have hmax : ∀ (l : List (AC0Sequent n)) (acc : Nat),
      l.foldl (fun a S => max a S.depth) acc ≤ d → ∀ S ∈ l, S.depth ≤ d := by
    intro l; induction l with
    | nil => intro _ _ _ h; cases h
    | cons S ss ih =>
      intro acc hle T hT
      rw [List.foldl_cons] at hle
      have hge : ∀ (m : List (AC0Sequent n)) (a : Nat), a ≤ m.foldl (fun x U => max x U.depth) a := by
        intro m; induction m with
        | nil => intro a; exact Nat.le_refl a
        | cons U us ihu =>
          intro a; rw [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left _ _) (ihu _)
      rcases List.mem_cons.mp hT with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right acc T.depth) (Nat.le_trans (hge ss _) hle)
      · exact ih (max acc S.depth) hle T hrest
  intro φ hφ
  obtain ⟨S, hSm, hφS⟩ := List.mem_flatMap.mp hφ
  have hSnox : (seqFormula S).hasNoXor = true := by
    rw [seqFormula_hasNoXor]
    exact List.all_eq_true.mp π.no_xor S hSm
  have hSd : S.depth ≤ d := hmax (ac0FregeRun [] π.steps) 0 π.depth_le S hSm
  refine ⟨subformulas_hasNoXor (seqFormula S) φ hSnox hφS, ?_⟩
  have h1 := subformulas_depth_le (seqFormula S) φ hφS
  rw [seqFormula_depth] at h1
  omega

/-- `proofClosure π` is closed under taking subformulas. -/
theorem proofClosure_closed {n d : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : AC0FregeDerivation cnf d target) {φ ψ : AC02Formula n}
    (hφ : φ ∈ proofClosure π) (hψ : ψ ∈ subformulas φ) :
    ψ ∈ proofClosure π := by
  obtain ⟨S, hSm, hφS⟩ := List.mem_flatMap.mp hφ
  exact List.mem_flatMap.mpr ⟨S, hSm, subformulas_trans (seqFormula S) φ ψ hφS hψ⟩

mutual
  /-- Total structural `k`-evaluation mapping every XOR-free `AC02Formula ((n + 1) * n)` to a
  `PHPTree n` along a monotone chain of partial matchings `ρ : Nat → PMatch n`. -/
  def kevalTree {n : Nat} (ρ : Nat → PMatch n) : AC02Formula ((n + 1) * n) → PHPTree n
    | .const b => .leaf b
    | .var v =>
        let p := decodePhpVar n v
        .queryPigeon p.1 (fun j' => .leaf (decide (j' = p.2)))
    | .neg φ => (kevalTree ρ φ).neg
    | .orList fs =>
        let r := AC02Formula.depth.maxDepth fs
        canonPHPTree (kevalTrueDiffs ρ r fs) (ρ (r + 1))
    | .andList fs =>
        let r := AC02Formula.depth.maxDepth fs
        (canonPHPTree (kevalFalseDiffs ρ r fs) (ρ (r + 1))).neg
    | .xorList _ => .leaf false

  /-- Disjunction of true-branch deltas of `fs` relative to `ρ r`. -/
  def kevalTrueDiffs {n : Nat} (ρ : Nat → PMatch n) (r : Nat) :
      List (AC02Formula ((n + 1) * n)) → List (PMatch n)
    | [] => []
    | f :: fs => (kevalTree ρ f).trueDiffs (ρ r) ++ kevalTrueDiffs ρ r fs

  /-- Disjunction of false-branch deltas of `fs` (true deltas of `¬f`) relative to `ρ r`. -/
  def kevalFalseDiffs {n : Nat} (ρ : Nat → PMatch n) (r : Nat) :
      List (AC02Formula ((n + 1) * n)) → List (PMatch n)
    | [] => []
    | f :: fs => (kevalTree ρ f).neg.trueDiffs (ρ r) ++ kevalFalseDiffs ρ r fs
end

private theorem mem_kevalTrueDiffs_iff {n : Nat} (ρ : Nat → PMatch n) (r : Nat) :
    ∀ (fs : List (AC02Formula ((n + 1) * n))) (δ : PMatch n),
      δ ∈ kevalTrueDiffs ρ r fs ↔ ∃ f ∈ fs, δ ∈ (kevalTree ρ f).trueDiffs (ρ r)
  | [], _ => by simp [kevalTrueDiffs]
  | f :: fs, δ => by
    simp only [kevalTrueDiffs, List.mem_append, mem_kevalTrueDiffs_iff ρ r fs δ]
    constructor
    · rintro (h | ⟨g, hg, hδ⟩)
      · exact ⟨f, List.mem_cons_self, h⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, hδ⟩
    · rintro ⟨g, hg, hδ⟩
      rcases List.mem_cons.mp hg with rfl | hrest
      · exact Or.inl hδ
      · exact Or.inr ⟨g, hrest, hδ⟩

private theorem mem_kevalFalseDiffs_iff {n : Nat} (ρ : Nat → PMatch n) (r : Nat) :
    ∀ (fs : List (AC02Formula ((n + 1) * n))) (δ : PMatch n),
      δ ∈ kevalFalseDiffs ρ r fs ↔ ∃ f ∈ fs, δ ∈ (kevalTree ρ f).neg.trueDiffs (ρ r)
  | [], _ => by simp [kevalFalseDiffs]
  | f :: fs, δ => by
    simp only [kevalFalseDiffs, List.mem_append, mem_kevalFalseDiffs_iff ρ r fs δ]
    constructor
    · rintro (h | ⟨g, hg, hδ⟩)
      · exact ⟨f, List.mem_cons_self, h⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, hδ⟩
    · rintro ⟨g, hg, hδ⟩
      rcases List.mem_cons.mp hg with rfl | hrest
      · exact Or.inl hδ
      · exact Or.inr ⟨g, hrest, hδ⟩

mutual
  /-- Prefix congruence: `kevalTree ρ φ` depends only on `ρ k` for `k ≤ φ.depth`. -/
  theorem kevalTree_congr {n : Nat} (ρ₁ ρ₂ : Nat → PMatch n) :
      ∀ (φ : AC02Formula ((n + 1) * n)),
        (∀ k ≤ φ.depth, ρ₁ k = ρ₂ k) → kevalTree ρ₁ φ = kevalTree ρ₂ φ
    | .const _, _ => rfl
    | .var _, _ => rfl
    | .neg φ, h => by
        dsimp only [kevalTree]
        exact congrArg PHPTree.neg (kevalTree_congr ρ₁ ρ₂ φ h)
    | .orList fs, h => by
        dsimp only [kevalTree]
        have hr1 : ρ₁ (AC02Formula.depth.maxDepth fs + 1) = ρ₂ (AC02Formula.depth.maxDepth fs + 1) :=
          h _ (by dsimp only [AC02Formula.depth]; omega)
        have hdiffs := kevalTrueDiffs_congr ρ₁ ρ₂ (AC02Formula.depth.maxDepth fs) fs
          (fun k hk => h k (by dsimp only [AC02Formula.depth]; omega)) (fun _ _ => Nat.le_refl _)
          (fun f hf => depth_le_maxDepth_of_mem fs f hf)
        rw [hr1, hdiffs]
    | .andList fs, h => by
        dsimp only [kevalTree]
        have hr1 : ρ₁ (AC02Formula.depth.maxDepth fs + 1) = ρ₂ (AC02Formula.depth.maxDepth fs + 1) :=
          h _ (by dsimp only [AC02Formula.depth]; omega)
        have hdiffs := kevalFalseDiffs_congr ρ₁ ρ₂ (AC02Formula.depth.maxDepth fs) fs
          (fun k hk => h k (by dsimp only [AC02Formula.depth]; omega)) (fun _ _ => Nat.le_refl _)
          (fun f hf => depth_le_maxDepth_of_mem fs f hf)
        rw [hr1, hdiffs]
    | .xorList _, _ => rfl

  private theorem kevalTrueDiffs_congr {n : Nat} (ρ₁ ρ₂ : Nat → PMatch n) (r : Nat) :
      ∀ (fs : List (AC02Formula ((n + 1) * n))),
        (∀ k ≤ r, ρ₁ k = ρ₂ k) →
        (∀ _f ∈ fs, r ≤ r) →
        (∀ f ∈ fs, f.depth ≤ r) →
        kevalTrueDiffs ρ₁ r fs = kevalTrueDiffs ρ₂ r fs
    | [], _, _, _ => rfl
    | f :: fs, hρ, _, hd => by
        dsimp only [kevalTrueDiffs]
        have hf : kevalTree ρ₁ f = kevalTree ρ₂ f :=
          kevalTree_congr ρ₁ ρ₂ f fun k hk => hρ k (Nat.le_trans hk (hd f List.mem_cons_self))
        rw [hf, hρ r (Nat.le_refl r),
          kevalTrueDiffs_congr ρ₁ ρ₂ r fs hρ (fun _ _ => Nat.le_refl _)
            (fun g hg => hd g (List.mem_cons_of_mem _ hg))]

  private theorem kevalFalseDiffs_congr {n : Nat} (ρ₁ ρ₂ : Nat → PMatch n) (r : Nat) :
      ∀ (fs : List (AC02Formula ((n + 1) * n))),
        (∀ k ≤ r, ρ₁ k = ρ₂ k) →
        (∀ _f ∈ fs, r ≤ r) →
        (∀ f ∈ fs, f.depth ≤ r) →
        kevalFalseDiffs ρ₁ r fs = kevalFalseDiffs ρ₂ r fs
    | [], _, _, _ => rfl
    | f :: fs, hρ, _, hd => by
        dsimp only [kevalFalseDiffs]
        have hf : kevalTree ρ₁ f = kevalTree ρ₂ f :=
          kevalTree_congr ρ₁ ρ₂ f fun k hk => hρ k (Nat.le_trans hk (hd f List.mem_cons_self))
        rw [hf, hρ r (Nat.le_refl r),
          kevalFalseDiffs_congr ρ₁ ρ₂ r fs hρ (fun _ _ => Nat.le_refl _)
            (fun g hg => hd g (List.mem_cons_of_mem _ hg))]
end

/-- Backwards shrinkage tower: `towerUp s 0 = 8 * s`, `towerUp s (k + 1) = 64 * s * (towerUp s k) ^ 4`. -/
def towerUp (s : Nat) : Nat → Nat
  | 0 => 8 * s
  | k + 1 => 64 * s * (towerUp s k) ^ 4

/-- Every level of the tower leaves at least `8 * s` free holes. -/
theorem towerUp_ge (s : Nat) (hs : 1 ≤ s) : ∀ k : Nat, 8 * s ≤ towerUp s k
  | 0 => Nat.le_refl _
  | k + 1 => by
    dsimp only [towerUp]
    have hpos : 1 ≤ (towerUp s k) ^ 4 := Nat.pow_pos (by have := towerUp_ge s hs k; omega)
    have hmul : 64 * s * 1 ≤ 64 * s * (towerUp s k) ^ 4 := Nat.mul_le_mul_left _ hpos
    omega

/-- Explicit integer upper bound `towerUp s k ≤ (64 * s) ^ (5 ^ k)`. -/
theorem towerUp_le_pow (s : Nat) (hs : 1 ≤ s) : ∀ k : Nat, towerUp s k ≤ (64 * s) ^ (5 ^ k)
  | 0 => by simp only [towerUp, Nat.pow_zero, Nat.pow_one]; omega
  | k + 1 => by
    dsimp only [towerUp]
    have ih := towerUp_le_pow s hs k
    have hpow4 : (towerUp s k) ^ 4 ≤ ((64 * s) ^ (5 ^ k)) ^ 4 := Nat.pow_le_pow_left ih 4
    have hbase : 1 ≤ 64 * s := by omega
    have hexp : 1 + 4 * 5 ^ k ≤ 5 ^ (k + 1) := by
      have h5 : 1 ≤ 5 ^ k := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]; omega
    calc 64 * s * (towerUp s k) ^ 4
        ≤ 64 * s * ((64 * s) ^ (5 ^ k)) ^ 4 := Nat.mul_le_mul_left _ hpow4
      _ = (64 * s) ^ 1 * (64 * s) ^ (5 ^ k * 4) := by rw [Nat.pow_one, ← Nat.pow_mul]
      _ = (64 * s) ^ (1 + 4 * 5 ^ k) := by rw [← Nat.pow_add, Nat.mul_comm (5 ^ k) 4]
      _ ≤ (64 * s) ^ (5 ^ (k + 1)) := Nat.pow_le_pow_right (by omega) hexp

private theorem towerUp_switching_ineq (s k S m : Nat) (hs : 2 ≤ s)
    (hS : S < 2 ^ s) (hm : towerUp s (k + 1) ≤ m) :
    let ℓ := towerUp s k
    S * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s < (m - ℓ + 1) ^ s := by
  intro ℓ
  have hℓ : 8 * s ≤ ℓ := towerUp_ge s (by omega) k
  have hApos : 0 < 2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2 := by
    have h1 : 0 < ℓ ^ 2 := Nat.pow_pos (by omega)
    have h2 : 0 < (ℓ + 1) ^ 2 := Nat.pow_pos (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by omega) h1) h2
  have hApow_pos : 0 < (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s := Nat.pow_pos hApos
  have hstep1 : S * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s <
      (2 * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2)) ^ s := by
    calc S * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s
        < 2 ^ s * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s :=
            Nat.mul_lt_mul_of_pos_right hS hApow_pos
      _ = (2 * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2)) ^ s := (Nat.mul_pow _ _ _).symm
  have hlp1 : (ℓ + 1) ^ 2 ≤ 4 * ℓ ^ 2 := by
    have h2l : ℓ + 1 ≤ 2 * ℓ := by omega
    calc (ℓ + 1) ^ 2 ≤ (2 * ℓ) ^ 2 := Nat.pow_le_pow_left h2l 2
      _ = 4 * ℓ ^ 2 := by rw [Nat.mul_pow]
  have h2A : 2 * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2) ≤ 32 * s * ℓ ^ 4 := by
    have h4 : ℓ ^ 2 * ℓ ^ 2 = ℓ ^ 4 := by rw [← Nat.pow_add]
    have h8 : 2 * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2) = 8 * s * ℓ ^ 2 * (ℓ + 1) ^ 2 := by
      calc 2 * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2)
          = (2 * (2 * 2)) * s * ℓ ^ 2 * (ℓ + 1) ^ 2 := by
              simp only [Nat.mul_assoc]
        _ = 8 * s * ℓ ^ 2 * (ℓ + 1) ^ 2 := rfl
    have h32 : 8 * s * ℓ ^ 2 * (4 * ℓ ^ 2) = 32 * s * (ℓ ^ 2 * ℓ ^ 2) := by
      calc 8 * s * ℓ ^ 2 * (4 * ℓ ^ 2)
          = 8 * 4 * s * (ℓ ^ 2 * ℓ ^ 2) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 32 * s * (ℓ ^ 2 * ℓ ^ 2) := rfl
    calc 2 * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2)
        = 8 * s * ℓ ^ 2 * (ℓ + 1) ^ 2 := h8
      _ ≤ 8 * s * ℓ ^ 2 * (4 * ℓ ^ 2) := Nat.mul_le_mul_left _ hlp1
      _ = 32 * s * (ℓ ^ 2 * ℓ ^ 2) := h32
      _ = 32 * s * ℓ ^ 4 := by rw [h4]
  have hℓ_le : ℓ ≤ 32 * s * ℓ ^ 4 := by
    have hℓ3 : 1 ≤ ℓ ^ 3 := Nat.pow_pos (by omega)
    have hpow4 : ℓ * ℓ ^ 3 = ℓ ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    calc ℓ = 1 * (ℓ * 1) := by omega
      _ ≤ (32 * s) * (ℓ * ℓ ^ 3) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left ℓ hℓ3)
      _ = 32 * s * ℓ ^ 4 := by rw [hpow4]
  have hm_ge : 64 * s * ℓ ^ 4 ≤ m := hm
  have hdouble : 64 * s * ℓ ^ 4 = 2 * (32 * s * ℓ ^ 4) := by
    calc 64 * s * ℓ ^ 4 = (2 * 32) * s * ℓ ^ 4 := rfl
      _ = 2 * (32 * s * ℓ ^ 4) := by rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc 32]
  have hbase_le : 2 * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2) ≤ m - ℓ + 1 := by omega
  exact Nat.lt_of_lt_of_le hstep1 (Nat.pow_le_pow_left hbase_le s)

private theorem height_kevalTree_var {n : Nat} (v : Fin ((n + 1) * n)) :
    (PHPTree.queryPigeon (decodePhpVar n v).1
      (fun j' => .leaf (decide (j' = (decodePhpVar n v).2)))).height = 1 := by
  dsimp only [PHPTree.height]
  have h0 : ∀ (l : List (Fin n)) (init : Nat),
      l.foldl (fun acc (_ : Fin n) => max acc 0) init = init := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ _ ih => intro init; rw [List.foldl_cons, Nat.max_zero, ih]
  rw [h0]

private theorem kevalTree_depth_zero_height {n : Nat} (ρ : Nat → PMatch n) (s : Nat) (hs : 1 ≤ s) :
    ∀ (ψ : AC02Formula ((n + 1) * n)), ψ.hasNoXor = true → ψ.depth = 0 →
      (kevalTree ρ ψ).height ≤ 2 * s
  | .const _, _, _ => by rw [kevalTree, PHPTree.height]; omega
  | .var v, _, _ => by dsimp only [kevalTree]; rw [height_kevalTree_var]; omega
  | .neg ψ, hnx, hd => by
      dsimp only [kevalTree]; rw [PHPTree.height_neg]
      exact kevalTree_depth_zero_height ρ s hs ψ hnx hd
  | .andList _, _, hd => by dsimp only [AC02Formula.depth] at hd; omega
  | .orList _, _, hd => by dsimp only [AC02Formula.depth] at hd; omega
  | .xorList _, hnx, _ => by cases hnx

private theorem kevalTree_neg_step_height {n : Nat} (ρ ρ' : Nat → PMatch n) (r s : Nat) (hs : 1 ≤ s)
    (Γ : List (AC02Formula ((n + 1) * n)))
    (hΓnox : ∀ φ ∈ Γ, φ.hasNoXor = true)
    (hΓclosed : ∀ φ ∈ Γ, ∀ ψ ∈ subformulas φ, ψ ∈ Γ)
    (hρ'_eq_le : ∀ k ≤ r, ρ' k = ρ k)
    (hheight_r : ∀ φ ∈ Γ, φ.depth ≤ r → (kevalTree ρ φ).height ≤ 2 * s)
    (hgate_or : ∀ fs, AC02Formula.orList fs ∈ Γ → AC02Formula.depth.maxDepth fs = r →
      (canonPHPTree (kevalTrueDiffs ρ r fs) (ρ' (r + 1))).height ≤ 2 * s)
    (hgate_and : ∀ fs, AC02Formula.andList fs ∈ Γ → AC02Formula.depth.maxDepth fs = r →
      (canonPHPTree (kevalFalseDiffs ρ r fs) (ρ' (r + 1))).height ≤ 2 * s) :
    ∀ ψ : AC02Formula ((n + 1) * n), ψ ∈ Γ → ψ.depth ≤ r + 1 →
      (kevalTree ρ' ψ).height ≤ 2 * s
  | .const _, _, _ => by rw [kevalTree, PHPTree.height]; omega
  | .var v, _, _ => by dsimp only [kevalTree]; rw [height_kevalTree_var]; omega
  | .neg χ, hχΓ, hχd => by
      dsimp only [kevalTree]; rw [PHPTree.height_neg]
      exact kevalTree_neg_step_height ρ ρ' r s hs Γ hΓnox hΓclosed hρ'_eq_le hheight_r
        hgate_or hgate_and χ
        (hΓclosed (.neg χ) hχΓ χ (List.mem_cons_of_mem _ (mem_subformulas_self χ))) hχd
  | .xorList _, hχΓ, _ => by have := hΓnox _ hχΓ; cases this
  | .orList fs, hχΓ, hχd => by
      by_cases hle_r : (AC02Formula.orList fs).depth ≤ r
      · rw [kevalTree_congr ρ' ρ _ fun k hk => hρ'_eq_le k (Nat.le_trans hk hle_r)]
        exact hheight_r _ hχΓ hle_r
      · have hmd : AC02Formula.depth.maxDepth fs = r := by
          dsimp only [AC02Formula.depth] at hχd hle_r; omega
        dsimp only [kevalTree]
        have hdiffs : kevalTrueDiffs ρ' (AC02Formula.depth.maxDepth fs) fs =
            kevalTrueDiffs ρ r fs := by
          rw [hmd]
          exact kevalTrueDiffs_congr ρ' ρ r fs hρ'_eq_le (fun _ _ => Nat.le_refl _)
            (fun f hf => hmd ▸ depth_le_maxDepth_of_mem fs f hf)
        rw [hdiffs, hmd]
        exact hgate_or fs hχΓ hmd
  | .andList fs, hχΓ, hχd => by
      by_cases hle_r : (AC02Formula.andList fs).depth ≤ r
      · rw [kevalTree_congr ρ' ρ _ fun k hk => hρ'_eq_le k (Nat.le_trans hk hle_r)]
        exact hheight_r _ hχΓ hle_r
      · have hmd : AC02Formula.depth.maxDepth fs = r := by
          dsimp only [AC02Formula.depth] at hχd hle_r; omega
        dsimp only [kevalTree]
        rw [PHPTree.height_neg]
        have hdiffs : kevalFalseDiffs ρ' (AC02Formula.depth.maxDepth fs) fs =
            kevalFalseDiffs ρ r fs := by
          rw [hmd]
          exact kevalFalseDiffs_congr ρ' ρ r fs hρ'_eq_le (fun _ _ => Nat.le_refl _)
            (fun f hf => hmd ▸ depth_le_maxDepth_of_mem fs f hf)
        rw [hdiffs, hmd]
        exact hgate_and fs hχΓ hmd

/-- Extract the DNF associated with a depth-`(r + 1)` gate formula under chain `ρ`. -/
def gateDNF {n : Nat} (ρ : Nat → PMatch n) (r : Nat) :
    AC02Formula ((n + 1) * n) → Option (List (PMatch n))
  | .orList fs =>
      if AC02Formula.depth.maxDepth fs = r then some (kevalTrueDiffs ρ r fs) else none
  | .andList fs =>
      if AC02Formula.depth.maxDepth fs = r then some (kevalFalseDiffs ρ r fs) else none
  | _ => none

/-- **Iterated PHP-Switching Depth Collapse (`iterated_php_switching_collapse`):**
Given any subformula-closed list `Γ` of XOR-free formulas of depth `≤ D` with `Γ.length < 2 ^ s`
(`2 ≤ s`) and `towerUp s D ≤ n`, there exists a monotone matching chain `ρ : Nat → PMatch n`
leaving at least `8 * s` free holes at level `D` (`8 * s ≤ n - (ρ D).size`) such that every
`φ ∈ Γ` with `φ.depth ≤ D` has `(kevalTree ρ φ).height ≤ 2 * s`. -/
theorem iterated_php_switching_collapse {n : Nat} (D s : Nat) (hs : 2 ≤ s)
    (hn : towerUp s D ≤ n)
    (Γ : List (AC02Formula ((n + 1) * n)))
    (hΓlen : Γ.length < 2 ^ s)
    (hΓnox : ∀ φ ∈ Γ, φ.hasNoXor = true)
    (hΓclosed : ∀ φ ∈ Γ, ∀ ψ ∈ subformulas φ, ψ ∈ Γ) :
    ∃ ρ : Nat → PMatch n,
      (∀ r, (ρ r).le (ρ (r + 1))) ∧
      8 * s ≤ n - (ρ D).size ∧
      ∀ φ ∈ Γ, φ.depth ≤ D → (kevalTree ρ φ).height ≤ 2 * s := by
  have hbuild : ∀ r : Nat, r ≤ D →
      ∃ ρ : Nat → PMatch n,
        (∀ k, (ρ k).le (ρ (k + 1))) ∧
        towerUp s (D - r) ≤ n - (ρ r).size ∧
        ∀ φ ∈ Γ, φ.depth ≤ r → (kevalTree ρ φ).height ≤ 2 * s := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ => PMatch.empty n, fun _ => (PMatch.empty n).le_refl, ?_, fun φ hφ hφd => ?_⟩
      · rw [PMatch.size_empty, Nat.sub_zero, Nat.sub_zero]; exact hn
      · exact kevalTree_depth_zero_height (fun _ => PMatch.empty n) s (by omega) φ
          (hΓnox φ hφ) (Nat.eq_zero_of_le_zero hφd)
    | succ r ih =>
      intro hrD
      obtain ⟨ρ, hmono, hfree_r, hheight_r⟩ := ih (Nat.le_of_succ_le hrD)
      let ℓ := towerUp s (D - (r + 1))
      let ℱ : List (List (PMatch n)) := Γ.filterMap (gateDNF ρ r)
      have hℱlen : ℱ.length ≤ Γ.length := List.length_filterMap_le (gateDNF ρ r) Γ
      have hℱsz : ∀ F ∈ ℱ, ∀ C ∈ F, C.size ≤ 2 * s := by
        intro F hF C hC
        obtain ⟨φ, hφΓ, hgate⟩ := List.mem_filterMap.mp hF
        cases φ with
        | orList fs =>
          dsimp only [gateDNF] at hgate
          by_cases hmd : AC02Formula.depth.maxDepth fs = r
          · simp only [hmd, ↓reduceIte, Option.some.injEq] at hgate
            subst hgate
            obtain ⟨f, hf, hCmem⟩ := (mem_kevalTrueDiffs_iff ρ r fs C).mp hC
            have hfΓ : f ∈ Γ := hΓclosed (.orList fs) hφΓ f
              (List.mem_cons_of_mem _ ((mem_subformulasList_iff fs f).mpr ⟨f, hf, mem_subformulas_self f⟩))
            have hfd : f.depth ≤ r := hmd ▸ depth_le_maxDepth_of_mem fs f hf
            exact Nat.le_trans ((kevalTree ρ f).trueDiffs_sound (ρ r) hCmem).2.1 (hheight_r f hfΓ hfd)
          · simp only [hmd, ↓reduceIte] at hgate; cases hgate
        | andList fs =>
          dsimp only [gateDNF] at hgate
          by_cases hmd : AC02Formula.depth.maxDepth fs = r
          · simp only [hmd, ↓reduceIte, Option.some.injEq] at hgate
            subst hgate
            obtain ⟨f, hf, hCmem⟩ := (mem_kevalFalseDiffs_iff ρ r fs C).mp hC
            have hfΓ : f ∈ Γ := hΓclosed (.andList fs) hφΓ f
              (List.mem_cons_of_mem _ ((mem_subformulasList_iff fs f).mpr ⟨f, hf, mem_subformulas_self f⟩))
            have hfd : f.depth ≤ r := hmd ▸ depth_le_maxDepth_of_mem fs f hf
            have hsz := ((kevalTree ρ f).neg.trueDiffs_sound (ρ r) hCmem).2.1
            rw [PHPTree.height_neg] at hsz
            exact Nat.le_trans hsz (hheight_r f hfΓ hfd)
          · simp only [hmd, ↓reduceIte] at hgate; cases hgate
        | var _ | const _ | neg _ | xorList _ => cases hgate
      have hk_eq : D - r = (D - (r + 1)) + 1 := by omega
      have hfree_r' : towerUp s ((D - (r + 1)) + 1) ≤ n - (ρ r).size := hk_eq ▸ hfree_r
      have hℓ_ge : 8 * s ≤ ℓ := towerUp_ge s (by omega) (D - (r + 1))
      have hℓ_le : ℓ ≤ n - (ρ r).size := by
        have hstep : ℓ ≤ towerUp s ((D - (r + 1)) + 1) := by
          dsimp only [towerUp]
          have h1 : 1 ≤ ℓ ^ 3 := Nat.pow_pos (by omega)
          have h4 : ℓ * ℓ ^ 3 = ℓ ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
          calc ℓ = 1 * (ℓ * 1) := by omega
            _ ≤ (64 * s) * (ℓ * ℓ ^ 3) :=
                Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left ℓ h1)
            _ = 64 * s * ℓ ^ 4 := by rw [h4]
        exact Nat.le_trans hstep hfree_r'
      have hbound : ℱ.length * (2 * (2 * s) * ℓ ^ 2 * (ℓ + 1) ^ 2) ^ s <
          (n - (ρ r).size - ℓ + 1) ^ s :=
        towerUp_switching_ineq s (D - (r + 1)) ℱ.length (n - (ρ r).size) hs
          (Nat.lt_of_le_of_lt hℱlen hΓlen) hfree_r'
      obtain ⟨ρnext, hρle, hρnext_free, hρnext_good⟩ :=
        exists_good_extension_for_family (ρ r) ℓ s (2 * s) (by omega) (by omega) hℓ_le
          ℱ hℱsz hbound
      let ρ' : Nat → PMatch n := fun t => if t ≤ r then ρ t else ρnext
      have hρ'_mono : ∀ k, (ρ' k).le (ρ' (k + 1)) := by
        intro k
        dsimp only [ρ']
        by_cases h1 : k + 1 ≤ r
        · have h0 : k ≤ r := by omega
          simp only [h0, h1, ↓reduceIte]; exact hmono k
        · by_cases h0 : k ≤ r
          · have hkeq : k = r := by omega
            subst hkeq; simp only [Nat.le_refl, h1, ↓reduceIte]; exact hρle
          · simp only [h0, h1, ↓reduceIte]; exact ρnext.le_refl
      have hρ'_eq_le : ∀ k ≤ r, ρ' k = ρ k := fun k hk => by dsimp only [ρ']; simp [hk]
      have hρ'_succ : ρ' (r + 1) = ρnext := by
        dsimp only [ρ']; split
        · omega
        · rfl
      refine ⟨ρ', hρ'_mono, by rw [hρ'_succ, hρnext_free], fun φ hφ hφd => ?_⟩
      exact kevalTree_neg_step_height ρ ρ' r s (by omega) Γ hΓnox hΓclosed hρ'_eq_le hheight_r
        (fun fs hfs hmd => by
          rw [hρ'_succ]
          exact Nat.le_of_lt (hρnext_good _
            (List.mem_filterMap.mpr ⟨.orList fs, hfs, by dsimp only [gateDNF]; simp [hmd]⟩)))
        (fun fs hfs hmd => by
          rw [hρ'_succ]
          exact Nat.le_of_lt (hρnext_good _
            (List.mem_filterMap.mpr ⟨.andList fs, hfs, by dsimp only [gateDNF]; simp [hmd]⟩)))
        φ hφ hφd
  obtain ⟨ρ, hmono, hfree, hheight⟩ := hbuild D (Nat.le_refl D)
  rw [Nat.sub_self] at hfree
  exact ⟨ρ, hmono, hfree, hheight⟩

/-! ## Section 3: Soundness of `k`-Evaluations over `AC0FregeDerivation` & Parametric Size Lower Bound -/

private theorem chain_le_of_le {n : Nat} {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) :
    ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → (ρ r₁).le (ρ r₂)
  | r₁, 0, hle => by
      have heq : r₁ = 0 := Nat.eq_zero_of_le_zero hle
      subst heq; exact (ρ 0).le_refl
  | r₁, r₂ + 1, hle => by
      by_cases heq : r₁ = r₂ + 1
      · subst heq; exact (ρ (r₂ + 1)).le_refl
      · exact PMatch.le_trans (chain_le_of_le hmono (by omega)) (hmono r₂)

private theorem size_union_disjoint {n : Nat} {ρ δ : PMatch n} (hd : δ.disjointFrom ρ) :
    (ρ.union δ (PMatch.compat_of_disjointFrom hd)).size = ρ.size + δ.size := by
  have h1 : ∀ l : List (Fin (n + 1)),
      (l.filter fun x => ((ρ.union δ (PMatch.compat_of_disjointFrom hd)).toFun x).isSome).length =
      (l.filter fun x => (ρ.toFun x).isSome).length +
      (l.filter fun x => (δ.toFun x).isSome).length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      have hu : (ρ.union δ (PMatch.compat_of_disjointFrom hd)).toFun x =
          match ρ.toFun x with | some j => some j | none => δ.toFun x := rfl
      rw [hu]
      cases hρ : ρ.toFun x with
      | none =>
        cases hδ : δ.toFun x <;>
          simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
      | some j =>
        have hδn : δ.toFun x = none := by
          cases hδ : δ.toFun x with
          | none => rfl
          | some j' => have hno := (hd x j' hδ).1; rw [hρ] at hno; cases hno
        simp only [hδn, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
  have hfm : ∀ (m : PMatch n),
      m.size = ((List.finRange (n + 1)).filter fun x => (m.toFun x).isSome).length := by
    intro m; dsimp only [PMatch.size, PMatch.pairs]
    have haux : ∀ l : List (Fin (n + 1)),
        (l.filterMap fun i => (m.toFun i).map (i, ·)).length =
          (l.filter fun i => (m.toFun i).isSome).length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases m.toFun x <;> simp [ih]
    exact haux _
  rw [hfm (ρ.union δ _), h1, ← hfm ρ, ← hfm δ]

/-- Evaluation of a negated `kevalTree` flips the Boolean output. -/
theorem keval_neg_eval {n : Nat} (ρ : Nat → PMatch n) (φ : AC02Formula ((n + 1) * n))
    (σ : PMatch n) :
    (kevalTree ρ (.neg φ)).eval σ = ((kevalTree ρ φ).eval σ).map (!·) := by
  dsimp only [kevalTree]
  exact (kevalTree ρ φ).eval_neg σ

/-- Evaluating an atomic `PHP` variable `phpVar n i j` when `σ.toFun i = some j'`. -/
theorem keval_var_eval_of_toFun {n : Nat} (ρ : Nat → PMatch n) (σ : PMatch n)
    {i : Fin (n + 1)} {j j' : Fin n} (hto : σ.toFun i = some j') :
    (kevalTree ρ (.var (phpVar n i j))).eval σ = some (decide (j' = j)) := by
  dsimp only [kevalTree]
  rw [decodePhpVar_phpVar, PHPTree.eval, hto]; rfl

/-- If `kevalTree ρ (.orList fs)` evaluates to `true` at `σ ≥ ρ D`, some disjunct evaluates to `true`. -/
theorem keval_orList_true_implies {n D : Nat} {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) {fs : List (AC02Formula ((n + 1) * n))}
    (hd : (AC02Formula.orList fs).depth ≤ D) {σ : PMatch n} (hρσ : (ρ D).le σ)
    (hev : (kevalTree ρ (.orList fs)).eval σ = some true) :
    ∃ f ∈ fs, (kevalTree ρ f).eval σ = some true := by
  let r := AC02Formula.depth.maxDepth fs
  have hr1D : r + 1 ≤ D := by dsimp only [AC02Formula.depth] at hd; omega
  have hρr1 : (ρ (r + 1)).le σ := PMatch.le_trans (chain_le_of_le hmono hr1D) hρσ
  have hρr : (ρ r).le σ := PMatch.le_trans (hmono r) hρr1
  obtain ⟨δ, hδmem, hδσ⟩ := canonPHPTree_eval_true (kevalTrueDiffs ρ r fs) hρr1 hev
  obtain ⟨f, hfm, hδf⟩ := (mem_kevalTrueDiffs_iff ρ r fs δ).mp hδmem
  exact ⟨f, hfm, ((kevalTree ρ f).trueDiffs_sound (ρ r) hδf).2.2 σ hρr hδσ⟩

/-- If `kevalTree ρ (.orList fs)` evaluates to `false` at `σ ≥ ρ D`, no disjunct evaluates to `true`. -/
theorem keval_orList_false_implies {n D : Nat} {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) {fs : List (AC02Formula ((n + 1) * n))}
    (hd : (AC02Formula.orList fs).depth ≤ D) {σ : PMatch n} (hρσ : (ρ D).le σ)
    (hev : (kevalTree ρ (.orList fs)).eval σ = some false) :
    ∀ f ∈ fs, (kevalTree ρ f).eval σ ≠ some true := by
  intro f hfm hft
  let r := AC02Formula.depth.maxDepth fs
  have hr1D : r + 1 ≤ D := by dsimp only [AC02Formula.depth] at hd; omega
  have hρr1 : (ρ (r + 1)).le σ := PMatch.le_trans (chain_le_of_le hmono hr1D) hρσ
  have hρr : (ρ r).le σ := PMatch.le_trans (hmono r) hρr1
  obtain ⟨δ, hδf, hδσ⟩ := (kevalTree ρ f).trueDiffs_complete (ρ r) hρr hft
  have hδmem : δ ∈ kevalTrueDiffs ρ r fs := (mem_kevalTrueDiffs_iff ρ r fs δ).mpr ⟨f, hfm, hδf⟩
  have hcompat : σ.compat δ = true := PMatch.compat_of_common_ext σ.le_refl hδσ
  have hincompat := canonPHPTree_eval_false (kevalTrueDiffs ρ r fs) hρr1 hev δ hδmem
  rw [hcompat] at hincompat; cases hincompat

/-- If `kevalTree ρ (.andList fs)` evaluates to `false` at `σ ≥ ρ D`, some conjunct evaluates to `false`. -/
theorem keval_andList_false_implies {n D : Nat} {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) {fs : List (AC02Formula ((n + 1) * n))}
    (hd : (AC02Formula.andList fs).depth ≤ D) {σ : PMatch n} (hρσ : (ρ D).le σ)
    (hev : (kevalTree ρ (.andList fs)).eval σ = some false) :
    ∃ f ∈ fs, (kevalTree ρ f).eval σ = some false := by
  let r := AC02Formula.depth.maxDepth fs
  have hr1D : r + 1 ≤ D := by dsimp only [AC02Formula.depth] at hd; omega
  have hρr1 : (ρ (r + 1)).le σ := PMatch.le_trans (chain_le_of_le hmono hr1D) hρσ
  have hρr : (ρ r).le σ := PMatch.le_trans (hmono r) hρr1
  dsimp only [kevalTree] at hev
  rw [PHPTree.eval_neg] at hev
  have hct : (canonPHPTree (kevalFalseDiffs ρ r fs) (ρ (r + 1))).eval σ = some true := by
    cases hc : (canonPHPTree (kevalFalseDiffs ρ r fs) (ρ (r + 1))).eval σ with
    | none => rw [hc] at hev; cases hev
    | some b =>
      rw [hc] at hev; cases b
      · cases hev
      · rfl
  obtain ⟨δ, hδmem, hδσ⟩ := canonPHPTree_eval_true (kevalFalseDiffs ρ r fs) hρr1 hct
  obtain ⟨f, hfm, hδf⟩ := (mem_kevalFalseDiffs_iff ρ r fs δ).mp hδmem
  have hnf := ((kevalTree ρ f).neg.trueDiffs_sound (ρ r) hδf).2.2 σ hρr hδσ
  rw [PHPTree.eval_neg] at hnf
  cases hf : (kevalTree ρ f).eval σ with
  | none => rw [hf] at hnf; cases hnf
  | some b =>
    rw [hf] at hnf; cases b
    · exact ⟨f, hfm, hf⟩
    · cases hnf

/-- If `kevalTree ρ (.andList fs)` evaluates to `true` at `σ ≥ ρ D`, no conjunct evaluates to `false`. -/
theorem keval_andList_true_implies {n D : Nat} {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) {fs : List (AC02Formula ((n + 1) * n))}
    (hd : (AC02Formula.andList fs).depth ≤ D) {σ : PMatch n} (hρσ : (ρ D).le σ)
    (hev : (kevalTree ρ (.andList fs)).eval σ = some true) :
    ∀ f ∈ fs, (kevalTree ρ f).eval σ ≠ some false := by
  intro f hfm hff
  let r := AC02Formula.depth.maxDepth fs
  have hr1D : r + 1 ≤ D := by dsimp only [AC02Formula.depth] at hd; omega
  have hρr1 : (ρ (r + 1)).le σ := PMatch.le_trans (chain_le_of_le hmono hr1D) hρσ
  have hρr : (ρ r).le σ := PMatch.le_trans (hmono r) hρr1
  dsimp only [kevalTree] at hev
  rw [PHPTree.eval_neg] at hev
  have hcf : (canonPHPTree (kevalFalseDiffs ρ r fs) (ρ (r + 1))).eval σ = some false := by
    cases hc : (canonPHPTree (kevalFalseDiffs ρ r fs) (ρ (r + 1))).eval σ with
    | none => rw [hc] at hev; cases hev
    | some b =>
      rw [hc] at hev; cases b
      · rfl
      · cases hev
  have hnf : (kevalTree ρ f).neg.eval σ = some true := by rw [PHPTree.eval_neg, hff]; rfl
  obtain ⟨δ, hδf, hδσ⟩ := (kevalTree ρ f).neg.trueDiffs_complete (ρ r) hρr hnf
  have hδmem : δ ∈ kevalFalseDiffs ρ r fs := (mem_kevalFalseDiffs_iff ρ r fs δ).mpr ⟨f, hfm, hδf⟩
  have hcompat : σ.compat δ = true := PMatch.compat_of_common_ext σ.le_refl hδσ
  have hincompat := canonPHPTree_eval_false (kevalFalseDiffs ρ r fs) hρr1 hcf δ hδmem
  rw [hcompat] at hincompat; cases hincompat

private theorem keval_seqFormula_false_disj {n D : Nat} {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) {S : AC0Sequent ((n + 1) * n)}
    (hd : (seqFormula S).depth ≤ D) {σ : PMatch n} (hρσ : (ρ D).le σ)
    (hev : (kevalTree ρ (seqFormula S)).eval σ = some false) :
    (∀ φ ∈ S.lhs, (kevalTree ρ φ).eval σ ≠ some false) ∧
    (∀ ψ ∈ S.rhs, (kevalTree ρ ψ).eval σ ≠ some true) := by
  have hall := keval_orList_false_implies hmono hd hρσ hev
  refine ⟨fun φ hφ hff => ?_, fun ψ hψ hψt => ?_⟩
  · have hmem : .neg φ ∈ S.lhs.map .neg ++ S.rhs :=
      List.mem_append_left _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
    exact hall (.neg φ) hmem (by rw [keval_neg_eval, hff]; rfl)
  · exact hall ψ (List.mem_append_right _ hψ) hψt

private theorem keval_seqFormula_true_witness {n D : Nat} {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) {S : AC0Sequent ((n + 1) * n)}
    (hd : (seqFormula S).depth ≤ D) {σ : PMatch n} (hρσ : (ρ D).le σ)
    (hev : (kevalTree ρ (seqFormula S)).eval σ = some true) :
    (∃ φ ∈ S.lhs, (kevalTree ρ φ).eval σ = some false) ∨
    (∃ ψ ∈ S.rhs, (kevalTree ρ ψ).eval σ = some true) := by
  obtain ⟨χ, hχmem, hχt⟩ := keval_orList_true_implies hmono hd hρσ hev
  rcases List.mem_append.mp hχmem with hL | hR
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hL
    rw [keval_neg_eval] at hχt
    cases hφe : (kevalTree ρ φ).eval σ with
    | none => rw [hφe] at hχt; cases hχt
    | some b =>
      rw [hφe] at hχt; cases b
      · exact Or.inl ⟨φ, hφ, hφe⟩
      · cases hχt
  · exact Or.inr ⟨χ, hR, hχt⟩

private theorem allTrue_of_refute_false {n D s : Nat} {ρ : Nat → PMatch n}
    {S : AC0Sequent ((n + 1) * n)}
    (hheight : (kevalTree ρ (seqFormula S)).height ≤ 2 * s)
    (hrefute : ∀ σ₀ : PMatch n, (ρ D).le σ₀ → σ₀.size ≤ (ρ D).size + 2 * s →
      (kevalTree ρ (seqFormula S)).eval σ₀ = some false → False) :
    (kevalTree ρ (seqFormula S)).allTrue (ρ D) := by
  intro δ b hmem
  cases b with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨hd, hsz, hev⟩ := (kevalTree ρ (seqFormula S)).branchDiffs_sound (ρ D) hmem
    let σ₀ := (ρ D).union δ (PMatch.compat_of_disjointFrom hd)
    have hσsz : σ₀.size ≤ (ρ D).size + 2 * s := by
      rw [size_union_disjoint hd]; omega
    exact hrefute σ₀ ((ρ D).le_union_left δ _) hσsz (hev hd)

private theorem eval_premise_ext {n D s : Nat} {ρ : Nat → PMatch n}
    {S : AC0Sequent ((n + 1) * n)} (hall : (kevalTree ρ (seqFormula S)).allTrue (ρ D))
    (hheight : (kevalTree ρ (seqFormula S)).height ≤ 2 * s)
    {σ : PMatch n} (hρσ : (ρ D).le σ) (hsz : σ.size + 2 * s ≤ n) :
    ∃ σ' : PMatch n, σ.le σ' ∧ σ'.size ≤ σ.size + 2 * s ∧
      (kevalTree ρ (seqFormula S)).eval σ' = some true := by
  obtain ⟨σ', hσσ', hsz', b, hev⟩ :=
    (kevalTree ρ (seqFormula S)).exists_ext_eval σ (by omega)
  have hb : b = true :=
    (kevalTree ρ (seqFormula S)).eval_eq_true_of_allTrue hall (PMatch.le_trans hρσ hσσ') hev
  subst hb
  exact ⟨σ', hσσ', by omega, hev⟩

private theorem mem_of_seqFormula_lhs {n : Nat} {Γ : List (AC02Formula n)}
    {S : AC0Sequent n} {φ : AC02Formula n}
    (hS : seqFormula S ∈ Γ)
    (hclosed : ∀ χ ∈ Γ, ∀ ψ ∈ subformulas χ, ψ ∈ Γ)
    (hφ : φ ∈ S.lhs) : φ ∈ Γ := by
  have hneg : .neg φ ∈ S.lhs.map .neg ++ S.rhs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
  have hsub1 : .neg φ ∈ subformulas (seqFormula S) :=
    List.mem_cons_of_mem _ ((mem_subformulasList_iff _ _).mpr ⟨.neg φ, hneg, mem_subformulas_self _⟩)
  have hsub2 : φ ∈ subformulas (.neg φ) := List.mem_cons_of_mem _ (mem_subformulas_self φ)
  exact hclosed _ (hclosed _ hS _ hsub1) _ hsub2

private theorem mem_of_seqFormula_rhs {n : Nat} {Γ : List (AC02Formula n)}
    {S : AC0Sequent n} {ψ : AC02Formula n}
    (hS : seqFormula S ∈ Γ)
    (hclosed : ∀ χ ∈ Γ, ∀ θ ∈ subformulas χ, θ ∈ Γ)
    (hψ : ψ ∈ S.rhs) : ψ ∈ Γ := by
  have hsub : ψ ∈ subformulas (seqFormula S) :=
    List.mem_cons_of_mem _ ((mem_subformulasList_iff _ _).mpr
      ⟨ψ, List.mem_append_right _ hψ, mem_subformulas_self _⟩)
  exact hclosed _ hS _ hsub

private theorem phpCNF_clause_cases {n : Nat} {c : Clause ((n + 1) * n)} (hc : c ∈ phpCNF n) :
    (∃ i : Fin (n + 1), c = phpTotalityClause n i) ∨
    (∃ i₁ i₂ : Fin (n + 1), i₁.val < i₂.val ∧ ∃ j : Fin n, c = phpInjectivityClause n i₁ i₂ j) := by
  dsimp only [phpCNF] at hc
  rcases List.mem_append.mp hc with htot | hinj
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
    exact Or.inl ⟨i, rfl⟩
  · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj
    obtain ⟨i₂, h2m, h2⟩ := List.mem_flatMap.mp h1
    have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp h2m).2
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
    exact Or.inr ⟨i₁, i₂, hlt, j, rfl⟩

/-- **Local `k`-Evaluation Soundness for `AC0FregeStep` (`keval_step_sound`):**
Every valid step of `AC0FregeStep` over `phpCNF n` preserves `(kevalTree ρ (seqFormula S)).allTrue (ρ D)`
whenever all subformulas in `Γ` have height `≤ 2 * s` and `8 * s ≤ n - (ρ D).size`. -/
theorem keval_step_sound {n D s : Nat} {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) (hs : 2 ≤ s) (hfree : 8 * s ≤ n - (ρ D).size)
    (Γ : List (AC02Formula ((n + 1) * n)))
    (hΓclosed : ∀ φ ∈ Γ, ∀ ψ ∈ subformulas φ, ψ ∈ Γ)
    (hΓdepth : ∀ φ ∈ Γ, φ.depth ≤ D)
    (hΓheight : ∀ φ ∈ Γ, (kevalTree ρ φ).height ≤ 2 * s)
    {prev : List (AC0Sequent ((n + 1) * n))} {step : AC0FregeStep ((n + 1) * n)}
    (hv : step.isValid (phpCNF n) prev = true)
    (hprev_Γ : ∀ S ∈ prev, seqFormula S ∈ Γ)
    (hstep_Γ : seqFormula step.sequent ∈ Γ)
    (hprev_ok : ∀ S ∈ prev, (kevalTree ρ (seqFormula S)).allTrue (ρ D)) :
    (kevalTree ρ (seqFormula step.sequent)).allTrue (ρ D) := by
  have hconcl_h : (kevalTree ρ (seqFormula step.sequent)).height ≤ 2 * s := hΓheight _ hstep_Γ
  have hconcl_d : (seqFormula step.sequent).depth ≤ D := hΓdepth _ hstep_Γ
  have hρD_le : (ρ D).size + 8 * s ≤ n := by have := (ρ D).size_le; omega
  refine allTrue_of_refute_false hconcl_h fun σ₀ hρσ₀ hσ₀sz hσ₀f => ?_
  cases step with
  | ax φ =>
    have hφΓ : φ ∈ Γ := mem_of_seqFormula_rhs hstep_Γ hΓclosed List.mem_cons_self
    have hφh : (kevalTree ρ φ).height ≤ 2 * s := hΓheight φ hφΓ
    obtain ⟨σ₁, hσ₀₁, _, b, hφev⟩ := (kevalTree ρ φ).exists_ext_eval σ₀ (by omega)
    have hdisj := keval_seqFormula_false_disj hmono hconcl_d (PMatch.le_trans hρσ₀ hσ₀₁)
      ((kevalTree ρ _).eval_mono hσ₀₁ hσ₀f)
    cases b
    · exact hdisj.1 φ List.mem_cons_self hφev
    · exact hdisj.2 φ List.mem_cons_self hφev
  | constFalseL =>
    have hdisj := keval_seqFormula_false_disj hmono hconcl_d hρσ₀ hσ₀f
    exact hdisj.1 (.const false) List.mem_cons_self rfl
  | constTrueR =>
    have hdisj := keval_seqFormula_false_disj hmono hconcl_d hρσ₀ hσ₀f
    exact hdisj.2 (.const true) List.mem_cons_self rfl
  | hyp c =>
    have hc_mem : c ∈ phpCNF n := of_decide_eq_true hv
    have hclΓ : clauseToAC02 c ∈ Γ := mem_of_seqFormula_rhs hstep_Γ hΓclosed List.mem_cons_self
    have hcl_h : (kevalTree ρ (clauseToAC02 c)).height ≤ 2 * s := hΓheight _ hclΓ
    have hcl_d : (clauseToAC02 c).depth ≤ D := hΓdepth _ hclΓ
    -- Construct a 1-edge extension σ₁ making some literal of clauseToAC02 c evaluate to true.
    have hex_lit : ∃ (σ₁ : PMatch n) (lf : AC02Formula ((n + 1) * n)),
        σ₀.le σ₁ ∧ σ₁.size ≤ σ₀.size + 1 ∧
        lf ∈ c.map litToAC02 ∧ (kevalTree ρ lf).eval σ₁ = some true := by
      rcases phpCNF_clause_cases hc_mem with ⟨i, rfl⟩ | ⟨i₁, i₂, hlt, j, rfl⟩
      · -- Pigeon totality clause for pigeon i.
        cases hi : σ₀.toFun i with
        | some j =>
          refine ⟨σ₀, .var (phpVar n i j), σ₀.le_refl, by omega, ?_, ?_⟩
          · exact List.mem_map.mpr ⟨⟨phpVar n i j, true⟩,
              List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩
          · rw [keval_var_eval_of_toFun ρ σ₀ hi]; simp
        | none =>
          have hfh_pos : 0 < σ₀.freeHoles.length := by rw [σ₀.freeHoles_length]; omega
          cases hfh : σ₀.freeHoles with
          | nil => rw [hfh] at hfh_pos; cases hfh_pos
          | cons j _ =>
            have hj_none : σ₀.holeOwner j = none :=
              (σ₀.mem_freeHoles_iff j).mp (by rw [hfh]; exact List.mem_cons_self)
            let σ₁ := σ₀.extend i j hi hj_none
            refine ⟨σ₁, .var (phpVar n i j), σ₀.le_extend i j hi hj_none,
              by rw [σ₀.size_extend], ?_, ?_⟩
            · exact List.mem_map.mpr ⟨⟨phpVar n i j, true⟩,
                List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩
            · rw [keval_var_eval_of_toFun ρ σ₁ (σ₀.extend_toFun_self i j hi hj_none)]; simp
      · -- Hole injectivity clause for i₁ < i₂ and hole j.
        have hi_ne : i₁ ≠ i₂ := fun h => by subst h; omega
        -- Pick i_k ∈ {i₁, i₂} not currently matched to hole j in σ₀.
        have hpick : ∃ ik : Fin (n + 1), (ik = i₁ ∨ ik = i₂) ∧ σ₀.toFun ik ≠ some j := by
          by_cases h1 : σ₀.toFun i₁ = some j
          · refine ⟨i₂, Or.inr rfl, fun h2 => hi_ne (σ₀.inj i₁ i₂ j h1 h2)⟩
          · exact ⟨i₁, Or.inl rfl, h1⟩
        obtain ⟨ik, hik_or, hik_neq⟩ := hpick
        have hlit_mem : .neg (.var (phpVar n ik j)) ∈ (phpInjectivityClause n i₁ i₂ j).map litToAC02 := by
          rcases hik_or with rfl | rfl <;> simp [phpInjectivityClause, litToAC02]
        cases hik : σ₀.toFun ik with
        | some j' =>
          have hne_j : j' ≠ j := fun h => hik_neq (h ▸ hik)
          refine ⟨σ₀, .neg (.var (phpVar n ik j)), σ₀.le_refl, by omega, hlit_mem, ?_⟩
          rw [keval_neg_eval, keval_var_eval_of_toFun ρ σ₀ hik]; simp [hne_j]
        | none =>
          -- σ₀ has at least 2 free holes, so one of them is ≠ j.
          have hfh_ge : 2 ≤ σ₀.freeHoles.length := by rw [σ₀.freeHoles_length]; omega
          have hfh_nd : σ₀.freeHoles.Nodup := (List.nodup_finRange n).filter _
          cases hfh : σ₀.freeHoles with
          | nil => rw [hfh] at hfh_ge; simp at hfh_ge
          | cons j1 rest =>
            cases rest with
            | nil => rw [hfh] at hfh_ge; simp at hfh_ge
            | cons j2 rest' =>
              rw [hfh] at hfh_nd
              have h12 : j1 ≠ j2 := fun h => by
                subst h; exact (List.nodup_cons.mp hfh_nd).1 List.mem_cons_self
              have hexj' : ∃ j' : Fin n, j' ∈ σ₀.freeHoles ∧ j' ≠ j := by
                by_cases h1j : j1 = j
                · exact ⟨j2, by rw [hfh]; exact List.mem_cons_of_mem _ List.mem_cons_self,
                    fun h => h12 (h1j.trans h.symm)⟩
                · exact ⟨j1, by rw [hfh]; exact List.mem_cons_self, h1j⟩
              obtain ⟨j', hj'mem, hj'ne⟩ := hexj'
              have hj'_none : σ₀.holeOwner j' = none := (σ₀.mem_freeHoles_iff j').mp hj'mem
              let σ₁ := σ₀.extend ik j' hik hj'_none
              refine ⟨σ₁, .neg (.var (phpVar n ik j)), σ₀.le_extend ik j' hik hj'_none,
                by rw [σ₀.size_extend], hlit_mem, ?_⟩
              rw [keval_neg_eval, keval_var_eval_of_toFun ρ σ₁ (σ₀.extend_toFun_self ik j' hik hj'_none)]
              simp [hj'ne]
    obtain ⟨σ₁, lf, hσ₀₁, hσ₁sz, hlit_mem, hlit_ev⟩ := hex_lit
    obtain ⟨σ₂, hσ₁₂, _, b, hcl_ev⟩ := (kevalTree ρ (clauseToAC02 c)).exists_ext_eval σ₁ (by omega)
    have hσ₀₂ : σ₀.le σ₂ := PMatch.le_trans hσ₀₁ hσ₁₂
    have hρσ₂ : (ρ D).le σ₂ := PMatch.le_trans hρσ₀ hσ₀₂
    cases b with
    | true =>
      have hdisj := keval_seqFormula_false_disj hmono hconcl_d hρσ₂
        ((kevalTree ρ _).eval_mono hσ₀₂ hσ₀f)
      exact hdisj.2 (clauseToAC02 c) List.mem_cons_self hcl_ev
    | false =>
      have hno := keval_orList_false_implies hmono hcl_d hρσ₂ hcl_ev lf hlit_mem
      exact hno ((kevalTree ρ lf).eval_mono hσ₁₂ hlit_ev)
  | struct i Γ' Δ' =>
    dsimp only [AC0FregeStep.isValid] at hv
    cases hi : prev[i]? with
    | none => rw [hi] at hv; cases hv
    | some Sprev =>
      rw [hi] at hv; simp only [Bool.and_eq_true] at hv
      have hL := (listSubsetBool_ac0_eq_true_iff Sprev.lhs Γ').mp hv.1.1.1
      have hR := (listSubsetBool_ac0_eq_true_iff Sprev.rhs Δ').mp hv.1.1.2
      have hSm : Sprev ∈ prev := List.mem_of_getElem? hi
      obtain ⟨σ₁, hσ₀₁, _, hSprev_t⟩ := eval_premise_ext (hprev_ok Sprev hSm)
        (hΓheight _ (hprev_Γ Sprev hSm)) hρσ₀ (by omega)
      have hρσ₁ : (ρ D).le σ₁ := PMatch.le_trans hρσ₀ hσ₀₁
      have hdisj := keval_seqFormula_false_disj hmono hconcl_d hρσ₁
        ((kevalTree ρ _).eval_mono hσ₀₁ hσ₀f)
      rcases keval_seqFormula_true_witness hmono (hΓdepth _ (hprev_Γ Sprev hSm)) hρσ₁ hSprev_t with
        ⟨φ, hφ, hφf⟩ | ⟨ψ, hψ, hψt⟩
      · exact hdisj.1 φ (hL φ hφ) hφf
      · exact hdisj.2 ψ (hR ψ hψ) hψt
  | cut i j φ Γ₀ Δ₀ =>
    dsimp only [AC0FregeStep.isValid] at hv
    rw [Bool.and_eq_true] at hv
    have hS1m : (⟨Γ₀, φ :: Δ₀⟩ : AC0Sequent _) ∈ prev := List.mem_of_getElem? (of_decide_eq_true hv.1)
    have hS2m : (⟨φ :: Γ₀, Δ₀⟩ : AC0Sequent _) ∈ prev := List.mem_of_getElem? (of_decide_eq_true hv.2)
    obtain ⟨σ₁, hσ₀₁, hσ₁sz, hS1t⟩ := eval_premise_ext (hprev_ok _ hS1m)
      (hΓheight _ (hprev_Γ _ hS1m)) hρσ₀ (by omega)
    have hρσ₁ : (ρ D).le σ₁ := PMatch.le_trans hρσ₀ hσ₀₁
    have hdisj1 := keval_seqFormula_false_disj hmono hconcl_d hρσ₁
      ((kevalTree ρ _).eval_mono hσ₀₁ hσ₀f)
    have hφt : (kevalTree ρ φ).eval σ₁ = some true := by
      rcases keval_seqFormula_true_witness hmono (hΓdepth _ (hprev_Γ _ hS1m)) hρσ₁ hS1t with
        ⟨γ, hγ, hγf⟩ | ⟨δ, hδ, hδt⟩
      · exact False.elim (hdisj1.1 γ hγ hγf)
      · rcases List.mem_cons.mp hδ with rfl | hrest
        · exact hδt
        · exact False.elim (hdisj1.2 δ hrest hδt)
    obtain ⟨σ₂, hσ₁₂, _, hS2t⟩ := eval_premise_ext (hprev_ok _ hS2m)
      (hΓheight _ (hprev_Γ _ hS2m)) hρσ₁ (by omega)
    have hσ₀₂ : σ₀.le σ₂ := PMatch.le_trans hσ₀₁ hσ₁₂
    have hρσ₂ : (ρ D).le σ₂ := PMatch.le_trans hρσ₀ hσ₀₂
    have hdisj2 := keval_seqFormula_false_disj hmono hconcl_d hρσ₂
      ((kevalTree ρ _).eval_mono hσ₀₂ hσ₀f)
    rcases keval_seqFormula_true_witness hmono (hΓdepth _ (hprev_Γ _ hS2m)) hρσ₂ hS2t with
      ⟨γ, hγ, hγf⟩ | ⟨δ, hδ, hδt⟩
    · rcases List.mem_cons.mp hγ with rfl | hrest
      · have hφt2 := (kevalTree ρ γ).eval_mono hσ₁₂ hφt
        rw [hφt2] at hγf; cases hγf
      · exact hdisj2.1 γ hrest hγf
    · exact hdisj2.2 δ hδ hδt
  | negL i φ Γ₀ Δ₀ =>
    have hSm : (⟨Γ₀, φ :: Δ₀⟩ : AC0Sequent _) ∈ prev := List.mem_of_getElem? (of_decide_eq_true hv)
    obtain ⟨σ₁, hσ₀₁, _, hSt⟩ := eval_premise_ext (hprev_ok _ hSm)
      (hΓheight _ (hprev_Γ _ hSm)) hρσ₀ (by omega)
    have hρσ₁ : (ρ D).le σ₁ := PMatch.le_trans hρσ₀ hσ₀₁
    have hdisj := keval_seqFormula_false_disj hmono hconcl_d hρσ₁
      ((kevalTree ρ _).eval_mono hσ₀₁ hσ₀f)
    rcases keval_seqFormula_true_witness hmono (hΓdepth _ (hprev_Γ _ hSm)) hρσ₁ hSt with
      ⟨γ, hγ, hγf⟩ | ⟨δ, hδ, hδt⟩
    · exact hdisj.1 γ (List.mem_cons_of_mem _ hγ) hγf
    · rcases List.mem_cons.mp hδ with rfl | hrest
      · exact hdisj.1 (.neg δ) List.mem_cons_self (by rw [keval_neg_eval, hδt]; rfl)
      · exact hdisj.2 δ hrest hδt
  | negR i φ Γ₀ Δ₀ =>
    have hSm : (⟨φ :: Γ₀, Δ₀⟩ : AC0Sequent _) ∈ prev := List.mem_of_getElem? (of_decide_eq_true hv)
    obtain ⟨σ₁, hσ₀₁, _, hSt⟩ := eval_premise_ext (hprev_ok _ hSm)
      (hΓheight _ (hprev_Γ _ hSm)) hρσ₀ (by omega)
    have hρσ₁ : (ρ D).le σ₁ := PMatch.le_trans hρσ₀ hσ₀₁
    have hdisj := keval_seqFormula_false_disj hmono hconcl_d hρσ₁
      ((kevalTree ρ _).eval_mono hσ₀₁ hσ₀f)
    rcases keval_seqFormula_true_witness hmono (hΓdepth _ (hprev_Γ _ hSm)) hρσ₁ hSt with
      ⟨γ, hγ, hγf⟩ | ⟨δ, hδ, hδt⟩
    · rcases List.mem_cons.mp hγ with rfl | hrest
      · exact hdisj.2 (.neg γ) List.mem_cons_self (by rw [keval_neg_eval, hγf]; rfl)
      · exact hdisj.1 γ hrest hγf
    · exact hdisj.2 δ (List.mem_cons_of_mem _ hδ) hδt
  | andL i k fs Γ₀ Δ₀ =>
    dsimp only [AC0FregeStep.isValid] at hv
    simp only [Bool.and_eq_true] at hv
    have hk : k < fs.length := of_decide_eq_true hv.1.1
    have hSm : (⟨fs.getD k (.const false) :: Γ₀, Δ₀⟩ : AC0Sequent _) ∈ prev :=
      List.mem_of_getElem? (of_decide_eq_true hv.2)
    have hfk_eq : fs.getD k (.const false) = fs[k]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    obtain ⟨σ₁, hσ₀₁, hσ₁sz, hSt⟩ := eval_premise_ext (hprev_ok _ hSm)
      (hΓheight _ (hprev_Γ _ hSm)) hρσ₀ (by omega)
    have hρσ₁ : (ρ D).le σ₁ := PMatch.le_trans hρσ₀ hσ₀₁
    have hdisj1 := keval_seqFormula_false_disj hmono hconcl_d hρσ₁
      ((kevalTree ρ _).eval_mono hσ₀₁ hσ₀f)
    have hfkf : (kevalTree ρ (fs[k]'hk)).eval σ₁ = some false := by
      rcases keval_seqFormula_true_witness hmono (hΓdepth _ (hprev_Γ _ hSm)) hρσ₁ hSt with
        ⟨γ, hγ, hγf⟩ | ⟨δ, hδ, hδt⟩
      · rcases List.mem_cons.mp hγ with rfl | hrest
        · rwa [hfk_eq] at hγf
        · exact False.elim (hdisj1.1 γ (List.mem_cons_of_mem _ hrest) hγf)
      · exact False.elim (hdisj1.2 δ hδ hδt)
    have handΓ : AC02Formula.andList fs ∈ Γ :=
      mem_of_seqFormula_lhs hstep_Γ hΓclosed List.mem_cons_self
    have hand_h : (kevalTree ρ (.andList fs)).height ≤ 2 * s := hΓheight _ handΓ
    obtain ⟨σ₂, hσ₁₂, _, b, hand_ev⟩ := (kevalTree ρ (.andList fs)).exists_ext_eval σ₁ (by omega)
    have hσ₀₂ : σ₀.le σ₂ := PMatch.le_trans hσ₀₁ hσ₁₂
    have hρσ₂ : (ρ D).le σ₂ := PMatch.le_trans hρσ₀ hσ₀₂
    cases b with
    | false =>
      have hdisj2 := keval_seqFormula_false_disj hmono hconcl_d hρσ₂
        ((kevalTree ρ _).eval_mono hσ₀₂ hσ₀f)
      exact hdisj2.1 (.andList fs) List.mem_cons_self hand_ev
    | true =>
      have hno := keval_andList_true_implies hmono (hΓdepth _ handΓ) hρσ₂ hand_ev
        (fs[k]'hk) (List.getElem_mem hk)
      exact hno ((kevalTree ρ _).eval_mono hσ₁₂ hfkf)
  | andR idxs fs Γ₀ Δ₀ =>
    dsimp only [AC0FregeStep.isValid] at hv
    simp only [Bool.and_eq_true] at hv
    have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
    have hall_zip := List.all_eq_true.mp hv.2
    have handΓ : AC02Formula.andList fs ∈ Γ :=
      mem_of_seqFormula_rhs hstep_Γ hΓclosed List.mem_cons_self
    have hand_h : (kevalTree ρ (.andList fs)).height ≤ 2 * s := hΓheight _ handΓ
    obtain ⟨σ₁, hσ₀₁, hσ₁sz, b, hand_ev⟩ := (kevalTree ρ (.andList fs)).exists_ext_eval σ₀ (by omega)
    have hρσ₁ : (ρ D).le σ₁ := PMatch.le_trans hρσ₀ hσ₀₁
    cases b with
    | true =>
      have hdisj1 := keval_seqFormula_false_disj hmono hconcl_d hρσ₁
        ((kevalTree ρ _).eval_mono hσ₀₁ hσ₀f)
      exact hdisj1.2 (.andList fs) List.mem_cons_self hand_ev
    | false =>
      obtain ⟨f, hfm, hff⟩ := keval_andList_false_implies hmono (hΓdepth _ handΓ) hρσ₁ hand_ev
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfm
      have hzip : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk], by simp⟩
      have hSm : (⟨Γ₀, (fs[k]'hk) :: Δ₀⟩ : AC0Sequent _) ∈ prev :=
        List.mem_of_getElem? (of_decide_eq_true (hall_zip _ hzip))
      obtain ⟨σ₂, hσ₁₂, _, hSt⟩ := eval_premise_ext (hprev_ok _ hSm)
        (hΓheight _ (hprev_Γ _ hSm)) hρσ₁ (by omega)
      have hσ₀₂ : σ₀.le σ₂ := PMatch.le_trans hσ₀₁ hσ₁₂
      have hρσ₂ : (ρ D).le σ₂ := PMatch.le_trans hρσ₀ hσ₀₂
      have hdisj2 := keval_seqFormula_false_disj hmono hconcl_d hρσ₂
        ((kevalTree ρ _).eval_mono hσ₀₂ hσ₀f)
      rcases keval_seqFormula_true_witness hmono (hΓdepth _ (hprev_Γ _ hSm)) hρσ₂ hSt with
        ⟨γ, hγ, hγf⟩ | ⟨δ, hδ, hδt⟩
      · exact hdisj2.1 γ hγ hγf
      · rcases List.mem_cons.mp hδ with rfl | hrest
        · have hff2 := (kevalTree ρ _).eval_mono hσ₁₂ hff
          rw [hff2] at hδt; cases hδt
        · exact hdisj2.2 δ (List.mem_cons_of_mem _ hrest) hδt
  | orL idxs fs Γ₀ Δ₀ =>
    dsimp only [AC0FregeStep.isValid] at hv
    simp only [Bool.and_eq_true] at hv
    have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
    have hall_zip := List.all_eq_true.mp hv.2
    have horΓ : AC02Formula.orList fs ∈ Γ :=
      mem_of_seqFormula_lhs hstep_Γ hΓclosed List.mem_cons_self
    have hor_h : (kevalTree ρ (.orList fs)).height ≤ 2 * s := hΓheight _ horΓ
    obtain ⟨σ₁, hσ₀₁, hσ₁sz, b, hor_ev⟩ := (kevalTree ρ (.orList fs)).exists_ext_eval σ₀ (by omega)
    have hρσ₁ : (ρ D).le σ₁ := PMatch.le_trans hρσ₀ hσ₀₁
    cases b with
    | false =>
      have hdisj1 := keval_seqFormula_false_disj hmono hconcl_d hρσ₁
        ((kevalTree ρ _).eval_mono hσ₀₁ hσ₀f)
      exact hdisj1.1 (.orList fs) List.mem_cons_self hor_ev
    | true =>
      obtain ⟨f, hfm, hft⟩ := keval_orList_true_implies hmono (hΓdepth _ horΓ) hρσ₁ hor_ev
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfm
      have hzip : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk], by simp⟩
      have hSm : (⟨(fs[k]'hk) :: Γ₀, Δ₀⟩ : AC0Sequent _) ∈ prev :=
        List.mem_of_getElem? (of_decide_eq_true (hall_zip _ hzip))
      obtain ⟨σ₂, hσ₁₂, _, hSt⟩ := eval_premise_ext (hprev_ok _ hSm)
        (hΓheight _ (hprev_Γ _ hSm)) hρσ₁ (by omega)
      have hσ₀₂ : σ₀.le σ₂ := PMatch.le_trans hσ₀₁ hσ₁₂
      have hρσ₂ : (ρ D).le σ₂ := PMatch.le_trans hρσ₀ hσ₀₂
      have hdisj2 := keval_seqFormula_false_disj hmono hconcl_d hρσ₂
        ((kevalTree ρ _).eval_mono hσ₀₂ hσ₀f)
      rcases keval_seqFormula_true_witness hmono (hΓdepth _ (hprev_Γ _ hSm)) hρσ₂ hSt with
        ⟨γ, hγ, hγf⟩ | ⟨δ, hδ, hδt⟩
      · rcases List.mem_cons.mp hγ with rfl | hrest
        · have hft2 := (kevalTree ρ _).eval_mono hσ₁₂ hft
          rw [hft2] at hγf; cases hγf
        · exact hdisj2.1 γ (List.mem_cons_of_mem _ hrest) hγf
      · exact hdisj2.2 δ hδ hδt
  | orR i k fs Γ₀ Δ₀ =>
    dsimp only [AC0FregeStep.isValid] at hv
    simp only [Bool.and_eq_true] at hv
    have hk : k < fs.length := of_decide_eq_true hv.1.1
    have hSm : (⟨Γ₀, fs.getD k (.const false) :: Δ₀⟩ : AC0Sequent _) ∈ prev :=
      List.mem_of_getElem? (of_decide_eq_true hv.2)
    have hfk_eq : fs.getD k (.const false) = fs[k]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    obtain ⟨σ₁, hσ₀₁, hσ₁sz, hSt⟩ := eval_premise_ext (hprev_ok _ hSm)
      (hΓheight _ (hprev_Γ _ hSm)) hρσ₀ (by omega)
    have hρσ₁ : (ρ D).le σ₁ := PMatch.le_trans hρσ₀ hσ₀₁
    have hdisj1 := keval_seqFormula_false_disj hmono hconcl_d hρσ₁
      ((kevalTree ρ _).eval_mono hσ₀₁ hσ₀f)
    have hfkt : (kevalTree ρ (fs[k]'hk)).eval σ₁ = some true := by
      rcases keval_seqFormula_true_witness hmono (hΓdepth _ (hprev_Γ _ hSm)) hρσ₁ hSt with
        ⟨γ, hγ, hγf⟩ | ⟨δ, hδ, hδt⟩
      · exact False.elim (hdisj1.1 γ hγ hγf)
      · rcases List.mem_cons.mp hδ with rfl | hrest
        · rwa [hfk_eq] at hδt
        · exact False.elim (hdisj1.2 δ (List.mem_cons_of_mem _ hrest) hδt)
    have horΓ : AC02Formula.orList fs ∈ Γ :=
      mem_of_seqFormula_rhs hstep_Γ hΓclosed List.mem_cons_self
    have hor_h : (kevalTree ρ (.orList fs)).height ≤ 2 * s := hΓheight _ horΓ
    obtain ⟨σ₂, hσ₁₂, _, b, hor_ev⟩ := (kevalTree ρ (.orList fs)).exists_ext_eval σ₁ (by omega)
    have hσ₀₂ : σ₀.le σ₂ := PMatch.le_trans hσ₀₁ hσ₁₂
    have hρσ₂ : (ρ D).le σ₂ := PMatch.le_trans hρσ₀ hσ₀₂
    cases b with
    | true =>
      have hdisj2 := keval_seqFormula_false_disj hmono hconcl_d hρσ₂
        ((kevalTree ρ _).eval_mono hσ₀₂ hσ₀f)
      exact hdisj2.2 (.orList fs) List.mem_cons_self hor_ev
    | false =>
      have hno := keval_orList_false_implies hmono (hΓdepth _ horΓ) hρσ₂ hor_ev
        (fs[k]'hk) (List.getElem_mem hk)
      exact hno ((kevalTree ρ _).eval_mono hσ₁₂ hfkt)

private theorem ac0FregeRun_subset_run {n : Nat} :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)) (S : AC0Sequent n),
      S ∈ prev → S ∈ ac0FregeRun prev steps
  | [], _, _, h => h
  | st :: rest, prev, S, h =>
      ac0FregeRun_subset_run rest (prev ++ [st.sequent]) S (List.mem_append_left _ h)

/-- **Global `k`-Evaluation Soundness over `AC0FregeDerivation` (`keval_sound_for_ac0Frege`):**
Every sequent derived in `π : AC0FregeDerivation (phpCNF n) d target` is `k`-valid (`allTrue`)
under any height-`≤ 2 * s` `k`-evaluation `ρ` leaving at least `8 * s` free holes at level `d + 1`. -/
theorem keval_sound_for_ac0Frege {n d s : Nat} {target : AC0Sequent ((n + 1) * n)}
    (π : AC0FregeDerivation (phpCNF n) d target) {ρ : Nat → PMatch n}
    (hmono : ∀ r, (ρ r).le (ρ (r + 1))) (hs : 2 ≤ s) (hfree : 8 * s ≤ n - (ρ (d + 1)).size)
    (hheight : ∀ φ ∈ proofClosure π, (kevalTree ρ φ).height ≤ 2 * s) :
    ∀ S ∈ ac0FregeRun [] π.steps, (kevalTree ρ (seqFormula S)).allTrue (ρ (d + 1)) := by
  have hinv : ∀ (steps : List (AC0FregeStep ((n + 1) * n)))
      (prev : List (AC0Sequent ((n + 1) * n))),
      ac0FregeStepsValid (phpCNF n) prev steps = true →
      (∀ S ∈ ac0FregeRun prev steps, seqFormula S ∈ proofClosure π) →
      (∀ S ∈ prev, (kevalTree ρ (seqFormula S)).allTrue (ρ (d + 1))) →
      ∀ S ∈ ac0FregeRun prev steps, (kevalTree ρ (seqFormula S)).allTrue (ρ (d + 1)) := by
    intro steps
    induction steps with
    | nil => intro prev _ _ hok S hS; exact hok S hS
    | cons st rest ih =>
      intro prev hv hsub hok S hS
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      have hprev_Γ : ∀ T ∈ prev, seqFormula T ∈ proofClosure π := fun T hT =>
        hsub T (ac0FregeRun_subset_run (st :: rest) prev T hT)
      have hst_Γ : seqFormula st.sequent ∈ proofClosure π :=
        hsub st.sequent (ac0FregeRun_subset_run rest (prev ++ [st.sequent]) st.sequent
          (List.mem_append_right _ List.mem_cons_self))
      have hst_ok := keval_step_sound hmono hs hfree (proofClosure π)
        (fun φ hφ ψ hψ => proofClosure_closed π hφ hψ)
        (fun φ hφ => (proofClosure_props π φ hφ).2)
        hheight hv.1 hprev_Γ hst_Γ hok
      refine ih (prev ++ [st.sequent]) hv.2 hsub (fun T hT => ?_) S hS
      rcases List.mem_append.mp hT with h1 | h2
      · exact hok T h1
      · rcases List.mem_singleton.mp h2 with rfl; exact hst_ok
  exact hinv π.steps [] π.valid
    (fun S hS => List.mem_flatMap.mpr ⟨S, hS, mem_subformulas_self _⟩)
    (fun _ h => by cases h)

private theorem canonPHPTree_nil {n : Nat} (ρ : PMatch n) :
    canonPHPTree ([] : List (PMatch n)) ρ = .leaf false := by
  dsimp only [canonPHPTree]
  cases h : n - ρ.size <;> rfl

/-- **Parametric Exponential `AC⁰`-Frege Lower Bound for `PHP(n + 1, n)`
(`ac0Frege_php_size_lower_bound_of_param`):**
Whenever `2 ≤ s` and `(64 * s) ^ (5 ^ (d + 1)) ≤ n`, every depth-`d` pure `AC⁰`-Frege refutation
`π : AC0FregeRefutation (phpCNF n) d` satisfies `2 ^ (s - 1) ≤ π.symbolSize`. -/
theorem ac0Frege_php_size_lower_bound_of_param (d n s : Nat)
    (hs : 2 ≤ s) (hn : (64 * s) ^ (5 ^ (d + 1)) ≤ n)
    (π : AC0FregeRefutation (phpCNF n) d) :
    2 ^ (s - 1) ≤ π.symbolSize := by
  by_contra hlt
  have hsz_lt : π.symbolSize < 2 ^ (s - 1) := by omega
  have hΓlen : (proofClosure π).length < 2 ^ s := by
    have h1 := proofClosure_length_lt π
    have hpow : 2 * 2 ^ (s - 1) = 2 ^ s := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    omega
  have htower : towerUp s (d + 1) ≤ n :=
    Nat.le_trans (towerUp_le_pow s (by omega) (d + 1)) hn
  obtain ⟨ρ, hmono, hfree, hheight⟩ :=
    iterated_php_switching_collapse (d + 1) s hs htower (proofClosure π) hΓlen
      (fun φ hφ => (proofClosure_props π φ hφ).1)
      (fun φ hφ ψ hψ => proofClosure_closed π hφ hψ)
  have hsound := keval_sound_for_ac0Frege π hmono hs hfree
    (fun φ hφ => hheight φ hφ (proofClosure_props π φ hφ).2)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hidx_lt : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hempty_mem : (⟨[], []⟩ : AC0Sequent ((n + 1) * n)) ∈ ac0FregeRun [] π.steps := by
    have hmem : (ac0FregeRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈
        ac0FregeRun [] π.steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      exact List.getElem_mem hidx_lt
    rwa [π.last_eq] at hmem
  have hall_empty := hsound ⟨[], []⟩ hempty_mem
  have heq_leaf : kevalTree ρ (seqFormula (⟨[], []⟩ : AC0Sequent ((n + 1) * n))) = .leaf false := by
    dsimp only [seqFormula, List.map_nil, List.nil_append, kevalTree, kevalTrueDiffs]
    exact canonPHPTree_nil _
  rw [heq_leaf] at hall_empty
  exact PHPTree.not_allTrue_leaf_false (ρ (d + 1)) hall_empty

end PNP.AC0FregePHPKEval

