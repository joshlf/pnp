/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFExpansionAndLDQResBounds
import PNP.QBFStrategyAndSeparations
import PNP.IRMStrategySoundness

/-!
# Upper and Lower Bounds on `KBKF_n` and `KBKF-lq_n` for `LD-Q-Res`, `QU-Res`, and `IR-calc`

This module establishes the remaining quantitative bounds on the Kleine Büning–Karpinski–Flögel
family `KBKF_n` (`kbkfPCNF n`) and its `LD-Q-Res`-hard variant `KBKF-lq_n` (`kbkflqPCNF n`):

1. **Polynomial `LD-Q-Res` Refutation of `KBKF_n` (`Egly–Lonsing–Oetsch 2013`):**
   `ldQRes_kbkf_poly_refutation` constructs an explicit `LDQResProof (kbkfPCNF n)` of size
   `≤ 11 * n + 5` via bottom-up universal merging of `u_k` (`u_k^*`).
2. **`KBKF-lq_n` Separation (`QU-Res ≰_p LD-Q-Res`):**
   `kbkflqPCNF n` augments `kbkfPCNF n` with a splitting universal variable `z = 3 * n + 2` across
   `D_n`, `E_n`, and `F_k^{±±}`, admitting a `≤ 17 * n + 7` `QU-Res` refutation
   (`qures_kbkflq_poly_refutation`, yielding `kbkflq_false`) while forcing every `LD-Q-Res`
   refutation to have exponential size `2 ^ n ≤ π.size` (`ldQRes_kbkflq_exp_lower_bound`).
3. **Exponential `IR-calc` Lower Bound on `KBKF_n` (`Beyersdorff–Chew–Janota 2015`):**
   `irCalc_kbkf_exp_lower_bound` proves unconditionally that every `IRCalcProof (kbkfPCNF n)`
   satisfies `2 ^ n ≤ π.size` via annotation-completeness invariants on `f_m^τ` resolutions.
-/

namespace PNP.QBFKBKFAndIRCalcBounds

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.LongDistanceQResCore
open PNP.IRMCalcCore
open PNP.IRMStrategySoundness
open PNP.QBFExpansionAndLDQResBounds

/-! ## Shared Helpers: `kbkfPrefix`, `ldMergeClauses`, and `QURes` Step Helpers -/

private def kbkfHeadList (n : Nat) : Prefix :=
  (List.range n).flatMap fun i => [(.exist, 3 * i), (.exist, 3 * i + 1), (.univ, 3 * i + 2)]

private theorem kbkfHeadList_vars (n : Nat) : prefixVars (kbkfHeadList n) = List.range (3 * n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      have hsp : kbkfHeadList (m + 1) =
          kbkfHeadList m ++ [(.exist, 3 * m), (.exist, 3 * m + 1), (.univ, 3 * m + 2)] := by
        simp only [kbkfHeadList, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsp]; dsimp only [prefixVars]; rw [List.map_append]
      change prefixVars (kbkfHeadList m) ++ [3 * m, 3 * m + 1, 3 * m + 2] = List.range (3 * (m + 1))
      rw [ih, show 3 * (m + 1) = 3 * m + 1 + 1 + 1 from by omega,
        List.range_succ, List.range_succ, List.range_succ]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem range_append_shift_local (a n : Nat) :
    List.range a ++ (List.range n).map (a + ·) = List.range (a + n) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, ih,
        ← Nat.add_assoc, List.range_succ]

/-- The prefix variable list of `kbkfPrefix n` equals `List.range (4 * n + 2)`. -/
theorem kbkfPrefix_vars_eq (n : Nat) : prefixVars (kbkfPrefix n) = List.range (4 * n + 2) := by
  have hhead : (kbkfHeadList n).map Prod.snd = List.range (3 * n) := kbkfHeadList_vars n
  dsimp only [kbkfHeadList] at hhead
  simp only [kbkfPrefix, prefixVars, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def]
  rw [hhead]
  have hmid : List.range (3 * n) ++ [3 * n, 3 * n + 1] = List.range (3 * n + 2) := by
    rw [show 3 * n + 2 = 3 * n + 1 + 1 from rfl, List.range_succ, List.range_succ, List.append_assoc]
    rfl
  rw [hmid, range_append_shift_local (3 * n + 2) n, show 3 * n + 2 + n = 4 * n + 2 from by omega]

private theorem quantOf_kbkfHeadList : ∀ (n v : Nat), v < 3 * n →
    quantOf (kbkfHeadList n) v = some (if v % 3 == 2 then .univ else .exist)
  | 0, _, hv => False.elim (Nat.not_lt_zero _ hv)
  | n + 1, v, hv => by
      have hsp : kbkfHeadList (n + 1) =
          kbkfHeadList n ++ [(.exist, 3 * n), (.exist, 3 * n + 1), (.univ, 3 * n + 2)] := by
        simp only [kbkfHeadList, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsp]
      by_cases hlt : v < 3 * n
      · rw [quantOf_append_left (by rw [kbkfHeadList_vars]; exact List.mem_range.mpr hlt)]
        exact quantOf_kbkfHeadList n v hlt
      · rw [quantOf_append_right (by rw [kbkfHeadList_vars, List.mem_range]; omega)]
        rcases (show v = 3 * n ∨ v = 3 * n + 1 ∨ v = 3 * n + 2 by omega) with rfl | rfl | rfl
        · simp only [quantOf, ↓reduceIte, show (3 * n) % 3 = 0 from by omega]; rfl
        · simp only [quantOf, show 3 * n + 1 ≠ 3 * n from by omega, ↓reduceIte,
            show (3 * n + 1) % 3 = 1 from by omega]; rfl
        · simp only [quantOf, show 3 * n + 2 ≠ 3 * n from by omega,
            show 3 * n + 2 ≠ 3 * n + 1 from by omega, ↓reduceIte,
            show (3 * n + 2) % 3 = 2 from by omega]; rfl

/-- Exact quantifier lookup for `kbkfPrefix n` on any `v < 4 * n + 2`. -/
theorem quantOf_kbkfPrefix_eq {n v : Nat} (hv : v < 4 * n + 2) :
    quantOf (kbkfPrefix n) v =
      some (if decide (v < 3 * n) && (v % 3 == 2) then .univ else .exist) := by
  let P0 := kbkfHeadList n
  let P1 : Prefix := [(.exist, 3 * n), (.exist, 3 * n + 1)]
  let P2 := ((List.range n).map (3 * n + 2 + ·)).map (Quant.exist, ·)
  have hP : kbkfPrefix n = P0 ++ (P1 ++ P2) := by
    simp only [kbkfPrefix, P0, kbkfHeadList, P1, P2, List.append_assoc, List.map_map]; rfl
  rw [hP]
  by_cases hlt : v < 3 * n
  · rw [quantOf_append_left (by rw [kbkfHeadList_vars]; exact List.mem_range.mpr hlt),
      quantOf_kbkfHeadList n v hlt, decide_eq_true hlt, Bool.true_and]
  · rw [quantOf_append_right (by rw [kbkfHeadList_vars, List.mem_range]; omega),
      decide_eq_false hlt, Bool.false_and]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h31 : v ≤ 3 * n + 1
    · rcases (show v = 3 * n ∨ v = 3 * n + 1 by omega) with rfl | rfl
      · rw [quantOf_append_left List.mem_cons_self]; simp only [P1, quantOf, ↓reduceIte]
      · rw [quantOf_append_left (List.mem_cons_of_mem _ List.mem_cons_self)]
        simp only [P1, quantOf, show 3 * n + 1 ≠ 3 * n from by omega, ↓reduceIte]
    · have hnin1 : v ∉ prefixVars P1 := by
        dsimp only [P1, prefixVars]
        simp only [List.map, List.mem_cons, List.not_mem_nil, or_false]; omega
      rw [quantOf_append_right hnin1]
      exact quantOf_map_const .exist _
        (List.mem_map.mpr ⟨v - (3 * n + 2), List.mem_range.mpr (by omega), by omega⟩)

private theorem kbkfHeadList_length (n : Nat) : (kbkfHeadList n).length = 3 * n := by
  have h := congrArg List.length (kbkfHeadList_vars n)
  simpa [prefixVars] using h

private theorem levelOf_kbkfHeadList : ∀ (n v : Nat), v < 3 * n →
    levelOf (kbkfHeadList n) v = v
  | 0, _, hv => False.elim (Nat.not_lt_zero _ hv)
  | n + 1, v, hv => by
      have hsp : kbkfHeadList (n + 1) =
          kbkfHeadList n ++ [(.exist, 3 * n), (.exist, 3 * n + 1), (.univ, 3 * n + 2)] := by
        simp only [kbkfHeadList, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsp]
      by_cases hlt : v < 3 * n
      · rw [levelOf_append_left (by rw [kbkfHeadList_vars]; exact List.mem_range.mpr hlt)]
        exact levelOf_kbkfHeadList n v hlt
      · rw [levelOf_append_right (by rw [kbkfHeadList_vars, List.mem_range]; omega),
          kbkfHeadList_length]
        rcases (show v = 3 * n ∨ v = 3 * n + 1 ∨ v = 3 * n + 2 by omega) with rfl | rfl | rfl
        · simp only [levelOf, ↓reduceIte]; omega
        · simp only [levelOf, show 3 * n + 1 ≠ 3 * n from by omega, ↓reduceIte]
        · simp only [levelOf, show 3 * n + 2 ≠ 3 * n from by omega,
            show 3 * n + 2 ≠ 3 * n + 1 from by omega, ↓reduceIte]

/-- Every variable `v < 4 * n + 2` has level `v` in `kbkfPrefix n`. -/
theorem levelOf_kbkfPrefix {n v : Nat} (hv : v < 4 * n + 2) :
    levelOf (kbkfPrefix n) v = v := by
  let P0 := kbkfHeadList n
  let P1 : Prefix := [(.exist, 3 * n), (.exist, 3 * n + 1)]
  let P2 := ((List.range n).map (3 * n + 2 + ·)).map (Quant.exist, ·)
  have hP : kbkfPrefix n = P0 ++ (P1 ++ P2) := by
    simp only [kbkfPrefix, P0, kbkfHeadList, P1, P2, List.append_assoc, List.map_map]; rfl
  rw [hP]
  by_cases hlt : v < 3 * n
  · rw [levelOf_append_left (by rw [kbkfHeadList_vars]; exact List.mem_range.mpr hlt)]
    exact levelOf_kbkfHeadList n v hlt
  · rw [levelOf_append_right (by rw [kbkfHeadList_vars, List.mem_range]; omega),
      kbkfHeadList_length]
    by_cases h31 : v ≤ 3 * n + 1
    · rcases (show v = 3 * n ∨ v = 3 * n + 1 by omega) with rfl | rfl
      · rw [levelOf_append_left List.mem_cons_self]; simp only [P1, levelOf, ↓reduceIte]; omega
      · rw [levelOf_append_left (List.mem_cons_of_mem _ List.mem_cons_self)]
        simp only [P1, levelOf, show 3 * n + 1 ≠ 3 * n from by omega, ↓reduceIte]
    · have hnin1 : v ∉ prefixVars P1 := by
        dsimp only [P1, prefixVars]
        simp only [List.map, List.mem_cons, List.not_mem_nil, or_false]; omega
      rw [levelOf_append_right hnin1]
      have hP2_eq : P2 = (List.range n).map (fun i => (.exist, 3 * n + 2 + i)) := by
        simp [P2, List.map_map, Function.comp_def]
      rw [hP2_eq]
      have hsh := (quantOf_map_shift (q := .exist) n (3 * n + 2) (v - (3 * n + 2)) (by omega)).2
      rw [show (3 * n + 2) + (v - (3 * n + 2)) = v from by omega] at hsh
      have hlen1 : P1.length = 2 := rfl
      omega

private theorem kbkf_isExist_of_lt {n v : Nat} (hv : v < 4 * n + 2)
    (hne : ¬(v < 3 * n ∧ v % 3 = 2)) :
    isExistVar (kbkfPrefix n) v = true := by
  have hcond : (decide (v < 3 * n) && (v % 3 == 2)) = false := by
    cases h1 : decide (v < 3 * n) <;> cases h2 : (v % 3 == 2) <;> simp_all
  simp only [isExistVar, quantOf_kbkfPrefix_eq hv, hcond, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem kbkf_isUniv_of_lt {n r : Nat} (hr : r < n) :
    isUnivVar (kbkfPrefix n) (3 * r + 2) = true := by
  have hv : 3 * r + 2 < 4 * n + 2 := by omega
  have h1 : decide (3 * r + 2 < 3 * n) = true := decide_eq_true (by omega)
  have h2 : ((3 * r + 2) % 3 == 2) = true := beq_iff_eq.mpr (by omega)
  simp only [isUnivVar, quantOf_kbkfPrefix_eq hv, h1, h2, Bool.and_self, ↓reduceIte]; rfl

private theorem kbkf_not_isExist_u {n r : Nat} (hr : r < n) :
    isExistVar (kbkfPrefix n) (3 * r + 2) = false := by
  have hv : 3 * r + 2 < 4 * n + 2 := by omega
  have h1 : decide (3 * r + 2 < 3 * n) = true := decide_eq_true (by omega)
  have h2 : ((3 * r + 2) % 3 == 2) = true := beq_iff_eq.mpr (by omega)
  simp only [isExistVar, quantOf_kbkfPrefix_eq hv, h1, h2, Bool.and_self, ↓reduceIte]; rfl

private theorem ldMerge_star_of_opp {cL cR : LDClause} {piv v : Nat} {pL pR : LDPol}
    (hne : v ≠ piv) (hp : pL ≠ pR) (hmL : ⟨v, pL⟩ ∈ cL) (hmR : ⟨v, pR⟩ ∈ cR) :
    ⟨v, .star⟩ ∈ ldMergeClauses cL cR piv := by
  let comb := cL.filter (fun l => l.var != piv) ++ cR.filter (fun l => l.var != piv)
  have h1c : ⟨v, pL⟩ ∈ comb := List.mem_append_left _ (List.mem_filter.mpr ⟨hmL, bne_iff_ne.mpr hne⟩)
  have h2c : ⟨v, pR⟩ ∈ comb := List.mem_append_right _ (List.mem_filter.mpr ⟨hmR, bne_iff_ne.mpr hne⟩)
  obtain ⟨y1, hy1, hvy1, hpy1⟩ := (normLDClause_spec comb).2.1 ⟨v, pL⟩ h1c
  obtain ⟨y2, hy2, hvy2, hpy2⟩ := (normLDClause_spec comb).2.1 ⟨v, pR⟩ h2c
  have heq_y : y1 = y2 := eq_of_mem_ld_nodup (normLDClause_spec comb).1 hy1 hy2
    (hvy1.symm.trans hvy2)
  subst heq_y
  have hys : y1.pol = .star := by
    rcases hpy1 with e1 | s1
    · rcases hpy2 with e2 | s2
      · exact absurd (e1.trans e2.symm) hp
      · exact s2
    · exact s1
  have hy_eq : y1 = ⟨v, .star⟩ := by
    rcases y1 with ⟨yv, yp⟩; dsimp only at hvy1 hys; subst hvy1; subst hys; rfl
  rwa [← hy_eq]

private theorem ldMerge_star_keep {cL cR : LDClause} {piv v : Nat}
    (hne : v ≠ piv) (hm : ⟨v, .star⟩ ∈ cL ∨ ⟨v, .star⟩ ∈ cR) :
    ⟨v, .star⟩ ∈ ldMergeClauses cL cR piv := by
  let comb := cL.filter (fun l => l.var != piv) ++ cR.filter (fun l => l.var != piv)
  have hmc : ⟨v, .star⟩ ∈ comb := by
    rcases hm with hL | hR
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hL, bne_iff_ne.mpr hne⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hR, bne_iff_ne.mpr hne⟩)
  obtain ⟨y, hy, hvy, hpy⟩ := (normLDClause_spec comb).2.1 ⟨v, .star⟩ hmc
  have hys : y.pol = .star := by
    rcases hpy with e | s
    · exact e.symm
    · exact s
  have hy_eq : y = ⟨v, .star⟩ := by
    rcases y with ⟨yv, yp⟩; dsimp only at hvy hys; subst hvy; subst hys; rfl
  rwa [← hy_eq]

private theorem ldMerge_mem_back {cL cR : LDClause} {piv : Nat} {l : LDLit}
    (hl : l ∈ ldMergeClauses cL cR piv) :
    l.var ≠ piv ∧
    (l.pol ≠ .star → l ∈ cL ∨ l ∈ cR) ∧
    (l.pol = .star →
      (⟨l.var, .star⟩ ∈ cL ∨ ⟨l.var, .star⟩ ∈ cR) ∨
      (∃ pL pR, pL ≠ pR ∧
        ((⟨l.var, pL⟩ ∈ cL ∧ ⟨l.var, pR⟩ ∈ cR) ∨
         (⟨l.var, pL⟩ ∈ cL ∧ ⟨l.var, pR⟩ ∈ cL) ∨
         (⟨l.var, pL⟩ ∈ cR ∧ ⟨l.var, pR⟩ ∈ cR)))) := by
  let comb := cL.filter (fun x => x.var != piv) ++ cR.filter (fun x => x.var != piv)
  have hne : l.var ≠ piv := (mem_ldMerge_var_in hl).1
  refine ⟨hne, fun hns => ?_, fun hst => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := ((normLDClause_spec comb).2.2 l hl).2.1 hns
    rcases List.mem_append.mp ha with h1 | h2
    · exact Or.inl (List.mem_filter.mp h1).1
    · exact Or.inr (List.mem_filter.mp h2).1
  · rcases ((normLDClause_spec comb).2.2 l hl).2.2 hst with
      ⟨b, hb, hbv, hbs⟩ | ⟨a₁, ha₁, a₂, ha₂, hv₁, hv₂, hne_p⟩
    · have hb_eq : b = ⟨l.var, .star⟩ := by
        rcases b with ⟨bv, bp⟩; dsimp only at hbv hbs; subst hbv; subst hbs; rfl
      rw [← hb_eq]
      rcases List.mem_append.mp hb with h1 | h2
      · exact Or.inl (Or.inl (List.mem_filter.mp h1).1)
      · exact Or.inl (Or.inr (List.mem_filter.mp h2).1)
    · have ha₁' : ⟨l.var, a₁.pol⟩ ∈ cL ∨ ⟨l.var, a₁.pol⟩ ∈ cR := by
        have ha1_eq : ⟨l.var, a₁.pol⟩ = a₁ := by
          rcases a₁ with ⟨v1, p1⟩; dsimp only at hv₁ ⊢; subst hv₁; rfl
        rw [ha1_eq]
        rcases List.mem_append.mp ha₁ with h1 | h2
        · exact Or.inl (List.mem_filter.mp h1).1
        · exact Or.inr (List.mem_filter.mp h2).1
      have ha₂' : ⟨l.var, a₂.pol⟩ ∈ cL ∨ ⟨l.var, a₂.pol⟩ ∈ cR := by
        have ha2_eq : ⟨l.var, a₂.pol⟩ = a₂ := by
          rcases a₂ with ⟨v2, p2⟩; dsimp only at hv₂ ⊢; subst hv₂; rfl
        rw [ha2_eq]
        rcases List.mem_append.mp ha₂ with h1 | h2
        · exact Or.inl (List.mem_filter.mp h1).1
        · exact Or.inr (List.mem_filter.mp h2).1
      rcases ha₁' with h1L | h1R <;> rcases ha₂' with h2L | h2R
      · exact Or.inr ⟨a₁.pol, a₂.pol, hne_p, Or.inr (Or.inl ⟨h1L, h2L⟩)⟩
      · exact Or.inr ⟨a₁.pol, a₂.pol, hne_p, Or.inl ⟨h1L, h2R⟩⟩
      · exact Or.inr ⟨a₂.pol, a₁.pol, hne_p.symm, Or.inl ⟨h2L, h1R⟩⟩
      · exact Or.inr ⟨a₁.pol, a₂.pol, hne_p, Or.inr (Or.inr ⟨h1R, h2R⟩)⟩

/-! ## Section 1: Polynomial `LD-Q-Res` Refutation of `KBKF_n` (`O(n)`) -/

private theorem normLDClause_uniq (c : LDClause) :
    ∀ l₁ ∈ normLDClause c, ∀ l₂ ∈ normLDClause c, l₁.var = l₂.var → l₁ = l₂ :=
  fun _ h₁ _ h₂ hv => eq_of_mem_ld_nodup (normLDClause_spec c).1 h₁ h₂ hv

private theorem ldMerge_no_new_star_iff {cL cR : LDClause} {piv : Nat}
    (huniqL : ∀ l₁ ∈ cL, ∀ l₂ ∈ cL, l₁.var = l₂.var → l₁ = l₂)
    (huniqR : ∀ l₁ ∈ cR, ∀ l₂ ∈ cR, l₁.var = l₂.var → l₁ = l₂)
    (hnoopp : ∀ l ∈ cL, ∀ l' ∈ cR, l.var = l'.var → l.var ≠ piv → l = l') :
    ∀ l : LDLit, l ∈ ldMergeClauses cL cR piv ↔ (l.var ≠ piv ∧ (l ∈ cL ∨ l ∈ cR)) := by
  intro l
  constructor
  · intro hl
    obtain ⟨hne, hns, hst⟩ := ldMerge_mem_back hl
    refine ⟨hne, ?_⟩
    cases hp : l.pol with
    | pos => exact hns (by simp [hp])
    | neg => exact hns (by simp [hp])
    | star =>
        have hleq : l = ⟨l.var, .star⟩ := by
          cases l with | mk v p => dsimp at hp; subst hp; rfl
        rw [hleq]
        rcases hst hp with hor | ⟨pL, pR, hne_p, hor⟩
        · exact hor
        · rcases hor with ⟨hL, hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR⟩
          · exact absurd (congrArg LDLit.pol (hnoopp _ hL _ hR rfl hne)) hne_p
          · exact absurd (congrArg LDLit.pol (huniqL _ hL _ hR rfl)) hne_p
          · exact absurd (congrArg LDLit.pol (huniqR _ hL _ hR rfl)) hne_p
  · rintro ⟨hne, hor⟩
    cases hp : l.pol with
    | star =>
        have hm : ⟨l.var, .star⟩ ∈ cL ∨ ⟨l.var, .star⟩ ∈ cR := by
          have hleq : ⟨l.var, .star⟩ = l := by
            cases l with | mk v p => dsimp at hp; subst hp; rfl
          rwa [hleq]
        have hmk := ldMerge_star_keep hne hm
        have hleq : l = ⟨l.var, .star⟩ := by
          cases l with | mk v p => dsimp at hp; subst hp; rfl
        rwa [hleq]
    | pos | neg =>
        have hagg : ∀ x ∈ cL ++ cR, x.var = l.var → x.pol = l.pol := by
          intro x hx hxv
          rcases List.mem_append.mp hx with hxL | hxR <;> rcases hor with hL | hR
          · exact congrArg LDLit.pol (huniqL x hxL l hL hxv)
          · exact congrArg LDLit.pol (hnoopp x hxL l hR hxv (hxv ▸ hne))
          · exact (congrArg LDLit.pol (hnoopp l hL x hxR hxv.symm hne)).symm
          · exact congrArg LDLit.pol (huniqR x hxR l hR hxv)
        have hne_star : l.pol ≠ .star := fun hs => by rw [hs] at hp; cases hp
        have hld := ldMerge_only_of_agree (cL := cL) (cR := cR) (piv := piv) (v := l.var)
          (p := l.pol) hne_star hagg
        have hl_eq : ⟨l.var, l.pol⟩ = l := by cases l; rfl
        exact hl_eq ▸ hld.2 hne (by rwa [hl_eq])

private theorem kbkf_ldExistWF {n : Nat} {c : LDClause}
    (huniq : ∀ l₁ ∈ c, ∀ l₂ ∈ c, l₁.var = l₂.var → l₁ = l₂)
    (hns : ∀ l ∈ c, isExistVar (kbkfPrefix n) l.var = true → l.pol ≠ .star) :
    ldExistWellFormed (kbkfPrefix n) c = true := by
  dsimp only [ldExistWellFormed]
  rw [List.all_eq_true]
  intro l hl
  cases hex : isExistVar (kbkfPrefix n) l.var
  · simp
  · simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    refine ⟨hns l hl hex, fun l' hl' => ?_⟩
    by_cases hveq : l'.var = l.var
    · exact Or.inr (congrArg LDLit.pol (huniq l' hl' l hl hveq))
    · exact Or.inl hveq

private def kbkfStageInv (n s : Nat) (isE : Bool) (c : LDClause) : Prop :=
  (∀ l₁ ∈ c, ∀ l₂ ∈ c, l₁.var = l₂.var → l₁ = l₂) ∧
  ∀ l : LDLit, l ∈ c ↔
    (l = ⟨3 * s + (if isE then 1 else 0), .neg⟩) ∨
    (s < n ∧ l = ⟨3 * s + 2, if !isE then .pos else .neg⟩) ∨
    (∃ r, s + 1 ≤ r ∧ r < n ∧ l = ⟨3 * r + 2, .star⟩) ∨
    (∃ m, m < s ∧ l = ⟨3 * n + 2 + m, .pos⟩)

private theorem kbkfStageInv_wf {n s : Nat} (_hs : s ≤ n) {isE : Bool} {c : LDClause}
    (hc : kbkfStageInv n s isE c) : ldExistWellFormed (kbkfPrefix n) c = true := by
  refine kbkf_ldExistWF hc.1 fun l hl hex => ?_
  rcases (hc.2 l).mp hl with rfl | ⟨_, rfl⟩ | ⟨r, _, hrn, rfl⟩ | ⟨_, _, rfl⟩
  · simp
  · cases isE <;> simp
  · exfalso; dsimp only at hex
    rw [kbkf_not_isExist_u hrn] at hex; cases hex
  · simp

private theorem kbkf_rawDE_nonTaut (n : Nat) (isE : Bool) :
    isNonTaut (⟨3 * n + (if isE then 1 else 0), false⟩ :: kbkfFTail n n) = true := by
  refine isNonTaut_of_nodup_vars ?_
  have hvars : ((⟨3 * n + (if isE then 1 else 0), false⟩ :: kbkfFTail n n).map QLit.var) =
      (3 * n + (if isE then 1 else 0)) :: (List.range n).map (3 * n + 2 + ·) := by
    simp [kbkfFTail, List.map_map, Function.comp_def]
  rw [hvars, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hm
    have h01 : (if isE then (1 : Nat) else 0) ≤ 1 := by cases isE <;> decide
    omega
  · exact List.Nodup.map (fun _ _ h => by omega) List.nodup_range

private theorem kbkf_rawDE_mem_matrix (n : Nat) (isE : Bool) :
    (⟨3 * n + (if isE then 1 else 0), false⟩ :: kbkfFTail n n) ∈ (kbkfPCNF n).matrix := by
  dsimp only [kbkfPCNF, kbkfMatrix]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  cases isE
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem kbkf_rawDE_stageInv (n : Nat) (isE : Bool) :
    let raw := ⟨3 * n + (if isE then 1 else 0), false⟩ :: kbkfFTail n n
    kbkfStageInv n n isE (normLDClause (ldClauseFromQClause raw)) := by
  intro raw
  have hnt := kbkf_rawDE_nonTaut n isE
  refine ⟨normLDClause_uniq _, fun l => ?_⟩
  rw [mem_normLDClause_of_nonTaut hnt]
  simp only [ldClauseFromQClause, ldLitFromQLit, List.map_cons, List.mem_cons, kbkfFTail,
    List.map_map, Function.comp_def, List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | ⟨k, hkn, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr ⟨k, hkn, rfl⟩))
  · rintro (rfl | ⟨hn, _⟩ | ⟨r, hr1, hr2, _⟩ | ⟨m, hmn, rfl⟩)
    · exact Or.inl rfl
    · omega
    · omega
    · exact Or.inr ⟨m, hmn, rfl⟩

private theorem kbkfLDStage_half_step {n k : Nat} (hk : k + 1 ≤ n) (isE : Bool)
    {prev : List LDClause} {iD iE : Nat} {cD cE : LDClause}
    (hD : prev[iD]? = some cD) (hE : prev[iE]? = some cE)
    (hcD : kbkfStageInv n (k + 1) false cD)
    (hcE : kbkfStageInv n (k + 1) true cE) :
    let rawAB : QClause := if isE then
        [⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩, ⟨3 * (k + 1), true⟩, ⟨3 * (k + 1) + 1, true⟩]
      else
        [⟨3 * k, false⟩, ⟨3 * k + 2, true⟩, ⟨3 * (k + 1), true⟩, ⟨3 * (k + 1) + 1, true⟩]
    let rawF : QClause := if isE then
        [⟨3 * k + 2, false⟩, ⟨3 * n + 2 + k, false⟩]
      else
        [⟨3 * k + 2, true⟩, ⟨3 * n + 2 + k, false⟩]
    let axAB := normLDClause (ldClauseFromQClause rawAB)
    let axF := normLDClause (ldClauseFromQClause rawF)
    let mid1 := ldMergeClauses axAB cD (3 * (k + 1))
    let mid2 := ldMergeClauses mid1 cE (3 * (k + 1) + 1)
    let out := ldMergeClauses mid2 axF (3 * n + 2 + k)
    let M := prev.length
    let blk : List LDStep :=
      [ .axiomClause rawAB,
        .ldResolve (3 * (k + 1)) M iD mid1,
        .ldResolve (3 * (k + 1) + 1) (M + 1) iE mid2,
        .axiomClause rawF,
        .ldResolve (3 * n + 2 + k) (M + 2) (M + 3) out ]
    ldStepsValid (kbkfPCNF n) prev blk = true ∧ kbkfStageInv n k isE out := by
  intro rawAB rawF axAB axF mid1 mid2 out M blk
  have hk_lt : k < n := by omega
  have h01 : (if isE then (1 : Nat) else 0) ≤ 1 := by cases isE <;> decide
  have hf0 : (if false then (1 : Nat) else 0) = 0 := by decide
  have ht1 : (if true then (1 : Nat) else 0) = 1 := by decide
  have hAB_in : rawAB ∈ (kbkfPCNF n).matrix := by
    dsimp only [kbkfPCNF, kbkfMatrix]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk_lt, ?_⟩
    cases isE <;> simp [rawAB]
  have hF_in : rawF ∈ (kbkfPCNF n).matrix := by
    dsimp only [kbkfPCNF, kbkfMatrix]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk_lt, ?_⟩)
    cases isE <;> simp [rawF]
  have hAB_nt : isNonTaut rawAB = true := by
    refine isNonTaut_of_nodup_vars ?_
    cases isE
    · simp [rawAB, List.nodup_cons, show 3 * k ≠ 3 * (k + 1) from by omega,
        show 3 * k ≠ 3 * (k + 1) + 1 from by omega,
        show 3 * k + 2 ≠ 3 * (k + 1) from by omega,
        show 3 * k + 2 ≠ 3 * (k + 1) + 1 from by omega]
    · simp [rawAB, List.nodup_cons, show 3 * k + 1 ≠ 3 * (k + 1) from by omega,
        show 3 * k + 2 ≠ 3 * (k + 1) from by omega,
        show 3 * k + 2 ≠ 3 * (k + 1) + 1 from by omega]
  have hF_nt : isNonTaut rawF = true := by
    refine isNonTaut_of_nodup_vars ?_
    cases isE <;> simp [rawF, List.nodup_cons, show 3 * k + 2 ≠ 3 * n + 2 + k from by omega]
  have hAB_mem : ∀ l : LDLit, l ∈ axAB ↔
      l = ⟨3 * k + (if isE then 1 else 0), .neg⟩ ∨
      l = ⟨3 * k + 2, if !isE then .pos else .neg⟩ ∨
      l = ⟨3 * (k + 1), .pos⟩ ∨
      l = ⟨3 * (k + 1) + 1, .pos⟩ := by
    intro l
    rw [show axAB = normLDClause (ldClauseFromQClause rawAB) from rfl,
      mem_normLDClause_of_nonTaut hAB_nt]
    cases isE <;> simp [rawAB, ldClauseFromQClause, ldLitFromQLit]
  have hF_mem : ∀ l : LDLit, l ∈ axF ↔
      l = ⟨3 * k + 2, if !isE then .pos else .neg⟩ ∨ l = ⟨3 * n + 2 + k, .neg⟩ := by
    intro l
    rw [show axF = normLDClause (ldClauseFromQClause rawF) from rfl,
      mem_normLDClause_of_nonTaut hF_nt]
    cases isE <;> simp [rawF, ldClauseFromQClause, ldLitFromQLit]
  have hwf_axAB : ldExistWellFormed (kbkfPrefix n) axAB = true := by
    refine kbkf_ldExistWF (normLDClause_uniq _) fun l hl _ => ?_
    rcases (hAB_mem l).mp hl with rfl | rfl | rfl | rfl
    · simp
    · cases isE <;> simp
    · simp
    · simp
  have hwf_axF : ldExistWellFormed (kbkfPrefix n) axF = true := by
    refine kbkf_ldExistWF (normLDClause_uniq _) fun l hl _ => ?_
    rcases (hF_mem l).mp hl with rfl | rfl
    · cases isE <;> simp
    · simp
  have hwf_cD : ldExistWellFormed (kbkfPrefix n) cD = true := kbkfStageInv_wf hk hcD
  have hwf_cE : ldExistWellFormed (kbkfPrefix n) cE = true := kbkfStageInv_wf hk hcE
  have hno_sh1 : ∀ l ∈ axAB, ∀ l' ∈ cD, l.var = l'.var → l.var ≠ 3 * (k + 1) → False := by
    intro l hl l' hl' hveq hnep
    have hcDl' := (hcD.2 l').mp hl'
    have hl'_ge : l'.var = 3 * (k + 1) ∨ 3 * (k + 1) + 2 ≤ l'.var := by
      rcases hcDl' with rfl | ⟨_, rfl⟩ | ⟨r, hr1, _, rfl⟩ | ⟨m, _, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (by dsimp only; omega)
      · exact Or.inr (by dsimp only; omega)
      · exact Or.inr (by dsimp only; omega)
    rcases (hAB_mem l).mp hl with rfl | rfl | rfl | rfl
    · dsimp only at hveq; rcases hl'_ge with h1 | h2 <;> omega
    · dsimp only at hveq; rcases hl'_ge with h1 | h2 <;> omega
    · exact hnep rfl
    · dsimp only at hveq; rcases hl'_ge with h1 | h2 <;> omega
  have hcomp1 : ldResolveCompat (kbkfPrefix n) (3 * (k + 1)) axAB cD = true :=
    ldResolveCompat_of_agree_or_ge hwf_axAB hwf_cD fun l hl l' hl' hveq hnep =>
      False.elim (hno_sh1 l hl l' hl' hveq hnep)
  have hmid1_mem : ∀ l : LDLit, l ∈ mid1 ↔
      l = ⟨3 * k + (if isE then 1 else 0), .neg⟩ ∨
      l = ⟨3 * k + 2, if !isE then .pos else .neg⟩ ∨
      l = ⟨3 * (k + 1) + 1, .pos⟩ ∨
      (k + 1 < n ∧ l = ⟨3 * (k + 1) + 2, .pos⟩) ∨
      (∃ r, k + 2 ≤ r ∧ r < n ∧ l = ⟨3 * r + 2, .star⟩) ∨
      (∃ m, m < k + 1 ∧ l = ⟨3 * n + 2 + m, .pos⟩) := by
    have hiff := ldMerge_no_new_star_iff (cL := axAB) (cR := cD) (piv := 3 * (k + 1))
      (normLDClause_uniq _) hcD.1 fun l hl l' hl' hveq hnep =>
        False.elim (hno_sh1 l hl l' hl' hveq hnep)
    intro l
    rw [show mid1 = ldMergeClauses axAB cD (3 * (k + 1)) from rfl, hiff l, hAB_mem l, hcD.2 l]
    constructor
    · rintro ⟨hne, hor⟩
      rcases hor with (rfl | rfl | rfl | rfl) | (rfl | h1 | h2 | h3)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (hne rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact False.elim (hne rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
    · rintro (rfl | rfl | rfl | ⟨h1, rfl⟩ | ⟨r, hr1, hr2, rfl⟩ | ⟨m, hm, rfl⟩)
      · refine ⟨by dsimp only; omega, Or.inl (Or.inl rfl)⟩
      · exact ⟨by dsimp only; omega, Or.inl (Or.inr (Or.inl rfl))⟩
      · exact ⟨by dsimp only; omega, Or.inl (Or.inr (Or.inr (Or.inr rfl)))⟩
      · exact ⟨by dsimp only; omega, Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))⟩
      · exact ⟨by dsimp only; omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr1, hr2, rfl⟩)))⟩
      · exact ⟨by dsimp only; omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨m, hm, rfl⟩)))⟩
  have hwf_mid1 : ldExistWellFormed (kbkfPrefix n) mid1 = true := by
    refine kbkf_ldExistWF (normLDClause_uniq _) fun l hl hex => ?_
    rcases (hmid1_mem l).mp hl with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨r, _, hrn, rfl⟩ | ⟨_, _, rfl⟩
    · simp
    · cases isE <;> simp
    · simp
    · simp
    · exfalso; dsimp only at hex; rw [kbkf_not_isExist_u hrn] at hex; cases hex
    · simp
  have hcomp2 : ldResolveCompat (kbkfPrefix n) (3 * (k + 1) + 1) mid1 cE = true := by
    refine ldResolveCompat_of_agree_or_ge hwf_mid1 hwf_cE fun l hl l' hl' hveq hnep => ?_
    rcases (hcE.2 l').mp hl' with rfl | ⟨hk1, rfl⟩ | ⟨r, hr1, hr2, rfl⟩ | ⟨m, hm, rfl⟩
    · exact False.elim (hnep hveq)
    · refine Or.inr ⟨?_, ?_⟩
      · have hlv : l.var = 3 * (k + 1) + 2 := hveq
        rw [hlv]; exact kbkf_not_isExist_u hk1
      · have hlv : l.var = 3 * (k + 1) + 2 := hveq
        rw [hlv, levelOf_kbkfPrefix (by omega), levelOf_kbkfPrefix (by omega)]; omega
    · refine Or.inr ⟨?_, ?_⟩
      · have hlv : l.var = 3 * r + 2 := hveq
        rw [hlv]; exact kbkf_not_isExist_u hr2
      · have hlv : l.var = 3 * r + 2 := hveq
        rw [hlv, levelOf_kbkfPrefix (by omega), levelOf_kbkfPrefix (by omega)]; omega
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · rcases (hmid1_mem l).mp hl with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m', _, rfl⟩
        · exfalso; dsimp only at hveq; omega
        · exfalso; dsimp only at hveq; omega
        · exfalso; dsimp only at hveq; omega
        · exfalso; dsimp only at hveq; omega
        · exfalso; dsimp only at hveq; omega
        · simp
      · simp
      · rcases (hmid1_mem l).mp hl with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m', _, rfl⟩
        · exfalso; dsimp only at hveq; omega
        · exfalso; dsimp only at hveq; omega
        · exfalso; dsimp only at hveq; omega
        · exfalso; dsimp only at hveq; omega
        · exfalso; dsimp only at hveq; omega
        · have hm_eq : m' = m := by dsimp only at hveq; omega
          subst hm_eq; rfl
  have hmid2_mem : ∀ l : LDLit, l ∈ mid2 ↔
      l = ⟨3 * k + (if isE then 1 else 0), .neg⟩ ∨
      l = ⟨3 * k + 2, if !isE then .pos else .neg⟩ ∨
      (∃ r, k + 1 ≤ r ∧ r < n ∧ l = ⟨3 * r + 2, .star⟩) ∨
      (∃ m, m < k + 1 ∧ l = ⟨3 * n + 2 + m, .pos⟩) := by
    have hstar_k1 : k + 1 < n → ⟨3 * (k + 1) + 2, .star⟩ ∈ mid2 := fun hk1 =>
      ldMerge_star_of_opp (by omega) (by decide)
        ((hmid1_mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk1, rfl⟩)))))
        ((hcE.2 _).mpr (Or.inr (Or.inl ⟨hk1, rfl⟩)))
    intro l
    constructor
    · intro hl
      obtain ⟨hne, hns, hst⟩ := ldMerge_mem_back hl
      cases hp : l.pol with
      | pos | neg =>
          rcases hns (fun hs => by rw [hs] at hp; cases hp) with hm1 | hmE
          · rcases (hmid1_mem l).mp hm1 with rfl | rfl | rfl | ⟨hk1, rfl⟩ | ⟨r, _, _, rfl⟩ | hm
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact False.elim (hne rfl)
            · exfalso
              have heq := normLDClause_uniq _ _ hl _ (hstar_k1 hk1) rfl
              rw [heq] at hp; cases hp
            · cases hp
            · exact Or.inr (Or.inr (Or.inr hm))
          · rcases (hcE.2 l).mp hmE with rfl | ⟨hk1, rfl⟩ | ⟨r, _, _, rfl⟩ | hm
            · exact False.elim (hne rfl)
            · exfalso
              have heq := normLDClause_uniq _ _ hl _ (hstar_k1 hk1) rfl
              rw [heq] at hp; cases hp
            · cases hp
            · exact Or.inr (Or.inr (Or.inr hm))
      | star =>
          have hl_eq : l = ⟨l.var, .star⟩ := by
            cases l with | mk v p => dsimp at hp; subst hp; rfl
          rcases hst hp with hor | ⟨pL, pR, hne_p, hor⟩
          · rcases hor with hL | hR
            · rcases (hmid1_mem _).mp hL with heq | heq | heq | ⟨_, heq⟩ | ⟨r, hr1, hr2, heq⟩ | ⟨m, _, heq⟩
              · exact absurd (congrArg LDLit.pol heq) (fun h => by cases h)
              · exfalso; have hpeq := congrArg LDLit.pol heq; cases isE <;> cases hpeq
              · exact absurd (congrArg LDLit.pol heq) (fun h => by cases h)
              · exact absurd (congrArg LDLit.pol heq) (fun h => by cases h)
              · exact Or.inr (Or.inr (Or.inl ⟨r, by omega, hr2, hl_eq.trans heq⟩))
              · exact absurd (congrArg LDLit.pol heq) (fun h => by cases h)
            · rcases (hcE.2 _).mp hR with heq | ⟨_, heq⟩ | ⟨r, hr1, hr2, heq⟩ | ⟨m, _, heq⟩
              · exact absurd (congrArg LDLit.pol heq) (fun h => by cases h)
              · exfalso; have hpeq := congrArg LDLit.pol heq; cases hpeq
              · exact Or.inr (Or.inr (Or.inl ⟨r, by omega, hr2, hl_eq.trans heq⟩))
              · exact absurd (congrArg LDLit.pol heq) (fun h => by cases h)
          · rcases hor with ⟨hL, hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR⟩
            · have hvR : (∃ hk1 : k + 1 < n, l.var = 3 * (k + 1) + 2) ∨
                  (∃ m, m < k + 1 ∧ l.var = 3 * n + 2 + m) := by
                rcases (hcE.2 _).mp hR with heq | ⟨hk1, heq⟩ | ⟨r, _, _, heq⟩ | ⟨m, hm, heq⟩
                · exfalso; exact hne (by simpa using congrArg LDLit.var heq)
                · exact Or.inl ⟨hk1, by simpa using congrArg LDLit.var heq⟩
                · exfalso
                  have hvR : l.var = 3 * r + 2 := by simpa using congrArg LDLit.var heq
                  have hpR : pR = .star := congrArg LDLit.pol heq
                  subst hpR
                  rcases (hmid1_mem _).mp hL with heq1 | heq1 | heq1 | ⟨_, heq1⟩ | ⟨r', _, _, heq1⟩ | ⟨m, _, heq1⟩
                  · have hvL : l.var = 3 * k + (if isE then 1 else 0) := by
                      simpa using congrArg LDLit.var heq1
                    omega
                  · have hvL : l.var = 3 * k + 2 := by simpa using congrArg LDLit.var heq1
                    omega
                  · have hvL : l.var = 3 * (k + 1) + 1 := by simpa using congrArg LDLit.var heq1
                    omega
                  · have hvL : l.var = 3 * (k + 1) + 2 := by simpa using congrArg LDLit.var heq1
                    omega
                  · exact absurd (congrArg LDLit.pol heq1) hne_p
                  · have hvL : l.var = 3 * n + 2 + m := by simpa using congrArg LDLit.var heq1
                    omega
                · exact Or.inr ⟨m, hm, by simpa using congrArg LDLit.var heq⟩
              rcases hvR with ⟨hk1, hvl⟩ | ⟨m, hm, hvl⟩
              · exact Or.inr (Or.inr (Or.inl ⟨k + 1, Nat.le_refl _, hk1, by rw [hl_eq, hvl]⟩))
              · exfalso
                have hpR : pR = .pos := by
                  rcases (hcE.2 _).mp hR with heq | ⟨_, heq⟩ | ⟨r, _, _, heq⟩ | ⟨m', _, heq⟩ <;>
                    have hv := congrArg LDLit.var heq <;> dsimp only at hv
                  · omega
                  · omega
                  · omega
                  · exact congrArg LDLit.pol heq
                have hpL : pL = .pos := by
                  rcases (hmid1_mem _).mp hL with heq | heq | heq | ⟨_, heq⟩ | ⟨r, _, _, heq⟩ | ⟨m', _, heq⟩ <;>
                    have hv := congrArg LDLit.var heq <;> dsimp only at hv
                  · omega
                  · omega
                  · omega
                  · omega
                  · omega
                  · exact congrArg LDLit.pol heq
                exact hne_p (hpL.trans hpR.symm)
            · exact absurd (congrArg LDLit.pol (normLDClause_uniq _ _ hL _ hR rfl)) hne_p
            · exact absurd (congrArg LDLit.pol (hcE.1 _ hL _ hR rfl)) hne_p
    · rintro (rfl | rfl | ⟨r, hr1, hr2, rfl⟩ | ⟨m, hm, rfl⟩)
      · have hagg : ∀ x ∈ mid1 ++ cE, x.var = 3 * k + (if isE then 1 else 0) → x.pol = .neg := by
          intro x hx hxv
          rcases List.mem_append.mp hx with hL | hR
          · rcases (hmid1_mem x).mp hL with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, _, rfl⟩
            · rfl
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
          · exfalso
            rcases (hcE.2 x).mp hR with rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, _, rfl⟩ <;>
              dsimp only at hxv <;> omega
        have hld := ldMerge_only_of_agree (cL := mid1) (cR := cE) (piv := 3 * (k + 1) + 1)
          (v := 3 * k + (if isE then 1 else 0)) (p := .neg) (by simp) hagg
        exact hld.2 (by omega) (Or.inl ((hmid1_mem _).mpr (Or.inl rfl)))
      · have hagg : ∀ x ∈ mid1 ++ cE, x.var = 3 * k + 2 →
            x.pol = (if !isE then .pos else .neg) := by
          intro x hx hxv
          rcases List.mem_append.mp hx with hL | hR
          · rcases (hmid1_mem x).mp hL with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, _, rfl⟩
            · exfalso; dsimp only at hxv; omega
            · rfl
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
          · exfalso
            rcases (hcE.2 x).mp hR with rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, _, rfl⟩ <;>
              dsimp only at hxv <;> omega
        have hld := ldMerge_only_of_agree (cL := mid1) (cR := cE) (piv := 3 * (k + 1) + 1)
          (v := 3 * k + 2) (p := if !isE then .pos else .neg) (by cases isE <;> simp) hagg
        exact hld.2 (by omega) (Or.inl ((hmid1_mem _).mpr (Or.inr (Or.inl rfl))))
      · by_cases hr_eq : r = k + 1
        · subst hr_eq; exact hstar_k1 hr2
        · exact ldMerge_star_keep (by omega)
            (Or.inl ((hmid1_mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, by omega, hr2, rfl⟩)))))))
      · have hagg : ∀ x ∈ mid1 ++ cE, x.var = 3 * n + 2 + m → x.pol = .pos := by
          intro x hx hxv
          rcases List.mem_append.mp hx with hL | hR
          · rcases (hmid1_mem x).mp hL with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m', _, rfl⟩
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · rfl
          · rcases (hcE.2 x).mp hR with rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m', _, rfl⟩
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · exfalso; dsimp only at hxv; omega
            · rfl
        have hld := ldMerge_only_of_agree (cL := mid1) (cR := cE) (piv := 3 * (k + 1) + 1)
          (v := 3 * n + 2 + m) (p := .pos) (by simp) hagg
        exact hld.2 (by omega) (Or.inl ((hmid1_mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, hm, rfl⟩)))))))
  have hwf_mid2 : ldExistWellFormed (kbkfPrefix n) mid2 = true := by
    refine kbkf_ldExistWF (normLDClause_uniq _) fun l hl hex => ?_
    rcases (hmid2_mem l).mp hl with rfl | rfl | ⟨r, _, hrn, rfl⟩ | ⟨_, _, rfl⟩
    · simp
    · cases isE <;> simp
    · exfalso; dsimp only at hex; rw [kbkf_not_isExist_u hrn] at hex; cases hex
    · simp
  have hno_opp3 : ∀ l ∈ mid2, ∀ l' ∈ axF, l.var = l'.var → l.var ≠ 3 * n + 2 + k → l = l' := by
    intro l hl l' hl' hveq hnep
    rcases (hF_mem l').mp hl' with rfl | rfl
    · rcases (hmid2_mem l).mp hl with rfl | rfl | ⟨r, _, _, rfl⟩ | ⟨m, _, rfl⟩
      · exfalso; dsimp only at hveq; omega
      · rfl
      · exfalso; dsimp only at hveq; omega
      · exfalso; dsimp only at hveq; omega
    · exact False.elim (hnep hveq)
  have hcomp3 : ldResolveCompat (kbkfPrefix n) (3 * n + 2 + k) mid2 axF = true :=
    ldResolveCompat_of_agree_or_ge hwf_mid2 hwf_axF fun l hl l' hl' hveq hnep => by
      have heq := hno_opp3 l hl l' hl' hveq hnep
      refine Or.inl ⟨?_, ?_, congrArg LDLit.pol heq⟩
      · rcases (hF_mem l').mp hl' with rfl | rfl
        · rw [heq]; cases isE <;> simp
        · exact False.elim (hnep hveq)
      · rcases (hF_mem l').mp hl' with rfl | rfl
        · cases isE <;> simp
        · exact False.elim (hnep hveq)
  have hout_inv : kbkfStageInv n k isE out := by
    refine ⟨normLDClause_uniq _, fun l => ?_⟩
    have hiff := ldMerge_no_new_star_iff (cL := mid2) (cR := axF) (piv := 3 * n + 2 + k)
      (normLDClause_uniq _) (normLDClause_uniq _) hno_opp3 l
    rw [show out = ldMergeClauses mid2 axF (3 * n + 2 + k) from rfl, hiff, hmid2_mem l, hF_mem l]
    constructor
    · rintro ⟨hne, hor⟩
      rcases hor with (rfl | rfl | ⟨r, hr1, hr2, rfl⟩ | ⟨m, hm, rfl⟩) | (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hk_lt, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨r, hr1, hr2, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨m, by dsimp at hne; omega, rfl⟩))
      · exact Or.inr (Or.inl ⟨hk_lt, rfl⟩)
      · exact False.elim (hne rfl)
    · rintro (rfl | ⟨_, rfl⟩ | ⟨r, hr1, hr2, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact ⟨by dsimp only; omega, Or.inl (Or.inl rfl)⟩
      · exact ⟨by dsimp only; omega, Or.inl (Or.inr (Or.inl rfl))⟩
      · exact ⟨by dsimp only; omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨r, hr1, hr2, rfl⟩)))⟩
      · exact ⟨by dsimp only; omega, Or.inl (Or.inr (Or.inr (Or.inr ⟨m, by omega, rfl⟩)))⟩
  have hD_lt : iD < M := (List.getElem?_eq_some_iff.mp hD).1
  have hE_lt : iE < M := (List.getElem?_eq_some_iff.mp hE).1
  have hoff : ∀ (tl : List LDClause) (j : Nat), getElem? (prev ++ tl) (M + j) = tl[j]? := fun tl j => by
    have h := List.getElem?_append_right (l₁ := prev) (l₂ := tl) (Nat.le_add_right M j)
    simpa [M, Nat.add_sub_cancel_left] using h
  refine ⟨?_, hout_inv⟩
  dsimp only [blk, ldStepsValid, LDStep.clause]
  simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
  refine ⟨by simp [LDStep.isValid, hAB_in, hAB_nt], ?_, ?_,
    by simp [LDStep.isValid, hF_in, hF_nt], ?_, trivial⟩
  · exact ldMerge_valid_pair
      (hoff [axAB] 0)
      (by rw [List.getElem?_append_left hD_lt, hD])
      (kbkf_isExist_of_lt (by omega) (by omega))
      ((hAB_mem _).mpr (Or.inr (Or.inr (Or.inl rfl))))
      ((hcD.2 _).mpr (Or.inl rfl))
      (fun l hl hlv => by
        rcases (hAB_mem l).mp hl with rfl | rfl | rfl | rfl <;> dsimp only at hlv
        · exfalso; omega
        · exfalso; omega
        · rfl
        · exfalso; omega)
      (fun l hl hlv => by
        rcases (hcD.2 l).mp hl with rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, _, rfl⟩ <;> dsimp only at hlv
        · rfl
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega)
      hcomp1
  · exact ldMerge_valid_pair
      (hoff [axAB, mid1] 1)
      (by rw [List.getElem?_append_left hE_lt, hE])
      (kbkf_isExist_of_lt (by omega) (by omega))
      ((hmid1_mem _).mpr (Or.inr (Or.inr (Or.inl rfl))))
      ((hcE.2 _).mpr (Or.inl rfl))
      (fun l hl hlv => by
        rcases (hmid1_mem l).mp hl with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, _, rfl⟩ <;>
          dsimp only at hlv
        · exfalso; omega
        · exfalso; omega
        · rfl
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega)
      (fun l hl hlv => by
        rcases (hcE.2 l).mp hl with rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, _, rfl⟩ <;> dsimp only at hlv
        · rfl
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega)
      hcomp2
  · exact ldMerge_valid_pair
      (hoff [axAB, mid1, mid2, axF] 2)
      (hoff [axAB, mid1, mid2, axF] 3)
      (kbkf_isExist_of_lt (by omega) (by omega))
      ((hmid2_mem _).mpr (Or.inr (Or.inr (Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩))))
      ((hF_mem _).mpr (Or.inr rfl))
      (fun l hl hlv => by
        rcases (hmid2_mem l).mp hl with rfl | rfl | ⟨r, _, _, rfl⟩ | ⟨m, _, rfl⟩ <;> dsimp only at hlv
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · rfl)
      (fun l hl hlv => by
        rcases (hF_mem l).mp hl with rfl | rfl <;> dsimp only at hlv
        · exfalso; omega
        · rfl)
      hcomp3

private theorem kbkfLDChain_build (n : Nat) :
    ∀ d ≤ n,
      ∃ (steps : List LDStep) (iD iE : Nat) (cD cE : LDClause),
        ldStepsValid (kbkfPCNF n) [] steps = true ∧
        steps.length ≤ 10 * d + 2 ∧
        getElem? (steps.map LDStep.clause) iD = some cD ∧
        getElem? (steps.map LDStep.clause) iE = some cE ∧
        kbkfStageInv n (n - d) false cD ∧
        kbkfStageInv n (n - d) true cE := by
  intro d
  induction d with
  | zero =>
      intro _
      let rawD : QClause := ⟨3 * n + (if false then 1 else 0), false⟩ :: kbkfFTail n n
      let rawE : QClause := ⟨3 * n + (if true then 1 else 0), false⟩ :: kbkfFTail n n
      refine ⟨[.axiomClause rawD, .axiomClause rawE], 0, 1,
        normLDClause (ldClauseFromQClause rawD), normLDClause (ldClauseFromQClause rawE),
        ?_, by simp, rfl, rfl, kbkf_rawDE_stageInv n false, kbkf_rawDE_stageInv n true⟩
      simp only [ldStepsValid, LDStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨kbkf_rawDE_mem_matrix n false, kbkf_rawDE_nonTaut n false⟩,
        ⟨kbkf_rawDE_mem_matrix n true, kbkf_rawDE_nonTaut n true⟩, trivial⟩
  | succ d ih =>
      intro hd_le
      obtain ⟨prevS, iD, iE, cD, cE, hprevV, hprevLen, hD, hE, hcD, hcE⟩ := ih (by omega)
      let k := n - (d + 1)
      have hnd : n - d = k + 1 := by omega
      rw [hnd] at hcD hcE
      have hk1 : k + 1 ≤ n := by omega
      have hhalfF := kbkfLDStage_half_step hk1 false hD hE hcD hcE
      have hhalfT := kbkfLDStage_half_step hk1 true hD hE hcD hcE
      let M := (prevS.map LDStep.clause).length
      let rawAB_F : QClause :=
        [⟨3 * k, false⟩, ⟨3 * k + 2, true⟩, ⟨3 * (k + 1), true⟩, ⟨3 * (k + 1) + 1, true⟩]
      let rawF_F : QClause := [⟨3 * k + 2, true⟩, ⟨3 * n + 2 + k, false⟩]
      let rawAB_T : QClause :=
        [⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩, ⟨3 * (k + 1), true⟩, ⟨3 * (k + 1) + 1, true⟩]
      let rawF_T : QClause := [⟨3 * k + 2, false⟩, ⟨3 * n + 2 + k, false⟩]
      let axAB_F := normLDClause (ldClauseFromQClause rawAB_F)
      let axF_F := normLDClause (ldClauseFromQClause rawF_F)
      let mid1_F := ldMergeClauses axAB_F cD (3 * (k + 1))
      let mid2_F := ldMergeClauses mid1_F cE (3 * (k + 1) + 1)
      let outF := ldMergeClauses mid2_F axF_F (3 * n + 2 + k)
      let axAB_T := normLDClause (ldClauseFromQClause rawAB_T)
      let axF_T := normLDClause (ldClauseFromQClause rawF_T)
      let mid1_T := ldMergeClauses axAB_T cD (3 * (k + 1))
      let mid2_T := ldMergeClauses mid1_T cE (3 * (k + 1) + 1)
      let outT := ldMergeClauses mid2_T axF_T (3 * n + 2 + k)
      let blkF : List LDStep :=
        [ .axiomClause rawAB_F,
          .ldResolve (3 * (k + 1)) M iD mid1_F,
          .ldResolve (3 * (k + 1) + 1) (M + 1) iE mid2_F,
          .axiomClause rawF_F,
          .ldResolve (3 * n + 2 + k) (M + 2) (M + 3) outF ]
      let blkT : List LDStep :=
        [ .axiomClause rawAB_T,
          .ldResolve (3 * (k + 1)) (M + 5) iD mid1_T,
          .ldResolve (3 * (k + 1) + 1) (M + 6) iE mid2_T,
          .axiomClause rawF_T,
          .ldResolve (3 * n + 2 + k) (M + 7) (M + 8) outT ]
      have hD_lt : iD < M := (List.getElem?_eq_some_iff.mp hD).1
      have hE_lt : iE < M := (List.getElem?_eq_some_iff.mp hE).1
      have hhalfT' := kbkfLDStage_half_step hk1 true
        (prev := prevS.map LDStep.clause ++ blkF.map LDStep.clause) (iD := iD) (iE := iE)
        (by rw [List.getElem?_append_left hD_lt, hD])
        (by rw [List.getElem?_append_left hE_lt, hE]) hcD hcE
      have hM5 : (prevS.map LDStep.clause ++ blkF.map LDStep.clause).length = M + 5 := by
        simp [M, blkF]
      have hT_v : ldStepsValid (kbkfPCNF n) (prevS.map LDStep.clause ++ blkF.map LDStep.clause) blkT = true := by
        simpa [blkT, rawAB_T, rawF_T, axAB_T, axF_T, mid1_T, mid2_T, outT, hM5] using hhalfT'.1
      have hF_v : ldStepsValid (kbkfPCNF n) (prevS.map LDStep.clause) blkF = true := by
        simpa [blkF, rawAB_F, rawF_F, axAB_F, axF_F, mid1_F, mid2_F, outF, M] using hhalfF.1
      refine ⟨prevS ++ (blkF ++ blkT), M + 4, M + 9, outF, outT, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ldStepsValid_append, Bool.and_eq_true]
        refine ⟨hprevV, ?_⟩
        rw [List.nil_append, ldStepsValid_append, Bool.and_eq_true]
        exact ⟨hF_v, hT_v⟩
      · simp only [List.length_append, blkF, blkT, List.length_cons, List.length_nil]
        omega
      · rw [List.map_append, List.map_append,
          List.getElem?_append_right (Nat.le_add_right M 4), Nat.add_sub_cancel_left]
        rfl
      · rw [List.map_append, List.map_append,
          List.getElem?_append_right (Nat.le_add_right M 9), Nat.add_sub_cancel_left]
        rfl
      · exact hhalfF.2
      · exact hhalfT.2

private theorem kbkfUnivRedTail_build (n : Nat) :
    ∀ d ≤ n, ∀ (prev : List LDClause) (idx : Nat) (cCur : LDClause),
      prev[idx]? = some cCur →
      (∀ l ∈ cCur, ∃ m, (n - d) ≤ m ∧ m < n ∧ l.var = 3 * m + 2) →
      ∃ tl : List LDStep,
        ldStepsValid (kbkfPCNF n) prev tl = true ∧
        tl.length = d ∧
        (d = 0 → cCur = []) ∧
        (0 < d → (tl.map LDStep.clause).getLast? = some []) := by
  intro d
  induction d with
  | zero =>
      intro _ prev idx cCur _ hcur
      have hnil : cCur = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
        obtain ⟨m, hm1, hm2, _⟩ := hcur l hl
        omega
      exact ⟨[], rfl, rfl, fun _ => hnil, fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ d ih =>
      intro hd_le prev idx cCur hidx hcur
      let r := n - (d + 1)
      let u := 3 * r + 2
      let cNext := cCur.filter (fun l => l.var != u)
      let s : LDStep := .univRed u idx cNext
      have hprev_eq : getElem? (prev ++ [s.clause]) prev.length = some cNext := by
        simp [s, LDStep.clause]
      have hnext_inv : ∀ l ∈ cNext, ∃ m, (n - d) ≤ m ∧ m < n ∧ l.var = 3 * m + 2 := by
        intro l hl
        obtain ⟨hlc, hne⟩ := List.mem_filter.mp hl
        obtain ⟨m, hm1, hm2, hlv⟩ := hcur l hlc
        have hne' : l.var ≠ u := bne_iff_ne.mp hne
        exact ⟨m, by omega, hm2, hlv⟩
      obtain ⟨tl', htlV, htlLen, hnil', hlast'⟩ := ih (by omega) (prev ++ [s.clause]) prev.length cNext
        hprev_eq hnext_inv
      have hsV : s.isValid (kbkfPCNF n) prev = true := by
        dsimp only [s, LDStep.isValid]
        rw [hidx]
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨⟨kbkf_isUniv_of_lt (by omega), fun l hl => ?_⟩, rfl⟩
        obtain ⟨m, _, hm2, hlv⟩ := hcur l hl
        have hex : isExistVar (kbkfPrefix n) l.var = false := by
          rw [hlv]; exact kbkf_not_isExist_u hm2
        exact Or.inl (by change (!isExistVar (kbkfPrefix n) l.var) = true; simp [hex])
      refine ⟨s :: tl', ?_, by simp [htlLen], fun h => False.elim (Nat.succ_ne_zero _ h), fun _ => ?_⟩
      · simp only [ldStepsValid, Bool.and_eq_true]
        exact ⟨hsV, htlV⟩
      · cases d with
        | zero =>
            have hlen0 : tl' = [] := List.length_eq_zero_iff.mp htlLen
            subst hlen0
            simp only [List.map_cons, List.map_nil, List.getLast?_singleton]
            exact congrArg some (hnil' rfl)
        | succ d' =>
            have hne : tl'.map LDStep.clause ≠ [] := by
              intro h
              have := congrArg List.length h
              simp [htlLen] at this
            rw [List.map_cons, List.getLast?_cons_of_ne_nil hne]
            exact hlast' (Nat.succ_pos _)

/-- **Explicit `O(n)` `LD-Q-Res` Refutation of `KBKF_n` (Egly–Lonsing–Oetsch 2013):**
For every `n : Nat`, `kbkfPCNF n` admits a constructive `LDQResProof` of size `≤ 11 * n + 5`
(in contrast to the `2 ^ n` lower bound in `Q-Res` and `IR-calc`). -/
theorem ldQRes_kbkf_poly_refutation (n : Nat) :
    ∃ π : LDQResProof (kbkfPCNF n), π.size ≤ 11 * n + 5 := by
  obtain ⟨chainS, iD, iE, cD0, cE0, hchainV, hchainLen, hD, hE, hcD0, hcE0⟩ :=
    kbkfLDChain_build n n (Nat.le_refl n)
  rw [Nat.sub_self] at hcD0 hcE0
  let rawR : QClause := [⟨0, true⟩, ⟨1, true⟩]
  have hR_in : rawR ∈ (kbkfPCNF n).matrix := by
    dsimp only [kbkfPCNF, kbkfMatrix]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.mpr rfl)))
  have hR_nt : isNonTaut rawR = true :=
    isNonTaut_of_nodup_vars (by simp [rawR, List.nodup_cons])
  let axR := normLDClause (ldClauseFromQClause rawR)
  have hR_mem : ∀ l : LDLit, l ∈ axR ↔ l = ⟨0, .pos⟩ ∨ l = ⟨1, .pos⟩ := by
    intro l
    rw [show axR = normLDClause (ldClauseFromQClause rawR) from rfl,
      mem_normLDClause_of_nonTaut hR_nt]
    simp [rawR, ldClauseFromQClause, ldLitFromQLit]
  let cMid := ldMergeClauses axR cD0 0
  let cEnd := ldMergeClauses cMid cE0 1
  have hwf_axR : ldExistWellFormed (kbkfPrefix n) axR = true := by
    refine kbkf_ldExistWF (normLDClause_uniq _) fun l hl _ => ?_
    rcases (hR_mem l).mp hl with rfl | rfl <;> simp
  have hwf_cD0 : ldExistWellFormed (kbkfPrefix n) cD0 = true := kbkfStageInv_wf (Nat.zero_le n) hcD0
  have hwf_cE0 : ldExistWellFormed (kbkfPrefix n) cE0 = true := kbkfStageInv_wf (Nat.zero_le n) hcE0
  have hno_sh0 : ∀ l ∈ axR, ∀ l' ∈ cD0, l.var = l'.var → l.var ≠ 0 → False := by
    intro l hl l' hl' hveq hne0
    rcases (hR_mem l).mp hl with rfl | rfl
    · exact hne0 rfl
    · rcases (hcD0.2 l').mp hl' with rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, hm, _⟩ <;>
        dsimp at hveq <;> omega
  have hcomp0 : ldResolveCompat (kbkfPrefix n) 0 axR cD0 = true :=
    ldResolveCompat_of_agree_or_ge hwf_axR hwf_cD0 fun l hl l' hl' hveq hnep =>
      False.elim (hno_sh0 l hl l' hl' hveq hnep)
  have hcMid_mem : ∀ l : LDLit, l ∈ cMid ↔
      l = ⟨1, .pos⟩ ∨
      (0 < n ∧ l = ⟨2, .pos⟩) ∨
      (∃ r, 1 ≤ r ∧ r < n ∧ l = ⟨3 * r + 2, .star⟩) := by
    have hiff := ldMerge_no_new_star_iff (cL := axR) (cR := cD0) (piv := 0)
      (normLDClause_uniq _) hcD0.1 fun l hl l' hl' hveq hnep =>
        False.elim (hno_sh0 l hl l' hl' hveq hnep)
    intro l
    rw [show cMid = ldMergeClauses axR cD0 0 from rfl, hiff l, hR_mem l, hcD0.2 l]
    dsimp only [Nat.mul_zero, Nat.zero_add, ↓reduceIte]
    constructor
    · rintro ⟨hne, hor⟩
      rcases hor with (rfl | rfl) | (rfl | h1 | h2 | ⟨m, hm, _⟩)
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
      · exact False.elim (hne rfl)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · omega
    · rintro (rfl | ⟨hn, rfl⟩ | ⟨r, hr1, hr2, rfl⟩)
      · exact ⟨by dsimp; omega, Or.inl (Or.inr rfl)⟩
      · exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inl ⟨hn, rfl⟩))⟩
      · exact ⟨by dsimp; omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr1, hr2, rfl⟩)))⟩
  have hwf_cMid : ldExistWellFormed (kbkfPrefix n) cMid = true := by
    refine kbkf_ldExistWF (normLDClause_uniq _) fun l hl hex => ?_
    rcases (hcMid_mem l).mp hl with rfl | ⟨_, rfl⟩ | ⟨r, _, hrn, rfl⟩
    · simp
    · simp
    · exfalso; dsimp only at hex; rw [kbkf_not_isExist_u hrn] at hex; cases hex
  have hcomp_end : ldResolveCompat (kbkfPrefix n) 1 cMid cE0 = true := by
    refine ldResolveCompat_of_agree_or_ge hwf_cMid hwf_cE0 fun l hl l' hl' hveq hnep => ?_
    rcases (hcE0.2 l').mp hl' with rfl | ⟨hn, rfl⟩ | ⟨r, _, hr2, rfl⟩ | ⟨m, hm, _⟩
    · exact False.elim (hnep hveq)
    · refine Or.inr ⟨?_, ?_⟩
      · have hlv : l.var = 2 := hveq
        rw [hlv]; exact kbkf_not_isExist_u hn
      · have hlv : l.var = 2 := hveq
        rw [hlv, levelOf_kbkfPrefix (by omega), levelOf_kbkfPrefix (by omega)]; omega
    · refine Or.inr ⟨?_, ?_⟩
      · have hlv : l.var = 3 * r + 2 := hveq
        rw [hlv]; exact kbkf_not_isExist_u hr2
      · have hlv : l.var = 3 * r + 2 := hveq
        rw [hlv, levelOf_kbkfPrefix (by omega), levelOf_kbkfPrefix (by omega)]; omega
    · omega
  have hcEnd_mem : ∀ l ∈ cEnd, ∃ r, 0 ≤ r ∧ r < n ∧ l.var = 3 * r + 2 := by
    intro l hl
    obtain ⟨hne, hns, hst⟩ := ldMerge_mem_back hl
    cases hp : l.pol with
    | pos | neg =>
        rcases hns (fun hs => by rw [hs] at hp; cases hp) with hmL | hmR
        · rcases (hcMid_mem l).mp hmL with rfl | ⟨hn, rfl⟩ | ⟨r, _, _, rfl⟩
          · exact False.elim (hne rfl)
          · exact ⟨0, Nat.le_refl 0, hn, rfl⟩
          · cases hp
        · rcases (hcE0.2 l).mp hmR with rfl | ⟨hn, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, hm, _⟩
          · exact False.elim (hne rfl)
          · exact ⟨0, Nat.le_refl 0, hn, rfl⟩
          · cases hp
          · omega
    | star =>
        rcases hst hp with hor | ⟨pL, pR, _, hor⟩
        · rcases hor with hL | hR
          · rcases (hcMid_mem _).mp hL with heq | ⟨hn, heq⟩ | ⟨r, hr1, hr2, heq⟩
            · exact absurd (congrArg LDLit.pol heq) (fun h => by cases h)
            · exact absurd (congrArg LDLit.pol heq) (fun h => by cases h)
            · exact ⟨r, Nat.zero_le r, hr2, by simpa using congrArg LDLit.var heq⟩
          · rcases (hcE0.2 _).mp hR with heq | ⟨hn, heq⟩ | ⟨r, hr1, hr2, heq⟩ | ⟨m, hm, _⟩
            · exact absurd (congrArg LDLit.pol heq) (fun h => by cases h)
            · exact absurd (congrArg LDLit.pol heq) (fun h => by cases h)
            · exact ⟨r, Nat.zero_le r, hr2, by simpa using congrArg LDLit.var heq⟩
            · omega
        · rcases hor with ⟨hL, _⟩ | ⟨hL, _⟩ | ⟨hL, hR⟩
          · rcases (hcMid_mem _).mp hL with heq | ⟨hn, heq⟩ | ⟨r, hr1, hr2, heq⟩
            · exfalso; exact hne (by simpa using congrArg LDLit.var heq)
            · exact ⟨0, Nat.le_refl 0, hn, by simpa using congrArg LDLit.var heq⟩
            · exact ⟨r, Nat.zero_le r, hr2, by simpa using congrArg LDLit.var heq⟩
          · rcases (hcMid_mem _).mp hL with heq | ⟨hn, heq⟩ | ⟨r, hr1, hr2, heq⟩
            · exfalso; exact hne (by simpa using congrArg LDLit.var heq)
            · exact ⟨0, Nat.le_refl 0, hn, by simpa using congrArg LDLit.var heq⟩
            · exact ⟨r, Nat.zero_le r, hr2, by simpa using congrArg LDLit.var heq⟩
          · rcases (hcE0.2 _).mp hL with heq | ⟨hn, heq⟩ | ⟨r, hr1, hr2, heq⟩ | ⟨m, hm, _⟩
            · exfalso; exact hne (by simpa using congrArg LDLit.var heq)
            · exact ⟨0, Nat.le_refl 0, hn, by simpa using congrArg LDLit.var heq⟩
            · exact ⟨r, Nat.zero_le r, hr2, by simpa using congrArg LDLit.var heq⟩
            · omega
  let M := (chainS.map LDStep.clause).length
  let midEndS : List LDStep :=
    [ .axiomClause rawR,
      .ldResolve 0 M iD cMid,
      .ldResolve 1 (M + 1) iE cEnd ]
  have hD_lt : iD < M := (List.getElem?_eq_some_iff.mp hD).1
  have hE_lt : iE < M := (List.getElem?_eq_some_iff.mp hE).1
  have hoff : ∀ (tl : List LDClause) (j : Nat),
      getElem? (chainS.map LDStep.clause ++ tl) (M + j) = tl[j]? := fun tl j => by
    have h := List.getElem?_append_right (l₁ := chainS.map LDStep.clause) (l₂ := tl) (Nat.le_add_right M j)
    simpa [M, Nat.add_sub_cancel_left] using h
  have hmidEndV : ldStepsValid (kbkfPCNF n) (chainS.map LDStep.clause) midEndS = true := by
    dsimp only [midEndS, ldStepsValid, LDStep.clause]
    simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
    refine ⟨by simp [LDStep.isValid, hR_in, hR_nt], ?_, ?_, trivial⟩
    · exact ldMerge_valid_pair
        (hoff [axR] 0)
        (by rw [List.getElem?_append_left hD_lt, hD])
        (kbkf_isExist_of_lt (by omega) (by omega))
        ((hR_mem _).mpr (Or.inl rfl))
        ((hcD0.2 _).mpr (Or.inl rfl))
        (fun l hl hlv => by
          rcases (hR_mem l).mp hl with rfl | rfl <;> dsimp only at hlv
          · rfl
          · exfalso; omega)
        (fun l hl hlv => by
          rcases (hcD0.2 l).mp hl with rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, hm, _⟩
          · rfl
          · exfalso; dsimp only at hlv; omega
          · exfalso; dsimp only at hlv; omega
          · omega)
        hcomp0
    · exact ldMerge_valid_pair
        (hoff [axR, cMid] 1)
        (by rw [List.getElem?_append_left hE_lt, hE])
        (kbkf_isExist_of_lt (by omega) (by omega))
        ((hcMid_mem _).mpr (Or.inl rfl))
        ((hcE0.2 _).mpr (Or.inl rfl))
        (fun l hl hlv => by
          rcases (hcMid_mem l).mp hl with rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ <;> dsimp only at hlv
          · rfl
          · exfalso; omega
          · exfalso; omega)
        (fun l hl hlv => by
          rcases (hcE0.2 l).mp hl with rfl | ⟨_, rfl⟩ | ⟨r, _, _, rfl⟩ | ⟨m, hm, _⟩
          · rfl
          · exfalso; dsimp only at hlv; omega
          · exfalso; dsimp only at hlv; omega
          · omega)
        hcomp_end
  let preTail := chainS.map LDStep.clause ++ midEndS.map LDStep.clause
  have hcEnd_at : preTail[M + 2]? = some cEnd := by
    dsimp only [preTail, midEndS]
    rw [List.getElem?_append_right (Nat.le_add_right M 2), Nat.add_sub_cancel_left]
    rfl
  obtain ⟨tailS, htailV, htailLen, hnil0, hlastpos⟩ :=
    kbkfUnivRedTail_build n n (Nat.le_refl n) preTail (M + 2) cEnd hcEnd_at
      (by simpa [Nat.sub_self] using hcEnd_mem)
  let fullS := chainS ++ midEndS ++ tailS
  have hfullV : ldStepsValid (kbkfPCNF n) [] fullS = true := by
    dsimp only [fullS]
    rw [ldStepsValid_append, Bool.and_eq_true, ldStepsValid_append, Bool.and_eq_true]
    refine ⟨⟨hchainV, by simpa only [List.nil_append] using hmidEndV⟩, ?_⟩
    simpa [preTail, List.map_append] using htailV
  have hfull_ne : fullS ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [fullS, midEndS] at this
  have hfull_last : (fullS.map LDStep.clause).getLast? = some [] := by
    dsimp only [fullS]
    rw [List.map_append, List.map_append]
    cases n with
    | zero =>
        have htl0 : tailS = [] := List.length_eq_zero_iff.mp htailLen
        have hc0 : cEnd = [] := hnil0 rfl
        simp [htl0, midEndS, LDStep.clause, hc0]
    | succ m =>
        have htl_ne : tailS.map LDStep.clause ≠ [] := by
          intro h
          have := congrArg List.length h
          simp [htailLen] at this
        rw [List.getLast?_append_of_ne_nil _ htl_ne]
        exact hlastpos (Nat.succ_pos m)
  have hmap_ne : fullS.map LDStep.clause ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hfull_ne] at this
  have hlast_eq : (fullS.getLast hfull_ne).clause = [] := by
    have hgl := List.getLast?_eq_some_getLast hmap_ne
    rw [hfull_last] at hgl
    have hinv := Option.some.inj hgl
    rw [List.getLast_map] at hinv
    exact hinv.symm
  refine ⟨{ steps := fullS, nonempty := hfull_ne, valid := hfullV, concludes_empty := hlast_eq }, ?_⟩
  change fullS.length ≤ 11 * n + 5
  simp only [fullS, List.length_append, midEndS, List.length_cons, List.length_nil, htailLen]
  omega

/-! ## Section 2: `KBKF-lq_n` — Polynomial `QU-Res` Upper Bound & Exponential `LD-Q-Res` Lower Bound -/

/-- Prefix of `KBKF-lq_n` (Balabanov–Jiang / Beyersdorff–Chew–Janota): inserts a splitting universal
variable `z = 3 * n + 2` before `f_0, ..., f_{n-1}` (`4 * n + 3` variables total). -/
def kbkflqPrefix (n : Nat) : Prefix :=
  ((List.range n).flatMap fun i => [(.exist, 3 * i), (.exist, 3 * i + 1), (.univ, 3 * i + 2)]) ++
  [(.exist, 3 * n), (.exist, 3 * n + 1), (.univ, 3 * n + 2)] ++
  (List.range n).map (fun k => (.exist, 3 * n + 3 + k))

/-- Positive `f`-literal tail `[f_0, ..., f_{m-1}]` (`f_k = 3 * n + 3 + k`) of `KBKF-lq_n`. -/
def kbkflqFTail (n m : Nat) : QClause :=
  (List.range m).map fun k => ⟨3 * n + 3 + k, true⟩

/-- Matrix of `KBKF-lq_n`: identical root and step clauses to `KBKF_n`, tail links `¬d_n ∨ z ∨ f_0 ⋯`
and `¬e_n ∨ ¬z ∨ f_0 ⋯`, and split universal-pivot guards `±u_k ∨ ±z ∨ ¬f_k` (`k < n`). -/
def kbkflqMatrix (n : Nat) : List QClause :=
  [[⟨0, true⟩, ⟨1, true⟩]] ++
  ((List.range n).flatMap fun i =>
    [ [⟨3 * i, false⟩, ⟨3 * i + 2, true⟩, ⟨3 * (i + 1), true⟩, ⟨3 * (i + 1) + 1, true⟩],
      [⟨3 * i + 1, false⟩, ⟨3 * i + 2, false⟩, ⟨3 * (i + 1), true⟩, ⟨3 * (i + 1) + 1, true⟩] ]) ++
  [ ⟨3 * n, false⟩ :: ⟨3 * n + 2, true⟩ :: kbkflqFTail n n,
    ⟨3 * n + 1, false⟩ :: ⟨3 * n + 2, false⟩ :: kbkflqFTail n n ] ++
  ((List.range n).flatMap fun k =>
    [ [⟨3 * k + 2, true⟩, ⟨3 * n + 2, true⟩, ⟨3 * n + 3 + k, false⟩],
      [⟨3 * k + 2, true⟩, ⟨3 * n + 2, false⟩, ⟨3 * n + 3 + k, false⟩],
      [⟨3 * k + 2, false⟩, ⟨3 * n + 2, true⟩, ⟨3 * n + 3 + k, false⟩],
      [⟨3 * k + 2, false⟩, ⟨3 * n + 2, false⟩, ⟨3 * n + 3 + k, false⟩] ])

/-- The variable list of `kbkflqPrefix n` equals `List.range (4 * n + 3)`. -/
theorem kbkflqPrefix_vars_eq (n : Nat) : prefixVars (kbkflqPrefix n) = List.range (4 * n + 3) := by
  have hhead : (kbkfHeadList n).map Prod.snd = List.range (3 * n) := kbkfHeadList_vars n
  dsimp only [kbkfHeadList] at hhead
  simp only [kbkflqPrefix, prefixVars, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def]
  rw [hhead]
  have hmid : List.range (3 * n) ++ [3 * n, 3 * n + 1, 3 * n + 2] = List.range (3 * n + 3) := by
    rw [show 3 * n + 3 = 3 * n + 1 + 1 + 1 from rfl,
      List.range_succ, List.range_succ, List.range_succ, List.append_assoc, List.append_assoc]
    rfl
  rw [hmid, range_append_shift_local (3 * n + 3) n, show 3 * n + 3 + n = 4 * n + 3 from by omega]

/-- Closed `PCNF` for `KBKF-lq_n`. -/
def kbkflqPCNF (n : Nat) : PCNF where
  qprefix := kbkflqPrefix n
  matrix := kbkflqMatrix n
  wf_prefix := by change (prefixVars (kbkflqPrefix n)).Nodup; rw [kbkflqPrefix_vars_eq]; exact List.nodup_range
  wf_matrix := by
    intro c hc l hl
    change l.var ∈ prefixVars (kbkflqPrefix n)
    rw [kbkflqPrefix_vars_eq, List.mem_range]
    dsimp only [kbkflqMatrix] at hc
    rcases List.mem_append.mp hc with h123 | hguard
    · rcases List.mem_append.mp h123 with h12 | htail
      · rcases List.mem_append.mp h12 with hroot | hstep
        · obtain rfl := List.mem_singleton.mp hroot
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> dsimp only <;> omega
        · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp hstep
          have := List.mem_range.mp hi_r
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
          rcases hi_c with rfl | rfl <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
             rcases hl with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
        rcases htail with rfl | rfl <;>
          (rcases List.mem_cons.mp hl with rfl | hl1;
           · dsimp only; omega
           · rcases List.mem_cons.mp hl1 with rfl | hft
             · dsimp only; omega
             · obtain ⟨k, hk_r, rfl⟩ := List.mem_map.mp hft
               have := List.mem_range.mp hk_r; dsimp only; omega)
    · obtain ⟨k, hk_r, hk_c⟩ := List.mem_flatMap.mp hguard
      have := List.mem_range.mp hk_r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_c
      rcases hk_c with rfl | rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
         rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega)

/-- Exact quantifier lookup for `kbkflqPrefix n` on any `v < 4 * n + 3`. -/
theorem quantOf_kbkflqPrefix_eq {n v : Nat} (hv : v < 4 * n + 3) :
    quantOf (kbkflqPrefix n) v =
      some (if (decide (v < 3 * n) && (v % 3 == 2)) || (v == 3 * n + 2) then .univ else .exist) := by
  let P0 := kbkfHeadList n
  let P1 : Prefix := [(.exist, 3 * n), (.exist, 3 * n + 1), (.univ, 3 * n + 2)]
  let P2 := ((List.range n).map (3 * n + 3 + ·)).map (Quant.exist, ·)
  have hP : kbkflqPrefix n = P0 ++ (P1 ++ P2) := by
    simp only [kbkflqPrefix, P0, kbkfHeadList, P1, P2, List.append_assoc, List.map_map]; rfl
  rw [hP]
  by_cases hlt : v < 3 * n
  · have hne : v ≠ 3 * n + 2 := by omega
    rw [quantOf_append_left (by rw [kbkfHeadList_vars]; exact List.mem_range.mpr hlt),
      quantOf_kbkfHeadList n v hlt]
    simp only [decide_eq_true hlt, Bool.true_and, beq_false_of_ne hne, Bool.or_false]
  · rw [quantOf_append_right (by rw [kbkfHeadList_vars, List.mem_range]; omega)]
    simp only [decide_eq_false hlt, Bool.false_and, Bool.false_or]
    by_cases h32 : v ≤ 3 * n + 2
    · rcases (show v = 3 * n ∨ v = 3 * n + 1 ∨ v = 3 * n + 2 by omega) with rfl | rfl | rfl
      · have hne : 3 * n ≠ 3 * n + 2 := by omega
        rw [quantOf_append_left List.mem_cons_self]
        simp only [P1, quantOf, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      · have hne : 3 * n + 1 ≠ 3 * n + 2 := by omega
        rw [quantOf_append_left (List.mem_cons_of_mem _ List.mem_cons_self)]
        simp only [P1, quantOf, show 3 * n + 1 ≠ 3 * n from by omega,
          beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      · rw [quantOf_append_left (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]
        simp only [P1, quantOf, show 3 * n + 2 ≠ 3 * n from by omega,
          show 3 * n + 2 ≠ 3 * n + 1 from by omega, beq_self_eq_true, ↓reduceIte]
    · have hnin1 : v ∉ prefixVars P1 := by
        dsimp only [P1, prefixVars]; simp only [List.map, List.mem_cons, List.not_mem_nil, or_false]; omega
      have hne : v ≠ 3 * n + 2 := by omega
      rw [quantOf_append_right hnin1]
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact quantOf_map_const .exist _
        (List.mem_map.mpr ⟨v - (3 * n + 3), List.mem_range.mpr (by omega), by omega⟩)

/-- Every variable `v < 4 * n + 3` has level `v` in `kbkflqPrefix n`. -/
theorem levelOf_kbkflqPrefix {n v : Nat} (hv : v < 4 * n + 3) :
    levelOf (kbkflqPrefix n) v = v := by
  let P0 := kbkfHeadList n
  let P1 : Prefix := [(.exist, 3 * n), (.exist, 3 * n + 1), (.univ, 3 * n + 2)]
  let P2 := ((List.range n).map (3 * n + 3 + ·)).map (Quant.exist, ·)
  have hP : kbkflqPrefix n = P0 ++ (P1 ++ P2) := by
    simp only [kbkflqPrefix, P0, kbkfHeadList, P1, P2, List.append_assoc, List.map_map]; rfl
  rw [hP]
  by_cases hlt : v < 3 * n
  · rw [levelOf_append_left (by rw [kbkfHeadList_vars]; exact List.mem_range.mpr hlt)]
    exact levelOf_kbkfHeadList n v hlt
  · rw [levelOf_append_right (by rw [kbkfHeadList_vars, List.mem_range]; omega), kbkfHeadList_length]
    by_cases h32 : v ≤ 3 * n + 2
    · rcases (show v = 3 * n ∨ v = 3 * n + 1 ∨ v = 3 * n + 2 by omega) with rfl | rfl | rfl
      · rw [levelOf_append_left List.mem_cons_self]; simp only [P1, levelOf, ↓reduceIte]; omega
      · rw [levelOf_append_left (List.mem_cons_of_mem _ List.mem_cons_self)]
        simp only [P1, levelOf, show 3 * n + 1 ≠ 3 * n from by omega, ↓reduceIte]
      · rw [levelOf_append_left (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]
        simp only [P1, levelOf, show 3 * n + 2 ≠ 3 * n from by omega,
          show 3 * n + 2 ≠ 3 * n + 1 from by omega, ↓reduceIte]
    · have hnin1 : v ∉ prefixVars P1 := by
        dsimp only [P1, prefixVars]; simp only [List.map, List.mem_cons, List.not_mem_nil, or_false]; omega
      rw [levelOf_append_right hnin1]
      have hP2_eq : P2 = (List.range n).map (fun i => (.exist, 3 * n + 3 + i)) := by
        simp [P2, List.map_map, Function.comp_def]
      rw [hP2_eq]
      have hsh := (quantOf_map_shift (q := .exist) n (3 * n + 3) (v - (3 * n + 3)) (by omega)).2
      rw [show (3 * n + 3) + (v - (3 * n + 3)) = v from by omega] at hsh
      have hlen1 : P1.length = 3 := rfl
      omega

private theorem qbfStepsValid_append_local {allow : Bool} {Φ : PCNF} {s₁ s₂ : List QBFResStep} :
    ∀ (prev : List QClause),
      qbfStepsValid allow Φ prev (s₁ ++ s₂) =
        (qbfStepsValid allow Φ prev s₁ &&
         qbfStepsValid allow Φ (prev ++ s₁.map QBFResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp [qbfStepsValid]
  | cons s ss ih =>
      intro prev
      dsimp only [List.cons_append, qbfStepsValid]
      rw [ih (prev ++ [s.clause]), Bool.and_assoc]
      have hmap : (prev ++ [s.clause]) ++ ss.map QBFResStep.clause =
          prev ++ (s :: ss).map QBFResStep.clause := by
        simp only [List.map_cons, List.append_assoc, List.singleton_append]
      rw [hmap]

private theorem kbkflq_qu_resolve_valid {n piv iL iR : Nat} {prev : List QClause}
    {cL cR c : QClause}
    (hL : prev[iL]? = some cL) (hR : prev[iR]? = some cR)
    (hpiv : piv < 4 * n + 3)
    (hmL : ⟨piv, true⟩ ∈ cL) (hmR : ⟨piv, false⟩ ∈ cR)
    (hsL : ∀ l ∈ cL, l = ⟨piv, true⟩ ∨ l ∈ c)
    (hsR : ∀ l ∈ cR, l = ⟨piv, false⟩ ∨ l ∈ c)
    (hsub : ∀ l ∈ c, (l ∈ cL ∧ l ≠ ⟨piv, true⟩) ∨ (l ∈ cR ∧ l ≠ ⟨piv, false⟩))
    (hnt : isNonTaut c = true) :
    (QBFResStep.resolve piv iL iR c).isValid true (kbkflqPCNF n) prev = true := by
  dsimp only [QBFResStep.isValid]
  rw [hL, hR]
  have hp_mem : piv ∈ prefixVars (kbkflqPCNF n).qprefix := by
    change piv ∈ prefixVars (kbkflqPrefix n)
    rw [kbkflqPrefix_vars_eq, List.mem_range]; exact hpiv
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hp_mem, hmL⟩, hmR⟩, hsL⟩, hsR⟩, hsub⟩, hnt⟩

private theorem kbkflq_qu_univ_valid {n u idx : Nat} {prev : List QClause} {c₀ c : QClause}
    (hidx : prev[idx]? = some c₀)
    (hu_lt : u < 4 * n + 3)
    (hu : quantOf (kbkflqPrefix n) u = some .univ)
    (hlev : ∀ l ∈ c₀, quantOf (kbkflqPrefix n) l.var = some .exist →
      levelOf (kbkflqPrefix n) l.var < levelOf (kbkflqPrefix n) u)
    (hdrop : ∀ l ∈ c₀, l.var = u ∨ l ∈ c)
    (hkeep : ∀ l ∈ c, l ∈ c₀ ∧ l.var ≠ u)
    (hnt : isNonTaut c = true) :
    (QBFResStep.univRed u idx c).isValid true (kbkflqPCNF n) prev = true := by
  dsimp only [QBFResStep.isValid]
  rw [hidx]
  have _ := hu_lt
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨hu, fun l hl => ?_⟩, hdrop⟩, hkeep⟩, hnt⟩
  cases hq : quantOf (kbkflqPrefix n) l.var with
  | none => exact Or.inl (by change (quantOf (kbkflqPrefix n) l.var == some .exist) = false; rw [hq]; rfl)
  | some q =>
      cases q with
      | univ => exact Or.inl (by change (quantOf (kbkflqPrefix n) l.var == some .exist) = false; rw [hq]; rfl)
      | exist => exact Or.inr (hlev l hl hq)

private theorem kbkflq_qu_guards (n : Nat) :
    ∀ m ≤ n, ∃ steps : List QBFResStep,
      qbfStepsValid true (kbkflqPCNF n) [] steps = true ∧
      steps.length = 7 * m ∧
      ∀ k < m, ∃ idx : Nat, getElem? (steps.map QBFResStep.clause) idx =
        some ([{ var := 3 * n + 3 + k, sign := false }] : QClause) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨[], rfl, rfl, fun k hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | succ m ih =>
      intro hm_le
      obtain ⟨prevS, hprevV, hprevLen, hprevG⟩ := ih (by omega)
      let c00 : QClause := [⟨3 * m + 2, true⟩, ⟨3 * n + 2, true⟩, ⟨3 * n + 3 + m, false⟩]
      let c01 : QClause := [⟨3 * m + 2, true⟩, ⟨3 * n + 2, false⟩, ⟨3 * n + 3 + m, false⟩]
      let c10 : QClause := [⟨3 * m + 2, false⟩, ⟨3 * n + 2, true⟩, ⟨3 * n + 3 + m, false⟩]
      let c11 : QClause := [⟨3 * m + 2, false⟩, ⟨3 * n + 2, false⟩, ⟨3 * n + 3 + m, false⟩]
      let cp : QClause := [⟨3 * m + 2, true⟩, ⟨3 * n + 3 + m, false⟩]
      let cn : QClause := [⟨3 * m + 2, false⟩, ⟨3 * n + 3 + m, false⟩]
      let cf : QClause := [⟨3 * n + 3 + m, false⟩]
      let M := (prevS.map QBFResStep.clause).length
      let blk : List QBFResStep :=
        [ .axiomClause c00, .axiomClause c01, .axiomClause c10, .axiomClause c11,
          .resolve (3 * n + 2) (M + 0) (M + 1) cp,
          .resolve (3 * n + 2) (M + 2) (M + 3) cn,
          .resolve (3 * m + 2) (M + 4) (M + 5) cf ]
      have hin : ∀ c ∈ [c00, c01, c10, c11], c ∈ (kbkflqPCNF n).matrix := fun c hc => by
        dsimp only [kbkflqPCNF, kbkflqMatrix]
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega), ?_⟩)
        simpa using hc
      have hoff : ∀ (tl : List QClause) (j : Nat),
          getElem? (prevS.map QBFResStep.clause ++ tl) (M + j) = tl[j]? := fun tl j => by
        have h := List.getElem?_append_right (l₁ := prevS.map QBFResStep.clause) (l₂ := tl)
          (Nat.le_add_right M j)
        simpa [M, Nat.add_sub_cancel_left] using h
      have hnt3 : ∀ a b : Bool, isNonTaut [⟨3 * m + 2, a⟩, ⟨3 * n + 2, b⟩, ⟨3 * n + 3 + m, false⟩] = true :=
        fun a b => isNonTaut_of_nodup_vars (by
          simp [List.nodup_cons, show m ≠ n from by omega,
            show 3 * m + 2 ≠ 3 * n + 3 + m from by omega, show 3 * n + 2 ≠ 3 * n + 3 + m from by omega])
      have hnt_cp : isNonTaut cp = true :=
        isNonTaut_of_nodup_vars (by simp [cp, List.nodup_cons, show 3 * m + 2 ≠ 3 * n + 3 + m from by omega])
      have hnt_cn : isNonTaut cn = true :=
        isNonTaut_of_nodup_vars (by simp [cn, List.nodup_cons, show 3 * m + 2 ≠ 3 * n + 3 + m from by omega])
      have hnt_cf : isNonTaut cf = true := isNonTaut_of_nodup_vars (by simp [cf])
      have hblkV : qbfStepsValid true (kbkflqPCNF n) (prevS.map QBFResStep.clause) blk = true := by
        dsimp only [blk, qbfStepsValid, QBFResStep.clause, QBFResStep.isValid]
        simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
        refine ⟨⟨decide_eq_true (hin c00 (by simp)), hnt3 true true⟩,
          ⟨decide_eq_true (hin c01 (by simp)), hnt3 true false⟩,
          ⟨decide_eq_true (hin c10 (by simp)), hnt3 false true⟩,
          ⟨decide_eq_true (hin c11 (by simp)), hnt3 false false⟩,
          ?_, ?_, ?_, trivial⟩
        · exact kbkflq_qu_resolve_valid (hoff _ 0) (hoff _ 1) (by omega)
            (by simp [c00]) (by simp [c01])
            (fun l hl => by simp only [c00, List.mem_cons, List.not_mem_nil, or_false] at hl
                            rcases hl with rfl | rfl | rfl <;> simp [cp])
            (fun l hl => by simp only [c01, List.mem_cons, List.not_mem_nil, or_false] at hl
                            rcases hl with rfl | rfl | rfl <;> simp [cp])
            (fun l hl => by simp only [cp, List.mem_cons, List.not_mem_nil, or_false] at hl
                            rcases hl with rfl | rfl
                            · exact Or.inl ⟨by simp [c00], fun h => by
                                have := congrArg QLit.var h; dsimp at this; omega⟩
                            · exact Or.inl ⟨by simp [c00], fun h => by
                                have := congrArg QLit.var h; dsimp at this; omega⟩)
            hnt_cp
        · exact kbkflq_qu_resolve_valid (hoff _ 2) (hoff _ 3) (by omega)
            (by simp [c10]) (by simp [c11])
            (fun l hl => by simp only [c10, List.mem_cons, List.not_mem_nil, or_false] at hl
                            rcases hl with rfl | rfl | rfl <;> simp [cn])
            (fun l hl => by simp only [c11, List.mem_cons, List.not_mem_nil, or_false] at hl
                            rcases hl with rfl | rfl | rfl <;> simp [cn])
            (fun l hl => by simp only [cn, List.mem_cons, List.not_mem_nil, or_false] at hl
                            rcases hl with rfl | rfl
                            · exact Or.inl ⟨by simp [c10], fun h => by
                                have := congrArg QLit.var h; dsimp at this; omega⟩
                            · exact Or.inl ⟨by simp [c10], fun h => by
                                have := congrArg QLit.var h; dsimp at this; omega⟩)
            hnt_cn
        · exact kbkflq_qu_resolve_valid (hoff _ 4) (hoff _ 5) (by omega)
            (by simp [cp]) (by simp [cn])
            (fun l hl => by simp only [cp, List.mem_cons, List.not_mem_nil, or_false] at hl
                            rcases hl with rfl | rfl <;> simp [cf])
            (fun l hl => by simp only [cn, List.mem_cons, List.not_mem_nil, or_false] at hl
                            rcases hl with rfl | rfl <;> simp [cf])
            (fun l hl => by obtain rfl := List.mem_singleton.mp hl
                            exact Or.inl ⟨by simp [cp], fun h => by have := congrArg QLit.var h; dsimp at this; omega⟩)
            hnt_cf
      refine ⟨prevS ++ blk, ?_, ?_, ?_⟩
      · rw [qbfStepsValid_append_local, Bool.and_eq_true]
        exact ⟨hprevV, by simpa only [List.nil_append] using hblkV⟩
      · simp only [List.length_append, blk, List.length_cons, List.length_nil, hprevLen]; omega
      · intro k hk
        by_cases hkm : k < m
        · obtain ⟨idx, hidx⟩ := hprevG k hkm
          have hidx_lt : idx < M := (List.getElem?_eq_some_iff.mp hidx).1
          exact ⟨idx, by rw [List.map_append, List.getElem?_append_left hidx_lt, hidx]⟩
        · have hkm_eq : k = m := by omega
          subst hkm_eq
          refine ⟨M + 6, ?_⟩
          rw [List.map_append, List.getElem?_append_right (Nat.le_add_right M 6), Nat.add_sub_cancel_left]
          rfl

private theorem range'_drop_lt : ∀ (a len d : Nat), d < len →
    (List.range' a len).drop d = (a + d) :: (List.range' a len).drop (d + 1)
  | _, 0, _, hd => False.elim (Nat.not_lt_zero _ hd)
  | a, len + 1, 0, _ => by simp [List.range']
  | a, len + 1, d + 1, hd => by
      have h := range'_drop_lt (a + 1) len d (by omega)
      simp only [List.range', List.drop_succ_cons]
      rwa [show a + 1 + d = a + (d + 1) from by omega] at h

private theorem range_drop_lt {n d : Nat} (hd : d < n) :
    (List.range n).drop d = d :: (List.range n).drop (d + 1) := by
  rw [List.range_eq_range']
  simpa using range'_drop_lt 0 n d hd

private theorem range'_drop_ge : ∀ (a len d x : Nat),
    x ∈ (List.range' a len).drop d → a + d ≤ x
  | _, 0, _, _, hx => by simp at hx
  | a, _ + 1, 0, x, hx => by simp only [List.drop_zero, List.mem_range'] at hx; omega
  | a, len + 1, d + 1, x, hx => by
      simp only [List.range', List.drop_succ_cons] at hx
      have := range'_drop_ge (a + 1) len d x hx
      omega

private theorem range_drop_ge {n d x : Nat} (hx : x ∈ (List.range n).drop d) : d ≤ x := by
  rw [List.range_eq_range'] at hx
  simpa using range'_drop_ge 0 n d x hx

private theorem kbkflq_qu_tail_cancel (n : Nat) (isE : Bool) (guards : List QBFResStep)
    (hguards : ∀ k < n, ∃ idx : Nat,
      getElem? (guards.map QBFResStep.clause) idx = some ([{ var := 3 * n + 3 + k, sign := false }] : QClause)) :
    ∃ steps : List QBFResStep,
      qbfStepsValid true (kbkflqPCNF n) (guards.map QBFResStep.clause) steps = true ∧
      steps.length = n + 2 ∧
      getElem? (steps.map QBFResStep.clause) (n + 1) =
        some ([{ var := 3 * n + (if isE then 1 else 0), sign := false }] : QClause) := by
  let vLit : QLit := ⟨3 * n + (if isE then 1 else 0), false⟩
  let zLit : QLit := ⟨3 * n + 2, !isE⟩
  let stepCl (d : Nat) : QClause := vLit :: zLit :: ((List.range n).drop d).map (fun k => ⟨3 * n + 3 + k, true⟩)
  have h01 : (if isE then (1 : Nat) else 0) ≤ 1 := by cases isE <;> decide
  have stepCl_nt : ∀ d ≤ n, isNonTaut (stepCl d) = true := fun d _ => by
    refine isNonTaut_of_nodup_vars ?_
    have hnd_drop : ((List.range n).drop d).Nodup := List.Nodup.sublist (List.drop_sublist _ _) List.nodup_range
    have hvars : (stepCl d).map QLit.var = vLit.var :: zLit.var :: ((List.range n).drop d).map (3 * n + 3 + ·) := by
      simp [stepCl, List.map_map, Function.comp_def]
    rw [hvars, List.nodup_cons]
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, List.Nodup.map (fun _ _ h => by omega) hnd_drop⟩⟩
    · simp only [List.mem_cons, List.mem_map]; rintro (h | ⟨k, hk, heq⟩)
      · have := h; dsimp only [vLit, zLit] at this; omega
      · have := List.mem_of_mem_drop hk; simp at this; dsimp only [vLit] at heq; omega
    · simp only [List.mem_map]; rintro ⟨k, hk, heq⟩
      have := List.mem_of_mem_drop hk; simp at this; dsimp only [zLit] at heq; omega
  have buildDrop : ∀ d ≤ n, ∃ ds : List QBFResStep,
      qbfStepsValid true (kbkflqPCNF n) (guards.map QBFResStep.clause) ds = true ∧
      ds.length = d + 1 ∧
      getElem? (ds.map QBFResStep.clause) d = some (stepCl d) := by
    intro d
    induction d with
    | zero =>
        intro _
        have hax_in : stepCl 0 ∈ (kbkflqPCNF n).matrix := by
          dsimp only [kbkflqPCNF, kbkflqMatrix, stepCl, kbkflqFTail, vLit, zLit]
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          cases isE
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        refine ⟨[.axiomClause (stepCl 0)], ?_, rfl, rfl⟩
        simp [qbfStepsValid, QBFResStep.isValid, hax_in, stepCl_nt 0 (Nat.zero_le n)]
    | succ d ih =>
        intro hd_le
        obtain ⟨prevDs, hprevV, hprevLen, hcur⟩ := ih (by omega)
        obtain ⟨gIdx, hg⟩ := hguards d (by omega)
        let M := (guards.map QBFResStep.clause).length
        have hdrop := range_drop_lt (by omega : d < n)
        have hsplit : stepCl d = vLit :: zLit :: ⟨3 * n + 3 + d, true⟩ ::
            ((List.range n).drop (d + 1)).map (fun k => ⟨3 * n + 3 + k, true⟩) := by
          simp only [stepCl, hdrop, List.map_cons]
        have hg_lt : gIdx < M := (List.getElem?_eq_some_iff.mp hg).1
        have hcur_all : getElem? (guards.map QBFResStep.clause ++ prevDs.map QBFResStep.clause) (M + d) =
            some (stepCl d) := by
          rw [List.getElem?_append_right (Nat.le_add_right M d), Nat.add_sub_cancel_left]; exact hcur
        have hg_all : getElem? (guards.map QBFResStep.clause ++ prevDs.map QBFResStep.clause) gIdx =
            some [⟨3 * n + 3 + d, false⟩] := by
          rw [List.getElem?_append_left hg_lt]; exact hg
        let s : QBFResStep := .resolve (3 * n + 3 + d) (M + d) gIdx (stepCl (d + 1))
        have hsV : s.isValid true (kbkflqPCNF n)
            (guards.map QBFResStep.clause ++ prevDs.map QBFResStep.clause) = true := by
          refine kbkflq_qu_resolve_valid hcur_all hg_all (by omega)
            (by rw [hsplit]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            List.mem_cons_self ?_ ?_ ?_ (stepCl_nt (d + 1) hd_le)
          · intro l hl
            rw [hsplit] at hl
            rcases List.mem_cons.mp hl with rfl | hl1
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp hl1 with rfl | hl2
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp hl2 with rfl | hl3
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl3))
          · intro l hl
            rcases List.mem_singleton.mp hl with rfl
            exact Or.inl rfl
          · intro l hl
            refine Or.inl ⟨?_, ?_⟩
            · rw [hsplit]
              rcases List.mem_cons.mp hl with rfl | hl1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hl1 with rfl | hl2
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl2))
            · rcases List.mem_cons.mp hl with rfl | hl1
              · intro heq; have := congrArg QLit.var heq; dsimp only [vLit] at this; omega
              · rcases List.mem_cons.mp hl1 with rfl | hl2
                · intro heq; have := congrArg QLit.var heq; dsimp only [zLit] at this; omega
                · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl2
                  intro heq
                  have hk_ge := range_drop_ge hk
                  have := congrArg QLit.var heq
                  dsimp only at this; omega
        refine ⟨prevDs ++ [s], ?_, by simp [hprevLen], ?_⟩
        · rw [qbfStepsValid_append_local, Bool.and_eq_true]
          exact ⟨hprevV, by simp [qbfStepsValid, hsV]⟩
        · have hlen : (prevDs.map QBFResStep.clause).length = d + 1 := by simp [hprevLen]
          rw [List.map_append, List.map_singleton,
            List.getElem?_append_right (by omega), hlen, Nat.sub_self]
          rfl
  obtain ⟨ds, hdsV, hdsLen, hdn⟩ := buildDrop n (Nat.le_refl n)
  have hdrop_n : (List.range n).drop n = [] := List.drop_of_length_le (by simp)
  have hsn : stepCl n = [vLit, zLit] := by dsimp only [stepCl]; rw [hdrop_n]; rfl
  rw [hsn] at hdn
  let M := (guards.map QBFResStep.clause).length
  have hdn_all : getElem? (guards.map QBFResStep.clause ++ ds.map QBFResStep.clause) (M + n) =
      some [vLit, zLit] := by
    rw [List.getElem?_append_right (Nat.le_add_right M n), Nat.add_sub_cancel_left]; exact hdn
  have hz_univ : quantOf (kbkflqPrefix n) (3 * n + 2) = some .univ := by
    rw [quantOf_kbkflqPrefix_eq (by omega)]
    simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
  let uStep : QBFResStep := .univRed (3 * n + 2) (M + n) [vLit]
  have huV : uStep.isValid true (kbkflqPCNF n)
      (guards.map QBFResStep.clause ++ ds.map QBFResStep.clause) = true := by
    refine kbkflq_qu_univ_valid hdn_all (by omega) hz_univ ?_ ?_ ?_ (isNonTaut_of_nodup_vars (by simp))
    · intro l hl hex
      rcases List.mem_cons.mp hl with rfl | hl1
      · rw [levelOf_kbkflqPrefix (by dsimp only [vLit]; omega), levelOf_kbkflqPrefix (by omega)]
        dsimp only [vLit]; omega
      · obtain rfl := List.mem_singleton.mp hl1
        rw [hz_univ] at hex; cases hex
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl1
      · exact Or.inr List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hl1
        exact Or.inl rfl
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact ⟨List.mem_cons_self, by dsimp only [vLit]; omega⟩
  refine ⟨ds ++ [uStep], ?_, by simp [hdsLen], ?_⟩
  · rw [qbfStepsValid_append_local, Bool.and_eq_true]
    exact ⟨hdsV, by simp [qbfStepsValid, huV]⟩
  · have hlen : (ds.map QBFResStep.clause).length = n + 1 := by simp [hdsLen]
    rw [List.map_append, List.map_singleton,
      List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl

private theorem kbkflq_qu_cascade_half {n k : Nat} (hk : k < n) (isE : Bool)
    {prev : List QClause} {iD iE : Nat}
    (hD : prev[iD]? = some [⟨3 * (k + 1), false⟩])
    (hE : prev[iE]? = some [⟨3 * (k + 1) + 1, false⟩]) :
    let rawAB : QClause := if isE then
        [⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩, ⟨3 * (k + 1), true⟩, ⟨3 * (k + 1) + 1, true⟩]
      else
        [⟨3 * k, false⟩, ⟨3 * k + 2, true⟩, ⟨3 * (k + 1), true⟩, ⟨3 * (k + 1) + 1, true⟩]
    let vLit : QLit := ⟨3 * k + (if isE then 1 else 0), false⟩
    let uLit : QLit := ⟨3 * k + 2, !isE⟩
    let c1 : QClause := [vLit, uLit, ⟨3 * (k + 1) + 1, true⟩]
    let c2 : QClause := [vLit, uLit]
    let c3 : QClause := [vLit]
    let M := prev.length
    let blk : List QBFResStep :=
      [ .axiomClause rawAB,
        .resolve (3 * (k + 1)) M iD c1,
        .resolve (3 * (k + 1) + 1) (M + 1) iE c2,
        .univRed (3 * k + 2) (M + 2) c3 ]
    qbfStepsValid true (kbkflqPCNF n) prev blk = true := by
  intro rawAB vLit uLit c1 c2 c3 M blk
  have h01 : (if isE then (1 : Nat) else 0) ≤ 1 := by cases isE <;> decide
  have hAB_in : rawAB ∈ (kbkflqPCNF n).matrix := by
    dsimp only [kbkflqPCNF, kbkflqMatrix]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
    cases isE <;> simp [rawAB]
  have hAB_nt : isNonTaut rawAB = true := by
    refine isNonTaut_of_nodup_vars ?_
    cases isE
    · simp [rawAB, List.nodup_cons, show 3 * k ≠ 3 * (k + 1) from by omega,
        show 3 * k ≠ 3 * (k + 1) + 1 from by omega, show 3 * k + 2 ≠ 3 * (k + 1) from by omega,
        show 3 * k + 2 ≠ 3 * (k + 1) + 1 from by omega]
    · simp [rawAB, List.nodup_cons, show 3 * k + 1 ≠ 3 * (k + 1) from by omega,
        show 3 * k + 2 ≠ 3 * (k + 1) from by omega, show 3 * k + 2 ≠ 3 * (k + 1) + 1 from by omega]
  have hc1_nt : isNonTaut c1 = true := isNonTaut_of_nodup_vars (by
    dsimp only [c1, vLit, uLit]
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or]
    exact ⟨⟨by omega, by omega⟩, by omega, False.elim, List.nodup_nil⟩)
  have hc2_nt : isNonTaut c2 = true := isNonTaut_of_nodup_vars (by
    dsimp only [c2, vLit, uLit]
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by omega, False.elim, List.nodup_nil⟩)
  have hc3_nt : isNonTaut c3 = true := isNonTaut_of_nodup_vars (by simp [c3])
  have hD_lt : iD < M := (List.getElem?_eq_some_iff.mp hD).1
  have hE_lt : iE < M := (List.getElem?_eq_some_iff.mp hE).1
  have hoff : ∀ (tl : List QClause) (j : Nat), getElem? (prev ++ tl) (M + j) = tl[j]? := fun tl j => by
    have h := List.getElem?_append_right (l₁ := prev) (l₂ := tl) (Nat.le_add_right M j)
    simpa [M, Nat.add_sub_cancel_left] using h
  have hAB_eq : rawAB = [vLit, uLit, ⟨3 * (k + 1), true⟩, ⟨3 * (k + 1) + 1, true⟩] := by
    cases isE <;> rfl
  have hu_univ : quantOf (kbkflqPrefix n) (3 * k + 2) = some .univ := by
    rw [quantOf_kbkflqPrefix_eq (by omega)]
    have h1 : decide (3 * k + 2 < 3 * n) = true := decide_eq_true (by omega)
    have h2 : ((3 * k + 2) % 3 == 2) = true := beq_iff_eq.mpr (by omega)
    simp only [h1, h2, Bool.and_self, Bool.true_or, ↓reduceIte]
  dsimp only [blk, qbfStepsValid, QBFResStep.clause, QBFResStep.isValid]
  simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true hAB_in, hAB_nt⟩, ?_, ?_, ?_, trivial⟩
  · exact kbkflq_qu_resolve_valid (hoff [rawAB] 0) (by rw [List.getElem?_append_left hD_lt, hD])
      (by omega) (by rw [hAB_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
      (fun l hl => by rw [hAB_eq] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl | rfl | rfl <;> simp [c1])
      (fun l hl => by simp at hl; exact Or.inl hl)
      (fun l hl => by
        refine Or.inl ⟨?_, ?_⟩
        · rw [hAB_eq]; simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
          rcases hl with rfl | rfl | rfl <;> tauto
        · simp [c1] at hl; rcases hl with rfl | rfl | rfl <;> intro h <;>
            (have := congrArg QLit.var h; dsimp only [vLit, uLit] at this; omega))
      hc1_nt
  · exact kbkflq_qu_resolve_valid (hoff [rawAB, c1] 1) (by rw [List.getElem?_append_left hE_lt, hE])
      (by omega) (by simp [c1]) List.mem_cons_self
      (fun l hl => by simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl | rfl <;> simp [c2])
      (fun l hl => by simp at hl; exact Or.inl hl)
      (fun l hl => by
        refine Or.inl ⟨?_, ?_⟩
        · simp only [c1, c2, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
          rcases hl with rfl | rfl <;> tauto
        · simp [c2] at hl; rcases hl with rfl | rfl <;> intro h <;>
            (have := congrArg QLit.var h; dsimp only [vLit, uLit] at this; omega))
      hc2_nt
  · refine kbkflq_qu_univ_valid (hoff [rawAB, c1, c2] 2) (by omega) hu_univ ?_ ?_ ?_ hc3_nt
    · intro l hl hex
      simp only [c2, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [levelOf_kbkflqPrefix (by dsimp only [vLit]; omega), levelOf_kbkflqPrefix (by omega)]
        dsimp only [vLit]; omega
      · exfalso; change quantOf (kbkflqPrefix n) (3 * k + 2) = some .exist at hex
        rw [hu_univ] at hex; cases hex
    · intro l hl
      simp only [c2, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact ⟨List.mem_cons_self, by dsimp only [vLit]; omega⟩

private theorem kbkflq_qu_cascade (n : Nat) (init : List QClause) (iDn iEn : Nat)
    (hDn : init[iDn]? = some [⟨3 * n, false⟩]) (hEn : init[iEn]? = some [⟨3 * n + 1, false⟩]) :
    ∀ d ≤ n, ∃ (steps : List QBFResStep) (iD iE : Nat),
      qbfStepsValid true (kbkflqPCNF n) init steps = true ∧
      steps.length = 8 * d ∧
      getElem? (init ++ steps.map QBFResStep.clause) iD = some [⟨3 * (n - d), false⟩] ∧
      getElem? (init ++ steps.map QBFResStep.clause) iE = some [⟨3 * (n - d) + 1, false⟩] := by
  intro d
  induction d with
  | zero =>
      intro _; exact ⟨[], iDn, iEn, rfl, rfl, by simpa using hDn, by simpa using hEn⟩
  | succ d ih =>
      intro hd_le
      obtain ⟨prevS, iD, iE, hprevV, hprevLen, hD, hE⟩ := ih (by omega)
      let k := n - (d + 1)
      have hk_lt : k < n := by omega
      have hnd : n - d = k + 1 := by omega
      rw [hnd] at hD hE
      let pre := init ++ prevS.map QBFResStep.clause
      let M := pre.length
      let rawAB_F : QClause :=
        [⟨3 * k, false⟩, ⟨3 * k + 2, true⟩, ⟨3 * (k + 1), true⟩, ⟨3 * (k + 1) + 1, true⟩]
      let c1_F : QClause := [⟨3 * k, false⟩, ⟨3 * k + 2, true⟩, ⟨3 * (k + 1) + 1, true⟩]
      let c2_F : QClause := [⟨3 * k, false⟩, ⟨3 * k + 2, true⟩]
      let c3_F : QClause := [⟨3 * k, false⟩]
      let blkF : List QBFResStep :=
        [ .axiomClause rawAB_F, .resolve (3 * (k + 1)) M iD c1_F,
          .resolve (3 * (k + 1) + 1) (M + 1) iE c2_F, .univRed (3 * k + 2) (M + 2) c3_F ]
      let rawAB_T : QClause :=
        [⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩, ⟨3 * (k + 1), true⟩, ⟨3 * (k + 1) + 1, true⟩]
      let c1_T : QClause := [⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩, ⟨3 * (k + 1) + 1, true⟩]
      let c2_T : QClause := [⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩]
      let c3_T : QClause := [⟨3 * k + 1, false⟩]
      let blkT : List QBFResStep :=
        [ .axiomClause rawAB_T, .resolve (3 * (k + 1)) (M + 4) iD c1_T,
          .resolve (3 * (k + 1) + 1) (M + 5) iE c2_T, .univRed (3 * k + 2) (M + 6) c3_T ]
      have hD_lt : iD < M := (List.getElem?_eq_some_iff.mp hD).1
      have hE_lt : iE < M := (List.getElem?_eq_some_iff.mp hE).1
      have hFV : qbfStepsValid true (kbkflqPCNF n) pre blkF = true :=
        kbkflq_qu_cascade_half hk_lt false hD hE
      have hTV : qbfStepsValid true (kbkflqPCNF n) (pre ++ blkF.map QBFResStep.clause) blkT = true := by
        have hD' : getElem? (pre ++ blkF.map QBFResStep.clause) iD = some [⟨3 * (k + 1), false⟩] := by
          rw [List.getElem?_append_left hD_lt]; exact hD
        have hE' : getElem? (pre ++ blkF.map QBFResStep.clause) iE = some [⟨3 * (k + 1) + 1, false⟩] := by
          rw [List.getElem?_append_left hE_lt]; exact hE
        have hM4 : (pre ++ blkF.map QBFResStep.clause).length = M + 4 := by simp [M, blkF]
        simpa [blkT, rawAB_T, c1_T, c2_T, c3_T, hM4, Nat.add_assoc] using
          kbkflq_qu_cascade_half hk_lt true hD' hE'
      refine ⟨prevS ++ (blkF ++ blkT), M + 3, M + 7, ?_, by simp [hprevLen, blkF, blkT]; omega, ?_, ?_⟩
      · rw [qbfStepsValid_append_local, Bool.and_eq_true]
        refine ⟨hprevV, ?_⟩
        rw [qbfStepsValid_append_local, Bool.and_eq_true]
        exact ⟨hFV, by simpa [pre, List.append_assoc] using hTV⟩
      · have hcat : init ++ (prevS ++ (blkF ++ blkT)).map QBFResStep.clause =
            pre ++ (blkF.map QBFResStep.clause ++ blkT.map QBFResStep.clause) := by
          simp [pre, List.map_append, List.append_assoc]
        rw [hcat, List.getElem?_append_right (Nat.le_add_right M 3), Nat.add_sub_cancel_left]
        rfl
      · have hcat : init ++ (prevS ++ (blkF ++ blkT)).map QBFResStep.clause =
            pre ++ (blkF.map QBFResStep.clause ++ blkT.map QBFResStep.clause) := by
          simp [pre, List.map_append, List.append_assoc]
        rw [hcat, List.getElem?_append_right (Nat.le_add_right M 7), Nat.add_sub_cancel_left]
        rfl

/-- **Explicit `O(n)` `QU-Res` Refutation of `KBKF-lq_n`:**
For every `n : Nat`, `kbkflqPCNF n` admits a constructive `QUResProof` of size `≤ 17 * n + 7`
(resolving out the splitting universal `z` and `u_k` over `F_k^{±±}`, then collapsing the chain). -/
theorem qures_kbkflq_poly_refutation (n : Nat) :
    ∃ π : QUResProof (kbkflqPCNF n), π.size ≤ 17 * n + 7 := by
  obtain ⟨guards, hguardsV, hguardsLen, hguards⟩ := kbkflq_qu_guards n n (Nat.le_refl n)
  obtain ⟨tailD, htailDV, htailDLen, hDn⟩ := kbkflq_qu_tail_cancel n false guards hguards
  have hguards_afterD : ∀ k < n, ∃ idx : Nat,
      getElem? ((guards ++ tailD).map QBFResStep.clause) idx =
        some ([{ var := 3 * n + 3 + k, sign := false }] : QClause) := fun k hk => by
    obtain ⟨idx, hidx⟩ := hguards k hk
    have hlt := (List.getElem?_eq_some_iff.mp hidx).1
    exact ⟨idx, by rw [List.map_append, List.getElem?_append_left hlt, hidx]⟩
  obtain ⟨tailE, htailEV, htailELen, hEn⟩ := kbkflq_qu_tail_cancel n true (guards ++ tailD) hguards_afterD
  let init := (guards ++ tailD ++ tailE).map QBFResStep.clause
  let iDn := (guards.map QBFResStep.clause).length + (n + 1)
  let iEn := ((guards ++ tailD).map QBFResStep.clause).length + (n + 1)
  have hDn_init : init[iDn]? = some [⟨3 * n, false⟩] := by
    dsimp only [init, iDn]
    rw [List.map_append, List.map_append]
    have hlt : (guards.map QBFResStep.clause).length + (n + 1) <
        (guards.map QBFResStep.clause ++ tailD.map QBFResStep.clause).length := by
      simp [htailDLen]
    rw [List.getElem?_append_left hlt,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hDn
  have hEn_init : init[iEn]? = some [⟨3 * n + 1, false⟩] := by
    dsimp only [init, iEn]
    rw [List.map_append]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hEn
  obtain ⟨casc, iD0, iE0, hcasV, hcasLen, hD0, hE0⟩ :=
    kbkflq_qu_cascade n init iDn iEn hDn_init hEn_init n (Nat.le_refl n)
  rw [Nat.sub_self] at hD0 hE0
  let pre := init ++ casc.map QBFResStep.clause
  let M := pre.length
  let rawR : QClause := [⟨0, true⟩, ⟨1, true⟩]
  have hR_in : rawR ∈ (kbkflqPCNF n).matrix := by
    dsimp only [kbkflqPCNF, kbkflqMatrix]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.mpr rfl)))
  have hR_nt : isNonTaut rawR = true := isNonTaut_of_nodup_vars (by simp [rawR, List.nodup_cons])
  let endBlk : List QBFResStep :=
    [ .axiomClause rawR,
      .resolve 0 M iD0 [⟨1, true⟩],
      .resolve 1 (M + 1) iE0 [] ]
  have hD0_lt : iD0 < M := (List.getElem?_eq_some_iff.mp hD0).1
  have hE0_lt : iE0 < M := (List.getElem?_eq_some_iff.mp hE0).1
  have hendV : qbfStepsValid true (kbkflqPCNF n) pre endBlk = true := by
    dsimp only [endBlk, qbfStepsValid, QBFResStep.clause, QBFResStep.isValid]
    simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true hR_in, hR_nt⟩, ?_, ?_, trivial⟩
    · exact kbkflq_qu_resolve_valid
        (by rw [List.getElem?_append_right (Nat.le_refl M), Nat.sub_self]; rfl)
        (by rw [List.getElem?_append_left hD0_lt]; exact hD0)
        (by omega) List.mem_cons_self List.mem_cons_self
        (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                        rcases hl with rfl | rfl <;> simp)
        (fun l hl => by simp only [List.mem_singleton] at hl; rw [hl]; exact Or.inl rfl)
        (fun l hl => by obtain rfl := List.mem_singleton.mp hl
                        exact Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩)
        (isNonTaut_of_nodup_vars (by simp))
    · exact kbkflq_qu_resolve_valid
        (by rw [List.getElem?_append_right (Nat.le_add_right M 1), Nat.add_sub_cancel_left]; rfl)
        (by rw [List.getElem?_append_left hE0_lt]; exact hE0)
        (by omega) List.mem_cons_self List.mem_cons_self
        (fun l hl => by simp only [List.mem_singleton] at hl; rw [hl]; exact Or.inl rfl)
        (fun l hl => by simp only [List.mem_singleton] at hl; rw [hl]; exact Or.inl rfl)
        (fun _ hl => by cases hl)
        rfl
  let fullS := guards ++ tailD ++ tailE ++ casc ++ endBlk
  have hfullV : qbfStepsValid true (kbkflqPCNF n) [] fullS = true := by
    dsimp only [fullS]
    rw [qbfStepsValid_append_local, Bool.and_eq_true, qbfStepsValid_append_local, Bool.and_eq_true,
      qbfStepsValid_append_local, Bool.and_eq_true, qbfStepsValid_append_local, Bool.and_eq_true]
    refine ⟨⟨⟨⟨hguardsV, htailDV⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa [List.map_append] using htailEV
    · simpa [init, List.map_append] using hcasV
    · simpa [pre, init, List.map_append, List.append_assoc] using hendV
  have hfull_ne : fullS ≠ [] := by
    intro h; have := congrArg List.length h; simp [fullS, endBlk] at this
  have hfull_last : (fullS.getLast hfull_ne).clause = [] := by
    have hsp : fullS = (guards ++ tailD ++ tailE ++ casc ++
        [.axiomClause rawR, .resolve 0 M iD0 [⟨1, true⟩]]) ++ [.resolve 1 (M + 1) iE0 []] := by
      simp [fullS, endBlk, List.append_assoc]
    simp_rw [hsp, List.getLast_append_singleton]; rfl
  refine ⟨{ steps := fullS, valid := hfullV, nonempty := hfull_ne, last_nil := hfull_last }, ?_⟩
  change fullS.length ≤ 17 * n + 7
  simp only [fullS, List.length_append, hguardsLen, htailDLen, htailELen, hcasLen,
    endBlk, List.length_cons, List.length_nil]
  omega

/-- Every `kbkflqPCNF n` formula evaluates to `false` (by unconditional soundness of `QU-Res`). -/
theorem kbkflq_false (n : Nat) : evalPCNF (kbkflqPCNF n) = false :=
  let ⟨π, _⟩ := qures_kbkflq_poly_refutation n
  qures_sound π

end PNP.QBFKBKFAndIRCalcBounds
