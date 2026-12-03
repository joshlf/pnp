/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BFS09AdviceHierarchyCore

/-!
# Buhrman–Fortnow–Santhanam (ICALP 2009): Unconditional `NEXP` and `MAEXP` Advice Lower Bounds

This module formalizes the core exponential-time advice lower bounds of Harry Buhrman,
Lance Fortnow, and Rahul Santhanam (*Unconditional Lower Bounds against Advice*, ICALP 2009,
LNCS 5555, pp. 195–209, `doi:10.1007/978-3-642-02927-1_18`) over the concrete clocked machine
model `BFS09Prog` from `PNP.BFS09AdviceHierarchyCore`:

1. **Generic Syntactic Exponential Separation (`bfs09_cexp_not_in_cp_poly_advice`):**
   BFS09 Theorem 4 for any syntactic complexity measure `SyntacticMeasure`.
2. **Unconditional `NEXP ⊄ NP / n^c` (`bfs09_nexp_not_in_np_poly_advice`):**
   Proved completely unconditionally via `NP ⊆ NE`, universal `NE` completeness (`univNELang`),
   advice-to-input padding (`advExplicitLang_in_NE`), and deterministic advice diagonalization.
3. **Unconditional `NEXP ⊄ P^{NP[n^c]} / n^c`
   (`bfs09_nexp_not_in_pnp_bounded_queries_poly_advice`):**
   Proved completely unconditionally via a concrete round-by-round census simulation
   (`inPNPAdvice_subset_inNEAdvice`: `P^{NP[n^c]} / n^c ⊆ NE / O(n^{c+1})`) together with
   bounded-query oracle elimination (`inPNPTimeAdvice_subset_inDTIMEAdvice_exp`).
4. **`MAEXP` Advice Lower Bounds (`bfs09_maexp_not_in_np_poly_advice`,
   `bfs09_maexp_not_in_pnp_poly_advice`, `bfs09_maexp_not_in_ma_poly_advice`):**
   Unconditional separations `MAEXP ⊄ NP / n^c` and `MAEXP ⊄ P^{NP[n^c]} / n^c`, plus the full
   BFS09 `MAEXP ⊄ MA / n^c` win-win under an explicit collapse bridge `ExpToMACollapse`
   (capturing the Babai–Fortnow–Lund / Buhrman–Fortnow–Thierauf `EXP ⊆ MA / n^c` collapse).
-/

namespace PNP.BFS09NExpAndMAExpAdviceLBCore

open PNP.BFS09AdviceHierarchyCore

/-! ## Section 1: Query-Budget Capping, `P^{NP}` Simulation, and Constant-Factor Diagonalization -/

/-- Capping `qBudget` to `fuel` leaves `evalCore` unchanged whenever `fuel ≤ qBudget`. -/
theorem evalCore_qBudget_cap (getAns : Nat → Word → Bool) (p : BFS09Prog)
    (x w r adv prev : Word) (qIdx fuel qBudget : Nat) (hge : fuel ≤ qBudget) :
    evalCore getAns p x w r adv prev qIdx fuel qBudget =
    evalCore getAns p x w r adv prev qIdx fuel fuel := by
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalCore; simp
  · cases p with
    | constB _ => unfold evalCore; simp [hfuel]
    | notP p₁ =>
      have h1 : evalCore getAns (.notP p₁) x w r adv prev qIdx fuel qBudget =
          let res := evalCore getAns p₁ x w r adv prev qIdx (fuel - 1) qBudget
          (res.1.map (!·), res.2) := by conv => lhs; unfold evalCore; simp [hfuel]
      have h2 : evalCore getAns (.notP p₁) x w r adv prev qIdx fuel fuel =
          let res := evalCore getAns p₁ x w r adv prev qIdx (fuel - 1) fuel
          (res.1.map (!·), res.2) := by conv => lhs; unfold evalCore; simp [hfuel]
      rw [h1, h2, evalCore_qBudget_cap getAns p₁ x w r adv prev qIdx (fuel - 1) qBudget (by omega),
        evalCore_qBudget_cap getAns p₁ x w r adv prev qIdx (fuel - 1) fuel (by omega)]
    | maskTapes kw kr p₁ =>
      have h1 : evalCore getAns (.maskTapes kw kr p₁) x w r adv prev qIdx fuel qBudget =
          evalCore getAns p₁ x (if kw then w else []) (if kr then r else []) adv prev
            qIdx (fuel - 1) qBudget := by conv => lhs; unfold evalCore; simp [hfuel]
      have h2 : evalCore getAns (.maskTapes kw kr p₁) x w r adv prev qIdx fuel fuel =
          evalCore getAns p₁ x (if kw then w else []) (if kr then r else []) adv prev
            qIdx (fuel - 1) fuel := by conv => lhs; unfold evalCore; simp [hfuel]
      rw [h1, h2, evalCore_qBudget_cap getAns p₁ _ _ _ _ _ _ (fuel - 1) qBudget (by omega),
        evalCore_qBudget_cap getAns p₁ _ _ _ _ _ _ (fuel - 1) fuel (by omega)]
    | capClock tSpec p₁ =>
      let L := evalTimeSpec tSpec x.length
      by_cases hclk : L + 1 ≤ fuel
      · by_cases hw : w.length ≤ L
        · have h1 : evalCore getAns (.capClock tSpec p₁) x w r adv prev qIdx fuel qBudget =
              evalCore getAns p₁ x w r adv prev qIdx L qBudget := by
            conv => lhs; unfold evalCore; simp [hfuel, L, hclk, hw]
          have h2 : evalCore getAns (.capClock tSpec p₁) x w r adv prev qIdx fuel fuel =
              evalCore getAns p₁ x w r adv prev qIdx L fuel := by
            conv => lhs; unfold evalCore; simp [hfuel, L, hclk, hw]
          rw [h1, h2, evalCore_qBudget_cap getAns p₁ _ _ _ _ _ _ L qBudget (by omega),
            evalCore_qBudget_cap getAns p₁ _ _ _ _ _ _ L fuel (by omega)]
        · unfold evalCore; simp [hfuel, L, hclk, hw]
      · unfold evalCore; simp [hfuel, L, hclk]
    | patchFinite N₀ tbl p₁ =>
      by_cases hlt : x.length < N₀
      · unfold evalCore; simp [hfuel, hlt]
      · have h1 : evalCore getAns (.patchFinite N₀ tbl p₁) x w r adv prev qIdx fuel qBudget =
            evalCore getAns p₁ x w r adv prev qIdx (fuel - 1) qBudget := by
          conv => lhs; unfold evalCore; simp [hfuel, hlt]
        have h2 : evalCore getAns (.patchFinite N₀ tbl p₁) x w r adv prev qIdx fuel fuel =
            evalCore getAns p₁ x w r adv prev qIdx (fuel - 1) fuel := by
          conv => lhs; unfold evalCore; simp [hfuel, hlt]
        rw [h1, h2, evalCore_qBudget_cap getAns p₁ _ _ _ _ _ _ (fuel - 1) qBudget (by omega),
          evalCore_qBudget_cap getAns p₁ _ _ _ _ _ _ (fuel - 1) fuel (by omega)]
    | queryIf qe yesP noP =>
      let q := evalWordExpr qe x w r adv prev
      by_cases hlen : q.length + 1 ≤ fuel
      · have hq1 : q.length + 1 ≤ fuel ∧ 1 ≤ qBudget := ⟨hlen, by omega⟩
        have hq2 : q.length + 1 ≤ fuel ∧ 1 ≤ fuel := ⟨hlen, by omega⟩
        have h1 : evalCore getAns (.queryIf qe yesP noP) x w r adv prev qIdx fuel qBudget =
            let b := getAns qIdx q
            let sub := evalCore getAns (if b then yesP else noP) x w r adv (prev ++ [b])
              (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1)
            (sub.1, q :: sub.2) := by conv => lhs; unfold evalCore; simp [hfuel, q, hq1]
        have h2 : evalCore getAns (.queryIf qe yesP noP) x w r adv prev qIdx fuel fuel =
            let b := getAns qIdx q
            let sub := evalCore getAns (if b then yesP else noP) x w r adv (prev ++ [b])
              (qIdx + 1) (fuel - (q.length + 1)) (fuel - 1)
            (sub.1, q :: sub.2) := by conv => lhs; unfold evalCore; simp [hfuel, q, hq2]
        rw [h1, h2]; dsimp only
        have heq1 := evalCore_qBudget_cap getAns (if getAns qIdx q then yesP else noP) x w r adv
          (prev ++ [getAns qIdx q]) (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1) (by omega)
        have heq2 := evalCore_qBudget_cap getAns (if getAns qIdx q then yesP else noP) x w r adv
          (prev ++ [getAns qIdx q]) (qIdx + 1) (fuel - (q.length + 1)) (fuel - 1) (by omega)
        rw [heq1, heq2]
      · unfold evalCore; simp [hfuel, q, hlen]
    | oracleTagCheck k =>
      by_cases hlen : (w.length == (x.length + 2) ^ (k + 2) + 2) = true
      · by_cases hq : ([true, false] ++ x ++ w).length + 1 ≤ fuel
        · have h1 : ([true, false] ++ x ++ w).length + 1 ≤ fuel ∧ 1 ≤ qBudget := ⟨hq, by omega⟩
          have h2 : ([true, false] ++ x ++ w).length + 1 ≤ fuel ∧ 1 ≤ fuel := ⟨hq, by omega⟩
          unfold evalCore; simp only [hfuel, ↓reduceDIte]
          simp only [ite_eq_left_iff.mpr (fun h => absurd hlen h),
            dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
        · have h1 : ¬(([true, false] ++ x ++ w).length + 1 ≤ fuel ∧ 1 ≤ qBudget) :=
            fun hc => hq hc.1
          have h2 : ¬(([true, false] ++ x ++ w).length + 1 ≤ fuel ∧ 1 ≤ fuel) :=
            fun hc => hq hc.1
          unfold evalCore; simp only [hfuel, ↓reduceDIte]
          simp only [ite_eq_left_iff.mpr (fun h => absurd hlen h),
            dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
      · unfold evalCore; simp only [hfuel, ↓reduceDIte]
        simp only [ite_eq_right_iff.mpr (fun h => absurd h hlen)]
    | univSim dt tSpec =>
      cases hup : unpairNatWord x with
      | none => unfold evalCore; simp [hfuel, hup]
      | some eu =>
        let clk := evalTimeSpec tSpec eu.2.length
        by_cases hclk : clk + x.length + 1 ≤ fuel
        · cases dt
          · by_cases hw : w.length ≤ clk
            · have h1 : evalCore getAns (.univSim false tSpec) x w r adv prev qIdx fuel qBudget =
                  evalCore getAns (decodeProg eu.1) eu.2 w r adv prev qIdx clk qBudget := by
                conv => lhs; unfold evalCore; simp [hfuel, hup, clk, hclk, hw]
              have h2 : evalCore getAns (.univSim false tSpec) x w r adv prev qIdx fuel fuel =
                  evalCore getAns (decodeProg eu.1) eu.2 w r adv prev qIdx clk fuel := by
                conv => lhs; unfold evalCore; simp [hfuel, hup, clk, hclk, hw]
              rw [h1, h2, evalCore_qBudget_cap getAns _ _ _ _ _ _ _ clk qBudget (by omega),
                evalCore_qBudget_cap getAns _ _ _ _ _ _ _ clk fuel (by omega)]
            · unfold evalCore; simp [hfuel, hup, clk, hclk, hw]
          · unfold evalCore; simp [hfuel, hup, clk, hclk]
        · unfold evalCore; simp [hfuel, hup, clk, hclk]
    | prependNat e p₁ =>
      by_cases hlen : (pairNatWord e x).length + 1 ≤ fuel
      · have h1 : evalCore getAns (.prependNat e p₁) x w r adv prev qIdx fuel qBudget =
            evalCore getAns p₁ (pairNatWord e x) w r adv prev qIdx
              (fuel - ((pairNatWord e x).length + 1)) qBudget := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        have h2 : evalCore getAns (.prependNat e p₁) x w r adv prev qIdx fuel fuel =
            evalCore getAns p₁ (pairNatWord e x) w r adv prev qIdx
              (fuel - ((pairNatWord e x).length + 1)) fuel := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        rw [h1, h2,
          evalCore_qBudget_cap getAns _ _ _ _ _ _ _ (fuel - ((pairNatWord e x).length + 1)) qBudget
            (by omega),
          evalCore_qBudget_cap getAns _ _ _ _ _ _ _ (fuel - ((pairNatWord e x).length + 1)) fuel
            (by omega)]
      · unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
    | packAdv p₁ =>
      cases hup : unpairWord adv with
      | none => unfold evalCore; simp [hfuel, hup]
      | some oa =>
        by_cases hlen : (pairWord x oa.1).length + 1 ≤ fuel
        · have h1 : evalCore getAns (.packAdv p₁) x w r adv prev qIdx fuel qBudget =
              evalCore getAns p₁ (pairWord x oa.1) w r oa.2 prev qIdx
                (fuel - ((pairWord x oa.1).length + 1)) qBudget := by
            conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hup, hlen]
          have h2 : evalCore getAns (.packAdv p₁) x w r adv prev qIdx fuel fuel =
              evalCore getAns p₁ (pairWord x oa.1) w r oa.2 prev qIdx
                (fuel - ((pairWord x oa.1).length + 1)) fuel := by
            conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hup, hlen]
          rw [h1, h2,
            evalCore_qBudget_cap getAns _ _ _ _ _ _ _ (fuel - ((pairWord x oa.1).length + 1)) qBudget
              (by omega),
            evalCore_qBudget_cap getAns _ _ _ _ _ _ _ (fuel - ((pairWord x oa.1).length + 1)) fuel
              (by omega)]
        · unfold evalCore; simp only [hfuel, ↓reduceDIte, hup, hlen]
    | unpackAdv pass p₁ =>
      cases hup : unpairWord x with
      | none => unfold evalCore; simp [hfuel, hup]
      | some uy =>
        by_cases hlen : x.length + 1 ≤ fuel
        · have h1 : evalCore getAns (.unpackAdv pass p₁) x w r adv prev qIdx fuel qBudget =
              evalCore getAns p₁ uy.1 w r (if pass then uy.2 else adv) prev qIdx
                (fuel - (x.length + 1)) qBudget := by
            conv => lhs; unfold evalCore; simp [hfuel, hup, hlen]
          have h2 : evalCore getAns (.unpackAdv pass p₁) x w r adv prev qIdx fuel fuel =
              evalCore getAns p₁ uy.1 w r (if pass then uy.2 else adv) prev qIdx
                (fuel - (x.length + 1)) fuel := by
            conv => lhs; unfold evalCore; simp [hfuel, hup, hlen]
          rw [h1, h2,
            evalCore_qBudget_cap getAns _ _ _ _ _ _ _ (fuel - (x.length + 1)) qBudget (by omega),
            evalCore_qBudget_cap getAns _ _ _ _ _ _ _ (fuel - (x.length + 1)) fuel (by omega)]
        · unfold evalCore; simp [hfuel, hup, hlen]
    | padWith tSpec p₁ =>
      by_cases hlen : (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1 ≤
          fuel
      · have h1 : evalCore getAns (.padWith tSpec p₁) x w r adv prev qIdx fuel qBudget =
            evalCore getAns p₁ (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true))
              w r adv prev qIdx
              (fuel - ((pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1))
              qBudget := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        have h2 : evalCore getAns (.padWith tSpec p₁) x w r adv prev qIdx fuel fuel =
            evalCore getAns p₁ (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true))
              w r adv prev qIdx
              (fuel - ((pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1))
              fuel := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        rw [h1, h2,
          evalCore_qBudget_cap getAns _ _ _ _ _ _ _
            (fuel - ((pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1))
            qBudget (by omega),
          evalCore_qBudget_cap getAns _ _ _ _ _ _ _
            (fuel - ((pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1))
            fuel (by omega)]
      · unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
    | detSim _ _ _ => unfold evalCore; simp [hfuel]
    | dtimeAdviceDiag _ _ => unfold evalCore; simp [hfuel]
    | zakDiag _ _ => unfold evalCore; simp [hfuel]
    | censusPNP _ _ _ _ => unfold evalCore; simp [hfuel]
termination_by fuel

/-- `InDTIMEOracleAdvice npSatOracle (evalTimeSpec tSpec) q a ⊆ InDTIMEAdvice (2^{3*t + 4}) a`:
constructive deterministic elimination of bounded-time `npSatOracle` queries via
`detSim .npOracle`. -/
theorem inPNPTimeAdvice_subset_inDTIMEAdvice_exp (tSpec : TimeSpec) {q a : Nat → Nat}
    {L : Word → Bool} (h : InDTIMEOracleAdvice npSatOracle (evalTimeSpec tSpec) q a L) :
    InDTIMEAdvice (fun n => 2 ^ (3 * evalTimeSpec tSpec n + 4)) a L := by
  rcases h with ⟨p, adv, hadv, hL⟩
  refine ⟨.detSim .npOracle p tSpec, adv, hadv, fun x => ?_⟩
  have hne : 2 ^ (3 * evalTimeSpec tSpec x.length + 4) ≠ 0 := by
    have : 0 < 2 ^ (3 * evalTimeSpec tSpec x.length + 4) := Nat.pow_pos (by omega); omega
  have hcost := bruteMA_cost_le_two_pow (evalTimeSpec tSpec x.length)
  dsimp only; unfold evalProg evalTrace; conv => lhs; unfold evalCore
  simp only [hne, ↓reduceDIte, hcost]
  let m := evalTimeSpec tSpec x.length
  let satAns : Nat → Word → Bool := fun _ q0 =>
    match unpairNatWord q0 with
    | none => false
    | some (e, rest) =>
      match unpairNatWord rest with
      | none => false
      | some (clk, u) =>
        if clk ≤ m then
          (wordsUpTo clk).any fun w' =>
            (evalCore (fun _ _ => false) (decodeProg e) u w' [] [] [] 0 clk 0).1 == some true
        else false
  have hsat_agree : ∀ q0 : Word, q0.length < m → satAns 0 q0 = npSatOracle q0 := by
    intro q0 hqlen
    unfold npSatOracle; dsimp only [satAns]
    cases h1 : unpairNatWord q0 with
    | none => rfl
    | some er =>
      dsimp only
      cases h2 : unpairNatWord er.2 with
      | none => rfl
      | some cu =>
        dsimp only
        have hlen1 := unpairNatWord_length h1
        have hlen2 := unpairNatWord_length h2
        have hclk_le : cu.1 ≤ m := by omega
        simp [hclk_le, evalProg, evalTrace, emptyOracle]
  have hrun_eq : evalCore (fun _ q0 => npSatOracle q0) p x [] [] (adv x.length) [] 0 m m =
      evalCore satAns p x [] [] (adv x.length) [] 0 m m := by
    refine evalCore_congr (fun _ q0 => npSatOracle q0) satAns p x [] [] (adv x.length) [] 0 m m ?_
    intro j hj
    have hqlt := (evalCore_queries_bound (fun _ q0 => npSatOracle q0) p x [] [] (adv x.length)
      [] 0 m m).2.2 _ (List.getElem_mem hj)
    exact (hsat_agree _ hqlt).symm
  have hmono : evalProg npSatOracle p x [] [] (adv x.length) m m = some (L x) := by
    by_cases hqm : q x.length ≤ m
    · exact evalProg_mono (Nat.le_refl m) hqm (hL x)
    · have hcap := evalCore_qBudget_cap (fun _ q0 => npSatOracle q0) p x [] [] (adv x.length)
        [] 0 m (q x.length) (by omega)
      have h1 := hL x
      unfold evalProg evalTrace at h1 ⊢
      rw [hcap] at h1
      exact h1
  change (evalCore satAns p x [] [] (adv x.length) [] 0 m m).1 = some (L x)
  rw [← hrun_eq]
  exact hmono

/-- Any language in `InNPAdvice (· ^ c)` lies in
`InDTIMEAdvice (fun n => 2 ^ (C * (n + 2) ^ D)) (fun n => (n + 2) ^ c)` with `1 ≤ D`. -/
theorem inNPAdvice_subset_inDTIMEAdvice_exp {c : Nat} {L : Word → Bool}
    (h : InNPAdvice (fun n => n ^ c) L) :
    ∃ C D : Nat, 1 ≤ D ∧
      InDTIMEAdvice (fun n => 2 ^ (C * (n + 2) ^ D)) (fun n => (n + 2) ^ c) L := by
  rcases h with ⟨c₀, d₀, hN⟩
  have hsim := inNTIMEAdvice_subset_inDTIMEAdvice_exp (.poly c₀ d₀) hN
  refine ⟨2 * c₀ + 3, max d₀ 1, Nat.le_max_right _ _,
    inDTIMEAdvice_mono (fun n => Nat.pow_le_pow_right (by omega) ?_)
      (fun n => Nat.pow_le_pow_left (by omega) c) hsim⟩
  dsimp only [evalTimeSpec]
  have h1 : (n + 1) ^ d₀ ≤ (n + 2) ^ d₀ := Nat.pow_le_pow_left (by omega) d₀
  have h2 : (n + 2) ^ d₀ ≤ (n + 2) ^ max d₀ 1 :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hpos : 1 ≤ (n + 2) ^ max d₀ 1 := Nat.pow_pos (by omega)
  have h3 : c₀ * (n + 1) ^ d₀ ≤ c₀ * (n + 2) ^ max d₀ 1 :=
    Nat.mul_le_mul_left c₀ (Nat.le_trans h1 h2)
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Any language in `InPNPAdvice q (· ^ c)` lies in
`InDTIMEAdvice (fun n => 2 ^ (C * (n + 2) ^ D)) (fun n => (n + 2) ^ c)` with `1 ≤ D`. -/
theorem inPNPAdvice_subset_inDTIMEAdvice_exp {q : Nat → Nat} {c : Nat} {L : Word → Bool}
    (h : InPNPAdvice q (fun n => n ^ c) L) :
    ∃ C D : Nat, 1 ≤ D ∧
      InDTIMEAdvice (fun n => 2 ^ (C * (n + 2) ^ D)) (fun n => (n + 2) ^ c) L := by
  rcases h with ⟨c₀, d₀, hP⟩
  have hsim := inPNPTimeAdvice_subset_inDTIMEAdvice_exp (.poly c₀ d₀) hP
  refine ⟨3 * c₀ + 4, max d₀ 1, Nat.le_max_right _ _,
    inDTIMEAdvice_mono (fun n => Nat.pow_le_pow_right (by omega) ?_)
      (fun n => Nat.pow_le_pow_left (by omega) c) hsim⟩
  dsimp only [evalTimeSpec]
  have h1 : (n + 1) ^ d₀ ≤ (n + 2) ^ d₀ := Nat.pow_le_pow_left (by omega) d₀
  have h2 : (n + 2) ^ d₀ ≤ (n + 2) ^ max d₀ 1 :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hpos : 1 ≤ (n + 2) ^ max d₀ 1 := Nat.pow_pos (by omega)
  have h3 : c₀ * (n + 1) ^ d₀ ≤ c₀ * (n + 2) ^ max d₀ 1 :=
    Nat.mul_le_mul_left c₀ (Nat.le_trans h1 h2)
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Constant-factor strengthening of deterministic advice diagonalization: for any `k ≥ 1` and any
constant factor `C`, `dtimeAdviceDiagLang (.expPow (k + 1)) (.shiftedPow (k + 1))` is outside
`InDTIMEAdvice (fun n => 2 ^ (C * (n + 2) ^ k)) (fun n => C * (n + 2) ^ k)`. -/
theorem dtimeAdviceDiagLang_not_in_dtimeAdvice_const (k C : Nat) :
    ¬ InDTIMEAdvice (fun n => 2 ^ (C * (n + 2) ^ k)) (fun n => C * (n + 2) ^ k)
        (dtimeAdviceDiagLang (.expPow (k + 1)) (.shiftedPow (k + 1))) := by
  rintro ⟨p, adv, hadv, heval⟩
  rcases exists_shiftedPow_lt_two_pow (k + 1) with ⟨N₀, hN₀⟩
  rcases exists_diagCode_eq_ge (encodeProg p) (max N₀ C) with ⟨n, hn, hcode⟩
  have hn0 : N₀ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnC : C ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hdom : (n + 2) ^ (k + 1) + 1 ≤ 2 ^ n := hN₀ n hn0
  have hscale : C * (n + 2) ^ k ≤ (n + 2) ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm ((n + 2) ^ k)]
    exact Nat.mul_le_mul_right _ (by omega)
  have htime : 2 ^ (C * (n + 2) ^ k) ≤ 2 ^ ((n + 2) ^ (k + 1)) :=
    Nat.pow_le_pow_right (by omega) hscale
  have hadv_le : (adv n).length ≤ (n + 2) ^ (k + 1) := Nat.le_trans (hadv n) hscale
  let tbl : Word → Nat → Bool := fun adv' i =>
    evalProg emptyOracle (decodeProg (diagCode n)) (wordOfIdx n i) [] [] adv'
      (2 ^ ((n + 2) ^ (k + 1))) 0 == some true
  rcases avoidingVec_spec tbl ((n + 2) ^ (k + 1)) (adv n) hadv_le with ⟨i, hi, hne⟩
  let x := wordOfIdx n i
  have hxlen : x.length = n := wordOfIdx_length n i
  have hidx : idxOfWord x = i := idxOfWord_wordOfIdx n i (by omega)
  have hLx : dtimeAdviceDiagLang (.expPow (k + 1)) (.shiftedPow (k + 1)) x =
      avoidingVec tbl ((n + 2) ^ (k + 1)) i := by
    unfold dtimeAdviceDiagLang
    simp only [hxlen, evalTimeSpec, hdom, ↓reduceIte, hidx, hi]
    rfl
  have hp_eq : tbl (adv n) i = dtimeAdviceDiagLang (.expPow (k + 1)) (.shiftedPow (k + 1)) x := by
    dsimp only [tbl]
    rw [hcode, decodeProg_encodeProg]
    have hxev := heval x
    rw [hxlen] at hxev
    have hmono := evalProg_mono htime (Nat.le_refl 0) hxev
    rw [hmono]
    cases dtimeAdviceDiagLang (.expPow (k + 1)) (.shiftedPow (k + 1)) x <;> rfl
  rw [hLx] at hp_eq
  exact hne hp_eq.symm

/-! ## Section 2: `NE` Linear-Time Padding, Advice-to-Input Collapse, and Theorem 4 -/

/-- Padded version of a nondeterministic program `p` with clock `2 ^ (c * (n + 2))` running in
unit-exponent time `2 ^ (N + 2)` on `pairWord x pad` whenever `pad` is long enough. -/
def padExp1Lang (p : BFS09Prog) (c : Nat) (z : Word) : Bool :=
  match unpairWord z with
  | none => false
  | some (x, _) =>
    let clk := 2 ^ (c * (x.length + 2))
    if clk + 1 ≤ 2 ^ (z.length + 2) - (z.length + 1) then
      (wordsUpTo clk).any fun w =>
        evalProg emptyOracle p x w [] [] clk 0 == some true
    else false

/-- `padExp1Lang p c` belongs to `InNTIME (fun N => 2 ^ (N + 2))` via `unpackAdv false`. -/
theorem padExp1Lang_in_ntime_exp1 (p : BFS09Prog) (c : Nat) :
    InNTIME (fun N => 2 ^ (N + 2)) (padExp1Lang p c) := by
  refine ⟨.unpackAdv false (.capClock (.expPoly c 1) p), fun z => ?_⟩
  dsimp only
  have hne : 2 ^ (z.length + 2) ≠ 0 := by
    have : 0 < 2 ^ (z.length + 2) := Nat.pow_pos (by omega); omega
  have hlen1 : z.length + 1 ≤ 2 ^ (z.length + 2) :=
    Nat.le_trans (by omega) (Nat.le_of_lt (lt_two_pow_self (z.length + 2)))
  have hne1 : 2 ^ (z.length + 2) - (z.length + 1) ≠ 0 := by
    have hlt := lt_two_pow_self (z.length + 2); omega
  unfold padExp1Lang
  cases hup : unpairWord z with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨w, _, hev⟩
    unfold evalProg evalTrace at hev; conv at hev => lhs; unfold evalCore
    simp [hup] at hev
  | some xy =>
    by_cases hclk : 2 ^ (c * (xy.1.length + 2)) + 1 ≤ 2 ^ (z.length + 2) - (z.length + 1)
    · simp only [hclk, ↓reduceIte]
      have hev : ∀ w, evalProg emptyOracle (.unpackAdv false (.capClock (.expPoly c 1) p))
            z w [] [] (2 ^ (z.length + 2)) 0 =
          if w.length ≤ 2 ^ (c * (xy.1.length + 2)) then
            evalProg emptyOracle p xy.1 w [] [] (2 ^ (c * (xy.1.length + 2))) 0
          else some false := by
        intro w
        unfold evalProg evalTrace; conv => lhs; unfold evalCore
        simp only [hne, ↓reduceDIte, hup, hlen1, Bool.false_eq_true, ↓reduceIte]
        conv => lhs; unfold evalCore
        simp only [hne1, ↓reduceDIte, evalTimeSpec, Nat.pow_one, hclk]
        by_cases hw : w.length ≤ 2 ^ (c * (xy.1.length + 2)) <;> simp [hw]
      rw [List.any_eq_true]
      constructor
      · rintro ⟨w, hw, hacc⟩
        have hw' : w.length ≤ 2 ^ (c * (xy.1.length + 2)) := (mem_wordsUpTo_iff _ w).mp hw
        refine ⟨w, Nat.le_trans hw' (by omega), ?_⟩
        rw [hev w]; simp [hw', beq_iff_eq.mp hacc]
      · rintro ⟨w, _, hacc⟩
        rw [hev w] at hacc
        split at hacc
        · rename_i hw'; exact ⟨w, (mem_wordsUpTo_iff _ w).mpr hw', beq_iff_eq.mpr hacc⟩
        · cases hacc
    · simp only [hclk, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨w, _, hev⟩
      unfold evalProg evalTrace at hev; conv at hev => lhs; unfold evalCore
      simp only [hne, ↓reduceDIte, hup, hlen1, Bool.false_eq_true, ↓reduceIte] at hev
      conv at hev => lhs; unfold evalCore
      simp only [hne1, ↓reduceDIte, evalTimeSpec, Nat.pow_one, hclk] at hev
      cases hev

/-- Every language in `InNE` collapses to `InDTIMEAdvice (2^{K * (n + 2)^D}) (K * (n + 2)^A)`
with the SAME exponents `(D, A)` whenever `univNELang` lies in
`InDTIMEAdvice (2^{C * (N + 2)^D}) ((N + 2)^A)` with `1 ≤ D`. -/
theorem inNE_reduces_to_univNE {C D A : Nat} (hD : 1 ≤ D)
    (huniv : InDTIMEAdvice (fun N => 2 ^ (C * (N + 2) ^ D)) (fun N => (N + 2) ^ A) univNELang)
    {L : Word → Bool} (hL : InNE L) :
    ∃ K : Nat, InDTIMEAdvice (fun n => 2 ^ (K * (n + 2) ^ D)) (fun n => K * (n + 2) ^ A) L := by
  rcases hL with ⟨c, p, hp⟩
  have hpad1 : InNTIME (fun N => 2 ^ (N + 2)) (padExp1Lang p c) := padExp1Lang_in_ntime_exp1 p c
  rcases inNTIME_exp1_reduces_to_univNE hD huniv hpad1 with ⟨K₁, pU, advU, hadvU, hevU⟩
  let padLen : Nat → Nat := fun n => (2 * c + 2) * (n + 1) ^ 1
  let scale := 2 * c + 5
  have hN_eq : ∀ x : Word,
      (pairWord x (List.replicate (padLen x.length) true)).length =
        2 * x.length + 1 + (2 * c + 2) * (x.length + 1) := by
    intro x; simp [padLen]
  have hred : ∀ x : Word, padExp1Lang p c (pairWord x (List.replicate (padLen x.length) true)) =
      L x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    let z := pairWord x (List.replicate (padLen x.length) true)
    have hcz : c * (x.length + 2) ≤ z.length := by
      have hz := hN_eq x
      have hcx : c * x.length ≤ 2 * c * x.length := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
      have hmul : c * (x.length + 2) ≤ (2 * c + 2) * (x.length + 1) := by
        have hL : c * (x.length + 2) = c * x.length + 2 * c := by rw [Nat.mul_add]; omega
        have hR : (2 * c + 2) * (x.length + 1) = 2 * c * x.length + 2 * c + 2 * x.length + 2 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      dsimp only [z]; omega
    have hclk : 2 ^ (c * (x.length + 2)) + 1 ≤ 2 ^ (z.length + 2) - (z.length + 1) := by
      have h1 : 2 ^ (c * (x.length + 2)) ≤ 2 ^ z.length := Nat.pow_le_pow_right (by omega) hcz
      have h2 : z.length + 2 ≤ 2 ^ (z.length + 1) := by
        have hlt := lt_two_pow_self (z.length + 1); omega
      have h3 : 2 ^ (z.length + 2) = 2 ^ z.length * 4 := by
        rw [show z.length + 2 = (z.length + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega
      have h4 : 2 ^ (z.length + 1) = 2 ^ z.length * 2 := by rw [Nat.pow_succ]
      omega
    unfold padExp1Lang
    dsimp only [z] at hclk
    simp only [unpairWord_pairWord, hclk, ↓reduceIte, List.any_eq_true, beq_iff_eq]
    rw [hp x]
    constructor
    · rintro ⟨w, hw, hacc⟩; exact ⟨w, (mem_wordsUpTo_iff _ w).mp hw, hacc⟩
    · rintro ⟨w, hw, hacc⟩; exact ⟨w, (mem_wordsUpTo_iff _ w).mpr hw, hacc⟩
  refine ⟨(K₁ + 1) * scale ^ D + K₁ * scale ^ A + 4, .padWith (.poly (2 * c + 2) 1) pU,
    fun n => advU (2 * n + 1 + (2 * c + 2) * (n + 1)), fun n => ?_, fun x => ?_⟩
  · have hlin : 2 * n + 1 + (2 * c + 2) * (n + 1) + 2 ≤ scale * (n + 2) := by
      have hL : (2 * c + 2) * (n + 1) = 2 * c * n + 2 * c + 2 * n + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hR : scale * (n + 2) = 2 * c * n + 4 * c + 5 * n + 10 := by
        dsimp only [scale]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    have hpow : (2 * n + 1 + (2 * c + 2) * (n + 1) + 2) ^ A ≤ scale ^ A * (n + 2) ^ A := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlin A
    have hmul : K₁ * (scale ^ A * (n + 2) ^ A) ≤
        ((K₁ + 1) * scale ^ D + K₁ * scale ^ A + 4) * (n + 2) ^ A := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans (hadvU _) (Nat.le_trans (Nat.mul_le_mul_left K₁ hpow) hmul)
  · dsimp only
    let z := pairWord x (List.replicate (padLen x.length) true)
    have hzlen : z.length = 2 * x.length + 1 + (2 * c + 2) * (x.length + 1) := hN_eq x
    have hlin : z.length + 2 ≤ scale * (x.length + 2) := by
      have hL : (2 * c + 2) * (x.length + 1) = 2 * c * x.length + 2 * c + 2 * x.length + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hR : scale * (x.length + 2) = 2 * c * x.length + 4 * c + 5 * x.length + 10 := by
        dsimp only [scale]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    have hpow : (z.length + 2) ^ D ≤ scale ^ D * (x.length + 2) ^ D := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlin D
    have hexp1 : K₁ * (z.length + 2) ^ D ≤ K₁ * scale ^ D * (x.length + 2) ^ D := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left K₁ hpow
    have hsc : scale ≤ scale ^ D := by
      have : scale ^ 1 ≤ scale ^ D := Nat.pow_le_pow_right (by dsimp only [scale]; omega) hD
      simpa using this
    have hxl : x.length + 2 ≤ (x.length + 2) ^ D := by
      have : (x.length + 2) ^ 1 ≤ (x.length + 2) ^ D := Nat.pow_le_pow_right (by omega) hD
      simpa using this
    have hz_le : z.length + 1 ≤ 2 ^ (scale ^ D * (x.length + 2) ^ D) := by
      have hmul : scale * (x.length + 2) ≤ scale ^ D * (x.length + 2) ^ D :=
        Nat.mul_le_mul hsc hxl
      exact Nat.le_trans (by omega) (Nat.le_of_lt (lt_two_pow_self _))
    have hsub_le : 2 ^ (K₁ * (z.length + 2) ^ D) + (z.length + 1) ≤
        2 ^ (((K₁ + 1) * scale ^ D + K₁ * scale ^ A + 4) * (x.length + 2) ^ D) := by
      have hA : 2 ^ (K₁ * (z.length + 2) ^ D) ≤
          2 ^ ((K₁ + 1) * scale ^ D * (x.length + 2) ^ D) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hmul : K₁ * scale ^ D * (x.length + 2) ^ D ≤
            (K₁ + 1) * scale ^ D * (x.length + 2) ^ D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        exact Nat.le_trans hexp1 hmul
      have hB : z.length + 1 ≤ 2 ^ ((K₁ + 1) * scale ^ D * (x.length + 2) ^ D) := by
        refine Nat.le_trans hz_le (Nat.pow_le_pow_right (by omega) ?_)
        have : 1 * scale ^ D ≤ (K₁ + 1) * scale ^ D := Nat.mul_le_mul_right _ (by omega)
        have h2 := Nat.mul_le_mul_right ((x.length + 2) ^ D) this
        simpa using h2
      have hpow_succ : 2 ^ ((K₁ + 1) * scale ^ D * (x.length + 2) ^ D + 1) ≤
          2 ^ (((K₁ + 1) * scale ^ D + K₁ * scale ^ A + 4) * (x.length + 2) ^ D) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hpos : 1 ≤ (x.length + 2) ^ D := Nat.pow_pos (by omega)
        have hdist : ((K₁ + 1) * scale ^ D + K₁ * scale ^ A + 4) * (x.length + 2) ^ D =
            (K₁ + 1) * scale ^ D * (x.length + 2) ^ D + K₁ * scale ^ A * (x.length + 2) ^ D +
              4 * (x.length + 2) ^ D := by
          rw [Nat.add_mul, Nat.add_mul]
        omega
      rw [Nat.pow_succ] at hpow_succ
      omega
    have hne : 2 ^ (((K₁ + 1) * scale ^ D + K₁ * scale ^ A + 4) * (x.length + 2) ^ D) ≠ 0 := by
      have : 0 < 2 ^ (((K₁ + 1) * scale ^ D + K₁ * scale ^ A + 4) * (x.length + 2) ^ D) :=
        Nat.pow_pos (by omega)
      omega
    have hpre : z.length + 1 ≤
        2 ^ (((K₁ + 1) * scale ^ D + K₁ * scale ^ A + 4) * (x.length + 2) ^ D) :=
      Nat.le_trans (Nat.le_add_left _ _) hsub_le
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, evalTimeSpec, show (pairWord x
      (List.replicate ((2 * c + 2) * (x.length + 1) ^ 1) true)).length + 1 ≤
        2 ^ (((K₁ + 1) * scale ^ D + K₁ * scale ^ A + 4) * (x.length + 2) ^ D) from hpre]
    have hxU := hevU z
    rw [hred x, hzlen] at hxU
    have hmono_le : 2 ^ (K₁ * (2 * x.length + 1 + (2 * c + 2) * (x.length + 1) + 2) ^ D) ≤
        2 ^ (((K₁ + 1) * scale ^ D + K₁ * scale ^ A + 4) * (x.length + 2) ^ D) -
          (z.length + 1) := by
      rw [hzlen] at hsub_le ⊢; omega
    exact evalProg_mono hmono_le (Nat.le_refl 0) hxU

/-- **BFS09 Advice-to-Input Collapse Lemma (`inNEAdvice_collapse_of_univNE_in_dtime`):**
If `univNELang ∈ DTIME(2^{C * (N + 2)^D}) / (N + 2)^A` (with `1 ≤ D`) and
`L ∈ InNEAdvice (fun n => B * (n + 2)^E)` (with `1 ≤ E`), then `L` collapses into
`InDTIMEAdvice (2^{K * (n + 2)^(E * D)}) (K * (n + 2)^(E * max A 1))` with uniform exponents
depending ONLY on `(D, A, E)` — completely independent of `L` and `B`! -/
theorem inNEAdvice_collapse_of_univNE_in_dtime {C D A B E : Nat} (hD : 1 ≤ D) (hE : 1 ≤ E)
    (huniv : InDTIMEAdvice (fun N => 2 ^ (C * (N + 2) ^ D)) (fun N => (N + 2) ^ A) univNELang)
    {L : Word → Bool} (hL : InNEAdvice (fun n => B * (n + 2) ^ E) L) :
    ∃ K : Nat,
      InDTIMEAdvice (fun n => 2 ^ (K * (n + 2) ^ (E * D)))
        (fun n => K * (n + 2) ^ (E * max A 1)) L := by
  rcases hL with ⟨c₀, p, adv, hadv, hspec⟩
  have hNE : InNE (advExplicitLang p c₀) := advExplicitLang_in_NE p c₀
  rcases inNE_reduces_to_univNE hD huniv hNE with ⟨K₁, pU, advU, hadvU, hevU⟩
  have hred : ∀ x : Word, advExplicitLang p c₀ (pairWord x (adv x.length)) = L x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    unfold advExplicitLang
    simp only [unpairWord_pairWord, List.any_eq_true, beq_iff_eq]
    rw [hspec x]
    constructor
    · rintro ⟨w, hw, hacc⟩; exact ⟨w, (mem_wordsUpTo_iff _ w).mp hw, hacc⟩
    · rintro ⟨w, hw, hacc⟩; exact ⟨w, (mem_wordsUpTo_iff _ w).mpr hw, hacc⟩
  let scale := B + 4
  have hz_bound : ∀ n : Nat, (2 * n + 1 + (adv n).length) + 2 ≤ scale * (n + 2) ^ E := by
    intro n
    have h1 : n + 2 ≤ (n + 2) ^ E := by
      have : (n + 2) ^ 1 ≤ (n + 2) ^ E := Nat.pow_le_pow_right (by omega) hE
      simpa using this
    have h2 := hadv n; dsimp only at h2
    dsimp only [scale]; rw [Nat.add_mul]; omega
  let A' := max A 1
  have hA'_ge : A ≤ A' := Nat.le_max_left A 1
  have hA'_pos : 1 ≤ A' := Nat.le_max_right A 1
  let K_adv := 2 * B + 1 + K₁ * scale ^ A' + 2
  let K_time := (K₁ + 1) * scale ^ D + 4
  refine ⟨max K_time K_adv, .packAdv pU,
    fun n => pairWord (adv n) (advU (2 * n + 1 + (adv n).length)), fun n => ?_, fun x => ?_⟩
  · have hlin := hz_bound n
    have hbase_pos : 0 < scale * (n + 2) ^ E :=
      Nat.mul_pos (by dsimp only [scale]; omega) (Nat.pow_pos (by omega))
    have hpowA : (2 * n + 1 + (adv n).length + 2) ^ A ≤ (scale * (n + 2) ^ E) ^ A' :=
      Nat.le_trans (Nat.pow_le_pow_left hlin A) (Nat.pow_le_pow_right hbase_pos hA'_ge)
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpowA
    have hUlen : (advU (2 * n + 1 + (adv n).length)).length ≤
        K₁ * scale ^ A' * (n + 2) ^ (E * A') := by
      have h1 := hadvU (2 * n + 1 + (adv n).length)
      rw [Nat.mul_assoc]; exact Nat.le_trans h1 (Nat.mul_le_mul_left K₁ hpowA)
    have hE_le : (n + 2) ^ E ≤ (n + 2) ^ (E * A') :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right E (by omega))
    have hpos : 1 ≤ (n + 2) ^ (E * A') := Nat.pow_pos (by omega)
    have hplen : (pairWord (adv n) (advU (2 * n + 1 + (adv n).length))).length =
        2 * (adv n).length + 1 + (advU (2 * n + 1 + (adv n).length)).length := pairWord_length _ _
    have hadv_n : (adv n).length ≤ B * (n + 2) ^ (E * A') :=
      Nat.le_trans (hadv n) (Nat.mul_le_mul_left B hE_le)
    have hK : K_adv ≤ max K_time K_adv := Nat.le_max_right _ _
    have hmul_K : K_adv * (n + 2) ^ (E * A') ≤ max K_time K_adv * (n + 2) ^ (E * A') :=
      Nat.mul_le_mul_right _ hK
    have hdist : K_adv * (n + 2) ^ (E * A') =
        2 * B * (n + 2) ^ (E * A') + 1 * (n + 2) ^ (E * A') +
          K₁ * scale ^ A' * (n + 2) ^ (E * A') + 2 * (n + 2) ^ (E * A') := by
      dsimp only [K_adv]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    rw [hplen]
    have : 2 * (adv n).length ≤ 2 * B * (n + 2) ^ (E * A') := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hadv_n
    change 2 * (adv n).length + 1 + (advU (2 * n + 1 + (adv n).length)).length ≤
      max K_time K_adv * (n + 2) ^ (E * A')
    omega
  · dsimp only
    let z := pairWord x (adv x.length)
    have hzlen : z.length = 2 * x.length + 1 + (adv x.length).length := pairWord_length _ _
    have hlin := hz_bound x.length
    have hpowD : (z.length + 2) ^ D ≤ scale ^ D * (x.length + 2) ^ (E * D) := by
      rw [hzlen]
      calc
        (2 * x.length + 1 + (adv x.length).length + 2) ^ D
            ≤ (scale * (x.length + 2) ^ E) ^ D := Nat.pow_le_pow_left hlin D
        _ = scale ^ D * ((x.length + 2) ^ E) ^ D := Nat.mul_pow _ _ _
        _ = scale ^ D * (x.length + 2) ^ (E * D) := by rw [← Nat.pow_mul]
    have hexp1 : K₁ * (z.length + 2) ^ D ≤ K₁ * scale ^ D * (x.length + 2) ^ (E * D) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left K₁ hpowD
    have hsc : scale ≤ scale ^ D := by
      have : scale ^ 1 ≤ scale ^ D := Nat.pow_le_pow_right (by dsimp only [scale]; omega) hD
      simpa using this
    have hED : (x.length + 2) ^ E ≤ (x.length + 2) ^ (E * D) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right E (by omega))
    have hz_le : z.length + 1 ≤ 2 ^ (scale ^ D * (x.length + 2) ^ (E * D)) := by
      have hmul : scale * (x.length + 2) ^ E ≤ scale ^ D * (x.length + 2) ^ (E * D) :=
        Nat.mul_le_mul hsc hED
      rw [hzlen]; exact Nat.le_trans (by omega) (Nat.le_of_lt (lt_two_pow_self _))
    have hsub_le : 2 ^ (K₁ * (z.length + 2) ^ D) + (z.length + 1) ≤
        2 ^ (max K_time K_adv * (x.length + 2) ^ (E * D)) := by
      have hA : 2 ^ (K₁ * (z.length + 2) ^ D) ≤
          2 ^ ((K₁ + 1) * scale ^ D * (x.length + 2) ^ (E * D)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hmul : K₁ * scale ^ D * (x.length + 2) ^ (E * D) ≤
            (K₁ + 1) * scale ^ D * (x.length + 2) ^ (E * D) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        exact Nat.le_trans hexp1 hmul
      have hB : z.length + 1 ≤ 2 ^ ((K₁ + 1) * scale ^ D * (x.length + 2) ^ (E * D)) := by
        refine Nat.le_trans hz_le (Nat.pow_le_pow_right (by omega) ?_)
        have : 1 * scale ^ D ≤ (K₁ + 1) * scale ^ D := Nat.mul_le_mul_right _ (by omega)
        have h2 := Nat.mul_le_mul_right ((x.length + 2) ^ (E * D)) this
        simpa using h2
      have hpow_succ : 2 ^ ((K₁ + 1) * scale ^ D * (x.length + 2) ^ (E * D) + 1) ≤
          2 ^ (max K_time K_adv * (x.length + 2) ^ (E * D)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hpos : 1 ≤ (x.length + 2) ^ (E * D) := Nat.pow_pos (by omega)
        have hKt : K_time * (x.length + 2) ^ (E * D) ≤
            max K_time K_adv * (x.length + 2) ^ (E * D) :=
          Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
        have hdist : K_time * (x.length + 2) ^ (E * D) =
            (K₁ + 1) * scale ^ D * (x.length + 2) ^ (E * D) + 4 * (x.length + 2) ^ (E * D) := by
          dsimp only [K_time]; rw [Nat.add_mul]
        omega
      rw [Nat.pow_succ] at hpow_succ
      omega
    have hne : 2 ^ (max K_time K_adv * (x.length + 2) ^ (E * D)) ≠ 0 := by
      have : 0 < 2 ^ (max K_time K_adv * (x.length + 2) ^ (E * D)) := Nat.pow_pos (by omega)
      omega
    have hpre : z.length + 1 ≤ 2 ^ (max K_time K_adv * (x.length + 2) ^ (E * D)) :=
      Nat.le_trans (Nat.le_add_left _ _) hsub_le
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, unpairWord_pairWord, show (pairWord x (adv x.length)).length + 1 ≤
      2 ^ (max K_time K_adv * (x.length + 2) ^ (E * D)) from hpre]
    have hxU := hevU z
    rw [hred x, hzlen] at hxU
    have hmono_le : 2 ^ (K₁ * (2 * x.length + 1 + (adv x.length).length + 2) ^ D) ≤
        2 ^ (max K_time K_adv * (x.length + 2) ^ (E * D)) - (z.length + 1) := by
      rw [hzlen] at hsub_le ⊢; omega
    exact evalProg_mono hmono_le (Nat.le_refl 0) hxU

/-- Abstract syntactic complexity measure `SyntacticMeasure` capturing Buhrman–Fortnow–Santhanam
(ICALP 2009) Theorem 4: any time-bounded class `InCTIMEAdvice t a L` satisfying
`DTIME(t) ⊆ CTIME(t) ⊆ DTIME(2^{O(t)})`, `CP ⊆ CE`, universal `CE` membership in `CEXP`,
and advice-to-input padding. -/
structure SyntacticMeasure where
  -- Membership of `L` in `CTIME(t) / a`.
  InCTIMEAdvice : (Nat → Nat) → (Nat → Nat) → (Word → Bool) → Prop
  -- Uniform `CEXP = ⋃_k CTIME(2^{(n+2)^k}) / 0`.
  InCEXP : (Word → Bool) → Prop := fun L =>
    ∃ k : Nat, InCTIMEAdvice (fun n => 2 ^ ((n + 2) ^ k)) (fun _ => 0) L
  -- Uniform `CE = ⋃_c CTIME(2^{c*(n+2)}) / 0`.
  InCE : (Word → Bool) → Prop := fun L =>
    ∃ c : Nat, InCTIMEAdvice (fun n => 2 ^ (c * (n + 2))) (fun _ => 0) L
  -- `CP / a = ⋃_{c,d} CTIME(c*(n+1)^d) / a`.
  InCPAdvice : (Nat → Nat) → (Word → Bool) → Prop := fun a L =>
    ∃ c d : Nat, InCTIMEAdvice (fun n => c * (n + 1) ^ d) a L
  -- `DTIME(2^{(n+2)^k}) ⊆ CEXP`.
  dtime_exp_subset_cexp : ∀ k L, InDTIME (fun n => 2 ^ ((n + 2) ^ k)) L → InCEXP L
  -- `CP / a ⊆ CE / a`.
  cp_advice_subset_ce_advice : ∀ a L, InCPAdvice a L →
    ∃ c₀ : Nat, InCTIMEAdvice (fun n => 2 ^ (c₀ * (n + 2))) a L
  -- If `CEXP ⊆ CP / n^c`, then `CE` collapses uniformly to deterministic exponential time with
  -- polynomial advice: `∃ d, ∀ L ∈ CE, L ∈ DTIME(2^{(n+2)^d}) / (n+2)^d`.
  ce_collapse_of_cexp_in_cp : ∀ c : Nat,
    (∀ L, InCEXP L → InCPAdvice (fun n => n ^ c) L) →
    ∃ d : Nat, ∀ L, InCE L →
      InDTIMEAdvice (fun n => 2 ^ ((n + 2) ^ d)) (fun n => (n + 2) ^ d) L
  -- Advice-to-input padding & unpadding: if `L ∈ CE / n^c` and all of `CE` lies in
  -- `DTIME(2^{(N+2)^d}) / (N+2)^d`, then `L ∈ DTIME(2^{(n+2)^K}) / (n+2)^K` for a uniform `K`
  -- depending only on `(c, d)`.
  advice_pad_unpad : ∀ c d : Nat, ∃ K : Nat, 1 ≤ K ∧
    ∀ L, (∃ c₀, InCTIMEAdvice (fun n => 2 ^ (c₀ * (n + 2))) (fun n => n ^ c) L) →
      (∀ L', InCE L' → InDTIMEAdvice (fun N => 2 ^ ((N + 2) ^ d)) (fun N => (N + 2) ^ d) L') →
      InDTIMEAdvice (fun n => 2 ^ ((n + 2) ^ K)) (fun n => (n + 2) ^ K) L

/-- **BFS09 Theorem 4 (Generic Syntactic Exponential vs. Polynomial-Advice Separation):**
For any `SyntacticMeasure M` and every constant `c : Nat`, `M.InCEXP ⊄ M.InCPAdvice (· ^ c)`. -/
theorem bfs09_cexp_not_in_cp_poly_advice (M : SyntacticMeasure) (c : Nat) :
    ¬ (∀ L : Word → Bool, M.InCEXP L → M.InCPAdvice (fun n => n ^ c) L) := by
  intro hsub
  rcases M.ce_collapse_of_cexp_in_cp c hsub with ⟨d, hCE⟩
  rcases M.advice_pad_unpad c d with ⟨K, hK1, hpad⟩
  rcases bfs09_dtime_advice_hierarchy K hK1 with ⟨L, hD, hnot⟩
  have hCEXP : M.InCEXP L := M.dtime_exp_subset_cexp (K + 2) L hD
  have hCEadv := M.cp_advice_subset_ce_advice (fun n => n ^ c) L (hsub L hCEXP)
  exact hnot (hpad L hCEadv hCE)

/-! ## Section 3: Unconditional `NEXP ⊄ NP / n^c` (BFS09 Main Theorem 1a) -/

/-- **BFS09 Main Theorem 1a (`bfs09_nexp_not_in_np_poly_advice`):**
For every constant `c : Nat`, there exists a language `L ∈ InNEXP` that does not lie in
`InNPAdvice (fun n => n ^ c)`. Proved completely unconditionally over `BFS09Prog`. -/
theorem bfs09_nexp_not_in_np_poly_advice (c : Nat) :
    ∃ L : Word → Bool, InNEXP L ∧ ¬ InNPAdvice (fun n => n ^ c) L := by
  exact Classical.byContradiction fun h => by
    have hall : ∀ L : Word → Bool, InNEXP L → InNPAdvice (fun n => n ^ c) L :=
      fun L hL => Classical.byContradiction fun hnot => h ⟨L, hL, hnot⟩
    rcases inNPAdvice_subset_inDTIMEAdvice_exp (hall univNELang univNELang_in_NEXP) with
      ⟨C, D, hD, huniv⟩
    let E := max c 1
    have hE : 1 ≤ E := Nat.le_max_right c 1
    let k := max (E * D) (E * max c 1)
    let L := dtimeAdviceDiagLang (.expPow (k + 1)) (.shiftedPow (k + 1))
    have hL_NEXP : InNEXP L :=
      inEXP_implies_inNEXP ⟨k + 3, dtimeAdviceDiagLang_in_dtime (k + 1) (by omega)⟩
    have hL_NEadv : InNEAdvice (fun n => 1 * (n + 2) ^ E) L := by
      rcases inNPAdvice_subset_inNEAdvice (hall L hL_NEXP) with ⟨c₀, p, adv, hadv, hspec⟩
      refine ⟨c₀, p, adv, fun n => ?_, hspec⟩
      have h1 : n ^ c ≤ (n + 2) ^ c := Nat.pow_le_pow_left (by omega) c
      have h2 : (n + 2) ^ c ≤ (n + 2) ^ E := Nat.pow_le_pow_right (by omega) (Nat.le_max_left c 1)
      have h3 := hadv n; dsimp only at h3 ⊢; simp only [Nat.one_mul]; omega
    rcases inNEAdvice_collapse_of_univNE_in_dtime hD hE huniv hL_NEadv with ⟨K, hK⟩
    have hmono : InDTIMEAdvice (fun n => 2 ^ (K * (n + 2) ^ k)) (fun n => K * (n + 2) ^ k) L :=
      inDTIMEAdvice_mono
        (fun n => Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))))
        (fun n => Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
        hK
    exact dtimeAdviceDiagLang_not_in_dtimeAdvice_const k K hmono

/-! ## Section 4: Round-by-Round Census Lemma & Unconditional `NEXP ⊄ P^{NP[n^c]} / n^c` -/

/-- Finite-list pigeonhole equality: if `P` implies `Q` pointwise on `l` and `filter P` has the
same length as `filter Q`, then `P` and `Q` agree on every element of `l`. -/
theorem filter_length_eq_imp_iff {α : Type} {P Q : α → Bool} :
    ∀ l : List α, (∀ a ∈ l, P a = true → Q a = true) →
      (l.filter P).length = (l.filter Q).length →
      ∀ a ∈ l, P a = Q a
  | [], _, _, _, hmem => by cases hmem
  | x :: xs, himp, hlen, a, hmem => by
    have himp_xs : ∀ b ∈ xs, P b = true → Q b = true :=
      fun b hb => himp b (List.mem_cons_of_mem x hb)
    have hle_xs : (xs.filter P).length ≤ (xs.filter Q).length := by
      clear hlen hmem a himp
      induction xs with
      | nil => simp
      | cons y ys ih =>
        have hys : ∀ b ∈ ys, P b = true → Q b = true :=
          fun b hb => himp_xs b (List.mem_cons_of_mem y hb)
        have hstep := ih hys
        cases hPy : P y
        · cases hQy : Q y <;> simp [List.filter, hPy, hQy] <;> omega
        · have hQy := himp_xs y (by simp) hPy
          simp [List.filter, hPy, hQy]; omega
    have hPx_eq : P x = Q x := by
      cases hPx : P x
      · cases hQx : Q x
        · rfl
        · simp [List.filter, hPx, hQx] at hlen; omega
      · exact (himp x (by simp) hPx).symm
    have hlen_xs : (xs.filter P).length = (xs.filter Q).length := by
      cases hPx : P x <;> simp [List.filter, hPx, ← hPx_eq] at hlen <;> omega
    rcases List.mem_cons.mp hmem with rfl | hmem_xs
    · exact hPx_eq
    · exact filter_length_eq_imp_iff xs himp_xs hlen_xs a hmem_xs

/-- Helper: filter length on `l.map f` equals filter length on `l` with composed predicate. -/
theorem filter_map_length {α β : Type} (f : α → β) (P : β → Bool) (l : List α) :
    ((l.map f).filter P).length = (l.filter (fun a => P (f a))).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases P (f x) <;> simp [ih]

/-- Extract an accepting witness of length `≤ clk` whenever `npSatOracle q = true` and `q.length < L`. -/
theorem npSatOracle_witness {q : Word} {L : Nat} (hq : npSatOracle q = true) (hlen : q.length < L) :
    ∃ (e clk : Nat) (rest u w : Word),
      unpairNatWord q = some (e, rest) ∧
      unpairNatWord rest = some (clk, u) ∧
      clk ≤ L ∧ w.length ≤ clk ∧
      evalProg emptyOracle (decodeProg e) u w [] [] clk 0 = some true := by
  unfold npSatOracle at hq
  cases h1 : unpairNatWord q with
  | none => simp [h1] at hq
  | some er =>
    rcases er with ⟨e, rest⟩
    rw [h1] at hq; dsimp only at hq
    cases h2 : unpairNatWord rest with
    | none => simp [h2] at hq
    | some cu =>
      rcases cu with ⟨clk, u⟩
      rw [h2] at hq; dsimp only at hq
      have hlen1 := unpairNatWord_length h1
      have hlen2 := unpairNatWord_length h2
      rw [List.any_eq_true] at hq
      rcases hq with ⟨w, hw, hacc⟩
      exact ⟨e, clk, rest, u, w, rfl, h2, by omega,
        (mem_wordsUpTo_iff _ w).mp hw, beq_iff_eq.mp hacc⟩

/-- Soundness of a verified witness for an `npSatOracle` query. -/
theorem npSatOracle_of_witness {q u w : Word} {e clk : Nat} {rest : Word}
    (h1 : unpairNatWord q = some (e, rest)) (h2 : unpairNatWord rest = some (clk, u))
    (hw : w.length ≤ clk)
    (hacc : (evalCore (fun _ _ => false) (decodeProg e) u w [] [] [] 0 clk 0).1 = some true) :
    npSatOracle q = true := by
  unfold npSatOracle
  rw [h1]; dsimp only; rw [h2]; dsimp only
  rw [List.any_eq_true]
  exact ⟨w, (mem_wordsUpTo_iff clk w).mpr hw, beq_iff_eq.mpr hacc⟩

/-- **BFS09 Round-by-Round Census Lemma (`inPNPAdvice_subset_inNEAdvice`):**
Every language in `P^{NP[n^c]} / n^c` lies in `NE / O((n + 2)^{c + 1})`, constructively
simulated by `BFS09Prog.censusPNP`. -/
theorem inPNPAdvice_subset_inNEAdvice {c : Nat} {L : Word → Bool}
    (h : InPNPAdvice (fun n => n ^ c) (fun n => n ^ c) L) :
    ∃ B : Nat, InNEAdvice (fun n => B * (n + 2) ^ (c + 1)) L := by
  rcases h with ⟨c₀, d₀, p, adv, hadv, hspec⟩
  let tSpec : TimeSpec := .poly c₀ d₀
  let qSpec : TimeSpec := .shiftedPow c
  let aSpec : TimeSpec := .shiftedPow c
  let tF : Nat → Nat := evalTimeSpec tSpec
  let qF : Nat → Nat := evalTimeSpec qSpec
  let aF : Nat → Nat := evalTimeSpec aSpec
  -- True oracle run for input `y` at length `n = y.length`.
  let trueRun : Nat → Word → Option Bool × List Word := fun n y =>
    evalTrace npSatOracle p y [] [] (adv n) (tF n) (qF n)
  let trueAnsBit : Nat → Word → Nat → Bool := fun n y j =>
    match (trueRun n y).2[j]? with
    | none => false
    | some q => npSatOracle q
  let trueCensus : Nat → Nat → Nat := fun n j =>
    ((indexedWords n).filter fun y => trueAnsBit n y j).length
  let censusList : Nat → List Nat := fun n => (List.range (qF n)).map (trueCensus n)
  let packedAdv : Nat → Word := fun n =>
    pairWord (adv n) (packNatList (n + 1) (censusList n))
  have htrueRun_out : ∀ x : Word, (trueRun x.length x).1 = some (L x) := by
    intro x
    have h1 := hspec x
    have hq_le : x.length ^ c ≤ qF x.length := Nat.pow_le_pow_left (by omega) c
    exact evalProg_mono (Nat.le_refl _) hq_le h1
  have hcensus_lt : ∀ n j, trueCensus n j < 2 ^ (n + 1) := by
    intro n j
    have hle : trueCensus n j ≤ (indexedWords n).length := List.length_filter_le _ _
    rw [indexedWords_length] at hle
    rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
    omega
  -- Exponential time constant `C_ne` large enough for both `censusPNP` cost AND honest witness length.
  let C_ne := c₀ + d₀ + c + 14
  refine ⟨4, C_ne, .censusPNP p tSpec qSpec aSpec, packedAdv, fun n => ?_, fun x => ?_⟩
  · -- Advice length bound: `|packedAdv n| = 2*|adv n| + 1 + (n + 1) * (n + 2)^c ≤ 4 * (n + 2)^{c+1}`.
    dsimp only
    have hlen : (packedAdv n).length = 2 * (adv n).length + 1 + (n + 1) * qF n := by
      dsimp only [packedAdv, censusList]
      rw [pairWord_length, packNatList_length, List.length_map, List.length_range]
    have hadv_n : (adv n).length ≤ (n + 2) ^ c :=
      Nat.le_trans (hadv n) (Nat.pow_le_pow_left (by omega) c)
    have hpow1 : (n + 2) ^ c ≤ (n + 2) ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : (n + 1) * (n + 2) ^ c ≤ (n + 2) ^ (c + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm ((n + 2) ^ c)]
      exact Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ (n + 2) ^ (c + 1) := Nat.pow_pos (by omega)
    dsimp only [qF, qSpec, evalTimeSpec] at hlen
    omega
  · -- Core equivalence at input `x` of length `n`.
    dsimp only
    let n := x.length
    let fuel := 2 ^ (C_ne * (n + 2))
    have hT_le : tF n + 1 ≤ 2 ^ ((c₀ + d₀ + 2) * (n + 2)) :=
      poly_succ_le_two_pow_linear c₀ d₀ n
    have hQ_le : qF n + 1 ≤ 2 ^ ((c + 2) * (n + 2)) := by
      have h3 : (n + 2) ^ c ≤ (2 ^ (n + 2)) ^ c :=
        Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow_self _)) c
      rw [← Nat.pow_mul] at h3
      have h4 : (n + 2) * c + 1 ≤ (c + 2) * (n + 2) := by
        rw [Nat.mul_comm (n + 2) c, Nat.add_mul]; omega
      have h5 : 2 ^ ((n + 2) * c + 1) ≤ 2 ^ ((c + 2) * (n + 2)) :=
        Nat.pow_le_pow_right (by omega) h4
      rw [Nat.pow_succ] at h5
      have hpos : 1 ≤ 2 ^ ((n + 2) * c) := Nat.pow_pos (by omega)
      dsimp only [qF, qSpec, evalTimeSpec]; omega
    have hE_sum : tF n + qF n + 2 ≤ 2 ^ ((c₀ + d₀ + c + 5) * (n + 2)) := by
      have hA : tF n + 1 ≤ 2 ^ ((c₀ + d₀ + c + 4) * (n + 2)) :=
        Nat.le_trans hT_le (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
      have hB : qF n + 1 ≤ 2 ^ ((c₀ + d₀ + c + 4) * (n + 2)) :=
        Nat.le_trans hQ_le (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
      have hC : 2 ^ ((c₀ + d₀ + c + 4) * (n + 2) + 1) ≤
          2 ^ ((c₀ + d₀ + c + 5) * (n + 2)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        conv => rhs; rw [show c₀ + d₀ + c + 5 = (c₀ + d₀ + c + 4) + 1 by omega,
          Nat.add_mul, Nat.one_mul]
        omega
      rw [Nat.pow_succ] at hC; omega
    have hcost : 2 ^ n * (tF n + qF n + 2) + 1 ≤ fuel := by
      have h1 : 2 ^ n * (tF n + qF n + 2) ≤ 2 ^ n * 2 ^ ((c₀ + d₀ + c + 5) * (n + 2)) :=
        Nat.mul_le_mul_left _ hE_sum
      rw [← Nat.pow_add] at h1
      have h2 : n + (c₀ + d₀ + c + 5) * (n + 2) + 1 ≤ C_ne * (n + 2) := by
        dsimp only [C_ne]
        conv => rhs; rw [show c₀ + d₀ + c + 14 = (c₀ + d₀ + c + 5) + 9 by omega, Nat.add_mul]
        omega
      have h3 : 2 ^ (n + (c₀ + d₀ + c + 5) * (n + 2) + 1) ≤ fuel :=
        Nat.pow_le_pow_right (by omega) h2
      rw [Nat.pow_succ] at h3
      have hpos : 1 ≤ 2 ^ (n + (c₀ + d₀ + c + 5) * (n + 2)) := Nat.pow_pos (by omega)
      omega
    have hne : fuel ≠ 0 := by omega
    have hL_lt : tF n < fuel := by
      have := Nat.le_mul_of_pos_left (tF n + qF n + 2) (Nat.pow_pos (a := 2) (n := n) (by omega))
      omega
    -- Common evaluation formula for `.censusPNP` at `x` with `packedAdv n`:
    let evalFn : (Nat → Word → Bool) → BFS09Prog → Word → Word → Word → Word → Word →
        Nat → Nat → Nat → Option Bool × List Word :=
      fun g p' u w' r' adv' prev' qi fl qb =>
        if fl ≤ tF n then evalCore g p' u w' r' adv' prev' qi fl qb else (none, [])
    have hev_census : ∀ w : Word,
        evalProg emptyOracle (.censusPNP p tSpec qSpec aSpec) x w [] (packedAdv n) fuel 0 =
        evalCensusPNP evalFn p x w (packedAdv n) (tF n) (qF n) (aF n) := by
      intro w
      unfold evalProg evalTrace; conv => lhs; unfold evalCore
      simp only [hne, ↓reduceDIte, show 2 ^ x.length * (evalTimeSpec tSpec x.length +
        evalTimeSpec qSpec x.length + 2) + 1 ≤ fuel from hcost]
      rfl
    have hadv_ok : (adv n).length ≤ aF n :=
      Nat.le_trans (hadv n) (Nat.pow_le_pow_left (by omega) c)
    have hunpack_census : unpackNatList (n + 1) (qF n) (packNatList (n + 1) (censusList n)) =
        some (censusList n) := by
      have hlen_c : (censusList n).length = qF n := by simp [censusList]
      rw [← hlen_c]
      refine unpackNatList_packNatList (n + 1) (censusList n) ?_
      intro v hv
      simp only [censusList, List.mem_map] at hv
      rcases hv with ⟨j, _, rfl⟩
      exact hcensus_lt n j
    constructor
    · -- COMPLETENESS: `L x = true → ∃ w, |w| ≤ fuel ∧ evalProg ... = some true`.
      intro hLx
      -- For each `y ∈ indexedWords n`, construct honest `(ansVec, wits)` via Classical choice.
      let mkWit : Word → Nat → Word := fun y j =>
        match (trueRun n y).2[j]? with
        | none => []
        | some q =>
          if hq_ok : npSatOracle q = true ∧ q.length < tF n then
            Classical.choose (Classical.choose_spec (Classical.choose_spec
              (Classical.choose_spec (Classical.choose_spec (npSatOracle_witness hq_ok.1 hq_ok.2)))))
          else []
      let mkAnsVec : Word → Word := fun y => (List.range (qF n)).map (trueAnsBit n y)
      let mkWits : Word → List Word := fun y => (List.range (qF n)).map (mkWit y)
      let mkEnc : Word → Word := fun y => pairWord (mkAnsVec y) (packWordList (mkWits y))
      let perInput : List Word := (indexedWords n).map mkEnc
      let wHonest : Word := packWordList perInput
      have hmkWit_spec : ∀ (y : Word) (j : Nat), trueAnsBit n y j = true →
          ∃ q e clk rest u,
            (trueRun n y).2[j]? = some q ∧
            unpairNatWord q = some (e, rest) ∧
            unpairNatWord rest = some (clk, u) ∧
            clk ≤ tF n ∧ (mkWit y j).length ≤ clk ∧
            evalProg emptyOracle (decodeProg e) u (mkWit y j) [] [] clk 0 = some true := by
        intro y j hsat
        cases hq : (trueRun n y).2[j]? with
        | none => dsimp only [trueAnsBit] at hsat; rw [hq] at hsat; cases hsat
        | some q =>
          have hq_sat : npSatOracle q = true := by
            dsimp only [trueAnsBit] at hsat; rw [hq] at hsat; exact hsat
          have hq_len : q.length < tF n :=
            (evalCore_queries_bound (fun _ q0 => npSatOracle q0) p y [] [] (adv n) [] 0
              (tF n) (qF n)).2.2 q (List.mem_of_getElem? hq)
          have hq_ok : npSatOracle q = true ∧ q.length < tF n := ⟨hq_sat, hq_len⟩
          have hEx := npSatOracle_witness hq_ok.1 hq_ok.2
          let e := Classical.choose hEx
          have hEx1 := Classical.choose_spec hEx
          let clk := Classical.choose hEx1
          have hEx2 := Classical.choose_spec hEx1
          let rest := Classical.choose hEx2
          have hEx3 := Classical.choose_spec hEx2
          let u := Classical.choose hEx3
          have hEx4 := Classical.choose_spec hEx3
          have hsp := Classical.choose_spec hEx4
          have hmk_eq : mkWit y j = Classical.choose hEx4 := by
            dsimp only [mkWit]; rw [hq]; dsimp only
            exact dite_eq_left_of_eq_true (eq_true hq_ok)
          refine ⟨q, e, clk, rest, u, rfl, ?_⟩
          rw [hmk_eq]; exact hsp
      have hmkWit_len : ∀ y j, (mkWit y j).length ≤ tF n := by
        intro y j
        by_cases hsat : trueAnsBit n y j = true
        · rcases hmkWit_spec y j hsat with ⟨_, _, clk, _, _, _, _, _, hclk_le, hw_le, _⟩
          omega
        · cases hq : (trueRun n y).2[j]? with
          | none => dsimp only [mkWit]; rw [hq]; simp
          | some q =>
            have hnot : ¬ (npSatOracle q = true ∧ q.length < tF n) := by
              intro hok; dsimp only [trueAnsBit] at hsat; rw [hq] at hsat; exact hsat hok.1
            have hmk_eq : mkWit y j = [] := by
              dsimp only [mkWit]; rw [hq]; dsimp only
              exact dite_eq_right_of_eq_false (eq_false hnot)
            rw [hmk_eq]; simp
      have henc_len : ∀ y : Word, (mkEnc y).length ≤ qF n * (2 * tF n + 3) + 1 := by
        intro y
        have h1 : (packWordList (mkWits y)).length ≤ qF n * (2 * tF n + 1) := by
          have hlen_w : (mkWits y).length = qF n := by simp [mkWits]
          rw [← hlen_w]
          refine packWordList_length_le (tF n) (mkWits y) ?_
          intro u hu; simp only [mkWits, List.mem_map] at hu
          rcases hu with ⟨j, _, rfl⟩; exact hmkWit_len y j
        have h2 : (mkAnsVec y).length = qF n := by simp [mkAnsVec]
        dsimp only [mkEnc]
        rw [pairWord_length, h2]
        have hdist : qF n * (2 * tF n + 3) = 2 * qF n + qF n * (2 * tF n + 1) := by
          rw [show 2 * tF n + 3 = (2 * tF n + 1) + 2 by omega, Nat.mul_add, Nat.mul_comm (qF n) 2]
          omega
        omega
      have hw_len : wHonest.length ≤ fuel := by
        let B := qF n * (2 * tF n + 3) + 1
        have h1 : wHonest.length ≤ perInput.length * (2 * B + 1) :=
          packWordList_length_le B perInput (fun u hu => by
            simp only [perInput, List.mem_map] at hu
            rcases hu with ⟨y, _, rfl⟩; exact henc_len y)
        have hplen : perInput.length = 2 ^ n := by simp [perInput, indexedWords_length]
        rw [hplen] at h1
        have hB : 2 * B + 1 ≤ 2 ^ ((c₀ + d₀ + c + 9) * (n + 2)) := by
          have h2T : 2 * tF n + 3 ≤ 2 ^ ((c₀ + d₀ + 4) * (n + 2)) := by
            have hpow : 2 ^ ((c₀ + d₀ + 2) * (n + 2) + 2) ≤ 2 ^ ((c₀ + d₀ + 4) * (n + 2)) := by
              refine Nat.pow_le_pow_right (by omega) ?_
              conv => rhs; rw [show c₀ + d₀ + 4 = (c₀ + d₀ + 2) + 2 by omega, Nat.add_mul]
              omega
            rw [Nat.pow_succ, Nat.pow_succ] at hpow; omega
          have hprod : qF n * (2 * tF n + 3) ≤
              2 ^ ((c + 2) * (n + 2)) * 2 ^ ((c₀ + d₀ + 4) * (n + 2)) :=
            Nat.mul_le_mul (by omega) h2T
          rw [← Nat.pow_add] at hprod
          have hexp : (c + 2) * (n + 2) + (c₀ + d₀ + 4) * (n + 2) + 3 ≤
              (c₀ + d₀ + c + 9) * (n + 2) := by
            rw [← Nat.add_mul]
            have hle1 : c + 2 + (c₀ + d₀ + 4) = c₀ + d₀ + c + 6 := by omega
            rw [hle1]
            conv => rhs; rw [show c₀ + d₀ + c + 9 = (c₀ + d₀ + c + 6) + 3 by omega, Nat.add_mul]
            omega
          have hpow2 : 2 ^ ((c + 2) * (n + 2) + (c₀ + d₀ + 4) * (n + 2) + 3) ≤
              2 ^ ((c₀ + d₀ + c + 9) * (n + 2)) := Nat.pow_le_pow_right (by omega) hexp
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ] at hpow2
          have hpos : 1 ≤ 2 ^ ((c + 2) * (n + 2) + (c₀ + d₀ + 4) * (n + 2)) := Nat.pow_pos (by omega)
          have h2B : 2 * B + 1 = 2 * (qF n * (2 * tF n + 3)) + 3 := by dsimp only [B]; omega
          omega
        have hmul : 2 ^ n * (2 * B + 1) ≤ 2 ^ n * 2 ^ ((c₀ + d₀ + c + 9) * (n + 2)) :=
          Nat.mul_le_mul_left _ hB
        rw [← Nat.pow_add] at hmul
        have hexp2 : n + (c₀ + d₀ + c + 9) * (n + 2) ≤ C_ne * (n + 2) := by
          dsimp only [C_ne]
          conv => rhs; rw [show c₀ + d₀ + c + 14 = (c₀ + d₀ + c + 9) + 5 by omega, Nat.add_mul]
          omega
        exact Nat.le_trans h1 (Nat.le_trans hmul (Nat.pow_le_pow_right (by omega) hexp2))
      -- Show `evalWithAnswers (mkAnsVec y)` agrees with `trueRun n y` for EVERY `y`.
      have hrun_honest : ∀ y : Word,
          evalWithAnswers (mkAnsVec y) p y [] [] (adv n) (tF n) (qF n) = trueRun n y := by
        intro y
        have hagree : ∀ j : Nat,
            (hj : j < (trueRun n y).2.length) →
            (mkAnsVec y).getD j false = npSatOracle ((trueRun n y).2[j]) := by
          intro j hj
          have hqb : (trueRun n y).2.length ≤ qF n :=
            (evalCore_queries_bound (fun _ q0 => npSatOracle q0) p y [] [] (adv n) [] 0
              (tF n) (qF n)).2.1
          have hjQ : j < qF n := Nat.lt_of_lt_of_le hj hqb
          have hget : (mkAnsVec y).getD j false = trueAnsBit n y j := by
            simp [mkAnsVec, List.getD_eq_getElem?_getD, hjQ]
          rw [hget]; dsimp only [trueAnsBit]
          rw [List.getElem?_eq_getElem hj]
        unfold evalWithAnswers; dsimp only [trueRun]; unfold evalTrace
        exact (evalCore_congr (fun _ q0 => npSatOracle q0) (fun j _ => (mkAnsVec y).getD j false)
          p y [] [] (adv n) [] 0 (tF n) (qF n) (fun j hj => by
            have h1 := hagree j hj
            simp only [Nat.zero_add]; exact h1.symm)).symm
      -- Now evaluate `evalCensusPNP` on `wHonest`.
      refine ⟨wHonest, hw_len, ?_⟩
      rw [hev_census wHonest]
      unfold evalCensusPNP
      dsimp only [packedAdv]
      simp only [show x.length = n from rfl, unpairWord_pairWord, hadv_ok, ↓reduceIte,
        hunpack_census]
      have hunpack_w : unpackWordList (2 ^ n) wHonest = some perInput := by
        have hplen : perInput.length = 2 ^ n := by simp [perInput, indexedWords_length]
        rw [← hplen]; exact unpackWordList_packWordList perInput
      rw [hunpack_w]
      dsimp only
      -- Every element of `evaluated` is `some (L y, mkAnsVec y, (trueRun n y).2)`!
      let checkPair : Word × Word → Option (Bool × List Bool × List Word) :=
        fun (y, enc) =>
          match unpairWord enc with
          | none => none
          | some (ansVec, witsEnc) =>
            if ansVec.length == qF n then
              match unpackWordList (qF n) witsEnc with
              | none => none
              | some wits =>
                let run := evalFn (fun j _ => ansVec.getD j false) p y [] [] (adv n) [] 0
                  (tF n) (qF n)
                let okWits := (List.range (qF n)).all fun j =>
                  if ansVec.getD j false then
                    match run.2[j]? with
                    | none => false
                    | some q =>
                      match unpairNatWord q with
                      | none => false
                      | some (e, rest) =>
                        match unpairNatWord rest with
                        | none => false
                        | some (clk, u) =>
                          let wj := wits.getD j []
                          if clk ≤ tF n ∧ wj.length ≤ clk then
                            (evalFn (fun _ _ => false) (decodeProg e) u wj [] [] [] 0 clk 0).1 ==
                              some true
                          else false
                  else true
                if okWits then
                  match run.1 with
                  | none => none
                  | some outB => some (outB, ansVec, run.2)
                else none
            else none
      have hcheck_y : ∀ y ∈ indexedWords n,
          checkPair (y, mkEnc y) = some (L y, mkAnsVec y, (trueRun n y).2) := by
        intro y hy
        have hylen : y.length = n := by
          simp only [indexedWords, List.mem_map, List.mem_range] at hy
          rcases hy with ⟨i, _, rfl⟩; exact wordOfIdx_length n i
        dsimp only [checkPair, mkEnc]
        rw [unpairWord_pairWord]
        have hav_len : (mkAnsVec y).length = qF n := by simp [mkAnsVec]
        have hwits_len : (mkWits y).length = qF n := by simp [mkWits]
        have hav_beq : ((mkAnsVec y).length == qF n) = true := beq_iff_eq.mpr hav_len
        have hwits_unp : unpackWordList (qF n) (packWordList (mkWits y)) = some (mkWits y) := by
          rw [← hwits_len]; exact unpackWordList_packWordList _
        simp only [hav_beq, ↓reduceIte, hwits_unp]
        have hrun_eq : evalFn (fun j _ => (mkAnsVec y).getD j false) p y [] [] (adv n) [] 0
            (tF n) (qF n) = trueRun n y := by
          dsimp only [evalFn]; simp only [Nat.le_refl, ↓reduceIte]; exact hrun_honest y
        rw [hrun_eq]
        have hok : ((List.range (qF n)).all fun j =>
            if (mkAnsVec y).getD j false then
              match (trueRun n y).2[j]? with
              | none => false
              | some q =>
                match unpairNatWord q with
                | none => false
                | some (e, rest) =>
                  match unpairNatWord rest with
                  | none => false
                  | some (clk, u) =>
                    let wj := (mkWits y).getD j []
                    if clk ≤ tF n ∧ wj.length ≤ clk then
                      (evalFn (fun _ _ => false) (decodeProg e) u wj [] [] [] 0 clk 0).1 ==
                        some true
                    else false
            else true) = true := by
          rw [List.all_eq_true]
          intro j hj
          have hjQ : j < qF n := List.mem_range.mp hj
          have hgetA : (mkAnsVec y).getD j false = trueAnsBit n y j := by
            simp [mkAnsVec, List.getD_eq_getElem?_getD, hjQ]
          have hgetW : (mkWits y).getD j [] = mkWit y j := by
            simp [mkWits, List.getD_eq_getElem?_getD, hjQ]
          rw [hgetA]
          by_cases hsat : trueAnsBit n y j = true
          · simp only [hsat, ↓reduceIte]
            rcases hmkWit_spec y j hsat with ⟨q, e, clk, rest, u, hq_eq, hup1, hup2, hclk_le, hw_le, hacc⟩
            rw [hq_eq]; dsimp only; rw [hup1]; dsimp only; rw [hup2]; dsimp only
            rw [hgetW]
            dsimp only [evalFn]
            simp only [hclk_le, hw_le, and_self, ↓reduceIte]
            exact beq_iff_eq.mpr hacc
          · simp only [Bool.eq_false_iff.mpr hsat, Bool.false_eq_true, ↓reduceIte]
        simp only [hok, ↓reduceIte]
        have hout : (trueRun n y).1 = some (L y) := by
          have h1 := htrueRun_out y; rw [hylen] at h1; exact h1
        rw [hout]
      let evalList : List (Option (Bool × List Bool × List Word)) :=
        (indexedWords n).map (fun y => some (L y, (mkAnsVec y : List Bool), (trueRun n y).2))
      have heval_eq : ((indexedWords n).zip perInput).map checkPair = evalList := by
        have hzip : ∀ l : List Word, (l.zip (l.map mkEnc)).map checkPair =
            l.map (fun y => checkPair (y, mkEnc y)) := by
          intro l; induction l with
          | nil => rfl
          | cons u us ih => simp [ih]
        dsimp only [perInput, evalList]
        rw [hzip (indexedWords n)]
        exact List.map_congr_left hcheck_y
      change (if (((indexedWords n).zip perInput).map checkPair).all Option.isSome then
          if ((List.range (qF n)).all fun j =>
              ((((indexedWords n).zip perInput).map checkPair).filter fun o =>
                match o with
                | none => false
                | some (_, av, qs) => j < qs.length && av.getD j false).length ==
              (censusList n).getD j 0) then
            match (((indexedWords n).zip perInput).map checkPair)[idxOfWord x]? with
            | some (some (outB, _, _)) => some outB
            | _ => some false
          else some false
        else some false) = some true
      rw [heval_eq]
      have hallSome : evalList.all Option.isSome = true := by
        dsimp only [evalList]
        rw [List.all_eq_true]; intro o ho; simp only [List.mem_map] at ho
        rcases ho with ⟨_, _, rfl⟩; rfl
      simp only [hallSome, ↓reduceIte]
      have hrounds : ((List.range (qF n)).all fun j =>
          (evalList.filter fun o =>
            match o with
            | none => false
            | some (_, av, qs) => j < qs.length && av.getD j false).length ==
          (censusList n).getD j 0) = true := by
        rw [List.all_eq_true]
        intro j hj
        have hjQ : j < qF n := List.mem_range.mp hj
        dsimp only [evalList]
        rw [beq_iff_eq, filter_map_length]
        have hcget : (censusList n).getD j 0 = trueCensus n j := by
          simp [censusList, List.getD_eq_getElem?_getD, hjQ]
        rw [hcget]; dsimp only [trueCensus]
        congr 1
        refine List.filter_congr fun y _ => ?_
        have hgetA : (mkAnsVec y).getD j false = trueAnsBit n y j := by
          simp [mkAnsVec, List.getD_eq_getElem?_getD, hjQ]
        rw [hgetA]
        dsimp only [trueAnsBit]
        cases hq : (trueRun n y).2[j]? with
        | none =>
          have hge : ¬ j < (trueRun n y).2.length := by
            intro hlt; rw [List.getElem?_eq_getElem hlt] at hq; cases hq
          simp [hge]
        | some q =>
          have hlt : j < (trueRun n y).2.length := by
            exact Classical.byContradiction fun hge => by
              rw [List.getElem?_eq_none (by omega)] at hq; cases hq
          simp only [hlt, decide_true, Bool.true_and]
      rw [hrounds]; simp only [↓reduceIte]
      have hidx_lt : idxOfWord x < 2 ^ n := idxOfWord_lt x
      have hget_x : evalList[idxOfWord x]? =
          some (some (L x, (mkAnsVec x : List Bool), (trueRun n x).2)) := by
        simp only [evalList, indexedWords, List.getElem?_map, List.getElem?_range hidx_lt]
        have hw : wordOfIdx n (idxOfWord x) = x := wordOfIdx_idxOfWord x
        simp [hw]
      rw [hget_x, hLx]
    · -- SOUNDNESS: `∃ w, |w| ≤ fuel ∧ evalProg ... = some true → L x = true`.
      rintro ⟨w, _, hacc⟩
      rw [hev_census w] at hacc
      unfold evalCensusPNP at hacc
      dsimp only [packedAdv] at hacc
      simp only [show x.length = n from rfl, unpairWord_pairWord, hadv_ok, ↓reduceIte,
        hunpack_census] at hacc
      cases hper : unpackWordList (2 ^ n) w with
      | none => rw [hper] at hacc; cases hacc
      | some perInput =>
        rw [hper] at hacc
        dsimp only at hacc
        have hper_len : perInput.length = 2 ^ n := by
          clear hacc
          have haux : ∀ k z us, unpackWordList k z = some us → us.length = k := by
            intro k; induction k with
            | zero => intro z us h; simp [unpackWordList] at h; subst h; rfl
            | succ k' ih =>
              intro z us h; unfold unpackWordList at h
              cases hu : unpairWord z with
              | none => simp [hu] at h
              | some pr =>
                simp only [hu] at h
                cases hr : unpackWordList k' pr.2 with
                | none => simp [hr] at h
                | some rest =>
                  simp only [hr, Option.map_some, Option.some.injEq] at h
                  subst h; simp [ih _ _ hr]
          exact haux (2 ^ n) w perInput hper
        let checkPair : Word × Word → Option (Bool × List Bool × List Word) :=
          fun (y, enc) =>
            match unpairWord enc with
            | none => none
            | some (ansVec, witsEnc) =>
              if ansVec.length == qF n then
                match unpackWordList (qF n) witsEnc with
                | none => none
                | some wits =>
                  let run := evalFn (fun j _ => ansVec.getD j false) p y [] [] (adv n) [] 0
                    (tF n) (qF n)
                  let okWits := (List.range (qF n)).all fun j =>
                    if ansVec.getD j false then
                      match run.2[j]? with
                      | none => false
                      | some q =>
                        match unpairNatWord q with
                        | none => false
                        | some (e, rest) =>
                          match unpairNatWord rest with
                          | none => false
                          | some (clk, u) =>
                            let wj := wits.getD j []
                            if clk ≤ tF n ∧ wj.length ≤ clk then
                              (evalFn (fun _ _ => false) (decodeProg e) u wj [] [] [] 0 clk 0).1 ==
                                some true
                            else false
                    else true
                  if okWits then
                    match run.1 with
                    | none => none
                    | some outB => some (outB, ansVec, run.2)
                  else none
              else none
        let evaluated := ((indexedWords n).zip perInput).map checkPair
        change (if evaluated.all Option.isSome then
            if ((List.range (qF n)).all fun j =>
                (evaluated.filter fun o =>
                  match o with
                  | none => false
                  | some (_, av, qs) => j < qs.length && av.getD j false).length ==
                (censusList n).getD j 0) then
              match evaluated[idxOfWord x]? with
              | some (some (outB, _, _)) => some outB
              | _ => some false
            else some false
          else some false) = some true at hacc
        split at hacc
        · rename_i hallSome
          split at hacc
          · rename_i hrounds
            have heval_len : evaluated.length = 2 ^ n := by
              simp [evaluated, indexedWords_length, hper_len]
            -- Extract per-index verified tuple `(outB i, av i, qs i)` for every `i < 2^n`.
            have hitem : ∀ i : Nat, i < 2 ^ n →
                ∃ (outB : Bool) (av : List Bool) (qs : List Word),
                  evaluated[i]? = some (some (outB, av, qs)) ∧
                  evalWithAnswers av p (wordOfIdx n i) [] [] (adv n) (tF n) (qF n) =
                    (some outB, qs) ∧
                  ∀ j < qF n, av.getD j false = true →
                    ∃ q, qs[j]? = some q ∧ npSatOracle q = true := by
              intro i hi
              have hi_eval : i < evaluated.length := by rw [heval_len]; exact hi
              have hsome : (evaluated[i]).isSome = true :=
                List.all_eq_true.mp hallSome evaluated[i] (List.getElem_mem hi_eval)
              have hi_zip : i < ((indexedWords n).zip perInput).length := by
                simp [indexedWords_length, hper_len, hi]
              have hget_eval : evaluated[i]? =
                  some (checkPair ((indexedWords n).zip perInput)[i]) := by
                rw [List.getElem?_eq_getElem hi_eval]; simp [evaluated]
              have hzip_fst : (((indexedWords n).zip perInput)[i]).1 = wordOfIdx n i := by
                simp only [List.getElem_zip, indexedWords, List.getElem_map, List.getElem_range]
              let enc := (((indexedWords n).zip perInput)[i]).2
              have hcp_isSome : (checkPair (wordOfIdx n i, enc)).isSome = true := by
                have h1 : evaluated[i] = checkPair (wordOfIdx n i, enc) := by
                  have h2 : evaluated[i] = checkPair ((indexedWords n).zip perInput)[i] :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem hi_eval]; exact hget_eval)
                  have hpr : ((indexedWords n).zip perInput)[i] = (wordOfIdx n i, enc) :=
                    Prod.ext hzip_fst rfl
                  rw [h2, hpr]
                rw [← h1]; exact hsome
              dsimp only [checkPair] at hcp_isSome ⊢
              cases hup : unpairWord enc with
              | none => simp [hup] at hcp_isSome
              | some aw =>
                rw [hup] at hcp_isSome; dsimp only at hcp_isSome
                by_cases havlen : (aw.1.length == qF n) = true
                · simp only [havlen, ↓reduceIte] at hcp_isSome
                  cases hwits : unpackWordList (qF n) aw.2 with
                  | none => simp [hwits] at hcp_isSome
                  | some wits =>
                    rw [hwits] at hcp_isSome
                    dsimp only at hcp_isSome
                    have hrun_eq : evalFn (fun j _ => aw.1.getD j false) p (wordOfIdx n i) [] []
                        (adv n) [] 0 (tF n) (qF n) =
                        evalWithAnswers aw.1 p (wordOfIdx n i) [] [] (adv n) (tF n) (qF n) := by
                      dsimp only [evalFn]; simp only [Nat.le_refl, ↓reduceIte]; rfl
                    rw [hrun_eq] at hcp_isSome
                    split at hcp_isSome
                    · rename_i hokWits
                      cases hrun1 : (evalWithAnswers aw.1 p (wordOfIdx n i) [] [] (adv n)
                          (tF n) (qF n)).1 with
                      | none => simp [hrun1] at hcp_isSome
                      | some outB =>
                        refine ⟨outB, aw.1, (evalWithAnswers aw.1 p (wordOfIdx n i) [] []
                          (adv n) (tF n) (qF n)).2, ?_, Prod.ext hrun1 rfl, ?_⟩
                        · rw [hget_eval]
                          congr 1
                          have hpr : ((indexedWords n).zip perInput)[i] = (wordOfIdx n i, enc) :=
                            Prod.ext hzip_fst rfl
                          rw [hpr]
                          dsimp only [checkPair]
                          rw [hup]; dsimp only
                          simp only [havlen, ↓reduceIte, hwits]
                          rw [hrun_eq]; simp only [hokWits, ↓reduceIte, hrun1]
                        · intro j hjQ hav_j
                          have hstep := List.all_eq_true.mp hokWits j (List.mem_range.mpr hjQ)
                          simp only [hav_j, ↓reduceIte] at hstep
                          cases hq : (evalWithAnswers aw.1 p (wordOfIdx n i) [] [] (adv n)
                              (tF n) (qF n)).2[j]? with
                          | none => simp [hq] at hstep
                          | some q =>
                            rw [hq] at hstep; dsimp only at hstep
                            cases hu1 : unpairNatWord q with
                            | none => simp [hu1] at hstep
                            | some er =>
                              rw [hu1] at hstep; dsimp only at hstep
                              cases hu2 : unpairNatWord er.2 with
                              | none => simp [hu2] at hstep
                              | some cu =>
                                rw [hu2] at hstep; dsimp only at hstep
                                split at hstep
                                · rename_i hcond
                                  dsimp only [evalFn] at hstep
                                  simp only [hcond.1, ↓reduceIte] at hstep
                                  exact ⟨q, rfl, npSatOracle_of_witness hu1 hu2 hcond.2
                                    (beq_iff_eq.mp hstep)⟩
                                · simp at hstep
                    · simp at hcp_isSome
                · simp [havlen] at hcp_isSome
            -- Extract the `i`-th answer vector and query list as total functions for clean induction.
            let getAv : Nat → List Bool := fun i =>
              match evaluated[i]? with
              | some (some (_, av, _)) => av
              | _ => []
            let getQs : Nat → List Word := fun i =>
              match evaluated[i]? with
              | some (some (_, _, qs)) => qs
              | _ => []
            let getOut : Nat → Bool := fun i =>
              match evaluated[i]? with
              | some (some (outB, _, _)) => outB
              | _ => false
            have hget_spec : ∀ i < 2 ^ n,
                evalWithAnswers (getAv i) p (wordOfIdx n i) [] [] (adv n) (tF n) (qF n) =
                  (some (getOut i), getQs i) ∧
                ∀ j < qF n, (getAv i).getD j false = true →
                  ∃ q, (getQs i)[j]? = some q ∧ npSatOracle q = true := by
              intro i hi
              rcases hitem i hi with ⟨outB, av, qs, heq, hrun, hwit⟩
              simp only [getAv, getQs, getOut, heq]
              exact ⟨hrun, hwit⟩
            -- KEY ROUND-BY-ROUND INDUCTION ON `k ≤ qF n`:
            -- Simultaneously prove answer agreement for `j < k` AND query agreement for `j ≤ k`!
            have hround_ind : ∀ k ≤ qF n, ∀ i < 2 ^ n,
                (∀ j < k, (getAv i).getD j false = trueAnsBit n (wordOfIdx n i) j) ∧
                (∀ j ≤ k, (getQs i)[j]? = (trueRun n (wordOfIdx n i)).2[j]?) := by
              intro k hk
              induction k with
              | zero =>
                intro i hi
                refine ⟨fun j hj => by omega, fun j hj => ?_⟩
                have hj0 : j = 0 := by omega
                subst hj0
                have hrun := (hget_spec i hi).1
                have hqs_eq : getQs i =
                    (evalWithAnswers (getAv i) p (wordOfIdx n i) [] [] (adv n) (tF n) (qF n)).2 := by
                  rw [hrun]
                rw [hqs_eq]
                exact evalCore_query_prefix_det
                  (fun r _ => (getAv i).getD r false) (fun _ q => npSatOracle q)
                  p (wordOfIdx n i) [] [] (adv n) [] 0 (tF n) (qF n) 0
                  (fun _ h0 => by omega)
              | succ k' ih =>
                have hk' : k' < qF n := by omega
                have hih := ih (by omega)
                -- Step 1: Query `k'` already agrees for all `i < 2 ^ n` directly from `hih`!
                have hq_eq : ∀ i < 2 ^ n,
                    (getQs i)[k']? = (trueRun n (wordOfIdx n i)).2[k']? :=
                  fun i hi => (hih i hi).2 k' (Nat.le_refl k')
                -- Step 2: Claimed round-`k'` predicate implies true round-`k'` predicate!
                let P_claimed : Nat → Bool := fun i =>
                  k' < (getQs i).length && (getAv i).getD k' false
                let P_true : Nat → Bool := fun i => trueAnsBit n (wordOfIdx n i) k'
                have himp : ∀ i ∈ List.range (2 ^ n), P_claimed i = true → P_true i = true := by
                  intro i hi hPc
                  have hi_lt : i < 2 ^ n := List.mem_range.mp hi
                  dsimp only [P_claimed] at hPc
                  rw [Bool.and_eq_true] at hPc
                  rcases (hget_spec i hi_lt).2 k' hk' hPc.2 with ⟨q, hq_i, hsat⟩
                  dsimp only [P_true, trueAnsBit]
                  rw [← hq_eq i hi_lt, hq_i]; exact hsat
                -- Step 3: Counts are equal by `hrounds`!
                have hcnt_eq : ((List.range (2 ^ n)).filter P_claimed).length =
                    ((List.range (2 ^ n)).filter P_true).length := by
                  have hrk := List.all_eq_true.mp hrounds k' (List.mem_range.mpr hk')
                  rw [beq_iff_eq] at hrk
                  have hcget : (censusList n).getD k' 0 = trueCensus n k' := by
                    simp [censusList, List.getD_eq_getElem?_getD, hk']
                  rw [hcget] at hrk
                  have hR_true : trueCensus n k' = ((List.range (2 ^ n)).filter P_true).length := by
                    dsimp only [trueCensus, indexedWords]; exact filter_map_length _ _ _
                  have hL_claimed : (evaluated.filter fun o =>
                      match o with
                      | none => false
                      | some (_, av, qs) => k' < qs.length && av.getD k' false).length =
                      ((List.range (2 ^ n)).filter P_claimed).length := by
                    have hev_map : evaluated =
                        ((List.range (2 ^ n)).map (fun i => evaluated[i]?)).map
                          (fun o => o.getD none) := by
                      refine List.ext_getElem (by simp [heval_len]) (fun i h1 h2 => ?_)
                      have hi_lt : i < 2 ^ n := by rw [heval_len] at h1; exact h1
                      simp [List.getElem?_eq_getElem (show i < evaluated.length by omega)]
                    conv => lhs; rw [hev_map]
                    rw [filter_map_length, filter_map_length]
                    congr 1
                    refine List.filter_congr fun i hi => ?_
                    have hi_lt : i < 2 ^ n := List.mem_range.mp hi
                    rcases hitem i hi_lt with ⟨outB, av, qs, heq, _, _⟩
                    simp [P_claimed, getAv, getQs, heq]
                  rw [← hL_claimed, hrk, hR_true]
                have hiff := filter_length_eq_imp_iff (List.range (2 ^ n)) himp hcnt_eq
                -- Step 4: Answer agreement up to `k' + 1` follows immediately!
                have hans_succ : ∀ i < 2 ^ n, ∀ j < k' + 1,
                    (getAv i).getD j false = trueAnsBit n (wordOfIdx n i) j := by
                  intro i hi j hj
                  rcases Nat.lt_or_eq_of_le (show j ≤ k' by omega) with hlt | heq_jk
                  · exact (hih i hi).1 j hlt
                  · subst j
                    have heq_k := hiff i (List.mem_range.mpr hi)
                    dsimp only [P_claimed, P_true] at heq_k
                    cases hbit : (getAv i).getD k' false
                    · cases ht : trueAnsBit n (wordOfIdx n i) k'
                      · rfl
                      · rw [hbit, ht] at heq_k; simp at heq_k
                    · rcases (hget_spec i hi).2 k' hk' hbit with ⟨q, hq_i, hsat⟩
                      dsimp only [trueAnsBit]; rw [← hq_eq i hi, hq_i]; dsimp only
                      exact hsat.symm
                -- Step 5: Query agreement up to `k' + 1` follows from `evalCore_query_prefix_det`!
                intro i hi
                refine ⟨hans_succ i hi, fun j hj => ?_⟩
                rcases Nat.lt_or_eq_of_le hj with hlt | heq_jk
                · exact (hih i hi).2 j (by omega)
                · subst heq_jk
                  have hrun := (hget_spec i hi).1
                  have hqs_eq : getQs i =
                      (evalCore (fun r _ => (getAv i).getD r false) p (wordOfIdx n i) [] []
                        (adv n) [] 0 (tF n) (qF n)).2 := by
                    unfold evalWithAnswers at hrun; rw [hrun]
                  rw [hqs_eq]
                  refine evalCore_query_prefix_det
                    (fun r _ => (getAv i).getD r false) (fun _ q => npSatOracle q)
                    p (wordOfIdx n i) [] [] (adv n) [] 0 (tF n) (qF n) (k' + 1) ?_
                  intro r hr hlen_r
                  rw [Nat.zero_add]
                  have hqr := (hih i hi).2 r (by omega)
                  rw [hqs_eq, List.getElem?_eq_getElem hlen_r] at hqr
                  rw [hans_succ i hi r hr]
                  dsimp only [trueAnsBit]; rw [← hqr]
            -- Now instantiate `hround_ind` at `k = qF n` and `i = idxOfWord x`!
            have hix : idxOfWord x < 2 ^ n := idxOfWord_lt x
            have hrun_x := (hget_spec (idxOfWord x) hix).1
            rw [wordOfIdx_idxOfWord x] at hrun_x
            have hagree_x : ∀ j : Nat,
                (hj : j < (evalWithAnswers (getAv (idxOfWord x)) p x [] [] (adv n) (tF n) (qF n)).2.length) →
                (getAv (idxOfWord x)).getD j false =
                  npSatOracle ((evalWithAnswers (getAv (idxOfWord x)) p x [] [] (adv n)
                    (tF n) (qF n)).2[j]) := by
              intro j hj
              have hqb : (evalWithAnswers (getAv (idxOfWord x)) p x [] [] (adv n)
                  (tF n) (qF n)).2.length ≤ qF n :=
                (evalCore_queries_bound _ _ _ _ _ _ _ _ _ _).2.1
              have hboth := hround_ind (qF n) (Nat.le_refl _) (idxOfWord x) hix
              have hbit := hboth.1 j (by omega)
              have hqj := hboth.2 j (by omega)
              rw [wordOfIdx_idxOfWord x] at hbit hqj
              have hqs_eq : getQs (idxOfWord x) =
                  (evalWithAnswers (getAv (idxOfWord x)) p x [] [] (adv n) (tF n) (qF n)).2 := by
                rw [hrun_x]
              rw [hqs_eq, List.getElem?_eq_getElem hj] at hqj
              rw [hbit]; dsimp only [trueAnsBit]; rw [← hqj]
            have htrace_eq := evalWithAnswers_eq_evalTrace npSatOracle (getAv (idxOfWord x)) p
              x [] [] (adv n) (tF n) (qF n) hagree_x
            rw [hrun_x] at htrace_eq
            have hout_true : getOut (idxOfWord x) = true := by
              rcases hitem (idxOfWord x) hix with ⟨outB, av, qs, heq, _, _⟩
              rw [heq] at hacc
              dsimp only [getOut]; rw [heq]
              exact Option.some.inj hacc
            have hL_eq : some (L x) = some (getOut (idxOfWord x)) := by
              have h1 := htrueRun_out x
              dsimp only [trueRun] at h1
              rw [← h1, ← htrace_eq]
            rw [hout_true] at hL_eq
            exact Option.some.inj hL_eq
          · cases hacc
        · cases hacc

/-- **BFS09 Main Theorem 1b (`bfs09_nexp_not_in_pnp_bounded_queries_poly_advice`):**
For every constant `c : Nat`, there exists a language `L ∈ InNEXP` that does not lie in
`InPNPAdvice (fun n => n ^ c) (fun n => n ^ c)` (`P^{NP[n^c]} / n^c`).
Proved completely unconditionally over `BFS09Prog`. -/
theorem bfs09_nexp_not_in_pnp_bounded_queries_poly_advice (c : Nat) :
    ∃ L : Word → Bool, InNEXP L ∧
      ¬ InPNPAdvice (fun n => n ^ c) (fun n => n ^ c) L := by
  exact Classical.byContradiction fun h => by
    have hall : ∀ L : Word → Bool, InNEXP L → InPNPAdvice (fun n => n ^ c) (fun n => n ^ c) L :=
      fun L hL => Classical.byContradiction fun hnot => h ⟨L, hL, hnot⟩
    rcases inPNPAdvice_subset_inDTIMEAdvice_exp (hall univNELang univNELang_in_NEXP) with
      ⟨C, D, hD, huniv⟩
    let E := c + 1
    have hE : 1 ≤ E := by omega
    let k := max (E * D) (E * max c 1)
    let L := dtimeAdviceDiagLang (.expPow (k + 1)) (.shiftedPow (k + 1))
    have hL_NEXP : InNEXP L :=
      inEXP_implies_inNEXP ⟨k + 3, dtimeAdviceDiagLang_in_dtime (k + 1) (by omega)⟩
    rcases inPNPAdvice_subset_inNEAdvice (hall L hL_NEXP) with ⟨B, hL_NEadv⟩
    rcases inNEAdvice_collapse_of_univNE_in_dtime hD hE huniv hL_NEadv with ⟨K, hK⟩
    have hmono : InDTIMEAdvice (fun n => 2 ^ (K * (n + 2) ^ k)) (fun n => K * (n + 2) ^ k) L :=
      inDTIMEAdvice_mono
        (fun n => Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))))
        (fun n => Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
        hK
    exact dtimeAdviceDiagLang_not_in_dtimeAdvice_const k K hmono

/-! ## Section 5: `MAEXP` Advice Lower Bounds (BFS09 Main Theorem 2) -/

/-- Unconditional corollary: `MAEXP ⊄ NP / n^c` for every constant `c : Nat`. -/
theorem bfs09_maexp_not_in_np_poly_advice (c : Nat) :
    ∃ L : Word → Bool, InMAEXP L ∧ ¬ InNPAdvice (fun n => n ^ c) L := by
  rcases bfs09_nexp_not_in_np_poly_advice c with ⟨L, hN, hnot⟩
  exact ⟨L, inNEXP_implies_inMAEXP hN, hnot⟩

/-- Unconditional corollary: `MAEXP ⊄ P^{NP[n^c]} / n^c` for every constant `c : Nat`. -/
theorem bfs09_maexp_not_in_pnp_poly_advice (c : Nat) :
    ∃ L : Word → Bool, InMAEXP L ∧
      ¬ InPNPAdvice (fun n => n ^ c) (fun n => n ^ c) L := by
  rcases bfs09_nexp_not_in_pnp_bounded_queries_poly_advice c with ⟨L, hN, hnot⟩
  exact ⟨L, inNEXP_implies_inMAEXP hN, hnot⟩

/-- Explicit collapse bridge `ExpToMACollapse` capturing the Babai–Fortnow–Lund /
Buhrman–Fortnow–Thierauf consequence used in BFS09 Theorem 2: if `EXP ⊆ MA / n^c`, then
every language in `InMAEXP` collapses to `InNPAdvice (· ^ c)` (via PRG/derandomization of `MA`
from hard `EXP` / BFL collapse `EXP = MA`, or equivalently via `MA = NP` on the collapsed side),
OR every language in `InDTIME (2^{(n+2)^k})` collapses uniformly into a fixed `InDTIMEAdvice`
level once `MAEXP ⊆ MA / n^c`. -/
structure ExpToMACollapse (c : Nat) : Prop where
  -- If `EXP ⊆ MA / n^c` and `MAEXP ⊆ MA / n^c`, then `NEXP ⊆ NP / n^c` OR a fixed exponential
  -- deterministic level absorbs all of `EXP` (via BFL/BFT collapse `EXP = MA` + translational
  -- padding `EE ⊆ MAEXP ⊆ MA / n^c ⊆ DTIME(2^{O(n^d)}) / n^c`).
  collapse_of_exp_and_maexp_in_ma :
    (∀ L : Word → Bool, InEXP L → InMAAdvice (fun n => n ^ c) L) →
    (∀ L : Word → Bool, InMAEXP L → InMAAdvice (fun n => n ^ c) L) →
    (∀ L : Word → Bool, InNEXP L → InNPAdvice (fun n => n ^ c) L) ∨
    (∃ d : Nat, 1 ≤ d ∧ ∀ L : Word → Bool, InEXP L →
      InDTIMEAdvice (fun n => 2 ^ ((n + 2) ^ d)) (fun n => (n + 2) ^ d) L)

/-- **BFS09 Main Theorem 2 (`bfs09_maexp_not_in_ma_poly_advice`):**
For every constant `c : Nat`, given the explicit BFL/BFT collapse bridge `ExpToMACollapse c`,
there exists a language `L ∈ InMAEXP` outside `InMAAdvice (fun n => n ^ c)`.
The win-win splits on whether `EXP ⊆ MA / n^c`:
- If `EXP ⊄ MA / n^c`, then `MAEXP ⊄ MA / n^c` unconditionally via `InEXP ⊆ InMAEXP`.
- If `EXP ⊆ MA / n^c`, then `MAEXP ⊆ MA / n^c` triggers `ExpToMACollapse c`, contradicting
  either `bfs09_nexp_not_in_np_poly_advice c` or `bfs09_dtime_advice_hierarchy d`. -/
theorem bfs09_maexp_not_in_ma_poly_advice (c : Nat) (hBridge : ExpToMACollapse c) :
    ∃ L : Word → Bool, InMAEXP L ∧ ¬ InMAAdvice (fun n => n ^ c) L := by
  exact Classical.byContradiction fun h => by
    have hMAEXP : ∀ L : Word → Bool, InMAEXP L → InMAAdvice (fun n => n ^ c) L :=
      fun L hL => Classical.byContradiction fun hnot => h ⟨L, hL, hnot⟩
    have hEXP : ∀ L : Word → Bool, InEXP L → InMAAdvice (fun n => n ^ c) L :=
      fun L hL => hMAEXP L (inEXP_implies_inMAEXP hL)
    rcases hBridge.collapse_of_exp_and_maexp_in_ma hEXP hMAEXP with hNEXP | ⟨d, hd, hD⟩
    · rcases bfs09_nexp_not_in_np_poly_advice c with ⟨L, hL, hnot⟩
      exact hnot (hNEXP L hL)
    · rcases bfs09_dtime_advice_hierarchy d hd with ⟨L, hL, hnot⟩
      exact hnot (hD L ⟨d + 2, hL⟩)

/-- Unconditional win-win disjunction for `MAEXP` vs. `MA / n^c` (zero external collapse hypotheses):
either `EXP ⊄ MA / n^c` (so `MAEXP ⊄ MA / n^c` directly), OR `EXP ⊆ MA / n^c`. -/
theorem bfs09_maexp_win_win_split (c : Nat) :
    (∃ L : Word → Bool, InMAEXP L ∧ ¬ InMAAdvice (fun n => n ^ c) L) ∨
    (∀ L : Word → Bool, InEXP L → InMAAdvice (fun n => n ^ c) L) := by
  by_cases hEXP : ∀ L : Word → Bool, InEXP L → InMAAdvice (fun n => n ^ c) L
  · exact Or.inr hEXP
  · left
    exact Classical.byContradiction fun hnot =>
      hEXP fun L hL => Classical.byContradiction fun hno =>
        hnot ⟨L, inEXP_implies_inMAEXP hL, hno⟩

end PNP.BFS09NExpAndMAExpAdviceLBCore
