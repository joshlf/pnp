/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneSequentMLKCore
import PNP.BatcherMonotoneThresholdProofs
import PNP.MEFMonotoneThresholdCircuits
import PNP.AGPMonotoneSimulationOfLK
import PNP.BussFregePHPPolyProof
import PNP.MonotoneKWAndRazborovBarrier
import PNP.MonotoneNCHierarchySeparations
import PNP.IntuitionisticVsClassicalFregeSeparation

/-!
# Monotone vs. Non-Monotone Propositional Proof Complexity Atlas

This module synthesizes the consequences of the Atserias–Galesi–Pudlák monotone simulation
theorems (*J. Comput. System Sci.* 65(4):626–638, 2002,
`doi:10.1016/S0022-0000(02)00020-X`; preliminary *CCC 2001* / *ECCC* TR00-087) and places them
in direct quantitative contrast with monotone circuit lower bounds, monotone complexity-class
separations, and intuitionistic proof lower bounds:

1. **Concrete Upper Bounds for the Monotone Pigeonhole Principle (`phpMonotoneSequent n`):**
   - `php_buss_lk_poly_proof`: compiles Buss's polynomial Frege refutation of `phpCNF n`
     (`BussFregePHP.buss_frege_php_poly_proof`) into a pure polynomial-size classical `LKProof`
     of the purely monotone sequent `(phpMonotoneSequent n).toClassical`.
   - `php_mlk_quasipoly_proof`: applying `lk_quasipoly_simulated_by_mlk_log2`, yields a pure
     negation-free `MLKProof (phpMonotoneSequent n)` with polynomial line count and
     quasi-polynomial symbol size `(n + 2) ^ O(log (n + 2))`.
   - `php_mef_poly_proof`: applying `ef_poly_simulated_by_mef`, yields a pure negation-free
     `MEFProof (phpMonotoneSequent n)` with strictly polynomial symbol size `C * (n + 2) ^ K`.
2. **Exact Monotone-vs-Non-Monotone Lower-Bound Barrier Equivalences:**
   - `mlk_superquasipoly_lb_iff_lk_superquasipoly_lb`: on any family of monotone sequents with
     polynomially many variables, super-quasipolynomial lower bounds for negation-free `MLK` are
     equivalent to super-quasipolynomial lower bounds for unrestricted classical `LK` (`Frege`).
   - `mef_superpoly_lb_iff_ef_superpoly_lb`: super-polynomial lower bounds for negation-free
     `MEF` are equivalent to super-polynomial lower bounds for unrestricted classical `EF`.
3. **Master Grand Atlas (`atserias_galesi_pudlak_mlk_grand_atlas`):**
   - Unifies the AGP simulations, concrete `PHP_n` upper bounds, and barrier equivalences with
     Razborov–Alon–Boppana monotone circuit lower bounds (`MonotoneKWAndRazborovBarrier`),
     `mNC ⊊ mP` (`MonotoneNCHierarchySeparations`), and the exponential separation between
     intuitionistic and classical Frege (`IntuitionisticVsClassicalFregeSeparation`).
-/

namespace PNP.MonotoneVsNonMonotoneProofsAtlas

open PNP.MonotoneSequentMLK
open PNP.BatcherMonotoneThreshold
open PNP.MEFMonotoneThreshold
open PNP.AGPMonotoneSimulation
open PNP.PigeonholeTreeResolution
open PNP.AC02FregeWRPBarrier
open PNP.BussFregePHP

/-! ## Section 1: Discharging CNF Hypotheses & Buss's Polynomial `LK` Proof of `phpMonotoneSequent n` -/

/-- Helper: shift a classical sequent by appending context `(Γ₀, Δ₀)` on the right of both sides. -/
def shiftCtx (S₀ Q : ClassicalSequent) : ClassicalSequent :=
  ⟨Q.lhs ++ S₀.lhs, Q.rhs ++ S₀.rhs⟩

/-- Size bound for `shiftCtx`. -/
theorem size_shiftCtx (S₀ Q : ClassicalSequent) :
    (shiftCtx S₀ Q).size + 1 = Q.size + S₀.size := by
  have hL : ∀ xs ys : List ClassicalForm,
      ClassicalForm.listSize (xs ++ ys) = ClassicalForm.listSize xs + ClassicalForm.listSize ys := by
    intro xs ys
    induction xs with
    | nil => simp [ClassicalForm.listSize]
    | cons f rs ih => simp [ClassicalForm.listSize, ih]; omega
  simp only [shiftCtx, ClassicalSequent.size, hL]
  omega

/-- Helper: lift one valid `LKStep` into `LKDerives` under context `S₀`, discharging hypotheses
via `hHyp`. -/
private theorem lkStep_discharge_ctx {lhyps prev : List ClassicalSequent}
    {avail : List ClassicalSequent} {S₀ : ClassicalSequent} {Smax w sHyp : Nat}
    (hHyp : ∀ H ∈ lhyps, LKDerives [] avail w (shiftCtx S₀ H) sHyp)
    (hprev_av : ∀ Q ∈ prev, shiftCtx S₀ Q ∈ avail)
    (s : LKStep) (hval : s.isValid lhyps prev = true)
    (hs_sz : s.sequent.size ≤ Smax) (hw : Smax + S₀.size + 4 ≤ w) :
    LKDerives [] avail w (shiftCtx S₀ s.sequent) (sHyp + 2) := by
  have hsh : (shiftCtx S₀ s.sequent).size ≤ w := by
    have := size_shiftCtx S₀ s.sequent; omega
  cases s with
  | hyp H =>
      have hm : H ∈ lhyps := of_decide_eq_true hval
      exact (hHyp H hm).mono (Nat.le_refl _) (by omega)
  | ax φ =>
      have hax := LKDerives.ax (hyps := []) (avail := avail) (w := w) φ (by
        simp only [LKStep.sequent] at hs_sz; omega)
      exact (LKDerives.struct (Γ' := φ :: S₀.lhs) (Δ' := φ :: S₀.rhs) hax
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | botL =>
      have hbot := LKDerives.botL (hyps := []) (avail := avail) (w := w)
        (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
      exact (LKDerives.struct (Γ' := .bot :: S₀.lhs) (Δ' := S₀.rhs) hbot
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun _ h => nomatch h)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | topR =>
      have htop := LKDerives.topR (hyps := []) (avail := avail) (w := w)
        (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
      exact (LKDerives.struct (Γ' := S₀.lhs) (Δ' := .top :: S₀.rhs) htop
        (fun _ h => nomatch h)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | struct i Γ' Δ' =>
      dsimp only [LKStep.isValid] at hval
      cases hi : prev[i]? with
      | none => rw [hi] at hval; cases hval
      | some Q =>
          rw [hi, Bool.and_eq_true] at hval
          have hQav := hprev_av Q (List.mem_of_getElem? hi)
          have hsubL := (listSubset_eq_true_iff Q.lhs Γ').mp hval.1
          have hsubR := (listSubset_eq_true_iff Q.rhs Δ').mp hval.2
          exact (LKDerives.struct (Γ' := Γ' ++ S₀.lhs) (Δ' := Δ' ++ S₀.rhs)
            (LKDerives.of_mem (hyps := []) (w := w) hQav)
            (fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact List.mem_append_left _ (hsubL x h1)
              · exact List.mem_append_right _ h2)
            (fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact List.mem_append_left _ (hsubR x h1)
              · exact List.mem_append_right _ h2)
            (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | andL1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hval
      have hQav := hprev_av _ (List.mem_of_getElem? hi)
      exact (LKDerives.andL1 (ψ := ψ) (LKDerives.of_mem (hyps := []) (w := w) hQav)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | andL2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨ψ :: Γ, Δ⟩ := of_decide_eq_true hval
      have hQav := hprev_av _ (List.mem_of_getElem? hi)
      exact (LKDerives.andL2 (φ := φ) (LKDerives.of_mem (hyps := []) (w := w) hQav)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | andR i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have h1av := hprev_av _ (List.mem_of_getElem? hval.1)
      have h2av := hprev_av _ (List.mem_of_getElem? hval.2)
      exact (LKDerives.andR (LKDerives.of_mem (hyps := []) (w := w) h1av)
        (LKDerives.of_mem (hyps := []) (w := w) h2av)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | orL i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have h1av := hprev_av _ (List.mem_of_getElem? hval.1)
      have h2av := hprev_av _ (List.mem_of_getElem? hval.2)
      exact (LKDerives.orL (LKDerives.of_mem (hyps := []) (w := w) h1av)
        (LKDerives.of_mem (hyps := []) (w := w) h2av)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | orR1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hval
      have hQav := hprev_av _ (List.mem_of_getElem? hi)
      exact (LKDerives.orR1 (ψ := ψ) (LKDerives.of_mem (hyps := []) (w := w) hQav)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | orR2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, ψ :: Δ⟩ := of_decide_eq_true hval
      have hQav := hprev_av _ (List.mem_of_getElem? hi)
      exact (LKDerives.orR2 (φ := φ) (LKDerives.of_mem (hyps := []) (w := w) hQav)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | negL i φ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hval
      have hQav := hprev_av _ (List.mem_of_getElem? hi)
      exact (LKDerives.negL (LKDerives.of_mem (hyps := []) (w := w) hQav)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | negR i φ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hval
      have hQav := hprev_av _ (List.mem_of_getElem? hi)
      exact (LKDerives.negR (LKDerives.of_mem (hyps := []) (w := w) hQav)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)
  | cut i j φ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have h1av := hprev_av _ (List.mem_of_getElem? hval.1)
      have h2av := hprev_av _ (List.mem_of_getElem? hval.2)
      exact (LKDerives.cut φ (LKDerives.of_mem (hyps := []) (w := w) h1av)
        (LKDerives.of_mem (hyps := []) (w := w) h2av)
        (by simpa [shiftCtx, LKStep.sequent] using hsh)).mono (Nat.le_refl _) (by omega)

/-- Clean prefix-preserving hypothesis discharge for `LK` refutations (`lkDeriv_discharge_to_proof`):
given `π : LKDeriv lhyps ⟨[], []⟩` and derivations of every `shiftCtx S₀ H` (`H ∈ lhyps`) in
`≤ sHyp` lines and width `≤ w`, produces a pure `LKProof S₀` with explicit line and symbol-size
bounds. -/
theorem lkDeriv_discharge_to_proof {lhyps : List ClassicalSequent} {S₀ : ClassicalSequent}
    {w sHyp : Nat} (π : LKDeriv lhyps ⟨[], []⟩)
    (hHyp : ∀ H ∈ lhyps, LKDerives [] [] w (shiftCtx S₀ H) sHyp)
    (hw : π.symbolSize + S₀.size + 4 ≤ w) :
    ∃ π' : LKProof S₀,
      π'.lineCount ≤ π.lineCount * (sHyp + 2) + 1 ∧
      π'.symbolSize ≤ (π.lineCount * (sHyp + 2) + 1) * w + 1 := by
  have hfold : ∀ (prev : List ClassicalSequent) (ss : List LKStep) (b : LKBuilder []),
      (∀ Q ∈ prev, shiftCtx S₀ Q ∈ b.trace) →
      lkStepsValid lhyps prev ss = true →
      (∀ Q ∈ lkRun prev ss, Q.size ≤ π.symbolSize) →
      ∃ b' : LKBuilder [],
        (∀ Q ∈ lkRun prev ss, shiftCtx S₀ Q ∈ b'.trace) ∧
        b'.steps.length ≤ b.steps.length + ss.length * (sHyp + 2) ∧
        (∃ extra : List LKStep, b'.steps = b.steps ++ extra) ∧
        (∀ k, b.steps.length ≤ k → k < b'.steps.length →
          (b'.trace.getD k ⟨[], []⟩).size ≤ w) := by
    intro prev ss
    induction ss generalizing prev with
    | nil =>
        intro b hprev _ _
        exact ⟨b, by simpa [lkRun] using hprev, by simp, ⟨[], by simp⟩,
          fun _ hk1 hk2 => by omega⟩
    | cons s rest ih =>
        intro b hprev hval hsz
        simp only [lkStepsValid, Bool.and_eq_true] at hval
        have hs_mem : s.sequent ∈ lkRun prev (s :: rest) := by
          rw [lkRun_eq_append_map]; exact List.mem_append_right _ List.mem_cons_self
        have h1 := lkStep_discharge_ctx (lhyps := lhyps) (prev := prev)
          (avail := prev.map (shiftCtx S₀)) (S₀ := S₀) (Smax := π.symbolSize) (w := w)
          (sHyp := sHyp)
          (fun H hH => (hHyp H hH).mono_avail (fun _ hx => nomatch hx))
          (fun Q hQ => List.mem_map_of_mem hQ)
          s hval.1 (hsz s.sequent hs_mem) hw
        obtain ⟨b1, hm1, hl1, hp1, hs1⟩ := h1 b (fun T hT => by
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hT
          exact hprev Q hQ)
        have hprev1 : ∀ Q ∈ prev ++ [s.sequent], shiftCtx S₀ Q ∈ b1.trace := by
          intro Q hQ
          rcases List.mem_append.mp hQ with hQ1 | hQ2
          · rcases hp1 with ⟨e1, he1⟩
            have hold := hprev Q hQ1
            rw [LKBuilder.trace, he1, lkRun_eq_append_map, List.nil_append, List.map_append]
            rw [LKBuilder.trace, lkRun_eq_append_map, List.nil_append] at hold
            exact List.mem_append_left _ hold
          · rw [List.mem_singleton.mp hQ2]; exact hm1
        obtain ⟨b2, hm2, hl2, hp2, hs2⟩ := ih (prev ++ [s.sequent]) b1 hprev1 hval.2
          (by simpa [lkRun] using hsz)
        refine ⟨b2, by simpa [lkRun] using hm2, ?_, ?_, fun k hk1 hk2 => ?_⟩
        · simp only [List.length_cons]
          have hmul : (rest.length + 1) * (sHyp + 2) = (sHyp + 2) + rest.length * (sHyp + 2) := by
            ring
          omega
        · rcases hp1 with ⟨e1, he1⟩
          rcases hp2 with ⟨e2, he2⟩
          exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
        · by_cases hlt : k < b1.steps.length
          · rcases hp2 with ⟨e2, he2⟩
            have hget : b2.trace.getD k ⟨[], []⟩ = b1.trace.getD k ⟨[], []⟩ := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
              have htr : b2.trace = b1.trace ++ e2.map LKStep.sequent := by
                simp only [LKBuilder.trace, he2, lkRun_eq_append_map, List.nil_append,
                  List.map_append]
              rw [htr, List.getElem?_append_left (by simp [hlt])]
            rw [hget]
            exact hs1 k hk1 hlt
          · exact hs2 k (by omega) hk2
  have hder : LKDerives [] [] w S₀ (π.lineCount * (sHyp + 2)) := by
    intro b _
    obtain ⟨b', hm', hl', hp', hs'⟩ := hfold [] π.steps b (fun _ h => nomatch h) π.valid
      (lkDeriv_mem_size_le π)
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (lkRun [] π.steps).length := by
      rw [lkRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
    have hmem_nil : (⟨[], []⟩ : ClassicalSequent) ∈ lkRun [] π.steps := by
      have hm : (lkRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈ lkRun [] π.steps := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      rwa [π.last_eq] at hm
    have hS0 : shiftCtx S₀ ⟨[], []⟩ = S₀ := by cases S₀; rfl
    have hm_S0 : S₀ ∈ b'.trace := by rw [← hS0]; exact hm' ⟨[], []⟩ hmem_nil
    exact ⟨b', hm_S0, hl', hp', hs'⟩
  exact hder.toLKDeriv (by omega)

/-- Helper: derive `bigOr(vs).toClassical ⊢ orListToClassical(vs)` in `4 * vs.length + 2` `LK`
steps (bridging `phpRowMono` to `clauseToAC02 (phpTotalityClause n i)`). -/
private theorem lk_bigOr_to_orList {N w : Nat} {avail : List ClassicalSequent} :
    ∀ (vs : List (Fin N)),
      4 * vs.length + 8 ≤ w →
      LKDerives [] avail w
        ⟨[(MonoForm.bigOr (vs.map fun v => .var v.val)).toClassical],
         [ac02ToClassical.orListToClassical (vs.map AC02Formula.var)]⟩
        (4 * vs.length + 2)
  | [], hw => by
      have hbot := LKDerives.botL (hyps := []) (avail := avail) (w := w)
        (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
      exact (LKDerives.struct (Γ' := [.bot]) (Δ' := [.bot]) hbot
        (fun x hx => hx) (fun _ h => nomatch h)
        (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)).mono
        (Nat.le_refl _) (by omega)
  | [v], hw => by
      have hax := LKDerives.ax (hyps := []) (avail := avail) (w := w) (.var v.val)
        (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
      have hor := LKDerives.orR1 (ψ := .bot) hax
        (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
      simpa [MonoForm.bigOr, MonoForm.toClassical, ac02ToClassical.orListToClassical,
        ac02ToClassical] using hor.mono (Nat.le_refl _) (by omega)
  | v :: v' :: rest, hw => by
      have hsz_big : ∀ (xs : List (Fin N)),
          ((MonoForm.bigOr (xs.map fun u => .var u.val)).toClassical).size ≤ 2 * xs.length + 1 := by
        intro xs
        induction xs with
        | nil => simp [MonoForm.bigOr, MonoForm.toClassical, ClassicalForm.size]
        | cons a bs ihb =>
            cases bs with
            | nil => simp [MonoForm.bigOr, MonoForm.toClassical, ClassicalForm.size]
            | cons b cs =>
                have hsub := ihb
                simp only [List.map_cons, MonoForm.bigOr, MonoForm.toClassical,
                  ClassicalForm.size, List.length_cons] at hsub ⊢
                omega
      have hsz_or : ∀ (xs : List (Fin N)),
          (ac02ToClassical.orListToClassical (xs.map AC02Formula.var)).size ≤ 2 * xs.length + 1 := by
        intro xs
        induction xs with
        | nil => simp [ac02ToClassical.orListToClassical, ClassicalForm.size]
        | cons a bs ihb =>
            simp only [List.map_cons, ac02ToClassical.orListToClassical, ac02ToClassical,
              ClassicalForm.size, List.length_cons] at ihb ⊢
            omega
      have h1 := hsz_big (v' :: rest)
      have h2 := hsz_or (v' :: rest)
      have hax := LKDerives.ax (hyps := []) (avail := avail) (w := w) (.var v.val)
        (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
      have hL := LKDerives.orR1 (ψ := ac02ToClassical.orListToClassical ((v' :: rest).map AC02Formula.var))
        hax (by simp only [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size,
              List.length_cons] at h2 hw ⊢; omega)
      have ih := lk_bigOr_to_orList (w := w) (avail := avail) (v' :: rest)
        (by simp only [List.length_cons] at hw ⊢; omega)
      have hR := LKDerives.orR2 (φ := .var v.val) ih
        (by simp only [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size,
              List.length_cons] at h1 h2 hw ⊢; omega)
      have horL := LKDerives.orL hL hR
        (by simp only [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size,
              List.length_cons] at h1 h2 hw ⊢; omega)
      simpa [List.map_cons, MonoForm.bigOr, MonoForm.toClassical,
        ac02ToClassical.orListToClassical, ac02ToClassical] using
        horL.mono (Nat.le_refl _) (by simp only [List.length_cons]; omega)

/-- Helper: derive `⊢ ¬v₁ ∨ (¬v₂ ∨ ⊥), v₁ ∧ v₂` in `12` `LK` steps (bridging
`phpHoleCollisionMono` to `clauseToAC02 (phpInjectivityClause n i₁ i₂ j)`). -/
private theorem lk_inj_clause_from_collision {w : Nat} {avail : List ClassicalSequent}
    (v₁ v₂ : Nat) (hw : 24 ≤ w) :
    LKDerives [] avail w
      ⟨[], [ClassicalForm.or (.neg (.var v₁)) (ClassicalForm.or (.neg (.var v₂)) .bot),
            ClassicalForm.and (.var v₁) (.var v₂)]⟩ 12 := by
  have h1 := LKDerives.ax (hyps := []) (avail := avail) (w := w) (.var v₁)
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  have h2 := LKDerives.ax (hyps := []) (avail := avail) (w := w) (.var v₂)
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  have h1w := LKDerives.struct (Γ' := [.var v₁, .var v₂]) (Δ' := [.var v₁]) h1
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
    (fun x hx => hx)
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  have h2w := LKDerives.struct (Γ' := [.var v₁, .var v₂]) (Δ' := [.var v₂]) h2
    (fun x hx => by
      rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun x hx => hx)
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  have hand := LKDerives.andR h1w h2w
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  have hneg1 := LKDerives.negR hand
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  have hneg2 := LKDerives.negR hneg1
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  have hor2 := LKDerives.orR1 (ψ := .bot) hneg2
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  have hor2' := LKDerives.orR2 (φ := .neg (.var v₁)) hor2
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  -- Swap `¬v₁` to head of RHS, apply `orR1` to absorb `¬v₁` into `¬v₁ ∨ (¬v₂ ∨ ⊥)`, then contract!
  have hsw := LKDerives.struct (Γ' := [])
    (Δ' := [.neg (.var v₁),
            ClassicalForm.or (.neg (.var v₁)) (ClassicalForm.or (.neg (.var v₂)) .bot),
            ClassicalForm.and (.var v₁) (.var v₂)]) hor2'
    (fun _ h => nomatch h)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp hx2]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  have hor1 := LKDerives.orR1 (ψ := ClassicalForm.or (.neg (.var v₂)) .bot) hsw
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  have hfin := LKDerives.struct (Γ' := [])
    (Δ' := [ClassicalForm.or (.neg (.var v₁)) (ClassicalForm.or (.neg (.var v₂)) .bot),
            ClassicalForm.and (.var v₁) (.var v₂)]) hor1
    (fun _ h => nomatch h)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by simp [ClassicalSequent.size, ClassicalForm.listSize, ClassicalForm.size]; omega)
  exact hfin.mono (Nat.le_refl _) (by omega)

/-- Size bound for `phpMonotoneSequent n`: `(phpMonotoneSequent n).size ≤ 16 * (n + 2) ^ 3`. -/
theorem size_phpMonotoneSequent_le (n : Nat) :
    (phpMonotoneSequent n).size ≤ 16 * (n + 2) ^ 3 := by
  have hrow : ∀ i : Fin (n + 1), (phpRowMono n i).size ≤ 2 * n + 1 := by
    intro i
    unfold phpRowMono
    have hgen : ∀ (xs : List (Fin n)),
        (MonoForm.bigOr (xs.map fun j => .var (phpVar n i j).val)).size ≤ 2 * xs.length + 1 := by
      intro xs
      induction xs with
      | nil => simp [MonoForm.bigOr, MonoForm.size]
      | cons a bs ih =>
          cases bs with
          | nil => simp [MonoForm.bigOr, MonoForm.size]
          | cons b cs =>
              simp only [List.map_cons, MonoForm.bigOr, MonoForm.size, List.length_cons] at ih ⊢
              omega
    simpa [List.length_finRange] using hgen (List.finRange n)
  have hlist_bnd : ∀ (fs : List MonoForm) (B : Nat),
      (∀ φ ∈ fs, φ.size ≤ B) → MonoForm.listSize fs ≤ fs.length * B := by
    intro fs B hB
    induction fs with
    | nil => simp [MonoForm.listSize]
    | cons φ rest ih =>
        simp only [MonoForm.listSize, List.length_cons]
        have h1 := hB φ List.mem_cons_self
        have h2 := ih (fun ψ hψ => hB ψ (List.mem_cons_of_mem _ hψ))
        have hmul : (rest.length + 1) * B = B + rest.length * B := by ring
        omega
  have hlhs : MonoForm.listSize (phpMonotoneSequent n).lhs ≤ (n + 1) * (2 * n + 1) := by
    have h1 := hlist_bnd (phpMonotoneSequent n).lhs (2 * n + 1) (fun φ hφ => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ; exact hrow i)
    simpa [phpMonotoneSequent] using h1
  have hrhs_len : (phpMonotoneSequent n).rhs.length ≤ (n + 1) * ((n + 1) * n) := by
    dsimp only [phpMonotoneSequent]
    have hfm : ∀ {α β : Type} (xs : List α) (f : α → List β) (B : Nat),
        (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := by
      intro α β xs f B hB
      induction xs with
      | nil => simp
      | cons a rs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hB a List.mem_cons_self
          have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
          have hmul : (rs.length + 1) * B = B + rs.length * B := by ring
          omega
    refine Nat.le_trans (hfm _ _ ((n + 1) * n) fun i₁ _ => ?_) (by simp)
    refine Nat.le_trans (hfm _ _ n fun i₂ _ => by simp) ?_
    have hfilt : ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).length ≤ n + 1 :=
      Nat.le_trans (List.length_filter_le _ _) (by simp)
    exact Nat.mul_le_mul_right n hfilt
  have hrhs : MonoForm.listSize (phpMonotoneSequent n).rhs ≤ (n + 1) * ((n + 1) * n) * 3 := by
    have h1 := hlist_bnd (phpMonotoneSequent n).rhs 3 (fun φ hφ => by
      dsimp only [phpMonotoneSequent] at hφ
      obtain ⟨i₁, _, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨i₂, _, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
      simp [phpHoleCollisionMono, MonoForm.size])
    exact Nat.le_trans h1 (Nat.mul_le_mul_right 3 hrhs_len)
  simp only [MonoSequent.size]
  have hexp : (n + 1) * (2 * n + 1) + (n + 1) * ((n + 1) * n) * 3 + 1 ≤ 16 * (n + 2) ^ 3 := by
    have h1 : 16 * (n + 2) ^ 3 = 16 * n ^ 3 + 96 * n ^ 2 + 192 * n + 128 := by ring
    have h2 : (n + 1) * (2 * n + 1) + (n + 1) * ((n + 1) * n) * 3 + 1 =
        3 * n ^ 3 + 8 * n ^ 2 + 6 * n + 2 := by ring
    omega
  omega

/-- **Buss's Polynomial `LK` Proof of the Monotone Pigeonhole Principle (`php_buss_lk_poly_proof`):**
combining Buss's polynomial Frege refutation (`BussFregePHP.buss_frege_php_poly_proof`),
`pkFrege_to_lk`, and hypothesis discharging from `phpMonotoneSequent n` produces a pure
hypothesis-free classical `LKProof (phpMonotoneSequent n).toClassical` of strictly polynomial
symbol size! -/
theorem php_buss_lk_poly_proof :
    ∃ C K : Nat, ∀ n : Nat,
      ∃ π : LKProof (phpMonotoneSequent n).toClassical,
        π.symbolSize ≤ C * (n + 2) ^ K := by
  refine ⟨1, 230, fun n => ?_⟩
  obtain ⟨p₀, hp₀⟩ := buss_frege_php_poly_proof n
  obtain ⟨p₁, hp₁_lines, hp₁_sz⟩ := pkFrege_to_lk p₀
  let p₁' : LKDeriv (cnfToClassicalHyps (phpCNF n)) ⟨[], []⟩ := p₁
  have hp₁_lines' : p₁'.lineCount ≤ 3 * p₀.symbolSize + 1 := hp₁_lines
  have hp₁_sz' : p₁'.symbolSize ≤ (3 * p₀.symbolSize + 1) * (2 * p₀.symbolSize + 4) + 1 := hp₁_sz
  set S₀ := (phpMonotoneSequent n).toClassical
  have hS₀_sz : S₀.size ≤ 16 * (n + 2) ^ 3 := by
    dsimp only [S₀]; rw [ClassicalSequent.size_toClassical]; exact size_phpMonotoneSequent_le n
  set w := p₁'.symbolSize + S₀.size + 4 * n + 32
  have hHyp : ∀ H ∈ cnfToClassicalHyps (phpCNF n),
      LKDerives [] [] w (shiftCtx S₀ H) (4 * n + 14) := by
    intro H hH
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hH
    unfold phpCNF at hc
    rcases List.mem_append.mp hc with htot | hinj
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp htot
      have hrow_mem : (phpRowMono n i).toClassical ∈ S₀.lhs := by
        dsimp only [S₀, MonoSequent.toClassical, phpMonotoneSequent]
        exact List.mem_map_of_mem (List.mem_map_of_mem hi)
      have hcl_eq : ac02ToClassical (clauseToAC02 (phpTotalityClause n i)) =
          ac02ToClassical.orListToClassical ((List.finRange n).map fun j => .var (phpVar n i j)) := by
        simp only [clauseToAC02, phpTotalityClause, List.map_map, ac02ToClassical]
        rfl
      have hbig := lk_bigOr_to_orList (N := (n + 1) * n) (w := w) (avail := [])
        ((List.finRange n).map fun j => phpVar n i j) (by simp [w]; omega)
      have hbig_eq1 : MonoForm.bigOr
          (((List.finRange n).map fun j => phpVar n i j).map fun v => MonoForm.var v.val) =
          phpRowMono n i := by
        simp only [phpRowMono, List.map_map]
        rfl
      have hbig_eq2 : ((List.finRange n).map fun j => phpVar n i j).map AC02Formula.var =
          (List.finRange n).map fun j => .var (phpVar n i j) := by
        simp [List.map_map]
      rw [hbig_eq1, hbig_eq2, ← hcl_eq] at hbig
      have hcl_sz : (ac02ToClassical (clauseToAC02 (phpTotalityClause n i))).size ≤ 2 * n + 1 := by
        rw [hcl_eq]
        have hgen : ∀ (xs : List (Fin n)),
            (ac02ToClassical.orListToClassical (xs.map fun j => AC02Formula.var (phpVar n i j))).size
              ≤ 2 * xs.length + 1 := by
          intro xs; induction xs with
          | nil => simp [ac02ToClassical.orListToClassical, ClassicalForm.size]
          | cons _ rs ih =>
              simp only [List.map_cons, ac02ToClassical.orListToClassical, ac02ToClassical,
                ClassicalForm.size, List.length_cons] at ih ⊢; omega
        simpa [List.length_finRange] using hgen (List.finRange n)
      have hst := LKDerives.struct (Γ' := S₀.lhs)
        (Δ' := ac02ToClassical (clauseToAC02 (phpTotalityClause n i)) :: S₀.rhs) hbig
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact hrow_mem)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by
          dsimp only [w]
          simp only [ClassicalSequent.size, ClassicalForm.listSize]
          omega)
      simpa [shiftCtx, List.length_map, List.length_finRange] using
        hst.mono (Nat.le_refl _) (by simp only [List.length_map, List.length_finRange]; omega)
    · obtain ⟨i₁, hi₁, hc1⟩ := List.mem_flatMap.mp hinj
      obtain ⟨i₂, hi₂, hc2⟩ := List.mem_flatMap.mp hc1
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc2
      have hcol_mem : (phpHoleCollisionMono n i₁ i₂ j).toClassical ∈ S₀.rhs := by
        dsimp only [S₀, MonoSequent.toClassical, phpMonotoneSequent]
        exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨i₁, hi₁,
          List.mem_flatMap.mpr ⟨i₂, hi₂, List.mem_map.mpr ⟨j, hj, rfl⟩⟩⟩)
      have hcl_eq : ac02ToClassical (clauseToAC02 (phpInjectivityClause n i₁ i₂ j)) =
          ClassicalForm.or (.neg (.var (phpVar n i₁ j).val))
            (ClassicalForm.or (.neg (.var (phpVar n i₂ j).val)) .bot) := by
        rfl
      have hcol_eq : (phpHoleCollisionMono n i₁ i₂ j).toClassical =
          ClassicalForm.and (.var (phpVar n i₁ j).val) (.var (phpVar n i₂ j).val) := rfl
      have hder := lk_inj_clause_from_collision (w := w) (avail := [])
        (phpVar n i₁ j).val (phpVar n i₂ j).val (by omega)
      rw [← hcl_eq, ← hcol_eq] at hder
      have hst := LKDerives.struct (Γ' := S₀.lhs)
        (Δ' := ac02ToClassical (clauseToAC02 (phpInjectivityClause n i₁ i₂ j)) :: S₀.rhs) hder
        (fun _ h => nomatch h)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · rw [List.mem_singleton.mp hx']; exact List.mem_cons_of_mem _ hcol_mem)
        (by
          have hcs : (ac02ToClassical (clauseToAC02 (phpInjectivityClause n i₁ i₂ j))).size = 7 := by
            rw [hcl_eq]; rfl
          dsimp only [w]
          simp only [ClassicalSequent.size, ClassicalForm.listSize, hcs]
          omega)
      simpa [shiftCtx] using hst.mono (Nat.le_refl _) (by omega)
  obtain ⟨π', _, hπ'_sz⟩ := lkDeriv_discharge_to_proof p₁' hHyp (by dsimp only [w]; omega)
  refine ⟨π', ?_⟩
  -- Clean polynomial bound in powers of `M := n + 2`: `π'.symbolSize ≤ 1 * M ^ 230`!
  set M := n + 2
  have hM2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM_le : ∀ a b, a ≤ b → M ^ a ≤ M ^ b := fun a b hab => Nat.pow_le_pow_right hM1 hab
  have hpow2 : ∀ k, 2 ^ k ≤ M ^ k := fun k => Nat.pow_le_pow_left hM2 k
  have h0 : p₀.symbolSize ≤ M ^ 68 := by
    calc p₀.symbolSize
        ≤ 2 ^ 49 * M ^ 19 := hp₀
      _ ≤ M ^ 49 * M ^ 19 := Nat.mul_le_mul_right _ (hpow2 49)
      _ = M ^ 68 := by rw [← Nat.pow_add]
  have h4M2 : 4 ≤ M ^ 2 := by simpa using hpow2 2
  have hL1 : p₁'.lineCount ≤ M ^ 70 := by
    have h1 : 3 * p₀.symbolSize + 1 ≤ 4 * M ^ 68 := by
      have hpos : 1 ≤ M ^ 68 := Nat.pow_pos hM1
      omega
    calc p₁'.lineCount
        ≤ 3 * p₀.symbolSize + 1 := hp₁_lines'
      _ ≤ 4 * M ^ 68 := h1
      _ ≤ M ^ 2 * M ^ 68 := Nat.mul_le_mul_right _ h4M2
      _ = M ^ 70 := by rw [← Nat.pow_add]
  have hSz1 : p₁'.symbolSize ≤ M ^ 142 := by
    have h1 : 3 * p₀.symbolSize + 1 ≤ M ^ 70 := by
      have h1a : 3 * p₀.symbolSize + 1 ≤ 4 * M ^ 68 := by
        have hpos : 1 ≤ M ^ 68 := Nat.pow_pos hM1
        omega
      calc 3 * p₀.symbolSize + 1 ≤ 4 * M ^ 68 := h1a
        _ ≤ M ^ 2 * M ^ 68 := Nat.mul_le_mul_right _ h4M2
        _ = M ^ 70 := by rw [← Nat.pow_add]
    have h2 : 2 * p₀.symbolSize + 4 ≤ M ^ 71 := by
      have h8M3 : 8 ≤ M ^ 3 := by simpa using hpow2 3
      have h2a : 2 * p₀.symbolSize + 4 ≤ 8 * M ^ 68 := by
        have hpos : 1 ≤ M ^ 68 := Nat.pow_pos hM1
        omega
      calc 2 * p₀.symbolSize + 4 ≤ 8 * M ^ 68 := h2a
        _ ≤ M ^ 3 * M ^ 68 := Nat.mul_le_mul_right _ h8M3
        _ = M ^ 71 := by rw [← Nat.pow_add]
    have hmul := Nat.mul_le_mul h1 h2
    rw [← Nat.pow_add] at hmul
    change (3 * p₀.symbolSize + 1) * (2 * p₀.symbolSize + 4) ≤ M ^ 141 at hmul
    have hpos : 1 ≤ M ^ 141 := Nat.pow_pos hM1
    have h2m : M ^ 141 + 1 ≤ M ^ 142 := by
      have hstep : M ^ 142 = M ^ 1 * M ^ 141 := by rw [← Nat.pow_add]
      have h2l : 2 * M ^ 141 ≤ M ^ 1 * M ^ 141 := by
        rw [Nat.pow_one]; exact Nat.mul_le_mul_right _ hM2
      omega
    omega
  have hfac1 : p₁'.lineCount * (4 * n + 14 + 2) + 1 ≤ M ^ 76 := by
    have ha : 4 * n + 14 + 2 ≤ M ^ 5 := by
      have h16M4 : 16 ≤ M ^ 4 := by simpa using hpow2 4
      have h16 : 4 * n + 14 + 2 ≤ 16 * M := by omega
      calc 4 * n + 14 + 2 ≤ 16 * M := h16
        _ ≤ M ^ 4 * M := Nat.mul_le_mul_right M h16M4
        _ = M ^ 5 := by rw [← Nat.pow_succ]
    have hmul := Nat.mul_le_mul hL1 ha
    rw [← Nat.pow_add] at hmul
    change p₁'.lineCount * (4 * n + 14 + 2) ≤ M ^ 75 at hmul
    have hpos : 1 ≤ M ^ 75 := Nat.pow_pos hM1
    have h2m : M ^ 75 + 1 ≤ M ^ 76 := by
      have hstep : M ^ 76 = M ^ 1 * M ^ 75 := by rw [← Nat.pow_add]
      have h2l : 2 * M ^ 75 ≤ M ^ 1 * M ^ 75 := by
        rw [Nat.pow_one]; exact Nat.mul_le_mul_right _ hM2
      omega
    omega
  have hfac2 : w ≤ M ^ 150 := by
    dsimp only [w]
    have h64M6 : 64 ≤ M ^ 6 := by simpa using hpow2 6
    have hm3 : M ^ 3 ≤ M ^ 142 := hM_le 3 142 (by omega)
    have hm1 : M ≤ M ^ 142 := by simpa only [Nat.pow_one] using hM_le 1 142 (by omega)
    have hpos : 1 ≤ M ^ 142 := Nat.pow_pos hM1
    have hsum : p₁'.symbolSize + S₀.size + 4 * n + 32 ≤ 64 * M ^ 142 := by omega
    calc p₁'.symbolSize + S₀.size + 4 * n + 32
        ≤ 64 * M ^ 142 := hsum
      _ ≤ M ^ 6 * M ^ 142 := Nat.mul_le_mul_right _ h64M6
      _ = M ^ 148 := by rw [← Nat.pow_add]
      _ ≤ M ^ 150 := hM_le 148 150 (by omega)
  have hmul := Nat.mul_le_mul hfac1 hfac2
  rw [← Nat.pow_add] at hmul
  change (p₁'.lineCount * (4 * n + 14 + 2) + 1) * w ≤ M ^ 226 at hmul
  have hpos : 1 ≤ M ^ 226 := Nat.pow_pos hM1
  have h2m : M ^ 226 + 1 ≤ M ^ 230 := by
    have hstep : M ^ 227 = M ^ 1 * M ^ 226 := by rw [← Nat.pow_add]
    have h2l : 2 * M ^ 226 ≤ M ^ 1 * M ^ 226 := by
      rw [Nat.pow_one]; exact Nat.mul_le_mul_right _ hM2
    have h230 : M ^ 227 ≤ M ^ 230 := hM_le 227 230 (by omega)
    omega
  rw [Nat.one_mul]
  omega

/-! ## Section 2: Concrete Monotone `MLK` & `MEF` Proofs of the Pigeonhole Principle -/

/-- **Quasi-Polynomial Pure Monotone `MLK` Proofs of `PHP_n` (`php_mlk_quasipoly_proof`):**
combining Buss's polynomial `LK` proof of `phpMonotoneSequent n` with
`lk_quasipoly_simulated_by_mlk_log2` yields pure negation-free `MLK` proofs of the monotone
Pigeonhole Principle with **polynomial line count** and **quasi-polynomial symbol size**! -/
theorem php_mlk_quasipoly_proof :
    ∃ (C₁ K₁ c : Nat), ∀ n : Nat,
      ∃ π : MLKProof (phpMonotoneSequent n),
        π.lineCount ≤ C₁ * (n + 2) ^ K₁ ∧
        π.symbolSize ≤ (n + 2) ^ (c * (Nat.log2 (n + 2) + 1)) := by
  obtain ⟨C, K, hBuss⟩ := php_buss_lk_poly_proof
  refine ⟨2 ^ 15 * (C + 2) ^ 5, 5 * (K + 2), 48 * (C + K + 4), fun n => ?_⟩
  obtain ⟨πLK, hπLK⟩ := hBuss n
  obtain ⟨πMLK, hL, hSz⟩ := lk_quasipoly_simulated_by_mlk_log2 πLK
  refine ⟨πMLK, ?_, ?_⟩
  · set M := n + 2
    have hM1 : 1 ≤ M := by omega
    have hmax : (phpMonotoneSequent n).maxVarSucc ≤ M ^ 2 := by
      have h1 := phpMonotoneSequent_maxVarSucc n
      have h2 : (n + 1) * n ≤ M ^ 2 := by
        dsimp only [M]
        have : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
        have : (n + 1) * n = n ^ 2 + n := by ring
        omega
      omega
    have hbase : πLK.symbolSize + (phpMonotoneSequent n).maxVarSucc + 2 ≤ (C + 2) * M ^ (K + 2) := by
      have hmK : M ^ K ≤ M ^ (K + 2) := Nat.pow_le_pow_right hM1 (by omega)
      have hm2 : M ^ 2 ≤ M ^ (K + 2) := Nat.pow_le_pow_right hM1 (by omega)
      have h1 : 2 ≤ M ^ (K + 2) := Nat.le_trans (by omega : 2 ≤ M)
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ K + 2))
      have hC : C * M ^ K ≤ C * M ^ (K + 2) := Nat.mul_le_mul_left C hmK
      have hdist : (C + 2) * M ^ (K + 2) = C * M ^ (K + 2) + 2 * M ^ (K + 2) := by ring
      omega
    have hpow5 := Nat.pow_le_pow_left hbase 5
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow5
    have hmul := Nat.mul_le_mul_left (2 ^ 15) hpow5
    have hassoc : 2 ^ 15 * ((C + 2) ^ 5 * M ^ ((K + 2) * 5)) =
        (2 ^ 15 * (C + 2) ^ 5) * M ^ (5 * (K + 2)) := by
      rw [Nat.mul_comm (K + 2) 5, Nat.mul_assoc]
    rw [hassoc] at hmul
    exact Nat.le_trans hL hmul
  · set M := n + 2
    have hM2 : 2 ≤ M := by omega
    have hM1 : 1 ≤ M := by omega
    have hmax : (phpMonotoneSequent n).maxVarSucc ≤ M ^ 2 := by
      have h1 := phpMonotoneSequent_maxVarSucc n
      have h2 : (n + 1) * n ≤ M ^ 2 := by
        dsimp only [M]
        have : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
        have : (n + 1) * n = n ^ 2 + n := by ring
        omega
      omega
    have hbase : πLK.symbolSize + (phpMonotoneSequent n).maxVarSucc + 2 ≤ M ^ (C + K + 4) := by
      have hC2 : C + 2 ≤ 2 ^ (C + 2) := by
        have hgen : ∀ k, k ≤ 2 ^ k := fun k => Nat.le_of_lt (Nat.lt_two_pow_self)
        exact hgen (C + 2)
      have hCM : C + 2 ≤ M ^ (C + 2) := Nat.le_trans hC2 (Nat.pow_le_pow_left hM2 _)
      have hmK : M ^ K ≤ M ^ (K + 2) := Nat.pow_le_pow_right hM1 (by omega)
      have hm2 : M ^ 2 ≤ M ^ (K + 2) := Nat.pow_le_pow_right hM1 (by omega)
      have h1 : 2 ≤ M ^ (K + 2) := Nat.le_trans hM2
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ K + 2))
      have hsum : πLK.symbolSize + (phpMonotoneSequent n).maxVarSucc + 2 ≤ (C + 2) * M ^ (K + 2) := by
        have hC : C * M ^ K ≤ C * M ^ (K + 2) := Nat.mul_le_mul_left C hmK
        have hdist : (C + 2) * M ^ (K + 2) = C * M ^ (K + 2) + 2 * M ^ (K + 2) := by ring
        omega
      have hprod := Nat.mul_le_mul_right (M ^ (K + 2)) hCM
      rw [← Nat.pow_add] at hprod
      have hexp : C + 2 + (K + 2) = C + K + 4 := by omega
      rw [hexp] at hprod
      exact Nat.le_trans hsum hprod
    have hlog_le : Nat.log2 (phpMonotoneSequent n).maxVarSucc ≤ 2 * (Nat.log2 M + 1) := by
      have h1 : M < 2 ^ (Nat.log2 M + 1) := (pow2_log2_succ_bounds M).1
      have h2 : M ^ 2 < 2 ^ (2 * (Nat.log2 M + 1)) := by
        have hsq : (2 ^ (Nat.log2 M + 1)) ^ 2 = 2 ^ (2 * (Nat.log2 M + 1)) := by
          rw [← Nat.pow_mul, Nat.mul_comm]
        rw [← hsq, Nat.pow_two, Nat.pow_two]
        exact Nat.mul_lt_mul_of_lt_of_lt h1 h1
      have hlt : (phpMonotoneSequent n).maxVarSucc < 2 ^ (2 * (Nat.log2 M + 1)) :=
        Nat.lt_of_le_of_lt hmax h2
      by_cases hz : (phpMonotoneSequent n).maxVarSucc = 0
      · simp [hz]
      · exact Nat.le_of_not_lt fun hgt =>
          Nat.not_le.mpr hlt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hgt))
            ((Nat.le_log2 hz).mp (Nat.le_refl _)))
    have hexp_le : (C + K + 4) * (4 * Nat.log2 (phpMonotoneSequent n).maxVarSucc + 34) ≤
        48 * (C + K + 4) * (Nat.log2 M + 1) := by
      have ha : 4 * Nat.log2 (phpMonotoneSequent n).maxVarSucc + 34 ≤ 48 * (Nat.log2 M + 1) := by
        omega
      have hm := Nat.mul_le_mul_left (C + K + 4) ha
      have hcomm : (C + K + 4) * (48 * (Nat.log2 M + 1)) = 48 * (C + K + 4) * (Nat.log2 M + 1) := by
        ring
      omega
    calc πMLK.symbolSize
        ≤ (πLK.symbolSize + (phpMonotoneSequent n).maxVarSucc + 2) ^
            (4 * Nat.log2 (phpMonotoneSequent n).maxVarSucc + 34) := hSz
      _ ≤ (M ^ (C + K + 4)) ^ (4 * Nat.log2 (phpMonotoneSequent n).maxVarSucc + 34) :=
            Nat.pow_le_pow_left hbase _
      _ = M ^ ((C + K + 4) * (4 * Nat.log2 (phpMonotoneSequent n).maxVarSucc + 34)) := by
            rw [← Nat.pow_mul]
      _ ≤ M ^ (48 * (C + K + 4) * (Nat.log2 M + 1)) :=
            Nat.pow_le_pow_right hM1 hexp_le

/-- **Strictly Polynomial Pure Monotone `MEF` Proofs of `PHP_n` (`php_mef_poly_proof`):**
combining Buss's polynomial `LK` proof of `phpMonotoneSequent n` with `lkProof_to_efSeq` and
`ef_poly_simulated_by_mef` yields pure negation-free `MEF` proofs of the monotone Pigeonhole
Principle of **strictly polynomial symbol size**! -/
theorem php_mef_poly_proof :
    ∃ C K : Nat, ∀ n : Nat,
      ∃ π : MEFProof (phpMonotoneSequent n), π.symbolSize ≤ C * (n + 2) ^ K := by
  obtain ⟨C, K, hBuss⟩ := php_buss_lk_poly_proof
  refine ⟨2 ^ 20 * (C + 2) ^ 6, 6 * (K + 2), fun n => ?_⟩
  obtain ⟨πLK, hπLK⟩ := hBuss n
  let πEF := lkProof_to_efSeq πLK
  have hπEF_sz : πEF.symbolSize = πLK.symbolSize := by
    simp [πEF, lkProof_to_efSeq, EFSeqProof.symbolSize, LKDeriv.symbolSize, classicalExtSize]
  obtain ⟨πMEF, hSz⟩ := ef_poly_simulated_by_mef πEF
  refine ⟨πMEF, ?_⟩
  set M := n + 2
  have hM1 : 1 ≤ M := by omega
  have hmax : (phpMonotoneSequent n).maxVarSucc ≤ M ^ 2 := by
    have h1 := phpMonotoneSequent_maxVarSucc n
    have h2 : (n + 1) * n ≤ M ^ 2 := by
      dsimp only [M]
      have : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
      have : (n + 1) * n = n ^ 2 + n := by ring
      omega
    omega
  have hbase : πEF.symbolSize + (phpMonotoneSequent n).maxVarSucc + 2 ≤ (C + 2) * M ^ (K + 2) := by
    rw [hπEF_sz]
    have hmK : M ^ K ≤ M ^ (K + 2) := Nat.pow_le_pow_right hM1 (by omega)
    have hm2 : M ^ 2 ≤ M ^ (K + 2) := Nat.pow_le_pow_right hM1 (by omega)
    have h1 : 2 ≤ M ^ (K + 2) := Nat.le_trans (by omega : 2 ≤ M)
      (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ K + 2))
    have hC : C * M ^ K ≤ C * M ^ (K + 2) := Nat.mul_le_mul_left C hmK
    have hdist : (C + 2) * M ^ (K + 2) = C * M ^ (K + 2) + 2 * M ^ (K + 2) := by ring
    omega
  have hpow6 := Nat.pow_le_pow_left hbase 6
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow6
  have hmul := Nat.mul_le_mul_left (2 ^ 20) hpow6
  have hassoc : 2 ^ 20 * ((C + 2) ^ 6 * M ^ ((K + 2) * 6)) =
      (2 ^ 20 * (C + 2) ^ 6) * M ^ (6 * (K + 2)) := by
    rw [Nat.mul_comm (K + 2) 6, Nat.mul_assoc]
  rw [hassoc] at hmul
  exact Nat.le_trans hSz hmul

/-! ## Section 3: Exact Monotone-vs-Non-Monotone Lower-Bound Barrier Equivalences -/

/-- A family `F : Nat → MonoSequent` of monotone sequents has polynomially bounded variable index. -/
def PolyVarMonoFamily (F : Nat → MonoSequent) : Prop :=
  ∃ A d : Nat, ∀ n : Nat, (F n).maxVarSucc ≤ A * (n + 2) ^ d

/-- `F` admits quasi-polynomial-size classical `LK` proofs. -/
def HasQuasiPolyLK (F : Nat → MonoSequent) : Prop :=
  ∃ c : Nat, ∀ n : Nat,
    ∃ π : LKProof (F n).toClassical, π.symbolSize ≤ (n + 2) ^ (c * (Nat.log2 (n + 2) + 1))

/-- `F` admits quasi-polynomial-size pure negation-free `MLK` proofs. -/
def HasQuasiPolyMLK (F : Nat → MonoSequent) : Prop :=
  ∃ c : Nat, ∀ n : Nat,
    ∃ π : MLKProof (F n), π.symbolSize ≤ (n + 2) ^ (c * (Nat.log2 (n + 2) + 1))

/-- `F` admits polynomial-size classical `EF` (`EFSeqProof`) proofs. -/
def HasPolyEF (F : Nat → MonoSequent) : Prop :=
  ∃ C d : Nat, ∀ n : Nat,
    ∃ π : EFSeqProof (F n).toClassical, π.symbolSize ≤ C * (n + 2) ^ d

/-- `F` admits polynomial-size pure negation-free `MEF` (`MEFProof`) proofs. -/
def HasPolyMEF (F : Nat → MonoSequent) : Prop :=
  ∃ C d : Nat, ∀ n : Nat,
    ∃ π : MEFProof (F n), π.symbolSize ≤ C * (n + 2) ^ d

/-- Helper: `log2 (A * M ^ d) ≤ (A + d + 1) * (log2 M + 1)` for all `A, d, M`. -/
private theorem log2_poly_le (A d M : Nat) :
    Nat.log2 (A * M ^ d) ≤ (A + d + 1) * (Nat.log2 M + 1) := by
  have hA : A ≤ 2 ^ A := Nat.le_of_lt Nat.lt_two_pow_self
  have hMlt : M < 2 ^ (Nat.log2 M + 1) := (pow2_log2_succ_bounds M).1
  have hMd : M ^ d ≤ (2 ^ (Nat.log2 M + 1)) ^ d := Nat.pow_le_pow_left (Nat.le_of_lt hMlt) d
  rw [← Nat.pow_mul] at hMd
  have hprod : A * M ^ d < 2 ^ ((A + d + 1) * (Nat.log2 M + 1)) := by
    have h1 : A * M ^ d ≤ 2 ^ A * 2 ^ ((Nat.log2 M + 1) * d) := Nat.mul_le_mul hA hMd
    rw [← Nat.pow_add] at h1
    have h2 : A + (Nat.log2 M + 1) * d < (A + d + 1) * (Nat.log2 M + 1) := by
      have hexp : (A + d + 1) * (Nat.log2 M + 1) =
          A * (Nat.log2 M + 1) + (Nat.log2 M + 1) * d + (Nat.log2 M + 1) := by ring
      have hA1 : A ≤ A * (Nat.log2 M + 1) := Nat.le_mul_of_pos_right A (Nat.succ_pos _)
      omega
    exact Nat.lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) h2)
  by_cases hz : A * M ^ d = 0
  · simp [hz]
  · exact Nat.le_of_not_lt fun hgt =>
      Nat.not_le.mpr hprod (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hgt))
        ((Nat.le_log2 hz).mp (Nat.le_refl _)))

/-- **Exact Equivalence of Quasi-Polynomial `MLK` and `LK` (`hasQuasiPolyMLK_iff_hasQuasiPolyLK`):**
on every monotone sequent family `F` with polynomially many variables, pure negation-free `MLK`
has quasi-polynomial proofs iff unrestricted classical `LK` (`Frege`) has quasi-polynomial proofs!
Using the tight product bound of `lk_quasipoly_simulated_by_mlk`, `(Sz + n_v + 2)^6 * n_v^{O(log n_v)}`
stays `M^{O(log M)}` (i.e. `2^{O(log^2 n)}`) whenever `Sz ≤ M^{c * log M}` and `n_v ≤ A * M^d`. -/
theorem hasQuasiPolyMLK_iff_hasQuasiPolyLK {F : Nat → MonoSequent}
    (hF : PolyVarMonoFamily F) :
    HasQuasiPolyMLK F ↔ HasQuasiPolyLK F := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n => ?_⟩
    obtain ⟨π, hπ⟩ := hc n
    obtain ⟨π', _, hsz⟩ := mlk_embeds_in_lk π
    exact ⟨π', by rw [hsz]; exact hπ⟩
  · rintro ⟨c, hc⟩
    obtain ⟨A, d, hAd⟩ := hF
    refine ⟨20 + 6 * (c + A + d + 4) + (A + d + 5) * (A + d + 5), fun n => ?_⟩
    obtain ⟨πLK, hπLK⟩ := hc n
    obtain ⟨πMLK, _, hSz⟩ := lk_quasipoly_simulated_by_mlk πLK
    refine ⟨πMLK, ?_⟩
    set M := n + 2
    set L := Nat.log2 M + 1
    have hM2 : 2 ≤ M := by omega
    have hM1 : 1 ≤ M := by omega
    have hL1 : 1 ≤ L := Nat.succ_pos _
    -- Factor 1: `2 ^ 20 ≤ M ^ (20 * L)`
    have hF1 : 2 ^ 20 ≤ M ^ (20 * L) :=
      Nat.le_trans (Nat.pow_le_pow_left hM2 20)
        (Nat.pow_le_pow_right hM1 (Nat.le_mul_of_pos_right 20 hL1))
    -- Factor 2: `πLK.symbolSize + (F n).maxVarSucc + 2 ≤ M ^ ((c + A + d + 4) * L)`
    have hBase : πLK.symbolSize + (F n).maxVarSucc + 2 ≤ M ^ ((c + A + d + 4) * L) := by
      have hA : A ≤ M ^ A := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hM2 A)
      have hvar : (F n).maxVarSucc ≤ M ^ (A + d) := by
        calc (F n).maxVarSucc
            ≤ A * M ^ d := hAd n
          _ ≤ M ^ A * M ^ d := Nat.mul_le_mul_right _ hA
          _ = M ^ (A + d) := by rw [← Nat.pow_add]
      set E := (c + A + d + 2) * L
      have hcE : c * L ≤ E := Nat.mul_le_mul_right L (by omega)
      have hAdE : A + d ≤ E := Nat.le_trans (by omega : A + d ≤ c + A + d + 2)
        (Nat.le_mul_of_pos_right _ hL1)
      have h1 : πLK.symbolSize ≤ M ^ E := Nat.le_trans hπLK (Nat.pow_le_pow_right hM1 hcE)
      have h2 : (F n).maxVarSucc ≤ M ^ E := Nat.le_trans hvar (Nat.pow_le_pow_right hM1 hAdE)
      have h3 : 2 ≤ M ^ E := Nat.le_trans hM2
        (by simpa only [Nat.pow_one] using
          Nat.pow_le_pow_right hM1 (Nat.mul_pos (by omega : 0 < c + A + d + 2) hL1))
      have hsum : πLK.symbolSize + (F n).maxVarSucc + 2 ≤ 4 * M ^ E := by omega
      have h4 : 4 ≤ M ^ (2 * L) := by
        have : 4 = 2 ^ 2 := by decide
        rw [this]
        exact Nat.le_trans (Nat.pow_le_pow_left hM2 2)
          (Nat.pow_le_pow_right hM1 (Nat.le_mul_of_pos_right 2 hL1))
      have hmul := Nat.mul_le_mul_right (M ^ E) h4
      rw [← Nat.pow_add] at hmul
      have heq : 2 * L + E = (c + A + d + 4) * L := by dsimp only [E]; ring
      rw [heq] at hmul
      exact Nat.le_trans hsum hmul
    have hF2 : (πLK.symbolSize + (F n).maxVarSucc + 2) ^ 6 ≤ M ^ (6 * (c + A + d + 4) * L) := by
      calc (πLK.symbolSize + (F n).maxVarSucc + 2) ^ 6
          ≤ (M ^ ((c + A + d + 4) * L)) ^ 6 := Nat.pow_le_pow_left hBase 6
        _ = M ^ (6 * (c + A + d + 4) * L) := by rw [← Nat.pow_mul]; congr 1; ring
    -- Factor 3: `(2 ^ (Nat.log2 (F n).maxVarSucc + 3)) ^ (Nat.log2 (F n).maxVarSucc + 2)`
    -- Notice: `2 ^ (log2 v + 3) ≤ 8 * (v + 1) ≤ M ^ (A + d + 4)` AND `log2 v + 2 ≤ (A + d + 3) * L`!
    -- So Factor 3 `≤ (M ^ (A + d + 4)) ^ ((A + d + 3) * L) = M ^ ((A + d + 4) * (A + d + 3) * L)`!!
    have hlog_v : Nat.log2 (F n).maxVarSucc ≤ (A + d + 1) * L := by
      have hmono : Nat.log2 (F n).maxVarSucc ≤ Nat.log2 (A * M ^ d) := by
        by_cases hz : (F n).maxVarSucc = 0
        · simp [hz]
        · have hne : A * M ^ d ≠ 0 := by
            have hle := hAd n
            intro h0
            rw [h0] at hle
            exact hz (Nat.le_zero.mp hle)
          exact (Nat.le_log2 hne).mpr (Nat.le_trans ((Nat.le_log2 hz).mp (Nat.le_refl _)) (hAd n))
      exact Nat.le_trans hmono (log2_poly_le A d M)
    have hbase3 : 2 ^ (Nat.log2 (F n).maxVarSucc + 3) ≤ M ^ (A + d + 5) := by
      have hlog_self : ∀ k, 2 ^ Nat.log2 k ≤ k + 1 := fun k => by
        cases k with
        | zero => decide
        | succ k' =>
            have h := (Nat.le_log2 (Nat.succ_ne_zero k')).mp (Nat.le_refl _)
            rw [Nat.succ_eq_add_one] at h
            omega
      have hsplit : 2 ^ (Nat.log2 (F n).maxVarSucc + 3) = 8 * 2 ^ Nat.log2 (F n).maxVarSucc := by
        rw [Nat.pow_add, Nat.mul_comm]
      rw [hsplit]
      have h1 : 8 * 2 ^ Nat.log2 (F n).maxVarSucc ≤ 8 * ((F n).maxVarSucc + 1) :=
        Nat.mul_le_mul_left 8 (hlog_self _)
      have hA : A ≤ M ^ A := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hM2 A)
      have hvar : (F n).maxVarSucc + 1 ≤ 2 * M ^ (A + d) := by
        have h1' : (F n).maxVarSucc ≤ M ^ (A + d) := by
          calc (F n).maxVarSucc ≤ A * M ^ d := hAd n
            _ ≤ M ^ A * M ^ d := Nat.mul_le_mul_right _ hA
            _ = M ^ (A + d) := by rw [← Nat.pow_add]
        have hpos : 1 ≤ M ^ (A + d) := Nat.pow_pos hM1
        omega
      have h16 : 16 ≤ M ^ 5 := by
        have : 16 ≤ 2 ^ 5 := by decide
        exact Nat.le_trans this (Nat.pow_le_pow_left hM2 5)
      calc 8 * 2 ^ Nat.log2 (F n).maxVarSucc
          ≤ 8 * (2 * M ^ (A + d)) := Nat.le_trans h1 (Nat.mul_le_mul_left 8 hvar)
        _ = 16 * M ^ (A + d) := by ring
        _ ≤ M ^ 5 * M ^ (A + d) := Nat.mul_le_mul_right _ h16
        _ = M ^ (A + d + 5) := by rw [← Nat.pow_add]; congr 1; omega
    have hexp3 : Nat.log2 (F n).maxVarSucc + 2 ≤ (A + d + 5) * L := by
      have : 2 ≤ 4 * L := by omega
      have hdist : (A + d + 5) * L = (A + d + 1) * L + 4 * L := by ring
      omega
    have hF3 : (2 ^ (Nat.log2 (F n).maxVarSucc + 3)) ^ (Nat.log2 (F n).maxVarSucc + 2) ≤
        M ^ ((A + d + 5) * (A + d + 5) * L) := by
      calc (2 ^ (Nat.log2 (F n).maxVarSucc + 3)) ^ (Nat.log2 (F n).maxVarSucc + 2)
          ≤ (M ^ (A + d + 5)) ^ (Nat.log2 (F n).maxVarSucc + 2) := Nat.pow_le_pow_left hbase3 _
        _ = M ^ ((A + d + 5) * (Nat.log2 (F n).maxVarSucc + 2)) := by rw [← Nat.pow_mul]
        _ ≤ M ^ ((A + d + 5) * ((A + d + 5) * L)) :=
              Nat.pow_le_pow_right hM1 (Nat.mul_le_mul_left _ hexp3)
        _ = M ^ ((A + d + 5) * (A + d + 5) * L) := by congr 1; ring
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul hF1 hF2) hF3
    rw [← Nat.pow_add, ← Nat.pow_add] at hcomb
    have heq : 20 * L + 6 * (c + A + d + 4) * L + (A + d + 5) * (A + d + 5) * L =
        (20 + 6 * (c + A + d + 4) + (A + d + 5) * (A + d + 5)) * L := by ring
    rw [heq] at hcomb
    exact Nat.le_trans hSz hcomb

/-- **Exact Barrier Equivalence (`mlk_superquasipoly_lb_iff_lk_superquasipoly_lb`):**
for any monotone sequent family `F` with polynomially many variables, super-quasipolynomial lower
bounds for pure negation-free `MLK` are equivalent to super-quasipolynomial lower bounds for
unrestricted classical `LK` (`Frege`)! -/
theorem mlk_superquasipoly_lb_iff_lk_superquasipoly_lb {F : Nat → MonoSequent}
    (hF : PolyVarMonoFamily F) :
    (¬ HasQuasiPolyMLK F) ↔ (¬ HasQuasiPolyLK F) :=
  not_congr (hasQuasiPolyMLK_iff_hasQuasiPolyLK hF)

/-- **Exact Equivalence of Polynomial `MEF` and `EF` (`hasPolyMEF_iff_hasPolyEF`):**
on every monotone sequent family `F` with polynomially many variables, pure negation-free `MEF`
has polynomial-size proofs iff unrestricted classical `EF` has polynomial-size proofs! -/
theorem hasPolyMEF_iff_hasPolyEF {F : Nat → MonoSequent} (hF : PolyVarMonoFamily F) :
    HasPolyMEF F ↔ HasPolyEF F := by
  constructor
  · rintro ⟨C, d, hCd⟩
    refine ⟨C, d, fun n => ?_⟩
    obtain ⟨π, hπ⟩ := hCd n
    obtain ⟨π', _, hsz⟩ := mef_embeds_in_efSeq π
    exact ⟨π', by rw [hsz]; exact hπ⟩
  · rintro ⟨C, d, hCd⟩
    obtain ⟨A, d', hAd'⟩ := hF
    refine ⟨2 ^ 20 * (C + A + 2) ^ 6, 6 * (max d d'), fun n => ?_⟩
    obtain ⟨πEF, hπEF⟩ := hCd n
    obtain ⟨πMEF, hSz⟩ := ef_poly_simulated_by_mef πEF
    refine ⟨πMEF, ?_⟩
    set M := n + 2
    set D := max d d'
    have hM1 : 1 ≤ M := by omega
    have hbase : πEF.symbolSize + (F n).maxVarSucc + 2 ≤ (C + A + 2) * M ^ D := by
      have h1 : πEF.symbolSize ≤ C * M ^ D :=
        Nat.le_trans hπEF (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hM1 (Nat.le_max_left d d')))
      have h2 : (F n).maxVarSucc ≤ A * M ^ D :=
        Nat.le_trans (hAd' n) (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hM1 (Nat.le_max_right d d')))
      have h3 : 2 ≤ 2 * M ^ D := Nat.le_mul_of_pos_right 2 (Nat.pow_pos hM1)
      have hdist : (C + A + 2) * M ^ D = C * M ^ D + A * M ^ D + 2 * M ^ D := by ring
      omega
    have hpow6 := Nat.pow_le_pow_left hbase 6
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow6
    have hmul := Nat.mul_le_mul_left (2 ^ 20) hpow6
    have hassoc : 2 ^ 20 * ((C + A + 2) ^ 6 * M ^ (D * 6)) =
        (2 ^ 20 * (C + A + 2) ^ 6) * M ^ (6 * D) := by
      rw [Nat.mul_comm D 6, Nat.mul_assoc]
    rw [hassoc] at hmul
    exact Nat.le_trans hSz hmul

/-- **Exact Barrier Equivalence (`mef_superpoly_lb_iff_ef_superpoly_lb`):**
for any monotone sequent family `F` with polynomially many variables, super-polynomial lower bounds
for pure negation-free `MEF` are equivalent to super-polynomial lower bounds for unrestricted
classical `EF`! -/
theorem mef_superpoly_lb_iff_ef_superpoly_lb {F : Nat → MonoSequent}
    (hF : PolyVarMonoFamily F) :
    (¬ HasPolyMEF F) ↔ (¬ HasPolyEF F) :=
  not_congr (hasPolyMEF_iff_hasPolyEF hF)

/-! ## Section 4: Master Monotone-vs-Non-Monotone Proof Complexity Grand Atlas -/

/-- **Atserias–Galesi–Pudlák Monotone vs. Non-Monotone Proof Complexity Grand Atlas:**
unifies the full constructive mechanization of Atserias, Galesi, and Pudlák
(*J. Comput. System Sci.* 65(4):626–638, 2002, `doi:10.1016/S0022-0000(02)00020-X`;
preliminary *CCC 2001* / *ECCC* TR00-087) with our monotone circuit, monotone complexity-class,
and non-classical Frege lower-bound theorems:
1. Soundness of pure negation-free `MLK` and `MEF`,
2. Quasi-polynomial simulation `LK ≤_{qp} MLK` on all monotone sequents,
3. Exact polynomial simulation `EF ≤_p MEF` on all monotone sequents,
4. Concrete quasi-polynomial `MLK` and polynomial `MEF` proofs of `phpMonotoneSequent n`,
5. Exact super-quasipolynomial `MLK ↔ LK` and super-polynomial `MEF ↔ EF` barrier equivalences,
6. Contrast with Razborov–Alon–Boppana super-polynomial monotone circuit & DAG-Resolution
   `Clique–Coloring` lower bounds (`MonotoneKWAndRazborovBarrier`),
7. Contrast with `mNC ⊊ mP` (`MonotoneNCHierarchySeparations`) and the exponential separation
   of intuitionistic vs. classical Frege (`IntuitionisticVsClassicalFregeSeparation`). -/
theorem atserias_galesi_pudlak_mlk_grand_atlas :
    -- (1) Soundness of pure negation-free `MLK` and `MEF`
    ((∀ {S : MonoSequent}, MLKProof S → ∀ α, S.eval α = true) ∧
     (∀ {S : MonoSequent}, MEFProof S → ∀ α, S.eval α = true)) ∧
    -- (2) AGP Quasi-Polynomial `MLK` Simulation of Full Classical `LK`
    (∀ {S : MonoSequent} (π : LKProof S.toClassical),
      ∃ π' : MLKProof S,
        π'.lineCount ≤ 2 ^ 15 * (π.symbolSize + S.maxVarSucc + 2) ^ 5 ∧
        π'.symbolSize ≤
          (π.symbolSize + S.maxVarSucc + 2) ^ (4 * Nat.log2 S.maxVarSucc + 34)) ∧
    -- (3) AGP Exact Polynomial `MEF` Simulation of Full Classical `EF`
    (∀ {S : MonoSequent} (π : EFSeqProof S.toClassical),
      ∃ π' : MEFProof S,
        π'.symbolSize ≤ 2 ^ 20 * (π.symbolSize + S.maxVarSucc + 2) ^ 6) ∧
    -- (4) Concrete `MLK` Quasi-Poly & `MEF` Poly Proofs of `phpMonotoneSequent n`
    ((∃ C₁ K₁ c : Nat, ∀ n : Nat,
        ∃ π : MLKProof (phpMonotoneSequent n),
          π.lineCount ≤ C₁ * (n + 2) ^ K₁ ∧
          π.symbolSize ≤ (n + 2) ^ (c * (Nat.log2 (n + 2) + 1))) ∧
     (∃ C K : Nat, ∀ n : Nat,
        ∃ π : MEFProof (phpMonotoneSequent n), π.symbolSize ≤ C * (n + 2) ^ K)) ∧
    -- (5) Exact Barrier Equivalences `MLK ↔ LK` (super-qp) and `MEF ↔ EF` (super-poly)
    ((∀ F : Nat → MonoSequent, PolyVarMonoFamily F →
        ((¬ HasQuasiPolyMLK F) ↔ (¬ HasQuasiPolyLK F))) ∧
     (∀ F : Nat → MonoSequent, PolyVarMonoFamily F →
        ((¬ HasPolyMEF F) ↔ (¬ HasPolyEF F)))) ∧
    -- (6) Contrast: Razborov–Alon–Boppana Monotone Circuit & DAG-Resolution Lower Bounds
    ((∀ A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
        ∃ k : Nat, k ≤ n ∧
          ∀ C : PNP.BoundedDepthFregeAndInterpolation.MonotoneCircuit (n * n),
            PNP.MonotoneKWAndRazborovBarrier.SeparatesCliqueColoring n k C →
            A * n ^ d < C.size) ∧
     (∀ A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
        ∃ k : Nat, k ≤ n ∧
          ∀ π : PNP.DAGResolutionWidthSize.DAGResProof
            (PNP.MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n k).toCNF,
            A * n ^ d < π.size)) ∧
    -- (7) Contrast: `mNC ⊊ mP` and Intuitionistic vs. Classical Frege Exponential Separation
    ((∃ F : PNP.MonotoneNCHierarchyCore.BoolFamily,
        PNP.MonotoneNCHierarchyCore.IsMonotoneFamily F ∧
        PNP.MonotoneNCHierarchyCore.InMonotoneP F ∧
        ¬ PNP.MonotoneNCHierarchyCore.InMonotoneNC F) ∧
     (¬ ∃ (C d : Nat), ∀ φ : PNP.IntuitionisticFrege.ImpForm,
        PNP.IntuitionisticFrege.kripkeValidImp φ →
        ∃ π : PNP.IntuitionisticFrege.IPCImpFrege [] φ,
          π.lines ≤ C * φ.size ^ d)) := by
  refine ⟨⟨fun π => mlk_sound π, fun π => mef_sound π⟩,
    fun π => lk_quasipoly_simulated_by_mlk_log2 π,
    fun π => ef_poly_simulated_by_mef π,
    ⟨php_mlk_quasipoly_proof, php_mef_poly_proof⟩,
    ⟨fun _ hF => mlk_superquasipoly_lb_iff_lk_superquasipoly_lb hF,
     fun _ hF => mef_superpoly_lb_iff_ef_superpoly_lb hF⟩,
    ⟨fun A d => PNP.MonotoneKWAndRazborovBarrier.razborov_alon_boppana_superpoly A d,
     fun A d => PNP.MonotoneKWAndRazborovBarrier.dagRes_cliqueColoring_superpoly_lower_bound A d⟩,
    ⟨PNP.MonotoneNCHierarchySeparations.monotone_p_not_subseteq_monotone_nc,
     PNP.IntuitionisticFrege.ipcFrege_strictly_p_dominated_by_classicalFrege.2.2.2.1⟩⟩

end PNP.MonotoneVsNonMonotoneProofsAtlas
